#pragma once

#include "geometry.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace triangle {
namespace moment_detail {

using Table = std::vector<Rational>;
using Interval = std::pair<Rational, Rational>;

inline Rational quotient(const Integer& a, const Integer& b) {
    Rational q(a, b);
    q.canonicalize();
    return q;
}

inline Rational power(const Rational& x, unsigned long k) {
    Integer a, b;
    mpz_pow_ui(a.get_mpz_t(), x.get_num_mpz_t(), k);
    mpz_pow_ui(b.get_mpz_t(), x.get_den_mpz_t(), k);
    return Rational(a, b);  // x is reduced, so its powers are also reduced.
}

inline Interval square_roots(const Rational& x) {
    if (x < 0) throw std::invalid_argument("negative square root");
    const Integer denominator = x.get_den() << 64;
    const Integer square = (x.get_num() * x.get_den()) << 128;
    Integer root, remainder;
    mpz_sqrtrem(root.get_mpz_t(), remainder.get_mpz_t(), square.get_mpz_t());
    return {quotient(root, denominator),
            quotient(remainder == 0 ? root : Integer(root + 1), denominator)};
}

inline std::size_t table_size(std::size_t base) {
    if (base > std::numeric_limits<std::size_t>::max() / base / base)
        throw std::length_error("degree exceeds addressable coordinate-moment table");
    return base * base * base;
}

inline Table point_moments(const std::vector<Tet>& tets, unsigned degree) {
    const std::size_t base = static_cast<std::size_t>(degree) + 1;
    const std::size_t size = table_size(base), plane = base * base;
    Table volumes;
    Point center{};
    Rational volume = 0;
    for (const Tet& tet : tets) {
        const Rational v = tetra_volume(tet);
        volumes.push_back(v);
        volume += v;
        for (const Point& p : tet)
            for (unsigned k = 0; k < 3; ++k) center[k] += v * p[k];
    }
    if (volume <= 0) throw std::invalid_argument("zero total volume");
    for (Rational& x : center) x /= 4 * volume;

    Table moments(size);
    for (std::size_t t = 0; t < tets.size(); ++t) {
        Table coeff(size);
        coeff[0] = 1;
        // Multiply the truncated generating function by (1 - v.z)^(-1).
        for (const Point& p : tets[t]) {
            const Rational vx = p[0] - center[0], vy = p[1] - center[1], vz = p[2] - center[2];
            for (unsigned k = 0; k <= degree; ++k)
                for (unsigned j = 0; j <= degree - k; ++j)
                    for (unsigned i = 0; i <= degree - k - j; ++i) {
                        const auto index = i + base*j + plane*k;
                        if (i) coeff[index] += vx * coeff[index-1];
                        if (j) coeff[index] += vy * coeff[index-base];
                        if (k) coeff[index] += vz * coeff[index-plane];
                    }
        }
        for (std::size_t i = 0; i < size; ++i) moments[i] += coeff[i] * volumes[t];
    }

    // The factorial ratio is the barycentric monomial integral in dimension three.
    std::vector<Integer> factorial(base + 3, 1);
    for (std::size_t k = 1; k < factorial.size(); ++k) factorial[k] = k * factorial[k-1];
    for (unsigned k = 0; k <= degree; ++k)
        for (unsigned j = 0; j <= degree-k; ++j)
            for (unsigned i = 0; i <= degree-k-j; ++i)
                moments[i+base*j+plane*k] *=
                    quotient(6*factorial[i]*factorial[j]*factorial[k], factorial[i+j+k+3]) / volume;
    return moments;
}

// Three packed coordinate exponent triples. Storing one word per sampled point avoids
// requiring (degree + 1)^9 to fit in a machine word. table_size checks each word.
using Key = std::array<std::size_t, 3>;
struct KeyHash {
    std::size_t operator()(const Key& k) const noexcept {
        std::size_t h = 0;
        for (auto x : k) h ^= x + 0x9e3779b9U + (h << 6) + (h >> 2);
        return h;
    }
};
using Polynomial = std::unordered_map<Key, Integer, KeyHash>;
using Term = std::pair<Key, int>;

inline Key add(const Key& a, const Key& b) {
    return {a[0]+b[0], a[1]+b[1], a[2]+b[2]};
}

inline std::vector<Term> area_terms(std::size_t base) {
    const std::array<std::size_t,3> stride{1,base,base*base};
    std::unordered_map<Key, int, KeyHash> square;
    // Projected oriented double area is a six-term cyclic determinant.
    for (unsigned u = 0; u < 3; ++u) {
        const unsigned v = (u+1)%3;
        std::array<Term,6> determinant{};
        for (unsigned i = 0; i < 3; ++i) {
            Key positive{}, negative{};
            const unsigned j = (i+1)%3;
            positive[i] = stride[u]; positive[j] = stride[v];
            negative[i] = stride[v]; negative[j] = stride[u];
            determinant[2*i] = {positive, 1};
            determinant[2*i+1] = {negative, -1};
        }
        for (const auto& a : determinant)
            for (const auto& b : determinant) square[add(a.first,b.first)] += a.second*b.second;
    }
    std::vector<Term> terms;
    for (const auto& kv : square) if (kv.second != 0) terms.push_back(kv);
    return terms;
}

inline Polynomial multiply_area(const Polynomial& p, const std::vector<Term>& terms) {
    Polynomial next;
    for (const auto& monomial : p) {
        for (const auto& term : terms) {
            auto key = add(monomial.first, term.first);
            // Independence makes coordinate triples exchangeable. Since the multiplier
            // itself is symmetric, identifying their permutations is valid at every step.
            std::sort(key.begin(), key.end());
            Integer& value = next[key];
            if (term.second > 0)
                mpz_addmul_ui(value.get_mpz_t(), monomial.second.get_mpz_t(), term.second);
            else
                mpz_submul_ui(value.get_mpz_t(), monomial.second.get_mpz_t(), -term.second);
        }
    }
    for (auto i = next.begin(); i != next.end();) {
        if (i->second == 0) i = next.erase(i); else ++i;
    }
    return next;
}

inline Rational expect(const Table& m, const Table& poly) {
    Rational value = 0;
    for (std::size_t k = 0; k < poly.size(); ++k) value += m[k]*poly[k];
    return value;
}

inline Table times_linear(const Table& p, const Rational& root) {
    Table out(p.size()+1);
    for (std::size_t k = 0; k < p.size(); ++k) {
        out[k] -= root*p[k];
        out[k+1] += p[k];
    }
    return out;
}

inline Rational evaluate(const Table& p, const Rational& x) {
    Rational v = 0;
    for (auto it = p.rbegin(); it != p.rend(); ++it) v = v*x + *it;
    return v;
}

// Newton-Hermite interpolation of sqrt(x) at x=t^2. Only interior t can be doubled.
inline Table interpolate(const Table& nodes) {
    Table divided = nodes, diagonal{nodes.front()};
    for (std::size_t k = 1; k < nodes.size(); ++k) {
        for (std::size_t i = 0; i+k < nodes.size(); ++i) {
            const auto& a = nodes[i]; const auto& b = nodes[i+k];
            if (a == b) divided[i] = 1/(2*a);
            else divided[i] = (divided[i+1]-divided[i])/(b*b-a*a);
        }
        diagonal.push_back(divided.front());
    }
    Table out{diagonal.back()};
    for (std::size_t i = nodes.size()-1; i > 0; --i) {
        out = times_linear(out, nodes[i-1]*nodes[i-1]);
        out[0] += diagonal[i-1];
    }
    return out;
}

inline Rational inner(const Table& m, const Table& p, const Table& q, unsigned shift=0) {
    Rational total = 0;
    for (std::size_t i = 0; i < p.size(); ++i)
        for (std::size_t j = 0; j < q.size(); ++j) total += p[i]*q[j]*m[i+j+shift];
    return total;
}

// Orthogonal polynomial roots suggest efficient nodes. Root accuracy affects only the
// width: the sign of the Hermite remainder follows from node order and multiplicities.
inline Table moment_nodes(const Table& m, bool lower) {
    const std::size_t degree = m.size()-1;
    const std::size_t pairs = lower ? degree/2 : (degree+1)/2;
    const bool right = (lower && degree%2 == 1) || (!lower && degree%2 == 0);
    const std::size_t offset = lower ? 1 : 0;
    Table weighted;
    for (std::size_t i = offset; i + (right ? 1 : 0) < m.size(); ++i)
        weighted.push_back(right ? Rational(m[i]-m[i+1]) : m[i]);

    std::vector<Table> polys{{1}};
    Rational prev_norm = 1;
    for (std::size_t j = 0; j < pairs; ++j) {
        const auto& p = polys.back();
        const Rational norm = inner(weighted,p,p);
        if (norm <= 0) return {};
        auto next = times_linear(p, inner(weighted,p,p,1)/norm);
        if (j != 0) {
            const Rational ratio = norm/prev_norm;
            for (std::size_t i = 0; i < polys[j-1].size(); ++i) next[i] -= ratio*polys[j-1][i];
        }
        polys.push_back(std::move(next));
        prev_norm = norm;
    }
    Table nodes;
    if (lower) nodes.emplace_back(0);
    for (std::size_t i = 1; i <= pairs; ++i) {
        Rational a=0, b=1;
        for (unsigned step = 0; step < 20; ++step) {
            const Rational mid=(a+b)/2, square=mid*mid;
            std::size_t changes=0;
            int last=1;
            for (const auto& p : polys) {
                const auto sign=sgn(evaluate(p,square));
                if (sign != 0) {
                    changes += (last != sign);
                    last = sign;
                }
            }
            if (pairs-changes < i) a=mid; else b=mid;
        }
        const Rational node=(a+b)/2;
        if ((!nodes.empty() && nodes.back() >= node) || node <= 0 || node >= 1) return {};
        nodes.push_back(node); nodes.push_back(node);
    }
    if (right) nodes.emplace_back(1);
    return nodes;
}

// The unnormalized shifted Chebyshev series for sqrt(x) has uniform tail bounded
// by 1/(2n+1). Its value at x=1 lies between consecutive alternating partial sums.
inline Interval sqrt_expectation(const Table& weighted) {
    const auto n=weighted.size()-1;
    Table previous{1}, current{-1,2};
    Rational top=weighted[0], bottom=1;
    auto coefficient=[](std::size_t k) {
        return quotient(k%2 ? 2 : -2, 4*Integer(k)*k-1);
    };
    for (std::size_t k=1; k<=n; ++k) {
        const Rational c=coefficient(k);
        top += c*expect(weighted,current);
        bottom += c;
        Table next(current.size()+1);
        for (std::size_t i=0; i<current.size(); ++i) {
            next[i+1] += 4*current[i];
            next[i] -= 2*current[i];
        }
        for (std::size_t i=0; i<previous.size(); ++i) next[i] -= previous[i];
        previous=std::move(current);
        current=std::move(next);
    }
    const Rational other=bottom+coefficient(n+1), error=weighted[0]/(2*n+1);
    Rational lo=std::max(Rational(0), Rational(top-error))/std::max(bottom,other);
    Rational hi=std::min(weighted[0], Rational((top+error)/std::min(bottom,other)));
    for (bool lower : {false,true}) {
        Table nodes=moment_nodes(weighted,lower);
        if (nodes.empty()) continue;
        Rational value=expect(weighted,interpolate(nodes));
        if (lower) lo=std::max(lo,value); else hi=std::min(hi,value);
    }
    return {lo,hi};
}

inline Rational density_cap(const Rational& squared, const Rational& volume) {
    // Pick a dyadic radius near volume^(1/3) without a floating-point conversion.
    const long bits=static_cast<long>(mpz_sizeinbase(volume.get_num_mpz_t(),2))
                    - static_cast<long>(mpz_sizeinbase(volume.get_den_mpz_t(),2));
    const long exponent=bits/3;
    Rational r=1;
    if (exponent>=0) r *= Integer(1)<<exponent; else r /= Integer(1)<<-exponent;
    auto potential=[&volume](const Rational& radius) -> Rational {
        return 1/radius + (Rational(44,7)*radius*radius)/(3*volume);
    };
    return Rational(264,7)*squared/volume *
        std::min({potential(r/2),potential(r),potential(2*r)});
}

}  // namespace moment_detail

// Entry j equals E[A^(2j)] for independent uniform points on the tetrahedralized solid.
inline std::vector<Rational> even_moments(const std::vector<Tet>& tetrahedra, unsigned max_half_order) {
    using namespace moment_detail;
    if (tetrahedra.empty()) throw std::invalid_argument("empty tetrahedralization");
    if (max_half_order==0) return {1};
    if (max_half_order>(std::numeric_limits<unsigned>::max()-3)/2)
        throw std::length_error("moment order too large");
    const unsigned degree=2*max_half_order;
    const std::size_t base=static_cast<std::size_t>(degree)+1;
    const auto moments=point_moments(tetrahedra,degree);

    Integer common=1;
    for (const auto& x : moments) mpz_lcm(common.get_mpz_t(),common.get_mpz_t(),x.get_den_mpz_t());
    std::vector<Integer> table;
    table.reserve(moments.size());
    for (const auto& x : moments) table.emplace_back(x.get_num()*(common/x.get_den()));
    const auto terms=area_terms(base);
    Polynomial poly{{Key{},1}};
    Table result{1};
    Integer divisor=common*common*common;
    for (unsigned j=1; j<=max_half_order; ++j) {
        poly=multiply_area(poly,terms);
        divisor*=4;
        Integer total=0;
        for (const auto& kv : poly) {
            const auto& k=kv.first;
            total+=kv.second*table[k[0]]*table[k[1]]*table[k[2]];
        }
        result.push_back(quotient(total,divisor));
    }
    return result;
}

// A² has a decreasing density on a 3-D convex body. Write A² = U*W in law, where
// U is uniform on [0,1] and independent of W. E[W^k]=(k+1)E[A^(2k)].
inline std::pair<Rational,Rational> odd_bounds(const std::vector<Rational>& raw,
                                               const Rational& max_area_squared, unsigned order,
                                               const Rational& volume) {
    using namespace moment_detail;
    const unsigned j=order/2;
    if (volume<=0) throw std::invalid_argument("positive solid volume required");
    if (order%2==0 || raw.size()<=static_cast<std::size_t>(j)+1 || raw.front()!=1 || max_area_squared<=0)
        throw std::invalid_argument("odd positive order, positive area bound and sufficient moments required");
    const Rational h=square_roots(max_area_squared).second;
    const Rational squared=h*h, scale=power(h,order);
    Rational denominator=power(squared,j);
    Table ordinary, mixed;
    for (std::size_t k=j; k<raw.size(); ++k) {
        ordinary.push_back(raw[k]/denominator);
        mixed.push_back((k+1)*ordinary.back());
        denominator*=squared;
    }
    auto base=sqrt_expectation(ordinary);
    auto mixing=sqrt_expectation(mixed);
    const Rational factor=quotient(2,Integer(order)+2);
    Rational lo=std::max(base.first,Rational(factor*mixing.first))*scale;
    Rational hi=std::min(base.second,Rational(factor*mixing.second))*scale;
    // Under the law of X=A²/h² the density is at most cap. Integrate the first
    // n binomial terms for sqrt(X) by forward differences of the moments,
    // then bound the positive remainder by the telescoping beta-integral tail.
    const std::size_t n=ordinary.size()-1;
    Table row(ordinary.begin()+1,ordinary.end());
    Rational sum=0, weight=1;
    for (std::size_t k=0; k<n; ++k) {
        sum+=weight*row.front();
        for (std::size_t i=0; i+1<row.size(); ++i) row[i]-=row[i+1];
        row.pop_back();
        weight*=quotient(2*Integer(k)+1,2*(Integer(k)+1));
    }
    Rational beta=1;
    for (unsigned k=1; k<=j+1; ++k) beta*=Rational(k)/(Integer(n)+k);
    const Rational tail=density_cap(squared,volume)*weight*beta*factor;
    lo=std::max(lo,Rational(scale*sum));
    hi=std::min(hi,Rational(scale*(sum+tail)));
    if (lo>hi) throw std::logic_error("inconsistent odd moment interval");
    return {lo,hi};
}

// Convex-solid CDF enclosure by cumulative binomial polynomials and a shape-dependent
// Lipschitz cap. The uniform width bound cap/(2 sqrt(n+1)) is rounded outwards.
inline std::pair<Rational,Rational> cdf_bounds(const std::vector<Rational>& raw,
        const Rational& max_area_squared, const Rational& threshold, const Rational& volume) {
    using namespace moment_detail;
    if (max_area_squared<=0 || volume<=0 || raw.size()<2 || raw.front()!=1)
        throw std::invalid_argument("CDF needs positive volume, area bound, and at least two moments");
    if (threshold<=0) return {0,0};
    const Rational t=threshold*threshold/max_area_squared;
    if (t>=1) return {1,1};
    const std::size_t n=raw.size()-1;
    Table row(raw.size());
    Rational scale=1;
    for (std::size_t k=0; k<=n; ++k) {row[k]=raw[k]/scale; scale*=max_area_squared;}
    Rational lo=t, hi=1;
    if (n>=2) {
        const Rational v=row[2]-row[1]*row[1], delta=t-row[1], gap=delta*delta;
        if (delta>0) lo=std::max(lo,Rational(gap/(v+gap)));
        if (delta<0) hi=std::min(hi,Rational(v/(v+gap)));
    }

    // At iteration s, row[k] = E[X^k (1-X)^s] for X = A²/max_area_squared.
    Table masses(n+1);
    Integer choose=1;
    for (std::size_t s=0; s<=n; ++s) {
        masses[n-s]=choose*row[n-s];
        for (std::size_t k=0; k<n-s; ++k) row[k]-=row[k+1];
        choose=choose*(n-s)/(s+1);
    }

    const Rational pos=t*(n+1);
    const std::size_t j=Integer(pos.get_num()/pos.get_den()).get_ui();
    Rational mixed=0, at=0, interpolated=0, at_mass=power(1-t,n);
    for (std::size_t k=0; k<=n; ++k) {
        if (k==j) interpolated=mixed+(pos-j)*masses[k];
        mixed+=masses[k];
        at+=at_mass;
        if (at>0) hi=std::min(hi,Rational(mixed/at));
        if (at<1) lo=std::max(lo,Rational((mixed-at)/(1-at)));
        if (k<n) at_mass=at_mass*(n-k)*t/((k+1)*(1-t));
    }
    const Rational cap=density_cap(max_area_squared,volume);
    lo=std::max(lo,interpolated);
    hi=std::min({hi,Rational(cap*t),Rational(interpolated+cap/(2*square_roots(Rational(n+1)).first))});
    if (lo>hi || at!=1 || mixed!=1) throw std::logic_error("inconsistent CDF interval");
    return {lo,hi};
}

}  // namespace triangle
