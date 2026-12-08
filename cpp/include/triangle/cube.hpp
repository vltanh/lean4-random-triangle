#pragma once

#include "pi.hpp"
#include <algorithm>
#include <array>
#include <climits>
#include <limits>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

namespace triangle {

// The three nearest vertices to one corner must give orthogonal equal-length
// edges. Verify the other four subset sums exactly, including for rotated cubes.
inline std::optional<Rational> cube_edge_squared(const Hull& hull) {
    if (hull.vertices.size() != 8) return {};
    const auto& origin = hull.vertices.front();
    std::vector<Point> offsets;
    Rational shortest = 0;
    for (const Point& p : hull.vertices) {
        Point v=subtract(p,origin);
        offsets.push_back(v);
        const Rational d = dot(v,v);
        if (d > 0 && (shortest == 0 || d < shortest)) shortest = d;
    }
    std::vector<Point> e;
    for (const Point& p : offsets) if (dot(p,p) == shortest) e.push_back(p);
    if (e.size() != 3 || dot(e[0],e[1]) != 0 || dot(e[1],e[2]) != 0 ||
        dot(e[2],e[0]) != 0) return {};
    for (unsigned mask = 0; mask < 8; ++mask) {
        Point p{};
        for (unsigned i = 0; i < 3; ++i)
            if (mask & (1u << i))
                for (unsigned k = 0; k < 3; ++k) p[k] += e[i][k];
        if (std::find(offsets.begin(),offsets.end(),p) == offsets.end()) return {};
    }
    return shortest;
}

namespace cube_series {
using ZetaPair = std::pair<Rational,Rational>;  // rational + coefficient * zeta(2)
inline ZetaPair triangle_integral(int a, int b, int r) {
    if (a > b) std::swap(a,b);
    if (b >= 0) {
        if (a >= 0) std::swap(a,b); // expand the shorter terminating sum
        Rational coefficient = Rational(1)/(r+1), total = 0;
        for (int j = 0; j <= b; ++j) {
            total += coefficient/(a+r+j+2);
            coefficient *= -(b-j);
            coefficient /= r+j+2;
        }
        return {total,0};
    }
    const int d = -b, extra = a+r+2;
    std::vector<int> poles;
    for (int j=d; j<=r+1; ++j) poles.push_back(j);
    const bool repeated = std::find(poles.begin(),poles.end(),extra) != poles.end();
    if (!repeated) poles.push_back(extra);
    Rational sum = 0, zeta = 0;
    for (int j : poles) {
        Rational residue = 1, derivative = 0;
        for (int i=d; i<=r; ++i) residue *= i;
        for (int q : poles) if (q != j) {
            residue /= q-j;
            derivative -= Rational(1)/(q-j);
        }
        if (repeated) {
            if (extra == j) {
                zeta += residue;
                for (int k=1; k<j; ++k) sum -= residue/(k*k);
                residue *= derivative;
            } else residue /= extra-j;
        }
        for (int k=1; k<j; ++k) sum -= residue/k;
    }
    return {sum,zeta};
}

inline ZetaPair orientation(int k, const std::vector<mpz_class>& choose) {
    auto angular = [&](int j) -> Rational {
        Rational v = 0;
        for (int i=0; i<=k; ++i) v += Rational(choose[i])/(2*i+j+1);
        return v;
    };
    Rational base = 210*angular(0)/(2*k+2);
    constexpr int polynomial[][2] = {{0,140},{2,84},{3,-40},{4,19},{5,-5}};
    for (auto [j,c] : polynomial) base -= c*angular(j)/(2*k+3);
    constexpr int corrections[][3] = {{11,5,40},{10,5,110},{9,5,110},{9,4,-440},
        {8,4,-693},{7,4,-396},{7,3,1716},{6,3,924},{5,2,-2772}};
    Rational sum = 0, zeta = 0;
    for (auto [r,m,c] : corrections) for (int i=0; i<=k/2; ++i) {
        const auto v = triangle_integral(2*i-m,2*(k-i)-m,r);
        const mpz_class mult = c*choose[i]*(2*i==k ? 1 : 2);
        sum += v.first*mult;
        zeta += v.second*mult;
    }
    return {base/420-sum/55440,-zeta/55440};
}

} // namespace cube_series

inline int cube_degree(const Rational& unit_tolerance) {
    if (unit_tolerance <= 0) throw std::invalid_argument("tolerance must be positive");
    const Rational needed = 4/unit_tolerance;
    mpz_class n;
    mpz_cdiv_q(n.get_mpz_t(),needed.get_num_mpz_t(),needed.get_den_mpz_t());
    const auto bits = mpz_sizeinbase(n.get_mpz_t(),2);
    if (bits > static_cast<unsigned>(INT_MAX/4-16)) throw std::length_error("series degree out of range");
    return static_cast<int>(bits);
}

// Cube plane-section formula in docs/paper/appendices/cube-section-series.tex. All moments
// are exact. Intervals for pi and sqrt(2) and the analytic tail bound enclose
// the remaining operations. Multiply by squared edge length for a general cube.
inline std::pair<Rational,Rational> cube_mean(const Rational& edge_squared, int degree) {
    if (edge_squared <= 0 || degree < 0 || degree > INT_MAX/4-16)
        throw std::invalid_argument("invalid cube scale or degree");
    std::vector<Rational> weights(degree+1);
    std::vector<cube_series::ZetaPair> moments;
    Rational coefficient = 1;
    const std::array<Rational,5> expected{0,Rational(3)/10,Rational(24)/35,
        Rational(11)/84,Rational(1)/231};
    for (int k=0; k<=degree; ++k) {
        std::vector<mpz_class> row(k+1,1);
        for (int i=0; i<k; ++i) row[i+1] = row[i]*(k-i)/(i+1);
        for (int i=0; i<=k; ++i) {
            const Rational value = coefficient*row[i];
            if ((k-i)%2) weights[i] -= value; else weights[i] += value;
        }
        coefficient *= 1-2*k;
        coefficient /= 4*(k+1);
        auto m = cube_series::orientation(k,row);
        if ((k==0 && m.first != Rational(719473)/5821200) ||
            m.second != (k<5 ? expected[k] : Rational(0)))
            throw std::logic_error("cube orientation identity failed");
        moments.push_back(std::move(m));
    }
    Rational sum=0, zeta=0;
    for (int k=0; k<=degree; ++k) {
        sum += weights[k]*moments[k].first;
        zeta += weights[k]*moments[k].second;
    }
    const int digits = std::max(100,degree+12);
    const auto [pi_lo,pi_hi] = constants::pi_bounds(digits);
    const std::array<Rational,2> pi{pi_lo,pi_hi};
    mpz_class scale,root,rad;
    mpz_ui_pow_ui(scale.get_mpz_t(),10,digits);
    rad = 2*scale*scale;
    mpz_sqrt(root.get_mpz_t(),rad.get_mpz_t());
    std::vector<Rational> ends;
    for (int side=0; side<2; ++side) for (const Rational& p : pi)
        ends.emplace_back(Rational(root+side)/scale*(sum+zeta*p*p/6));
    const Rational tail = Rational(1)/(mpz_class(1) << (degree+1));
    const auto mm = std::minmax_element(ends.begin(),ends.end());
    return {edge_squared*(*mm.first-tail),edge_squared*(*mm.second+tail)};
}
} // namespace triangle
