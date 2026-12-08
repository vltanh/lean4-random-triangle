#pragma once

#include "mean.hpp"

#include <climits>

namespace triangle {

struct PolytopePlan {
    unsigned degree;
    Integer nodes;
    std::size_t sectors;
    Rational width_bound;  // in input area units
};

namespace cubature_detail {

inline Integer ceil_q(const Rational& x) {
    Integer result;
    mpz_cdiv_q(result.get_mpz_t(),x.get_num_mpz_t(),x.get_den_mpz_t());
    return result;
}

inline Integer integer_power(const Integer& x, unsigned long k) {
    Integer result;
    mpz_pow_ui(result.get_mpz_t(),x.get_mpz_t(),k);
    return result;
}

inline Rational fraction(const Integer& x, const Integer& y) {
    Rational q(x,y);
    q.canonicalize();
    return q;
}

// The three values of an affine form at a sector's vertex, side midpoint and
// center bound its Duffy-coordinate derivatives on the unit square.
using Column = std::array<Rational,3>;

inline std::array<Rational,2> derivatives(const Column& a) {
    const Rational v=abs(a[1]-a[0]), w=abs(a[2]-a[0]);
    return {std::max(v,w),abs(a[2]-a[1])};
}

inline void restrict_radius(Rational& radius, const Rational& lower, const Rational& derivative) {
    if (derivative>0) {
        const Rational bound=lower/(2*derivative);
        radius=std::min(radius,bound);
    }
}

inline void ratio_radius(std::array<Rational,2>& radii, const Column& den, const Column& num) {
    Rational lower=0;
    unsigned nonzero=0;
    for (const auto& x : den) if (x!=0) {
        const Rational v=abs(x);
        if (lower==0 || v<lower) lower=v;
        ++nonzero;
    }
    // With two zeros the ratio is constant. An isolated zero at the radial
    // vertex cancels the radial factor in both numerator and denominator.
    if (nonzero<=1) return;
    const auto d=derivatives(den), n=derivatives(num);
    for (unsigned k=(den[0]==0 ? 1U : 0U); k<2; ++k)
        restrict_radius(radii[k],lower,std::max(d[k],n[k]));
}

inline std::pair<Integer,Integer> panel_counts(const Sector& s, const Chamber& c,
                                                const std::vector<Point>& chart) {
    std::array<Rational,2> radii{1,1};
    const auto dp=derivatives({s.v[0],s.b[0],s.c[0]});
    const auto dq=derivatives({s.v[1],s.b[1],s.c[1]});
    for (int k=0; k<2; ++k) restrict_radius(radii[k],1,dp[k]+dq[k]);
    std::vector<Column> hs;
    for (const auto& v : chart) hs.push_back({height(v,s.v),height(v,s.b),height(v,s.c)});
    for (const auto& slab : c.slabs) for (const auto& [a,b] : slab.boundary) {
        const Column d=subtract(hs[b],hs[a]);
        ratio_radius(radii,d,subtract(hs[slab.low],hs[a]));
        ratio_radius(radii,d,subtract(hs[slab.high],hs[a]));
    }
    return {ceil_q(1/radii[0]),ceil_q(1/radii[1])};
}

struct ChartPlan {
    std::vector<Point> vertices;
    std::vector<Chamber> cells;
    std::vector<std::pair<Integer,Integer>> panels; // in cell, then sector order
};

struct Work {
    Normalized solid;
    std::array<ChartPlan,3> charts;
    PolytopePlan plan;
    Rational analytic_error;
    Integer scale;
};

inline Work prepare_work(const Hull& h, const Rational& tolerance) {
    if (tolerance<=0) throw std::invalid_argument("tolerance must be positive");
    Work w{normalize(h),{},{},0,1};
    const Rational area_scale=w.solid.length*w.solid.length, tol=tolerance/area_scale;
    Integer panels=0;
    Rational jac=0;
    std::size_t sectors=0;
    for (int axis=0; axis<3; ++axis) {
        auto& chart=w.charts[axis];
        chart.vertices=chart_vertices(w.solid,axis);
        chart.cells=chambers(chart.vertices,h.edges);
        for (const auto& cell : chart.cells) for (const auto& s : cell.sectors) {
            const auto [nr,nt]=panel_counts(s,cell,chart.vertices);
            chart.panels.emplace_back(nr,nt);
            panels+=nr*nt;
            jac+=s.jacobian;
            ++sectors;
        }
    }
    // Normalization gives H=1 in the separate-variable analytic disk bound.
    const Rational vol=w.solid.volume;
    const Integer size_bound=1000*integer_power(h.vertices.size()+1,7)*integer_power(7,11);
    const Rational m=size_bound*jac/(vol*vol*vol);
    const Integer needed=ceil_q(16*m/tol)-1;
    const std::size_t bits=needed>0 ? mpz_sizeinbase(needed.get_mpz_t(),2) : 0;
    if (bits>=UINT_MAX-1) throw std::length_error("cubature degree exceeds the native index range");
    const auto degree=static_cast<unsigned>(bits);
    w.analytic_error=4*m/(Integer(1)<<degree);
    w.scale=std::max(Integer(1),ceil_q(2*Rational(sectors)/tol));
    w.plan={degree,panels*(degree+1)*(degree+1),sectors,
            area_scale*(2*w.analytic_error+Rational(sectors)/w.scale)};
    if (w.plan.width_bound>tolerance) throw std::logic_error("cubature error bound exceeds tolerance");
    return w;
}

using Rule=std::vector<std::pair<Rational,Rational>>;

inline Rule interpolate_rule(const std::vector<Rational>& xs) {
    std::vector<Rational> coeff{1};
    for (const auto& x : xs) {
        std::vector<Rational> next(coeff.size()+1);
        for (std::size_t j=0; j<coeff.size(); ++j) {
            next[j]-=x*coeff[j];
            next[j+1]+=coeff[j];
        }
        coeff=std::move(next);
    }
    Rule rule;
    std::vector<Rational> moments(xs.size());
    for (const auto& x : xs) {
        Rational b=0, top=0, bottom=0;
        for (std::size_t j=xs.size(); j; --j) {
            b=coeff[j]+x*b;
            top+=b/static_cast<unsigned long>(j);
            bottom=x*bottom+b;
        }
        if (bottom==0 || x<=0 || x>=1) return {};
        const Rational weight=top/bottom;
        if (weight<=0) return {};
        rule.emplace_back(x,weight);
        Rational wk=weight;
        for (auto& m : moments) { m+=wk; wk*=x; }
    }
    for (std::size_t k=0; k<moments.size(); ++k)
        if (moments[k]*(k+1)!=1) throw std::logic_error("angular quadrature moment check failed");
    return rule;
}

// Sign of n! d^n P_n(u/d), with P_n the ordinary Legendre polynomial.
inline int legendre_sign(unsigned n, const Integer& u, const Integer& d) {
    if (n==0) return 1;
    Integer a=1, b=u;
    const Integer dd=d*d;
    for (unsigned k=2; k<=n; ++k) {
        const Integer j=k;
        Integer c=(2*j-1)*u*b-(j-1)*(j-1)*dd*a;
        a=std::move(b);
        b=std::move(c);
    }
    return sgn(b);
}

inline Rule checked_rule(unsigned degree) {
    if (degree>=UINT_MAX-1) throw std::length_error("cubature degree exceeds the native index range");
    const unsigned n=degree+1;
    // Floating roots only propose dyadic nodes. Positive rational weights and
    // all monomial identities are checked before any candidate can be used.
    std::vector<Rational> xs;
    constexpr unsigned long grid=1UL<<24;
    try {
        for (const auto& [x,unused] : gauss(n))
            xs.push_back(fraction(static_cast<unsigned long>(x*grid+.5L),grid));
    } catch (const std::runtime_error&) {
        xs.clear(); // Insufficient floating precision for a proposal.
    }
    Rule rule;
    if (xs.size()==n) {
        rule=interpolate_rule(xs);
        if (!rule.empty()) return rule;
    }
    // A finer exact grid eventually separates all simple Gauss roots. The
    // interpolatory weights then converge to the strictly positive Gauss ones.
    Integer mesh=2*Integer(n)*n+2;
    for (;;) {
        xs.clear();
        int last=legendre_sign(n,-1,1);
        for (Integer i=1; i<=mesh; ++i) {
            const int sign=legendre_sign(n,2*i-mesh,mesh);
            if (sign==0) xs.push_back(fraction(i,mesh));
            else if (last!=0 && sign!=last) xs.push_back(fraction(2*i-1,2*mesh));
            last=sign;
        }
        if (xs.size()==n) {
            rule=interpolate_rule(xs);
            if (!rule.empty()) return rule;
        }
        mesh*=2;
    }
}

// The section is affine in height on each slab. Eleven Newton-Cotes nodes
// integrate its determinant (degree at most ten) exactly. Use one shared
// denominator for polygon coordinates to keep the inner loop over integers.
inline Rational integrated_exact(const ChartPlan& chart, const Chamber& cell, const XY& slope) {
    static constexpr long weights[]={16067,106300,-48525,272400,-260550,427368,-260550,272400,-48525,106300,16067};
    std::vector<Rational> hs;
    for (const auto& p : chart.vertices) hs.push_back(height(p,slope));
    Rational total=0;
    for (const auto& slab : cell.slabs) {
        const Rational lo=hs[slab.low], width=hs[slab.high]-lo;
        Integer den=1;
        std::vector<std::array<Rational,4>> crosses;
        for (const auto& [a,b] : slab.boundary) {
            const Point& v=chart.vertices[a]; const Point& w=chart.vertices[b];
            const Rational gap=hs[b]-hs[a], f=(lo-hs[a])/gap, df=width/gap;
            const Rational dx=w[0]-v[0], dy=w[1]-v[1];
            crosses.push_back({v[0]+f*dx,v[1]+f*dy,df*dx,df*dy});
            for (const auto& q : crosses.back()) mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),q.get_den_mpz_t());
        }
        std::vector<std::array<Integer,2>> current, delta;
        for (const auto& c : crosses) {
            auto scaled=[&](unsigned k) -> Integer { return c[k].get_num()*(den/c[k].get_den()); };
            current.push_back({10*scaled(0),10*scaled(1)});
            delta.push_back({scaled(2),scaled(3)});
        }
        Integer weighted=0;
        for (long w : weights) {
            weighted+=w*scaled_polygon_determinant(current);
            for (std::size_t i=0; i<current.size(); ++i) {
                current[i][0]+=delta[i][0]; current[i][1]+=delta[i][1];
            }
        }
        total+=width*fraction(weighted,integer_power(10*den,10));
    }
    return total/598752/13824;
}

} // namespace cubature_detail

inline PolytopePlan polytope_plan(const Hull& h, const Rational& tolerance) {
    return cubature_detail::prepare_work(h,tolerance).plan;
}

inline std::pair<Rational,Rational> polytope_certify(const Hull& h, const Rational& tolerance) {
    using namespace cubature_detail;
    const Work w=prepare_work(h,tolerance);
    const auto rule=checked_rule(w.plan.degree);
    Integer den=1;
    for (const auto& node : rule) mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),node.second.get_den_mpz_t());
    std::vector<std::pair<Rational,Integer>> nodes;
    for (const auto& [x,v] : rule) nodes.emplace_back(x,v.get_num()*(den/v.get_den()));
    const Rational vol=w.solid.volume, factor=3*w.scale/(vol*vol*vol);
    Rational total=0;
    for (const auto& chart : w.charts) {
        std::size_t job=0;
        for (const auto& cell : chart.cells) for (const auto& s : cell.sectors) {
            const auto& [nr,nt]=chart.panels[job++];
            Integer subtotal=0;
            for (Integer i=0; i<nr; ++i) for (const auto& [x,wx] : nodes) {
                const Rational r=(i+x)/nr;
                Integer row=0;
                for (Integer j=0; j<nt; ++j) for (const auto& [y,wy] : nodes) {
                    const Rational t=(j+y)/nt;
                    const XY slope=interpolate(s.v,interpolate(s.b,s.c,t),r);
                    const Rational d=integrated_exact(chart,cell,slope);
                    if (d<0) throw std::logic_error("negative integrated section determinant");
                    const Rational f=factor*s.jacobian*r*d;
                    const Rational sq=f*f*(1+slope[0]*slope[0]+slope[1]*slope[1]);
                    const Integer floor=sq.get_num()/sq.get_den();
                    Integer root;
                    mpz_sqrt(root.get_mpz_t(),floor.get_mpz_t());
                    row+=wy*root;
                }
                subtotal+=wx*row;
            }
            total+=fraction(subtotal,den*den*nr*nt);
        }
    }
    const Rational scale=w.solid.length*w.solid.length;
    const Rational lo=total/w.scale-w.analytic_error;
    const Rational hi=(total+w.plan.sectors)/w.scale+w.analytic_error;
    std::pair<Rational,Rational> result{scale*std::max(Rational(0),lo), scale*hi};
    if (result.first>result.second || result.second-result.first>tolerance)
        throw std::logic_error("computed enclosure exceeds tolerance");
    return result;
}

} // namespace triangle
