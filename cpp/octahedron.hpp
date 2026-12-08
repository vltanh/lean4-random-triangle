#pragma once

#include "cubature.hpp"

#include <array>
#include <limits>
#include <optional>
#include <iterator>

namespace triangle {

inline std::optional<Rational> octahedron_radius_squared(const Hull& hull) {
    if (hull.vertices.size()!=6) return std::nullopt;
    Point center{};
    for (const auto& v : hull.vertices)
        for (unsigned k=0; k<3; ++k) center[k]+=v[k];
    for (auto& x : center) x/=6;
    std::vector<Point> directions;
    for (const auto& v : hull.vertices) directions.push_back(subtract(v,center));
    const Rational radius=dot(directions[0],directions[0]);
    if (radius<=0) return std::nullopt;
    for (const auto& v : directions) {
        const Point opposite{-v[0],-v[1],-v[2]};
        if (dot(v,v)!=radius || std::find(directions.begin(),directions.end(),opposite)==directions.end())
            return std::nullopt;
        for (const auto& w : directions)
            if (v!=w && opposite!=w && dot(v,w)!=0) return std::nullopt;
    }
    return radius;
}

struct OctahedronPlan {
    unsigned degree;
    Integer nodes;
    Rational error;
    Integer rounding_scale;
};

namespace octahedron_detail {

// Coefficients of p^i q^j in the degree-15 orientation numerator. The full
// polynomial identity is verified below against polygon sections on a 42 × 42 grid.
inline constexpr int rows[][16] = {
{0,0,0,0,0,1260,1260,-22344,59320,-71536,41616,-9030,-70,-662,362},
{0,0,0,0,6300,12600,-105420,137162,8706,-135166,92884,-15376,-3488,124,362},
{0,0,0,12600,44100,-196644,86986,186222,-50322,-205916,147248,-22112,-2516,786},
{0,0,12600,75600,-183960,-59318,219326,132906,-184408,-122108,138164,-24456,902},
{0,6300,69300,-95760,-108310,64014,191530,-8014,-200674,40406,46410,-8690},
{1260,32760,-37884,-42674,-41310,94366,82054,-108946,-12282,20558,4226},
{6300,-17220,3118,-20902,35686,35462,-45362,5386,3314,330},
{-4704,8606,-6,17534,-2530,-23402,10242,-114,-378},
{2662,282,2798,-9812,-7292,7588,-352,-242},
{-476,-1096,-3730,650,3850,-210,-300},
{-124,-194,906,1046,-214,-284},
{-14,126,154,-126,-140},
{28,28,-28,-28}
};

using cubature_detail::integer_power;
using cubature_detail::ceil_q;
using cubature_detail::fraction;

inline std::array<Integer,16> powers(const Integer& x) {
    std::array<Integer,16> result;
    result[0]=1;
    for (unsigned i=1; i<result.size(); ++i) result[i]=result[i-1]*x;
    return result;
}

// Density of the projected section determinant integrated over height, as an
// unreduced integer ratio at p=a/d, q=b/d in the open orientation wedge.
inline std::pair<Integer,Integer> density(const Integer& a, const Integer& b, const Integer& d) {
    const auto ap=powers(a), bp=powers(b), dp=powers(d);
    Integer polynomial=0, sum, term;
    for (unsigned i=0; i<std::size(rows); ++i) {
        sum=0;
        for (unsigned j=0; j<=15-i; ++j) {
            const int c=rows[i][j];
            if (c==0) continue;
            mpz_mul(term.get_mpz_t(),bp[j].get_mpz_t(),dp[15-i-j].get_mpz_t());
            if (c>0) mpz_addmul_ui(sum.get_mpz_t(),term.get_mpz_t(),c);
            else mpz_submul_ui(sum.get_mpz_t(),term.get_mpz_t(),-c);
        }
        mpz_addmul(polynomial.get_mpz_t(),ap[i].get_mpz_t(),sum.get_mpz_t());
    }
    return {polynomial*dp[4], 31185*integer_power(d+a,5)*integer_power(d-b,4)*integer_power(d+b,5)*integer_power(a+b,5)};
}

inline Integer chart_floor(const Rational& p,const Rational& q,const Rational& jac,
                           const Integer& scale) {
    if (jac==0) return 0;
    Integer d;
    mpz_lcm(d.get_mpz_t(),p.get_den_mpz_t(),q.get_den_mpz_t());
    const Integer a=p.get_num()*(d/p.get_den()), b=q.get_num()*(d/q.get_den());
    const auto [num,den]=density(a,b,d);
    if (num<0 || den<=0) throw std::logic_error("invalid octahedron section density");
    const Integer amp=243*scale*jac.get_num()*num, divisor=8*jac.get_den()*den*d;
    const Integer square=amp*amp*(d*d+a*a+b*b)/(divisor*divisor);
    Integer root;
    mpz_sqrt(root.get_mpz_t(),square.get_mpz_t());
    return root;
}

}  // namespace octahedron_detail

inline OctahedronPlan octahedron_plan(const Rational& tolerance) {
    using namespace octahedron_detail;
    if (tolerance<=0) throw std::invalid_argument("nonpositive octahedron tolerance");
    Integer coefficient_norm=0;
    for (const auto& row : rows) for (int x : row) coefficient_norm+=std::abs(x);
    const Integer bound=coefficient_norm*integer_power(4,15)*integer_power(8,19);
    const Integer need=ceil_q(8*Rational(bound)/tolerance);
    unsigned m=1;
    Integer three=3;
    while (three<need) {
        if (m==std::numeric_limits<unsigned>::max()-2)
            throw std::length_error("octahedron quadrature order too large");
        ++m; three*=3;
    }
    const Integer side=2*(Integer(m)+1);
    const Rational error=fraction(2*bound,three);
    const Integer scale=ceil_q(6/tolerance);
    if (2*error + Rational(3)/scale > tolerance) throw std::logic_error("octahedron planning failed");
    return {m, side*side, error, scale};
}

namespace octahedron_detail {

inline void verify_density(unsigned degree) {
    using namespace cubature_detail;
    std::vector<Point> vertices;
    for (unsigned k=0; k<3; ++k) {
        Point v{};
        v[k]=1; vertices.push_back(v);
        v[k]=-1; vertices.push_back(v);
    }
    const auto octahedron=convex_hull(std::move(vertices));
    const ChartPlan chart{octahedron.vertices,{},{}};
    const Chamber cell{slabs(chart.vertices,octahedron.edges,{Rational(2,3),Rational(1,3)}),{}};
    // After clearing denominators, the two polynomials have degree at most 41
    // in each slope. The tensor grid lies strictly inside q<p<1.
    for (unsigned i=0; i<42; ++i) {
        for (unsigned j=0; j<42; ++j) {
            const unsigned a=62+degree%2+i, b=2+j;
            const auto [num,den]=density(a,b,145);
            const XY slope{fraction(a,145),fraction(b,145)};
            if (fraction(num,den)!=integrated_exact(chart,cell,slope))
                throw std::logic_error("octahedron section density failed polynomial verification");
        }
    }
}

} // namespace octahedron_detail

// Unit circumradius. Split the fundamental wedge into three square charts and
// integrate each by the degree-adaptive, positive tensor rule of the manuscript.
inline std::pair<Rational,Rational> octahedron_certify(const Rational& tolerance) {
    using namespace octahedron_detail;
    const auto plan=octahedron_plan(tolerance);
    verify_density(plan.degree);
    const auto rule=cubature_detail::checked_rule(plan.degree);
    Integer denom=1;
    for (const auto& node : rule)
        mpz_lcm(denom.get_mpz_t(),denom.get_mpz_t(),node.second.get_den_mpz_t());
    std::vector<std::pair<Rational,Integer>> grid;
    for (int panel=0; panel<2; ++panel) {
        for (const auto& [x,w] : rule)
            grid.emplace_back((x+panel)/2,w.get_num()*(denom/w.get_den()));
    }
    Integer total=0;
    for (const auto& [x,wx] : grid) {
        Integer sum=0;
        const Rational outer_jac=x/4;
        for (const auto& [y,wy] : grid) {
            const Rational xy=x*y/2;
            const Integer floor1=chart_floor(x/2,xy,outer_jac,plan.rounding_scale);
            const Integer floor2=chart_floor(1-xy,1-x/2,outer_jac,plan.rounding_scale);
            const Integer floor3=chart_floor((1+x)/2,y/2,Rational(1,4),plan.rounding_scale);
            sum+=wy*(floor1+floor2+floor3);
        }
        total+=wx*sum;
    }
    const Rational rounded=fraction(total,4*denom*denom*plan.rounding_scale);
    const Rational lo=rounded-plan.error, hi=rounded+3/Rational(plan.rounding_scale)+plan.error;
    if (hi-lo>tolerance) throw std::logic_error("octahedron tolerance exceeded");
    return {std::max(Rational(0),lo),hi};
}

} // namespace triangle
