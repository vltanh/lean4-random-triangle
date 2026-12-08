#pragma once

#include "geometry.hpp"
#include <map>

namespace triangle {

struct TetrahedronPlan {
    Integer panels, nodes;
    Rational radius, analytic_error;
    Integer rounding_scale;
};

namespace tetrahedron_detail {

inline Rational fraction(const Integer& a, const Integer& b) {
    Rational value(a, b);
    value.canonicalize();
    return value;
}

inline Integer ceil_positive(const Rational& value) {
    Integer out;
    mpz_cdiv_q(out.get_mpz_t(), value.get_num_mpz_t(), value.get_den_mpz_t());
    return out;
}

inline Rational power(const Rational& value, unsigned long exponent) {
    Rational out;
    mpz_pow_ui(out.get_num_mpz_t(), value.get_num_mpz_t(), exponent);
    mpz_pow_ui(out.get_den_mpz_t(), value.get_den_mpz_t(), exponent);
    return out;
}

using Quad = std::array<Integer,6>;

struct Shape {
    std::map<Quad,unsigned> quadratics;
    Integer denominator = 1;
    Rational radius, bound;
};

inline Shape prepare(const Tet& vertices) {
    const Point b = subtract(vertices[1], vertices[0]);
    const Point c = subtract(vertices[2], vertices[0]);
    const Point d = subtract(vertices[3], vertices[0]);
    std::array<Point,4> cofactors{{{}, cross(c,d), cross(d,b), cross(b,c)}};
    const Rational determinant = dot(b,cofactors[1]);
    if (determinant == 0) throw std::invalid_argument("zero-volume tetrahedron");
    for (unsigned a=0; a<3; ++a)
        cofactors[0][a] = -cofactors[1][a]-cofactors[2][a]-cofactors[3][a];

    Shape shape;
    std::array<std::array<Rational,4>,4> gram;
    for (unsigned i=0; i<4; ++i) {
        const Point& v = cofactors[i];
        const Rational norm = abs(v[0])+abs(v[1])+abs(v[2]);
        shape.bound = std::max(shape.bound,norm);
        for (unsigned j=0; j<4; ++j) {
            gram[i][j] = dot(v,cofactors[j]);
            shape.denominator = lcm(shape.denominator,gram[i][j].get_den());
        }
    }
    shape.bound *= 1000000000;
    std::array<std::array<Integer,4>,4> g;
    for (unsigned i=0; i<4; ++i) {
        for (unsigned j=0; j<4; ++j) {
            const Rational& x = gram[i][j];
            g[i][j] = x.get_num()*(shape.denominator/x.get_den());
        }
    }
    Rational maximum = 0;
    std::array<unsigned,4> order{{0,1,2,3}};
    do {
        const auto [i,j,k,l] = order;
        const Quad q{g[l][l], 2*g[l][j], 2*g[l][k], g[j][j], 2*g[j][k], g[k][k]};
        ++shape.quadratics[q];
        const Point edge = subtract(vertices[l],vertices[i]);
        const Rational sum = gram[j][j]+gram[k][k]+2*gram[j][k];
        const Rational product = std::max({gram[j][j],gram[k][k],sum})*dot(edge,edge);
        maximum = std::max(maximum, product);
    } while (std::next_permutation(order.begin(),order.end()));

    const Rational squared = 4*determinant*determinant/maximum;
    const Integer radicand = (squared.get_num()*squared.get_den()) << 40;
    const Integer root = sqrt(radicand);
    const Rational lower = fraction(root, squared.get_den()<<20)*Rational(999,1000);
    shape.radius = std::min(Rational(3,4),lower);
    return shape;
}

inline TetrahedronPlan make_plan(const Shape& shape, const Rational& tolerance) {
    if (tolerance <= 0) throw std::invalid_argument("tolerance must be positive");
    const auto error = [&](const Integer& panels) -> Rational {
        const Rational ratio = 1/(2*shape.radius*panels);
        return 4*shape.bound*power(ratio,49)/(1-ratio);
    };
    Integer low = ceil_positive(1/shape.radius), high = low;
    while (4*error(high)>tolerance) high *= 2;
    while (low<high) {
        const Integer mid = (low+high)/2;
        if (4*error(mid)<=tolerance) high = mid;
        else low = mid+1;
    }
    const Integer scale = std::max(Integer(1),ceil_positive(8/tolerance));
    const Rational err = error(low);
    if (2*err+fraction(4,scale)>tolerance)
        throw std::logic_error("tetrahedron plan failed its width check");
    return {low,2401*low*low,shape.radius,err,scale};
}

// Lagrange interpolation at a fixed 1/1024 grid. Compute each exact weight by
// integrating its cardinal polynomial, then check positivity and all 49 moments.
struct Rule {
    static constexpr std::array<unsigned,49> nums{{
        0,1,4,10,17,27,39,53,69,86,106,127,150,174,200,228,256,286,316,347,
        379,412,445,479,512,545,579,612,645,677,708,738,768,796,824,850,874,
        897,918,938,955,971,985,997,1007,1014,1020,1023,1024}};
    std::array<Integer,49> weights;
    Integer denominator = 1;

    Rule() {
        std::array<Rational,49> rational_weights;
        for (unsigned i=0; i<nums.size(); ++i) {
            std::array<Integer,49> poly{};
            poly[0] = 1;
            Integer divisor = 1;
            unsigned degree = 0;
            for (unsigned j=0; j<nums.size(); ++j) {
                if (i==j) continue;
                const long node = nums[j];
                for (unsigned k=++degree; k>0; --k)
                    poly[k] = poly[k-1]-node*poly[k];
                poly[0] *= -node;
                divisor *= static_cast<long>(nums[i])-node;
            }
            Rational integral = 0;
            Integer grid_power = 1;
            for (unsigned k=0; k<=degree; ++k) {
                integral += fraction(poly[k]*grid_power,k+1);
                grid_power <<= 10;
            }
            rational_weights[i] = integral/divisor;
            if (rational_weights[i]<=0) throw std::logic_error("nonpositive tetrahedron quadrature weight");
            denominator = lcm(denominator,rational_weights[i].get_den());
        }
        std::array<Integer,49> terms;
        for (unsigned i=0; i<nums.size(); ++i) {
            const Rational& w = rational_weights[i];
            terms[i] = weights[i] = w.get_num()*(denominator/w.get_den());
        }
        Integer grid_power = 1;
        for (unsigned k=0; k<nums.size(); ++k) {
            Integer moment = 0;
            for (unsigned i=0; i<nums.size(); ++i) {
                moment += terms[i];
                terms[i] *= nums[i];
            }
            if ((k+1)*moment != denominator*grid_power)
                throw std::logic_error("tetrahedron quadrature failed monomial check");
            grid_power <<= 10;
        }
    }
};

// Exact integral of the tetrahedral section determinant. The first chart
// supplies s/u as a separate coordinate, including at s=u=0.
inline Rational section_weight(const Rational& s, const Rational& u, const Rational& su) {
    const Rational a = (u-s)/(1-s), b = 1-su, z = a+b, v = a*b;
    const Rational c0 = ((((-105*z+660)*z-1749)*z+2508)*z-2079)*z+1155;
    const Rational c1 = ((484*z-2354)*z+4422)*z-3696;
    const Rational c2 = (13*z-517)*z+1155;
    const Rational middle = (c0+v*(c1+v*(c2-2*z*v)))/1155;
    return (s*power(su,5)+(1-u)*power((1-u)/(1-s),5))/11+(u-s)*middle;
}

inline Integer chart_floor(const Shape& shape, const Integer& radical_scale,
                           const Rational& s, const Rational& u, const Rational& su,
                           const Rational& jac) {
    if (jac==0) return 0;
    const Integer den = lcm(s.get_den(),u.get_den());
    const Integer a = s.get_num()*(den/s.get_den()), b = u.get_num()*(den/u.get_den());
    const Quad powers{den*den,a*den,b*den,a*a,a*b,b*b};
    Integer sum = 0;
    for (const auto& [quad,count] : shape.quadratics) {
        Integer numerator = 0;
        for (unsigned i=0; i<quad.size(); ++i)
            mpz_addmul(numerator.get_mpz_t(),quad[i].get_mpz_t(),powers[i].get_mpz_t());
        if (numerator<0) throw std::logic_error("negative squared normal");
        numerator *= radical_scale;
        mpz_sqrt(numerator.get_mpz_t(),numerator.get_mpz_t());
        sum += count*numerator;
    }
    const Rational weight = section_weight(s,u,su);
    if (weight<0 || weight>1) throw std::logic_error("invalid tetrahedron section weight");
    const Rational value = Rational(3,32)*jac*weight*fraction(sum,den*shape.denominator);
    return value.get_num()/value.get_den();
}

} // namespace tetrahedron_detail

inline TetrahedronPlan tetrahedron_plan(const Tet& tet, const Rational& tolerance) {
    return tetrahedron_detail::make_plan(tetrahedron_detail::prepare(tet), tolerance);
}

inline std::pair<Rational,Rational> tetrahedron_certify(const Tet& tet, const Rational& tolerance) {
    using namespace tetrahedron_detail;
    const Shape shape = prepare(tet);
    const TetrahedronPlan plan = make_plan(shape,tolerance);
    static const Rule rule;
    if (!plan.panels.fits_ulong_p() || plan.panels>std::vector<Rational>().max_size()/Rule::nums.size())
        throw std::length_error("tetrahedron panel count exceeds addressable memory");
    const unsigned long panels = plan.panels.get_ui();
    const Integer grid_den = 1024*plan.panels;
    std::vector<Rational> nodes;
    nodes.reserve(panels*Rule::nums.size());
    for (unsigned long i=0; i<panels; ++i) {
        const Integer offset = 1024*Integer(i);
        for (unsigned node : Rule::nums) nodes.push_back(fraction(offset+node,grid_den));
    }

    const Integer radical_scale = shape.denominator*plan.rounding_scale*plan.rounding_scale;
    Integer total = 0;
    for (std::size_t i=0; i<nodes.size(); ++i) {
        const Rational s = nodes[i]/2;
        Integer row = 0;
        for (std::size_t j=0; j<nodes.size(); ++j) {
            const Rational& y = nodes[j];
            const Rational u = (1+y)/2;
            const Integer outer = chart_floor(shape,radical_scale,s*y,s,y,s);
            const Integer center = chart_floor(shape,radical_scale,s,u,s/u,Rational(1,4));
            row += rule.weights[j%Rule::nums.size()]*(outer+center);
        }
        total += rule.weights[i%Rule::nums.size()]*row;
    }
    const Integer rule_den = plan.panels*rule.denominator;
    const Rational rounded = fraction(total,rule_den*rule_den*plan.rounding_scale);
    const Rational lower = rounded-plan.analytic_error;
    const Rational upper = rounded+fraction(4,plan.rounding_scale)+plan.analytic_error;
    return {std::max(Rational(0),lower),upper};
}

} // namespace triangle
