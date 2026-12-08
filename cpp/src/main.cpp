#include "triangle/classical.hpp"
#include "triangle/cube.hpp"
#include "triangle/cubature.hpp"
#include "triangle/input.hpp"
#include "triangle/moments.hpp"
#include "triangle/octahedron.hpp"
#include "triangle/tetrahedron.hpp"

#include <charconv>
#include <iomanip>
#include <iostream>
#include <string_view>

namespace {
using namespace triangle;
using Interval = std::pair<Rational,Rational>;

constexpr std::string_view usage =
    "triangle-moments classical SHAPE [SIZE [TOLERANCE]]\n"
    "  SHAPE: square, disk, circle, ball, sphere; SIZE: side or radius (default 1)\n\n"
    "triangle-moments FILE COMMAND [arguments]\n"
    "  even ORDER          exact rational moment of even order\n"
    "  odd ORDER DEGREE    interval for an odd moment from even moments\n"
    "  cdf AREA DEGREE     interval for the probability of area <= AREA\n"
    "  mean [ORDER]        floating-point estimate (default Gauss order 8)\n"
    "  plan TOLERANCE      method and work required for a mean certificate\n"
    "  certify TOLERANCE   interval for the mean of at most this absolute width\n";

unsigned natural(std::string_view s) {
    unsigned value=0;
    const auto result=std::from_chars(s.data(),s.data()+s.size(),value);
    if (s.empty() || result.ec!=std::errc{} || result.ptr!=s.data()+s.size())
        throw std::invalid_argument("expected a nonnegative integer");
    return value;
}

// Use a decimal grid fine enough for the supplied magnitude or requested width.
unsigned long places(const Rational& q, unsigned guard) {
    if (!q) return guard;
    const auto n=mpz_sizeinbase(q.get_num_mpz_t(),10), d=mpz_sizeinbase(q.get_den_mpz_t(),10);
    if (d+guard<n) return 0;
    return d+guard-n;
}
std::string scaled_decimal(const Integer& scaled, unsigned long n) {
    const Integer abs_value=abs(scaled);
    std::string digits=abs_value.get_str();
    if (n) {
        if (digits.size()<=n) digits.insert(0,n+1-digits.size(),'0');
        digits.insert(digits.size()-n,1,'.');
        digits.erase(digits.find_last_not_of('0')+1);
        if (digits.back()=='.') digits.pop_back();
    }
    return scaled<0 ? "-"+digits : digits;
}
void print_interval(const char* mode, const Interval& bounds, const Rational& tolerance=0,
                    const std::string& expression="") {
    const auto& [lo,hi]=bounds;
    if (lo>hi) throw std::logic_error("inconsistent enclosure");
    auto n=places(hi,18);
    if (tolerance>0) n=std::max(n,places(tolerance,5));
    Integer scale,a,b;
    mpz_ui_pow_ui(scale.get_mpz_t(),10,n);
    const Rational l=lo*scale, u=hi*scale;
    mpz_fdiv_q(a.get_mpz_t(),l.get_num_mpz_t(),l.get_den_mpz_t());
    mpz_cdiv_q(b.get_mpz_t(),u.get_num_mpz_t(),u.get_den_mpz_t());
    if (tolerance>0 && Rational(b-a)/scale>tolerance)
        throw std::logic_error("printed interval would exceed the requested tolerance");
    std::cout<<"{\"mode\":\""<<mode<<"\"";
    if (!expression.empty()) std::cout<<",\"exact\":\""<<expression<<"\"";
    std::cout<<",\"lower\":"<<scaled_decimal(a,n)
             <<",\"upper\":"<<scaled_decimal(b,n)<<"}\n";
}

void mean_command(const Hull& h, const Rational& tolerance, bool planning) {
    if (tolerance<=0) throw std::invalid_argument("tolerance must be positive");
    // Leave room for outward rounding of both endpoints to printed decimals.
    const Rational target=tolerance*99/100;
    if (auto s=cube_edge_squared(h)) {
        const int degree=cube_degree(target/(*s));
        if (planning) std::cout<<"{\"backend\":\"cube section series\",\"degree\":"<<degree<<"}\n";
        else print_interval("certified mean",cube_mean(*s,degree),tolerance);
        return;
    }
    if (auto r=octahedron_radius_squared(h)) {
        const Rational unit_target=target/(*r);
        if (planning) {
            const auto plan=octahedron_plan(unit_target);
            std::cout<<"{\"backend\":\"regular octahedron\",\"degree\":"<<plan.degree
                     <<",\"nodes\":"<<plan.nodes<<"}\n";
        } else {
            auto [lo,hi]=octahedron_certify(unit_target);
            print_interval("certified mean",{lo*(*r),hi*(*r)},tolerance);
        }
        return;
    }
    if (h.vertices.size()==4) {
        const Tet& tet=h.tetrahedra.at(0);
        const auto special=tetrahedron_plan(tet,target);
        if (special.nodes<=polytope_plan(h,target).nodes) {
            if (planning) std::cout<<"{\"backend\":\"tetrahedron\",\"panels_per_axis\":"<<special.panels
                                   <<",\"nodes\":"<<special.nodes<<"}\n";
            else print_interval("certified mean",tetrahedron_certify(tet,target),tolerance);
            return;
        }
    }
    const Rational squared=max_area_squared(h.vertices);
    if (target*target*65536>=squared) {
        for (unsigned d : {2u,4u,5u}) {
            const auto bounds=odd_bounds(even_moments(h.tetrahedra,d),squared,1,h.volume);
            if (bounds.second-bounds.first<=target) {
                if (planning) std::cout<<"{\"backend\":\"even moments\",\"moment_degree\":"<<d
                                       <<",\"nodes\":0}\n";
                else print_interval("certified mean",bounds,tolerance);
                return;
            }
        }
    }
    if (planning) {
        const auto p=polytope_plan(h,target);
        std::cout<<"{\"backend\":\"polytope\",\"degree\":"<<p.degree<<",\"nodes\":"<<p.nodes<<"}\n";
    } else print_interval("certified mean",polytope_certify(h,target),tolerance);
}

void run(int argc, char** argv) {
    if (argc==2 && (std::string_view(argv[1])=="--help" || std::string_view(argv[1])=="-h")) {
        std::cout<<usage; return;
    }
    if (argc<3) throw std::invalid_argument(std::string(usage));
    if (std::string_view(argv[1])=="classical") {
        if (argc>5) throw std::invalid_argument(std::string(usage));
        const Rational size=argc>=4 ? input::rational(argv[3]) : Rational(1);
        const Rational tol=input::rational(argc==5 ? argv[4] : "1e-18");
        const auto result=classical_mean(argv[2],size);
        print_interval("classical mean",result.bounds(tol/2),tol,result.expression());
        return;
    }
    const std::string_view cmd=argv[2];
    const auto h=convex_hull(input::file(argv[1]));
    if (cmd=="even" && argc==4) {
        const auto k=natural(argv[3]);
        if (k%2) throw std::invalid_argument("even requires an even order");
        const auto moments=even_moments(h.tetrahedra,k/2);
        std::cout<<"{\"order\":"<<k<<",\"exact\":\""<<moments.back()<<"\"}\n";
    } else if (cmd=="odd" && argc==5) {
        const auto k=natural(argv[3]), n=natural(argv[4]);
        if (!(k%2) || !n || n>std::numeric_limits<unsigned>::max()-k/2)
            throw std::invalid_argument("odd requires an odd order and a positive supported degree");
        const auto moments=even_moments(h.tetrahedra,k/2+n);
        print_interval("odd moment bounds",odd_bounds(moments,max_area_squared(h.vertices),k,h.volume));
    } else if (cmd=="cdf" && argc==5) {
        const Rational a=input::rational(argv[3]);
        const auto n=natural(argv[4]);
        if (!n) throw std::invalid_argument("positive CDF degree required");
        const auto bound=max_area_squared(h.vertices);
        if (a<=0) print_interval("CDF bounds",{0,0});
        else if (a*a>=bound) print_interval("CDF bounds",{1,1});
        else print_interval("CDF bounds",cdf_bounds(even_moments(h.tetrahedra,n),bound,a,h.volume));
    } else if (cmd=="mean" && (argc==3 || argc==4)) {
        const auto n=argc==3 ? 8u : natural(argv[3]);
        const auto mean=mean_estimate(h,n);
        std::cout<<std::setprecision(std::numeric_limits<long double>::max_digits10)
                 <<"{\"mode\":\"floating mean estimate\",\"order\":"<<n<<",\"estimate\":"<<mean<<"}\n";
    } else if ((cmd=="certify" || cmd=="plan") && argc==4) {
        mean_command(h,input::rational(argv[3]),cmd=="plan");
    } else throw std::invalid_argument(std::string(usage));
}
} // namespace

int main(int argc, char** argv) {
    try { run(argc,argv); }
    catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
    return 0;
}
