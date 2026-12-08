#pragma once

#include "geometry.hpp"

#include <cmath>
#include <limits>

namespace triangle {
namespace cubature_detail {

using XY = geometry_detail::XY;
using Polygon = std::vector<XY>;
using F = long double;
using FPoint = std::array<F,3>;

// Extract the leading binary digits before converting, so a large numerator
// and denominator cannot overflow separately.
inline F floating(const Rational& q) {
    if (q==0) return 0;
    auto leading = [](mpz_srcptr z, long& shift) {
        constexpr int digits=std::numeric_limits<F>::digits;
        const std::size_t bits=mpz_sizeinbase(z,2);
        shift=bits>digits ? static_cast<long>(bits-digits) : 0;
        Integer top;
        mpz_tdiv_q_2exp(top.get_mpz_t(), z, static_cast<mp_bitcnt_t>(shift));
        std::array<unsigned char,(digits+7)/8> bytes{};
        std::size_t count=0;
        mpz_export(bytes.data(),&count,1,1,0,0,top.get_mpz_t());
        F value=0;
        for (std::size_t i=0; i<count; ++i) value=256*value+bytes[i];
        return value;
    };
    long a=0, b=0;
    const F x=leading(q.get_num_mpz_t(),a), y=leading(q.get_den_mpz_t(),b);
    const long exponent=a-b;
    if (exponent>std::numeric_limits<int>::max()) return sgn(q)*std::numeric_limits<F>::infinity();
    if (exponent<std::numeric_limits<int>::min()) return 0;
    return sgn(q)*std::ldexp(x/y, static_cast<int>(exponent));
}

struct Normalized {
    std::vector<Point> vertices;
    Rational length;
    Rational volume;
};

inline Normalized normalize(const Hull& h) {
    if (h.vertices.size()<4 || h.volume<=0) throw std::invalid_argument("positive solid volume required");
    Point lo=h.vertices.front(), hi=lo;
    for (const auto& v : h.vertices)
        for (int k=0; k<3; ++k) {
            lo[k]=std::min(lo[k],v[k]);
            hi[k]=std::max(hi[k],v[k]);
        }
    const Point width=subtract(hi,lo);
    const Rational length=*std::max_element(width.begin(),width.end());
    Normalized result{{},length,h.volume/(length*length*length)};
    for (const auto& v : h.vertices) {
        const Point d=subtract(v,lo);
        result.vertices.push_back({d[0]/length,d[1]/length,d[2]/length});
    }
    return result;
}

inline Rational height(const Point& v, const XY& slope) {
    return v[2]+slope[0]*v[0]+slope[1]*v[1];
}

inline XY interpolate(const XY& a, const XY& b, const Rational& t) {
    return {a[0]+t*(b[0]-a[0]),a[1]+t*(b[1]-a[1])};
}

inline std::vector<Polygon> height_cells(const std::vector<Point>& v) {
    std::set<Point> cuts;
    for (std::size_t i=0; i<v.size(); ++i) {
        for (std::size_t j=0; j<i; ++j) {
            const auto d=subtract(v[i],v[j]);
            const Rational scale=d[0]!=0 ? d[0] : d[1];
            if (scale==0 || abs(d[2])>=abs(d[0])+abs(d[1])) continue;
            cuts.insert({d[0]/scale,d[1]/scale,d[2]/scale});
        }
    }
    std::vector<Polygon> polygons{{{-1,-1},{1,-1},{1,1},{-1,1}}};
    for (const auto& cut : cuts) {
        std::vector<Polygon> next;
        for (auto& poly : polygons) {
            std::vector<Rational> side;
            bool plus=false, minus=false;
            for (const auto& s : poly) {
                side.push_back(height(cut,s));
                plus=plus || side.back()>0;
                minus=minus || side.back()<0;
            }
            if (!plus || !minus) { next.push_back(std::move(poly)); continue; }
            Polygon pos, neg;
            for (std::size_t i=0; i<poly.size(); ++i) {
                const auto j=(i+1)%poly.size();
                if (sgn(side[i])*sgn(side[j])<0) {
                    const XY hit=interpolate(poly[i],poly[j],side[i]/(side[i]-side[j]));
                    pos.push_back(hit);
                    neg.push_back(hit);
                }
                if (side[j]>=0) pos.push_back(poly[j]);
                if (side[j]<=0) neg.push_back(poly[j]);
            }
            next.push_back(std::move(pos));
            next.push_back(std::move(neg));
        }
        polygons=std::move(next);
    }
    return polygons;
}

struct Slab {
    std::size_t low, high;
    std::vector<Edge> boundary;
};

inline std::vector<Slab> slabs(const std::vector<Point>& v, const std::vector<Edge>& edges, const XY& center) {
    std::vector<Rational> h;
    for (const auto& p : v) h.push_back(height(p,center));
    std::vector<std::size_t> order(v.size());
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[&](auto i, auto j){ return h[i]<h[j]; });
    std::vector<Slab> out;
    for (std::size_t k=1; k<order.size(); ++k) {
        Slab slab{order[k-1],order[k],{}};
        const Rational middle=(h[slab.low]+h[slab.high])/2;
        std::vector<XY> xy;
        std::vector<Edge> active;
        for (auto [a,b] : edges) {
            if ((h[a]<middle)==(h[b]<middle)) continue;
            const Rational f=(middle-h[a])/(h[b]-h[a]);
            xy.push_back({v[a][0]+f*(v[b][0]-v[a][0]),v[a][1]+f*(v[b][1]-v[a][1])});
            active.emplace_back(a,b);
        }
        for (auto idx : geometry_detail::polygon_hull(xy)) slab.boundary.push_back(active[idx]);
        if (slab.boundary.size()<3) throw std::logic_error("invalid section topology");
        out.push_back(std::move(slab));
    }
    return out;
}

struct Sector { XY v,b,c; Rational jacobian; };
struct Chamber { std::vector<Slab> slabs; std::vector<Sector> sectors; };

inline std::vector<Chamber> chambers(const std::vector<Point>& chart, const std::vector<Edge>& edges) {
    std::vector<Chamber> out;
    for (const auto& poly : height_cells(chart)) {
        XY center{0,0};
        for (const auto& p : poly) { center[0]+=p[0]; center[1]+=p[1]; }
        for (auto& x : center) x/=static_cast<unsigned long>(poly.size());
        Chamber cell{slabs(chart,edges,center),{}};
        for (std::size_t i=0; i<poly.size(); ++i) {
            const auto& a=poly[i];
            const auto& b=poly[(i+1)%poly.size()];
            const XY m=interpolate(a,b,Rational(1,2));
            for (const XY* u : {&a,&b})
                cell.sectors.push_back({*u,m,center,abs(geometry_detail::turn(*u,m,center))});
        }
        out.push_back(std::move(cell));
    }
    return out;
}

inline std::vector<Point> chart_vertices(const Normalized& solid, int axis) {
    std::vector<Point> result;
    for (const auto& p : solid.vertices) result.push_back({p[(axis+1)%3],p[(axis+2)%3],p[axis]});
    return result;
}

using FloatRule = std::vector<std::pair<F,F>>;

inline FloatRule gauss(unsigned n) {
    if (!n) throw std::invalid_argument("quadrature order must be positive");
    if (n==std::numeric_limits<unsigned>::max()) throw std::length_error("quadrature order exceeds the native index range");
    FloatRule rule;
    for (unsigned i=0; i<n; ++i) {
        F z=std::cos(std::acos(-1.L)*(i+.75L)/(n+.5L));
        F derivative=0;
        for (unsigned it=0; it<50; ++it) {
            F past=1, current=z;
            for (unsigned k=2; k<=n; ++k) {
                const F next=((2.L*k-1)*z*current-(k-1)*past)/k;
                past=current;
                current=next;
            }
            derivative=n*(past-z*current)/(1-z*z);
            const F delta=current/derivative;
            if (!std::isfinite(delta)) throw std::runtime_error("nonfinite floating Gauss iteration");
            if (std::abs(delta)<=2*std::numeric_limits<F>::epsilon()) break;
            z-=delta;
            if (it==49) throw std::runtime_error("Gauss node failed to converge");
        }
        const F node=(1+z)/2, weight=1/((1-z*z)*derivative*derivative);
        if (!(node>0 && node<1 && weight>0 && std::isfinite(weight)))
            throw std::runtime_error("Gauss node or weight is outside floating precision");
        rule.emplace_back(node,weight);
    }
    return rule;
}

// Signed planar polygon moments, scaled by 24. Centering the coordinates on
// one section vertex preserves the determinant and avoids large cancellations.
template<class T>
T scaled_polygon_determinant(const std::vector<std::array<T,2>>& xy) {
    T mass=0, mx=0, my=0, xx=0, xy2=0, yy=0;
    T x=0, y=0;
    for (const auto& pt : xy) {
        const T u=pt[0]-xy[0][0], v=pt[1]-xy[0][1];
        const T d=x*v-y*u;
        mass+=12*d;
        mx+=4*d*(x+u);
        my+=4*d*(y+v);
        xx+=2*d*(x*x+x*u+u*u);
        xy2+=d*(2*x*y+x*v+u*y+2*u*v);
        yy+=2*d*(y*y+y*v+v*v);
        x=u;
        y=v;
    }
    return mass*(xx*yy-xy2*xy2)-mx*(mx*yy-my*xy2)+my*(mx*xy2-my*xx);
}

inline F integrated_float(const std::vector<FPoint>& vs, const std::vector<Slab>& sections,
                          F p, F q, const FloatRule& heights) {
    std::vector<F> hs;
    for (const auto& v : vs) hs.push_back(v[2]+p*v[0]+q*v[1]);
    F sum=0;
    for (const auto& slab : sections) {
        const F lo=hs[slab.low], width=hs[slab.high]-lo;
        if (!(width>0)) throw std::range_error("heights indistinguishable at floating precision");
        std::vector<std::array<F,4>> corners;
        for (auto [a,b] : slab.boundary) {
            const F gap=hs[b]-hs[a];
            if (!gap) throw std::range_error("edge intersection exceeds floating precision");
            const F f=(lo-hs[a])/gap, df=width/gap;
            const F dx=vs[b][0]-vs[a][0], dy=vs[b][1]-vs[a][1];
            corners.push_back({vs[a][0]+dx*f,vs[a][1]+dy*f, dx*df,dy*df});
        }
        std::vector<std::array<F,2>> xy(corners.size());
        for (const auto& [t,w] : heights) {
            for (std::size_t k=0; k<xy.size(); ++k) {
                const auto& c=corners[k];
                xy[k]={c[0]+t*c[2], c[1]+t*c[3]};
            }
            sum+=width*w*scaled_polygon_determinant(xy)/13824;
        }
    }
    return sum*std::sqrt(1+p*p+q*q);
}

} // namespace cubature_detail

// Deterministic estimate from the exact orientation and section combinatorics.
// Six Gauss nodes integrate the degree-ten height polynomial in each slab.
inline long double mean_estimate(const Hull& h, unsigned order=8) {
    using namespace cubature_detail;
    const auto solid=normalize(h);
    const auto rule=gauss(order), height_rule=gauss(6);
    F total=0, compensation=0;
    for (int axis=0; axis<3; ++axis) {
        const auto chart=chart_vertices(solid,axis);
        std::vector<FPoint> v;
        for (const auto& p : chart) v.push_back({floating(p[0]),floating(p[1]),floating(p[2])});
        for (const auto& cell : chambers(chart,h.edges)) {
            for (const auto& sector : cell.sectors) {
                const F vp=floating(sector.v[0]),vq=floating(sector.v[1]);
                const F bp=floating(sector.b[0]-sector.v[0]),bq=floating(sector.b[1]-sector.v[1]);
                const F cp=floating(sector.c[0]-sector.v[0]),cq=floating(sector.c[1]-sector.v[1]);
                const F jac=floating(sector.jacobian);
                for (const auto& [r,wr] : rule) {
                    for (const auto& [t,wt] : rule) {
                        const F p=vp+r*((1-t)*bp+t*cp), q=vq+r*((1-t)*bq+t*cq);
                        const F value=wr*wt*jac*r*integrated_float(v,cell.slabs,p,q,height_rule);
                        const F corrected=value-compensation, next=total+corrected;
                        compensation=(next-total)-corrected;
                        total=next;
                    }
                }
            }
        }
    }
    const F vol=floating(solid.volume), length=floating(solid.length);
    const F value=3*(total/vol/vol/vol)*length*length;
    if (!(value>0) || !std::isfinite(value))
        throw std::range_error("mean outside usable floating precision; use exact arithmetic");
    return value;
}

} // namespace triangle
