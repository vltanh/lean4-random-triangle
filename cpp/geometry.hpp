#pragma once

#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstddef>
#include <numeric>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace triangle {

using Integer = mpz_class;
using Rational = mpq_class;
using Rat = Rational;
using Point = std::array<Rational, 3>;
using Tet = std::array<Point, 4>;
using Edge = std::pair<std::size_t, std::size_t>;

struct Hull {
    std::vector<Point> vertices;
    std::vector<Tet> tetrahedra;
    Rational volume = 0;
    std::vector<Edge> edges;
};

inline Point subtract(const Point& a, const Point& b) {
    return {a[0]-b[0], a[1]-b[1], a[2]-b[2]};
}

inline Point cross(const Point& a, const Point& b) {
    return {a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]};
}

inline Rational dot(const Point& a, const Point& b) {
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}

inline Rational tetra_volume(const Tet& t) {
    return abs(dot(subtract(t[1],t[0]), cross(subtract(t[2],t[0]),subtract(t[3],t[0]))))/6;
}

// Convexity in each of the three arguments puts an area maximizer at vertices.
inline Rational max_area_squared(const std::vector<Point>& v) {
    Rational maximum = 0;
    for (std::size_t i=0; i<v.size(); ++i) {
        for (std::size_t j=0; j<i; ++j) {
            const Point e = subtract(v[j], v[i]);
            for (std::size_t k=0; k<j; ++k) {
                const Point n = cross(e, subtract(v[k], v[i]));
                const Rational value = dot(n,n);
                if (value > maximum) maximum = value;
            }
        }
    }
    return maximum/4;
}

namespace geometry_detail {

using XY = std::array<Rational, 2>;

inline Rational turn(const XY& a, const XY& b, const XY& c) {
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
}

// Return counterclockwise boundary indices. Equal and collinear points are removed.
inline std::vector<std::size_t> polygon_hull(const std::vector<XY>& xy) {
    std::vector<std::size_t> ids(xy.size());
    std::iota(ids.begin(), ids.end(), 0);
    std::sort(ids.begin(), ids.end(), [&](auto a, auto b) { return xy[a] < xy[b]; });
    ids.erase(std::unique(ids.begin(), ids.end(), [&](auto a, auto b) { return xy[a] == xy[b]; }), ids.end());
    if (ids.size() < 3) return ids;
    auto chain = [&](auto first, auto last) {
        std::vector<std::size_t> side;
        for (auto it=first; it!=last; ++it) {
            while (side.size()>=2 && turn(xy[side[side.size()-2]], xy[side.back()], xy[*it])<=0)
                side.pop_back();
            side.push_back(*it);
        }
        side.pop_back();
        return side;
    };
    auto lower = chain(ids.begin(), ids.end());
    const auto upper = chain(ids.rbegin(), ids.rend());
    lower.insert(lower.end(), upper.begin(), upper.end());
    return lower;
}

} // namespace geometry_detail

// Enumerate supporting planes, take the planar hull on each, and cone a face
// triangulation to one extreme vertex. Input order and redundant points do not matter.
inline Hull convex_hull(std::vector<Point> points) {
    using geometry_detail::XY;
    std::sort(points.begin(),points.end());
    points.erase(std::unique(points.begin(),points.end()),points.end());
    std::set<std::array<Rational,4>> supporting;
    std::vector<std::vector<std::size_t>> faces;
    std::set<std::size_t> extreme;
    for (std::size_t i=0; i<points.size(); ++i) {
        for (std::size_t j=0; j<i; ++j) {
            const Point e = subtract(points[j], points[i]);
            for (std::size_t k=0; k<j; ++k) {
                const Point normal = cross(e, subtract(points[k],points[i]));
                std::size_t drop = 0;
                while (drop<3 && normal[drop]==0) ++drop;
                if (drop==3) continue;
                const Rational offset = dot(normal, points[i]);
                std::array<Rational,4> plane{normal[0]/normal[drop], normal[1]/normal[drop],
                                            normal[2]/normal[drop], offset/normal[drop]};
                if (supporting.count(plane)) continue;
                int side = 0;
                bool supporting_plane = true;
                std::vector<std::size_t> on_plane;
                for (std::size_t a=0; a<points.size(); ++a) {
                    const Rational distance = dot(normal,points[a])-offset;
                    const int sign = sgn(distance);
                    if (sign==0) on_plane.push_back(a);
                    else if (!side) side=sign;
                    else if (sign!=side) { supporting_plane=false; break; }
                }
                if (!supporting_plane || !side) continue;
                supporting.insert(plane);
                std::vector<XY> projected;
                for (auto a : on_plane)
                    projected.push_back({points[a][(drop+1)%3],points[a][(drop+2)%3]});
                std::vector<std::size_t> face;
                for (auto a : geometry_detail::polygon_hull(projected)) {
                    face.push_back(on_plane[a]);
                    extreme.insert(on_plane[a]);
                }
                faces.push_back(std::move(face));
            }
        }
    }
    if (extreme.size()<4) throw std::invalid_argument("the points must span a three-dimensional solid");
    Hull result;
    std::vector<std::size_t> index(points.size());
    for (auto i : extreme) {
        index[i]=result.vertices.size();
        result.vertices.push_back(points[i]);
    }
    const auto apex = *extreme.begin();
    std::set<Edge> edges;
    for (const auto& face : faces) {
        for (std::size_t i=0; i<face.size(); ++i) {
            const auto a=index[face[i]], b=index[face[(i+1)%face.size()]];
            edges.emplace(std::min(a,b), std::max(a,b));
        }
        if (std::find(face.begin(),face.end(),apex)!=face.end()) continue;
        for (std::size_t i=1; i+1<face.size(); ++i) {
            Tet t{points[apex], points[face[0]], points[face[i]], points[face[i+1]]};
            result.volume += tetra_volume(t);
            result.tetrahedra.push_back(std::move(t));
        }
    }
    result.edges.assign(edges.begin(),edges.end());
    return result;
}

} // namespace triangle
