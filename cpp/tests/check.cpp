#include "triangle/classical.hpp"
#include "triangle/cube.hpp"
#include "triangle/cubature.hpp"
#include "triangle/input.hpp"
#include "triangle/moments.hpp"
#include "triangle/octahedron.hpp"
#include "triangle/tetrahedron.hpp"
#include <cmath>
#include <iostream>
#include <stdexcept>

namespace {
using namespace triangle;
void check(bool condition, const char* msg) {
    if (!condition) throw std::logic_error(msg);
}
using Interval=std::pair<Rational,Rational>;
void encloses(const Interval& v, const Rational& ref, const Rational& width) {
    check(v.first<=ref && ref<=v.second && v.second-v.first<=width,"certificate or width mismatch");
}
template<class F> void rejects(F f) {
    try { f(); } catch (const std::exception&) { return; }
    throw std::logic_error("invalid input was accepted");
}

void tests() {
    using input::rational;
    const auto circle=classical_mean("circle",2);
    check(circle.coefficient==6 && circle.pi_power==-1 && circle.expression()=="6/pi","circle with radius two");
    check(classical_mean("square",3).coefficient==Rational(11)/16,"square with side three");
    const auto sphere=classical_mean("sphere",1);
    const Rational sphere_ref=rational("0.6283185307179586476925286766559005768394338798750");
    encloses(sphere.bounds(rational("1e-22")),sphere_ref,rational("1e-22"));
    const auto cube=convex_hull(input::file("../examples/unit-cube.json"));
    const auto oct=convex_hull(input::file("../examples/octahedron.json"));
    const auto tet=convex_hull(input::file("../examples/scalene-tetrahedron.json"));
    const Rational cube_mean_ref=rational("0.1510760271323777618776448361884648285652");
    check(cube.volume==1 && oct.volume==Rational(4)/3 && tet.volume==Rational(1)/8,"hull volume");
    check(cube_edge_squared(cube)==1 && octahedron_radius_squared(oct)==1,"regular solid recognition");
    check(!cube_edge_squared(oct) && !octahedron_radius_squared(tet),"irregular solid recognition");
    const Rational cap=max_area_squared(cube.vertices);
    check(cap==Rational(3)/4,"cube maximum area");
    const auto cm=even_moments(cube.tetrahedra,3);
    const auto om=even_moments(oct.tetrahedra,3);
    check(cm[0]==1 && cm[1]==Rational(1)/32 && cm[2]==Rational(11)/4800,"cube even moments");
    check(om[1]==Rational(9)/200 && om[2]==Rational(937)/196000 &&
          om[3]==Rational(938881)/1185408000,"octahedron even moments");
    encloses(odd_bounds(cm,cap,1,cube.volume),cube_mean_ref,Rational(1)/16);
    const auto cb=cdf_bounds(cm,cap,Rational(1)/8,1);
    check(cb.first>=Rational(1)/48 && cb.first<=cb.second && cb.second<1,"interior CDF");
    check(cdf_bounds(cm,cap,2,1)==Interval{1,1},"CDF endpoint");
    check(std::abs(mean_estimate(cube,8)-cube_mean_ref.get_d())<1e-10L,"cube floating mean");

    std::vector<Point> transformed;
    for (const auto& p : cube.vertices)
        transformed.push_back({3*p[0]-4*p[1]+7,4*p[0]+3*p[1]-19,5*p[2]+24});
    transformed.push_back(transformed[0]);
    transformed.push_back({Rational(13)/2,Rational(-31)/2,Rational(53)/2});
    const auto rotated=convex_hull(transformed);
    check(cube_edge_squared(rotated)==25 && rotated.volume==125,"rotated cube with redundant points");
    encloses(cube_mean(25,cube_degree(rational("1e-8")/25)),25*cube_mean_ref,rational("1e-8"));
    const auto ct=rational("1e-10");
    encloses(tetrahedron_certify(tet.tetrahedra.at(0),ct),
             rational("0.045697331631369670572618078914863704224"),ct);

    const auto p=polytope_plan(tet,ct);
    check(p.nodes>0 && p.width_bound<=ct,"angular plan");
    const auto loose=rational("1e30");
    encloses(polytope_certify(tet,loose),rational("0.04569733163136967"),loose);
    check(octahedron_plan(rational("1e-42")).nodes==102400,"octahedron plan");

    std::string doc=R"({"name":"test","vertices":[["1/3",1e-30,0]],"metadata":[null,true,{}]})";
    const auto a=input::VertexReader(doc).read();
    check(a.size()==1 && a[0][0]==Rational(1)/3 && a[0][1]==1/rational("1e30"),"exact input");
    rejects([] { input::VertexReader("[[1/2,0,0]]").read(); });
    rejects([] { input::VertexReader("{\"vertices\":[],\"vertices\":[]}").read(); });
    rejects([] { input::VertexReader("[[01,0,0]]").read(); });
    rejects([] { input::rational("1/0"); });
    rejects([] { convex_hull({{0,0,0},{1,0,0},{0,1,0},{1,1,0}}); });
    rejects([&] { mean_estimate(oct,0); });
}
}
int main() {
    try { tests(); std::cout<<"C++ regression checks passed\n"; }
    catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
