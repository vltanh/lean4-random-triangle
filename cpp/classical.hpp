#pragma once

#include "pi.hpp"
#include <limits>
#include <string>
#include <string_view>

namespace triangle {

struct ClassicalMean {
    Rational coefficient;
    int pi_power;
    std::string expression() const {
        if (!pi_power) return coefficient.get_str();
        const auto n=coefficient.get_num().get_str(), d=coefficient.get_den().get_str();
        if (pi_power<0) return d=="1" ? n+"/pi" : n+"/("+d+"*pi)";
        const auto top=n=="1" ? std::string("pi") : n+"*pi";
        return d=="1" ? top : top+"/"+d;
    }
    std::pair<Rational,Rational> bounds(const Rational& width) const {
        if (width<=0) throw std::invalid_argument("tolerance must be positive");
        if (!pi_power) return {coefficient,coefficient};
        for (unsigned long k=16;;k*=2) {
            const auto [a,b]=constants::pi_bounds(k);
            const Rational lo=pi_power>0 ? Rational(coefficient*a) : Rational(coefficient/b);
            const Rational hi=pi_power>0 ? Rational(coefficient*b) : Rational(coefficient/a);
            if (hi-lo<=width) return {lo,hi};
            if (k>=std::numeric_limits<unsigned long>::max()/4)
                throw std::length_error("series order too large");
        }
    }
};

// Length is the square's side or the radius of the named circular/spherical law.
// See docs/RESULTS.md for references and the distinction between solid and surface sampling.
inline ClassicalMean classical_mean(std::string_view shape, const Rational& length) {
    if (length<=0) throw std::invalid_argument("size must be positive");
    const Rational scale=length*length;
    if (shape=="square") return {scale*11/144,0};
    if (shape=="disk")   return {scale*35/48,-1};
    if (shape=="circle") return {scale*3/2,-1};
    if (shape=="ball")   return {scale*9/77,1};
    if (shape=="sphere") return {scale/5,1};
    throw std::invalid_argument("unknown shape (choose square, disk, circle, ball or sphere)");
}

} // namespace triangle
