#pragma once

#include "geometry.hpp"

namespace triangle::constants {
inline std::pair<Rational,Rational> atan_bounds(int q, unsigned long count) {
    Rational sum = 0, power = Rational(1)/q;
    for (unsigned long j=0; j<count; ++j) {
        sum += power/(2*j+1); power /= -(q*q);
    }
    const Rational other = sum+power/(2*count+1);
    return {std::min(sum,other),std::max(sum,other)};
}

// Machin's identity and consecutive alternating partial sums give rational endpoints.
inline std::pair<Rational,Rational> pi_bounds(unsigned long terms) {
    const auto a=atan_bounds(5,terms), b=atan_bounds(239,terms/2+1);
    return {16*a.first-4*b.second,16*a.second-4*b.first};
}
} // namespace triangle::constants
