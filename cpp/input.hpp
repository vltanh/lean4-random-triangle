#pragma once

#include "geometry.hpp"
#include <cctype>
#include <climits>
#include <fstream>
#include <iterator>
#include <stdexcept>
#include <string>

namespace triangle::input {

inline bool digit(char c) { return c >= '0' && c <= '9'; }

inline mpz_class integer(const std::string& s) {
    const std::size_t start = !s.empty() && s.front() == '-' ? 1 : 0;
    if (start == s.size() || s.find_first_not_of("0123456789",start) != std::string::npos)
        throw std::invalid_argument("expected a base-ten integer");
    return mpz_class(s,10);
}

inline Rational rational(const std::string& s) {
    const auto slash = s.find('/');
    if (slash != std::string::npos) {
        mpz_class n = integer(s.substr(0,slash)), d = integer(s.substr(slash+1));
        if (d <= 0) throw std::invalid_argument("denominator must be positive");
        return Rational(n)/d;
    }
    auto fail = [] { throw std::invalid_argument("invalid decimal or fraction"); };
    std::size_t i = 0;
    const bool neg = i < s.size() && s[i] == '-';
    if (neg) ++i;
    const auto whole = i;
    while (i<s.size() && digit(s[i])) ++i;
    if (i == whole || (s[whole]=='0' && i>whole+1)) fail();
    std::string mantissa = s.substr(whole,i-whole);
    std::size_t places = 0;
    if (i<s.size() && s[i]=='.') {
        const auto start = ++i;
        while (i<s.size() && digit(s[i])) ++i;
        if (start==i) fail();
        places=i-start;
        mantissa.append(s,start,places);
    }
    mpz_class shift = 0;
    if (i<s.size() && (s[i]=='e' || s[i]=='E')) {
        ++i;
        bool minus = i<s.size() && s[i]=='-';
        if (minus || (i<s.size() && s[i]=='+')) ++i;
        const auto start=i;
        while (i<s.size() && digit(s[i])) ++i;
        if (i==start) fail();
        shift=mpz_class(s.substr(start,i-start),10);
        if (minus) shift=-shift;
    }
    if (i!=s.size()) fail();
    const mpz_class number(mantissa,10);
    if (number==0) return 0;
    shift -= places;
    mpz_class power, magnitude=abs(shift);
    if (!magnitude.fits_ulong_p()) throw std::out_of_range("decimal exponent too large");
    mpz_ui_pow_ui(power.get_mpz_t(),10,magnitude.get_ui());
    Rational result = neg ? -number : number;
    if (shift<0) result/=power; else result*=power;
    return result;
}

// Coordinates are read as source tokens. A JSON number like 1.00000000000000001
// reaches GMP exactly without passing through a floating-point representation.
class VertexReader {
    const std::string& source_;
    std::size_t at_ = 0;
    [[noreturn]] void error(const std::string& message) const {
        throw std::runtime_error(message+" at byte "+std::to_string(at_));
    }
    char peek() {
        at_ = source_.find_first_not_of(" \t\r\n",at_);
        if (at_ == std::string::npos) at_=source_.size();
        return at_==source_.size() ? '\0' : source_[at_];
    }
    bool take(char c) {
        if (peek()!=c) return false;
        ++at_; return true;
    }
    void expect(char c) { if (!take(c)) error(std::string("expected '")+c+"'"); }
    std::string string() {
        expect('"');
        std::string value;
        while (at_ < source_.size()) {
            char c=source_[at_++];
            if (c=='"') return value;
            if (static_cast<unsigned char>(c)<32) error("JSON control character");
            if (c=='\\') {
                if (at_==source_.size()) error("incomplete JSON escape");
                c=source_[at_++];
                if (c=='u') {
                    unsigned code=0;
                    for (int i=0; i<4; ++i) {
                        if (at_==source_.size()) error("incomplete Unicode escape");
                        char d=source_[at_++];
                        if (digit(d)) code=16*code+(d-'0');
                        else if (d>='A' && d<='F') code=16*code+(d-'A'+10);
                        else if (d>='a' && d<='f') code=16*code+(d-'a'+10);
                        else error("invalid Unicode escape");
                    }
                    // Only ASCII can occur in the requested key and rational strings.
                    c = code<128 ? static_cast<char>(code) : '?';
                } else {
                    std::string escapes="\"\\/bfnrt";
                    auto i=escapes.find(c);
                    if (i==std::string::npos) error("unknown JSON escape");
                    c="\"\\/\b\f\n\r\t"[i];
                }
            }
            value+=c;
        }
        error("unterminated JSON string");
    }
    std::string atom() {
        peek();
        const auto start=at_;
        at_=source_.find_first_of(" \t\r\n,]}",at_);
        if (at_==std::string::npos) at_=source_.size();
        if (at_==start) error("expected JSON value");
        return source_.substr(start,at_-start);
    }
    Rational number() {
        if (peek()=='"') return rational(string());
        auto s=atom();
        if (s.find('/')!=s.npos) error("quote fractions in JSON");
        return rational(s);
    }
    void skip(unsigned depth) {
        if (depth>256) error("metadata nested too deeply");
        if (peek()=='"') { string(); return; }
        if (take('{')) {
            if (take('}')) return;
            do { string(); expect(':'); skip(depth+1); } while (take(','));
            expect('}');
        } else if (take('[')) {
            if (take(']')) return;
            do { skip(depth+1); } while (take(','));
            expect(']');
        } else {
            auto token=atom();
            if (token!="null" && token!="true" && token!="false") {
                if (token.find('/')!=token.npos) error("invalid JSON number");
                rational(token);
            }
        }
    }
    std::vector<Point> array() {
        std::vector<Point> v;
        expect('[');
        if (take(']')) return v;
        do {
            expect('[');
            Point p; p[0]=number(); expect(','); p[1]=number(); expect(','); p[2]=number();
            expect(']'); v.push_back(std::move(p));
        } while (take(','));
        expect(']'); return v;
    }
public:
    explicit VertexReader(const std::string& text) : source_(text) {}
    std::vector<Point> read() {
        std::vector<Point> result;
        if (peek()=='[') result=array();
        else {
            expect('{'); bool found=false;
            if (!take('}')) {
                do {
                    const auto key=string(); expect(':');
                    if (key=="vertices") {
                        if (found) error("duplicate vertices key");
                        found=true; result=array();
                    } else skip(0);
                } while (take(','));
                expect('}');
            }
            if (!found) error("missing vertices");
        }
        peek();
        if (at_!=source_.size()) error("unexpected trailing input");
        return result;
    }
};
inline std::vector<Point> file(const std::string& path) {
    std::ifstream f(path);
    if (!f) throw std::runtime_error("cannot open "+path);
    const std::string contents{std::istreambuf_iterator<char>(f),std::istreambuf_iterator<char>()};
    if (f.bad()) throw std::runtime_error("error reading "+path);
    return VertexReader(contents).read();
}

} // namespace triangle::input
