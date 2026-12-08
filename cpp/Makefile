CXX ?= c++
CXXFLAGS ?= -O2
CPPFLAGS ?=
LDLIBS += -lgmpxx -lgmp
FLAGS = $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -Wall -Wextra -Wpedantic
PROGRAM = build/triangle-moments
HEADERS = $(wildcard *.hpp)

.PHONY: all test clean
all: $(PROGRAM)

build:
	mkdir -p $@

$(PROGRAM): main.cpp $(HEADERS) | build
	$(CXX) $(FLAGS) $< -o $@ $(LDFLAGS) $(LDLIBS)

build/check: check.cpp $(HEADERS) | build
	$(CXX) $(FLAGS) $< -o $@ $(LDFLAGS) $(LDLIBS)

test: $(PROGRAM) build/check
	./build/check
	test "$$($(PROGRAM) ../examples/octahedron.json even 4)" = '{"order":4,"exact":"937/196000"}'
	$(PROGRAM) ../examples/unit-cube.json certify 1e-39
	$(PROGRAM) ../examples/scalene-tetrahedron.json plan 1e-14

clean:
	$(RM) -r build
