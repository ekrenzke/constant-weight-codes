As for my 56-8-7: 4096 cubic graphs over GF(8) and seven internal
words, with the 7:3 and quaternion group acting on additions. Not a
direct extension of that code. Instead of eleven full orbits I kept
ten (1680 words) and searched for six-sets with a common extra bit.
This time I kept all short orbits and tried *many* ten-orbit starts.
Two full orbits, one of 56 and three of 28 fit (476 words). For
previous attempts including extending the eleven, see tried.md.

Compile both C++ files with g++ -std=c++17 -O3 -march=native. Run
`./gather 0 2 | ./fill57 0 2 1` (binaries named for the sources).
With GCC here, line 1706 of gather's output was the successful core;
fill57 prints that line number followed by seeds and orbit lengths.
`make` develops just these representatives, without rerunning the search.

Update: the above was 6259. For the current 6287, `many.cpp` uses
another random seed and `fall.cpp` precomputes conflicts among the
eligible orbits. Run `./many 0 2 | ./fall 0 2 1 2156`. Look for row
50579, with 504 added words in orbits of lengths 56,168,84,28,168.
The following two lines give the two sets of seeds. There are still
ten full orbits off the extra point.
