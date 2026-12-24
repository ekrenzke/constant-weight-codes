A(59,12,7) ≥ 74. Brouwer's live table checked Dec 24, 2026: 73–75, so one step remains.

I constructed an order-nine projective plane by a Hughes-type extension of PG(2,3). The script hug.py directly verifies that every pair occurs once among its 91 lines of ten points. For each inner line add six points, labelled by the three ways to partition its four inner points into two pairs and a sign in {1,2} modulo 3. The other lines are indexed dually: an inner point P, a partition of its four incident inner lines into two pairs, and a sign. This line contains P and, on each inner line L not through P, the new point labelled by the partition projected onto L from P, with sign multiplied by L·P. Representatives for GF(3) coordinates have first nonzero entry 1. XOR of two different indices from 0,1,2,3 identifies which of the three partitions joins them.

I annealed subsets of 59 points to maximize the number of lines with size ≥7, using a varying penalty per point above 7 on such lines. Rerun the search with

    g++ -O3 -march=native an.cc -o an
    python3 hug.py | ./an 59 74 7 > sets

With GCC/libstdc++ and seed 42 I found this subset on restart 1989 (numbering from zero). The restricted line sizes are 1 (3 times), 4 (7), 5 (7), 7 (70), 8 (3), 10 (1). The executable `./make` uses that last point set directly, taking the seven smallest points of each sufficiently large line. No pair repeats, so distance is at least 12.
