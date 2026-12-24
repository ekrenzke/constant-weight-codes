Starting from the extended binary Golay octads, I tried to split an
octad into two. Keep six positions of it in each copy, leaving out
disjoint pairs, and add one external position and one new coordinate
per copy. For the 15 other octads meeting each copy in five points,
replace one or two positions by new coordinates. The solver uses
arc consistency and backtracking to choose the replacements together.

Random splits worked for two gains (three with shared external points).
To get five, I imposed a Golay symmetry of order five just on the splits,
not the repairs. per5 gives images of the coordinate bits 1,2,...,2^23;
I found it by fixing a tetrad and cycling the other five of its sextet,
matching octads that meet the fixed tetrad three times. Both external
positions are fixed points. make reruns the search.
