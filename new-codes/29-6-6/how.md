Shorten my 28-point starting Steiner system exactly as for 28-6-6
(run f27.py and core6 28 7 4680 <grp27.78 >st28). Now use two new
positions. As at 29-6-7 use the order-13 multiplier. Add four orbits
of five old plus one new, and replace each affected old word by moving
one or two of its bits onto the new positions. Backtrack with forward
checking, smallest domain first. add29.cpp gave three orbits.
Run add29b without arguments, feeding st28, for four. make re-solves
the repairs from the four starter additions.
I first considered using only moves of one bit but this restricts which
new positions can appear together in the additions.
