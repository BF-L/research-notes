# Checking the six-color certificate

## The data

Read each row as [left,right] × [bottom,top], with both intervals closed and of positive length. The color is an integer from 1 to 6. Coordinates are compressed ranks, starting at zero, of the distinct endpoints on each axis in a regenerated integer construction. Equal endpoints stay equal. This preserves all interval comparisons. The table itself specifies the entire construction.

A role is a word of zero to four digits from 1 through 4 followed by a letter. The digits give a node in a rooted four-way tree. Appending a digit chooses a child by **logical port**, regardless of the physical orientation. The root has no digits. For example, 34A is label A reached through ports 3 then 4. Roles on the same row use a single rectangle.

The 341 nodes have 4,092 roles in total. The layout merges horizontal copies of T at each of the first four levels, saving 81 rectangles. At 42 joins the four other users of port 1 are shared, and at 39 joins the other three users of port 4 are shared. The last level shares C across 128 sibling pairs. The count is 4,092 − 81 − 168 − 117 − 128 = 3,598. Correctness can be checked from the final boxes alone, without trusting the merge history.

## Finite proof

1. The checker verifies distinct boxes and builds their graph by direct comparison of every unordered pair. It rejects any edge with equal colors. As each edge is inserted, it rejects a common neighbor of its endpoints. Every triangle would be detected on insertion of its last edge. These tests certify the triangle condition and the upper bound of six.
2. Each node must realize twelve different vertices. The checker compares every pair in every node with the following exact edge list, where AE means one unordered edge.

       AE AF EH HJ JF BI BH CJ IL LK KG

   The four ports, in order, are the following sets of labels.

       ABCKT   BCEFGLT   CFGHIT   GIJT

3. Suppose a proper coloring with at most five colors exists. Within one node rename the color of T to 0. If every port sees at most two colors, its colors fit in {0,s} for some s from 1 to 4, even for a monochromatic port. For each of the 256 possible tuples of auxiliary colors the checker enumerates every assignment from the intersections of the allowed sets. Every assignment violates a local edge. Thus each node has a port using at least three colors.
4. Start at the root and follow a port with at least three colors four times. This selects a leaf. At step j, numbered 1 to 4, every user of the chosen port at the parent intersects every user of port j at that leaf. The checker verifies these strict crossings for every possible path. There are 30,976 required incidences counting repetitions. The two sets of colors must be disjoint, so port j of the leaf has at most two colors. This holds for each of its four ports, contradicting step 3. Sharing does not affect the argument because every required pair is an actual edge between distinct vertices.

## Sources and limits

- [On a Coloring Problem](https://doi.org/10.7146/math.scand.a-10607), Mathematica Scandinavica 8 (1960), 181–188. Original coloring problem and construction strategy.
- [Counterexamples to Wegner's Conjecture for Rectangles](https://arxiv.org/pdf/2606.17854v2), version 2, Definition 2.1, Section 6, Figure 5, Proposition 6.1 and Theorem 1.4. The local graph, port incidences, forcing idea and tree descent come from this work. Its stated construction has 4,092 rectangles.

The change illustrated here is a geometric realization with shared rectangles. The example is a finite, computer-assisted certificate. It does not test optimality of the local model or rule out smaller families. No figure or source listing from the cited papers accompanies the data.
