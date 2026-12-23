# The repeated minimum at q=2

For seven positive capacities, the two smallest equal to 2, take the notation of ENDPOINT.md. This file proves the implication D≤4 gives B₂≤5 for L=1, K=2. Write B=3 and p=q=2. It uses a finite check over patterns, with no bound on the other five capacities.

## Compressing every pass

Let C=B+2. Call the first n capacities at least C large. The remaining tail t is a sorted tuple of capacities below C. Here n≤5.

A pass admits two triples witnessing the thresholds. Entries outside the first triple sum to at most L in row one, and outside the second triple sum to at most K in row two. Two omitted positions would already cost at least p+q>B, so the triples are disjoint. Every large position belongs to one of them. A large position in the first triple has y≤K and x≥L+2. One in the second has x≤L. Thus the first triple contains an identifiable subset I of k large positions. We have max(0,n−3)≤k≤min(n,3).

Compress the first kind of answer to C−y, and the second to x. This map preserves equality of any two answers at a given position, both boundary tests x=0 or x=c, and every possible unit adjacency between passes. In fact no unit move can switch kind. The tail entries are unchanged. For fixed I write r=R−c(I), where c(I) sums the actual capacities. The class indexed by (I,r) has exactly the following passes.

* Choose a first row on the tail. Write a=L minus the sum of its smallest 4−n+k entries and b=K minus the sum of the smallest 4−k second-row tail entries.
* In I choose nonnegative losses y of total at most b. In the other large positions choose nonnegative gains x of total at most a.
* The tail first-row sum plus gains minus losses must equal r.

Indeed the triples can use their remaining slots independently on the largest entries of their respective tail rows. This suffices for both inequalities, and is necessary because any less favorable choices cost at least as much outside the triples. The capacity tests on the large positions follow from C>L+K. The function classes enumerates these compressed rows for the canonical I of size k and universe permutes the large coordinates.

## Single-step tests

At a passing row mark an unordered pair if some feasible transfer of one first-row unit between its positions gives a failure. To find such marks, it suffices to check membership after transfer in the very same compressed class. A passing neighbor would preserve I and hence r. Any coordinate at an extreme permits exactly the same directions before and after compression. A move into the gap between kinds always gives failure.

For fixed observed coordinates, the feasible rows form a connected graph under transfers only among free positions. To go to a target, repeatedly move from a coordinate above target to one below target. Thus a leaf is valid exactly when no compatible pass marks any free pair. This also handles slices with no passes. The same criterion for the last batch says that for each first-batch answer there must be a pair of unread positions unmarked by every compatible pass. All other positions can be read for a total of five. Removing repeated queries and padding to four distinct queries or five total queries loses no valid tree or plan.

On an arbitrary selection of classes, use these marks unchanged as constraints. A valid decision tree for all classes remains valid on a subset, and the same is true of a two-batch plan. In particular a class by itself failing the four-question recursion cannot occur in an actual depth-four instance. The optional preliminary filter in universe uses the recursion in the local test function. It is invariant under permuting the large positions.

## Compatibility graph and finite search

If (I,r) and (J,u) both occur then c(I)−c(J)=u−r. Let d_i be the prefix sums of the indicator of I minus the indicator of J on the n large positions. The left side equals C d_n plus the sum of d_i times the successive nonnegative capacity drops, taking the last drop down to C. If all d_i≥0 we must have u−r≥C d_n, and if all d_i≤0 we need u−r≤C d_n. For n=0 use d_n=0. These two tests define adjacency. Every actual selection lies in some maximal clique. The function maximal uses the pivoted Bron–Kerbosch recursion.

For each clique, visit first checks whether one opening of zero to five positions works by the pair test. The precomputed list for an opening contains precisely the answer groups in which every possible hidden pair has some mark in the full universe. Each group lists the sets of rows marking the individual pairs. The group is safe if one such set misses the selection. Groups already safe on the full universe require no checks.

A successful plan covers every subset. Otherwise tree tries each next position and all its answer groups, stopping at three free positions with the leaf test. If it succeeds the script raises an exception. If it fails, the selection itself cannot be an instance of depth four and we recurse on its one-class deletions. A successful run proves the implication even for abstract class selections obeying only the pairwise compatibility tests.

## Coverage

Run python -B endpoint_two.py. The program tries every n from 5 to 0, each tail having two final entries 2 and the remaining entries between 2 and 4 in descending order. The rows count records compressed passes, while plan and split count abstract selections. An easy tail has a universal first list. The expected last line is exceptions 0.
