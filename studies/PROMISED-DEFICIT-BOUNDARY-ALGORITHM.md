# Exact reverse state counting in time polynomial in the promised deficit

Let a minimal complete binary DFA have $n$ states and recognize a nonempty prefix-free language. Set $k=n-2$, let $R$ be its exact reverse complexity, and put $M=1+2^k-R$. Suppose an upper bound $B\ge M$ is given. For sufficiently large $k$, throughout the simultaneous-phase window
$$
 B\le 2^{(\log_2 k)^2/[1024(1+\log_2\log_2 k)]},
$$
one can determine $R$ exactly and list every missing core mask in time $O(k(B+1)^2)$ in a bit-trie RAM model and working space $O(k(B+1))$ trie cells. In particular any fixed linear budget gives a polynomial-time algorithm. The algorithm is for a **given DFA under a true upper-bound promise**. It is not a test that the promise holds, a search over DFAs, or a classification of attainable values.

The proof actually needs only the structural and simultaneous-phase conclusions, so the same method applies to any compatible single-exit table with baseline holes, even outside the displayed numerical window.

## 1. An exact bounded reachability test

Use hole masks (one denotes an unoccupied core state). Call the two masks obtained from the initial accepting singleton in one step the seeds. After that, each core mask has two deterministic successors: rotate by the permutation letter, or evaluate the ordinary exit letter on the core mask. Source accessibility makes all different reachable masks Myhill–Nerode distinguishable; the initial accepting singleton contributes the extra one.

For any target mask $X$, search backwards from $X$ in the graph of literal letter actions, including $X$ itself. If a seed appears, $X$ is reachable. If the search exhausts without a seed, $X$ is missing. **There is a third exact stopping rule under the promise:** if $B+1$ distinct masks have been found, $X$ is reachable. For if $X$ were missing, all its backward ancestors would be missing as well, contradicting $M\le B$. This inference does not say that all visited ancestors are reachable.

One backward step of the permutation letter is explicit. For an ordinary gate, an inverse target must have the exit coordinate set to one in the hole mask. Its target values at all remaining rows pin the read input coordinates; contradictory values on an input reject that inverse entirely. Otherwise each unread input is free, so all predecessors are enumerated lazily as a fixed mask plus subsets of those free positions. These are actual graph predecessors, not conjectural reduction moves.

## 2. Why only a small boundary must be tested

The all-occupied long circle gives a baseline of $2^r$ missing masks, one for each short assignment. We show that every missing mask can be reached from some baseline mask by a path **all of whose vertices are missing**.

Take a missing mask with a long hole. Align the exit to any of its long holes at a compatible phase. Such a phase is guaranteed by the preceding theorem in the displayed regime. Take the ordinary predecessor for the conjugated gate which has no holes at unread inputs. Every predecessor hole is then witnessed by a distinct nonexit zero row, so the number of holes strictly decreases: the exit hole contributes no read input. If the predecessor were reachable, applying the real conjugated gate would reach the allegedly missing target. Thus the predecessor is missing. Repeat, with strict descent until there are no long holes. This is a **baseline** mask, not an assumed reachable seed. Reversing the sequence gives the desired forward path. Conjugated gates are words in the two actual letters, since the permutation has finite order. If any intermediate vertex in one of those words were reachable, its suffix would reach the missing target, a contradiction.

Initialize a queue with the baseline. For each certified missing mask in the queue, test its two literal successors by §1, queuing only the missing ones not already known. Soundness follows from the reachability test; completeness follows by induction along the paths just proved. Thus the algorithm does not enumerate all masks of any high weight, or all subset states.

## 3. Complexity and proof scope

A backwards test that has not yet stopped visits at most $B+1$ masks. Since every source mask has at most one target for each letter, no source is emitted as a backward candidate more than twice during that test (once per letter). This is why the cost is linear in $B$, not quadratic, **per test**. The preimage constraints and each emitted mask can be processed in $O(k)$ mask-bit operations. A binary trie supports deterministic membership and insertion in $O(k)$ pointer operations. The forward boundary uses at most $2B$ successor tests and constructs at most $B$ roots and found masks. The reversal size is $1+2^k-|H|$, where $H$ is the found set. On a bit model with bit-cost addressing the bound acquires at most polylogarithmic factors.

**DeficitBoundarySearch.lean** verifies the bounded ancestor criterion, the strict descent from each missing board to the baseline, and exactness of the frontier closure for the actual two-letter transition table. The reference Python program uses ordinary sets; the deterministic RAM bound above uses bit tries. The implementation and its running time are not themselves Lean theorems. Polynomial-time point reachability under a small omission promise works without the single-exit hypothesis for an arbitrary explicit DFA, using its final subset as seed and the usual two preimage equations. What is special here is obtaining **all** missing masks via a known baseline, without assuming otherwise that every missing mask lies in a discoverable region.

If the upper bound $B$ is false, a large ancestor set no longer implies reachability. Do not use the program's return value as evidence that the supplied bound is correct. In particular an unconditional solution of the fixed-binary numerical spectrum does not follow.

For context on exact inverse images and hardness in the general setting, see [Berlinkov, Ferens and Szykuła, *Preimage problems for deterministic finite automata*](https://arxiv.org/abs/1704.08233). The standard subset reversal is not new. The increment here is the bounded-ancestor cutoff combined with the full missing-mask boundary generated by rank descent.
