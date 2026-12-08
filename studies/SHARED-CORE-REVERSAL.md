# A shared-core binary reversal construction

Tagged sums separately pay for each width. Here a single data-reading core accepts queries from an arbitrary, finitely specified selector support. Its exact binary reversal size is reduced to a union of shifted subset families on one line. For two separated blocks of selectors, the result gives two independently tunable increments at different exponential scales, **without** a second copy of the data core.

## 1. The automaton and its exact pair

Let T⊆{0,…,L} be nonempty, let L=max T, and let w=|T|. Write rank(t) for the zero-based position of t in increasing T. Temporarily use four letters a,b,d,#. Define
[
K_T=\{\ \#b^t d a^j\# x b y\# : t\in T,\ j\ge0,\ i=\operatorname{rank}(t)+j<w,\ |x|=i,\ x,y\in\{a,b\}^*\ \}.
]
Every accepted word has exactly three # symbols at start, middle boundary and end; hence no two accepted words are related by proper prefix or proper suffix. Encode a,b,d,# as 00,01,10,11. Whole encoded word comparisons align at two-bit boundaries, so the binary language is also bifix-free.

Define
[
G(T)=\left|\{,\varnothing\ne S\subseteq\mathbb N:
       \exists j\ge0,\ S+j\subseteq T\,\}\right|.
]
The exact binary source and reverse counts are
[
\boxed{\bigl(2L+5w+8,\quad 9\cdot2^{w-1}+2G(T)+2\bigr).}
]

### Forward count

At boundaries of complete coded letters there are the initial and two terminal states (final and dead), L+1 selector states recording the number of b's, w shared address states, w shared countdown states, and one tail state. A d at selector position t enters address state rank(t); each subsequent a increments that state; # enters its countdown. Within the selector phase different states have different maximum further b-run lengths; within the address phase they have different maximum further a-run lengths; countdown states and the tail are distinguished by the shortest remaining completion. Different phases are separated by the obligatory d or the number of remaining # symbols. Each state is accessible (in particular rank 0 occurs). This gives L+2w+5 boundary states.

Each binary intermediate quotient is determined by the ordered pair of boundary successors under the two choices of second bit. Drop the all-dead pair; all other intermediate quotients have odd remaining word lengths, distinct from boundary quotients. Here the pairs are:
- L pairs (dead,next selector) from selector increments;
- w pairs (address,dead) from enabled selector d-transitions, including every address a-increment as a duplicate;
- w pairs (dead,countdown) from address #;
- w pairs from countdown symbols a,b (w−1 diagonal and the mandatory-b pair (dead,tail));
- three more pairs, (tail,tail), (dead,final), and (dead,first selector).
These lists are disjoint where indicated, yielding L+3w+3 intermediates.

### Reverse count

After initial # and some data, the state is the mask of the last w bits, padded with initial zeros; all 2^w masks occur and differ by completion with #a^j d b^t# using rank(t)=0. After reading the middle #, a nonzero mask M denotes exactly
[
\{,a^j d b^t\# : t\in T,\ j\ge0,\
       \operatorname{rank}(t)+j<w,\ M_{\operatorname{rank}(t)+j}=1,\}.
]
There are 2^w−1 distinct such nonempty quotients; a shifts the mask, and d transfers the current nonzero flags to a subset of T. As the original data mask was arbitrary, *every* subset of T is possible there, and further b's produce precisely the G(T) nonempty unary residual sets. Phases are distinguished by their remaining # count or whether they require d. With initial, final and dead, the boundary count is 2^(w+1)+G(T)+2.

The reverse code has first-bit pairs (a,d) and (b,#). These yield:
- from data masks, 2^(w−1) pairs (even successor mask,dead), and 2^w pairs (odd successor mask,mask quotient or dead), the latter distinguished by their # successors;
- from mask quotients, 2^w−1 pairs (shifted mask quotient or dead,unary set), with distinct d successors;
- from unary sets, G(T) pairs (shifted unary set or dead,final or dead), distinguished by the shifted set plus the test for membership of 0;
- the one pair (dead,zero data mask) from the initial state.
The types do not collide. Summing gives 5·2^(w−1)+G(T) intermediates and proves the stated total.

## 2. An exact shifted-support identity

Call a normalized shape a finite nonempty set U⊆ℕ with min U=0 that occurs in T up to translation. For each shape, let last_T(U) be the largest t≥0 with t+U⊆T. Since one may shift a placement down by any nonnegative number, the possible minima of shifted supports with this shape are exactly 0,…,last_T(U). In particular
[
G(T)=\sum_U (1+\operatorname{last}_T(U)).
\]
Write P(T) for the number of normalized shapes. Translating T by m≥0 does not change its shapes and adds m to every last occurrence; therefore G(T+m)=G(T)+mP(T).

## 3. Two separated selector blocks

Let
[
T=[0,p-1]\;\cup\;[p+h,p+h+q-1],\qquad p,q\ge1,\ h\ge\max(p,q).
]
A cross-block shape has a unique inter-cluster gap larger than every internal gap, so the locations of its split are intrinsic. A shape contained in one block cannot be a cross-block shape. Let A_0=1 and A_u=2^(u−1) for u≥1 denote the number of normalized shapes of span u.

The one-block contribution to G(T) is
[
(p+h)2^{q-1}+2^q-1
 +\sum_{u=q}^{p-1}A_u(p-u),
]
with the sum empty for p≤q. Indeed, every shape of span u<q has its last occurrence in the right solid interval, at p+h+q−1−u. Shapes of span q≤u<p occur only in the left interval.

For a cross-block shape fix its normalized left and right parts of spans u<p and v<q. Put ℓ=p−u and r=q−v. The possible left starts are s=0,…,ℓ−1, and the right starts are in [p+h,p+h+r−1]. As the displacement of the right part varies through its allowed interval, the last possible left start plus one equals ℓ at exactly r offsets, then decreases through ℓ−1,…,1 at the remaining offsets. Thus the cross contribution summed over displacements for this pair of normalized parts is ℓr+ℓ(ℓ−1)/2, independent of h. Summing over the two spans gives
[
(2^p-1)(2^q-1)+(2^p-p-1)2^{q-1}.
]
Here ∑ A_u(p−u)=2^p−1 counts all nonempty subsets of a p-element interval by their normalized shape; the identity ∑ A_u(p−u)(p−u−1)/2=2^p−p−1 follows by taking successive differences, starting at p=1.

Counting normalized shapes without the translation multiplicity gives
[
P(T)=3\cdot 2^{p+q-2}-2^{\min(p,q)-1}.
]
For completeness, there are 2^(max(p,q)−1) one-block shapes, while the cross shapes for fixed parts are exactly ℓ+r−1 distinct displacements. Summing ℓ+r−1 yields
(2^p−1)2^(q−1)+2^(p−1)(2^q−1)−2^(p−1)2^(q−1); adding the one-block count simplifies to the displayed formula.

### Two incremental scales in one machine

Keep p,q fixed and also allow a common selector offset m≥0. A unit increase in h changes the source count by 2 and the reverse count by 2^q. A unit increase in m changes the source count by 2 and the reverse count by 2P(T). Both operations leave the number w=p+q of shared countdown states unchanged. After common padding to the same source size, the two gap increments are therefore
[
2^q-2,\qquad 3\cdot2^{p+q-1}-2^{\min(p,q)}-2.
]
The two coefficients are independent in the sense that neither increment changes the other. This is an explicit case where changing a smaller-width contribution does not pay the size of a new witness of that width; the tagged-sum ceiling does not apply.

## 4. Limits and reproduction

For arbitrary T the state count reduces to the translated-subset count G(T), not merely to |T| or the size of the union of its singleton shifts. The two-block formula is exact but does not imply exponentially long contiguous intervals or the full binary spectrum. Our next target is to obtain many independently controllable gains with a single such data core, or to prove which ranges of G(T) are attainable for L=O(|T|).

The quotient calculations and the two-block identities in this note are mathematical proofs. Python constructs the actual binary transition table and directly enumerates reverse subsets only as a small regression. A Lean module checks the normalized-shape decomposition and shift identities; it is not an end-to-end proof of the automaton counts.
