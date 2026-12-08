# A sharper exponential interval in the binary bifix-free reversal spectrum

Write sc for the size of the minimum complete DFA. For every integer
D>0 there is a binary bifix-free language K such that
\[
(operatorname{sc} K,operatorname{sc} K^R)=(s,s+D),
qquad sle 34log_2(D+2)+B
\]
for an absolute constant B. Consequently the exact-n spectrum contains
every integer from `ceil(34 log₂(n+2)+B)` to
`floor(2^((n−B)/34))−2` for sufficiently large n. This improves the
previous coefficient 116 for this construction. More generally every
coefficient strictly above 17+2√66 is valid. These are sufficient
intervals, not bounds on the longest possible interval.

## 1. Charge a collision to its actual overlap

For a selector set T of maximum L, write O_d for the set of t∈T with
t+d∈T. Suppose |O_d|≤K for every positive d. A normalized shape is a
finite nonempty set U with minimum zero. A placement at t of U
contributes t+1 to the ideal count I(T). The actual count G(T) retains
only the largest placement of each shape, with the same weight.

For any discarded placement (U,t), choose one later placement t+d,
for example the largest. The whole translated support V=U+t lies in
O_d, not just its minimum. For fixed d the map from discarded pairs to
V is injective: V recovers t=min V and U=V−t. There are at most
2^K−1 nonempty choices of V. The weight of each is at most L+1, and
there are at most L positive displacements. Thus
\[
0le I(T)-G(T)le L(L+1)(2^K-1).
\]
The Lean version allows the slightly looser final factor 2^K and proves
the weighted inequality by charging discarded placements directly in
the finite projection domain. It does not assume that different
displacements have different collisions. Choosing a displacement only
for the counting proof, or overcounting all candidate displacements,
handles duplicate charges safely.

The earlier sparse-support implementation already enumerated collision
candidates inside pair intersections. The change here is to use the
overlap itself, rather than the number of all subsets of size at most K,
as the error bound in the dense-support construction. That change
permits a different optimal selector density.

## 2. A support at any fixed density

Fix a real c>1 and θ with 1/c<θ<1. Put N=ceil(cw), and choose a uniform
w-subset S of [0,N). For all sufficiently large widths w there exists a
choice with every positive shift overlap of size below θw, and with
I(3S)≤24(c+1)·2^w.

For overlap, first choose each point independently with probability
p=w/N. For any positive d, distance-d edges split into two matchings
by the parity of floor(i/d) at their lower endpoint i. Within each
matching the alive-edge indicators are independent Bernoulli(p²).
The combined means are at most Np²≤w/c. If the total is at least θw,
one matching must exceed its own mean by at least
(θ−1/c)w/2. Each matching has at most N edges. Hoeffding's inequality
thus bounds this event for a given d by 2 exp(−a w) for a constant
a>0 depending only on c,θ (an empty matching cannot exceed its mean).
The event that exactly w points were selected has probability at least
1/(N+1): w is a mode by the ratio of successive binomial masses, which
is strictly above one up through the step from w−1 to w and strictly
below one starting from w to w+1. Conditioning, then taking the
union over at most N−1 distances, still gives failure o(1).

Let s_i be the i-th smallest choice, 1≤i≤w. The w+1 gaps formed by
the unused positions give a bijection between these subsets and all
weak compositions of N−w into w+1 parts. The gap means are therefore
identical, giving
\[
mathbb E(s_i+1)=i(N+1)/(w+1) < (c+1)i.
\]
It follows that `E[I(3S)]/2^w<6(c+1)` since
`sum_{i≥1} i/2^i=2`. The displayed weight cutoff fails with
probability less than 1/4. For sufficiently large w the overlap
failure probability is less than 1/4 too, so both inequalities
hold simultaneously. For c=7/3 specifically, N+1≤(7/3)w+2 <
(7/3)(w+1), so the first moment is below 14·2^w and we may use the
stronger cutoff 56·2^w. Neither conclusion relies on an exhaustive test.

## 3. Target alignment and induction

Use the shared-selector automaton with the exact state pair
\[
s(T)=2L+5w+8,qquad r(T)=9cdot2^{w-1}+2G(T)+2 .
\]
For sorted s_i, put t_i=3s_i+m+ε_i, where ε_i∈{0,1} and ε_w=0.
The difference buckets [3d−1,3d+1] are disjoint for different d,
so the overlap cap of the base support persists after perturbation.
The maximum t_w does not depend on the bits.

Let B_w be the ideal gap at m=0 and all bits zero. The weight bound
gives B_w≤A·2^w for a fixed integer A depending only on c. Translating
by one increases the ideal gap by Q=2^(w+1)−4. The independent bit
contributions are 4,8,...,2^w, attaining every multiple of 4 from zero
through Q. For D in [A·2^w,A·2^(w+1)), choose the common offset by
Euclidean division of D−B_w by Q, and use the bits for the largest
multiple of 4 not exceeding the remainder. As Q≥2^w for w≥2,
m≤2A. The remaining error u is at most 3. Consequently
\[
s(T)le(6c+5)w+O_c(1),quad
r(T)-s(T)=D-E,quad
0le E=u+2(I-G)le 3+2L(L+1)2^{	heta w}.
\]
In particular E<D for all sufficiently large w. If E=0, stop.
Otherwise repair E recursively by tagging the two bifix-free
languages; it adds the differences and costs precisely one extra
source state. For
\[
C>(6c+5)/(1-	heta)
\]
the total inductive cost is at most C log₂(D+2)+B for some constant B:
the current branch costs (6c+5)w+O(1), and log₂(E+2) is at most
θw+O(log w). The strict slack absorbs the sublinear costs. The constant
B is charged only once along a recursion path. The finite initial
range is covered by the explicit (7,8) witness and tagged composition.

At c=7/3 and θ=43/100 the source coefficient is 19, and
19+34·(43/100)=33.62<34. Taking θ arbitrarily close to 1/c and
optimizing c gives
\[
(6c+5)/(1-1/c)=17+6(c-1)+11/(c-1)
ge 17+2sqrt{66},
\]
with equality at c=1+√(11/6). The coefficients claimed are strictly
above the infimum; no equality or construction optimality is asserted.

To obtain an exact pair (n,R), use D=|n−R|, flip the witness if R<n,
and pad both sizes to the prescribed smaller one. When R<n we have
D+2≤n+2 and the lower endpoint pays the smaller size. When R>n we have
D+2≤R+2≤2^((n−B)/C) and the upper endpoint pays for the source size.
For R=n use a singleton language. All operations preserve bifix-freeness.

## 4. Deterministic synthesis at the improved coefficient

The same support and time guarantees can be attained simultaneously.
Use a fixed rational c, θ as above and write δ=θ−1/c. For fixed d and
one of its two matchings with m edges, put µ=mp² and
k=ceil(µ+δw/2). Let X be the number of alive edges. A bad overlap at
that distance forces X≥k in at least one of its two matchings.

Choose a fixed rational η>0 with η≤min(1,δ/4) and put q=1+η. Under the
uniform exact-cardinality sample, the event that a fixed set of t
points is selected has probability (w)_t/(N)_t≤p^t, with probability
zero when t>w. Expanding the product ∏(1+η·1_alive) and using the
disjointness of the edges proves
\[
mathbb E q^X le (1+eta p^2)^m.
\]
Since k≤2w for large w, log(1+y)≤y and
log(1+η)≥η−η²/2 give
`log E[q^(X−k)] ≤ −ηδw/2+η²w ≤ −ηδw/4`.
Sum these nonnegative penalties over all distances and both matchings,
and add the weight I(3S) divided by its cutoff. The initial mean is
less than one for large w. A final choice with potential less than one
fails neither condition.

To find it deterministically, fix the membership bits in order, while
preserving the target cardinality. Evaluate both feasible conditional
expectations, and take a child whose expectation is no greater than
the current one. All conditional computations are exact rationals:

- In a matching, ignore edges with an endpoint fixed absent. For each
  remaining edge with u unfixed endpoints, use a factor
  `1+η y^u`, where u is 0, 1 or 2. The coefficient of y^t in
  the product accounts for expansions with t different unfixed
  endpoints. Multiply that coefficient by
  `binom(M−t,Q−t)/binom(M,Q)`, where M positions remain unfixed
  and Q still have to be selected. The ratio is zero when t>Q.
- The contribution of index i to the weighted moment is
  `(3i+1)·1_(i selected)·2^(# selected indices greater than i)`.
  Condition on including i. Enumerate how many still-unfixed indices
  greater than i are included, with the corresponding two binomial
  coefficients for the indices on either side. If i is unfixed its
  inclusion consumes one slot and removes it from the pool; if it was
  already selected, neither count changes. A fixed-absent index
  contributes zero. This gives a polynomial-sized rational sum.

Fixed rational bases, binomial coefficients up to N=O(w), and all
polynomial coefficients have polynomial bit length; there are only
O(w) bit decisions and O(w) matchings per decision. Thus support
selection is polynomial in w. The exact loss I−G is then computed by
enumerating nonempty subsets of each O_d, deduplicating the resulting
earlier supports V, and summing min(V)+1. This costs
`poly(w)·2^K` bit operations. The cost per recursive step satisfies
this bound and the widths decrease geometrically once they exceed
the fixed base threshold. Therefore at c=7/3 and θ=43/100 the
smaller-side witness can be synthesized deterministically in
`D^(43/100) poly(log(D+2))` bit operations while retaining the
34 state-cost coefficient. This time estimate does not include
outputting the potentially exponentially larger reverse DFA.

## Audit boundary

The main improvement is a mathematical proof. Lean checks the
collision charge, the actual automaton counts and the repair interface.
The final existence statement for dense supports and the derandomization use the elementary
symmetry and concentration arguments above and are not yet Lean
theorems. The result concerns the already defined variable-length
shared-selector family. It is not a solution of the full spectrum or
an improvement of the worst-case maximum. Relevant comparisons are
[Prefix-free languages: Left and right quotient and reversal](https://www.sciencedirect.com/science/article/pii/S0304397515007781)
and [Operational State Complexity of Block Languages](https://arxiv.org/abs/2409.06970).
The concentration tool is [Hoeffding's original inequality](https://doi.org/10.1080/01621459.1963.10500830).
This audit distinguishes the increment from those results, and is not
a claim of global priority.
