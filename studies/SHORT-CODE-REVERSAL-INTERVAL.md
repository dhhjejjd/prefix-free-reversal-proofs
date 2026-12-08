# A one-bit selector code gives coefficient 24

The shared-selector family admits an encoding that does not double the
cost of traversing a selector position. For every positive integer D,
there is a binary bifix-free language with minimum DFA pair (s,s+D)
and
\[
s\le 24\log_2(D+2)+B
\]
for an absolute constant B. The exact-n reversal spectrum therefore
contains the whole integer interval from
`ceil(24 log₂(n+2)+B)` through `floor(2^((n−B)/24))−2`
for sufficiently large n. Any coefficient strictly larger than
13+2√30 works by varying the density. These results do not settle the
numerical spectrum outside the exhibited interval.

## 1. The code and the residual counting rule

Keep the same shared-selector language over four letters A,B,D,H:
H B^t D A^j H x B y H, with t in the selector set T, the address
rank(t)+j below w=|T|, and |x|=rank(t)+j. The binary codes are
\[
 A=101,\qquad B=0,\qquad D=11,\qquad H=1001.
\]
They are prefix-free, suffix-free and palindromic. Since the code is
bifix-free, full encoded word comparisons preserve both prefix and
suffix comparisons of the original letter strings. Reversal commutes
with encoding because the codewords are palindromes.

Here is the reason neither codeword-boundary states nor partially read
codewords get undercounted. At any partial codeword prefix p, the
right language is the union of the languages
`s·enc(R_a)` over codewords `code(a)=p s`. Here R_a is the successor
right language and s is the remaining nonempty suffix of that codeword.
Boundary right languages use the empty suffix. These channels are
disjoint, even across distinct partial prefixes: if
`s enc(u)=t enc(v)`, decode complete codewords from the right.
The shorter of enc(u),enc(v) must be a suffix of the longer;
suffix-free decoding then expresses the excess as whole codewords.
A nonempty excess forces a whole codeword at the right end of one of
s,t. Neither the empty suffix nor a proper suffix of a codeword can
end in a full codeword. Thus the excess is empty, u=v and s=t.
A nonempty channel is therefore specified exactly by its suffix and
its nonempty successor right language. The all-empty list is the dead
language. Within a family or between families, equality means equality
of these channel-to-successor maps. The actual prefix trie has partial
prefixes 1,10,100 and the singleton letter B has none.

## 2. Forward count

Write S_i for the selector chain, A_i for the shared address states,
X_i for the countdown states, Y for the data tail and F for the final
state. Before encoding, the states are accessible and pairwise
distinguishable, with L+2w+5 boundary quotients (including the dead
state), where L=max T. This is the same four-letter table as in the
previous shared-selector proof. Its long-letter transitions are:

- Start: H→S_0. Selector ranks in T: D→every A_i.
- Address i: H→X_i; A→A_(i+1) unless i is last.
- Countdown i>0: A→X_(i−1). The zero countdown has no long transition.
- Tail: A→Y and H→F.

The table below counts **new** channel maps in the order displayed,
omitting dead maps. It cross-checks maps from different trie layers,
rather than relying on a fixed-word-length invariant.

| Partial prefix | Suffix channels | New maps |
| --- | --- | ---: |
| 1 | 01 from A, 1 from D, 001 from H | 3w+1 |
| 10 | 1 from A, 01 from H | 2w+1 |
| 100 | 1 from H | 3 |

At prefix 1, the D-only targets are the w address states; the A-only
targets are the w−1 countdown states below the last. There are w address
maps with an H successor, the starting H map, and the tail map.
At prefix 10 the starting map, w address maps, w−1 A-only countdown
maps and the tail map are distinct. A two-channel map at 10 with
both channels occupied has an A target in channel 1, whereas channel
1 is occupied only in the D-only maps at prefix 1. Among single-channel
maps, the countdown targets at 10 on channel 1 differ from the
address targets at 1; the H-only targets at 10 on channel 01 are
S_0 and X_(w−1), different from the A-only countdown targets at 1.
At prefix 100, the H-successors X_0,…,X_(w−2) have already occurred
as A-only maps at 10. The new maps are S_0, X_(w−1) and F. At w=1
all indexed empty ranges contribute zero. The forward count is
[
s(T)=L+7w+10.
]

## 3. Reverse count

Use the previous exact reverse phases. At boundaries there are all
2^w data masks, all 2^w−1 nonempty queries, G(T) nonempty shifted unary
supports, and initial, accepting and dead quotients. These states
are distinguishable in the four-letter machine and stay so at binary
boundaries by injectivity of the code. Denote a data mask by M and
its query by Q(M); Q(0) is dead. The reverse transitions used in the
count are:

- initial: H to the zero data mask;
- data: A shifts in 0, H goes to Q(M), D is dead;
- nonempty query: A advances (drops the lowest-indexed flag and
  fills the highest with zero), D goes to the selector subset given
  by the flags, H is dead;
- unary support: H finishes if zero is present; both A,D are dead.

The A-successors of data form an even slice of size 2^(w−1),
including zero. The nonempty A-successors of queries form a different
slice of size 2^(w−1)−1. The D-successors of nonempty queries run
through 2^w−1 distinct nonempty original selector subsets. A unary
support containing zero exists by shifting any one selected point
to zero. Because the code is palindromic, the same trie is used
on reversal.

| Partial prefix | New maps |
| --- | ---: |
| 1 | 2^(w+1)+1 |
| 10 | 3·2^(w−1) |
| 100 | 2^(w−1)+1 |

At 1 the four rows of reverse transitions give 1, 2^w, 2^w−1, 1
maps: query D-successors are all different, and data H-successors
distinguish all data masks even when their A-successors agree.
At 10 one gets the initial H transition, all 2^w data maps, the
2^(w−1)−1 nonempty advanced queries and the H finishing map.
The only repeat from prefix 1 is the zero data state on channel 01:
it arose from A at that prefix and arises from H (at initial) here.
In the two-channel maps, the target on channel 1 at prefix 1 is
a unary subset (from D); at prefix 10 it is a data mask (from A).
The remaining single-channel cases cannot coincide: the channel 1
unary targets from D differ from data or advanced queries, and
the channel 01 finish target differs from a data target.

At 100 the H-successors are zero data, every nonempty query, and
finish. This repeats just the zero data state and all
2^(w−1)−1 nonempty advanced queries from the A-only maps at 10;
no D-only unary target can repeat. The sum with the boundary count is
[
r(T)=12cdot2^{w-1}+G(T)+4.
]

## 4. Exact gap and exponent

Take a fixed real density parameter c>1 and θ strictly between 1/c
and 1. The preceding sharp overlap theorem constructs a base w-set
in [0,ceil(cw)) with overlap cap floor(θw) and weighted placement
count I(3S)=O_c(2^w). Tripling and applying bit perturbations and a
common offset preserves the cap. In the present encoding the
ideal gap is `12·2^(w−1)+I(T)+4−s(T)`. A unit increase in common
offset changes I by 2^w−1 and changes s by one, so the gap step is
Q=2^w−2. With last perturbation bit fixed to zero, the individual
increments are 2,4,…,2^(w−1), covering every even number in [0,Q].
The nonnegative baseline is O_c(2^w) (since I≥L+1 and
12·2^(w−1)≥7w+5 for w≥1). As in the previous alignment, choose
a fixed A making the baseline ≤A·2^w, use widths
`A·2^w ≤ D < A·2^(w+1)`, and obtain a nonnegative offset
bounded by 4A and remainder u∈{0,1}. Widths w<2 go into the fixed base.

The actual gap is D−E, with `E=u+I−G≤1+L(L+1)(2^K−1)`.
Here L≤3cw+O_c(1), so the source cost is (3c+7)w+O_c(1).
Strict logarithmic contraction and tagged composition prove any
coefficient C>(3c+7)/(1−θ). Set c=17/6 and θ=353/1000 to get
`15.5+24·(353/1000)=23.972<24`. The infimum over densities when
θ approaches 1/c is
\[
\inf_{c>1}rac{3c+7}{1-1/c}=13+2\sqrt{30}.
\]
As before, the constant term is charged once along the repair path,
and the small base gaps are covered by the (7,8) tagged witness.
For an exact original size, flip when needed and use common padding.
The deterministic support selector and collision-union algorithm
apply without change; with θ=353/1000 the smaller witness is synthesized
in `D^(353/1000) poly(log(D+2))` bit operations. This excludes output
of the larger reverse DFA.

## Verification boundary

The count tables and interval application above are mathematical proofs.
The Lean modules prove the exact residual decomposition, disjoint-channel
parsing, gap alignment, and the explicit forward minimum L+7w+10.
In particular the forward theorem covers overlaps between partial-code
quotients of different parsing depths.
The complete coefficient-34 result remains separately verified in Lean;
the new coefficient-24 reverse count and interval are not yet
end-to-end Lean theorems. The Python reference constructs an actual
encoded automaton, minimizes it and does independent small reverse
subset checks. Those tests neither discover nor replace the general
proof.
