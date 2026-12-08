# A guarded binary selector gives coefficient 19.2

For every positive gap D there is a binary bifix-free language with
minimum complete DFA pair (s,s+D) and
\[
s\le 19.2\log_2(D+2)+B.
\]
The resulting contiguous band at exact n has a right endpoint of order
2^(n/19.2), up to a fixed factor. This improves the previous one-bit
code's coefficient 24. It is a different binary construction, not a
change in how that code's partial prefixes are counted.

## The language and forward count

Write L=max T, w=|T|, and rank(t) for the zero-based rank in increasing
order. Take words
\[
11110;0^t,1,0^j,11;operatorname{enc}(x1y);111 ,
qquad tin T,quad |x|=operatorname{rank}(t)+j<w ,
\]
where enc(0)=00 and enc(1)=01, and x,y are binary words. Reading from
the left, the opening guard is fixed, the two unary runs are parsed
using their terminators, and each data token begins with zero. The
first one at a data-token boundary can only be the beginning of the
fixed three-one trailer. The final state sends both inputs to the
dead state, so no accepting word is a proper prefix of another.

The language is suffix-free because 11110 occurs only as the opening
guard. The unary separator and the middle marker together give at
most three ones when the second unary run is empty. Internally the
data tokens have no two consecutive ones. At the right end there may
be three or four consecutive ones, but they are not followed by zero.
The guard itself ends in zero, so no run can cross it into the unary
section. This rules out every proper suffix relation.

The forward DFA has five guard-progress states, L+1 selector states,
w address states, w halfway-through-marker states, w countdown
states and the data tail, w+1 halfway-through-data states, and four
trailer/final/dead states. All are reached: the selector chain is
reached from the guard on zeros; the selected ranks reach every
address; the marker reaches every countdown; and the intended
data/trailer transitions reach the remaining states.

To prove distinguishability, call the maximal final run of ones the
terminal run. All infinite right languages here have words ending in
that run. In a right language, count a run as preterminal only if
it does not belong to that final run.

- Every address word has precisely one preterminal run of at least
  two ones, of length two. Every selector has a word with a
  preterminal run of length three (take the next selected position
  and choose j=0). No data, half-data or half-marker word has a
  preterminal run of two ones.
- The maximum leading zero lengths among addresses and selectors
  are respectively w−1−i and L−t, attained by continuing to the last
  allowed address or selector. These separate each family.
- With at least two guard ones left, guard completions have two
  preterminal runs of length at least two. Their initial ones-run
  lengths differ. With precisely one guard one left every word
  starts with 10. No selector has that property: it either cannot
  start with one, or has a word beginning 111 by taking j=0.
  Every address permits an 11 start. The guard state with zero
  guard ones left permits L+1 initially read zeros, more than any
  selector or address. All guard states still have a preterminal
  run of length at least two in some word, separating them from
  data and the half-marker.
- The full data countdown and data tail quotients have odd-length
  completions, and the half-marker and half-data states have
  even-length completions. The shortest accepting lengths from
  countdown i and from the data tail are 2(i+1)+3 and 3.
  The two immediate derivatives of the even-length states are
  (C_(i−1),C_(i−1)) for i>0, (dead,tail) for the zero countdown
  half-state, (tail,tail) for the half-tail, and (dead,C_i) for
  the half-marker at i. All are distinct using the full-pair counts.
- All the classes above have infinite right languages because the
  trailing data can be extended. The four remaining residuals
  are the distinct finite languages {11}, {1}, {ε}, ∅.

Thus the forward minimum really is (L+4w+12).

## Reverse count

The first three bits read in reverse are 111. The reverse data
tokens are 00 and 10, and the query marker is 11. The fixed initial
trailer leaves a zero data mask. Reading data tokens shifts their flags
into the mask; every width-w mask is reachable. Distinct masks
differ at a flag j and are distinguished by completing the query
with j unary zeros and the selector of rank zero.

Between full data tokens there are two types of half states.
A leading zero must be followed by zero and then the shifted mask
with newest flag zero. There are 2^(w−1) distinct such continuations.
After a leading one the two branches are zero to a data mask with
newest flag one, and one to the query state for the old mask.
This gives 2^w distinct half states because their query residuals
uniquely recover the original mask, with the empty query reserved
for zero. An empty query branch can overlap a first-zero half only
if their forced-zero successors agree, which they cannot: the
newest flags are different. Full data completions have an even
number of zeros before their first one; half states have a
completion with an odd number. This separates the full and partial
data phases.

A nonzero query denotes precisely the test words
`0^j 1 0^(t+1)1111` for which flag rank(t)+j is set and within width.
It is distinct for each nonzero mask by selectors of rank zero.
Reading the query separator transfers an arbitrary flag subset to
the selector set T+1. Further zeros shift that subset down, dropping
negative indices. Thus the unary residuals are exactly the G(T+1)
distinct nonempty supports, interpreted as languages consisting of
a run of zeros followed by 1111. A query word has an isolated one
before a nonempty zero run, which unary words do not. Data and
half-data states each admit a word with a preterminal 11: first
complete any partial token, then write flags and use the query
marker. No query or unary word has a preterminal 11.

The initial states before all three fixed ones are read have only
one-starting words. Each data or half-data state admits a zero-start
word via its available data completion. Each initial state also
admits a preterminal 11, unlike query or unary states. The three
initial states differ by their maximum leading ones lengths since
the zero data mask admits exactly one leading one at most: a data
10 followed by a suitable completion is possible, but the immediate
11 query is empty. Finally the suffixes of 1111 after one or more
ones have the four distinct languages {111}, {11}, {1}, {ε}; the
dead state is separate. Every nonempty query or unary word has
length at least four, so they cannot collide with these terminal
states even though both families are finite.

Adding the populations gives
\[
r(T)=7\cdot2^{w-1}+G(T+1)+7 .
\]

## Gap repair and constants

Use the previously proved dense-support and sharp-collision bounds
at density c>1 and overlap cap below θw, where θ>1/c. In the ideal
gap substitute I(T+1) for G(T+1). A common translation contributes
2^w−2 to the gap because the source count increases by one. Bit
perturbations contribute 2,4,…,2^(w−1), so the usual width band
[A·2^w,A·2^(w+1)) admits alignment up to a remainder of 0 or 1.
A is a fixed constant: the ideal baseline is O_c(2^w) by the mass
bound, and is nonnegative since I(T+1)≥L+2. The overlap cap is
unchanged by translation of T to T+1. Consequently the error is
at most 1+(L+1)(L+2)(2^floor(θw)−1). The source cost is
(3c+4)w+O_c(1), and inducible coefficients satisfy
C>(3c+4)/(1−θ). At c=5/2, θ=4001/10000, and C=96/5=19.2, the
leading budget is 11.5+19.2·0.4001=19.18192<19.2. The theoretical
infimum over this parameterization is 10+2√21; no claim of attaining
the infimum or making it optimal is intended. Exact-n padding and
the finite initial range are handled by the earlier repair theorems.
The same deterministic selection and actual-overlap enumeration
give synthesis in D^(4001/10000) poly(log(D+2)) time before
outputting the potentially much larger reverse DFA.

The proof is mathematical. The independent executable regression
constructs the raw binary DFA and checks the counts on small finite
selector sets; it is not used in the proof. The accompanying Lean table verifies prefix-freeness and access to
every displayed source state. The source and reverse counts,
suffix-freeness, and the resulting coefficient-19.2 interval are not
yet end-to-end Lean theorems.
