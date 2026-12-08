# A gap-free interval in the global binary reversal spectrum

Write sc(L) for the state count of the complete minimal DFA, including the dead state when present, and put H(x)=2(log₂(x+2))²+10log₂(x+2). For every positive integer D there is a nonempty finite binary bifix-free language L with
(sc(L),sc(L^R))=(s,s+D),  s≤H(D).
Both coordinates can subsequently be increased by any common nonnegative integer. In particular, for all sufficiently large n and every integer
ceil(H(n)) ≤ R ≤ floor(2^(sqrt(n/2)−3)),
there is a binary n-state minimal DFA for a finite bifix-free language whose minimal reverse has R states. This interval is a statement about the full binary prefix-free spectrum, not an upper or lower envelope inside one prescribed automaton family. It does not characterize the whole spectrum.

## 1. The bit-query witness

For w≥3 put e_i=0^i 1 0^(w−1−i), 0≤i<w, and
U_w={e_i y : y∈{0,1}^w, y_i=1}.
The language is uniform length, hence bifix-free. A nonempty quotient at depth t accepts only words of length 2w−t. Nonempty quotients on different depths cannot coincide.

In the forward address, at depth j=0,…,w−1, there is the single pending address (the prefix is all zero) and j remembered tests from having already seen the 1. The remembered tests are distinct, since two distinct positions are independently choosable in the data. The pending address differs because its remaining address must contain 1 whereas a remembered state's remaining address is all zero. The width is j+1. In the data, after j=0,…,w−1 bits have been read, there are w−j untested positions and also the unrestricted suffix language if j>0 (choose any previously tested position and put 1 there). Each untested query can be distinguished by the appropriate suffix bit; the unrestricted quotient accepts the all-zero suffix and none of the queries does. Hence sc(U_w)=(w+1)², including the final and dead quotients.

In the reverse, after t<w bits of reversed data, there are 2^t nonempty quotients: the t bits are a mask of tested positions, and the remaining positions can still be set. To separate masks, use a disputed tested position as the address, completing the data arbitrarily. At t=w the all-zero mask is dead and the other 2^w−1 address subsets are distinguishable by individual addresses. After j=1,…,w−1 bits of reverse address, an all-zero prefix permits every nonempty subset of the w−j remaining one-hot addresses; a prefix with one 1 gives the distinct singleton consisting of an all-zero tail. The width is 2^(w−j). Thus sc(U_w^R)=3·2^w−2.

## 2. Multiple zero paddings inside the same word

For each t=2,…,w insert k_t fixed zeros after the address and the first w−t data bits. Inserting fixed bits into common positions of an equi-length language has an exact quotient effect. At any new cut delete the fixed positions to obtain the old cut and compress the prefix and suffix. A prefix with a wrong fixed bit is dead; for all other prefixes, its completions are precisely the injective fixed-bit insertions of the old completions. Every old nonempty quotient appears at every cut compressing to its old depth, and none merges outside that cut because remaining lengths differ. A block of length k_t therefore adds k_t copies of the width at that cut. This holds simultaneously for all blocks and for the reversal (reflect the cut).

At the chosen forward cut the width is t+1 for t<w, and w for t=w. On reversal the width is 2^t for t<w and 2^w−1 at t=w. The difference increment in both cases is
g_t=2^t−t−1.
Hence the base gap Δ₀=3·2^w−2−(w+1)² can be raised by any sum Σ k_t g_t, and the forward cost of each copy is at most t+1 (exactly t when t=w).

## 3. No residual recursion is needed

For D≥32 take w=floor(log₂ D)−2. Then 4·2^w≤D<8·2^w and Δ₀>0: it is 6 at w=3, and its successive increments are 3·2^w−2w−3>0 for all w≥3. Also Δ₀<3·2^w<D. Represent D−Δ₀ greedily in denominations g_w,…,g_2. The remainder is zero since g_2=1.

The leading digit k_w is at most 15: g_w≥2^(w−1), since 2^(w−1)≥w+1 for w≥3 by induction. Each later digit is at most 3: g_3=4g_2, and g_(t+1)=2g_t+t≤4g_t for t≥2. At t≥3 we in fact have g_t>t (base g_3=4 and induct), hence g_(t+1)<3g_t. The nonleading digits for t≥3 are therefore at most 2.

The padded forward count is at most
(w+1)²+15w+9+2Σ_(t=3)^(w−1)(t+1)=2w²+18w−2,
where the sum is empty for w=3. Writing x=w+2, this is 2x²+10x−30, and x≤log₂(D+2), so it is less than H(D).

For 1≤D<32 take k=D−1 and the four words
0·0^k·00, 0·0^k·10, 1·0^k·01, 1·0^k·10.
At k=0 forward widths at the two interior cuts are 2,2, and reverse widths 2,3. Inserting k fixed bits at the indicated boundary repeats width 2 forward and width 3 backward. With initial, final and dead this is exactly (2k+7,3k+8). Thus the gap is D and s=2D+5. For D≤7 use s≤19<2·(3/2)²+10·(3/2)<H(D), since 3²>2³. For 8≤D≤15 use s≤35<2·3²+10·3≤H(D), and for 16≤D≤31 use s≤67<2·4²+10·4≤H(D).

## 4. Common padding and the interval

If L is a nonempty finite bifix-free language, L0^j is still bifix-free. For suffix-freeness cancel the shared trailing zeros. For prefix-freeness two distinct underlying words would otherwise have to be prefix-comparable (if lengths are equal, equality of the padded words implies equality of underlying words). Its nondead old forward quotients Q become Q0^j, with epsilon mapped to 0^j; these are injective by cancellation. The j additional quotients are singleton tails of lengths below j, distinct from the old images. No other quotients arise: an accepted prefix must stop before completing the original word or within its appended tail, and it cannot be of both types because the original language is prefix-free.

In the reverse, write K=L^R. The j prepended-zero states have languages 0^i K for i=1,…,j, with distinct shortest-word lengths. No such quotient equals a nonempty old quotient of K. Otherwise some prefix u of K would have u^−1 K=0^i K, and therefore (u0^i)^−1 K=K. For any w∈K both w and u0^i w would then be in K, violating suffix-freeness. Thus both counts rise by j exactly. Reversing the witness before common padding exchanges its two complexities.

If R≥n and R≠n, put D=R−n. For n≥18, D+2≤R and log₂(R)≤sqrt(n/2)−3, so H(D)≤2(sqrt(n/2)−3)²+10(sqrt(n/2)−3)=n−2sqrt(n/2)−12<n. Pad the gap witness until its first count is n. If R<n, put D=n−R and flip the witness. Our lower bound on R implies R≥H(D), so common padding can raise its smaller (now reverse) count to R and its larger count to n. At R=n a singleton of length n−2 realizes both counts. All constructions use only the two original letters.

The finite witnesses can be described by polynomial-size transition tables: the forward quotient classes are the counted address, query and unrestricted modes plus the inserted fixed-bit paths. This avoids writing exponentially many words. The inverse transition language is the ordinary DFA reversal, not a relaxed subset system.

## Scope and antecedents

[Jirásek et al.](https://doi.org/10.1016/j.tcs.2015.08.031) study the worst-case reversal on binary prefix-free languages. [Brzozowski, Jirásková, and Li](https://arxiv.org/abs/1006.4843) give state-complexity bounds for bifix-free languages and related classes. These are different questions from the all-integer interval here. The construction uses standard quotient counting and fixed-position insertion; no priority claim is made beyond these comparisons. Lean covers the bounded-digit arithmetic (see the accompanying source); the quotient calculations and the global interval are paper proofs, not yet end-to-end Lean.

## Reproduction

Run `python3 bifix_interval.py` from this directory for the direct-state-table regression (1,000 gaps). The $O(\log^2 D)$ witness emitter visits state modes without expanding accepted words. The exponential reverse-subset exploration is confined to the regression. The Lean files target Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. `BifixGapArithmetic.lean` verifies the integer greedy digit existence/cost and the leading bound; `BifixPaddingResiduals.lean` verifies the exact forward-prefix residual decomposition, noncollision of the shifted languages with the old quotients, injectivity of distinct prefix shifts, and cancellation on the right. Both were compiled and run through leanchecker (no sorry or custom axioms). The per-depth query widths and global state-complexity theorem have not been formalized end to end.
