# A tighter global interval and the block-language reversal ceiling

Let `sc` count states of complete minimal binary DFAs, and let `B(n)` be the largest `sc(L^R)` for a nonempty language L of words all of one length, with `sc(L)=n`. Two results:

1. For all sufficiently large n, every integer R in
   `ceil(h(n)) ≤ R ≤ floor(2^(sqrt(n)−9))`, with
   `h(x)=(log₂(x+2))²+18 log₂(x+2)`,
   is the reversal size of some such block language of exact source size n. All these witnesses are binary and bifix-free. This improves the earlier endpoint 2^(sqrt(n/2)−3).
2. `B(n)=Θ(2^sqrt(2n))`. In fact the upper bound below is 16·2^ceil(sqrt(2(n−1)))+1, and an explicit family gives a matching lower bound up to an absolute multiplicative constant. A construction based on uniform word length cannot turn the upper endpoint into 2^(c n), regardless of how the bits are encoded.

The first assertion yields a genuine interval in the global binary prefix-free reversal spectrum. The second concerns the equal-length subfamily; it does not exclude those sizes for variable-length languages.

## 1. Binary addresses and an exact two-sided count

For w≥3 put k=ceil(log₂ w). For 0≤i<w let b_i be the k-bit most-significant-first representation of i (including initial zeros). The language consists of b_i^R y, with y a w-bit word and y_i=1 (indices start at zero). Write s(w) and r(w) for its original and reversed state counts. They are
[
s(w)=\frac{w(w+1)}2+w+2^k,
\qquad
r(w)=2^{w+1}+\sum_{a=1}^{k-1}(2^{2^a}-1).
]

Forward, at each address depth j<k all 2^j binary prefixes occur, since the low j address bits range over every residue modulo 2^j. Two different prefixes give disjoint possible address indices. To distinguish them, take a completion valid from the first prefix with index i, followed by the data mask supported solely on i. The second prefix cannot accept that continuation. The address widths sum to 2^k−1. The forward data widths are as in the unary-address gadget: w untested queries when no data bit has been read, then w−j untested queries plus an unrestricted suffix after j∈[1,w−1]. Different nonempty depths have different residual lengths. Add the final and dead states.

Backward, every partial data mask at depth t<w is nonempty and distinct; at t=w there are 2^w−1 nonempty masks, all distinguished by their associated address. After j∈[1,k−1] bits of the most-significant-first address, each fixed prefix produces only subsets of the length-(k−j) suffix words. The prefix 0^j realizes *all* nonempty such subsets: all integers below 2^(k−j) are less than w and share that prefix, and their bits can independently be set in the data mask. The width is therefore exactly 2^(2^(k−j))−1, with no additional quotients from other prefixes. Add final and dead.

The difference Δ=r(w)−s(w) is positive and less than 3·2^w. For positivity, 2^k<2w, so s(w)≤w(w+1)/2+3w, which is less than 2^(w+1): this holds at w=3 and successive increments on the right are 2^(w+1)>w+4. For the upper bound on r(w), the exponents 2^a (1≤a<k) are distinct and all below w, so their powers of two sum to less than 2^w.

## 2. Amortize the cost of a digit 2

For a prescribed D≥32 choose w=floor(log₂ D)−2, so 4·2^w≤D<8·2^w. Apply the common fixed-position zero insertions from the earlier construction to the data cuts. Their gains are still g_t=2^t−t−1 (2≤t≤w), because only the address encoding changed and distinct queries are still distinguishable. Starting from D−Δ, take greedy digits from t=w down to 2. As before, g_2=1, the leading digit is at most 15, any nonleading digit at t≥3 is at most 2, and the last digit is at most 3.

The new charge is that two nonleading occurrences of digit 2 cannot be close. If the digit at t≥3 is 2, then its new remainder is less than t, since the old remainder is less than g_(t+1)=2g_t+t. If a later digit 2 occurs at t'≥3, then 2g_(t') is at most that remainder. Since g_(t')>t', we get 2t'<t. Hence the sum of the indices of all such occurrences is less than 2w, and their extra forward cost (t+1 at index t) is at most 3w, using t+1≤3t/2.

Now charge every nonleading place one baseline copy, the digit-2 overhead above, at most two extra copies at t=2 (cost ≤6), and the leading cost ≤15w. The exact source count after padding is at most
[
\frac{w(w+1)}2+3w + 15w
  +\sum_{t=2}^{w-1}(t+1)+3w+6
= w^2+22w+3.
]
Taking x=w+2 yields x²+18x−37≤h(D). For 1≤D<32 the old four-word gadget costs 2D+5≤h(D), by splitting D into [1,7], [8,15], [16,31] and using log₂(D+2)>3/2, ≥3, ≥4, respectively.

Swapping by reversal and then applying common padding realizes the asserted interval, precisely as in the preceding proof: when R<n, R≥h(n)≥h(n−R); when R>n, D+2≤R and h(D)≤(sqrt(n)−9)²+18(sqrt(n)−9)=n−81. The singleton covers R=n. Common padding does not change the equal-length property.

## 3. A charge for *every* high reverse layer

For L⊆{0,1}^ell nonempty, let q_i be the number of nonempty forward quotients after length i, and r_j the corresponding reversed counts. Within each orientation the only common state between different levels can be dead, so N=n−1=Σ q_i. In particular ell+1≤N. Every reverse quotient at depth j comes from a subset of the original layer at i=ell−j: a state can accept a word of length j only if it is in that layer. Thus r_j≤2^q_(ell−j); also r_(j+1)≤2r_j, since the destinations of the r_j nonempty quotients by two letters include all nonempty successors.

Take h≥1 and let K_h count the indices j with r_j≥2^h. If K_h>0 and j_0 is their first index, then j_0≥h (as r_0=1). At the h−1 preceding indices j_0−t, 1≤t<h, the doubling inequality gives r_(j_0−t)≥2^(h−t). Their corresponding original layer widths charge at least 1+⋯+(h−1). These indices are disjoint from the K_h high ones, each of which costs at least h. We have proved
[
\frac{h(h-1)}2+h K_h\le N\quad\text{whenever }K_h>0.
]
This avoids multiplying a single maximum width by the full word length.

Let b=ceil(sqrt(2N)). No occupied height h is greater than b, by the displayed inequality even when K_h=1. For b/2≤h≤b, it gives K_h≤(3/2)(b−h)+1/2 (and that inequality also holds if K_h=0). Group widths of height h into [2^h,2^(h+1)). The total of the high widths is bounded by
[
2^{b+1}\sum_{u=0}^{\infty}(3u/2+1/2)2^{-u}=8\cdot 2^b.
]
The remaining widths have height <b/2, so they sum to at most N·2^ceil(b/2)≤8·2^b. For the last inequality, N≤b²/2 and b²≤16·2^floor(b/2): check b=1 through 6; for b≥5, increasing b by two increases its square by a factor less than two. Adding the dead state yields the stated bound. This proves the upper for every binary uniform-length language, not just the witness family.

For the matching lower, let w=floor(sqrt(2n))−4 for large n. Section 1 gives s(w)≤w²/2+7w/2≤n, and r(w)≥2^(w+1). Common padding raises source count to exactly n without decreasing r. Thus B(n)≥2^(sqrt(2n)−4). The floor/ceiling changes affect only absolute multiplicative constants.

## 4. Literature and audit boundary

[Duarte, Moreira, Prigioniero and Reis, Operational State Complexity of Block Languages, §3.1](https://cgi.cse.unsw.edu.au/~eptcs/paper.cgi?NCMA2024.5.pdf) already obtain the reversal order 2^Θ(√n). Their upper uses the general determinization theorem of [Karhumäki and Okhotin](https://doi.org/10.1007/978-3-319-13350-8_6). We do not claim that order as new. The statements here are the explicit constant-factor bound around 2^√(2n), via a count of all high layers, and the larger gap-free interval via amortized digits. The literature comparison does not establish priority for the refinements.

The proof never traverses the set of automata. The Python checker constructs individual small reverse graphs to audit the exact quotient formula only. The Lean files attached to this study check specified arithmetic and finite counting lemmas; the end-to-end state-complexity theorems remain hand proofs.

## Reproduction

`BlockReverseCharges.lean` checks the gap between nonleading twos, the geometric sum of their indices, and the disjoint tall-layer/ramp accounting, including selection of the first tall layer from the doubling and powerset bounds. It was compiled with Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 and replayed by leanchecker; no sorry or added axioms. The passage from real DFA layers to the abstract width assumptions and the final real-valued estimates are in the proof above, not yet end-to-end Lean.

Run `python3 bifix_binary_address.py` alongside `bifix_interval.py` (the previous study). The 1,500 padded gap cases and ten unpadded cases matched independent direct reverse subset counts.
