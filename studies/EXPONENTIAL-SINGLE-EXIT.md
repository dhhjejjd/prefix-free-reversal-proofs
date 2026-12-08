# An exponential single-exit window for binary prefix-free reversal

Let $n$ be the number of states of a minimal complete binary DFA accepting a nonempty prefix-free language, $R$ the number for its reverse, $k=n-2$, and $M=1+2^k-R$. The two noncore states are the unique final state and the absorbing dead state. An **exit** is a transition from a core state to either noncore state.

**Kernel-checked theorem.** If $n\ge6$ and $M<2^{\lfloor n/3\rfloor-1}$, one letter is a permutation of the core and the other has just one exit, to the final state. If the exit is on a permutation cycle of length $L$, then $L\ge2$ and $2^{k-L}\le M$.

**Stronger paper bound.** For all sufficiently large $n$, the same conclusion holds under $M<2^{\lceil k/2\rceil-1}$. Both are bounds on the additive deficit, not on the reverse complexity itself. Neither asserts that mergers in this exponential window obey the classification known for a linear window.

## 1. Exit pairs and the first-step exception

Suppose $p$ is the action of one letter on the core and $b$ is the other letter. Take any two distinct exit rows $x,y$ of $b$. On every noninitial core board, the reverse action of $b$ writes zero at both rows: before that action neither the final state nor the dead state belongs to the board. After the **last ordinary** $b$, the word only rotates. Therefore the zero set of its target contains one of the pairs $\{p^ix,p^iy\}$, $i\in\mathbb Z$. The pair need not be the whole zero set.

Construct the undirected graph $G$ on the core with these pairs as edges. Independent zero sets cannot follow the last ordinary $b$. Among the two one-letter seeds, the all-zero board has the entire core as its zero set, so is not independent. The only possible exception is the orbit of the $b$-seed. Independence is invariant under $p$, so either the entire seed orbit lies in the independent family or none of it does. Conversely the whole seed orbit is reachable by a first $b$ and nonnegative rotation, because $p$ has finite order. Thus, **exactly within the independent family**, the number of missing boards is
$$
 I(G)-\mathbf1_{\{\text{the seed's zero set is independent}\}}\,
       |\operatorname{Orb}_p(\text{seed})|.
$$
There may be further missing boards outside this family. The formula is not an expression for the full deficit.

The following elementary argument avoids estimating the size of the seed orbit. Given any independent set $U\ne\varnothing$, distinguish a vertex $v\in U$. Use every subset of $U\setminus\{v\}$, adding $v$ if needed to make the zero count have parity opposite to that of the seed. These $2^{|U|-1}$ zero sets are independent and missing; the subset used is recovered by deleting $v$.

## 2. Two ways to count

**Different cycles.** Delete the shorter cycle; the remaining vertices form an independent set of size at least $\lceil k/2\rceil$. The parity construction gives $M\ge2^{\lceil k/2\rceil-1}$. More precisely, for cycle lengths $c,d$ and $g=\gcd(c,d)$ the graph consists of $g$ copies of $K_{c/g,d/g}$ plus isolates. Index the cycles from $x,y$; CRT gives an edge exactly for equal index residues modulo $g$. Thus $I(G)=2^{k-c-d}(2^{c/g}+2^{d/g}-1)^g$: an independent set in a complete bipartite component stays on one side, and the empty set counts only once.

**Same cycle.** Write $y=p^j x$, $1\le j<c$, where $c$ is the cycle length and $q=p^j$. The graph is contained in the nonloop edges of $q$ on the full core. A maximal independent set for those edges covers all vertices by itself and its two translates $q(U),q^{-1}(U)$, for otherwise an uncovered vertex could be inserted. Thus $|U|\ge\lceil k/3\rceil=\lfloor n/3\rfloor$. This proves the kernel-checked threshold using parity.

For the sharper paper count, put $g=\gcd(c,j)$ and $m=c/g$. The actual graph consists of $g$ cycles of length $m$ and $k-c$ isolates; when $m=2$ use a single undirected edge in place of a two-cycle. This follows by traversing the additive $j$-orbits modulo $c$. Hence $I(G)=2^{k-c}\lambda_m^g$, with $\lambda_2=3,\lambda_3=4$ and $\lambda_m=\lambda_{m-1}+\lambda_{m-2}$ for $m\ge4$. To see the recurrence, the number $P_t$ of independent sets of a $t$-vertex path satisfies $P_0=1,P_1=2,P_t=P_{t-1}+P_{t-2}$, by whether an endpoint is chosen. Splitting a cycle at a distinguished vertex gives $P_{m-1}+P_{m-3}$ for $m\ge3$, which gives $\lambda_4=7$ and the recurrence thereafter. Write $\alpha=4^{1/3}$; $3\ge\alpha^2,\ 4=\alpha^3,\ 1+\alpha\ge\alpha^2$ (for the last inequality use $1<\alpha<8/5$). Induction gives $\lambda_m\ge\alpha^m$ and $I(G)\ge2^{2k/3}$.

If a permutation has $t$ distinct cycle lengths, then $t(t+1)/2\le k$. Its order is the lcm of these lengths and is at most their product, hence at most $k^{\sqrt{2k}}$. The missing count is therefore at least $2^{2k/3}-k^{\sqrt{2k}}$. As $\sqrt{2k}\log_2 k=o(k)$, this exceeds $2^{\lceil k/2\rceil-1}$ for all sufficiently large $k$. Neither count assumes that the pair comprises all exits.

## 3. From any minimal DFA to a long cycle

If both letters fail to permute the core, a normal reverse image for each letter has either a forced zero or an equality of two distinct coordinates. Choose one such constraint per letter. Their violations overlap in at least $2^{k-2}$ boards: the equations over $\mathbb F_2$ for violations have right-hand side 1 and are either identical or linearly independent. At most the two one-letter seeds can enter the overlap. Thus $M\ge2^{k-2}-2$, which is at least the kernel-checked threshold for $k\ge4$, and beats the sharper threshold for all sufficiently large $k$. Both letters cannot permute the core, since the final state is accessible and, when the core is nonempty, the initial state lies there. There is therefore a permutation letter. The pair bound excludes two exits; accessibility implies that the unique exit goes to the final state.

The last ordinary gate requires a zero somewhere on the exit cycle. The first-step seed and its orbit have at most one occupied coordinate. If the exit cycle were a fixed point, at least $2^{k-1}-1$ boards would be missing, outside both windows. With $L\ge2$, every board full on the exit cycle is missing, giving $2^{k-L}\le M$. In particular $L\ge k-\lfloor\log_2 M\rfloor$.

## Verification and scope

**ExitPairShadow.lean** connects the first-step parity correction, distinct-cycle bound, uniform exponential threshold, original and reversed residual counts, and long exit-cycle conclusion to actual DFA semantics. No search through automata enters the verification. The exact graph products and improved asymptotic estimate for a pair on the same cycle in §2 are paper proofs, not claimed as Lean theorems.

The standard state-complexity context is [Jirásek et al.](https://doi.org/10.1016/j.tcs.2015.08.031); the classical path/cycle independent-set counts are not new (see [A graph theoretic encoding of Lucas sequences](https://arxiv.org/abs/1501.00061)). The contribution relative to the prior polynomial exit-pair bound is the exponential exclusion, with the first-step exception treated separately. This is not a priority claim for the whole literature.
