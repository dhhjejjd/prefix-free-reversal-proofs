# Crossing mergers: exponential exclusions and an exact phase-dependent count

Use the complete binary prefix-free model of [the single-exit theorem](EXPONENTIAL-SINGLE-EXIT.md). Write $k=n-2$, $M=1+2^k-R$, $P$ for the unique exit cycle, $L=|P|$, and $r=k-L$. A crossing merger means a long row $x\in P$ and a short row $y\notin P$ have the same image under the exit letter. This refers to the two **rows**, not the position of their common image.

**Kernel-checked.** If $n\ge6$ and $M<2^{\lfloor k/4\rfloor}$, there is one core permutation and a unique exit to the final state, and no crossing merger. More quantitatively, once the single-exit normal form holds, a crossing merger with $L\ge3$ and short cycle length $d$ forces
$$
 M\ \ge\ 2^{\,\lceil L/3\rceil+r-d}.
$$
The exponent contains all the freely specifiable coordinates outside the two involved cycles.

**Sharper paper result.** For sufficiently large $n$, the same structural exclusion holds under $M<2^{2k/5}$. The paper argument also evaluates the entire obstruction from the chosen crossing pair by a product of two-by-two transfer matrices. The full reversal deficit can be greater than this count.

## 1. Independent cube with no seed correction

Index $P$ from the exit row and write $s\ne0$ for the offset of $x$; $s\ne0$ since a merger involving the unique exit would supply another exit. Index the short cycle $Y$ from $y$ and let $|Y|=d$. Set all bits on $Y$ to zero and allow arbitrary bits on the $r-d$ remaining short points. Choose the long zeros to be any independent set of the undirected graph with edges $\{i,i+s\}$ on $\mathbb Z/L$.

If an aligned ordinary reverse gate could emit the target, some long zero $i$ would be the exit and the bits on $i+s$ and on a rotation of $y$ would have to agree. The first is one, by independence, and the latter is zero. If the long zero set is empty then there is no place for the exit. In either case the gate cannot emit the target. All these targets have at least $\lceil L/2\rceil\ge2$ ones on $P$: an independent set and its $s$-translate are disjoint and have equal size. Thus neither the all-zero mask nor an orbit of the one-point seed can reach any of these targets.

A largest independent set $U$ in this graph has $|U|\ge\lceil L/3\rceil$. Indeed $U$ and its two translates by $s$ and $-s$ cover the circle, since otherwise a point can be added. All $2^{|U|}$ subsets are independent, and choices on $r-d$ short coordinates are recovered separately from the output. This proves the displayed bound; **CrossMergeShadow.lean** formalizes this product injection. If $M<2^{\lfloor k/4\rfloor}$, the prior single-exit theorem applies, the baseline $2^r\le M$ gives $r<\lfloor k/4\rfloor$, and hence $L\ge3$ and $\lceil L/3\rceil\ge\lfloor k/4\rfloor$. A crossing merger contradicts the budget.

The step graph itself is a disjoint union of cycles; use an edge when a step has order two. As in the single-exit note, the number of its independent sets is at least $2^{2L/3}$. The sharper bound is thus $M\ge2^{2L/3+r-d}$. Together with $M\ge2^r$, this gives $M\ge2^{\max(r,2L/3)}\ge2^{2k/5}$: either $r\ge2k/5$ or $L>3k/5$. The earlier asymptotic half-exponent theorem supplies the single-exit hypothesis throughout this smaller window for sufficiently large $k$.

## 2. Exact crossing-pair obstruction, with short phases retained

Here the short cycle need not be constantly zero. Let $g=\gcd(L,d)$. A rotation that lines up the exit with long point $i$ aligns $y$ with exactly the short points of residue $i\bmod g$: possible exponents satisfy the simultaneous congruences modulo $L$ and $d$, which have a solution precisely when the residues match. This statement uses the actual synchronous rotation; no independent phase choice is assumed.

For each short residue $c\in\{0,\ldots,g-1\}$ the bits in its residue class have type $t_c\in\{0,1,*\}$, indicating all zero, all one, or mixed. A long configuration avoids all alignments satisfying this exit and merger constraint iff the following local condition holds at every long point with zero bit:

- Type $0$ at $i\bmod g$: the point $i+s$ must have bit one.
- Type $1$: the point $i+s$ must have bit zero.
- Type $*$: the long point $i$ cannot have bit zero, since either value at $i+s$ would match some compatible short phase.

Conditions are vacuous at long points with bit one. To count them, use the hole indicator $z_i\in\{0,1\}$ (one denotes a zero bit). In the matrices below the row index is $z_i$, the column index $z_{i+s}$:
$$
 A_0=\begin{pmatrix}1&1\\1&0\end{pmatrix},\quad
 A_1=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
 A_*=\begin{pmatrix}1&1\\0&0\end{pmatrix}.
$$
For an orbit $C=(i_0,\dots,i_{m-1})$ listed along the step $s$, the number of hole patterns is
$\operatorname{tr}(A_{t_{i_0\bmod g}}\cdots A_{t_{i_{m-1}\bmod g}})$. Expanding the trace sums over all $m$ cyclically indexed bits, and the product is one exactly for an admissible pattern. Taking the product over orbits handles the long points independently after fixing the residue types.

A fixed type vector has $\prod_{c:t_c=*}(2^{d/g}-2)$ realizations on the short merger cycle; the other $r-d$ points are completely free. Therefore the exact number of boards ruled out by **this local test** is
$$
 2^{r-d}\sum_{t\in\{0,1,*\}^{g}}(2^{d/g}-2)^{|\{c:t_c=*\}|}
       \prod_C\operatorname{tr}\!\left(\prod_{i\in C\text{ in step order}} A_{t_{i\bmod g}}\right).
$$
An empty product is one, including when $d/g=1$ and there are no mixed classes. Each seed has all-short-zero and at most one long one, so for $L\ge3$ its long zeros are too numerous to be independent in the type-$0$ case. Thus no exceptional seed is to be subtracted. Baseline boards with no long zero already occur in this formula, and must not be added again. Other merger pairs may rule out additional boards, including boards that locally pass this test. The formula cannot be turned into a sufficiency claim by omitting those pairs or the reachability problem.

## Scope and attribution

The earlier polynomial crossing lemma used only long masks with exactly two zeros. This result treats all long weights and arbitrary phases of the short circle. The CRT, independent-set recurrence and transfer-matrix counting are standard; their use here gives a necessary restriction for the actual two-letter reversal, not a general novelty claim for those tools. The independent-cube bound, its combination with the first window, and the conclusion from actual Myhill–Nerode counts are kernel-checked. The stronger $2/5$ exponent and exact weighted transfer formula are paper proofs; the spectrum is still open.
