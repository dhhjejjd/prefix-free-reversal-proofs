# The forward count of the shared-selector construction

Let \(T\subseteq\{0,\dots,L\}\) contain \(L\), and put \(w=|T|\).
The actual binary DFA constructed from the shared-selector table by the
two-bit encoding has a bifix-free language and exactly \(2L+5w+8\)
distinct right quotients, including the empty quotient. The theorem is
`SharedForwardMinimal.chosen_selector_binary_theorem`. The input is an
arbitrary finite selector set: indexing its elements by sorted order gives the
required bijection, and the maximum-selector hypothesis is stated explicitly.

The count is a quotient count, not an enumeration of syntactic states. In the
four-letter table, every nondead state has an accepting continuation. The
required numbers of hash and delimiter letters distinguish the different
phases. Within unary address and selector phases an overshoot on one side
leads to the sink; within the countdown phase shortest accepting lengths
distinguish the states. Countdown and tail states have distinct hash
requirements. These distinctions establish the premise of the earlier
pair-code signature count directly from the transitions. Prefix-freeness
follows from the sink after the final state. Every accepted word starts with
a hash and contains exactly three hashes, so no accepted word can be a proper
suffix of another. The pair code preserves both properties.

`SharedUnaryTail.exact_reachable` is a separate reverse-side result:
a tail support \(S\) is obtained by deleting entries below \(j\) from some
\(U\subseteq T\) and subtracting \(j\) if and only if \(S+j\subseteq T\)
for some \(j\ge0\). This includes the empty support. The proof gives the
explicit choice \(U=S+j\). One shift and the bit recording membership of
zero determine the original support
(`SharedUnaryTail.unary_signature_inj`).

Build in the same `ReversalFormal` project as the pair-code and selector
modules. Copy the Lean files into `ReversalFormal/`; compile
`SharedForwardSignatures` before `SharedForwardMinimal`.
`SharedUnaryTail` imports `SharedSelectorSupports` and can be built
independently. Check the resulting modules with `leanchecker`.

Scope: this installment does not formally count the entire reverse machine.
In particular, it does not certify the reverse-side phase decomposition,
the exponential interval theorem, or the complete fixed-binary spectrum.
