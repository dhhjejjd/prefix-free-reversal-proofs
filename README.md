# Reversal of binary prefix-free languages

For every n ≥ 12, the largest minimal DFA for the reversal has 2^(n−2)−7 states when n is 0 or 1 modulo 3 and 2^(n−2)−15 states otherwise. Jirásek et al. [constructed witnesses and conjectured tightness in 2016](https://doi.org/10.1016/j.tcs.2015.08.031). The matching upper bound and the cycle structure of extremizers are proved here.

[Paper](paper/manuscript.pdf) · [Formal statements](proof/PrefixFreeReversal.lean) · [Reversal sizes within sixteen of the general bound](proof/TopSixteen.lean)

## Reproducing the proofs

With Lean 4.33.1 and Python 3.13 installed, run the following from the repository root.

~~~sh
cd proof
python replay.py
~~~

The script regenerates the certificates and checks the Lean proofs. The [clean replay log](replay-log.txt) records the verified declarations. The two standalone Node scripts in checks/ test the concrete automata and the earlier finite cycle bound.

The wider spectrum results in [the working paper](proof/upper-spectrum.tex) and [ranking notes](paper/spectrum-review.txt) extend beyond the current Lean coverage. For n ≥ 19 the formal spectrum theorem covers deficits through 16. The later [upper-band theorem](studies/current/ReversalFormal/UpperBandComplete.lean) covers k ≥ 17 and M ≤ k+11, where k=n−2.

## Subsequent studies

[35 research snapshots and verification notes](studies/). The later upper-band classification applies to binary prefix-free languages. Results on unrestricted alphabets and minimum letter rank have different hypotheses.
