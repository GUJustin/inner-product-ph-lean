# Walsh–Hadamard rigidity upper bounds

This package proves both parts of Proposition 1.3 of *Inner Product Is Outside the Communication Polynomial Hierarchy* by Scott Duke Kominers and Justin Thaler. It uses Lean 4.34.1 and Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. It builds independently of the spectral plane theorem.

## What Lean checks

The final theorems in [Upper.lean](InnerProduct/Upper.lean) give a matrix differing from the Walsh–Hadamard matrix in at most $4^n/100$ entries for every $n\ge 2$. The Hamming distance and Walsh matrix are the definitions used in the lower bound.

* `InnerProduct.walsh_upper` bounds the rank over every field by $2^{360\sqrt{n\log_2 n}}$.
* `InnerProduct.walsh_upper_prime` bounds the rank over any field of prime characteristic $p$ by $2^{\sqrt n\,2^{C_p\log^* n}}$, where $C_p=1+2\log_2(8192p)$. The proof includes characteristic two. The constants are chosen for convenience.
* `InnerProduct.walsh_randomize` gives the entrywise guarantee in Appendix A. For any fixed entry, at most one percent of the $4^n$ equally likely seeds produce a wrong answer. Every seed meets the same rank bound.

[UpperSize.lean](InnerProduct/UpperSize.lean) defines $\log^* n$ as the least height $h$ for which $T_h\ge n$, where $T_0=1$ and $T_{h+1}=2^{T_h}$.

## How the proof relates to Appendix A

The formalization proves the stated existence bounds by a weighted version of the argument. For every choice of nonnegative weights, the construction can choose its estimates and signs to meet the weighted error budget. Taking all weights equal to one gives the required Hamming bound.

[UpperCounts.lean](InnerProduct/UpperCounts.lean) chooses signs one at a time. The average of the two possible new squared counts equals the old squared count plus the new bit. Choosing the cheaper sign gives the same second moment bound used in the appendix.

[UpperDiff.lean](InnerProduct/UpperDiff.lean) uses finite differences for both interpolants. Over any field, repeated discrete summation extends the desired values on an interval. In characteristic $p$, a periodic extension of period $P=p^e$ keeps the output Boolean. Its $P$th difference vanishes because the shift operator satisfies $(T-1)^P=T^P-1$. Substituting a signed sum of bits then gives the rank bound in [UpperRank.lean](InnerProduct/UpperRank.lean) and [UpperDiff.lean](InnerProduct/UpperDiff.lean).

[UpperWeights.lean](InnerProduct/UpperWeights.lean) amplifies by a majority of three, choosing the second and third approximants using weights on the earlier mistakes. [UpperRec.lean](InnerProduct/UpperRec.lean) corrects the parity of successive estimates. At each level the log rank budget grows by a factor of eight and the interpolation window shrinks by a factor of sixteen. [UpperBlocks.lean](InnerProduct/UpperBlocks.lean) handles padding, partitioning and the conversion back to matrix rank and Hamming distance.

[UpperRandom.lean](InnerProduct/UpperRandom.lean) converts the Hamming bound to the entrywise guarantee. A seed consists of two independent uniform words $a,b$. Shift the indices to $(x \oplus a,y \oplus b)$, then multiply by the row sign $W_n(x,b)$ and the column sign $W_n(a,y \oplus b)$. This restores the Walsh matrix exactly. Each fixed entry now samples a uniform location in the original approximation, and permutations and sign changes preserve rank.

The two applications are `walsh_randomize (walsh_upper K n hn)` and `walsh_randomize (walsh_upper_prime K p n hn)`. Both applications are checked in `InnerProduct.lean`.
