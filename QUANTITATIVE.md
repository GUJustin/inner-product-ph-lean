# Quantitative communication bounds for inner product

The three implications below use Lean 4.34.1 and Mathlib. They use the Walsh case of Theorem 1.2 over the field with three elements. The Lean proof establishes the rank bound for every $n\ge 1$.

* [Agreement.lean](InnerProduct/Agreement.lean) proves Lemma 3.1 as `InnerProduct.agreement_of_rigid`. For a sign matrix of rank $r$ with advantage $\gamma$, it proves $\gamma^2\sqrt n \le 608\log_2(1+r)$.
* [SizeDepth.lean](InnerProduct/SizeDepth.lean) proves Theorem 4.1 as `InnerProduct.size_depth_of_rigid`. The probability space is arbitrary. The sum of the success probabilities over all input pairs is the uniform success probability times $4^n$. The explicit constant `depthConst` depends only on the advantage.
* [ArthurMerlin.lean](InnerProduct/ArthurMerlin.lean) proves Theorem 1.4 as `InnerProduct.am_of_rigid`. One positive constant and one threshold work for all public probability spaces. Merlin chooses a binary string after seeing the coins and inputs. For each certificate of length $j$, a verifier with total cost $c$ has at most $c-j$ bits left. Its accepting inputs form a union of at most $2^{c-j}$ rectangles. Summing over the certificates gives at most $(c+1)2^c \le 2^{2c}$ rectangles.

## How the proofs fit together

[Boost.lean](InnerProduct/Boost.lean) gives a weighted voting argument for both Lemma 3.1 and Theorem 4.1. With each new prediction the total weight contracts by a factor of at most $1-\gamma^2$. The two possible labels at each entry have losses whose product stays at least one, so an incorrect decision costs at least the original weight of the entry.

[Gate.lean](InnerProduct/Gate.lean) applies the linear forms of [Communication.lean](InnerProduct/Communication.lean) with a separate rank allowance for each child. [FormulaRank.lean](InnerProduct/FormulaRank.lean) allocates error in proportion to each child's leaf count. [DepthBudget.lean](InnerProduct/DepthBudget.lean) proves a log-rank bound of the form $(C t)^d s^{1/t}$ for every $t\ge1$. Taking $t=1+\log_2(s)/d$ gives Theorem 4.1.

[Quantitative.lean](InnerProduct/Quantitative.lean) proves all three results from the spectral plane theorem over the field with three elements. It uses the tangent plane and the Walsh case in [Tight.lean](InnerProduct/Tight.lean). [Main.lean](InnerProduct/Main.lean) supplies OpenAI's theorem. These two files use the OpenAI math repository at revision `0a7d702ba75db81ba09de7600adeefcd637588c1`.
