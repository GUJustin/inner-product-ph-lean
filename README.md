# Inner Product Is Outside the Communication Polynomial Hierarchy

[Read the paper (PDF)](inner-product.pdf) by Scott Duke Kominers and Justin Thaler.

This repository contains the Lean 4 formalization of the results listed below.

The main lower bound is `InnerProduct.ip_not_in_PHcc` in [Main.lean](InnerProduct/Main.lean). It states that inner product modulo two lies outside the communication polynomial hierarchy. [Defs.lean](InnerProduct/Defs.lean) defines the function, rectangle formulas, and the complexity class.

## Results

All names below are in the `InnerProduct` namespace.

| Paper | Lean declaration |
| --- | --- |
| Theorem 1.1, lower bound | [`ip_not_in_PHcc`](InnerProduct/Main.lean) |
| Theorem 1.2, character tables and Walsh matrices | [`charTable_rigid` and `walsh_rigid`](InnerProduct/Main.lean) |
| Proposition 1.3, both rigidity upper bounds | [`walsh_upper` and `walsh_upper_prime`](InnerProduct/Upper.lean) |
| Lemma 3.1, agreement | [`quantitative.agreement`](InnerProduct/Quantitative.lean) |
| Theorem 4.1, size and depth | [`quantitative.size_depth`](InnerProduct/Quantitative.lean) |
| Theorem 1.4, Arthur–Merlin communication | [`quantitative.arthur_merlin`](InnerProduct/Quantitative.lean) |

The Lean proof of Theorem 1.2 gives the stated rank bound for every group of order at least two. It combines [a geometric argument for large groups](InnerProduct/TightLarge.lean) with [a counting argument for small groups](InnerProduct/TightSmall.lean). See the notes on the [communication lower bounds](QUANTITATIVE.md) and the [rigidity upper bounds](UPPER.md).

## Checking the proofs

Use Lean 4.34.1 via [elan](https://github.com/leanprover/elan) and the pinned revision of [OpenAI's math repository](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). From the root of this repository, prepare the dependencies with the following commands. The spectral plane theorem has a large dependency tree, so the initial build can take several hours.

```sh
git clone --filter=blob:none --no-checkout https://github.com/openai/math.git openai-math
git -C openai-math sparse-checkout set lean
git -C openai-math checkout 0a7d702ba75db81ba09de7600adeefcd637588c1
(
  cd openai-math/lean
  lake exe cache get
  lake build +OAI.LinearAlgebra.SpectralBooks.EveryField \
    +OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws \
    +OAI.LinearAlgebra.FiniteFourier.CharacterSaturation \
    +OAI.LinearAlgebra.FiniteFourier.PhaseRegroup \
    +OAI.LinearAlgebra.FiniteFourier.RectangleWidth \
    +OAI.LinearAlgebra.FiniteFourier.PhaseValueLaws \
    +OAI.LinearAlgebra.FiniteFourier.Transform
)
```

Run `./check.sh` to compile the proofs and check [InnerProduct.lean](InnerProduct.lean). If you already built the dependencies at the pinned revision elsewhere, run `./check.sh /path/to/openai-math` instead. The argument is the repository root containing the `lean` directory.

The final file prints the theorem statements and their axiom dependencies. The expected axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## AI disclosure

We used GPT-6.3 Astra extensively in developing and synthesizing the results in the paper. We used GPT-6.3 Astra and Claude Opus 5.5 to produce the Lean formalization.
