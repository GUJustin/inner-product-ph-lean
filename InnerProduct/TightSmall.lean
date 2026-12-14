import InnerProduct.TightSmallAux
import OAI.LinearAlgebra.FiniteFourier.Transform

/-!
# Rigidity of character tables for small groups

`charTable_rigid_small` extends the bound of Theorem 1.2 to groups of order
`N = 2^m` with `1 ≤ m < 81`. If `L` has rank `r ≤ 2^{√m/2}`, then `r ≤ 22` and
`2r ≤ N` (`small_numerics`). For `r > 0`, the translated-basis argument
(`count_bound` with `2r` columns) gives at least `N²/(4r)` changes. For `r = 0`,
one column gives `N²` changes. Either way we get more than `N²/100` (`final_arith`).

The character table satisfies the hypotheses of `count_bound`: its entries are units,
`(ψχ)(g + h) = ψ(g + h) χ(g) χ(h)`, and `inverseFourierMatrix` is a left inverse under the
admissibility hypothesis (`inverse_mul_fourier`). Admissibility also gives `|Ĝ| = |G|`
(`card_character`).
-/

namespace InnerProduct

open OAI.LinearAlgebra.FiniteFourier

theorem charTable_rigid_small {G : Type} [AddCommGroup G] [Fintype G]
    {K : Type*} [Field K] [DecidableEq K]
    (h : OAI.LinearAlgebra.FiniteFourier.Admissible G K)
    (hN : 2 ≤ Fintype.card G) (hm : Real.logb 2 (Fintype.card G) < 81)
    (L : Matrix (OAI.LinearAlgebra.FiniteFourier.Character G K) G K)
    (hL : (L.rank : ℝ) ≤ (2:ℝ) ^ (Real.sqrt (Real.logb 2 (Fintype.card G)) / 2)) :
    ((Fintype.card G : ℝ)) ^ 2 / 100 <
      hammingDist L (OAI.LinearAlgebra.FiniteFourier.fourierMatrix G K) := by
  classical
  have hX : Fintype.card (Character G K) = Fintype.card G := card_character G K h
  obtain ⟨hr22, hr2N⟩ := small_numerics hN hm hL
  refine final_arith hN hr22 hr2N fun c hc => ?_
  have hcount := count_bound (fourierMatrix G K) L
    (fun ψ χ g g' => by simp [fourierMatrix, ofAdd_add, mul_assoc])
    (fun χ g => by simp [fourierMatrix])
    (inverseFourierMatrix G K) (inverse_mul_fourier G K h) hc le_rfl
  rwa [hX] at hcount

end InnerProduct

#print axioms InnerProduct.charTable_rigid_small
