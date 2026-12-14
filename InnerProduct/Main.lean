import InnerProduct.MainConditional
import InnerProduct.Quantitative
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-!
# Inner product is outside the communication polynomial hierarchy

OpenAI's `matrix_spectral_plane` gives jointly convex planar prices over every field, and
`tangentPlane_fourierPlaneLaws` turns them into prices satisfying the plane laws. With these,
`charTable_rigid` is Theorem 1.2, `walsh_rigid` its Walsh–Hadamard case, and
`ip_not_in_PHcc` the lower bound of Theorem 1.1. The fields of `quantitative`
give Lemma 3.1 and Theorems 4.1 and 1.4.
-/

namespace InnerProduct

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

/-- **Theorem 1.2.** Every matrix of rank at most `2^{√(log₂ N)/2}` differs from the
character table of `G` in more than `N²/100` entries, for every finite abelian group `G` of
order `N ≥ 2` and every admissible field `K`. -/
theorem charTable_rigid {G : Type} [AddCommGroup G] [Fintype G]
    {K : Type*} [Field K] [DecidableEq K]
    (h : Admissible G K) (hN : 2 ≤ Fintype.card G)
    (L : Matrix (Character G K) G K)
    (hL : (L.rank : ℝ) ≤ (2:ℝ) ^ (Real.sqrt (Real.logb 2 (Fintype.card G)) / 2)) :
    ((Fintype.card G : ℝ)) ^ 2 / 100 < hammingDist L (fourierMatrix G K) := by
  obtain ⟨P, hP⟩ := matrix_spectral_plane K
  exact charTable_rigid_of_planeLaws (tangentPlane P) (tangentPlane_fourierPlaneLaws P hP)
    h hN L hL

/-- **Theorem 1.2 for `W_n`.** Over every field of characteristic other than two, every
matrix of rank at most `2^{√n/2}` differs from the `2^n × 2^n` Walsh–Hadamard matrix in more
than `4^n/100` entries, for every `n ≥ 1`. -/
theorem walsh_rigid {K : Type*} [Field K] [DecidableEq K] (hK : ringChar K ≠ 2)
    (n : ℕ) (hn : 1 ≤ n) : WalshRigidAt K n ⌊(2:ℝ) ^ (Real.sqrt n / 2)⌋₊ := by
  obtain ⟨P, hP⟩ := matrix_spectral_plane K
  exact walsh_rigid_tight_of_planeLaws hK (tangentPlane P) (tangentPlane_fourierPlaneLaws P hP)
    n hn

/-- **Theorem 1.1** (the lower bound). Inner product modulo two is not in the communication
polynomial hierarchy. -/
theorem ip_not_in_PHcc : ¬ InPHcc ip := by
  obtain ⟨P, hP⟩ := matrix_spectral_plane (ZMod 3)
  exact ip_not_in_PHcc_of_planeLaws ⟨tangentPlane P, tangentPlane_fourierPlaneLaws P hP⟩

/-- Lemma 3.1, Theorem 4.1 and Theorem 1.4 over arbitrary public coin spaces. -/
theorem quantitative : Quantitative :=
  quantitative_of_spectral_plane (matrix_spectral_plane (ZMod 3))

end InnerProduct

#print axioms InnerProduct.charTable_rigid
#print axioms InnerProduct.walsh_rigid
#print axioms InnerProduct.ip_not_in_PHcc
#print axioms InnerProduct.quantitative
