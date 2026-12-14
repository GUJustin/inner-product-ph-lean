import InnerProduct.Tight
import InnerProduct.Communication

/-!
# The main theorems, given planar prices satisfying OpenAI's plane laws

`Main.lean` removes the hypothesis using OpenAI's existence theorem `matrix_spectral_plane`.
-/

namespace InnerProduct

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

/-- Rigidity at a target rank implies rigidity at every smaller target rank. -/
theorem WalshRigidAt.mono {K : Type*} [Field K] [DecidableEq K] {n r r' : ℕ}
    (h : WalshRigidAt K n r) (hr : r' ≤ r) : WalshRigidAt K n r' :=
  fun L hL => h L (hL.trans hr)

/-- Rigidity at target rank `2^{√n/2}` gives it at `2^{√n/8}`, the rank Razborov's
argument uses. -/
theorem floor_eighth_le_floor_half (n : ℕ) :
    ⌊(2:ℝ) ^ (Real.sqrt n / 8)⌋₊ ≤ ⌊(2:ℝ) ^ (Real.sqrt n / 2)⌋₊ := by
  apply Nat.floor_le_floor
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := Real.sqrt_nonneg (n : ℝ)
  linarith

/-- **Theorem 1.1** (the lower bound), given planar prices satisfying the plane laws. -/
theorem ip_not_in_PHcc_of_planeLaws
    (h : ∃ P : SpectralPlacementPrices (ZMod 3) Plane, FourierPlaneLaws P) :
    ¬ InPHcc ip := by
  obtain ⟨P, hP⟩ := h
  apply not_inPHcc_of_walshRigid
  refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
  have h3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  exact (walsh_rigid_tight_of_planeLaws h3 P hP n hn).mono (floor_eighth_le_floor_half n)

end InnerProduct

#print axioms InnerProduct.ip_not_in_PHcc_of_planeLaws
