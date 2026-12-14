import InnerProduct.TightLarge
import InnerProduct.TightSmall
import InnerProduct.GeoWalsh

/-!
# Theorem 1.2 from the plane laws

`charTable_rigid_of_planeLaws` proves the bound for every `N ≥ 2` by combining
`charTable_rigid_large` (`log₂ N ≥ 81`, the bisector argument in `TightLarge.lean`) and
`charTable_rigid_small` (`log₂ N < 81`, the translated-basis count).
`walsh_rigid_tight_of_planeLaws` is the Walsh–Hadamard case.
`Main.lean` removes the plane-law hypothesis.
-/

namespace InnerProduct

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

/-- **Theorem 1.2**, given planar prices satisfying OpenAI's plane laws: every matrix of rank
at most `2^{√(log₂ N)/2}` differs from the character table of `G` in more than `N²/100`
entries, for every finite abelian group `G` of order `N ≥ 2` and admissible field `K`. -/
theorem charTable_rigid_of_planeLaws {G : Type} [AddCommGroup G] [Fintype G]
    {K : Type*} [Field K] [DecidableEq K]
    (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    (h : Admissible G K) (hN : 2 ≤ Fintype.card G)
    (L : Matrix (Character G K) G K)
    (hL : (L.rank : ℝ) ≤ (2:ℝ) ^ (Real.sqrt (Real.logb 2 (Fintype.card G)) / 2)) :
    ((Fintype.card G : ℝ)) ^ 2 / 100 < hammingDist L (fourierMatrix G K) := by
  by_cases hm : 81 ≤ Real.logb 2 (Fintype.card G)
  · exact charTable_rigid_large P hP h hm L hL
  · exact charTable_rigid_small h hN (not_le.mp hm) L hL

/-- Reindexing the rows and columns of both matrices preserves the Hamming distance. -/
theorem hammingDist_submatrix_equiv {ι ι' κ κ' R : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] [DecidableEq R] (A B : Matrix ι κ R) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    hammingDist (A.submatrix e f) (B.submatrix e f) = hammingDist A B := by
  unfold hammingDist
  refine Finset.card_equiv (e.prodCongr f) fun p => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun hp => ⟨Finset.mem_univ _, hp.2⟩, fun hp => ⟨Finset.mem_univ _, hp.2⟩⟩

/-- **Theorem 1.2 for `W_n`**, given planar prices satisfying OpenAI's plane laws: over a
field of characteristic other than two, every matrix of rank at most `2^{√n/2}` differs from
the `2^n × 2^n` Walsh–Hadamard matrix in more than `4^n/100` entries, for every `n ≥ 1`. -/
theorem walsh_rigid_tight_of_planeLaws {K : Type*} [Field K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P)
    (n : ℕ) (hn : 1 ≤ n) : WalshRigidAt K n ⌊(2:ℝ) ^ (Real.sqrt n / 2)⌋₊ := by
  intro L hL
  have hn0 : 0 < n := hn
  let eR : (Fin n → Bool) ≃ Character (BitGroup n) K := (bitOf n).trans (bitCharEquiv hK n hn0)
  let eC : (Fin n → Bool) ≃ BitGroup n := bitOf n
  have hW : walsh K n = (fourierMatrix (BitGroup n) K).submatrix eR eC := by
    rw [walsh_eq_submatrix hK n hn0, Matrix.submatrix_submatrix]
    rfl
  obtain ⟨L', hL'⟩ : ∃ L' : Matrix (Character (BitGroup n) K) (BitGroup n) K,
      L = L'.submatrix eR eC :=
    ⟨L.submatrix eR.symm eC.symm, by ext x y; simp⟩
  have hcard : (Fintype.card (BitGroup n) : ℝ) = 2 ^ n := by simp
  have hlog : Real.logb 2 (Fintype.card (BitGroup n) : ℝ) = n := by
    rw [card_bitGroup]; exact logb_two_pow n
  have hrank : (L'.rank : ℝ) ≤
      (2:ℝ) ^ (Real.sqrt (Real.logb 2 (Fintype.card (BitGroup n))) / 2) := by
    have hr : L.rank = L'.rank := by rw [hL']; exact Matrix.rank_submatrix L' eR eC
    rw [hlog, ← hr]
    exact le_trans (by exact_mod_cast hL) (Nat.floor_le (by positivity))
  have hN : 2 ≤ Fintype.card (BitGroup n) := by
    rw [card_bitGroup]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have key := charTable_rigid_of_planeLaws P hP (bitGroup_admissible hK n hn0) hN L' hrank
  rw [hcard] at key
  have h4 : (4:ℝ) ^ n = ((2:ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hL', hW, hammingDist_submatrix_equiv, h4]
  exact key

end InnerProduct

#print axioms InnerProduct.charTable_rigid_of_planeLaws
#print axioms InnerProduct.walsh_rigid_tight_of_planeLaws
