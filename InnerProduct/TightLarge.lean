import InnerProduct.Defs
import InnerProduct.TightNumeric
import OAI.LinearAlgebra.FiniteFourier.CharacterSaturation
import OAI.LinearAlgebra.FiniteFourier.PhaseRegroup
import OAI.LinearAlgebra.FiniteFourier.RectangleWidth
import OAI.LinearAlgebra.FiniteFourier.PhaseValueLaws

/-!
# Rigidity of character tables: the large-order case

For `m = log₂ N ≥ 81`, we prove Theorem 1.2 for the character table `F` of a finite
abelian group of order `N` over an admissible field. Every matrix `L` of rank at most
`2^{√m/2}` differs from `F` in more than `N²/100` entries.

We use a different rectangle and different splits from Section 3 to obtain an explicit
threshold. Write `S = F - L` and suppose `|supp S| ≤ N²/100`. For the budgets
`a = √m/2` and `b = m - 33/5`, take the rectangle `(h, w) = p + q`, where `p` and `q`
are the unit vectors defined in `InnerProduct/TightNumeric.lean`.

* `V_F ≤ V_L + V_S` at that rectangle (`phasePointValue_add_le`), with
  `V_F = 2^{P_F(h,w)/(h+w)}` and `P_F(h,w) = (h + √(h²+w²)) m`.
* Low-rank term: `(h,w) = (h,x) + (0,μ)`; the common-label bound at `(h,x)` and
  `P_L(0,μ) = μ log₂ rank L ≤ μ a`.
* Sparse term: `(h,w) = (ν,0) + (z,w)`; `P_S(ν,0) = ν log₂ |supp S| ≤ ν (2m - 33/5)` and
  the common-label bound at `(z,w)`.
* `tight_split` shows each of these two bounds is below `P_F(h,w) - (h+w)`, so
  `V_L, V_S < V_F/2`, a contradiction. A zero summand has value zero.

The characters are enumerated by `G` first, so that all matrices are indexed by types in
the universe of the spectral prices; this changes neither rank nor Hamming distance.
-/

namespace InnerProduct

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

noncomputable section

section Lemmas

variable {K : Type*} [Field K]

/-- Reindexing the rows of both matrices preserves the Hamming distance. -/
theorem hammingDist_submatrix_rows {ι ι' κ R : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    [DecidableEq R] (A B : Matrix ι κ R) (e : ι' ≃ ι) :
    hammingDist (A.submatrix e id) (B.submatrix e id) = hammingDist A B := by
  unfold hammingDist
  refine Finset.card_equiv (e.prodCongr (Equiv.refl κ)) fun p => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun hp => ⟨Finset.mem_univ _, hp.2⟩, fun hp => ⟨Finset.mem_univ _, hp.2⟩⟩

/-- The support of `A - L` has the size of the Hamming distance between `L` and `A`
(as `supp_sub_eq_hammingDist` in `InnerProduct/Geometry.lean`). -/
theorem tight_supp_eq_hammingDist [DecidableEq K] {ι : Type} [Fintype ι] (L A : Matrix ι ι K) :
    (∑ r, (Finset.univ.filter fun c ↦ (A - L) r c ≠ 0).card) = hammingDist L A := by
  unfold hammingDist
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (A - L) r c ≠ 0 ↔ L r c ≠ A r c := by
    rw [Matrix.sub_apply, sub_ne_zero, ne_comm]
  by_cases h : L r c ≠ A r c
  · rw [ite_eq_left (this.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]

/-- The value at the rectangle of height `h` and width `w`. -/
theorem tight_value_eq {R C : Type} [Fintype R] [Fintype C]
    (P : SpectralPlacementPrices K Plane) (M : Matrix R C K) (hM : M ≠ 0) (h w : ℝ) :
    rectangleValue (fourierPhasePrice P) M (h / 2) (w / 2) =
      (2 : ℝ) ^ (rectanglePrice (fourierPhasePrice P) M h w / (h + w)) := by
  rw [rectangleValue, ite_eq_right hM, show 2 * (h / 2) = h by ring, show 2 * (w / 2) = w by ring,
    show 2 * (w / 2 + h / 2) = h + w by ring]

/-- A price more than `h + w` below `B` gives a value below `2^{B/(h+w)}/2`.
The zero matrix has value zero. -/
theorem tight_value_lt {R C : Type} [Fintype R] [Fintype C]
    (P : SpectralPlacementPrices K Plane) (M : Matrix R C K) {h w B : ℝ} (hpos : 0 < h + w)
    (hB : M ≠ 0 → rectanglePrice (fourierPhasePrice P) M h w + (h + w) < B) :
    rectangleValue (fourierPhasePrice P) M (h / 2) (w / 2) < (2 : ℝ) ^ (B / (h + w)) / 2 := by
  have e : (2 : ℝ) ^ (B / (h + w)) / 2 = (2 : ℝ) ^ ((B - (h + w)) / (h + w)) := by
    rw [sub_div, div_self hpos.ne', Real.rpow_sub (by norm_num), Real.rpow_one]
  by_cases hM : M = 0
  · rw [rectangleValue, ite_eq_left hM]
    positivity
  · rw [tight_value_eq P M hM, e]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    apply (div_lt_div_iff_of_pos_right hpos).mpr
    linarith [hB hM]

end Lemmas

/-- **Theorem 1.2, orders `N ≥ 2^81`.** For a finite abelian group `G` of order `N` and an
admissible field `K`, with spectral plane prices obeying the plane laws, every matrix of rank
at most `2^{√(log₂ N)/2}` differs from the character table of `G` in more than `N²/100`
entries. -/
theorem charTable_rigid_large {G : Type} [AddCommGroup G] [Fintype G]
    {K : Type*} [Field K] [DecidableEq K]
    (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K
      OAI.LinearAlgebra.FiniteFourier.Plane)
    (hP : OAI.LinearAlgebra.FiniteFourier.FourierPlaneLaws P)
    (h : OAI.LinearAlgebra.FiniteFourier.Admissible G K)
    (hm : 81 ≤ Real.logb 2 (Fintype.card G))
    (L : Matrix (OAI.LinearAlgebra.FiniteFourier.Character G K) G K)
    (hL : (L.rank : ℝ) ≤ (2:ℝ) ^ (Real.sqrt (Real.logb 2 (Fintype.card G)) / 2)) :
    ((Fintype.card G : ℝ)) ^ 2 / 100 <
      hammingDist L (OAI.LinearAlgebra.FiniteFourier.fourierMatrix G K) := by
  by_contra hcon
  have hd := not_lt.mp hcon
  -- Enumerate the characters by `G`.
  obtain ⟨e⟩ : Nonempty (G ≃ Character G K) :=
    ⟨Fintype.equivOfCardEq (card_character G K h).symm⟩
  obtain ⟨F, hF⟩ : ∃ F : Matrix G G K, F = (fourierMatrix G K).submatrix e id := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Matrix G G K, L' = L.submatrix e id := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Matrix G G K, S = F - L' := ⟨_, rfl⟩
  have hrank : L'.rank = L.rank := by
    rw [hL']
    exact Matrix.rank_submatrix L e (Equiv.refl G)
  have hdist : hammingDist L' F = hammingDist L (fourierMatrix G K) := by
    rw [hL', hF]
    exact hammingDist_submatrix_rows L (fourierMatrix G K) e
  have hF0 : F ≠ 0 := by
    intro hz
    rw [hF] at hz
    have he := congrFun (congrFun hz (e.symm 1)) 0
    simp [fourierMatrix] at he
  -- The character table, sublinearity, and the common-label bound.
  have hPF : ∀ a b : ℝ, 0 ≤ a → rectanglePrice (fourierPhasePrice P) F a b =
      (a + Real.sqrt (a ^ 2 + b ^ 2)) * Real.logb 2 (Fintype.card G) := by
    intro a b ha
    rw [hF]
    exact enumerated_fourier_rectanglePrice P hP h e ha
  have hadd : ∀ (M : Matrix G G K) (x y : Fin 4 → Plane),
      fourierPhasePrice P M (x + y) ≤ fourierPhasePrice P M x + fourierPhasePrice P M y :=
    fun M x y => (hP.sublinear (phaseRaw M)).add_le x y
  have hcommon : ∀ (M : Matrix G G K) (a b : ℝ), 0 ≤ a →
      rectanglePrice (fourierPhasePrice P) M a b ≤
        (a + Real.sqrt (a ^ 2 + b ^ 2)) * Real.logb 2 (Fintype.card G) :=
    fun M a b ha => rectanglePrice_le_of_common_labels (P := fourierPhasePrice P) (M := M)
      (W := b) ha (phaseCommonLabel_le P hP.flat M rfl)
  -- The rank budget `a = √m/2`.
  have hlogrank : Real.logb 2 (L'.rank : ℝ) ≤ Real.sqrt (Real.logb 2 (Fintype.card G)) / 2 := by
    rw [hrank]
    rcases Nat.eq_zero_or_pos L.rank with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      positivity
    · rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos)]
      exact hL
  -- The support budget `log₂ |supp S| ≤ 2m - log₂ 100 ≤ 2m - 33/5`.
  have hNpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hlogsupp : Real.logb 2 ((∑ r, (Finset.univ.filter fun c ↦ S r c ≠ 0).card : ℕ) : ℝ) ≤
      2 * Real.logb 2 (Fintype.card G) - 33 / 5 := by
    have hσ : ((∑ r, (Finset.univ.filter fun c ↦ S r c ≠ 0).card : ℕ) : ℝ) ≤
        (Fintype.card G : ℝ) ^ 2 / 100 := by
      rw [hS, tight_supp_eq_hammingDist L' F, hdist]
      exact hd
    have hlog : Real.logb 2 ((Fintype.card G : ℝ) ^ 2 / 100) =
        2 * Real.logb 2 (Fintype.card G) - Real.logb 2 100 := by
      rw [Real.logb_div (pow_pos hNpos 2).ne' (by norm_num), Real.logb_pow]
      push_cast
      ring
    have h100 := logb_two_hundred_ge
    rcases Nat.eq_zero_or_pos (∑ r, (Finset.univ.filter fun c ↦ S r c ≠ 0).card) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      linarith
    · calc _ ≤ Real.logb 2 ((Fintype.card G : ℝ) ^ 2 / 100) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) hσ
        _ ≤ _ := by rw [hlog]; linarith
  -- The rectangle `(h, w) = p + q` and its two splits.
  obtain ⟨ht, wd, x, μ, z, ν, hh0, hw0, hμ, hz, hν, hwx, hhz, hLineq, hSineq⟩ := tight_split hm
  have hpos : 0 < ht + wd := by linarith
  -- The low-rank term: split off width `μ`.
  have hLprice : L' ≠ 0 → rectanglePrice (fourierPhasePrice P) L' ht wd + (ht + wd) <
      (ht + Real.sqrt (ht ^ 2 + wd ^ 2)) * Real.logb 2 (Fintype.card G) := by
    intro _
    have h1 := rectanglePrice_subadd (hadd L') ht x 0 μ
    rw [add_zero, ← hwx] at h1
    have h2 := hcommon L' ht x hh0.le
    have h3 := fourierPhasePrice_height_zero P L' hμ
    have h4 := mul_le_mul_of_nonneg_left hlogrank hμ
    linarith
  -- The sparse term: split off height `ν`.
  have hSprice : S ≠ 0 → rectanglePrice (fourierPhasePrice P) S ht wd + (ht + wd) <
      (ht + Real.sqrt (ht ^ 2 + wd ^ 2)) * Real.logb 2 (Fintype.card G) := by
    intro _
    have h1 := rectanglePrice_subadd (hadd S) ν 0 z wd
    rw [zero_add, ← hhz] at h1
    have h2 : rectanglePrice (fourierPhasePrice P) S ν 0 =
        ν * Real.logb 2 ((∑ r, (Finset.univ.filter fun c ↦ S r c ≠ 0).card : ℕ) : ℝ) := by
      rw [fourierPhasePrice_width_zero P S hν]
      congr!
    have h3 := hcommon S z wd hz
    have h4 := mul_le_mul_of_nonneg_left hlogsupp hν
    linarith
  -- Subadditivity of the value at the rectangle.
  obtain ⟨φ, hφ⟩ := exists_rectangle_point_of_flat_law P hP.flat (s := ht / 2) (c := wd / 2)
    (half_pos hh0) (half_pos hw0)
  have hsub := phasePointValue_add_le φ L' S
  rw [show L' + S = F by rw [hS]; abel] at hsub
  simp only [phasePointValue, hφ] at hsub
  have hVF : rectangleValue (fourierPhasePrice P) F (ht / 2) (wd / 2) =
      (2 : ℝ) ^ ((ht + Real.sqrt (ht ^ 2 + wd ^ 2)) * Real.logb 2 (Fintype.card G) /
        (ht + wd)) := by
    rw [tight_value_eq P F hF0, hPF ht wd hh0.le]
  have hVL := tight_value_lt P L' hpos hLprice
  have hVS := tight_value_lt P S hpos hSprice
  linarith

end

end InnerProduct

#print axioms InnerProduct.charTable_rigid_large
