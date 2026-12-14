import InnerProduct.Defs

/-!
# The translated-basis argument for small groups

This file holds the parts of the small-order case of the character-table rigidity theorem
that do not mention characters.

* `count_bound` is the translated-basis argument for an abstract matrix `F` with rows indexed
  by a finite commutative group `X` and columns by a finite additive group `G`. The hypotheses
  are that every entry is nonzero, that `F (ψ * χ) (g + h) = F ψ (g + h) * F χ g * F χ h`, and
  that `F` has a left inverse. For every matrix `L` of rank at most `r` and every `c ≤ |G|` it
  gives `|X| |G| c ≤ |X| |G| r + c² s`, where `s` is the number of entries in which `L` and `F`
  differ.
* `small_numerics` turns `r ≤ 2^{√m/2}` and `m = log₂ N < 81` into `r ≤ 22` and `2r ≤ N`.
* `final_arith` combines the two into `N²/100 < s`.
-/

namespace InnerProduct

open Module

/-- Keep the columns `e j + h` of a row and multiply column `j` by `d j`. -/
def twistRestrict {G K : Type*} [AddCommGroup G] [Field K] {c : ℕ} (e : Fin c → G) (h : G)
    (d : Fin c → K) : (G → K) →ₗ[K] (Fin c → K) where
  toFun v j := d j * v (e j + h)
  map_add' v w := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] lemma twistRestrict_apply {G K : Type*} [AddCommGroup G] [Field K] {c : ℕ}
    (e : Fin c → G) (h : G) (d : Fin c → K) (v : G → K) (j : Fin c) :
    twistRestrict e h d v j = d j * v (e j + h) := rfl

/-- A linearly independent family of rows bounds the rank from below. -/
lemma card_le_rank_of_linearIndependent_rows {ι X G K : Type*} [Fintype ι] [Fintype X]
    [Fintype G] [Field K] (L : Matrix X G K) (f : ι → X)
    (hf : LinearIndependent K (fun i => L (f i))) :
    Fintype.card ι ≤ L.rank := by
  rw [Matrix.rank_eq_finrank_span_row, ← finrank_span_eq_card hf]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨f i, rfl⟩

/-- The translated-basis count. Choose `c` columns `e j`, and `c` rows `a i` on which `F` is
invertible. For every translate `(ψ, h)` the rows `ψ * a i` restricted to the columns
`e j + h` are again independent, so at least `c - r` of them meet a change. Summing over all
`|X| |G|` translates counts every change exactly `c²` times. -/
theorem count_bound {X G K : Type*} [CommGroup X] [AddCommGroup G] [Fintype X] [Fintype G]
    [DecidableEq G] [Field K] [DecidableEq K]
    (F L : Matrix X G K)
    (hmul : ∀ (ψ χ : X) (g h : G), F (ψ * χ) (g + h) = F ψ (g + h) * (F χ g * F χ h))
    (hne : ∀ χ g, F χ g ≠ 0)
    (P : Matrix G X K) (hP : P * F = 1)
    {r c : ℕ} (hc : c ≤ Fintype.card G) (hr : L.rank ≤ r) :
    Fintype.card X * Fintype.card G * c ≤
      Fintype.card X * Fintype.card G * r + c * c * hammingDist L F := by
  classical
  -- `c` distinct columns
  obtain ⟨e⟩ : Nonempty (Fin c ↪ G) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  -- a maximal independent family of rows of `F` restricted to these columns
  obtain ⟨κ, a, -, hspan, hli⟩ :=
    exists_linearIndependent' K (fun (χ : X) (j : Fin c) => F χ (e j))
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  -- it has exactly `c` members, because `F` restricted to the columns has a left inverse
  have hk : Fintype.card κ = c := by
    apply le_antisymm
    · have := hli.fintype_card_le_finrank
      rw [Module.finrank_fin_fun K] at this
      exact this
    · have h1 : (P.submatrix e id) * (Matrix.of fun (χ : X) (j : Fin c) => F χ (e j)) = 1 := by
        have := Matrix.submatrix_mul P F (⇑e) id (⇑e) Function.bijective_id
        rw [hP, Matrix.submatrix_one (⇑e) e.injective] at this
        exact this.symm
      have h2 := Matrix.rank_mul_le_right (P.submatrix e id)
        (Matrix.of fun (χ : X) (j : Fin c) => F χ (e j))
      rw [h1, Matrix.rank_one, Fintype.card_fin, Matrix.rank_eq_finrank_span_row] at h2
      rw [← finrank_span_eq_card hli, hspan]
      exact h2
  -- the number of changes met by the translate `(ψ, h)`
  obtain ⟨bad, hbad⟩ : ∃ bad : X → G → ℕ, ∀ ψ h, bad ψ h = ∑ p : κ × Fin c,
      (if L (ψ * a p.1) (e p.2 + h) ≠ F (ψ * a p.1) (e p.2 + h) then 1 else 0) :=
    ⟨fun ψ h => ∑ p : κ × Fin c,
      (if L (ψ * a p.1) (e p.2 + h) ≠ F (ψ * a p.1) (e p.2 + h) then 1 else 0),
      fun _ _ => rfl⟩
  -- every translate meets at least `c - r` changes
  have key1 : ∀ (ψ : X) (h : G), c ≤ r + bad ψ h := by
    intro ψ h
    obtain ⟨T, hT⟩ : ∃ T : Finset κ, T = Finset.univ.filter fun i =>
        ∀ j, L (ψ * a i) (e j + h) = F (ψ * a i) (e j + h) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : Finset (κ × Fin c), S = Finset.univ.filter fun p =>
        L (ψ * a p.1) (e p.2 + h) ≠ F (ψ * a p.1) (e p.2 + h) := ⟨_, rfl⟩
    have hmemT : ∀ i, i ∈ T ↔ ∀ j, L (ψ * a i) (e j + h) = F (ψ * a i) (e j + h) := by
      intro i
      rw [hT]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmemS : ∀ p, p ∈ S ↔ L (ψ * a p.1) (e p.2 + h) ≠ F (ψ * a p.1) (e p.2 + h) := by
      intro p
      rw [hS]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    -- the good rows of the translate are independent, so there are at most `r` of them
    have hTr : T.card ≤ r := by
      have hli' : LinearIndependent K (fun i : T => L (ψ * a i.1)) := by
        apply LinearIndependent.of_comp (twistRestrict e h fun j => (F ψ (e j + h))⁻¹)
        have hw := (hli.units_smul fun i => Units.mk0 (F (a i) h) (hne _ _)).comp
          (Subtype.val : T → κ) Subtype.val_injective
        convert hw using 1
        funext i j
        have hiT := (hmemT i.1).1 i.2 j
        show (F ψ (e j + h))⁻¹ * L (ψ * a i.1) (e j + h) = F (a i.1) h * F (a i.1) (e j)
        rw [hiT, hmul, inv_mul_cancel_left₀ (hne _ _)]
        exact mul_comm _ _
      have := card_le_rank_of_linearIndependent_rows L (fun i : T => ψ * a i.1) hli'
      rw [Fintype.card_coe] at this
      exact this.trans hr
    -- every other row meets a change
    have hcover : (Finset.univ : Finset κ) ⊆ T ∪ S.image Prod.fst := by
      intro i _
      by_cases hi : ∀ j, L (ψ * a i) (e j + h) = F (ψ * a i) (e j + h)
      · exact Finset.mem_union_left _ ((hmemT i).2 hi)
      · push Not at hi
        obtain ⟨j, hj⟩ := hi
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), (hmemS (i, j)).2 hj, rfl⟩)
    have hSbad : S.card = bad ψ h := by
      rw [hbad, hS, Finset.card_filter]
    calc c = (Finset.univ : Finset κ).card := by rw [Finset.card_univ, hk]
      _ ≤ (T ∪ S.image Prod.fst).card := Finset.card_le_card hcover
      _ ≤ T.card + (S.image Prod.fst).card := Finset.card_union_le _ _
      _ ≤ r + S.card := Nat.add_le_add hTr Finset.card_image_le
      _ = r + bad ψ h := by rw [hSbad]
  -- each pair `(i, j)` sees every change exactly once as the translate varies
  have key2 : ∀ p : κ × Fin c, (∑ ψ : X, ∑ h : G,
      (if L (ψ * a p.1) (e p.2 + h) ≠ F (ψ * a p.1) (e p.2 + h) then 1 else 0)) =
        hammingDist L F := by
    intro p
    rw [hammingDist, Finset.card_filter, Fintype.sum_prod_type]
    refine Fintype.sum_equiv (Equiv.mulRight (a p.1)) _ _ fun ψ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft (e p.2)) _ _ fun h => ?_
    rfl
  have hsum : ∑ ψ : X, ∑ h : G, bad ψ h = c * c * hammingDist L F := by
    calc ∑ ψ : X, ∑ h : G, bad ψ h
        = ∑ ψ : X, ∑ h : G, ∑ p : κ × Fin c,
            (if L (ψ * a p.1) (e p.2 + h) ≠ F (ψ * a p.1) (e p.2 + h) then 1 else 0) := by
          simp only [hbad]
      _ = ∑ ψ : X, ∑ p : κ × Fin c, ∑ h : G,
            (if L (ψ * a p.1) (e p.2 + h) ≠ F (ψ * a p.1) (e p.2 + h) then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : κ × Fin c, ∑ ψ : X, ∑ h : G,
            (if L (ψ * a p.1) (e p.2 + h) ≠ F (ψ * a p.1) (e p.2 + h) then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ _p : κ × Fin c, hammingDist L F := Finset.sum_congr rfl fun p _ => key2 p
      _ = c * c * hammingDist L F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hk, Fintype.card_fin,
            smul_eq_mul]
  calc Fintype.card X * Fintype.card G * c = ∑ _ψ : X, ∑ _h : G, c := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
    _ ≤ ∑ ψ : X, ∑ h : G, (r + bad ψ h) :=
        Finset.sum_le_sum fun ψ _ => Finset.sum_le_sum fun h _ => key1 ψ h
    _ = Fintype.card X * Fintype.card G * r + ∑ ψ : X, ∑ h : G, bad ψ h := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          mul_assoc]
    _ = Fintype.card X * Fintype.card G * r + c * c * hammingDist L F := by rw [hsum]

/-- For `2 ≤ N`, `m = log₂ N < 81` and `r ≤ 2^{√m/2}` we have `r ≤ 22` and `2r ≤ N`. -/
lemma small_numerics {N r : ℕ} (hN : 2 ≤ N) (hm : Real.logb 2 N < 81)
    (hL : (r : ℝ) ≤ (2:ℝ) ^ (Real.sqrt (Real.logb 2 N) / 2)) :
    r ≤ 22 ∧ 2 * r ≤ N := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hm0 : 0 ≤ Real.logb 2 (N:ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hu0 : 0 ≤ Real.sqrt (Real.logb 2 (N:ℝ)) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (Real.logb 2 (N:ℝ)) ^ 2 = Real.logb 2 (N:ℝ) := Real.sq_sqrt hm0
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hsq : ((2:ℝ) ^ (Real.sqrt (Real.logb 2 (N:ℝ)) / 2)) ^ 2 =
      (2:ℝ) ^ Real.sqrt (Real.logb 2 (N:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  constructor
  · have hu9 : Real.sqrt (Real.logb 2 (N:ℝ)) < 9 := by
      rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 9)]
      have h81 : (9:ℝ) ^ 2 = 81 := by norm_num
      rw [h81]
      exact hm
    have h9 : (2:ℝ) ^ (9:ℝ) = 512 := by
      rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h512 : (2:ℝ) ^ Real.sqrt (Real.logb 2 (N:ℝ)) < 512 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hu9
      linarith
    have hr2 : (r:ℝ) ^ 2 < 512 := by
      have := pow_le_pow_left₀ hr0 hL 2
      linarith
    have h23 : (r:ℝ) < 23 := by nlinarith
    have : r < 23 := by exact_mod_cast h23
    omega
  · rcases Nat.lt_or_ge r 2 with hr | hr
    · omega
    · have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
      have h1 : (2:ℝ) ^ (1:ℝ) ≤ (2:ℝ) ^ (Real.sqrt (Real.logb 2 (N:ℝ)) / 2) := by
        rw [Real.rpow_one]
        linarith
      have hu1 : 1 ≤ Real.sqrt (Real.logb 2 (N:ℝ)) / 2 :=
        (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).1 h1
      have hexp : 1 + Real.sqrt (Real.logb 2 (N:ℝ)) / 2 ≤ Real.logb 2 (N:ℝ) := by
        nlinarith [mul_nonneg hu0 (by linarith : (0:ℝ) ≤ Real.sqrt (Real.logb 2 (N:ℝ)) / 2 - 1)]
      have h2 : (2:ℝ) ^ (1 + Real.sqrt (Real.logb 2 (N:ℝ)) / 2) ≤
          (2:ℝ) ^ Real.logb 2 (N:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one,
        Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1) hNpos] at h2
      have h3 : (2 * r : ℝ) ≤ N := by linarith
      exact_mod_cast h3

/-- The final arithmetic: the count with `c = 1` (if `r = 0`) or `c = 2r` gives
`N² ≤ 4rs ≤ 88s`, hence `N²/100 < s`. -/
lemma final_arith {N r s : ℕ} (hN : 2 ≤ N) (hr22 : r ≤ 22) (hr2N : 2 * r ≤ N)
    (hcount : ∀ c : ℕ, c ≤ N → N * N * c ≤ N * N * r + c * c * s) :
    (N : ℝ) ^ 2 / 100 < s := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN4 : (4:ℝ) ≤ (N:ℝ) ^ 2 := by nlinarith
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 100)]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have h1 := hcount 1 (by omega)
    have h2 : N * N ≤ s := by simpa using h1
    have h3 : (N:ℝ) * N ≤ s := by exact_mod_cast h2
    nlinarith
  · have h1 := hcount (2 * r) hr2N
    have h2 : (N:ℝ) * N * (2 * r) ≤ N * N * r + (2 * r) * (2 * r) * s := by exact_mod_cast h1
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hr22' : (r:ℝ) ≤ 22 := by exact_mod_cast hr22
    have h3 : (r:ℝ) * ((N:ℝ) ^ 2) ≤ r * (4 * r * s) := by nlinarith
    have h4 : (N:ℝ) ^ 2 ≤ 4 * r * s := le_of_mul_le_mul_left h3 (by linarith)
    have h5 : (r:ℝ) * s ≤ 22 * s := mul_le_mul_of_nonneg_right hr22' hs0
    nlinarith

end InnerProduct

#print axioms InnerProduct.count_bound
#print axioms InnerProduct.small_numerics
#print axioms InnerProduct.final_arith
