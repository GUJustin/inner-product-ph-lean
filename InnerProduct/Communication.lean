import InnerProduct.Defs

/-!
# From Walsh–Hadamard rigidity to `IP ∉ PH^cc`

Razborov's criterion, proved with Razborov–Smolensky probabilistic polynomials over `F_3`.

* `LowRank R f` says that `f : α → β → ZMod 3` is a sum of at most `R` products
  `a i x * b i y`; it implies `(Matrix.of f).rank ≤ R`.
* `approx c φ` replaces every OR gate of the rectangle formula `φ` by
  `1 - ∏_{i<k} (1 - ℓ_i(z)^2)`, where the linear forms `ℓ_i` have the coefficient vectors
  `c i : Fin S → ZMod 3`, and every AND gate by the De Morgan dual. All gates share the same
  forms; the union bound does not need independence between gates.
* `approx_err` bounds, for every entry, the number of `c` for which `approx c φ` is wrong by
  `φ.size * 3^(S*k) / 3^k`, and `approx_lowRank` bounds the rank of every `approx c φ`.
* The main theorem averages over `c`, forms `J - 2 Z`, and compares the ranks asymptotically.
-/

namespace InnerProduct

open Finset

/-! ### Low-rank functions -/

section LowRank

variable {α β : Type}

/-- `f` is a sum of at most `R` products `a i x * b i y`. -/
def LowRank (R : ℕ) (f : α → β → ZMod 3) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → α → ZMod 3) (b : ι → β → ZMod 3),
    Fintype.card ι ≤ R ∧ ∀ x y, f x y = ∑ i, a i x * b i y

theorem LowRank.mono {R R' : ℕ} {f : α → β → ZMod 3} (h : LowRank R f) (hR : R ≤ R') :
    LowRank R' f := by
  obtain ⟨ι, _, a, b, hc, hf⟩ := h
  exact ⟨ι, inferInstance, a, b, hc.trans hR, hf⟩

theorem LowRank.congr {R : ℕ} {f g : α → β → ZMod 3} (hf : LowRank R f)
    (h : ∀ x y, f x y = g x y) : LowRank R g := by
  have : f = g := funext fun x => funext fun y => h x y
  exact this ▸ hf

theorem LowRank.zero : LowRank 0 (fun (_ : α) (_ : β) => (0 : ZMod 3)) :=
  ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, by simp, fun x y => by simp⟩

theorem LowRank.rankOne (u : α → ZMod 3) (v : β → ZMod 3) :
    LowRank 1 (fun x y => u x * v y) :=
  ⟨Unit, inferInstance, fun _ => u, fun _ => v, by simp, fun x y => by simp⟩

theorem LowRank.const (t : ZMod 3) : LowRank 1 (fun (_ : α) (_ : β) => t) :=
  (LowRank.rankOne (fun _ => t) (fun _ => 1)).congr fun _ _ => mul_one t

theorem LowRank.add {R S : ℕ} {f g : α → β → ZMod 3} (hf : LowRank R f) (hg : LowRank S g) :
    LowRank (R + S) (fun x y => f x y + g x y) := by
  obtain ⟨ι, _, a, b, hc, hfe⟩ := hf
  obtain ⟨κ, _, a', b', hc', hge⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a a', Sum.elim b b', ?_, fun x y => ?_⟩
  · rw [Fintype.card_sum]; omega
  · beta_reduce
    rw [Fintype.sum_sum_type, hfe, hge]
    simp

theorem LowRank.smul {R : ℕ} {f : α → β → ZMod 3} (hf : LowRank R f) (t : ZMod 3) :
    LowRank R (fun x y => t * f x y) := by
  obtain ⟨ι, _, a, b, hc, hfe⟩ := hf
  refine ⟨ι, inferInstance, fun i x => t * a i x, b, hc, fun x y => ?_⟩
  beta_reduce
  rw [hfe, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem LowRank.mul {R S : ℕ} {f g : α → β → ZMod 3} (hf : LowRank R f) (hg : LowRank S g) :
    LowRank (R * S) (fun x y => f x y * g x y) := by
  obtain ⟨ι, _, a, b, hc, hfe⟩ := hf
  obtain ⟨κ, _, a', b', hc', hge⟩ := hg
  refine ⟨ι × κ, inferInstance, fun p x => a p.1 x * a' p.2 x, fun p y => b p.1 y * b' p.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul hc hc'
  · beta_reduce
    rw [hfe, hge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem LowRank.sub {R S : ℕ} {f g : α → β → ZMod 3} (hf : LowRank R f) (hg : LowRank S g) :
    LowRank (R + S) (fun x y => f x y - g x y) :=
  (hf.add (hg.smul (-1))).congr fun x y => by ring

theorem LowRank.sum_aux {R : ℕ} (K : ℕ) : ∀ (f : Fin K → α → β → ZMod 3),
    (∀ j, LowRank R (f j)) → LowRank (K * R) (fun x y => ∑ j, f j x y) := by
  induction K with
  | zero => exact fun f _ => (LowRank.zero.congr (by simp)).mono (by simp)
  | succ K ih =>
    intro f hf
    have h := (hf 0).add (ih (fun j => f j.succ) (fun j => hf j.succ))
    refine (h.congr fun x y => ?_).mono ?_
    · rw [Fin.sum_univ_succ]
    · exact le_of_eq (by ring)

theorem LowRank.sum {R K : ℕ} {f : Fin K → α → β → ZMod 3} (hf : ∀ j, LowRank R (f j)) :
    LowRank (K * R) (fun x y => ∑ j, f j x y) :=
  LowRank.sum_aux K f hf

theorem LowRank.prod_aux {R : ℕ} (k : ℕ) : ∀ (f : Fin k → α → β → ZMod 3),
    (∀ j, LowRank R (f j)) → LowRank (R ^ k) (fun x y => ∏ j, f j x y) := by
  induction k with
  | zero => exact fun f _ => ((LowRank.const 1).congr (by simp)).mono (by simp)
  | succ k ih =>
    intro f hf
    have h := (hf 0).mul (ih (fun j => f j.succ) (fun j => hf j.succ))
    refine (h.congr fun x y => ?_).mono ?_
    · rw [Fin.prod_univ_succ]
    · exact le_of_eq (pow_succ' R k).symm

theorem LowRank.prod {R k : ℕ} {f : Fin k → α → β → ZMod 3} (hf : ∀ j, LowRank R (f j)) :
    LowRank (R ^ k) (fun x y => ∏ j, f j x y) :=
  LowRank.prod_aux k f hf

/-- A low-rank function gives a matrix of low rank. -/
theorem LowRank.rank_le [Fintype α] [Fintype β] {R : ℕ} {f : α → β → ZMod 3}
    (hf : LowRank R f) : (Matrix.of f).rank ≤ R := by
  obtain ⟨ι, _, a, b, hc, hfe⟩ := hf
  have : Matrix.of f = (Matrix.of fun x i => a i x) * (Matrix.of fun i y => b i y) := by
    ext x y
    simp [Matrix.mul_apply, hfe]
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans hc)

end LowRank

/-! ### Truth values, linear forms and the OR replacement -/

open Classical in
/-- `1` if `P` holds and `0` otherwise. -/
noncomputable def bit (P : Prop) : ZMod 3 := if P then 1 else 0

theorem bit_pos {P : Prop} (h : P) : bit P = 1 := by
  unfold bit; exact ite_eq_left h

theorem bit_neg {P : Prop} (h : ¬ P) : bit P = 0 := by
  unfold bit; exact ite_eq_right h

theorem bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [bit_pos ⟨hP, hQ⟩, bit_pos hP, bit_pos hQ, mul_one]
    · rw [bit_neg (fun h => hQ h.2), bit_pos hP, bit_neg hQ, mul_zero]
  · rw [bit_neg (fun h => hP h.1), bit_neg hP, zero_mul]

theorem bit_not (P : Prop) : bit (¬ P) = 1 - bit P := by
  by_cases hP : P
  · rw [bit_neg (not_not.mpr hP), bit_pos hP, sub_self]
  · rw [bit_pos hP, bit_neg hP, sub_zero]

theorem bit_congr {P Q : Prop} (h : P ↔ Q) : bit P = bit Q := by
  rw [propext h]

/-- Coordinate `j` of `v`, extended by zero beyond `S`. -/
def coef {S : ℕ} (v : Fin S → ZMod 3) (j : ℕ) : ZMod 3 :=
  if h : j < S then v ⟨j, h⟩ else 0

/-- The linear form with coefficient vector `v`, applied to the first `K` inputs. -/
def lin {S K : ℕ} (v : Fin S → ZMod 3) (z : Fin K → ZMod 3) : ZMod 3 :=
  ∑ j : Fin K, coef v j * z j

/-- The Razborov–Smolensky replacement `1 - ∏_i (1 - ℓ_i(z)^2)` for an OR gate. -/
def orApprox {k S K : ℕ} (c : Fin k → Fin S → ZMod 3) (z : Fin K → ZMod 3) : ZMod 3 :=
  1 - ∏ i, (1 - lin (c i) z ^ 2)

theorem coef_add {S : ℕ} (v w : Fin S → ZMod 3) (j : ℕ) :
    coef (v + w) j = coef v j + coef w j := by
  unfold coef; split_ifs <;> simp

theorem coef_sub {S : ℕ} (v w : Fin S → ZMod 3) (j : ℕ) :
    coef (v - w) j = coef v j - coef w j := by
  unfold coef; split_ifs <;> simp

theorem lin_add {S K : ℕ} (v w : Fin S → ZMod 3) (z : Fin K → ZMod 3) :
    lin (v + w) z = lin v z + lin w z := by
  simp only [lin, coef_add, add_mul, Finset.sum_add_distrib]

theorem lin_sub {S K : ℕ} (v w : Fin S → ZMod 3) (z : Fin K → ZMod 3) :
    lin (v - w) z = lin v z - lin w z := by
  simp only [lin, coef_sub, sub_mul, Finset.sum_sub_distrib]

theorem lin_single {S K : ℕ} (z : Fin K → ZMod 3) (j0 : Fin K) (hz : z j0 = 1) (e : Fin S)
    (he : (e : ℕ) = j0) (a : ZMod 3) : lin (Pi.single e a) z = a := by
  unfold lin
  rw [Finset.sum_eq_single j0]
  · have h : (j0 : ℕ) < S := he ▸ e.2
    have hc : coef (Pi.single e a) j0 = a := by
      rw [coef, dite_eq_left h]
      have : (⟨j0, h⟩ : Fin S) = e := Fin.ext he.symm
      rw [this, Pi.single_eq_same]
    rw [hc, hz, mul_one]
  · intro j _ hj
    have hc : coef (Pi.single e a) j = 0 := by
      rw [coef]
      split_ifs with h
      · have hne : (⟨j, h⟩ : Fin S) ≠ e := fun heq => hj (Fin.ext (by rw [← he, ← heq]))
        simp [hne]
      · rfl
    rw [hc, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j0) h

/-- For a fixed vector `z` with a coordinate equal to one, a uniform linear form vanishes on
exactly a third of the coefficient vectors. -/
theorem card_lin_zero {S K : ℕ} (hKS : K ≤ S) (z : Fin K → ZMod 3) (j0 : Fin K)
    (hz : z j0 = 1) :
    (univ.filter fun v : Fin S → ZMod 3 => lin v z = 0).card * 3 = 3 ^ S := by
  let e : Fin S := ⟨j0, lt_of_lt_of_le j0.2 hKS⟩
  have he : (e : ℕ) = j0 := rfl
  have hfib : ∀ a : ZMod 3, (univ.filter fun v : Fin S → ZMod 3 => lin v z = a).card =
      (univ.filter fun v : Fin S → ZMod 3 => lin v z = 0).card := by
    intro a
    refine Finset.card_equiv (Equiv.subRight (Pi.single e a)) fun v => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show lin v z = a ↔ lin (v - Pi.single e a) z = 0
    rw [lin_sub, lin_single z j0 hz e he, sub_eq_zero]
  calc (univ.filter fun v : Fin S → ZMod 3 => lin v z = 0).card * 3
      = ∑ _a : ZMod 3, (univ.filter fun v : Fin S → ZMod 3 => lin v z = 0).card := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
    _ = ∑ a : ZMod 3, (univ.filter fun v : Fin S → ZMod 3 => lin v z = a).card :=
        Finset.sum_congr rfl fun a _ => (hfib a).symm
    _ = (univ : Finset (Fin S → ZMod 3)).card :=
        (Finset.card_eq_sum_card_fiberwise (f := fun v : Fin S → ZMod 3 => lin v z)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm
    _ = 3 ^ S := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_filter_forall {V : Type} [Fintype V] (P : V → Prop)
    [DecidablePred P] (k : ℕ) :
    (univ.filter fun c : Fin k → V => ∀ i, P (c i)).card = (univ.filter P).card ^ k := by
  have : (univ.filter fun c : Fin k → V => ∀ i, P (c i)) =
      Fintype.piFinset fun _ => univ.filter P := by
    ext c; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp

theorem zmod3_key (a : ZMod 3) : 1 - a ^ 2 = 0 ↔ a ≠ 0 := by
  revert a; decide

theorem card_seeds (k S : ℕ) : Fintype.card (Fin k → Fin S → ZMod 3) = 3 ^ (S * k) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul]

/-- The OR replacement errs, on fixed true inputs, for at most a `3^{-k}` fraction of the
coefficient choices. -/
theorem orApprox_err {k S K : ℕ} (hKS : K ≤ S) (t : Fin K → Prop) :
    (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
      orApprox c (fun j => bit (t j)) ≠ bit (∃ j, t j)).card * 3 ^ k ≤ 3 ^ (S * k) := by
  by_cases h : ∃ j, t j
  · obtain ⟨j0, hj0⟩ := h
    have hex : ∃ j, t j := ⟨j0, hj0⟩
    have hset : (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
        orApprox c (fun j => bit (t j)) ≠ bit (∃ j, t j)) =
        univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          ∀ i, lin (c i) (fun j => bit (t j)) = 0 := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [bit_pos hex, orApprox, ne_eq, sub_eq_self]
      simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, zmod3_key, not_exists,
        not_not]
    apply le_of_eq
    rw [hset, card_filter_forall (fun v : Fin S → ZMod 3 => lin v (fun j => bit (t j)) = 0) k,
      ← mul_pow, card_lin_zero hKS _ j0 (bit_pos hj0), ← pow_mul]
  · have hz : (fun j => bit (t j)) = fun _ => 0 :=
      funext fun j => bit_neg (fun hj => h ⟨j, hj⟩)
    have hc : ∀ c : Fin k → Fin S → ZMod 3, orApprox c (fun j => bit (t j)) = bit (∃ j, t j) := by
      intro c
      rw [hz, bit_neg h]
      simp [orApprox, lin]
    simp [hc]

/-! ### The approximating polynomial of a formula -/

section Approx

variable {α β : Type}

/-- Replace each OR gate by `orApprox c` and each AND gate by its De Morgan dual. -/
noncomputable def approx {k S : ℕ} (c : Fin k → Fin S → ZMod 3) :
    RectFormula α β → α → β → ZMod 3
  | .rect A B, x, y => bit (x ∈ A) * bit (y ∈ B)
  | .corect A B, x, y => 1 - bit (x ∈ A) * bit (y ∈ B)
  | .and f, x, y => 1 - orApprox c (fun j => 1 - approx c (f j) x y)
  | .or f, x, y => orApprox c (fun j => approx c (f j) x y)

theorem approx_rect {k S : ℕ} (c : Fin k → Fin S → ZMod 3) (A : Set α) (B : Set β) (x : α)
    (y : β) : approx c (.rect A B) x y = bit (x ∈ A) * bit (y ∈ B) := by
  simp only [approx]

theorem approx_corect {k S : ℕ} (c : Fin k → Fin S → ZMod 3) (A : Set α) (B : Set β) (x : α)
    (y : β) : approx c (.corect A B) x y = 1 - bit (x ∈ A) * bit (y ∈ B) := by
  simp only [approx]

theorem approx_and {k S K : ℕ} (c : Fin k → Fin S → ZMod 3) (f : Fin K → RectFormula α β)
    (x : α) (y : β) :
    approx c (.and f) x y = 1 - orApprox c (fun j => 1 - approx c (f j) x y) := by
  simp only [approx]

theorem approx_or {k S K : ℕ} (c : Fin k → Fin S → ZMod 3) (f : Fin K → RectFormula α β)
    (x : α) (y : β) : approx c (.or f) x y = orApprox c (fun j => approx c (f j) x y) := by
  simp only [approx]

theorem size_pos (φ : RectFormula α β) : 1 ≤ φ.size := by
  cases φ <;> simp only [RectFormula.size] <;> omega

theorem size_child {K : ℕ} (f : Fin K → RectFormula α β) (j : Fin K) :
    (f j).size ≤ ∑ i, (f i).size :=
  Finset.single_le_sum (f := fun i => (f i).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem fanin_le {K : ℕ} (f : Fin K → RectFormula α β) : K ≤ ∑ i, (f i).size := by
  have : ∑ _i : Fin K, 1 ≤ ∑ i, (f i).size := Finset.sum_le_sum fun i _ => size_pos (f i)
  simpa using this

/-! #### Error bound -/

/-- For every entry, the number of coefficient choices for which the approximation is wrong is at
most `φ.size * 3^(S*k) / 3^k`. -/
theorem approx_err {k S : ℕ} (φ : RectFormula α β) (hφ : φ.size ≤ S) (x : α) (y : β) :
    (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
      approx c φ x y ≠ bit (φ.eval x y)).card * 3 ^ k ≤ φ.size * 3 ^ (S * k) := by
  induction φ with
  | rect A B =>
    have hc : ∀ c : Fin k → Fin S → ZMod 3,
        approx c (.rect A B) x y = bit ((RectFormula.rect A B).eval x y) := by
      intro c
      rw [approx_rect]
      show _ = bit (x ∈ A ∧ y ∈ B)
      rw [bit_and]
    simp [hc]
  | corect A B =>
    have hc : ∀ c : Fin k → Fin S → ZMod 3,
        approx c (.corect A B) x y = bit ((RectFormula.corect A B).eval x y) := by
      intro c
      rw [approx_corect]
      show _ = bit (¬ (x ∈ A ∧ y ∈ B))
      rw [bit_not, bit_and]
    simp [hc]
  | @and K f ih =>
    simp only [RectFormula.size] at hφ
    have hK : K ≤ S := by have := fanin_le f; omega
    have hchild : ∀ j, (f j).size ≤ S := fun j => by have := size_child f j; omega
    have hsub : (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          approx c (.and f) x y ≠ bit ((RectFormula.and f).eval x y)) ⊆
        (univ.biUnion fun j => univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          approx c (f j) x y ≠ bit ((f j).eval x y)) ∪
        univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          orApprox c (fun j => bit (¬ (f j).eval x y)) ≠ bit (∃ j, ¬ (f j).eval x y) := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and] at hc ⊢
      by_cases h1 : ∃ j, approx c (f j) x y ≠ bit ((f j).eval x y)
      · exact Or.inl h1
      · right
        intro h2
        apply hc
        have h1' : ∀ j, approx c (f j) x y = bit ((f j).eval x y) :=
          fun j => not_not.mp (not_exists.mp h1 j)
        have hfun : (fun j => 1 - approx c (f j) x y) = fun j => bit (¬ (f j).eval x y) :=
          funext fun j => by rw [h1' j, bit_not]
        calc approx c (.and f) x y = 1 - orApprox c (fun j => 1 - approx c (f j) x y) :=
              approx_and c f x y
          _ = 1 - orApprox c (fun j => bit (¬ (f j).eval x y)) := by rw [hfun]
          _ = 1 - bit (∃ j, ¬ (f j).eval x y) := by rw [h2]
          _ = bit (¬ ∃ j, ¬ (f j).eval x y) := (bit_not _).symm
          _ = bit (∀ j, (f j).eval x y) := bit_congr not_exists_not
    have hE := orApprox_err (k := k) hK (fun j => ¬ (f j).eval x y)
    calc (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          approx c (.and f) x y ≠ bit ((RectFormula.and f).eval x y)).card * 3 ^ k
        ≤ (∑ j, (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
              approx c (f j) x y ≠ bit ((f j).eval x y)).card +
            (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
              orApprox c (fun j => bit (¬ (f j).eval x y)) ≠
                bit (∃ j, ¬ (f j).eval x y)).card) * 3 ^ k := by
          apply Nat.mul_le_mul_right
          refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
          exact Nat.add_le_add_right Finset.card_biUnion_le _
      _ = ∑ j, (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
              approx c (f j) x y ≠ bit ((f j).eval x y)).card * 3 ^ k +
            (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
              orApprox c (fun j => bit (¬ (f j).eval x y)) ≠
                bit (∃ j, ¬ (f j).eval x y)).card * 3 ^ k := by
          rw [add_mul, Finset.sum_mul]
      _ ≤ ∑ j, (f j).size * 3 ^ (S * k) + 3 ^ (S * k) :=
          add_le_add (Finset.sum_le_sum fun j _ => ih j (hchild j)) hE
      _ = (RectFormula.and f).size * 3 ^ (S * k) := by
          simp only [RectFormula.size]
          rw [add_mul, one_mul, Finset.sum_mul, add_comm]
  | @or K f ih =>
    simp only [RectFormula.size] at hφ
    have hK : K ≤ S := by have := fanin_le f; omega
    have hchild : ∀ j, (f j).size ≤ S := fun j => by have := size_child f j; omega
    have hsub : (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          approx c (.or f) x y ≠ bit ((RectFormula.or f).eval x y)) ⊆
        (univ.biUnion fun j => univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          approx c (f j) x y ≠ bit ((f j).eval x y)) ∪
        univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          orApprox c (fun j => bit ((f j).eval x y)) ≠ bit (∃ j, (f j).eval x y) := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and] at hc ⊢
      by_cases h1 : ∃ j, approx c (f j) x y ≠ bit ((f j).eval x y)
      · exact Or.inl h1
      · right
        intro h2
        apply hc
        have h1' : ∀ j, approx c (f j) x y = bit ((f j).eval x y) :=
          fun j => not_not.mp (not_exists.mp h1 j)
        have hfun : (fun j => approx c (f j) x y) = fun j => bit ((f j).eval x y) :=
          funext h1'
        calc approx c (.or f) x y = orApprox c (fun j => approx c (f j) x y) := approx_or c f x y
          _ = orApprox c (fun j => bit ((f j).eval x y)) := by rw [hfun]
          _ = bit (∃ j, (f j).eval x y) := h2
    have hE := orApprox_err (k := k) hK (fun j => (f j).eval x y)
    calc (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
          approx c (.or f) x y ≠ bit ((RectFormula.or f).eval x y)).card * 3 ^ k
        ≤ (∑ j, (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
              approx c (f j) x y ≠ bit ((f j).eval x y)).card +
            (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
              orApprox c (fun j => bit ((f j).eval x y)) ≠
                bit (∃ j, (f j).eval x y)).card) * 3 ^ k := by
          apply Nat.mul_le_mul_right
          refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
          exact Nat.add_le_add_right Finset.card_biUnion_le _
      _ = ∑ j, (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
              approx c (f j) x y ≠ bit ((f j).eval x y)).card * 3 ^ k +
            (univ.filter fun c : Fin k → Fin S → ZMod 3 =>
              orApprox c (fun j => bit ((f j).eval x y)) ≠
                bit (∃ j, (f j).eval x y)).card * 3 ^ k := by
          rw [add_mul, Finset.sum_mul]
      _ ≤ ∑ j, (f j).size * 3 ^ (S * k) + 3 ^ (S * k) :=
          add_le_add (Finset.sum_le_sum fun j _ => ih j (hchild j)) hE
      _ = (RectFormula.or f).size * 3 ^ (S * k) := by
          simp only [RectFormula.size]
          rw [add_mul, one_mul, Finset.sum_mul, add_comm]

/-! #### Rank bound -/

/-- The rank bound after `t` layers: `(5 S^2)^((3k+3)^t)`. -/
def G (S k t : ℕ) : ℕ := (5 * S ^ 2) ^ ((3 * k + 3) ^ t)

theorem G_ge {S k t : ℕ} (hS : 1 ≤ S) : 5 * S ^ 2 ≤ G S k t := by
  have hA : 1 ≤ 5 * S ^ 2 := by have := Nat.one_le_pow 2 S hS; omega
  have he : 1 ≤ (3 * k + 3) ^ t := Nat.one_le_pow _ _ (by omega)
  calc 5 * S ^ 2 = (5 * S ^ 2) ^ 1 := (pow_one _).symm
    _ ≤ (5 * S ^ 2) ^ ((3 * k + 3) ^ t) := Nat.pow_le_pow_right hA he

theorem G_five {S k t : ℕ} (hS : 1 ≤ S) : 5 ≤ G S k t := by
  have := Nat.one_le_pow 2 S hS
  have := G_ge (k := k) (t := t) hS
  omega

theorem G_mono {S k t t' : ℕ} (hS : 1 ≤ S) (h : t ≤ t') : G S k t ≤ G S k t' := by
  have hA : 1 ≤ 5 * S ^ 2 := by have := Nat.one_le_pow 2 S hS; omega
  exact Nat.pow_le_pow_right hA (Nat.pow_le_pow_right (by omega) h)

theorem G_step {S k t R : ℕ} (hS : 1 ≤ S) (hR : R ≤ G S k t) :
    2 + (1 + (S * (R + 1)) ^ 2) ^ k ≤ G S k (1 + t) := by
  have hAg := G_ge (k := k) (t := t) hS
  have hg5 := G_five (k := k) (t := t) hS
  have hGt : G S k (1 + t) = G S k t ^ (3 * k + 3) := by
    simp only [G]
    rw [add_comm 1 t, pow_succ (3 * k + 3) t, pow_mul (5 * S ^ 2) ((3 * k + 3) ^ t) (3 * k + 3)]
  generalize G S k t = g at hR hAg hg5 hGt
  have h1 : 1 + (S * (R + 1)) ^ 2 ≤ g ^ 3 := by
    have hR1 : R + 1 ≤ 2 * g := by omega
    calc 1 + (S * (R + 1)) ^ 2 ≤ 1 + (S * (2 * g)) ^ 2 := by gcongr
      _ ≤ 5 * S ^ 2 * g ^ 2 := by
          have hSg : 1 ≤ S * g := by nlinarith
          have h2 : 1 ≤ (S * g) ^ 2 := Nat.one_le_pow _ _ hSg
          have e1 : (S * (2 * g)) ^ 2 = 4 * (S * g) ^ 2 := by ring
          have e2 : 5 * S ^ 2 * g ^ 2 = 5 * (S * g) ^ 2 := by ring
          rw [e1, e2]; omega
      _ ≤ g * g ^ 2 := by gcongr
      _ = g ^ 3 := by ring
  have h3 : 125 ≤ g ^ 3 := by
    calc 125 = 5 ^ 3 := by norm_num
      _ ≤ g ^ 3 := Nat.pow_le_pow_left hg5 3
  have h4 : 1 ≤ g ^ (3 * k) := Nat.one_le_pow _ _ (by omega)
  rw [hGt]
  calc 2 + (1 + (S * (R + 1)) ^ 2) ^ k ≤ 2 + (g ^ 3) ^ k := by gcongr
    _ = 2 + g ^ (3 * k) := by rw [← pow_mul]
    _ ≤ g ^ (3 * k) * 125 := by omega
    _ ≤ g ^ (3 * k) * g ^ 3 := Nat.mul_le_mul_left _ h3
    _ = g ^ (3 * k + 3) := by rw [pow_add]

theorem LowRank.or_gate {k S K R : ℕ} (c : Fin k → Fin S → ZMod 3) (hKS : K ≤ S)
    {Z : Fin K → α → β → ZMod 3} (hZ : ∀ j, LowRank R (Z j)) :
    LowRank (1 + (1 + (S * R) ^ 2) ^ k) (fun x y => orApprox c (fun j => Z j x y)) := by
  have hlin : ∀ i, LowRank (S * R) (fun x y => lin (c i) (fun j => Z j x y)) := fun i =>
    ((LowRank.sum (fun j => (hZ j).smul (coef (c i) j))).congr fun x y => rfl).mono
      (Nat.mul_le_mul_right _ hKS)
  have hsq : ∀ i, LowRank (1 + (S * R) ^ 2)
      (fun x y => 1 - lin (c i) (fun j => Z j x y) ^ 2) := fun i =>
    (((LowRank.const 1).sub ((hlin i).mul (hlin i))).congr fun x y => by ring).mono
      (le_of_eq (by ring))
  exact ((LowRank.const 1).sub (LowRank.prod hsq)).congr fun x y => rfl

/-- Every choice of coefficients gives a function of rank at most `G S k (depth φ)`. -/
theorem approx_lowRank {k S : ℕ} (c : Fin k → Fin S → ZMod 3) (hS : 1 ≤ S)
    (φ : RectFormula α β) (hφ : φ.size ≤ S) : LowRank (G S k φ.depth) (approx c φ) := by
  induction φ with
  | rect A B =>
    refine ((LowRank.rankOne (fun x => bit (x ∈ A)) (fun y => bit (y ∈ B))).congr
      fun x y => (approx_rect c A B x y).symm).mono ?_
    have := G_five (k := k) (t := (RectFormula.rect A B : RectFormula α β).depth) hS
    omega
  | corect A B =>
    refine (((LowRank.const 1).sub
      (LowRank.rankOne (fun x => bit (x ∈ A)) (fun y => bit (y ∈ B)))).congr
      fun x y => (approx_corect c A B x y).symm).mono ?_
    have := G_five (k := k) (t := (RectFormula.corect A B : RectFormula α β).depth) hS
    omega
  | @and K f ih =>
    simp only [RectFormula.size] at hφ
    have hK : K ≤ S := by have := fanin_le f; omega
    have hchild : ∀ j, (f j).size ≤ S := fun j => by have := size_child f j; omega
    set t := univ.sup fun i => (f i).depth with ht
    have hdep : (RectFormula.and f).depth = 1 + t := by simp only [RectFormula.depth, ht]
    have hZ : ∀ j, LowRank (G S k t) (approx c (f j)) := fun j =>
      (ih j (hchild j)).mono (G_mono hS (Finset.le_sup (f := fun i => (f i).depth)
        (Finset.mem_univ j)))
    have hZ' : ∀ j, LowRank (1 + G S k t) (fun x y => 1 - approx c (f j) x y) := fun j =>
      (LowRank.const 1).sub (hZ j)
    have hor := LowRank.or_gate c hK hZ'
    have hfin := ((LowRank.const 1).sub hor).congr fun x y => (approx_and c f x y).symm
    rw [hdep]
    refine hfin.mono ?_
    have := G_step (k := k) hS (le_refl (G S k t))
    rw [add_comm 1 (G S k t)]
    omega
  | @or K f ih =>
    simp only [RectFormula.size] at hφ
    have hK : K ≤ S := by have := fanin_le f; omega
    have hchild : ∀ j, (f j).size ≤ S := fun j => by have := size_child f j; omega
    set t := univ.sup fun i => (f i).depth with ht
    have hdep : (RectFormula.or f).depth = 1 + t := by simp only [RectFormula.depth, ht]
    have hZ : ∀ j, LowRank (G S k t) (approx c (f j)) := fun j =>
      (ih j (hchild j)).mono (G_mono hS (Finset.le_sup (f := fun i => (f i).depth)
        (Finset.mem_univ j)))
    have hor := (LowRank.or_gate c hK hZ).congr fun x y => (approx_or c f x y).symm
    rw [hdep]
    refine hor.mono ?_
    have := G_step (k := k) hS (le_refl (G S k t))
    have hmono : (1 + (S * G S k t) ^ 2) ^ k ≤ (1 + (S * (G S k t + 1)) ^ 2) ^ k := by
      gcongr
      omega
    omega

end Approx

/-! ### Averaging -/

theorem exists_good {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] (bad : Ω → ι → Prop)
    [∀ ω i, Decidable (bad ω i)] (a b : ℕ)
    (h : ∀ i, (univ.filter fun ω => bad ω i).card * a ≤ b * Fintype.card Ω) :
    ∃ ω, (univ.filter fun i => bad ω i).card * a ≤ b * Fintype.card ι := by
  have hsum : ∑ ω, (univ.filter fun i => bad ω i).card =
      ∑ i, (univ.filter fun ω => bad ω i).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hle : ∑ ω : Ω, (univ.filter fun i => bad ω i).card * a ≤
      ∑ _ω : Ω, b * Fintype.card ι := by
    rw [← Finset.sum_mul, hsum, Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    calc ∑ i, (univ.filter fun ω => bad ω i).card * a ≤ ∑ _i : ι, b * Fintype.card Ω :=
          Finset.sum_le_sum fun i _ => h i
      _ = Fintype.card Ω * (b * Fintype.card ι) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨ω, hω⟩

/-! ### Asymptotics -/

theorem rank_bound_nat (S m d : ℕ) (hS : S < 2 ^ (m + 1)) :
    1 + G S (m + 9) d ≤ 2 ^ ((2 * m + 5) * (3 * m + 30) ^ d + 1) := by
  have h1 : 5 * S ^ 2 ≤ 2 ^ (2 * m + 5) := by
    have hsq : S ^ 2 < (2 ^ (m + 1)) ^ 2 := Nat.pow_lt_pow_left hS (by norm_num)
    have e : (2 ^ (m + 1)) ^ 2 * 8 = 2 ^ (2 * m + 5) := by ring
    have h5 : 5 * S ^ 2 ≤ 5 * (2 ^ (m + 1)) ^ 2 := Nat.mul_le_mul_left 5 hsq.le
    have h8 : 5 * (2 ^ (m + 1)) ^ 2 ≤ (2 ^ (m + 1)) ^ 2 * 8 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by norm_num)
    rw [← e]; exact h5.trans h8
  have h2 : G S (m + 9) d ≤ 2 ^ ((2 * m + 5) * (3 * m + 30) ^ d) := by
    simp only [G]
    rw [pow_mul 2 (2 * m + 5) ((3 * m + 30) ^ d),
      show 3 * (m + 9) + 3 = 3 * m + 30 by ring]
    exact Nat.pow_le_pow_left h1 _
  have h3 : 1 ≤ 2 ^ ((2 * m + 5) * (3 * m + 30) ^ d) := Nat.one_le_two_pow
  rw [pow_succ]
  omega

theorem eventually_bound (d c : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, (m : ℝ) ≤ Real.logb 2 n ^ c →
      (((2 * m + 5) * (3 * m + 30) ^ d + 1 : ℕ) : ℝ) ≤ Real.sqrt n / 8 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < Real.log 2 ^ (c * (d + 1)) / (8 * 34 ^ (d + 1)) := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop ((c * (d + 1) : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound hε
  have hlo' : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Real.log (n : ℝ) ^ ((c * (d + 1) : ℕ) : ℝ)‖ ≤
        Real.log 2 ^ (c * (d + 1)) / (8 * 34 ^ (d + 1)) * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [hlo', Filter.eventually_ge_atTop 2] with n hn hn2
  intro m hm
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hL : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hx
  have hY : 1 ≤ Real.logb 2 n ^ c := one_le_pow₀ hL
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h1 : Real.log n ^ (c * (d + 1)) ≤
      Real.log 2 ^ (c * (d + 1)) / (8 * 34 ^ (d + 1)) * Real.sqrt n := by
    have h := hn
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hlogn _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 2 : ℝ)), ← Real.sqrt_eq_rpow] at h
    exact h
  have hnat : (2 * m + 5) * (3 * m + 30) ^ d + 1 ≤ (3 * m + 31) ^ (d + 1) := by
    have h1 : (3 * m + 30) ^ d ≤ (3 * m + 31) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : 1 ≤ (3 * m + 30) ^ d := Nat.one_le_pow _ _ (by omega)
    have h3 : (2 * m + 5) * (3 * m + 30) ^ d ≤ (2 * m + 5) * (3 * m + 31) ^ d :=
      Nat.mul_le_mul_left _ h1
    have h4 : (2 * m + 6) * (3 * m + 31) ^ d ≤ (3 * m + 31) * (3 * m + 31) ^ d :=
      Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]
    nlinarith
  have hcast : (((2 * m + 5) * (3 * m + 30) ^ d + 1 : ℕ) : ℝ) ≤ (3 * (m : ℝ) + 31) ^ (d + 1) := by
    exact_mod_cast hnat
  have hl2p : Real.log 2 ^ (c * (d + 1)) ≠ 0 := pow_ne_zero _ hl2.ne'
  calc (((2 * m + 5) * (3 * m + 30) ^ d + 1 : ℕ) : ℝ) ≤ (3 * (m : ℝ) + 31) ^ (d + 1) := hcast
    _ ≤ (34 * Real.logb 2 n ^ c) ^ (d + 1) := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
    _ = 34 ^ (d + 1) * (Real.log n ^ (c * (d + 1)) / Real.log 2 ^ (c * (d + 1))) := by
        rw [← Real.log_div_log, mul_pow, ← pow_mul, div_pow]
    _ ≤ 34 ^ (d + 1) * (Real.log 2 ^ (c * (d + 1)) / (8 * 34 ^ (d + 1)) * Real.sqrt n /
          Real.log 2 ^ (c * (d + 1))) := by gcongr
    _ = Real.sqrt n / 8 := by field_simp

/-! ### The main theorem -/

theorem not_inPHcc_of_walshRigid
    (h : ∀ᶠ n in Filter.atTop, WalshRigidAt (ZMod 3) n ⌊(2:ℝ) ^ (Real.sqrt n / 8)⌋₊) :
    ¬ InPHcc ip := by
  rintro ⟨d, c, hc⟩
  obtain ⟨n, ⟨hrig, φ, hdep, hsize, hφ⟩, hbig⟩ := ((h.and hc).and (eventually_bound d c)).exists
  have hS1 : 1 ≤ φ.size := size_pos φ
  generalize hSdef : φ.size = S at hsize hS1
  -- the number of linear forms per gate
  have hm1 : 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 (by omega)
  have hm2 : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by norm_num) S
  generalize Nat.log 2 S = m at hm1 hm2
  have hmL : (m : ℝ) ≤ Real.logb 2 n ^ c := by
    have h2 : (2 : ℝ) ^ (m : ℝ) ≤ 2 ^ (Real.logb 2 n ^ c) := by
      rw [Real.rpow_natCast]
      calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (S : ℝ) := by exact_mod_cast hm1
        _ ≤ _ := hsize
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).mp h2
  have hk : 200 * S ≤ 3 ^ (m + 9) := by
    have e1 : 2 ^ (m + 9) ≤ 3 ^ (m + 9) := Nat.pow_le_pow_left (by norm_num) _
    have e2 : 2 ^ (m + 9) = 2 ^ m * 512 := by rw [pow_add]; norm_num
    have e3 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
    rw [e2] at e1
    rw [e3] at hm2
    linarith
  -- averaging over the coefficient choices
  have herr : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      (univ.filter fun c0 : Fin (m + 9) → Fin S → ZMod 3 =>
        approx c0 φ p.1 p.2 ≠ bit (φ.eval p.1 p.2)).card * 3 ^ (m + 9) ≤
        S * Fintype.card (Fin (m + 9) → Fin S → ZMod 3) := by
    intro p
    have := approx_err (k := m + 9) φ hSdef.le p.1 p.2
    rw [hSdef] at this
    rw [card_seeds]
    exact this
  obtain ⟨c0, hc0⟩ := exists_good
    (fun (c0 : Fin (m + 9) → Fin S → ZMod 3) (p : (Fin n → Bool) × (Fin n → Bool)) =>
      approx c0 φ p.1 p.2 ≠ bit (φ.eval p.1 p.2)) (3 ^ (m + 9)) S herr
  have hcard : Fintype.card ((Fin n → Bool) × (Fin n → Bool)) = 4 ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
    norm_num
  have hc0' : (univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
      approx c0 φ p.1 p.2 ≠ bit (φ.eval p.1 p.2)).card * 3 ^ (m + 9) ≤ S * 4 ^ n := by
    rw [← hcard]; exact hc0
  generalize hB : (univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
    approx c0 φ p.1 p.2 ≠ bit (φ.eval p.1 p.2)).card = B at hc0'
  have hB200 : B * 200 ≤ 4 ^ n := by
    have h1 := Nat.mul_le_mul_left B hk
    have h2 : B * 200 * S ≤ 4 ^ n * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  -- the low-rank approximation of the Walsh matrix
  have hZrank : LowRank (G S (m + 9) φ.depth) (approx c0 φ) :=
    approx_lowRank c0 (by omega) φ hSdef.le
  have hLrank : LowRank (1 + G S (m + 9) φ.depth) (fun x y => 1 - 2 * approx c0 φ x y) :=
    (LowRank.const 1).sub (hZrank.smul 2)
  have hLr : (Matrix.of fun x y => 1 - 2 * approx c0 φ x y).rank ≤
      ⌊(2:ℝ) ^ (Real.sqrt n / 8)⌋₊ := by
    refine hLrank.rank_le.trans ?_
    have h1 : 1 + G S (m + 9) φ.depth ≤ 1 + G S (m + 9) d :=
      Nat.add_le_add_left (G_mono (by omega) hdep) 1
    refine (h1.trans (rank_bound_nat S m d hm2)).trans ?_
    apply Nat.le_floor
    push_cast
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact_mod_cast hbig m hmL
  have hham := hrig _ hLr
  have hdist : hammingDist (Matrix.of fun x y => 1 - 2 * approx c0 φ x y) (walsh (ZMod 3) n)
      ≤ B := by
    rw [← hB]
    unfold hammingDist
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro hZ
    apply hp
    simp only [Matrix.of_apply, walsh, hZ]
    by_cases hb : ip n p.1 p.2 = true
    · rw [ite_eq_left hb, bit_pos ((hφ p.1 p.2).mpr hb)]; ring
    · rw [ite_eq_right hb, bit_neg (fun he => hb ((hφ p.1 p.2).mp he))]; ring
  refine absurd hham (not_lt.mpr ?_)
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hB' : (B : ℝ) * 200 ≤ 4 ^ n := by exact_mod_cast hB200
  calc (hammingDist (Matrix.of fun x y => 1 - 2 * approx c0 φ x y) (walsh (ZMod 3) n) : ℝ)
      ≤ (B : ℝ) := by exact_mod_cast hdist
    _ ≤ 4 ^ n / 100 := by linarith

end InnerProduct

#print axioms InnerProduct.not_inPHcc_of_walshRigid
