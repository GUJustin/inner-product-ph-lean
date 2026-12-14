import InnerProduct.UpperDiff
import InnerProduct.UpperWeights

/-! Greedy signing and the weighted cost of approximating a parity. -/
namespace InnerProduct.Upper
open Finset
noncomputable section
variable {X Y : Type} {K : Type*} [Field K]

variable {I : Type}

theorem odd_add (x y : ℤ) : oddBit (x+y) = (oddBit x ^^ oddBit y) := by
  unfold oddBit
  by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;>
    simp [hx,hy] <;> omega

theorem odd_step (a b : Bool) : oddBit (step a b) = b := by cases a <;> cases b <;> rfl

theorem odd_count (s : Finset I) (sg sg' : I → Bool) (B : I → X × Y → Bool) (z : X × Y) :
    oddBit (count s sg B z) = oddBit (count s sg' B z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [count]
  | @insert i s hi ih =>
    unfold count at *
    rw [sum_insert hi,sum_insert hi,odd_add,odd_add,odd_step,odd_step,ih]

variable [Fintype I]

def parity (B : I → X × Y → Bool) (z : X × Y) :=
  oddBit (count univ (fun _ => true) B z)

theorem parity_xor (A B : I → X × Y → Bool) :
    parity (fun i z => A i z ^^ B i z) = fun z => parity A z ^^ parity B z := by
  classical
  funext z
  unfold parity count
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [oddBit]
  | @insert i s hi ih =>
    simp only [sum_insert hi,odd_add,odd_step,ih]
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

variable [Fintype X] [Fintype Y]
theorem err_parity {w : X × Y → ℝ} (hw : ∀ z, 0 ≤ w z) (B : I → X × Y → Bool) :
    err w (fun _ => false) (parity B) ≤ ∑ i, err w (fun _ => false) (B i) := by
  classical
  unfold parity count
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [err,oddBit]
  | @insert i s hi ih =>
    simp only [sum_insert hi,odd_add,odd_step]
    refine le_trans ?_ (add_le_add le_rfl ih)
    unfold err
    rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    beta_reduce
    cases B i z <;> simp
    split_ifs <;> linarith [hw z]

def energy (w : X × Y → ℝ) (v : X × Y → ℤ) := ∑ z, w z * (v z : ℝ)^2

omit [Fintype I] in
/-- At each step the two possible signs have average cost equal to the
old cost plus the mass of the new bit. Choose the cheaper sign. -/
theorem signing (w : X × Y → ℝ) (s : Finset I) (B : I → X × Y → Bool) :
    ∃ sg, energy w (count s sg B) ≤ ∑ i ∈ s, err w (fun _ => false) (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => true,by simp [energy,count]⟩
  | @insert i s hi ih =>
    obtain ⟨sg,h⟩ := ih
    let v := fun b => count (insert i s) (Function.update sg i b) B
    have eq (b : Bool) (z : X × Y) : v b z = step b (B i z) + count s sg B z := by
      unfold v count
      rw [sum_insert hi,Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    have he : energy w (v true) + energy w (v false) =
        2 * (err w (fun _ => false) (B i) + energy w (count s sg B)) := by
      unfold energy err
      rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [eq,eq]
      cases B i z <;> simp [step] <;> ring
    rw [sum_insert hi]
    by_cases hle : energy w (v true) ≤ energy w (v false)
    · exact ⟨Function.update sg i true, show energy w (v true) ≤ _ by linarith⟩
    · exact ⟨Function.update sg i false, show energy w (v false) ≤ _ by linarith⟩

theorem outside_sq {D : ℝ} (hD : 0 ≤ D) {i : ℤ}
    (h : ¬ (- (⌊D⌋₊ : ℤ) ≤ i ∧ i ≤ (⌊D⌋₊ : ℤ))) : D^2 ≤ (i : ℝ)^2 := by
  have hn := Nat.lt_floor_add_one D
  rcases lt_or_ge (i:ℝ) 0 with hi | hi
  · have hh : (⌊D⌋₊:ℝ) + 1 ≤ -(i:ℝ) := by
      have hi' : i < 0 := by exact_mod_cast hi
      exact_mod_cast (show (⌊D⌋₊:ℤ) + 1 ≤ -i by omega)
    nlinarith
  · have hh : (⌊D⌋₊:ℝ) + 1 ≤ (i:ℝ) := by
      have hi' : 0 ≤ i := by exact_mod_cast hi
      exact_mod_cast (show (⌊D⌋₊:ℤ) + 1 ≤ i by omega)
    nlinarith

theorem err_window {w : X × Y → ℝ} (hw : ∀ z, 0 ≤ w z) {D : ℝ} (hD : 0 ≤ D)
    (sg : I → Bool) (B : I → X × Y → Bool) (g : ℤ → Bool)
    (hg : ∀ i : ℤ, - (⌊D⌋₊ : ℤ) ≤ i → i ≤ (⌊D⌋₊ : ℤ) → g i = oddBit i) :
    D^2 * err w (fun z => g (count univ sg B z)) (parity B) ≤ energy w (count univ sg B) := by
  unfold err energy
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  simp only [parity,odd_count univ (fun _ => true) sg B z]
  split
  · rw [mul_zero]; exact mul_nonneg (hw z) (sq_nonneg _)
  · rename_i h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (outside_sq hD (fun ⟨l,u⟩ => h (hg _ l u))) (hw z)

omit [Fintype X] [Fintype Y] in
theorem signed_rank {r : ℝ} (hr : 1 ≤ r) (hk : (Fintype.card I : ℝ) ≤ 2^r)
    (sg : I → Bool) (B : I → X × Y → Bool) (hb : ∀ i, Cheap K (4*r) (B i))
    (d : ℕ) (g : ℤ → K) (hd : Degree g d) :
    LR (2^(6*r*d)) (fun z => g (count univ sg B z)) := by
  refine (count_rank univ sg B hb d g hd).mono ?_
  rw [card_univ,Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (2:ℝ)^(r+4*r) + (2:ℝ)^(r+4*r) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
      exact add_le_add (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith))
        (Real.one_le_rpow (by norm_num) (by linarith))) (mul_le_mul_of_nonneg_right hk (by positivity))
    _ = (2:ℝ)^(r+4*r+1) := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2) _ 1,Real.rpow_one];ring
    _ ≤ _ := pow_mono (by linarith)

end
end InnerProduct.Upper
