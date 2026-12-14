import InnerProduct.Gate
import InnerProduct.DepthBudget

namespace InnerProduct
open Finset Real Upper
variable {X Y : Type}

namespace RectFormula

/-- Count terminal nodes. A nullary gate is a constant leaf. -/
def leaves : RectFormula X Y → ℕ
  | .rect _ _ | .corect _ _ => 1
  | .and f | .or f => max 1 (∑ i, leaves (f i))

theorem leaves_pos (φ : RectFormula X Y) : 1 ≤ φ.leaves := by
  cases φ <;> simp [leaves]

open Classical in
noncomputable def value (φ : RectFormula X Y) (z : X × Y) := decide (φ.eval z.1 z.2)

@[simp] theorem value_iff (φ : RectFormula X Y) (z : X × Y) :
    φ.value z = true ↔ φ.eval z.1 z.2 := by simp [value]

end RectFormula
namespace Quant
open RectFormula
noncomputable section
variable {m k d : ℕ} {t : ℝ}

def tol (k : ℕ) := exp (-(k:ℝ)) + exp (-(k:ℝ))

theorem test_tol (k : ℕ) : 1 ≤ exp (-(k:ℝ))*3^k := by
  rw [exp_neg,one_le_inv_mul₀ (exp_pos _),← mul_one (k:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _

variable [Fintype X] [Fintype Y]
theorem subtree (hk : 1 ≤ k) (ht : 1 ≤ t) (he : tol k ≤ 1/4)
    (f : Fin m → RectFormula X Y) (dual : Bool)
    (ih : ∀ i, Good F (budget k t d (f i).leaves) (tol k) (f i).value) :
    Good F (budget k t (d+1) (max 1 (∑ i, (f i).leaves) : ℕ)) (tol k)
      (flipIf dual (anyBit (fun i => flipIf dual (f i).value))) := by
  let u := fun i => ((f i).leaves : ℝ)
  let s : ℝ := (max 1 (∑ i, (f i).leaves) : ℕ)
  have hu (i) : 1 ≤ u i := by unfold u; exact_mod_cast (f i).leaves_pos
  have hs : 1 ≤ s := by unfold s; exact_mod_cast le_max_left _ _
  have hsum : ∑ i, u i ≤ s := by
    unfold s u; rw [← Nat.cast_sum]; exact_mod_cast le_max_right _ _
  have hi (i) : u i ≤ s := (single_le_sum (f:=u) (fun j _ => by linarith [hu j])
    (mem_univ i)).trans hsum
  have hw : ∑ i, u i/s ≤ 1 := by
    rw [← sum_div]; exact (div_le_one (by linarith : 0 < s)).mpr hsum
  let r := fun i => (trials k s (u i) : ℝ)*(budget k t d (u i)+2)
  let e := fun i => exp (-(k:ℝ)) * (u i/s)
  have hv (i) : 1 ≤ budget k t d (u i) := base hk ht (hu i)
  have hr (i) : 0 ≤ r i := mul_nonneg (Nat.cast_nonneg _) (by linarith [hv i])
  have ha (i) : Good F (r i) (e i) (f i).value := by
    have h : Good F (budget k t d (u i)) (1/2-1/4) (f i).value := by
      intro w hn
      obtain ⟨a,c,ea⟩ := ih i w hn
      exact ⟨a,c,ea.trans (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun z _ => hn z))⟩
    intro w hn
    obtain ⟨a,c,ea⟩ := amplify (g:=1/4) (by norm_num) (by norm_num)
      (by linarith [hv i]) h (trials k s (u i)) w hn
    exact ⟨a,c,ea.trans (mul_le_mul_of_nonneg_right (trials_error k (hu i) (hi i))
      (sum_nonneg fun z _ => hn z))⟩
  have h1 : ∑ i, e i ≤ exp (-(k:ℝ)) := by
    unfold e; rw [← mul_sum]
    exact mul_le_of_le_one_right (exp_pos _).le hw
  have h2 : (∑ i, (2:ℝ)^(r i+1)) ≤ 2^(allowance k t d s) := by
    refine le_trans (sum_le_sum fun i _ => trials_rank (d:=d) hk ht (hu i) (hi i)) ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) hw
  obtain ⟨hb,ho⟩ := overhead (d:=d) hk ht hs
  exact (gate dual _ (test_tol k) r e hr ha h1 hb h2).mono ho

omit [Fintype X] [Fintype Y] in
theorem leaf (A : Set X) (B : Set Y) : Cheap F 0 (rect A B).value := by
  classical
  unfold Cheap
  rw [rpow_zero]
  refine ⟨Unit,inferInstance,fun _ x => bit (x ∈ A),fun _ y => bit (y ∈ B),by simp,?_⟩
  intro z
  simp [Upper.bit,eval,bit,ite_and]; split_ifs <;> simp_all

omit [Fintype X] [Fintype Y] in
theorem any_true (a : Fin m → X × Y → Bool) (z : X × Y) :
    anyBit a z = true ↔ ∃ i, a i z = true := decide_eq_true_iff

theorem neg_true (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

theorem formula_rank (hk : 1 ≤ k) (ht : 1 ≤ t) (he : tol k ≤ 1/4)
    (φ : RectFormula X Y) (hd : φ.depth ≤ d) :
    Good F (budget k t d φ.leaves) (tol k) φ.value := by
  have hn : 0 ≤ tol k := by unfold tol; positivity
  induction φ generalizing d with
  | rect A B =>
    apply Good.exact _ hn
    exact (leaf A B).mono (by rw [leaves]; exact le_trans zero_le_one (base hk ht (by simp)))
  | corect A B =>
    have eq : (corect A B).value = fun z => !(rect A B).value z := by
      funext z; apply Bool.eq_iff_iff.mpr; simp only [value_iff,eval,neg_true]
    rw [eq,leaves]
    apply Good.exact _ hn
    exact (complement (leaf A B) le_rfl).mono (by simpa using base (d:=d) hk ht (le_refl (1:ℝ)))
  | @or m f ih =>
    rw [depth] at hd
    cases d with
    | zero => omega
    | succ d =>
      have hh (i) := ih i (d:=d) (le_trans (le_sup (f:=fun j => (f j).depth) (mem_univ i))
        (by omega))
      have eq : (or f).value = flipIf false (anyBit (fun i => flipIf false (f i).value)) := by
        funext z; apply Bool.eq_iff_iff.mpr; simp only [value_iff,eval,flipIf,any_true,Bool.false_eq_true,↓reduceIte]
      rw [eq,leaves]
      exact subtree hk ht he f false hh
  | @and m f ih =>
    rw [depth] at hd
    cases d with
    | zero => omega
    | succ d =>
      have hh (i) := ih i (d:=d) (le_trans (le_sup (f:=fun j => (f j).depth) (mem_univ i))
        (by omega))
      have eq : (and f).value = flipIf true (anyBit (fun i => flipIf true (f i).value)) := by
        funext z; apply Bool.eq_iff_iff.mpr; simp only [value_iff,eval,flipIf,any_true,neg_true,↓reduceIte,not_exists,not_not]
      rw [eq,leaves]
      exact subtree hk ht he f true hh

end
end Quant
end InnerProduct
