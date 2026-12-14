import InnerProduct.Boost

/-! Weighted approximation of a gate, with different rank budgets for its inputs. -/
namespace InnerProduct.Quant
open Finset Real Upper
noncomputable section
variable {X Y : Type} {m k : ℕ} {B : ℝ}

def anyBit (a : Fin m → X × Y → Bool) (z : X × Y) : Bool :=
  decide (∃ i, a i z = true)

def test (c : Fin k → Fin m → F) (a : Fin m → X × Y → Bool) (z : X × Y) :=
  orApprox c (fun i => Upper.bit F (a i z))

def out (c : Fin k → Fin m → F) (a : Fin m → X × Y → Bool) (z : X × Y) :=
  decide (test c a z = 1)

theorem out_eq (c : Fin k → Fin m → F) (a : Fin m → X × Y → Bool) (z : X × Y) :
    Upper.bit F (out c a z) = test c a z := by
  let l := fun i => lin (c i) (fun j => Upper.bit F (a j z))
  have hh : test c a z = 0 ∨ test c a z = 1 := by
    change 1 - ∏ i, (1-l i ^ 2) = 0 ∨ 1 - ∏ i, (1-l i ^ 2) = 1
    by_cases h : ∃ i, l i ≠ 0
    · obtain ⟨i,hi⟩ := h
      right
      rw [prod_eq_zero (mem_univ i) ((zmod3_key _).mpr hi),sub_zero]
    · push Not at h
      left
      simp [h]
  rcases hh with h|h <;> simp [Upper.bit,out,h]

theorem test_rank (c : Fin k → Fin m → F) (a : Fin m → X × Y → Bool)
    (r : Fin m → ℝ) (ha : ∀ i, Cheap F (r i) (a i))
    (hB : 1 ≤ B) (hs : (∑ i, (2:ℝ)^(r i)) ≤ 2^B) :
    Cheap F (k*(2*B+1)+1) (out c a) := by
  let l := fun i (z : X × Y) => lin (c i) (fun j => Upper.bit F (a j z))
  have hl (i) : LR (2^B) (l i) := by
    apply LR.mono _ hs
    unfold l lin
    generalize (univ : Finset (Fin m)) = s
    induction s using Finset.induction_on with
    | empty => simp; exact ⟨Empty,inferInstance,fun _ _ => 0,fun _ _ => 0,by simp,by simp⟩
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      exact (LR.scale (ha j) _).add ih
  have hf (i) : LR ((2:ℝ)^(2*B+1)) (fun z => 1-l i z ^ 2) := by
    simp only [sq,sub_eq_add_neg]
    apply LR.mono (LR.cong ((LR.const 1).add (((hl i).mul (hl i)).scale (-1)))
      (fun _ => by simp))
    rw [two_mul, rpow_add (by norm_num : (0:ℝ)<2),rpow_one,
      ← rpow_add (by norm_num : (0:ℝ)<2) B B]
    linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ B+B by linarith)]
  have hp (s : Finset (Fin k)) :
      LR ((2:ℝ)^((s.card:ℝ)*(2*B+1))) (fun z => ∏ i ∈ s, (1-l i z ^ 2)) := by
    induction s using Finset.induction_on with
    | empty => simp; exact LR.const _
    | @insert i s hi ih =>
      simp only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
        add_comm (s.card:ℝ) 1,add_mul,one_mul,rpow_add (by norm_num : (0:ℝ)<2) (2*B+1)]
      exact (hf i).mul ih
  have h := hp univ
  rw [card_univ,Fintype.card_fin] at h
  unfold Cheap
  refine (((LR.const 1).add (h.scale (-1))).cong ?_).mono ?_
  · intro z
    rw [out_eq]
    simp [test,orApprox,l,sub_eq_add_neg]
  · rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one]
    linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ (k:ℝ)*(2*B+1) by positivity)]

variable [Fintype X] [Fintype Y]
theorem test_error (a : Fin m → X × Y → Bool) (k : ℕ)
    {e : ℝ} (he : 1 ≤ e*3^k) (w : X × Y → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ c : Fin k → Fin m → F, err w (out c a) (anyBit a) ≤ e * ∑ z, w z := by
  classical
  have hh (z) : (#{c : Fin k → Fin m → F | test c a z ≠ bit (∃ i, a i z = true)} : ℝ) ≤
      e * Fintype.card (Fin k → Fin m → F) := by
    have eq (j) : Upper.bit F (a j z) = bit (a j z = true) := by
      cases a j z <;> simp [Upper.bit,bit]
    simp only [test,eq,card_seeds]
    have hc := orApprox_err (k:=k) (le_refl m) (fun i => a i z = true)
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<3^k by positivity)
    refine le_trans (b:=(3:ℝ)^(m*k)) ?_ ?_
    · exact_mod_cast hc
    · push_cast
      nlinarith [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ 3^(m*k) by positivity)]
  obtain ⟨c,hc⟩ := average (fun c z => test c a z ≠ bit (∃ i, a i z = true)) hh w hw
  refine ⟨c,le_trans (sum_le_sum fun z _ => ?_) hc⟩
  by_cases eq : test c a z = bit (∃ i, a i z = true)
  · by_cases h : ∃ i, a i z = true
    · simp [out,anyBit,eq,h,bit_pos]
    · simp [out,anyBit,eq,h,bit_neg]
  · simp [eq]; split <;> simp [hw]

def flipIf (d : Bool) (a : X × Y → Bool) (z : X × Y) := if d then !a z else a z

omit [Fintype X] [Fintype Y] in
theorem flip_rank {a : X × Y → Bool} {r : ℝ} (d : Bool) (hr : 0 ≤ r)
    (ha : Cheap F r a) : Cheap F (r+1) (flipIf d a) := by
  cases d
  · exact ha.mono (by linarith)
  · exact complement ha hr

theorem flip_err (d : Bool) (w : X × Y → ℝ) (a b : X × Y → Bool) :
    err w (flipIf d a) (flipIf d b) = err w a b := by
  cases d <;> simp [err,flipIf]

theorem gate (d : Bool) (b : Fin m → X × Y → Bool)
    {e : ℝ} (he : 1 ≤ e*3^k)
    (r u : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i, Good F (r i) (u i) (b i)) (hu : ∑ i, u i ≤ e)
    (hB : 1 ≤ B) (hs : (∑ i, (2:ℝ)^(r i+1)) ≤ 2^B) :
    Good F (k*(2*B+1)+1+1) (e+e)
      (flipIf d (anyBit (fun i => flipIf d (b i)))) := by
  intro w hw
  choose a ca ea using fun i => ha i w hw
  let A := fun i => flipIf d (a i)
  let D := fun i => flipIf d (b i)
  obtain ⟨c,hc⟩ := test_error A k he w hw
  have hc' := test_rank c A (fun i => r i+1) (fun i => flip_rank d (hr i) (ca i)) hB hs
  refine ⟨_,flip_rank d (by positivity) hc',?_⟩
  rw [flip_err,add_mul]
  refine (err_triangle hw _ (anyBit A) (anyBit D)).trans (add_le_add hc ?_)
  have h1 : err w (anyBit A) (anyBit D) ≤ ∑ i, err w (A i) (D i) := by
    unfold err
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    have hn (i : Fin m) (_ : i ∈ univ) :
        0 ≤ if A i z = D i z then (0:ℝ) else w z := by split <;> simp [hw]
    split
    · exact sum_nonneg hn
    · rename_i h
      have hdiff : ∃ i, A i z ≠ D i z := by
        by_contra! hh
        exact h (by simp only [anyBit,hh])
      obtain ⟨i,hi⟩ := hdiff
      have hb := single_le_sum hn (mem_univ i)
      simp [hi] at hb
      exact hb
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu (sum_nonneg fun z _ => hw z)))
  rw [sum_mul]
  exact sum_le_sum fun i _ => (flip_err d w _ _).trans_le (ea i)

end
end InnerProduct.Quant
