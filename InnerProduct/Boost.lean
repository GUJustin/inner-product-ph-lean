import InnerProduct.UpperRandom
import InnerProduct.Communication

/-! Amplification for arbitrary entry weights. After each round multiply
the weights on correct and incorrect predictions by 1-g+g² and 1+g+g².
Their product is at least one. With weighted error at most 1/2-g the
total weight contracts by a factor at most 1-g². Any Boolean decision
on the resulting losses has log rank at most k(r+2) after k rounds. -/
namespace InnerProduct.Quant
open Finset Real Upper
noncomputable section
abbrev F := ZMod 3
variable {X Y : Type} {r s : ℝ} {a b c : X × Y → Bool}

theorem complement (ha : Cheap F r a) (hr : 0 ≤ r) :
    Cheap F (r+1) (fun z => !a z) := by
  unfold Cheap at *
  refine (((LR.const 1).add (ha.scale (-1))).cong ?_).mono ?_
  · intro z
    cases he : a z <;> simp [Upper.bit,he]
  · rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one]
    linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hr]

theorem branch (ha : Cheap F r a) (hb : Cheap F s b) (hc : Cheap F s c)
    (hr : 0 ≤ r) :
    Cheap F (s+(r+2)) (fun z => if a z then b z else c z) := by
  have h := complement ha hr
  unfold Cheap at *
  refine (((hb.mul ha).add (hc.mul h)).cong ?_).mono ?_
  · intro z
    cases he : a z <;> simp [Upper.bit,he]
  · rw [rpow_add (by norm_num : (0:ℝ)<2) s, rpow_add (by norm_num : (0:ℝ)<2) r 2,
      rpow_add (by norm_num : (0:ℝ)<2) r 1]
    norm_num
    nlinarith [show (0:ℝ) ≤ 2^s * 2^r by positivity]

variable [Fintype X] [Fintype Y]

/-- Average an entrywise error estimate against arbitrary weights. -/
theorem average {Ω Z : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z]
    (bad : Ω → Z → Prop) [∀ i, DecidablePred (bad i)] [∀ z, DecidablePred (fun i => bad i z)]
    {e : ℝ} (h : ∀ z, (#{i | bad i z} : ℝ) ≤ e * Fintype.card Ω)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∃ i, (∑ z, if bad i z then w z else 0) ≤ e * ∑ z, w z := by
  by_contra! hh
  have hh' := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset Ω).Nonempty)
    (fun i _ => hh i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm,mul_sum,mul_sum] at hh'
  refine (not_le.mpr hh') (sum_le_sum fun z _ => ?_)
  simp only [← sum_filter, sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right (h z) (hw z)]

/-- The two possible labels carry losses whose product stays at least one.
Each new prediction reduces the weighted loss of the true labels. -/
def update (g : ℝ) (b : Bool) (v : Bool → ℝ) (i : Bool) :=
  v i * (1 - g + g^2 + if b = i then 0 else 2*g)

theorem boost_aux {g : ℝ} (hg : 0 < g) (hu : g ≤ 1/2) (hr : 0 ≤ r)
    (h : Good F r (1/2-g) b) (w : X × Y → ℝ) (hw : ∀ z, 0 ≤ w z) (k : ℕ) :
    ∃ v : X × Y → Bool → ℝ,
      (∀ f : (Bool → ℝ) → Bool, Cheap F (k*(r+2)) (fun z => f (v z))) ∧
      (∀ z i, 0 ≤ v z i) ∧ (∀ z, 1 ≤ v z false * v z true) ∧
      (∑ z, w z * v z (b z)) ≤ exp (k * (-(g^2))) * ∑ z, w z := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 1,fun f => ?_,by simp,by simp,by simp⟩
    simp only [Nat.cast_zero,zero_mul,rpow_zero,Cheap]
    exact LR.const _
  | succ k ih =>
    obtain ⟨v,hv,hp,hv1,he⟩ := ih
    let u := fun z => w z * v z (b z)
    have hn (z) : 0 ≤ u z := mul_nonneg (hw z) (hp z _)
    obtain ⟨a,ha,ea⟩ := h u hn
    refine ⟨fun z => update g (a z) (v z),fun f => ?_,?_,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]
      apply LR.cong (branch ha (hv (fun t => f (update g true t)))
        (hv (fun t => f (update g false t))) hr)
      intro z
      cases e : a z <;> simp [e]
    · intro z i
      apply mul_nonneg (hp z i)
      split <;> nlinarith
    · intro z
      have hprod : update g (a z) (v z) false * update g (a z) (v z) true =
          v z false * v z true * (1+g^2+g^4) := by
        cases a z <;> simp [update] <;> ring
      rw [hprod]
      exact one_le_mul_of_one_le_of_one_le (hv1 z) (by nlinarith [sq_nonneg (g^2)])
    · have eq : (∑ z, w z * update g (a z) (v z) (b z)) =
          (1-g+g^2) * ∑ z, u z + 2*g * err u a b := by
        unfold err
        rw [mul_sum,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        unfold update u
        split <;> ring
      rw [eq,Nat.cast_succ,add_mul (k:ℝ),one_mul,exp_add,mul_comm (exp _),mul_assoc (exp _)]
      calc
        _ ≤ (1-g^2) * ∑ z, u z := by linarith [mul_le_mul_of_nonneg_left ea hg.le]
        _ ≤ exp (-(g^2)) * ∑ z, u z := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (-(g^2))]) (sum_nonneg fun z _ => hn z)
        _ ≤ _ := mul_le_mul_of_nonneg_left he (exp_pos _).le

theorem amplify {g : ℝ} (hg : 0 < g) (hu : g ≤ 1/2) (hr : 0 ≤ r)
    (h : Good F r (1/2-g) b) (k : ℕ) :
    Good F (k*(r+2)) (exp (k * (-(g^2)))) b := by
  intro w hw
  obtain ⟨v,hv,hp,hv1,he⟩ := boost_aux hg hu hr h w hw k
  refine ⟨_,hv (fun t => decide (1 ≤ t false)), le_trans ?_ he⟩
  unfold err
  refine sum_le_sum fun z _ => ?_
  split
  · exact mul_nonneg (hw z) (hp z _)
  · rename_i hne
    apply le_mul_of_one_le_right (hw z)
    cases e : b z <;> simp [e] at hne ⊢
    · exact hne
    · nlinarith [hv1 z, hp z true]

end
end InnerProduct.Quant
