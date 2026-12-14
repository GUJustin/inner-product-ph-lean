import InnerProduct.Boost

/-! Lemma 3.1. Random translations give a weak approximation for every
weighting. Boost its accuracy before applying Theorem 1.2. -/
namespace InnerProduct
open Finset Real Upper
namespace Quant
noncomputable section
variable {n : ℕ}

abbrev Rigid (n : ℕ) := WalshRigidAt F n ⌊(2:ℝ) ^ (√(n:ℝ)/2)⌋₊

theorem factors {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X Y F) :
    LR A.rank (fun z : X × Y => A z.1 z.2) := by
  let V := Submodule.span F (Set.range A.col)
  let u : Y → V := fun y => ⟨A.col y,Submodule.subset_span ⟨y,rfl⟩⟩
  let B := Module.finBasis F V
  refine ⟨Fin (Module.finrank F V),inferInstance,fun i x => (B i).val x,
    fun i y => B.repr (u y) i,by rw [Fintype.card_fin,A.rank_eq_finrank_span_cols],
    fun z => ?_⟩
  have h := congrArg (fun v : V => v.val z.1) (B.sum_repr (u z.2))
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  exact h.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem positive_rank (A : Matrix (Word n) (Word n) F)
    (hs : ∀ x y, A x y = 1 ∨ A x y = -1) : 1 ≤ A.rank := by
  obtain ⟨I,t,a,b,h,e⟩ := factors A
  have hp : Nonempty I := by
    by_contra! hi
    let x : Word n := fun _ => false
    have he := e (x,x)
    simp at he
    rcases hs x x with h1|h1 <;> simp [h1] at he
  exact_mod_cast (show (1:ℝ) ≤ A.rank from le_trans (by exact_mod_cast Fintype.card_pos) h)

theorem translate (A : Matrix (Word n) (Word n) F)
    (hs : ∀ x y, A x y = 1 ∨ A x y = -1) {e : ℝ}
    (he : (hammingDist A (walsh F n) : ℝ) ≤ e * 4^n) :
    Good F (logb 2 (1+(A.rank:ℝ))) e (IP (id : Word n → Word n) id) := by
  let M := fun (s z : Word n × Word n) =>
    walsh F n z.1 s.2 * A (shift z.1 s.1) (shift z.2 s.2) * walsh F n s.1 (shift z.2 s.2)
  let b := fun s z => decide (M s z = -1)
  have hm (s z) : M s z = 1 ∨ M s z = -1 := by
    unfold M
    rcases hs (shift z.1 s.1) (shift z.2 s.2) with h|h <;>
      simp only [h,walsh] <;> split_ifs <;> simp
  have hc (s) : Cheap F (logb 2 (1+(A.rank:ℝ))) (b s) := by
    have hl : LR A.rank (M s) := by
      obtain ⟨I,t,u,v,h,e⟩ := factors A
      refine ⟨I,t,fun i x => walsh F n x s.2 * u i (shift x s.1),
        fun i y => v i (shift y s.2) * walsh F n s.1 (shift y s.2),h, fun z => ?_⟩
      have eq := e (shift z.1 s.1,shift z.2 s.2)
      simp only at eq
      simp only [M,eq,mul_sum,sum_mul,mul_assoc]
    unfold Cheap
    rw [rpow_logb (by norm_num) (by norm_num) (by positivity)]
    apply LR.cong (((LR.const 1).add (hl.scale (-1))).scale (-1))
    intro z
    rcases hm s z with h|h <;> simp [Upper.bit,b,h] <;> decide
  intro w hw
  have ht (z : Word n × Word n) :
      (#{s | b s z ≠ ip n z.1 z.2} : ℝ) ≤ e * Fintype.card (Word n × Word n) := by
    have hcard : (Fintype.card (Word n × Word n):ℝ) = 4^n := by simpa using size_words n
    rw [hcard]
    refine le_trans (Nat.cast_le.mpr ?_) he
    unfold hammingDist
    apply card_le_card_of_injOn (fun s => (shift z.1 s.1, shift z.2 s.2))
    · intro s h
      simp only [mem_coe,mem_filter,mem_univ,true_and] at h ⊢
      intro eq
      apply h
      have ha : M s z = walsh F n z.1 z.2 := by unfold M; rw [eq,restore]
      simp only [b,ha,walsh]
      cases ip n z.1 z.2 <;> decide
    · intro s _ t _ h
      exact Prod.ext (shift_injective _ (congrArg Prod.fst h))
        (shift_injective _ (congrArg Prod.snd h))
  obtain ⟨s,es⟩ := average (fun s z => b s z ≠ ip n z.1 z.2) ht w hw
  exact ⟨_,hc s,by
    refine le_trans (sum_le_sum fun z _ => ?_) es
    change (if b s z = ip n z.1 z.2 then (0:ℝ) else w z) ≤ _
    by_cases h : b s z = ip n z.1 z.2 <;> simp [h]⟩


theorem hard {r : ℝ} (hr : 1 ≤ r) (h : Rigid n)
    (ha : Good F r (1/100) (IP (id : Word n → Word n) id)) : √(n:ℝ)/2 ≤ r+1 := by
  obtain ⟨a,c,e⟩ := ha (fun _ => 1) (by simp)
  have hl : LR (2^(r+1)) (fun z => sign F (a z)) := by
    unfold Cheap at c
    refine (((LR.const 1).add (c.scale (-2))).cong ?_).mono ?_
    · intro z
      cases eq : a z <;> simp [Upper.sign,Upper.bit]
      ring
    · rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one]
      linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ r by linarith)]
  have hh : Achieves F n (r+1) := by
    apply achieve hl
    rw [size_words] at e
    refine le_trans ?_ (e.trans (by linarith))
    refine sum_le_sum fun z _ => ?_
    change (if sign F (a z) = sign F (ip n z.1 z.2) then (0:ℝ) else 1) ≤
      if a z = ip n z.1 z.2 then 0 else 1
    by_cases hx : a z = ip n z.1 z.2
    · simp [hx]
    · simp [hx]; split <;> norm_num
  obtain ⟨L,hL,he⟩ := hh
  by_contra! hlt
  exact (h L (Nat.le_floor (hL.trans (pow_mono hlt.le)))).not_ge he

end
end Quant
open Quant

/-- Lemma 3.1, with the absolute constant 1/608. -/
theorem agreement_of_rigid {n : ℕ} (h : Rigid n) (A : Matrix (Word n) (Word n) F)
    (hs : ∀ x y, A x y = 1 ∨ A x y = -1) {γ : ℝ} (hg : 0 < γ)
    (he : (hammingDist A (walsh F n) : ℝ) ≤ (1/2-γ)*4^n) :
    γ^2 * √(n:ℝ) ≤ 608 * logb 2 (1+(A.rank:ℝ)) := by
  have hu : γ ≤ 1/2 := by
    by_contra! htt
    exact (not_lt.mpr ((Nat.cast_nonneg _).trans he)) (mul_neg_of_neg_of_pos (by linarith) (by positivity))
  let r := logb 2 (1+(A.rank:ℝ))
  have hr : 1 ≤ r := by
    have hn : (1:ℝ) ≤ A.rank := by exact_mod_cast positive_rank A hs
    have := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ 1+A.rank by linarith)
    rw [show logb 2 2 = 1 by unfold logb; exact div_self (log_pos (by norm_num)).ne'] at this
    exact this
  let k := ⌈100 / γ^2⌉₊
  have h1 : 100 ≤ k*γ^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h2 : (k:ℝ)*γ^2 ≤ 101 := by
    have := (lt_div_iff₀ (by positivity : 0 < γ^2)).mp
      (show (k:ℝ)-1 < 100/γ^2 by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 100/γ^2)])
    nlinarith
  have hk : (1:ℝ) ≤ k := by
    nlinarith [mul_le_mul_of_nonneg_right (show γ^2 ≤ 1 by nlinarith) (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hb := amplify hg hu (show 0 ≤ r by linarith) (translate A hs he) k
  have ht : exp ((k:ℝ) * -(γ^2)) ≤ 1/100 := by
    rw [mul_neg,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp ((k:ℝ)*γ^2)])
  have hl := hard (show 1 ≤ (k:ℝ)*(r+2) by nlinarith) h (by
    intro w hw
    obtain ⟨a,c,e⟩ := hb w hw
    exact ⟨a,c,e.trans (mul_le_mul_of_nonneg_right ht (sum_nonneg fun z _ => hw z))⟩)
  change _ ≤ 608*r
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg γ),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ r+2 by linarith),show γ^2 ≤ 1 by nlinarith]

end InnerProduct
#print axioms InnerProduct.agreement_of_rigid
