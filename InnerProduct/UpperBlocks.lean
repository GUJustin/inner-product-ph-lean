import InnerProduct.UpperRec

/-! Partitioning coordinates, padding and uniform error. -/
namespace InnerProduct.Upper
open Finset
noncomputable section
variable {X Y : Type} {K : Type*} [Field K]

abbrev Word (n : ℕ) := Fin n → Bool

def IP {n : ℕ} (u : X → Word n) (v : Y → Word n) (z : X × Y) :=
  ip n (u z.1) (v z.2)

theorem ip_sum (n : ℕ) (x y : Word n) :
    ip n x y = oddBit (∑ i, step true (x i && y i)) := by
  unfold ip oddBit step
  simp only [ite_true,sum_boole]
  simp only [decide_eq_decide]
  omega

theorem reduce_parity {I : Type} (s : Finset I) (g : I → ℤ) :
    oddBit (∑ i ∈ s, step true (oddBit (g i))) = oddBit (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,odd_add,odd_step,ih,odd_add]

theorem blocks {n k b : ℕ} (h : n ≤ k*b) (u : X → Word n) (v : Y → Word n) :
    ∃ (a : Fin k → X → Word b) (c : Fin k → Y → Word b),
      IP u v = parity (fun i => IP (a i) (c i)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin k × Fin b) by simpa)
  let pad := fun x : Word n => Function.extend e x (fun _ => false)
  refine ⟨fun i x j => pad (u x) (i,j),fun i y j => pad (v y) (i,j),?_⟩
  funext z
  let x := u z.1
  let y := v z.2
  have eq := Fintype.sum_of_injective e e.injective
    (fun i => step true (x i && y i))
    (fun i => step true (pad x i && pad y i))
    (fun i hi => by
      unfold pad
      rw [Function.extend_apply' _ _ i hi,Function.extend_apply' _ _ i hi]
      rfl)
    (fun i => by simp [pad,e.injective.extend_apply])
  rw [Fintype.sum_prod_type] at eq
  simp only [IP, parity,count,ip_sum]
  rw [reduce_parity]
  exact congrArg oddBit eq

theorem exact_ip (K : Type*) [Field K] {n : ℕ} (u : X → Word n) (v : Y → Word n) :
    Cheap K n (IP u v) := by
  have h := LR.all (fun z : Word n × Word n => bit K (ip n z.1 z.2))
  refine (h.pull u v).mono ?_
  simp [Word]

/-- A matrix within the stated Hamming budget and logarithmic rank budget. -/
def Achieves (K : Type*) [Field K] [DecidableEq K] (n : ℕ) (r : ℝ) : Prop :=
  ∃ L : Matrix (Word n) (Word n) K, (L.rank : ℝ) ≤ 2^r ∧
    (hammingDist L (walsh K n) : ℝ) ≤ 4^n / 100

def sign (K : Type*) [Field K] (b : Bool) : K := if b then -1 else 1

variable [DecidableEq K]

theorem achieve {n : ℕ} {r : ℝ} {f : Word n × Word n → K} (h : LR (2^r) f)
    (he : (∑ z, if f z = sign K (ip n z.1 z.2) then (0:ℝ) else 1) ≤ 4^n/100) :
    Achieves K n r := by
  refine ⟨_,h.rank,?_⟩
  unfold hammingDist
  rw [← sum_boole]
  refine le_trans (sum_le_sum ?_) he
  intro z _
  by_cases eq : f z = sign K (ip n z.1 z.2)
  · simp [Matrix.of_apply,show walsh K n z.1 z.2 = sign K (ip n z.1 z.2) by rfl,eq]
  · simp [Matrix.of_apply,show walsh K n z.1 z.2 = sign K (ip n z.1 z.2) by rfl,eq]

theorem size_words (n : ℕ) :
    (∑ _ : Word n × Word n, (1:ℝ)) = 4^n := by
  simp [Word,← mul_pow]

theorem achieve_good {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : Good K r eps (IP (id : Word n → Word n) id)) :
    Achieves K n (r+1) := by
  obtain ⟨a,ca,ea⟩ := h (fun _ => 1) (fun _ => zero_le_one)
  unfold Cheap at ca
  have hc : LR (2^(r+1)) (fun z => sign K (a z)) := by
    refine (((LR.const 1).add (ca.scale (-2))).cong ?_).mono ?_
    · intro z
      cases a z <;> simp [sign,bit]
      ring
    · rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
      linarith [Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hr]
  refine achieve hc ?_
  rw [size_words] at ea
  refine le_trans ?_ (ea.trans ?_)
  · unfold err
    refine sum_le_sum fun z _ => ?_
    change (if sign K (a z) = sign K (ip n z.1 z.2) then (0:ℝ) else 1) ≤
      if a z = ip n z.1 z.2 then 0 else 1
    split_ifs <;> norm_num
    all_goals grind
  · unfold eps; linarith [show (0:ℝ) ≤ 4^n by positivity]

/-- Over arbitrary fields the interpolant may take arbitrary values off the window. -/
theorem field_blocks (K : Type*) [Field K] [DecidableEq K] {n k b : ℕ}
    (h : n ≤ k*b) (hk : 0 < k) (hb : 1 ≤ b) (hl : k ≤ 2^b) :
    Achieves K n (120 * b * Real.sqrt k) := by
  obtain ⟨u,v,e⟩ := blocks h (id : Word n → Word n) id
  let B := fun i => IP (u i) (v i)
  let w := fun _ : Word n × Word n => (1:ℝ)
  let D := 10 * Real.sqrt k
  let t := ⌊D⌋₊
  have hD : 0 < D := by unfold D; positivity
  have hD2 : D^2 = 100*k := by unfold D; rw [mul_pow,Real.sq_sqrt (by positivity)];norm_num
  obtain ⟨sg,hs⟩ := signing w univ B
  obtain ⟨g,hg,he⟩ := interpolate (fun i => sign K (oddBit i)) (- (t:ℤ)) (2*t)
  have hr : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hcard : (Fintype.card (Fin k):ℝ) ≤ 2^(b:ℝ) := by
    rw [Fintype.card_fin,Real.rpow_natCast];exact_mod_cast hl
  have ha := signed_rank hr hcard sg B
    (fun i => (exact_ip K (u i) (v i)).mono (by linarith)) _ _ hg
  have hd : 6*(b:ℝ)*↑(2*t : ℕ) ≤ 120*b*Real.sqrt k := by
    have ht : (t:ℝ) ≤ 10*Real.sqrt k := Nat.floor_le hD.le
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  refine achieve (ha.mono (pow_mono hd)) ?_
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
  refine le_trans ?_ (hs.trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    split
    · simp [w,sq_nonneg]
    · rename_i bad
      have ep : ip n z.1 z.2 = oddBit (count univ sg B z) :=
        (congrFun e z).trans (odd_count _ _ _ B z)
      rw [mul_one,show w z = 1 by rfl,one_mul]
      apply outside_sq hD.le
      intro ⟨l,u⟩
      rw [ep] at bad
      change -(t:ℤ) ≤ _ at l
      change _ ≤ (t:ℤ) at u
      exact bad (he _ l (by omega))
  · refine le_trans (sum_le_sum fun i _ => err_le (w := w) (fun _ => zero_le_one)
      (fun _ => false) (B i)) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hD2]
    unfold w
    rw [size_words]; exact le_of_eq (by ring)

end
end InnerProduct.Upper
