import InnerProduct.Defs

/-! Rank certificates for the two upper bounds in Appendix A. -/
namespace InnerProduct.Upper
open Finset
noncomputable section
variable {X Y : Type} {K : Type*} [Field K]

/-- A sum of at most r separable functions. Real budgets avoid rounding exponents. -/
def LR (r : ℝ) (f : X × Y → K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → X → K) (b : I → Y → K),
    (Fintype.card I : ℝ) ≤ r ∧ ∀ z, f z = ∑ i, a i z.1 * b i z.2

namespace LR
variable {r s : ℝ} {f g : X × Y → K}

theorem mono (h : LR r f) (hrs : r ≤ s) : LR s f := by
  obtain ⟨i,t,a,b,c,e⟩ := h
  exact ⟨i,t,a,b,c.trans hrs,e⟩

theorem cong (h : LR r f) (e : ∀ z, f z = g z) : LR r g := funext e ▸ h

theorem const (c : K) : LR 1 (fun _ : X × Y => c) :=
  ⟨Unit, inferInstance, fun _ _ => c, fun _ _ => 1, by simp, by simp⟩

theorem add (h : LR r f) (h' : LR s g) : LR (r+s) (fun z => f z + g z) := by
  obtain ⟨I,_,a,b,c,e⟩ := h
  obtain ⟨J,_,a',b',c',e'⟩ := h'
  refine ⟨I ⊕ J, inferInstance, Sum.elim a a', Sum.elim b b', ?_, fun z => ?_⟩
  · rw [Fintype.card_sum, Nat.cast_add]; exact add_le_add c c'
  · simp [Fintype.sum_sum_type,e,e']

theorem scale (h : LR r f) (t : K) : LR r (fun z => t * f z) := by
  obtain ⟨I,_,a,b,c,e⟩ := h
  exact ⟨I,inferInstance,fun i x => t * a i x,b,c,
    fun z => by simp [e,mul_sum,mul_assoc]⟩

theorem mul (h : LR r f) (h' : LR s g) : LR (r*s) (fun z => f z * g z) := by
  obtain ⟨I,_,a,b,c,e⟩ := h
  obtain ⟨J,_,a',b',c',e'⟩ := h'
  refine ⟨I × J, inferInstance, fun p x => a p.1 x * a' p.2 x,
    fun p y => b p.1 y * b' p.2 y, ?_, fun z => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul c c' (by positivity) (le_trans (by positivity) c)
  · beta_reduce
    rw [e,e',sum_mul_sum,Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem pull {A B : Type} (h : LR r f) (u : A → X) (v : B → Y) :
    LR r (fun z : A × B => f (u z.1,v z.2)) := by
  obtain ⟨I,t,a,b,c,e⟩ := h
  exact ⟨I,t,fun i x => a i (u x),fun i y => b i (v y),c,fun z => e _⟩

theorem all [Fintype X] (f : X × Y → K) : LR (Fintype.card X) f := by
  classical
  exact ⟨X,inferInstance,fun i x => if i = x then 1 else 0,fun i y => f (i,y),le_rfl,
    fun z => by simp [ite_mul]⟩

theorem rank [Fintype X] [Fintype Y] (h : LR r f) :
    ((Matrix.of fun x y => f (x,y)).rank : ℝ) ≤ r := by
  obtain ⟨I,_,a,b,c,e⟩ := h
  have eq : (Matrix.of fun x y => f (x,y)) =
      (Matrix.of fun x i => a i x) * (Matrix.of fun i y => b i y) := by
    ext x y
    simp [Matrix.mul_apply,e]
  rw [eq]
  exact le_trans (Nat.cast_le.mpr ((Matrix.rank_mul_le_left _ _).trans
    (Matrix.rank_le_card_width _))) c
end LR

def bit (K : Type*) [Field K] (a : Bool) : K := if a then 1 else 0

/-- Logarithmic rank budget for a Boolean matrix. -/
def Cheap (K : Type*) [Field K] (r : ℝ) (a : X × Y → Bool) : Prop :=
  LR (2^r) (fun z => bit K (a z))

def vote (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem pow_mono {r s : ℝ} (h : r ≤ s) : (2:ℝ)^r ≤ 2^s :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

namespace Cheap
variable {r s : ℝ} {a b c : X × Y → Bool}

theorem mono (h : Cheap K r a) (hrs : r ≤ s) : Cheap K s a :=
  LR.mono h (pow_mono hrs)

theorem zero (K : Type*) [Field K] (hr : 0 ≤ r) : Cheap K r (fun _ : X × Y => false) :=
  (LR.const (bit K false)).mono (Real.one_le_rpow (by norm_num) hr)

theorem xor (ha : Cheap K r a) (hb : Cheap K s b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Cheap K (r+s+2) (fun z => a z ^^ b z) := by
  unfold Cheap at *
  refine (((ha.add hb).add ((ha.mul hb).scale (-2))).cong ?_).mono ?_
  · intro z
    beta_reduce
    cases a z <;> cases b z <;> simp [bit]
    ring
  · have h1 := pow_mono (show r ≤ r+s by linarith)
    have h2 := pow_mono (show s ≤ r+s by linarith)
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2) (r+s), ← Real.rpow_add (by norm_num : (0:ℝ)<2) r s]
    norm_num
    linarith [show (0:ℝ) ≤ 2^(r+s) by positivity]

theorem majority (ha : Cheap K r a) (hb : Cheap K r b) (hc : Cheap K r c) (hr : 1 ≤ r) :
    Cheap K (8*r) (fun z => vote (a z) (b z) (c z)) := by
  unfold Cheap at *
  have ht := ((ha.mul hb).add (ha.mul hc)).add ((hb.mul hc).add (((ha.mul hb).mul hc).scale (-2)))
  refine (ht.cong ?_).mono ?_
  · intro z
    beta_reduce
    cases a z <;> cases b z <;> cases c z <;> simp [bit,vote]
    ring
  · have h := pow_mono (show r+r ≤ r+r+r by linarith)
    have h' := pow_mono (show r+r+r+2 ≤ 8*r by linarith)
    simp only [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2) (r+r+r)] at h'
    norm_num at h'
    linarith

end Cheap

end
end InnerProduct.Upper
