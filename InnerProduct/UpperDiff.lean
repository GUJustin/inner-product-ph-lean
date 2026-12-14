import InnerProduct.UpperRank

/-! Discrete interpolation of parity. Vanishing differences bound the rank after
substitution of a signed sum of Boolean matrices. In characteristic p a periodic
extension of period p^e also guarantees Boolean output outside the window. -/
namespace InnerProduct.Upper
open Finset
noncomputable section
variable {X Y : Type} {K : Type*} [Field K]

def Degree (f : ℤ → K) (d : ℕ) := (fwdDiff 1)^[d+1] f = 0

theorem interpolate (f : ℤ → K) (a : ℤ) (d : ℕ) :
    ∃ g : ℤ → K, Degree g d ∧ ∀ z, a ≤ z → z ≤ a + d → g z = f z := by
  induction d generalizing f with
  | zero =>
    refine ⟨fun _ => f a, by simp [Degree];rfl, fun z l u => ?_⟩
    exact congrArg f (show a = z by omega)
  | succ d ih =>
    obtain ⟨h,hd,he⟩ := ih (fwdDiff 1 f)
    let g := fun z : ℤ => Int.inductionOn' (motive := fun _ => K) z a (f a)
      (fun i _ v => v + h i) (fun i _ v => v - h (i-1))
    have hg : fwdDiff 1 g = h := by
      funext i
      change g (i+1) - g i = h i
      by_cases hi : a ≤ i
      · unfold g
        rw [Int.inductionOn'_add_one hi]; abel
      · have hl : i+1 ≤ a := by omega
        have e : g (i+1-1) = g (i+1) - h (i+1-1) := by
          unfold g
          rw [Int.inductionOn'_sub_one hl]
        simp only [add_sub_cancel_right] at e
        rw [e]; abel
    refine ⟨g, ?_, fun z l => ?_⟩
    · unfold Degree
      rw [Function.iterate_succ_apply, hg]
      exact hd
    · induction z, l using Int.leInduction with
      | base => intro; simp [g,Int.inductionOn'_self]
      | succ i hi ih =>
        intro hu
        have e := congrFun hg i
        rw [he i hi (by omega)] at e
        unfold fwdDiff at e
        rw [ih (by omega)] at e
        exact sub_left_inj.mp e

/-- For the shift T, the p^e-th power of T − 1 is T^(p^e) − 1. -/
theorem periodic_degree (p e : ℕ) [Fact p.Prime] [CharP K p] (f : ℤ → K)
    (hf : ∀ i, f (i + (↑(p^e : ℕ) : ℤ)) = f i) :
    (fwdDiff 1)^[p^e] f = 0 := by
  let T : Module.End K (ℤ → K) :=
    { toFun := fun g z => g (z+1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let : CharP (Module.End K (ℤ → K)) p :=
    charP_of_injective_algebraMap (algebraMap K (Module.End K (ℤ → K))).injective p
  have shift (n : ℕ) (i : ℤ) : (T^n) f i = f (i + n) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      change (T^n) f (i+1) = _
      rw [ih]; congr 1; omega
  change (⇑(T - 1))^[p^e] f = 0
  rw [← Module.End.pow_apply,sub_pow_char_pow_of_commute p e (Commute.one_right T), one_pow]
  funext i
  change (T^(p^e)) f i - f i = 0
  rw [shift,hf,sub_self]

def oddBit (i : ℤ) : Bool := decide (i % 2 = 1)

theorem periodic_bit (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (t : ℕ) :
    ∃ (g : ℤ → Bool) (d : ℕ), d ≤ p * (2*t) ∧ Degree (fun i => bit K (g i)) d ∧
      ∀ i : ℤ, - (t : ℤ) ≤ i → i ≤ t → g i = oddBit i := by
  by_cases ht : t = 0
  · subst t
    exact ⟨fun _ => oddBit 0,0,by simp,by simp [Degree];rfl,fun i l u => by
      rw [show i = 0 by omega]⟩
  let e := Nat.log p (2*t) + 1
  let P := p^e
  have hP : 2*t < P := Nat.lt_pow_succ_log_self hp.out.one_lt _
  have hU : P ≤ p * (2*t) := by
    unfold P e
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  let g := fun i : ℤ => oddBit ((i+t) % (P:ℤ) - t)
  refine ⟨g,P-1,by omega,?_,fun i hl hu => ?_⟩
  · unfold Degree
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P)]
    apply periodic_degree p e
    intro i
    change bit K (g (i+↑P)) = bit K (g i)
    simp [g,add_right_comm i (P:ℤ), Int.add_emod_right]
  · unfold g
    rw [Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]

variable {I : Type}
def step (sg b : Bool) : ℤ := if b then (if sg then 1 else -1) else 0

def count (s : Finset I) (sg : I → Bool) (B : I → X × Y → Bool) (z : X × Y) : ℤ :=
  ∑ i ∈ s, step (sg i) (B i z)

theorem diff_step {f : ℤ → K} {d : ℕ} (h : Degree f (d+1)) (b : Bool) :
    Degree (fun i => f (i+step b true) - f i) d := by
  unfold Degree at *
  rw [Function.iterate_succ_apply] at h
  cases b
  · have e : (fun i => f (i+step false true) - f i) =
        (-1:K) • (fun i => fwdDiff 1 f (i+(-1))) := by
      funext i; simp [step,fwdDiff]
    rw [e, fwdDiff_iter_const_smul]
    funext i
    rw [Pi.smul_apply, fwdDiff_iter_comp_add, h]; simp
  · exact h

/-- Adding one Boolean input splits the expression into its old value plus
that input times a difference of degree one less. -/
theorem count_rank (s : Finset I) (sg : I → Bool) (B : I → X × Y → Bool)
    {r : ℝ} (hb : ∀ i, Cheap K r (B i)) (d : ℕ) (f : ℤ → K) (hd : Degree f d) :
    LR ((1+s.card * (2:ℝ)^r)^d) (fun z => f (count s sg B z)) := by
  classical
  induction d generalizing s f with
  | zero =>
    have e (i : ℤ) : f (i+1) = f i := sub_eq_zero.mp (congrFun hd i)
    have eq (i : ℤ) : f 0 = f i := by
      induction i using Int.induction_on with
      | zero => rfl
      | succ j ih => rw [e,ih]
      | pred j ih => rw [ih,← e (-↑j - 1),sub_add_cancel]
    rw [pow_zero]
    exact (LR.const (f 0)).cong (fun z => eq _)
  | succ d ih =>
    induction s using Finset.induction_on with
    | empty => simpa [count] using (LR.const (X := X) (Y := Y) (f 0))
    | @insert i s hi hs =>
      have h := ih s _ (diff_step hd (sg i))
      have hb' : LR (2^r) (fun z => bit K (B i z)) := hb i
      refine ((hs.add (hb'.mul h)).cong ?_).mono ?_
      · intro z
        unfold count
        rw [sum_insert hi,add_comm (step _ _)]
        cases B i z <;> simp [bit, step]
      · rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        set t := (2:ℝ)^r
        set a := 1 + (s.card:ℝ)*t
        rw [show 1+((s.card:ℝ)+1)*t = a+t by unfold a;ring, pow_succ',← add_mul]
        rw [pow_succ']
        gcongr
        all_goals first | positivity | exact le_add_of_nonneg_right (by positivity)

end
end InnerProduct.Upper
