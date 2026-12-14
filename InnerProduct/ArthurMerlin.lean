import InnerProduct.SizeDepth

/-! Public coins, Merlin's broadcast, and the binary communication tree that
follows it. The public probability space can be arbitrary. -/
namespace InnerProduct
open Upper Quant Real MeasureTheory Finset

namespace AM

/-- A deterministic verifier. At any internal node one party sends a bit
depending only on that party's input and the transcript so far. -/
inductive Tree (X Y : Type) : Type
  | done (accept : Bool)
  | alice (send : X → Bool) (next : Bool → Tree X Y)
  | bob (send : Y → Bool) (next : Bool → Tree X Y)

namespace Tree
variable {X Y : Type}

def run : Tree X Y → X → Y → Bool
  | .done b, _, _ => b
  | .alice a f, x, y => (f (a x)).run x y
  | .bob b f, x, y => (f (b y)).run x y

def cost : Tree X Y → ℕ
  | .done _ => 0
  | .alice _ f | .bob _ f => (max (f false).cost (f true).cost) + 1

theorem cover {c : ℕ} (T : Tree X Y) (h : T.cost ≤ c) :
    ∃ (A : Word c → Set X) (B : Word c → Set Y),
      ∀ x y, T.run x y = true ↔ ∃ w, x ∈ A w ∧ y ∈ B w := by
  induction T generalizing c with
  | done b =>
    exact ⟨fun _ => { _x : X | b = true },fun _ => Set.univ,fun x y => by simp [run]⟩
  | alice a f ih =>
    rw [cost] at h
    cases c with
    | zero => omega
    | succ c =>
      have hc (i : Bool) : (f i).cost ≤ c := by cases i <;> omega
      choose A B e using fun i => ih i (hc i)
      refine ⟨fun w => {x | a x = w 0 ∧ x ∈ A (w 0) (Fin.tail w)},
        fun w => B (w 0) (Fin.tail w), fun x y => ?_⟩
      rw [run,e]
      constructor
      · rintro ⟨w,hx,hy⟩
        exact ⟨Fin.cons (a x) w,by simp [hx],by simp [hy]⟩
      · rintro ⟨w,⟨hx,ha⟩,hb⟩
        rw [hx]
        exact ⟨_,ha,hb⟩
  | bob b f ih =>
    rw [cost] at h
    cases c with
    | zero => omega
    | succ c =>
      have hc (i : Bool) : (f i).cost ≤ c := by cases i <;> omega
      choose A B e using fun i => ih i (hc i)
      refine ⟨fun w => A (w 0) (Fin.tail w),
        fun w => {y | b y = w 0 ∧ y ∈ B (w 0) (Fin.tail w)}, fun x y => ?_⟩
      rw [run,e]
      constructor
      · rintro ⟨w,hx,hy⟩
        exact ⟨Fin.cons (b y) w,by simp [hx],by simp [hy]⟩
      · rintro ⟨w,ha,⟨hy,hb⟩⟩
        rw [hy]
        exact ⟨_,ha,hb⟩
end Tree

/-- All binary certificates of length at most c, including the empty string. -/
abbrev Cert (c : ℕ) := Σ j : Fin (c+1), Word j.val

/-- For each coin outcome and certificate, the parties use a deterministic
tree. The total cost counts both the broadcast and the verification bits. -/
structure Protocol (Ω : Type*) (n c : ℕ) where
  verify : Ω → Cert c → Tree (Word n) (Word n)
  bound : ∀ ω p, p.1.val + (verify ω p).cost ≤ c

variable {Ω : Type*} {n c : ℕ}

def accepts (P : Protocol Ω n c) (ω : Ω) (x y : Word n) :=
  ∃ p, (P.verify ω p).run x y = true

/-- A certificate of length j leaves at most c-j bits for the transcript. -/
abbrev Record (c : ℕ) := Σ j : Fin (c+1), Word j.val × Word (c-j.val)

theorem card_bound (c : ℕ) : Fintype.card (Record c) ≤ 2^(2*c) := by
  rw [Fintype.card_sigma, two_mul, pow_add]
  refine le_trans (b:=(c+1)*2^c) ?_ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
  refine le_trans (sum_le_sum (g:=fun _ => 2^c) fun j _ => ?_) (by simp)
  simp only [Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    ← pow_add,Nat.add_sub_of_le (show j.val ≤ c by omega),le_refl]

theorem formula (P : Protocol Ω n c) (ω : Ω) :
    ∃ φ : Formula n, φ.depth ≤ 1 ∧ φ.leaves ≤ 2^(2*c) ∧
      ∀ x y, φ.eval x y ↔ accepts P ω x y := by
  choose A B he using fun p =>
    (P.verify ω p).cover (c:=c-p.1.val) (by have := P.bound ω p; omega)
  let I := Record c
  let e := (Fintype.equivFin I).symm
  let f := fun i => RectFormula.rect (A ⟨(e i).1,(e i).2.1⟩ (e i).2.2)
    (B ⟨(e i).1,(e i).2.1⟩ (e i).2.2)
  refine ⟨.or f,?_,?_,fun x y => ?_⟩
  · simp [RectFormula.depth,f]
  · simp only [RectFormula.leaves,f,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    exact max_le (by exact Nat.one_le_pow _ _ (by decide)) (card_bound c)
  · simp only [RectFormula.eval,f,accepts,he]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨⟨(e i).1,(e i).2.1⟩,(e i).2.2,hi⟩
    · rintro ⟨p,w,hw⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨p.1,p.2,w⟩
      exact ⟨i,by rw [hi]; exact hw⟩


variable [MeasurableSpace Ω]

/-- The acceptance event already quantifies over Merlin's response to the
public coins. The two error conditions are pointwise in the inputs. -/
structure Correct (μ : Measure Ω) (P : Protocol Ω n c) : Prop where
  measurable : ∀ x y, MeasurableSet {ω | accepts P ω x y}
  complete : ∀ x y, ip n x y = true → 2/3 ≤ μ.real {ω | accepts P ω x y}
  sound : ∀ x y, ip n x y = false → μ.real {ω | accepts P ω x y} ≤ 1/3

theorem finite_bound (h : Rigid n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Protocol Ω n c) (hc : Correct μ P) :
    √(n:ℝ) ≤ depthConst (1/6)*(1+2*c) := by
  choose φ hd hs he using formula P
  let S := fun z : Word n × Word n => {ω | (φ ω).value z = target n z}
  have hh (z) : MeasurableSet (S z) ∧ 2/3 ≤ μ.real (S z) := by
    have hm := hc.measurable z.1 z.2
    cases hxy : ip n z.1 z.2 with
    | false =>
      have eq : S z = {ω | accepts P ω z.1 z.2}ᶜ := by
        ext ω
        simp only [S,target,hxy,Set.mem_ofPred_eq,Set.mem_compl_iff,← he,← RectFormula.value_iff]
        cases (φ ω).value z <;> simp
      rw [eq,probReal_compl_eq_one_sub hm]
      exact ⟨hm.compl,by linarith [hc.sound _ _ hxy]⟩
    | true =>
      have eq : S z = {ω | accepts P ω z.1 z.2} := by
        ext ω
        simp only [S,target,hxy,Set.mem_ofPred_eq,RectFormula.value_iff,he]
      rw [eq]
      exact ⟨hm,hc.complete _ _ hxy⟩
  have hp : (1/2+1/6)*4^n ≤ ∑ z, μ.real (S z) := by
    rw [← size_words,mul_sum]
    exact sum_le_sum fun z _ => by linarith [(hh z).2]
  have h' := size_depth_of_rigid h (η:=1/6) (by norm_num) (by norm_num)
    (by decide : 1 ≤ 1) μ φ hd hs (fun z => (hh z).1) hp
  have ht : logb 2 2 = 1 := by unfold logb; exact div_self (log_pos (by norm_num)).ne'
  push_cast at h'
  simpa only [logb_pow,ht,Nat.cast_mul,Nat.cast_ofNat,mul_one,div_one,pow_one] using h'

end AM

/-- Theorem 1.4 from the Walsh case of Theorem 1.2. The same constants
work for every choice of public probability space. -/
theorem am_of_rigid (h : ∀ n, 1 ≤ n → Rigid n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {c : ℕ} (P : AM.Protocol Ω n c), AM.Correct μ P → a*√(n:ℝ) ≤ c := by
  let D := depthConst (1/6)
  have hp : 0 < D := by
    have hk := (tests_spec (η:=1/6) (by norm_num) (by norm_num)).1
    unfold D depthConst
    positivity
  refine ⟨1/(4*D),by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop ⌈(2*D)^2⌉₊] with n hn hn'
  intro Ω _ μ _ c P hc
  have h1 : 2*D ≤ √(n:ℝ) :=
    Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn'))
  have h2 := AM.finite_bound (h n hn) μ P hc
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold D at *
  linarith

end InnerProduct
#print axioms InnerProduct.am_of_rigid
