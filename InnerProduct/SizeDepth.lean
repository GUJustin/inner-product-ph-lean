import InnerProduct.FormulaRank
import InnerProduct.Agreement

/-! Theorem 4.1 for arbitrary distributions on rectangle formulas. -/
namespace InnerProduct
open Finset Real Upper MeasureTheory
namespace Quant
noncomputable section
variable {n d s : ℕ} {η : ℝ}

abbrev Formula (n : ℕ) := RectFormula (Word n) (Word n)
def target (n : ℕ) (z : Word n × Word n) := ip n z.1 z.2

def tests (η : ℝ) := ⌈4/η⌉₊
def depthConst (η : ℝ) := (1+7296/η^2)*3*512*(tests η:ℝ)^2

theorem tests_spec (he : 0 < η) (hu : η ≤ 1/2) :
    1 ≤ tests η ∧ tol (tests η) ≤ η/2 := by
  have hk : 4 ≤ (tests η:ℝ)*η := (div_le_iff₀ he).mp (Nat.le_ceil _)
  constructor
  · have h : (1:ℝ) ≤ tests η := by nlinarith [Nat.cast_nonneg (tests η) (α:=ℝ)]
    exact_mod_cast h
  · unfold tol
    rw [exp_neg]
    have hh : (exp (tests η))⁻¹ ≤ η/4 := by
      rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (tests η)) he.le]
    linarith

theorem compare_rank (h : Rigid n) (he : 0 < η) {r : ℝ} (hr : 1 ≤ r)
    {a : Word n × Word n → Bool} (ha : Cheap F r a)
    (he' : err (fun _ => 1) a (target n) ≤ (1/2-η/2)*4^n) :
    η^2 * √(n:ℝ) ≤ 7296*r := by
  let A : Matrix (Word n) (Word n) F := Matrix.of fun x y => Upper.sign F (a (x,y))
  have hs (x y) : A x y = 1 ∨ A x y = -1 := by cases hx : a (x,y) <;> simp [A,Upper.sign,hx]
  have hd : (hammingDist A (walsh F n):ℝ) ≤ (1/2-η/2)*4^n := by
    unfold hammingDist
    rw [← sum_boole]
    refine le_trans (sum_le_sum fun z _ => ?_) he'
    by_cases eq : a z = target n z
    · simp [A,eq,target,Upper.sign,walsh] at *
    · simp [A,eq]; split <;> norm_num
  have hl := agreement_of_rigid h A hs (γ:=η/2) (by positivity) hd
  have hm : (A.rank:ℝ) ≤ 1+2^r := by
    have hc : LR (1+2^r) (fun z => Upper.sign F (a z)) := by
      refine ((LR.const 1).add (LR.scale ha (-2))).cong ?_
      intro z
      cases a z <;> simp [Upper.sign, Upper.bit]
      ring
    exact hc.rank
  have hb : 1+(A.rank:ℝ) ≤ 2^(r+2) := by
    rw [rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
    linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (show 0 ≤ r by linarith)]
  have hz := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hb
  rw [logb_rpow (by norm_num) (by norm_num)] at hz
  linarith

theorem deterministic (h : Rigid n) (he : 0 < η) (hu : η ≤ 1/2) (hd : 1 ≤ d)
    (φ : Formula n) (hφ : φ.depth ≤ d) (hs : φ.leaves ≤ s)
    (he' : err (fun _ => 1) φ.value (target n) ≤ (1/2-η)*4^n) :
    √(n:ℝ) ≤ (depthConst η * (1+logb 2 s / d))^d := by
  obtain ⟨hk,hk'⟩ := tests_spec he hu
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp : (1:ℝ) ≤ φ.leaves := by exact_mod_cast φ.leaves_pos
  have hs' : (φ.leaves:ℝ) ≤ s := by exact_mod_cast hs
  let t := 1+logb 2 s / d
  have ht : 1 ≤ t := le_add_of_nonneg_right
    (div_nonneg (logb_nonneg (by norm_num) (hp.trans hs')) hd'.le)
  let k := tests η
  have hb := base (d:=d) hk ht hp
  obtain ⟨a,ca,ea⟩ := formula_rank hk ht (by linarith) φ hφ (fun _ => 1) (by simp)
  rw [size_words] at ea
  have he2 : err (fun _ => 1) a (target n) ≤ (1/2-η/2)*4^n := by
    refine (err_triangle (w:=fun _ => 1) (by simp) _ φ.value _).trans ?_
    linarith [mul_le_mul_of_nonneg_right hk' (show (0:ℝ) ≤ 4^n by positivity)]
  have hl := compare_rank h he hb ca he2
  have hel : exp (log (φ.leaves:ℝ)/t) ≤ 3^d := by
    have hlog : log (φ.leaves:ℝ) ≤ logb 2 s := by
      refine (log_le_log (by linarith) hs').trans ?_
      unfold logb
      exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
        (mul_le_of_le_one_right (log_nonneg (hp.trans hs')) (by linarith [log_two_lt_d9]))
    have hg : log (φ.leaves:ℝ)/t ≤ (d:ℝ)*1 := by
      rw [div_le_iff₀ (by linarith : 0 < t),mul_one]
      unfold t
      rw [mul_add,mul_div_cancel₀ _ hd'.ne']
      linarith
    refine (exp_le_exp.mpr hg).trans ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  let R := 512*(k:ℝ)^2*t
  have hR : 0 ≤ R := by unfold R; positivity
  have hb' : budget k t d φ.leaves ≤ (3*R)^d := by
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left hel (by positivity)
  have hu' : 1 ≤ 1+7296/η^2 := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (7296/η^2)*budget k t d φ.leaves := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      unfold k; linarith
    _ ≤ (1+7296/η^2)^d*(3*R)^d := by
      apply mul_le_mul _ hb' (by unfold k;linarith) (by positivity)
      exact le_trans (by linarith : 7296/η^2 ≤ 1+7296/η^2) (le_self_pow₀ hu' (Nat.ne_of_gt hd))
    _ = _ := by
      rw [← mul_pow]
      change _ = (depthConst η * t)^d
      unfold depthConst R k
      ring

end
end Quant
open Quant

/-- Theorem 4.1 from Theorem 1.2. The sum is the success probability over
uniform input pairs and the formula's own randomness, multiplied by 4^n. -/
theorem size_depth_of_rigid {n d s : ℕ} (h : Rigid n)
    {η : ℝ} (he : 0 < η) (hu : η ≤ 1/2) (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Ω → Formula n) (hφ : ∀ ω, (φ ω).depth ≤ d) (hs : ∀ ω, (φ ω).leaves ≤ s)
    (hm : ∀ z, MeasurableSet {ω | (φ ω).value z = target n z})
    (hp : (1/2+η)*4^n ≤ ∑ z, μ.real {ω | (φ ω).value z = target n z}) :
    √(n:ℝ) ≤ (depthConst η * (1+logb 2 s / d))^d := by
  let E := fun z => {ω | (φ ω).value z = target n z}
  let g := fun z => (E z)ᶜ.indicator (1 : Ω → ℝ)
  have hi (z) (_ : z ∈ univ) : Integrable (g z) μ :=
    (integrable_const (1:ℝ)).indicator (hm z).compl
  obtain ⟨ω,hω⟩ := exists_le_integral (integrable_finsetSum univ hi)
  apply deterministic h he hu hd (φ ω) (hφ ω) (hs ω)
  have eq : err (fun _ => 1) (φ ω).value (target n) = ∑ z, g z ω := by
    refine sum_congr rfl fun z _ => ?_
    simp [g,Set.indicator,E,ite_not]
  rw [eq]
  refine hω.trans ?_
  rw [integral_finsetSum _ hi]
  have hj (z) : ∫ x, g z x ∂μ = 1 - μ.real (E z) :=
    (integral_indicator_one (hm z).compl).trans (probReal_compl_eq_one_sub (hm z))
  simp only [hj,sum_sub_distrib,size_words,E]
  linarith

end InnerProduct
#print axioms InnerProduct.size_depth_of_rigid
