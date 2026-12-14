import InnerProduct.UpperSize
import InnerProduct.UpperRandom

/-!
# Proposition 1.3, both rigidity upper bounds

The proofs use only Mathlib and InnerProduct.Defs. The constants are explicit,
and the two theorems hold for every n ≥ 2. The characteristic-p construction
also works for p = 2. See UpperRec for the weighted recursion and UpperRandom
for the conversion to the entrywise guarantee.
-/

namespace InnerProduct
open Real Upper

namespace Upper
variable {K : Type*} [Field K] {X Y : Type} [Fintype X] [Fintype Y]

/-- The bound is stable under all local input maps. This permits recursive calls
on shorter blocks while keeping the weights on the original set of entries. -/
theorem recursive_ip (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (h n : ℕ) (hu : n ≤ twoTower h ^ 16) (u : X → Word n) (v : Y → Word n) :
    Good K (factor p h * √(n:ℝ)) eps (IP u v) := by
  induction h generalizing n with
  | zero =>
    rw [twoTower,one_pow] at hu
    apply Good.exact _ (by unfold eps;norm_num)
    apply (exact_ip K u v).mono
    have hl := factor_ge (p:=p) 0
    interval_cases n <;> norm_num
    linarith
  | succ h ih =>
    by_cases hn : n ≤ 2^16
    · apply Good.exact _ (by unfold eps;norm_num)
      apply (exact_ip K u v).mono
      have hl := factor_ge (p:=p) (h+1)
      have hs : √(n:ℝ) ≤ 256 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num;exact_mod_cast hn⟩
      calc
        (n:ℝ) = √(n:ℝ) * √(n:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hs.trans hl) (by positivity)
    have hn' := lt_of_not_ge hn
    let b := width n ^ 2
    have hw : 1 ≤ width n := Nat.succ_pos _
    have hb : 1 ≤ b := one_le_pow₀ hw
    obtain ⟨k,_,hkn,hk,hsize⟩ := count_blocks hb (block_size hn')
    obtain ⟨a,c,e⟩ := blocks hkn u v
    have ht : b ≤ twoTower h ^ 16 := block_tower hn' hu
    have hs : √(b:ℝ) = width n := by
      unfold b; push_cast; rw [Real.sqrt_sq (by positivity)]
    have hr : (width n:ℝ) ≤ factor p h * √(b:ℝ) := by
      rw [hs]
      exact le_mul_of_one_le_left (by positivity) (by linarith [factor_ge (p:=p) h])
    have hc : (Fintype.card (Fin k):ℝ) ≤ 2^(factor p h * √(b:ℝ)) := by
      refine le_trans ?_ (pow_mono hr)
      rw [Fintype.card_fin,Real.rpow_natCast]; exact_mod_cast hk
    rw [e]
    refine (compose p _ (le_trans (by exact_mod_cast hw) hr) hc
      (fun i => ih b ht (a i) (c i))).mono ?_
    rw [Fintype.card_fin]
    exact rec_size hsize

theorem final_size {n p : ℕ} [hp : Fact p.Prime] (hn : 2 ≤ n) :
    factor p (logStar n) * √(n:ℝ) + 1 ≤
      √(n:ℝ) * 2 ^ ((1 + 2 * logb 2 (8192 * (p:ℝ))) * (logStar n:ℝ)) := by
  have h : 1 ≤ logStar n := by
    have ht := logStar_spec n
    by_contra! he
    rw [show logStar n = 0 by omega,twoTower] at ht
    omega
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  let a := 8192 * (p:ℝ)
  have ha : 1 ≤ a := by unfold a;linarith
  have hs : 1 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by norm_num;exact_mod_cast (show 1 ≤ n by omega))
  have hl : 0 ≤ logb 2 a := Real.logb_nonneg (by norm_num) ha
  have eq : 2 * factor p (logStar n) =
      (2:ℝ)^(1+logb 2 a * ((logStar n + 1:ℕ):ℝ)) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0 < a)]
    rfl
  have hle : 2 * factor p (logStar n) ≤ (2:ℝ)^((1+2*logb 2 a)*(logStar n:ℝ)) := by
    rw [eq]; apply pow_mono;push_cast
    have hh : (1:ℝ) ≤ logStar n := by exact_mod_cast h
    nlinarith
  have h1 := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ factor p (logStar n) by linarith [factor_ge (p:=p) (logStar n)]) hs
  change _ ≤ √(n:ℝ) * (2:ℝ)^((1+2*logb 2 a)*(logStar n:ℝ))
  linarith [mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg n)]

end Upper

/-- Proposition 1.3(i). The constant 360 works simultaneously over all fields. -/
theorem walsh_upper (K : Type*) [Field K] [DecidableEq K] (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : Matrix (Fin n → Bool) (Fin n → Bool) K,
      (L.rank : ℝ) ≤ 2 ^ (360 * √((n:ℝ) * logb 2 n)) ∧
      (hammingDist L (walsh K n) : ℝ) ≤ 4^n / 100 := by
  have hb : 1 ≤ width n := Nat.succ_pos _
  have hu : width n ≤ 2*n := by
    unfold width
    have := Nat.log_lt_self 2 (show n ≠ 0 by omega)
    omega
  obtain ⟨k,hk,h,hl,hs⟩ := count_blocks hb hu
  obtain ⟨L,hr,he⟩ := field_blocks K h hk hb hl
  exact ⟨L,hr.trans (pow_mono (first_size hn hs)),he⟩

/-- Proposition 1.3(ii). The factor in the outer exponent is at most
2^((1 + 2 log₂(8192p)) log* n). The bound is uniform in the field. -/
theorem walsh_upper_prime (K : Type*) [Field K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : Matrix (Fin n → Bool) (Fin n → Bool) K,
      (L.rank : ℝ) ≤ 2 ^ (√(n:ℝ) * 2 ^ ((1 + 2 * logb 2 (8192 * (p:ℝ))) * (logStar n:ℝ))) ∧
      (hammingDist L (walsh K n) : ℝ) ≤ 4^n / 100 := by
  have h : n ≤ twoTower (logStar n)^16 :=
    (logStar_spec n).trans (Nat.le_self_pow (by decide : 16 ≠ 0) _)
  have hg := recursive_ip K p (logStar n) n h id id
  have hf := factor_ge (p:=p) (logStar n)
  obtain ⟨L,hr,he⟩ := achieve_good (by positivity) hg
  exact ⟨L,hr.trans (pow_mono (final_size (p:=p) hn)),he⟩

end InnerProduct

#print axioms InnerProduct.walsh_upper
#print axioms InnerProduct.walsh_upper_prime
