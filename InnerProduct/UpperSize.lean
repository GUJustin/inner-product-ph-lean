import InnerProduct.UpperBlocks

/-! Explicit numerical estimates for the two block sizes. -/
namespace InnerProduct

/-- Tower of twos starting at one (heights 0,1,2,3 give 1,2,4,16). -/
def twoTower : ℕ → ℕ
  | 0 => 1
  | h+1 => 2 ^ twoTower h

theorem tower_covers (n : ℕ) : ∃ h, n ≤ twoTower h := by
  refine ⟨n, ?_⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [twoTower]
    exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)

/-- Base-two iterated logarithm, the least height whose tower reaches n. -/
def logStar (n : ℕ) : ℕ := Nat.find (tower_covers n)

theorem logStar_spec (n : ℕ) : n ≤ twoTower (logStar n) := Nat.find_spec (tower_covers n)

theorem logStar_min {n h : ℕ} (hnh : n ≤ twoTower h) : logStar n ≤ h :=
  Nat.find_min' (tower_covers n) hnh

namespace Upper
open Real
noncomputable section

def width (n : ℕ) := Nat.log 2 n + 1

theorem width_le {n : ℕ} (hn : 2 ≤ n) : (width n:ℝ) ≤ 2 * logb 2 n := by
  have h : (Nat.log 2 n:ℝ) ≤ logb 2 n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hp : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa)
  unfold width; push_cast
  linarith [show (1:ℝ) ≤ (Nat.log 2 n:ℝ) by exact_mod_cast hp]

theorem count_blocks {n b : ℕ} (hb : 1 ≤ b) (hu : b ≤ 2*n) :
    ∃ k : ℕ, 0 < k ∧ n ≤ k*b ∧ k ≤ 2^width n ∧ k*b ≤ 3*n := by
  refine ⟨n/b+1,Nat.succ_pos _,?_,?_,?_⟩
  · rw [mul_comm]; exact (Nat.lt_mul_div_succ n hb).le
  · exact (Nat.succ_le_succ (Nat.div_le_self n b)).trans (Nat.lt_pow_succ_log_self (by decide) n)
  · rw [add_mul,one_mul]
    have := Nat.div_mul_le_self n b
    omega

theorem first_size {n k : ℕ} (hn : 2 ≤ n) (hk : k * width n ≤ 3*n) :
    120 * (width n:ℝ) * √(k:ℝ) ≤ 360 * √((n:ℝ)*logb 2 n) := by
  have h1 : (k:ℝ) * width n ≤ 3*n := by exact_mod_cast hk
  have h2 := width_le hn
  have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have h4 : 0 ≤ (n:ℝ)*logb 2 n := mul_nonneg (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) (width n)])
  have h5 : (width n:ℝ) * √(k:ℝ) ≤ 3 * √((n:ℝ)*logb 2 n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt h4]
    linarith
  linarith

theorem sq_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ 2 m]; nlinarith

theorem block_size {n : ℕ} (hn : 2^16 < n) : width n ^ 2 ≤ 2*n := by
  have hlog : 16 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn.le
  apply le_trans (sq_le_two_pow _ (by unfold width;omega))
  unfold width
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

/-- The slack in the sixteenth power absorbs the square and the rounding
in the block length, so one recursive call removes one tower level. -/
theorem block_tower {n h : ℕ} (hn : 2^16 < n) (hu : n ≤ twoTower (h+1) ^ 16) :
    width n ^ 2 ≤ twoTower h ^ 16 := by
  rw [twoTower,← pow_mul] at hu
  have ht : 2 ≤ twoTower h := by
    by_contra! he
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show twoTower h * 16 ≤ 16 by omega)
    omega
  have hl : Nat.log 2 n ≤ twoTower h * 16 := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using (Nat.log_monotone (b:=2) hu)
  calc
    _ ≤ (17 * twoTower h)^2 := Nat.pow_le_pow_left (by unfold width;omega) _
    _ = 17^2 * twoTower h ^ 2 := mul_pow _ _ _
    _ ≤ twoTower h ^ 14 * twoTower h ^ 2 := Nat.mul_le_mul_right _
      (le_trans (by decide : 17^2 ≤ 2^14) (Nat.pow_le_pow_left ht _))
    _ = _ := (pow_add _ 14 2).symm

def factor (p h : ℕ) : ℝ := (8192 * (p:ℝ))^(h+1)

theorem factor_ge {p : ℕ} [hp : Fact p.Prime] (h : ℕ) : 256 ≤ factor p h := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  unfold factor
  rw [pow_succ]
  nlinarith [one_le_pow₀ (n:=h) (show 1 ≤ 8192*(p:ℝ) by linarith)]

theorem rec_size {p h k n b : ℕ} (hs : k*b ≤ 3*n) :
    4096 * (p:ℝ) * √(k:ℝ) * (factor p h * √(b:ℝ)) ≤ factor p (h+1) * √(n:ℝ) := by
  have hu : √(k:ℝ) * √(b:ℝ) ≤ 2 * √(n:ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [show (k:ℝ)*b ≤ 3*n by exact_mod_cast hs]⟩
  have eq : factor p (h+1) = factor p h * (8192*(p:ℝ)) := pow_succ _ _
  rw [eq]
  have hn : 0 ≤ factor p h := by unfold factor; positivity
  linarith [mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 4096*(p:ℝ)*factor p h)]

end
end Upper
end InnerProduct
