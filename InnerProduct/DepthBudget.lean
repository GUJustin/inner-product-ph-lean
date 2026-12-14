import InnerProduct.Boost

/-!
# Numerical bounds for the size-depth tradeoff

For any t ≥ 1 use a log-rank budget proportional to s^(1/t) at each depth.
The ratio of the parent and child factors pays for amplifying that child,
since t exp(L/t) ≥ t+L for L = log(s/sᵢ). Optimize t only at the root.
-/
namespace InnerProduct.Quant
open Real Upper
noncomputable section
variable {k d : ℕ} {t s u : ℝ}

def budget (k : ℕ) (t : ℝ) (d : ℕ) (s : ℝ) :=
  (512*(k:ℝ)^2*t)^d * exp (log s/t)

def trials (k : ℕ) (s u : ℝ) := ⌈16*((k:ℝ)+log (s/u))⌉₊

def allowance (k : ℕ) (t : ℝ) (d : ℕ) (s : ℝ) := 64*k*t*budget k t d s

theorem base (hk : 1 ≤ k) (ht : 1 ≤ t) (hs : 1 ≤ s) :
    1 ≤ budget k t d s := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk')) ht))
    (one_le_exp_iff.mpr (div_nonneg (log_nonneg hs) (by linarith)))

theorem overhead (hk : 1 ≤ k) (ht : 1 ≤ t) (hs : 1 ≤ s) :
    1 ≤ allowance k t d s ∧
    k*(2*allowance k t d s+1)+1+1 ≤ budget k t (d+1) s := by
  have hv := base (d:=d) hk ht hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl := one_le_mul_of_one_le_of_one_le hk' (one_le_mul_of_one_le_of_one_le ht hv)
  constructor
  · unfold allowance; linarith
  · have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
    rw [budget,pow_succ]
    unfold allowance budget at *
    linarith

theorem trials_error (k : ℕ) (hu : 1 ≤ u) (hus : u ≤ s) :
    exp ((trials k s u:ℝ) * (-((1/4:ℝ)^2))) ≤ exp (-(k:ℝ)) * (u/s) := by
  have hp : 0 < u := by linarith
  have hs := hp.trans_le hus
  rw [← exp_log (div_pos hp hs),← exp_add,exp_le_exp,log_div hp.ne' hs.ne']
  have h : 16*((k:ℝ)+log (s/u)) ≤ trials k s u := Nat.le_ceil _
  rw [log_div hs.ne' hp.ne'] at h
  linarith

theorem trials_rank (hk : 1 ≤ k) (ht : 1 ≤ t) (hu : 1 ≤ u) (hus : u ≤ s) :
    (2:ℝ)^((trials k s u:ℝ)*(budget k t d u + 2)+1) ≤
      (u/s) * 2^(allowance k t d s) := by
  have hp : 0 < u := by linarith
  have hs := hp.trans_le hus
  have ht' : 0 < t := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let L := log (s/u)
  have hl : 0 ≤ L := log_nonneg ((one_le_div hp).mpr hus)
  let v := budget k t d u
  have hv : 1 ≤ v := base hk ht hu
  have hL : s/u ≤ (2:ℝ)^(2*L) := by
    rw [rpow_def_of_pos (by norm_num)]
    apply (log_le_iff_le_exp (div_pos hs hp)).mp
    change L ≤ _
    nlinarith [Real.log_two_gt_d9]
  have he : k+L ≤ k*t*exp (L/t) := by
    have he := (div_le_iff₀ ht').mp (show L/t ≤ exp (L/t)-1 by
      linarith [add_one_le_exp (L/t)])
    nlinarith [mul_le_mul_of_nonneg_left (show 1+L ≤ t*exp (L/t) by linarith) (Nat.cast_nonneg k)]
  have ha : allowance k t d s = 64*(k*t*exp (L/t))*v := by
    have h : budget k t d s = exp (L/t)*v := by
      unfold v budget L
      rw [mul_left_comm,← exp_add,log_div hs.ne' hp.ne',← add_div,sub_add_cancel]
    unfold allowance
    rw [h]; ring
  have hc : (trials k s u:ℝ) ≤ 17*((k:ℝ)+L) := by
    have h : (trials k s u:ℝ) < 16*((k:ℝ)+L)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  apply le_of_mul_le_mul_right _ (div_pos hs hp)
  rw [mul_comm (u/s),mul_assoc,div_mul_div_cancel₀ hs.ne', div_self hp.ne',mul_one]
  refine le_trans (mul_le_mul_of_nonneg_left hL (by positivity)) ?_
  rw [← rpow_add (by norm_num : (0:ℝ)<2),ha]
  apply pow_mono
  change (trials k s u:ℝ)*(v+2) + 1 + 2*L ≤ 64*(k*t*exp (L/t))*v
  have h1 : (trials k s u:ℝ)*(v+2) ≤ 51*((k:ℝ)+L)*v := by
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ v+2 by linarith),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ (k:ℝ)+L by positivity)]
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ v by linarith),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ (k:ℝ)+L by positivity)]

end
end InnerProduct.Quant
