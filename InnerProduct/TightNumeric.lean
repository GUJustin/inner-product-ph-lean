import Mathlib

/-!
# Real inequalities for the large-order case of Theorem 1.2

These estimates give the explicit threshold `m ≥ 81` in `InnerProduct/TightLarge.lean`
for the budgets `a = √m/2` and `b = m - 33/5`.

On the unit quarter circle take
`p = (√(1 - 1/(4m)), 1/(2√m))`, the direction `(√(m²-a²), a)/m`, and
`q = (b/m, √(1 - (b/m)²))`. The rectangle used in the proof has height and width
`(h, w) = p + q`, a positive multiple of the unit bisector of `p` and `q`.

* `tight_cube_bound` is the estimate `h²(h+w) ≤ 23/20` for unit `(h,w)`, in homogeneous form.
* `tight_core` shows that if `m (q₂-p₂)² ≥ 9.3`,
  then `m (‖p+q‖ - (1 + p·q)) > h + w`. Since `1 + p·q = (p+q)·p = (p+q)·q`, this is the
  statement that the bound `m p·u` (resp. `m q·u`) on the normalized price of the low-rank
  (resp. sparse) term falls short of the character-table price `m ‖u‖` by more than
  `h + w`, which is one factor of two in the rectangle value.
* `tight_split` packages the two splits of the rectangle: along `p` plus the width axis
  (low-rank term) and along `q` plus the height axis (sparse term), with all four price
  estimates combined into two strict inequalities.
-/

namespace InnerProduct

/-- `log₂ 100 ≥ 33/5`, since `2^33 ≤ 100^5`. -/
theorem logb_two_hundred_ge : (33:ℝ) / 5 ≤ Real.logb 2 100 := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : (0:ℝ) < 2 ^ 33)
    (by norm_num : (2:ℝ) ^ 33 ≤ 100 ^ 5)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  linarith

/-- Homogeneous form of `h²(h+w) ≤ 23/20` for a unit vector `(h,w)` in the first quadrant:
with `n = ‖(s₁,s₂)‖`, `20 s₁²(s₁+s₂) ≤ 23 n³`. It uses `n³ ≥ s₁³ + (3/2) s₁ s₂²`. -/
theorem tight_cube_bound {s₁ s₂ n : ℝ} (h1 : 0 < s₁) (hn0 : 0 ≤ n)
    (hn : n ^ 2 = s₁ ^ 2 + s₂ ^ 2) : 20 * (s₁ ^ 2 * (s₁ + s₂)) ≤ 23 * n ^ 3 := by
  have hsq : (s₁ ^ 3 + 3 / 2 * s₁ * s₂ ^ 2) ^ 2 ≤ (n ^ 3) ^ 2 := by
    have e : (n ^ 3) ^ 2 = (s₁ ^ 2 + s₂ ^ 2) ^ 3 := by rw [← hn]; ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg s₁) (sq_nonneg (s₂ ^ 2)), pow_nonneg (sq_nonneg s₂) 3]
  have hc : s₁ ^ 3 + 3 / 2 * s₁ * s₂ ^ 2 ≤ n ^ 3 :=
    le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg hn0 3) hsq
  nlinarith [mul_nonneg h1.le (sq_nonneg (s₁ - 10 / 3 * s₂)), mul_nonneg h1.le (sq_nonneg s₂)]

/-- The bisector estimate for unit vectors `p, q` in the
first quadrant and `n = ‖p + q‖`. The chord `q - p` is perpendicular to `p + q`, so
`(q₂ - p₂)² n² = (p₁+q₁)² ‖p-q‖²`; also `‖p-q‖² = 4 - n²` and `n² = 2 + 2 p·q`. -/
theorem tight_core {m p₁ p₂ q₁ q₂ n : ℝ} (hm : 0 < m) (hp2 : 0 ≤ p₂) (hq2 : 0 ≤ q₂)
    (hp : p₁ ^ 2 + p₂ ^ 2 = 1) (hq : q₁ ^ 2 + q₂ ^ 2 = 1)
    (hn0 : 0 ≤ n) (hn : n ^ 2 = (p₁ + q₁) ^ 2 + (p₂ + q₂) ^ 2) (hs1 : 0 < p₁ + q₁)
    (hgap : 93 / 10 ≤ m * (q₂ - p₂) ^ 2) :
    (p₁ + q₁) + (p₂ + q₂) < m * (n - (1 + (p₁ * q₁ + p₂ * q₂))) := by
  -- `‖p+q‖² + ‖p-q‖² = 4`
  have hd : n ^ 2 + ((p₁ - q₁) ^ 2 + (p₂ - q₂) ^ 2) = 4 := by
    linear_combination hn + 2 * hp + 2 * hq
  -- the chord is perpendicular to the bisector
  have hperp : (p₁ + q₁) ^ 2 * ((p₁ - q₁) ^ 2 + (p₂ - q₂) ^ 2) = n ^ 2 * (q₂ - p₂) ^ 2 := by
    linear_combination ((p₁ ^ 2 - q₁ ^ 2) - (p₂ ^ 2 - q₂ ^ 2)) * hp
      - ((p₁ ^ 2 - q₁ ^ 2) - (p₂ ^ 2 - q₂ ^ 2)) * hq - (p₂ - q₂) ^ 2 * hn
  have hn2c : n ^ 2 = 2 + 2 * (p₁ * q₁ + p₂ * q₂) := by
    linear_combination hn + hp + hq
  have hc := tight_cube_bound hs1 hn0 hn
  have e1 : m * n * (4 - n ^ 2) * (p₁ + q₁) ^ 2 = m * n ^ 3 * (q₂ - p₂) ^ 2 := by
    linear_combination (m * n) * hperp - (m * n * (p₁ + q₁) ^ 2) * hd
  have e2 : 93 / 10 * n ^ 3 ≤ m * n ^ 3 * (q₂ - p₂) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hgap (pow_nonneg hn0 3)]
  have e3 : 0 ≤ m * n * (n - 2) ^ 2 * (p₁ + q₁) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hm.le hn0) (sq_nonneg _)) (sq_nonneg _)
  have h8 : 186 / 23 * ((p₁ + q₁) + (p₂ + q₂)) * (p₁ + q₁) ^ 2 ≤
      4 * m * n * (2 - n) * (p₁ + q₁) ^ 2 := by
    linarith
  have h9 : 186 / 23 * ((p₁ + q₁) + (p₂ + q₂)) ≤ 4 * m * n * (2 - n) :=
    le_of_mul_le_mul_right h8 (pow_pos hs1 2)
  have hmc : m * (1 + (p₁ * q₁ + p₂ * q₂)) = m * n ^ 2 / 2 := by
    linear_combination (-m / 2) * hn2c
  have hpos : 0 < (p₁ + q₁) + (p₂ + q₂) := by linarith
  linarith

/-- The two splits of the rectangle `(h, w) = p + q`, for `m ≥ 81`, `a = √m/2` and
`b = m - 33/5`.

* Low-rank term: `(h, w) = (h, x) + (0, μ)` with `(h, x)` on the ray through `p`.
  The common-label bound at `(h, x)` and the rank bound `μ a` on the width axis
  fall short of the character-table price at `(h, w)` by more than `h + w`.
* Sparse term: `(h, w) = (ν, 0) + (z, w)` with `(z, w)` on the ray through `q`.
  The support bound `ν (2m - 33/5)` on the height axis and the common-label bound at `(z, w)`
  fall short of the same price by more than `h + w`. -/
theorem tight_split {m : ℝ} (hm : 81 ≤ m) :
    ∃ h w x μ z ν : ℝ, 0 < h ∧ 0 < w ∧ 0 ≤ μ ∧ 0 ≤ z ∧ 0 ≤ ν ∧ w = x + μ ∧ h = ν + z ∧
      (h + Real.sqrt (h ^ 2 + x ^ 2)) * m + μ * (Real.sqrt m / 2) + (h + w) <
        (h + Real.sqrt (h ^ 2 + w ^ 2)) * m ∧
      ν * (2 * m - 33 / 5) + (z + Real.sqrt (z ^ 2 + w ^ 2)) * m + (h + w) <
        (h + Real.sqrt (h ^ 2 + w ^ 2)) * m := by
  have hm0 : 0 < m := by linarith
  -- `k = √m`
  obtain ⟨k, hk0, hkk⟩ : ∃ k : ℝ, 0 < k ∧ Real.sqrt m = k := ⟨_, Real.sqrt_pos.mpr hm0, rfl⟩
  have hk2 : k ^ 2 = m := by rw [← hkk]; exact Real.sq_sqrt hm0.le
  have hk9 : 9 ≤ k := by
    by_contra hlt
    rw [not_le] at hlt
    have := mul_lt_mul'' hlt hlt hk0.le hk0.le
    linarith
  rw [hkk]
  -- `p = (p₁, p₂)` with `p₂ = a/m = 1/(2k)`
  obtain ⟨p₂, hp2pos, hp₂⟩ : ∃ p₂ : ℝ, 0 < p₂ ∧ p₂ * (2 * k) = 1 :=
    ⟨1 / (2 * k), div_pos one_pos (mul_pos two_pos hk0),
      one_div_mul_cancel (mul_pos two_pos hk0).ne'⟩
  have hkp : k * p₂ = 1 / 2 := by linarith
  have hp2le : p₂ ≤ 1 / 18 := by linarith [mul_le_mul_of_nonneg_right hk9 hp2pos.le]
  have hp2sq : p₂ ^ 2 ≤ 1 / 324 := by
    have := mul_le_mul hp2le hp2le hp2pos.le (by norm_num)
    linarith
  obtain ⟨p₁, hp1pos, hp⟩ : ∃ p₁ : ℝ, 0 < p₁ ∧ p₁ ^ 2 + p₂ ^ 2 = 1 :=
    ⟨Real.sqrt (1 - p₂ ^ 2), Real.sqrt_pos.mpr (by linarith),
      by rw [Real.sq_sqrt (by linarith)]; ring⟩
  -- `q = (q₁, q₂)` with `q₁ = b/m = 1 - (33/5)/m`
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℝ, q₁ * m = m - 33 / 5 :=
    ⟨(m - 33 / 5) / m, div_mul_cancel₀ _ hm0.ne'⟩
  have hq1lb : 1 - 33 / 5 / 81 ≤ q₁ := by
    by_contra hlt
    rw [not_le] at hlt
    have := mul_lt_mul_of_pos_right hlt hm0
    linarith
  have hq1le : q₁ ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have := mul_lt_mul_of_pos_right hlt hm0
    linarith
  have hq1nn : 0 ≤ q₁ := by linarith
  have hq1sq : q₁ ^ 2 ≤ 1 := by
    have := mul_le_mul hq1le hq1le hq1nn zero_le_one
    linarith
  obtain ⟨q₂, hq2nn, hq⟩ : ∃ q₂ : ℝ, 0 ≤ q₂ ∧ q₁ ^ 2 + q₂ ^ 2 = 1 :=
    ⟨Real.sqrt (1 - q₁ ^ 2), Real.sqrt_nonneg _, by rw [Real.sq_sqrt (by linarith)]; ring⟩
  -- `y = m q₂` satisfies `y²/m = (33/5)(1 + q₁) > 3.55²`
  have hY : (k * q₂) ^ 2 = 33 / 5 * (1 + q₁) := by
    linear_combination q₂ ^ 2 * hk2 + m * hq - (1 + q₁) * hq₁
  have hY355 : 71 / 20 ≤ k * q₂ := by
    by_contra hlt
    rw [not_le] at hlt
    have hkq := mul_nonneg hk0.le hq2nn
    have := mul_lt_mul'' hlt hlt hkq hkq
    linarith
  have hq2pos : 0 < q₂ := by
    by_contra hle
    rw [not_lt] at hle
    have h0 : q₂ = 0 := le_antisymm hle hq2nn
    rw [h0, mul_zero] at hY355
    linarith
  have hq2p2 : p₂ ≤ q₂ := by
    by_contra hlt
    rw [not_le] at hlt
    have := mul_lt_mul_of_pos_left hlt hk0
    linarith
  have hp1q1 : q₁ ≤ p₁ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := mul_lt_mul'' hlt hlt hp1pos.le hp1pos.le
    have h2 := mul_le_mul hq2p2 hq2p2 hp2pos.le hq2nn
    linarith
  have hcross : q₁ * p₂ ≤ p₁ * q₂ := mul_le_mul hp1q1 hq2p2 hp2pos.le hp1pos.le
  -- `(y - a)² ≥ 9.3 m`
  have hgap : 93 / 10 ≤ m * (q₂ - p₂) ^ 2 := by
    have e : m * (q₂ - p₂) ^ 2 = (k * q₂ - 1 / 2) ^ 2 := by
      linear_combination (-(q₂ - p₂) ^ 2) * hk2 - (2 * k * q₂ - k * p₂ - 1 / 2) * hkp
    rw [e]
    have h305 : 61 / 20 ≤ k * q₂ - 1 / 2 := by linarith
    have := mul_le_mul h305 h305 (by norm_num) (by linarith)
    linarith
  -- `n = ‖p + q‖`
  obtain ⟨n, hn0, hn, hnsq⟩ : ∃ n : ℝ, 0 ≤ n ∧ n ^ 2 = (p₁ + q₁) ^ 2 + (p₂ + q₂) ^ 2 ∧
      Real.sqrt ((p₁ + q₁) ^ 2 + (p₂ + q₂) ^ 2) = n :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity), rfl⟩
  have hcore := tight_core hm0 hp2pos.le hq2nn hp hq hn0 hn (by linarith) hgap
  -- the coefficients `λ = h/p₁` and `λ' = w/q₂`
  obtain ⟨l, hl0, hl⟩ : ∃ l : ℝ, 0 ≤ l ∧ l * p₁ = p₁ + q₁ :=
    ⟨(p₁ + q₁) / p₁, div_nonneg (by linarith) hp1pos.le, div_mul_cancel₀ _ hp1pos.ne'⟩
  obtain ⟨l', hl'0, hl'⟩ : ∃ l' : ℝ, 0 ≤ l' ∧ l' * q₂ = p₂ + q₂ :=
    ⟨(p₂ + q₂) / q₂, div_nonneg (by linarith) hq2nn, div_mul_cancel₀ _ hq2pos.ne'⟩
  have hμ : ((p₂ + q₂) - l * p₂) * p₁ = q₂ * p₁ - q₁ * p₂ := by
    linear_combination (-p₂) * hl
  have hν : ((p₁ + q₁) - l' * q₁) * q₂ = p₁ * q₂ - p₂ * q₁ := by
    linear_combination (-q₁) * hl'
  refine ⟨p₁ + q₁, p₂ + q₂, l * p₂, (p₂ + q₂) - l * p₂, l' * q₁, (p₁ + q₁) - l' * q₁,
    by linarith, by linarith, ?_, mul_nonneg hl'0 hq1nn, ?_, by ring, by ring, ?_, ?_⟩
  · by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_neg_of_pos hneg hp1pos
    linarith
  · by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_neg_of_pos hneg hq2pos
    linarith
  · -- the low-rank split
    rw [hnsq, show (p₁ + q₁) ^ 2 + (l * p₂) ^ 2 = l ^ 2 by
      linear_combination (-(l * p₁ + (p₁ + q₁))) * hl + l ^ 2 * hp, Real.sqrt_sq hl0]
    have key : l * m + ((p₂ + q₂) - l * p₂) * (k / 2) = m * (1 + (p₁ * q₁ + p₂ * q₂)) := by
      linear_combination (m * (1 - l)) * hp + (m * p₁) * hl
        + (((p₂ + q₂) - l * p₂) * p₂) * hk2 - (((p₂ + q₂) - l * p₂) * k) * hkp
    linarith
  · -- the sparse split
    rw [hnsq, show (l' * q₁) ^ 2 + (p₂ + q₂) ^ 2 = l' ^ 2 by
      linear_combination (-(l' * q₂ + (p₂ + q₂))) * hl' + l' ^ 2 * hq, Real.sqrt_sq hl'0]
    have key : ((p₁ + q₁) - l' * q₁) * (2 * m - 33 / 5) + (l' * q₁ + l') * m =
        (p₁ + q₁) * m + m * (1 + (p₁ * q₁ + p₂ * q₂)) := by
      linear_combination (m * (1 - l')) * hq + (m * q₂) * hl' - ((p₁ + q₁) - l' * q₁) * hq₁
    linarith

end InnerProduct
