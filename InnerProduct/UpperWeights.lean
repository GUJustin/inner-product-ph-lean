import InnerProduct.UpperRank

/-! Weighted error and amplification. The weight may be concentrated on errors of
previous choices. This derandomizes a majority of three without an independence API. -/
namespace InnerProduct.Upper
open Finset
noncomputable section
variable {X Y : Type} {K : Type*} [Field K]

variable {Z : Type} [Fintype Z]

def err (w : Z → ℝ) (a b : Z → Bool) : ℝ := ∑ z, if a z = b z then 0 else w z

theorem err_self (w : Z → ℝ) (a : Z → Bool) : err w a a = 0 := by simp [err]

theorem err_symm (w : Z → ℝ) (a b : Z → Bool) : err w a b = err w b a := by
  simp [err,eq_comm]

theorem err_triangle {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (a b c : Z → Bool) :
    err w a c ≤ err w a b + err w b c := by
  unfold err
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  cases a z <;> cases b z <;> cases c z <;> simp [add_nonneg (hw z) (hw z)]

theorem err_xor (w : Z → ℝ) (a b c : Z → Bool) :
    err w (fun z => a z ^^ b z) c = err w a (fun z => c z ^^ b z) := by
  unfold err
  refine sum_congr rfl fun z _ => ?_
  beta_reduce
  cases a z <;> cases b z <;> cases c z <;> rfl

theorem err_le {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (a b : Z → Bool) :
    err w a b ≤ ∑ z, w z :=
  sum_le_sum fun z _ => by split <;> simp [hw]

variable [Fintype X] [Fintype Y]

/-- For every weighting, some Boolean output meets both budgets. -/
def Good (K : Type*) [Field K] (r ε : ℝ) (b : X × Y → Bool) : Prop :=
  ∀ w : X × Y → ℝ, (∀ z, 0 ≤ w z) →
    ∃ a, Cheap K r a ∧ err w a b ≤ ε * ∑ z, w z

theorem Good.mono {r r' ε : ℝ} {b : X × Y → Bool}
    (h : Good K r ε b) (hr : r ≤ r') : Good K r' ε b := by
  intro w hw
  obtain ⟨a,c,e⟩ := h w hw
  exact ⟨a,c.mono hr,e⟩

theorem Good.exact {r ε : ℝ} {b : X × Y → Bool}
    (h : Cheap K r b) (he : 0 ≤ ε) : Good K r ε b := by
  intro w hw
  exact ⟨b,h,by rw [err_self]; exact mul_nonneg he (sum_nonneg fun i _ => hw i)⟩

def miss (w : Z → ℝ) (a b : Z → Bool) (z : Z) := if a z = b z then 0 else w z

omit [Fintype Z] in
theorem miss_nn {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (a b : Z → Bool) (z : Z) :
    0 ≤ miss w a b z := by unfold miss; split <;> simp [hw]

theorem err_vote {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (a b c y : Z → Bool) :
    err w (fun z => vote (a z) (b z) (c z)) y ≤
      err (miss w a y) b y + err (fun z => miss w a y z + miss w b y z) c y := by
  unfold err
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  cases ha : a z <;> cases hb : b z <;> cases hc : c z <;> cases hy : y z <;>
    simp [miss, vote, ha, hb, hc, hy] <;> linarith [hw z]

/-- Charge the second approximation for overlap with the first error set and
a small multiple of its own error. Charge the third for both overlaps. The
majority can err only on the union of these three pairwise intersections. -/
theorem Good.boost {r ε : ℝ} {y : X × Y → Bool} (h : Good K r ε y)
    (hr : 1 ≤ r) (he : 0 ≤ ε) (hs : ε ≤ 1/4096) :
    Good K (8*r) (ε/1024) y := by
  intro w hw
  let W := ∑ z, w z
  have hn : 0 ≤ W := sum_nonneg fun i _ => hw i
  obtain ⟨a,ca,ea⟩ := h w hw
  obtain ⟨b,cb,eb⟩ := h (fun z => miss w a y z + ε * w z)
    (fun z => add_nonneg (miss_nn hw _ _ _) (mul_nonneg he (hw z)))
  obtain ⟨c,cc,ec⟩ := h (fun z => miss w a y z + miss w b y z)
    (fun z => add_nonneg (miss_nn hw _ _ _) (miss_nn hw _ _ _))
  refine ⟨_,ca.majority cb cc hr,(err_vote hw a b c y).trans ?_⟩
  have eq : err (fun z => miss w a y z + ε * w z) b y =
      err (miss w a y) b y + ε * err w b y := by
    unfold err
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [eq,sum_add_distrib,← mul_sum] at eb
  rw [sum_add_distrib] at ec
  change err (miss w a y) b y + ε * err w b y ≤ ε * (err w a y + ε * W) at eb
  change _ ≤ ε * (err w a y + err w b y) at ec
  change err w a y ≤ ε * W at ea
  change _ ≤ ε/1024 * W
  linarith [mul_le_mul_of_nonneg_left ea he,
    mul_le_mul_of_nonneg_right hs (mul_nonneg he hn),mul_nonneg he hn]

end
end InnerProduct.Upper
