import InnerProduct.UpperCounts

/-! Recursive correction for the odd-characteristic bound in Appendix A.
The reference Z records the previous estimates. At each level update them to A,
pay for the parity of Z xor A, then recurse on the remaining changes A xor B.
A factor of 8 in log rank is offset by shrinking the window by a factor of 16. -/
namespace InnerProduct.Upper
open Finset
noncomputable section
variable {X Y : Type} {K : Type*} [Field K]

variable [Fintype X] [Fintype Y] {I : Type} [Fintype I]

def delta (A B : I → X × Y → Bool) (i : I) (z : X × Y) := A i z ^^ B i z

omit [Fintype I] in
theorem err_delta (w : X × Y → ℝ) (A B : I → X × Y → Bool) (i : I) :
    err w (fun _ => false) (delta A B i) = err w (A i) (B i) := by
  unfold delta err
  refine sum_congr rfl fun z _ => ?_
  beta_reduce
  cases A i z <;> cases B i z <;> rfl

omit [Fintype X] [Fintype Y] in
theorem correction (Z A B : I → X × Y → Bool) :
    parity (delta Z B) = fun z => parity (delta Z A) z ^^ parity (delta A B) z := by
  unfold delta
  rw [parity_xor,parity_xor,parity_xor]
  funext z
  exact (show ∀ x y u : Bool, (x ^^ u) = ((x ^^ y) ^^ (y ^^ u)) by decide) _ _ _

theorem err_pair {w : X × Y → ℝ} (hw : ∀ z, 0 ≤ w z) (a b x y : X × Y → Bool) :
    err w (fun z => a z ^^ b z) (fun z => x z ^^ y z) ≤ err w a x + err w b y := by
  unfold err
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  beta_reduce
  cases a z <;> cases b z <;> cases x z <;> cases y z <;> simp [add_nonneg (hw z) (hw z)]

theorem window_bit (p : ℕ) [Fact p.Prime] [CharP K p]
    (B : I → X × Y → Bool) {w : X × Y → ℝ} (hw : ∀ z, 0 ≤ w z)
    {r D : ℝ} (hr : 1 ≤ r) (hk : (Fintype.card I : ℝ) ≤ 2^r) (hD : 0 ≤ D)
    (hb : ∀ i, Cheap K (4*r) (B i)) :
    ∃ a, Cheap K (12*p*D*r) a ∧
      D^2 * err w a (parity B) ≤ ∑ i, err w (fun _ => false) (B i) := by
  obtain ⟨sg,hs⟩ := signing w univ B
  obtain ⟨g,d,hd,hg,he⟩ := periodic_bit K p ⌊D⌋₊
  refine ⟨_,?_,(err_window hw hD sg B g he).trans hs⟩
  refine (signed_rank hr hk sg B hb d _ hg).mono (pow_mono ?_)
  have hu : (d:ℝ) ≤ p * (2*D) := by
    apply le_trans (Nat.cast_le.mpr hd)
    push_cast
    gcongr
    exact Nat.floor_le hD
  calc
    _ ≤ 6*r*(p*(2*D)) := mul_le_mul_of_nonneg_left hu (by linarith)
    _ = _ := by ring

/-- The two error assumptions budget the current residual and the much smaller
error of the next set of estimates. The conclusion charges only the residual. -/
theorem correct (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (B : I → X × Y → Bool) {w : X × Y → ℝ} (hw : ∀ z, 0 ≤ w z)
    (fuel : ℕ) (Z : I → X × Y → Bool) (r D ε q : ℝ)
    (hr : 1 ≤ r) (hk : (Fintype.card I : ℝ) ≤ 2^r)
    (hd : 0 ≤ D) (hf : D < fuel) (he : 0 ≤ ε) (hs : ε ≤ 1/4096) (hq : 0 ≤ q)
    (hz : ∀ i, Cheap K r (Z i)) (hb : ∀ i, Good K r ε (B i))
    (hm : ∑ i, err w (Z i) (B i) ≤ D^2*q/4)
    (ht : Fintype.card I * (ε * ∑ z, w z) ≤ D^2*q/2048) :
    ∃ a, Cheap K (32*p*D*r) a ∧ err w a (parity (delta Z B)) ≤ q := by
  induction fuel generalizing Z r D ε q with
  | zero => simp at hf; linarith
  | succ n ih =>
    have hr0 : 0 ≤ r := by linarith
    by_cases small : D < 1
    · refine ⟨_,Cheap.zero K (by positivity),(err_parity hw (delta Z B)).trans ?_⟩
      simp_rw [err_delta]
      exact hm.trans (by linarith [mul_le_mul_of_nonneg_right (show D^2 ≤ 1 by nlinarith) hq])
    have hdp : 0 < D := by linarith
    push_cast at hf
    have hfn : D/16 < n := by
      have hn : 1 ≤ (n:ℝ) := by
        exact_mod_cast (show 1 ≤ n from Nat.one_le_iff_ne_zero.mpr (by
          intro h; subst n; norm_num at hf; linarith))
      linarith
    choose A ca ea using fun i => hb i w hw
    have ha : ∑ i, err w (A i) (B i) ≤ D^2*q/2048 := by
      refine le_trans (sum_le_sum (s := univ) fun i _ => ea i) ?_
      simpa [sum_const,nsmul_eq_mul] using ht
    have hc (i : I) : Cheap K (4*r) (delta Z A i) :=
      ((hz i).xor (ca i) hr0 hr0).mono (by linarith)
    obtain ⟨u,cu,eu⟩ := window_bit p (delta Z A) hw hr hk hd hc
    have hue : err w u (parity (delta Z A)) ≤ q/2 := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < D^2)
      simp_rw [err_delta] at eu
      have hsum : ∑ i, err w (Z i) (A i) ≤
          (∑ i, err w (Z i) (B i)) + ∑ i, err w (A i) (B i) := by
        rw [← sum_add_distrib]
        exact sum_le_sum fun i _ => by
          rw [err_symm w (A i)]
          exact err_triangle hw _ _ _
      linarith [mul_nonneg (sq_nonneg D) hq]
    obtain ⟨v,cv,ev⟩ := ih A (8*r) (D/16) (ε/1024) (q/2)
      (by linarith) (hk.trans (pow_mono (by linarith))) (by positivity) hfn
      (by positivity) (by linarith) (by positivity) (fun i => (ca i).mono (by linarith))
      (fun i => (hb i).boost hr he hs)
      (by linarith [mul_nonneg (sq_nonneg D) hq])
      (by linarith [mul_nonneg (sq_nonneg D) hq])
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
    have h2 : 1 ≤ (p:ℝ)*D*r := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 (le_of_not_gt small)) hr
    refine ⟨_,(cu.xor cv (by positivity) (by positivity)).mono (by linarith),?_⟩
    rw [correction Z A B]
    exact (err_pair hw _ _ _ _).trans (by linarith)

def eps : ℝ := 1/4096

theorem compose (p : ℕ) [Fact p.Prime] [CharP K p]
    (B : I → X × Y → Bool) {r : ℝ} (hr : 1 ≤ r)
    (hk : (Fintype.card I : ℝ) ≤ 2^r) (hb : ∀ i, Good K r eps (B i)) :
    Good K (4096*p*Real.sqrt (Fintype.card I)*r) eps (parity B) := by
  intro w hw
  let D := 128 * Real.sqrt (Fintype.card I)
  let W := ∑ z, w z
  have hW : 0 ≤ W := sum_nonneg fun z _ => hw z
  have hD : D^2 = 16384 * (Fintype.card I:ℝ) := by
    unfold D; rw [mul_pow,Real.sq_sqrt (by positivity)]; norm_num
  obtain ⟨fuel,hf⟩ := exists_nat_gt D
  let Z := fun (_ : I) (_ : X × Y) => false
  have hn : 0 ≤ (Fintype.card I:ℝ) * W := by positivity
  have hm : ∑ i, err w (Z i) (B i) ≤ D^2*(eps*W)/4 := by
    refine le_trans (sum_le_sum (s := univ) fun i _ => err_le hw (Z i) (B i)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,hD]
    unfold eps
    exact le_of_eq (by unfold W;ring)
  have ht : Fintype.card I * (eps*W) ≤ D^2*(eps*W)/2048 := by
    rw [hD]; unfold eps; linarith
  obtain ⟨a,c,e⟩ := correct p B hw fuel Z r D eps (eps*W) hr hk (by unfold D; positivity)
    hf (by unfold eps; norm_num) le_rfl (by unfold eps; positivity)
    (fun _ => Cheap.zero _ (by linarith)) hb hm ht
  refine ⟨a,c.mono (le_of_eq (by unfold D; ring)),?_⟩
  have eq : delta Z B = B := by funext i z; simp [delta,Z]
  rw [eq] at e
  exact e

end
end InnerProduct.Upper
