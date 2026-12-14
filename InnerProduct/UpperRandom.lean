import InnerProduct.UpperBlocks

/-!
# The entrywise guarantee in Appendix A

Translate the rows and columns by independent uniform words. The translation
moves any given entry uniformly over the matrix. The signs needed to undo its
effect on the Walsh matrix factor into a row sign and a column sign.
-/

namespace InnerProduct
open Finset
namespace Upper

variable {n : ℕ}

def shift (x a : Word n) : Word n := fun i => x i ^^ a i

theorem unshift (x a : Word n) : shift (shift x a) a = x := by
  funext i
  simp [shift]

theorem shift_injective (x : Word n) : Function.Injective (shift x) := by
  exact Function.LeftInverse.injective (g := shift x) (fun a => by funext i; simp [shift])

theorem ip_shift (x a y : Word n) :
    ip n (shift x a) y = (ip n x y ^^ ip n a y) := by
  simp only [ip_sum]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [oddBit]
  | @insert i s hi ih =>
    simp only [sum_insert hi, odd_add, odd_step, ih]
    exact (show ∀ u v w c d : Bool, (((u ^^ v) && w) ^^ (c ^^ d)) =
      (((u && w) ^^ c) ^^ ((v && w) ^^ d)) by decide) _ _ _ _ _

variable (K : Type*) [Field K]

theorem walsh_shift (x a y : Word n) :
    walsh K n (shift x a) y = walsh K n x y * walsh K n a y := by
  unfold walsh
  rw [ip_shift]
  cases ip n x y <;> cases ip n a y <;> simp

theorem walsh_symm (x y : Word n) : walsh K n x y = walsh K n y x := by
  simp [walsh, ip, Bool.and_comm]

theorem restore (x y a b : Word n) :
    walsh K n x b * walsh K n (shift x a) (shift y b) * walsh K n a (shift y b) =
      walsh K n x y := by
  rw [mul_assoc, ← walsh_shift, unshift, mul_comm, walsh_symm K x (shift y b),
    walsh_symm K x b, ← walsh_shift, unshift, walsh_symm]

end Upper
open Upper

/-- Either upper bound gives a distribution on matrices of the same rank budget.
For each entry, at most one percent of the 4^n equally likely seeds give an error. -/
theorem walsh_randomize {K : Type*} [Field K] [DecidableEq K] {n : ℕ} {r : ℝ}
    (h : ∃ L : Matrix (Word n) (Word n) K, (L.rank : ℝ) ≤ r ∧
      (hammingDist L (walsh K n) : ℝ) ≤ 4^n / 100) :
    ∃ M : Word n × Word n → Matrix (Word n) (Word n) K,
      (∀ s, ((M s).rank : ℝ) ≤ r) ∧
      ∀ x y, (#{s | M s x y ≠ walsh K n x y} : ℝ) ≤ 4^n / 100 := by
  obtain ⟨L, hr, he⟩ := h
  let M := fun s : Word n × Word n =>
    Matrix.diagonal (fun x => walsh K n x s.2) *
    L.submatrix (fun x => shift x s.1) (fun y => shift y s.2) *
    Matrix.diagonal (fun y => walsh K n s.1 (shift y s.2))
  refine ⟨M, fun s => ?_, fun x y => ?_⟩
  · exact le_trans (Nat.cast_le.mpr ((Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le L _ _)))) hr
  · refine le_trans (Nat.cast_le.mpr ?_) he
    unfold hammingDist
    apply card_le_card_of_injOn (fun s => (shift x s.1, shift y s.2))
    · intro s hs
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hs ⊢
      intro e
      apply hs
      simp only [M, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, e]
      exact restore K x y s.1 s.2
    · intro s _ t _ hst
      exact Prod.ext (shift_injective x (congrArg Prod.fst hst))
        (shift_injective y (congrArg Prod.snd hst))

end InnerProduct

#print axioms InnerProduct.walsh_randomize
