import InnerProduct.Defs
import OAI.LinearAlgebra.FiniteFourier.CharacterSaturation

/-!
# The Walsh–Hadamard matrix as a character table

The Walsh–Hadamard matrix `walsh K n` is the character table of the group `(ZMod 2)^n`
over a field `K` of characteristic other than two, after relabeling rows and columns.
Hence its spectral price at every rectangle is OpenAI's character-table formula
(`enumerated_fourier_rectanglePrice`) with `log₂ |G| = n`.
-/

namespace InnerProduct

open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

noncomputable section

/-- The group `(ZMod 2)^n`. -/
abbrev BitGroup (n : ℕ) := Fin n → ZMod 2

variable {K : Type*} [Field K]

/-- The sign `(-1)^a` of `a : ZMod 2`, as a unit. -/
def zsign (K : Type*) [Field K] (a : ZMod 2) : Kˣ := (-1) ^ a.val

theorem zsign_zero : zsign K 0 = 1 := by simp [zsign]

theorem zsign_one : zsign K 1 = -1 := by
  unfold zsign
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem zmod_two_nsmul (a : ZMod 2) : 2 • a = 0 := by
  revert a; decide

theorem zsign_add (a b : ZMod 2) : zsign K (a + b) = zsign K a * zsign K b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [zsign_zero, zsign_one, show (1 + 1 : ZMod 2) = 0 from rfl]

theorem zsign_injective (hK : ringChar K ≠ 2) : Function.Injective (zsign K) := by
  have hne : (-1 : Kˣ) ≠ 1 := by
    intro h
    exact Ring.neg_one_ne_one_of_char_ne_two hK (by simpa using congrArg Units.val h)
  intro a b hab
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · rfl
  · rw [zsign_zero, zsign_one] at hab; exact (hne hab.symm).elim
  · rw [zsign_zero, zsign_one] at hab; exact (hne hab).elim
  · rfl

/-- The character `y ↦ (-1)^{⟨g, y⟩}` of `(ZMod 2)^n`. -/
def bitChar (K : Type*) [Field K] {n : ℕ} (g : BitGroup n) : Character (BitGroup n) K :=
  MonoidHom.mk' (fun y => zsign K (∑ i, g i * (Multiplicative.toAdd y) i)) (by
    intro a b
    simp only [toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, zsign_add])

theorem bitChar_apply {n : ℕ} (g y : BitGroup n) :
    (bitChar K g (Multiplicative.ofAdd y)) = zsign K (∑ i, g i * y i) := rfl

theorem bitChar_injective (hK : ringChar K ≠ 2) (n : ℕ) :
    Function.Injective (bitChar K (n := n)) := by
  intro g h hgh
  funext i
  have he := DFunLike.congr_fun hgh (Multiplicative.ofAdd (Pi.single i 1))
  rw [bitChar_apply, bitChar_apply] at he
  have hsum : ∀ f : BitGroup n, ∑ j, f j * (Pi.single i (1 : ZMod 2) : BitGroup n) j = f i := by
    intro f
    simp [Pi.single_apply]
  rw [hsum, hsum] at he
  exact zsign_injective hK he

theorem card_bitGroup (n : ℕ) : Fintype.card (BitGroup n) = 2 ^ n := by
  simp [BitGroup]

theorem bitGroup_exponent (n : ℕ) (hn : 0 < n) : AddMonoid.exponent (BitGroup n) = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (BitGroup n) := inferInstance
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [AddMonoid.exponent_eq_prime_iff Nat.prime_two]
  intro g hg
  refine addOrderOf_eq_prime ?_ hg
  funext i
  exact zmod_two_nsmul (g i)

theorem bitGroup_admissible (hK : ringChar K ≠ 2) (n : ℕ) (hn : 0 < n) :
    Admissible (BitGroup n) K := by
  refine ⟨?_, -1, ?_⟩
  · rw [card_bitGroup, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero _ (Ring.two_ne_zero hK)
  · rw [bitGroup_exponent n hn]
    have := ringChar.charP K
    exact IsPrimitiveRoot.neg_one (ringChar K) hK

/-- The characters of `(ZMod 2)^n` are exactly the maps `y ↦ (-1)^{⟨g, y⟩}`. -/
def bitCharEquiv (hK : ringChar K ≠ 2) (n : ℕ) (hn : 0 < n) :
    BitGroup n ≃ Character (BitGroup n) K :=
  Equiv.ofBijective (bitChar K) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨bitChar_injective hK n, (card_character _ K (bitGroup_admissible hK n hn)).symm⟩)

/-- `Bool ≃ ZMod 2`. -/
def boolZMod : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

/-- Bit strings as elements of `(ZMod 2)^n`. -/
def bitOf (n : ℕ) : (Fin n → Bool) ≃ BitGroup n := Equiv.piCongrRight fun _ => boolZMod

theorem bitOf_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitOf n x i = if x i then 1 else 0 := rfl

theorem sum_bitOf_mul {n : ℕ} (x y : Fin n → Bool) :
    ∑ i, bitOf n x i * bitOf n y i =
      (((Finset.univ.filter fun i => x i && y i).card : ℕ) : ZMod 2) := by
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bitOf_apply, bitOf_apply]
  cases x i <;> cases y i <;> simp

theorem zsign_natCast (k : ℕ) :
    ((zsign K (k : ZMod 2) : Kˣ) : K) = if k % 2 = 1 then -1 else 1 := by
  unfold zsign
  rw [ZMod.val_natCast]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- The Walsh–Hadamard matrix is the character table of `(ZMod 2)^n`, relabeled. -/
theorem walsh_eq_submatrix (hK : ringChar K ≠ 2) (n : ℕ) (hn : 0 < n) :
    walsh K n = ((fourierMatrix (BitGroup n) K).submatrix (bitCharEquiv hK n hn) id).submatrix
      (bitOf n) (bitOf n) := by
  ext x y
  simp only [Matrix.submatrix_apply, id, fourierMatrix, Matrix.of_apply]
  change _ = ((bitChar K (bitOf n x) (Multiplicative.ofAdd (bitOf n y)) : Kˣ) : K)
  rw [bitChar_apply, sum_bitOf_mul, zsign_natCast]
  simp only [walsh, ip, decide_eq_true_eq]

theorem logb_two_pow (n : ℕ) : Real.logb 2 (((2 ^ n : ℕ) : ℕ) : ℝ) = n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- The rectangle price of the Walsh–Hadamard matrix. -/
theorem walsh_rectanglePrice (hK : ringChar K ≠ 2) (P : SpectralPlacementPrices K Plane)
    (hP : FourierPlaneLaws P) (n : ℕ) (hn : 0 < n) {L W : ℝ} (hL : 0 ≤ L) :
    rectanglePrice (fourierPhasePrice P) (walsh K n) L W = (L + Real.sqrt (L^2 + W^2)) * n := by
  rw [walsh_eq_submatrix hK n hn, rectanglePrice, fourierPhasePrice_reindex]
  have h := enumerated_fourier_rectanglePrice P hP (bitGroup_admissible hK n hn)
    (bitCharEquiv hK n hn) (W := W) hL
  rw [card_bitGroup, logb_two_pow] at h
  exact h

theorem walsh_ne_zero (n : ℕ) : walsh K n ≠ 0 := by
  intro h
  have he := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  simp only [walsh, Matrix.zero_apply] at he
  split_ifs at he with hip
  · exact neg_ne_zero.mpr one_ne_zero he
  · exact one_ne_zero he

end

end InnerProduct
