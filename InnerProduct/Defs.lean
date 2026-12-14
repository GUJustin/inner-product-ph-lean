import Mathlib

/-!
# Shared definitions

Definitions used by every part of the formal proof that inner product modulo two
is outside the communication polynomial hierarchy.

* `ip n x y` is the inner product modulo two of two `n`-bit strings.
* `walsh R n` is the `2^n × 2^n` Walsh–Hadamard matrix `(-1)^{ip n x y}` over a ring `R`.
* `hammingDist A B` counts the entries in which two matrices differ.
* `WalshRigidAt K n r` says that every matrix over `K` of rank at most `r` differs from
  `walsh K n` in more than `4^n / 100` entries.
* `RectFormula α β` is a formula whose leaves are rectangles `A × B` or their complements
  and whose gates are ANDs and ORs of arbitrary finite fan-in.
* `InPHcc f` says that the family `f` has formulas of constant depth and quasipolynomial
  size, which is the rectangle-formula description of the communication polynomial
  hierarchy (Razborov–Sherstov, Definition 7.3).
-/

namespace InnerProduct

/-- Inner product modulo two of two `n`-bit strings. -/
def ip (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i => x i && y i).card % 2 = 1)

/-- The Walsh–Hadamard matrix `(-1)^{ip n x y}` over a ring `R`. -/
def walsh (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) R :=
  fun x y => if ip n x y then -1 else 1

/-- The number of entries in which two matrices differ. -/
def hammingDist {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq R]
    (A B : Matrix ι κ R) : ℕ :=
  (Finset.univ.filter fun p : ι × κ => A p.1 p.2 ≠ B p.1 p.2).card

/-- Every matrix of rank at most `r` over `K` differs from the Walsh–Hadamard matrix in
more than `4^n / 100` entries. -/
def WalshRigidAt (K : Type*) [Field K] [DecidableEq K] (n r : ℕ) : Prop :=
  ∀ L : Matrix (Fin n → Bool) (Fin n → Bool) K, L.rank ≤ r →
    (4 : ℝ) ^ n / 100 < hammingDist L (walsh K n)

/-- Formulas over rectangles. A leaf is a rectangle `A × B` or the complement of one; a gate
is an AND or an OR of a finite family of subformulas. -/
inductive RectFormula (α β : Type) : Type
  | rect (A : Set α) (B : Set β) : RectFormula α β
  | corect (A : Set α) (B : Set β) : RectFormula α β
  | and {k : ℕ} (f : Fin k → RectFormula α β) : RectFormula α β
  | or {k : ℕ} (f : Fin k → RectFormula α β) : RectFormula α β

namespace RectFormula

variable {α β : Type}

/-- The value of a formula at a pair of inputs. -/
def eval : RectFormula α β → α → β → Prop
  | rect A B, x, y => x ∈ A ∧ y ∈ B
  | corect A B, x, y => ¬ (x ∈ A ∧ y ∈ B)
  | and f, x, y => ∀ i, eval (f i) x y
  | or f, x, y => ∃ i, eval (f i) x y

/-- Depth: leaves have depth zero, and a gate adds one to the largest depth below it. -/
def depth : RectFormula α β → ℕ
  | rect _ _ => 0
  | corect _ _ => 0
  | and f => 1 + Finset.univ.sup fun i => depth (f i)
  | or f => 1 + Finset.univ.sup fun i => depth (f i)

/-- Size: the number of gates and leaves. -/
def size : RectFormula α β → ℕ
  | rect _ _ => 1
  | corect _ _ => 1
  | and f => 1 + ∑ i, size (f i)
  | or f => 1 + ∑ i, size (f i)

end RectFormula

/-- A family of two-party functions is in the communication polynomial hierarchy if, for all
large `n`, it has rectangle formulas of depth at most a constant `d` and size at most
`2^{(log n)^c}` for a constant `c`. -/
def InPHcc (f : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∃ d c : ℕ, ∀ᶠ n in Filter.atTop, ∃ φ : RectFormula (Fin n → Bool) (Fin n → Bool),
    φ.depth ≤ d ∧ (φ.size : ℝ) ≤ 2 ^ (Real.logb 2 n ^ c) ∧
      ∀ x y, (φ.eval x y ↔ f n x y = true)

end InnerProduct
