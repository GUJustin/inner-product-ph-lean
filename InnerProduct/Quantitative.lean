import InnerProduct.ArthurMerlin
import InnerProduct.Tight
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws

/-!
# Quantitative communication lower bounds

Only the spectral plane over the three-element field is needed. The three
proofs can also be checked from Walsh rigidity alone in Agreement, SizeDepth
and ArthurMerlin, without any import from OpenAI's library.
-/
namespace InnerProduct
open Finset Real Upper Quant MeasureTheory
open OAI.LinearAlgebra.FiniteFourier OAI.LinearAlgebra.SpectralBooks

universe u

structure Quantitative : Prop where
  /-- Lemma 3.1. -/
  agreement {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Word n) (Word n) F)
    (hs : ∀ x y, A x y = 1 ∨ A x y = -1) {γ : ℝ} (hg : 0 < γ)
    (he : (hammingDist A (walsh F n) : ℝ) ≤ (1/2-γ)*4^n) :
    γ^2 * √(n:ℝ) ≤ 608 * logb 2 (1+(A.rank:ℝ))
  /-- Theorem 4.1. -/
  size_depth {n d s : ℕ} (hn : 1 ≤ n) {η : ℝ} (he : 0 < η) (hu : η ≤ 1/2) (hd : 1 ≤ d)
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Ω → Formula n) (hφ : ∀ ω, (φ ω).depth ≤ d) (hs : ∀ ω, (φ ω).leaves ≤ s)
    (hm : ∀ z, MeasurableSet {ω | (φ ω).value z = target n z})
    (hp : (1/2+η)*4^n ≤ ∑ z, μ.real {ω | (φ ω).value z = target n z}) :
    √(n:ℝ) ≤ (depthConst η * (1+logb 2 s / d))^d
  /-- Theorem 1.4. -/
  arthur_merlin : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {c : ℕ} (P : AM.Protocol Ω n c), AM.Correct μ P → a*√(n:ℝ) ≤ c

theorem quantitative_of_spectral_plane
    (h : ∃ P : SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2)),
      ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I F), ConvexOn ℝ Set.univ (P.price T)) :
    Quantitative := by
  obtain ⟨P,hP⟩ := h
  have h3 : ringChar F ≠ 2 := by unfold F; rw [ZMod.ringChar_zmod_n]; decide
  have hr : ∀ n, 1 ≤ n → Rigid n :=
    walsh_rigid_tight_of_planeLaws h3 (tangentPlane P) (tangentPlane_fourierPlaneLaws P hP)
  exact {
    agreement := fun hn => agreement_of_rigid (hr _ hn)
    size_depth := fun hn => size_depth_of_rigid (hr _ hn)
    arthur_merlin := am_of_rigid hr
  }

end InnerProduct
#print axioms InnerProduct.quantitative_of_spectral_plane
