/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Cancellation
public import TauCeti.Algebra.HopfAlgebra.Integral.GNS
public import TauCeti.Analysis.CStarAlgebra.SpatialNorm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# The regular unitary on the Haar GNS tensor square

The Hopf algebra's right cancellation equivalence preserves the product Haar inner
product. It therefore extends to a unitary on the Hilbert tensor square, sending
`Λ(a) ⊗ Λ(b)` to the class of `Δ(a)(1 ⊗ b)`. Algebraic cancellation gives
surjectivity before completion.

## References

* E. Bédos, G. J. Murphy and L. Tuset, *Co-Amenability of Compact Quantum Groups*, §2,
  for the regular unitary on the Haar GNS tensor square.
-/

public noncomputable section

open TensorProduct UniformSpace
open scoped InnerProduct InnerProductSpace

namespace TauCeti.AlgebraicHaar

section

variable {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A] [StarModule ℂ A]
  (h : AlgebraicHaar A)

local notation "ℋ" => h.toStarPositiveFunctional.HilbertGNS
local notation "Λ" => h.toStarPositiveFunctional.hilbertClassMap
local notation "H₂" => Completion (ℋ ⊗[ℂ] ℋ)
local notation "Λ₂" => h.hilbertTensorClassMap
local notation "productHaar" =>
  (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map h.toLinearMap h.toLinearMap)

/-- The tensor square of the Haar GNS class map, valued in the completed Hilbert tensor
product. -/
def hilbertTensorClassMap : A ⊗[ℂ] A →ₗ[ℂ] H₂ :=
  (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap.comp (TensorProduct.map Λ Λ)

/-- The class of a pure tensor is the completed tensor of the two classes. -/
@[simp]
theorem hilbertTensorClassMap_tmul (a b : A) :
    h.hilbertTensorClassMap (a ⊗ₜ[ℂ] b) = (Λ a ⊗ₜ[ℂ] Λ b : ℋ ⊗[ℂ] ℋ) := by
  simp [hilbertTensorClassMap]

/-- Algebraic tensor classes are dense in the completed Hilbert tensor square. -/
theorem denseRange_hilbertTensorClassMap : DenseRange h.hilbertTensorClassMap := by
  let φ := h.toStarPositiveFunctional
  let i : φ.GNS →L[ℂ] ℋ := Completion.toComplₗᵢ.toContinuousLinearMap
  have hi : DenseRange i := Completion.denseRange_coe
  have hmap := (TensorProduct.denseRange_mapL hi hi).comp
    (TensorProduct.map_surjective φ.classMap_surjective φ.classMap_surjective).denseRange
    (TensorProduct.mapL i i).continuous
  have heq : TensorProduct.map Λ Λ =
      (TensorProduct.mapL i i).toLinearMap.comp (TensorProduct.map φ.classMap φ.classMap) := by
    apply TensorProduct.ext'
    intro a b
    simp [StarPositiveFunctional.hilbertClassMap_apply, i, φ]
  rw [hilbertTensorClassMap, heq]
  exact Completion.denseRange_coe.comp hmap (Completion.continuous_coe _)

/-- The inner product of two tensor classes is the product Haar functional applied to
their star product. -/
theorem inner_hilbertTensorClassMap (x y : A ⊗[ℂ] A) :
    ⟪Λ₂ x, Λ₂ y⟫_ℂ = productHaar (star x * y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, inner_add_left (𝕜 := ℂ) (E := H₂), star_add, add_mul, h₁, h₂]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add, inner_add_right (𝕜 := ℂ) (E := H₂), mul_add, h₁, h₂]
    | tmul c d =>
      rw [h.hilbertTensorClassMap_tmul, h.hilbertTensorClassMap_tmul]
      rw [Completion.inner_coe (𝕜 := ℂ) (E := ℋ ⊗[ℂ] ℋ), TensorProduct.inner_tmul]
      simp [Algebra.TensorProduct.tmul_mul_tmul]

omit [StarModule ℂ A] in
private theorem productHaar_sandwich (z : A ⊗[ℂ] A) (b d : A) :
    productHaar ((1 ⊗ₜ[ℂ] star b) * z * (1 ⊗ₜ[ℂ] d)) =
      h (star b * TensorProduct.lid ℂ A (h.toLinearMap.rTensor A z) * d) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]

end

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A] (h : AlgebraicHaar A)

local notation "ℋ" => h.toStarPositiveFunctional.HilbertGNS
local notation "Λ" => h.toStarPositiveFunctional.hilbertClassMap
local notation "H₂" => Completion (ℋ ⊗[ℂ] ℋ)
local notation "Λ₂" => h.hilbertTensorClassMap
local notation "Δ" => Coalgebra.comul (R := ℂ)
local notation "T" => (HopfAlgebra.comulMulRightEquiv (R := ℂ) (H := A))

private theorem inner_rightCancellation (x y : A ⊗[ℂ] A) :
    ⟪Λ₂ (T x), Λ₂ (T y)⟫_ℂ = ⟪Λ₂ x, Λ₂ y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, inner_add_left (𝕜 := ℂ) (E := H₂), h₁, h₂]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add, inner_add_right (𝕜 := ℂ) (E := H₂), h₁, h₂]
    | tmul c d =>
      rw [inner_hilbertTensorClassMap, inner_hilbertTensorClassMap]
      simp only [HopfAlgebra.comulMulRightEquiv_tmul, star_mul, TensorProduct.star_tmul, star_one,
        ← StarCoalgebra.comul_star]
      have heq : ((1 : A) ⊗ₜ[ℂ] star b) * Δ (star a) * (Δ c * (1 ⊗ₜ[ℂ] d)) =
          (1 ⊗ₜ[ℂ] star b) * Δ (star a * c) * (1 ⊗ₜ[ℂ] d) := by
        simp only [Bialgebra.comul_mul, mul_assoc]
      rw [heq, h.productHaar_sandwich, h.lid_rTensor_comul]
      simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The regular unitary on the Haar GNS tensor square, extending right Hopf cancellation. -/
def regularUnitary : H₂ ≃ₗᵢ[ℂ] H₂ :=
  LinearEquiv.extendOfIsometry T Λ₂ Λ₂
    h.denseRange_hilbertTensorClassMap h.denseRange_hilbertTensorClassMap
    (fun x => calc
      ‖Λ₂ (T x)‖ = Real.sqrt (⟪Λ₂ (T x), Λ₂ (T x)⟫_ℂ).re :=
        norm_eq_sqrt_re_inner (𝕜 := ℂ) (Λ₂ (T x))
      _ = Real.sqrt (⟪Λ₂ x, Λ₂ x⟫_ℂ).re :=
        congrArg (fun z : ℂ => Real.sqrt z.re) (h.inner_rightCancellation x x)
      _ = ‖Λ₂ x‖ := (norm_eq_sqrt_re_inner (𝕜 := ℂ) (Λ₂ x)).symm)

/-- The regular unitary acts by right cancellation on the dense space of tensor classes. -/
@[simp]
theorem regularUnitary_hilbertTensorClassMap (x : A ⊗[ℂ] A) :
    h.regularUnitary (Λ₂ x) = Λ₂ (T x) := by
  rw [regularUnitary, LinearEquiv.extendOfIsometry_eq]

/-- The inverse regular unitary acts by inverse right cancellation on tensor classes. -/
@[simp]
theorem regularUnitary_symm_hilbertTensorClassMap (x : A ⊗[ℂ] A) :
    h.regularUnitary.symm (Λ₂ x) = Λ₂ (LinearEquiv.symm T x) := by
  rw [regularUnitary, LinearEquiv.extendOfIsometry_symm_eq]

/-- On pure GNS tensors the regular unitary applies the coproduct to the first input,
then multiplies by the second input in the right leg. -/
@[simp]
theorem regularUnitary_tmul (a b : A) :
    h.regularUnitary (Λ a ⊗ₜ[ℂ] Λ b : ℋ ⊗[ℂ] ℋ) =
      Λ₂ (Δ a * (1 ⊗ₜ[ℂ] b)) := by
  rw [← h.hilbertTensorClassMap_tmul, h.regularUnitary_hilbertTensorClassMap,
    HopfAlgebra.comulMulRightEquiv_tmul]

local notation "λₕ" => h.gnsRepresentation.toNonUnitalStarAlgHom
local notation "π₂" => NonUnitalStarAlgHom.spatialTensorHom λₕ λₕ

private theorem spatialTensorHom_apply_class (x y : A ⊗[ℂ] A) :
    π₂ x (Λ₂ y) = Λ₂ (x * y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, add_mul, map_add, ← h₁, ← h₂]
    rfl
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | tmul c d =>
      simp [gnsRepresentation_hilbertClassMap,
        Algebra.TensorProduct.tmul_mul_tmul]

/-- Conjugating the first-leg GNS action by the regular unitary gives the coproduct
acting through the spatial tensor representation. -/
theorem regularUnitary_conjStarAlgEquiv_rTensorCompletion (a : A) :
    LinearIsometryEquiv.conjStarAlgEquiv (𝕜 := ℂ) h.regularUnitary
        ((h.gnsRepresentation a).rTensorCompletion ℋ) =
      π₂ (Δ a) := by
  apply ContinuousLinearMap.ext
  intro ξ
  refine h.denseRange_hilbertTensorClassMap.induction_on ξ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  obtain ⟨y, rfl⟩ := (LinearEquiv.surjective T) x
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    regularUnitary_symm_hilbertTensorClassMap, LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul b c =>
    rw [h.spatialTensorHom_apply_class, h.hilbertTensorClassMap_tmul,
      ContinuousLinearMap.rTensorCompletion_tmul, h.gnsRepresentation_hilbertClassMap,
      h.regularUnitary_tmul, HopfAlgebra.comulMulRightEquiv_tmul, Bialgebra.comul_mul, mul_assoc]

end TauCeti.AlgebraicHaar
