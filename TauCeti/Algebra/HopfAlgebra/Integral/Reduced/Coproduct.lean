/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.CStarCompletion
public import TauCeti.Algebra.HopfAlgebra.Integral.Reduced.Basic
public import TauCeti.Algebra.HopfAlgebra.Integral.Reduced.Regular
import TauCeti.Algebra.HopfAlgebra.Star

/-!
# The coproduct on the reduced Haar completion

Conjugating the first-leg representation by the regular unitary sends core elements to their
coproducts. Its image lies in the closed spatial realization of the minimal tensor square
of the reduced algebra. This gives the reduced coproduct, with coassociativity and both
cancellation laws inherited from the dense Hopf star algebra.

## References

* E. Bédos, G. J. Murphy and L. Tuset, *Co-Amenability of Compact Quantum Groups*, §2.
-/

public noncomputable section

open TensorProduct UniformSpace
open scoped ComplexOrder InnerProductSpace _root_.CStarAlgebra

namespace TauCeti.AlgebraicHaar

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A] (h : AlgebraicHaar A)

local notation "ℋ" => h.toStarPositiveFunctional.HilbertGNS
local notation "H₂" => Completion (ℋ ⊗[ℂ] ℋ)
local notation "Aᵣ" => h.reducedAlgebra
/-- The nonunital C*-structure underlying the unital reduced algebra. Use this structure
for the minimal tensor norm so the tensor square inherits the unital structure. -/
local instance reducedNonUnitalCStarAlgebra : NonUnitalCStarAlgebra Aᵣ :=
  CStarAlgebra.toNonUnitalCStarAlgebra _

/-- The C*-algebra of operators on the completed Haar tensor square, with the
Hilbert tensor product inner product and the operator norm. -/
local instance tensorOperatorCStarAlgebra : CStarAlgebra (H₂ →L[ℂ] H₂) := by
  letI : InnerProductSpace ℂ H₂ := Completion.innerProductSpace
  infer_instance

local notation "ρᵣ" => h.reducedAlgebra.subtype.toNonUnitalStarAlgHom
local notation "σ₂" =>
  (MinTensorProduct.spatialTensorHom (A := ↥Aᵣ) (B := ↥Aᵣ) ρᵣ ρᵣ)
local notation "Δ" => Coalgebra.comul (R := ℂ)
local notation "Δ₀" =>
  (MinTensorProduct.tensorMap (B := ↥Aᵣ) (B' := ↥Aᵣ) h.reducedOf h.reducedOf)

private def reducedComulOperator :=
  (LinearIsometryEquiv.conjStarAlgEquiv (𝕜 := ℂ) (H := H₂) (K := H₂)
    h.regularUnitary).toStarAlgHom.comp
    ((ContinuousLinearMap.rTensorCompletionStarAlgHom ℂ ℋ ℋ).comp h.reducedAlgebra.subtype)

private theorem spatialTensorHom_tensorMap_reducedOf (z : A ⊗[ℂ] A) :
    σ₂ (Δ₀ z) =
      NonUnitalStarAlgHom.spatialTensorHom h.gnsRepresentation.toNonUnitalStarAlgHom
        h.gnsRepresentation.toNonUnitalStarAlgHom z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp [MinTensorProduct.tensorMap_tmul, h.coe_reducedOf]

private theorem reducedComulOperator_reducedOf (a : A) :
    h.reducedComulOperator (h.reducedOf a) = σ₂ (Δ₀ (Δ a)) := by
  simpa [reducedComulOperator, h.spatialTensorHom_tensorMap_reducedOf] using
    h.regularUnitary_conjStarAlgEquiv_rTensorCompletion a

private theorem exists_spatialTensorHom_eq_reducedComulOperator (x : Aᵣ) :
    ∃ z, σ₂ z = h.reducedComulOperator x := by
  have hinj : Function.Injective (σ₂) :=
    MinTensorProduct.spatialTensorHom_injective Subtype.val_injective Subtype.val_injective
  have hclosed : IsClosed (Set.range (σ₂)) :=
    (NonUnitalStarAlgHom.isometry (σ₂) hinj).isClosedEmbedding.isClosed_range
  refine h.denseRange_reducedOf.induction_on x (hclosed.preimage (by fun_prop)) fun a => ?_
  exact ⟨Δ₀ (Δ a), (h.reducedComulOperator_reducedOf a).symm⟩

private theorem spatialTensorHom_reduced_one : σ₂ (1 : MinTensorProduct Aᵣ Aᵣ) = 1 := by
  have heq := (h.reducedComulOperator_reducedOf 1).symm
  rw [Bialgebra.comul_one, _root_.map_one (Δ₀), _root_.map_one h.reducedOf,
    _root_.map_one h.reducedComulOperator] at heq
  exact heq

/-- The coproduct of the reduced completion, obtained from the regular unitary. -/
def reducedComul : Aᵣ →⋆ₐ[ℂ] MinTensorProduct Aᵣ Aᵣ :=
  let F := fun x => (h.exists_spatialTensorHom_eq_reducedComulOperator x).choose
  have hF (x : Aᵣ) : σ₂ (F x) = h.reducedComulOperator x :=
    (h.exists_spatialTensorHom_eq_reducedComulOperator x).choose_spec
  have hinj : Function.Injective (σ₂) :=
    MinTensorProduct.spatialTensorHom_injective Subtype.val_injective Subtype.val_injective
  { toFun := F
    map_one' := hinj (by simp [hF, h.spatialTensorHom_reduced_one])
    map_zero' := hinj (by simp [hF])
    map_mul' x y := hinj (by simp [hF])
    map_add' x y := hinj (by simp [hF])
    commutes' r := hinj (by
      simp [hF, Algebra.algebraMap_eq_smul_one, h.spatialTensorHom_reduced_one])
    map_star' x := hinj (calc
      σ₂ (F (star x)) = star (h.reducedComulOperator x) := by
        rw [hF, StarHomClass.map_star h.reducedComulOperator]
      _ = σ₂ (star (F x)) := by rw [StarHomClass.map_star (σ₂), hF]) }

/-- In the spatial representation, the reduced coproduct is conjugation of the first-leg
representation by the regular unitary. -/
theorem spatialTensorHom_reducedComul (x : Aᵣ) :
    σ₂ (h.reducedComul x) =
      LinearIsometryEquiv.conjStarAlgEquiv (𝕜 := ℂ) h.regularUnitary
        ((x : ℋ →L[ℂ] ℋ).rTensorCompletion ℋ) := by
  calc
    σ₂ (h.reducedComul x) = h.reducedComulOperator x :=
      (h.exists_spatialTensorHom_eq_reducedComulOperator x).choose_spec
    _ = _ := by
      simp only [reducedComulOperator, StarAlgHom.comp_apply,
        ContinuousLinearMap.rTensorCompletionStarAlgHom_apply, StarSubalgebra.coe_subtype]
      rfl

/-- On the dense core the reduced coproduct is the original coproduct followed by
the two reduced inclusions. -/
@[simp]
theorem reducedComul_reducedOf (a : A) :
    h.reducedComul (h.reducedOf a) = Δ₀ (Δ a) :=
  MinTensorProduct.spatialTensorHom_injective (π := ρᵣ) (ρ := ρᵣ)
    Subtype.val_injective Subtype.val_injective
    ((h.exists_spatialTensorHom_eq_reducedComulOperator (h.reducedOf a)).choose_spec.trans
      (h.reducedComulOperator_reducedOf a))

/-- The reduced coproduct is coassociative for the minimal tensor associator. -/
theorem reducedComul_coassoc (x : Aᵣ) :
    MinTensorProduct.assoc Aᵣ Aᵣ Aᵣ
      (MinTensorProduct.mapStarAlgHom h.reducedComul (StarAlgHom.id ℂ Aᵣ) (h.reducedComul x)) =
      MinTensorProduct.mapStarAlgHom (StarAlgHom.id ℂ Aᵣ) h.reducedComul (h.reducedComul x) :=
  MinTensorProduct.comul_coassoc_of_denseRange h.denseRange_reducedOf h.reducedComul_reducedOf x

/-- The span of products of the reduced coproduct with the right tensor leg is norm dense. -/
theorem dense_span_reducedComul_mul_includeRight :
    Dense (Submodule.span ℂ {z | ∃ a b, h.reducedComul a *
      CStarTensorProduct.includeRight (minCStarTensorNorm Aᵣ Aᵣ) b = z} :
        Set (MinTensorProduct Aᵣ Aᵣ)) :=
  MinTensorProduct.dense_span_comul_mul_includeRight_of_denseRange
    h.denseRange_reducedOf h.reducedComul_reducedOf

/-- The span of products of the reduced coproduct with the left tensor leg is norm dense. -/
theorem dense_span_reducedComul_mul_includeLeft :
    Dense (Submodule.span ℂ {z | ∃ a b, h.reducedComul a *
      CStarTensorProduct.includeLeft (minCStarTensorNorm Aᵣ Aᵣ) b = z} :
        Set (MinTensorProduct Aᵣ Aᵣ)) :=
  MinTensorProduct.dense_span_comul_mul_includeLeft_of_denseRange
    h.denseRange_reducedOf h.reducedComul_reducedOf TauCeti.HopfAlgebra.antipode_bijective

end TauCeti.AlgebraicHaar
