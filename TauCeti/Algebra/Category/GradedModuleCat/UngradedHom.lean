/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Category.GradedModuleCat.Shift
public import Mathlib.CategoryTheory.Preadditive.Schur
public import TauCeti.Algebra.Module.GradedModule.HomogeneousPart

/-!
# Ungraded maps between graded simple modules

A nonzero map of underlying modules between graded simple modules has a nonzero homogeneous
part. That part is an isomorphism after shifting the target. Thus ungraded module maps can
classify graded simples up to shift, without constructing a homogeneous map explicitly.
Neither finite generation nor a field hypothesis is needed.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, §2.3, for the
  homogeneous-component argument.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- A nonzero map of underlying modules between graded simple modules gives an isomorphism
with a shift of the target. No finiteness hypothesis on either module is required. -/
theorem exists_iso_shiftObj_of_linearMap_ne_zero
    (M N : GradedModuleCat.{v} 𝒜) [Simple M] [Simple N]
    (f : M →ₗ[A] N) (hf : f ≠ 0) :
    ∃ d : ℤ, Nonempty (M ≅ N.shiftObj d) := by
  have hpart : ∃ r, M.grading.homogeneousPartOfGradedSMul N.grading 𝒜 f r ≠ 0 := by
    by_contra! h
    apply hf
    refine M.grading.linearMap_ext fun p x hx ↦ ?_
    have hzero : DirectSum.decompose N.grading.piece (f x) = 0 := by
      ext q
      have heq := LinearMap.congr_fun (h (q - p)) x
      have hi : p + (q - p) = q := by omega
      rw [M.grading.homogeneousPartOfGradedSMul_apply_of_mem N.grading 𝒜 f _ hx] at heq
      exact (congrArg (fun t : ℤ ↦
        (DirectSum.decompose N.grading.piece (f x) t : N)) hi).symm.trans heq
    exact (DirectSum.decomposeAddEquiv N.grading.piece).injective (by simpa using hzero)
  obtain ⟨r, hr⟩ := hpart
  let g : M ⟶ N.shiftObj (-r) := ofHom
    (M.grading.homogeneousPartOfGradedSMul N.grading 𝒜 f r)
    (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [mem_shiftObj_piece_iff, sub_neg_eq_add]
      simpa only [add_zero] using
        (M.grading.isHomogeneous_homogeneousPartOfGradedSMul N.grading 𝒜 f r).map_mem hx)
  have hg : g ≠ 0 := fun h ↦ hr (congrArg Hom.hom h)
  have : Simple (((shift 𝒜) ^ (-r)).functor.obj N) := simple_obj _ _
  have : Simple (N.shiftObj (-r)) :=
    Simple.of_iso ((shiftPowIso 𝒜 (-r)).app N).symm
  have : IsIso g := isIso_of_hom_simple hg
  exact ⟨-r, ⟨asIso g⟩⟩

end TauCeti.GradedModuleCat
