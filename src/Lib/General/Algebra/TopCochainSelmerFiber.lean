module

public import Lib.General.Algebra.SimpleSelmerMappingFiber
public import Mathlib.Algebra.Category.ModuleCat.Topology.Homology
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! # Selmer fibres of nonnegative topological cochain complexes

Forget topology after forming the cochains and extend by zero to negative degrees.
The resulting algebraic mapping fibre has the same classical kernel in degree one. -/

@[expose] public section

open CategoryTheory HomologicalComplex

namespace CochainComplex.TopCochainFibre

universe u v w
variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {K Y : CochainComplex (TopModuleCat.{v} R) ℕ}

abbrev forgetComplex (R : Type u) [CommRing R] [TopologicalSpace R] :=
  (forget₂ (TopModuleCat.{v} R) (ModuleCat.{v} R)).mapHomologicalComplex (ComplexShape.up ℕ)

/-- Forget topology in every degree and extend by zero along the inclusion of ℕ in ℤ. -/
noncomputable abbrev translated (K : CochainComplex (TopModuleCat.{v} R) ℕ) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  ((forgetComplex R).obj K).extend ComplexShape.embeddingUpNat

/-- The same translation on cochain maps. -/
noncomputable abbrev translatedMap (f : K ⟶ Y) : translated K ⟶ translated Y :=
  extendMap ((forgetComplex R).map f) ComplexShape.embeddingUpNat

/-- Underlying cohomology is preserved in every original degree. -/
noncomputable def homologyEquiv (K : CochainComplex (TopModuleCat.{v} R) ℕ) (n : ℕ) :
    (translated K).homology (n : ℤ) ≃ₗ[R] K.homology n :=
  ((((forgetComplex R).obj K).extendHomologyIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)) ≪≫
    (K.sc n).mapHomologyIso (forget₂ _ (ModuleCat R))).toLinearEquiv

/-- Naturality of the cohomology identification with respect to the original cochain map. -/
@[simp] theorem homologyEquiv_map (f : K ⟶ Y) (n : ℕ) (x : (translated K).homology (n : ℤ)) :
    homologyEquiv Y n (homologyMap (translatedMap f) (n : ℤ) x) =
      homologyMap f n (homologyEquiv K n x) := by
  let F := forget₂ (TopModuleCat.{v} R) (ModuleCat.{v} R)
  let e := ComplexShape.embeddingUpNat
  have hn : e.f n = (n : ℤ) := rfl
  have he := CategoryTheory.congr_fun (extendHomologyIso_hom_naturality
    ((forgetComplex R).map f) e hn) x
  have hf := CategoryTheory.congr_fun (ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ _ n).map f) F) ((((forgetComplex R).obj K).extendHomologyIso e hn).hom x)
  exact (congrArg ((Y.sc n).mapHomologyIso F).hom he).trans hf

theorem translated_surjective (f : K ⟶ Y) (n : ℕ)
    (hf : Function.Surjective (homologyMap f n)) :
    Function.Surjective (homologyMap (translatedMap f) (n : ℤ)) := by
  intro y
  obtain ⟨x, hx⟩ := hf (homologyEquiv Y n y)
  refine ⟨(homologyEquiv K n).symm x, (homologyEquiv Y n).injective ?_⟩
  rw [homologyEquiv_map, LinearEquiv.apply_symm_apply, hx]

theorem translated_injective (f : K ⟶ Y) (n : ℕ)
    (hf : Function.Injective (homologyMap f n)) :
    Function.Injective (homologyMap (translatedMap f) (n : ℤ)) := by
  intro x y h
  apply (homologyEquiv K n).injective
  apply hf
  simpa only [homologyEquiv_map] using congrArg (homologyEquiv Y n) h

theorem mem_translated_range_iff (f : K ⟶ Y) (n : ℕ)
    (y : (translated Y).homology (n : ℤ)) :
    y ∈ (homologyMap (translatedMap f) (n : ℤ)).hom.range ↔
      homologyEquiv Y n y ∈ (homologyMap f n).hom.toLinearMap.range := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (homologyEquiv_map f n x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨(homologyEquiv K n).symm x, (homologyEquiv Y n).injective ?_⟩
    change homologyEquiv Y n (homologyMap (translatedMap f) (n : ℤ) _) = _
    rw [homologyEquiv_map, LinearEquiv.apply_symm_apply]
    exact hx

section Family

open CochainComplex.ModuleProduct CochainComplex.SimpleSelmer

variable {ι : Type w} {K : CochainComplex (TopModuleCat.{max v w} R) ℕ}
  {Y U : ι → CochainComplex (TopModuleCat.{max v w} R) ℕ}
  (f : ∀ i, K ⟶ Y i) (j : ∀ i, U i ⟶ Y i)

/-- The global-minus-local map on the full complexes after extending them by zero. -/
noncomputable abbrev difference :=
  differenceMap (fun i => translatedMap (f i)) (fun i => translatedMap (j i))

/-- Localization on the original topological cochain H¹ modulo the images of local H¹. -/
noncomputable abbrev localization : K.homology 1 →ₗ[R] ((i : ι) →
    (Y i).homology 1 ⧸ (homologyMap (j i) 1).hom.toLinearMap.range) :=
  LinearMap.pi fun i => (homologyMap (j i) 1).hom.toLinearMap.range.mkQ.comp
    (homologyMap (f i) 1).hom.toLinearMap

noncomputable abbrev extendedLocalization := localizationMod (fun i => translatedMap (f i))
  (fun i => (homologyMap (translatedMap (j i)) 1).hom.range)

theorem ker_extendedLocalization :
    (extendedLocalization f j).ker = (localization f j).ker.comap (homologyEquiv K 1).toLinearMap := by
  ext x
  change extendedLocalization f j x = 0 ↔ localization f j (homologyEquiv K 1 x) = 0
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  change Submodule.Quotient.mk (p := (homologyMap (translatedMap (j i)) 1).hom.range)
    (homologyMap (translatedMap (f i)) 1 x) = 0 ↔
    Submodule.Quotient.mk (p := (homologyMap (j i) 1).hom.toLinearMap.range)
      (homologyMap (f i) 1 (homologyEquiv K 1 x)) = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  exact (mem_translated_range_iff (j i) 1 _).trans
    (iff_of_eq (congrArg (· ∈ (homologyMap (j i) 1).hom.toLinearMap.range) (homologyEquiv_map (f i) 1 x)))

variable (h0 : ∀ i, Function.Surjective (homologyMap (j i) 0))
  (h1 : ∀ i, Function.Injective (homologyMap (j i) 1))

/-- H¹ of the full mapping fibre is the original singular localization kernel. -/
noncomputable def h1EquivKernel :
    (mappingCocone (difference f j)).homology 1 ≃ₗ[R] (localization f j).ker :=
  (fibreH1Equiv _ _ _ (fun i => translated_injective _ 1 (h1 i)) (fun _ => rfl)
    (fun i => translated_surjective _ 0 (h0 i))).trans
    ((LinearEquiv.ofEq _ _ (ker_extendedLocalization f j)).trans
      ((homologyEquiv K 1).ofSubmodule' _))

/-- The comparison sends a fibre class to its global cohomology class. -/
@[simp] theorem h1EquivKernel_apply_val (x : (mappingCocone (difference f j)).homology 1) :
    (h1EquivKernel f j h0 h1 x).val =
      homologyEquiv K 1 (homologyMap (mappingCocone.fst (difference f j) ≫ Limits.biprod.fst) 1 x) := by
  exact congrArg (homologyEquiv K 1) (fibreH1Equiv_apply_val _ _ _
    (fun i => translated_injective _ 1 (h1 i)) (fun _ => rfl)
    (fun i => translated_surjective _ 0 (h0 i)) x)

end Family

end CochainComplex.TopCochainFibre
