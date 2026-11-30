module

public import Lib.ClassField.GaloisCohomology.SimpleLocalConditions
public import Lib.General.Algebra.TopCochainSelmerFiber

/-! # The Selmer fibre of full continuous homogeneous cochains

The simple local inclusions lift every degree-zero cohomology class. Together with
their injectivity on H¹, this identifies H¹ of the mapping cocone of the full cochain
restriction maps with the classical localization kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace New.Selmer.SimpleLocalCondition

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  (K : CochainComplex (TopModuleCat R) ℕ) (U : Submodule R (K.homology 1))

/-- Every ambient degree-zero class lifts through the simple local inclusion. -/
theorem homologyMap_inclusion_zero_surjective :
    Function.Surjective (homologyMap (inclusion K U) 0) := by
  let S := complex K U
  let j := inclusion K U
  intro x
  obtain ⟨z, rfl⟩ := K.homologyπ_surjective 0 x
  let a : S.X 0 := ⟨K.iCycles 0 z, Submodule.mem_top⟩
  have ha : S.d 0 1 a = 0 := by
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (K.iCycles_d 0 1) z
  let w := S.cyclesMkOfEq a 1 (by simp) ha
  refine ⟨S.homologyπ 0 w, (ConcreteCategory.congr_hom (homologyπ_naturality j 0) w).trans ?_⟩
  apply congrArg (K.homologyπ 0)
  apply K.iCycles_injective 0
  calc
    K.iCycles 0 (cyclesMap j 0 w) = (j.f 0) (S.iCycles 0 w) :=
      ConcreteCategory.congr_hom (cyclesMap_i j 0) w
    _ = K.iCycles 0 z := congrArg (j.f 0) (S.iCycles_cyclesMkOfEq a 1 (by simp) ha)

end New.Selmer.SimpleLocalCondition

namespace New.DiscreteModule

open CochainComplex CochainComplex.TopCochainFibre CategoryTheory.Limits

variable {R G ι : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : DiscreteModule R G) (D : ι → Subgroup G) (L : ∀ i, Submodule R ((A.restrictTo (D i)).H 1))

local instance (priority := low) fibreCoeffTopology : TopologicalSpace R := ⊥

local notation3 "resₐ" => (fun i ↦ A.arithmeticCochainRes (D i))
local notation3 "incₐ" => (fun i ↦ (A.restrictTo (D i)).simpleLocalInclusion (L i))

/-- The mapping cocone of global restriction minus local inclusion, on full homogeneous
cochains viewed as module complexes and extended by zero to negative degrees. -/
abbrev arithmeticSelmerComplex := mappingCocone (difference (resₐ) (incₐ))

/-- Projection from the full Selmer fibre to the translated global cochains. -/
abbrev arithmeticSelmerProjection :
    A.arithmeticSelmerComplex D L ⟶ translated A.arithmeticCochains :=
  mappingCocone.fst (difference (resₐ) (incₐ)) ≫ biprod.fst

/-- H¹ of the full homogeneous Selmer fibre identifies with the classical localization kernel. -/
def arithmeticSelmerComplexH1Equiv :
    (A.arithmeticSelmerComplex D L).homology 1 ≃ₗ[R]
      LinearMap.ker (A.subgroupSelmerData D L).singularLocalization :=
  (h1EquivKernel (resₐ) (incₐ)
    (fun _ ↦ Selmer.SimpleLocalCondition.homologyMap_inclusion_zero_surjective _ _)
    (fun _ ↦ Selmer.SimpleLocalCondition.homologyMap_inclusion_injective _ _)).trans
    (A.arithmeticLocalizationKernelEquiv D L)

/-- On underlying arithmetic classes, the comparison is projection to the global cochains
followed by the degree-one change of scalars. -/
@[simp]
theorem arithmeticSelmerComplexH1Equiv_apply_val
    (x : (A.arithmeticSelmerComplex D L).homology 1) :
    (A.arithmeticSelmerComplexH1Equiv D L x).val =
      A.arithmeticH1Equiv (homologyEquiv A.arithmeticCochains 1
        (homologyMap (A.arithmeticSelmerProjection D L) 1 x)) :=
  congrArg A.arithmeticH1Equiv (h1EquivKernel_apply_val (resₐ) (incₐ)
    (fun _ ↦ Selmer.SimpleLocalCondition.homologyMap_inclusion_zero_surjective _ _)
    (fun _ ↦ Selmer.SimpleLocalCondition.homologyMap_inclusion_injective _ _) x)

end New.DiscreteModule
