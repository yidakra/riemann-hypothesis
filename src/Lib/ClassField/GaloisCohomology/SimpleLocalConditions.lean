module

public import Lib.ClassField.GaloisCohomology.Cohomology
public import TauCeti.LinearAlgebra.SelmerData

/-! # Simple local conditions on continuous cochains

A submodule of local H¹ gives a subcomplex with the full degree-zero term, the cycles
representing allowed classes in degree one, and zero in higher degrees. For the tied
coefficients the local groups are inertia outside the enlarged set and the selected
decomposition groups above ℓ and at the two sides of the tied pairs. For an arbitrary
family of subgroups, the comparison on global H¹ identifies the kernel of the product
of these cochain tests with the classical singular localization kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace New.Selmer.SimpleLocalCondition

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  (K : CochainComplex (TopModuleCat R) ℕ) (U : Submodule R (K.homology 1))

/-- The submodules of cochains for a simple local condition on H¹. -/
def term : (q : ℕ) → Submodule R (K.X q)
  | 0 => ⊤
  | 1 => (U.comap (K.homologyπ 1).hom.toLinearMap).map (K.iCycles 1).hom.toLinearMap
  | _ + 2 => ⊥

/-- A cycle belongs to the degree-one term precisely when its class is allowed. -/
theorem mem_term_one (z : K.cycles 1) :
    K.iCycles 1 z ∈ term K U 1 ↔ K.homologyπ 1 z ∈ U := by
  constructor
  · rintro ⟨w, hw, heq⟩
    exact K.iCycles_injective 1 heq ▸ hw
  · intro hz
    exact ⟨z, hz, rfl⟩

/-- The ambient differential preserves the local condition in every degree. -/
theorem d_mem {i j : ℕ} {x : K.X i} (hx : x ∈ term K U i) :
    K.d i j x ∈ term K U j := by
  by_cases h : (ComplexShape.up ℕ).Rel i j
  · change i + 1 = j at h
    subst j
    match i with
    | 0 =>
      refine ⟨K.toCycles 0 1 x, ?_, ConcreteCategory.congr_hom (K.toCycles_i 0 1) x⟩
      change K.homologyπ 1 (K.toCycles 0 1 x) ∈ U
      rw [show K.homologyπ 1 (K.toCycles 0 1 x) = 0 from
        ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) x]
      exact U.zero_mem
    | 1 =>
      obtain ⟨z, _, rfl⟩ := hx
      exact ConcreteCategory.congr_hom (K.iCycles_d 1 2) z
    | n + 2 =>
      change x = 0 at hx
      subst x
      exact map_zero (K.d _ _).hom
  · rw [K.shape i j h]
    exact (term K U j).zero_mem

/-- The simple local complex with the subspace topology in each degree. -/
def complex : CochainComplex (TopModuleCat R) ℕ where
  X q := TopModuleCat.of R (term K U q)
  d i j := TopModuleCat.ofHom (((K.d i j).hom.comp (term K U i).subtypeL).codRestrict
    (term K U j) fun x ↦ d_mem K U x.property)
  shape i j h := by
    ext x
    exact ConcreteCategory.congr_hom (K.shape i j h) x.val
  d_comp_d' i j k _ _ := by
    ext x
    exact ConcreteCategory.congr_hom (K.d_comp_d i j k) x.val

/-- Inclusion into the ambient cochain complex. -/
def inclusion : complex K U ⟶ K where
  f q := TopModuleCat.ofHom (term K U q).subtypeL
  comm' _ _ _ := rfl

/-- On H¹ the inclusion has image exactly the prescribed submodule. -/
theorem range_homologyMap_inclusion :
    LinearMap.range (HomologicalComplex.homologyMap (inclusion K U) 1).hom.toLinearMap = U := by
  let L := complex K U
  let f := inclusion K U
  have underlying (z : L.cycles 1) :
      K.iCycles 1 (HomologicalComplex.cyclesMap f 1 z) = (L.iCycles 1 z).val :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 1) z
  have natural (z : L.cycles 1) :
      HomologicalComplex.homologyMap f 1 (L.homologyπ 1 z) =
        K.homologyπ 1 (HomologicalComplex.cyclesMap f 1 z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f 1) z
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := L.homologyπ_surjective 1 y
    change HomologicalComplex.homologyMap f 1 (L.homologyπ 1 z) ∈ U
    rw [natural, ← mem_term_one, underlying]
    exact (L.iCycles 1 z).property
  · intro hx
    obtain ⟨z, rfl⟩ := K.homologyπ_surjective 1 x
    let a : L.X 1 := ⟨K.iCycles 1 z, (mem_term_one K U z).mpr hx⟩
    have ha : L.d 1 2 a = 0 := by
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (K.iCycles_d 1 2) z
    let w := L.cyclesMkOfEq a 2 (by simp) ha
    refine ⟨L.homologyπ 1 w, (natural w).trans (congrArg _ (K.iCycles_injective 1 ?_))⟩
    rw [underlying]
    exact congrArg Subtype.val (L.iCycles_cyclesMkOfEq a 2 (by simp) ha)

/-- A local class which becomes a boundary is already a boundary, since its primitive
in degree zero belongs to the local complex. -/
theorem homologyMap_inclusion_injective :
    Function.Injective (HomologicalComplex.homologyMap (inclusion K U) 1).hom := by
  let L := complex K U
  let f := inclusion K U
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨z, rfl⟩ := L.homologyπ_surjective 1 y
  have hz : K.homologyπ 1 (HomologicalComplex.cyclesMap f 1 z) = 0 :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f 1) z).symm.trans hy
  obtain ⟨a, ha⟩ := (K.homologyπ_eq_zero_iff 1 (m := 0) (by simp)).mp hz
  apply (L.homologyπ_eq_zero_iff 1 (m := 0) (by simp)).mpr
  let b : L.X 0 := ⟨a, Submodule.mem_top⟩
  refine ⟨b, L.iCycles_injective 1 ?_⟩
  apply Subtype.ext
  calc
    ((L.iCycles 1 (L.toCycles 0 1 b)).val : K.X 1) = K.d 0 1 a :=
      congrArg Subtype.val (ConcreteCategory.congr_hom (L.toCycles_i 0 1) b)
    _ = K.iCycles 1 (K.toCycles 0 1 a) := (ConcreteCategory.congr_hom (K.toCycles_i 0 1) a).symm
    _ = K.iCycles 1 (HomologicalComplex.cyclesMap f 1 z) := congrArg _ ha
    _ = (L.iCycles 1 z).val := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 1) z

/-- The inclusion identifies the H¹ of the simple local complex with the allowed submodule. -/
def homologyEquiv : (complex K U).homology 1 ≃ₗ[R] U :=
  (LinearEquiv.ofInjective _ (homologyMap_inclusion_injective K U)).trans
    (LinearEquiv.ofEq _ _ (range_homologyMap_inclusion K U))

@[simp]
theorem homologyEquiv_apply_val (x : (complex K U).homology 1) :
    (homologyEquiv K U x).val = HomologicalComplex.homologyMap (inclusion K U) 1 x := rfl

end New.Selmer.SimpleLocalCondition

namespace New.DiscreteModule

open TauCeti.ContCohomology

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : DiscreteModule R G)

attribute [local instance] distribMulAction

local instance (priority := low) coeffTopology : TopologicalSpace R := ⊥
local instance coeffDiscrete : @DiscreteTopology R ⊥ := ⟨rfl⟩
local instance coeffContinuousSMul : ContinuousSMul R A := ⟨continuous_of_discreteTopology⟩
local instance actionComm : SMulCommClass G R A where
  smul_comm g r m := (A.ρ g).map_smul r m

/-- The given discrete representation over its coefficient ring with the discrete topology. -/
abbrev arithmeticTopRep : TopRep R G := TauCeti.ofDiscreteModule R G A

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

local instance : ContinuousSMul G A.arithmeticTopRep.V :=
  ⟨A.continuous⟩

/-- Continuous homogeneous cochains with their original coefficient-ring action. -/
abbrev arithmeticCochains := TopRep.homogeneousCochains A.arithmeticTopRep

/-- Changing scalars identifies arithmetic cochain H¹ with the H¹ used for localization. -/
def arithmeticH1Equiv : (A.arithmeticCochains.homology 1) ≃ₗ[R] A.H 1 :=
  (ofDiscreteModuleRestrictScalarsIntLinearEquiv A.arithmeticTopRep 1).symm

/-- The inverse comparison takes the project class of a cocycle to its homogeneous class. -/
theorem arithmeticH1Equiv_symm_class (z : New.Z1 A.ρ) :
    A.arithmeticH1Equiv.symm (A.π₁ z) =
      A.arithmeticTopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete
        ((⟨z, A.Z1_toAddSubgroup ▸ z.property⟩ : TauCeti.ContCohomology.Z1 G A) : H1 G A) := by
  let c : TauCeti.ContCohomology.Z1 G A := ⟨z, A.Z1_toAddSubgroup ▸ z.property⟩
  exact (ofDiscreteModuleRestrictScalarsIntLinearEquiv_apply A.arithmeticTopRep 1 (A.π₁ z)).trans
    (A.arithmeticTopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete_apply (c : H1 G A)).symm

/-- Restriction of arithmetic cochains along a subgroup inclusion. -/
def arithmeticCochainRes (D : Subgroup G) :
    A.arithmeticCochains ⟶ (A.restrictTo D).arithmeticCochains :=
  ContinuousCohomology.cochainsMap (subgroupIncl D) (𝟙 _)

/-- The linear map induced by subgroup restriction on homogeneous cochain H¹. -/
abbrev arithmeticResH1 (D : Subgroup G) :
    A.arithmeticCochains.homology 1 →ₗ[R] (A.restrictTo D).arithmeticCochains.homology 1 :=
  (HomologicalComplex.homologyMap (A.arithmeticCochainRes D) 1).hom.toLinearMap

/-- Passing to H¹ intertwines actual cochain restriction and restriction on arithmetic classes. -/
theorem arithmeticH1Equiv_res (D : Subgroup G) (x : A.arithmeticCochains.homology 1) :
    (A.restrictTo D).arithmeticH1Equiv
        (HomologicalComplex.homologyMap (A.arithmeticCochainRes D) 1 x) =
      A.resH1 (subgroupIncl D) (A.arithmeticH1Equiv x) := by
  obtain ⟨z, hz⟩ := A.π₁_surjective (A.arithmeticH1Equiv x)
  have hx := (A.arithmeticH1Equiv.symm_apply_eq).2 hz
  rw [← hz, A.resH1_π₁]
  apply (A.restrictTo D).arithmeticH1Equiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, ← hx]
  rw [arithmeticH1Equiv_symm_class, arithmeticH1Equiv_symm_class]
  let c : TauCeti.ContCohomology.Z1 G A := ⟨z, A.Z1_toAddSubgroup ▸ z.property⟩
  have h := A.arithmeticTopRep.explicitH1AddEquivContinuousCohomologyOfDiscrete_map
    (A.restrictTo D).arithmeticTopRep (subgroupIncl D) (𝟙 _) (AddMonoidHom.id A)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (c : H1 G A)
  refine h.trans (congrArg _ ?_)
  refine (explicitMap1_mk G A D (A.restrictTo D)
    (subgroupIncl D) (AddMonoidHom.id A) continuous_id (fun _ _ ↦ rfl) c).trans ?_
  apply congrArg (fun t : TauCeti.ContCohomology.Z1 D (A.restrictTo D) ↦
    (t : H1 D (A.restrictTo D)))
  apply Subtype.ext
  funext g
  exact cocyclesMap1_apply G A D (A.restrictTo D) (subgroupIncl D) (AddMonoidHom.id A)
    continuous_id (fun _ _ ↦ rfl) c g

/-- The simple local complex for a submodule of arithmetic H¹. -/
abbrev simpleLocalCochains (U : Submodule R (A.H 1)) :=
  Selmer.SimpleLocalCondition.complex A.arithmeticCochains (U.comap A.arithmeticH1Equiv.toLinearMap)

/-- The map of continuous cochain complexes imposing the local H¹ condition. -/
abbrev simpleLocalInclusion (U : Submodule R (A.H 1)) :
    A.simpleLocalCochains U ⟶ A.arithmeticCochains :=
  Selmer.SimpleLocalCondition.inclusion _ _

/-- The linear map induced on H¹ by the inclusion of the simple local complex. -/
abbrev simpleLocalH1Map (U : Submodule R (A.H 1)) :
    (A.simpleLocalCochains U).homology 1 →ₗ[R] A.arithmeticCochains.homology 1 :=
  (HomologicalComplex.homologyMap (A.simpleLocalInclusion U) 1).hom.toLinearMap

/-- The H¹ of the local complex is the prescribed submodule of arithmetic H¹. -/
def simpleLocalH1Equiv (U : Submodule R (A.H 1)) : (A.simpleLocalCochains U).homology 1 ≃ₗ[R] U :=
  (Selmer.SimpleLocalCondition.homologyEquiv _ _).trans (A.arithmeticH1Equiv.ofSubmodule' U)

@[simp]
theorem simpleLocalH1Equiv_apply_val (U : Submodule R (A.H 1))
    (x : (A.simpleLocalCochains U).homology 1) :
    (A.simpleLocalH1Equiv U x).val =
      A.arithmeticH1Equiv (HomologicalComplex.homologyMap (A.simpleLocalInclusion U) 1 x) := rfl

/-- A restricted cochain class comes from the simple local complex if and only if its
arithmetic restriction belongs to the allowed submodule. -/
theorem arithmeticCochainRes_mem_range_iff (D : Subgroup G)
    (U : Submodule R ((A.restrictTo D).H 1)) (x : A.arithmeticCochains.homology 1) :
    A.arithmeticResH1 D x ∈ LinearMap.range ((A.restrictTo D).simpleLocalH1Map U) ↔
      A.resH1 (subgroupIncl D) (A.arithmeticH1Equiv x) ∈ U := by
  rw [Selmer.SimpleLocalCondition.range_homologyMap_inclusion, Submodule.mem_comap]
  exact iff_of_eq (congrArg (· ∈ U) (A.arithmeticH1Equiv_res D x))

section Family

variable {ι : Type*} (D : ι → Subgroup G) (L : ∀ i, Submodule R ((A.restrictTo (D i)).H 1))

/-- The classical Selmer datum for restrictions to the subgroups `D i` with conditions `L i`. -/
def subgroupSelmerData :
    TauCeti.SelmerData R ι (A.H 1) (fun i ↦ (A.restrictTo (D i)).H 1) where
  localization i := A.resH1 (subgroupIncl (D i))
  localCondition := L

/-- Restrict a homogeneous cochain class at every subgroup and reduce each component
modulo the image of H¹ of its simple local complex. -/
def arithmeticSingularLocalization :
    A.arithmeticCochains.homology 1 →ₗ[R] ∀ i,
      (A.restrictTo (D i)).arithmeticCochains.homology 1 ⧸
        LinearMap.range ((A.restrictTo (D i)).simpleLocalH1Map (L i)) :=
  LinearMap.pi fun i ↦ (LinearMap.range ((A.restrictTo (D i)).simpleLocalH1Map (L i))).mkQ
    ∘ₗ A.arithmeticResH1 (D i)

@[simp]
theorem arithmeticSingularLocalization_apply (x : A.arithmeticCochains.homology 1) (i : ι) :
    A.arithmeticSingularLocalization D L x i = Submodule.Quotient.mk (A.arithmeticResH1 (D i) x) :=
  rfl

/-- The kernel of homogeneous cochain localization is the preimage of the classical
singular localization kernel under the arithmetic H¹ comparison. -/
theorem ker_arithmeticSingularLocalization :
    LinearMap.ker (A.arithmeticSingularLocalization D L) =
      (LinearMap.ker (A.subgroupSelmerData D L).singularLocalization).comap
        A.arithmeticH1Equiv.toLinearMap := by
  ext x
  rw [Submodule.mem_comap, TauCeti.SelmerData.ker_singularLocalization,
    TauCeti.SelmerData.mem_selmerModule_iff, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i ↦ (Submodule.Quotient.mk_eq_zero _).trans
    (A.arithmeticCochainRes_mem_range_iff (D i) (L i) x)

/-- The global H¹ comparison restricted to the two singular localization kernels. -/
def arithmeticLocalizationKernelEquiv :
    LinearMap.ker (A.arithmeticSingularLocalization D L) ≃ₗ[R]
      LinearMap.ker (A.subgroupSelmerData D L).singularLocalization :=
  (LinearEquiv.ofEq _ _ (A.ker_arithmeticSingularLocalization D L)).trans
    (A.arithmeticH1Equiv.ofSubmodule' _)

@[simp]
theorem arithmeticLocalizationKernelEquiv_apply_val
    (x : LinearMap.ker (A.arithmeticSingularLocalization D L)) :
    (A.arithmeticLocalizationKernelEquiv D L x).val = A.arithmeticH1Equiv x.val :=
  rfl

end Family

end New.DiscreteModule
