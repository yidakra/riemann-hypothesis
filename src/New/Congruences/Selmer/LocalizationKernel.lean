module

public import New.Congruences.Selmer.TiedGroupRingClasses
public import Lib.ClassField.GreenbergWiles.SelmerClasses
public import TauCeti.LinearAlgebra.SelmerData

/-! # Localization of the finite-level Selmer equations

A class is unramified away from the chosen places when its restrictions to the inertia
groups vanish. At the other places its restriction belongs to the image of the allowed
local cocycles in cohomology. Both tests are linear on continuous cohomology.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open DiscreteModule

variable {E R : Type} [Field E] [EmbeddedNumberField E] [CommRing R]

/-- Restrict a class to all inertia groups above places outside `S`. -/
def inertiaLocalization (A : DiscreteModule R Gal(Ω/E)) (S : Set (FinPlace E)) :=
  LinearMap.pi (fun w : {p : FinPlace E × ClosurePlace // p.1 ∉ S ∧ IsPlaceOver p.2 p.1} ↦
    A.resH1 (subgroupIncl (inertiaGroup Gal(Ω/E) w.val.2)))

/-- Restrict a global class to each chosen local subgroup, with the image of the allowed
local cocycles as its local condition. -/
def localClassData (A : DiscreteModule R Gal(Ω/E)) {ι : Type*} (D : ι → Subgroup Gal(Ω/E))
    (U : ∀ i, Submodule R (D i → A)) :
    TauCeti.SelmerData R ι (A.H 1) (fun i ↦ (A.restrictTo (D i)).H 1) where
  localization i := A.resH1 (subgroupIncl (D i))
  localCondition i := classCondition A (U i)

/-- For an action unramified outside `S`, inertia localization vanishes on a class
exactly when a representing cocycle vanishes on inertia there. -/
theorem inertiaLocalization_π₁_eq_zero_iff (A : DiscreteModule R Gal(Ω/E)) (S : Set (FinPlace E))
    (hu : ∀ g ∈ inertiaAbove Sᶜ, A.ρ g = 1) (z : Z1 A.ρ) :
    inertiaLocalization A S (A.π₁ z) = 0 ↔
      ∀ g ∈ inertiaAbove Sᶜ, (z : Gal(Ω/E) → A) g = 0 := by
  constructor
  · rintro h g ⟨v, hv, B, hB, hg⟩
    exact (selmerH1.resH1_π₁_eq_zero_iff
      (fun g hg ↦ hu g ⟨v, hv, B, hB, hg⟩) z).mp
      (congrFun h ⟨(v, B), hv, hB⟩) g hg
  · intro h
    funext w
    obtain ⟨⟨v, B⟩, hv, hB⟩ := w
    exact (selmerH1.resH1_π₁_eq_zero_iff
      (fun g hg ↦ hu g ⟨v, hv, B, hB, hg⟩) z).mpr
      (fun g hg ↦ h g ⟨v, hv, B, hB, hg⟩)

/-- The singular localization of a class vanishes precisely when a representative
satisfies the local equations, provided local coboundaries obey them. -/
theorem localClassData_π₁_eq_zero_iff (A : DiscreteModule R Gal(Ω/E)) {ι : Type*}
    (D : ι → Subgroup Gal(Ω/E)) (U : ∀ i, Submodule R (D i → A))
    (hU : ∀ i, LinearMap.range (coboundaryMap (A.restrictTo (D i)).ρ) ≤ U i) (z : Z1 A.ρ) :
    (localClassData A D U).singularLocalization (A.π₁ z) = 0 ↔
      ∀ i, (fun g : D i ↦ (z : Gal(Ω/E) → A) g) ∈ U i := by
  rw [← LinearMap.mem_ker, TauCeti.SelmerData.ker_singularLocalization,
    TauCeti.SelmerData.mem_selmerModule_iff]
  exact forall_congr' fun i ↦ selmerH1.resH1_π₁_mem_classCondition_iff (hU i) z

section Matrix

open Matrix.Module

variable {n : Type} [Fintype n] [DecidableEq n] (τ : Gal(Ω/E) →* Matrix n n R)
  (hτ : IsLocallyConstant ⇑τ) (B : Type) [AddCommGroup B] [Module R B]

local instance localizationCoefficientsTopology : TopologicalSpace (n → B) := ⊥
local instance localizationCoefficientsDiscrete : DiscreteTopology (n → B) := ⟨rfl⟩

/-- If the global relations are the restrictions of local cocycle conditions, the image of
the matrix Selmer equations in continuous H¹ is the global-to-local kernel. -/
theorem matrixSelmerClasses_eq_localization_ker (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n R)) {ι : Type*} (D : ι → Subgroup Gal(Ω/E))
    (U : ∀ i, Submodule R (D i → n → B))
    (hu : ∀ g ∈ inertiaAbove Sᶜ, τ g = 1)
    (hU : ∀ i, LinearMap.range
      (coboundaryMap ((matrixDiscreteModule τ hτ B).restrictTo (D i)).ρ) ≤ U i)
    (hL : ∀ c : Gal(Ω/E) → n → B, c ∈ obeying L B ↔ ∀ i, (fun g : D i ↦ c g) ∈ U i) :
    let A := matrixDiscreteModule τ hτ B
    (matrixSelmerCocycles τ hτ B S L).map A.π₁ =
      LinearMap.ker ((inertiaLocalization A S).prod (localClassData A D U).singularLocalization) := by
  intro A
  have hunr (g) (hg : g ∈ inertiaAbove Sᶜ) : A.ρ g = 1 := by
    apply LinearMap.ext
    intro b
    change τ g • b = b
    rw [hu g hg, one_smul]
  have hmem (z : Z1 A.ρ) :
      z ∈ matrixSelmerCocycles τ hτ B S L ↔
      A.π₁ z ∈ LinearMap.ker ((inertiaLocalization A S).prod
        (localClassData A D U).singularLocalization) := by
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.ext_iff]
    change (z : Gal(Ω/E) → n → B) ∈ selmerModule τ S L B ↔
      inertiaLocalization A S (A.π₁ z) = 0 ∧ (localClassData A D U).singularLocalization (A.π₁ z) = 0
    rw [mem_selmerModule_iff, inertiaLocalization_π₁_eq_zero_iff A S hunr z,
      localClassData_π₁_eq_zero_iff A D U hU z, hL]
    exact ⟨fun h ↦ ⟨h.2.1, h.2.2.1⟩, fun h ↦ ⟨z.property.2, h.1, h.2,
      (IsLocallyConstant.iff_continuous _).mpr z.property.1⟩⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hmem z).mp hz
  · intro hx
    obtain ⟨z, rfl⟩ := A.π₁_surjective x
    exact ⟨z, (hmem z).mpr hx, rfl⟩

end Matrix

section LocalRelations

open Matrix.Module

variable {E O R n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {ℓ : ℕ} [ThePrime ℓ] [CommRing O] [PadicIntegerRing O ℓ] [CommRing R]
  [Fintype n] [DecidableEq n] {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}
  (T : SelmerDatum ℓ S₀ g₀ O n) (e : O →+* R)
  {B : Type} [AddCommGroup B] [Module R B]

/-- Scalar extension preserves the description of the equations above ℓ as pullbacks
from the chosen decomposition groups. -/
theorem SelmerDatum.mem_obeying_mapped_localRelations_iff (c : Gal(Ω/E) → n → B) :
    c ∈ obeying (mapRel e '' T.localRelations) B ↔
      ∀ w : placesDividing E ℓ, (fun g : decompGroup Gal(Ω/E) (placeOver w.val) ↦ c g) ∈
        obeying (mapRel e '' relationsOn (T.Z w)) B := by
  have heval (w : placesDividing E ℓ) (f : decompGroup Gal(Ω/E) (placeOver w.val) →₀ Matrix n n O) :
      relEval B (mapRel e (f.mapDomain Subtype.val)) c =
        relEval B (mapRel e f) (fun g ↦ c g) := by
    rw [mapRel, ← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
    simp [mapRel, Function.comp_def]
  constructor
  · intro hc w
    apply mem_obeying.2
    rintro _ ⟨f, hf, rfl⟩
    rw [← heval w f]
    exact mem_obeying.1 hc _ ⟨_, Set.mem_iUnion.2 ⟨w, _, hf, rfl⟩, rfl⟩
  · intro hc
    apply mem_obeying.2
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨w, f, hf, rfl⟩ := Set.mem_iUnion.1 hl
    rw [heval]
    exact mem_obeying.1 (hc w) _ ⟨f, hf, rfl⟩

end LocalRelations

end New.Selmer
