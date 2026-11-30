module

public import Lib.ClassField.GaloisCohomology.SimpleSelmerFiber
public import Lib.General.Algebra.HomotopyFiberPairs

/-! # The cochain map defining the Selmer fibre through degree two

For the degree-one comparison only the first three terms of the global and local
continuous cochain complexes enter. Here they are extended by zero to integer
degrees, so that restriction minus inclusion is a map of complexes.
-/

@[expose] public section

noncomputable section

namespace New.Selmer.SimpleFiber

open CategoryTheory DiscreteModule
open scoped Topology


variable {R : Type} [CommRing R]

namespace Segment

variable (S : ShortComplex (ModuleCat.{0} R))

/-- The three terms of a short complex, in degrees zero, one and two. -/
def obj : ℤ → ModuleCat R
  | .ofNat 0 => S.X₁
  | .ofNat 1 => S.X₂
  | .ofNat 2 => S.X₃
  | _ => ModuleCat.of R PUnit

/-- The two original differentials, extended by zero. -/
def d : ∀ k, obj S k ⟶ obj S (k + 1)
  | .ofNat 0 => S.f
  | .ofNat 1 => S.g
  | .ofNat (_ + 2) => 0
  | .negSucc _ => 0

theorem d_d (k : ℤ) : d S k ≫ d S (k + 1) = 0 := by
  match k with
  | .ofNat 0 => exact S.zero
  | .ofNat 1 => exact CategoryTheory.Limits.comp_zero
  | .ofNat (_ + 2) => exact CategoryTheory.Limits.zero_comp
  | .negSucc _ => exact CategoryTheory.Limits.zero_comp

/-- Regard a short complex as a cochain complex supported in degrees 0, 1, 2. -/
def cochain := CochainComplex.of (obj S) (d S) (d_d S)

variable {S} {T : ShortComplex (ModuleCat.{0} R)} (f : S ⟶ T)

/-- The components of a map of three-term complexes, extended by zero. -/
def component : ∀ k, obj S k ⟶ obj T k
  | .ofNat 0 => f.τ₁
  | .ofNat 1 => f.τ₂
  | .ofNat 2 => f.τ₃
  | _ => 0

/-- Extension by zero of a map of short complexes. -/
def map : cochain S ⟶ cochain T :=
  CochainComplex.ofHom (fun k ↦ component f k) fun k ↦ by
    simp only [cochain, CochainComplex.of_d]
    match k with
    | .ofNat 0 => exact f.comm₁₂
    | .ofNat 1 => exact f.comm₂₃
    | .ofNat (_ + 2) => exact Limits.comp_zero.trans Limits.zero_comp.symm
    | .negSucc _ => exact Limits.comp_zero.trans Limits.zero_comp.symm

variable {K Y : CochainComplex (ModuleCat.{0} R) ℤ} (g : K ⟶ Y)

/-- Restrict a cochain map to its first three terms and extend those terms by zero. -/
def cut := map ((HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map g)

/-- Terms in degrees greater than two have no effect on the first cohomology
of the mapping fibre. The target is assumed trivial in degree minus one. -/
def cutH1Iso [Subsingleton (Y.X (-1))] :
    (CochainComplex.mappingCocone g).homology 1 ≅
      (CochainComplex.mappingCocone (cut g)).homology 1 := by
  letI : Subsingleton ((cochain (Y.sc' 0 1 2)).X (-1)) := inferInstanceAs (Subsingleton PUnit)
  apply ShortComplex.homologyMapIso
  refine CochainComplex.mappingCocone.reducedPairShortComplexIso g ≪≫ ?_ ≪≫
    (CochainComplex.mappingCocone.reducedPairShortComplexIso (cut g)).symm
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (by exact (Category.id_comp _).trans (Category.comp_id _).symm)

end Segment

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : DiscreteModule R G) (D : ι → Subgroup G)
  (L : ∀ i, Submodule R ((A.restrictTo (D i)).H 1))

local notation3 (prettyPrint := false) "Aᵥ" => fun i ↦ A.restrictTo (D i)
local notation3 (prettyPrint := false) "δ" => coboundaryZ1 A.continuous_orbit
local notation3 (prettyPrint := false) "δᵥ" => fun i ↦ coboundaryZ1 (Aᵥ i).continuous_orbit
local notation3 (prettyPrint := false) "U" => ∀ i, allowed A D L i
local notation3 (prettyPrint := false) "C₁" => ∀ i, C(D i, A)
local notation3 (prettyPrint := false) "C₂" => ∀ i, C(D i × D i, A)

/-- Coboundaries of the global and local degree-zero cochains. -/
def globalLocalD₀ : A × (ι → A) →ₗ[R] C(G, A) × (U) :=
  (((cochainOfCycle A).comp δ).comp (LinearMap.fst ..)).prod
    (LinearMap.pi fun i ↦ (localBoundary A D L i).comp ((LinearMap.proj i).comp (LinearMap.snd ..)))

/-- The global cochains and the simple local subcomplexes through degree two. -/
def globalLocal : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (globalLocalD₀ A D L) ((differential A).comp (LinearMap.fst ..)) (by
    apply LinearMap.ext
    intro p
    exact (differential_eq_zero_iff A _).mpr (δ p.1).property)

/-- The product of the degree-zero local differentials. -/
def localD₀ : (ι → A) →ₗ[R] C₁ :=
  LinearMap.pi fun i ↦ ((cochainOfCycle (Aᵥ i)).comp (δᵥ i)).comp (LinearMap.proj i)

/-- The local continuous cochains through degree two. -/
def localCochains : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (localD₀ A D) (LinearMap.pi fun i ↦
    (differential (Aᵥ i)).comp (LinearMap.proj i)) (by
    apply LinearMap.ext
    intro t
    funext i
    exact (differential_eq_zero_iff (Aᵥ i) _).mpr (δᵥ i (t i)).property)

/-- Restriction minus local inclusion on coefficient vectors. -/
def difference₀ : A × (ι → A) →ₗ[R] (ι → A) :=
  LinearMap.pi fun i ↦ LinearMap.fst .. - (LinearMap.proj i).comp (LinearMap.snd ..)

/-- Restriction minus local inclusion on 1-cochains. -/
def difference₁ : C(G, A) × (U) →ₗ[R] C₁ :=
  LinearMap.pi fun i ↦
    let u := (LinearMap.proj i).comp (LinearMap.snd R C(G, A) (U))
    (restrictCochain A D i).comp (LinearMap.fst ..) -
      (cochainOfCycle (Aᵥ i)).comp ((allowed A D L i).subtype.comp u)

/-- Restriction of a continuous 2-cochain to a local subgroup. -/
def restrictTwo (i : ι) : C(G × G, A) →ₗ[R] C(D i × D i, A) where
  toFun z := z.comp ⟨fun p ↦ (p.1.val, p.2.val), by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction from the global cochains minus inclusion of the local conditions. -/
def difference : globalLocal A D L ⟶ localCochains A D where
  τ₁ := ModuleCat.ofHom (difference₀ (A := A) (ι := ι))
  τ₂ := ModuleCat.ofHom (difference₁ A D L)
  τ₃ := ModuleCat.ofHom (LinearMap.pi (restrictTwo A D))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    funext i
    apply ContinuousMap.ext
    intro g
    change A.ρ g (p.1 - p.2 i) - (p.1 - p.2 i) =
      (A.ρ g p.1 - p.1) - (A.ρ g (p.2 i) - p.2 i)
    rw [map_sub]
    abel
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    funext i
    change differential (Aᵥ i) (_ - cochainOfCycle (Aᵥ i) (p.2 i).val) = _
    have hz := (differential_eq_zero_iff (Aᵥ i) (cochainOfCycle (Aᵥ i) (p.2 i).val)).mpr
      (p.2 i).val.property
    rw [map_sub, hz, sub_zero]
    rfl

/-- The integer-indexed restriction-minus-inclusion map on degrees zero through two. -/
def cochainDifference := Segment.map (difference A D L)

local notation3 (prettyPrint := false) "φ" => cochainDifference A D L

/-- Reassociate the global cocycle, local-condition cocycle and local homotopy
coordinates in the degree-one short complex of Mathlib's mapping cocone. -/
def coconeShortComplexIso :
    (CochainComplex.mappingCocone (φ)).sc 1 ≅ complex A D L := by
  letI : Subsingleton ((Segment.cochain (localCochains A D)).X (-1)) :=
    inferInstanceAs (Subsingleton PUnit)
  refine (CochainComplex.mappingCocone.reducedPairShortComplexIso (φ)) ≪≫
    ShortComplex.isoMk (Iso.refl _) (LinearEquiv.prodAssoc R C(G, A) (U) (ι → A)).toModuleIso
      (Iso.refl _) ?_ ?_
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl

/-- H¹ of Mathlib's mapping cocone of global restriction minus local inclusion,
in bounded cochain degrees, is the classical Selmer kernel. -/
def mappingCoconeH1EquivKernel :
    (CochainComplex.mappingCocone (φ)).homology 1 ≃ₗ[R] LinearMap.ker (localization A D L) :=
  (ShortComplex.homologyMapIso (coconeShortComplexIso A D L)).toLinearEquiv.trans
    (homologyEquivKernel A D L)

end New.Selmer.SimpleFiber
