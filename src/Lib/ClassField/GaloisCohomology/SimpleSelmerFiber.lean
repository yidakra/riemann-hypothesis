module

public import Lib.ClassField.GaloisCohomology.Cohomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.LinearAlgebra.SelmerData

/-! # Degree one of the Selmer mapping fibre for simple local conditions

For a subgroup and a submodule of its continuous H¹, the simple local complex
contains all degree-zero cochains and the local 1-cocycles with class in the
submodule. The differential of the mapping fibre records a global differential
and the difference between global restriction and the local inclusion.
-/

@[expose] public section

noncomputable section

namespace New.Selmer.SimpleFiber

open CategoryTheory DiscreteModule
open scoped Topology

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : DiscreteModule R G)

/-- A continuous cocycle as a continuous cochain. -/
def cochainOfCycle : Z1 A.ρ →ₗ[R] C(G, A) where
  toFun z := ⟨z.val, z.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inhomogeneous cochain differential in degree one. -/
def differential : C(G, A) →ₗ[R] C(G × G, A) where
  toFun z := ⟨fun p ↦ z p.1 + A.ρ p.1 (z p.2) - z (p.1 * p.2),
    (z.continuous.comp continuous_fst |>.add
      (A.continuous.comp (continuous_fst.prodMk (z.continuous.comp continuous_snd)))).sub
        (z.continuous.comp continuous_mul)⟩
  map_add' x y := by
    ext ⟨g, h⟩
    change x g + y g + A.ρ g (x h + y h) - (x (g * h) + y (g * h)) =
      (x g + A.ρ g (x h) - x (g * h)) + (y g + A.ρ g (y h) - y (g * h))
    rw [map_add]
    abel
  map_smul' a x := by
    ext ⟨g, h⟩
    change a • x g + A.ρ g (a • x h) - a • x (g * h) = a • (x g + A.ρ g (x h) - x (g * h))
    rw [map_smul, smul_sub, smul_add]


theorem differential_eq_zero_iff (c : C(G, A)) :
    differential A c = 0 ↔ (c : G → A) ∈ Z1 A.ρ := by
  constructor
  · intro h
    exact ⟨c.continuous, fun g h' ↦ (sub_eq_zero.mp (ContinuousMap.congr_fun h (g, h'))).symm⟩
  · intro h
    ext ⟨g, h'⟩
    exact sub_eq_zero.mpr (h.2 g h').symm

variable {ι : Type} (D : ι → Subgroup G)
  (L : ∀ i, Submodule R ((A.restrictTo (D i)).H 1))

local notation3 (prettyPrint := false) "Aᵥ" => fun i ↦ A.restrictTo (D i)
local notation3 (prettyPrint := false) "δ" => coboundaryZ1 A.continuous_orbit
local notation3 (prettyPrint := false) "δᵥ" => fun i ↦ coboundaryZ1 (Aᵥ i).continuous_orbit

/-- The 1-cocycles in a simple local condition. -/
abbrev allowed (i : ι) := (L i).comap (Aᵥ i).π₁

theorem class_coboundary (m : A) : A.π₁ (δ m) = 0 := by
  rw [← LinearMap.mem_ker, A.ker_π₁, ← range_coboundaryZ1 A.continuous_orbit]
  exact LinearMap.mem_range_self _ _

/-- The local differential takes values in the allowed cocycles. -/
def localBoundary (i : ι) : A →ₗ[R] allowed A D L i :=
  (δᵥ i).codRestrict _ fun m ↦ by
    change (Aᵥ i).π₁ (δᵥ i m) ∈ L i
    rw [class_coboundary]
    exact (L i).zero_mem

/-- Restriction of a continuous cochain to a local subgroup. -/
def restrictCochain (i : ι) : C(G, A) →ₗ[R] C(D i, A) where
  toFun c := c.comp ⟨Subtype.val, continuous_subtypeVal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation3 (prettyPrint := false) "U" => ∀ i, allowed A D L i
local notation3 (prettyPrint := false) "F₀" => A × (ι → A)
local notation3 (prettyPrint := false) "F₁" => C(G, A) × (U) × (ι → A)
local notation3 (prettyPrint := false) "F₂" => C(G × G, A) × (∀ i, C(D i, A))

/-- The differential on global and local zero-cochains in the mapping fibre. -/
def d₀ : F₀ →ₗ[R] F₁ where
  toFun p := (cochainOfCycle A (δ p.1), fun i ↦ localBoundary A D L i (p.2 i), fun i ↦ p.1 - p.2 i)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact ((cochainOfCycle A).comp δ).map_add _ _
    · funext i; exact map_add _ _ _
    · funext i; exact add_sub_add_comm _ _ _ _
  map_smul' a x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact ((cochainOfCycle A).comp δ).map_smul _ _
    · funext i; exact (localBoundary A D L i).map_smul _ _
    · funext i; exact (smul_sub _ _ _).symm

/-- The next differential is the global cocycle test and the local compatibility
equation, with the coboundary of each local zero-cochain subtracted. -/
def d₁ : F₁ →ₗ[R] F₂ :=
  let z := LinearMap.fst R C(G, A) ((U) × (ι → A))
  let localPart := LinearMap.snd R C(G, A) ((U) × (ι → A))
  let u := (LinearMap.fst R (U) (ι → A)).comp localPart
  let t := (LinearMap.snd R (U) (ι → A)).comp localPart
  ((differential A).comp z).prod (LinearMap.pi fun i ↦
    (restrictCochain A D i).comp z -
    (cochainOfCycle (Aᵥ i)).comp ((allowed A D L i).subtype.comp ((LinearMap.proj i).comp u)) -
    (cochainOfCycle (Aᵥ i)).comp ((δᵥ i).comp ((LinearMap.proj i).comp t)))

theorem d₁_d₀ : (d₁ A D L).comp (d₀ A D L) = 0 := by
  apply LinearMap.ext
  intro p
  refine Prod.ext ((differential_eq_zero_iff A _).mpr (δ p.1).property) ?_
  funext i
  apply ContinuousMap.ext
  intro g
  change A.ρ g (p.1) - p.1 - (A.ρ g (p.2 i) - p.2 i) -
    (A.ρ g (p.1 - p.2 i) - (p.1 - p.2 i)) = 0
  rw [map_sub]
  abel

/-- The portion in degrees 0, 1, and 2 of the mapping fibre of global restriction
minus inclusion of the simple local complexes into the local continuous cochains. -/
def complex : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (d₀ A D L) (d₁ A D L) (d₁_d₀ A D L)

/-- The singular restriction map on continuous H¹. -/
def localization :=
  (TauCeti.SelmerData.mk (fun i ↦ A.resH1 (subgroupIncl (D i))) L).singularLocalization

theorem mem_ker_localization (x : A.H 1) :
    x ∈ LinearMap.ker (localization A D L) ↔ ∀ i, A.resH1 (subgroupIncl (D i)) x ∈ L i := by
  rw [localization, TauCeti.SelmerData.ker_singularLocalization]
  exact TauCeti.SelmerData.mem_selmerModule_iff ..

/-- The global component of a fibre cocycle is a continuous 1-cocycle. -/
def globalCycle : LinearMap.ker (d₁ A D L) →ₗ[R] Z1 A.ρ where
  toFun p := ⟨p.val.1, (differential_eq_zero_iff A _).mp (congrArg Prod.fst p.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restriction_globalCycle (p : LinearMap.ker (d₁ A D L)) (i : ι) :
    A.resZ1 (subgroupIncl (D i)) (globalCycle A D L p) = (p.val.2.1 i).val + δᵥ i (p.val.2.2 i) := by
  have h := congrFun (congrArg Prod.snd p.property) i
  apply Subtype.ext
  funext g
  have e := ContinuousMap.congr_fun h g
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp e)).trans (add_comm _ _)

/-- Projection sends a fibre cycle to its classical Selmer class. -/
def classMap : LinearMap.ker (d₁ A D L) →ₗ[R] LinearMap.ker (localization A D L) :=
  (A.π₁.comp (globalCycle A D L)).codRestrict _ fun p ↦ by
    apply (mem_ker_localization A D L _).mpr
    intro i
    rw [LinearMap.comp_apply, resH1_π₁, restriction_globalCycle, map_add, class_coboundary, add_zero]
    exact (p.val.2.1 i).property

theorem classMap_surjective : Function.Surjective (classMap A D L) := by
  intro x
  obtain ⟨z, hz⟩ := A.π₁_surjective x.val
  have hl (i : ι) : A.resZ1 (subgroupIncl (D i)) z ∈ allowed A D L i := by
    change (Aᵥ i).π₁ (A.resZ1 (subgroupIncl (D i)) z) ∈ L i
    rw [← resH1_π₁, hz]
    exact (mem_ker_localization A D L _).mp x.property i
  let p : F₁ := (cochainOfCycle A z, fun i ↦ ⟨_, hl i⟩, 0)
  have hp : p ∈ LinearMap.ker (d₁ A D L) := by
    refine Prod.ext ((differential_eq_zero_iff A _).mpr z.property) ?_
    funext i
    apply ContinuousMap.ext
    intro g
    change z.val g - z.val g - ((A.ρ g) 0 - 0) = 0
    simp
  exact ⟨⟨p, hp⟩, Subtype.ext hz⟩

theorem ker_classMap : LinearMap.ker (classMap A D L) = (complex A D L).moduleCatToCycles.range := by
  ext p
  constructor
  · intro h
    have hz : A.π₁ (globalCycle A D L p) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h)
    rw [← LinearMap.mem_ker, A.ker_π₁, ← range_coboundaryZ1 A.continuous_orbit] at hz
    obtain ⟨b, hb⟩ := hz
    refine ⟨(b, fun i ↦ b - p.val.2.2 i), Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · exact congrArg (cochainOfCycle A) hb
    · funext i
      apply Subtype.ext
      apply Subtype.ext
      funext g
      have hr := congrArg (fun z : Z1 (Aᵥ i).ρ ↦ z.val g) (restriction_globalCycle A D L p i)
      have hg := congrArg (fun z : Z1 A.ρ ↦ z.val g) hb
      change A.ρ g (b - p.val.2.2 i) - (b - p.val.2.2 i) = (p.val.2.1 i).val.val g
      change (globalCycle A D L p).val g = (p.val.2.1 i).val.val g +
        (A.ρ g (p.val.2.2 i) - p.val.2.2 i) at hr
      change A.ρ g b - b = (globalCycle A D L p).val g at hg
      rw [map_sub]
      linear_combination (norm := abel) hg + hr
    · funext i
      exact sub_sub_cancel _ _
  · rintro ⟨b, rfl⟩
    exact Subtype.ext (class_coboundary A b.1)

/-- For simple local conditions the first cohomology of the Selmer mapping fibre is
the kernel of singular localization. The isomorphism sends a cycle to its global class. -/
def homologyEquivKernel : (complex A D L).homology ≃ₗ[R] LinearMap.ker (localization A D L) :=
  let W : Submodule R (LinearMap.ker (d₁ A D L)) := (complex A D L).moduleCatToCycles.range
  let e : (complex A D L).homology ≃ₗ[R] (LinearMap.ker (d₁ A D L) ⧸ W) :=
    (complex A D L).moduleCatHomologyIso.toLinearEquiv
  e.trans ((Submodule.quotEquivOfEq W (classMap A D L).ker (ker_classMap A D L).symm).trans
    ((classMap A D L).quotKerEquivOfSurjective (classMap_surjective A D L)))

end New.Selmer.SimpleFiber
