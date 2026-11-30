module

public import Lib.ClassField.GaloisCohomology.SimpleMappingCocone
public import New.Congruences.Selmer.TiedLocalization
public import Lib.ClassField.GaloisCohomology.SimpleLocalConditions

/-! # The degree-one Selmer fibre at finite tied level

Use the zero class condition on inertia outside the enlarged set, and the prescribed
local class conditions above ℓ and at both primes in each tied pair. Projection to
the global class recovers the RH finite-level Selmer equations.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open DiscreteModule TiedLocal
open scoped Classical

namespace SimpleFiber

variable {E R ι : Type} [Field E] [EmbeddedNumberField E] [CommRing R]
  (A : DiscreteModule R Gal(Ω/E)) (S : Set (FinPlace E))
  (D : ι → Subgroup Gal(Ω/E)) (U : ∀ i, Submodule R (D i → A))

/-- The inertia tests outside the chosen set and the specified local tests. -/
abbrev PlaceIndex (S : Set (FinPlace E)) (ι : Type) :=
  {p : FinPlace E × ClosurePlace // p.1 ∉ S ∧ IsPlaceOver p.2 p.1} ⊕ ι

/-- The local subgroup on which a class is tested. -/
def localGroup : PlaceIndex S ι → Subgroup Gal(Ω/E)
  | .inl p => inertiaGroup Gal(Ω/E) p.val.2
  | .inr i => D i

/-- Outside the enlarged set restriction to inertia must vanish. At a specified
place the local condition is the image of its allowed cocycles in cohomology. -/
def localClasses : ∀ p, Submodule R ((A.restrictTo (localGroup S D p)).H 1)
  | .inl _ => ⊥
  | .inr i => classCondition A (U i)

theorem ker_localization_eq :
    LinearMap.ker (localization A (localGroup S D) (localClasses A S D U)) =
      LinearMap.ker ((inertiaLocalization A S).prod (localClassData A D U).singularLocalization) := by
  ext x
  rw [mem_ker_localization, LinearMap.mem_ker, LinearMap.prod_apply, Prod.ext_iff]
  change (∀ i, _) ↔ inertiaLocalization A S x = 0 ∧ (localClassData A D U).singularLocalization x = 0
  constructor
  · intro h
    refine ⟨funext fun p ↦ h (.inl p), ?_⟩
    rw [← LinearMap.mem_ker, TauCeti.SelmerData.ker_singularLocalization,
      TauCeti.SelmerData.mem_selmerModule_iff]
    exact fun i ↦ h (.inr i)
  · rintro ⟨hunr, hloc⟩ (p | i)
    · exact congrFun hunr p
    · rw [← LinearMap.mem_ker, TauCeti.SelmerData.ker_singularLocalization,
        TauCeti.SelmerData.mem_selmerModule_iff] at hloc
      exact hloc i

end SimpleFiber

variable {ℓ M N : ℕ} [ThePrime ℓ] {E O n ι : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S₀ J I : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
  (T : SelmerDatum ℓ S₀ g₀ O n) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
  (hIJ : I ⊆ J) (i : ι)
  (B : Type) [AddCommGroup B] [Module (_ ⧸ tiedLevelIdeal M hJ I i) B]

local notation3 (prettyPrint := false) "Rₜ" => LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
local notation3 (prettyPrint := false) "Aₜ" => T.tiedFrobeniusModule (M := M) (I := I) hJ i B
local notation3 (prettyPrint := false) "Cₜ" => T.tiedLocalCondition (M := M) hJ hIJ i B
local notation3 (prettyPrint := false) "Sₜ" => unionWithConj T.places J

/-- The mapping fibre of the tied restriction map on cochains cut off after degree two. -/
def SelmerDatum.tiedSelmerFiber :=
  CochainComplex.mappingCocone (SimpleFiber.cochainDifference (Aₜ)
    (SimpleFiber.localGroup (Sₜ) (fun w ↦ (Cₜ w).1))
    (SimpleFiber.localClasses (Aₜ) (Sₜ) (fun w ↦ (Cₜ w).1) (fun w ↦ (Cₜ w).2)))

/-- For any tied coefficient module, H¹ of the arithmetic mapping fibre consists
of exactly the finite-level Selmer classes. -/
def SelmerDatum.tiedSelmerFiberEquivClasses
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    (T.tiedSelmerFiber (M := M) hJ hIJ i B).homology 1 ≃ₗ[Rₜ]
      T.tiedGroupRingClasses (M := M) hJ I i B :=
  (SimpleFiber.mappingCoconeH1EquivKernel _ _ _).trans <|
    (LinearEquiv.ofEq _ _ (SimpleFiber.ker_localization_eq (Aₜ) (Sₜ) _ (fun w ↦ (Cₜ w).2))).trans
      (T.tiedGroupRingClassesEquivLocalizationKernel (M := M) hJ hIJ i B hV).symm

/-- The same fibre H¹ is computed by restricting full homogeneous continuous cochains
and quotienting by the H¹ images of the actual simple local subcomplexes. -/
def SelmerDatum.tiedSelmerFiberEquivCochainKernel :
    (T.tiedSelmerFiber (M := M) hJ hIJ i B).homology 1 ≃ₗ[Rₜ]
      LinearMap.ker ((Aₜ).arithmeticSingularLocalization
        (SimpleFiber.localGroup (Sₜ) (fun w ↦ (Cₜ w).1))
        (SimpleFiber.localClasses (Aₜ) (Sₜ) (fun w ↦ (Cₜ w).1) (fun w ↦ (Cₜ w).2))) :=
  (SimpleFiber.mappingCoconeH1EquivKernel _ _ _).trans
    ((Aₜ).arithmeticLocalizationKernelEquiv _ _).symm

/-- The normalized Selmer equations at an admissible tied polynomial point compute
the degree-one cohomology of the simple Selmer fibre with those coefficients. -/
def SelmerDatum.selmerAtPointEquivTiedSelmerFiber
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1)
    {O' : Type} [CommRing O'] (f : O →+* O') (x : J → O')
    (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ (ℓ ^ N) = 1)
    (hs : ∀ v : J, v.val ∈ I → algebraMap O' (QuotSpan (ℓ ^ M : O')) (x v) =
      algebraMap O' _ (f ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩)) :
    let D := QuotSpan (ℓ ^ M : O')
    letI := (tiedPointMap f hJ i x hx hs).toAlgebra
    selmerAtPoint ℓ M (fun j : J ↦ (d j).1.character) T.ρ (unionWithConj T.places J)
      (T.classRelations ∪ tieRelations I d i) f x ≃+
        (T.tiedSelmerFiber (M := M) hJ hIJ i D).homology 1 := by
  let _ := (tiedPointMap f hJ i x hx hs).toAlgebra
  exact (T.selmerAtPointEquivTiedClasses hJ hIJ hV f x hx hs).trans
    (T.tiedSelmerFiberEquivClasses (M := M) hJ hIJ i _ hV).symm.toAddEquiv

end New.Selmer
