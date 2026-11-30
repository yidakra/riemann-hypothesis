module

public import New.Congruences.Selmer.TiedSelmerFiber
public import Lib.ClassField.GaloisCohomology.SelmerComplex

/-! # The finite-level Selmer equations on the full continuous cochain complex

The global and local terms are Mathlib's homogeneous continuous cochains. Use
the simple local subcomplexes at all the inertia, ℓ-adic and tied conditions.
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

/-- The full homogeneous cochain fibre with zero inertia conditions computes the
kernel of the combined inertia and singular localization map. -/
def fullH1EquivInertiaKernel :
    (A.arithmeticSelmerComplex (localGroup S D) (localClasses A S D U)).homology 1 ≃ₗ[R]
      LinearMap.ker ((inertiaLocalization A S).prod (localClassData A D U).singularLocalization) :=
  (A.arithmeticSelmerComplexH1Equiv (localGroup S D) (localClasses A S D U)).trans
    (LinearEquiv.ofEq _ _ (ker_localization_eq A S D U))

end SimpleFiber

variable {ℓ M N : ℕ} [ThePrime ℓ] {E O n ι : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S₀ J I : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
  (T : SelmerDatum ℓ S₀ g₀ O n) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
  (hIJ : I ⊆ J) (i : ι)
  (B : Type) [AddCommGroup B] [Module (_ ⧸ tiedLevelIdeal M hJ I i) B]

local notation3 (prettyPrint := false) "Rₜ" =>
  LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
local notation3 (prettyPrint := false) "Aₜ" => T.tiedFrobeniusModule (M := M) (I := I) hJ i B
local notation3 (prettyPrint := false) "Cₜ" => T.tiedLocalCondition (M := M) hJ hIJ i B
local notation3 (prettyPrint := false) "Sₜ" => unionWithConj T.places J

local notation3 (prettyPrint := false) "Dₜ" => SimpleFiber.localGroup (Sₜ) (fun w ↦ (Cₜ w).1)
local notation3 (prettyPrint := false) "Lₜ" => SimpleFiber.localClasses (Aₜ) (Sₜ)
  (fun w ↦ (Cₜ w).1) (fun w ↦ (Cₜ w).2)

/-- The full cochain mapping fibre of the finite-level tied datum. -/
def SelmerDatum.tiedSelmerComplex : CochainComplex (ModuleCat Rₜ) ℤ := (Aₜ).arithmeticSelmerComplex (Dₜ) (Lₜ)

/-- Projection to the global cohomology class identifies H¹ of the full tied
Selmer complex with the finite-level RH Selmer classes. -/
def SelmerDatum.tiedSelmerComplexH1EquivClasses
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    (T.tiedSelmerComplex (M := M) hJ hIJ i B).homology 1 ≃ₗ[Rₜ]
      T.tiedGroupRingClasses (M := M) hJ I i B :=
  (SimpleFiber.fullH1EquivInertiaKernel (Aₜ) (Sₜ) (fun w ↦ (Cₜ w).1) (fun w ↦ (Cₜ w).2)).trans
    (T.tiedGroupRingClassesEquivLocalizationKernel (M := M) hJ hIJ i B hV).symm

/-- A single finite module gives a Hom description of the first cohomology of
the full Selmer complexes for all tied coefficient modules. -/
theorem SelmerDatum.exists_tiedSelmerComplexH1_equiv_hom
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module Rₜ Q) (_ : Module.Finite Rₜ Q),
      ∀ (B : Type) [AddCommGroup B] [Module Rₜ B],
        Nonempty ((T.tiedSelmerComplex (M := M) hJ hIJ i B).homology 1 ≃ₗ[Rₜ] (Q →ₗ[Rₜ] B)) := by
  obtain ⟨Q, _, _, hfin, _, _, _, hHom⟩ := T.exists_tiedGroupRing_selmerClass_presentation hJ hIJ hV
  exact ⟨Q, inferInstance, inferInstance, hfin, fun B _ _ ↦
    (hHom B).map (T.tiedSelmerComplexH1EquivClasses (M := M) hJ hIJ i B hV).trans⟩

/-- The normalized Selmer equations at an admissible tied polynomial point compute
the first cohomology of the full continuous Selmer complex with those coefficients. -/
def SelmerDatum.selmerAtPointEquivTiedSelmerComplex
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1)
    {O' : Type} [CommRing O'] (f : O →+* O') (x : J → O')
    (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ (ℓ ^ N) = 1)
    (hs : ∀ v : J, v.val ∈ I → algebraMap O' (QuotSpan (ℓ ^ M : O')) (x v) =
      algebraMap O' _ (f ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩)) :
    let D := QuotSpan (ℓ ^ M : O')
    letI := (tiedPointMap f hJ i x hx hs).toAlgebra
    selmerAtPoint ℓ M (fun j : J ↦ (d j).1.character) T.ρ (unionWithConj T.places J)
      (T.classRelations ∪ tieRelations I d i) f x ≃+
        (T.tiedSelmerComplex (M := M) hJ hIJ i D).homology 1 := by
  let _ := (tiedPointMap f hJ i x hx hs).toAlgebra
  exact (T.selmerAtPointEquivTiedClasses hJ hIJ hV f x hx hs).trans
    (T.tiedSelmerComplexH1EquivClasses (M := M) hJ hIJ i _ hV).symm.toAddEquiv

end New.Selmer
