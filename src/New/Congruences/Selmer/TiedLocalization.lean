module

public import New.Congruences.Selmer.LocalizationKernel
public import New.Congruences.Selmer.TiedFrobeniusCondition

/-! # The tied finite-level Selmer classes as a localization kernel

The singular localization tests the datum's equations at the places dividing ℓ and the
tame-generator/Frobenius equation on both sides of every tied auxiliary pair. Outside
the enlarged set of places it tests the restrictions to inertia.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open TiedLocal Matrix.Module DiscreteModule
open scoped Classical

variable {ℓ M N : ℕ} [ThePrime ℓ] {E O n ι : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S₀ J I : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
  (T : SelmerDatum ℓ S₀ g₀ O n) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
  (hIJ : I ⊆ J) (i : ι)
  (B : Type) [AddCommGroup B] [Module (_ ⧸ tiedLevelIdeal M hJ I i) B]

local notation3 (prettyPrint := false) "Rₜ" => LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
local notation3 (prettyPrint := false) "πₜ" => Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
local notation3 (prettyPrint := false) "eₜ" => (πₜ).comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
local notation3 (prettyPrint := false) "τₜ" => (πₜ).mapMatrix.toMonoidHom.comp
  (finiteLevelTwist ℓ M (fun j : J ↦ (d j).1.character) T.ρ)
local notation3 (prettyPrint := false) "Aₜ" => T.tiedFrobeniusModule (M := M) (I := I) hJ i B

/-- The chosen decomposition group and its submodule of allowed local cochains at a
place above ℓ or a member of a tied auxiliary pair. -/
def SelmerDatum.tiedLocalCondition :
    placesDividing E ℓ ⊕ (I × Bool) → Σ D : Subgroup Gal(Ω/E), Submodule Rₜ (D → n → B)
  | .inl w => ⟨decompGroup Gal(Ω/E) (placeOver w.val), obeying (mapRel eₜ '' relationsOn (T.Z w)) B⟩
  | .inr p => ⟨decompGroup Gal(Ω/E) (pairPlace (d p.1).1 p.2),
      pairEquation (n → B) (hJ.isAuxPrimeDataAt p.1 (hIJ p.1.property)) p.2 (eₜ ((d p.1).2 i))⟩

local notation3 (prettyPrint := false) "Cₜ" => T.tiedLocalCondition (M := M) hJ hIJ i B

/-- The combined map to inertia cohomology outside the enlarged set and to the singular
local quotients at the places above ℓ and the tied primes. -/
def SelmerDatum.tiedSingularLocalization :=
  (inertiaLocalization (Aₜ) (unionWithConj T.places J)).prod
    (localClassData (Aₜ) (fun w ↦ (Cₜ w).1) (fun w ↦ (Cₜ w).2)).singularLocalization

/-- A global cochain obeys the mapped equations precisely when its restrictions obey
the local conditions above ℓ and at both places of every tied pair. -/
theorem SelmerDatum.mem_tiedLocalCondition_iff (c : Gal(Ω/E) → n → B) :
    c ∈ obeying (mapRel eₜ '' (T.localRelations ∪ tieRelations I d i)) B ↔
      ∀ w, (fun g : (Cₜ w).1 ↦ c g) ∈ (Cₜ w).2 := by
  have hsplit : c ∈ obeying (mapRel eₜ '' (T.localRelations ∪ tieRelations I d i)) B ↔
      c ∈ obeying (mapRel eₜ '' T.localRelations) B ∧
        c ∈ obeying (mapRel eₜ '' tieRelations I d i) B := by
    simp only [Set.image_union, mem_obeying, Set.forall_mem_union]
  rw [hsplit, T.mem_obeying_mapped_localRelations_iff, mapRel_image_ties, mem_obeying_tieRelations]
  constructor
  · rintro ⟨hl, ht⟩ (w | p)
    · exact hl w
    · exact (mem_pairEquation _ _ _ _).mpr (ht p.1 p.1.property p.2)
  · intro h
    exact ⟨fun w ↦ h (.inl w), fun v hv s ↦ (mem_pairEquation _ _ _ _).mp (h (.inr (⟨v, hv⟩, s)))⟩

/-- For every module over the tied quotient, the continuous Selmer classes are the kernel
of the arithmetic localization map. The equivalence keeps the underlying cohomology class. -/
def SelmerDatum.tiedGroupRingClassesEquivLocalizationKernel
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    T.tiedGroupRingClasses (M := M) hJ I i B ≃ₗ[Rₜ]
      LinearMap.ker (T.tiedSingularLocalization (M := M) hJ hIJ i B) := by
  apply LinearEquiv.ofEq
  apply matrixSelmerClasses_eq_localization_ker
  · intro g hg
    change (πₜ).mapMatrix (finiteLevelTwist ℓ M _ T.ρ g) = 1
    rw [finiteLevelTwist_eq_map_of_char_eq_one T.ρ _ g
      (hJ.character_eq_one_outside_unionWithConj g hg), T.ρ_eq_one_outside_unionWithConj J g hg,
      map_one, map_one]
  · rintro (w | p)
    · rintro _ ⟨b, rfl⟩
      exact (T.mem_obeying_mapped_localRelations_iff eₜ _).mp
        (T.tiedPrimeTwist_coboundary_mem_localRelations hJ πₜ b) w
    · exact T.tiedFrobenius_coboundaries (M := M) hJ hIJ i B hV p
  · exact T.mem_tiedLocalCondition_iff (M := M) hJ hIJ i B

/-- One finite module over the tied quotient gives a Hom description of the arithmetic
localization kernel for every coefficient module. -/
theorem SelmerDatum.exists_tiedLocalizationKernel_equiv_hom
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module Rₜ Q) (_ : Module.Finite Rₜ Q),
      ∀ (B : Type) [AddCommGroup B] [Module Rₜ B],
        Nonempty (LinearMap.ker (T.tiedSingularLocalization (M := M) hJ hIJ i B) ≃ₗ[Rₜ]
          (Q →ₗ[Rₜ] B)) := by
  obtain ⟨Q, _, _, hfin, _, _, _, hHom⟩ := T.exists_tiedGroupRing_selmerClass_presentation hJ hIJ hV
  refine ⟨Q, inferInstance, inferInstance, hfin, fun B _ _ ↦ ?_⟩
  exact (hHom B).map (T.tiedGroupRingClassesEquivLocalizationKernel (M := M) hJ hIJ i B hV).symm.trans

/-- At an admissible tied polynomial point, sending a normalized solution to its cohomology
class identifies the pointwise Selmer module with the same global-to-local kernel. -/
def SelmerDatum.selmerAtPointEquivLocalizationKernel
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1)
    {O' : Type} [CommRing O'] (f : O →+* O') (x : J → O')
    (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ (ℓ ^ N) = 1)
    (hs : ∀ v : J, v.val ∈ I → algebraMap O' (QuotSpan (ℓ ^ M : O')) (x v) =
      algebraMap O' _ (f ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩)) :
    let D := QuotSpan (ℓ ^ M : O')
    letI := (tiedPointMap f hJ i x hx hs).toAlgebra
    selmerAtPoint ℓ M (fun j : J ↦ (d j).1.character) T.ρ (unionWithConj T.places J)
      (T.classRelations ∪ tieRelations I d i) f x ≃+
      LinearMap.ker (T.tiedSingularLocalization (M := M) hJ hIJ i D) := by
  let _ := (tiedPointMap f hJ i x hx hs).toAlgebra
  exact (T.selmerAtPointEquivTiedClasses hJ hIJ hV f x hx hs).trans
    (T.tiedGroupRingClassesEquivLocalizationKernel (M := M) hJ hIJ i _ hV).toAddEquiv

end New.Selmer
