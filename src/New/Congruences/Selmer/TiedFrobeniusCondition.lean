module

public import New.Congruences.Selmer.TiedGroupRingClasses
public import Lib.ClassField.GreenbergWiles.SelmerClasses

/-!
# The auxiliary Frobenius tie as a local condition on continuous H¹

The tie reads two elements of one decomposition group. On the conjugate side both readings
use inverse conjugates. Over the tied quotient the difference of the readings vanishes on
local coboundaries, so the equation can be tested on any representative of the local class.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open TiedLocal Matrix.Module
open scoped Classical

namespace TiedLocal

variable {E O ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {q : ℕ} {S : Set (FinPlace E)} {v : FinPlace E} {l : AuxPrimeData E q}

/-- The chosen place of the algebraic closure on the indicated side of the auxiliary pair. -/
def pairPlace (l : AuxPrimeData E q) (side : Bool) : ClosurePlace :=
  cond side l.place (conjPlace l.place)

/-- The actual tame generator, or its inverse conjugate, in the local decomposition group. -/
def pairInertia (hd : IsAuxPrimeDataAt S v l) (side : Bool) :
    decompGroup Gal(Ω/E) (pairPlace l side) :=
  ⟨idOrConjInv side l.tameGenerator, by
    have hi := mem_inertiaGroup_iff.mp hd.tame_gen.1
    cases side
    · exact inv_mem hi.conjPlace_conjGal.mem_decompGroup
    · exact hi.mem_decompGroup⟩

/-- The chosen arithmetic Frobenius, or its inverse conjugate, in the same group. -/
def pairFrobenius (hd : IsAuxPrimeDataAt S v l) (side : Bool) :
    decompGroup Gal(Ω/E) (pairPlace l side) :=
  ⟨idOrConjInv side l.frob, by
    cases side
    · exact inv_mem hd.isFrob.conjPlace_conjGal.mem_decompGroup
    · exact hd.isFrob.mem_decompGroup⟩

/-- Local cochains whose tame reading is the slope times their Frobenius reading. -/
def pairEquation {R : Type} [CommRing R] (B : Type) [AddCommGroup B] [Module R B]
    (hd : IsAuxPrimeDataAt S v l) (side : Bool) (s : R) :
    Submodule R (decompGroup Gal(Ω/E) (pairPlace l side) → B) :=
  LinearMap.ker (LinearMap.proj (pairInertia hd side) - s • LinearMap.proj (pairFrobenius hd side))

theorem mem_pairEquation {R : Type} [CommRing R] {B : Type} [AddCommGroup B] [Module R B]
    (hd : IsAuxPrimeDataAt S v l) (side : Bool) (s : R)
    (c : decompGroup Gal(Ω/E) (pairPlace l side) → B) :
    c ∈ pairEquation B hd side s ↔ c (pairInertia hd side) = s • c (pairFrobenius hd side) := by
  simp [pairEquation, LinearMap.mem_ker, sub_eq_zero]

end TiedLocal

variable {ℓ M N : ℕ} [ThePrime ℓ] {E O n ι : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S₀ J I : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
  (T : SelmerDatum ℓ S₀ g₀ O n) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
  (hIJ : I ⊆ J) (i : ι)

local notation3 (prettyPrint := false) "Rₜ" => LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
local notation3 (prettyPrint := false) "πₜ" => Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
local notation3 (prettyPrint := false) "eₜ" => (πₜ).comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
local notation3 (prettyPrint := false) "τₜ" => (πₜ).mapMatrix.toMonoidHom.comp
  (finiteLevelTwist ℓ M (fun j : J ↦ (d j).1.character) T.ρ)

variable (B : Type) [AddCommGroup B] [Module (_ ⧸ tiedLevelIdeal M hJ I i) B]

local instance : TopologicalSpace (n → B) := ⊥
local instance : DiscreteTopology (n → B) := ⟨rfl⟩

/-- The finite-level twist on the coefficient vectors over the quotient imposing the ties. -/
abbrev SelmerDatum.tiedFrobeniusModule : DiscreteModule Rₜ Gal(Ω/E) :=
  matrixDiscreteModule τₜ ((isLocallyConstant_finiteLevelTwist
    (fun j : J ↦ (hJ.isAuxPrimeDataAt j j.property).isLocallyConstant)
    (T.isLocallyConstant M)).comp (πₜ).mapMatrix) B

local notation3 (prettyPrint := false) "Aₜ" => T.tiedFrobeniusModule (M := M) (I := I) hJ i B
local notation3 (prettyPrint := false) "aux" => fun v : I ↦ hJ.isAuxPrimeDataAt v (hIJ v.property)
local notation3 (prettyPrint := false) "Dₜ" => fun p : I × Bool ↦
  decompGroup Gal(Ω/E) (pairPlace (d p.1).1 p.2)

/-- The tied-ring-linear local class condition at the chosen place or its conjugate. -/
def SelmerDatum.tiedFrobeniusCondition (p : I × Bool) :
    Submodule Rₜ (((Aₜ).restrictTo (Dₜ p)).H 1) :=
  classCondition (Aₜ) (pairEquation (n → B) (aux p.1) p.2 (eₜ ((d p.1).2 i)))

variable (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1)

include hV in
/-- Every local coboundary satisfies the tie at this pair. The witness for the local
coboundary is a coefficient vector, to which the arithmetic tied-quotient identity applies. -/
theorem SelmerDatum.tiedFrobenius_coboundaries (p : I × Bool) :
    LinearMap.range (coboundaryMap ((Aₜ).restrictTo (Dₜ p)).ρ) ≤
      pairEquation (n → B) (aux p.1) p.2 (eₜ ((d p.1).2 i)) := by
  rintro _ ⟨b, rfl⟩
  have hb := finiteLevelTwist_coboundary_mem_quotient_ties (i := i) hJ hIJ T.ρ
    (fun _ hg ↦ T.reduceModPow_eq_one hg) (reduced_frob_eq_one_of_condition hJ hIJ eₜ T.ρ hV) b
  rw [mapRel_image_ties] at hb
  exact (mem_pairEquation _ _ _ _).2 ((mem_obeying_tieRelations.mp hb) p.1 p.1.property p.2)

include hV in
/-- Restriction to the local H¹ condition detects precisely the two readings of the
given global cocycle, including on the inverse-conjugate side. -/
theorem SelmerDatum.res_mem_tiedFrobeniusCondition_iff (p : I × Bool) (z : Z1 (Aₜ).ρ) :
    (Aₜ).resH1 (subgroupIncl (Dₜ p)) ((Aₜ).π₁ z) ∈ T.tiedFrobeniusCondition (M := M) hJ hIJ i B p ↔
      z.val (idOrConjInv p.2 (d p.1).1.tameGenerator) =
        eₜ ((d p.1).2 i) • z.val (idOrConjInv p.2 (d p.1).1.frob) := by
  exact (selmerH1.resH1_π₁_mem_classCondition_iff
    (T.tiedFrobenius_coboundaries (M := M) hJ hIJ i B hV p) z).trans (mem_pairEquation _ _ _ _)

end New.Selmer
