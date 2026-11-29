module

public import New.Congruences.Selmer.TiedCoefficientControl
public import New.Congruences.Selmer.GroupRingPresentation

/-! # Naturality on the polynomial Fitting witness -/

@[expose] public section
noncomputable section
namespace New.Selmer

open TiedLocal MvPolynomial Module TensorProduct IsDiscreteValuationRing
open scoped Classical

variable {ℓ M N : ℕ} [ThePrime ℓ] {E O n ι : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S₀ J I : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

variable (T : SelmerDatum ℓ S₀ g₀ O n) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
  (hIJ : I ⊆ J) (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1)

local notation3 (prettyPrint := false) "X" => T.tiedGroupRingClasses (M := M) hJ I i
local notation3 (prettyPrint := false) "ε" => T.tiedGroupRingEquivClasses hJ hIJ hV
local notation3 (prettyPrint := false) "sp" => T.tiedClassCoeffMap hJ hIJ hV

local notation3 (prettyPrint := false) "Rₜ" => LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i

private theorem tiedRowSquare_of_coordinates {Q : Type} [AddCommGroup Q] [Module Rₜ Q]
    (gen : Gal(Ω/E) → n → Q)
    (hHom :
      let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
      let e := π.comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
      let h := fun j : J ↦ (d j).1.character
      let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h T.ρ)
      let S : Set (FinPlace E) := unionWithConj T.places J
      let L := T.localRelations ∪ tieRelations I d i
      ∀ (B : Type) [AddCommGroup B] [Module Rₜ B],
        ∃ u : selmerModule τ S (mapRel e '' (L ∪ {Finsupp.single T.γ 1})) B ≃ₗ[Rₜ] (Q →ₗ[Rₜ] B),
          ∀ p g j, (u.symm p).val g j = p (gen g j)) :
      ∃ (ω : X Q) (read : ∀ (B : Type) [AddCommGroup B] [Module Rₜ B], (Q →ₗ[Rₜ] B) ≃ₗ[Rₜ] X B),
        (∀ (B : Type) [AddCommGroup B] [Module Rₜ B] (p : Q →ₗ[Rₜ] B), read B p = sp p ω) ∧
        ∀ (B C : Type) [AddCommGroup B] [Module Rₜ B] [AddCommGroup C] [Module Rₜ C]
          (p : Q →ₗ[Rₜ] B) (f : B →ₗ[Rₜ] C), sp f (read B p) = read C (f.comp p) := by
  let R := Rₜ
  let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
  let e := π.comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
  let h := fun j : J ↦ (d j).1.character
  let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h T.ρ)
  let S : Set (FinPlace E) := unionWithConj T.places J
  let L := T.localRelations ∪ tieRelations I d i
  have hread (B : Type) [AddCommGroup B] [Module R B] :
      ∃ v : (Q →ₗ[R] B) ≃ₗ[R] X B,
        ∀ p g j, ((ε B).symm (v p)).val g j = p (gen g j) := by
    have hB := hHom B
    change ∃ u : selmerModule τ S (mapRel e '' (L ∪ {Finsupp.single T.γ 1})) B ≃ₗ[R] (Q →ₗ[R] B),
      ∀ p g j, (u.symm p).val g j = p (gen g j) at hB
    have hrels : mapRel e '' (L ∪ {Finsupp.single T.γ 1}) =
        mapRel e '' L ∪ {Finsupp.single T.γ 1} := by simp [mapRel_single]
    rw [hrels] at hB
    obtain ⟨u, hu⟩ := hB
    exact ⟨u.symm.trans (ε B), fun p g j ↦ by simpa using hu p g j⟩
  let read (B : Type) [AddCommGroup B] [Module R B] := (hread B).choose
  have hc (B : Type) [AddCommGroup B] [Module R B] (p : Q →ₗ[R] B) (g : Gal(Ω/E)) (j : n) :
      ((ε B).symm (read B p)).val g j = p (gen g j) := (hread B).choose_spec p g j
  refine ⟨read Q LinearMap.id, read, ?_, ?_⟩
  · intro B _ _ p
    apply (ε B).symm.injective
    apply Subtype.ext
    funext g j
    exact (hc B p g j).trans ((T.tiedClassCoeffMap_normalized hJ hIJ hV p
      (read Q LinearMap.id) g j).trans (congrArg p (hc Q LinearMap.id g j))).symm
  · intro B C _ _ _ _ p f
    apply (ε C).symm.injective
    apply Subtype.ext
    funext g j
    exact (T.tiedClassCoeffMap_normalized hJ hIJ hV f (read B p) g j).trans
      ((congrArg f (hc B p g j)).trans (hc C (f.comp p) g j).symm)

/-- The row quotient giving the polynomial minors carries a universal tied class.
Evaluation on it is an equivalence and commutes with the actual coefficient maps. -/
theorem SelmerDatum.exists_tiedFittingRow_natural :
    let R := LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
    let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
    let h := fun j : J ↦ (d j).1.character
    let S : Set (FinPlace E) := unionWithConj T.places J
    let L := T.localRelations ∪ tieRelations I d i
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
      (F : Set (MvPolynomial J O)),
      (∀ (D : Type) [CommRing D] [DVR D] [CharZero D] (f : O →+* D) (x : J → D),
        IsLeast ((fun P ↦ addVal D (eval₂ f x P)) '' F)
          (length D (selmerAtPoint ℓ M h T.ρ S (L ∪ {Finsupp.single T.γ 1}) f x))) ∧
      TauCeti.fittingIdeal R Q 0 =
        Ideal.map (π.comp (finiteLevelPolynomialMap O J (ℓ ^ N) ℓ M)) (Ideal.span F) ∧
      ∃ (ω : X Q) (read : ∀ (B : Type) [AddCommGroup B] [Module R B], (Q →ₗ[R] B) ≃ₗ[R] X B),
        (∀ (B : Type) [AddCommGroup B] [Module R B] (p : Q →ₗ[R] B), read B p = sp p ω) ∧
        ∀ (B C : Type) [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
          (p : Q →ₗ[R] B) (f : B →ₗ[R] C), sp f (read B p) = read C (f.comp p) := by
  intro R π h S L
  obtain ⟨r, k, _, A, coord, hlen, hmap⟩ := exists_groupRingMap_selmerCocycle_coordinates
    (fun j : J ↦ (hJ.isAuxPrimeDataAt j j.property).isLocallyConstant) (T.isLocallyConstant M)
    (Finset.finite_toSet (unionWithConj T.places J)) (L ∪ {Finsupp.single T.γ 1})
  obtain ⟨hfin, hfit, hHom⟩ := hmap R π
  exact ⟨_, _, _, hfin, _, hlen, hfit, tiedRowSquare_of_coordinates T hJ hIJ hV _ hHom⟩

end New.Selmer
