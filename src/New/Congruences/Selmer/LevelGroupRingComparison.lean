module

public import New.Congruences.Selmer.PeriodSupport
public import New.Congruences.Selmer.GroupRingPresentation
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# The polynomial Selmer row quotient over the finite-level group ring

The map from shifted polynomial coordinates to the group ring over the reduced coefficients
kills exactly the periods and the level. At tied auxiliary primes these relations already
annihilate the row quotient, so extension of scalars identifies it with its original module.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open MvPolynomial TensorProduct

section PolynomialMap

variable (O σ : Type) [CommRing O] (q ℓ M : ℕ)

local notation "P" => MvPolynomial σ O
local notation "B" => QuotSpan (ℓ ^ M : O)

private theorem finiteLevelPolynomialMap_eq_comp :
    finiteLevelPolynomialMap O σ q ℓ M =
      (PeriodGroupRing.toGroupRing B σ q).toRingHom.comp
        (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(ℓ ^ M : O)}))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [finiteLevelPolynomialMap, eval₂Hom_C, RingHom.comp_apply, map_C]
    exact ((PeriodGroupRing.toGroupRing B σ q).commutes _).symm
  · intro j
    simp [finiteLevelPolynomialMap]

variable [Fintype σ] [NeZero q]

/-- Every finite-level group-ring element lifts to a polynomial in the shifted coordinates. -/
theorem finiteLevelPolynomialMap_surjective :
    Function.Surjective (finiteLevelPolynomialMap O σ q ℓ M) := by
  rw [finiteLevelPolynomialMap_eq_comp]
  exact (PeriodGroupRing.toGroupRing_surjective B σ q).comp
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)

/-- The periods and the coefficient level generate the kernel of the actual group-ring map. -/
theorem ker_finiteLevelPolynomialMap :
    RingHom.ker (finiteLevelPolynomialMap O σ q ℓ M) =
      PeriodGroupRing.periodIdeal O σ q ⊔ Ideal.span {(ℓ ^ M : P)} := by
  let reduce := MvPolynomial.map (σ := σ) (Ideal.Quotient.mk (Ideal.span {(ℓ ^ M : O)}))
  have hperiod : (PeriodGroupRing.periodIdeal O σ q).map reduce =
      PeriodGroupRing.periodIdeal B σ q := by
    simp [PeriodGroupRing.periodIdeal, Ideal.map_span, ← Set.range_comp, Function.comp_def, reduce]
  rw [finiteLevelPolynomialMap_eq_comp, ← RingHom.comap_ker, PeriodGroupRing.ker_toGroupRing,
    ← hperiod, Ideal.comap_map_of_surjective' reduce (MvPolynomial.map_surjective _
      Ideal.Quotient.mk_surjective), MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span]
  simp

end PolynomialMap

section BaseChange

variable {O σ : Type} [CommRing O] [Fintype σ] {q ℓ M : ℕ} [NeZero q]
  (Q : Type*) [AddCommGroup Q] [Module (MvPolynomial σ O) Q]
  (hperiod : PeriodGroupRing.periodIdeal O σ q ≤ Module.annihilator (MvPolynomial σ O) Q)
  (hlevel : (ℓ ^ M : MvPolynomial σ O) ∈ Module.annihilator (MvPolynomial σ O) Q)

include hperiod hlevel

/-- For a polynomial module killed by the periods and the level, extension to the
finite-level group ring is a linear equivalence over the original polynomial ring. -/
def levelGroupRingBaseChangeEquiv :
    letI := (finiteLevelPolynomialMap O σ q ℓ M).toAlgebra
    Q ≃ₗ[MvPolynomial σ O] LevelGroupRing O σ q ℓ M ⊗[MvPolynomial σ O] Q := by
  let P := MvPolynomial σ O
  let R := LevelGroupRing O σ q ℓ M
  letI := (finiteLevelPolynomialMap O σ q ℓ M).toAlgebra
  let f := Algebra.ofId P R
  let I := RingHom.ker f
  have hI : I ≤ Module.annihilator P Q := by
    change RingHom.ker (finiteLevelPolynomialMap O σ q ℓ M) ≤ _
    rw [ker_finiteLevelPolynomialMap]
    exact sup_le hperiod ((Ideal.span_singleton_le_iff_mem _).mpr hlevel)
  have hzero : I • (⊤ : Submodule P Q) = ⊥ := by
    rwa [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f)
    (finiteLevelPolynomialMap_surjective O σ q ℓ M)
  exact ((I • (⊤ : Submodule P Q)).quotEquivOfEqBot hzero).symm ≪≫ₗ
    (quotTensorEquivQuotSMul Q I).symm ≪≫ₗ e.toLinearEquiv.rTensor Q

/-- The comparison sends a vector to its canonical scalar extension. -/
@[simp] theorem levelGroupRingBaseChangeEquiv_apply (z : Q) :
    letI := (finiteLevelPolynomialMap O σ q ℓ M).toAlgebra
    levelGroupRingBaseChangeEquiv Q hperiod hlevel z =
      (1 : LevelGroupRing O σ q ℓ M) ⊗ₜ[MvPolynomial σ O] z := by
  simp [levelGroupRingBaseChangeEquiv]

/-- Over the polynomial ring, every Fitting ideal survives extension to the level
group ring followed by restriction of scalars. -/
theorem fittingIdeal_levelGroupRing_restrictScalars [Module.Finite (MvPolynomial σ O) Q] (i : ℕ) :
    let P := MvPolynomial σ O
    let R := LevelGroupRing O σ q ℓ M
    letI := (finiteLevelPolynomialMap O σ q ℓ M).toAlgebra
    letI : Module.Finite P (R ⊗[P] Q) :=
      Module.Finite.equiv (levelGroupRingBaseChangeEquiv Q hperiod hlevel)
    TauCeti.fittingIdeal P Q i = TauCeti.fittingIdeal P (R ⊗[P] Q) i := by
  intro P R
  let _ := (finiteLevelPolynomialMap O σ q ℓ M).toAlgebra
  let _ : Module.Finite P (R ⊗[P] Q) := Module.Finite.equiv (levelGroupRingBaseChangeEquiv Q hperiod hlevel)
  exact TauCeti.fittingIdeal_congr (levelGroupRingBaseChangeEquiv Q hperiod hlevel) i

end BaseChange

/-- The scalar rows of the augmented matrix put the level in the annihilator of its quotient. -/
theorem level_mem_rowQuotient_annihilator {D r k : Type} [CommRing D]
    [Fintype k] [DecidableEq k] (A : Matrix r k D) (a : D) :
    a ∈ Module.annihilator D ((k → D) ⧸ rowLattice A a) := by
  apply Module.mem_annihilator.mpr
  intro z
  obtain ⟨v, rfl⟩ := (rowLattice A a).mkQ_surjective z
  exact (Submodule.Quotient.mk_eq_zero _).mpr (smul_mem_rowLattice A a v)

section Rows

variable {O σ r k : Type} [CommRing O] [Fintype σ] [Fintype k] [DecidableEq k]
  {q ℓ M : ℕ} [NeZero q]

variable (A : Matrix r k (MvPolynomial σ O))
  (hperiod : PeriodGroupRing.periodIdeal O σ q ≤ Module.annihilator (MvPolynomial σ O)
    ((k → MvPolynomial σ O) ⧸ rowLattice A (ℓ ^ M)))

include hperiod

/-- Entrywise specialization identifies the original row quotient with the quotient
presented by the specialized matrix over the level group ring. -/
def levelGroupRingRowQuotientEquiv :
    let P := MvPolynomial σ O
    let R := LevelGroupRing O σ q ℓ M
    let φ := finiteLevelPolynomialMap O σ q ℓ M
    letI := φ.toAlgebra
    ((k → P) ⧸ rowLattice A (ℓ ^ M)) ≃ₗ[P] ((k → R) ⧸ rowLattice (A.map φ) (φ (ℓ ^ M))) := by
  intro P R φ
  letI := φ.toAlgebra
  exact (levelGroupRingBaseChangeEquiv _ hperiod (level_mem_rowQuotient_annihilator A (ℓ ^ M))).trans
    ((quotientRowLatticeBaseChange R A (ℓ ^ M)).restrictScalars P)

/-- On a row representative the comparison applies the polynomial map to each entry. -/
@[simp] theorem levelGroupRingRowQuotientEquiv_mk (v : k → MvPolynomial σ O) :
    let φ := finiteLevelPolynomialMap O σ q ℓ M
    letI := φ.toAlgebra
    levelGroupRingRowQuotientEquiv A hperiod ((rowLattice A (ℓ ^ M)).mkQ v) =
      (rowLattice (A.map φ) (φ (ℓ ^ M))).mkQ (fun j ↦ φ (v j)) := by
  intro φ
  let _ := φ.toAlgebra
  simp only [levelGroupRingRowQuotientEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, levelGroupRingBaseChangeEquiv_apply]
  simpa only [one_mul, RingHom.algebraMap_toAlgebra, φ] using quotientRowLatticeBaseChange_tmul_mk
    (LevelGroupRing O σ q ℓ M) A (ℓ ^ M) 1 v

end Rows

namespace PeriodSupport

open Module IsDiscreteValuationRing
open scoped Classical

/-- At tied auxiliary primes the same polynomial matrix gives the sharp minors at every DVR
point and a row quotient canonically isomorphic to its extension to the level group ring,
with all Fitting ideals equal over the polynomial ring. -/
theorem tied_levelGroupRing_comparison_and_sharp_minors
    {E O n ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] [Fintype n] [DecidableEq n] {ℓ M N : ℕ} [ThePrime ℓ]
    {S₀ J : Finset (FinPlace E)} {P₀ : FinPlace E}
    {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
    {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
    {ρ : Gal(Ω/E) →* Matrix n n O} {S : Set (FinPlace E)}
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    let P := MvPolynomial J O
    let R := LevelGroupRing O J (ℓ ^ N) ℓ M
    letI := (finiteLevelPolynomialMap O J (ℓ ^ N) ℓ M).toAlgebra
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k P),
      (let Q := (k → P) ⧸ rowLattice A (ℓ ^ M)
       ∃ e : Q ≃ₗ[P] R ⊗[P] Q, (∀ z, e z = 1 ⊗ₜ[P] z) ∧
         letI : Module.Finite P (R ⊗[P] Q) := Module.Finite.equiv e
         ∀ i, TauCeti.fittingIdeal P Q i = TauCeti.fittingIdeal P (R ⊗[P] Q) i) ∧
      ∀ (D : Type) [CommRing D] [DVR D] [CharZero D] (e : O →+* D) (x : J → D),
        IsLeast ((fun p ↦ addVal D (eval₂ e x p)) '' maximalMinors A (ℓ ^ M))
          (length D (selmerAtPoint ℓ M (fun j : J ↦ (d j).1.character) ρ S L e x)) := by
  intro P R
  let _ := (finiteLevelPolynomialMap O J (ℓ ^ N) ℓ M).toAlgebra
  obtain ⟨r, k, _, A, hperiod, hmin⟩ := tied_period_support_and_sharp_minors hp hN hρ hS L
  refine ⟨r, k, inferInstance, A, ?_, hmin⟩
  intro Q
  have hlevel := level_mem_rowQuotient_annihilator A (ℓ ^ M)
  exact ⟨levelGroupRingBaseChangeEquiv Q hperiod hlevel,
    levelGroupRingBaseChangeEquiv_apply Q hperiod hlevel,
    fittingIdeal_levelGroupRing_restrictScalars Q hperiod hlevel⟩

end PeriodSupport
end New.Selmer
