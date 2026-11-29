module

public import New.Congruences.Selmer.LevelGroupRingComparison

/-! # Sharp valuations of the polynomial Fitting ideal of the group-ring row quotient -/

@[expose] public section

noncomputable section

namespace New.Selmer

open IsDiscreteValuationRing MvPolynomial

section Fitting

variable {O σ r k : Type} [CommRing O] [Fintype σ] [Fintype k] [DecidableEq k]
  {q ℓ M : ℕ} [NeZero q]

local notation "P" => MvPolynomial σ O

variable (A : Matrix r k (MvPolynomial σ O))
  (hperiod : PeriodGroupRing.periodIdeal O σ q ≤ Module.annihilator (MvPolynomial σ O)
    ((k → MvPolynomial σ O) ⧸ rowLattice A (ℓ ^ M)))

/-- The zeroth Fitting ideal of the row quotient over the finite group ring,
with scalars restricted to the polynomial ring. -/
def levelGroupRingRowFittingIdeal : Ideal P :=
  let φ := finiteLevelPolynomialMap O σ q ℓ M
  letI := φ.toAlgebra
  let Q := (k → LevelGroupRing O σ q ℓ M) ⧸ rowLattice (A.map φ) (φ (ℓ ^ M))
  let e := levelGroupRingRowQuotientEquiv (q := q) (ℓ := ℓ) (M := M) A hperiod
  letI : Module.Finite P Q := Module.Finite.equiv e
  TauCeti.fittingIdeal P Q 0

/-- The original polynomial maximal minors generate the restricted Fitting ideal. -/
theorem levelGroupRingRowFittingIdeal_eq_span :
    levelGroupRingRowFittingIdeal A hperiod = Ideal.span (maximalMinors A (ℓ ^ M)) := by
  let _ := (finiteLevelPolynomialMap O σ q ℓ M).toAlgebra
  let e := levelGroupRingRowQuotientEquiv (q := q) (ℓ := ℓ) (M := M) A hperiod
  let _ := Module.Finite.equiv e
  exact (TauCeti.fittingIdeal_congr e 0).symm.trans (fittingIdeal_zero_quotient_rowLattice A _)

/-- Every integral maximal minor belongs to the restricted polynomial Fitting ideal. -/
theorem maximalMinors_subset_levelGroupRingRowFittingIdeal :
    maximalMinors A (ℓ ^ M) ⊆ levelGroupRingRowFittingIdeal A hperiod := by
  rw [levelGroupRingRowFittingIdeal_eq_span]
  exact Ideal.subset_span

/-- A least valuation among the generators is also the least among all elements of the
ideal. The evaluated least generator divides every evaluation from the ideal. -/
theorem isLeast_addVal_image_span {R D : Type*} [CommRing R] [CommRing D] [DVR D]
    (ev : R →+* D) {s : Set R} {n : ℕ∞}
    (h : IsLeast ((fun p ↦ addVal D (ev p)) '' s) n) :
    IsLeast ((fun p ↦ addVal D (ev p)) '' (Ideal.span s : Set R)) n := by
  obtain ⟨m, hm, rfl⟩ := h.1
  have hdiv : Ideal.span s ≤ (Ideal.span {ev m}).comap ev := by
    apply Ideal.span_le.mpr
    intro p hp
    exact Ideal.mem_span_singleton.mpr (addVal_le_iff_dvd.mp (h.2 ⟨p, hp, rfl⟩))
  refine ⟨⟨m, Ideal.subset_span hm, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact addVal_le_iff_dvd.mpr (Ideal.mem_span_singleton.mp (hdiv hp))

/-- At a DVR point, a sharp length obtained from the maximal minors is also the
minimum valuation of the entire polynomial Fitting ideal of the group-ring module. -/
theorem isLeast_addVal_levelGroupRingRowFittingIdeal {D : Type*} [CommRing D] [DVR D]
    (ev : P →+* D) {n : ℕ∞}
    (h : IsLeast ((fun p ↦ addVal D (ev p)) '' maximalMinors A (ℓ ^ M)) n) :
    IsLeast ((fun p ↦ addVal D (ev p)) '' (levelGroupRingRowFittingIdeal A hperiod : Set P)) n := by
  rw [levelGroupRingRowFittingIdeal_eq_span]
  exact isLeast_addVal_image_span ev h

end Fitting

namespace PeriodSupport

open Module
open scoped Classical

/-- At every characteristic-zero DVR point the Selmer length is the minimum valuation in
the zeroth polynomial Fitting ideal of the finite group-ring module. A maximal minor
of the original polynomial matrix attains this minimum. -/
theorem tied_isLeast_levelGroupRingRowFittingIdeal
    {E O n ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] [Fintype n] [DecidableEq n] {ℓ M N : ℕ} [ThePrime ℓ]
    {S₀ J : Finset (FinPlace E)} {P₀ : FinPlace E}
    {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
    {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
    {ρ : Gal(Ω/E) →* Matrix n n O} {S : Set (FinPlace E)}
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (MvPolynomial J O))
      (hperiod : PeriodGroupRing.periodIdeal O J (ℓ ^ N) ≤ Module.annihilator (MvPolynomial J O)
        ((k → MvPolynomial J O) ⧸ rowLattice A (ℓ ^ M))),
      ∀ (D : Type) [CommRing D] [DVR D] [CharZero D] (e : O →+* D) (x : J → D),
        let v := fun p : MvPolynomial J O ↦ addVal D (eval₂ e x p)
        let len := length D (selmerAtPoint ℓ M (fun j : J ↦ (d j).1.character) ρ S L e x)
        IsLeast (v '' (levelGroupRingRowFittingIdeal A hperiod : Set _)) len ∧
          IsLeast (v '' maximalMinors A (ℓ ^ M)) len := by
  obtain ⟨r, k, _, A, hperiod, hmin⟩ := tied_period_support_and_sharp_minors hp hN hρ hS L
  refine ⟨r, k, inferInstance, A, hperiod, fun D _ _ _ e x ↦ ?_⟩
  exact ⟨isLeast_addVal_levelGroupRingRowFittingIdeal A hperiod (eval₂Hom e x) (hmin D e x), hmin D e x⟩

end PeriodSupport

end New.Selmer
