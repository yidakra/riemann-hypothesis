module

public import New.Congruences.Selmer.GroupRingPresentation
public import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.DiscreteValuationRing.MatlisDual

/-!
# Specialization of the finite-level Selmer group ring

Admissibility ensures that the period relations hold after reduction modulo the level.
The polynomial presentation over the reduced coefficient ring then gives a map on the group ring.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

section Specialization

open MvPolynomial TensorProduct

variable {O O' σ : Type} [CommRing O] [CommRing O']
  {q ℓ M : ℕ} (e : O →+* O') (x : σ → O')

local notation "B" => QuotSpan (ℓ ^ M : O)
local notation "D" => QuotSpan (ℓ ^ M : O')
local notation "R" => LevelGroupRing O σ q ℓ M

variable (hx : ∀ j : σ, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ q = 1)

/-- Evaluate polynomials over the reduced coefficients at the reduced point. -/
def reducedPointEval : MvPolynomial σ B →+* D :=
  eval₂Hom (Ideal.quotientMap _ e (by simp)) fun j ↦ algebraMap O' D (x j)

include hx in
theorem periodIdeal_le_ker_reducedPointEval :
    PeriodGroupRing.periodIdeal B σ q ≤ RingHom.ker (reducedPointEval (ℓ := ℓ) (M := M) e x) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change reducedPointEval e x ((1 + X j) ^ q - 1) = 0
  simpa [reducedPointEval, sub_eq_zero] using hx j

variable [Fintype σ] [NeZero q]

/-- Specialization on the group ring with coefficients modulo the level. -/
def finiteLevelPointMap : R →+* D :=
  (Ideal.Quotient.lift _ (reducedPointEval e x)
    (fun _ ha ↦ periodIdeal_le_ker_reducedPointEval e x hx ha)).comp
    (PeriodGroupRing.quotientEquivGroupRing B σ q).symm.toRingEquiv.toRingHom

private theorem finiteLevelPointMap_toGroupRing (p : MvPolynomial σ B) :
    finiteLevelPointMap e x hx (PeriodGroupRing.toGroupRing B σ q p) = reducedPointEval e x p := by
  rw [← PeriodGroupRing.quotientEquivGroupRing_mk]
  simp [finiteLevelPointMap, -PeriodGroupRing.quotientEquivGroupRing_mk]
  rfl

/-- The two paths from the original polynomial ring agree as ring homomorphisms. -/
theorem finiteLevelPointMap_comp_finiteLevelPolynomialMap :
    (finiteLevelPointMap e x hx).comp (finiteLevelPolynomialMap O σ q ℓ M) =
      (algebraMap O' D).comp (eval₂Hom e x) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, finiteLevelPolynomialMap, eval₂Hom_C]
    rw [levelCoefficientMap, RingHom.comp_apply, ← (PeriodGroupRing.toGroupRing B σ q).commutes]
    change finiteLevelPointMap e x hx (PeriodGroupRing.toGroupRing B σ q (C _)) = _
    rw [finiteLevelPointMap_toGroupRing, reducedPointEval, eval₂Hom_C]
    simp [Ideal.Quotient.algebraMap_eq]
  · intro j
    simp only [RingHom.comp_apply, finiteLevelPolynomialMap, eval₂Hom_X',
      finiteLevelPointMap_toGroupRing, reducedPointEval]

/-- If the finite-level Fitting ideal comes from a polynomial ideal, the Fitting ideal
after specialization is the image of that ideal under evaluation and reduction. -/
theorem fittingIdeal_zero_finiteLevelPoint
    (Q : Type*) [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    (I : Ideal (MvPolynomial σ O))
    (hQ : TauCeti.fittingIdeal R Q 0 = I.map (finiteLevelPolynomialMap O σ q ℓ M)) :
    letI : Algebra R D := (finiteLevelPointMap e x hx).toAlgebra
    TauCeti.fittingIdeal D (D ⊗[R] Q) 0 = I.map ((algebraMap O' D).comp (eval₂Hom e x)) := by
  let _ : Algebra R D := (finiteLevelPointMap e x hx).toAlgebra
  rw [TauCeti.fittingIdeal_baseChange, hQ, Ideal.map_map]
  rw [RingHom.algebraMap_toAlgebra, finiteLevelPointMap_comp_finiteLevelPolynomialMap]

variable {r k : Type*} (A : Matrix r k (MvPolynomial σ O))

/-- Specializing the finite-level matrix agrees entrywise with reducing the evaluated matrix. -/
theorem map_matrix_finiteLevelPoint :
    (A.map (finiteLevelPolynomialMap O σ q ℓ M)).map (finiteLevelPointMap e x hx) =
      (A.map (eval₂Hom e x)).map (algebraMap O' D) :=
  congrArg (fun f : MvPolynomial σ O →+* D ↦ A.map f)
    (finiteLevelPointMap_comp_finiteLevelPolynomialMap e x hx)

/-- At an admissible point the image of the finite-level minors ideal is spanned by the
maximal minors of the evaluated and reduced matrix, with zero level rows. -/
theorem map_span_maximalMinors_finiteLevelPoint [Fintype k] [DecidableEq k] :
    Ideal.map (finiteLevelPointMap e x hx)
        (Ideal.map (finiteLevelPolynomialMap O σ q ℓ M) (Ideal.span (maximalMinors A (ℓ ^ M)))) =
      Ideal.span (maximalMinors ((A.map (eval₂Hom e x)).map (algebraMap O' D)) 0) := by
  have hlevel : ((algebraMap O' D).comp (eval₂Hom e x)) (ℓ ^ M) = 0 := by
    rw [RingHom.comp_apply, map_pow, map_natCast]
    exact Ideal.Quotient.mk_singleton_self _
  rw [Ideal.map_map, finiteLevelPointMap_comp_finiteLevelPolynomialMap, Ideal.map_span,
    image_maximalMinors, hlevel]
  rfl

end Specialization

section ReduceLevel

open Matrix Module Submodule TensorProduct

variable {O r k : Type*} [CommRing O] [Fintype k] [DecidableEq k]

/-- Reducing the presentation modulo its level gives the same module over the original
coefficient ring: the level rows already annihilate the quotient. -/
def quotientRowLatticeModLevel (A : Matrix r k O) (a : O) :
    let D := QuotSpan a
    ((k → D) ⧸ rowLattice (A.map (algebraMap O D)) (algebraMap O D a)) ≃ₗ[O]
      ((k → O) ⧸ rowLattice A a) := by
  intro D
  let Q := (k → O) ⧸ rowLattice A a
  let I : Ideal O := Ideal.span {a}
  have hkill (x : Q) : a • x = 0 := by
    obtain ⟨v, rfl⟩ := (rowLattice A a).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (smul_mem_rowLattice A a v)
  have hI : I • (⊤ : Submodule O Q) = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.smul_le.mpr
    intro x hx m _
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [mul_comm, mul_smul, hkill, smul_zero]
    exact Submodule.zero_mem _
  exact ((quotientRowLatticeBaseChange D A a).symm.restrictScalars O).trans
    ((quotTensorEquivQuotSMul Q I).trans ((I • (⊤ : Submodule O Q)).quotEquivOfEqBot hI))

open IsDiscreteValuationRing in
/-- For a module killed by `a`, its Matlis dual takes values in the copy of `O / a`
inside `Frac(O) / O`. -/
private lemma length_dual_quotSpan_of_annihilated [DVR O] {Q : Type*} [AddCommGroup Q] [Module O Q]
    {a : O} (ha : a ≠ 0) (hkill : ∀ x : Q, a • x = 0) :
    length O (Q →ₗ[O] QuotSpan a) = length O Q := by
  let E := FractionRing O ⧸ LinearMap.range (Algebra.linearMap O (FractionRing O))
  let S := torsionBySet O E (Ideal.span {a})
  let e : QuotSpan a ≃ₗ[O] S := quotientEquivTorsionBySet (K := FractionRing O) ha
  let incl : (Q →ₗ[O] S) →ₗ[O] (Q →ₗ[O] E) := LinearMap.llcomp O Q S E S.subtype
  have hi : Function.Injective incl := fun _ _ h ↦
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h x)
  have hs : Function.Surjective incl := by
    intro f
    refine ⟨f.codRestrict S (fun x ↦ ?_), rfl⟩
    change f x ∈ torsionBySet O E (Ideal.span {a})
    rw [torsionBySet_span_singleton_eq, mem_torsionBy_iff, ← map_smul, hkill, map_zero]
  calc
    _ = length O (Q →ₗ[O] S) := (LinearEquiv.congrRight (M := Q) e).length_eq
    _ = length O (Q →ₗ[O] E) := (LinearEquiv.ofBijective incl ⟨hi, hs⟩).length_eq
    _ = length O Q := length_linearMap_fractionRing_quotient (K := FractionRing O) Q

/-- Over a DVR the kernel on `O / a` has the full integral length of the row quotient
after reduction modulo `a`. -/
theorem length_matrixKernel_eq_length_reducedRowQuotient [DVR O] (A : Matrix r k O)
    {a : O} (ha : a ≠ 0) :
    let D := QuotSpan a
    length O (matrixKernel A D) =
      length O ((k → D) ⧸ rowLattice (A.map (algebraMap O D)) (algebraMap O D a)) := by
  intro D
  rw [(quotientRowLatticeModLevel A a).length_eq,
    (matrixKernelEquivHomRowLattice A a D (smul_quot_eq_zero_of_dvd dvd_rfl)).length_eq]
  apply length_dual_quotSpan_of_annihilated ha
  intro x
  obtain ⟨v, rfl⟩ := (rowLattice A a).mkQ_surjective x
  exact (Submodule.Quotient.mk_eq_zero _).mpr (smul_mem_rowLattice A a v)

end ReduceLevel

open MvPolynomial Module IsDiscreteValuationRing

/-- At an admissible point the group-ring row quotient, evaluated in the residue ring and viewed
over the DVR, has the minimum valuation of the integral polynomial minors. -/
theorem isLeast_length_finiteLevelPoint {O O' σ r k : Type} [CommRing O] [CommRing O'] [DVR O']
    [CharZero O'] [Fintype σ] [Fintype k] [DecidableEq k] {q ℓ M : ℕ} [NeZero q] [NeZero ℓ]
    (A : Matrix r k (MvPolynomial σ O)) (e : O →+* O') (x : σ → O')
    (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ q = 1) :
    let D := QuotSpan (ℓ ^ M : O')
    let ψ := finiteLevelPointMap e x hx
    let ev := finiteLevelPolynomialMap O σ q ℓ M
    IsLeast ((fun P : MvPolynomial σ O ↦ addVal O' (eval₂ e x P)) '' maximalMinors A (ℓ ^ M))
      (length O' ((k → D) ⧸ rowLattice ((A.map ev).map ψ) (ψ (ev (ℓ ^ M))))) := by
  intro D ψ ev
  let f := eval₂Hom e x
  have hA := map_matrix_finiteLevelPoint e x hx A
  have ha : ψ (ev (ℓ ^ M : MvPolynomial σ O)) = algebraMap O' D (ℓ ^ M : O') := by simp
  rw [hA, ha, ← length_matrixKernel_eq_length_reducedRowQuotient (A.map f) (by simp [NeZero.ne])]
  change IsLeast _ (length O' (matrixKernel (A.map f) (QuotSpan (ℓ ^ M : O'))))
  rw [← show f (ℓ ^ M : MvPolynomial σ O) = ℓ ^ M by simp [f]]
  exact isLeast_length_matrixKernel A (ℓ ^ M) f (by simp [f, NeZero.ne])

open TensorProduct in
open scoped Classical in
/-- After factoring an admissible point through a group-ring algebra, the length of the fiber
of the polynomial row module is the minimum valuation of its integral augmented minors. -/
theorem isLeast_length_groupRing_fiber
    {O O' R σ r k : Type} [CommRing O] [CommRing O'] [CommRing R] [DVR O'] [CharZero O']
    [Fintype σ] [Fintype k] {q ℓ M : ℕ} [NeZero q] [NeZero ℓ]
    (A : Matrix r k (MvPolynomial σ O)) (π : LevelGroupRing O σ q ℓ M →+* R)
    (e : O →+* O') (x : σ → O') (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ q = 1)
    (χ : R →+* QuotSpan (ℓ ^ M : O')) (hχ : χ.comp π = finiteLevelPointMap e x hx) :
    let D := QuotSpan (ℓ ^ M : O')
    let ev := π.comp (finiteLevelPolynomialMap O σ q ℓ M)
    letI := ev.toAlgebra
    let Q := R ⊗[MvPolynomial σ O] ((k → MvPolynomial σ O) ⧸ rowLattice A (ℓ ^ M))
    letI := χ.toAlgebra
    IsLeast ((fun P : MvPolynomial σ O ↦ addVal O' (eval₂ e x P)) '' maximalMinors A (ℓ ^ M))
      (length D (D ⊗[R] Q)) := by
  intro D ev
  let _ := ev.toAlgebra
  intro Q
  let _ := χ.toAlgebra
  let v := finiteLevelPolynomialMap O σ q ℓ M
  let ψ := finiteLevelPointMap e x hx
  let a : MvPolynomial σ O := ℓ ^ M
  let u := AlgebraTensorModule.congr (LinearEquiv.refl D D) (quotientRowLatticeBaseChange R A a)
  let w := quotientRowLatticeBaseChange D (A.map ev) (ev a)
  have he : length D (D ⊗[R] Q) =
      length D ((k → D) ⧸ rowLattice ((A.map ev).map χ) (χ (ev a))) := (u.trans w).length_eq
  have hm : (A.map ev).map χ = (A.map v).map ψ :=
    congrArg (fun f : LevelGroupRing O σ q ℓ M →+* D ↦ (A.map v).map f) hχ
  have ha : χ (ev a) = ψ (v a) := DFunLike.congr_fun hχ (v a)
  rw [he, hm, ha, ← Module.length_eq_of_surjective (S := O') Ideal.Quotient.mk_surjective]
  exact isLeast_length_finiteLevelPoint A e x hx

open scoped Classical in
/-- A single matrix over the finite-level group ring computes the integral Selmer length at every
admissible DVR point. The quotient is formed over `O' / ℓ ^ M` and its length is taken over `O'`. -/
theorem exists_groupRing_matrix_length_selmerAtPoint
    {E O n σ : Type} [Field E] [EmbeddedNumberField E] [CommRing O] [Fintype n] [DecidableEq n]
    [Fintype σ] {q ℓ M : ℕ} [NeZero q] [NeZero ℓ]
    {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {ρ : Gal(Ω/E) →* Matrix n n O}
    (hh : ∀ j, IsLocallyConstant (h j)) (hρ : IsLocallyConstant (reduceModPow ℓ M ρ))
    {S : Set (FinPlace E)} (hS : S.Finite) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (LevelGroupRing O σ q ℓ M)),
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (x : σ → O')
        (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ q = 1),
        let D := QuotSpan (ℓ ^ M : O')
        let ψ := finiteLevelPointMap e x hx
        length O' (selmerAtPoint ℓ M h ρ S L e x) =
          length O' ((k → D) ⧸ rowLattice (A.map ψ) (ℓ ^ M)) := by
  obtain ⟨r, k, _, A, hlen, -⟩ := exists_groupRing_selmerCocycle_presentation hh hρ hS L
  refine ⟨r, k, inferInstance, A.map (finiteLevelPolynomialMap O σ q ℓ M), fun O' _ _ _ e x hx ↦ ?_⟩
  let ev := finiteLevelPolynomialMap O σ q ℓ M
  let ψ := finiteLevelPointMap e x hx
  have ha : ψ (ev (ℓ ^ M : MvPolynomial σ O)) = (ℓ ^ M : QuotSpan (ℓ ^ M : O')) := by simp
  exact ((hlen O' e x).unique (isLeast_length_finiteLevelPoint A e x hx)).trans
    (congrArg (fun a ↦ length O' ((k → QuotSpan (ℓ ^ M : O')) ⧸ rowLattice ((A.map ev).map ψ) a)) ha)

/-- The geometric-sum hypothesis used to release the ties gives the period relation. -/
theorem line_admissible_of_geom_sum {O' σ : Type} [CommRing O'] {q ℓ M : ℕ}
    (a : σ → O') (y : O')
    (hnorm : ∀ α : O', y ∣ α - 1 → (ℓ ^ M : O') ∣ ∑ j ∈ Finset.range q, α ^ j) (v : σ) :
    algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + a v * y) ^ q = 1 := by
  have hd : y ∣ (1 + a v * y) - 1 := by simp
  apply TauCeti.pow_eq_one_of_geom_sum_eq_zero
  simpa using (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (hnorm _ hd)

open scoped Classical in
/-- The reduction of an integral minor of least valuation generates the specialized Fitting ideal. -/
theorem fittingIdeal_row_eq_span_sharp
    {O O' σ r k : Type} [CommRing O] [CommRing O'] [DVR O'] [Fintype σ] [Fintype k]
    {ℓ M q : ℕ} [NeZero q] (A : Matrix r k (MvPolynomial σ O))
    (e : O →+* O') (x : σ → O') (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ q = 1)
    {P : MvPolynomial σ O} (hP : P ∈ maximalMinors A (ℓ ^ M))
    (hdiv : ∀ G ∈ maximalMinors A (ℓ ^ M), eval₂ e x P ∣ eval₂ e x G) :
    let D := QuotSpan (ℓ ^ M : O')
    let ev := finiteLevelPolynomialMap O σ q ℓ M
    let ψ := finiteLevelPointMap e x hx
    TauCeti.fittingIdeal D ((k → D) ⧸ rowLattice ((A.map ev).map ψ) (ℓ ^ M)) 0 =
      Ideal.span {algebraMap O' D (eval₂ e x P)} := by
  intro D ev ψ
  let f := eval₂Hom e x
  have hI : Ideal.map f (Ideal.span (maximalMinors A (ℓ ^ M))) = Ideal.span {f P} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨G, hG, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hdiv G hG)
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem f hP))
  have hzero : (ℓ ^ M : D) = 0 := by
    simpa only [map_pow, map_natCast] using
      (Ideal.Quotient.mk_singleton_self (ℓ ^ M : O'))
  rw [fittingIdeal_zero_quotient_rowLattice, map_matrix_finiteLevelPoint, hzero,
    ← map_span_maximalMinors_finiteLevelPoint e x hx A, Ideal.map_map,
    finiteLevelPointMap_comp_finiteLevelPolynomialMap, ← Ideal.map_map, hI,
    Ideal.map_span, Set.image_singleton]
  rfl

end New.Selmer
