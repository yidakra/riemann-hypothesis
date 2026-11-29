module

public import New.Congruences.Selmer.TiedLineSpecialization
public import New.Congruences.Selmer.TiedGroupRingClasses

/-! # The Fitting ideal on the Selmer line

Integral polynomials that restrict the tied presentation to the descent line generate the
zeroth Fitting ideal after reduction. Their minimum valuation recovers the length at every
point of the line, including points whose coordinates do not define characters.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open SelmerLine TiedLocal Module IsDiscreteValuationRing TensorProduct
open scoped Classical

variable {E O ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
  {ℓ M N : ℕ} {S₀ J : Finset (FinPlace E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

section PolynomialMap

local notation "B" => QuotSpan (ℓ ^ M : O)
local notation "U" => Polynomial B ⧸ linePeriodIdeal (ℓ ^ N) (erasedSlope (J := J) M P₀ d i)

/-- Taking the polynomial image in the tied group ring agrees with restricting to the integral
line, reducing the coefficients, and then imposing the period equations. -/
theorem TiedLocal.tiedLevelQuotientEquiv_comp_polynomialMap [NeZero (ℓ ^ N)]
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) :
    (tiedLevelQuotientEquiv M i hJ).toRingEquiv.toRingHom.comp
        ((Ideal.Quotient.mk (tiedLevelIdeal M hJ (J.erase P₀) i)).comp
          (finiteLevelPolynomialMap O J (ℓ ^ N) ℓ M)) =
      ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (algebraMap O B))).comp
        (substitute (lineDirection P₀ J d i)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, finiteLevelPolynomialMap, MvPolynomial.eval₂Hom_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substitute, MvPolynomial.aeval_C]
    change (tiedLevelQuotientEquiv M i hJ) (algebraMap B _ (algebraMap O B c)) = _
    rw [AlgEquiv.commutes]
    simp [Polynomial.algebraMap_eq]
    rfl
  · intro j
    simp only [RingHom.comp_apply, finiteLevelPolynomialMap, MvPolynomial.eval₂Hom_X']
    rw [show (tiedLevelQuotientEquiv M i hJ).toRingEquiv.toRingHom
        (Ideal.Quotient.mk _ (PeriodGroupRing.toGroupRing B J (ℓ ^ N) (MvPolynomial.X j))) =
        Ideal.Quotient.mk _ (Polynomial.C (erasedSlope M P₀ d i j) * Polynomial.X) from
        tiedLevelQuotientEquiv_levelX M i hJ j]
    simp [substitute, erasedSlope_eq_lineDirection]

end PolynomialMap

variable [ThePrime ℓ] [PadicIntegerRing O ℓ] {n : Type} [Fintype n] [DecidableEq n]
  {g₀ : Gal(Ω/E)}

/-- A finite module over the one-variable period quotient represents the tied Selmer classes.
Its zeroth Fitting ideal has integral polynomial generators whose minimum valuation gives the
Selmer length at every parameter. At parameters satisfying the period equations, that length
equals the length of the fiber of the same module. -/
theorem SelmerDatum.exists_univariate_module_length_selmerOnLine (T : SelmerDatum ℓ S₀ g₀ O n)
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    let I := J.erase P₀
    let S := LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
    let U := Polynomial (QuotSpan (ℓ ^ M : O)) ⧸
      linePeriodIdeal (ℓ ^ N) (erasedSlope (J := J) M P₀ d i)
    let ψ := (Ideal.Quotient.mk _ : Polynomial (QuotSpan (ℓ ^ M : O)) →+* U).comp
      (Polynomial.mapRingHom (algebraMap O _))
    letI : Algebra S U := (tiedLevelQuotientEquiv M i hJ).toRingEquiv.toRingHom.toAlgebra
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module U P) (_ : Module.Finite U P)
      (G : Set (Polynomial O)),
      TauCeti.fittingIdeal U P 0 = Ideal.map ψ (Ideal.span G) ∧
      (∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (y : O'),
        IsLeast ((fun p : Polynomial O ↦ addVal O' (p.eval₂ f y)) '' G)
          (length O' (selmerOnLine ℓ M T.ρ P₀ J d i f y (unionWithConj T.places J)
            (T.classRelations ∪ tieRelations I d i)))) ∧
      (∀ (B : Type) [AddCommGroup B] [Module U B],
        letI : Module S B := Module.compHom B (algebraMap S U)
        letI : IsScalarTower S U B := IsScalarTower.of_compHom S U B
        Nonempty (T.tiedGroupRingClasses (M := M) hJ I i B ≃ₗ[S] (P →ₗ[U] B))) ∧
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (y : O')
        (hy : ∀ v : J, algebraMap O' (QuotSpan (ℓ ^ M : O'))
          (1 + f (lineDirection P₀ J d i v) * y) ^ (ℓ ^ N) = 1),
        let D := QuotSpan (ℓ ^ M : O')
        letI : Algebra U D := (lineQuotientEval f i y hy).toAlgebra
        Module.length D (D ⊗[U] P) = Module.length O' (selmerOnLine ℓ M T.ρ P₀ J d i f y
          (unionWithConj T.places J) (T.classRelations ∪ tieRelations I d i)) := by
  intro I S U ψ
  let : Algebra S U := (tiedLevelQuotientEquiv M i hJ).toRingEquiv.toRingHom.toAlgebra
  let a := lineDirection P₀ J d i
  obtain ⟨Q, _, _, _, F, hlen, hfit, hclasses, hfibers⟩ :=
    T.exists_tiedGroupRing_selmerClass_fibers hJ (Finset.erase_subset P₀ J) hV
  refine ⟨U ⊗[S] Q, inferInstance, inferInstance, inferInstance, restrictToLine a '' F,
    ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.fittingIdeal_baseChange, hfit, Ideal.map_map]
    have he : (algebraMap S U).comp ((Ideal.Quotient.mk _).comp
        (finiteLevelPolynomialMap O J (ℓ ^ N) ℓ M)) = ψ.comp (substitute a).toRingHom :=
      tiedLevelQuotientEquiv_comp_polynomialMap hJ
    rw [he, ← Ideal.map_map, Ideal.map_span]
    rfl
  · intro O' _ _ _ f y
    have hL : T.classRelations ∪ tieRelations I d i =
        (T.localRelations ∪ tieRelations I d i) ∪ {Finsupp.single T.γ 1} :=
      Set.union_right_comm ..
    rw [Set.image_image, selmerOnLine, hL]
    simpa only [Function.comp_def, eval₂_restrictToLine] using
      hlen O' f (fun v : J ↦ f (a v) * y)
  · intro B _ _
    let : Module S B := Module.compHom B (algebraMap S U)
    let : IsScalarTower S U B := IsScalarTower.of_compHom S U B
    obtain ⟨c⟩ := hclasses B
    exact ⟨c.trans ((LinearMap.liftBaseChangeEquiv (R := S) (M := Q) (N := B) U).restrictScalars S)⟩
  · intro O' _ _ _ f y hy D
    apply (length_lineFiber f hJ i y hy Q).trans
    let x := fun v : J ↦ f (lineDirection P₀ J d i v) * y
    have h := hfibers O' f x hy
      (fun v hv ↦ congrArg (algebraMap O' D) (linePoint_satisfies_ties f hJ i y v hv))
    rw [selmerOnLine, show T.classRelations ∪ tieRelations I d i =
      (T.localRelations ∪ tieRelations I d i) ∪ {Finsupp.single T.γ 1} from Set.union_right_comm _ _ _]
    exact h

end New.Selmer
