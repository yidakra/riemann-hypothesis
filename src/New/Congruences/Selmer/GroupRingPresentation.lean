module

public import New.Congruences.Selmer.OneSystem
public import New.Congruences.Selmer.MatrixSelmerClasses
public import New.Congruences.Selmer.RowPresentation
public import New.Congruences.Selmer.PeriodGroupRing

/-!
# Finite-level group-ring presentations for Selmer cocycles and classes

Over the group ring of the joint character group with coefficients modulo `ℓ ^ M`, the twist is a
representation. The polynomial row quotient extends to a module over this ring. Its zeroth Fitting
ideal is the image of the polynomial minors that give the Selmer lengths at all points. For local
conditions containing the coboundaries, normalization at a scalar element identifies the resulting
Hom module with the image in continuous first cohomology.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open Matrix Submodule

variable {E O n σ : Type} [Field E] [EmbeddedNumberField E] [CommRing O]
  [Fintype n] [DecidableEq n] [Fintype σ] {q ℓ M : ℕ}

/-- The group ring of the joint twist group with coefficients modulo the level. -/
abbrev LevelGroupRing (O σ : Type) [CommRing O] (q ℓ M : ℕ) :=
  PeriodGroupRing.GroupRing (QuotSpan (ℓ ^ M : O)) σ q

/-- Reduce constants modulo the level and include them in the group ring. -/
def levelCoefficientMap (O σ : Type) [CommRing O] (q ℓ M : ℕ) : O →+* LevelGroupRing O σ q ℓ M :=
  (algebraMap (QuotSpan (ℓ ^ M : O)) _).comp (algebraMap O _)

/-- Impose the level on the coefficients and the periods on the polynomial variables. -/
def finiteLevelPolynomialMap (O σ : Type) [CommRing O] (q ℓ M : ℕ) :
    MvPolynomial σ O →+* LevelGroupRing O σ q ℓ M :=
  MvPolynomial.eval₂Hom (levelCoefficientMap O σ q ℓ M)
    fun j ↦ PeriodGroupRing.toGroupRing (QuotSpan (ℓ ^ M : O)) σ q (MvPolynomial.X j)

/-- Reduce the representation modulo the level and multiply by the group-ring basis element
of the joint character. -/
def finiteLevelTwist (ℓ M : ℕ) (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q))
    (ρ : Gal(Ω/E) →* Matrix n n O) : Gal(Ω/E) →* Matrix n n (LevelGroupRing O σ q ℓ M) :=
  twistRep (algebraMap (QuotSpan (ℓ ^ M : O)) _)
    ((MonoidAlgebra.of _ _).comp (MonoidHom.pi h)) (reduceModPow ℓ M ρ)

omit [Fintype σ] in
/-- If all joint character coordinates are trivial at a Galois element, the finite-level
twist at that element is the original matrix with its coefficients mapped to the group ring. -/
theorem finiteLevelTwist_eq_map_of_char_eq_one (ρ : Gal(Ω/E) →* Matrix n n O)
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (g : Gal(Ω/E)) (hg : ∀ j, h j g = 1) :
    finiteLevelTwist ℓ M h ρ g = (levelCoefficientMap O σ q ℓ M).mapMatrix (ρ g) := by
  let t : Multiplicative (σ → ZMod q) := Multiplicative.ofAdd fun j ↦ (h j g).toAdd
  have hjoint : t = 1 := funext hg
  change MonoidAlgebra.of (QuotSpan (ℓ ^ M : O)) (Multiplicative (σ → ZMod q))
    t • (reduceModPow ℓ M ρ g).map (algebraMap _ (LevelGroupRing O σ q ℓ M)) = _
  rw [hjoint, map_one, one_smul]
  rfl

open MvPolynomial IsDiscreteValuationRing Module TensorProduct

/-- At finite level the matrix of the twist is locally constant. -/
theorem isLocallyConstant_finiteLevelTwist
    {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {ρ : Gal(Ω/E) →* Matrix n n O}
    (hh : ∀ j, IsLocallyConstant (h j)) (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) :
    IsLocallyConstant (finiteLevelTwist ℓ M h ρ) := by
  let ψ := LocallyConstant.unflip (fun j ↦ ⟨h j, hh j⟩)
  exact (ψ.isLocallyConstant.prodMk hρ).comp fun p ↦
    (MonoidAlgebra.of (QuotSpan (ℓ ^ M : O)) _) (Multiplicative.ofAdd fun j ↦ (p.1 j).toAdd) •
      p.2.map (algebraMap _ (LevelGroupRing O σ q ℓ M))

/-- The polynomial character evaluates to the group-ring basis element of the joint character. -/
theorem PeriodGroupRing.toGroupRing_universalChar {G D : Type} [Monoid G] [CommRing D]
    [NeZero q] (h : σ → G →* Multiplicative (ZMod q)) (g : G) :
    PeriodGroupRing.toGroupRing D σ q (universalChar (R := D) h g) =
      PeriodGroupRing.groupElement D σ q (fun j ↦ (h j g).toAdd) :=
  PeriodGroupRing.toGroupRing_prod D σ q _

open scoped Classical in
/-- The same polynomial matrix controls the Selmer lengths at all points and, at the group-ring
parameters, presents a module whose maps to `B` give the twisted cocycles with coefficients in
`B`. The polynomial minors are taken before reduction modulo the level. -/
theorem exists_groupRing_selmerCocycle_presentation [NeZero ℓ] [NeZero q]
    {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {ρ : Gal(Ω/E) →* Matrix n n O}
    (hh : ∀ j, IsLocallyConstant (h j)) (hρ : IsLocallyConstant (reduceModPow ℓ M ρ))
    {S : Set (FinPlace E)} (hS : S.Finite) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    let R := LevelGroupRing O σ q ℓ M
    let e := levelCoefficientMap O σ q ℓ M
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (MvPolynomial σ O)),
      (∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (x : σ → O'),
        IsLeast ((fun P : MvPolynomial σ O ↦ addVal O' (eval₂ f x P)) '' maximalMinors A (ℓ ^ M))
          (length O' (selmerAtPoint ℓ M h ρ S L f x))) ∧
      let ev := finiteLevelPolynomialMap O σ q ℓ M
      letI := ev.toAlgebra
      let Q := R ⊗[MvPolynomial σ O] ((k → MvPolynomial σ O) ⧸ rowLattice A (ℓ ^ M))
      TauCeti.fittingIdeal R Q 0 = Ideal.map ev (Ideal.span (maximalMinors A (ℓ ^ M))) ∧
      ∀ (B : Type) [AddCommGroup B] [Module R B],
        Nonempty (selmerModule (finiteLevelTwist ℓ M h ρ) S (mapRel e '' L) B ≃ₗ[R] (Q →ₗ[R] B)) := by
  classical
  intro R e
  obtain ⟨r, k, _, A, hA⟩ := exists_matrix_pointTwist_equiv hh hρ hS L
  refine ⟨r, k, inferInstance, A, ?_, ?_⟩
  · intro O' _ _ _ f x
    obtain ⟨u⟩ := hA O' f x _ (nsmul_quot_eq_zero (a := (ℓ ^ M : O')) dvd_rfl)
    have hlen : length O' (selmerAtPoint ℓ M h ρ S L f x) = _ := u.length_eq
    rw [hlen, ← show eval₂Hom f x (ℓ ^ M : MvPolynomial σ O) = ℓ ^ M by simp]
    exact isLeast_length_matrixKernel A (ℓ ^ M) (eval₂Hom f x) (by simp [NeZero.ne])
  · intro ev
    let _ := ev.toAlgebra
    intro Q
    let uQ := quotientRowLatticeBaseChange R A (ℓ ^ M)
    refine ⟨?_, ?_⟩
    · rw [TauCeti.fittingIdeal_congr uQ, fittingIdeal_zero_quotient_rowLattice,
        Ideal.map_span, image_maximalMinors]
      rfl
    intro B _ _
    let Xᵣ (j : σ) := PeriodGroupRing.toGroupRing (QuotSpan (ℓ ^ M : O)) σ q (X j)
    have hlevel : (ℓ ^ M : R) = 0 := by
      have hzero : (ℓ ^ M : QuotSpan (ℓ ^ M : O)) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(ℓ ^ M : O)})) ℓ, ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      simpa using congrArg (algebraMap (QuotSpan (ℓ ^ M : O)) R) hzero
    obtain ⟨u⟩ := hA R e Xᵣ B
      (fun b ↦ by rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, hlevel, zero_smul])
    have hτ (g : Gal(Ω/E)) : pointTwist h Xᵣ e ρ g = finiteLevelTwist ℓ M h ρ g := by
      rw [pointTwist, eval_universalChar]
      have hchar := PeriodGroupRing.toGroupRing_universalChar (D := QuotSpan (ℓ ^ M : O)) h g
      simp only [universalChar, map_prod, map_pow, map_add, map_one] at hchar
      rw [show (∏ j, (1 + Xᵣ j) ^ (h j g).toAdd.val) = _ from hchar]
      rfl
    rw [← funext hτ]
    let v := matrixKernelEquivHomRowLattice (A.map ev) (ev (ℓ ^ M)) B
      (fun b ↦ by simp [ev, hlevel])
    exact ⟨(u.trans v).trans (uQ.symm.arrowCongr (LinearEquiv.refl R B))⟩

/-- With a scalar normalizing element and coboundary-stable local conditions, maps from one
finitely generated group-ring module recover the Selmer classes in continuous H¹. Its zeroth Fitting ideal
is the image of the same polynomial minors that give the normalized lengths at every point. -/
theorem exists_groupRing_selmerClass_presentation [NeZero ℓ] [NeZero q]
    {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {ρ : Gal(Ω/E) →* Matrix n n O}
    (hh : ∀ j, IsLocallyConstant (h j)) (hρ : IsLocallyConstant (reduceModPow ℓ M ρ))
    {S : Set (FinPlace E)} (hS : S.Finite) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
    {γ : Gal(Ω/E)} {c : O} (hchar : ∀ j, h j γ = 1)
    (hγ : ρ γ = c • 1) (hc : IsUnit (c - 1)) :
    let R := LevelGroupRing O σ q ℓ M
    let τ := finiteLevelTwist ℓ M h ρ
    let hτ := isLocallyConstant_finiteLevelTwist hh hρ
    let Lᵣ := mapRel (levelCoefficientMap O σ q ℓ M) '' L
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
      (F : Set (MvPolynomial σ O)),
      (∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (x : σ → O'),
        IsLeast ((fun P ↦ addVal O' (eval₂ f x P)) '' F)
          (length O' (selmerAtPoint ℓ M h ρ S (L ∪ {Finsupp.single γ 1}) f x))) ∧
      TauCeti.fittingIdeal R Q 0 = Ideal.map (finiteLevelPolynomialMap O σ q ℓ M) (Ideal.span F) ∧
      ∀ (B : Type) [AddCommGroup B] [Module R B],
        letI : TopologicalSpace (n → B) := ⊥
        letI : DiscreteTopology (n → B) := ⟨rfl⟩
        let D := matrixDiscreteModule τ hτ B
        let W := matrixSelmerCocycles τ hτ B S Lᵣ
        B1 D.ρ ≤ W → Nonempty (W.map D.π₁ ≃ₗ[R] (Q →ₗ[R] B)) := by
  classical
  intro R τ hτ Lᵣ
  let ev := finiteLevelPolynomialMap O σ q ℓ M
  let _ := ev.toAlgebra
  obtain ⟨r, k, _, A, hlen, hfit, hHom⟩ :=
    exists_groupRing_selmerCocycle_presentation hh hρ hS (L ∪ {Finsupp.single γ 1})
  let Q := R ⊗[MvPolynomial σ O] ((k → MvPolynomial σ O) ⧸ rowLattice A (ℓ ^ M))
  refine ⟨Q, inferInstance, inferInstance, inferInstance, _, hlen, hfit, ?_⟩
  intro B _ _ D W hW
  obtain ⟨u⟩ := hHom B
  have hrels : mapRel (levelCoefficientMap O σ q ℓ M) '' (L ∪ {Finsupp.single γ 1}) =
      Lᵣ ∪ {Finsupp.single γ 1} := by simp [Lᵣ, mapRel_single]
  rw [hrels] at u
  let e := levelCoefficientMap O σ q ℓ M
  have hscalar : τ γ = e c • 1 := by
    change finiteLevelTwist ℓ M h ρ γ = _
    rw [finiteLevelTwist_eq_map_of_char_eq_one ρ h γ hchar, hγ]
    simp [e, RingHom.mapMatrix_apply, Matrix.map_smul']
  have hunit : IsUnit (e c - 1) := by simpa using hc.map e
  exact ⟨(matrixSelmerEquivClasses τ hτ B S Lᵣ hscalar hunit hW).symm.trans u⟩

end New.Selmer
