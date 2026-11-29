module

import TauCeti.RingTheory.FittingIdeal.BaseChange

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
  groupRingTwist h (reduceModPow ℓ M ρ)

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

section ScalarExtension

open scoped Classical

omit [Fintype σ] in
private theorem level_eq_zero_of_groupRingMap {R : Type} [CommRing R]
    (π : LevelGroupRing O σ q ℓ M →+* R) : (ℓ ^ M : R) = 0 := by
  let D := QuotSpan (ℓ ^ M : O)
  have hz : (ℓ ^ M : D) = 0 := by
    simpa [D, nsmul_eq_mul] using nsmul_quot_eq_zero (a := (ℓ ^ M : O)) dvd_rfl (1 : D)
  simpa only [map_pow, map_natCast, map_zero] using congrArg (π.comp (algebraMap D _)) hz

namespace PeriodGroupRing

/-- Every map from the period group ring is the specialization at the images of the
coordinate roots `1 + X j`, with coefficients mapped by its restriction to constants. -/
theorem eq_twistSpecialization {D R : Type} [CommRing D] [CommRing R] [NeZero q]
    (π : GroupRing D σ q →+* R) :
    let x := fun j ↦ π (toGroupRing D σ q (X j))
    ∃ hx : ∀ j, (1 + x j) ^ q = 1, π = twistSpecialization (π.comp (algebraMap D _)) _ hx := by
  intro x
  have hx (j : σ) : (1 + x j) ^ q = 1 := by
    simpa only [x, map_sub, map_pow, map_add, map_one, map_zero, sub_eq_zero] using
      congrArg π (toGroupRing_period D σ q j)
  refine ⟨hx, MonoidAlgebra.ringHom_ext (M := σ → Multiplicative (ZMod q)) ?_ ?_⟩
  · intro d
    simp only [twistSpecialization, MonoidAlgebra.liftNCRingHom_single, map_one, mul_one]
    rfl
  · intro m
    change π (groupElement D σ q (fun j ↦ (m j).toAdd)) = _
    rw [← toGroupRing_prod D σ q]
    simp only [twistSpecialization, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
      pointChar_apply, Pi.evalMonoidHom_apply, x, map_prod, map_pow, map_add]

end PeriodGroupRing

/-- Evaluation at the images of the group-ring coordinates gives the mapped twist. -/
private theorem pointTwist_groupRingMap [NeZero q] {R : Type} [CommRing R]
    (π : LevelGroupRing O σ q ℓ M →+* R)
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (ρ : Gal(Ω/E) →* Matrix n n O)
    (g : Gal(Ω/E)) :
    let x := fun j ↦ PeriodGroupRing.toGroupRing (QuotSpan (ℓ ^ M : O)) σ q (X j)
    pointTwist h (fun j ↦ π (x j)) (π.comp (levelCoefficientMap O σ q ℓ M)) ρ g =
      π.mapMatrix (finiteLevelTwist ℓ M h ρ g) := by
  intro x
  obtain ⟨hx, hπ⟩ := PeriodGroupRing.eq_twistSpecialization π
  change _ = (groupRingTwist h (reduceModPow ℓ M ρ) g).map π
  conv_rhs => rw [hπ]
  exact (map_groupRingTwist h (reduceModPow ℓ M ρ) (π.comp (algebraMap _ _))
    (.id R) (fun j ↦ π (x j)) hx g).symm

/-- A finite-level group-ring map lying over evaluation at `x` sends the universal
representation to the point twist with coefficients mapped by `f`. -/
theorem map_finiteLevelTwist_of_comp_eq [NeZero q] {O' R : Type} [CommRing O'] [CommRing R]
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (ρ : Gal(Ω/E) →* Matrix n n O)
    {π : LevelGroupRing O σ q ℓ M →+* R} {e : O →+* O'} {f : O' →+* R} {x : σ → O'}
    (hπ : π.comp (finiteLevelPolynomialMap O σ q ℓ M) = f.comp (eval₂Hom e x)) (g : Gal(Ω/E)) :
    (finiteLevelTwist ℓ M h ρ g).map π = (pointTwist h x e ρ g).map f := by
  have he : π.comp (levelCoefficientMap O σ q ℓ M) = f.comp e := by
    ext a
    simpa only [RingHom.comp_apply, finiteLevelPolynomialMap, eval₂Hom_C] using
      DFunLike.congr_fun hπ (C a)
  have hX (j : σ) : π (PeriodGroupRing.toGroupRing (QuotSpan (ℓ ^ M : O)) σ q (X j)) = f (x j) := by
    simpa only [RingHom.comp_apply, finiteLevelPolynomialMap, eval₂Hom_X'] using
      DFunLike.congr_fun hπ (X j)
  rw [← RingHom.mapMatrix_apply, ← pointTwist_groupRingMap, he, funext hX]
  simp [pointTwist, eval_universalChar, Matrix.map_smul', Matrix.map_map]

variable [NeZero ℓ] [NeZero q]
  {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {ρ : Gal(Ω/E) →* Matrix n n O}
  (hh : ∀ j, IsLocallyConstant (h j)) (hρ : IsLocallyConstant (reduceModPow ℓ M ρ))
  {S : Set (FinPlace E)} (hS : S.Finite) (L : Set (Gal(Ω/E) →₀ Matrix n n O))

include hh hρ hS

/-- One polynomial matrix works simultaneously for all DVR points and all maps out of the
finite-level group ring. Its scalar-extended row quotient represents the equations for each
target module, and its maximal minors generate the zeroth Fitting ideal after base change. -/
theorem exists_groupRingMap_selmerCocycle_coordinates :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (MvPolynomial σ O))
      (coord : Gal(Ω/E) → n → k),
      (∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (x : σ → O'),
        IsLeast ((fun P ↦ addVal O' (eval₂ f x P)) '' maximalMinors A (ℓ ^ M))
          (length O' (selmerAtPoint ℓ M h ρ S L f x))) ∧
      ∀ (R : Type) [CommRing R] (π : LevelGroupRing O σ q ℓ M →+* R),
        let ev := π.comp (finiteLevelPolynomialMap O σ q ℓ M)
        letI := ev.toAlgebra
        let Q := R ⊗[MvPolynomial σ O] ((k → MvPolynomial σ O) ⧸ rowLattice A (ℓ ^ M))
        let e := π.comp (levelCoefficientMap O σ q ℓ M)
        let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h ρ)
        Module.Finite R Q ∧
        TauCeti.fittingIdeal R Q 0 = Ideal.map ev (Ideal.span (maximalMinors A (ℓ ^ M))) ∧
        ∀ (B : Type) [AddCommGroup B] [Module R B],
          ∃ u : selmerModule τ S (mapRel e '' L) B ≃ₗ[R] (Q →ₗ[R] B), ∀ p g j,
            (u.symm p).val g j = p (1 ⊗ₜ[MvPolynomial σ O]
              (rowLattice A (ℓ ^ M)).mkQ (Pi.single (coord g j) 1)) := by
  classical
  obtain ⟨r, k, _, A, coord, hA⟩ := exists_matrix_pointTwist_coordinates hh hρ hS L
  refine ⟨r, k, inferInstance, A, coord, ?_, ?_⟩
  · intro O' _ _ _ f x
    obtain ⟨u, -⟩ := hA O' f x _ (nsmul_quot_eq_zero (a := (ℓ ^ M : O')) dvd_rfl)
    have hlen : length O' (selmerAtPoint ℓ M h ρ S L f x) = _ := u.length_eq
    rw [hlen, ← show eval₂Hom f x (ℓ ^ M : MvPolynomial σ O) = ℓ ^ M by simp]
    exact isLeast_length_matrixKernel A (ℓ ^ M) (eval₂Hom f x) (by simp [NeZero.ne])
  · intro R _ π ev
    let _ := ev.toAlgebra
    intro Q e τ
    refine ⟨inferInstance, ?_, ?_⟩
    · exact (TauCeti.fittingIdeal_baseChange (S := R)
        (M := (k → MvPolynomial σ O) ⧸ rowLattice A (ℓ ^ M)) 0).trans
        (congrArg (Ideal.map ev) (fittingIdeal_zero_quotient_rowLattice A (ℓ ^ M)))
    intro B _ _
    let x (j : σ) := π (PeriodGroupRing.toGroupRing (QuotSpan (ℓ ^ M : O)) σ q (X j))
    have heval : ev = eval₂Hom e x := comp_eval₂Hom _ _ π
    have hlevel := level_eq_zero_of_groupRingMap π
    have hu := hA R e x B
      (fun b ↦ by rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, hlevel, zero_smul])
    have hτ : pointTwist h x e ρ = τ := funext (pointTwist_groupRingMap π h ρ)
    rw [hτ, ← heval] at hu
    obtain ⟨u, hu⟩ := hu
    let v := matrixKernelEquivHomRowLattice (A.map ev) (ev (ℓ ^ M)) B
      (fun b ↦ by simp [hlevel])
    let w := quotientRowLatticeBaseChange R A (ℓ ^ M)
    let t : (_ →ₗ[R] B) ≃ₗ[R] (Q →ₗ[R] B) := w.symm.arrowCongr (LinearEquiv.refl R B)
    refine ⟨(u.trans v).trans t, fun p g j ↦ ?_⟩
    change (u.symm (v.symm (t.symm p))).val g j = _
    rw [hu, show (v.symm (t.symm p)).val (coord g j) = t.symm p
        ((rowLattice (A.map ev) (ev (ℓ ^ M))).mkQ (Pi.single (coord g j) 1)) from
      Submodule.coe_orthogonalPiEquiv_symm_apply _ _ _]
    change p (w.symm _) = p _
    apply congrArg p
    apply w.injective
    rw [w.apply_symm_apply, quotientRowLatticeBaseChange_tmul_mk]
    congr 1
    ext l
    simp [Pi.single_apply]

/-- Forget the evaluation formula on the polynomial row generators. -/
theorem exists_groupRingMap_selmerCocycle_presentation :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (MvPolynomial σ O)),
      (∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (x : σ → O'),
        IsLeast ((fun P ↦ addVal O' (eval₂ f x P)) '' maximalMinors A (ℓ ^ M))
          (length O' (selmerAtPoint ℓ M h ρ S L f x))) ∧
      ∀ (R : Type) [CommRing R] (π : LevelGroupRing O σ q ℓ M →+* R),
        let ev := π.comp (finiteLevelPolynomialMap O σ q ℓ M)
        letI := ev.toAlgebra
        let Q := R ⊗[MvPolynomial σ O] ((k → MvPolynomial σ O) ⧸ rowLattice A (ℓ ^ M))
        let e := π.comp (levelCoefficientMap O σ q ℓ M)
        let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h ρ)
        Module.Finite R Q ∧
        TauCeti.fittingIdeal R Q 0 = Ideal.map ev (Ideal.span (maximalMinors A (ℓ ^ M))) ∧
        ∀ (B : Type) [AddCommGroup B] [Module R B],
          Nonempty (selmerModule τ S (mapRel e '' L) B ≃ₗ[R] (Q →ₗ[R] B)) := by
  obtain ⟨r, k, hk, A, _, hlen, hmap⟩ := exists_groupRingMap_selmerCocycle_coordinates hh hρ hS L
  refine ⟨r, k, hk, A, hlen, fun R _ π ↦ ?_⟩
  obtain ⟨hfin, hfit, hHom⟩ := hmap R π
  exact ⟨hfin, hfit, fun B _ _ ↦ (hHom B).elim (fun u _ ↦ ⟨u⟩)⟩

end ScalarExtension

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
  obtain ⟨r, k, _, A, hlen, hmap⟩ := exists_groupRingMap_selmerCocycle_presentation hh hρ hS L
  exact ⟨r, k, inferInstance, A, hlen, (hmap _ (RingHom.id _)).2⟩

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
