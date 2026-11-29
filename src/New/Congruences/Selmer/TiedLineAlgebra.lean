module

public import New.Congruences.Selmer.TiedGroupRing
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # The coordinate algebra of a normalized line in the finite period group ring -/

@[expose] public section

noncomputable section

namespace New.Selmer.SelmerLine

variable {D σ : Type*} [CommRing D] (j₀ : σ) (a : σ → D)

/-- Impose the linear ties on a family of coordinates in a coefficient algebra. -/
def tieIdeal {A : Type*} [CommRing A] [Algebra D A] (x : σ → A) : Ideal A :=
  Ideal.span (Set.range fun j ↦ x j - algebraMap D A (a j) * x j₀)

theorem mk_coordinate {A : Type*} [CommRing A] [Algebra D A] (x : σ → A) (j : σ) :
    Ideal.Quotient.mk (tieIdeal j₀ a x) (x j) =
      algebraMap D _ (a j) * Ideal.Quotient.mk (tieIdeal j₀ a x) (x j₀) := by
  have h : x j - algebraMap D A (a j) * x j₀ ∈ tieIdeal j₀ a x :=
    Ideal.subset_span ⟨j, rfl⟩
  simpa only [map_sub, map_mul, Ideal.Quotient.mk_algebraMap, sub_eq_zero] using
    Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- Substitution of the line coordinates into a multivariate polynomial. -/
def substitute (a : σ → D) : MvPolynomial σ D →ₐ[D] Polynomial D :=
  MvPolynomial.aeval fun j ↦ Polynomial.C (a j) * Polynomial.X

@[simp] theorem substitute_X (j : σ) :
    substitute a (MvPolynomial.X j) = Polynomial.C (a j) * Polynomial.X :=
  MvPolynomial.aeval_X _ _

/-- Eliminating the linear ties sends the distinguished coordinate to the variable. -/
def polynomialEquiv (ha : a j₀ = 1) :
    (MvPolynomial σ D ⧸ tieIdeal j₀ a MvPolynomial.X) ≃ₐ[D] Polynomial D := by
  let I := tieIdeal j₀ a (MvPolynomial.X (R := D))
  have hI : I ≤ RingHom.ker (substitute a).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change substitute a (_ - _ * _) = 0
    simp [ha, Polynomial.algebraMap_eq]
  let f := Ideal.Quotient.liftₐ I (substitute a) fun _ h ↦ hI h
  let g : Polynomial D →ₐ[D] MvPolynomial σ D ⧸ I := Polynomial.aeval (Ideal.Quotient.mk I (MvPolynomial.X j₀))
  apply AlgEquiv.ofAlgHom f g
  · apply Polynomial.algHom_ext
    change f (g Polynomial.X) = Polynomial.X
    rw [show g Polynomial.X = Ideal.Quotient.mk I (MvPolynomial.X j₀) from Polynomial.aeval_X _]
    change substitute a (MvPolynomial.X j₀) = Polynomial.X
    simp [ha]
  · apply Ideal.Quotient.algHom_ext D
    apply MvPolynomial.algHom_ext
    intro j
    change g (substitute a (MvPolynomial.X j)) = Ideal.Quotient.mk I (MvPolynomial.X j)
    simpa [g] using (mk_coordinate j₀ a MvPolynomial.X j).symm

@[simp] theorem polynomialEquiv_mk (ha : a j₀ = 1) (p : MvPolynomial σ D) :
    polynomialEquiv j₀ a ha (Ideal.Quotient.mk _ p) = substitute a p := rfl

/-- With additional relations `K`, their substitutions generate the remaining ideal. -/
def polynomialQuotientEquiv (ha : a j₀ = 1) (K : Ideal (MvPolynomial σ D)) :
    (MvPolynomial σ D ⧸ K ⊔ tieIdeal j₀ a MvPolynomial.X) ≃ₐ[D]
      Polynomial D ⧸ K.map (substitute a).toRingHom := by
  let I := tieIdeal j₀ a (MvPolynomial.X (R := D))
  let e := polynomialEquiv j₀ a ha
  refine (Ideal.quotientEquivAlgOfEq D (sup_comm K I)).trans <|
    (DoubleQuot.quotQuotEquivQuotSupₐ D I K).symm.trans <|
    Ideal.quotientEquivAlg _ _ e ?_
  have h : e.toAlgHom.comp (Ideal.Quotient.mkₐ D I) = substitute a := AlgHom.ext fun _ ↦ rfl
  change K.map (substitute a) = (K.map (Ideal.Quotient.mkₐ D I)).map e.toAlgHom
  rw [Ideal.map_mapₐ, h]

@[simp] theorem polynomialQuotientEquiv_mk (ha : a j₀ = 1) (K : Ideal (MvPolynomial σ D))
    (p : MvPolynomial σ D) :
    polynomialQuotientEquiv j₀ a ha K (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (substitute a p) := rfl

/-- The univariate periods for all coordinates, including the distinguished one. -/
def linePeriodIdeal (q : ℕ) (a : σ → D) : Ideal (Polynomial D) :=
  Ideal.span (Set.range fun j ↦ (1 + Polynomial.C (a j) * Polynomial.X) ^ q - 1)

theorem map_periodIdeal (q : ℕ) :
    (PeriodGroupRing.periodIdeal D σ q).map (substitute a).toRingHom = linePeriodIdeal q a := by
  simp [PeriodGroupRing.periodIdeal, linePeriodIdeal, Ideal.map_span, ← Set.range_comp,
    Function.comp_def]

open PeriodGroupRing

/-- The ties in the actual group ring use the shifted group coordinates. -/
abbrev groupTieIdeal (q : ℕ) : Ideal (GroupRing D σ q) :=
  tieIdeal j₀ a fun j ↦ toGroupRing D σ q (MvPolynomial.X j)

section GroupRing

variable (q : ℕ)

theorem map_tieIdeal :
    (tieIdeal j₀ a MvPolynomial.X).map (toGroupRing D σ q).toRingHom = groupTieIdeal j₀ a q := by
  simp [groupTieIdeal, tieIdeal, Ideal.map_span, ← Set.range_comp, Function.comp_def]

variable [Finite σ] [NeZero q]

/-- Present the tied group ring by imposing both families of relations on polynomials. -/
def polynomialToTiedGroupRing :
    (MvPolynomial σ D ⧸ periodIdeal D σ q ⊔ tieIdeal j₀ a MvPolynomial.X) ≃ₐ[D]
      GroupRing D σ q ⧸ groupTieIdeal j₀ a q := by
  letI := Fintype.ofFinite σ
  let K := periodIdeal D σ q
  let I := tieIdeal j₀ a (MvPolynomial.X (R := D))
  let e := quotientEquivGroupRing D σ q
  refine (DoubleQuot.quotQuotEquivQuotSupₐ D K I).symm.trans <|
    Ideal.quotientEquivAlg _ _ e ?_
  have h : e.toAlgHom.comp (Ideal.Quotient.mkₐ D K) = toGroupRing D σ q := AlgHom.ext fun _ ↦ rfl
  change groupTieIdeal j₀ a q = (I.map (Ideal.Quotient.mkₐ D K)).map e.toAlgHom
  rw [Ideal.map_mapₐ, h]
  exact (map_tieIdeal j₀ a q).symm

/-- The coordinate algebra of the normalized line in the finite period group ring. -/
def groupRingEquiv (ha : a j₀ = 1) :
    (GroupRing D σ q ⧸ groupTieIdeal j₀ a q) ≃ₐ[D] Polynomial D ⧸ linePeriodIdeal q a :=
  (polynomialToTiedGroupRing j₀ a q).symm.trans <|
    (polynomialQuotientEquiv j₀ a ha (periodIdeal D σ q)).trans <|
    Ideal.quotientEquivAlgOfEq D (map_periodIdeal a q)

/-- On every polynomial representative the isomorphism is substitution. -/
theorem groupRingEquiv_mk (ha : a j₀ = 1) (p : MvPolynomial σ D) :
    groupRingEquiv j₀ a q ha (Ideal.Quotient.mk _ (toGroupRing D σ q p)) =
      Ideal.Quotient.mk _ (substitute a p) := by
  have h : polynomialToTiedGroupRing j₀ a q (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (toGroupRing D σ q p) := rfl
  rw [← h]
  simp only [groupRingEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    polynomialQuotientEquiv_mk, Ideal.quotientEquivAlgOfEq_mk]

/-- The inverse identifies the univariate parameter with the distinguished coordinate. -/
theorem groupRingEquiv_symm_X (ha : a j₀ = 1) :
    (groupRingEquiv j₀ a q ha).symm (Ideal.Quotient.mk _ Polynomial.X) =
      Ideal.Quotient.mk _ (toGroupRing D σ q (MvPolynomial.X j₀)) := by
  apply (groupRingEquiv j₀ a q ha).injective
  rw [AlgEquiv.apply_symm_apply, groupRingEquiv_mk]
  simp [ha]

end GroupRing

end New.Selmer.SelmerLine

namespace New.Selmer

/-- The restriction of a polynomial to the line `X_j = a_j Y`. -/
def restrictToLine {O σ : Type} [CommRing O] (a : σ → O) (P : MvPolynomial σ O) : Polynomial O :=
  SelmerLine.substitute a P

/-- The value at `y` of the restriction of `P` to the line `X_j = a_j Y` is the value of `P` at the
point `(a_j y)_j`, with coefficients mapped by `e`. -/
lemma eval₂_restrictToLine {O O' σ : Type} [CommRing O] [CommRing O'] (a : σ → O)
    (P : MvPolynomial σ O) (e : O →+* O') (y : O') :
    (restrictToLine a P).eval₂ e y = P.eval₂ e fun j : σ ↦ e (a j) * y := by
  induction P using MvPolynomial.induction_on <;> simp_all [restrictToLine, SelmerLine.substitute]

end New.Selmer

namespace New.Selmer.TiedLocal

open SelmerLine
open scoped Classical

variable {E O ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
  {ℓ N : ℕ} {S₀ J : Finset (FinPlace E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} (M : ℕ) (i : ι)

/-- The omitted tie gives the line parameter slope one. All other slopes reduce modulo the level. -/
def erasedSlope (P₀ : FinPlace E) (d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O))
    (i : ι) (v : J) : QuotSpan (ℓ ^ M : O) :=
  if v.val = P₀ then 1 else algebraMap O _ ((d v).2 i)

/-- Including the tautological tie at the normalized coordinate gives exactly the public ideal
for `J.erase P₀`. -/
theorem tiedLevelIdeal_erase_eq (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) :
    tiedLevelIdeal M hJ (J.erase P₀) i =
      groupTieIdeal (⟨P₀, hJ.first_mem⟩ : J) (erasedSlope M P₀ d i) (ℓ ^ N) := by
  let p : J := ⟨P₀, hJ.first_mem⟩
  let x := levelX O J (ℓ ^ N) ℓ M
  let e := levelCoefficientMap O J (ℓ ^ N) ℓ M
  let a := erasedSlope (J := J) M P₀ d i
  change Ideal.span ((fun v : J ↦ x v - e ((d v).2 i) * x p) '' {v | v.val ∈ J.erase P₀}) =
    tieIdeal p a x
  have coeff (v : J) (hv : v.val ≠ P₀) :
      algebraMap (QuotSpan (ℓ ^ M : O)) _ (a v) = e ((d v).2 i) := by
    simp [a, erasedSlope, hv, e, levelCoefficientMap]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [← coeff v (Finset.mem_erase.mp hv).1]
    exact Ideal.subset_span ⟨v, rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, rfl⟩
    dsimp only
    by_cases hv : v.val = P₀
    · have heq : v = p := Subtype.ext hv
      subst v
      rw [show a p = 1 by simp [a, erasedSlope, p], map_one, one_mul, sub_self]
      exact Ideal.zero_mem _
    · rw [coeff v hv]
      exact Ideal.subset_span ⟨v, Finset.mem_erase.mpr ⟨hv, v.property⟩, rfl⟩

/-- The one-variable presentation of the public quotient with the distinguished prime erased. -/
def tiedLevelQuotientEquiv [NeZero (ℓ ^ N)] (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) :
    (LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ (J.erase P₀) i) ≃ₐ[QuotSpan (ℓ ^ M : O)]
      Polynomial (QuotSpan (ℓ ^ M : O)) ⧸ linePeriodIdeal (ℓ ^ N) (erasedSlope (J := J) M P₀ d i) :=
  (Ideal.quotientEquivAlgOfEq _ (tiedLevelIdeal_erase_eq M i hJ)).trans <|
    groupRingEquiv _ _ _ (by simp [erasedSlope])

/-- The class of each public `levelX` is its normalized slope times the parameter. -/
theorem tiedLevelQuotientEquiv_levelX [NeZero (ℓ ^ N)] (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (v : J) :
    tiedLevelQuotientEquiv M i hJ (Ideal.Quotient.mk _ (levelX O J (ℓ ^ N) ℓ M v)) =
      Ideal.Quotient.mk _ (Polynomial.C (erasedSlope M P₀ d i v) * Polynomial.X) := by
  unfold tiedLevelQuotientEquiv levelX
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, groupRingEquiv_mk, substitute_X]

end New.Selmer.TiedLocal
