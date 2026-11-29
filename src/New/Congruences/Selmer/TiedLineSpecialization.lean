module

public import New.Congruences.Selmer.TiedLineAlgebra
public import New.Congruences.Selmer.TiedPointSpecialization
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Evaluation and scalar extension in the one-variable coordinates of the Selmer line -/

@[expose] public section

noncomputable section

namespace New.Selmer.TiedLocal

open SelmerLine TensorProduct
open scoped Classical

variable {E O O' ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [CommRing O'] {ℓ M N : ℕ} {S₀ J : Finset (FinPlace E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

local notation "B" => QuotSpan (ℓ ^ M : O)
local notation "D" => QuotSpan (ℓ ^ M : O')

/-- The slopes in the coordinate algebra are the reductions of the project's line direction. -/
theorem erasedSlope_eq_lineDirection (i : ι) (v : J) :
    erasedSlope M P₀ d i v = algebraMap O B (lineDirection P₀ J d i v) := by
  by_cases hv : v.val = P₀ <;> simp [erasedSlope, lineDirection, hv]

variable (e : O →+* O') (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (i : ι) (y : O')

local notation "S" => LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ (J.erase P₀) i
local notation "Iᵤ" => linePeriodIdeal (ℓ ^ N) (erasedSlope (J := J) M P₀ d i)
local notation "U" => Polynomial B ⧸ Iᵤ
local notation "ē" => (Ideal.quotientMap _ e (by simp) : B →+* D)
local notation "ȳ" => algebraMap O' D y

/-- Ordinary polynomial evaluation at the reduced parameter descends through all line periods. -/
def lineQuotientEval (hy : ∀ v : J, algebraMap O' D (1 + e (lineDirection P₀ J d i v) * y) ^ (ℓ ^ N) = 1) :
    U →+* D := by
  let f := Polynomial.eval₂RingHom ē ȳ
  refine Ideal.Quotient.lift _ f (fun p hp ↦ ?_)
  suffices h : Iᵤ ≤ RingHom.ker f from h hp
  apply Ideal.span_le.mpr
  rintro _ ⟨v, rfl⟩
  change f ((1 + Polynomial.C (erasedSlope M P₀ d i v) * Polynomial.X) ^ (ℓ ^ N) - 1) = 0
  rw [map_sub, map_pow, map_add, map_mul, map_one, sub_eq_zero]
  simpa only [f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    erasedSlope_eq_lineDirection, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk,
    map_add, map_one, map_mul] using hy v

variable (hy : ∀ v : J, algebraMap O' (QuotSpan (ℓ ^ M : O'))
  (1 + e (lineDirection P₀ J d i v) * y) ^ (ℓ ^ N) = 1)

/-- The descended evaluation computes by `Polynomial.eval₂RingHom` on every representative. -/
@[simp] theorem lineQuotientEval_mk (p : Polynomial B) :
    lineQuotientEval e i y hy (Ideal.Quotient.mk Iᵤ p) = Polynomial.eval₂RingHom ē ȳ p := rfl

variable [NeZero (ℓ ^ N)]

/-- In one-variable coordinates the actual tied specialization evaluates coefficients by the
induced map of level quotients and sends the variable to the reduced parameter. -/
theorem tiedLinePointMap_comp_inverse_mk :
    ((tiedLinePointMap e hJ i y hy).comp
      (tiedLevelQuotientEquiv M i hJ).symm.toRingEquiv.toRingHom).comp (Ideal.Quotient.mk Iᵤ) =
      Polynomial.eval₂RingHom ē ȳ := by
  let z := fun v : J ↦ e (lineDirection P₀ J d i v) * y
  have ht := finiteLevelPointMap_comp_finiteLevelPolynomialMap e z hy
  apply Polynomial.ringHom_ext
  · intro b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Ideal.quotientMap_mk]
    change tiedLinePointMap e hJ i y hy
      ((tiedLevelQuotientEquiv M i hJ).symm (algebraMap B U (algebraMap O B c))) = _
    rw [AlgEquiv.commutes]
    change finiteLevelPointMap e z hy (levelCoefficientMap O J (ℓ ^ N) ℓ M c) =
      algebraMap O' D (e c)
    simpa [finiteLevelPolynomialMap] using DFunLike.congr_fun ht (MvPolynomial.C c)
  · let p : J := ⟨P₀, hJ.first_mem⟩
    have hX : (tiedLevelQuotientEquiv M i hJ).symm (Ideal.Quotient.mk Iᵤ Polynomial.X) =
        Ideal.Quotient.mk _ (levelX O J (ℓ ^ N) ℓ M p) := by
      apply (tiedLevelQuotientEquiv M i hJ).injective
      rw [AlgEquiv.apply_symm_apply, tiedLevelQuotientEquiv_levelX]
      simp [p, erasedSlope]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change tiedLinePointMap e hJ i y hy
      ((tiedLevelQuotientEquiv M i hJ).symm (Ideal.Quotient.mk Iᵤ Polynomial.X)) = ȳ
    rw [hX]
    change finiteLevelPointMap e z hy (levelX O J (ℓ ^ N) ℓ M p) = ȳ
    simpa [finiteLevelPolynomialMap, levelX, z, p, lineDirection] using
      DFunLike.congr_fun ht (MvPolynomial.X p)

/-- The algebra equivalence identifies univariate evaluation with the existing tied point map. -/
theorem lineQuotientEval_comp_equiv :
    (lineQuotientEval e i y hy).comp (tiedLevelQuotientEquiv M i hJ).toRingEquiv.toRingHom =
      tiedLinePointMap e hJ i y hy := by
  apply RingHom.ext
  intro s
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (tiedLevelQuotientEquiv M i hJ s)
  have h := DFunLike.congr_fun (tiedLinePointMap_comp_inverse_mk e hJ i y hy) p
  change tiedLinePointMap e hJ i y hy
    ((tiedLevelQuotientEquiv M i hJ).symm (Ideal.Quotient.mk Iᵤ p)) =
      lineQuotientEval e i y hy (Ideal.Quotient.mk Iᵤ p) at h
  rw [hp, AlgEquiv.symm_apply_apply] at h
  exact h.symm

/-- For every tied module, first extending to its one-variable presentation and then evaluating
gives the same fiber over the target coefficient ring as the actual tied point map. -/
def lineFiberEquiv (Q : Type*) [AddCommGroup Q] [Module S Q] :
    letI : Algebra S U := (tiedLevelQuotientEquiv M i hJ).toRingEquiv.toRingHom.toAlgebra
    letI : Algebra U D := (lineQuotientEval e i y hy).toAlgebra
    letI : Algebra S D := (tiedLinePointMap e hJ i y hy).toAlgebra
    (D ⊗[U] (U ⊗[S] Q)) ≃ₗ[D] (D ⊗[S] Q) := by
  letI : Algebra S U := (tiedLevelQuotientEquiv M i hJ).toRingEquiv.toRingHom.toAlgebra
  letI : Algebra U D := (lineQuotientEval e i y hy).toAlgebra
  letI : Algebra S D := (tiedLinePointMap e hJ i y hy).toAlgebra
  letI : IsScalarTower S U D :=
    IsScalarTower.of_algebraMap_eq' (lineQuotientEval_comp_equiv e hJ i y hy).symm
  exact AlgebraTensorModule.cancelBaseChange S U D D Q

/-- The length of the univariate fiber is the fiber length used by the Selmer line theorem. -/
theorem length_lineFiber (Q : Type*) [AddCommGroup Q] [Module S Q] :
    letI : Algebra S U := (tiedLevelQuotientEquiv M i hJ).toRingEquiv.toRingHom.toAlgebra
    letI : Algebra U D := (lineQuotientEval e i y hy).toAlgebra
    letI : Algebra S D := (tiedLinePointMap e hJ i y hy).toAlgebra
    Module.length D (D ⊗[U] (U ⊗[S] Q)) = Module.length D (D ⊗[S] Q) :=
  (lineFiberEquiv e hJ i y hy Q).length_eq

end New.Selmer.TiedLocal
