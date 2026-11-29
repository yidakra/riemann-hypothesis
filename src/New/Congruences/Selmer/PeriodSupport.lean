module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Lib.General.Algebra.MatrixKernelAnnihilator
public import New.Congruences.Selmer.OneSystem
public import New.Congruences.Selmer.SelmerData

/-! # Period relations on the polynomial Selmer presentation

Associativity in the cocycle equation forces the character period at each tame generator
to annihilate all cocycle values. Testing the matrix at all coefficient rings detects the same relations
in its row quotient. Hence base change by the finite-level period relations preserves the module.
-/

@[expose] public section

open Matrix MvPolynomial Module
open scoped Classical

noncomputable section
namespace New.Selmer

private theorem smul_mul_eq_of_cocycle {G U V : Type*} [Group G] [AddCommGroup V]
    [Monoid U] [DistribMulAction U V] (F : G → U) (c : G → V)
    (hc : ∀ g h, c (g * h) = c g + F g • c h) (a b t : G) :
    F (a * b) • c t = F a • (F b • c t) := by
  have H : c (a * b) + F (a * b) • c t = c a + F a • (c b + F b • c t) := by
    rw [← hc, mul_assoc, hc a, hc b]
  rw [hc a b, smul_add, ← add_assoc] at H
  exact add_left_cancel H

private theorem universalChar_mul_inv_of_coordinate {G σ O : Type} [Group G] [Fintype σ] [CommRing O]
    {q : ℕ} (hq : 1 < q) (h : σ → G →* Multiplicative (ZMod q)) (v : σ)
    (a : G) (ha : ∀ j, h j a = if j = v then Multiplicative.ofAdd 1 else 1) :
    universalChar (R := O) h a * universalChar h a⁻¹ = (1 + X v) ^ q := by
  classical
  cases q with
  | zero => omega
  | succ p =>
    have : Fact (1 < p + 1) := ⟨hq⟩
    have hw (j : σ) (hj : j ≠ v) : h j a = 1 := by simp [ha, hj]
    have hu : h v a = Multiplicative.ofAdd 1 := by simpa using ha v
    rw [universalChar, universalChar, Finset.prod_eq_single v, Finset.prod_eq_single v]
    · simp [hu, ZMod.val_one, ZMod.val_neg_one, pow_succ']
    all_goals first | (intro j _ hj; simp [hw j hj]) | simp

/-- A group element detecting one coordinate forces its period to kill every cocycle value. -/
theorem period_smul_cocycle_eq_zero {G σ O D n B : Type} [Group G] [Fintype σ] [CommRing O]
    [CommRing D] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module D B]
    {q : ℕ} (hq : 1 < q) (h : σ → G →* Multiplicative (ZMod q))
    (ρ : G →* Matrix n n O) (e : O →+* D) (x : σ → D) (a : G) (v : σ)
    (ha : ∀ j, h j a = if j = v then Multiplicative.ofAdd 1 else 1)
    (c : G → n → B) (hc : ∀ g t, c (g * t) = c g + pointTwist h x e ρ g • c t)
    (t : G) : ((1 + x v) ^ q - 1) • c t = 0 := by
  have H := smul_mul_eq_of_cocycle (pointTwist h x e ρ) c hc a a⁻¹ t
  let f : G →* Matrix n n D := e.mapMatrix.toMonoidHom.comp ρ
  have hw := congrArg (eval x) (universalChar_mul_inv_of_coordinate (O := D) hq h v a ha)
  simp only [map_mul, map_pow, map_add, map_one, eval_X] at hw
  simp only [mul_inv_cancel, pointTwist, universalChar, map_one] at H
  change _ = (_ • f a) • ((_ • f a⁻¹) • c t) at H
  simp only [smul_assoc, smul_comm (f a) (_ : D), ← mul_smul, ← map_mul, mul_inv_cancel,
    map_one, one_smul] at H
  rw [sub_smul, one_smul, sub_eq_zero]
  simpa [← hw, universalChar] using H.symm

/-- The finite-level relations impose the scalar level and the order of each character. -/
def polynomialLevelIdeal (O σ : Type*) [CommRing O] (q ℓ M : ℕ) : Ideal (MvPolynomial σ O) :=
  Ideal.span (insert (ℓ ^ M : MvPolynomial σ O)
    (Set.range (fun j : σ ↦ (1 + X j : MvPolynomial σ O) ^ q - 1)))

section Presentation

variable {E O n ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [Fintype n] [DecidableEq n] {ℓ M N : ℕ} [ThePrime ℓ]
  {S₀ J : Finset (FinPlace E)} {P₀ : FinPlace E} {V : ι → Gal(Ω/E) → Prop}
  {W : Set Gal(Ω/E)} {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
  {ρ : Gal(Ω/E) →* Matrix n n O} {S : Set (FinPlace E)}
  {L : Set (Gal(Ω/E) →₀ Matrix n n O)}

local notation "P" => MvPolynomial J O

variable (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0) {r k : Type}
  [Fintype k] (A : Matrix r k (MvPolynomial J O))
  (hA : ∀ (D : Type) [CommRing D] (e : O →+* D) (x : J → D),
    Nonempty (selmerAtPoint ℓ M (fun j : J ↦ (d j).1.character) ρ S L e x ≃ₗ[D]
      matrixKernel (A.map (eval₂Hom e x)) (QuotSpan (ℓ ^ M : D))))

local notation "Q" => augmentedRowQuotient A (ℓ ^ M)
local notation "I" => polynomialLevelIdeal O J (ℓ ^ N) ℓ M

include hJ hN hA in
private theorem period_smul_solution_eq_zero (v : J) (D : Type) [CommRing D] (f : P →+* D)
    (z : matrixKernel (A.map f) (QuotSpan (f (ℓ ^ M : P)))) :
    f ((1 + X v) ^ (ℓ ^ N) - 1) • z = 0 := by
  revert z
  rw [show f (ℓ ^ M : P) = (ℓ ^ M : D) by simp]
  intro z
  let x (j : J) := f (X j)
  have he : eval₂Hom (f.comp C) x = f := MvPolynomial.ringHom_ext
    (fun c ↦ by simp) (fun j ↦ by simp [x])
  obtain ⟨equiv⟩ := hA D (f.comp C) x
  rw [he] at equiv
  obtain ⟨c, rfl⟩ := equiv.surjective z
  rw [← map_smul, ← equiv.map_zero]
  apply congrArg equiv
  apply Subtype.ext
  funext t
  simp only [map_sub, map_pow, map_add, map_one]
  apply period_smul_cocycle_eq_zero (Nat.one_lt_pow hN (Fact.out : ℓ.Prime).one_lt)
    (fun j : J ↦ (d j).1.character) ρ (f.comp C) x (d v).1.tameGenerator v _ c.val
    (mem_selmerModule_iff.mp c.property).1 t
  intro j
  by_cases hj : j = v <;> simpa [hj] using hJ.character_tameGenerator_eq_ite v.property j j.property

variable [DecidableEq k]
include hJ hN hA

/-- For any presentation of the Selmer kernels at all polynomial points, the level and
character periods annihilate the module presented by its augmented matrix. -/
theorem IsTiedPrimes.levelIdeal_le_annihilator_of_presentation :
    I ≤ Module.annihilator P Q := by
  apply Ideal.span_le.mpr
  rintro p (rfl | ⟨v, rfl⟩)
  · apply mem_annihilator_rowQuotient_of_forall_matrixKernel
    intro D _ f
    apply Module.mem_annihilator.mpr
    intro z
    apply Subtype.ext
    funext i
    exact smul_quot_eq_zero_of_dvd dvd_rfl (z.val i)
  · apply mem_annihilator_rowQuotient_of_forall_matrixKernel
    intro D _ f
    exact Module.mem_annihilator.mpr (period_smul_solution_eq_zero hJ hN A hA v D f)

/-- The canonical map from the polynomial row quotient to its base change modulo the level
and the character periods is bijective. -/
theorem IsTiedPrimes.bijective_period_baseChange_of_presentation :
    Function.Bijective (TensorProduct.mk P (P ⧸ I) Q 1) := by
  have hbot : I • (⊤ : Submodule P Q) = ⊥ := Submodule.le_annihilator_iff.mp <| by
    rw [Submodule.annihilator_top]
    exact hJ.levelIdeal_le_annihilator_of_presentation hN A hA
  let e := (TensorProduct.quotTensorEquivQuotSMul Q I).trans (Submodule.quotEquivOfEqBot _ hbot)
  have he (z : Q) : e.symm z = TensorProduct.mk P (P ⧸ I) Q 1 z := by
    exact TensorProduct.quotTensorEquivQuotSMul_symm_mk I z
  rw [show ⇑(TensorProduct.mk P (P ⧸ I) Q 1) = ⇑e.symm from (funext he).symm]
  exact e.symm.bijective

omit hA in
/-- The matrix for the tied-prime Selmer equations has sharp minors at every DVR point, and
its row quotient maps isomorphically to its base change by the finite-level relations. -/
theorem IsTiedPrimes.exists_period_baseChange_and_sharp_minors
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ (r k : Type) (_ : Fintype k) (_ : DecidableEq k) (A : Matrix r k P),
      Function.Bijective (TensorProduct.mk P (P ⧸ I) (augmentedRowQuotient A (ℓ ^ M)) 1) ∧
      ∀ (D : Type) [CommRing D] [DVR D] [CharZero D] (e : O →+* D) (x : J → D),
        IsLeast ((fun p ↦ IsDiscreteValuationRing.addVal D (eval₂ e x p)) '' maximalMinors A (ℓ ^ M))
          (length D (selmerAtPoint ℓ M (fun j : J ↦ (d j).1.character) ρ S L e x)) := by
  classical
  obtain ⟨r, k, _, A, hA⟩ := exists_matrix_selmerAtPoint_equiv
    (fun j : J ↦ (hJ.isAuxPrimeDataAt j j.property).isLocallyConstant) hρ hS L
  refine ⟨r, k, inferInstance, inferInstance, A,
    hJ.bijective_period_baseChange_of_presentation hN A hA, ?_⟩
  intro D _ _ _ e x
  obtain ⟨u⟩ := hA D e x
  rw [u.length_eq, ← show eval₂Hom e x (ℓ ^ M : P) = ℓ ^ M by simp]
  exact isLeast_length_matrixKernel A (ℓ ^ M) (eval₂Hom e x) (by simp [NeZero.ne])

end Presentation

end New.Selmer
