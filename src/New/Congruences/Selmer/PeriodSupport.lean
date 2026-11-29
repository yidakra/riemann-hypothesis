module

public import New.Congruences.Selmer.OneSystem
public import New.Congruences.Selmer.RowPresentation
public import New.Congruences.Selmer.PeriodGroupRing
public import New.Congruences.Selmer.SelmerData
import Lib.ClassField.GaloisCohomology.TameSelmerCocycles

/-! # Period relations on the polynomial Selmer presentation

Associativity in the cocycle equation forces the character period at each tame generator
to annihilate all cocycle values. Evaluating at the identity endomorphism of the row quotient
shows that these period relations already annihilate the polynomial presentation.
-/

@[expose] public section

open Matrix MvPolynomial Module
open scoped Classical

noncomputable section
namespace New.Selmer.PeriodSupport

private theorem action_comp_on_value {G U V : Type*} [Group G] [AddCommGroup V]
    [Monoid U] [DistribMulAction U V] (F : G → U) (c : G → V)
    (hc : ∀ g h, c (g * h) = c g + F g • c h) (a b t : G) :
    F (a * b) • c t = F a • (F b • c t) := by
  have H : c (a * b) + F (a * b) • c t = c a + F a • (c b + F b • c t) := by
    rw [← hc, mul_assoc, hc a, hc b]
  rw [hc a b, smul_add, ← add_assoc] at H
  exact add_left_cancel H

private theorem inverse_weight {G σ O : Type} [Group G] [Fintype σ] [CommRing O]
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
theorem period_kills_value {G σ O D n B : Type} [Group G] [Fintype σ] [CommRing O]
    [CommRing D] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module D B]
    {q : ℕ} (hq : 1 < q) (h : σ → G →* Multiplicative (ZMod q))
    (ρ : G →* Matrix n n O) (e : O →+* D) (x : σ → D) (a : G) (v : σ)
    (ha : ∀ j, h j a = if j = v then Multiplicative.ofAdd 1 else 1)
    (c : G → n → B) (hc : ∀ g t, c (g * t) = c g + pointTwist h x e ρ g • c t)
    (t : G) : ((1 + x v) ^ q - 1) • c t = 0 := by
  have H := action_comp_on_value (pointTwist h x e ρ) c hc a a⁻¹ t
  let f : G →* Matrix n n D := e.mapMatrix.toMonoidHom.comp ρ
  have hw := congrArg (eval x) (inverse_weight (O := D) hq h v a ha)
  simp only [map_mul, map_pow, map_add, map_one, eval_X] at hw
  simp only [mul_inv_cancel, pointTwist, universalChar, map_one] at H
  change _ = (_ • f a) • ((_ • f a⁻¹) • c t) at H
  simp only [smul_assoc, smul_comm (f a) (_ : D), ← mul_smul, ← map_mul, mul_inv_cancel,
    map_one, one_smul] at H
  rw [sub_smul, one_smul, sub_eq_zero]
  simpa [← hw, universalChar] using H.symm

private theorem annihilator_of_endomorphisms {D F Q : Type} [CommRing D]
    [AddCommGroup F] [Module D F] [AddCommGroup Q] [Module D Q]
    (e : F ≃ₗ[D] (Q →ₗ[D] Q)) (p : D) (hf : ∀ x : F, p • x = 0) :
    p ∈ Module.annihilator D Q := by
  obtain ⟨x, hx⟩ := e.surjective (LinearMap.id : Q →ₗ[D] Q)
  have h : p • (LinearMap.id : Q →ₗ[D] Q) = 0 := by
    rw [← hx, ← map_smul, hf x, map_zero]
  exact Module.mem_annihilator.mpr fun b ↦ LinearMap.congr_fun h b

open Submodule

variable {E σ O n : Type} [Field E] [EmbeddedNumberField E] [Fintype σ] [CommRing O]
  [Fintype n] [DecidableEq n] {q ℓ M : ℕ} [NeZero ℓ]
  {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)} {ρ : Gal(Ω/E) →* Matrix n n O}
  {S : Set (FinPlace E)}

local notation "P" => MvPolynomial σ O

/-- The polynomial presentation before group-ring base change is already killed by every
period if each coordinate character is separately attained. The same matrix retains the
pointwise equivalences for all coefficient modules killed by the level. -/
theorem exists_period_supported_matrix
    (hq : 1 < q) (coord : ∀ v : σ, ∃ a, ∀ j, h j a =
      if j = v then Multiplicative.ofAdd 1 else 1)
    (hh : ∀ j, IsLocallyConstant (h j)) (hρ : IsLocallyConstant (reduceModPow ℓ M ρ))
    (hS : S.Finite) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k P),
      PeriodGroupRing.periodIdeal O σ q ≤
        Module.annihilator P ((k → P) ⧸ rowLattice A (ℓ ^ M)) ∧
      ∀ (D : Type) [CommRing D] (e : O →+* D) (x : σ → D)
        (B : Type) [AddCommGroup B] [Module D B], (∀ b : B, (ℓ ^ M) • b = 0) →
        Nonempty (selmerModule (pointTwist h x e ρ) S (mapRel e '' L) B ≃ₗ[D]
          matrixKernel (A.map (eval₂Hom e x)) B) := by
  classical
  obtain ⟨r, k, _, A, hA⟩ := exists_matrix_pointTwist_equiv hh hρ hS L
  refine ⟨r, k, inferInstance, A, ?_, hA⟩
  let Q := (k → P) ⧸ rowLattice A (ℓ ^ M)
  have hk (b : Q) : (ℓ ^ M : P) • b = 0 := by
    obtain ⟨v, rfl⟩ := mkQ_surjective _ b
    exact (Submodule.Quotient.mk_eq_zero _).mpr (smul_mem_rowLattice A (ℓ ^ M : P) v)
  obtain ⟨u⟩ := hA P C X Q (fun b ↦ by simpa [← Nat.cast_smul_eq_nsmul P] using hk b)
  have hmat : A.map (eval₂Hom C X) = A := Matrix.ext fun i j ↦ eval₂_eta (A i j)
  rw [hmat] at u
  let η := u.trans (matrixKernelEquivHomRowLattice A (ℓ ^ M : P) Q hk)
  apply Ideal.span_le.mpr
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha⟩ := coord v
  apply annihilator_of_endomorphisms η
  intro z
  apply Subtype.ext
  funext t
  exact period_kills_value hq h ρ C X a v ha z.val (mem_selmerModule_iff.mp z.property).1 t

open IsDiscreteValuationRing

/-- At the actual auxiliary primes, the period annihilator and the sharp length bound
come from the same polynomial matrix, for either choice of local relations in Line. -/
theorem tied_period_support_and_sharp_minors
    {ι : Type} [NumberField.IsCMField E] [ThePrime ℓ]
    {S₀ J : Finset (FinPlace E)} {P₀ : FinPlace E} {N : ℕ}
    {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
    {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
    (hp : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hN : N ≠ 0)
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (MvPolynomial J O)),
      PeriodGroupRing.periodIdeal O J (ℓ ^ N) ≤ Module.annihilator (MvPolynomial J O)
        ((k → MvPolynomial J O) ⧸ rowLattice A (ℓ ^ M)) ∧
      ∀ (D : Type) [CommRing D] [DVR D] [CharZero D] (e : O →+* D) (x : J → D),
        IsLeast ((fun p ↦ addVal D (eval₂ e x p)) '' maximalMinors A (ℓ ^ M))
          (length D (selmerAtPoint ℓ M (fun j : J ↦ (d j).1.character) ρ S L e x)) := by
  classical
  let lam := fun j : J ↦ (d j).1.character
  obtain ⟨r, k, _, A, hI, hA⟩ := exists_period_supported_matrix (σ := J) (h := lam)
    (Nat.one_lt_pow hN (Fact.out : ℓ.Prime).one_lt) (fun v ↦ by
      refine ⟨(d v).1.tameGenerator, fun j ↦ ?_⟩
      have hj := hp.character_tameGenerator_eq_ite v.property j j.property
      by_cases h : j = v <;> simpa [lam, h] using hj)
    (fun j ↦ (hp.isAuxPrimeDataAt j j.property).isLocallyConstant) hρ hS L
  refine ⟨r, k, inferInstance, A, hI, ?_⟩
  intro D _ _ _ e x
  obtain ⟨u⟩ := hA D e x _ (nsmul_quot_eq_zero (a := (ℓ ^ M : D)) dvd_rfl)
  have hlen : length D (selmerAtPoint ℓ M lam ρ S L e x) = _ := u.length_eq
  rw [hlen, ← show eval₂Hom e x (ℓ ^ M : MvPolynomial J O) = ℓ ^ M by simp]
  exact isLeast_length_matrixKernel A (ℓ ^ M) (eval₂Hom e x) (by simp [NeZero.ne])

end New.Selmer.PeriodSupport
