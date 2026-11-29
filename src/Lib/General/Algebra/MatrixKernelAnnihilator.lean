module

public import Lib.General.Algebra.SharpMinors
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # Detecting annihilators by testing matrix kernels

The square-zero extension by the presented module provides a single coefficient ring in
which the images of its basis classes form a solution of the matrix equations.
-/

public section

namespace New.Selmer

open Submodule TrivSqZeroExt

universe u v
variable {R : Type u} [CommRing R] {k : Type v} [Fintype k] [DecidableEq k] {r : Type*}

/-- The quotient of the free module by the rows of `A` and of the scalar matrix `a • 1`. -/
abbrev augmentedRowQuotient (A : Matrix r k R) (a : R) :=
  (k → R) ⧸ span R (Set.range (A.fromRows (a • (1 : Matrix k k R))).row)

/-- If `a` kills a module, its square-zero summand embeds after reduction modulo `a`. -/
private theorem exists_embedding_quotSpan {M : Type v} [AddCommGroup M] [Module R M]
    (a : R) (ha : ∀ m : M, a • m = 0) :
    ∃ (D : Type (max u v)) (_ : CommRing D) (_ : Algebra R D)
      (ι : M →ₗ[R] QuotSpan (algebraMap R D a)), Function.Injective ι := by
  let : Module Rᵐᵒᵖ M := Module.compHom M ((RingHom.id R).fromOpposite mul_comm)
  let : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  let D := TrivSqZeroExt R M
  let ι : M →ₗ[R] QuotSpan (algebraMap R D a) :=
    (Ideal.Quotient.mkₐ R _).toLinearMap.comp (inrHom R M)
  refine ⟨D, inferInstance, inferInstance, ι, (injective_iff_map_eq_zero ι).mpr ?_⟩
  intro m hm
  obtain ⟨z, hz⟩ := (Ideal.Quotient.eq_zero_iff_dvd (algebraMap R D a) (inr m)).mp hm
  -- Every multiple of (a, 0) has second coordinate zero.
  change inr m = inl a * z at hz
  rw [inl_mul_eq_smul] at hz
  exact (congrArg snd hz).trans (ha z.snd)

/-- Annihilation of the kernel over every commutative coefficient ring detects
annihilation of the quotient by the rows of `A` and `a • 1`. -/
theorem mem_annihilator_rowQuotient_of_forall_matrixKernel
    (A : Matrix r k R) (a p : R)
    (h : ∀ (D : Type (max u v)) [CommRing D] (f : R →+* D),
      f p ∈ Module.annihilator D (matrixKernel (A.map f) (QuotSpan (f a)))) :
    p ∈ Module.annihilator R (augmentedRowQuotient A a) := by
  let L := span R (Set.range (A.fromRows (a • (1 : Matrix k k R))).row)
  let Q := (k → R) ⧸ L
  have ha (q : Q) : a • q = 0 := by
    obtain ⟨v, rfl⟩ := L.mkQ_surjective q
    rw [← L.mkQ.map_smul]
    apply (Quotient.mk_eq_zero _).mpr
    -- The rows of the lower block span the image of multiplication by a.
    refine span_mono ?_ ((range_vecMulLinear (a • (1 : Matrix k k R))).le ⟨v, by simp⟩)
    exact Set.range_subset_iff.mpr fun j ↦ ⟨Sum.inr j, rfl⟩
  obtain ⟨D, _, _, ι, hι⟩ := exists_embedding_quotSpan a ha
  let f := algebraMap R D
  let e (j : k) := L.mkQ (Pi.single j 1)
  let w (j : k) := ι (e j)
  -- The image of each row is zero, so the images of the basis classes form a kernel vector.
  have hw : w ∈ matrixKernel (A.map f) (QuotSpan (f a)) := by
    apply mem_matrixKernel.mpr
    intro i
    have hrow : L.mkQ (A i) = 0 :=
      (Quotient.mk_eq_zero _).mpr (subset_span ⟨Sum.inl i, rfl⟩)
    calc
      ∑ j, A.map f i j • w j = ι (L.mkQ (∑ j, A i j • Pi.single j 1)) := by
        simp [w, e, f]
      _ = 0 := by rw [← pi_eq_sum_univ', hrow, map_zero]
  have hp := Submodule.mem_annihilator.mp (h D f) w hw
  have he (j : k) : p • e j = 0 := by
    apply hι
    rw [map_zero]
    simpa [w, f] using congrFun hp j
  apply Module.mem_annihilator.mpr
  intro q
  obtain ⟨v, rfl⟩ := L.mkQ_surjective q
  rw [pi_eq_sum_univ' v, map_sum, Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, smul_comm p, he j, smul_zero]

end New.Selmer
