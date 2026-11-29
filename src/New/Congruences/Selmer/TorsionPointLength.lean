module

public import New.Congruences.Selmer.Line
public import New.Congruences.Selmer.AdmissibleSpecialization
import Lib.GaloisRep.Main.DivisibleSelmerModules

/-! # Divisible Selmer lengths at finite-order twists -/

public section

noncomputable section

namespace New.Selmer.SelmerDatum

open Module IsDiscreteValuationRing

open scoped Classical in
/-- After truncation at the valuation of the level element, the divisible Selmer length is
the length of a specialized row quotient, truncated at the same value. The matrix works
simultaneously for all coefficient extensions and all tuples of integral roots of unity. -/
theorem exists_groupRing_matrix_min_divisibleLength_pointChar
    {ℓ q M : ℕ} [ThePrime ℓ] [NeZero q]
    {E O n σ : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n] [Fintype σ]
    {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (T : SelmerDatum ℓ S₀ g₀ O n)
    (J : Finset (FinPlace E)) {lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q)}
    (hlam : ∀ j, IsLocallyConstant (lam j)) :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (LevelGroupRing O σ q ℓ M)),
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O')
        (ζ : σ → O') (hζ : ∀ j, ζ j ^ q = 1),
        let D := QuotSpan (ℓ ^ M : O')
        let ψ := finiteLevelPointMap (q := q) (ℓ := ℓ) (M := M) e (fun j ↦ ζ j - 1)
          (fun j ↦ by rw [add_sub_cancel, ← map_pow, hζ, map_one])
        let t := addVal O' (ℓ ^ M : O')
        min (T.divisibleLength J e (pointChar lam ζ hζ)) t =
          min (length O' ((k → D) ⧸ rowLattice (A.map ψ) (ℓ ^ M))) t := by
  obtain ⟨r, k, _, A, hA⟩ := exists_groupRing_matrix_length_selmerAtPoint
    hlam (T.isLocallyConstant M) (S := unionWithConj T.places J) (Finset.finite_toSet _) T.classRelations
  refine ⟨r, k, inferInstance, A, fun O' _ _ _ e ζ hζ ↦ ?_⟩
  intro D ψ t
  have hroot (j : σ) : algebraMap O' D (1 + (ζ j - 1)) ^ q = 1 := by
    rw [add_sub_cancel, ← map_pow, hζ, map_one]
  have hrow : length O' (T.twistedSelmer J e (pointChar lam ζ hζ) (ℓ ^ M)) =
      length O' ((k → D) ⧸ rowLattice (A.map ψ) (ℓ ^ M)) := by
    rw [twistedSelmer, coe_twistRep_pointChar]
    exact hA O' e _ hroot
  rw [← hrow]
  let L := length O' (T.twistedSelmer J e (pointChar lam ζ hζ) (ℓ ^ M))
  by_cases h : L < t
  · have heq : T.divisibleLength J e (pointChar lam ζ hζ) = L :=
      length_selmerModule_divisibleQuot_eq_of_lt _ _ _ (NeZero.ne _) h
    rw [heq]
  · have ht : t ≤ L := le_of_not_gt h
    have hle : L ≤ T.divisibleLength J e (pointChar lam ζ hζ) :=
      length_selmerModule_le_divisibleQuot _ _ _ (NeZero.ne _)
    exact (min_eq_right (ht.trans hle)).trans (min_eq_right ht).symm

end New.Selmer.SelmerDatum
