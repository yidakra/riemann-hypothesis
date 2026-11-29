module

public import New.Congruences.Selmer.Count
public import New.Congruences.Selmer.GroupRingPresentation

/-!
# Coboundaries at the tied auxiliary primes

The matrix criterion uses the actual relations of `New.Selmer.tieRelations`.
The quotient application takes place in a quotient of `LevelGroupRing`.
-/

@[expose] public section

noncomputable section

namespace New.Selmer.TiedLocal

open Matrix.Module MvPolynomial

variable {E O n ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [Fintype n] [DecidableEq n]

section MatrixCriterion

variable {q : ℕ} {I : Finset (FinPlace E)} {d : FinPlace E → AuxPrimeData E q × (ι → O)}
  {i : ι} {τ : Gal(Ω/E) → Matrix n n O}

/-- Evaluating an increment matrix on a vector gives the value of the coboundary there. -/
theorem coboundary_mem_ties {B : Type*} [AddCommGroup B] [Module O B]
    (h : ∀ v ∈ I, ∀ side : Bool,
      τ (idOrConjInv side (d v).1.tameGenerator) - 1 =
        (d v).2 i • (τ (idOrConjInv side (d v).1.frob) - 1))
    (b : n → B) : (fun g ↦ τ g • b - b) ∈ obeying (tieRelations I d i) B := by
  refine mem_obeying_tieRelations.2 fun v hv side ↦ ?_
  simpa only [smul_assoc, sub_smul, one_smul] using congrArg (fun A : Matrix n n O ↦ A • b)
    (h v hv side)

/-- Testing every vector detects matrix equality in any faithful module, in particular in
the coefficient ring itself. Vectors supported in a single coordinate detect each entry. -/
theorem all_coboundaries_mem_obeying_tieRelations (B : Type*) [AddCommGroup B] [Module O B]
    [FaithfulSMul O B] :
    (∀ b : n → B, (fun g ↦ τ g • b - b) ∈ obeying (tieRelations I d i) B) ↔
      ∀ v ∈ I, ∀ side : Bool, τ (idOrConjInv side (d v).1.tameGenerator) - 1 =
        (d v).2 i • (τ (idOrConjInv side (d v).1.frob) - 1) := by
  refine ⟨?_, fun h b ↦ coboundary_mem_ties h b⟩
  intro h v hv side
  have heval (b : n → B) :
      (τ (idOrConjInv side (d v).1.tameGenerator) - 1) • b =
        ((d v).2 i • (τ (idOrConjInv side (d v).1.frob) - 1)) • b := by
    simpa only [smul_assoc, sub_smul, one_smul] using mem_obeying_tieRelations.1 (h b) v hv side
  ext j k
  apply eq_of_smul_eq_smul (α := B)
  intro u
  simpa [Matrix.Module.smul_apply, Pi.single_apply, apply_ite] using
    congrFun (heval (Pi.single k u)) j

/-- Base change maps a tie to the same pair of Galois elements with the mapped slope. -/
theorem mapRel_image_ties {R : Type} [CommRing R] (e : O →+* R) :
    mapRel e '' tieRelations (n := n) I d i =
      tieRelations I (fun v ↦ ((d v).1, e ∘ (d v).2)) i := by
  rw [tieRelations, tieRelations, ← Set.range_comp]
  apply congrArg Set.range
  funext p
  simp [mapRel, Finsupp.mapRange_sub', Matrix.map_smul']

end MatrixCriterion

/-- A vanishing slope only requires the inertia matrix to be the identity. For nonzero
slopes the prescribed scalar Frobenius action gives the required increment. -/
theorem scalar_coboundary_mem_mapped_ties {q : ℕ} {I : Finset (FinPlace E)}
    {d : FinPlace E → AuxPrimeData E q × (ι → O)} {i : ι} {R : Type} [CommRing R]
    (e : O →+* R) (τ : Gal(Ω/E) → Matrix n n R) (x : I → R) (y : R)
    (hx : ∀ v : I, x v = e ((d v).2 i) * y)
    (hγ : ∀ (v : I) (side : Bool), τ (idOrConjInv side (d v).1.tameGenerator) =
      (1 + x v) • 1)
    (hφ : ∀ v : I, e ((d v).2 i) ≠ 0 → ∀ side : Bool,
      τ (idOrConjInv side (d v).1.frob) = (1 + y) • 1)
    {B : Type*} [AddCommGroup B] [Module R B] (b : n → B) :
    (fun g ↦ τ g • b - b) ∈ obeying (mapRel e '' tieRelations I d i) B := by
  rw [mapRel_image_ties]
  apply coboundary_mem_ties
  intro v hv side
  let w : I := ⟨v, hv⟩
  change τ (idOrConjInv side (d w).1.tameGenerator) - 1 =
    e ((d w).2 i) • (τ (idOrConjInv side (d w).1.frob) - 1)
  rw [hγ w side, hx w]
  by_cases hs : e ((d w).2 i) = 0
  · simp [hs]
  · rw [hφ w hs side]
    simp [add_smul, mul_smul]

section FiniteLevel

variable {ℓ N M : ℕ} {S₀ J I : Finset (FinPlace E)}
  {P₀ : FinPlace E} {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

open PeriodGroupRing
open scoped Classical

/-- The coordinate in the finite-level group ring is the corresponding group element minus one. -/
def levelX (O σ : Type) [CommRing O] (q ℓ M : ℕ) (j : σ) : LevelGroupRing O σ q ℓ M :=
  toGroupRing (QuotSpan (ℓ ^ M : O)) σ q (X j)

/-- Impose the coordinate ties only at the selected places. Taking `I = J.erase P₀` leaves
the first coordinate as the line parameter. Taking `I = J` also imposes its zero slope. -/
def tiedLevelIdeal (M : ℕ) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (I : Finset (FinPlace E)) (i : ι) : Ideal (LevelGroupRing O J (ℓ ^ N) ℓ M) :=
  let x := levelX O J (ℓ ^ N) ℓ M
  let e := levelCoefficientMap O J (ℓ ^ N) ℓ M
  Ideal.span ((fun v : J ↦ x v - e ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩) '' {v | v.val ∈ I})

/-- The quotient map sends each selected coordinate to its slope times the first coordinate. -/
theorem quotient_levelX (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (v : J) (hv : v.val ∈ I) :
    let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
    let x := levelX O J (ℓ ^ N) ℓ M
    let e := levelCoefficientMap O J (ℓ ^ N) ℓ M
    π (x v) = π (e ((d v).2 i)) * π (x ⟨P₀, hJ.first_mem⟩) := by
  intro π x e
  rw [← map_mul, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨v, hv, rfl⟩)

/-- Including the distinguished prime among the ties kills the line parameter. -/
theorem quotient_levelX_first (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hP : P₀ ∈ I) :
    Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
      (levelX O J (ℓ ^ N) ℓ M ⟨P₀, hJ.first_mem⟩) = 0 := by
  simpa [hJ.first_slope] using
    quotient_levelX (M := M) (i := i) hJ ⟨P₀, hJ.first_mem⟩ hP

/-- When the character vector of `g` is supported at `w` with value one, its group-ring
element is `1 + X_w` on both sides. The auxiliary characters supply the conjugate values. -/
private theorem finiteLevelTwist_scalar (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (ρ : Gal(Ω/E) →* Matrix n n O) (w : J) (g : Gal(Ω/E)) (side : Bool)
    (hchar : ∀ u ∈ J, (d u).1.character g = if u = w.val then Multiplicative.ofAdd 1 else 1)
    (hg : reduceModPow ℓ M ρ (idOrConjInv side g) = 1) :
    finiteLevelTwist ℓ M (fun j : J ↦ (d j).1.character) ρ (idOrConjInv side g) =
      (1 + levelX O J (ℓ ^ N) ℓ M w) • 1 := by
  classical
  let h := fun j : J ↦ (d j).1.character
  have hvec : (MonoidHom.pi h) (idOrConjInv side g) =
      (Multiplicative.ofAdd (Pi.single w 1 : J → ZMod (ℓ ^ N))) := by
    funext j
    change (d j).1.character (idOrConjInv side g) =
      Multiplicative.ofAdd ((Pi.single w 1 : J → ZMod (ℓ ^ N)) j)
    rw [(hJ.isAuxPrimeDataAt j j.property).apply_idOrConjInv, hchar j j.property]
    by_cases hj : j = w
    · subst j
      simp
    · simp [hj, Subtype.coe_ne_coe.2 hj]
  change (MonoidAlgebra.of (QuotSpan (ℓ ^ M : O)) (Multiplicative (J → ZMod (ℓ ^ N)))
      ((MonoidHom.pi h) (idOrConjInv side g))) •
    (reduceModPow ℓ M ρ (idOrConjInv side g)).map (algebraMap _ (LevelGroupRing O J (ℓ ^ N) ℓ M)) = _
  rw [hg, Matrix.map_one _ (map_zero _) (map_one _), hvec]
  simp [levelX, PeriodGroupRing.groupElement]
  congr 3
  ext j
  by_cases hj : j = w <;> simp [hj]

/-- The repository's triviality condition on `V i` supplies the two reduced Frobenius actions
where the slope survives in the coefficient ring. -/
theorem reduced_frob_eq_one_of_condition (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (hIJ : I ⊆ J) {R : Type} [CommRing R] (e : O →+* R)
    (ρ : Gal(Ω/E) →* Matrix n n O) (hV : ∀ g, V i g → reduceModPow ℓ M ρ g = 1)
    (v : I) (hs : e ((d v).2 i) ≠ 0) (side : Bool) :
    reduceModPow ℓ M ρ (idOrConjInv side (d v).1.frob) = 1 :=
  hV _ (hJ.apply_idOrConjInv_of_slope_ne_zero (hIJ v.property)
    (fun hz ↦ hs (by rw [hz, map_zero])) side)

/-- On the tied quotient every coboundary of the actual finite-level twist obeys the
base-changed ties. Both conjugate inertia actions follow from unramifiedness. The
Frobenius condition is used only where the quotient slope is nonzero. -/
theorem finiteLevelTwist_coboundary_mem_quotient_ties
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hIJ : I ⊆ J)
    (ρ : Gal(Ω/E) →* Matrix n n O)
    (h_unr : ∀ g ∈ inertiaAbove (S₀ : Set (FinPlace E))ᶜ, reduceModPow ℓ M ρ g = 1) :
    let A := tiedLevelIdeal M hJ I i
    let π := Ideal.Quotient.mk A
    let e := π.comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
    let h := fun j : J ↦ (d j).1.character
    let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h ρ)
    (∀ v : I, e ((d v).2 i) ≠ 0 → ∀ side : Bool,
      reduceModPow ℓ M ρ (idOrConjInv side (d v).1.frob) = 1) →
    ∀ {B : Type*} [AddCommGroup B] [Module (_ ⧸ A) B] (b : n → B),
      (fun g ↦ τ g • b - b) ∈
        obeying (O := LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ A) (mapRel e '' tieRelations I d i) B := by
  intro A π e h τ hφ B _ _ b
  let x := levelX O J (ℓ ^ N) ℓ M
  let p : J := ⟨P₀, hJ.first_mem⟩
  apply scalar_coboundary_mem_mapped_ties e τ (fun v ↦ π (x ⟨v.val, hIJ v.property⟩)) (π (x p))
    (fun v ↦ quotient_levelX hJ ⟨v.val, hIJ v.property⟩ v.property) _ _ b
  · intro v side
    let w : J := ⟨v.val, hIJ v.property⟩
    let γ := idOrConjInv side (d w).1.tameGenerator
    obtain ⟨hv, -, -, hvc⟩ := hJ.auxiliary w w.property
    have hd := hJ.isAuxPrimeDataAt w w.property
    have hg := h_unr γ (idOrConjInv_mem_inertiaAbove hd.isPlaceOver hd.tame_gen.left ⟨hv, hvc⟩ side)
    change (finiteLevelTwist ℓ M h ρ γ).map π = (1 + π (x w)) • 1
    rw [finiteLevelTwist_scalar hJ ρ w _ side (hJ.character_tameGenerator_eq_ite w.property) hg]
    simp [x, Matrix.map_smul']
  · intro v hs side
    let w : J := ⟨v.val, hIJ v.property⟩
    have hsO : (d w).2 i ≠ 0 := fun hz ↦ hs (by rw [show (d v).2 i = 0 from hz, map_zero])
    have hne : w.val ≠ P₀ := by
      intro heq
      exact hsO (by rw [heq, hJ.first_slope]; rfl)
    let φ := idOrConjInv side (d w).1.frob
    have hg := hφ v hs side
    change (finiteLevelTwist ℓ M h ρ φ).map π = (1 + π (x p)) • 1
    rw [finiteLevelTwist_scalar hJ ρ p _ side (hJ.char_frob_eq_ite w w.property hne) hg]
    simp [x, Matrix.map_smul']

end FiniteLevel

end New.Selmer.TiedLocal
