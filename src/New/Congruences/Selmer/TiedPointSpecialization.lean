module

public import New.Congruences.Selmer.AdmissibleSpecialization
public import New.Congruences.Selmer.TiedGroupRing
public import New.Congruences.Selmer.Untied

/-! # Specialization of the tied quotient at points of the Selmer line -/

@[expose] public section

noncomputable section

namespace New.Selmer
open Matrix.Module

variable {E R D n B : Type} [Field E] [EmbeddedNumberField E] [CommRing R] [CommRing D]
  [Algebra R D] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module R B] [Module D B]
  [IsScalarTower R D B]

/-- Mapping the matrices and relations to a coefficient algebra preserves the Selmer
equations on a module over that algebra. -/
theorem selmerModule_map_algebraMap (τ : Gal(Ω/E) → Matrix n n R) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n R)) :
    (selmerModule (fun g ↦ (τ g).map (algebraMap R D)) S (mapRel (algebraMap R D) '' L) B).restrictScalars R =
      selmerModule τ S L B := by
  have hsmul (A : Matrix n n R) (b : n → B) : A.map (algebraMap R D) • b = A • b := by
    ext i
    simp [Matrix.Module.smul_apply, algebraMap_smul]
  have hrel (f : Gal(Ω/E) →₀ Matrix n n R) (z : Gal(Ω/E) → n → B) :
      relEval B (mapRel (algebraMap R D) f) z = relEval B f z := by
    rw [relEval_apply, relEval_apply, mapRel, Finsupp.sum_mapRange_index (by simp)]
    simp [RingHom.mapMatrix_apply, hsmul]
  ext z
  simp only [Submodule.restrictScalars_mem, mem_selmerModule_iff, hsmul, mem_obeying,
    Set.forall_mem_image, hrel]

/-- The two descriptions of a Selmer solution have identical underlying cochains when the
matrices and the relations agree over their common coefficient algebra. -/
theorem selmerModule_toAddSubgroup_eq {R' : Type} [CommRing R'] [Algebra R' D] [Module R' B]
    [IsScalarTower R' D B] (τ : Gal(Ω/E) → Matrix n n R) (τ' : Gal(Ω/E) → Matrix n n R')
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n R))
    (L' : Set (Gal(Ω/E) →₀ Matrix n n R'))
    (hτ : (fun g ↦ (τ g).map (algebraMap R D)) = fun g ↦ (τ' g).map (algebraMap R' D))
    (hL : mapRel (algebraMap R D) '' L = mapRel (algebraMap R' D) '' L') :
    (selmerModule τ S L B).toAddSubgroup = (selmerModule τ' S L' B).toAddSubgroup := by
  rw [← selmerModule_map_algebraMap (D := D) τ S L, ← selmerModule_map_algebraMap (D := D) τ' S L',
    hτ, hL]
  rfl

end New.Selmer

namespace New.Selmer.TiedLocal

open MvPolynomial
open scoped Classical

variable {O O' σ : Type} [CommRing O] [CommRing O'] [Fintype σ] {q ℓ M : ℕ} [NeZero q]
  (e : O →+* O') (x : σ → O')
  (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ q = 1)

private theorem pointMap_levelX (j : σ) :
    finiteLevelPointMap e x hx (levelX O σ q ℓ M j) =
      algebraMap O' (QuotSpan (ℓ ^ M : O')) (x j) := by
  simpa [finiteLevelPolynomialMap, levelX] using
    DFunLike.congr_fun (finiteLevelPointMap_comp_finiteLevelPolynomialMap e x hx) (X j)

private theorem pointMap_levelCoefficient (c : O) :
    finiteLevelPointMap e x hx (levelCoefficientMap O σ q ℓ M c) =
      algebraMap O' (QuotSpan (ℓ ^ M : O')) (e c) := by
  simpa [finiteLevelPolynomialMap] using
    DFunLike.congr_fun (finiteLevelPointMap_comp_finiteLevelPolynomialMap e x hx) (C c)

variable {E ι : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {N : ℕ} [NeZero (ℓ ^ N)] {S₀ J I : Finset (FinPlace E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
  (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (i : ι)
  (x : J → O') (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ (ℓ ^ N) = 1)

local notation "D" => QuotSpan (ℓ ^ M : O')

/-- An admissible point factors through the tied quotient precisely when its coordinates
satisfy the slope equations after reduction modulo the level. -/
theorem tiedLevelIdeal_le_ker_pointMap_iff :
    tiedLevelIdeal M hJ I i ≤ RingHom.ker (finiteLevelPointMap e x hx) ↔
      ∀ v : J, v.val ∈ I → algebraMap O' D (x v) =
        algebraMap O' D (e ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩) := by
  rw [tiedLevelIdeal, Ideal.span_le]
  constructor
  · intro h v hv
    have hz := h (Set.mem_image_of_mem _ (show v ∈ {w : J | w.val ∈ I} from hv))
    rw [SetLike.mem_coe, RingHom.mem_ker] at hz
    simpa only [map_sub, map_mul, pointMap_levelX, pointMap_levelCoefficient, sub_eq_zero] using hz
  · rintro hs _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simpa only [map_sub, map_mul, pointMap_levelX, pointMap_levelCoefficient, sub_eq_zero]
      using hs v hv

/-- The specialization on the quotient by the selected ties. -/
def tiedPointMap
    (hs : ∀ v : J, v.val ∈ I → algebraMap O' D (x v) =
      algebraMap O' D (e ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩)) :
    (LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i) →+* D :=
  Ideal.Quotient.lift _ (finiteLevelPointMap e x hx)
    (fun _ ha ↦ (tiedLevelIdeal_le_ker_pointMap_iff e hJ i x hx).2 hs ha)

@[simp] theorem tiedPointMap_mk
    (hs : ∀ v : J, v.val ∈ I → algebraMap O' D (x v) =
      algebraMap O' D (e ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩))
    (t : LevelGroupRing O J (ℓ ^ N) ℓ M) :
    tiedPointMap e hJ i x hx hs (Ideal.Quotient.mk _ t) = finiteLevelPointMap e x hx t := rfl

omit [NeZero (ℓ ^ N)] in
/-- At a point on the Selmer line, all ties except the distinguished one hold already
before reduction, and the distinguished coordinate is the free parameter. -/
theorem linePoint_satisfies_ties (y : O') (v : J) (hv : v.val ∈ J.erase P₀) :
    let z := fun j : J ↦ e (lineDirection P₀ J d i j) * y
    z v = e ((d v).2 i) * z ⟨P₀, hJ.first_mem⟩ := by
  simp [lineDirection, (Finset.mem_erase.mp hv).1]

/-- Specialize the tied quotient to an admissible point of the Selmer line, keeping its
distinguished coordinate as the parameter. -/
def tiedLinePointMap (y : O')
    (hy : ∀ v : J, algebraMap O' D (1 + e (lineDirection P₀ J d i v) * y) ^ (ℓ ^ N) = 1) :
    (_ ⧸ tiedLevelIdeal M hJ (J.erase P₀) i) →+* D :=
  tiedPointMap e hJ i _ hy fun v hv ↦
    congrArg (algebraMap O' D) (linePoint_satisfies_ties e hJ i y v hv)

end New.Selmer.TiedLocal
