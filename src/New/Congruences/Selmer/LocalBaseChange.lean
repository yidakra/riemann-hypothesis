module

public import New.Congruences.Selmer.GroupRingPresentation
public import New.Congruences.Selmer.SelmerData

/-! # Scalar extension of local Selmer conditions at the places above ℓ -/

@[expose] public section

noncomputable section

namespace New.Selmer

open Matrix.Module

section BaseChange

variable {Γ n O R B : Type*} [Fintype n] [DecidableEq n] [CommRing O] [CommRing R]
  [AddCommGroup B] [Module R B]

/-- A relation evaluated on a coboundary acts through a single matrix on the defining vector. -/
private theorem relEval_coboundary {A : Type*} [CommRing A] {C : Type*}
    [AddCommGroup C] [Module A C] (ρ : Γ → Matrix n n A) (f : Γ →₀ Matrix n n A)
    (b : n → C) :
    relEval C f (fun g ↦ ρ g • b - b) = (f.sum fun g a ↦ a * (ρ g - 1)) • b := by
  rw [relEval_apply]
  simp [Finsupp.sum, Finset.sum_smul, mul_smul, sub_smul]

/-- Integral coboundaries on the standard basis suffice for every coefficient module after
a ring map. -/
theorem coboundary_mem_mapRel_of_basis (e : O →+* R) (ρ : Γ → Matrix n n O)
    (L : Set (Γ →₀ Matrix n n O))
    (h : ∀ k : n, (fun g ↦ ρ g • (Pi.single k 1 : n → O) - Pi.single k 1) ∈ obeying L O)
    (b : n → B) :
    (fun g ↦ e.mapMatrix (ρ g) • b - b) ∈ obeying (mapRel e '' L) B := by
  apply mem_obeying.2
  rintro _ ⟨f, hf, rfl⟩
  let A := f.sum fun g a ↦ a * (ρ g - 1)
  -- The k-th basis-vector test kills the k-th column of A.
  have hA : A = 0 := by
    ext i k
    have hk := (mem_obeying.1 (h k)) f hf
    rw [relEval_coboundary] at hk
    change A • (Pi.single k 1 : n → O) = 0 at hk
    simpa [Matrix.Module.smul_apply, Pi.single_apply, apply_ite] using congrFun hk i
  rw [relEval_coboundary, mapRel, Finsupp.sum_mapRange_index (by simp)]
  have hmap : (f.sum fun g a ↦ e.mapMatrix a * (e.mapMatrix (ρ g) - 1)) = e.mapMatrix A := by
    simp only [A, Finsupp.sum, map_sum, map_mul, map_sub, map_one]
  rw [hmap, hA, map_zero, zero_smul]

end BaseChange

section Local

variable {ℓ M q : ℕ} {E O n σ : Type} [Field E] [EmbeddedNumberField E]
  [CommRing O] [Fintype n] [DecidableEq n]

variable [ThePrime ℓ] [NumberField.IsCMField E] [PadicIntegerRing O ℓ]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (T : SelmerDatum ℓ S₀ g₀ O n)

/-- At each place above ℓ it suffices that the new action agree with the base change of the
integral action on the chosen decomposition group. -/
theorem SelmerDatum.coboundary_mem_mapped_localRelations
    {R : Type*} [CommRing R] (e : O →+* R) (τ : Gal(Ω/E) → Matrix n n R)
    (hτ : ∀ (w : placesDividing E ℓ) (g : decompGroup Gal(Ω/E) (placeOver w.val)),
      τ g = e.mapMatrix (T.ρ g))
    {B : Type*} [AddCommGroup B] [Module R B] (b : n → B) :
    (fun g ↦ τ g • b - b) ∈ obeying (mapRel e '' T.localRelations) B := by
  apply mem_obeying.2
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨w, f, hf, rfl⟩ := Set.mem_iUnion.1 hl
  have hb := coboundary_mem_mapRel_of_basis e
    (fun g : decompGroup Gal(Ω/E) (placeOver w.val) ↦ T.ρ g) (relationsOn (T.Z w))
    (fun k ↦ mem_obeying.2 fun r hr ↦ hr _ (T.coboundary_mem_Z w (Pi.single k 1))) b
  have heval := mem_obeying.1 hb _ (Set.mem_image_of_mem (mapRel e) hf)
  rw [mapRel, ← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
  simpa [mapRel, Function.comp_def, hτ w] using heval

/-- For auxiliary characters from U(1), all coboundaries obey the datum's local relations over
any commutative ring receiving the finite-level group ring, with arbitrary module coefficients. -/
theorem SelmerDatum.finiteLevelTwist_coboundary_mem_localRelations
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) {I : σ → Set (FinPlace E)}
    (hU : ∀ j, IsFromU1 (placesDividing E ℓ) (I j) (h j))
    {R : Type*} [CommRing R] (π : LevelGroupRing O σ q ℓ M →+* R)
    {B : Type*} [AddCommGroup B] [Module R B] (b : n → B) :
    let e := π.comp (levelCoefficientMap O σ q ℓ M)
    let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h T.ρ)
    (fun g ↦ τ g • b - b) ∈ obeying (mapRel e '' T.localRelations) B := by
  apply T.coboundary_mem_mapped_localRelations
  intro w g
  change π.mapMatrix (finiteLevelTwist ℓ M h T.ρ g) = _
  rw [finiteLevelTwist_eq_map_of_char_eq_one T.ρ h g
    (fun j ↦ (hU j).eq_one_of_mem_decompGroup w.property w.val.isPlaceOver_placeOver g.property)]
  rfl

/-- The auxiliary characters supplied by a tied-prime datum satisfy the local condition at ℓ
after every ring map out of the finite-level group ring. -/
theorem SelmerDatum.tiedPrimeTwist_coboundary_mem_localRelations
    {ι : Type} {N : ℕ} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
    {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
    {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    {R : Type*} [CommRing R] (π : LevelGroupRing O J (ℓ ^ N) ℓ M →+* R)
    {B : Type*} [AddCommGroup B] [Module R B] (b : n → B) :
    let h := fun j : J ↦ (d j).1.character
    let e := π.comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
    let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h T.ρ)
    (fun g ↦ τ g • b - b) ∈ obeying (mapRel e '' T.localRelations) B :=
  T.finiteLevelTwist_coboundary_mem_localRelations _
    (fun j : J ↦ (hJ.isAuxPrimeDataAt j j.property).toIsFromU1) π b

end Local

end New.Selmer
