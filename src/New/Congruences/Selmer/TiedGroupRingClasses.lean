module

public import New.Congruences.Selmer.LocalBaseChange
public import New.Congruences.Selmer.TiedPointSpecialization

/-! # Continuous Selmer classes over the quotient imposing the auxiliary ties -/

@[expose] public section

noncomputable section

namespace New.Selmer

open Matrix.Module TiedLocal
open scoped Classical

section Inertia

/-- The action on the lattice of a Selmer datum `T`, reduced modulo `ℓ ^ M`, is trivial on the
inertia groups above the places outside `S₀`. -/
lemma SelmerDatum.reduceModPow_eq_one {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}
    {n : Type} [Fintype n] [DecidableEq n] {M : ℕ} {O : Type} [CommRing O] [PadicIntegerRing O ℓ]
    (T : SelmerDatum ℓ S₀ g₀ O n) {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove S₀ᶜ) :
    reduceModPow ℓ M T.ρ g = 1 := by
  obtain ⟨v, hv, hg_v⟩ := hg
  simp [reduceModPow, T.unramified g ⟨v, fun h_mem ↦ hv (T.subset h_mem), hg_v⟩]

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {ℓ N : ℕ} {ι O : Type} [CommRing O]
  {S₀ J : Finset (FinPlace E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

private lemma mem_compl_conjClosure_singleton {v j : FinPlace E}
    (hv : v ≠ j) (hvc : v ≠ star j) : v ∈ (Set.conjClosure {j})ᶜ := by
  have hs : star v ≠ j := fun h ↦ hvc (by simpa using congrArg star h)
  simp [Set.conjClosure, hv, hs]

/-- At inertia outside `S ∪ J ∪ J̄`, every auxiliary character is trivial.
In particular one can take `S = T.places`. -/
theorem IsTiedPrimes.character_eq_one_outside_unionWithConj
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) {S : Finset (FinPlace E)}
    (g : Gal(Ω/E)) (hg : g ∈ inertiaAbove (unionWithConj S J : Set (FinPlace E))ᶜ)
    (j : J) : (d j).1.character g = 1 := by
  classical
  obtain ⟨v, hv, h_inertia⟩ := hg
  refine (hJ.isAuxPrimeDataAt j j.property).eq_one_of_mem_inertiaAbove g ⟨v, ?_, h_inertia⟩
  have hj : j.val ∈ unionWithConj S J := by simp [unionWithConj, j.property]
  have hjc : star j.val ∈ unionWithConj S J := Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem star j.property))
  exact mem_compl_conjClosure_singleton (fun h ↦ hv (h ▸ hj)) (fun h ↦ hv (h ▸ hjc))

variable [ThePrime ℓ] [PadicIntegerRing O ℓ] {n : Type} [Fintype n] [DecidableEq n]
  {g₀ : Gal(Ω/E)}

/-- The normalizing element lies over a place of the datum, whereas the auxiliary
character can ramify only at its chosen prime and its conjugate, both outside `S₀`. -/
theorem SelmerDatum.auxCharacter_γ_eq_one (T : SelmerDatum ℓ S₀ g₀ O n)
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (j : J) : (d j).1.character T.γ = 1 := by
  obtain ⟨v, ⟨hv, -⟩, h_inertia⟩ := T.γ_mem_inertiaAbove
  have hv₀ : v ∈ S₀ := T.subset hv
  obtain ⟨hj, -, -, hjc⟩ := hJ.auxiliary j j.property
  exact (hJ.isAuxPrimeDataAt j j.property).eq_one_of_mem_inertiaAbove T.γ
    ⟨v, mem_compl_conjClosure_singleton (ne_of_mem_of_not_mem hv₀ hj)
      (ne_of_mem_of_not_mem hv₀ hjc), h_inertia⟩

/-- The integral representation is unramified outside the enlarged set of places. -/
theorem SelmerDatum.ρ_eq_one_outside_unionWithConj (T : SelmerDatum ℓ S₀ g₀ O n)
    (J : Finset (FinPlace E)) (g : Gal(Ω/E))
    (hg : g ∈ inertiaAbove (unionWithConj T.places J : Set (FinPlace E))ᶜ) : T.ρ g = 1 := by
  classical
  obtain ⟨v, hv, h_inertia⟩ := hg
  exact T.unramified g ⟨v, fun h ↦ hv (Finset.mem_union_left _ h), h_inertia⟩

end Inertia

variable {ℓ M N : ℕ} [ThePrime ℓ] {E O n ι : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S₀ J I : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

/-- Normalizing at the datum's distinguished element gives exactly one representative of each
continuous Selmer class over the tied quotient. The ties may be imposed at any subset of the
auxiliary primes. The local conditions at ℓ are those of the integral datum. -/
def SelmerDatum.tiedGroupRingEquivClasses (T : SelmerDatum ℓ S₀ g₀ O n)
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hIJ : I ⊆ J)
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1)
    (B : Type) [AddCommGroup B] [Module (_ ⧸ tiedLevelIdeal M hJ I i) B] :
    let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
    let e := π.comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
    let h := fun j : J ↦ (d j).1.character
    let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h T.ρ)
    let hτ : IsLocallyConstant ⇑τ := (isLocallyConstant_finiteLevelTwist
      (fun j : J ↦ (hJ.isAuxPrimeDataAt j j.property).isLocallyConstant)
      (T.isLocallyConstant M)).comp π.mapMatrix
    let S : Set (FinPlace E) := unionWithConj T.places J
    let L := mapRel e '' (T.localRelations ∪ tieRelations I d i)
    letI : TopologicalSpace (n → B) := ⊥
    letI : DiscreteTopology (n → B) := ⟨rfl⟩
    selmerModule τ S (L ∪ {Finsupp.single T.γ 1}) B ≃ₗ[_ ⧸ tiedLevelIdeal M hJ I i]
      (matrixSelmerCocycles τ hτ B S L).map (matrixDiscreteModule τ hτ B).π₁ := by
  intro π e h τ hτ S L
  letI : TopologicalSpace (n → B) := ⊥
  letI : DiscreteTopology (n → B) := ⟨rfl⟩
  have hscalar : τ T.γ = e T.ζ • 1 := by
    change π.mapMatrix (finiteLevelTwist ℓ M h T.ρ T.γ) = _
    rw [finiteLevelTwist_eq_map_of_char_eq_one T.ρ h T.γ (fun j ↦ T.auxCharacter_γ_eq_one hJ j)]
    rw [T.ρ_γ]
    simp [e, RingHom.mapMatrix_apply, Matrix.map_smul']
  apply matrixSelmerEquivClasses τ hτ B S L hscalar (by simpa using T.isUnit_ζ_sub_one.map e)
  intro z hz
  obtain ⟨b, hb⟩ := mem_B1_iff.1 hz
  change (z : Gal(Ω/E) → n → B) ∈ selmerModule τ S L B
  rw [show (z : Gal(Ω/E) → n → B) = fun g ↦ τ g • b - b from (funext hb).symm]
  refine mem_selmerModule_iff.2 ⟨fun g g' ↦ by simp [mul_smul, smul_sub], ?_, ?_,
    hτ.comp (fun a ↦ a • b - b)⟩
  · intro g hg
    have htriv : τ g = 1 := by
      change π.mapMatrix (finiteLevelTwist ℓ M h T.ρ g) = _
      rw [finiteLevelTwist_eq_map_of_char_eq_one T.ρ h g
        (hJ.character_eq_one_outside_unionWithConj g hg),
        T.ρ_eq_one_outside_unionWithConj J g hg, map_one, map_one]
    simp [htriv]
  · have hloc := T.tiedPrimeTwist_coboundary_mem_localRelations hJ π b
    have htie := finiteLevelTwist_coboundary_mem_quotient_ties (i := i) hJ hIJ T.ρ
      (fun _ hg ↦ T.reduceModPow_eq_one hg) (reduced_frob_eq_one_of_condition hJ hIJ e T.ρ hV) b
    apply mem_obeying.2
    rintro _ ⟨f, hf | hf, rfl⟩
    · exact mem_obeying.1 hloc _ ⟨f, hf, rfl⟩
    · exact mem_obeying.1 htie _ ⟨f, hf, rfl⟩

open Module MvPolynomial IsDiscreteValuationRing TensorProduct

/-- The image in continuous H¹ of the cocycles satisfying the datum's local conditions
and the selected ties, with coefficients in a module over the tied quotient. -/
abbrev SelmerDatum.tiedGroupRingClasses (T : SelmerDatum ℓ S₀ g₀ O n)
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (I : Finset (FinPlace E)) (i : ι)
    (B : Type) [AddCommGroup B] [Module (_ ⧸ tiedLevelIdeal M hJ I i) B] : Type :=
  let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
  let e := π.comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
  let h := fun j : J ↦ (d j).1.character
  let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h T.ρ)
  let hτ : IsLocallyConstant ⇑τ := (isLocallyConstant_finiteLevelTwist
    (fun j : J ↦ (hJ.isAuxPrimeDataAt j j.property).isLocallyConstant)
    (T.isLocallyConstant M)).comp π.mapMatrix
  let S : Set (FinPlace E) := unionWithConj T.places J
  let L := T.localRelations ∪ tieRelations I d i
  letI : TopologicalSpace (n → B) := ⊥
  letI : DiscreteTopology (n → B) := ⟨rfl⟩
  ↥((matrixSelmerCocycles τ hτ B S (mapRel e '' L)).map (matrixDiscreteModule τ hτ B).π₁)

/-- Sending a normalized solution at an admissible tied point to its continuous cohomology
class gives an additive equivalence. Both descriptions have the same underlying cochains. -/
def SelmerDatum.selmerAtPointEquivTiedClasses (T : SelmerDatum ℓ S₀ g₀ O n)
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hIJ : I ⊆ J)
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1)
    {O' : Type} [CommRing O'] (f : O →+* O') (x : J → O')
    (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ (ℓ ^ N) = 1)
    (hs : ∀ v : J, v.val ∈ I → algebraMap O' (QuotSpan (ℓ ^ M : O')) (x v) =
      algebraMap O' _ (f ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩)) :
    let D := QuotSpan (ℓ ^ M : O')
    let χ := tiedPointMap f hJ i x hx hs
    letI := χ.toAlgebra
    let h := fun j : J ↦ (d j).1.character
    selmerAtPoint ℓ M h T.ρ (unionWithConj T.places J) (T.classRelations ∪ tieRelations I d i) f x ≃+
      T.tiedGroupRingClasses (M := M) hJ I i D := by
  intro D χ
  let _ := χ.toAlgebra
  intro h
  have hm (g : Gal(Ω/E)) := map_finiteLevelTwist_of_comp_eq h T.ρ
    (finiteLevelPointMap_comp_finiteLevelPolynomialMap f x hx) g
  let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
  let c := π.comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
  let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h T.ρ)
  let L := T.classRelations ∪ tieRelations I d i
  let S : Set (FinPlace E) := unionWithConj T.places J
  have hc : χ.comp c = (algebraMap O' D).comp f := by
    ext y
    change finiteLevelPointMap f x hx (levelCoefficientMap O J (ℓ ^ N) ℓ M y) = _
    simpa [D, finiteLevelPolynomialMap] using
      DFunLike.congr_fun (finiteLevelPointMap_comp_finiteLevelPolynomialMap f x hx) (MvPolynomial.C y)
  have heq := selmerModule_toAddSubgroup_eq (B := D) (D := D) (pointTwist h x f T.ρ) τ S
    (mapRel f '' L) (mapRel c '' L) (funext fun g ↦ (hm g).symm) (by
      rw [Set.image_image, Set.image_image]
      apply Set.image_congr
      intro r _
      rw [mapRel_mapRel, mapRel_mapRel]
      exact congrArg (fun a ↦ mapRel a r) hc.symm)
  have hL : mapRel c '' L = (mapRel c '' (T.localRelations ∪ tieRelations I d i)) ∪
      {Finsupp.single T.γ 1} := by
    have hL' : L = (T.localRelations ∪ tieRelations I d i) ∪ {Finsupp.single T.γ 1} :=
      Set.union_right_comm _ _ _
    simp [hL', mapRel_single]
  rw [hL] at heq
  exact (AddEquiv.addSubgroupCongr heq).trans (T.tiedGroupRingEquivClasses hJ hIJ hV D).toAddEquiv

/-- A finite module over the tied quotient represents the continuous Selmer classes for every
coefficient module. Its zeroth Fitting ideal is the image of integral polynomials whose minimum
valuation computes the normalized point lengths. At each admissible point satisfying the ties,
the length of the fiber equals the full integral normalized Selmer length. -/
theorem SelmerDatum.exists_tiedGroupRing_selmerClass_fibers (T : SelmerDatum ℓ S₀ g₀ O n)
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hIJ : I ⊆ J)
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    let R := LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
    let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
    let h := fun j : J ↦ (d j).1.character
    let S : Set (FinPlace E) := unionWithConj T.places J
    let L := T.localRelations ∪ tieRelations I d i
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
      (F : Set (MvPolynomial J O)),
      (∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (x : J → O'),
        IsLeast ((fun P ↦ addVal O' (eval₂ f x P)) '' F)
          (length O' (selmerAtPoint ℓ M h T.ρ S (L ∪ {Finsupp.single T.γ 1}) f x))) ∧
      TauCeti.fittingIdeal R Q 0 =
        Ideal.map (π.comp (finiteLevelPolynomialMap O J (ℓ ^ N) ℓ M)) (Ideal.span F) ∧
      (∀ (B : Type) [AddCommGroup B] [Module R B],
        Nonempty (T.tiedGroupRingClasses (M := M) hJ I i B ≃ₗ[R] (Q →ₗ[R] B))) ∧
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (x : J → O')
        (hx : ∀ j, algebraMap O' (QuotSpan (ℓ ^ M : O')) (1 + x j) ^ (ℓ ^ N) = 1)
        (hs : ∀ v : J, v.val ∈ I → algebraMap O' (QuotSpan (ℓ ^ M : O')) (x v) =
          algebraMap O' _ (f ((d v).2 i) * x ⟨P₀, hJ.first_mem⟩)),
        let D := QuotSpan (ℓ ^ M : O')
        letI := (tiedPointMap f hJ i x hx hs).toAlgebra
        length D (D ⊗[R] Q) =
          length O' (selmerAtPoint ℓ M h T.ρ S (L ∪ {Finsupp.single T.γ 1}) f x) := by
  intro R π h S L
  let e := π.comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)
  let τ := π.mapMatrix.toMonoidHom.comp (finiteLevelTwist ℓ M h T.ρ)
  obtain ⟨r, k, _, A, hlen, hmap⟩ := exists_groupRingMap_selmerCocycle_presentation
    (fun j : J ↦ (hJ.isAuxPrimeDataAt j j.property).isLocallyConstant) (T.isLocallyConstant M)
    (Finset.finite_toSet (unionWithConj T.places J)) (L ∪ {Finsupp.single T.γ 1})
  obtain ⟨hfin, hfit, hHom⟩ := hmap R π
  refine ⟨_, _, _, hfin, _, hlen, hfit, ?_, ?_⟩
  · intro B _ _
    obtain ⟨u⟩ := hHom B
    have hrels : mapRel e '' (L ∪ {Finsupp.single T.γ 1}) =
        (mapRel e '' L) ∪ {Finsupp.single T.γ 1} := by simp [mapRel_single]
    change selmerModule τ S (mapRel e '' (L ∪ {Finsupp.single T.γ 1})) B ≃ₗ[R] _ at u
    rw [hrels] at u
    exact ⟨(T.tiedGroupRingEquivClasses hJ hIJ hV B).symm.trans u⟩
  · intro O' _ _ _ f x hx hs
    exact (isLeast_length_groupRing_fiber A π f x hx (tiedPointMap f hJ i x hx hs) rfl).unique
      (hlen O' f x)

/-- A finite module over the tied quotient represents the continuous Selmer classes for every
coefficient module. Its zeroth Fitting ideal is the image of integral polynomials whose minimum
valuation computes the normalized point lengths, including away from the tied line. -/
theorem SelmerDatum.exists_tiedGroupRing_selmerClass_presentation (T : SelmerDatum ℓ S₀ g₀ O n)
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d) (hIJ : I ⊆ J)
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    let R := LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
    let π := Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
    let h := fun j : J ↦ (d j).1.character
    let S : Set (FinPlace E) := unionWithConj T.places J
    let L := T.localRelations ∪ tieRelations I d i
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
      (F : Set (MvPolynomial J O)),
      (∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (x : J → O'),
        IsLeast ((fun P ↦ addVal O' (eval₂ f x P)) '' F)
          (length O' (selmerAtPoint ℓ M h T.ρ S (L ∪ {Finsupp.single T.γ 1}) f x))) ∧
      TauCeti.fittingIdeal R Q 0 =
        Ideal.map (π.comp (finiteLevelPolynomialMap O J (ℓ ^ N) ℓ M)) (Ideal.span F) ∧
      ∀ (B : Type) [AddCommGroup B] [Module R B],
        Nonempty (T.tiedGroupRingClasses (M := M) hJ I i B ≃ₗ[R] (Q →ₗ[R] B)) := by
  obtain ⟨Q, _, _, hfin, F, hlen, hfit, hclasses, _⟩ :=
    T.exists_tiedGroupRing_selmerClass_fibers hJ hIJ hV
  exact ⟨Q, inferInstance, inferInstance, hfin, F, hlen, hfit, hclasses⟩

/-- One module represents the tied classes and computes the integral Selmer length along the
line of the descent argument. Only the geometric-sum hypothesis on the line parameter is needed. -/
theorem SelmerDatum.exists_module_length_selmerOnLine (T : SelmerDatum ℓ S₀ g₀ O n)
    (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
    (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1) :
    let I := J.erase P₀
    let R := LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q),
      (∀ (B : Type) [AddCommGroup B] [Module R B],
        Nonempty (T.tiedGroupRingClasses (M := M) hJ I i B ≃ₗ[R] (Q →ₗ[R] B))) ∧
      ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (f : O →+* O') (y : O')
        (hnorm : ∀ α : O', y ∣ α - 1 → (ℓ ^ M : O') ∣ ∑ j ∈ Finset.range (ℓ ^ N), α ^ j),
        let D := QuotSpan (ℓ ^ M : O')
        let hy := line_admissible_of_geom_sum (fun v : J ↦ f (lineDirection P₀ J d i v)) y hnorm
        letI := (tiedLinePointMap f hJ i y hy).toAlgebra
        length D (D ⊗[R] Q) = length O' (selmerOnLine ℓ M T.ρ P₀ J d i f y
          (unionWithConj T.places J) (T.classRelations ∪ tieRelations I d i)) := by
  intro I R
  obtain ⟨Q, _, _, hfin, _, _, _, hclasses, hfibers⟩ :=
    T.exists_tiedGroupRing_selmerClass_fibers hJ (Finset.erase_subset P₀ J) hV
  refine ⟨Q, inferInstance, inferInstance, hfin, hclasses, ?_⟩
  intro O' _ _ _ f y hnorm D hy
  let x := fun v : J ↦ f (lineDirection P₀ J d i v) * y
  have h := hfibers O' f x hy
    (fun v hv ↦ congrArg (algebraMap O' D) (linePoint_satisfies_ties f hJ i y v hv))
  have hL : T.classRelations ∪ tieRelations I d i =
      (T.localRelations ∪ tieRelations I d i) ∪ {Finsupp.single T.γ 1} :=
    Set.union_right_comm _ _ _
  rw [selmerOnLine, hL]
  exact h

end New.Selmer
