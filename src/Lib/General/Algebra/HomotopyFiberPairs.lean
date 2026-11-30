module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Product coordinates for the cochain mapping fibre

The coordinates in degree `n` are the fibre projection and the negative of
Mathlib's second projection. This gives the differential
`(x, t) ↦ (d x, f x - d t)` while keeping the fibre projection as the first coordinate.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

namespace CochainComplex.mappingCocone

universe u v

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
  (f : K ⟶ L)

/-- Signed product coordinates on the actual mapping cocone in each degree. -/
noncomputable def pairEquiv (n : ℤ) :
    (mappingCocone f).X n ≃ₗ[R] (K.X n × L.X (n - 1)) where
  toLinearMap := ((fst f).f n).hom.prod (-((snd f).v n (n - 1) (by lia)).hom)
  invFun z := (inl f).v n n (add_zero n) z.1 -
    (inr f).val.v (n - 1) n (by lia) z.2
  left_inv x := by
    change (inl f).v n n _ ((fst f).f n x) -
      (inr f).val.v (n - 1) n _ (-((snd f).v n (n - 1) _ x)) = x
    rw [map_neg, sub_neg_eq_add]
    exact ConcreteCategory.congr_hom (id_X f n (n - 1) (by lia)) x
  right_inv z := by
    change (_, _) = z
    apply Prod.ext
    · change (fst f).f n (_ - _) = _
      simp [map_sub, ← ModuleCat.comp_apply]
    · change -((snd f).v n (n - 1) _ (_ - _)) = _
      simp [map_sub, ← ModuleCat.comp_apply]

/-- The first coordinate is Mathlib's fibre projection. -/
@[simp] theorem pairEquiv_fst (n : ℤ) (x : (mappingCocone f).X n) :
    (pairEquiv f n x).1 = (fst f).f n x := rfl

/-- The second coordinate uses the negative of Mathlib's degree `-1` cochain. -/
@[simp] theorem pairEquiv_snd (n : ℤ) (x : (mappingCocone f).X n) :
    (pairEquiv f n x).2 = -((snd f).v n (n - 1) (by lia) x) := rfl

/-- The product-coordinate differential from degree `i` to its successor `j`. -/
def pairD (i j : ℤ) : (K.X i × L.X (i - 1)) →ₗ[R] (K.X j × L.X i) :=
  ((K.d i j).hom.comp (LinearMap.fst R _ _)).prod
    (((f.f i).hom.comp (LinearMap.fst R _ _)) -
      (L.d (i - 1) i).hom.comp (LinearMap.snd R _ _))

@[simp] theorem pairD_apply (i j : ℤ) (z : K.X i × L.X (i - 1)) :
    pairD f i j z = (K.d i j z.1, f.f i z.1 - L.d (i - 1) i z.2) := rfl

private theorem d_snd (i j : ℤ) (h : i + 1 = j) :
    (mappingCocone f).d i j ≫ (snd f).v j i (by lia) =
      -((fst f).f i ≫ f.f i) - (snd f).v i (i - 1) (by lia) ≫ L.d (i - 1) i := by
  simp [fst, snd, mappingCocone,
    HomComplex.Cochain.leftShift_v (n := 1) _ _ _ _ i i _ (i - 1) (by lia),
    HomComplex.Cochain.leftShift_v (n := 0) _ _ _ _ j i _ i (by lia),
    HomComplex.Cochain.leftShift_v (n := 0) _ _ _ _ i (i - 1) _ (i - 1) (by lia),
    Int.negOnePow_even 2 ⟨1, rfl⟩, Preadditive.neg_comp]
  rw [mappingCone.d_snd_v f (i + -1) i (by lia)]
  let a := (mappingCone.fst f).val.v (i + -1) i (by lia) ≫ f.f i
  let b := (mappingCone.snd f).v (i + -1) (i + -1) (add_zero _) ≫ L.d (i + -1) i
  change -(a + b) = -a - b
  abel

/-- The two arrows in the product model have zero composite. -/
theorem pairD_one_comp_zero : (pairD f 1 2).comp (pairD f 0 1) = 0 := by
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (K.d_comp_d 0 1 2) z.1
  · change f.f 1 (K.d 0 1 z.1) - L.d 0 1 (f.f 0 z.1 - L.d (-1) 0 z.2) = 0
    rw [map_sub, ← ModuleCat.comp_apply, ← f.comm,
      ModuleCat.comp_apply, ← ModuleCat.comp_apply (L.d (-1) 0),
      L.d_comp_d]
    simp

/-- The degree-one short complex in ordinary product modules. -/
@[implicit_reducible] def pairShortComplex : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (X₁ := K.X 0 × L.X (-1)) (X₂ := K.X 1 × L.X 0)
    (X₃ := K.X 2 × L.X 1) (by exact pairD f 0 1) (pairD f 1 2) (by exact pairD_one_comp_zero f)

/-- In consecutive degrees the signed coordinates carry the cocone differential
to the ordinary product differential. The previous index in the target is written
as `i` via `h`. -/
theorem pairD_comm (i j : ℤ) (h : j - 1 = i)
    (x : (mappingCocone f).X i) :
    pairD f i j (pairEquiv f i x) =
      ((fst f).f j ((mappingCocone f).d i j x),
       -((snd f).v j i (by lia) ((mappingCocone f).d i j x))) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom ((fst f).comm i j) x
  · change f.f i ((fst f).f i x) - L.d (i - 1) i (-((snd f).v i (i - 1) _ x)) = _
    have e := ConcreteCategory.congr_hom (d_snd f i j (by lia)) x
    change (snd f).v j i (by lia) ((mappingCocone f).d i j x) =
      -(f.f i ((fst f).f i x)) - L.d (i - 1) i ((snd f).v i (i - 1) _ x) at e
    rw [e, map_neg]
    abel_nf

/-- The isomorphism on the explicit indices `0, 1, 2` uses `pairEquiv` at each term. -/
noncomputable def pairShortComplexIso' :
    (mappingCocone f).sc' 0 1 2 ≅ pairShortComplex f :=
  ShortComplex.isoMk (pairEquiv f 0).toModuleIso (pairEquiv f 1).toModuleIso
    (pairEquiv f 2).toModuleIso
    (ModuleCat.hom_ext (LinearMap.ext (pairD_comm f 0 1 rfl)))
    (ModuleCat.hom_ext (LinearMap.ext (pairD_comm f 1 2 rfl)))

/-- The actual short complex used to define first cohomology, in signed product coordinates. -/
noncomputable def pairShortComplexIso :
    (mappingCocone f).sc 1 ≅ pairShortComplex f :=
  (mappingCocone f).isoSc' 0 1 2 ((ComplexShape.up ℤ).prev_eq' rfl)
    ((ComplexShape.up ℤ).next_eq' rfl) ≪≫ pairShortComplexIso' f

/-- At the middle term the comparison is the degree-one coordinate map. -/
@[simp] theorem pairShortComplexIso_hom_τ₂_apply (x : (mappingCocone f).X 1) :
    (pairShortComplexIso f).hom.τ₂ x = pairEquiv f 1 x := rfl

/-- The pair model computes the first cohomology of the mapping cocone. -/
noncomputable def pairHomologyIso :
    (mappingCocone f).homology 1 ≅ (pairShortComplex f).homology :=
  ShortComplex.homologyMapIso (pairShortComplexIso f)

/-- The three-term model with degree-zero term `K.X 0` and first differential
`x ↦ (d x, f x)`. It models the fibre when `L.X (-1)` is trivial. -/
@[implicit_reducible] def reducedPairShortComplex : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk ((K.d 0 1).hom.prod (f.f 0).hom) (pairD f 1 2) (by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun (pairD_one_comp_zero f) (x, 0)
    change pairD f 1 2 (K.d 0 1 x, f.f 0 x) = 0
    simpa only [LinearMap.comp_apply, pairD_apply, map_zero, sub_zero,
      LinearMap.zero_apply] using h)

/-- For a trivial degree `-1` term of `L`, drop that coordinate in degree zero.
The middle and right coordinates are unchanged. -/
noncomputable def pairShortComplexIsoReduced [Subsingleton (L.X (-1))] :
    pairShortComplex f ≅ reducedPairShortComplex f := by
  letI : Unique (L.X (-1)) := ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let e : (K.X 0 × L.X (-1)) ≃ₗ[R] K.X 0 := LinearEquiv.prodUnique
  refine ShortComplex.isoMk e.toModuleIso (Iso.refl _) (Iso.refl _) ?_
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, t⟩
  change (K.d 0 1 x, f.f 0 x) = (K.d 0 1 x, f.f 0 x - L.d (-1) 0 t)
  have ht : t = 0 := @Subsingleton.elim (L.X (-1)) _ _ _
  simp [ht]

/-- The degree-one short complex of the actual fibre with the trivial
previous-degree coordinate removed. -/
noncomputable def reducedPairShortComplexIso [Subsingleton (L.X (-1))] :
    (mappingCocone f).sc 1 ≅ reducedPairShortComplex f :=
  pairShortComplexIso f ≪≫ pairShortComplexIsoReduced f

/-- Removing the trivial degree-zero coordinate preserves the full degree-one pair. -/
@[simp] theorem reducedPairShortComplexIso_hom_τ₂_apply [Subsingleton (L.X (-1))]
    (x : (mappingCocone f).X 1) :
    (reducedPairShortComplexIso f).hom.τ₂ x = pairEquiv f 1 x := rfl

end CochainComplex.mappingCocone
