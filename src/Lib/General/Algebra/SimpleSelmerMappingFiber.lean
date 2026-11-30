module

public import Lib.General.Algebra.CochainModuleProduct
public import Lib.General.Algebra.HomotopyFiberKernel
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# The mapping fibre of an integer-indexed Selmer diagram
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.ModuleProduct

namespace CochainComplex.SimpleSelmer

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

universe u v w
variable {R : Type u} [CommRing R]
  {A B : CochainComplex (ModuleCat.{v} R) ℤ}

/-- Cohomology of a binary biproduct, with both projections given by functoriality. -/
noncomputable def splitH (A B : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    (A ⊞ B).homology n ≃ₗ[R] (A.homology n × B.homology n) :=
  ((homologyFunctor _ _ n).mapBiprod A B ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv

theorem splitH_fst (n : ℤ) (x : (A ⊞ B).homology n) :
    (splitH A B n x).1 = homologyMap (biprod.fst : A ⊞ B ⟶ A) n x := by
  let F := homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) n
  change (((F.mapBiprod A B).hom ≫ (ModuleCat.biprodIsoProd _ _).hom ≫
    ModuleCat.ofHom (LinearMap.fst R _ _)) x) = _
  rw [← ModuleCat.biprodIsoProd_inv_comp_fst, Iso.hom_inv_id_assoc, Functor.mapBiprod_hom,
    biprod.lift_fst]
  rfl

theorem splitH_snd (n : ℤ) (x : (A ⊞ B).homology n) :
    (splitH A B n x).2 = homologyMap (biprod.snd : A ⊞ B ⟶ B) n x := by
  let F := homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) n
  change (((F.mapBiprod A B).hom ≫ (ModuleCat.biprodIsoProd _ _).hom ≫
    ModuleCat.ofHom (LinearMap.snd R _ _)) x) = _
  rw [← ModuleCat.biprodIsoProd_inv_comp_snd, Iso.hom_inv_id_assoc, Functor.mapBiprod_hom,
    biprod.lift_snd]
  rfl

variable {ι : Type w} {K : CochainComplex (ModuleCat.{max v w} R) ℤ}
  {Y U : ι → CochainComplex (ModuleCat.{max v w} R) ℤ}
  (f : ∀ i, K ⟶ Y i) (j : ∀ i, U i ⟶ Y i)

/-- Global localization minus the product of the local inclusions. -/
noncomputable def differenceMap : K ⊞ piComplex U ⟶ piComplex Y :=
  piLift fun i => biprod.fst ≫ f i - biprod.snd ≫ piProj U i ≫ j i

/-- Split the global and local coordinates of the cohomology of the source. -/
noncomputable def coords (K : CochainComplex (ModuleCat.{max v w} R) ℤ)
    (U : ι → CochainComplex (ModuleCat.{max v w} R) ℤ) (n : ℤ) :
    (K ⊞ piComplex U).homology n ≃ₗ[R] (K.homology n × ((i : ι) → (U i).homology n)) :=
  (splitH K (piComplex U) n).trans ((LinearEquiv.refl R _).prodCongr (piHomologyEquiv U n))

theorem difference_apply (n : ℤ) (x : (K ⊞ piComplex U).homology n) (i : ι) :
    piHomologyEquiv Y n (homologyMap (differenceMap f j) n x) i =
      homologyMap (f i) n (coords K U n x).1 -
        homologyMap (j i) n ((coords K U n x).2 i) := by
  rw [differenceMap, piHomologyEquiv_lift, homologyMap_sub]
  simp only [homologyMap_comp]
  change _ = homologyMap (f i) n (splitH K (piComplex U) n x).1 -
    homologyMap (j i) n (piHomologyEquiv U n (splitH K (piComplex U) n x).2 i)
  rw [splitH_fst, splitH_snd, piHomologyEquiv_apply]
  rfl

theorem difference_zero_iff (n : ℤ) (x : (K ⊞ piComplex U).homology n) :
    homologyMap (differenceMap f j) n x = 0 ↔
      ∀ i, homologyMap (f i) n (coords K U n x).1 =
        homologyMap (j i) n ((coords K U n x).2 i) := by
  constructor
  · intro h i
    apply sub_eq_zero.mp
    rw [← difference_apply, h, map_zero]
    rfl
  · intro h
    apply (piHomologyEquiv Y n).injective
    funext i
    rw [difference_apply, h, sub_self, map_zero]
    rfl

theorem difference_surjective (h₀ : ∀ i, Function.Surjective (homologyMap (j i) 0)) :
    Function.Surjective (homologyMap (differenceMap f j) 0) := by
  intro y
  choose b hb using fun i => h₀ i (-(piHomologyEquiv Y 0 y i))
  refine ⟨(coords K U 0).symm (0, b), (piHomologyEquiv Y 0).injective ?_⟩
  funext i
  rw [difference_apply, LinearEquiv.apply_symm_apply]
  change homologyMap (f i) 0 0 - homologyMap (j i) 0 (b i) = _
  simp [hb]

variable (L : ∀ i, Submodule R ((Y i).homology 1))

/-- The product of the localization maps on first cohomology modulo local conditions. -/
noncomputable def localizationMod :
    K.homology 1 →ₗ[R] ((i : ι) → (Y i).homology 1 ⧸ L i) :=
  LinearMap.pi fun i => (L i).mkQ.comp (homologyMap (f i) 1).hom

theorem localization_zero_iff (a : K.homology 1) :
    localizationMod f L a = 0 ↔ ∀ i, homologyMap (f i) 1 a ∈ L i := by
  constructor
  · intro h i
    exact (Submodule.Quotient.mk_eq_zero _).1 (congrFun h i)
  · intro h
    exact funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)

variable (h₁ : ∀ i, Function.Injective (homologyMap (j i) 1))
  (hL : ∀ i, (homologyMap (j i) 1).hom.range = L i)

/-- The global component of a compatible family of global and local classes. -/
noncomputable def graphProjection :
    (homologyMap (differenceMap f j) 1).hom.ker →ₗ[R] (localizationMod f L).ker :=
  (((LinearMap.fst R _ _).comp (coords K U 1).toLinearMap).comp
    (homologyMap (differenceMap f j) 1).hom.ker.subtype).codRestrict _ fun x => by
    apply (localization_zero_iff f L _).2
    intro i
    rw [← hL i]
    exact ⟨_, ((difference_zero_iff f j 1 x.val).1 x.property i).symm⟩

include h₁ in
theorem graphProjection_bijective :
    Function.Bijective (graphProjection f j L hL) := by
  constructor
  · intro x y e
    have h := congrArg Subtype.val e
    change (coords K U 1 x.val).1 = (coords K U 1 y.val).1 at h
    apply Subtype.ext
    apply (coords K U 1).injective
    refine Prod.ext h (funext fun i => h₁ i ?_)
    rw [← (difference_zero_iff f j 1 x.val).1 x.property,
      ← (difference_zero_iff f j 1 y.val).1 y.property, h]
  · intro a
    have ha := (localization_zero_iff f L a.val).1 a.property
    have hr (i : ι) : homologyMap (f i) 1 a.val ∈ (homologyMap (j i) 1).hom.range := by
      rw [hL i]
      exact ha i
    choose b hb using hr
    let x := (coords K U 1).symm (a.val, b)
    have hx : homologyMap (differenceMap f j) 1 x = 0 := by
      apply (difference_zero_iff f j 1 x).2
      intro i
      simpa only [x, LinearEquiv.apply_symm_apply] using (hb i).symm
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change (coords K U 1 x).1 = a.val
    rw [show coords K U 1 x = (a.val, b) from LinearEquiv.apply_symm_apply _ _]

/-- The mapping fibre computes the classes satisfying every local condition. -/
noncomputable def fibreH1Equiv (h₀ : ∀ i, Function.Surjective (homologyMap (j i) 0)) :
    (mappingCocone (differenceMap f j)).homology 1 ≃ₗ[R] (localizationMod f L).ker :=
  (mappingCocone.h1EquivKer _ (difference_surjective f j h₀)).trans
    (LinearEquiv.ofBijective _ (graphProjection_bijective f j L h₁ hL))

/-- The underlying global class is obtained from the fibre and biproduct projections. -/
@[simp] theorem fibreH1Equiv_apply_val (h₀ : ∀ i, Function.Surjective (homologyMap (j i) 0))
    (x : (mappingCocone (differenceMap f j)).homology 1) :
    (fibreH1Equiv f j L h₁ hL h₀ x).val =
      homologyMap (mappingCocone.fst (differenceMap f j) ≫ biprod.fst) 1 x := by
  change (splitH K (piComplex U) 1
    (mappingCocone.h1EquivKer _ (difference_surjective f j h₀) x).val).1 = _
  rw [splitH_fst, mappingCocone.h1EquivKer_apply_val, homologyMap_comp]
  rfl

/-- A degree-zero isomorphism and a degree-one injection induce an isomorphism on H⁰
when the ambient degree minus one is trivial. -/
theorem homologyZero_bijective (g : A ⟶ B) [Subsingleton (B.X (-1))]
    (h0 : Function.Bijective (g.f 0)) (h1 : Function.Injective (g.f 1)) :
    Function.Bijective (homologyMap g 0) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mp
  apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
    ((shortComplexFunctor _ _ (0 : ℤ)).map g)
  · change Epi (g.f ((ComplexShape.up ℤ).prev 0))
    have h : (ComplexShape.up ℤ).prev 0 = -1 := by simp
    rw [h, ModuleCat.epi_iff_surjective]
    exact fun y => ⟨0, Subsingleton.elim _ y⟩
  · exact (ConcreteCategory.isIso_iff_bijective _).mpr h0
  · change Mono (g.f ((ComplexShape.up ℤ).next 0))
    have h : (ComplexShape.up ℤ).next 0 = 1 := by simp
    rw [h, ModuleCat.mono_iff_injective]
    exact h1

/-- Cochain-level form for local inclusions carrying all degree-zero cochains. -/
noncomputable def fibreH1EquivOfCochains [∀ i, Subsingleton ((Y i).X (-1))]
    (h0 : ∀ i, Function.Bijective ((j i).f 0))
    (h1 : ∀ i, Function.Injective ((j i).f 1)) :
    (mappingCocone (differenceMap f j)).homology 1 ≃ₗ[R] (localizationMod f L).ker :=
  fibreH1Equiv f j L (fun i => homologyOne_injective (j i) (h0 i).surjective (h1 i)) hL
    (fun i => (homologyZero_bijective (j i) (h0 i) (h1 i)).surjective)

/-- Test the local image on representatives when the local degree-two term is trivial. -/
theorem range_homologyOne_of_cycles (g : A ⟶ B) [Subsingleton (A.X 2)]
    (M : Submodule R (B.homology 1))
    (hm : ∀ z : B.cycles 1, B.iCycles 1 z ∈ (g.f 1).hom.range ↔ B.homologyπ 1 z ∈ M) :
    (homologyMap g 1).hom.range = M := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ 1)).1 inferInstance y
    change homologyMap g 1 (A.homologyπ 1 c) ∈ M
    have eqn := CategoryTheory.congr_fun (homologyπ_naturality g 1) c
    change homologyMap g 1 (A.homologyπ 1 c) = B.homologyπ 1 (cyclesMap g 1 c) at eqn
    rw [eqn, ← hm]
    exact ⟨_, (CategoryTheory.congr_fun (cyclesMap_i g 1) c).symm⟩
  · intro hx
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (B.homologyπ 1)).1 inferInstance x
    obtain ⟨a, ha⟩ := (hm z).2 hx
    have hnext : (ComplexShape.up ℤ).next 1 = 2 := by simp
    have hcycle : (A.sc 1).g a = 0 := by
      change A.d 1 ((ComplexShape.up ℤ).next 1) a = 0
      rw [hnext]
      exact Subsingleton.elim _ _
    let c := (A.sc 1).moduleCatCyclesIso.inv ⟨a, hcycle⟩
    have hc : A.iCycles 1 c = a :=
      CategoryTheory.congr_fun (A.sc 1).moduleCatCyclesIso_inv_iCycles ⟨a, hcycle⟩
    refine ⟨A.homologyπ 1 c, (CategoryTheory.congr_fun (homologyπ_naturality g 1) c).trans ?_⟩
    apply congrArg (B.homologyπ 1)
    apply (ModuleCat.mono_iff_injective (B.iCycles 1)).1 inferInstance
    exact (CategoryTheory.congr_fun (cyclesMap_i g 1) c).trans ((congrArg (g.f 1) hc).trans ha)

/-- The fibre comparison for simple local complexes specified entirely on cochains. -/
noncomputable def simpleFibreH1Equiv [∀ i, Subsingleton ((Y i).X (-1))]
    [∀ i, Subsingleton ((U i).X 2)] (h0 : ∀ i, Function.Bijective ((j i).f 0))
    (h1 : ∀ i, Function.Injective ((j i).f 1))
    (hm : ∀ i (z : (Y i).cycles 1), (Y i).iCycles 1 z ∈ ((j i).f 1).hom.range ↔
      (Y i).homologyπ 1 z ∈ L i) :
    (mappingCocone (differenceMap f j)).homology 1 ≃ₗ[R] (localizationMod f L).ker :=
  fibreH1EquivOfCochains f j L (fun i => range_homologyOne_of_cycles (j i) (L i) (hm i)) h0 h1

end CochainComplex.SimpleSelmer
