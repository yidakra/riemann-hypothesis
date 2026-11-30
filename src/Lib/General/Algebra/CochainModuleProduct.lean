module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Pi

/-!
# Cohomology of a product of cochain complexes
-/

@[expose] public section

open CategoryTheory HomologicalComplex

namespace CochainComplex.ModuleProduct

universe u v w
variable {R : Type u} [Ring R] {ι : Type w}

/-- The unbounded complex of degreewise products of modules. -/
def piComplex (Y : ι → CochainComplex (ModuleCat.{max v w} R) ℤ) :
    CochainComplex (ModuleCat.{max v w} R) ℤ where
  X n := ModuleCat.of R ((i : ι) → (Y i).X n)
  d n m := ModuleCat.ofHom (LinearMap.piMap fun i => ((Y i).d n m).hom)
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change (Y i).d n m (x i) = 0
    rw [(Y i).shape _ _ h]
    rfl
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    exact CategoryTheory.congr_fun ((Y i).d_comp_d n m k) (x i)

/-- Projection to a factor, in every degree. -/
def piProj (Y : ι → CochainComplex (ModuleCat.{max v w} R) ℤ) (i : ι) : piComplex Y ⟶ Y i where
  f _ := ModuleCat.ofHom (LinearMap.proj i)
  comm' _ _ _ := rfl

/-- Assemble a family of cochain maps with common domain. -/
def piLift {K : CochainComplex (ModuleCat.{max v w} R) ℤ}
    {Y : ι → CochainComplex (ModuleCat.{max v w} R) ℤ} (f : ∀ i, K ⟶ Y i) :
    K ⟶ piComplex Y where
  f n := ModuleCat.ofHom (LinearMap.pi fun i => ((f i).f n).hom)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    exact CategoryTheory.congr_fun ((f i).comm n m) x

@[simp] theorem piLift_proj {K : CochainComplex (ModuleCat.{max v w} R) ℤ}
    {Y : ι → CochainComplex (ModuleCat.{max v w} R) ℤ} (f : ∀ i, K ⟶ Y i) (i : ι) :
    piLift f ≫ piProj Y i = f i := by
  ext n x
  rfl

variable {K : CochainComplex (ModuleCat.{max v w} R) ℤ}
  (Y : ι → CochainComplex (ModuleCat.{max v w} R) ℤ)

/-- The linear map on homology whose coordinates are induced by the projections. -/
noncomputable def piHomologyMap (n : ℤ) :
    (piComplex Y).homology n →ₗ[R] ((i : ι) → (Y i).homology n) :=
  LinearMap.pi fun i => (homologyMap (piProj Y i) n).hom

theorem class_zero_iff_boundary (S : ShortComplex (ModuleCat.{v} R)) (z : S.cycles) :
    S.homologyπ z = 0 ↔ ∃ b : S.X₁, S.f b = S.iCycles z := by
  have h := CategoryTheory.congr_fun S.homology_π_ι z
  change S.homologyι (S.homologyπ z) = S.pOpcycles (S.iCycles z) at h
  change S.homologyπ z = 0 ↔ S.iCycles z ∈ S.f.hom.range
  rw [← S.moduleCat_pOpcycles_eq_zero_iff, ← h]
  exact ⟨fun e => by rw [e, map_zero], fun e =>
    (ModuleCat.mono_iff_injective S.homologyι).1 inferInstance (by simpa using e)⟩

theorem proj_cycle (n : ℤ) (i : ι) (z : (piComplex Y).cycles n) :
    (Y i).iCycles n (cyclesMap (piProj Y i) n z) = ((piComplex Y).iCycles n z) i :=
  CategoryTheory.congr_fun (cyclesMap_i (piProj Y i) n) z

theorem proj_class (n : ℤ) (i : ι) (z : (piComplex Y).cycles n) :
    piHomologyMap Y n ((piComplex Y).homologyπ n z) i =
      (Y i).homologyπ n (cyclesMap (piProj Y i) n z) :=
  CategoryTheory.congr_fun (homologyπ_naturality (piProj Y i) n) z

theorem piHomologyMap_injective (n : ℤ) : Function.Injective (piHomologyMap Y n) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((piComplex Y).homologyπ n)).1 inferInstance x
  apply (class_zero_iff_boundary ((piComplex Y).sc n) z).2
  have h (i : ι) := congrFun hx i
  have hb (i : ι) := (class_zero_iff_boundary ((Y i).sc n)
    (cyclesMap (piProj Y i) n z)).1 ((proj_class Y n i z).symm.trans (h i))
  choose b hb using hb
  exact ⟨b, funext fun i => (hb i).trans (proj_cycle Y n i z)⟩

theorem piHomologyMap_surjective (n : ℤ) : Function.Surjective (piHomologyMap Y n) := by
  intro x
  have hz (i : ι) := (ModuleCat.epi_iff_surjective ((Y i).homologyπ n)).1 inferInstance (x i)
  choose z hz using hz
  let a : (piComplex Y).X n := fun i => (Y i).iCycles n (z i)
  have ha : ((piComplex Y).sc n).g a = 0 := by
    funext i
    exact CategoryTheory.congr_fun ((Y i).iCycles_d n ((ComplexShape.up ℤ).next n)) (z i)
  let c := ((piComplex Y).sc n).moduleCatCyclesIso.inv ⟨a, ha⟩
  have hc : (piComplex Y).iCycles n c = a :=
    CategoryTheory.congr_fun ((piComplex Y).sc n).moduleCatCyclesIso_inv_iCycles ⟨a, ha⟩
  refine ⟨(piComplex Y).homologyπ n c, funext fun i => ?_⟩
  rw [proj_class, ← hz i]
  apply congrArg ((Y i).homologyπ n)
  apply (ModuleCat.mono_iff_injective ((Y i).iCycles n)).1 inferInstance
  exact (proj_cycle Y n i c).trans (congrFun hc i)

/-- Cohomology in any integer degree commutes with arbitrary pointwise products. -/
noncomputable def piHomologyEquiv (n : ℤ) :
    (piComplex Y).homology n ≃ₗ[R] ((i : ι) → (Y i).homology n) :=
  LinearEquiv.ofBijective (piHomologyMap Y n)
    ⟨piHomologyMap_injective Y n, piHomologyMap_surjective Y n⟩

@[simp] theorem piHomologyEquiv_apply (n : ℤ) (x : (piComplex Y).homology n) (i : ι) :
    piHomologyEquiv Y n x i = homologyMap (piProj Y i) n x := rfl

variable {Y}

/-- Each coordinate of the cohomology map of a lift is the corresponding component map. -/
@[simp] theorem piHomologyEquiv_lift (f : ∀ i, K ⟶ Y i) (n : ℤ) (x : K.homology n) (i : ι) :
    piHomologyEquiv Y n (homologyMap (piLift f) n x) i = homologyMap (f i) n x := by
  change (homologyMap (piLift f) n ≫ homologyMap (piProj Y i) n) x = _
  rw [← homologyMap_comp, piLift_proj]

/-- Apply a family of cochain maps coordinatewise. -/
def piMap {Z : ι → CochainComplex (ModuleCat.{max v w} R) ℤ}
    (g : ∀ i, Y i ⟶ Z i) : piComplex Y ⟶ piComplex Z :=
  piLift fun i => piProj Y i ≫ g i

@[simp] theorem piHomologyEquiv_map {Z : ι → CochainComplex (ModuleCat.{max v w} R) ℤ}
    (g : ∀ i, Y i ⟶ Z i) (n : ℤ) (x : (piComplex Y).homology n) (i : ι) :
    piHomologyEquiv Z n (homologyMap (piMap g) n x) i =
      homologyMap (g i) n (piHomologyEquiv Y n x i) := by
  rw [piMap, piHomologyEquiv_lift, homologyMap_comp]
  rfl

/-- Surjectivity on degree-zero primitives and injectivity on degree-one cochains
give injectivity on first cohomology. -/
theorem homologyOne_injective {A B : CochainComplex (ModuleCat.{v} R) ℤ} (g : A ⟶ B)
    (h0 : Function.Surjective (g.f 0)) (h1 : Function.Injective (g.f 1)) :
    Function.Injective (homologyMap g 1) := by
  apply (injective_iff_map_eq_zero (homologyMap g 1).hom).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ 1)).1 inferInstance x
  have hz := (CategoryTheory.congr_fun (homologyπ_naturality g 1) z).symm.trans hx
  obtain ⟨b, hb⟩ := (class_zero_iff_boundary (B.sc 1) (cyclesMap g 1 z)).1 hz
  have hprev : (ComplexShape.up ℤ).prev 1 = 0 := by simp
  have hprevSurj : Function.Surjective (g.f ((ComplexShape.up ℤ).prev 1)) := hprev ▸ h0
  obtain ⟨a, rfl⟩ := hprevSurj b
  apply (class_zero_iff_boundary (A.sc 1) z).2
  refine ⟨a, h1 ?_⟩
  exact (CategoryTheory.congr_fun (g.comm _ 1) a).symm.trans
    (hb.trans (CategoryTheory.congr_fun (cyclesMap_i g 1) z))

end CochainComplex.ModuleProduct
