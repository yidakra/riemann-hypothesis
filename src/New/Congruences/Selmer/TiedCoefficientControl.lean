module

public import Lib.GaloisRep.Main.DivisibleSelmerModules
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.Module.Injective
public import New.Congruences.Selmer.TiedGroupRingClasses

/-!
# Specialization of finite-level tied Selmer classes

The coefficient map acts on the unique normalized representative. Its kernel consists of
classes with coefficients in the kernel, so the existing Fitting presentation computes
that kernel by evaluating at a single coefficient module.

For comparisons between different coefficient modules we construct a universal normalized
solution over a finite row quotient. Evaluation on that solution commutes with every
coefficient map. Finite presentation then gives flat scalar extension and lifting along
surjections onto flat coefficients.
-/

@[expose] public section
noncomputable section

namespace New.Selmer

section Equations

variable {E R n : Type} [Field E] [EmbeddedNumberField E] [CommRing R]
  [Fintype n] [DecidableEq n] (ρ : Gal(Ω/E) → Matrix n n R)
  (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n R))
  {B C : Type} [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- Apply a coefficient map to every coordinate of a Selmer solution. -/
def selmerCoeffMap (f : B →ₗ[R] C) : selmerModule ρ S L B →ₗ[R] selmerModule ρ S L C :=
  ((f.compLeft n).compLeft Gal(Ω/E)).restrict fun z hz ↦ by
    obtain ⟨heq, hlc⟩ := hz
    refine ⟨(comp_mem_obeying_iff f).2 (fun r hr i ↦ ?_), ?_⟩
    · rw [mem_obeying.1 heq r hr, Pi.zero_apply, map_zero]
    · exact (show IsLocallyConstant z from hlc).comp fun v : n → B ↦ f ∘ v

@[simp] theorem selmerCoeffMap_apply (f : B →ₗ[R] C) (z : selmerModule ρ S L B)
    (g : Gal(Ω/E)) (i : n) : (selmerCoeffMap ρ S L f z).val g i = f (z.val g i) := rfl

theorem selmerCoeffMap_injective (f : B →ₗ[R] C) (hf : Function.Injective f) :
    Function.Injective (selmerCoeffMap ρ S L f) :=
  selmerModuleMapOfInjective_injective ρ S L hf

/-- A normalized solution dies exactly when each coordinate belongs to the coefficient kernel. -/
theorem selmerCoeffMap_eq_zero_iff (f : B →ₗ[R] C) (z : selmerModule ρ S L B) :
    selmerCoeffMap ρ S L f z = 0 ↔ ∀ g i, z.val g i ∈ LinearMap.ker f := by
  constructor
  · intro hz g i
    exact congrArg (fun w : selmerModule ρ S L C ↦ w.val g i) hz
  · intro hz
    exact Subtype.ext (funext fun g ↦ funext fun i ↦ hz g i)

/-- Including the coefficient kernel identifies its solutions with the entire kernel. -/
def selmerCoeffKerEquiv (f : B →ₗ[R] C) :
    selmerModule ρ S L (LinearMap.ker f) ≃ₗ[R] LinearMap.ker (selmerCoeffMap ρ S L f) := by
  let inc := selmerCoeffMap ρ S L (LinearMap.ker f).subtype
  have him : LinearMap.range inc = LinearMap.ker (selmerCoeffMap ρ S L f) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (selmerCoeffMap_eq_zero_iff ρ S L f _).2 fun g i ↦ (w.val g i).property
    · intro hz
      have hval := (selmerCoeffMap_eq_zero_iff ρ S L f z).1 hz
      let w (g : Gal(Ω/E)) (i : n) : LinearMap.ker f := ⟨z.val g i, hval g i⟩
      have hw : w ∈ selmerModule ρ S L (LinearMap.ker f) :=
        (comp_mem_selmerModule_iff ρ S L (LinearMap.ker f).subtype_injective).1 z.property
      exact ⟨⟨w, hw⟩, rfl⟩
  have hinj := selmerCoeffMap_injective ρ S L _ (LinearMap.ker f).subtype_injective
  exact (LinearEquiv.ofInjective inc hinj).trans (LinearEquiv.ofEq _ _ him)

/-- Transport pointwise change of coefficients through the normalization equivalences. -/
def classCoeffMap {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (eB : selmerModule ρ S L B ≃ₗ[R] X) (eC : selmerModule ρ S L C ≃ₗ[R] Y)
    (f : B →ₗ[R] C) : X →ₗ[R] Y :=
  eC.toLinearMap ∘ₗ selmerCoeffMap ρ S L f ∘ₗ eB.symm.toLinearMap

variable {X Y K : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup K] [Module R K]
  (eB : selmerModule ρ S L B ≃ₗ[R] X) (eC : selmerModule ρ S L C ≃ₗ[R] Y)

theorem classCoeffMap_eq_zero_iff (f : B →ₗ[R] C) (x : X) :
    classCoeffMap ρ S L eB eC f x = 0 ↔ ∀ g i, (eB.symm x).val g i ∈ LinearMap.ker f := by
  simpa [classCoeffMap] using selmerCoeffMap_eq_zero_iff ρ S L f (eB.symm x)

theorem classCoeffMap_injective (f : B →ₗ[R] C) (hf : Function.Injective f) :
    Function.Injective (classCoeffMap ρ S L eB eC f) :=
  eC.injective.comp ((selmerCoeffMap_injective ρ S L f hf).comp eB.symm.injective)

/-- The canonical equivalence from kernel-coefficient classes is induced by inclusion. -/
def classCoeffKerEquiv (f : B →ₗ[R] C) (eK : selmerModule ρ S L (LinearMap.ker f) ≃ₗ[R] K) :
    K ≃ₗ[R] LinearMap.ker (classCoeffMap ρ S L eB eC f) := by
  let u := (eK.symm.trans (selmerCoeffKerEquiv ρ S L f))
  refine u.trans (eB.submoduleMap _ |>.trans (LinearEquiv.ofEq _ _ ?_))
  ext x
  rw [Submodule.mem_map_equiv]
  exact (eC.map_eq_zero_iff).symm

theorem classCoeffMap_surjective_of_section (f : B →ₗ[R] C) (s : C →ₗ[R] B)
    (hs : Function.RightInverse s f) : Function.Surjective (classCoeffMap ρ S L eB eC f) := by
  intro y
  refine ⟨classCoeffMap ρ S L eC eB s y, ?_⟩
  apply eC.symm.injective
  simp only [classCoeffMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact Subtype.ext (funext fun g ↦ funext fun i ↦ hs ((eC.symm y).val g i))

end Equations

section UniversalSolution

open Matrix.Module Module Submodule TensorProduct
open scoped Classical

variable {R E n : Type} [CommRing R] [Field E] [EmbeddedNumberField E]
  [Fintype n] [DecidableEq n]
  (τ : Gal(Ω/E) →* Matrix n n R) (S : Set (FinPlace E))
  (L : Set (Gal(Ω/E) →₀ Matrix n n R))

/-- Evaluating a map on the coordinates of a fixed solution gives a solution functorially. -/
def evalSelmer {Q : Type} [AddCommGroup Q] [Module R Q] (u : selmerModule τ S L Q)
    (B : Type) [AddCommGroup B] [Module R B] : (Q →ₗ[R] B) →ₗ[R] selmerModule τ S L B where
  toFun f := selmerCoeffMap τ S L f u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All solutions are evaluations of a single solution over a finite row quotient. -/
theorem exists_universalSelmerSolution (hτ : IsLocallyConstant ⇑τ) (hS : S.Finite)
    (m : ℕ) [NeZero m] (hm : (m : R) = 0) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q)
      (u : selmerModule τ S L Q),
      ∀ (B : Type) [AddCommGroup B] [Module R B], Function.Bijective (evalSelmer τ S L u B) := by
  let U : OpenSubgroup Gal(Ω/E) := ⟨τ.ker, hτ.isOpen_fiber 1⟩
  obtain ⟨H, hH⟩ := exists_openNormalSubgroup_forall_eq_zero U m hS
  let G := Gal(Ω/E) ⧸ H.toSubgroup
  let : Fintype G := Fintype.ofFinite _
  let π : Gal(Ω/E) → G := QuotientGroup.mk
  let rels := cocycleRelations ⇑τ ∪ (fun g ↦ Finsupp.single g 1) '' inertiaAbove Sᶜ ∪ L
  let A := relationMatrix π rels
  let P := rowLattice A 0
  let Q := (G × n → R) ⧸ P
  let basisClass (c : G × n) : Q := P.mkQ (Pi.single c 1)
  let sol (B : Type) [AddCommGroup B] [Module R B] :=
    (matrixKernelEquivHomRowLattice A 0 B (fun _ ↦ zero_smul _ _)).symm
  have eval_basis (B : Type) [AddCommGroup B] [Module R B] (f : Q →ₗ[R] B) (c : G × n) :
      (sol B f).val c = f (basisClass c) :=
    Submodule.coe_orthogonalPiEquiv_symm_apply P f c
  have pull_mem (B : Type) [AddCommGroup B] [Module R B] (w : G × n → B) :
      w ∈ matrixKernel A B ↔ (fun g i ↦ w (π g, i)) ∈ selmerModule τ S L B := by
    have hlc : IsLocallyConstant (fun g i ↦ w (π g, i)) :=
      (IsLocallyConstant.of_discrete w.curry).comp_continuous QuotientGroup.continuous_mk
    suffices w ∈ matrixKernel A B ↔ (fun g i ↦ w (π g, i)) ∈ obeying rels B by
      exact this.trans (and_iff_left hlc).symm
    have hid (r : Gal(Ω/E) →₀ Matrix n n R) : mapRel (RingHom.id R) r = r := by
      ext g i j
      rfl
    have hmap : (mapRel (RingHom.id R) : (Gal(Ω/E) →₀ Matrix n n R) → _) = id := funext hid
    simpa [A, hmap, Matrix.map_id] using mem_matrixKernel_relationMatrix π rels (RingHom.id R) w
  have hid : (sol Q LinearMap.id).val = basisClass := funext (eval_basis Q LinearMap.id)
  let u : selmerModule τ S L Q := ⟨fun g i ↦ basisClass (π g, i),
    (pull_mem Q _).1 (hid ▸ (sol Q LinearMap.id).property)⟩
  refine ⟨Q, inferInstance, inferInstance, inferInstance, u, fun B _ _ ↦ ⟨?_, ?_⟩⟩
  · intro f f' he
    apply (sol B).injective
    apply Subtype.ext
    funext c
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective c.1
    have hc := congrArg (fun z : selmerModule τ S L B ↦ z.val g c.2) he
    change f (basisClass (π g, c.2)) = f' (basisClass (π g, c.2)) at hc
    rw [eval_basis, eval_basis]
    simpa only [show π g = c.1 from hg] using hc
  · intro z
    obtain ⟨hcoc, hunr, -, hlc⟩ := mem_selmerModule_iff.1 z.property
    have hvanish (t : H.toSubgroup) : z.val t = 0 := by
      apply hH (n → B) (fun b ↦ by rw [← Nat.cast_smul_eq_nsmul R, hm, zero_smul])
        z.val hlc _ hunr t t.property
      intro g hg g' _
      rw [hcoc, show τ g = 1 from hg, one_smul]
    let w (c : G × n) : B := z.val c.1.out c.2
    have hw (g : Gal(Ω/E)) : z.val (π g).out = z.val g := by
      obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul H.toSubgroup g
      change z.val (Quotient.out (QuotientGroup.mk g : G)) = _
      rw [ht, hcoc, hvanish, smul_zero, add_zero]
    have he : (fun g i ↦ w (π g, i)) = z.val := funext fun g ↦ hw g
    let v : matrixKernel A B := ⟨w, (pull_mem B w).2 (he ▸ z.property)⟩
    refine ⟨(sol B).symm v, Subtype.ext (funext fun g ↦ funext fun i ↦ ?_)⟩
    change (sol B).symm v (basisClass (π g, i)) = _
    rw [← eval_basis, LinearEquiv.apply_symm_apply]
    exact congrFun (hw g) i

end UniversalSolution

section HomControl

open Module TensorProduct

variable {R E n : Type} [CommRing R] [Field E] [EmbeddedNumberField E]
  [Fintype n] [DecidableEq n] (τ : Gal(Ω/E) →* Matrix n n R) (S : Set (FinPlace E))
  (L : Set (Gal(Ω/E) →₀ Matrix n n R))
  {Q : Type} [AddCommGroup Q] [Module R Q] (u : selmerModule τ S L Q)
  (hu : ∀ (B : Type) [AddCommGroup B] [Module R B], Function.Bijective (evalSelmer τ S L u B))
  {B C X Y : Type} [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/-- A universal solution identifies an actual coefficient map with postcomposition. -/
def homEquivClasses (e : selmerModule τ S L B ≃ₗ[R] X) : (Q →ₗ[R] B) ≃ₗ[R] X :=
  (LinearEquiv.ofBijective _ (hu B)).trans e

theorem classCoeffMap_homEquivClasses (eB : selmerModule τ S L B ≃ₗ[R] X)
    (eC : selmerModule τ S L C ≃ₗ[R] Y) (f : B →ₗ[R] C) (p : Q →ₗ[R] B) :
    classCoeffMap τ S L eB eC f (homEquivClasses τ S L u hu eB p) =
      homEquivClasses τ S L u hu eC (f.comp p) := by
  change eC (selmerCoeffMap τ S L f (eB.symm (eB _))) = _
  rw [eB.symm_apply_apply]
  rfl

/-- In natural Hom coordinates the specialization kernel is given by range containment. -/
theorem classCoeffMap_hom_eq_zero_iff (eB : selmerModule τ S L B ≃ₗ[R] X)
    (eC : selmerModule τ S L C ≃ₗ[R] Y) (f : B →ₗ[R] C) (p : Q →ₗ[R] B) :
    classCoeffMap τ S L eB eC f (homEquivClasses τ S L u hu eB p) = 0 ↔
      LinearMap.range p ≤ LinearMap.ker f := by
  rw [classCoeffMap_homEquivClasses, LinearEquiv.map_eq_zero_iff, LinearMap.range_le_ker_iff]

/-- A target class lifts exactly when its functional lifts along the coefficient map. -/
theorem classCoeffMap_mem_range_iff (eB : selmerModule τ S L B ≃ₗ[R] X)
    (eC : selmerModule τ S L C ≃ₗ[R] Y) (f : B →ₗ[R] C) (y : Y) :
    y ∈ LinearMap.range (classCoeffMap τ S L eB eC f) ↔
      ∃ p : Q →ₗ[R] B, f.comp p = (homEquivClasses τ S L u hu eC).symm y := by
  let b := homEquivClasses τ S L u hu eB
  let c := homEquivClasses τ S L u hu eC
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := b.surjective x
    exact ⟨p, c.injective (by simpa [b, c] using
      (classCoeffMap_homEquivClasses τ S L u hu eB eC f p).symm)⟩
  · rintro ⟨p, hp⟩
    exact ⟨b p, (classCoeffMap_homEquivClasses τ S L u hu eB eC f p).trans
      ((congrArg c hp).trans (c.apply_symm_apply y))⟩

include hu

theorem classCoeffMap_surjective_of_projective [Projective R Q]
    (eB : selmerModule τ S L B ≃ₗ[R] X) (eC : selmerModule τ S L C ≃ₗ[R] Y)
    (f : B →ₗ[R] C) (hf : Function.Surjective f) :
    Function.Surjective (classCoeffMap τ S L eB eC f) := fun y ↦
  (classCoeffMap_mem_range_iff τ S L u hu eB eC f y).2 (projective_lifting_property f _ hf)

/-- A surjection onto flat coefficients lifts maps from a finitely presented source. -/
theorem classCoeffMap_surjective_of_flat_target [FinitePresentation R Q] [Flat R C]
    (eB : selmerModule τ S L B ≃ₗ[R] X) (eC : selmerModule τ S L C ≃ₗ[R] Y)
    (f : B →ₗ[R] C) (hf : Function.Surjective f) :
    Function.Surjective (classCoeffMap τ S L eB eC f) := by
  intro y
  apply (classCoeffMap_mem_range_iff τ S L u hu eB eC f y).2
  obtain ⟨k, a, b, hb⟩ := Flat.exists_factorization_of_finitePresentation
    ((homEquivClasses τ S L u hu eC).symm y)
  obtain ⟨c, hc⟩ := projective_lifting_property f b hf
  exact ⟨c.comp a, by rw [hb, ← hc]; rfl⟩

/-- For a flat algebra and a finitely presented source, extension of scalars on the class
module is computed on every normalized coordinate by the pure tensor formula. -/
theorem exists_flatClassEquiv [FinitePresentation R Q] (A : Type) [CommRing A] [Algebra R A]
    [Flat R A] (eB : selmerModule τ S L B ≃ₗ[R] X)
    (eA : selmerModule τ S L (A ⊗[R] B) ≃ₗ[R] Y) :
    ∃ v : A ⊗[R] X ≃ₗ[R] Y, ∀ (a : A) (x : X) (g : Gal(Ω/E)) (i : n),
      (eA.symm (v (a ⊗ₜ[R] x))).val g i = a ⊗ₜ[R] (eB.symm x).val g i := by
  let b := homEquivClasses τ S L u hu eB
  let c := homEquivClasses τ S L u hu eA
  let h := FinitePresentation.isBaseChange_map R Q B A
  let lift := (LinearMap.liftBaseChangeEquiv (R := R) (M := Q) (N := A ⊗[R] B) A).symm
  let w := ((b.symm.baseChange R A).trans h.equiv).trans lift
  refine ⟨(w.restrictScalars R).trans c, ?_⟩
  intro a x g i
  obtain ⟨p, rfl⟩ := b.surjective x
  simp only [w, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply, IsBaseChange.equiv_tmul, lift]
  change (eA.symm (eA _)).val g i = a ⊗ₜ[R] (eB.symm (eB _)).val g i
  rw [eA.symm_apply_apply, eB.symm_apply_apply]
  change (a • (LinearMap.baseChange A p)) (1 ⊗ₜ[R] u.val g i) = a ⊗ₜ[R] p (u.val g i)
  simp [TensorProduct.smul_tmul']

end HomControl

section Tied

open Matrix.Module TiedLocal Module TensorProduct
open scoped Classical

variable {ℓ M N : ℕ} [ThePrime ℓ] {E O n ι : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  {S₀ J I : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {P₀ : FinPlace E}
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}
  (T : SelmerDatum ℓ S₀ g₀ O n) (hJ : IsTiedPrimes ℓ S₀ V W N P₀ J d)
  (hIJ : I ⊆ J) (hV : ∀ g, V i g → reduceModPow ℓ M T.ρ g = 1)

local notation3 (prettyPrint := false) "Rₜ" => LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i
local notation3 (prettyPrint := false) "πₜ" => Ideal.Quotient.mk (tiedLevelIdeal M hJ I i)
local notation3 (prettyPrint := false) "τₜ" => (πₜ).mapMatrix.toMonoidHom.comp
  (finiteLevelTwist ℓ M (fun j : J ↦ (d j).1.character) T.ρ)
local notation3 (prettyPrint := false) "Sₜ" => (unionWithConj T.places J : Set (FinPlace E))
local notation3 (prettyPrint := false) "Lₜ" => (mapRel ((πₜ).comp (levelCoefficientMap O J (ℓ ^ N) ℓ M)) ''
  (T.localRelations ∪ tieRelations I d i) ∪ {Finsupp.single T.γ 1})

variable {B C : Type} [AddCommGroup B] [Module (_ ⧸ tiedLevelIdeal M hJ I i) B]
  [AddCommGroup C] [Module (_ ⧸ tiedLevelIdeal M hJ I i) C]

/-- Coefficient specialization on the image in continuous H¹. -/
def SelmerDatum.tiedClassCoeffMap (f : B →ₗ[Rₜ] C) :
    T.tiedGroupRingClasses (M := M) hJ I i B →ₗ[Rₜ] T.tiedGroupRingClasses (M := M) hJ I i C :=
  classCoeffMap _ _ _ (T.tiedGroupRingEquivClasses hJ hIJ hV B)
    (T.tiedGroupRingEquivClasses hJ hIJ hV C) f

local notation3 (prettyPrint := false) "𝒞" => T.tiedClassCoeffMap hJ hIJ hV
local notation3 (prettyPrint := false) "ε" => T.tiedGroupRingEquivClasses hJ hIJ hV

@[simp] theorem SelmerDatum.tiedClassCoeffMap_normalized (f : B →ₗ[Rₜ] C)
    (x : T.tiedGroupRingClasses (M := M) hJ I i B) (g : Gal(Ω/E)) (j : n) :
    ((ε C).symm (𝒞 f x)).val g j = f (((ε B).symm x).val g j) := by
  change ((ε C).symm ((ε C) _)).val g j = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem SelmerDatum.tiedClassCoeffMap_eq_zero_iff (f : B →ₗ[Rₜ] C)
    (x : T.tiedGroupRingClasses (M := M) hJ I i B) :
    𝒞 f x = 0 ↔ ∀ g j, ((ε B).symm x).val g j ∈ LinearMap.ker f :=
  classCoeffMap_eq_zero_iff _ _ _ _ _ _ _

theorem SelmerDatum.tiedClassCoeffMap_injective (f : B →ₗ[Rₜ] C) (hf : Function.Injective f) :
    Function.Injective (𝒞 f) := classCoeffMap_injective _ _ _ _ _ _ hf

/-- Inclusion of kernel coefficients identifies their classes with the specialization kernel. -/
def SelmerDatum.tiedClassCoeffKerEquiv (f : B →ₗ[Rₜ] C) :
    T.tiedGroupRingClasses (M := M) hJ I i (LinearMap.ker f) ≃ₗ[Rₜ] LinearMap.ker (𝒞 f) :=
  classCoeffKerEquiv _ _ _ _ _ f (ε (LinearMap.ker f))

theorem SelmerDatum.tiedClassCoeffKerEquiv_apply (f : B →ₗ[Rₜ] C)
    (x : T.tiedGroupRingClasses (M := M) hJ I i (LinearMap.ker f)) :
    (T.tiedClassCoeffKerEquiv hJ hIJ hV f x).val = 𝒞 (LinearMap.ker f).subtype x := rfl

theorem SelmerDatum.tiedClassCoeffMap_exact (f : B →ₗ[Rₜ] C) :
    Function.Exact (𝒞 (LinearMap.ker f).subtype) (𝒞 f) := by
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (T.tiedClassCoeffKerEquiv hJ hIJ hV f).surjective ⟨x, hx⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  · rintro ⟨w, rfl⟩
    exact (T.tiedClassCoeffKerEquiv hJ hIJ hV f w).property

/-- A surjective coefficient map with injective kernel splits and lifts every tied class. -/
theorem SelmerDatum.tiedClassCoeffMap_surjective_of_injective_ker (f : B →ₗ[Rₜ] C)
    [Module.Injective Rₜ (LinearMap.ker f)] (hf : Function.Surjective f) :
    Function.Surjective (𝒞 f) := by
  have hr := Module.Injective.extension_property Rₜ (LinearMap.ker f) (LinearMap.ker f) B
    (LinearMap.ker f).subtype (LinearMap.ker f).subtype_injective LinearMap.id
  obtain ⟨s, hs⟩ := (((LinearMap.exact_subtype_ker_map f).split_tfae
    (LinearMap.ker f).subtype_injective hf).out 1 2 rfl rfl).mpr hr
  exact classCoeffMap_surjective_of_section _ _ _ (ε B) (ε C) f s (LinearMap.congr_fun hs)

/-- With any witness of the existing class presentation, its Hom description at the
coefficient kernel computes the kernel of the actual map on classes. -/
def SelmerDatum.tiedClassCoeffKerEquivHom {Q : Type} [AddCommGroup Q] [Module Rₜ Q]
    (f : B →ₗ[Rₜ] C)
    (e : T.tiedGroupRingClasses (M := M) hJ I i (LinearMap.ker f) ≃ₗ[Rₜ] (Q →ₗ[Rₜ] LinearMap.ker f)) :
    LinearMap.ker (𝒞 f) ≃ₗ[Rₜ] (Q →ₗ[Rₜ] LinearMap.ker f) :=
  (T.tiedClassCoeffKerEquiv hJ hIJ hV f).symm.trans e

/-- The same finite module from the presentation works for all specialization kernels. -/
theorem SelmerDatum.exists_tiedClassCoeffKerHom :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module Rₜ Q) (_ : Module.Finite Rₜ Q),
      ∀ (B C : Type) [AddCommGroup B] [Module Rₜ B] [AddCommGroup C] [Module Rₜ C]
        (f : B →ₗ[Rₜ] C), Nonempty (LinearMap.ker (𝒞 f) ≃ₗ[Rₜ] (Q →ₗ[Rₜ] LinearMap.ker f)) := by
  obtain ⟨Q, _, _, hfin, _, _, _, hHom⟩ := T.exists_tiedGroupRing_selmerClass_presentation hJ hIJ hV
  exact ⟨Q, inferInstance, inferInstance, hfin, fun _ _ _ _ _ _ f ↦
    (hHom (LinearMap.ker f)).map (T.tiedClassCoeffKerEquivHom hJ hIJ hV f)⟩

/-- A finitely presented module with a universal normalized solution for this tied datum. -/
theorem SelmerDatum.exists_tiedUniversalSolution :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module Rₜ Q) (_ : FinitePresentation Rₜ Q)
      (u : selmerModule τₜ Sₜ Lₜ Q),
      ∀ (B : Type) [AddCommGroup B] [Module Rₜ B], Function.Bijective (evalSelmer τₜ Sₜ Lₜ u B) := by
  let D := QuotSpan (ℓ ^ M : O)
  have hlevel : (ℓ ^ M : D) = 0 := by
    simpa [D, nsmul_eq_mul] using nsmul_quot_eq_zero (a := (ℓ ^ M : O)) dvd_rfl (1 : D)
  have hm : ((ℓ ^ M : ℕ) : Rₜ) = 0 := by
    simpa only [Nat.cast_pow, map_pow, map_natCast, map_zero] using
      congrArg ((πₜ).comp (algebraMap D _)) hlevel
  have hτ := (isLocallyConstant_finiteLevelTwist
    (fun j : J ↦ (hJ.isAuxPrimeDataAt j j.property).isLocallyConstant)
    (T.isLocallyConstant M)).comp (πₜ).mapMatrix
  obtain ⟨Q, _, _, _, u, hu⟩ := exists_universalSelmerSolution τₜ Sₜ Lₜ hτ
    (Finset.finite_toSet _) (ℓ ^ M) hm
  have : IsNoetherianRing (LevelGroupRing O J (ℓ ^ N) ℓ M) :=
    isNoetherianRing_of_surjective (MvPolynomial J D) _ (PeriodGroupRing.toGroupRing D J (ℓ ^ N))
      (PeriodGroupRing.toGroupRing_surjective D J (ℓ ^ N))
  exact ⟨Q, inferInstance, inferInstance, finitePresentation_of_finite Rₜ Q, u, hu⟩

/-- The actual tied coefficient maps are simultaneously postcomposition on Hom. -/
theorem SelmerDatum.exists_tiedClassHom_natural :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module Rₜ Q) (_ : FinitePresentation Rₜ Q)
      (e : ∀ (B : Type) [AddCommGroup B] [Module Rₜ B],
        (Q →ₗ[Rₜ] B) ≃ₗ[Rₜ] T.tiedGroupRingClasses (M := M) hJ I i B),
      ∀ (B C : Type) [AddCommGroup B] [Module Rₜ B] [AddCommGroup C] [Module Rₜ C]
        (f : B →ₗ[Rₜ] C) (p : Q →ₗ[Rₜ] B), 𝒞 f (e B p) = e C (f.comp p) := by
  obtain ⟨Q, _, _, hfp, u, hu⟩ := T.exists_tiedUniversalSolution (M := M) (I := I) (i := i) hJ
  exact ⟨Q, inferInstance, inferInstance, hfp, fun B _ _ ↦ homEquivClasses _ _ _ u hu (ε B),
    fun B C _ _ _ _ f p ↦ classCoeffMap_homEquivClasses _ _ _ u hu (ε B) (ε C) f p⟩

theorem SelmerDatum.tiedClassCoeffMap_surjective_of_flat_target [Flat Rₜ C]
    (f : B →ₗ[Rₜ] C) (hf : Function.Surjective f) : Function.Surjective (𝒞 f) := by
  obtain ⟨Q, _, _, _, u, hu⟩ := T.exists_tiedUniversalSolution (M := M) (I := I) (i := i) hJ
  exact classCoeffMap_surjective_of_flat_target _ _ _ u hu (ε B) (ε C) f hf

/-- Flat scalar extension commutes with tied classes. The formula specifies the map on all
pure tensors and all normalized coordinates. -/
theorem SelmerDatum.exists_tiedFlatClassEquiv (A : Type) [CommRing A] [Algebra Rₜ A]
    [Flat Rₜ A] (B : Type) [AddCommGroup B] [Module Rₜ B] :
    ∃ v : A ⊗[Rₜ] T.tiedGroupRingClasses (M := M) hJ I i B ≃ₗ[Rₜ]
        T.tiedGroupRingClasses (M := M) hJ I i (A ⊗[Rₜ] B),
      ∀ (a : A) (x : T.tiedGroupRingClasses (M := M) hJ I i B) (g : Gal(Ω/E)) (j : n),
        ((ε (A ⊗[Rₜ] B)).symm (v (a ⊗ₜ[Rₜ] x))).val g j = a ⊗ₜ[Rₜ] ((ε B).symm x).val g j := by
  obtain ⟨Q, _, _, _, u, hu⟩ := T.exists_tiedUniversalSolution (M := M) (I := I) (i := i) hJ
  exact exists_flatClassEquiv _ _ _ u hu A (ε B) (ε (A ⊗[Rₜ] B))

section Quotient

variable (B : Type) [AddCommGroup B] [Module (_ ⧸ tiedLevelIdeal M hJ I i) B]
  (a : Ideal (LevelGroupRing O J (ℓ ^ N) ℓ M ⧸ tiedLevelIdeal M hJ I i))
local notation3 (prettyPrint := false) "Xₜ" => T.tiedGroupRingClasses (M := M) hJ I i B
local notation3 (prettyPrint := false) "aB" => a • (⊤ : Submodule Rₜ B)
local notation3 (prettyPrint := false) "aX" => a • (⊤ : Submodule Rₜ Xₜ)

theorem SelmerDatum.smul_top_le_ker_tiedClassCoeffMap : aX ≤ LinearMap.ker (𝒞 (aB).mkQ) := by
  refine Submodule.smul_le.mpr fun r hr x _ ↦ (T.tiedClassCoeffMap_eq_zero_iff hJ hIJ hV _ _).2 ?_
  intro g j
  rw [Submodule.ker_mkQ, map_smul]
  exact Submodule.smul_mem_smul hr (Submodule.mem_top : ((ε B).symm x).val g j ∈ ⊤)

/-- The residue comparison from classes modulo the ideal to classes over residue coefficients. -/
def SelmerDatum.tiedClassReduction : Xₜ ⧸ aX →ₗ[Rₜ]
    T.tiedGroupRingClasses (M := M) hJ I i (B ⧸ aB) :=
  (aX).liftQ (𝒞 (aB).mkQ) (T.smul_top_le_ker_tiedClassCoeffMap hJ hIJ hV B a)

/-- Its kernel is the image, modulo ideal multiples, of all classes with values in the ideal. -/
theorem SelmerDatum.ker_tiedClassReduction :
    LinearMap.ker (T.tiedClassReduction hJ hIJ hV B a) =
      (LinearMap.ker (𝒞 (aB).mkQ)).map (aX).mkQ :=
  Submodule.ker_liftQ _ _ _

theorem SelmerDatum.tiedClassReduction_injective_iff :
    Function.Injective (T.tiedClassReduction hJ hIJ hV B a) ↔ LinearMap.ker (𝒞 (aB).mkQ) = aX := by
  rw [← LinearMap.ker_eq_bot, T.ker_tiedClassReduction, eq_bot_iff, Submodule.map_le_iff_le_comap,
    Submodule.comap_bot, Submodule.ker_mkQ]
  exact ⟨fun h ↦ le_antisymm h (T.smul_top_le_ker_tiedClassCoeffMap hJ hIJ hV B a), fun h ↦ h.le⟩

end Quotient
end Tied

end New.Selmer
