module

public import Lib.ClassField.GaloisCohomology.Cohomology
public import Lib.ClassField.GaloisCohomology.TameSelmerCocycles

/-! # Normalizing RH matrix Selmer equations with arbitrary coefficient modules -/

@[expose] public section

noncomputable section

namespace New.Selmer

open Matrix.Module

/-- The class map is linear on cocycles that vanish at the normalizing element. -/
def normalizedEquivClasses {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : DiscreteModule R G) (W : Submodule R (Z1 A.ρ)) {γ : G} {c : R}
    (hW : B1 A.ρ ≤ W) (hγ : ∀ b : A, A.ρ γ b = c • b) (hc : IsUnit (c - 1)) :
    ↥(W ⊓ vanishingAt A.ρ γ) ≃ₗ[R] W.map A.π₁ := by
  let u := infVanishingAtEquivMap (W := W.toAddSubgroup) hγ hc A.continuous_orbit
    A.π₁.toAddMonoidHom (congrArg Submodule.toAddSubgroup A.ker_π₁)
    ((Submodule.toAddSubgroup_le _ _).2 hW)
  exact { u with map_smul' := fun c z ↦ Subtype.ext (A.π₁.map_smul c z.val) }

variable {E R n : Type} [Field E] [EmbeddedNumberField E] [CommRing R]
  [Fintype n] [DecidableEq n] (τ : Gal(Ω/E) →* Matrix n n R)
  (hτ : IsLocallyConstant ⇑τ) (B : Type) [AddCommGroup B] [Module R B]

/-- The discrete module on `Bⁿ` induced by the locally constant matrix representation. -/
abbrev matrixDiscreteModule : DiscreteModule R Gal(Ω/E) :=
  letI : TopologicalSpace (n → B) := ⊥
  haveI : DiscreteTopology (n → B) := ⟨rfl⟩
  .of (actionRep R (n → B) τ) (continuous_prod_of_discrete_right.2 fun b ↦
    (hτ.comp (fun t : Matrix n n R ↦ t • b)).continuous)

variable (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n R))

local instance : TopologicalSpace (n → B) := ⊥
local instance : DiscreteTopology (n → B) := ⟨rfl⟩

/-- RH's local Selmer equations as a submodule of continuous cocycles. -/
abbrev matrixSelmerCocycles : Submodule R (Z1 (matrixDiscreteModule τ hτ B).ρ) :=
  (selmerModule τ S L B).comap (Z1 (matrixDiscreteModule τ hτ B).ρ).subtype

/-- Every solution of RH's Selmer equations is a continuous cocycle for the discrete module. -/
theorem matrixSelmer_le_Z1 : selmerModule τ S L B ≤ Z1 (matrixDiscreteModule τ hτ B).ρ := by
  intro z hz
  obtain ⟨hadd, -, -, hconst⟩ := mem_selmerModule_iff.mp hz
  exact ⟨hconst.continuous, hadd⟩

/-- Adding the singleton identity-matrix relation imposes vanishing at `γ`. -/
theorem mem_matrixSelmer_single_iff (γ : Gal(Ω/E)) (z : Gal(Ω/E) → n → B) :
    z ∈ selmerModule τ S (L ∪ {Finsupp.single γ 1}) B ↔
      z ∈ selmerModule τ S L B ∧ z γ = 0 := by
  simp only [mem_selmerModule_iff, mem_obeying, Set.forall_mem_union, Set.forall_mem_singleton]
  simp only [relEval_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  tauto

/-- Sending a solution of the normalized Selmer equations to its cohomology class gives a
linear equivalence onto the image of the unnormalized equations in continuous H¹. -/
def matrixSelmerEquivClasses {γ : Gal(Ω/E)} {c : R} (hγ : τ γ = c • 1) (hc : IsUnit (c - 1))
    (hW : B1 (matrixDiscreteModule τ hτ B).ρ ≤ matrixSelmerCocycles τ hτ B S L) :
    selmerModule τ S (L ∪ {Finsupp.single γ 1}) B ≃ₗ[R]
      (matrixSelmerCocycles τ hτ B S L).map (matrixDiscreteModule τ hτ B).π₁ := by
  let A := matrixDiscreteModule τ hτ B
  let W := matrixSelmerCocycles τ hτ B S L
  have hv (b : A) : A.ρ γ b = c • b := by
    change τ γ • b = _
    rw [hγ, smul_assoc, one_smul]
  have hnorm : (selmerModule τ S (L ∪ {Finsupp.single γ 1}) B).comap (Z1 A.ρ).subtype =
      W ⊓ vanishingAt A.ρ γ := by
    ext z
    exact mem_matrixSelmer_single_iff τ B S L γ z
  exact (Submodule.comapSubtypeEquivOfLe (matrixSelmer_le_Z1 τ hτ B S _)).symm.trans <|
    (LinearEquiv.ofEq _ _ hnorm).trans (normalizedEquivClasses A W hW hv hc)

/-- On a solution, the equivalence is the ordinary class map. -/
@[simp] theorem matrixSelmerEquivClasses_apply {γ : Gal(Ω/E)} {c : R}
    (hγ : τ γ = c • 1) (hc : IsUnit (c - 1))
    (hW : B1 (matrixDiscreteModule τ hτ B).ρ ≤ matrixSelmerCocycles τ hτ B S L)
    (z : selmerModule τ S (L ∪ {Finsupp.single γ 1}) B) :
    (matrixSelmerEquivClasses τ hτ B S L hγ hc hW z : (matrixDiscreteModule τ hτ B).H 1) =
      (matrixDiscreteModule τ hτ B).π₁ ⟨z, matrixSelmer_le_Z1 τ hτ B S _ z.property⟩ := rfl

end New.Selmer
