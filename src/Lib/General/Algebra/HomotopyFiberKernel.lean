module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Cohomology of the mapping fibre

For a cochain map `f : K ⟶ L`, Mathlib's `mappingCocone f` is its mapping cone
shifted by `-1`. The fibre triangle gives the exact sequence

`Hⁿ(K) ⟶ Hⁿ(L) ⟶ Hⁿ⁺¹(mappingCocone f) ⟶ Hⁿ⁺¹(K) ⟶ Hⁿ⁺¹(L)`.

When the first map is epi, the fibre projection identifies the middle object
with the kernel of the last map. In degree one for modules, the target of the
linear equivalence is the kernel submodule of the induced linear map.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex.mappingCocone

section Abelian

variable {C : Type*} [Category* C] [Abelian C]
  {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) [Epi (homologyMap f n)]

attribute [local instance] HasDerivedCategory.standard

/-- If `Hⁿ(f)` is epi, the fibre projection identifies degree `n + 1` cohomology
of the mapping cocone with the categorical kernel of `Hⁿ⁺¹(f)`. -/
noncomputable def homologyIsoKernel :
    (mappingCocone f).homology (n + 1) ≅ kernel (homologyMap f (n + 1)) := by
  have hT := DerivedCategory.mappingCocone_triangle_distinguished f
  have hδ := (homologyMap_exact₃_of_distTriang _ hT n (n + 1)).epi_f_iff.mp
    (show Epi (homologyMap f n) from inferInstance)
  have : Mono (homologyMap (triangle f).mor₁ (n + 1)) :=
    (homologyMap_exact₁_of_distTriang _ hT n (n + 1)).mono_g hδ
  exact (limit.isoLimitCone
    ⟨_, (homologyMap_exact₂_of_distTriang _ hT (n + 1)).fIsKernel⟩).symm

/-- The kernel inclusion composed with the comparison recovers the fibre projection
on cohomology. -/
@[reassoc (attr := simp)]
theorem homologyIsoKernel_hom_ι :
    (homologyIsoKernel f n).hom ≫ kernel.ι (homologyMap f (n + 1)) =
      homologyMap (fst f) (n + 1) :=
  limit.isoLimitCone_inv_π _ WalkingParallelPair.zero

end Abelian

section ModuleCat

universe u v

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}
  (f : K ⟶ L) (h₀ : Function.Surjective (homologyMap f 0))

/-- If `H⁰(f)` is surjective, `H¹(mappingCocone f)` is linearly equivalent to
the kernel submodule of `H¹(f)`. -/
noncomputable def h1EquivKer :
    (mappingCocone f).homology 1 ≃ₗ[R] (homologyMap f 1).hom.ker := by
  letI := (ModuleCat.epi_iff_surjective _).2 h₀
  exact ((homologyIsoKernel f 0) ≪≫ ModuleCat.kernelIsoKer (homologyMap f 1)).toLinearEquiv

/-- The value of the equivalence, viewed in `H¹(K)`, is `H¹(fst f)` on the given class. -/
@[simp]
theorem h1EquivKer_apply_val (x : (mappingCocone f).homology 1) :
    (h1EquivKer f h₀ x : K.homology 1) = homologyMap (fst f) 1 x := by
  have := (ModuleCat.epi_iff_surjective _).2 h₀
  exact ConcreteCategory.congr_hom
    (show ((homologyIsoKernel f 0) ≪≫ ModuleCat.kernelIsoKer (homologyMap f 1)).hom ≫
        ModuleCat.ofHom (homologyMap f 1).hom.ker.subtype = homologyMap (fst f) 1 by
      simp only [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype]
      exact homologyIsoKernel_hom_ι f 0) x

end ModuleCat

end CochainComplex.mappingCocone
