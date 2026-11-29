module

public import Mathlib.MeasureTheory.Group.Measure

/-!
# Right invariance of pushforward measures

A measurable surjective multiplicative homomorphism sends a right-invariant measure to a
right-invariant measure. This is used for the position group and the product of filling fibres.
-/

@[expose] public section

open MeasureTheory Measure Function

namespace New

/-- The pushforward of a right-invariant measure by a measurable surjective multiplicative
homomorphism is right-invariant. -/
lemma isMulRightInvariant_map {G H : Type*} [Mul G] [Mul H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul G] [MeasurableMul H]
    {μ : Measure G} [IsMulRightInvariant μ] (f : G →ₙ* H) (hf : Measurable f)
    (h_surj : Surjective f) : IsMulRightInvariant (Measure.map f μ) := by
  refine ⟨fun h ↦ ?_⟩
  rw [Measure.map_map (measurable_mul_const _) hf]
  obtain ⟨g, rfl⟩ := h_surj h
  conv_rhs => rw [← map_mul_right_eq_self μ g]
  rw [Measure.map_map hf (measurable_mul_const _)]
  congr 2
  ext y
  simp only [comp_apply, map_mul]

end New
