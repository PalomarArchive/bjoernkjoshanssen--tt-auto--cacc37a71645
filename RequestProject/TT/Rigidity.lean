module

public import RequestProject.TT.CompareRows

/-!
# Rigidity of the truth-table degrees

Every order automorphism has a Borel representative. The proof first obtains
a countable cover by candidates using masked arrays, then detects correct
candidates by a Borel test on sections of the comparison relation.
-/

public section

open Filter Topology OAI.TuringRigidity

namespace TT
namespace Rigidity

/-- A candidate has the right degree exactly when its comparison test
succeeds on a nonmeager set of lists in V. -/
theorem comparison_iff {F : Rows → Rows} {j : ℕ} {V : Set Rows}
    (ho : IsOpen V) (hne : V.Nonempty) {X Z : Oracle}
    (h : ∀ᶠ u in residual Rows, u ∈ V → compares F j X u Z) (Y : Oracle) :
    ttDegree Y = ttDegree Z ↔ ¬ ∀ᶠ u in residual Rows, u ∈ V → ¬ compares F j X u Y := by
  constructor
  · intro he hn
    obtain ⟨u, hu, h₁, h₂⟩ := hit (h.and hn) ho hne
    apply h₂ hu
    unfold compares
    rw [he]
    exact h₁ hu
  · intro hn
    by_contra he
    apply hn
    filter_upwards [h] with u hu hv hy
    exact he (Meet.unique hy (hu hv))

theorem measurable_correct {π : TTDegree ≃o TTDegree} {g : Family} (h : Covers π g)
    {f : Oracle → Oracle} (hf : Measurable f) :
    MeasurableSet {X | ttDegree (f X) = π (ttDegree X)} := by
  choose p hp using fun X => ttDegree_surjective (π (ttDegree X))
  obtain ⟨F, hF, j, V, ho, hne, good⟩ := compare_all h (p := p) hp
  let S : Set (Oracle × Rows) := {z | compares F j z.1 z.2 (f z.1)}
  have hs : MeasurableSet S := mCompares hF j measurable_fst measurable_snd
    (hf.comp measurable_fst)
  have eq : {X | ttDegree (f X) = π (ttDegree X)} = (small S V)ᶜ := by
    ext X
    change ttDegree (f X) = π (ttDegree X) ↔ _
    rw [← hp X]
    exact comparison_iff ho hne (good X) (f X)
  rw [eq]
  exact (measurable_small hs V ho).compl

theorem Covers.inducedByBorel {π : TTDegree ≃o TTDegree} {g : Family}
    (h : Covers π g) : InducedByBorel π := by
  obtain ⟨f, hf, hsel⟩ := select g (fun X Y => ttDegree Y = π (ttDegree X))
    h.measurable (fun e => measurable_correct h (h.measurable e))
  exact ⟨f, hf, fun X => hsel X (h.guess_image X)⟩

end Rigidity

/-- Every order automorphism of the truth-table degrees has a Borel representative. -/
theorem inducedByBorel (π : TTDegree ≃o TTDegree) : InducedByBorel π := by
  obtain ⟨_, h⟩ := Rigidity.exists_cover π
  exact h.inducedByBorel

/-- **Rigidity of the truth-table degrees.** Every order automorphism is the identity. -/
theorem rigidity (π : TTDegree ≃o TTDegree) : π = OrderIso.refl TTDegree :=
  eq_refl_of_inducedByBorel (inducedByBorel π)

end TT
