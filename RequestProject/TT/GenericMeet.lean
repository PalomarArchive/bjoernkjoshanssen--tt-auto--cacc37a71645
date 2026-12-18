module

public import RequestProject.TT.Inverse

/-!
# Existing meets of truth-table degrees

A Borel test and selector for binary meets, and a category criterion for their
existence. No lattice structure on the tt-degrees is assumed.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity

namespace TT.Rigidity

/-- Codes here form a countable set. An effective enumeration is unnecessary. -/
abbrev Code := {Φ : Oracle → Oracle // IsTTFunctional Φ}

scoped instance : Nonempty Code := ⟨⟨id, isTTFunctional_id⟩⟩

/-- The universal property of a meet, expressed on degrees. -/
def Meet (a b c : TTDegree) : Prop := ∀ d, d ≤ c ↔ d ≤ a ∧ d ≤ b

theorem Meet.unique {a b c d : TTDegree} (h : Meet a b c) (k : Meet a b d) : c = d :=
  le_antisymm ((k _).mpr ((h _).mp le_rfl)) ((h _).mpr ((k _).mp le_rfl))

theorem Meet.map {a b c : TTDegree} (h : Meet a b c) (π : TTDegree ≃o TTDegree) :
    Meet (π a) (π b) (π c) := by
  intro d
  obtain ⟨e, rfl⟩ := π.surjective d
  simp only [π.le_iff_le, h e]

theorem join_le (A B : Oracle) (d : TTDegree) :
    ttDegree (ojoin A B) ≤ d ↔ ttDegree A ≤ d ∧ ttDegree B ≤ d := by
  obtain ⟨D, rfl⟩ := ttDegree_surjective d
  exact ⟨fun h => ⟨(ttReducible_ojoin_left _ _).trans h,
    (ttReducible_ojoin_right _ _).trans h⟩, fun h => ojoin_ttReducible h.1 h.2⟩

theorem map_join {π : TTDegree ≃o TTDegree} {A B A' B' : Oracle}
    (h : ttDegree A' = π (ttDegree A)) (k : ttDegree B' = π (ttDegree B)) :
    ttDegree (ojoin A' B') = π (ttDegree (ojoin A B)) := by
  apply eq_of_forall_ge_iff
  intro d
  obtain ⟨e, rfl⟩ := π.surjective d
  rw [join_le, h, k, π.le_iff_le, π.le_iff_le, π.le_iff_le, join_le]

theorem meet_iff (A B C : Oracle) :
    Meet (ttDegree A) (ttDegree B) (ttDegree C) ↔
      (TTReducible C A ∧ TTReducible C B) ∧
      ∀ e : Code, TTReducible (e.val A) B → TTReducible (e.val A) C := by
  constructor
  · intro h
    exact ⟨(h _).mp le_rfl, fun e he =>
      (h (ttDegree (e.val A))).mpr ⟨ttReducible_of_isTTFunctional e.property A, he⟩⟩
  · rintro ⟨⟨h, k⟩, hmax⟩ d
    obtain ⟨D, rfl⟩ := ttDegree_surjective d
    simp only [ttDegree_le_iff]
    refine ⟨fun l => ⟨l.trans h, l.trans k⟩, ?_⟩
    rintro ⟨⟨Φ, hΦ, rfl⟩, hB⟩
    exact hmax ⟨Φ, hΦ⟩ hB

section Borel

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]

theorem mAll {P : ι → Ω → Prop} (h : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem mEx {P : ι → Ω → Prop} (h : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∃ i, P i x} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

theorem mImp {P Q : Ω → Prop} (h : MeasurableSet {x | P x}) (k : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  simp only [imp_iff_not_or]
  exact h.compl.union k

variable {A B C : Ω → Oracle}

theorem mRed (a : Measurable A) (b : Measurable B) :
    MeasurableSet {x | TTReducible (A x) (B x)} := by
  have he : ∀ x, TTReducible (A x) (B x) ↔ ∃ e : Code, e.val (B x) = A x := by
    intro x
    exact ⟨fun ⟨Φ, h, k⟩ => ⟨⟨Φ, h⟩, k⟩, fun ⟨e, h⟩ => ⟨_, e.property, h⟩⟩
  simp only [he]
  exact mEx fun e => measurableSet_eq_fun (e.property.continuous.measurable.comp b) a

theorem mEq (a : Measurable A) (b : Measurable B) :
    MeasurableSet {x | ttDegree (A x) = ttDegree (B x)} := by
  simp only [ttDegree_eq_iff]
  exact (mRed a b).inter (mRed b a)

theorem mMeet (a : Measurable A) (b : Measurable B) (c : Measurable C) :
    MeasurableSet {x | Meet (ttDegree (A x)) (ttDegree (B x)) (ttDegree (C x))} := by
  simp only [meet_iff]
  refine ((mRed c a).inter (mRed c b)).inter (mAll fun e => ?_)
  have f := e.property.continuous.measurable.comp a
  exact mImp (mRed f b) (mRed f c)

theorem mJoin (a : Measurable A) (b : Measurable B) :
    Measurable fun x => ojoin (A x) (B x) :=
  continuous_ojoin.measurable.comp (a.prodMk b)

/-- Countable Borel selection, with an arbitrary default off the domain. -/
theorem select [Nonempty ι] (f : ι → Ω → Oracle) (P : Ω → Oracle → Prop)
    (hf : ∀ i, Measurable (f i)) (hp : ∀ i, MeasurableSet {x | P x (f i x)}) :
    ∃ g : Ω → Oracle, Measurable g ∧ ∀ x, (∃ i, P x (f i x)) → P x (g x) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let q := fun n x => (∃ i, P x (f i x)) → P x (f (e n) x)
  have hq : ∀ n, MeasurableSet {x | q n x} := fun n => mImp (mEx hp) (hp _)
  have cover : ∀ x, ∃ n, q n x := by
    intro x
    by_cases h : ∃ i, P x (f i x)
    · obtain ⟨i, hi⟩ := h
      obtain ⟨n, rfl⟩ := he i
      exact ⟨n, fun _ => hi⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  exact ⟨_, Measurable.find (fun n => hf (e n)) hq cover, fun x => Nat.find_spec (cover x)⟩

end Borel

/-- A single Borel operation represents every existing binary meet. -/
theorem selector :
    ∃ m : Oracle × Oracle → Oracle, Measurable m ∧
      ∀ A B c, Meet (ttDegree A) (ttDegree B) c → ttDegree (m (A, B)) = c := by
  obtain ⟨m, hm, hs⟩ := select (fun (e : Code) (p : Oracle × Oracle) => e.val p.1)
    (fun p C => Meet (ttDegree p.1) (ttDegree p.2) (ttDegree C))
    (fun e => e.property.continuous.measurable.comp measurable_fst)
    (fun e => mMeet measurable_fst measurable_snd
      (e.property.continuous.measurable.comp measurable_fst))
  refine ⟨m, hm, fun A B c h => Meet.unique (hs (A, B) ?_) h⟩
  obtain ⟨C, rfl⟩ := ttDegree_surjective c
  obtain ⟨Φ, hΦ, rfl⟩ := ttDegree_le_iff.mp ((h _).mp le_rfl).1
  exact ⟨⟨Φ, hΦ⟩, h⟩

section Category

variable {Ω : Type} [TopologicalSpace Ω]

/-- In every neighbourhood one can replace a free real by a computable real. -/
theorem perturb {f : Oracle → Ω} (hf : Continuous f) {x : Oracle}
    {U : Set Ω} (ho : IsOpen U) (hx : f x ∈ U) :
    ∃ y, f y ∈ U ∧ TTComputable y := by
  obtain ⟨k, hk⟩ := exists_cyl_subset (ho.preimage hf) (X := x) hx
  exact ⟨prep (pre x k) zzero, hk (mem_Ncyl_pre.mp (prep_mem _ _)),
    ttComputable_const_false.apply (isTTFunctional_prep _)⟩

/-- Generically, an equality of continuous functions persists on a neighbourhood. -/
theorem locally_equal {f g : Ω → Oracle} (hf : Continuous f) (hg : Continuous g) :
    ∀ᶠ x in residual Ω, f x = g x →
      ∃ U : Set Ω, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = g y := by
  have hc := isClosed_eq hf hg
  have h := closure_residualEq hc.isOpen_compl.isLocallyClosed
  rw [Filter.eventuallyEqSet_iff] at h
  filter_upwards [h] with x hx he
  exact ⟨_, isClosed_closure.isOpen_compl, fun h' => (hx.mp h') he,
    fun _ hy => by_contra fun hn => hy (subset_closure hn)⟩

/-- A common output of two reductions is generically below C if we can perturb
the first input down to C while keeping the second input unchanged. -/
theorem generic_meet {A B C : Ω → Oracle} (ha : Continuous A) (hb : Continuous B)
    (low : ∀ x, TTReducible (C x) (A x) ∧ TTReducible (C x) (B x))
    (vary : ∀ x, ∀ U : Set Ω, IsOpen U → x ∈ U →
      ∃ y ∈ U, B y = B x ∧ TTReducible (A y) (C x)) :
    ∀ᶠ x in residual Ω, Meet (ttDegree (A x)) (ttDegree (B x)) (ttDegree (C x)) := by
  have h : ∀ᶠ x in residual Ω, ∀ e d : Code, e.val (A x) = d.val (B x) →
      TTReducible (e.val (A x)) (C x) := by
    refine eventually_countable_forall.mpr fun e => eventually_countable_forall.mpr fun d => ?_
    filter_upwards [locally_equal (e.property.continuous.comp ha)
      (d.property.continuous.comp hb)] with x hx he
    obtain ⟨U, ho, hu, hall⟩ := hx he
    obtain ⟨y, hy, hB, hA⟩ := vary x U ho hu
    have hey : e.val (A y) = d.val (B y) := hall y hy
    rw [he, ← hB, ← hey]
    exact (ttReducible_of_isTTFunctional e.property _).trans hA
  filter_upwards [h] with x hx
  refine (meet_iff _ _ _).mpr ⟨low x, ?_⟩
  rintro e ⟨Ψ, hΨ, he⟩
  exact hx e ⟨Ψ, hΨ⟩ he.symm

end Category

end TT.Rigidity
