module

public import RequestProject.TT.GenericList
public import RequestProject.TT.CategoryQuantifier

/-!
# Comparing a generic list with its translate

Give the set of labels the discrete topology. This lets us test an arbitrary
representative on one coordinate without assuming any regularity of it.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity

namespace TT.Rigidity

structure Label where
  val : Oracle

instance : TopologicalSpace Label := ⊥
instance : DiscreteTopology Label := ⟨rfl⟩
instance : Inhabited Label := ⟨⟨zzero⟩⟩

abbrev Labels := ℕ → Label
abbrev Space := Rows × Labels

def translate (a : Row) (X : Oracle) : Row := (zaddO a.1 X, zaddO a.2 X)

theorem cTranslate {Ω : Type} [TopologicalSpace Ω] {a : Ω → Row} {X : Ω → Oracle}
    (ha : Continuous a) (hx : Continuous X) : Continuous fun w => translate (a w) (X w) := by
  simpa only [translate, Function.comp_def] using
    (continuous_zaddO.comp (ha.fst.prodMk hx)).prodMk (continuous_zaddO.comp (ha.snd.prodMk hx))

def label (i : ℕ) (w : Space) : Oracle := (w.2 i).val

theorem continuous_label (i : ℕ) : Continuous (label i) :=
  (continuous_of_discreteTopology (f := Label.val)).comp ((continuous_apply i).comp continuous_snd)

def other (w : Space) : Rows := fun i => translate (w.1 i) (label i w)

theorem continuous_other : Continuous other :=
  continuous_pi fun i => cTranslate ((continuous_apply i).comp continuous_fst) (continuous_label i)

theorem open_other : IsOpenMap other := by
  apply IsOpenMap.of_sections
  intro w
  refine ⟨fun u => (fun i => translate (u i) (znegO (label i w)), w.2),
    ((continuous_pi fun i => cTranslate (continuous_apply i) continuous_const).prodMk
      continuous_const).continuousAt, ?_, ?_⟩
  · simp only [other, translate, zaddO_znegO_cancel]
  · intro u
    funext i
    simp only [other, translate, label, zaddO_cancel_znegO]

def TestMeet (a b : Row) (d : TTDegree) : Prop :=
  Meet (ttDegree (ojoin a.1 b.1)) (ttDegree (ojoin a.2 b.2)) d

/-- Change only the first real of row i. This works simultaneously across
all labels, without taking an uncountable intersection of comeager sets. -/
theorem generic_translate (i : ℕ) :
    ∀ᶠ w in residual Space, TestMeet (w.1 i) (other w i) (ttDegree (label i w)) := by
  have h := (continuous_apply i).comp (continuous_fst (Y := Labels) (X := Rows))
  have k := (continuous_apply i).comp continuous_other
  refine generic_meet (continuous_ojoin.comp (h.fst.prodMk k.fst))
    (continuous_ojoin.comp (h.snd.prodMk k.snd)) (fun w => ⟨red_of_zaddO _ _, red_of_zaddO _ _⟩) ?_
  intro w U ho hw
  let f := fun X : Oracle => (Function.update w.1 i (X, (w.1 i).2), w.2)
  have hf : Continuous f :=
    (continuous_const.update i (continuous_id.prodMk continuous_const)).prodMk continuous_const
  have he : f (w.1 i).1 = w := by simp [f]
  obtain ⟨X, hx, hc⟩ := perturb hf ho (x := (w.1 i).1) (by rwa [he])
  refine ⟨f X, hx, ?_, ?_⟩
  · simp only [f, Function.update_self, other, translate, label]
  · simp only [f, Function.update_self, other, translate, label]
    exact ojoin_ttReducible (hc.ttReducible _) ((red_zaddO_ojoin _ _).trans
      (ojoin_ttReducible (TTReducible.refl _) (hc.ttReducible _)))

def Same (a b : Row) : Prop := ttDegree a.1 = ttDegree b.1 ∧ ttDegree a.2 = ttDegree b.2

def Tests (p : Oracle → Oracle) (F K : Rows → Rows) (w : Space) : Prop :=
  ∀ i, TestMeet (F w.1 i) (K (other w) i) (ttDegree (p (label i w))) ∧
    (label i w = zzero → Same (F w.1 i) (K (other w) i))

theorem mTestMeet {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Row} {x : Ω → Oracle}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) :
    MeasurableSet {w | TestMeet (a w) (b w) (ttDegree (x w))} :=
  mMeet (mJoin ha.fst hb.fst) (mJoin ha.snd hb.snd) hx

theorem tests_baire (p : Oracle → Oracle) {F K : Rows → Rows} (hf : Measurable F)
    (hk : Measurable K) : BaireMeasurableSet {w | Tests p F K w} := by
  let _ := borel Space
  let _ : BorelSpace Space := ⟨rfl⟩
  apply MeasurableSet.baireMeasurableSet
  unfold Tests
  apply mAll
  intro i
  have ha := (measurable_pi_apply i).comp (hf.comp (continuous_fst (Y := Labels)).measurable)
  have hb := (measurable_pi_apply i).comp (hk.comp continuous_other.measurable)
  have hp : Continuous fun w => p (label i w) :=
    (continuous_of_discreteTopology (f := fun a : Label => p a.val)).comp
      ((continuous_apply i).comp continuous_snd)
  exact (mTestMeet ha hb hp.measurable).inter
    (mImp (measurableSet_eq_fun (continuous_label i).measurable measurable_const)
      ((mEq ha.fst hb.fst).inter (mEq ha.snd hb.snd)))

theorem tests_cover {π : TTDegree ≃o TTDegree} {p : Oracle → Oracle} (hp : InducedBy π p)
    {F : ListCode → Rows → Rows}
    (hf : ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i)) :
    ∀ᶠ w in residual Space, ∃ e : ListCode × ListCode, Tests p (F e.1) (F e.2) w := by
  have h₁ := (tendsto_residual_of_isOpenMap (continuous_fst (Y := Labels))
    isOpenMap_fst).eventually hf
  have h₂ := (tendsto_residual_of_isOpenMap continuous_other open_other).eventually hf
  filter_upwards [h₁, h₂, eventually_countable_forall.mpr generic_translate] with w hw hv ht
  obtain ⟨e, he⟩ := hw
  obtain ⟨d, hd⟩ := hv
  refine ⟨(e, d), fun i => ?_⟩
  obtain ⟨a, b⟩ := he i
  obtain ⟨c, f⟩ := hd i
  constructor
  · unfold TestMeet
    rw [map_join a c, map_join b f, hp]
    exact (ht i).map π
  · intro hz
    have eq : other w i = w.1 i := by simp only [other, hz, translate, add_zeroO]
    rw [eq] at c f
    exact ⟨a.trans c.symm, b.trans f.symm⟩

/-- Choose one pair of candidates on a nonempty open rectangle. -/
theorem fixed_tests {π : TTDegree ≃o TTDegree} {g : Family} (h : Covers π g)
    {p : Oracle → Oracle} (hp : InducedBy π p) :
    ∃ F K : Rows → Rows, Measurable F ∧ ∃ O : Set Rows, ∃ P : Set Labels,
      IsOpen O ∧ O.Nonempty ∧ IsOpen P ∧ P.Nonempty ∧
      ∀ᶠ w in residual Space, w ∈ O ×ˢ P → Tests p F K w := by
  obtain ⟨F, hm, hf⟩ := generic_list h
  let S := fun e : ListCode × ListCode => {w | Tests p (F e.1) (F e.2) w}
  have hn : ∃ e, ¬ ∀ᶠ w in residual Space, w ∈ Set.univ → w ∉ S e := by
    by_contra hn
    have hall := not_exists_not.mp hn
    obtain ⟨w, _, ⟨e, he⟩, ha⟩ := hit ((tests_cover hp hf).and
      (eventually_countable_forall.mpr hall)) isOpen_univ Set.univ_nonempty
    exact ha e (Set.mem_univ _) he
  obtain ⟨e, he⟩ := hn
  obtain ⟨U, ho, ⟨⟨u, s⟩, hus⟩, _, hg⟩ :=
    localize (tests_baire p (hm e.1) (hm e.2)) isOpen_univ he
  obtain ⟨O, P, hO, hP, hu, hs, sub⟩ := isOpen_prod_iff.mp ho u s hus
  exact ⟨_, _, hm e.1, O, P, hO, ⟨u, hu⟩, hP, ⟨s, hs⟩, hg.mono fun _ hw hmem => hw (sub hmem)⟩

end TT.Rigidity
