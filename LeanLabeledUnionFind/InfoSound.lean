import LeanLabeledUnionFind.InfoLemmas

/-! # The information on classes is sound

An `Interpretation` says what labels and information mean for actual values, and a valuation `σ`
gives a value to each node. It is a model if it satisfies everything added to the structure. This
file proves that every model also satisfies everything the structure returns, i.e. everything
the structure returns is sound.

For example, every model of `y = x + 3` and `0 ≤ x ≤ 5` satisfies `3 ≤ y ≤ 8`.

Unlike in `InfoLemmas.lean`, this doesn't need the laws of `LawfulInfo` and
`LawfulLabelGroupAction`.

`Satisfies m uf σ` means that the valuation `σ` satisfies the relations and the information of `uf`,
under the interpretation `m`.

## What is proved, for `InfoLUF` and `EagerInfoLUF`

* `satisfies_init`: any valuation satisfies a new structure.
* `satisfies_push`, `satisfies_getInfo`, `satisfies_getRelation`: these operations preserve
  `Satisfies`.
* `satisfies_addInfo`, `satisfies_addRelation`: so do these ones, if the valuation satisfies what
  is added.
* `holds_getInfo`, `rel_getRelation`: the valuation satisfies the returned information and label.
* `Satisfies.congr`: only the values of the nodes of the structure matter.
-/

namespace LeanLabeledUnionFind

open LabelGroup Info LabelGroupAction

/-- What labels and information mean for values of type `V`. -/
structure Interpretation (L I V : Type) [LabelGroup L] [Info I] [LabelGroupAction L I] where
  /-- `rel l x y` means that the values `x` and `y` are related by the label `l`. -/
  rel : L → V → V → Prop
  /-- `holds v x` means that the information `v` holds for the value `x`. -/
  holds : I → V → Prop
  rel_neutral : ∀ x, rel neutral x x
  rel_inv : ∀ {l x y}, rel l x y → rel (inv l) y x
  rel_comp : ∀ {a b x y z}, rel a x y → rel b y z → rel (a ≫ b) x z
  holds_top : ∀ x, holds top x
  holds_meet : ∀ {v w x}, holds v x → holds w x → holds (meet v w) x
  holds_act : ∀ {l v x y}, rel l x y → holds v y → holds (act l v) x

variable {L I V : Type} [LabelGroup L] [Info I] [LabelGroupAction L I] {m : Interpretation L I V}
  {σ σ' : Nat → V} {i j x : Nat} {v : I} {l : L}

namespace LUF

variable {uf uf' : LUF L} {info : Array I} {o : Outcome L}

/-- The valuation `σ` satisfies the relations of `uf`, and the information on each
representative. -/
structure Satisfies (m : Interpretation L I V) (uf : LUF L) (info : Array I)
    (σ : Nat → V) : Prop where
  rel : ∀ {x y l}, uf.Related x y l → m.rel l (σ x) (σ y)
  holds : ∀ r (h : r < info.size), uf.rep r = r → m.holds info[r] (σ r)

theorem related_rep (hx : x < uf.size) : uf.Related x (uf.rep x) (uf.labelToRep x) := by
  have ⟨h₁, h₂⟩ := rep_of_isRoot (rep_isRoot hx)
  simp [Related, h₁, h₂]

/-- A node outside of `uf` is related only to itself. -/
theorem related_outside {y : Nat} (h : uf.Related x y l) (hxy : uf.size ≤ x ∨ uf.size ≤ y) :
    x = y ∧ l = neutral := by
  have hx : x < uf.size → uf.rep x < uf.size := fun h => (rep_isRoot h).lt
  have hy : y < uf.size → uf.rep y < uf.size := fun h => (rep_isRoot h).lt
  have ox := rep_outside (uf := uf) (x := x)
  have oy := rep_outside (uf := uf) (x := y)
  have e := h.1
  have : x = y := by grind
  subst this
  exact ⟨rfl, by simpa using h.2⟩

theorem satisfies_init {n : Nat} : Satisfies m (init n) (Array.replicate n top) σ where
  rel h := by obtain ⟨rfl, rfl⟩ := related_init.1 h; exact m.rel_neutral _
  holds r h _ := by simpa using m.holds_top _

namespace Satisfies

theorem congr (h : Satisfies m uf info σ) (size : uf.size = info.size)
    (e : ∀ x, x < uf.size → σ x = σ' x) : Satisfies m uf info σ' where
  rel {x y l} hl := by
    by_cases hxy : x < uf.size ∧ y < uf.size
    · rw [← e x hxy.1, ← e y hxy.2]
      exact h.rel hl
    · obtain ⟨rfl, rfl⟩ := related_outside hl (by omega)
      exact m.rel_neutral _
  holds r hr hrep := e r (size ▸ hr) ▸ h.holds r hr hrep

theorem sameReps (h : Satisfies m uf info σ) (same : SameReps uf uf') :
    Satisfies m uf' info σ where
  rel hl := h.rel (same.related.1 hl)
  holds r hr hrep := h.holds r hr (by rw [← (same r).1, hrep])

theorem push (h : Satisfies m uf info σ) : Satisfies m uf.push.1 (info.push top) σ where
  rel hl := h.rel (push_sameReps.related.1 hl)
  holds r hr hrep := by
    rw [Array.getElem_push]
    split
    · exact h.holds r _ (by rw [← (push_sameReps r).1, hrep])
    · exact m.holds_top _

/-- The information computed for a node holds. -/
theorem get (h : Satisfies m uf info σ) (hi : i < uf.size) (hr : uf.rep i < info.size) :
    m.holds (act (uf.labelToRep i) info[uf.rep i]) (σ i) :=
  m.holds_act (h.rel (related_rep hi)) (h.holds _ hr (rep_of_isRoot (rep_isRoot hi)).1)

theorem add (h : Satisfies m uf info σ) (hi : i < uf.size) (hv : m.holds v (σ i)) :
    Satisfies m uf (info.modify (uf.rep i) (meet (act (inv (uf.labelToRep i)) v))) σ where
  rel := h.rel
  holds r hr hrep := by
    have hr' : r < info.size := by simpa using hr
    rw [Array.getElem_modify]
    split
    · rename_i e
      subst e
      exact m.holds_meet (m.holds_act (m.rel_inv (h.rel (related_rep hi))) hv) (h.holds _ hr' hrep)
    · exact h.holds r hr' hrep

/-- The valuation satisfies the relations after `addRelation`. -/
theorem rel_add (h : Satisfies m uf info σ) (spec : AddRelationSpec uf uf' i j l o)
    (hl : m.rel l (σ i) (σ j)) {x y : Nat} {k : L} (hk : uf'.Related x y k) :
    m.rel k (σ x) (σ y) := by
  by_cases ho : o = .added
  · subst ho
    rcases spec.related_of_added.1 hk with hk | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, h₁, h₂, rfl⟩
    · exact h.rel hk
    · exact m.rel_comp (m.rel_comp (h.rel h₁) hl) (h.rel h₂)
    · exact m.rel_comp (m.rel_comp (h.rel h₁) (m.rel_inv hl)) (h.rel h₂)
  · exact h.rel ((spec.sameReps ho).related.1 hk)

theorem merge (h : Satisfies m uf info σ) (hi : i < uf.size) (hj : j < uf.size)
    (size : uf'.size = uf.size) (spec : AddRelationSpec uf uf' i j l .added)
    (hl : m.rel l (σ i) (σ j)) (h₁ : uf.rep i < info.size) (h₂ : uf.rep j < info.size) :
    Satisfies m uf' (mergeInfo info (uf.rep i) (uf.rep j) (uf'.rep (uf.rep i))
      (uf'.labelToRep (uf.rep i)) (uf'.labelToRep (uf.rep j)) h₁ h₂) σ where
  rel := h.rel_add spec hl
  holds x hx hrep := by
    have hx' : x < info.size := by simpa [mergeInfo] using hx
    obtain ⟨hne, r, k₁, k₂, hr, _, hm⟩ := id spec
    have r₁ := (rep_of_isRoot (rep_isRoot hi)).1
    have r₂ := (rep_of_isRoot (rep_isRoot hj)).1
    simp only [mergeInfo, Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds hx']
    split
    · rename_i e
      have side {y : Nat} (hy : y < uf.size) (hry : uf'.rep y = x) (h' : y < info.size)
          (root : uf.rep y = y) : m.holds (act (inv (uf'.labelToRep y)) info[y]) (σ x) :=
        m.holds_act (m.rel_inv (hry ▸ h.rel_add spec hl (related_rep (size ▸ hy))))
          (h.holds y h' root)
      have e₂ : uf'.rep (uf.rep j) = x := by
        have := (hm (uf.rep i)).1
        have := (hm (uf.rep j)).1
        grind
      exact m.holds_meet (side (rep_isRoot hi).lt e h₁ r₁) (side (rep_isRoot hj).lt e₂ h₂ r₂)
    · -- the class of `x` isn't merged
      have := (hm x).1
      have := (hm (uf.rep i)).1
      exact h.holds x hx' (by grind)

end Satisfies

end LUF

namespace InfoLUF

variable {uf : InfoLUF L I}

/-- The valuation `σ` satisfies the relations and the information of `uf`. -/
def Satisfies (m : Interpretation L I V) (uf : InfoLUF L I) (σ : Nat → V) : Prop :=
  uf.toLUF.Satisfies m uf.info σ

theorem satisfies_init {n : Nat} : Satisfies m (init n) σ := LUF.satisfies_init

theorem satisfies_push (h : Satisfies m uf σ) : Satisfies m uf.push.1 σ := LUF.Satisfies.push h

/-- `Satisfies` depends only on the values of the nodes of `uf`. -/
theorem Satisfies.congr (h : Satisfies m uf σ) (e : ∀ x, x < uf.size → σ x = σ' x) :
    Satisfies m uf σ' := LUF.Satisfies.congr h uf.info_size_eq e

variable (hi : i < uf.size) (hj : j < uf.size)

theorem satisfies_getRelation (h : Satisfies m uf σ) :
    Satisfies m (uf.getRelation i j hi hj).1 σ :=
  LUF.Satisfies.sameReps h (sameReps_getRelation hi hj)

/-- The label returned by `getRelation` relates the values of `i` and `j`. -/
theorem rel_getRelation (h : Satisfies m uf σ) (hl : (uf.getRelation i j hi hj).2 = some l) :
    m.rel l (σ i) (σ j) := LUF.Satisfies.rel h ((getRelation_snd hi hj).1 hl)

theorem satisfies_getInfo (h : Satisfies m uf σ) : Satisfies m (uf.getInfo i hi).1 σ :=
  LUF.Satisfies.sameReps h (sameReps_getInfo hi)

/-- The information returned by `getInfo` holds for the value of `i`. -/
theorem holds_getInfo (h : Satisfies m uf σ) : m.holds (uf.getInfo i hi).2 (σ i) := by
  have := uf.info_lt (LUF.rep_isRoot hi).lt
  simp only [getInfo, LUF.find_snd]
  exact LUF.Satisfies.get h hi this

theorem satisfies_addInfo (h : Satisfies m uf σ) (hv : m.holds v (σ i)) :
    Satisfies m (uf.addInfo i v hi) σ := by
  have := (LUF.Satisfies.add h hi hv).sameReps (LUF.find_sameReps hi)
  simpa only [Satisfies, addInfo, LUF.find_snd] using this

theorem satisfies_addRelation [DecidableEq L] (h : Satisfies m uf σ)
    (hl : m.rel l (σ i) (σ j)) : Satisfies m (uf.addRelation i j l hi hj).1 σ := by
  have spec := LUF.addRelation_spec (l := l) hi hj
  have size := LUF.addRelation_size (l := l) hi hj
  simp only [addRelation]
  split
  · rename_i uf' e
    rw [e] at spec size
    have := LUF.Satisfies.merge h hi hj size spec hl (uf.info_lt (LUF.rep_isRoot hi).lt)
      (uf.info_lt (LUF.rep_isRoot hj).lt)
    simpa only [Satisfies, LUF.root_eq] using this
  · rename_i uf' o ho e
    rw [e] at spec
    exact LUF.Satisfies.sameReps h (spec.sameReps (by simpa using ho))

end InfoLUF

namespace EagerInfoLUF

variable {uf : EagerInfoLUF L I}

/-- The valuation `σ` satisfies the relations and the information of `uf`. -/
def Satisfies (m : Interpretation L I V) (uf : EagerInfoLUF L I) (σ : Nat → V) : Prop :=
  uf.toLUF.Satisfies m uf.info σ

theorem satisfies_init {n : Nat} : Satisfies m (init n) σ := LUF.satisfies_init

theorem satisfies_push (h : Satisfies m uf σ) : Satisfies m uf.push.1 σ := LUF.Satisfies.push h

/-- `Satisfies` depends only on the values of the nodes of `uf`. -/
theorem Satisfies.congr (h : Satisfies m uf σ) (e : ∀ x, x < uf.size → σ x = σ' x) :
    Satisfies m uf σ' := LUF.Satisfies.congr h uf.info_size_eq e

variable (hi : i < uf.size) (hj : j < uf.size)

/-- The label returned by `getRelation` relates the values of `i` and `j`. -/
theorem rel_getRelation (h : Satisfies m uf σ) (hl : uf.getRelation i j hi hj = some l) :
    m.rel l (σ i) (σ j) := LUF.Satisfies.rel h ((EagerLUF.getRelation_eq_some hi hj).1 hl)

/-- The information returned by `getInfo` holds for the value of `i`. -/
theorem holds_getInfo (h : Satisfies m uf σ) : m.holds (uf.getInfo i hi) (σ i) := by
  have := uf.info_lt (LUF.rep_isRoot hi).lt
  simp only [getInfo, EagerLUF.find_eq]
  exact LUF.Satisfies.get h hi this

theorem satisfies_addInfo (h : Satisfies m uf σ) (hv : m.holds v (σ i)) :
    Satisfies m (uf.addInfo i v hi) σ := by
  simpa only [Satisfies, addInfo, EagerLUF.find_eq] using LUF.Satisfies.add h hi hv

theorem satisfies_addRelation [DecidableEq L] (h : Satisfies m uf σ)
    (hl : m.rel l (σ i) (σ j)) : Satisfies m (uf.addRelation i j l hi hj).1 σ := by
  have spec := EagerLUF.addRelation_spec (l := l) hi hj
  have size := EagerLUF.addRelation_size (l := l) hi hj
  simp only [addRelation]
  split
  · rename_i uf' e
    rw [e] at spec size
    have := LUF.Satisfies.merge h hi hj size spec hl (uf.info_lt (LUF.rep_isRoot hi).lt)
      (uf.info_lt (LUF.rep_isRoot hj).lt)
    simpa only [Satisfies, EagerLUF.find_eq] using this
  · rename_i uf' o ho e
    rw [e] at spec
    exact LUF.Satisfies.sameReps h (spec.sameReps (by simpa using ho))

end EagerInfoLUF

end LeanLabeledUnionFind
