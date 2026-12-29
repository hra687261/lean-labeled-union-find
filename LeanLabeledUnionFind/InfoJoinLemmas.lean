import LeanLabeledUnionFind.InfoJoin
import LeanLabeledUnionFind.InfoSound

/-! # The join with information is sound

## What is proved, for `InfoLUF` and `EagerInfoLUF`

* `satisfies_join_left`: a model of `uf₁` is a model of the join, if `combine v w` holds whenever
  `v` holds.
* `satisfies_join_right`: a model of `uf₂` is a model of the join, if `combine v w` holds whenever
  `w` holds.

The relations and the size of the join are those of `JoinLemmas.lean`.
-/

namespace LeanLabeledUnionFind

variable {L I V : Type} [LabelGroup L] [Info I] [LabelGroupAction L I] {m : Interpretation L I V}
  {σ : Nat → V} {n : Nat} {combine : I → I → I}

theorem LUF.Satisfies.holds_infoAt {uf : LUF L} {info : Array I} {i : Nat}
    (h : uf.Satisfies m info σ) (size : uf.size = info.size) (hi : i < uf.size) :
    m.holds (infoAt uf info size i hi) (σ i) := by
  simp only [infoAt, LUF.root_eq]
  exact h.get hi _

/-- A valuation is a model of the join if it satisfies the relations of the join, and the combined
    information on each node. -/
theorem satisfies_joinInfo {uf₁ uf₂ uf : LUF L} {info₁ info₂ : Array I}
    {size₁ : uf₁.size = info₁.size} {size₂ : uf₂.size = info₂.size}
    {size : uf.size = joinSize uf₁ uf₂ n}
    (rel : ∀ {x y l}, x < joinSize uf₁ uf₂ n → y < joinSize uf₁ uf₂ n → uf.Related x y l →
      m.rel l (σ x) (σ y))
    (holds : ∀ x h₁ h₂, m.holds
      (combine (infoAt uf₁ info₁ size₁ x h₁) (infoAt uf₂ info₂ size₂ x h₂)) (σ x)) :
    uf.Satisfies m (joinInfo combine uf₁ uf₂ uf info₁ info₂ size₁ size₂ size) σ where
  rel {x y l} hl := by
    by_cases hxy : x < uf.size ∧ y < uf.size
    · exact rel (size ▸ hxy.1) (size ▸ hxy.2) hl
    · obtain ⟨rfl, rfl⟩ := LUF.related_outside hl (by omega)
      exact m.rel_neutral _
  holds r hr _ := by
    simp only [joinInfo, Array.getElem_ofFn]
    split
    · exact holds _ _ _
    · exact m.holds_top _

variable [DecidableEq L]

namespace InfoLUF

variable {uf₁ uf₂ : InfoLUF L I}

theorem satisfies_join_left (combine_left : ∀ v w x, m.holds v x → m.holds (combine v w) x)
    (h : Satisfies m uf₁ σ) : Satisfies m (uf₁.join combine uf₂ n) σ :=
  satisfies_joinInfo (size := LUF.join_size)
    (fun hx hy hl => h.rel ((LUF.related_join hx hy).1 hl).1)
    fun _ h₁ _ => combine_left _ _ _ (LUF.Satisfies.holds_infoAt h _ h₁)

theorem satisfies_join_right (combine_right : ∀ v w x, m.holds w x → m.holds (combine v w) x)
    (h : Satisfies m uf₂ σ) : Satisfies m (uf₁.join combine uf₂ n) σ :=
  satisfies_joinInfo (size := LUF.join_size)
    (fun hx hy hl => h.rel ((LUF.related_join hx hy).1 hl).2)
    fun _ _ h₂ => combine_right _ _ _ (LUF.Satisfies.holds_infoAt h _ h₂)

end InfoLUF

namespace EagerInfoLUF

variable {uf₁ uf₂ : EagerInfoLUF L I}

theorem satisfies_join_left (combine_left : ∀ v w x, m.holds v x → m.holds (combine v w) x)
    (h : Satisfies m uf₁ σ) : Satisfies m (uf₁.join combine uf₂ n) σ :=
  satisfies_joinInfo (size := EagerLUF.join_size)
    (fun hx hy hl => h.rel ((EagerLUF.related_join hx hy).1 hl).1)
    fun _ h₁ _ => combine_left _ _ _ (LUF.Satisfies.holds_infoAt h _ h₁)

theorem satisfies_join_right (combine_right : ∀ v w x, m.holds w x → m.holds (combine v w) x)
    (h : Satisfies m uf₂ σ) : Satisfies m (uf₁.join combine uf₂ n) σ :=
  satisfies_joinInfo (size := EagerLUF.join_size)
    (fun hx hy hl => h.rel ((EagerLUF.related_join hx hy).1 hl).2)
    fun _ _ h₂ => combine_right _ _ _ (LUF.Satisfies.holds_infoAt h _ h₂)

end EagerInfoLUF

end LeanLabeledUnionFind
