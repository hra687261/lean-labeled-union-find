import LeanLabeledUnionFind.Lemmas

/-! # The labeled union-find represents the relations added to it

This is Theorem 3.1 of
[Relational Abstractions Based on Labeled Union-Find](https://hal.science/hal-05029216).
It applies to `LUF`, and to `EagerLUF` since it extends `LUF`.

`edges` is the graph of the added relations, with one edge `(i, j, l)` for each `i -(l)→ j`.
`Represents uf edges` means that the relations of `uf` are the labeled paths in this graph.

## What is proved

* `represents_init`: a new structure represents the empty graph.
* `SameReps.represents`: if `uf` represents a graph, it still represents the same graph after
  `push`, `find` or `getRelation`.
* `AddRelationSpec.represents`, `AddRelationSpec.represents_conflict`: `addRelation` adds an edge to
  the graph, unless it returns a conflict.
* `AddRelationSpec.conflict_iff_not_consistent`: `addRelation` returns a conflict exactly when the
  new edge would give two different labels to the same pair of nodes.
* `Represents.sound`: if values satisfy the edges, they satisfy every relation of `uf`.
-/

namespace LeanLabeledUnionFind

open LabelGroup

variable {L : Type} [LabelGroup L] {edges edges' : List (Nat × Nat × L)}

/-- The label of a path between two nodes, in the graph with the given edges. Edges can be followed
    in both directions. -/
inductive Path (edges : List (Nat × Nat × L)) : Nat → Nat → L → Prop
  | edge {x y l} : (x, y, l) ∈ edges → Path edges x y l
  | refl {x} : Path edges x x neutral
  | symm {x y l} : Path edges x y l → Path edges y x (inv l)
  | trans {x y z l₁ l₂} : Path edges x y l₁ → Path edges y z l₂ → Path edges x z (l₁ ≫ l₂)

theorem Path.mono {x y : Nat} {l : L} (h : ∀ e ∈ edges, e ∈ edges') (p : Path edges x y l) :
    Path edges' x y l := by
  induction p with
  | edge m => exact .edge (h _ m)
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- All the paths between two nodes have the same label. -/
def Consistent (edges : List (Nat × Nat × L)) : Prop :=
  ∀ x y l₁ l₂, Path edges x y l₁ → Path edges x y l₂ → l₁ = l₂

namespace LUF

variable {uf uf' : LUF L} {i j x y : Nat} {l old : L} {o : Outcome L}

/-- The relations of `uf` are the labeled paths in the graph `edges`. -/
def Represents (uf : LUF L) (edges : List (Nat × Nat × L)) : Prop :=
  ∀ x y l, uf.Related x y l ↔ Path edges x y l

/-- To follow a path in `uf`, it's enough that its edges are relations of `uf`. -/
theorem related_of_path (h : ∀ x y l, (x, y, l) ∈ edges → uf.Related x y l)
    (p : Path edges x y l) : uf.Related x y l := by
  induction p with
  | edge m => exact h _ _ _ m
  | refl => exact related_refl
  | symm _ ih => exact related_symm ih
  | trans _ _ ih₁ ih₂ => exact related_trans ih₁ ih₂

theorem represents_init {n : Nat} : (init n : LUF L).Represents [] := fun x y l =>
  ⟨fun h => by obtain ⟨rfl, rfl⟩ := related_init.1 h; exact .refl, related_of_path (by simp)⟩

theorem SameReps.represents (h : SameReps uf uf') (r : uf.Represents edges) :
    uf'.Represents edges := fun x y l => h.related.trans (r x y l)

theorem Represents.consistent (r : uf.Represents edges) : Consistent edges :=
  fun x y _ _ p₁ p₂ => related_unique ((r x y _).2 p₁) ((r x y _).2 p₂)

namespace AddRelationSpec

/-- Without a conflict, `addRelation` adds an edge to the graph. -/
theorem represents (h : AddRelationSpec uf uf' i j l o) (r : uf.Represents edges)
    (ho : ∀ old, o ≠ .conflict old) : uf'.Represents ((i, j, l) :: edges) := by
  have mono {x y l'} (p : uf.Related x y l') : Path ((i, j, l) :: edges) x y l' :=
    ((r _ _ _).1 p).mono (by simp_all)
  have new : Path ((i, j, l) :: edges) i j l := .edge (by simp)
  intro x y k
  cases h with
  | added hne hm =>
    have related {x y k} :=
      (AddRelationSpec.added hne hm).related_of_added (x := x) (y := y) (k := k)
    constructor
    · intro h
      rcases related.1 h with h | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, h₁, h₂, rfl⟩
      · exact mono h
      · exact ((mono h₁).trans new).trans (mono h₂)
      · exact ((mono h₁).trans new.symm).trans (mono h₂)
    · refine related_of_path fun x y l' m => related.2 ?_
      rcases List.mem_cons.1 m with e | m
      · cases e
        exact .inr (.inl ⟨neutral, neutral, related_refl, related_refl, by simp⟩)
      · exact .inl ((r _ _ _).2 (.edge m))
  | known h same =>
    refine same.related.trans ⟨mono, related_of_path fun x y l' m => ?_⟩
    rcases List.mem_cons.1 m with e | m
    · cases e; exact h
    · exact (r _ _ _).2 (.edge m)
  | conflict => exact absurd rfl (ho _)

/-- With a conflict, `addRelation` ignores the new edge. -/
theorem represents_conflict (h : AddRelationSpec uf uf' i j l (.conflict old))
    (r : uf.Represents edges) : uf'.Represents edges :=
  (h.sameReps (by simp)).represents r

/-- `addRelation` returns a conflict exactly when the new edge is not consistent with the others. -/
theorem conflict_iff_not_consistent (h : AddRelationSpec uf uf' i j l o)
    (r : uf.Represents edges) :
    (∃ old, o = .conflict old) ↔ ¬ Consistent ((i, j, l) :: edges) := by
  constructor
  · rintro ⟨old, rfl⟩ c
    have ⟨h, hne⟩ := h.conflict_iff.1 rfl
    exact hne (c i j _ _ (((r _ _ _).1 h).mono (by simp_all)) (.edge (by simp)))
  · intro c
    apply Classical.byContradiction
    intro ho
    exact c (h.represents r fun old e => ho ⟨old, e⟩).consistent

end AddRelationSpec

/-- Let `holds l v w` be a meaning of labels, compatible with the group. If the values `σ` of the
    nodes satisfy the edges, they satisfy every relation of `uf`. -/
theorem Represents.sound {V : Type} {holds : L → V → V → Prop}
    (holds_neutral : ∀ v, holds neutral v v)
    (holds_inv : ∀ l v w, holds l v w → holds (inv l) w v)
    (holds_comp : ∀ l₁ l₂ u v w, holds l₁ u v → holds l₂ v w → holds (l₁ ≫ l₂) u w)
    {σ : Nat → V} (h : ∀ x y l, (x, y, l) ∈ edges → holds l (σ x) (σ y))
    (r : uf.Represents edges) (hr : uf.Related x y l) : holds l (σ x) (σ y) := by
  have p := (r x y l).1 hr
  clear hr
  induction p with
  | edge m => exact h _ _ _ m
  | refl => exact holds_neutral _
  | symm _ ih => exact holds_inv _ _ _ ih
  | trans _ _ ih₁ ih₂ => exact holds_comp _ _ _ _ _ ih₁ ih₂

end LUF

end LeanLabeledUnionFind
