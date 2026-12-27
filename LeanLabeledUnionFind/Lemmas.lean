import LeanLabeledUnionFind.Basic

/-! # The labeled union-find is correct

`uf.rep x` is the representative of `x`, and `uf.labelToRep x` the label from `x` to it.
`uf.Related x y l` means `x -l→ y`.

## What is proved

* `related_refl`, `related_symm`, `related_trans`, `related_unique`: relations compose, and there
  is at most one label between two nodes.
* `LUF.numClasses_eq` (a field of `LUF`): `numClasses` is the number of roots.
-/

namespace LeanLabeledUnionFind.LUF

open LabelGroup

variable {L : Type} [LabelGroup L]

/-! ## Definitions -/

/-- The representative of `x`. Defined for every `x`, so that statements need no range proofs:
    a number that isn't a node represents itself. -/
def rep (uf : LUF L) (x : Nat) : Nat :=
  if h : x < uf.size then (uf.root x h).1 else x

/-- The label from `x` to its representative. -/
def labelToRep (uf : LUF L) (x : Nat) : L :=
  if h : x < uf.size then (uf.root x h).2 else neutral

/-- `x -l→ y` in the structure. -/
def Related (uf : LUF L) (x y : Nat) (l : L) : Prop :=
  uf.rep x = uf.rep y ∧ l = uf.labelToRep x ≫ inv (uf.labelToRep y)

variable {uf uf' : LUF L} {i j x y z a b root₁ root₂ : Nat} {k l l₁ l₂ : L}

theorem related_refl : uf.Related x x neutral := by simp [Related]

theorem related_symm (h : uf.Related x y l) : uf.Related y x (inv l) := by
  simp [Related, h.1, h.2]

theorem related_trans (h₁ : uf.Related x y l₁) (h₂ : uf.Related y z l₂) :
    uf.Related x z (l₁ ≫ l₂) := by
  simp [Related, h₁.1, h₁.2, h₂.1, h₂.2]

/-- There is at most one label between two nodes. -/
theorem related_unique (h₁ : uf.Related x y l₁) (h₂ : uf.Related x y l₂) : l₁ = l₂ :=
  h₁.2.trans h₂.2.symm

/-! ## Representatives -/

/-- A number that isn't a node is its own representative. -/
theorem rep_outside (h : uf.size ≤ x) : uf.rep x = x ∧ uf.labelToRep x = neutral := by
  simp [rep, labelToRep, Nat.not_lt.2 h]

/-- A root is its own representative. -/
theorem rep_of_isRoot (h : uf.IsRoot x) : uf.rep x = x ∧ uf.labelToRep x = neutral := by
  simp only [rep, labelToRep, h.lt, dite_true]
  rw [root]
  simp [h.parent_eq]

/-- A node has the representative of its parent. -/
theorem rep_parent (h : x < uf.size) : uf.rep x = uf.rep uf.parent[x] ∧
    uf.labelToRep x = uf.label[x]'(uf.label_lt h) ≫ uf.labelToRep uf.parent[x] := by
  by_cases hp : uf.parent[x] = x
  · simp [hp, rep_of_isRoot ⟨h, hp⟩, uf.wf.label_root x h hp]
  · have := uf.wf.parent_valid x h
    simp only [rep, labelToRep, h, this, dite_true]
    rw [root.eq_def uf x]
    simp [hp]

theorem root_eq (h : x < uf.size) : uf.root x h = (uf.rep x, uf.labelToRep x) := by
  simp [rep, labelToRep, h]

/-- The representative of a node is a root. -/
theorem rep_isRoot (h : x < uf.size) : uf.IsRoot (uf.rep x) := by
  simp only [rep, h, dite_true]
  fun_induction root uf x h with
  | case1 x h p hp => exact ⟨h, hp⟩
  | case2 x h p hp r l eq ih => simpa [eq] using ih

/-- `rep` and `labelToRep` are the only functions with these values outside, on roots, and from a
    node to its parent. So to find them after an update, guess them and check these properties. -/
theorem rep_unique (f : Nat → Nat) (g : Nat → L)
    (outside : ∀ x, uf.size ≤ x → f x = x ∧ g x = neutral)
    (roots : ∀ x, uf.IsRoot x → f x = x ∧ g x = neutral)
    (parents : ∀ x (h : x < uf.size), uf.parent[x] ≠ x →
      f x = f uf.parent[x] ∧ g x = uf.label[x]'(uf.label_lt h) ≫ g uf.parent[x]) :
    uf.rep x = f x ∧ uf.labelToRep x = g x := by
  by_cases h : x < uf.size
  · simp only [rep, labelToRep, h, dite_true]
    fun_induction root uf x h with
    | case1 x h p hp => simp [roots x ⟨h, hp⟩]
    | case2 x h p hp r l eq ih =>
      have := parents x h hp
      simp_all [p]
  · rw [(rep_outside (by omega)).1, (rep_outside (by omega)).2, (outside x (by omega)).1,
      (outside x (by omega)).2]
    simp

/-- `uf'` has the same representatives and labels as `uf`. -/
def SameReps (uf uf' : LUF L) : Prop :=
  ∀ x, uf'.rep x = uf.rep x ∧ uf'.labelToRep x = uf.labelToRep x

theorem SameReps.related (h : SameReps uf uf') : uf'.Related x y l ↔ uf.Related x y l := by
  simp [Related, h x, h y]

end LeanLabeledUnionFind.LUF
