import LeanLabeledUnionFind.Basic

/-! # The labeled union-find is correct

`uf.rep x` is the representative of `x`, and `uf.labelToRep x` the label from `x` to it.
`uf.Related x y l` means `x -l→ y`.

## What is proved

* `related_refl`, `related_symm`, `related_trans`, `related_unique`: relations compose, and there
  is at most one label between two nodes.
* `related_init`: `init n` starts with each node related only to itself.
* `related_push`: `push` changes no relation.
* `find_snd`, `related_find`: `find` returns the representative and the label to it, and changes no
  relation.
* `getRelation_snd`, `related_getRelation`: `getRelation` returns the label between two nodes, and
  changes no relation.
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

/-! ## `init` and `push` -/

/-- In a new structure, each node is related only to itself. -/
theorem related_init {n : Nat} : (init n).Related x y l ↔ x = y ∧ l = neutral := by
  have alone (z : Nat) : (init n : LUF L).rep z = z ∧ (init n : LUF L).labelToRep z = neutral :=
    rep_unique id (fun _ => neutral) (by simp) (by simp) (by simp [init])
  simp [Related, alone]

@[grind =] theorem push_size : uf.push.1.size = uf.size + 1 := by
  simp [push, size]

/-- `push` returns the new node. -/
@[grind =] theorem push_snd : uf.push.2 = uf.size := rfl

theorem push_sameReps : SameReps uf uf.push.1 := by
  intro x
  apply rep_unique
  · intro x hx
    exact rep_outside (by grind)
  · intro x ⟨hx, eq⟩
    by_cases h : x < uf.size
    · exact rep_of_isRoot ⟨h, by grind [push]⟩
    · exact rep_outside (by omega)
  · intro x hx hp
    have := @rep_parent _ _ uf x
    have := uf.wf.label_size_eq
    grind [push]

/-- `push` changes no relation. -/
theorem related_push : uf.push.1.Related x y l ↔ uf.Related x y l := push_sameReps.related

/-! ## `find` -/

/-- `uf'` is `uf` after linking `i` to its grandparent. -/
theorem halve_sameReps (h : i < uf.size) (hp : uf.parent[i] < uf.size) (hne : uf.parent[i] ≠ i)
    (hparent : uf'.parent = uf.parent.set! i uf.parent[uf.parent[i]])
    (hlabel : uf'.label = uf.label.set! i
      (uf.label[i]'(uf.label_lt h) ≫ uf.label[uf.parent[i]]'(uf.label_lt hp))) :
    SameReps uf uf' := by
  have := uf.wf.grandparent_ne h hne
  have := uf.wf.label_size_eq
  intro x
  apply rep_unique
  · intro x hx
    exact rep_outside (by grind)
  · intro x ⟨hx, eq⟩
    exact rep_of_isRoot ⟨by grind, by grind⟩
  · intro x hx _
    have h₁ := rep_parent h
    have h₂ := rep_parent hp
    by_cases hxi : x = i
    · subst hxi
      simp [hparent, hlabel, h₁, h₂]
    · have hx' : x < uf.size := by grind
      have := rep_parent hx'
      grind

theorem findLoop_spec (h : i < uf.size) :
    SameReps uf (uf.findLoop i k h).1 ∧
    (uf.findLoop i k h).2 = (uf.rep i, k ≫ uf.labelToRep i) := by
  fun_induction findLoop uf i k h with
  | case1 uf i acc h p hp => simp [SameReps, rep_of_isRoot ⟨h, hp⟩]
  | case2 uf i acc h p hp hpar gp l uf' ih =>
    have same : SameReps uf uf' := halve_sameReps h hpar hp rfl rfl
    refine ⟨fun x => ?_, ?_⟩
    · simp [ih.1 x, same x]
    · simp [ih.2, same gp, rep_parent h, rep_parent hpar, gp, l, p]

theorem find_sameReps (h : i < uf.size) : SameReps uf (uf.find i h).1 := (findLoop_spec h).1

/-- `find` returns the representative and the label to it. -/
theorem find_snd (h : i < uf.size) : (uf.find i h).2 = (uf.rep i, uf.labelToRep i) := by
  simp [find, findLoop_spec h]

/-- `find` changes no relation. -/
theorem related_find (h : i < uf.size) : (uf.find i h).1.Related x y l ↔ uf.Related x y l :=
  (find_sameReps h).related

/-! ## `getRelation` -/

variable (hi : i < uf.size) (hj : j < uf.size)

@[grind =] theorem getRelation_size : (uf.getRelation i j hi hj).1.size = uf.size := by
  simp [getRelation, find_size]

theorem getRelation_sameReps : SameReps uf (uf.getRelation i j hi hj).1 := by
  intro x
  simp [getRelation, find_sameReps _ x]

/-- `getRelation` returns the label between `i` and `j`, if there is one. -/
theorem getRelation_snd : (uf.getRelation i j hi hj).2 = some l ↔ uf.Related i j l := by
  simp [getRelation, find_snd, find_sameReps _ _, Related, eq_comm]

/-- `getRelation` changes no relation. -/
theorem related_getRelation :
    (uf.getRelation i j hi hj).1.Related x y l ↔ uf.Related x y l :=
  (getRelation_sameReps hi hj).related

end LeanLabeledUnionFind.LUF
