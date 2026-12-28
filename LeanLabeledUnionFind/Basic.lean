import LeanLabeledUnionFind.WF

namespace LeanLabeledUnionFind

open LabelGroup

/-- A labeled union-find over the nodes `0`, ..., `uf.size - 1`, with path halving and union by
rank.

After an operation, use the structure it returns, since the old one doesn't have the change.
Using the old one again is allowed (e.g. to backtrack), but the arrays are then copied instead of
being updated in place, which is slow. -/
structure LUF (L : Type) [LabelGroup L] where
  /-- The parent of each node. Roots are their own parent. -/
  parent : Array Nat
  /-- The label from each node to its parent. It is `neutral` for roots. -/
  label : Array L
  /-- The rank of each node, an upper bound on the height of its tree. -/
  rank : Array Nat
  /-- The number of classes. -/
  numClasses : Nat
  /-- An upper bound on the ranks. Only used to prove that `find` and `root` terminate. -/
  maxRank : Nat
  /-- The arrays represent a valid labeled union-find. -/
  wf : WF parent label rank maxRank
  /-- There is one root per class. -/
  numClasses_eq : numClasses = numRoots parent

/-- What `addRelation` did with the new relation. -/
inductive Outcome (L : Type) where
  /-- The nodes weren't related, and now they are. -/
  | added
  /-- The nodes were already related by the same label. -/
  | known
  /-- The nodes were already related by a different label, `old`, which is kept. -/
  | conflict (old : L)
deriving Repr, DecidableEq

/-- Tries to prove that a node is in range.
    It is used as the proof by default for the operations on nodes. -/
macro "luf_range" : tactic => `(tactic| first | assumption | grind | decide)

namespace LUF

variable {L : Type} [LabelGroup L]

/-- Number of nodes. The nodes are `0`, ..., `uf.size - 1`. -/
abbrev size (uf : LUF L) : Nat := uf.parent.size

theorem label_lt (uf : LUF L) {i : Nat} (h : i < uf.size) : i < uf.label.size :=
  uf.wf.label_size_eq ▸ h

theorem rank_lt (uf : LUF L) {i : Nat} (h : i < uf.size) : i < uf.rank.size :=
  uf.wf.size_eq ▸ h

/-- `n` nodes, each one alone in its class. -/
def init (n : Nat) : LUF L where
  parent := Array.range n
  label := Array.replicate n neutral
  rank := Array.replicate n 0
  numClasses := n
  maxRank := 0
  wf := WF.init n
  numClasses_eq := (numRoots_range n).symm

/-- The structure with no nodes. Use `push` to add some. -/
def empty : LUF L := init 0

/-- Adds a node, alone in its class. Returns the new node, which is `uf.size`.
    Inlined, so that the pair isn't allocated when the caller takes it apart right away. -/
@[inline] def push (uf : LUF L) : LUF L × Nat :=
  let node := uf.size
  let uf' := { uf with
    parent := uf.parent.push node,
    label := uf.label.push neutral,
    rank := uf.rank.push 0,
    numClasses := uf.numClasses + 1,
    wf := uf.wf.push,
    numClasses_eq := by rw [numRoots_push, uf.numClasses_eq] }
  (uf', node)

/-- The representative `r` of `i` (the root of the tree representing its class), and the label
    from `i` to `r`, without modifying the structure. -/
def root (uf : LUF L) (i : Nat) (h : i < uf.size) : Nat × L :=
  let p := uf.parent[i]
  if hp : p = i then (i, neutral) else
  let (r, l) := uf.root p (uf.wf.parent_valid i h)
  (r, uf.label[i]'(uf.label_lt h) ≫ l)
termination_by uf.maxRank - uf.rank[i]!
decreasing_by exact uf.wf.parent_decreasing h hp

/-- The loop of `find`. `acc` is the label from the first node to `i`. -/
def findLoop (uf : LUF L) (i : Nat) (acc : L) (h : i < uf.size) : LUF L × Nat × L :=
  let p := uf.parent[i]
  if hp : p = i then (uf, i, acc) else
  have hpar : p < uf.size := uf.wf.parent_valid i h
  let gp := uf.parent[p]
  let l := uf.label[i]'(uf.label_lt h) ≫ uf.label[p]'(uf.label_lt hpar)
  let uf' := { uf with
    parent := uf.parent.set! i gp,
    label := uf.label.set! i l,
    wf := uf.wf.halve h hp l,
    numClasses_eq := by
      rw [numRoots_set_nonroot h hp (uf.wf.grandparent_ne h hp), uf.numClasses_eq] }
  findLoop uf' gp (acc ≫ l) (by simpa [uf', size] using uf.wf.parent_valid p hpar)
termination_by uf.maxRank - uf.rank[i]!
decreasing_by exact uf.wf.grandparent_decreasing h hp

/-- The representative `r` of `i`, and the label from `i` to `r`, with path halving: each visited
    node is linked to its grandparent. -/
def find (uf : LUF L) (i : Nat) (h : i < uf.size := by luf_range) : LUF L × Nat × L :=
  uf.findLoop i neutral h

/-- `r` is a node and its own parent. -/
structure IsRoot (uf : LUF L) (r : Nat) : Prop where
  lt : r < uf.size
  parent_eq : uf.parent[r] = r

theorem findLoop_size (uf : LUF L) (i : Nat) (acc : L) (h : i < uf.size) :
    (uf.findLoop i acc h).1.size = uf.size := by
  fun_induction findLoop uf i acc h with
  | case1 => rfl
  | case2 uf i acc h p hp hpar gp l uf' ih => simpa [uf', size] using ih

/-- `find` keeps the number of nodes. -/
@[grind =] theorem find_size (uf : LUF L) (i : Nat) (h : i < uf.size) :
    (uf.find i h).1.size = uf.size := uf.findLoop_size i neutral h

/-- The node returned by `find` is a root of the updated structure. -/
theorem find_isRoot (uf : LUF L) (i : Nat) (h : i < uf.size) :
    (uf.find i h).1.IsRoot (uf.find i h).2.1 := by
  unfold find
  fun_induction findLoop uf i neutral h with
  | case1 uf i acc h p hp => exact ⟨h, hp⟩
  | case2 uf i acc h p hp hpar gp l uf' ih => exact ih

/-- `find` keeps existing roots as roots. -/
theorem find_keeps_isRoot (uf : LUF L) (i : Nat) (h : i < uf.size) {r : Nat}
    (hr : uf.IsRoot r) : (uf.find i h).1.IsRoot r := by
  unfold find
  fun_induction findLoop uf i neutral h with
  | case1 => exact hr
  | case2 uf i acc h p hp hpar gp l uf' ih =>
    have ⟨_, _⟩ := hr
    exact ih ⟨by grind, by grind⟩

/-- Merges the classes of two distinct roots by linking the one with the lower rank to the other.
    `l` is the label from `root₁` to `root₂`. -/
def link (uf : LUF L) (root₁ root₂ : Nat) (l : L)
    (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂) (hne : root₁ ≠ root₂) : LUF L :=
  have lt₁ : root₁ < uf.rank.size := uf.rank_lt hroot₁.lt
  have lt₂ : root₂ < uf.rank.size := uf.rank_lt hroot₂.lt
  let rank₁ := uf.rank[root₁]
  let rank₂ := uf.rank[root₂]
  if hlt : rank₁ < rank₂ then
    { uf with
      parent := uf.parent.set! root₁ root₂,
      label := uf.label.set! root₁ l,
      numClasses := uf.numClasses - 1,
      wf := uf.wf.link lt₁ lt₂ hlt l,
      numClasses_eq := by
        rw [numRoots_set_root hroot₁.lt hroot₁.parent_eq hne.symm, uf.numClasses_eq] }
  else if hgt : rank₁ > rank₂ then
    { uf with
      parent := uf.parent.set! root₂ root₁,
      label := uf.label.set! root₂ (inv l),
      numClasses := uf.numClasses - 1,
      wf := uf.wf.link lt₂ lt₁ hgt (inv l),
      numClasses_eq := by
        rw [numRoots_set_root hroot₂.lt hroot₂.parent_eq hne, uf.numClasses_eq] }
  else
    { uf with
      parent := uf.parent.set! root₂ root₁,
      label := uf.label.set! root₂ (inv l),
      rank := uf.rank.set! root₁ (rank₁ + 1),
      numClasses := uf.numClasses - 1,
      maxRank := max uf.maxRank (rank₁ + 1),
      wf := uf.wf.linkEq hroot₁.lt hne hroot₁.parent_eq lt₁ lt₂ (by omega) (inv l),
      numClasses_eq := by
        rw [numRoots_set_root hroot₂.lt hroot₂.parent_eq hne, uf.numClasses_eq] }

/-- Adds the relation `i -(l)→ j`, which merges the classes of `i` and `j` if they were different.
    If `i` and `j` are already related by another label, returns it as a conflict, and changes no
    relation. -/
def addRelation [DecidableEq L] (uf : LUF L) (i j : Nat) (l : L)
    (hi : i < uf.size := by luf_range) (hj : j < uf.size := by luf_range) : LUF L × Outcome L :=
  match h₁ : uf.find i hi with
  | (uf₁, root₁, label₁) =>
  match h₂ : uf₁.find j with
  | (uf₂, root₂, label₂) =>
  if hne : root₁ = root₂ then
    let old := label₁ ≫ inv label₂
    (uf₂, if l = old then .known else .conflict old)
  else
    -- `root₁` is a root after the first `find`, and the second one keeps it a root
    have hroot₁ : uf₂.IsRoot root₁ := by
      have := uf.find_isRoot i hi
      have := uf₁.find_keeps_isRoot j (r := root₁)
      grind
    have hroot₂ : uf₂.IsRoot root₂ := by
      have := uf₁.find_isRoot j
      grind
    (uf₂.link root₁ root₂ (inv label₁ ≫ l ≫ label₂) hroot₁ hroot₂ hne, .added)

/-- The label `l` such that `i -(l)→ j`, or `none` if `i` and `j` aren't related. -/
def getRelation (uf : LUF L) (i j : Nat)
    (hi : i < uf.size := by luf_range) (hj : j < uf.size := by luf_range) : LUF L × Option L :=
  match h₁ : uf.find i hi with
  | (uf₁, root₁, label₁) =>
  match uf₁.find j with
  | (uf₂, root₂, label₂) =>
  (uf₂, if root₁ = root₂ then some (label₁ ≫ inv label₂) else none)

/-! ## Range checked at run time

Instead of a range proof, these panic if a node is out of range: they print an error, and the
program goes on with the structure unchanged. -/

/-- Like `find`, but panics if `i` is out of range, and returns `i` and `neutral`. -/
def find! (uf : LUF L) (i : Nat) : LUF L × Nat × L :=
  if h : i < uf.size then uf.find i h
  else @panic _ ⟨(uf, i, neutral)⟩ "LUF.find!: node out of range"

/-- Like `addRelation`, but panics if `i` or `j` is out of range, and returns `known`. -/
def addRelation! [DecidableEq L] (uf : LUF L) (i j : Nat) (l : L) : LUF L × Outcome L :=
  if h : i < uf.size ∧ j < uf.size then uf.addRelation i j l h.1 h.2
  else @panic _ ⟨(uf, .known)⟩ "LUF.addRelation!: node out of range"

/-- Like `getRelation`, but panics if `i` or `j` is out of range, and returns `none`. -/
def getRelation! (uf : LUF L) (i j : Nat) : LUF L × Option L :=
  if h : i < uf.size ∧ j < uf.size then uf.getRelation i j h.1 h.2
  else @panic _ ⟨(uf, none)⟩ "LUF.getRelation!: node out of range"

/-! ## Display -/

/-- The classes, as lists of nodes grouped by representative, each node with its label to the
    representative. -/
def classes (uf : LUF L) : List (List (Nat × L)) := Id.run do
  let n := uf.size
  let mut byRoot : Array (List (Nat × L)) := Array.replicate n []
  for h : i in (List.range n).reverse do
    let (r, l) := uf.root i (by simpa using h)
    byRoot := byRoot.modify r ((i, l) :: ·)
  return byRoot.toList.filter (!·.isEmpty)

end LUF

end LeanLabeledUnionFind
