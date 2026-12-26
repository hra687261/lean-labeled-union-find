import LeanLabeledUnionFind.LabelGroup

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
deriving Inhabited

/-- What `addRelation` did with the new relation. -/
inductive Outcome (L : Type) where
  /-- The nodes weren't related, and now they are. -/
  | added
  /-- The nodes were already related by the same label. -/
  | known
  /-- The nodes were already related by a different label, `old`, which is kept. -/
  | conflict (old : L)
deriving Repr, DecidableEq

namespace LUF

variable {L : Type} [LabelGroup L]

/-- Needed by `partial` and `label[i]!`. -/
local instance : Inhabited L := ⟨neutral⟩

/-- Number of nodes. The nodes are `0`, ..., `uf.size - 1`. -/
abbrev size (uf : LUF L) : Nat := uf.parent.size

/-- `n` nodes, each one alone in its class. -/
def init (n : Nat) : LUF L where
  parent := Array.range n
  label := Array.replicate n neutral
  rank := Array.replicate n 0
  numClasses := n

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
    numClasses := uf.numClasses + 1 }
  (uf', node)

/-- The representative `r` of `i` (the root of the tree representing its class), and the label
    from `i` to `r`, without modifying the structure. -/
partial def root (uf : LUF L) (i : Nat) : Nat × L :=
  let p := uf.parent[i]!
  if p = i then (i, neutral) else
  let (r, l) := uf.root p
  (r, uf.label[i]! ≫ l)

/-- The loop of `find`. `acc` is the label from the first node to `i`. -/
partial def findLoop (uf : LUF L) (i : Nat) (acc : L) : LUF L × Nat × L :=
  let p := uf.parent[i]!
  if p = i then (uf, i, acc) else
  let gp := uf.parent[p]!
  let l := uf.label[i]! ≫ uf.label[p]!
  let uf' := { uf with
    parent := uf.parent.set! i gp,
    label := uf.label.set! i l }
  findLoop uf' gp (acc ≫ l)

/-- The representative `r` of `i`, and the label from `i` to `r`, with path halving: each visited
    node is linked to its grandparent. -/
def find (uf : LUF L) (i : Nat) : LUF L × Nat × L :=
  uf.findLoop i neutral

/-- Merges the classes of two distinct roots by linking the one with the lower rank to the other.
    `l` is the label from `root₁` to `root₂`. -/
def link (uf : LUF L) (root₁ root₂ : Nat) (l : L) : LUF L :=
  let rank₁ := uf.rank[root₁]!
  let rank₂ := uf.rank[root₂]!
  if rank₁ < rank₂ then
    { uf with
      parent := uf.parent.set! root₁ root₂,
      label := uf.label.set! root₁ l,
      numClasses := uf.numClasses - 1 }
  else if rank₁ > rank₂ then
    { uf with
      parent := uf.parent.set! root₂ root₁,
      label := uf.label.set! root₂ (inv l),
      numClasses := uf.numClasses - 1 }
  else
    { uf with
      parent := uf.parent.set! root₂ root₁,
      label := uf.label.set! root₂ (inv l),
      rank := uf.rank.set! root₁ (rank₁ + 1),
      numClasses := uf.numClasses - 1 }

/-- Adds the relation `i -l→ j`, which merges the classes of `i` and `j` if they were different.
    If `i` and `j` are already related by another label, returns it as a conflict, and changes no
    relation. -/
def addRelation [DecidableEq L] (uf : LUF L) (i j : Nat) (l : L) : LUF L × Outcome L :=
  let (uf₁, root₁, label₁) := uf.find i
  let (uf₂, root₂, label₂) := uf₁.find j
  if root₁ = root₂ then
    let old := label₁ ≫ inv label₂
    (uf₂, if l = old then .known else .conflict old)
  else
    (uf₂.link root₁ root₂ (inv label₁ ≫ l ≫ label₂), .added)

/-- The label `l` such that `i -l→ j`, or `none` if `i` and `j` aren't related. -/
def getRelation (uf : LUF L) (i j : Nat) : LUF L × Option L :=
  let (uf₁, root₁, label₁) := uf.find i
  let (uf₂, root₂, label₂) := uf₁.find j
  (uf₂, if root₁ = root₂ then some (label₁ ≫ inv label₂) else none)

/-! ## Display -/

/-- The classes, as lists of nodes grouped by representative, each node with its label to the
    representative. -/
def classes (uf : LUF L) : List (List (Nat × L)) := Id.run do
  let n := uf.size
  let mut byRoot : Array (List (Nat × L)) := Array.replicate n []
  for i in (List.range n).reverse do
    let (r, l) := uf.root i
    byRoot := byRoot.modify r ((i, l) :: ·)
  return byRoot.toList.filter (!·.isEmpty)

end LUF

end LeanLabeledUnionFind
