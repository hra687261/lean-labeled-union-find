import LeanLabeledUnionFind.Basic

namespace LeanLabeledUnionFind

open LabelGroup

/-- A "flattened" `LUF` where each node points directly to its representative.

`find`, `getRelation` and `members` don't change the structure, so they return only their result.
Merging two classes updates every node of the smaller one, to make it point to the representative
of the larger one.

The rank of a representative is the number of other nodes in its class.

After `push` or `addRelation`, use the structure it returns, since the old one doesn't have the
change. Using the old one again is allowed (e.g. to backtrack), but the arrays are then copied
instead of being updated in place, which is slow. -/
structure EagerLUF (L : Type) [LabelGroup L] extends LUF L where
  /-- The nodes of each class, stored at its representative.
      It is empty for non-representative nodes. -/
  nodes : Array (List Nat)
deriving Inhabited

namespace EagerLUF

variable {L : Type} [LabelGroup L]

/-- Needed by `label[i]!`. -/
local instance : Inhabited L := ⟨neutral⟩

/-- `n` nodes, each one alone in its class. -/
def init (n : Nat) : EagerLUF L where
  toLUF := LUF.init n
  nodes := (Array.range n).map ([·])

/-- The structure with no nodes. Use `push` to add some. -/
def empty : EagerLUF L := init 0

/-- Adds a node, alone in its class. Returns the new node, which is `uf.size`.
    Inlined, so that the pair isn't allocated when the caller takes it apart right away. -/
@[inline] def push (uf : EagerLUF L) : EagerLUF L × Nat :=
  let (uf', node) := uf.toLUF.push
  ({ toLUF := uf', nodes := uf.nodes.push [node] }, node)

/-- The representative `r` of `i`, and the label from `i` to `r`. -/
def find (uf : EagerLUF L) (i : Nat) : Nat × L :=
  (uf.parent[i]!, uf.label[i]!)

/-- The label `l` such that `i -l→ j`, or `none` if `i` and `j` aren't related. -/
def getRelation (uf : EagerLUF L) (i j : Nat) : Option L :=
  let (root₁, label₁) := uf.find i
  let (root₂, label₂) := uf.find j
  if root₁ = root₂ then some (label₁ ≫ inv label₂) else none

/-- The nodes of the class of `i`, in no particular order. -/
def members (uf : EagerLUF L) (i : Nat) : List Nat :=
  uf.nodes[uf.parent[i]!]!

/-- Makes the given nodes point to `root`. `l` is the label from their old representative to
    `root`. -/
def relink (uf : LUF L) (root : Nat) (l : L) : List Nat → LUF L
  | [] => uf
  | x :: xs =>
    let uf' := { uf with
      parent := uf.parent.set! x root,
      label := uf.label.set! x (uf.label[x]! ≫ l) }
    relink uf' root l xs

/-- Merges the class of `root₁` into the class of `root₂`, two distinct representatives.
    `l` is the label from `root₁` to `root₂`. -/
def link (uf : EagerLUF L) (root₁ root₂ : Nat) (l : L) : EagerLUF L :=
  let nodes₁ := uf.nodes[root₁]!
  let nodes₂ := uf.nodes[root₂]!
  let rank₁ := uf.rank[root₁]!
  let rank₂ := uf.rank[root₂]!
  let uf' := { uf.toLUF with
    rank := uf.rank.set! root₂ (rank₁ + rank₂ + 1),
    numClasses := uf.numClasses - 1 }
  { toLUF := relink uf' root₂ l nodes₁,
    nodes := (uf.nodes.set! root₁ []).set! root₂ (nodes₁ ++ nodes₂) }

/-- Adds the relation `i -l→ j`, which merges the classes of `i` and `j` if they were different.
    If `i` and `j` are already related by another label, returns it as a conflict, and changes
    nothing. -/
def addRelation [DecidableEq L] (uf : EagerLUF L) (i j : Nat) (l : L) : EagerLUF L × Outcome L :=
  let (root₁, label₁) := uf.find i
  let (root₂, label₂) := uf.find j
  if root₁ = root₂ then
    let old := label₁ ≫ inv label₂
    (uf, if l = old then .known else .conflict old)
  else
    let l' := inv label₁ ≫ l ≫ label₂
    -- the smaller class is merged into the larger one
    if uf.rank[root₁]! < uf.rank[root₂]! then
      (uf.link root₁ root₂ l', .added)
    else
      (uf.link root₂ root₁ (inv l'), .added)

end EagerLUF

end LeanLabeledUnionFind
