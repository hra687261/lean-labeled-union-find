import LeanLabeledUnionFind.Basic
import LeanLabeledUnionFind.EagerWF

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
  /-- Each node points directly to its representative, and `nodes` is correct. -/
  ewf : EagerWF parent nodes

namespace EagerLUF

variable {L : Type} [LabelGroup L]

theorem nodes_lt (uf : EagerLUF L) {i : Nat} (h : i < uf.size) : i < uf.nodes.size :=
  uf.ewf.size_eq ▸ h

/-- `n` nodes, each one alone in its class. -/
def init (n : Nat) : EagerLUF L where
  toLUF := LUF.init n
  nodes := (Array.range n).map ([·])
  ewf := EagerWF.init n

/-- The structure with no nodes. Use `push` to add some. -/
def empty : EagerLUF L := init 0

/-- Adds a node, alone in its class. Returns the new node, which is `uf.size`.
    Inlined, so that the pair isn't allocated when the caller takes it apart right away. -/
@[inline] def push (uf : EagerLUF L) : EagerLUF L × Nat :=
  let node := uf.size
  ({ toLUF := uf.toLUF.push.1, nodes := uf.nodes.push [node],
     ewf := uf.ewf.push uf.wf.parent_valid }, node)

/-- The representative `r` of `i`, and the label from `i` to `r`. Inlined, so that the pair isn't
    allocated. -/
@[inline] def find (uf : EagerLUF L) (i : Nat) (h : i < uf.size := by luf_range) : Nat × L :=
  (uf.parent[i], uf.label[i]'(uf.label_lt h))

/-- The label `l` such that `i -(l)→ j`, or `none` if `i` and `j` aren't related. -/
@[inline] def getRelation (uf : EagerLUF L) (i j : Nat)
    (hi : i < uf.size := by luf_range) (hj : j < uf.size := by luf_range) : Option L :=
  let (root₁, label₁) := uf.find i
  let (root₂, label₂) := uf.find j
  if root₁ = root₂ then some (label₁ ≫ inv label₂) else none

/-- The nodes of the class of `i`, in no particular order. -/
def members (uf : EagerLUF L) (i : Nat) (h : i < uf.size := by luf_range) : List Nat :=
  uf.nodes[uf.parent[i]]'(uf.nodes_lt (uf.wf.parent_valid i h))

/-- The node returned by `find` is a root. -/
theorem find_isRoot (uf : EagerLUF L) (i : Nat) (h : i < uf.size) : uf.IsRoot (uf.find i h).1 :=
  have valid := uf.wf.parent_valid i h
  ⟨valid, uf.ewf.parent_root i h valid⟩

/-- Merges the class of `root₁` into the class of `root₂`, two distinct representatives.
    `l` is the label from `root₁` to `root₂`. -/
def link (uf : EagerLUF L) (root₁ root₂ : Nat) (l : L)
    (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂) (hne : root₁ ≠ root₂) : EagerLUF L :=
  have lt₁ := uf.nodes_lt hroot₁.lt
  have lt₂ := uf.nodes_lt hroot₂.lt
  let nodes₁ := uf.nodes[root₁]
  let nodes₂ := uf.nodes[root₂]
  let rank := uf.rank[root₁]'(uf.rank_lt hroot₁.lt) + uf.rank[root₂]'(uf.rank_lt hroot₂.lt) + 1
  have h := uf.ewf.relinked (b := root₂) (l := l) uf.wf.label_size_eq lt₁
  { parent := nodes₁.foldl (·.set! · root₂) uf.parent,
    label := nodes₁.foldl (·.modify · (· ≫ l)) uf.label,
    rank := uf.rank.set! root₂ rank,
    numClasses := uf.numClasses - 1,
    maxRank := max uf.maxRank rank,
    nodes := (uf.nodes.set! root₁ []).set! root₂ (nodes₁ ++ nodes₂),
    wf := uf.wf.relink h hroot₂.lt hroot₂.parent_eq hne
      (uf.rank_lt hroot₁.lt) (uf.rank_lt hroot₂.lt) (by omega) (by omega),
    numClasses_eq := by
      rw [numRoots_relink h hroot₁.lt hroot₂.lt hroot₁.parent_eq hroot₂.parent_eq hne,
        uf.numClasses_eq],
    ewf := uf.ewf.link h hroot₁.lt hroot₂.lt hroot₁.parent_eq hroot₂.parent_eq hne lt₁ lt₂ }

/-- Adds the relation `i -(l)→ j`, which merges the classes of `i` and `j` if they were different.
    If `i` and `j` are already related by another label, returns it as a conflict, and changes
    nothing. -/
def addRelation [DecidableEq L] (uf : EagerLUF L) (i j : Nat) (l : L)
    (hi : i < uf.size := by luf_range) (hj : j < uf.size := by luf_range) :
    EagerLUF L × Outcome L :=
  match h₁ : uf.find i hi, h₂ : uf.find j hj with
  | (root₁, label₁), (root₂, label₂) =>
  if hne : root₁ = root₂ then
    let old := label₁ ≫ inv label₂
    (uf, if l = old then .known else .conflict old)
  else
    have hroot₁ : uf.IsRoot root₁ := by simpa [h₁] using uf.find_isRoot i hi
    have hroot₂ : uf.IsRoot root₂ := by simpa [h₂] using uf.find_isRoot j hj
    let l' := inv label₁ ≫ l ≫ label₂
    -- the smaller class is merged into the larger one
    if uf.rank[root₁]'(uf.rank_lt hroot₁.lt) < uf.rank[root₂]'(uf.rank_lt hroot₂.lt) then
      (uf.link root₁ root₂ l' hroot₁ hroot₂ hne, .added)
    else
      (uf.link root₂ root₁ (inv l') hroot₂ hroot₁ (Ne.symm hne), .added)

/-! ## Range checked at run time

Instead of a range proof, these panic if a node is out of range: they print an error, and the
program goes on with the structure unchanged. -/

/-- Like `find`, but panics if `i` is out of range, and returns `i` and `neutral`. -/
def find! (uf : EagerLUF L) (i : Nat) : Nat × L :=
  if h : i < uf.size then uf.find i h
  else @panic _ ⟨(i, neutral)⟩ "EagerLUF.find!: node out of range"

/-- Like `getRelation`, but panics if `i` or `j` is out of range, and returns `none`. -/
def getRelation! (uf : EagerLUF L) (i j : Nat) : Option L :=
  if h : i < uf.size ∧ j < uf.size then uf.getRelation i j h.1 h.2
  else panic "EagerLUF.getRelation!: node out of range"

/-- Like `members`, but panics if `i` is out of range, and returns `[]`. -/
def members! (uf : EagerLUF L) (i : Nat) : List Nat :=
  if h : i < uf.size then uf.members i h
  else panic "EagerLUF.members!: node out of range"

/-- Like `addRelation`, but panics if `i` or `j` is out of range, and returns `known`. -/
def addRelation! [DecidableEq L] (uf : EagerLUF L) (i j : Nat) (l : L) :
    EagerLUF L × Outcome L :=
  if h : i < uf.size ∧ j < uf.size then uf.addRelation i j l h.1 h.2
  else @panic _ ⟨(uf, .known)⟩ "EagerLUF.addRelation!: node out of range"

end EagerLUF

end LeanLabeledUnionFind
