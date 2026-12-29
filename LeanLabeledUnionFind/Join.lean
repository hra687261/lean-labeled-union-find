import LeanLabeledUnionFind.Eager
import Std.Data.TreeMap

/-! # Join of two structures

The join keeps the relations that hold in both structures (for example, after the two branches of an
`if`). Two nodes are related by the same label in both exactly when they have the same `JoinKey`. -/

namespace LeanLabeledUnionFind

open LabelGroup

variable {L : Type} [LabelGroup L]

/-- The key of a node: its representative in each structure, and its `delta`.
    Two nodes are related by the same label in `luf₁` and `luf₂` exactly when they have the same
    key.

    If `n₁` and `n₂` are in the same class in each structure:
    - in `luf₁`, `n₁ -(l₁)→ r₁` and `n₂ -(l₁')→ r₁`, so `n₁ -(l₁ ≫ inv l₁')→ n₂`
    - in `luf₂`, `n₁ -(l₂)→ r₂` and `n₂ -(l₂')→ r₂`, so `n₁ -(l₂ ≫ inv l₂')→ n₂`

    The keys are:
    - for `n₁`: `⟨r₁, r₂, inv l₁ ≫ l₂⟩`
    - for `n₂`: `⟨r₁, r₂, inv l₁' ≫ l₂'⟩`

    They are equal exactly when `l₁ ≫ inv l₁' = l₂ ≫ inv l₂'`, i.e. when the label from `n₁` to
    `n₂` is the same in `luf₁` and `luf₂`. -/
structure JoinKey (L : Type) where
  /-- `r₁ = root(luf₁, n)` The representative of the class of `n` in the first structure. -/
  root₁ : Nat
  /-- `r₂ = root(luf₂, n)` The representative of the class of `n` in the second structure. -/
  root₂ : Nat
  /-- `delta = inv l₁ ≫ l₂` (with `n -(l₁)→ r₁` and `n -(l₂)→ r₂`).
      Nodes with the same representatives have the same `delta` when both structures relate them by
      the same label. -/
  delta : L
deriving DecidableEq

/-- The key of the node `x`, and its label to its representative in `uf₁`. -/
def joinKey (uf₁ uf₂ : LUF L) (x : Nat) (h₁ : x < uf₁.size) (h₂ : x < uf₂.size) : JoinKey L × L :=
  let (root₁, label₁) := uf₁.root x h₁
  let (root₂, label₂) := uf₂.root x h₂
  (⟨root₁, root₂, inv label₁ ≫ label₂⟩, label₁)

/-- The number of nodes of a join. -/
def joinSize (uf₁ uf₂ : LUF L) (n : Nat) : Nat := min n (min uf₁.size uf₂.size)

theorem lt_joinSize {uf₁ uf₂ : LUF L} {n x : Nat} :
    x < joinSize uf₁ uf₂ n ↔ x < n ∧ x < uf₁.size ∧ x < uf₂.size := by simp [joinSize, Nat.lt_min]

/-- Compares pairs of representatives. -/
abbrev compareRoots : Nat × Nat → Nat × Nat → Ordering :=
  compareLex (compareOn Prod.fst) (compareOn Prod.snd)

/-- Maps `(root₁, root₂)` to a list of `(delta, x, l)`, where `x` is the first node with the key
    `⟨root₁, root₂, delta⟩`, and `x -(l)→ root₁` in the first structure. -/
abbrev FirstNodes (L : Type) := Std.TreeMap (Nat × Nat) (List (L × Nat × L)) compareRoots

namespace FirstNodes

def find [DecidableEq L] (first : FirstNodes L) (key : JoinKey L) : Option (Nat × L) :=
  (first.getD (key.root₁, key.root₂) []).lookup key.delta

def add (first : FirstNodes L) (key : JoinKey L) (node : Nat × L) : FirstNodes L :=
  let roots := (key.root₁, key.root₂)
  first.insert roots ((key.delta, node) :: first.getD roots [])

end FirstNodes

/-- Relates `x` to the first node with the same key, if there is one. Otherwise, stores `x` as the
    first one. -/
def joinStep [DecidableEq L] (uf₁ uf₂ : LUF L) (x : Nat) (h₁ : x < uf₁.size) (h₂ : x < uf₂.size) :
    FirstNodes L × List (Nat × Nat × L) → FirstNodes L × List (Nat × Nat × L)
  | (first, relations) =>
    let (key, label) := joinKey uf₁ uf₂ x h₁ h₂
    match first.find key with
    | some (y, label') => (first, (x, y, label ≫ inv label') :: relations)
    | none => (first.add key (x, label), relations)

/-- Relations `(x, y, l)` from which all those that hold in both structures follow. -/
def joinRelations [DecidableEq L] (uf₁ uf₂ : LUF L) (n : Nat) : List (Nat × Nat × L) :=
  let step x hx state :=
    have ⟨_, h₁, h₂⟩ := lt_joinSize.1 hx
    joinStep uf₁ uf₂ x h₁ h₂ state
  let (_, relations) := (joinSize uf₁ uf₂ n).fold step (∅, [])
  relations

/-- The relations that hold in both `uf₁` and `uf₂`. If `n` is given, only the nodes below `n` are
    kept. -/
def LUF.join [DecidableEq L] (uf₁ uf₂ : LUF L) (n : Nat := min uf₁.size uf₂.size) : LUF L :=
  (joinRelations uf₁ uf₂ n).foldl
    (fun uf (x, y, l) => (uf.addRelation! x y l).1)
    (LUF.init (joinSize uf₁ uf₂ n))

/-- The relations that hold in both `uf₁` and `uf₂`, as `LUF.join`. -/
def EagerLUF.join [DecidableEq L] (uf₁ uf₂ : EagerLUF L) (n : Nat := min uf₁.size uf₂.size) :
    EagerLUF L :=
  (joinRelations uf₁.toLUF uf₂.toLUF n).foldl
    (fun uf (x, y, l) => (uf.addRelation! x y l).1)
    (EagerLUF.init (joinSize uf₁.toLUF uf₂.toLUF n))

end LeanLabeledUnionFind
