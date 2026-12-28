import LeanLabeledUnionFind.Eager
import LeanUnionFind.Basic

/-! The label groups and the implementations compared, behind one interface. -/

namespace LeanLabeledUnionFindBench
open LeanLabeledUnionFind LabelGroup

-- `Ops` values are passed explicitly (`(ops := ...)`), never synthesized.
set_option warn.classDefReducibility false

/-! ## Labels -/

/-- No information: a plain union-find. -/
instance : LabelGroup Unit where
  neutral := ()
  comp _ _ := ()
  inv _ := ()
  assoc _ _ _ := rfl
  neutral_comp _ := rfl
  inv_comp _ := rfl

/-- `y = a * x + b`, a group whose operation is slow. -/
structure Affine where
  a : Rat
  b : Rat
  ne : a ≠ 0
deriving DecidableEq

instance : LabelGroup Affine where
  neutral := ⟨1, 0, by decide⟩
  comp f g := ⟨f.a * g.a, f.b * g.a + g.b, by have := f.ne; have := g.ne; grind⟩
  inv f := ⟨f.a⁻¹, -f.b * f.a⁻¹, by have := f.ne; grind⟩
  assoc f g h := by simp only [Affine.mk.injEq]; grind
  neutral_comp f := by cases f; simp only [Affine.mk.injEq]; grind
  inv_comp f := by have := f.ne; simp only [Affine.mk.injEq]; grind

/-! ## Implementations -/

/-- What workloads need. A class, so that generic code is specialized per instance. -/
class Ops (L σ : Type) where
  create : Nat → σ
  /-- `true` iff the relation didn't cause a conflict. -/
  add : σ → Nat → Nat → L → σ × Bool
  get : σ → Nat → Nat → σ × Option L
  numClasses : σ → Nat

variable {L : Type} [LabelGroup L] [DecidableEq L]

local instance : Inhabited L := ⟨neutral⟩

def ok : Outcome L → Bool
  | .conflict _ => false
  | _ => true

@[specialize] def lufOps : Ops L (LUF L) where
  create := LUF.init
  add uf i j l := let (uf, o) := uf.addRelation! i j l; (uf, ok o)
  get := LUF.getRelation!
  numClasses := LUF.numClasses

@[specialize] def eagerOps : Ops L (EagerLUF L) where
  create := EagerLUF.init
  add uf i j l := let (uf, o) := uf.addRelation! i j l; (uf, ok o)
  get uf i j := (uf, uf.getRelation! i j)
  numClasses uf := uf.numClasses

/-- `LUF` without proofs, with full path compression instead of halving. -/
structure Compress (L : Type) where
  parent : Array Nat
  label : Array L
  rank : Array Nat
  numClasses : Nat

@[specialize] partial def compress (parent : Array Nat) (label : Array L) (i : Nat) :
    Array Nat × Array L × Nat × L :=
  let p := parent[i]!
  if p == i then (parent, label, i, neutral) else
  let (parent, label, r, l) := compress parent label p
  let l := label[i]! ≫ l
  (parent.set! i r, label.set! i l, r, l)

@[specialize] def Compress.find : Compress L → Nat → Compress L × Nat × L
  | ⟨parent, label, rank, k⟩, i =>
    let (parent, label, r, l) := compress parent label i
    (⟨parent, label, rank, k⟩, r, l)

@[specialize] def Compress.add (uf : Compress L) (i j : Nat) (l : L) : Compress L × Bool :=
  let (uf, r₁, l₁) := uf.find i
  let (uf, r₂, l₂) := uf.find j
  if r₁ == r₂ then (uf, l = l₁ ≫ inv l₂) else
  let l := inv l₁ ≫ l ≫ l₂
  let (k₁, k₂) := (uf.rank[r₁]!, uf.rank[r₂]!)
  let (a, b, l) := if k₁ < k₂ then (r₁, r₂, l) else (r₂, r₁, inv l)
  ({ parent := uf.parent.set! a b, label := uf.label.set! a l, numClasses := uf.numClasses - 1,
     rank := if k₁ = k₂ then uf.rank.set! b (k₁ + 1) else uf.rank }, true)

@[specialize] def compressOps : Ops L (Compress L) where
  create n := ⟨Array.range n, Array.replicate n neutral, Array.replicate n 0, n⟩
  add := Compress.add
  get uf i j :=
    let (uf, r₁, l₁) := uf.find i
    let (uf, r₂, l₂) := uf.find j
    (uf, if r₁ == r₂ then some (l₁ ≫ inv l₂) else none)
  numClasses := Compress.numClasses

/-- `EagerLUF` without proofs, with the nodes of each class linked in a circle by `next`, instead of
    stored in lists. -/
structure Circle (L : Type) where
  parent : Array Nat
  label : Array L
  next : Array Nat
  classSize : Array Nat
  numClasses : Nat

/-- Makes the nodes from `x` to the end of the circle, which is `stop`, point to `root`. -/
@[specialize] partial def relink (parent : Array Nat) (label : Array L) (next : Array Nat)
    (root : Nat) (l : L) (stop x : Nat) : Array Nat × Array L × Array Nat :=
  let parent := parent.set! x root
  let label := label.modify x (· ≫ l)
  let x := next[x]!
  if x == stop then (parent, label, next) else relink parent label next root l stop x

@[specialize] def Circle.add (uf : Circle L) (i j : Nat) (l : L) : Circle L × Bool :=
  let ⟨parent, label, next, classSize, k⟩ := uf
  let (r₁, r₂, l₁, l₂) := (parent[i]!, parent[j]!, label[i]!, label[j]!)
  if r₁ == r₂ then (⟨parent, label, next, classSize, k⟩, l = l₁ ≫ inv l₂) else
  let l := inv l₁ ≫ l ≫ l₂
  let (s₁, s₂) := (classSize[r₁]!, classSize[r₂]!)
  let (a, b, l) := if s₁ < s₂ then (r₁, r₂, l) else (r₂, r₁, inv l)
  let (parent, label, next) := relink parent label next b l a a
  let next := next.swapIfInBounds a b
  (⟨parent, label, next, classSize.set! b (s₁ + s₂), k - 1⟩, true)

@[specialize] def circleOps : Ops L (Circle L) where
  create n := ⟨Array.range n, Array.replicate n neutral, Array.range n, Array.replicate n 1, n⟩
  add := Circle.add
  get uf i j := (uf, if uf.parent[i]! == uf.parent[j]! then
    some (uf.label[i]! ≫ inv uf.label[j]!) else none)
  numClasses := Circle.numClasses

/-- `lean-union-find`, without labels. -/
def unlabeledOps : Ops Unit LeanUnionFind.UF where
  create := LeanUnionFind.UF.init
  add uf i j _ := ((uf.union! i j).1, true)
  get uf i j := let (uf, b) := uf.same! i j; (uf, if b then some () else none)
  numClasses := LeanUnionFind.UF.numClasses

end LeanLabeledUnionFindBench
