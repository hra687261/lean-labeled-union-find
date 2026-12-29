import LeanLabeledUnionFind.EagerLemmas

/-! # Information on classes

`InfoLUF` and `EagerInfoLUF` store one piece of information per class (for example, an interval), at
its representative. The information on a node is computed from it, using the label. -/

namespace LeanLabeledUnionFind

open LabelGroup

/-- Operations on pieces of information. With the laws of `LawfulInfo`, they form a commutative
    monoid. -/
class Info (I : Type) where
  /-- Combines two pieces of information (the monoid operation). -/
  meet : I → I → I
  /-- No information (the neutral element). -/
  top : I

open Info

/-- The laws of a commutative monoid, with the operation `meet` and the neutral element `top`. The
    operations on structures don't need them. -/
class LawfulInfo (I : Type) [Info I] : Prop where
  meet_assoc : ∀ u v w : I, meet (meet u v) w = meet u (meet v w)
  meet_comm : ∀ v w : I, meet v w = meet w v
  top_meet : ∀ v : I, meet top v = v

/-- How labels move information. If `x -(l)→ y` and `v` is information on `y`, then `act l v` is
    information on `x`. -/
class LabelGroupAction (L I : Type) where
  act : L → I → I

open LabelGroupAction

/-- The laws of an action of the group of labels on information, compatible with `meet`. The
    operations on structures don't need them. -/
class LawfulLabelGroupAction (L I : Type) [LabelGroup L] [Info I] [LabelGroupAction L I] :
    Prop where
  act_neutral : ∀ v : I, act (neutral : L) v = v
  act_comp : ∀ (a b : L) (v : I), act (a ≫ b) v = act a (act b v)
  act_meet : ∀ (a : L) (v w : I), act a (meet v w) = meet (act a v) (act a w)

variable {L I : Type} [LabelGroup L] [Info I] [LabelGroupAction L I]

/-- The information on `root`, the representative of a class made by merging those of `root₁` and
    `root₂`, with `root₁ -(l₁)→ root` and `root₂ -(l₂)→ root`. -/
def mergeInfo (info : Array I) (root₁ root₂ root : Nat) (l₁ l₂ : L)
    (h₁ : root₁ < info.size) (h₂ : root₂ < info.size) : Array I :=
  info.set! root (meet (act (inv l₁) info[root₁]) (act (inv l₂) info[root₂]))

/-- A `LUF` with information on each class. -/
structure InfoLUF (L I : Type) [LabelGroup L] extends LUF L where
  /-- The information on each representative. It is not updated for the other nodes. -/
  info : Array I
  info_size_eq : parent.size = info.size

namespace InfoLUF

omit [Info I] [LabelGroupAction L I] in
theorem info_lt (uf : InfoLUF L I) {i : Nat} (h : i < uf.size) : i < uf.info.size :=
  uf.info_size_eq ▸ h

/-- `n` nodes, each one alone in its class, without information. -/
def init (n : Nat) : InfoLUF L I where
  toLUF := LUF.init n
  info := Array.replicate n top
  info_size_eq := by simp [LUF.init]

/-- Adds a node, alone in its class, without information. Returns the new node. -/
def push (uf : InfoLUF L I) : InfoLUF L I × Nat :=
  let node := uf.size
  ({ toLUF := uf.toLUF.push.1, info := uf.info.push top,
     info_size_eq := by have := uf.info_size_eq; simp [LUF.push, this] }, node)

/-- The label `l` such that `i -(l)→ j`, or `none` if `i` and `j` aren't related. -/
def getRelation (uf : InfoLUF L I) (i j : Nat)
    (hi : i < uf.size := by luf_range) (hj : j < uf.size := by luf_range) :
    InfoLUF L I × Option L :=
  match h : uf.toLUF.getRelation i j with
  | (uf', l) =>
    ({ toLUF := uf', info := uf.info, info_size_eq := by have := uf.info_size_eq; grind }, l)

/-- The information on `i`. -/
def getInfo (uf : InfoLUF L I) (i : Nat) (h : i < uf.size := by luf_range) : InfoLUF L I × I :=
  match h' : uf.toLUF.find i with
  | (uf', root, l) =>
  have hroot : root < uf.info.size := by
    have := (uf.toLUF.find_isRoot i h).lt
    have := uf.info_size_eq
    grind
  let v := act l uf.info[root]
  ({ toLUF := uf', info := uf.info, info_size_eq := by have := uf.info_size_eq; grind }, v)

/-- Adds information on `i`. -/
def addInfo (uf : InfoLUF L I) (i : Nat) (v : I) (h : i < uf.size := by luf_range) :
    InfoLUF L I :=
  match h' : uf.toLUF.find i with
  | (uf', root, l) =>
  { toLUF := uf', info := uf.info.modify root (meet (act (inv l) v)),
    info_size_eq := by have := uf.info_size_eq; grind }

/-- Adds the relation `i -(l)→ j`, as in `LUF`, and combines the information of the two classes if
    they are merged. -/
def addRelation [DecidableEq L] (uf : InfoLUF L I) (i j : Nat) (l : L)
    (hi : i < uf.size := by luf_range) (hj : j < uf.size := by luf_range) :
    InfoLUF L I × Outcome L :=
  have hroot₁ : (uf.root i hi).1 < uf.size := by simpa [LUF.root_eq] using (LUF.rep_isRoot hi).lt
  have hroot₂ : (uf.root j hj).1 < uf.size := by simpa [LUF.root_eq] using (LUF.rep_isRoot hj).lt
  let root₁ := (uf.root i hi).1
  let root₂ := (uf.root j hj).1
  match h : uf.toLUF.addRelation i j l with
  | (uf', .added) =>
    let (root, l₁) := uf'.root root₁ (by grind)
    let l₂ := (uf'.root root₂ (by grind)).2
    ({ toLUF := uf',
       info := mergeInfo uf.info root₁ root₂ root l₁ l₂ (uf.info_lt hroot₁) (uf.info_lt hroot₂),
       info_size_eq := by have := uf.info_size_eq; grind [mergeInfo] }, .added)
  | (uf', o) =>
    ({ toLUF := uf', info := uf.info, info_size_eq := by have := uf.info_size_eq; grind }, o)

end InfoLUF

/-- An `EagerLUF` with information on each class. -/
structure EagerInfoLUF (L I : Type) [LabelGroup L] extends EagerLUF L where
  /-- The information on each representative. It is not updated for the other nodes. -/
  info : Array I
  info_size_eq : parent.size = info.size

namespace EagerInfoLUF

omit [Info I] [LabelGroupAction L I] in
theorem info_lt (uf : EagerInfoLUF L I) {i : Nat} (h : i < uf.size) : i < uf.info.size :=
  uf.info_size_eq ▸ h

/-- `n` nodes, each one alone in its class, without information. -/
def init (n : Nat) : EagerInfoLUF L I where
  toEagerLUF := EagerLUF.init n
  info := Array.replicate n top
  info_size_eq := by simp [EagerLUF.init, LUF.init]

/-- Adds a node, alone in its class, without information. Returns the new node. -/
def push (uf : EagerInfoLUF L I) : EagerInfoLUF L I × Nat :=
  let node := uf.size
  ({ toEagerLUF := uf.toEagerLUF.push.1, info := uf.info.push top,
     info_size_eq := by have := uf.info_size_eq; simp [EagerLUF.push, LUF.push, this] }, node)

/-- The information on `i`. -/
def getInfo (uf : EagerInfoLUF L I) (i : Nat) (h : i < uf.size := by luf_range) : I :=
  act (uf.find i).2 (uf.info[(uf.find i).1]'(uf.info_lt (uf.find_isRoot i h).lt))

/-- Adds information on `i`. -/
def addInfo (uf : EagerInfoLUF L I) (i : Nat) (v : I) (h : i < uf.size := by luf_range) :
    EagerInfoLUF L I :=
  let (root, l) := uf.find i
  { uf with
    info := uf.info.modify root (meet (act (inv l) v)),
    info_size_eq := by simp [uf.info_size_eq] }

/-- Adds the relation `i -(l)→ j`, as in `EagerLUF`, and combines the information of the two classes
    if they are merged. -/
def addRelation [DecidableEq L] (uf : EagerInfoLUF L I) (i j : Nat) (l : L)
    (hi : i < uf.size := by luf_range) (hj : j < uf.size := by luf_range) :
    EagerInfoLUF L I × Outcome L :=
  have hroot₁ := (uf.find_isRoot i hi).lt
  have hroot₂ := (uf.find_isRoot j hj).lt
  let root₁ := (uf.find i).1
  let root₂ := (uf.find j).1
  match h : uf.toEagerLUF.addRelation i j l with
  | (uf', .added) =>
    let (root, l₁) := uf'.find root₁
    let l₂ := (uf'.find root₂).2
    ({ toEagerLUF := uf',
       info := mergeInfo uf.info root₁ root₂ root l₁ l₂ (uf.info_lt hroot₁) (uf.info_lt hroot₂),
       info_size_eq := by have := uf.info_size_eq; grind [mergeInfo] }, .added)
  | (uf', o) =>
    ({ toEagerLUF := uf', info := uf.info,
       info_size_eq := by have := uf.info_size_eq; grind }, o)

end EagerInfoLUF

end LeanLabeledUnionFind
