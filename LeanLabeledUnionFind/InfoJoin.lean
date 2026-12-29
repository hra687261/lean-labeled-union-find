import LeanLabeledUnionFind.Info
import LeanLabeledUnionFind.JoinLemmas

/-! # Join of two structures with information

The join of `InfoLUF` (resp. `EagerInfoLUF`) keeps the relations that hold in both structures, and
combines their information with a function `combine`. This function is provided as a parameter, so
that the same operation can be used as a join or as a widening. -/

namespace LeanLabeledUnionFind

open Info LabelGroupAction

variable {L I : Type} [LabelGroup L] [DecidableEq L] [Info I] [LabelGroupAction L I]

omit [DecidableEq L] [Info I] in
/-- The information on `i`, without changing the structure. -/
def infoAt (uf : LUF L) (info : Array I) (size : uf.size = info.size) (i : Nat)
    (h : i < uf.size) : I :=
  act (uf.root i h).2 (info[(uf.root i h).1]'(by
    simpa [LUF.root_eq, ← size] using (LUF.rep_isRoot h).lt))

omit [DecidableEq L] in
/-- The information of the join `uf` of `uf₁` and `uf₂`. For each representative `r`, it combines
    the information on `r` in `uf₁` and in `uf₂`. -/
def joinInfo (combine : I → I → I) (uf₁ uf₂ uf : LUF L) (info₁ info₂ : Array I)
    (size₁ : uf₁.size = info₁.size) (size₂ : uf₂.size = info₂.size) {n : Nat}
    (size : uf.size = joinSize uf₁ uf₂ n) : Array I :=
  .ofFn fun r : Fin uf.size =>
    have h := lt_joinSize.1 (Nat.lt_of_lt_of_eq r.isLt size)
    if uf.parent[r]'r.isLt = r then
      combine (infoAt uf₁ info₁ size₁ r h.2.1) (infoAt uf₂ info₂ size₂ r h.2.2)
    else top

/-- The relations of `LUF.join`, with the information of both structures combined by `combine`.
    If `n` is given, only the nodes below `n` are kept. -/
def InfoLUF.join (combine : I → I → I) (uf₁ uf₂ : InfoLUF L I) (n : Nat := min uf₁.size uf₂.size) :
    InfoLUF L I where
  toLUF := uf₁.toLUF.join uf₂.toLUF n
  info := joinInfo combine uf₁.toLUF uf₂.toLUF (uf₁.toLUF.join uf₂.toLUF n) uf₁.info uf₂.info
    uf₁.info_size_eq uf₂.info_size_eq LUF.join_size
  info_size_eq := by simp [joinInfo, LUF.size]

/-- The relations of `EagerLUF.join`, with the information of both structures combined by
    `combine`. If `n` is given, only the nodes below `n` are kept. -/
def EagerInfoLUF.join (combine : I → I → I) (uf₁ uf₂ : EagerInfoLUF L I)
    (n : Nat := min uf₁.size uf₂.size) : EagerInfoLUF L I :=
  let uf := uf₁.toEagerLUF.join uf₂.toEagerLUF n
  { toEagerLUF := uf
    info := joinInfo combine uf₁.toLUF uf₂.toLUF uf.toLUF uf₁.info uf₂.info
      uf₁.info_size_eq uf₂.info_size_eq EagerLUF.join_size
    info_size_eq := by simp [joinInfo, LUF.size] }

end LeanLabeledUnionFind
