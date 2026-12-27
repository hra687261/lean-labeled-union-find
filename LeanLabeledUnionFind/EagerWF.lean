import LeanLabeledUnionFind.WF

/-! # The eager union-find invariant

`EagerWF` is what `EagerLUF` needs in addition to `WF`. -/

namespace LeanLabeledUnionFind

open LabelGroup

/-- Every node points directly to its root, and `nodes` stores the nodes of each class at its
    root. -/
structure EagerWF (parent : Array Nat) (nodes : Array (List Nat)) : Prop where
  size_eq : parent.size = nodes.size
  parent_root : ∀ i (h : i < parent.size) (h' : parent[i] < parent.size),
    parent[parent[i]] = parent[i]
  mem_nodes : ∀ r (h : r < nodes.size) i, i ∈ nodes[r] ↔ ∃ h : i < parent.size, parent[i] = r
  nodup : ∀ r (h : r < nodes.size), nodes[r].Nodup

theorem EagerWF.init (n : Nat) : EagerWF (Array.range n) ((Array.range n).map ([·])) := by
  constructor <;> grind

variable {L : Type} [LabelGroup L] {parent parent' rank : Array Nat} {label label' : Array L}
  {nodes : Array (List Nat)} {maxRank a b : Nat} {l : L}

theorem EagerWF.push (ewf : EagerWF parent nodes) (valid : ∀ i (h : i < parent.size),
    parent[i] < parent.size) :
    EagerWF (parent.push parent.size) (nodes.push [parent.size]) := by
  have ⟨size_eq, root, mem, nodup⟩ := ewf
  constructor <;> grind

/-! ## Updates of a list of nodes -/

theorem foldl_set (xs : List Nat) (parent : Array Nat) :
    ∃ h : (xs.foldl (·.set! · b) parent).size = parent.size, ∀ i (hi : i < parent.size),
      (xs.foldl (·.set! · b) parent)[i] = if i ∈ xs then b else parent[i] := by
  induction xs generalizing parent with
  | nil => simp
  | cons x xs ih =>
    have ⟨h, ih⟩ := ih (parent.set! x b)
    exact ⟨by simpa using h, by grind⟩

omit [LabelGroup L] in
theorem foldl_modify (xs : List Nat) (nodup : xs.Nodup) (f : L → L) (label : Array L) :
    ∃ h : (xs.foldl (·.modify · f) label).size = label.size, ∀ i (hi : i < label.size),
      (xs.foldl (·.modify · f) label)[i] = if i ∈ xs then f label[i] else label[i] := by
  induction xs generalizing label with
  | nil => simp
  | cons x xs ih =>
    have ⟨h, ih⟩ := ih (by grind) (label.modify x f)
    exact ⟨by simpa using h, by grind⟩

/-! ## Merging the class of a root `a` into the class of a root `b` -/

/-- `parent'` and `label'` are `parent` and `label` after moving the children of `a` to `b`. -/
structure Relinked (parent parent' : Array Nat) (label label' : Array L) (a b : Nat) (l : L) :
    Prop where
  size_eq : parent'.size = parent.size
  label_size_eq : label'.size = label.size
  parent_eq : ∀ i (h : i < parent.size), parent'[i] = if parent[i] = a then b else parent[i]
  label_eq : ∀ i (h : i < parent.size) (h' : i < label.size),
    label'[i] = if parent[i] = a then label[i] ≫ l else label[i]

theorem EagerWF.relinked (ewf : EagerWF parent nodes) (hsize : parent.size = label.size)
    (ha : a < nodes.size) :
    Relinked parent (nodes[a].foldl (·.set! · b) parent)
      label (nodes[a].foldl (·.modify · (· ≫ l)) label) a b l := by
  have ⟨h₁, h₂⟩ := foldl_set (b := b) nodes[a] parent
  have ⟨h₃, h₄⟩ := foldl_modify nodes[a] (ewf.nodup a ha) (· ≫ l) label
  have := ewf.mem_nodes a ha
  constructor <;> grind

variable (h : Relinked parent parent' label label' a b l) (ha : a < parent.size)
  (hb : b < parent.size) (roota : parent[a] = a) (rootb : parent[b] = b) (hne : a ≠ b)
include h ha hb roota rootb hne

omit ha roota in
theorem WF.relink (wf : WF parent label rank maxRank) {r : Nat}
    (ha' : a < rank.size) (hb' : b < rank.size) (hra : rank[a] < r)
    (hrb : rank[b] ≤ r) : WF parent' label' (rank.set! b r) (max maxRank r) := by
  have ⟨size_eq, label_size_eq, valid, lt, le, root⟩ := wf
  have ⟨h₁, h₂, h₃, h₄⟩ := h
  constructor <;> grind

theorem EagerWF.link (ewf : EagerWF parent nodes) (ha' : a < nodes.size) (hb' : b < nodes.size) :
    EagerWF parent' ((nodes.set! a []).set! b (nodes[a] ++ nodes[b])) := by
  have ⟨size_eq, root, mem, nodup⟩ := ewf
  have ⟨h₁, _, h₃, _⟩ := h
  constructor
  · grind
  · grind
  · intro r hr i
    have := mem a ha' i
    have := mem b hb' i
    have := mem r (by grind) i
    grind
  · intro r hr
    have := nodup r (by grind)
    have : (nodes[a] ++ nodes[b]).Nodup :=
      List.nodup_append.2 ⟨nodup a ha', nodup b hb', by grind⟩
    grind

theorem numRoots_relink : numRoots parent' = numRoots parent - 1 := by
  have ⟨h₁, _, h₃, _⟩ := h
  rw [← numRoots_set_root ha roota hne.symm]
  simp only [numRoots, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, h₁]
  apply List.countP_congr
  grind

end LeanLabeledUnionFind
