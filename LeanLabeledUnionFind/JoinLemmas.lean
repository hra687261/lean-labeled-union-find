import LeanLabeledUnionFind.EagerLemmas
import LeanLabeledUnionFind.Join
import LeanLabeledUnionFind.Path

/-! # The join is correct

## What is proved, for `LUF` and `EagerLUF`

* `related_join`: between its nodes, the join has exactly the relations that hold in both
  structures.
* `join_size`: the join has the nodes below `n` that exist in both structures.
* `numClasses_le`: if `uf` and `uf'` have the same nodes, and every relation of `uf'` is in `uf`, then
  `uf'` has at least as many classes as `uf`. If, in addition, they have the same number of classes,
  then they have the same relations.
-/

namespace LeanLabeledUnionFind

open LabelGroup

variable {L : Type} [LabelGroup L]

/-- The key of `x`. If `x` is in both structures, it is the one given by `joinKey`. -/
def keyOf (uf₁ uf₂ : LUF L) (x : Nat) : JoinKey L :=
  ⟨uf₁.rep x, uf₂.rep x, inv (uf₁.labelToRep x) ≫ uf₂.labelToRep x⟩

variable {uf₁ uf₂ : LUF L} {n m x y : Nat} {l : L}

theorem joinKey_eq (h₁ : x < uf₁.size) (h₂ : x < uf₂.size) :
    joinKey uf₁ uf₂ x h₁ h₂ = (keyOf uf₁ uf₂ x, uf₁.labelToRep x) := by
  simp [joinKey, keyOf, LUF.root_eq]

/-- Two nodes are related by the same label in both structures when they have the same key. -/
theorem related_both_iff : uf₁.Related x y l ∧ uf₂.Related x y l ↔
    keyOf uf₁ uf₂ x = keyOf uf₁ uf₂ y ∧ l = uf₁.labelToRep x ≫ inv (uf₁.labelToRep y) := by
  simp only [LUF.Related, keyOf, JoinKey.mk.injEq]
  constructor
  · rintro ⟨⟨h₁, e₁⟩, h₂, e₂⟩
    have := congrArg (inv (uf₁.labelToRep x) ≫ · ≫ uf₂.labelToRep y) (e₁.symm.trans e₂)
    exact ⟨⟨h₁, h₂, by simpa using this.symm⟩, e₁⟩
  · rintro ⟨⟨h₁, h₂, e⟩, rfl⟩
    have := congrArg (uf₁.labelToRep x ≫ · ≫ inv (uf₂.labelToRep y)) e
    exact ⟨⟨h₁, rfl⟩, h₂, by simpa using this.symm⟩

variable [DecidableEq L]

theorem compareRoots_eq_iff {p q : Nat × Nat} : compareRoots p q = .eq ↔ p = q := by
  simp [compareRoots, compareLex, compareOn, Ordering.then_eq_eq, Prod.ext_iff]

omit [LabelGroup L] in
theorem FirstNodes.find_add {first : FirstNodes L} {key key' : JoinKey L} {node : Nat × L} :
    (first.add key node).find key' = if key' = key then some node else first.find key' := by
  obtain ⟨r₁, r₂, l⟩ := key
  obtain ⟨r₁', r₂', l'⟩ := key'
  simp only [find, add, Std.TreeMap.getD_insert, compareRoots_eq_iff]
  grind [List.lookup]

/-- What holds after the nodes below `m`. -/
structure JoinInvariant (uf₁ uf₂ : LUF L) (m : Nat) (first : FirstNodes L)
    (relations : List (Nat × Nat × L)) : Prop where
  relations_valid : ∀ x y l, (x, y, l) ∈ relations →
    x < m ∧ y < m ∧ uf₁.Related x y l ∧ uf₂.Related x y l
  first_valid : ∀ key y l, first.find key = some (y, l) →
    y < m ∧ l = uf₁.labelToRep y ∧ key = keyOf uf₁ uf₂ y
  path_first : ∀ x, x < m → ∃ y, first.find (keyOf uf₁ uf₂ x) = some (y, uf₁.labelToRep y) ∧
    Path relations x y (uf₁.labelToRep x ≫ inv (uf₁.labelToRep y))

theorem JoinInvariant.step {first : FirstNodes L} {relations : List (Nat × Nat × L)}
    (inv : JoinInvariant uf₁ uf₂ m first relations) (h₁ : m < uf₁.size) (h₂ : m < uf₂.size) :
    JoinInvariant uf₁ uf₂ (m + 1) (joinStep uf₁ uf₂ m h₁ h₂ (first, relations)).1
      (joinStep uf₁ uf₂ m h₁ h₂ (first, relations)).2 := by
  obtain ⟨rel, val, path⟩ := inv
  simp only [joinStep, joinKey_eq]
  split
  · rename_i y l e
    have ⟨hy, hl, hk⟩ := val _ y l e
    subst hl
    refine ⟨fun a b k h => ?_, fun k z a h => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 h with h | h
      · cases h
        exact ⟨by omega, by omega, related_both_iff.2 ⟨hk, rfl⟩⟩
      · have := rel a b k h
        exact ⟨by omega, by omega, this.2.2⟩
    · have := val k z a h
      exact ⟨by omega, this.2⟩
    · by_cases e' : x = m
      · subst e'
        exact ⟨y, e, .edge (by simp)⟩
      · have ⟨z, h, p⟩ := path x (by omega)
        exact ⟨z, h, p.mono (by simp_all)⟩
  · rename_i e
    refine ⟨fun a b k h => ?_, fun k z a h => ?_, fun x hx => ?_⟩
    · have := rel a b k h
      exact ⟨by omega, by omega, this.2.2⟩
    · rw [FirstNodes.find_add] at h
      split at h
      · cases h
        exact ⟨by omega, rfl, by assumption⟩
      · have := val k z a h
        exact ⟨by omega, this.2⟩
    · rw [FirstNodes.find_add]
      by_cases e' : x = m
      · subst e'
        exact ⟨x, by simp, by simpa using .refl⟩
      · have ⟨z, h, p⟩ := path x (by omega)
        have : keyOf uf₁ uf₂ x ≠ keyOf uf₁ uf₂ m := by
          intro c
          rw [c] at h
          simp [e] at h
        exact ⟨z, by simp [this, h], p⟩

theorem joinInvariant (uf₁ uf₂ : LUF L) (n : Nat) : ∃ first,
    JoinInvariant uf₁ uf₂ (joinSize uf₁ uf₂ n) first (joinRelations uf₁ uf₂ n) := by
  have key : ∀ m (h : ∀ x, x < m → x < uf₁.size ∧ x < uf₂.size), ∃ first,
      JoinInvariant uf₁ uf₂ m first
        (m.fold (fun x hx => joinStep uf₁ uf₂ x (h x hx).1 (h x hx).2) (∅, [])).2 := by
    intro m h
    refine ⟨(m.fold (fun x hx => joinStep uf₁ uf₂ x (h x hx).1 (h x hx).2) (∅, [])).1, ?_⟩
    induction m with
    | zero => constructor <;> simp [FirstNodes.find]
    | succ m ih => exact (ih fun x hx => h x (by omega)).step _ _
  exact key _ fun x hx => (lt_joinSize.1 hx).2

/-- The paths in the graph of `joinRelations` are the relations that hold in both structures. -/
theorem path_joinRelations (hx : x < joinSize uf₁ uf₂ n) (hy : y < joinSize uf₁ uf₂ n) :
    Path (joinRelations uf₁ uf₂ n) x y l ↔ uf₁.Related x y l ∧ uf₂.Related x y l := by
  have ⟨first, inv⟩ := joinInvariant uf₁ uf₂ n
  constructor
  · intro p
    exact ⟨LUF.related_of_path (fun x y l h => (inv.relations_valid x y l h).2.2.1) p,
      LUF.related_of_path (fun x y l h => (inv.relations_valid x y l h).2.2.2) p⟩
  · intro h
    have ⟨hk, hl⟩ := related_both_iff.1 h
    have ⟨z, h₁, p₁⟩ := inv.path_first x hx
    have ⟨z', h₂, p₂⟩ := inv.path_first y hy
    rw [hk, h₂] at h₁
    cases h₁
    simpa [hl] using p₁.trans p₂.symm

omit [DecidableEq L] in
/-- Adding relations that all hold in `uf` gives no conflict. `toLUF` is the identity for `LUF`,
    and `EagerLUF.toLUF` for `EagerLUF`. -/
theorem represents_foldl {S : Type} {toLUF : S → LUF L} {add : S → Nat × Nat × L → S}
    (add_spec : ∀ s x y l, x < (toLUF s).size → y < (toLUF s).size →
      (toLUF (add s (x, y, l))).size = (toLUF s).size ∧
      ∃ o, LUF.AddRelationSpec (toLUF s) (toLUF (add s (x, y, l))) x y l o)
    {uf : LUF L} (relations : List (Nat × Nat × L)) (s : S)
    (valid : ∀ x y l, (x, y, l) ∈ relations →
      x < (toLUF s).size ∧ y < (toLUF s).size ∧ uf.Related x y l)
    {edges : List (Nat × Nat × L)} (r : (toLUF s).Represents edges)
    (hedges : ∀ x y l, (x, y, l) ∈ edges → uf.Related x y l) :
    (toLUF (relations.foldl add s)).size = (toLUF s).size ∧
    (toLUF (relations.foldl add s)).Represents (relations.reverse ++ edges) := by
  induction relations generalizing s edges with
  | nil => exact ⟨rfl, r⟩
  | cons e relations ih =>
    obtain ⟨x, y, l⟩ := e
    have ⟨hx, hy, hl⟩ := valid x y l (by simp)
    have ⟨size, o, spec⟩ := add_spec s x y l hx hy
    have r' := spec.represents r fun old e => by
      subst e
      have ⟨h, hne⟩ := spec.conflict_iff.1 rfl
      exact hne (LUF.related_unique (LUF.related_of_path hedges ((r x y old).1 h)) hl)
    have := ih (add s (x, y, l)) (fun x' y' l' h => by
        have := valid x' y' l' (by simp [h])
        rwa [size]) r' (fun x' y' l' h => by
        rcases List.mem_cons.1 h with h | h
        · cases h; exact hl
        · exact hedges x' y' l' h)
    rw [size] at this
    simpa using this

/-- Adding the relations of `joinRelations` to a structure without relations gives the join. -/
theorem related_foldl {S : Type} {toLUF : S → LUF L} {add : S → Nat × Nat × L → S}
    (add_spec : ∀ s x y l, x < (toLUF s).size → y < (toLUF s).size →
      (toLUF (add s (x, y, l))).size = (toLUF s).size ∧
      ∃ o, LUF.AddRelationSpec (toLUF s) (toLUF (add s (x, y, l))) x y l o)
    (s : S) (size : (toLUF s).size = joinSize uf₁ uf₂ n) (r : (toLUF s).Represents []) :
    (toLUF ((joinRelations uf₁ uf₂ n).foldl add s)).size = joinSize uf₁ uf₂ n ∧
    ∀ {x y l}, x < joinSize uf₁ uf₂ n → y < joinSize uf₁ uf₂ n →
      ((toLUF ((joinRelations uf₁ uf₂ n).foldl add s)).Related x y l ↔
        uf₁.Related x y l ∧ uf₂.Related x y l) := by
  have ⟨first, inv⟩ := joinInvariant uf₁ uf₂ n
  have ⟨size', r'⟩ := represents_foldl add_spec (uf := uf₁) (joinRelations uf₁ uf₂ n) s
    (fun x y l h => by
      have := inv.relations_valid x y l h
      exact ⟨size ▸ this.1, size ▸ this.2.1, this.2.2.1⟩) r (by simp)
  refine ⟨size'.trans size, fun hx hy => (r' _ _ _).trans ?_⟩
  rw [← path_joinRelations hx hy]
  exact ⟨Path.mono (by simp), Path.mono (by simp)⟩

namespace LUF

theorem join_spec : (uf₁.join uf₂ n).size = joinSize uf₁ uf₂ n ∧
    ∀ {x y l}, x < joinSize uf₁ uf₂ n → y < joinSize uf₁ uf₂ n →
      ((uf₁.join uf₂ n).Related x y l ↔ uf₁.Related x y l ∧ uf₂.Related x y l) := by
  refine related_foldl (toLUF := id) (fun s x y l (hx : x < s.size) (hy : y < s.size) => ?_)
    (init (joinSize uf₁ uf₂ n)) Array.size_range represents_init
  simp only [id, addRelation!_eq hx hy]
  exact ⟨addRelation_size hx hy, _, addRelation_spec hx hy⟩

/-- The join has the nodes below `n` that exist in both structures. -/
theorem join_size : (uf₁.join uf₂ n).size = joinSize uf₁ uf₂ n := join_spec.1

/-- The join has the relations that hold in both structures. -/
theorem related_join (hx : x < joinSize uf₁ uf₂ n) (hy : y < joinSize uf₁ uf₂ n) :
    (uf₁.join uf₂ n).Related x y l ↔ uf₁.Related x y l ∧ uf₂.Related x y l :=
  join_spec.2 hx hy

end LUF

namespace EagerLUF

variable {uf₁ uf₂ : EagerLUF L}

theorem join_spec : (uf₁.join uf₂ n).size = joinSize uf₁.toLUF uf₂.toLUF n ∧
    ∀ {x y l}, x < joinSize uf₁.toLUF uf₂.toLUF n → y < joinSize uf₁.toLUF uf₂.toLUF n →
      ((uf₁.join uf₂ n).Related x y l ↔ uf₁.Related x y l ∧ uf₂.Related x y l) := by
  refine related_foldl (toLUF := toLUF) (fun s x y l hx hy => ?_)
    (init (joinSize uf₁.toLUF uf₂.toLUF n)) Array.size_range LUF.represents_init
  simp only [addRelation!_eq hx hy]
  exact ⟨addRelation_size hx hy, _, addRelation_spec hx hy⟩

/-- The join has the nodes below `n` that exist in both structures. -/
theorem join_size : (uf₁.join uf₂ n).size = joinSize uf₁.toLUF uf₂.toLUF n := join_spec.1

/-- The join has the relations that hold in both structures. -/
theorem related_join (hx : x < joinSize uf₁.toLUF uf₂.toLUF n)
    (hy : y < joinSize uf₁.toLUF uf₂.toLUF n) :
    (uf₁.join uf₂ n).Related x y l ↔ uf₁.Related x y l ∧ uf₂.Related x y l :=
  join_spec.2 hx hy

end EagerLUF

omit [DecidableEq L]

/-! ## Repeated joins stop changing

Joining a structure with others, with the same nodes, either keeps all its relations or increases
its number of classes, which is at most the number of nodes. So a loop of joins ends without a
widening for the relations. -/

/-- A list without duplicates, included in another one, isn't longer. If it has the same length, it
    has the same elements. -/
theorem nodup_subset {l₁ l₂ : List Nat} (nodup : l₁.Nodup) (h : l₁ ⊆ l₂) :
    l₁.length ≤ l₂.length ∧ (l₂.length ≤ l₁.length → l₂ ⊆ l₁) := by
  induction l₁ generalizing l₂ with
  | nil => simp +contextual [List.length_eq_zero_iff]
  | cons x l₁ ih =>
    have ⟨hx, nodup⟩ := List.nodup_cons.1 nodup
    have hmem : x ∈ l₂ := h (by simp)
    have := List.length_pos_of_mem hmem
    have := List.length_erase_of_mem hmem
    have ⟨h₁, h₂⟩ := ih (l₂ := l₂.erase x) nodup fun y hy =>
      (List.mem_erase_of_ne (by rintro rfl; exact hx hy)).2 (h (by simp [hy]))
    refine ⟨by simp; omega, fun hl y hy => ?_⟩
    by_cases e : y = x
    · simp [e]
    · exact List.mem_cons_of_mem _ (h₂ (by simp at hl; omega) ((List.mem_erase_of_ne e).2 hy))

namespace LUF

/-- The representatives, whose number is `numClasses`. -/
def roots (uf : LUF L) : List Nat := (List.range uf.size).filter fun i => uf.parent[i]! = i

theorem numClasses_eq_length (uf : LUF L) : uf.numClasses = uf.roots.length := by
  rw [uf.numClasses_eq, numRoots, roots, List.countP_eq_length_filter]

theorem mem_roots {uf : LUF L} {r : Nat} : r ∈ uf.roots ↔ r < uf.size ∧ uf.rep r = r := by
  simp only [roots, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, (rep_of_isRoot ⟨h, by simpa [h] using e⟩).1⟩
  · rintro ⟨h, e⟩
    have := (rep_isRoot h).parent_eq
    simp only [e] at this
    exact ⟨h, by simpa [h] using this⟩

/-- If `uf'` has only relations of `uf`, it has at least as many classes, and if it has as many, it
    has all the relations of `uf`. -/
theorem numClasses_le {uf uf' : LUF L} (size : uf'.size = uf.size)
    (h : ∀ x y l, x < uf.size → y < uf.size → uf'.Related x y l → uf.Related x y l) :
    uf.numClasses ≤ uf'.numClasses ∧ (uf'.numClasses = uf.numClasses →
      ∀ x y l, x < uf.size → y < uf.size → uf.Related x y l → uf'.Related x y l) := by
  have rep_eq {x y} (hx : x < uf.size) (hy : y < uf.size) (e : uf'.rep x = uf'.rep y) :
      uf.rep x = uf.rep y := (h x y _ hx hy ⟨e, rfl⟩).1
  have nodup : (uf.roots.map uf'.rep).Nodup := by
    refine List.pairwise_map.2 ((List.nodup_range.filter _).imp_of_mem fun ha hb hne e => hne ?_)
    have ⟨ha, ea⟩ := mem_roots.1 ha
    have ⟨hb, eb⟩ := mem_roots.1 hb
    rw [← ea, ← eb, rep_eq ha hb e]
  have sub : uf.roots.map uf'.rep ⊆ uf'.roots := by
    intro r hr
    have ⟨r', hr', e⟩ := List.mem_map.1 hr
    have root := rep_isRoot (uf := uf') (size ▸ (mem_roots.1 hr').1)
    exact e ▸ mem_roots.2 ⟨root.lt, (rep_of_isRoot root).1⟩
  have ⟨h₁, h₂⟩ := nodup_subset nodup sub
  simp only [numClasses_eq_length, List.length_map] at h₁ h₂ ⊢
  refine ⟨h₁, fun e x y l hx hy hl => ?_⟩
  -- the representative of `x` in `uf'` is the one of its representative in `uf`
  have key {x} (hx : x < uf.size) : uf'.rep x = uf'.rep (uf.rep x) := by
    have root := rep_isRoot (uf := uf') (size ▸ hx)
    have ⟨r, hr, e'⟩ := List.mem_map.1
      (h₂ (Nat.le_of_eq e) (mem_roots.2 ⟨root.lt, (rep_of_isRoot root).1⟩))
    have ⟨hr, er⟩ := mem_roots.1 hr
    rw [rep_eq hx hr e'.symm, er, e']
  have related : uf'.Related x y _ := ⟨by rw [key hx, key hy, hl.1], rfl⟩
  exact related_unique (h x y _ hx hy related) hl ▸ related

end LUF

end LeanLabeledUnionFind
