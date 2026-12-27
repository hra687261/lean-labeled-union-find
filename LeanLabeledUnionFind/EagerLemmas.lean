import LeanLabeledUnionFind.Eager
import LeanLabeledUnionFind.Lemmas

/-! # The eager labeled union-find is correct

An `EagerLUF` is a `LUF`, so `rep`, `labelToRep`, `Related` and their theorems apply to it.

## What is proved

* `related_init`, `related_push`: as for `LUF`.
* `find_eq`: `find` returns the representative and the label to it.
* `getRelation_eq_some`: `getRelation` decides `Related`.
* `mem_members`: `members i` contains exactly the nodes related to `i`.
* `addRelation_spec`: `addRelation` has the same specification as in `LUF`.
* `find!_eq`, `getRelation!_eq`, `members!_eq`, `addRelation!_eq`: as for `LUF`.
-/

namespace LeanLabeledUnionFind.EagerLUF

open LabelGroup

variable {L : Type} [LabelGroup L] {uf : EagerLUF L} {i j x y root₁ root₂ : Nat} {l : L}

theorem related_init {n : Nat} : (init n).Related x y l ↔ x = y ∧ l = neutral :=
  LUF.related_init

@[grind =] theorem push_size : uf.push.1.size = uf.size + 1 := LUF.push_size

/-- `push` returns the new node. -/
@[grind =] theorem push_snd : uf.push.2 = uf.size := rfl

/-- `push` changes no relation. -/
theorem related_push : uf.push.1.Related x y l ↔ uf.Related x y l := LUF.related_push

variable (hi : i < uf.size) (hj : j < uf.size)

/-- `find` returns the representative and the label to it. -/
theorem find_eq : uf.find i hi = (uf.rep i, uf.labelToRep i) := by
  have := LUF.rep_parent hi
  have := LUF.rep_of_isRoot (uf.find_isRoot i hi)
  simp_all [find]

/-- `getRelation` returns the label between `i` and `j`, if there is one. -/
theorem getRelation_eq_some : uf.getRelation i j hi hj = some l ↔ uf.Related i j l := by
  simp [getRelation, find_eq, LUF.Related, eq_comm]

/-- `members i` contains exactly the nodes related to `i`. -/
theorem mem_members : x ∈ uf.members i hi ↔ x < uf.size ∧ ∃ l, uf.Related i x l := by
  have key {x} (h : x < uf.size) : uf.parent[x] = uf.rep x := congrArg Prod.fst (find_eq h)
  simp only [members, uf.ewf.mem_nodes, LUF.Related, key hi]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨h, _, by rw [← key h, hx], rfl⟩
  · rintro ⟨h, _, hx, _⟩
    exact ⟨h, by rw [key h, hx]⟩

theorem members_nodup : (uf.members i hi).Nodup := uf.ewf.nodup _ _

/-! ## `addRelation` -/

variable (hroot₁ : uf.IsRoot root₁) (hroot₂ : uf.IsRoot root₂) (hne : root₁ ≠ root₂)

theorem link_size : (uf.link root₁ root₂ l hroot₁ hroot₂ hne).size = uf.size :=
  (uf.ewf.relinked (l := l) uf.wf.label_size_eq (uf.nodes_lt hroot₁.lt)).size_eq

/-- `link` changes only the class of `root₁`. -/
theorem rep_link : (uf.link root₁ root₂ l hroot₁ hroot₂ hne).rep x =
      (if uf.rep x = root₁ then root₂ else uf.rep x) ∧
    (uf.link root₁ root₂ l hroot₁ hroot₂ hne).labelToRep x =
      (if uf.rep x = root₁ then uf.labelToRep x ≫ l else uf.labelToRep x) := by
  have size := link_size (l := l) hroot₁ hroot₂ hne
  by_cases h : x < uf.size
  · have h' := size ▸ h
    have ⟨_, _, hp, hl⟩ := uf.ewf.relinked (b := root₂) (l := l) uf.wf.label_size_eq
      (uf.nodes_lt hroot₁.lt)
    have e := find_eq h
    have e' := find_eq h'
    simp only [find, Prod.mk.injEq] at e e'
    rw [← e'.1, ← e'.2, ← e.1, ← e.2]
    exact ⟨hp x h, hl x h (uf.label_lt h)⟩
  · have := LUF.rep_outside (Nat.not_lt.1 h)
    have := LUF.rep_outside (Nat.not_lt.1 (size ▸ h))
    have := hroot₁.lt
    grind

theorem link_merges : LUF.Merges uf.toLUF (uf.link root₁ root₂ l hroot₁ hroot₂ hne).toLUF
    root₁ root₂ l := by
  refine ⟨root₂, l, neutral, .inr rfl, by simp, fun x => ?_⟩
  have := rep_link (x := x) (l := l) hroot₁ hroot₂ hne
  grind [comp_neutral]

variable [DecidableEq L]

@[grind =] theorem addRelation_size : (uf.addRelation i j l hi hj).1.size = uf.size := by
  simp only [addRelation]
  split
  · rfl
  · split <;> simp [link_size]

/-- `addRelation` satisfies the same specification as in `LUF`. -/
theorem addRelation_spec : LUF.AddRelationSpec uf.toLUF (uf.addRelation i j l hi hj).1.toLUF i j l
    (uf.addRelation i j l hi hj).2 := by
  simp only [addRelation]
  split <;> rename_i h
  · simp only [find_eq] at h ⊢
    split <;> rename_i hl
    · exact .known ⟨h, hl⟩ fun _ => ⟨rfl, rfl⟩
    · exact .conflict ⟨h, rfl⟩ (Ne.symm hl) fun _ => ⟨rfl, rfl⟩
  · split
    · refine .added (by simpa [find_eq] using h) ?_
      simpa only [find_eq] using link_merges (uf := uf) _ _ _
    · refine .added (by simpa [find_eq] using h) ?_
      have := (link_merges (l := inv (inv (uf.labelToRep i) ≫ l ≫ uf.labelToRep j))
        (uf.find_isRoot j hj) (uf.find_isRoot i hi) (Ne.symm h)).symm (Ne.symm h)
      simpa only [find_eq, inv_inv] using this

/-! ## `find!`, `getRelation!`, `members!`, `addRelation!`

In range, they are the versions without `!`, so all the theorems above apply. -/

theorem addRelation!_eq : uf.addRelation! i j l = uf.addRelation i j l hi hj := by
  simp [addRelation!, hi, hj]

omit [DecidableEq L]

theorem find!_eq : uf.find! i = uf.find i hi := by
  simp [find!, hi]

theorem getRelation!_eq : uf.getRelation! i j = uf.getRelation i j hi hj := by
  simp [getRelation!, hi, hj]

theorem members!_eq : uf.members! i = uf.members i hi := by
  simp [members!, hi]

end LeanLabeledUnionFind.EagerLUF
