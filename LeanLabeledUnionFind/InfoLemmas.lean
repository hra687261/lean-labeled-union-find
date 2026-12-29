import LeanLabeledUnionFind.Info

/-! # The information on classes is correct

This is Theorem 3.2 of
[Relational Abstractions Based on Labeled Union-Find](https://hal.science/hal-05029216).

`added` is the list of all the information added so far, as pairs of a node and its information.

## What is proved, for `InfoLUF` and `EagerInfoLUF`

* `getInfo_snd`, `getInfo_eq`: `getInfo i` returns `allInfo uf added i`. This is the meet of all the
  information added to the nodes in the class of `i`, after moving it to `i` using the labels.
* `hasInfo_init`, `hasInfo_push`, `hasInfo_addInfo`, `hasInfo_getInfo`, `hasInfo_getRelation`,
  `hasInfo_addRelation`: this holds after any sequence of operations.
* `sameReps_getInfo`, `sameReps_addInfo`, `addRelation_spec`: the relations are those of `LUF`.

Only `getInfo_snd`, `getInfo_eq` and `hasInfo_addRelation` need the laws of `LawfulInfo` and
`LawfulLabelGroupAction`.
-/

namespace LeanLabeledUnionFind

open LabelGroup Info LabelGroupAction LawfulInfo LawfulLabelGroupAction

variable {L I : Type} [LabelGroup L] [Info I] [LabelGroupAction L I]

section

variable [LawfulInfo I] [LawfulLabelGroupAction L I]

theorem meet_left_comm (u v w : I) : meet u (meet v w) = meet v (meet u w) := by
  rw [← meet_assoc, meet_comm u, meet_assoc]

theorem meet_top (v : I) : meet v top = v := by rw [meet_comm, top_meet]

/-- The action preserves `top`. -/
theorem act_top (a : L) : act a (top : I) = top := by
  have h : meet (act a top) (act a (act (inv a) top)) = act a (act (inv a) (top : I)) := by
    rw [← act_meet, top_meet]
  rwa [← act_comp, comp_inv, act_neutral, meet_top] at h

end

namespace LUF

variable {uf uf' : LUF L} {info : Array I} {added : List (Nat × I)} {i j x : Nat} {v : I} {l : L}

/-- The meet of all the information added to the nodes in the class of `x`, after moving it to `x`
    using the labels. -/
def allInfo (uf : LUF L) (added : List (Nat × I)) (x : Nat) : I :=
  match added with
  | [] => top
  | (y, v) :: added =>
    if uf.rep x = uf.rep y then
      meet (act (uf.labelToRep x ≫ inv (uf.labelToRep y)) v) (allInfo uf added x)
    else allInfo uf added x

/-- `info` contains the right information for each representative. -/
structure HasInfo (uf : LUF L) (info : Array I) (added : List (Nat × I)) : Prop where
  nodes : ∀ e ∈ added, e.1 < uf.size
  size_eq : uf.size = info.size
  info_eq : ∀ r (h : r < info.size), uf.rep r = r → info[r] = allInfo uf added r

theorem SameReps.allInfo (h : SameReps uf uf') : uf'.allInfo added x = uf.allInfo added x := by
  induction added with
  | nil => rfl
  | cons e added ih => simp only [LUF.allInfo, h _, ih]

theorem SameReps.hasInfo (h : SameReps uf uf') (size : uf'.size = uf.size)
    (hi : uf.HasInfo info added) : uf'.HasInfo info added := by
  refine ⟨fun e he => size ▸ hi.nodes e he, size.trans hi.size_eq, fun r hr hrep => ?_⟩
  rw [h.allInfo, hi.info_eq r hr (by rw [← (h r).1, hrep])]

theorem hasInfo_init {n : Nat} : (init n : LUF L).HasInfo (Array.replicate n (top : I)) [] :=
  ⟨by simp, by simp [init, size], by simp [allInfo]⟩

theorem HasInfo.push (h : uf.HasInfo info added) : uf.push.1.HasInfo (info.push top) added := by
  have size := h.size_eq
  refine ⟨fun e he => by have := h.nodes e he; grind, by grind, fun r hr hrep => ?_⟩
  rw [push_sameReps.allInfo]
  by_cases hr' : r < info.size
  · rw [Array.getElem_push_lt hr', h.info_eq r hr' (by rw [← (push_sameReps r).1, hrep])]
  · have e : r = info.size := by grind
    subst e
    -- no node is related to the new one
    have none : ∀ added' : List (Nat × I), (∀ e ∈ added', e.1 < uf.size) →
        uf.allInfo added' info.size = top := by
      intro added' h'
      induction added' with
      | nil => rfl
      | cons e added' ih =>
        have := (rep_isRoot (h' e (by simp))).lt
        have := (rep_outside (uf := uf) (x := info.size) (by omega)).1
        simp only [allInfo]
        rw [ite_eq_right (by omega)]
        exact ih fun e he => h' e (by simp [he])
    simp [none added h.nodes]

theorem HasInfo.add (h : uf.HasInfo info added) (hi : i < uf.size) :
    uf.HasInfo (info.modify (uf.rep i) (meet (act (inv (uf.labelToRep i)) v)))
      ((i, v) :: added) := by
  have size := h.size_eq
  refine ⟨fun e he => by have := h.nodes e; grind, by simp [size], fun r hr hrep => ?_⟩
  have hr' : r < info.size := by simpa using hr
  have hl := (rep_of_isRoot (hrep ▸ rep_isRoot (size ▸ hr'))).2
  have := h.info_eq r hr' hrep
  simp only [allInfo, Array.getElem_modify, hrep, hl, neutral_comp] at this ⊢
  grind

variable [LawfulInfo I] [LawfulLabelGroupAction L I]

theorem allInfo_rep : act (uf.labelToRep x) (allInfo uf added (uf.rep x)) = allInfo uf added x := by
  by_cases h : x < uf.size
  · have ⟨h₁, h₂⟩ := rep_of_isRoot (rep_isRoot h)
    induction added with
    | nil => exact act_top _
    | cons e added ih =>
      simp only [allInfo, h₁, h₂] at ih ⊢
      split <;> simp [act_meet, ← act_comp, ih]
  · have ⟨h₁, h₂⟩ := rep_outside (uf := uf) (Nat.not_lt.1 h)
    rw [h₁, h₂, act_neutral]

theorem HasInfo.get (h : uf.HasInfo info added) (hi : i < uf.size)
    (hr : uf.rep i < info.size) : act (uf.labelToRep i) info[uf.rep i] = uf.allInfo added i := by
  rw [h.info_eq _ hr (rep_of_isRoot (rep_isRoot hi)).1, allInfo_rep]

/-- After a merge, the information of the merged class combines that of the two classes. -/
theorem allInfo_merges {r₁ r₂ r : Nat} {k₁ k₂ : L} (hne : r₁ ≠ r₂)
    (h₁ : uf.rep r₁ = r₁ ∧ uf.labelToRep r₁ = neutral)
    (h₂ : uf.rep r₂ = r₂ ∧ uf.labelToRep r₂ = neutral) (hr : r = r₁ ∨ r = r₂)
    (h : ∀ x, uf'.rep x = (if uf.rep x = r₁ ∨ uf.rep x = r₂ then r else uf.rep x) ∧
      uf'.labelToRep x = (if uf.rep x = r₁ then uf.labelToRep x ≫ k₁
        else if uf.rep x = r₂ then uf.labelToRep x ≫ k₂ else uf.labelToRep x))
    (hx : uf'.rep x = r) (hl : uf'.labelToRep x = neutral) :
    uf'.allInfo added x =
      meet (act (inv k₁) (uf.allInfo added r₁)) (act (inv k₂) (uf.allInfo added r₂)) := by
  induction added with
  | nil => simp [allInfo, act_top, top_meet]
  | cons e added ih =>
    simp only [allInfo, hx, hl, h₁, h₂] at ih ⊢
    rw [ih, (h e.1).1, (h e.1).2]
    by_cases e₁ : uf.rep e.1 = r₁
    · simp [e₁, hne.symm, act_meet, act_comp, meet_assoc]
    · by_cases e₂ : uf.rep e.1 = r₂
      · simp [e₂, hne, hne.symm, act_meet, act_comp, meet_left_comm]
      · have : r ≠ uf.rep e.1 := by grind
        simp [e₁, e₂, this, Ne.symm e₁, Ne.symm e₂]

theorem HasInfo.merge (h : uf.HasInfo info added) (hi : i < uf.size) (hj : j < uf.size)
    (size : uf'.size = uf.size) (spec : AddRelationSpec uf uf' i j l .added)
    (h₁ : uf.rep i < info.size) (h₂ : uf.rep j < info.size) :
    uf'.HasInfo (mergeInfo info (uf.rep i) (uf.rep j) (uf'.rep (uf.rep i))
      (uf'.labelToRep (uf.rep i)) (uf'.labelToRep (uf.rep j)) h₁ h₂) added := by
  obtain ⟨hne, r, k₁, k₂, hr, _, hm⟩ := spec
  have r₁ := rep_of_isRoot (rep_isRoot hi)
  have r₂ := rep_of_isRoot (rep_isRoot hj)
  have hs := h.size_eq
  refine ⟨fun e he => size ▸ h.nodes e he, by simp [mergeInfo, size, hs], fun x hx hrep => ?_⟩
  have hx' : x < info.size := by simpa [mergeInfo] using hx
  have e₁ := hm (uf.rep i)
  have e₂ := hm (uf.rep j)
  simp only [r₁, r₂, true_or, or_true, ite_true, neutral_comp, Ne.symm hne, ite_false] at e₁ e₂
  simp only [mergeInfo, e₁, e₂, h.info_eq _ h₁ r₁.1, h.info_eq _ h₂ r₂.1]
  have hl := (rep_of_isRoot (hrep ▸ rep_isRoot (uf := uf') (x := x) (by omega))).2
  by_cases hxr : x = r
  · subst hxr
    rw [allInfo_merges hne r₁ r₂ hr hm hrep hl]
    simp
  · -- the class of `x` isn't merged
    have hxr' := (hm x).1
    have hxi : ¬ (uf.rep x = uf.rep i ∨ uf.rep x = uf.rep j) := by grind
    have hx₀ : uf.rep x = x := by grind
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds_ne hx' (Ne.symm hxr), h.info_eq x hx' hx₀]
    clear hx h
    induction added with
    | nil => rfl
    | cons e added ih =>
      have := hm e.1
      have := hm x
      simp only [allInfo] at ih ⊢
      grind

end LUF

namespace InfoLUF

variable {uf : InfoLUF L I} {added : List (Nat × I)} {i j : Nat} {v : I} {l : L}

/-- The stored information is correct, where `added` is all the information added so far. -/
def HasInfo (uf : InfoLUF L I) (added : List (Nat × I)) : Prop := uf.toLUF.HasInfo uf.info added

theorem hasInfo_init {n : Nat} : (init n : InfoLUF L I).HasInfo [] := LUF.hasInfo_init

theorem hasInfo_push (h : uf.HasInfo added) : uf.push.1.HasInfo added := LUF.HasInfo.push h

variable (hi : i < uf.size) (hj : j < uf.size)

omit [Info I] [LabelGroupAction L I] in
theorem sameReps_getRelation :
    LUF.SameReps uf.toLUF (uf.getRelation i j hi hj).1.toLUF := LUF.getRelation_sameReps hi hj

omit [Info I] [LabelGroupAction L I] in
/-- `getRelation` returns the label between `i` and `j`, if there is one. -/
theorem getRelation_snd : (uf.getRelation i j hi hj).2 = some l ↔ uf.Related i j l :=
  LUF.getRelation_snd hi hj

theorem hasInfo_getRelation (h : uf.HasInfo added) : (uf.getRelation i j hi hj).1.HasInfo added :=
  (sameReps_getRelation hi hj).hasInfo (LUF.getRelation_size hi hj) h

omit [Info I] in
theorem sameReps_getInfo : LUF.SameReps uf.toLUF (uf.getInfo i hi).1.toLUF :=
  LUF.find_sameReps hi

theorem hasInfo_getInfo (h : uf.HasInfo added) : (uf.getInfo i hi).1.HasInfo added :=
  (sameReps_getInfo hi).hasInfo (LUF.find_size _ i hi) h

theorem sameReps_addInfo : LUF.SameReps uf.toLUF (uf.addInfo i v hi).toLUF :=
  LUF.find_sameReps hi

/-- `addInfo i v` adds `v` to the information on `i`. -/
theorem hasInfo_addInfo (h : uf.HasInfo added) :
    (uf.addInfo i v hi).HasInfo ((i, v) :: added) := by
  have := (LUF.find_sameReps hi).hasInfo (LUF.find_size _ i hi) (LUF.HasInfo.add (v := v) h hi)
  simpa only [HasInfo, addInfo, LUF.find_snd] using this

/-- `addRelation` satisfies the same specification as in `LUF`. -/
theorem addRelation_spec [DecidableEq L] :
    LUF.AddRelationSpec uf.toLUF (uf.addRelation i j l hi hj).1.toLUF i j l
      (uf.addRelation i j l hi hj).2 := by
  have := LUF.addRelation_spec (l := l) hi hj
  simp only [addRelation]
  split <;> simp_all

variable [LawfulInfo I] [LawfulLabelGroupAction L I]

/-- `getInfo i` returns all the information added to the nodes related to `i`. -/
theorem getInfo_snd (h : uf.HasInfo added) : (uf.getInfo i hi).2 = uf.allInfo added i := by
  have := uf.info_lt (LUF.rep_isRoot hi).lt
  simp only [getInfo, LUF.find_snd]
  exact LUF.HasInfo.get h hi this

theorem hasInfo_addRelation [DecidableEq L] (h : uf.HasInfo added) :
    (uf.addRelation i j l hi hj).1.HasInfo added := by
  have spec := LUF.addRelation_spec (l := l) hi hj
  have size := LUF.addRelation_size (l := l) hi hj
  simp only [addRelation]
  split
  · rename_i uf' e
    rw [e] at spec size
    have := LUF.HasInfo.merge h hi hj size spec (uf.info_lt (LUF.rep_isRoot hi).lt)
      (uf.info_lt (LUF.rep_isRoot hj).lt)
    simpa only [HasInfo, LUF.root_eq] using this
  · rename_i uf' o ho e
    rw [e] at spec size
    exact (spec.sameReps (by simpa using ho)).hasInfo size h

end InfoLUF

namespace EagerInfoLUF

variable {uf : EagerInfoLUF L I} {added : List (Nat × I)} {i j : Nat} {v : I} {l : L}

/-- The stored information is correct, where `added` is all the information added so far. -/
def HasInfo (uf : EagerInfoLUF L I) (added : List (Nat × I)) : Prop :=
  uf.toLUF.HasInfo uf.info added

theorem hasInfo_init {n : Nat} : (init n : EagerInfoLUF L I).HasInfo [] := LUF.hasInfo_init

theorem hasInfo_push (h : uf.HasInfo added) : uf.push.1.HasInfo added := LUF.HasInfo.push h

variable (hi : i < uf.size) (hj : j < uf.size)

/-- `addInfo i v` adds `v` to the information on `i`. -/
theorem hasInfo_addInfo (h : uf.HasInfo added) :
    (uf.addInfo i v hi).HasInfo ((i, v) :: added) := by
  simpa only [HasInfo, addInfo, EagerLUF.find_eq] using LUF.HasInfo.add (v := v) h hi

/-- `addRelation` satisfies the same specification as in `LUF`. -/
theorem addRelation_spec [DecidableEq L] :
    LUF.AddRelationSpec uf.toLUF (uf.addRelation i j l hi hj).1.toLUF i j l
      (uf.addRelation i j l hi hj).2 := by
  have := EagerLUF.addRelation_spec (l := l) hi hj
  simp only [addRelation]
  split <;> simp_all

variable [LawfulInfo I] [LawfulLabelGroupAction L I]

/-- `getInfo i` returns all the information added to the nodes related to `i`. -/
theorem getInfo_eq (h : uf.HasInfo added) : uf.getInfo i hi = uf.allInfo added i := by
  have := uf.info_lt (LUF.rep_isRoot hi).lt
  simp only [getInfo, EagerLUF.find_eq]
  exact LUF.HasInfo.get h hi this

theorem hasInfo_addRelation [DecidableEq L] (h : uf.HasInfo added) :
    (uf.addRelation i j l hi hj).1.HasInfo added := by
  have spec := EagerLUF.addRelation_spec (l := l) hi hj
  have size := EagerLUF.addRelation_size (l := l) hi hj
  simp only [addRelation]
  split
  · rename_i uf' e
    rw [e] at spec size
    have := LUF.HasInfo.merge h hi hj size spec (uf.info_lt (LUF.rep_isRoot hi).lt)
      (uf.info_lt (LUF.rep_isRoot hj).lt)
    simpa only [HasInfo, EagerLUF.find_eq] using this
  · rename_i uf' o ho e
    rw [e] at spec size
    exact (spec.sameReps (by simpa using ho)).hasInfo size h

end EagerInfoLUF

end LeanLabeledUnionFind
