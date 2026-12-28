namespace LeanLabeledUnionFind

/-- A group, whose elements are used as labels. A label `a` from `x` to `y` is written
    `x -(a)→ y`. -/
class LabelGroup (L : Type) where
  /-- The neutral element (the label from a node to itself). -/
  neutral : L
  /-- The group operation, written `a ≫ b` (the label from `x` to `z`, if `x -(a)→ y` and
      `y -(b)→ z`). -/
  comp : L → L → L
  /-- The inverse of an element `a` (the label from `y` to `x`, if `x -(a)→ y`). -/
  inv : L → L
  assoc : ∀ a b c, comp (comp a b) c = comp a (comp b c)
  neutral_comp : ∀ a, comp neutral a = a
  inv_comp : ∀ a, comp (inv a) a = neutral

@[inherit_doc] scoped infixl:70 " ≫ " => LabelGroup.comp

/-- The group of integers with addition.
    For constant differences for example, `x -(k)→ y` can mean `y = x + k`. -/
instance : LabelGroup Int where
  neutral := 0
  comp := (· + ·)
  inv := (- ·)
  assoc := Int.add_assoc
  neutral_comp := Int.zero_add
  inv_comp := Int.add_left_neg

/-! ## Group lemmas

The `simp` lemmas put labels in normal form: no parentheses, no `neutral`, and no element next to
its inverse. In the comments, `e` is `neutral` and `a⁻¹` is `inv a`. -/

namespace LabelGroup

variable {L : Type} [LabelGroup L] (a b c : L)

attribute [simp] assoc neutral_comp inv_comp

/-- `a⁻¹ ≫ (a ≫ b) = b` -/
@[simp] theorem inv_comp_cancel : inv a ≫ (a ≫ b) = b := by
  rw [← assoc, inv_comp, neutral_comp]

/-- `a ≫ e = a` -/
@[simp] theorem comp_neutral : a ≫ neutral = a := by
  have h := inv_comp_cancel (inv a)
  rw [← h (a ≫ neutral), inv_comp_cancel a, ← inv_comp a, h]

/-- `a ≫ b = e → b = a⁻¹` -/
theorem eq_inv_of_comp {a b : L} (h : a ≫ b = neutral) : b = inv a := by
  rw [← inv_comp_cancel a b, h, comp_neutral]

/-- `(a⁻¹)⁻¹ = a` -/
@[simp] theorem inv_inv : inv (inv a) = a := (eq_inv_of_comp (inv_comp a)).symm

/-- `a ≫ a⁻¹ = e` -/
@[simp] theorem comp_inv : a ≫ inv a = neutral := by
  simpa using inv_comp (inv a)

/-- `a ≫ (a⁻¹ ≫ b) = b` -/
@[simp] theorem comp_inv_cancel : a ≫ (inv a ≫ b) = b := by
  simpa using inv_comp_cancel (inv a) b

/-- `e⁻¹ = e` -/
@[simp] theorem inv_neutral : inv (neutral : L) = neutral :=
  (eq_inv_of_comp (neutral_comp _)).symm

/-- `(a ≫ b)⁻¹ = b⁻¹ ≫ a⁻¹` -/
@[simp] theorem inv_comp_rev : inv (a ≫ b) = inv b ≫ inv a :=
  (eq_inv_of_comp (by simp)).symm

end LabelGroup

end LeanLabeledUnionFind
