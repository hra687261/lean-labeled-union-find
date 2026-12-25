namespace LeanLabeledUnionFind

/-- A group, whose elements are used as labels. A label `a` from `x` to `y` is written `x -a→ y`. -/
class LabelGroup (L : Type) where
  /-- The neutral element (the label from a node to itself). -/
  neutral : L
  /-- The group operation, written `a ≫ b` (the label from `x` to `z`, if `x -a→ y` and `y -b→ z`). -/
  comp : L → L → L
  /-- The inverse of an element `a` (the label from `y` to `x`, if `x -a→ y`). -/
  inv : L → L
  assoc : ∀ a b c, comp (comp a b) c = comp a (comp b c)
  neutral_comp : ∀ a, comp neutral a = a
  inv_comp : ∀ a, comp (inv a) a = neutral

@[inherit_doc] scoped infixl:70 " ≫ " => LabelGroup.comp

/-- The group of integers with addition.
    For constant differences for example, `x -k→ y` can mean `y = x + k`. -/
instance : LabelGroup Int where
  neutral := 0
  comp := (· + ·)
  inv := (- ·)
  assoc := Int.add_assoc
  neutral_comp := Int.zero_add
  inv_comp := Int.add_left_neg

end LeanLabeledUnionFind
