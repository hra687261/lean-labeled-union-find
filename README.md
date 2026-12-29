# LeanLabeledUnionFind

A labeled union-find data structure in Lean 4, proved correct. It follows the paper
*Relational Abstractions Based on Labeled Union-Find* [[1]](#references) and Section 3.2.2 of the
thesis *Theory of Sequences Tailored for Program Verification* [[2]](#references).

A [union-find](https://github.com/hra687261/lean-union-find) represents an equivalence relation as
disjoint sets of nodes. The labeled union-find extends it to parametrized equivalence relations: the
edges between nodes have labels, which say how the two nodes are related. The labels form a group,
so they can be composed along a path and inverted, which makes it possible to get the label between
any two nodes of a class.

For example, if the label `k` from `x` to `y` means `y = x + k`, then from `y = x + 2` and
`z = y + 3`, it finds `z = x + 5`.

## Usage

In your `lakefile.toml`:

```toml
[[require]]
name = "LeanLabeledUnionFind"
git = "https://github.com/hra687261/lean-labeled-union-find"
rev = "main"
```

```lean
import LeanLabeledUnionFind
open LeanLabeledUnionFind

def uf : LUF Int := LUF.init 4               -- nodes 0, 1, 2, 3
def uf₁ := (uf.addRelation! 0 1 2).1         -- 0 -(2)→ 1
def uf₂ := (uf₁.addRelation! 1 2 3).1        -- 1 -(3)→ 2

#eval (uf₂.getRelation! 0 2).2     -- some 5
#eval (uf₂.getRelation! 0 3).2     -- none
#eval (uf₂.addRelation! 0 2 7).2   -- LeanLabeledUnionFind.Outcome.conflict 5
```

| Operation | Returns |
|---|---|
| `LUF.init n` | `n` nodes, `0` to `n - 1`, each one alone in its class |
| `LUF.empty` | no nodes |
| `uf.push` | the updated structure, and the new node, alone in its class |
| `uf.find i` | the updated structure, the representative of `i`, and the label from `i` to it |
| `uf.addRelation i j l` | the updated structure, and the outcome: `added`, `known`, or `conflict old` |
| `uf.getRelation i j` | the updated structure, and the label from `i` to `j`, or `none` |
| `uf.numClasses` | the number of classes |
| `uf.classes` | the classes, as lists of nodes with their label to the representative |
| `uf₁.join uf₂` | the relations that hold in both structures |

On a conflict, `i` and `j` are already related by another label, `old`, and no relation changes.

`find`, `addRelation` and `getRelation` need proofs that nodes are in range (`i < uf.size`), which
Lean finds itself in simple cases. `find!`, `addRelation!` and `getRelation!` check it at run time
instead, and panic if it's wrong.

**For speed**, use only the returned structure after each operation. The old one doesn't have the
change, and using it again makes Lean copy whole arrays instead of updating them in place.

### Labels

Labels can be of any type that has a `LabelGroup` instance, which makes it a group:

- `neutral` is the neutral element, i.e. the label from a node to itself;
- `a ≫ b` (typed `\gg`) is the composition operation (if `x -(a)→ y` and `y -(b)→ z`, then
  `x -(a ≫ b)→ z`);
- `inv a` is the inverse of `a` (if `x -(a)→ y`, then `y -(inv a)→ x`).

For example, this is the instance for `Int` with addition, provided in
[LabelGroup.lean](LeanLabeledUnionFind/LabelGroup.lean):

```lean
instance : LabelGroup Int where
  neutral := 0
  comp := (· + ·)
  inv := (- ·)
  assoc := Int.add_assoc
  neutral_comp := Int.zero_add
  inv_comp := Int.add_left_neg
```

### Eager version

`EagerLUF` has the same operations, but each node in it always points directly to its
representative (i.e. paths are eagerly compressed when a new relation is added).
`find` and `getRelation` don't change the structure, so they return only their result, and
`uf.members i` gives the nodes of the class of `i`.

### Information on classes

`InfoLUF` and `EagerInfoLUF` also store information on nodes (for example, an interval), once per
class. `addInfo` adds information on a node, and `getInfo` returns all that is known about it,
including from the nodes related to it. The information needs `Info` and `LabelGroupAction`
instances, which say how to combine it, and how labels move the info between nodes.

### Join

`uf₁.join uf₂` keeps only the relations that hold in both structures. For example, a program
analysis uses it after the two branches of an `if`:

```lean
import LeanLabeledUnionFind
open LeanLabeledUnionFind

-- before the `if`: 0 -(2)→ 1
def start : LUF Int := ((LUF.init 3).addRelation! 0 1 2).1

-- each branch adds a different relation between 1 and 2
def left := (start.addRelation! 1 2 3).1     -- 1 -(3)→ 2
def right := (start.addRelation! 1 2 8).1    -- 1 -(8)→ 2

def both := left.join right

#eval (both.getRelation! 0 1).2    -- some 2, as in both branches
#eval (both.getRelation! 1 2).2    -- none, because the labels are different
```

The result has the nodes that exist in both structures. `uf₁.join uf₂ n` keeps only those below `n`,
for example to drop the nodes added in the branches.

With information, `uf₁.join combine uf₂` also takes a function `combine`, which combines the
information of the two structures on a node (for example, interval intersection, or a widening).

## What is proved

- Every operation terminates and keeps the structure valid.
- `find` returns the representative and the label to it.
- `getRelation` returns the label between two nodes, if there is one, and there is at most one.
- `addRelation` adds the relation and what follows from it, and nothing else. It returns a conflict
  exactly when the relation contradicts an existing one.
- The structure represents exactly the relations added to it (Theorem 3.1 of [[1]](#references)).
- `members` returns exactly the nodes of the class.
- The join has exactly the relations that hold in both structures. Repeated joins on the same nodes
  stop changing the relations: each one either keeps them all or increases the number of classes.
- `getInfo` returns exactly the information that follows from what was added
  (Theorem 3.2 of [[1]](#references)). This needs the laws of `LawfulInfo` and
  `LawfulLabelGroupAction`, both in [Info.lean](LeanLabeledUnionFind/Info.lean).
- Without these laws, the information is still sound: every model of what was added to a structure
  (i.e. values of the nodes that satisfy it) satisfies everything the structure returns. It also
  satisfies the join with any other structure, if `combine` is sound.

The statements are at the top of [Lemmas.lean](LeanLabeledUnionFind/Lemmas.lean),
[EagerLemmas.lean](LeanLabeledUnionFind/EagerLemmas.lean),
[Path.lean](LeanLabeledUnionFind/Path.lean),
[JoinLemmas.lean](LeanLabeledUnionFind/JoinLemmas.lean),
[InfoLemmas.lean](LeanLabeledUnionFind/InfoLemmas.lean),
[InfoSound.lean](LeanLabeledUnionFind/InfoSound.lean) and
[InfoJoinLemmas.lean](LeanLabeledUnionFind/InfoJoinLemmas.lean). Time complexity and `classes`
aren't proved.

## Performance

On synthetic workloads of 10⁵ nodes, `EagerLUF` is 1.1-4x faster than `LUF`, and labels make `LUF`
1.6-1.9x slower than a plain union-find. See [bench/](bench/).

## TODO

- **Circular lists**: link the nodes of a class in a circle instead of storing lists in `EagerLUF`.
  20-30% faster for `Int` labels in [bench/](bench/), but harder to prove correct.
- **More labels**: xor on `BitVec`, affine relations (`y = a * x + b`) on `Rat`, permutations.
- **Labels whose type depends on the two nodes**, for relations between values of different types.
- **Explanations**: return the added relations from which the relation between two nodes follows.
- **New equalities**: when two classes are merged, report the nodes that become equal.
- **Faster join**: when many nodes are in the same class in both structures, but with different
  labels, `join` compares each one with all the others. An order on labels would avoid this.
- **Cheap copies**: a version based on a persistent data structure instead of arrays
  (e.g. `Lean.PersistentArray`), so that updating a structure that is still used elsewhere doesn't
  copy whole arrays.

## References

1. Dorian Lesbre, Matthieu Lemerre, Hichem Rami Ait-El-Hara, and François Bobot. *Relational
   Abstractions Based on Labeled Union-Find*. Proc. ACM Program. Lang. 9 (PLDI), 2025.
   [doi:10.1145/3729298](https://doi.org/10.1145/3729298), [HAL](https://hal.science/hal-05029216)
2. Hichem Rami Ait El Hara. *Theory of Sequences Tailored for Program Verification*. PhD thesis,
   Université Paris-Saclay, 2025. [HAL](https://theses.hal.science/tel-05383515)

## License

Apache 2.0, see [LICENSE](LICENSE).
