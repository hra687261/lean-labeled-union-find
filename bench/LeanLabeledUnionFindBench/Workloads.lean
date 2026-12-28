import LeanLabeledUnionFindBench.Variants

/-! Inputs (generated before timing) and workloads. A workload takes a fresh structure and returns
the final one with a count that depends only on the answers. -/

namespace LeanLabeledUnionFindBench
open LeanLabeledUnionFind LabelGroup

/-! ## Inputs -/

/-- Relations `xs[k] -(ls[k])→ ys[k]`. -/
structure Relations (L : Type) where
  xs : Array Nat
  ys : Array Nat
  ls : Array L

/-- Uniform in `[0, n)`. -/
def below (g : StdGen) (n : Nat) : StdGen × Nat :=
  let (x, g) := randNat g 0 (n - 1); (g, x)

/-- `m` pairs of nodes, drawn with `draw`. -/
def genPairs (g : StdGen) (m : Nat) (draw : StdGen → StdGen × Nat × Nat) :
    StdGen × Array (Nat × Nat) := Id.run do
  let mut (g, pairs) := (g, Array.mkEmpty m)
  for _ in [0:m] do
    let (g', p) := draw g
    g := g'; pairs := pairs.push p
  return (g, pairs)

/-- The edges of a `√n × √n` grid, in random order. -/
def gridPairs (g : StdGen) (n : Nat) : StdGen × Array (Nat × Nat) := Id.run do
  let s := n.sqrt
  let mut (g, pairs) := (g, #[])
  for i in [0:s*s] do
    if i % s + 1 < s then pairs := pairs.push (i, i + 1)
    if i + s < s * s then pairs := pairs.push (i, i + s)
  for k in [1:pairs.size] do
    let (g', j) := below g (k + 1)
    g := g'; pairs := pairs.swapIfInBounds k j
  return (g, pairs)

structure Input (L : Type) where
  n : Nat
  uniform : Relations L      -- 4n
  grid : Relations L         -- grid edges
  clustered : Relations L    -- 3n, 90% within the same block of 64 nodes
  inconsistent : Relations L -- 4n, unrelated labels

/-- `rand` draws a label. So that the relations are consistent, each node gets a random label to an
imaginary origin, and the label from `x` to `y` goes through it:
`toOrigin x ≫ inv (toOrigin y)`. -/
@[specialize] def Input.gen {L : Type} [LabelGroup L] (rand : StdGen → StdGen × L) (n : Nat) :
    Input L := Id.run do
  let mut (g₀, toOrigin) := (mkStdGen 1, Array.mkEmpty n)
  for _ in [0:n] do
    let (g', l) := rand g₀
    g₀ := g'; toOrigin := toOrigin.push l
  let label (p : Nat × Nat) :=
    toOrigin.getD p.1 neutral ≫ inv (toOrigin.getD p.2 neutral)
  let relations (pairs : Array (Nat × Nat)) (ls : Array L) : Relations L :=
    ⟨pairs.map (·.1), pairs.map (·.2), ls⟩
  let pair g := let (g, x) := below g n; let (g, y) := below g n; (g, x, y)
  let near g :=
    let (g, x, y) := pair g
    let (g, c) := below g 10
    let (g, d) := below g 64
    (g, x, if c = 0 then y else min (n - 1) (x / 64 * 64 + d))
  let (g₁, uniform) := genPairs g₀ (4 * n) pair
  let (g₂, grid) := gridPairs g₁ n
  let (g₃, clustered) := genPairs g₂ (3 * n) near
  let mut (g₄, ls) := (g₃, Array.mkEmpty (4 * n))
  for _ in [0:4*n] do
    let (g', l) := rand g₄
    g₄ := g'; ls := ls.push l
  return {
    n, uniform := relations uniform (uniform.map label), grid := relations grid (grid.map label),
    clustered := relations clustered (clustered.map label), inconsistent := relations uniform ls }

/-! ## Workloads -/

variable {L σ : Type} [LabelGroup L] [DecidableEq L]

/-- On each relation in `[lo, hi)`, `add` if `isAdd k`, else `get`. Counts the additions without
conflict, and the queries that return the expected label. -/
@[specialize] def mixed [ops : Ops L σ] (r : Relations L) (isAdd : Nat → Bool) (lo hi : Nat)
    (uf : σ) : σ × Nat := Id.run do
  let mut (uf, c) := (uf, 0)
  for k in [lo:hi] do
    let (i, j, l) := (r.xs[k]!, r.ys[k]!, r.ls.getD k neutral)
    if isAdd k then
      let (uf', b) := ops.add uf i j l
      uf := uf'; if b then c := c + 1
    else
      let (uf', l') := ops.get uf i j
      uf := uf'; if l' = some l then c := c + 1
  return (uf, c)

def workloads := #["random", "add", "query", "grid", "cluster", "conflict"]

/-- Runs one workload, in the order of `workloads`:
- `random`: `n` uniform additions, then `2n` uniform queries;
- `add`: `4n` uniform additions;
- `query`: `4n` uniform operations, 1% of which are additions;
- `grid`: additions along the edges of a grid;
- `cluster`: `n` clustered additions, then `2n` clustered queries;
- `conflict`: `4n` additions with unrelated labels. -/
@[specialize] def runWorkload [ops : Ops L σ] (i : Input L) (w : Nat) (uf : σ) : σ × Nat :=
  let n := i.n
  match w with
  | 0 => mixed i.uniform (· < n) 0 (3 * n) uf
  | 1 => mixed i.uniform (fun _ => true) 0 (4 * n) uf
  | 2 => mixed i.uniform (· % 100 == 0) 0 (4 * n) uf
  | 3 => mixed i.grid (fun _ => true) 0 i.grid.xs.size uf
  | 4 => mixed i.clustered (· < n) 0 (3 * n) uf
  | _ => mixed i.inconsistent (fun _ => true) 0 (4 * n) uf

end LeanLabeledUnionFindBench
