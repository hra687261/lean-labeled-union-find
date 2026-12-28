import LeanLabeledUnionFindBench.Workloads

/-! `lake exe bench [n] [rounds]` (defaults 10⁶ and 5). Each round runs every (implementation,
workload) pair once, interleaved. Prints the minimum ms per pair, for each type of labels, and checks
that all implementations give the same answers. -/

open LeanLabeledUnionFind LeanLabeledUnionFindBench

/-- Applies `f` to `x` when the action runs. `x` is passed, not captured in a closure, so it stays
unshared and can be updated in place. -/
@[noinline] def runNow {α β : Type} (f : α → β) (x : α) : IO β := pure (f x)

/-- One implementation, each workload once, on a fresh structure: (ns, checksum).
Only the workload itself is timed. -/
@[specialize] def round {L σ : Type} [LabelGroup L] [DecidableEq L] (ops : Ops L σ) (i : Input L) :
    IO (Array (Nat × Nat)) :=
  (Array.range workloads.size).mapM fun w => do
    let uf ← runNow ops.create i.n
    let t₀ ← IO.monoNanosNow
    let (uf, c) ← runNow (runWorkload (ops := ops) i w) uf
    let t₁ ← IO.monoNanosNow
    return (t₁ - t₀, c * 1000003 + ops.numClasses uf)

def row (name : String) (cells : Array String) : String :=
  let pad s := "".pushn ' ' (10 - s.length) ++ s
  name.pushn ' ' (10 - name.length) ++ String.join (cells.toList.map pad)

/-- Compares implementations on one input. Returns whether they give the same answers. -/
def compare (title : String) (rounds : Nat)
    (impls : Array (String × IO (Array (Nat × Nat)))) : IO Bool := do
  let mut best ← impls.mapM (·.2)
  for _ in [1:rounds] do
    let r ← impls.mapM (·.2)
    best := best.zipWith (·.zipWith (fun (t, c) (t', _) => (min t t', c)) ·) r
  IO.println (row title workloads)
  for ((name, _), times) in impls.zip best do
    IO.println (row name (times.map fun (t, _) => toString (t / 1000000)))
  let same := best.all (·.map (·.2) == best[0]!.map (·.2))
  IO.println (if same then "answers: all agree\n" else "answers: MISMATCH\n")
  return same

def randInt (g : StdGen) : StdGen × Int := let (g, x) := below g 1000; (g, x)

def randAffine (g : StdGen) : StdGen × Affine :=
  let (g, a) := below g 9
  let (g, b) := below g 100
  (g, ⟨(a + 1 : Nat), b, by have : ((a + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
                            exact this⟩)

def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 1000000
  let rounds := (args[1]? >>= String.toNat?).getD 5
  IO.println s!"n = {n} (n / 10 for Affine), rounds = {rounds}, min ms\n"
  let unit := Input.gen (fun g => (g, ())) n
  let int := Input.gen randInt n
  let affine := Input.gen randAffine (n / 10)
  let ok₁ ← compare "Unit" rounds
    #[("unlabeled", round unlabeledOps unit), ("LUF", round lufOps unit)]
  let ok₂ ← compare "Int" rounds
    #[("LUF", round lufOps int), ("compress", round compressOps int),
      ("EagerLUF", round eagerOps int), ("circle", round circleOps int)]
  let ok₃ ← compare "Affine" rounds
    #[("LUF", round lufOps affine), ("compress", round compressOps affine),
      ("EagerLUF", round eagerOps affine), ("circle", round circleOps affine)]
  return if ok₁ && ok₂ && ok₃ then 0 else 1
