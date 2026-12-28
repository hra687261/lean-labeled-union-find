# `bench/`: benchmark

A separate Lake package that compares `LUF`, `EagerLUF` and alternatives. It is separate so that users
of the library don't have to build it, or to fetch
[lean-union-find](https://github.com/hra687261/lean-union-find).

## Usage

```sh
taskset -c 2 lake exe bench 100000 7   # bench [n] [rounds], defaults 10⁶ and 5
```

It fails if the implementations don't give the same answers.

| File | Contents |
|---|---|
| `Variants.lean` | the labels `Unit`, `Int` and `Affine` (`y = a * x + b` on `Rat`), and the implementations |
| `Workloads.lean` | inputs and workloads |
| `Main.lean` | `bench`: minimum times, and comparison of the answers |

## Results

Minimum ms at n = 10⁵ (10⁴ for `Affine`), on one core. Creating the structure isn't timed.

| Labels | Implementation | random | add | query | grid | cluster | conflict |
|---|---|---|---|---|---|---|---|
| `Unit` | `lean-union-find` | 20 | 22 | 20 | 12 | 19 | 17 |
| | `LUF` | 33 | 38 | 33 | 21 | 31 | 33 |
| `Int` | `LUF` | 36 | 47 | 33 | 24 | 36 | 47 |
| | `compress` | 48 | 55 | 43 | 31 | 44 | 51 |
| | `EagerLUF` | 26 | 31 | 8 | 22 | 23 | 25 |
| | `circle` | 21 | 25 | 8 | 17 | 18 | 19 |
| `Affine` | `LUF` | 74 | 115 | 5 | 58 | 76 | 184 |
| | `compress` | 65 | 98 | 6 | 53 | 62 | 166 |
| | `EagerLUF` | 43 | 61 | 1 | 47 | 42 | 101 |
| | `circle` | 43 | 63 | 2 | 49 | 43 | 98 |

- Labels cost 1.6-1.9x, compared to a plain union-find.
- `EagerLUF` is faster than `LUF` on all workloads, up to 4x when most operations are queries. But one
  addition can update half of the nodes, while in `LUF` it follows two short paths.
- `compress`, full path compression instead of halving, is slower for `Int` and slightly faster for
  `Affine`. The library uses halving.
- `circle` links the nodes of a class in a circle instead of storing lists. It's 20-30% faster for `Int`
  and the same for `Affine`. The library uses lists, since circles are harder to prove correct.

Inputs are synthetic. There's no trace from a real application yet.
