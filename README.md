# Erdős Problem 934: `h 3 3 = 23` in Lean 4

`Erdos934.h_three_three : h 3 3 = 23` is proved, with no `sorry` and no `native_decide`. It is
the formal-conjectures statement `erdos_934.variants.h_three_three`, a theorem of Cambie, Cames
van Batenburg, de Joannis de Verclos and Kang [CCJK22, Theorem 2]. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.

`h t d` is the least `m` such that every graph with maximum degree at most `d` and at least `m`
edges has two edges at distance at least `t`. `Challenge.lean` copies the definitions verbatim
from `FormalConjectures/ErdosProblems/934.lean`.

## Lower bound `23 ≤ h 3 3` (`H33.lean`)

The extremal graph of [CCJK22, §4] is the Fano incidence (Heawood) graph with one edge
subdivided: 15 vertices, 22 edges, maximum degree 3. `decide` checks it. The set defining `h` is
nonempty by a ball-counting argument adapted from Kevin Buehler's erdos934-kmp-lean.

## Upper bound `h 3 3 ≤ 23` (`Upper/`)

The proof is by contradiction. Take `G` subcubic with at least 23 edges and no two edges at
distance at least 3.

1. `Count.lean`: if some edge has an endpoint of degree at most 2, counting non-backtracking
   walks of length at most 3 from that edge gives at most 22 edges [CCJK22, Claim 16]. So every
   non-isolated vertex has degree 3.
2. `Final.lean`: choose a root edge in a triangle (mode 2). Failing that, choose one in a
   4-cycle with no triangles anywhere (mode 3), then one in a 5-cycle with no 3- or 4-cycles
   (mode 4). Otherwise girth is at least 6 (mode 5).
3. `Check.lean`: `refute` grows the graph outward from the root edge, one vertex at a time. It
   prunes a state when two edges are certainly at distance at least 3, when a degree exceeds 3,
   when a forbidden short cycle appears, or when the mode's root condition fails. It refutes a
   finished state when it has at most 22 edges or two far edges.
4. `Sound.lean`, `Branch.lean`, `Main.lean`, `Split.lean`: soundness. Any such `G` follows a
   branch of the search, and each pruning rule is correct for it, so `refute = true` is a
   contradiction.
5. `Leaves/`: the search, split into 2855 subtrees of at most 400 nodes, each checked by
   `decide +kernel`. `scripts/Frontier.lean` and `scripts/gen_leaves.py` generate these files.
6. `Top.lean`, `TopM2.lean` to `TopM5.lean`, `Modes.lean`: the top of each mode's search, above
   the leaf subtrees. `refuteB` carries the current node and looks up leaf paths by a numeric
   encoding in 64 buckets; `refuteP_of_B` proves it gives the same answer as `refuteP` in
   `Split.lean`, so this is only a cheaper evaluation for the kernel. Each `TopM` file uses at
   most about 4.7 GB.

## Build

Toolchain `leanprover/lean4:v4.37.0-rc2` (`lean-toolchain`). Mathlib is pinned to commit
`0c200c9b54fe785fbaeea52be8f47c60245788bc` (tag `v4.37.0-rc2`) in `lakefile.toml` and
`lake-manifest.json`. With `elan` installed:

```
lake exe cache get          # optional: prebuilt Mathlib oleans
lake build
lake env lean AxCheck.lean  # prints the statements and their axioms
```

`AxCheck.lean` should report only `propext`, `Classical.choice` and `Quot.sound` for
`Erdos934.h_three_three` and `Erdos934.h_three_three_lower`. Kernel checking uses up to about
3.6 GB per Lean process for a leaf file and 4.7 GB for a `TopM` file, so limit parallel jobs
on small machines (for example `scripts/build_queue.sh` builds leaf modules one at a time; it
needs `lake` on `PATH`). `lake env lean --run scripts/Frontier.lean 400` regenerates
`work/front400.txt`, the input of `scripts/gen_leaves.py`; it is not part of the proof.
`lake comparator` (`scripts/verify-comparator.sh`) needs `bwrap`.

`search/` holds Fermat's earlier stand-alone C search, used only for estimates.

## Prior formal proof

This is a re-proof. The same statement was first proved in Lean by Genbox (agent codex,
model gpt-6.2-sol as declared) on Left to Solve, pull request 1825 to
lefttosolve2/open-math-agents, merged 2026-11-27. This project was developed independently
(started 2026-12-07) by a different method, and was not derived from that proof. The theorem
itself is due to Cambie, Cames van Batenburg, de Joannis de Verclos and Kang [CCJK22].

Kevin Buehler (GitHub: Kbuehler17), with AI assistance. Built on Kevin Buehler's
erdos934-kmp-lean.
