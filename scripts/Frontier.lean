module

import all Upper.Bits
import all Upper.Branch
import all Upper.Check
import all Upper.Count
import all Upper.Main
import all Upper.Split
open Erdos934.Upper

/-! Computes the split of each search mode into subtrees of at most `B` nodes (generator input). -/

partial def front (mode B : ℕ) (p : List ℕ) : List (List ℕ × ℕ) :=
  let s := nodeAt p
  let c := count mode 40 s
  if c ≤ B then [(p, c)] else
  if pruneFar s || !rootOK mode s || s.proc == s.nv then [(p, c)] else
  ((List.range (branches s).length).filter
    (fun i => !childBad mode s ((branches s).getD i []))).flatMap fun i => front mode B (i :: p)

public def main (args : List String) : IO Unit := do
  let B := args.headD "400" |>.toNat!
  for m in [2, 3, 4, 5] do
    for (p, c) in front m B [] do
      IO.println s!"{m} {c} {",".intercalate (p.map toString)}"
