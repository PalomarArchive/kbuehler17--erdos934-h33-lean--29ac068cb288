module

public import H33
public import Upper.Modes

public section

/-!
# Proved solution

Links the completed proof development to the statements in `Challenge.lean`: the lower bound
from `H33` (the subdivided Heawood graph) and the upper bound from `Upper.Modes` (the search
checker, its soundness proof, and the kernel-checked subtrees).
-/

theorem Erdos934.h_three_three_lower : 23 ≤ Erdos934.h 3 3 := Erdos934.h_three_three_ge

theorem Erdos934.h_three_three : Erdos934.h 3 3 = 23 :=
  le_antisymm Erdos934.Upper.Leaves.h_three_three_le Erdos934.h_three_three_ge
