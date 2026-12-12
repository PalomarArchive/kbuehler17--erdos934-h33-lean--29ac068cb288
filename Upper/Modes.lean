module

public import Upper.TopM2
public import Upper.TopM3
public import Upper.TopM4
public import Upper.TopM5

@[expose] public section

namespace Erdos934.Upper.Leaves

open Erdos934.Upper

theorem h_three_three_le : Erdos934.h 3 3 ≤ 23 :=
  h_three_three_le_of_modes done2 done3 done4 done5

end Erdos934.Upper.Leaves
