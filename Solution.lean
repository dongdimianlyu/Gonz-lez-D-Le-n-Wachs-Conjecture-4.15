module
public import Definitions
public import Support
public import WeightedInversion
public import LabelOrders
public import Averaging
public import Toggle
public import MarkedForest
/-! The unconditional GDW.conjecture415 proof is pending. -/

namespace GDW
/-- In the empty graph the unique weighted partition and empty tubing
both contribute the constant polynomial 1. -/
public theorem empty_difference (G : Graph 0) (j : Nat) : difference G j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    change (1 : Int) * 0 - (0 * (-1 : Int)^(0-(j+1)) + 0) = 0
    simp
end GDW
