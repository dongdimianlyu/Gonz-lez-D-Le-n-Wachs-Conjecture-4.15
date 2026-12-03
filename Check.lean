module

import GraphForests
open GDW

def testGraph (n mask : Nat) : Graph n where
  edge a b := a != b && mask.testBit ((max a.val b.val) * ((max a.val b.val)-1) / 2 + min a.val b.val)
  symm a b := by simp [Nat.max_comm a.val b.val, Nat.min_comm a.val b.val, bne_comm]
  loopless a := by simp

public def main : IO Unit := do
  for n in List.range 5 do
    for mask in List.range (2^(n*(n-1)/2)) do
      let g := testGraph n mask
      let row := (List.range (n+2)).map (difference g)
      let ws := weakForests g
      let bs := bForests g
      let d := n - (components g).length
      let order := List.finRange n
      for j in List.range (n+2) do
        unless (-1 : Int)^d * muCoeff g j == (forestCount ws order j : Int) do
          throw (IO.userError s!"weak mismatch n={n} mask={mask} j={j}")
        unless hCoeff g j == (forestCount bs order j : Int) do
          throw (IO.userError s!"ordinary mismatch n={n} mask={mask} j={j}")
      IO.println s!"{n} {mask} {row}"
