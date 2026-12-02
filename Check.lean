import Definitions
open GDW

def testGraph (n mask : Nat) : Graph n where
  edge a b := a != b && mask.testBit ((max a.val b.val) * ((max a.val b.val)-1) / 2 + min a.val b.val)
  symm a b := by simp [Nat.max_comm a.val b.val, Nat.min_comm a.val b.val, bne_comm]
  loopless a := by simp

def main : IO Unit := do
  for n in List.range 5 do
    for mask in List.range (2^(n*(n-1)/2)) do
      let g := testGraph n mask
      let row := (List.range (n+2)).map (difference g)
      IO.println s!"{n} {mask} {row}"
