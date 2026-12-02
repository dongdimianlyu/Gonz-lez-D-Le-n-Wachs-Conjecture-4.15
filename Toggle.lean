module
public import DescentCoefficients
@[expose] public section
namespace GDW
/-- With the marked root removed, each incident branch is independently
attached or external. Its comparison with the marked root contributes
in both states. The signed sum is zero whenever a branch is available. -/
def branchSum (j : Nat) : List Bool → Nat → Nat → Int
  | [], roots, exponent => if exponent = j then (-1 : Int)^roots else 0
  | c::cs, roots, exponent =>
    let e := exponent + c.toNat
    branchSum j cs roots e + branchSum j cs (roots+1) e

theorem branchSum_shift (j : Nat) (cs : List Bool) (r e : Nat) :
    branchSum j cs (r+1) e = -branchSum j cs r e := by
  induction cs generalizing r e with
  | nil =>
    simp only [branchSum]
    split <;> simp [Int.pow_succ]
  | cons c cs ih =>
    simp only [branchSum]
    rw [ih (r+1), ih r]
    omega

theorem cancel_incident (j r e : Nat) (b : Bool) (bs : List Bool) :
    branchSum j (b :: bs) r e = 0 := by
  simp only [branchSum, branchSum_shift]
  omega

end GDW
