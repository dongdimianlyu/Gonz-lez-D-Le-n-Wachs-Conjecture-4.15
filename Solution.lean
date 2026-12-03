module
public import Definitions
public import Support
public import WeightedInversion
public import WeightedEnumeration
public import LabelOrders
public import Averaging
public import GraphForests
public import ForestReachability
public import RootAttachment
public import MarkedIntervals
public import MobiusForests
public import FaceSum
public import TubingStructure
public import TubingPlan
public import TubingEnumeration
public import SignedSum
public import RootRanks
public import PartitionEnumeration
public import ParentEnumeration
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

namespace GDW
open LabelOrders

/-- Reduction to a fixed-order forest interpretation. The deletion
and double counting steps need no further hypotheses. -/
public theorem of_forest_interpretation {n} (G : Graph n)
    (F : List (Fin n → Fin n → Bool))
    (hd : ∀ e ∈ F, size e (List.finRange n) = n - (components G).length)
    (hp : ∀ e ∈ F, ∀ v ∈ List.finRange n, (List.finRange n).countP (LabelOrders.flip e v) ≤ 1)
    (he : ∀ l ∈ orders (List.finRange n) (fun _ => true) n, ∀ j : Nat,
      difference G j = (F.countP (fun e => countEdges e l == j) : Int)) :
    let d := n - (components G).length
    (∀ j, 0 ≤ difference G j) ∧
    (∀ j ≤ d, difference G j = difference G (d-j)) ∧
    (∀ j, 2*(j+1) ≤ d → difference G j ≤ difference G (j+1)) ∧
    (∀ j, d < j → difference G j = 0) := by
  let U := List.finRange n
  have hu : U.Nodup := List.nodup_finRange n
  have hl : U.length = n := List.length_finRange
  have hm : U ∈ orders U (fun _ => true) n :=
    (mem_orders ..).mpr ⟨hl,hu,fun _ hx => ⟨hx,rfl⟩⟩
  let a (j : Int) := F.countP fun e => (countEdges e U : Int) == j
  have count_nat (l : List (Fin n)) (j : Nat) :
      F.countP (fun e => (countEdges e l : Int) == (j : Int)) =
      F.countP (fun e => countEdges e l == j) := by
    apply List.countP_congr
    intro e _
    simp; omega
  have ha (j : Nat) : difference G j = (a (j : Int) : Int) := by
    dsimp only [a]
    rw [count_nat]
    exact he U hm j
  have hs := average_family U hu F (n - (components G).length) a hd hp (by
    intro l hh j
    rw [hl] at hh
    cases j with
    | ofNat j =>
      change F.countP (fun e => (countEdges e l : Int) == (j : Int)) = a (j : Int)
      rw [count_nat]
      have := he l hh j
      have := ha j
      omega
    | negSucc j =>
      apply List.countP_congr
      intro e _
      simp)
  refine ⟨fun j => by rw [ha]; omega, ?_, ?_, difference_above G⟩
  · intro j hj
    rw [ha,ha,Int.ofNat_sub hj,hs.2.1]
  · intro j hj
    have hx := hs.2.2 (j : Int) (by omega)
    rw [ha,ha]
    exact Int.ofNat_le.mpr hx
end GDW

namespace GDW
open LabelOrders
/-- The outstanding two graph enumerations suffice for the exact Challenge.
This declaration is a reduction only. -/
public theorem from_both_enumerations
    (hm : ∀ n (G : Graph n) l, l ∈ labelings n → ∀ j,
      (-1 : Int)^(n - (components G).length) * muCoeff G j =
        (forestCount (weakForests G) l j : Int))
    (hh : ∀ n (G : Graph n) l, l ∈ labelings n → ∀ j,
      hCoeff G j = (forestCount (bForests G) l j : Int)) :
    Conjecture415 := by
  intro n G
  apply of_forest_interpretation G ((extraForests G).map parentEdge)
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact extra_size G p hp
  · intro e he v _
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact parent_bound p v
  · intro l hl j
    unfold difference
    rw [hm n G l hl j,hh n G l hl j,forestCount_split,List.countP_map]
    change _ = (forestCount (extraForests G) l j : Int)
    omega
end GDW

/-- González D’León–Wachs, Conjecture 4.15. The difference between
the sign-adjusted weighted bond Möbius polynomial and the tubing
h-polynomial is nonnegative, symmetric, and unimodal. -/
public theorem GDW.conjecture415 : GDW.Conjecture415 :=
  GDW.from_both_enumerations (fun _ => GDW.muCoeff_eq_weak)
    (fun _ => GDW.hCoeff_eq_ordinary)
