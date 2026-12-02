module
public import ParentCounts
public import Definitions
@[expose] public section
namespace GDW
abbrev Parents (n : Nat) := Fin n → Fin n

/-- Assign one parent to each vertex. Self-parenting marks a root. -/
def allParents (n : Nat) : List (Parents n) :=
  let U := List.finRange n
  U.foldr (fun x ps => ps.flatMap fun p =>
    U.map fun v y => if x = y then v else p y) [id]

def descendant {n} (p : Parents n) (root v : Fin n) : Bool :=
  (List.range (n+1)).any fun i => Nat.repeat p i v == root

def weak {n} (G : Graph n) (p : Parents n) : Bool :=
  let U := List.finRange n
  U.countP (fun v => p v == v) == (components G).length &&
  U.all fun v =>
    let r := Nat.repeat p n v
    p r == r && (p v == v || U.any fun x => descendant p v x && G.edge (p v) x)

/-- In an ordinary forest, vertices joined by a graph edge are comparable
in the ancestor order, so distinct child branches cannot be adjacent. -/
def ordinary {n} (G : Graph n) (p : Parents n) : Bool :=
  let U := List.finRange n
  U.all fun v => U.all fun w => !G.edge v w || descendant p v w || descendant p w v

def weakForests {n} (G : Graph n) := (allParents n).filter (weak G)
def extraForests {n} (G : Graph n) := (weakForests G).filter (fun p => !ordinary G p)
def bForests {n} (G : Graph n) := (weakForests G).filter (ordinary G)

open LabelOrders
def forestCount {n} (ps : List (Parents n)) (l : List (Fin n)) (j : Nat) :=
  ps.countP (fun p => countEdges (parentEdge p) l == j)

private theorem filter_split {α : Type} (ps : List α) (test score : α → Bool) :
    ps.countP score = (ps.filter test).countP score +
      (ps.filter (fun p => !test p)).countP score := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : test p <;> cases k : score p <;> simp [h,k,ih] <;> omega

theorem forestCount_split {n} (G : Graph n) (l : List (Fin n)) (j : Nat) :
    forestCount (weakForests G) l j = forestCount (bForests G) l j +
      forestCount (extraForests G) l j := by
  exact filter_split _ _ _

theorem extra_size {n} (G : Graph n) (p : Parents n) (hp : p ∈ extraForests G) :
    size (parentEdge p) (List.finRange n) = n - (components G).length := by
  have h := (List.mem_filter.mp (List.mem_filter.mp hp).1).2
  simp only [weak,Bool.and_eq_true,beq_iff_eq] at h
  rw [parent_size,h.1]
end GDW

namespace GDW
open LabelOrders
def allExtra {n} (G : Graph n) (j : Int) : Nat :=
  ((extraForests G).map fun p => row (List.finRange n) (fun _ => true) (parentEdge p) j).sum

theorem parent_bound {n} (p : Parents n) (v : Fin n) :
    (List.finRange n).countP (LabelOrders.flip (parentEdge p) v) ≤ 1 := by
  rw [indegree_parent p _ (List.nodup_finRange n)]
  split <;> omega

/-- Unconditional theorem on the all-labelings sum of the graph-defined
difference family. Its order of summation is forests first. -/
theorem allExtra_unimodal {n} (G : Graph n) :
    SymmetricUnimodal (↑(n - (components G).length)) (allExtra G) := by
  let U := List.finRange n
  let rows := (extraForests G).map fun p => row U (fun _ => true) (parentEdge p)
  have h : ∀ b ∈ rows, SymmetricUnimodal (↑(n - (components G).length)) b := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    have hu : U.filter (fun _ => true) = U := List.filter_eq_self.mpr (by simp)
    have ht := forest_unimodal U (List.nodup_finRange n) (parentEdge p)
      (fun v _ => parent_bound p v) (fun _ => true)
    rw [hu,extra_size G p hp] at ht
    exact ht
  have ht := SymmetricUnimodal.sum rows h
  simp only [rows,List.map_map,Function.comp_def] at ht
  exact ht
end GDW

namespace GDW
open LabelOrders
def labelings (n : Nat) := orders (List.finRange n) (fun _ => true) n

theorem labelings_positive (n : Nat) : 0 < (labelings n).length := by
  have h : List.finRange n ∈ labelings n := (mem_orders ..).mpr
    ⟨List.length_finRange,List.nodup_finRange n,fun _ hx => ⟨hx,rfl⟩⟩
  exact List.length_pos_of_mem h

theorem extra_count_by_order {n} (G : Graph n) (j : Nat) :
    allExtra G j = ((labelings n).map fun l => forestCount (extraForests G) l j).sum := by
  have h : (List.finRange n).filter (fun _ => true) = List.finRange n :=
    List.filter_eq_self.mpr (by simp)
  simp only [allExtra,row,h,List.length_finRange,coeff]
  rw [incidence_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  apply List.countP_congr
  intro p _
  simp
  omega
end GDW
