module
public import Averaging
@[expose] public section
namespace GDW.LabelOrders

def parentEdge {α : Type} [DecidableEq α] (p : α → α) (x y : α) :=
  x != y && p y == x

theorem indegree_parent {α : Type} [DecidableEq α] (p : α → α) (U : List α)
    (hu : U.Nodup) (v : α) :
    U.countP (flip (parentEdge p) v) = if p v ∈ U ∧ p v ≠ v then 1 else 0 := by
  induction U with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,ih (List.nodup_cons.mp hu).2]
    have := (List.nodup_cons.mp hu).1
    by_cases h : p v = x <;> by_cases g : x = v <;>
      simp_all [flip,parentEdge]

/-- Count directed edges either as comparable pairs in the order or by target. -/
theorem size_indegree {α : Type} (e : α → α → Bool) (he : ∀ x, e x x = false)
    (U : List α) : size e U = (U.map fun y => U.countP (flip e y)).sum := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    have split (l : List α) :
        (l.map fun y => (x::xs).countP (flip e y)).sum =
        (l.map fun y => xs.countP (flip e y)).sum + l.countP (e x) := by
      induction l with
      | nil => rfl
      | cons y ys ih' =>
        simp only [List.map_cons,List.sum_cons,ih']
        cases h : e x y <;> simp [flip,h] <;> omega
    simp only [List.map_cons,List.sum_cons,split,← ih]
    simp only [size,countEdges,List.countP_cons]
    simp [flip,he x]
    omega

theorem parent_size {n} (p : Fin n → Fin n) :
    size (parentEdge p) (List.finRange n) = n - (List.finRange n).countP (fun x => p x == x) := by
  let U := List.finRange n
  have hi (v : Fin n) : U.countP (flip (parentEdge p) v) = if p v = v then 0 else 1 := by
    rw [indegree_parent p U (List.nodup_finRange n)]
    simp [U]
  have hs (l : List (Fin n)) :
      (l.map fun y => U.countP (flip (parentEdge p) y)).sum +
        l.countP (fun x => p x == x) = l.length := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.countP_cons,List.length_cons,hi x]
      by_cases h : p x = x <;> simp [h] <;> omega
  rw [size_indegree _ (by simp [parentEdge])]
  have := hs U
  dsimp [U] at this
  rw [List.length_finRange] at this
  omega
end GDW.LabelOrders
