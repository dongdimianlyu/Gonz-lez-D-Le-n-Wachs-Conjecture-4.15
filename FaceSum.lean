module
public import Support
public import GraphForests
@[expose] public section
namespace GDW

def faceTerm (i j : Nat) := (choose i j : Int) * (-1 : Int)^(i-j)

theorem faceTerm_step (i j : Nat) :
    faceTerm i (j+1) + faceTerm (i+1) (j+1) = faceTerm i j := by
  unfold faceTerm
  rw [choose,Int.natCast_add,Int.add_mul,show i+1-(j+1) = i-j by omega]
  by_cases h : i ≤ j
  · simp [choose_above i (j+1) (by omega)]
  · rw [show i-j = (i-(j+1))+1 by omega,Int.pow_succ]
    simp [Int.mul_neg]
    omega

theorem faceTerm_zero (i : Nat) :
    faceTerm i 0 + faceTerm (i+1) 0 = 0 := by simp [faceTerm,choose,Int.pow_succ]; omega

private theorem merge_sum {α : Type} (l : List α) (f g : α → Int) :
    (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons]; omega

/-- Sum the face terms over all possible subsets of a vertex's descending
edges. Their dimensions are the sizes of the chosen subsets. -/
theorem descending_face_sum {α : Type} (edges : List α) (j : Nat) :
    ((subsets edges).map fun s => faceTerm s.length j).sum =
      if edges.length = j then 1 else 0 := by
  induction edges generalizing j with
  | nil => cases j <;> simp [subsets,faceTerm,choose]
  | cons x xs ih =>
    simp only [subsets,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.length_cons]
    rw [merge_sum]
    cases j with
    | zero =>
      simp only [faceTerm_zero]
      have hz (l : List (List α)) : (l.map (fun _ => (0 : Int))).sum = 0 := by
        induction l <;> simp_all
      simp [hz]
    | succ j => simp [faceTerm_step,ih]

end GDW

namespace GDW

def dimensions {n} (G : Graph n) : List Nat :=
  let cs := components G
  let tubes := (subsets (List.finRange n)).filter fun s => connected G s && !cs.contains s
  let compatible := fun (a b : List (Fin n)) =>
    a.all b.contains || b.all a.contains ||
    (a.all fun x => b.all fun y => x != y && !G.edge x y)
  let families := (subsets tubes).filter fun f => f.all fun a => f.all (compatible a)
  families.map fun f => n - cs.length - f.length

theorem hCoeff_dimensions {n} (G : Graph n) (j : Nat) :
    hCoeff G j = ((dimensions G).map fun i => faceTerm i j).sum := by
  simp only [hCoeff,dimensions,List.map_map,Function.comp_def,faceTerm]

open LabelOrders
def descentDimensions {n} (ps : List (Parents n)) (l : List (Fin n)) :=
  ps.flatMap fun p =>
    (subsets (List.range (countEdges (parentEdge p) l))).map List.length

theorem descentDimensions_coeff {n} (ps : List (Parents n)) (l : List (Fin n)) (j : Nat) :
    ((descentDimensions ps l).map fun i => faceTerm i j).sum = (forestCount ps l j : Int) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [descentDimensions,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,descending_face_sum,List.length_range]
    change (if countEdges (parentEdge p) l = j then 1 else 0) +
      ((descentDimensions ps l).map fun i => faceTerm i j).sum = _
    rw [ih]
    simp only [forestCount,List.countP_cons,beq_iff_eq]
    split <;> omega

theorem sum_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem of_dimension_bijection {n} (G : Graph n) (l : List (Fin n))
    (h : (dimensions G).Perm (descentDimensions (bForests G) l)) (j : Nat) :
    hCoeff G j = (forestCount (bForests G) l j : Int) := by
  rw [hCoeff_dimensions,← descentDimensions_coeff]
  exact sum_perm (h.map (fun i => faceTerm i j))

end GDW
