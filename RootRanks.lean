module
public import LabelOrders
@[expose] public section
namespace GDW

/-- Number of roots strictly smaller than the mark, by scanning the roots
in increasing label order. -/
def markedRank {α : Type} [DecidableEq α] (r : α) : List α → Nat
  | [] => 0
  | x::xs => if x = r then 0 else 1 + markedRank r xs

theorem markedRank_lt {α : Type} [DecidableEq α] (xs : List α) (r : α)
    (hr : r ∈ xs) : markedRank r xs < xs.length := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · simp [markedRank]
    · by_cases he : x = r
      · simp [markedRank,he]
      · have := ih h
        simp only [markedRank,he,ite_false,List.length_cons]
        omega

/-- Each allowed excess weight chooses exactly one marked root. -/
theorem exists_unique_mark {α : Type} [DecidableEq α] (xs : List α) (hd : xs.Nodup)
    (j : Nat) (hj : j < xs.length) :
    ∃ r ∈ xs, markedRank r xs = j ∧ ∀ t ∈ xs, markedRank t xs = j → t = r := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨hnx,hnd⟩ := List.nodup_cons.mp hd
    cases j with
    | zero =>
      refine ⟨x,List.mem_cons_self,by simp [markedRank],?_⟩
      intro y hy hyj
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · have hn : x ≠ y := fun e => hnx (e.symm ▸ hy)
        simp [markedRank,hn] at hyj
    | succ j =>
      obtain ⟨r,hr,hjr,huniq⟩ := ih hnd j (by simpa using hj)
      have hn : x ≠ r := fun e => hnx (e.symm ▸ hr)
      refine ⟨r,List.mem_cons_of_mem _ hr,by simp [markedRank,hn,hjr,Nat.add_comm],?_⟩
      intro t ht hjt
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [markedRank] at hjt
      · have hnt : x ≠ t := fun e => hnx (e.symm ▸ ht)
        apply huniq t ht
        simp only [markedRank,hnt,ite_false] at hjt
        omega

/-- Adding a new external root before the mark advances its rank by one. -/
theorem markedRank_insert_before {α : Type} [DecidableEq α] (a b : List α)
    (r v : α) (hr : r ∈ b) (ha : r ∉ a) (hv : v ≠ r) :
    markedRank r (a ++ v :: b) = markedRank r (a ++ b) + 1 := by
  induction a with
  | nil => simp [markedRank,hv,Nat.add_comm]
  | cons x a ih =>
    have hn : r ≠ x := fun h => ha (List.mem_cons.mpr (.inl h))
    have hm : r ∉ a := fun h => ha (List.mem_cons_of_mem _ h)
    simp only [List.cons_append,markedRank,Ne.symm hn,ite_false,ih hm]
    omega

/-- Adding an external root after the mark leaves its rank unchanged. -/
theorem markedRank_insert_after {α : Type} [DecidableEq α] (a b : List α)
    (r v : α) (hr : r ∈ a) :
    markedRank r (a ++ v :: b) = markedRank r (a ++ b) := by
  induction a with
  | nil => simp at hr
  | cons x a ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [markedRank]
    · by_cases h : x = r
      · simp [markedRank,h]
      · simp [markedRank,h,ih hr]

end GDW
