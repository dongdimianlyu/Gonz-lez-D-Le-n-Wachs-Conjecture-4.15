module
public import GraphForests
@[expose] public section
namespace GDW

private def assignments {α : Type} [DecidableEq α] (U : List α) :
    List α → List (α → α)
  | [] => [id]
  | x::xs => (assignments U xs).flatMap fun p =>
      U.map fun v y => if x = y then v else p y

private theorem untouched {α : Type} [DecidableEq α] {U xs : List α}
    {p : α → α} (hp : p ∈ assignments U xs) (y : α) (hy : y ∉ xs) : p y = y := by
  induction xs generalizing p with
  | nil => simp [assignments] at hp; subst p; rfl
  | cons x xs ih =>
    simp only [assignments,List.mem_flatMap,List.mem_map] at hp
    obtain ⟨q,hq,v,_,rfl⟩ := hp
    have hn : x ≠ y := fun e => hy (List.mem_cons.mpr (.inl e.symm))
    simp only [hn,ite_false]
    exact ih hq (fun h => hy (List.mem_cons_of_mem _ h))

private theorem assignments_complete {α : Type} [DecidableEq α] (U xs : List α)
    (p : α → α) (h : ∀ x ∈ xs, p x ∈ U) (h' : ∀ x ∉ xs, p x = x) :
    p ∈ assignments U xs := by
  induction xs generalizing p with
  | nil =>
    have he : p = id := funext (fun x => h' x (by simp))
    simp [assignments,he]
  | cons x xs ih =>
    let q : α → α := fun y => if y = x ∧ y ∉ xs then y else p y
    classical
    have hq : q ∈ assignments U xs := ih q (by
      intro y hy
      simp [q,hy,h y (List.mem_cons_of_mem _ hy)]) (by
      intro y hy
      by_cases he : y = x
      · subst y; simp [q,hy]
      · simp [q,he,h' y (by simp [he,hy])])
    refine List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨p x,h x (by simp),?_⟩⟩
    funext y
    by_cases he : x = y
    · simp [he]
    · have hn : y ≠ x := Ne.symm he
      simp [he,q,hn]

private theorem assignments_nodup {α : Type} [DecidableEq α] (U xs : List α)
    (hu : U.Nodup) (hx : xs.Nodup) : (assignments U xs).Nodup := by
  induction xs with
  | nil => simp [assignments]
  | cons x xs ih =>
    have ⟨hnot,hrest⟩ := List.nodup_cons.mp hx
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      apply List.pairwise_map.mpr
      exact hu.imp (fun h e => h (by simpa using congrFun e x))
    · apply (ih hrest).imp_of_mem
      intro p q hp hq hne a ha b hb e
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
      apply hne
      funext y
      by_cases he : x = y
      · subst y
        rw [untouched hp x hnot,untouched hq x hnot]
      · simpa [he] using congrFun e y

private theorem assignments_foldr {α : Type} [DecidableEq α] (U xs : List α) :
    xs.foldr (fun x ps => ps.flatMap fun p => U.map fun v y => if x = y then v else p y)
      [id] = assignments U xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [assignments,ih]

theorem allParents_complete {n} (p : Parents n) : p ∈ allParents n := by
  rw [allParents,assignments_foldr]
  exact assignments_complete _ _ p (by simp) (by simp)

theorem allParents_nodup (n : Nat) : (allParents n).Nodup := by
  rw [allParents,assignments_foldr]
  exact assignments_nodup _ _ (List.nodup_finRange n) (List.nodup_finRange n)

end GDW
