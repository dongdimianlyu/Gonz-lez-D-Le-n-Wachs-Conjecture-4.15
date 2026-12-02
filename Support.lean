module
public import Definitions
@[expose] public section
namespace GDW

private theorem modify_mass {α : Type} (p : List (List α)) (a : α) (i : Nat)
    (hi : i < p.length) :
    ((p.modify i (a :: ·)).map List.length).sum = (p.map List.length).sum + 1 := by
  induction p generalizing i with
  | nil => simp at hi
  | cons b p ih =>
    cases i with
    | zero => simp [List.modify]; omega
    | succ i =>
      change b.length + ((p.modify i (a :: ·)).map List.length).sum = _
      simp only [List.map_cons, List.sum_cons]
      rw [ih i (by simpa using hi)]
      omega

theorem partition_mass {α : Type} {s : List α} {p : List (List α)}
    (hp : p ∈ partitions s) : (p.map List.length).sum = s.length := by
  induction s generalizing p with
  | nil => simp [partitions] at hp; subst p; rfl
  | cons a s ih =>
    simp only [partitions, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range] at hp
    obtain ⟨q, hq, h | ⟨i, hi, h⟩⟩ := hp
    · subst p
      simp [ih hq]
      omega
    · subst p
      rw [modify_mass q a i hi, ih hq]
      rfl

private theorem decorated_mass {n} (p : List (List (Fin n))) (q : WPartition n)
    (hq : q ∈ p.foldr (fun b tails => (List.range b.length).flatMap fun w =>
       tails.map ((b,w) :: ·)) [[]]) :
    (q.map Prod.snd).sum + q.length ≤ (p.map List.length).sum := by
  induction p generalizing q with
  | nil => simp at hq; subst q; exact Nat.le_refl 0
  | cons b p ih =>
    simp only [List.foldr_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hq
    obtain ⟨w, hw, rest, hr, rfl⟩ := hq
    have := ih rest hr
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem element_mass {n} (G : Graph n) (q : WPartition n) (hq : q ∈ elements G) :
    (q.map Prod.snd).sum + q.length ≤ n := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hq
  have := decorated_mass p q h
  rw [partition_mass (List.mem_filter.mp hp).1, List.length_finRange] at this
  exact this

theorem muCoeff_above {n} (G : Graph n) (j : Nat) (hj : n - (components G).length < j) :
    muCoeff G j = 0 := by
  unfold muCoeff
  dsimp only
  have he : ((elements G).filter fun p => p.length == (components G).length &&
      (p.map Prod.snd).sum == j) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have ⟨hp, h⟩ := List.mem_filter.mp hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have := element_mass G p hp
    omega
  rw [he]
  rfl

theorem choose_above (i j : Nat) (h : i < j) : choose i j = 0 := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [choose]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => simp [choose, ih j (by omega), ih (j+1) (by omega)]

private theorem sum_zero {α : Type} (l : List α) (f : α → Int)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem hCoeff_above {n} (G : Graph n) (j : Nat) (hj : n - (components G).length < j) :
    hCoeff G j = 0 := by
  unfold hCoeff
  apply sum_zero
  intro f _
  simp [choose_above _ j (by omega : n - (components G).length - f.length < j)]

theorem difference_above {n} (G : Graph n) (j : Nat) (hj : n - (components G).length < j) :
    difference G j = 0 := by simp [difference, muCoeff_above G j hj, hCoeff_above G j hj]

end GDW
