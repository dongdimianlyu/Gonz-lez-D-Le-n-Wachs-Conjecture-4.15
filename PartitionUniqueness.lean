module
public import PartitionEnumeration
@[expose] public section
namespace GDW

private def insertBlock {α : Type} (x : α) (p : List (List α)) : List (List (List α)) :=
  ([x] :: p) :: (List.range p.length).map fun i => p.modify i (x :: ·)

private def removeVertex {α : Type} [DecidableEq α] (x : α) (p : List (List α)) :=
  (p.map (fun b => b.filter (· != x))).filter (fun b => !b.isEmpty)

private theorem cleared_block {α : Type} [DecidableEq α] (x : α) (b : List α) (h : x ∉ b) :
    b.filter (· != x) = b :=
  List.filter_eq_self.mpr (fun _ hy => bne_iff_ne.mpr (fun hyx => h (hyx ▸ hy)))

private theorem remove_fixed {α : Type} [DecidableEq α] (x : α) (p : List (List α))
    (h : x ∉ p.flatten) (hn : ∀ b ∈ p, b ≠ []) : removeVertex x p = p := by
  have hm : p.map (fun b => b.filter (· != x)) = p := by
    calc
      _ = p.map id := List.map_congr_left (fun b hb => cleared_block x b
        (fun hx => h (List.mem_flatten.mpr ⟨b,hb,hx⟩)))
      _ = p := List.map_id _
  rw [removeVertex,hm]
  exact List.filter_eq_self.mpr (by simpa using hn)

private theorem remove_modified {α : Type} [DecidableEq α] (x : α) (p : List (List α))
    (h : x ∉ p.flatten) (hn : ∀ b ∈ p, b ≠ []) (i : Nat) (hi : i < p.length) :
    removeVertex x (p.modify i (x :: ·)) = p := by
  induction p generalizing i with
  | nil => simp at hi
  | cons b p ih =>
    have hb : x ∉ b := fun hx => h (by simp [hx])
    have hp : x ∉ p.flatten := fun hx => h (by simp [hx])
    have ht := fun b hb => hn b (List.mem_cons_of_mem _ hb)
    have hnb : b ≠ [] := hn b (by simp)
    cases i with
    | zero =>
      change removeVertex x ((x::b)::p) = b::p
      have hh := remove_fixed x p hp ht
      simp only [removeVertex,List.map_cons,List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true,ite_false,cleared_block x b hb, List.isEmpty_eq_false_iff.mpr hnb,
        Bool.not_false,ite_true]
      exact congrArg (b :: ·) hh
    | succ i =>
      change removeVertex x (b::(p.modify i (x :: ·))) = b::p
      have hh := ih hp ht i (by simpa using hi)
      simp only [removeVertex,List.map_cons,List.filter_cons,cleared_block x b hb,
        List.isEmpty_eq_false_iff.mpr hnb,Bool.not_false,ite_true]
      exact congrArg (b :: ·) hh

private theorem remove_inserted {α : Type} [DecidableEq α] (x : α) (p : List (List α))
    (h : x ∉ p.flatten) (hn : ∀ b ∈ p, b ≠ []) (q : List (List α))
    (hq : q ∈ insertBlock x p) : removeVertex x q = p := by
  simp only [insertBlock,List.mem_cons,List.mem_map,List.mem_range] at hq
  rcases hq with rfl | ⟨i,hi,rfl⟩
  · change removeVertex x ([x]::p) = p
    have hv := remove_fixed x p h hn
    simpa [removeVertex] using hv
  · exact remove_modified x p h hn i hi

private theorem modify_no_singleton {α : Type} [DecidableEq α] (x : α)
    (p : List (List α)) (h : x ∉ p.flatten) (hn : ∀ b ∈ p, b ≠ [])
    (i : Nat) (hi : i < p.length) : [x] ∉ p.modify i (x :: ·) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons b p ih =>
    have hb : x ∉ b := fun hx => h (by simp [hx])
    have hp : x ∉ p.flatten := fun hx => h (by simp [hx])
    have ht := fun b hb => hn b (List.mem_cons_of_mem _ hb)
    cases i with
    | zero =>
      change [x] ∉ (x::b)::p
      intro hx
      rcases List.mem_cons.mp hx with he | hm
      · exact hn b (by simp) ((List.cons.inj he).2.symm)
      · exact hp (List.mem_flatten.mpr ⟨[x],hm,by simp⟩)
    | succ i =>
      change [x] ∉ b :: (p.modify i (x :: ·))
      intro hx
      rcases List.mem_cons.mp hx with he | hm
      · exact hb (he ▸ List.mem_cons_self)
      · exact ih hp ht i (by simpa using hi) hm

private theorem modify_injective {α : Type} (x : α) (p : List (List α))
    (i j : Nat) (hi : i < p.length) (hj : j < p.length)
    (he : p.modify i (x :: ·) = p.modify j (x :: ·)) : i = j := by
  induction p generalizing i j with
  | nil => simp at hi
  | cons b p ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        change (x::b) :: p = b :: p.modify j (x :: ·) at he
        have hh := congrArg List.length (List.cons.inj he).1
        simp at hh
    | succ i =>
      cases j with
      | zero =>
        change b :: p.modify i (x :: ·) = (x::b) :: p at he
        have hh := congrArg List.length (List.cons.inj he).1
        simp at hh
      | succ j =>
        change b :: p.modify i (x :: ·) = b :: p.modify j (x :: ·) at he
        exact congrArg Nat.succ (ih i j (by simpa using hi) (by simpa using hj) (List.cons.inj he).2)

private theorem insertBlock_nodup {α : Type} [DecidableEq α] (x : α)
    (p : List (List α)) (h : x ∉ p.flatten) (hn : ∀ b ∈ p, b ≠ []) :
    (insertBlock x p).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    exact modify_no_singleton x p h hn i (List.mem_range.mp hi)
      (he.symm ▸ List.mem_cons_self)
  · apply List.pairwise_map.mpr
    apply (List.nodup_range (n := p.length)).imp_of_mem
    intro i j hi hj hn' he
    exact hn' (modify_injective x p i j (List.mem_range.mp hi) (List.mem_range.mp hj) he)

theorem partitions_nodup {α : Type} [DecidableEq α] (s : List α) (hs : s.Nodup) :
    (partitions s).Nodup := by
  induction s with
  | nil => simp [partitions]
  | cons x s ih =>
    have ⟨hx,ht⟩ := List.nodup_cons.mp hs
    have hnot (p : List (List α)) (hp : p ∈ partitions s) : x ∉ p.flatten :=
      fun h => hx ((partition_flatten_perm hp).mem_iff.mp h)
    change ((partitions s).flatMap (insertBlock x)).Nodup
    apply List.pairwise_flatMap.mpr
    refine ⟨fun p hp => insertBlock_nodup x p (hnot p hp) (partition_nonempty_blocks hp),?_⟩
    apply (ih ht).imp_of_mem
    intro p q hp hq hn a ha b hb e
    have h₁ := remove_inserted x p (hnot p hp) (partition_nonempty_blocks hp) a ha
    have h₂ := remove_inserted x q (hnot q hq) (partition_nonempty_blocks hq) b hb
    exact hn (h₁.symm.trans ((congrArg (removeVertex x) e).trans h₂))

end GDW

namespace GDW
private theorem modify_anchors {α : Type} (x : α) (p : List (List α)) (i : Nat)
    (hn : ∀ b ∈ p, b ≠ []) :
    (p.modify i (x :: ·)).map List.getLast? = p.map List.getLast? := by
  induction p generalizing i with
  | nil => cases i <;> rfl
  | cons b p ih =>
    cases i with
    | zero =>
      change ((x::b).getLast? :: p.map List.getLast?) = b.getLast? :: p.map List.getLast?
      have hb := hn b (by simp)
      cases b <;> simp_all
    | succ i =>
      change b.getLast? :: (p.modify i (x :: ·)).map List.getLast? = _
      rw [ih i (fun _ hc => hn _ (List.mem_cons_of_mem _ hc))]
      rfl

private theorem anchors_sublist {α : Type} {s : List α} {p : List (List α)}
    (hp : p ∈ partitions s) : (p.map List.getLast?).Sublist (s.map some) := by
  induction s generalizing p with
  | nil => simp [partitions] at hp; subst p; exact List.Sublist.slnil
  | cons x xs ih =>
    simp only [partitions,List.mem_flatMap,List.mem_cons,List.mem_map,List.mem_range] at hp
    obtain ⟨q,hq,h | ⟨i,_,h⟩⟩ := hp
    · subst p
      exact (ih hq).cons_cons (some x)
    · subst p
      rw [modify_anchors x q i (partition_nonempty_blocks hq)]
      exact (ih hq).cons (some x)

private theorem perm_eq_of_unique_keys {α β : Type} (p q : List α) (f : α → β)
    (hp : (p.map f).Nodup) (he : p.map f = q.map f) (h : p.Perm q) : p = q := by
  induction p generalizing q with
  | nil => exact h.nil_eq
  | cons a p ih =>
    cases q with
    | nil => simp at he
    | cons b q =>
      obtain ⟨hab,ht⟩ := List.cons.inj he
      have hm : b ∈ a :: p := h.mem_iff.mpr (by simp)
      have hba : b = a := by
        rcases List.mem_cons.mp hm with hh | hh
        · exact hh
        · exact False.elim ((List.nodup_cons.mp hp).1 (List.mem_map.mpr ⟨b,hh,hab.symm⟩))
      subst b
      rw [ih q (List.nodup_cons.mp hp).2 ht h.cons_inv]

/-- The partition encoding orders the blocks by their last vertices.
Thus permuting an enumerated partition's blocks cannot produce a second
enumerated partition of the same vertex list. -/
theorem partitions_eq_of_perm {α : Type} [DecidableEq α] {s : List α} (hs : s.Nodup)
    {p q : List (List α)} (hp : p ∈ partitions s) (hq : q ∈ partitions s)
    (h : p.Perm q) : p = q := by
  have hd : (s.map some).Nodup := by
    apply List.pairwise_map.mpr
    exact hs.imp fun hn he => hn (Option.some.inj he)
  have h₁ := anchors_sublist hp
  have h₂ := anchors_sublist hq
  exact perm_eq_of_unique_keys p q List.getLast? (h₁.nodup hd)
    (eq_of_sublist_ext hd h₁ h₂ fun _ => (h.map List.getLast?).mem_iff) h
end GDW
