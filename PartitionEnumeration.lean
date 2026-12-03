module
public import Definitions
@[expose] public section
namespace GDW

private theorem modify_flatten_perm {α : Type} (a : α) (p : List (List α)) (i : Nat)
    (hi : i < p.length) :
    (p.modify i (a :: ·)).flatten.Perm (a :: p.flatten) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons b p ih =>
    cases i with
    | zero => exact List.Perm.refl _
    | succ i =>
      change (b ++ (p.modify i (a :: ·)).flatten).Perm (a :: (b ++ p.flatten))
      exact ((ih i (by simpa using hi)).append_left b).trans
        List.perm_middle

theorem partition_flatten_perm {α : Type} {s : List α} {p : List (List α)}
    (hp : p ∈ partitions s) : p.flatten.Perm s := by
  induction s generalizing p with
  | nil => simp [partitions] at hp; subst p; rfl
  | cons a s ih =>
    simp only [partitions,List.mem_flatMap,List.mem_cons,List.mem_map,List.mem_range] at hp
    obtain ⟨q,hq,h | ⟨i,hi,h⟩⟩ := hp
    · subst p
      exact (ih hq).cons a
    · subst p
      exact (modify_flatten_perm a q i hi).trans ((ih hq).cons a)

private theorem modify_nonempty {α : Type} (a : α) (p : List (List α)) (i : Nat)
    (hp : ∀ b ∈ p, b ≠ []) : ∀ b ∈ p.modify i (a :: ·), b ≠ [] := by
  induction p generalizing i with
  | nil => cases i <;> simp [List.modify,List.modifyTailIdx,List.modifyTailIdx.go]
  | cons c p ih =>
    cases i with
    | zero =>
      change ∀ b ∈ (a::c)::p, b ≠ []
      exact List.forall_mem_cons.mpr ⟨List.cons_ne_nil _ _,fun b hb => hp b (List.mem_cons_of_mem _ hb)⟩
    | succ i =>
      change ∀ b ∈ c::(p.modify i (a :: ·)), b ≠ []
      exact List.forall_mem_cons.mpr ⟨hp c (by simp),ih i (fun b hb => hp b (by simp [hb]))⟩

theorem partition_nonempty_blocks {α : Type} {s : List α} {p : List (List α)}
    (hp : p ∈ partitions s) : ∀ b ∈ p, b ≠ [] := by
  induction s generalizing p with
  | nil => simp [partitions] at hp; subst p; simp
  | cons a s ih =>
    simp only [partitions,List.mem_flatMap,List.mem_cons,List.mem_map,List.mem_range] at hp
    obtain ⟨q,hq,h | ⟨i,_,h⟩⟩ := hp
    · subst p
      simpa using ih hq
    · subst p
      exact modify_nonempty a q i (ih hq)

theorem partition_disjoint {α : Type} {s : List α} (hs : s.Nodup)
    {p : List (List α)} (hp : p ∈ partitions s) :
    p.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) := by
  have h := (partition_flatten_perm hp).symm.nodup hs
  rw [List.Nodup,List.pairwise_flatten] at h
  exact h.2.imp fun h x hx hy => h x hx x hy rfl

end GDW

namespace GDW
private theorem modify_block_sublist {α : Type} (a : α) (p : List (List α))
    (i : Nat) (s : List α) (h : ∀ b ∈ p, b.Sublist s) :
    ∀ b ∈ p.modify i (a :: ·), b.Sublist (a::s) := by
  induction p generalizing i with
  | nil => cases i <;> simp [List.modify,List.modifyTailIdx,List.modifyTailIdx.go]
  | cons c p ih =>
    cases i with
    | zero =>
      change ∀ b ∈ (a::c)::p, b.Sublist (a::s)
      exact List.forall_mem_cons.mpr ⟨(h c (by simp)).cons_cons a,
        fun b hb => (h b (List.mem_cons_of_mem _ hb)).cons a⟩
    | succ i =>
      change ∀ b ∈ c::(p.modify i (a :: ·)), b.Sublist (a::s)
      exact List.forall_mem_cons.mpr ⟨(h c (by simp)).cons a,
        ih i (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

theorem partition_block_sublist {α : Type} {s : List α} {p : List (List α)}
    (hp : p ∈ partitions s) : ∀ b ∈ p, b.Sublist s := by
  induction s generalizing p with
  | nil => simp [partitions] at hp; subst p; simp
  | cons a s ih =>
    simp only [partitions,List.mem_flatMap,List.mem_cons,List.mem_map,List.mem_range] at hp
    obtain ⟨q,hq,h | ⟨i,_,h⟩⟩ := hp
    · subst p
      exact List.forall_mem_cons.mpr ⟨(List.nil_sublist s).cons_cons a,
        fun b hb => (ih hq b hb).cons a⟩
    · subst p
      exact modify_block_sublist a q i s (ih hq)

theorem partition_covers {α : Type} {s : List α} {p : List (List α)}
    (hp : p ∈ partitions s) (x : α) (hx : x ∈ s) : ∃ b ∈ p, x ∈ b :=
  List.mem_flatten.mp ((partition_flatten_perm hp).mem_iff.mpr hx)

end GDW
