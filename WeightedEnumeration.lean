module
public import PartitionUniqueness
public import WeightedInversion
public import LabelOrders
@[expose] public section
namespace GDW

private def decorate {n} : List (List (Fin n)) → List (WPartition n)
  | [] => [[]]
  | b::bs => (List.range b.length).flatMap fun w => (decorate bs).map ((b,w) :: ·)

private theorem decorate_foldr {n} (p : List (List (Fin n))) :
    p.foldr (fun b tails => (List.range b.length).flatMap fun w =>
        tails.map ((b,w) :: ·)) [[]] = decorate p := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp [decorate,ih]

private theorem mem_decorate {n} (q : WPartition n) (p : List (List (Fin n))) :
    q ∈ decorate p ↔ q.map Prod.fst = p ∧ ∀ x ∈ q, x.2 < x.1.length := by
  induction p generalizing q with
  | nil => cases q <;> simp [decorate]
  | cons b bs ih =>
    cases q with
    | nil => simp [decorate]
    | cons x qs =>
      obtain ⟨c,v⟩ := x
      simp only [decorate,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        Prod.mk.injEq,List.map_cons, List.forall_mem_cons]
      constructor
      · rintro ⟨w,hw,t,ht,⟨rfl,rfl⟩,rfl⟩
        obtain ⟨h₁,h₂⟩ := (ih t).mp ht
        exact ⟨⟨rfl,h₁⟩,hw,h₂⟩
      · rintro ⟨⟨rfl,h₁⟩,hw,h₂⟩
        exact ⟨v,hw,qs,(ih qs).mpr ⟨h₁,h₂⟩,⟨rfl,rfl⟩,rfl⟩

private theorem decorate_nodup {n} (p : List (List (Fin n))) : (decorate p).Nodup := by
  induction p with
  | nil => simp [decorate]
  | cons b bs ih =>
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,(List.nodup_range (n := b.length)).imp ?_⟩
    · intro _ _
      exact List.pairwise_map.mpr (ih.imp (fun hn h => hn (List.cons.inj h).2))
    · intro v w hn a ha c hc he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      exact hn (congrArg Prod.snd (List.cons.inj he).1)

theorem mem_elements_iff {n} (G : Graph n) (q : WPartition n) :
    q ∈ elements G ↔
      q.map Prod.fst ∈ (partitions (List.finRange n)).filter (fun p => p.all (connected G)) ∧
        ∀ x ∈ q, x.2 < x.1.length := by
  simp only [elements,List.mem_flatMap,decorate_foldr,mem_decorate]
  constructor
  · rintro ⟨p,hp,rfl,hq⟩
    exact ⟨hp,hq⟩
  · intro h
    exact ⟨_,h.1,rfl,h.2⟩

theorem elements_nodup {n} (G : Graph n) : (elements G).Nodup := by
  simp only [elements,decorate_foldr]
  apply List.pairwise_flatMap.mpr
  refine ⟨fun b _ => decorate_nodup b,
    ((partitions_nodup _ (List.nodup_finRange n)).filter _).imp ?_⟩
  intro a b hn p hp q hq he
  subst q
  exact hn (((mem_decorate _ _).mp hp).1.symm.trans ((mem_decorate _ _).mp hq).1)

end GDW

namespace GDW
def lowerBlocks {n} (q : WPartition n) (b : List (Fin n)) :=
  q.filter fun (a,_) => a.all b.contains

private theorem weighted_block_sublist {n} (G : Graph n) {q : WPartition n}
    (hq : q ∈ elements G) (a : List (Fin n) × Nat) (ha : a ∈ q) :
    a.1.Sublist (List.finRange n) ∧ a.1 ≠ [] := by
  have h : a.1 ∈ q.map Prod.fst := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hq' := (List.mem_filter.mp ((mem_elements_iff G q).mp hq).1).1
  exact ⟨partition_block_sublist hq' _ h, partition_nonempty_blocks hq' _ h⟩

private theorem flatten_sublist {α : Type} {a b : List (List α)} (h : a.Sublist b) :
    a.flatten.Sublist b.flatten := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons x h ih => exact ih.trans (List.sublist_append_right x _)
  | cons_cons x h ih => exact ih.append_left x

private theorem lower_cover_perm {n} (G : Graph n) (q : WPartition n) (hq : q ∈ elements G)
    (b : List (Fin n)) (hb : b.Nodup)
    (hm : (((lowerBlocks q b).map Prod.fst).map List.length).sum = b.length) :
    ((lowerBlocks q b).map Prod.fst).flatten.Perm b := by
  have hq' := (List.mem_filter.mp ((mem_elements_iff G q).mp hq).1).1
  have hfull := (partition_flatten_perm hq').symm.nodup (List.nodup_finRange n)
  have hsub : ((lowerBlocks q b).map Prod.fst).flatten.Sublist (q.map Prod.fst).flatten :=
    flatten_sublist ((List.filter_sublist (l := q)).map Prod.fst)
  have hnd := hsub.nodup hfull
  have hs : ((lowerBlocks q b).map Prod.fst).flatten ⊆ b := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨a,ha,he⟩ := List.mem_map.mp ha
    have htest := (List.mem_filter.mp ha).2
    exact List.contains_iff_mem.mp (List.all_eq_true.mp htest _ (he.symm ▸ hx))
  have hl : ((lowerBlocks q b).map Prod.fst).flatten.length = b.length := by
    rwa [List.length_flatten]
  exact LabelOrders.perm_of_full hnd hb hs hl

/-- The order test uses the actual cover of each upper block and its exact
excess-weight window, even when the upper partition has several blocks. -/
theorem below_iff_local_cover {n} (G : Graph n) (q p : WPartition n)
    (hq : q ∈ elements G) (hp : p ∈ elements G) :
    below q p = true ↔ ∀ b ∈ p,
      (((lowerBlocks q b.1).map Prod.fst).flatten.Perm b.1) ∧
      ((lowerBlocks q b.1).map Prod.snd).sum ≤ b.2 ∧
      b.2 < ((lowerBlocks q b.1).map Prod.snd).sum + (lowerBlocks q b.1).length := by
  unfold below
  simp only [List.all_eq_true]
  constructor
  · intro h b hb
    obtain ⟨a,w⟩ := b
    have hh := h (a,w) hb
    change (decide (((lowerBlocks q a).map fun z => z.1.length).sum =
        a.length) && decide (((lowerBlocks q a).map Prod.snd).sum ≤ w) &&
        decide (w < ((lowerBlocks q a).map Prod.snd).sum + (lowerBlocks q a).length)) = true at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨ha,_⟩ := weighted_block_sublist G hp _ hb
    exact ⟨lower_cover_perm G q hq a (ha.nodup (List.nodup_finRange n)) (by
      simpa only [List.map_map,Function.comp_def] using hh.1.1),hh.1.2,hh.2⟩
  · intro h b hb
    obtain ⟨a,w⟩ := b
    obtain ⟨hcov,hlo,hhi⟩ := h (a,w) hb
    have hlen := hcov.length_eq
    rw [List.length_flatten,List.map_map] at hlen
    change (((lowerBlocks q a).map fun z => z.1.length).sum == a.length &&
        decide (((lowerBlocks q a).map Prod.snd).sum ≤ w) &&
        decide (w < ((lowerBlocks q a).map Prod.snd).sum + (lowerBlocks q a).length)) = true
    simp [hlen,hlo,hhi,Function.comp_def] at *

end GDW

namespace GDW
private theorem weighted_flatten_perm {n} (G : Graph n) (p : WPartition n) (hp : p ∈ elements G) :
    (p.map Prod.fst).flatten.Perm (List.finRange n) :=
  partition_flatten_perm (List.mem_filter.mp ((mem_elements_iff G p).mp hp).1).1

private theorem only_block_of_vertex {α β : Type} (p : List (List α × β))
    (h : (p.map Prod.fst).flatten.Nodup) {a b : List α × β} (ha : a ∈ p) (hb : b ∈ p)
    (x : α) (hxa : x ∈ a.1) (hxb : x ∈ b.1) : a = b := by
  induction p with
  | nil => simp at ha
  | cons c p ih =>
    simp only [List.map_cons,List.flatten_cons,List.nodup_append] at h
    rcases List.mem_cons.mp ha with h₁ | h₁
    · rcases List.mem_cons.mp hb with h₂ | h₂
      · exact h₁.trans h₂.symm
      · exact False.elim ((h.2.2 x (h₁ ▸ hxa) x
          (List.mem_flatten.mpr ⟨b.1,List.mem_map.mpr ⟨b,h₂,rfl⟩,hxb⟩)) rfl)
    · rcases List.mem_cons.mp hb with h₂ | h₂
      · exact False.elim ((h.2.2 x (h₂ ▸ hxb) x
          (List.mem_flatten.mpr ⟨a.1,List.mem_map.mpr ⟨a,h₁,rfl⟩,hxa⟩)) rfl)
      · exact ih h.2.1 h₁ h₂

theorem below_assigns_lower_block {n} (G : Graph n) (q p : WPartition n)
    (hq : q ∈ elements G) (hp : p ∈ elements G) (h : below q p = true)
    (a : List (Fin n) × Nat) (ha : a ∈ q) :
    ∃ b ∈ p, a ∈ lowerBlocks q b.1 ∧
      ∀ c ∈ p, a ∈ lowerBlocks q c.1 → c = b := by
  have ⟨_,hne⟩ := weighted_block_sublist G hq _ ha
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hxall : x ∈ (p.map Prod.fst).flatten := (weighted_flatten_perm G p hp).mem_iff.mpr (by simp)
  obtain ⟨b,hb,hxb⟩ := List.mem_flatten.mp hxall
  obtain ⟨b',hb',he⟩ := List.mem_map.mp hb
  subst b
  have hloc := ((below_iff_local_cover G q p hq hp).mp h b' hb').1
  obtain ⟨a',ha',hxa'⟩ := List.mem_flatten.mp (hloc.mem_iff.mpr hxb)
  obtain ⟨a'',ha'',he⟩ := List.mem_map.mp ha'
  subst a'
  have hnq := (weighted_flatten_perm G q hq).symm.nodup (List.nodup_finRange n)
  have he := only_block_of_vertex q hnq ha (List.mem_filter.mp ha'').1 x hx hxa'
  subst a''
  refine ⟨b',hb',ha'',?_⟩
  intro c hc hac
  have hxc := List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp hac).2 x hx)
  exact only_block_of_vertex p ((weighted_flatten_perm G p hp).symm.nodup (List.nodup_finRange n))
    hc hb' x hxc hxb

private theorem below_assignment {n} (G : Graph n) (q p : WPartition n)
    (hq : q ∈ elements G) (hp : p ∈ elements G) (h : below q p = true) :
    ∃ f : (List (Fin n) × Nat) → (List (Fin n) × Nat),
      (∀ a ∈ q, f a ∈ p ∧ a ∈ lowerBlocks q (f a).1) ∧ p ⊆ q.map f := by
  classical
  let f a := if ha : a ∈ q then Classical.choose (below_assigns_lower_block G q p hq hp h a ha)
    else ([],0)
  have hf (a : List (Fin n) × Nat) (ha : a ∈ q) :
      f a ∈ p ∧ a ∈ lowerBlocks q (f a).1 := by
    have hh := Classical.choose_spec (below_assigns_lower_block G q p hq hp h a ha)
    simpa only [f,dite_eq_left ha] using And.intro hh.1 hh.2.1
  refine ⟨f,hf,?_⟩
  intro b hb
  have ⟨_,hne⟩ := weighted_block_sublist G hp _ hb
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hc := ((below_iff_local_cover G q p hq hp).mp h b hb).1
  obtain ⟨a,ha,hxa⟩ := List.mem_flatten.mp (hc.mem_iff.mpr hx)
  obtain ⟨a',ha',he⟩ := List.mem_map.mp ha
  subst a
  have hqa := (List.mem_filter.mp ha').1
  have hxf := List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp (hf a' hqa).2).2 _ hxa)
  exact List.mem_map.mpr ⟨a',hqa,only_block_of_vertex p
    ((weighted_flatten_perm G p hp).symm.nodup (List.nodup_finRange n)) (hf a' hqa).1 hb x hxf hx⟩

private theorem weighted_list_nodup {n} (G : Graph n) (q : WPartition n) (hq : q ∈ elements G) :
    q.Nodup := by
  have hf := (weighted_flatten_perm G q hq).symm.nodup (List.nodup_finRange n)
  rw [List.Nodup,List.pairwise_flatten,List.pairwise_map] at hf
  apply hf.2.imp_of_mem
  intro a b ha _ hn he
  subst b
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (weighted_block_sublist G hq a ha).2
  exact hn x hx x hx rfl

theorem below_length {n} (G : Graph n) (q p : WPartition n) (hq : q ∈ elements G)
    (hp : p ∈ elements G) (h : below q p = true) : p.length ≤ q.length := by
  obtain ⟨f,_,hs⟩ := below_assignment G q p hq hp h
  simpa only [List.length_map] using (weighted_list_nodup G p hp).length_le_of_subset hs
end GDW

namespace GDW
/-- Comparability at equal block counts forces identical weights and blocks. -/
theorem below_eq_of_length {n} (G : Graph n) (q p : WPartition n)
    (hq : q ∈ elements G) (hp : p ∈ elements G) (h : below q p = true)
    (hlen : q.length = p.length) : q = p := by
  obtain ⟨f,hf,hs⟩ := below_assignment G q p hq hp h
  have hfperm : (q.map f).Perm p :=
    (exact_cover_perm _ _ (weighted_list_nodup G p hp) hs (by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact (hf a ha).1) (by simpa using hlen.symm)).symm
  have he (a : List (Fin n) × Nat) (ha : a ∈ q) : f a = a := by
    have hfa := hf a ha
    have hl : lowerBlocks q (f a).1 = [a] := by
      apply List.Perm.eq_singleton
      apply (List.perm_ext_iff_of_nodup ((weighted_list_nodup G q hq).filter _) (by simp)).mpr
      intro c
      simp only [List.mem_singleton]
      refine ⟨fun hc => ?_,fun hh => hh.symm ▸ hfa.2⟩
      have hqc : c ∈ q := (List.mem_filter.mp hc).1
      have ⟨b,hb,_,hu⟩ := below_assigns_lower_block G q p hq hp h c hqc
      have hcfa := (hu (f c) (hf c hqc).1 (hf c hqc).2).trans (hu (f a) hfa.1 hc).symm
      exact equal_from_image_nodup f q (hfperm.symm.nodup (weighted_list_nodup G p hp))
        c a hqc ha hcfa
    obtain ⟨hblocks,hlo,hhi⟩ := (below_iff_local_cover G q p hq hp).mp h (f a) hfa.1
    rw [hl] at hblocks hlo hhi
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,Nat.zero_add] at *
    have hfst := eq_of_sublist_ext (List.nodup_finRange n)
      (weighted_block_sublist G hp _ hfa.1).1 (weighted_block_sublist G hq _ ha).1
      (fun _ => hblocks.symm.mem_iff)
    exact Prod.ext hfst (by omega)
  have hmap : q.map f = q := (List.map_congr_left (g := id) he).trans (List.map_id _)
  rw [hmap] at hfperm
  have hb := partitions_eq_of_perm (List.nodup_finRange n)
    (List.mem_filter.mp ((mem_elements_iff G q).mp hq).1).1
    (List.mem_filter.mp ((mem_elements_iff G p).mp hp).1).1 (hfperm.map Prod.fst)
  have hkeys : (q.map Prod.fst).Nodup := by
    have hh := (weighted_flatten_perm G q hq).symm.nodup (List.nodup_finRange n)
    rw [List.Nodup,List.pairwise_flatten,List.pairwise_map] at hh
    apply List.pairwise_map.mpr
    apply hh.2.imp_of_mem
    intro a b ha _ hn he
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (weighted_block_sublist G hq a ha).2
    exact hn x hx x (he ▸ hx) rfl
  exact perm_eq_of_unique_keys q p Prod.fst hkeys hb hfperm

end GDW

namespace GDW
theorem below_refl {n} (G : Graph n) (q : WPartition n) (hq : q ∈ elements G) :
    below q q = true := by
  apply (below_iff_local_cover G q q hq hq).mpr
  intro a ha
  have hqa : a ∈ lowerBlocks q a.1 := List.mem_filter.mpr ⟨ha,by simp [List.all_eq_true]⟩
  have hs : lowerBlocks q a.1 = [a] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup ((weighted_list_nodup G q hq).filter _) (by simp)).mpr
    intro b
    simp only [List.mem_singleton]
    refine ⟨fun hb => ?_,fun h => h.symm ▸ hqa⟩
    obtain ⟨hbq,hsub⟩ := List.mem_filter.mp hb
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (weighted_block_sublist G hq b hbq).2
    have hxa := List.contains_iff_mem.mp (List.all_eq_true.mp hsub _ hx)
    exact only_block_of_vertex q ((weighted_flatten_perm G q hq).symm.nodup (List.nodup_finRange n))
      hbq ha x hx hxa
  simp [hs]

private theorem sum_filter_split {α : Type} (l : List α) (keep split : α → Bool) (f : α → Int) :
    ((l.filter keep).map f).sum = ((l.filter (fun x => keep x && split x)).map f).sum +
      ((l.filter (fun x => keep x && !split x)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hk : keep a <;> cases hs : split a <;> simp [hk,hs,ih] <;> omega

/-- Closed lower-interval cancellation is precisely what inversion needs. -/
theorem identify_mobius_closed {n} (G : Graph n) (f : WPartition n → Int)
    (bottom : ∀ p ∈ elements G, p.length = n → f p = 1)
    (cancel : ∀ p ∈ elements G, p.length < n →
      (((elements G).filter (fun q => below q p)).map f).sum = 0)
    (p : WPartition n) (hp : p ∈ elements G) :
    mobius (elements G) n p = f p := by
  apply identify_mobius G f bottom _ p hp
  intro b hb hbl
  have hc := cancel b hb hbl
  classical
  rw [sum_filter_split (elements G) (fun q => below q b) (fun q => decide (q = b)) f] at hc
  have hf : ((elements G).filter (fun q => below q b && decide (q = b))) = [b] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup ((elements_nodup G).filter _) (by simp)).mpr
    intro q
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.mem_singleton]
    exact ⟨fun h => h.2.2, fun e => e.symm ▸ ⟨hb,below_refl G b hb,rfl⟩⟩
  have hf' : ((elements G).filter (fun q => below q b && !decide (q = b))) =
      ((elements G).filter (fun q => decide (b.length < q.length) && below q b)) := by
    apply List.filter_congr
    intro q hq
    cases h : below q b
    · simp
    · have hle := below_length G q b hq hb h
      have hi : q ≠ b ↔ b.length < q.length := by
        constructor
        · intro hn
          exact Nat.lt_of_le_of_ne hle fun e => hn (below_eq_of_length G q b hq hb h e.symm)
        · intro ht e
          subst q
          omega
      simp only [Bool.true_and,Bool.and_true]
      apply Bool.eq_iff_iff.mpr
      simp [hi]
  rw [hf,hf'] at hc
  simpa using hc

end GDW

namespace GDW
private theorem lift_block_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    (p : List (α × β)) (b : List α) (h : (p.map Prod.fst).Perm b) :
    ∃ q : List (α × β), q.Perm p ∧ q.map Prod.fst = b := by
  induction b generalizing p with
  | nil =>
    have he := h.eq_nil
    have hp : p = [] := by simpa using he
    subst p
    exact ⟨[],.refl _,rfl⟩
  | cons x b ih =>
    have hx := h.mem_iff.mpr (show x ∈ x::b from List.mem_cons_self)
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hx
    have hp := List.perm_cons_erase ha
    have hmap := ((hp.map Prod.fst).symm.trans h)
    rw [List.map_cons,he] at hmap
    obtain ⟨q,hq,hq'⟩ := ih _ hmap.cons_inv
    exact ⟨a::q,(hq.cons a).trans hp.symm,by simp [he,hq']⟩

/-- Reassembly can present blocks in any order. There is one weighted
element representing the result in the canonical enumeration. -/
theorem canonical_weighted_partition {n} (G : Graph n) (p : WPartition n)
    (hc : (p.map Prod.fst).flatten.Perm (List.finRange n))
    (hb : ∀ a ∈ p, a.1.Sublist (List.finRange n) ∧ connected G a.1 = true ∧ a.2 < a.1.length) :
    ∃ q ∈ elements G, q.Perm p ∧ ∀ r ∈ elements G, r.Perm p → r = q := by
  obtain ⟨b,hb',hperm⟩ := partitions_complete _ (List.nodup_finRange n) _ hc (by
    intro c h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have ht := hb a ha
    exact ⟨ht.1,((connected_cut G a.1).mp ht.2.1).1⟩)
  obtain ⟨q,hq,hq'⟩ := lift_block_perm p b hperm.symm
  have he : q ∈ elements G := (mem_elements_iff G q).mpr ⟨List.mem_filter.mpr
    ⟨hq' ▸ hb',List.all_eq_true.mpr (by
      intro c hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      exact (hb a (hq.mem_iff.mp ha)).2.1)⟩, fun a ha => (hb a (hq.mem_iff.mp ha)).2.2⟩
  refine ⟨q,he,hq,?_⟩
  intro r hr h
  have hqr := h.trans hq.symm
  have heq := partitions_eq_of_perm (List.nodup_finRange n)
    (List.mem_filter.mp ((mem_elements_iff G r).mp hr).1).1
    (List.mem_filter.mp ((mem_elements_iff G q).mp he).1).1 (hqr.map Prod.fst)
  have hkeys : (r.map Prod.fst).Nodup := by
    have hh := (weighted_flatten_perm G r hr).symm.nodup (List.nodup_finRange n)
    rw [List.Nodup,List.pairwise_flatten,List.pairwise_map] at hh
    apply List.pairwise_map.mpr
    apply hh.2.imp_of_mem
    intro a b ha _ hn he
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (weighted_block_sublist G hr a ha).2
    exact hn x hx x (he ▸ hx) rfl
  exact perm_eq_of_unique_keys r q Prod.fst hkeys heq hqr
end GDW

namespace GDW
/-- Grouping a lower weighted partition by the upper blocks loses no
information and introduces no duplicate weighted block. -/
theorem lower_grouping_perm {n} (G : Graph n) (q p : WPartition n)
    (hq : q ∈ elements G) (hp : p ∈ elements G) (h : below q p = true) :
    (p.flatMap fun b => lowerBlocks q b.1).Perm q := by
  have ndq := weighted_list_nodup G q hq
  have hnd : (p.flatMap fun b => lowerBlocks q b.1).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun b _ => ndq.filter _, (weighted_list_nodup G p hp).imp_of_mem ?_⟩
    intro b c hb hc hn a ha a' ha' he
    subst a'
    obtain ⟨d,_,_,hd⟩ := below_assigns_lower_block G q p hq hp h a (List.mem_filter.mp ha).1
    exact hn ((hd b hb ha).trans (hd c hc ha').symm)
  apply (List.perm_ext_iff_of_nodup hnd ndq).mpr
  intro a
  constructor
  · intro ha
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
    exact (List.mem_filter.mp hb).1
  · intro ha
    obtain ⟨b,hb,hb',_⟩ := below_assigns_lower_block G q p hq hp h a ha
    exact List.mem_flatMap.mpr ⟨b,hb,hb'⟩

private theorem nat_sum_perm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h h' => exact h.trans h'

private theorem group_flatten_perm {α β : Type} (L : List (List α × β))
    (f : List α × β → List (List α × β))
    (h : ∀ b ∈ L, ((f b).map Prod.fst).flatten.Perm b.1) :
    (((L.flatMap f).map Prod.fst).flatten).Perm (L.map Prod.fst).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons,List.map_append,List.flatten_append,List.map_cons,List.flatten_cons]
    exact (h a (by simp)).append (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Any compatible collection of local decorated partitions reassembles
into an element below the upper partition. The local list order may be arbitrary. -/
theorem lower_reassembly {n} (G : Graph n) (p : WPartition n) (hp : p ∈ elements G)
    (localParts : (List (Fin n) × Nat) → WPartition n)
    (hcover : ∀ b ∈ p, ((localParts b).map Prod.fst).flatten.Perm b.1)
    (hvalid : ∀ b ∈ p, ∀ a ∈ localParts b,
      a.1.Sublist (List.finRange n) ∧ connected G a.1 = true ∧ a.2 < a.1.length)
    (hw : ∀ b ∈ p, ((localParts b).map Prod.snd).sum ≤ b.2 ∧
      b.2 < ((localParts b).map Prod.snd).sum + (localParts b).length) :
    ∃ q ∈ elements G, below q p = true ∧ ∀ b ∈ p, (lowerBlocks q b.1).Perm (localParts b) := by
  let r := p.flatMap localParts
  have hc : (r.map Prod.fst).flatten.Perm (List.finRange n) :=
    (group_flatten_perm p localParts hcover).trans (weighted_flatten_perm G p hp)
  obtain ⟨q,hq,hqp,_⟩ := canonical_weighted_partition G r hc (by
    intro a ha
    obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp ha
    exact hvalid b hb a ht)
  have mem_local (b : List (Fin n) × Nat) (hb : b ∈ p) (a : List (Fin n) × Nat)
      (ha : a ∈ localParts b) : a.1 ⊆ b.1 := by
    intro x hx
    exact (hcover b hb).mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,hx⟩)
  have hh (b : List (Fin n) × Nat) (hb : b ∈ p) :
      (lowerBlocks q b.1).Perm (localParts b) := by
    have hn : r.Nodup := hqp.nodup (weighted_list_nodup G q hq)
    have hn' := (List.pairwise_flatMap.mp hn).1 b hb
    apply (List.perm_ext_iff_of_nodup ((weighted_list_nodup G q hq).filter _) hn').mpr
    intro a
    constructor
    · intro ha
      obtain ⟨ha,hsub⟩ := List.mem_filter.mp ha
      obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp (hqp.mem_iff.mp ha)
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (weighted_block_sublist G hq a ha).2
      have hxb := List.contains_iff_mem.mp (List.all_eq_true.mp hsub _ hx)
      have he := only_block_of_vertex p ((weighted_flatten_perm G p hp).symm.nodup (List.nodup_finRange n))
        hc hb x (mem_local c hc a ht hx) hxb
      exact he ▸ ht
    · intro ha
      exact List.mem_filter.mpr ⟨hqp.mem_iff.mpr (List.mem_flatMap.mpr ⟨b,hb,ha⟩),
        List.all_eq_true.mpr (fun _ hx => List.contains_iff_mem.mpr (mem_local b hb a ha hx))⟩
  refine ⟨q,hq,(below_iff_local_cover G q p hq hp).mpr ?_,hh⟩
  intro b hb
  have h₁ := hh b hb
  have h₂ := (h₁.map Prod.fst).flatten.trans (hcover b hb)
  have hs := nat_sum_perm (h₁.map Prod.snd)
  exact ⟨h₂,hs.symm ▸ (hw b hb).1,by rw [hs,h₁.length_eq]; exact (hw b hb).2⟩

end GDW

namespace GDW
/-- Two lower elements with the same local weighted partitions are equal. -/
theorem lower_grouping_injective {n} (G : Graph n) (q r p : WPartition n)
    (hq : q ∈ elements G) (hr : r ∈ elements G) (hp : p ∈ elements G)
    (hq' : below q p = true) (hr' : below r p = true)
    (localEq : ∀ b ∈ p, (lowerBlocks q b.1).Perm (lowerBlocks r b.1)) : q = r := by
  have h : ∀ s : WPartition n, s ⊆ p →
      (s.flatMap fun b => lowerBlocks q b.1).Perm (s.flatMap fun b => lowerBlocks r b.1) := by
    intro s hs
    induction s with
    | nil => exact .refl _
    | cons a l ih =>
      simp only [List.flatMap_cons]
      exact (localEq a (hs List.mem_cons_self)).append
        (ih (fun _ hx => hs (List.mem_cons_of_mem _ hx)))
  have hqr : q.Perm r :=
    ((lower_grouping_perm G q p hq hp hq').symm.trans (h p (fun _ hx => hx))).trans
      (lower_grouping_perm G r p hr hp hr')
  obtain ⟨w,_,_,hw⟩ := canonical_weighted_partition G r (weighted_flatten_perm G r hr) (by
    intro a ha
    have h := weighted_block_sublist G hr a ha
    have hm := (mem_elements_iff G r).mp hr
    exact ⟨h.1,List.all_eq_true.mp (List.mem_filter.mp hm.1).2 _
      (List.mem_map.mpr ⟨a,ha,rfl⟩),hm.2 a ha⟩)
  exact (hw q hq hqr).trans (hw r hr (.refl _)).symm
end GDW
