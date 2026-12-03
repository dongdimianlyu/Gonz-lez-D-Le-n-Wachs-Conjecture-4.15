module
public import InducedConnectivity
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

namespace GDW
theorem bond_block_component {n} (G : Graph n) {p : List (List (Fin n))}
    (hp : p ∈ (partitions (List.finRange n)).filter (fun p => p.all (connected G)))
    (b : List (Fin n)) (hb : b ∈ p) :
    ∃ c ∈ components G, b.Sublist c ∧
      ∀ d ∈ components G, b ⊆ d → d = c := by
  have ⟨h₁,h₂⟩ := List.mem_filter.mp hp
  exact induced_localize G _ b (List.nodup_finRange n) (partition_block_sublist h₁ b hb)
    (List.all_eq_true.mp h₂ b hb)

theorem component_flatten_perm {n} (G : Graph n) :
    (components G).flatten.Perm (List.finRange n) := by
  have hnd : (components G).Nodup := by
    unfold components
    exact ((subset_nodup _ (List.nodup_finRange n)).filter _).filter _
  have hf : (components G).flatten.Nodup := by
    rw [List.Nodup,List.pairwise_flatten]
    refine ⟨fun c hc => (components_spec G c hc).1.nodup (List.nodup_finRange n),?_⟩
    apply hnd.imp_of_mem
    intro a b ha hb hn x hx y hy he
    subst y
    exact hn (components_unique G x ha hb hx hy)
  apply (List.perm_ext_iff_of_nodup hf (List.nodup_finRange n)).mpr
  intro x
  simp only [List.mem_finRange,iff_true,List.mem_flatten]
  exact component_cover G x

end GDW

namespace GDW
private theorem component_nodup {n} (G : Graph n) : (components G).Nodup := by
  unfold components
  exact ((subset_nodup _ (List.nodup_finRange n)).filter _).filter _

theorem bond_partition_refinement {n} (G : Graph n) {p : List (List (Fin n))}
    (hp : p ∈ (partitions (List.finRange n)).filter (fun p => p.all (connected G))) :
    ∃ f : List (Fin n) → List (Fin n),
      (∀ b ∈ p, f b ∈ components G ∧ b.Sublist (f b)) ∧
      components G ⊆ p.map f := by
  classical
  let f (b : List (Fin n)) : List (Fin n) :=
    if h : b ∈ p then Classical.choose (bond_block_component G hp b h) else []
  have hf (b : List (Fin n)) (hb : b ∈ p) :
      f b ∈ components G ∧ b.Sublist (f b) := by
    have hc := Classical.choose_spec (bond_block_component G hp b hb)
    simpa only [f,dite_eq_left hb] using And.intro hc.1 hc.2.1
  refine ⟨f,hf,?_⟩
  intro c hc
  have hconn := (components_spec G c hc).2
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil c ((connected_cut G c).mp hconn).1
  obtain ⟨b,hb,hxb⟩ := partition_covers (List.mem_filter.mp hp).1 x (by simp)
  refine List.mem_map.mpr ⟨b,hb,?_⟩
  exact components_unique G x (hf b hb).1 hc ((hf b hb).2.subset hxb) hx

theorem component_count_le_bond_blocks {n} (G : Graph n) {p : List (List (Fin n))}
    (hp : p ∈ (partitions (List.finRange n)).filter (fun p => p.all (connected G))) :
    (components G).length ≤ p.length := by
  obtain ⟨f,_,h⟩ := bond_partition_refinement G hp
  simpa only [List.length_map] using (component_nodup G).length_le_of_subset h

end GDW

namespace GDW
private theorem exact_cover_perm {α : Type} [DecidableEq α] (a b : List α) (ha : a.Nodup)
    (hab : a ⊆ b) (hba : b ⊆ a) (hlen : a.length = b.length) : a.Perm b := by
  induction b generalizing a with
  | nil => cases a <;> simp_all
  | cons x b ih =>
    have hx : x ∈ a := hba (by simp)
    have hnx : x ∉ b := by
      intro hm
      have h := ha.length_le_of_subset (l₂ := b) (by
        intro y hy
        exact (List.mem_cons.mp (hab hy)).elim (fun e => e.symm ▸ hm) id)
      simp only [List.length_cons] at hlen
      omega
    have hpa := List.perm_cons_erase hx
    have ht := (List.nodup_cons.mp (hpa.nodup ha)).2
    have hp : (a.erase x).Perm b := ih _ ht (by
      intro y hy
      obtain ⟨hn,hy⟩ := ha.mem_erase_iff.mp hy
      exact (List.mem_cons.mp (hab hy)).resolve_left hn) (by
      intro y hy
      exact ha.mem_erase_iff.mpr ⟨fun e => hnx (e ▸ hy),hba (List.mem_cons_of_mem _ hy)⟩) (by
      have := hpa.length_eq
      simp only [List.length_cons] at *
      omega)
    exact hpa.trans (hp.cons x)

private theorem equal_from_image_nodup {α β : Type} (f : α → β) (p : List α)
    (hp : (p.map f).Nodup) (a b : α) (ha : a ∈ p) (hb : b ∈ p)
    (h : f a = f b) : a = b := by
  induction p with
  | nil => simp at ha
  | cons c p ih =>
    have ⟨hn,ht⟩ := List.nodup_cons.mp hp
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact False.elim (hn (List.mem_map.mpr ⟨b,hb,h.symm⟩))
    · rcases List.mem_cons.mp hb with hc | hb
      · rw [hc] at h
        exact False.elim (hn (List.mem_map.mpr ⟨a,ha,h⟩))
      · exact ih ht ha hb

/-- The minimum-block unweighted partitions in the definition of muCoeff
are exactly the connected component blocks, up to enumeration order. -/
theorem bond_partition_minimum {n} (G : Graph n) {p : List (List (Fin n))}
    (hp : p ∈ (partitions (List.finRange n)).filter (fun p => p.all (connected G)))
    (hmin : p.length = (components G).length) : p.Perm (components G) := by
  obtain ⟨f,hf,hs⟩ := bond_partition_refinement G hp
  have hm : (p.map f).Perm (components G) :=
    (exact_cover_perm _ _ (component_nodup G) hs (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact (hf b hb).1) (by simpa using hmin.symm)).symm
  have he (b : List (Fin n)) (hb : b ∈ p) : b = f b := by
    apply eq_of_sublist_ext (List.nodup_finRange n) (partition_block_sublist (List.mem_filter.mp hp).1 b hb)
      (components_spec G _ (hf b hb).1).1
    intro x
    refine ⟨fun hx => (hf b hb).2.subset hx,fun hx => ?_⟩
    obtain ⟨a,ha,hxa⟩ := partition_covers (List.mem_filter.mp hp).1 x (by simp)
    have hef := components_unique G x (hf a ha).1 (hf b hb).1 ((hf a ha).2.subset hxa) hx
    have he := equal_from_image_nodup f p (hm.symm.nodup (component_nodup G)) a b ha hb hef
    exact he ▸ hxa
  have hmap : p.map f = p := by
    calc
      p.map f = p.map id := List.map_congr_left (fun b hb => (he b hb).symm)
      _ = p := List.map_id p
  rwa [hmap] at hm

end GDW

namespace GDW
theorem weighted_underlying_bond {n} (G : Graph n) (p : WPartition n)
    (hp : p ∈ elements G) :
    p.map Prod.fst ∈ (partitions (List.finRange n)).filter (fun p => p.all (connected G)) := by
  obtain ⟨blocks,hblocks,hdecor⟩ := List.mem_flatMap.mp hp
  have h : p.map Prod.fst = blocks := by
    clear hblocks hp
    induction blocks generalizing p with
    | nil => simp at hdecor; subst p; rfl
    | cons b bs ih =>
      simp only [List.foldr_cons,List.mem_flatMap,List.mem_map] at hdecor
      obtain ⟨_,_,tail,ht,rfl⟩ := hdecor
      simp [ih tail ht]
  rwa [h]

theorem weighted_minimum_blocks {n} (G : Graph n) (p : WPartition n)
    (hp : p ∈ elements G) (hmin : p.length = (components G).length) :
    (p.map Prod.fst).Perm (components G) :=
  bond_partition_minimum G (weighted_underlying_bond G p hp)
    (by simpa only [List.length_map] using hmin)

end GDW
