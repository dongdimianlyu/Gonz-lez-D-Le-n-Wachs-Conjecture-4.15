module
public import TubingPlan
public import ForestReachability
@[expose] public section
namespace GDW

private theorem repeat_preserves {α : Type} (p : α → α) (Q : α → Prop)
    (h : ∀ x, Q x → Q (p x)) {x : α} (hx : Q x) (k : Nat) :
    Q (Nat.repeat p k x) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact h _ ih

/-- Local parent maps are extended by fixed points outside their vertex set. -/
structure LocalTree {n : Nat} (G : Graph n) (S : List (Fin n)) where
  parent : Parents n
  root : Fin n
  root_mem : root ∈ S
  root_fixed : parent root = root
  inside : ∀ x ∈ S, parent x ∈ S
  outside : ∀ x, x ∉ S → parent x = x
  reaches_root : ∀ x ∈ S, Reaches parent root x
  touches : ∀ x ∈ S, parent x ≠ x → ∃ y ∈ S, Reaches parent x y ∧ G.edge (parent x) y = true
  comparable : ∀ x ∈ S, ∀ y ∈ S, G.edge x y = true → Reaches parent x y ∨ Reaches parent y x

namespace LocalTree
theorem fixed_iff_root {n} {G : Graph n} {S : List (Fin n)} (t : LocalTree G S)
    (x : Fin n) (hx : x ∈ S) : t.parent x = x ↔ x = t.root := by
  constructor
  · intro he
    obtain ⟨i,hi⟩ := t.reaches_root x hx
    rwa [repeat_fixed _ _ he] at hi
  · rintro rfl
    exact t.root_fixed

theorem stabilized {n} {G : Graph n} {S : List (Fin n)} (t : LocalTree G S) :
    Stabilized t.parent n := by
  apply stabilized_of_eventually_fixed
  intro x
  by_cases hx : x ∈ S
  · obtain ⟨i,hi⟩ := t.reaches_root x hx
    exact ⟨i,by rw [hi,t.root_fixed]⟩
  · exact ⟨0,t.outside x hx⟩

theorem subtree_inside {n} {G : Graph n} {S : List (Fin n)} (t : LocalTree G S)
    (v : Fin n) (hv : v ∈ S) : subtree t.parent v ⊆ S := by
  intro x hx
  by_cases hxs : x ∈ S
  · exact hxs
  · exfalso
    obtain ⟨i,hi⟩ := (mem_subtree _ t.stabilized _ _).mp hx
    rw [repeat_fixed _ _ (t.outside x hxs)] at hi
    exact hxs (hi.symm ▸ hv)

theorem rootSubtree {n} {G : Graph n} {S : List (Fin n)} (t : LocalTree G S)
    (hS : S.Sublist (List.finRange n)) : subtree t.parent t.root = S := by
  apply eq_of_sublist_ext (List.nodup_finRange n) List.filter_sublist hS
  intro x
  exact ⟨fun hx => t.subtree_inside t.root t.root_mem hx,
    fun hx => (mem_subtree _ t.stabilized _ _).mpr (t.reaches_root x hx)⟩

end LocalTree

structure Realization {n : Nat} (G : Graph n) (label : Fin n → Nat)
    (S : List (Fin n)) (B : List (List (Fin n))) where
  tree : LocalTree G S
  uncovered : ∀ b ∈ B, tree.root ∉ b
  represents : ∀ b ∈ B, ∃ v ∈ S, v ≠ tree.root ∧ subtree tree.parent v = b
  omitted_descends : ∀ v ∈ S, v ≠ tree.root → subtree tree.parent v ∉ B →
    label v < label (tree.parent v)


structure TreeMerge {n : Nat} (G : Graph n) where
  blocks : List (List (Fin n))
  unique : ∀ a ∈ blocks, ∀ b ∈ blocks, ∀ x ∈ a, x ∈ b → a = b
  tree : ∀ b ∈ blocks, LocalTree G b
  attach : Option (Fin n)
  attach_outside : ∀ r, attach = some r → ∀ b ∈ blocks, r ∉ b

namespace TreeMerge
noncomputable def parent {n} {G : Graph n} (m : TreeMerge G) (x : Fin n) : Fin n := by
  classical
  exact if h : ∃ b ∈ m.blocks, x ∈ b then
    let c := Classical.choose h
    let t := m.tree c (Classical.choose_spec h).1
    if x = t.root then m.attach.getD x else t.parent x
  else x

theorem at_block {n} {G : Graph n} (m : TreeMerge G) (b : List (Fin n)) (hb : b ∈ m.blocks)
    (x : Fin n) (hx : x ∈ b) :
    m.parent x = if x = (m.tree b hb).root then m.attach.getD x else (m.tree b hb).parent x := by
  classical
  have h : ∃ c ∈ m.blocks, x ∈ c := ⟨b,hb,hx⟩
  have he : Classical.choose h = b := m.unique _ (Classical.choose_spec h).1
    b hb x (Classical.choose_spec h).2 hx
  unfold parent
  rw [dite_eq_left h]
  let render (c : {a // a ∈ m.blocks}) :=
    let t := m.tree c.val c.property
    if x = t.root then m.attach.getD x else t.parent x
  have hh : (⟨Classical.choose h,(Classical.choose_spec h).1⟩ : {a // a ∈ m.blocks}) = ⟨b,hb⟩ := Subtype.ext he
  exact congrArg render hh

theorem outside {n} {G : Graph n} (m : TreeMerge G) (x : Fin n)
    (hx : ∀ b ∈ m.blocks, x ∉ b) : m.parent x = x := by
  classical
  unfold parent
  rw [dite_eq_right (fun ⟨b,hb,h⟩ => hx b hb h)]

theorem attach_fixed {n} {G : Graph n} (m : TreeMerge G) (v : Fin n) (h : m.attach = some v) :
    m.parent v = v := m.outside v (m.attach_outside v h)

private theorem compare_iter {n} {G : Graph n} (m : TreeMerge G)
    (b : List (Fin n)) (hb : b ∈ m.blocks) (x : Fin n) (hx : x ∈ b) (i : Nat) :
    Nat.repeat m.parent i x = Nat.repeat (m.tree b hb).parent i x ∨
      some (Nat.repeat m.parent i x) = m.attach := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [repeat_step,repeat_step]
    rcases ih with h | h
    · rw [h]
      let t := m.tree b hb
      let y := Nat.repeat t.parent i x
      have hy := repeat_preserves t.parent (· ∈ b) t.inside hx i
      rw [m.at_block b hb y hy]
      by_cases he : y = t.root
      · change (if y = t.root then m.attach.getD y else t.parent y) = t.parent y ∨
          some (if y = t.root then m.attach.getD y else t.parent y) = m.attach
        rw [ite_eq_left he,he,t.root_fixed]
        cases ha : m.attach with
        | none => exact .inl (by simp)
        | some v => exact .inr (by simp)
      · exact .inl (ite_eq_right he)
    · exact .inr (by rw [m.attach_fixed _ h.symm]; exact h)

private theorem agreement {n} {G : Graph n} (m : TreeMerge G)
    (b : List (Fin n)) (hb : b ∈ m.blocks) {x y : Fin n} (hx : x ∈ b)
    (h : Reaches (m.tree b hb).parent y x) : Reaches m.parent y x := by
  apply reaches_agree_until _ _ _ _ h
  intro z h₁ h₂ hne
  let t := m.tree b hb
  have hz : z ∈ b := by
    obtain ⟨i,hi⟩ := h₁
    exact hi ▸ repeat_preserves t.parent (· ∈ b) t.inside hx i
  have hzr : z ≠ t.root := by
    intro he
    obtain ⟨i,hi⟩ := h₂
    change Nat.repeat t.parent i z = y at hi
    rw [he,repeat_fixed _ _ t.root_fixed] at hi
    exact hne (he.trans hi)
  rw [m.at_block b hb z hz,ite_eq_right hzr]

theorem within_iff {n} {G : Graph n} (m : TreeMerge G)
    (b : List (Fin n)) (hb : b ∈ m.blocks) {x y : Fin n} (hx : x ∈ b) (hy : y ∈ b) :
    Reaches m.parent y x ↔ Reaches (m.tree b hb).parent y x := by
  constructor
  · rintro ⟨i,hi⟩
    rcases m.compare_iter b hb x hx i with hh | hh
    · exact ⟨i,hh.symm.trans hi⟩
    · rw [hi] at hh
      exact False.elim (m.attach_outside y hh.symm b hb hy)
  · exact m.agreement b hb hx

theorem to_root {n} {G : Graph n} (m : TreeMerge G) (b : List (Fin n)) (hb : b ∈ m.blocks)
    (x : Fin n) (hx : x ∈ b) : Reaches m.parent (m.tree b hb).root x :=
  m.agreement b hb hx ((m.tree b hb).reaches_root x hx)

theorem stabilized {n} {G : Graph n} (m : TreeMerge G) : Stabilized m.parent n := by
  apply stabilized_of_eventually_fixed
  intro x
  by_cases hx : ∃ b ∈ m.blocks, x ∈ b
  · obtain ⟨b,hb,hxb⟩ := hx
    obtain ⟨i,hi⟩ := m.to_root b hb x hxb
    let t := m.tree b hb
    cases ha : m.attach with
    | none =>
      refine ⟨i,?_⟩
      rw [hi,m.at_block b hb t.root t.root_mem]
      simp [ha,t]
    | some v =>
      have hh : Nat.repeat m.parent (i+1) x = v := by
        rw [repeat_step,hi,m.at_block b hb t.root t.root_mem]
        simp [ha,t]
      exact ⟨i+1,by rw [hh,m.attach_fixed v ha]⟩
  · exact ⟨0,m.outside x (fun b hb hxb => hx ⟨b,hb,hxb⟩)⟩

/-- The descendant set of every internal vertex is unchanged by gluing. -/
theorem subtree_eq {n} {G : Graph n} (m : TreeMerge G)
    (b : List (Fin n)) (hb : b ∈ m.blocks) (y : Fin n) (hy : y ∈ b) :
    subtree m.parent y = subtree (m.tree b hb).parent y := by
  apply eq_of_sublist_ext (List.nodup_finRange n) List.filter_sublist List.filter_sublist
  intro x
  by_cases hx : x ∈ b
  · change x ∈ subtree m.parent y ↔ x ∈ subtree (m.tree b hb).parent y
    rw [mem_subtree _ m.stabilized,mem_subtree _ (m.tree b hb).stabilized]
    exact m.within_iff b hb hx hy
  have hn : x ∉ subtree (m.tree b hb).parent y := fun h => hx ((m.tree b hb).subtree_inside y hy h)
  refine ⟨fun h => False.elim ?_,fun h => False.elim (hn h)⟩
  obtain ⟨i,hi⟩ := (mem_subtree _ m.stabilized _ _).mp h
  by_cases hx' : ∃ c ∈ m.blocks, x ∈ c
  · obtain ⟨c,hc,hxc⟩ := hx'
    rcases m.compare_iter c hc x hxc i with h₁ | h₂
    · have hyc : y ∈ c := (h₁.symm.trans hi) ▸ repeat_preserves (m.tree c hc).parent
        (· ∈ c) (m.tree c hc).inside hxc i
      exact hx ((m.unique c hc b hb y hyc hy) ▸ hxc)
    · rw [hi] at h₂
      exact m.attach_outside y h₂.symm b hb hy
  · rw [repeat_fixed _ _ (m.outside x (fun c hc hxc => hx' ⟨c,hc,hxc⟩))] at hi
    exact hx (hi.symm ▸ hy)
end TreeMerge


private theorem glue_realizations {n} (G : Graph n) (label : Fin n → Nat)
    (label_inj : ∀ a b, label a = label b → a = b)
    (S : List (Fin n)) (B : List (List (Fin n))) (r : Fin n)
    (hS : S.Sublist (List.finRange n)) (hconnS : connected G S = true)
    (hr : r ∈ S) (free : ∀ b ∈ B, r ∉ b)
    (highest : ∀ y ∈ S, (∀ b ∈ B, y ∉ b) → label y ≤ label r)
    (hsub : ∀ b ∈ B, b.Sublist S) (hconn : ∀ b ∈ B, connected G b = true)
    (child : ∀ c ∈ rootChildren G S r, Realization G label c (properRestriction B c)) :
    Nonempty (Realization G label S B) := by
  classical
  let U := S.filter (· != r)
  have hd := hS.nodup (List.nodup_finRange n)
  have hUd : U.Nodup := hd.filter _
  let m : TreeMerge G := {
    blocks := rootChildren G S r
    unique := fun a ha b hb x hx hxb => induced_unique G U hUd x ha hb hx hxb
    tree := fun c hc => (child c hc).tree
    attach := some r
    attach_outside := by
      intro z hz c hc hzc
      have he : z = r := (Option.some.inj hz).symm
      subst z
      have hh := (List.mem_filter.mp ((induced_spec G U c hc).1.subset hzc)).2
      simp at hh }
  have avail (x : Fin n) (hx : x ∈ S) (hxr : x ≠ r) : ∃ c ∈ rootChildren G S r, x ∈ c :=
    induced_cover G U x (List.mem_filter.mpr ⟨hx,bne_iff_ne.mpr hxr⟩)
  have cs (c : List (Fin n)) (hc : c ∈ rootChildren G S r) : c.Sublist S :=
    (rootChildren_smaller G S r hr c hc).1
  have hreach (x : Fin n) (hx : x ∈ S) : Reaches m.parent r x := by
    by_cases hx' : x = r
    · subst x
      exact reaches_refl _ _
    obtain ⟨c,hc,hxc⟩ := avail x hx hx'
    have hrt := m.to_root c hc x hxc
    have hp : m.parent (m.tree c hc).root = r := by
      rw [m.at_block c hc _ (m.tree c hc).root_mem]
      simp [m]
    exact reaches_trans _ ⟨1,hp⟩ hrt
  let t : LocalTree G S := {
    parent := m.parent
    root := r
    root_mem := hr
    root_fixed := m.attach_fixed r rfl
    inside := by
      intro x hx
      by_cases hx' : x = r
      · subst x
        rw [m.attach_fixed r rfl]
        exact hr
      obtain ⟨c,hc,hxc⟩ := avail x hx hx'
      rw [m.at_block c hc x hxc]
      split
      · exact hr
      · exact (cs c hc).subset ((m.tree c hc).inside x hxc)
    outside := fun x hx => m.outside x (fun c hc hxc => hx ((cs c hc).subset hxc))
    reaches_root := hreach
    touches := by
      intro x hx hp
      have hx' : x ≠ r := fun h => hp (h.symm ▸ m.attach_fixed r rfl)
      obtain ⟨c,hc,hxc⟩ := avail x hx hx'
      let a := m.tree c hc
      by_cases he : x = a.root
      · obtain ⟨y,hy,hedge⟩ := component_touches_deleted_root G S r hd hconnS hr c hc
        refine ⟨y,(cs c hc).subset hy,he.symm ▸ m.to_root c hc y hy,?_⟩
        rw [m.at_block c hc x hxc]
        exact (ite_eq_left he).symm ▸ hedge
      · have hpx := m.at_block c hc x hxc
        rw [ite_eq_right he] at hpx
        obtain ⟨y,hy,hr',hedge⟩ := a.touches x hxc (fun ht => hp (hpx.trans ht))
        exact ⟨y,(cs c hc).subset hy,(m.within_iff c hc hy hxc).mpr hr',hpx.symm ▸ hedge⟩
    comparable := by
      intro x hx y hy he
      by_cases hxr : x = r
      · exact .inl (hxr.symm ▸ hreach y hy)
      by_cases hyr : y = r
      · exact .inr (hyr.symm ▸ hreach x hx)
      obtain ⟨c,hc,hxc⟩ := avail x hx hxr
      have hyc := induced_edge_closed G U hUd hc x y hxc
        (List.mem_filter.mpr ⟨hy,bne_iff_ne.mpr hyr⟩) he
      exact ((m.tree c hc).comparable x hxc y hyc he).elim
        (fun h => .inl ((m.within_iff c hc hyc hxc).mpr h))
        (fun h => .inr ((m.within_iff c hc hxc hyc).mpr h)) }
  refine ⟨⟨t,free,?_,?_⟩⟩
  · intro b hb
    obtain ⟨c,hc,hbc,_⟩ := tube_localize_at_root G S b r hd (hsub b hb) (free b hb) (hconn b hb)
    by_cases he : b = c
    · refine ⟨(m.tree c hc).root,(cs c hc).subset (m.tree c hc).root_mem,?_,?_⟩
      · intro hh
        change (m.tree c hc).root = r at hh
        exact m.attach_outside r rfl c hc (hh ▸ (m.tree c hc).root_mem)
      · rw [he]
        exact (m.subtree_eq c hc _ (m.tree c hc).root_mem).trans
          ((m.tree c hc).rootSubtree ((cs c hc).trans hS))
    · have hlt := Nat.lt_of_le_of_ne hbc.length_le (fun h => he (hbc.eq_of_length h))
      have hmem : b ∈ properRestriction B c := List.mem_filter.mpr
        ⟨hb,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true hlt,
          List.all_eq_true.mpr (fun _ hx => List.contains_iff_mem.mpr (hbc.subset hx))⟩⟩
      obtain ⟨x,hx,_,hxb⟩ := (child c hc).represents b hmem
      exact ⟨x,(cs c hc).subset hx,fun h => m.attach_outside r rfl c hc ((show x = r from h) ▸ hx),
        (m.subtree_eq c hc x hx).trans hxb⟩
  · intro x hx hxr hnot
    obtain ⟨c,hc,hxc⟩ := avail x hx hxr
    have he := m.subtree_eq c hc x hxc
    change subtree m.parent x ∉ B at hnot
    rw [he] at hnot
    change label x < label (m.parent x)
    rw [m.at_block c hc x hxc]
    by_cases hroot : x = (m.tree c hc).root
    · have hrc : subtree (m.tree c hc).parent x = c := hroot.symm ▸
        (m.tree c hc).rootSubtree ((cs c hc).trans hS)
      have hfree := child_root_uncovered G S r hd B free hsub hconn c hc
        (hrc ▸ hnot) x hxc (hroot.symm ▸ (child c hc).uncovered)
      rw [ite_eq_left hroot]
      exact Nat.lt_of_le_of_ne (highest x hx hfree) (fun h => hxr (label_inj x r h))
    · rw [ite_eq_right hroot]
      exact (child c hc).omitted_descends x hxc hroot (fun hm => hnot (List.mem_filter.mp hm).1)

end GDW

namespace GDW
theorem tubing_realization {n} (G : Graph n) (label : Fin n → Nat)
    (label_inj : ∀ a b, label a = label b → a = b)
    (S : List (Fin n)) (B : List (List (Fin n))) (plan : TubingPlan G label S B)
    (hS : S.Sublist (List.finRange n)) (hconnS : connected G S = true)
    (hsub : ∀ b ∈ B, b.Sublist S) (hconn : ∀ b ∈ B, connected G b = true) :
    Nonempty (Realization G label S B) := by
  classical
  induction plan with
  | step S B r hr free highest child ih =>
    apply glue_realizations G label label_inj S B r hS hconnS hr free highest hsub hconn
    intro c hc
    have hcs := (rootChildren_smaller G S r hr c hc).1
    apply Classical.choice
    apply ih c hc (hcs.trans hS) (induced_spec G _ c hc).2
    · intro b hb
      obtain ⟨hbB,hbTest⟩ := List.mem_filter.mp hb
      exact sublist_of_subset_canonical (hS.nodup (List.nodup_finRange n)) (hsub b hbB) hcs
        (fun _ hx => List.contains_iff_mem.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hbTest).2 _ hx))
    · intro b hb
      exact hconn b (List.mem_filter.mp hb).1

end GDW

namespace GDW

private theorem all_pairwise {α : Type} (R : α → α → Bool) (L : List α)
    (h : ∀ a ∈ L, ∀ b ∈ L, R a b = true) :
    L.Pairwise (fun a b => R a b = true) := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    exact .cons (fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem _ hb))
      (ih (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))

theorem tubing_refinement_surjective {n} (G : Graph n) (label : Fin n → Nat)
    (label_inj : ∀ a b, label a = label b → a = b)
    (B : List (List (Fin n)))
    (hB : B ∈ ((subsets (properTubes G)).filter fun f => f.all fun a => f.all (compatible G a))) :
    ∃ (p : Parents n) (keep : Fin n → Bool),
      weak G p = true ∧ ordinary G p = true ∧
      (∀ x, p x ≠ x → keep x = false → label x < label (p x)) ∧
      retainedTubes G p keep = B := by
  classical
  have hBs := (mem_subsets_iff _ _).mp (List.mem_filter.mp hB).1
  have hnd : B.Nodup := hBs.nodup ((subset_nodup _ (List.nodup_finRange n)).filter _)
  have hcompat : B.Pairwise (fun a b => compatible G a b = true) :=
    all_pairwise _ _ (fun a ha b hb => List.all_eq_true.mp
      (List.all_eq_true.mp (List.mem_filter.mp hB).2 a ha) b hb)
  have hspec (b : List (Fin n)) (hb : b ∈ B) :
      b.Sublist (List.finRange n) ∧ connected G b = true ∧ b ∉ components G := by
    have ⟨hh,ht⟩ := List.mem_filter.mp (hBs.subset hb)
    have hh' := (Bool.and_eq_true _ _).mp ht
    exact ⟨(mem_subsets_iff _ _).mp hh,hh'.1,
      fun hm => Bool.noConfusion (((Bool.not_eq_true' _).mp hh'.2).symm.trans (List.contains_iff_mem.mpr hm))⟩
  let t (c : List (Fin n)) (hc : c ∈ components G) : Realization G label c (properRestriction B c) :=
    Classical.choice (by
      obtain ⟨hcs,hcc⟩ := components_spec G c hc
      have hd := hcs.nodup (List.nodup_finRange n)
      have hl (b : List (Fin n)) (hb : b ∈ properRestriction B c) : b.Sublist c := by
        obtain ⟨hbB,hbTest⟩ := List.mem_filter.mp hb
        exact sublist_of_subset_canonical (List.nodup_finRange n) (hspec b hbB).1 hcs
          (fun _ hx => List.contains_iff_mem.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hbTest).2 _ hx))
      have hcon (b : List (Fin n)) (hb : b ∈ properRestriction B c) : connected G b = true :=
        (hspec b (List.mem_filter.mp hb).1).2.1
      exact tubing_realization G label label_inj c _ (tubingPlan_exists G label c hcc hd _
        (hnd.filter _) hl
        (fun b hb => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hb).2).1)
        hcon (hcompat.filter _)) hcs hcc hl hcon)
  let m : TreeMerge G := {
    blocks := components G
    unique := fun a ha b hb x hx hxb => components_unique G x ha hb hx hxb
    tree := fun c hc => (t c hc).tree
    attach := none
    attach_outside := by simp }
  have agrees (c : List (Fin n)) (hc : c ∈ components G) (x : Fin n) (hx : x ∈ c) :
      m.parent x = (m.tree c hc).parent x := by
    rw [m.at_block c hc x hx]
    by_cases h : x = (m.tree c hc).root
    · rw [ite_eq_left h,h,(m.tree c hc).root_fixed]
      rfl
    · exact ite_eq_right h
  have hroot : (roots m.parent).length = (components G).length := by
    let L := (components G).attach.map (fun c => (m.tree c.val c.property).root)
    have hnd' : (components G).Nodup := ((subset_nodup _ (List.nodup_finRange n)).filter _).filter _
    have hndL : L.Nodup := by
      apply List.pairwise_map.mpr
      have hpa : (components G).attach.Pairwise (fun a b => a.val ≠ b.val) :=
        List.pairwise_map.mp (by rwa [List.attach_map_subtype_val])
      apply hpa.imp
      intro a b hne he
      have ha := (m.tree a.val a.property).root_mem
      have hb := (m.tree b.val b.property).root_mem
      exact hne ((components_unique G _ a.property b.property ha (he.symm ▸ hb)))
    have hp : (roots m.parent).Perm L := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hndL).mpr
      intro x
      constructor
      · intro hx
        obtain ⟨c,hc,hxc⟩ := component_cover G x
        have hh := (mem_roots _ x).mp hx
        rw [agrees c hc x hxc] at hh
        have he := ((m.tree c hc).fixed_iff_root x hxc).mp hh
        exact List.mem_map.mpr ⟨⟨c,hc⟩,List.mem_attach _ _,he.symm⟩
      · intro hx
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
        have hrt := (m.tree c.val c.property).root_mem
        exact (mem_roots _ _).mpr ((agrees c.val c.property _ hrt).trans
          (m.tree c.val c.property).root_fixed)
    rw [hp.length_eq,List.length_map,List.length_attach]
  have hweak : weak G m.parent = true := by
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨beq_iff_eq.mpr (by
      rw [List.countP_eq_length_filter]
      exact hroot),?_⟩
    apply List.all_eq_true.mpr
    intro x _
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨beq_iff_eq.mpr (m.stabilized x),?_⟩
    by_cases hx : m.parent x = x
    · rw [beq_iff_eq.mpr hx]
      rfl
    obtain ⟨c,hc,hxc⟩ := component_cover G x
    have ha := agrees c hc x hxc
    obtain ⟨y,hy,hr,he⟩ := (m.tree c hc).touches x hxc (fun h => hx (ha.trans h))
    apply (Bool.or_eq_true _ _).mpr
    exact .inr (List.any_eq_true.mpr ⟨y,by simp,(Bool.and_eq_true _ _).mpr
      ⟨(descendant_iff_reaches m.stabilized _ _).mpr ((m.within_iff c hc hy hxc).mpr hr),ha.symm ▸ he⟩⟩)
  have ho : ordinary G m.parent = true := by
    apply List.all_eq_true.mpr
    intro x _
    apply List.all_eq_true.mpr
    intro y _
    cases he : G.edge x y
    · simp
    · obtain ⟨c,hc,hxc⟩ := component_cover G x
      have hyc := induced_edge_closed G _ (List.nodup_finRange n) hc x y hxc (by simp) he
      simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true]
      exact ((m.tree c hc).comparable x hxc y hyc he).elim
        (fun h => .inl ((descendant_iff_reaches m.stabilized _ _).mpr ((m.within_iff c hc hyc hxc).mpr h)))
        (fun h => .inr ((descendant_iff_reaches m.stabilized _ _).mpr ((m.within_iff c hc hxc hyc).mpr h)))
  let keep (x : Fin n) := B.contains (subtree m.parent x)
  refine ⟨m.parent,keep,hweak,ho,?_,?_⟩
  · intro x hn hkeep
    obtain ⟨c,hc,hxc⟩ := component_cover G x
    have hp := agrees c hc x hxc
    rw [hp]
    have hs := m.subtree_eq c hc x hxc
    apply (t c hc).omitted_descends x hxc
      (fun h => hn (hp.trans (((m.tree c hc).fixed_iff_root x hxc).mpr h)))
    intro hmem
    have hm : subtree m.parent x ∈ B := hs.symm ▸ (List.mem_filter.mp hmem).1
    exact Bool.noConfusion (hkeep.symm.trans (List.contains_iff_mem.mpr hm))
  · apply eq_of_sublist_ext ((subset_nodup _ (List.nodup_finRange n)).filter _)
      List.filter_sublist hBs
    intro b
    constructor
    · intro hb
      obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.mem_filter.mp hb).2)
      have hh := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hx).2).2
      exact he ▸ List.contains_iff_mem.mp hh
    · intro hb
      obtain ⟨hbs,hbc,hbn⟩ := hspec b hb
      obtain ⟨c,hc,hbC,_⟩ := induced_localize G _ b (List.nodup_finRange n) hbs hbc
      have hlt : b.length < c.length :=
        Nat.lt_of_le_of_ne hbC.length_le (fun h => hbn ((hbC.eq_of_length h).symm ▸ hc))
      have hb' : b ∈ properRestriction B c := List.mem_filter.mpr
        ⟨hb,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true hlt,
          List.all_eq_true.mpr (fun _ hx => List.contains_iff_mem.mpr (hbC.subset hx))⟩⟩
      obtain ⟨x,hxc,hxr,hxb⟩ := (t c hc).represents b hb'
      have hs := (m.subtree_eq c hc x hxc).trans hxb
      have hnx : m.parent x ≠ x := fun h => hxr (((m.tree c hc).fixed_iff_root x hxc).mp
        ((agrees c hc x hxc).symm.trans h))
      have hkeep : keep x = true := List.contains_iff_mem.mpr (hs.symm ▸ hb)
      exact hs ▸ (retained_subtree_mem G m.parent keep hweak x).mpr ⟨hnx,hkeep⟩

end GDW
