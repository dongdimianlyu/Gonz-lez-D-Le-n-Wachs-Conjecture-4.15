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

end GDW
