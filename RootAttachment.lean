module
public import ForestReachability
@[expose] public section
namespace GDW

def setParent {n} (p : Parents n) (c r : Fin n) : Parents n :=
  fun x => if x = c then r else p x

theorem setParent_same {n} (p : Parents n) (c r : Fin n) : setParent p c r c = r := by
  simp [setParent]

theorem setParent_other {n} (p : Parents n) (c r x : Fin n) (hx : x ≠ c) :
    setParent p c r x = p x := by simp [setParent,hx]

theorem reaches_not_into_fixed {n} (p : Parents n) (x y : Fin n) (hx : p x = x) :
    Reaches p y x → x = y := by
  rintro ⟨k,hk⟩
  rw [repeat_fixed _ _ hx] at hk
  exact hk

private theorem attach_iter {n} (p : Parents n) (c r : Fin n) (hr : p r = r) (hne : c ≠ r)
    (x : Fin n) (i : Nat) :
    Nat.repeat (setParent p c r) i x = Nat.repeat p i x ∨
    (Nat.repeat (setParent p c r) i x = r ∧ Reaches p c x) := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [repeat_step,repeat_step]
    rcases ih with h | ⟨h,hreach⟩
    · rw [h]
      by_cases he : Nat.repeat p i x = c
      · right
        exact ⟨by rw [he,setParent_same],⟨i,he⟩⟩
      · exact .inl (setParent_other _ _ _ _ he)
    · rw [h,setParent_other _ _ _ _ (Ne.symm hne),hr]
      exact .inr ⟨rfl,hreach⟩

theorem attach_stabilized {n} (p : Parents n) (c r : Fin n) (h : Stabilized p n)
    (hr : p r = r) (hne : c ≠ r) : Stabilized (setParent p c r) n := by
  apply stabilized_of_eventually_fixed
  intro x
  let q := setParent p c r
  have hqr : q r = r := (setParent_other p c r r (Ne.symm hne)).trans hr
  rcases attach_iter p c r hr hne x n with he | ⟨he,_⟩
  · by_cases hc : Nat.repeat p n x = c
    · refine ⟨n+1,?_⟩
      have hnr : Nat.repeat q (n+1) x = r := by rw [repeat_step,he,hc]; exact setParent_same _ _ _
      rw [hnr]; exact hqr
    · exact ⟨n,by rw [he,setParent_other _ _ _ _ hc,h x]⟩
  · exact ⟨n,by rw [he]; exact hqr⟩

/-- Attaching a fixed root adds exactly its subtree to the target root's
ancestors. All other ancestor relations are unchanged. -/
theorem attach_reaches {n} (p : Parents n) (c r : Fin n) (hc : p c = c)
    (hr : p r = r) (hne : c ≠ r) (x y : Fin n) :
    Reaches (setParent p c r) y x ↔ Reaches p y x ∨ y = r ∧ Reaches p c x := by
  constructor
  · rintro ⟨i,hi⟩
    rcases attach_iter p c r hr hne x i with h | ⟨h,hreach⟩
    · exact .inl ⟨i,h.symm.trans hi⟩
    · exact .inr ⟨hi.symm.trans h,hreach⟩
  · rintro (h | ⟨rfl,h⟩)
    · exact internal_reaches_of_root_update p (setParent p c r) c y x
        (setParent_other _ _ _) hc h
    · exact reaches_trans _ ⟨1,setParent_same _ _ _⟩
        (reaches_of_root_update p (setParent p c y) c x (setParent_other _ _ _) h)

theorem attach_subtree_other {n} (p : Parents n) (c r v : Fin n) (h : Stabilized p n)
    (hc : p c = c) (hr : p r = r) (hne : c ≠ r) (hv : v ≠ r) :
    subtree (setParent p c r) v = subtree p v := by
  apply eq_of_sublist_ext (List.nodup_finRange n) List.filter_sublist List.filter_sublist
  intro x
  change x ∈ subtree (setParent p c r) v ↔ x ∈ subtree p v
  rw [mem_subtree _ (attach_stabilized p c r h hr hne),mem_subtree _ h,attach_reaches p c r hc hr hne]
  simp [hv]

private theorem detach_iter {n} (p : Parents n) (c : Fin n) (x : Fin n) (i : Nat) :
    Nat.repeat (setParent p c c) i x = Nat.repeat p i x ∨
      (Nat.repeat (setParent p c c) i x = c ∧ Reaches p c x) := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [repeat_step,repeat_step]
    rcases ih with h | ⟨h,hreach⟩
    · rw [h]
      by_cases he : Nat.repeat p i x = c
      · exact .inr ⟨by rw [he,setParent_same],⟨i,he⟩⟩
      · exact .inl (setParent_other _ _ _ _ he)
    · exact .inr ⟨by rw [h,setParent_same],hreach⟩

theorem cut_stabilized {n} (p : Parents n) (c : Fin n) (h : Stabilized p n) :
    Stabilized (setParent p c c) n := by
  intro x
  rcases detach_iter p c x n with he | ⟨he,_⟩
  · rw [he]
    by_cases hc : Nat.repeat p n x = c
    · rw [hc,setParent_same]
    · exact (setParent_other _ _ _ _ hc).trans (h x)
  · rw [he,setParent_same]

theorem cut_reaches_sub {n} (p : Parents n) (c x y : Fin n) :
    Reaches (setParent p c c) y x → Reaches p y x := by
  rintro ⟨i,hi⟩
  rcases detach_iter p c x i with h | ⟨h,hc⟩
  · exact ⟨i,h.symm.trans hi⟩
  · rw [h] at hi
    exact hi ▸ hc

theorem cut_reattach {n} (p : Parents n) (c : Fin n) :
    setParent (setParent p c c) c (p c) = p := by
  funext x
  by_cases hx : x = c
  · subst x
    exact setParent_same _ _ _
  · rw [setParent_other _ _ _ _ hx,setParent_other _ _ _ _ hx]

end GDW

namespace GDW

/-- The weak branch condition without any restriction on root count. -/
def Admissible {n} (G : Graph n) (p : Parents n) :=
  Stabilized p n ∧ ∀ x, p x ≠ x → ∃ y, Reaches p x y ∧ G.edge (p x) y = true

theorem admissible_attach {n} (G : Graph n) (p : Parents n) (c r : Fin n)
    (h : Admissible G p) (hc : p c = c) (hr : p r = r) (hne : c ≠ r)
    (hEdge : ∃ y, Reaches p c y ∧ G.edge r y = true) :
    Admissible G (setParent p c r) := by
  refine ⟨attach_stabilized p c r h.1 hr hne,?_⟩
  intro x hx
  by_cases hxc : x = c
  · subst x
    obtain ⟨y,hy,he⟩ := hEdge
    exact ⟨y,(attach_reaches p c r hc hr hne y c).mpr (.inl hy),by rwa [setParent_same]⟩
  · have hh := setParent_other p c r x hxc
    obtain ⟨y,hy,he⟩ := h.2 x (fun hf => hx (hh.trans hf))
    exact ⟨y,(attach_reaches p c r hc hr hne y x).mpr (.inl hy),by rwa [hh]⟩

theorem admissible_cut {n} (G : Graph n) (p : Parents n) (c r : Fin n)
    (h : Admissible G p) (hc : p c = r) (hr : p r = r) :
    Admissible G (setParent p c c) := by
  by_cases he : c = r
  · subst c
    have heq : setParent p r r = p := by
      funext x
      by_cases hx : x = r
      · subst x; rw [setParent_same,hr]
      · exact setParent_other _ _ _ _ hx
    rw [heq]; exact h
  let q := setParent p c c
  have hq : Stabilized q n := cut_stabilized p c h.1
  have hqr : q r = r := (setParent_other _ _ _ _ (Ne.symm he)).trans hr
  have hrev : setParent q c r = p := hc ▸ cut_reattach p c
  refine ⟨hq,?_⟩
  intro x hx
  have hxc : x ≠ c := fun hh => hx (hh.symm ▸ setParent_same p c c)
  have hxr : x ≠ r := fun hh => hx (hh.symm ▸ hqr)
  have hpx : q x = p x := setParent_other _ _ _ _ hxc
  obtain ⟨y,hy,hy'⟩ := h.2 x (fun he => hx (hpx.trans he))
  rw [← hrev,attach_reaches q c r (setParent_same p c c) hqr he] at hy
  exact ⟨y,hy.elim id (fun h => False.elim (hxr h.1)),by change G.edge (q x) y = true; rwa [hpx]⟩

/-- The branch selected by the fixed neighbor of a marked root. The
selected branch is an external root or a direct child of the mark. -/
def MarkBranch {n} (p : Parents n) (r u c : Fin n) :=
  c ≠ r ∧ Reaches p c u ∧
    (p c = r ∨ p c = c ∧ ¬Reaches p r u)

theorem markBranch_exists {n} (p : Parents n) (r u : Fin n) (h : Stabilized p n)
    (hu : u ≠ r) : ∃ c, MarkBranch p r u c := by
  by_cases hru : Reaches p r u
  · obtain ⟨c,hne,hpc,hcu⟩ := reaches_through_child p hru (Ne.symm hu)
    exact ⟨c,hne,hcu,.inl hpc⟩
  · let c := Nat.repeat p n u
    exact ⟨c,fun he => hru ⟨n,he⟩,⟨n,rfl⟩,.inr ⟨h u,hru⟩⟩

theorem markBranch_unique {n} (p : Parents n) (r u c d : Fin n) (h : Stabilized p n)
    (hc : MarkBranch p r u c) (hd : MarkBranch p r u d) : c = d := by
  rcases hc with ⟨hcn,hcu,hc | ⟨hc,hru⟩⟩ <;>
    rcases hd with ⟨hdn,hdu,hd | ⟨hd,hrud⟩⟩
  · exact unique_child_branch p n h r hcn hdn hc hd hcu hdu
  · exact False.elim (hrud (reaches_trans p ⟨1,hc⟩ hcu))
  · exact False.elim (hru (reaches_trans p ⟨1,hd⟩ hdu))
  · exact (reaches_chain p hcu hdu).elim
      (fun h => (reaches_not_into_fixed p d c hd h).symm)
      (fun h => reaches_not_into_fixed p c d hc h)

/-- When an incident root is attached, the same branch is selected
for the reverse move. -/
theorem markBranch_after_attach {n} (p : Parents n) (r u c : Fin n)
    (hc : MarkBranch p r u c) (hfix : p c = c) (hr : p r = r) :
    MarkBranch (setParent p c r) r u c :=
  ⟨hc.1,(attach_reaches p c r hfix hr hc.1 u c).mpr (.inl hc.2.1),.inl (setParent_same _ _ _)⟩

/-- Cutting the selected child gives an external root with the same
descendant set, so the reverse move selects it again. -/
theorem markBranch_after_cut {n} (p : Parents n) (r u c : Fin n)
    (hc : MarkBranch p r u c) (hchild : p c = r) (hr : p r = r) :
    MarkBranch (setParent p c c) r u c := by
  let q := setParent p c c
  have hq : setParent q c r = p := hchild ▸ cut_reattach p c
  have hqr : q r = r := (setParent_other _ _ _ _ (Ne.symm hc.1)).trans hr
  have hcu := hc.2.1
  rw [← hq,attach_reaches q c r (setParent_same _ _ _) hqr hc.1] at hcu
  have hh := hcu.resolve_right (fun h => hc.1 h.1)
  refine ⟨hc.1,hh,.inr ⟨setParent_same _ _ _,?_⟩⟩
  intro hru
  have h := reaches_chain q hru hh
  exact h.elim (fun h' => hc.1 (reaches_not_into_fixed q c r (setParent_same _ _ _) h'))
    (fun h' => hc.1 (reaches_not_into_fixed q r c hqr h').symm)

end GDW
