module
public import GraphForests
public import InducedConnectivity
public import PartitionUniqueness
public import TubingStructure
@[expose] public section
namespace GDW

theorem repeat_step {α : Type} (p : α → α) (i : Nat) (v : α) :
    Nat.repeat p (i+1) v = p (Nat.repeat p i v) := by
  rfl

theorem repeat_add {α : Type} (p : α → α) (i j : Nat) (v : α) :
    Nat.repeat p (i+j) v = Nat.repeat p i (Nat.repeat p j v) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [show i+1+j = (i+j)+1 by omega, repeat_step, repeat_step,ih]

theorem repeat_fixed {α : Type} (p : α → α) (v : α) (h : p v = v) (i : Nat) :
    Nat.repeat p i v = v := by
  induction i with
  | zero => rfl
  | succ i ih => rw [repeat_step,ih,h]

def Stabilized {α : Type} (p : α → α) (n : Nat) :=
  ∀ v, p (Nat.repeat p n v) = Nat.repeat p n v

theorem repeat_saturated {α : Type} (p : α → α) (n : Nat) (h : Stabilized p n)
    (i : Nat) (hi : n ≤ i) (v : α) : Nat.repeat p i v = Nat.repeat p n v := by
  rw [show i = (i-n)+n by omega,repeat_add,repeat_fixed _ _ (h v)]

theorem descendant_iff_reaches {n} {p : Parents n} (h : Stabilized p n) (u v : Fin n) :
    descendant p u v = true ↔ ∃ i, Nat.repeat p i v = u := by
  simp only [descendant,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨i,_,hh⟩
    exact ⟨i,hh⟩
  · rintro ⟨i,hi⟩
    by_cases hn : i ≤ n
    · exact ⟨i,by omega,hi⟩
    · exact ⟨n,by omega,(repeat_saturated p n h i (by omega) v).symm.trans hi⟩

def Reaches {α : Type} (p : α → α) (u v : α) :=
  ∃ i, Nat.repeat p i v = u

theorem reaches_refl {α : Type} (p : α → α) (v : α) : Reaches p v v := ⟨0,rfl⟩

theorem reaches_trans {α : Type} (p : α → α) {u v w : α} :
    Reaches p u v → Reaches p v w → Reaches p u w := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨i+j, by rw [repeat_add,hj,hi]⟩

theorem reaches_chain {α : Type} (p : α → α) {u v w : α} :
    Reaches p u w → Reaches p v w → Reaches p u v ∨ Reaches p v u := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  by_cases he : j ≤ i
  · left
    refine ⟨i-j,?_⟩
    rw [← hj,← repeat_add,show i-j+j = i by omega,hi]
  · right
    refine ⟨j-i,?_⟩
    rw [← hi,← repeat_add,show j-i+i = j by omega,hj]

private theorem periodic_iter {α : Type} (p : α → α) (u : α) (d : Nat)
    (hh : Nat.repeat p d u = u) (m : Nat) : Nat.repeat p (m*d) u = u := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul,repeat_add,hh,ih]

theorem stabilized_antisymm {α : Type} (p : α → α) (n : Nat) (h : Stabilized p n)
    {u v : α} : Reaches p u v → Reaches p v u → u = v := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  by_cases hz : i+j = 0
  · have he : i = 0 := by omega
    subst i
    exact hi.symm
  have hu : Nat.repeat p ((n+1)*(i+j)) u = u := periodic_iter p u (i+j)
    (by rw [repeat_add,hj,hi]) (n+1)
  have hn : n ≤ (n+1)*(i+j) := by
    have := Nat.mul_le_mul_left (n+1) (show 1 ≤ i+j by omega)
    omega
  have hfix : p u = u := by
    rw [repeat_saturated p n h _ hn] at hu
    rw [← hu]
    exact h u
  rw [repeat_fixed _ _ hfix] at hj
  exact hj

theorem weak_stabilized {n} (G : Graph n) (p : Parents n) (h : weak G p = true) :
    Stabilized p n := by
  intro v
  have hh := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 v (by simp)
  exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hh).1

end GDW

namespace GDW
theorem reaches_through_child {α : Type} (p : α → α)
    {u v : α} (hr : Reaches p u v) (hne : u ≠ v) :
    ∃ c, c ≠ u ∧ p c = u ∧ Reaches p c v := by
  obtain ⟨i,hi⟩ := hr
  induction i with
  | zero => exact False.elim (hne hi.symm)
  | succ i ih =>
    let c := Nat.repeat p i v
    by_cases hc : c = u
    · exact ih hc
    · exact ⟨c,hc,hi,⟨i,rfl⟩⟩

theorem unique_child_branch {α : Type} (p : α → α) (n : Nat) (h : Stabilized p n)
    (u : α) {a b v : α} (ha : a ≠ u) (hb : b ≠ u)
    (pa : p a = u) (pb : p b = u) (va : Reaches p a v) (vb : Reaches p b v) :
    a = b := by
  have forward (c d : α) (cn : c ≠ u) (pc : p c = u) (pd : p d = u)
      (hcd : Reaches p c d) : c = d := by
    obtain ⟨k,hk⟩ := hcd
    cases k with
    | zero => exact hk.symm
    | succ k =>
      rw [repeat_add] at hk
      change Nat.repeat p k (p d) = c at hk
      rw [pd] at hk
      exact False.elim (cn (stabilized_antisymm p n h ⟨k,hk⟩ ⟨1,pc⟩))
  rcases reaches_chain p va vb with h₁ | h₂
  · exact forward a b ha pa pb h₁
  · exact (forward b a hb pb pa h₂).symm

end GDW

namespace GDW
def subtree {n} (p : Parents n) (v : Fin n) :=
  (List.finRange n).filter (descendant p v)

theorem mem_subtree {n} (p : Parents n) (h : Stabilized p n) (u v : Fin n) :
    v ∈ subtree p u ↔ Reaches p u v := by
  simp only [subtree,List.mem_filter,List.mem_finRange,true_and]
  exact descendant_iff_reaches h u v

private theorem child_subtree_smaller {n} (p : Parents n) (h : Stabilized p n)
    (v c : Fin n) (hn : c ≠ v) (hp : p c = v) :
    subtree p c ⊆ subtree p v ∧ (subtree p c).length < (subtree p v).length := by
  have hs : subtree p c ⊆ subtree p v := by
    intro x hx
    exact (mem_subtree p h v x).mpr (reaches_trans p ⟨1,hp⟩ ((mem_subtree p h c x).mp hx))
  have hv : v ∉ subtree p c := fun hvc => hn (stabilized_antisymm p n h
    ((mem_subtree p h c v).mp hvc) ⟨1,hp⟩)
  have hnd : (subtree p c).Nodup := (List.nodup_finRange n).filter _
  have hn' := List.nodup_cons.mpr ⟨hv,hnd⟩
  have hl := hn'.length_le_of_subset (l₂ := subtree p v) (by
    intro y hy
    exact (List.mem_cons.mp hy).elim
      (fun he => he.symm ▸ (mem_subtree p h v v).mpr (reaches_refl p v)) (fun hy => hs hy))
  simp only [List.length_cons] at hl
  exact ⟨hs,by omega⟩

/-- The weak branch condition without any restriction on root count. -/
def Admissible {n} (G : Graph n) (p : Parents n) :=
  Stabilized p n ∧ ∀ x, p x ≠ x → ∃ y, Reaches p x y ∧ G.edge (p x) y = true

/-- The edge-to-branch condition on the parent map implies that every
descendant set is connected. This supplies the invariant needed for the
weak-tree interpretation of the executable forest definition. -/
theorem admissible_subtree_connected {n} (G : Graph n) (p : Parents n) (hadm : Admissible G p)
    (v : Fin n) : connected G (subtree p v) = true := by
  have h := hadm.1
  suffices h' : ∀ k (v : Fin n), (subtree p v).length = k → connected G (subtree p v) = true from
    h' _ v rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hv
    let children := (List.finRange n).filter fun c => c != v && p c == v
    let branches := children.map (subtree p)
    exact connected_of_branches G _ v ((mem_subtree p h v v).mpr (reaches_refl p v)) branches
      ((List.nodup_finRange n).filter _) (by
        intro a ha
        by_cases hn : a = v
        · exact .inl hn
        · obtain ⟨c,hc,hpc,hca⟩ := reaches_through_child p ((mem_subtree p h v a).mp ha) (Ne.symm hn)
          have hmem : c ∈ children := List.mem_filter.mpr ⟨by simp,by simp [hc,hpc]⟩
          exact .inr ⟨_,List.mem_map.mpr ⟨c,hmem,rfl⟩,(mem_subtree p h c a).mpr hca⟩)
      (by
        intro b hb
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
        have hchild := (List.mem_filter.mp hc).2
        simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hchild
        obtain ⟨hn,hpc⟩ := hchild
        obtain ⟨hs,hl⟩ := child_subtree_smaller p h v c hn hpc
        refine ⟨ih _ (hv ▸ hl) c rfl,hs,?_⟩
        obtain ⟨x,hx,he⟩ := hadm.2 c (fun hf => hn (hf.symm.trans hpc))
        exact ⟨x,(mem_subtree p h c x).mpr hx,hpc ▸ he⟩)

theorem weak_admissible {n} (G : Graph n) (p : Parents n) (hw : weak G p = true) : Admissible G p := by
  have h := weak_stabilized G p hw
  refine ⟨h,?_⟩
  intro v hv
  have hh := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hw).2 v (by simp))
  have ht := ((Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hh).2).resolve_left
    (fun h => hv (beq_iff_eq.mp h))
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp ht
  obtain ⟨hu',he⟩ := (Bool.and_eq_true _ _).mp hu
  exact ⟨u,(descendant_iff_reaches h v u).mp hu',he⟩

theorem weak_subtree_connected {n} (G : Graph n) (p : Parents n) (hw : weak G p = true)
    (v : Fin n) : connected G (subtree p v) = true :=
  admissible_subtree_connected G p (weak_admissible G p hw) v

end GDW

namespace GDW
/-- For an ordinary forest a child subtree is exactly a component of
its parent's descendant set with the parent deleted. -/
theorem ordinary_child_component {n} (G : Graph n) (p : Parents n) (hw : weak G p = true)
    (ho : ordinary G p = true) (v c : Fin n) (hn : c ≠ v) (hc : p c = v) :
    subtree p c ∈ inducedComponents G ((subtree p v).filter (· != v)) := by
  have h := weak_stabilized G p hw
  let U := (subtree p v).filter (· != v)
  let C := subtree p c
  have hU : U.Sublist (List.finRange n) := List.filter_sublist.trans List.filter_sublist
  have hUd : U.Nodup := hU.nodup (List.nodup_finRange n)
  have hC : C.Sublist U := by
    apply sublist_of_subset_canonical (List.nodup_finRange n) List.filter_sublist hU
    intro x hx
    have hv := (child_subtree_smaller p h v c hn hc).1 hx
    have hxv : x ≠ v := by
      intro he
      subst x
      exact hn (stabilized_antisymm p n h ((mem_subtree p h c v).mp hx) ⟨1,hc⟩)
    exact List.mem_filter.mpr ⟨hv,bne_iff_ne.mpr hxv⟩
  obtain ⟨b,hb,hs,_⟩ := induced_localize G U C hUd hC (weak_subtree_connected G p hw c)
  have hbSpec := induced_spec G U b hb
  have hcm : c ∈ C := (mem_subtree p h c c).mpr (reaches_refl p c)
  have no_cross (x y : Fin n) (hx : x ∈ C) (hy : y ∈ U) (hyn : y ∉ C) :
      G.edge x y = false := by
    cases he : G.edge x y
    · rfl
    · have hy' := List.mem_filter.mp hy
      obtain ⟨d,hd,hpd,hdy⟩ := reaches_through_child p ((mem_subtree p h v y).mp hy'.1)
        (fun e => (bne_iff_ne.mp hy'.2) e.symm)
      have hdn : d ≠ c := fun e => hyn ((mem_subtree p h c y).mpr (e ▸ hdy))
      have hxo := (mem_subtree p h c x).mp hx
      have hrel := List.all_eq_true.mp (List.all_eq_true.mp ho x (by simp)) y (by simp)
      simp only [he,Bool.not_true,Bool.false_or,Bool.or_eq_true] at hrel
      rcases hrel with hxy | hyx
      · have hcy := reaches_trans p hxo ((mem_subtree p h x y).mp (List.mem_filter.mpr ⟨by simp,hxy⟩))
        exact False.elim (hdn (unique_child_branch p n h v hd hn hpd hc hdy hcy))
      · have hdx := reaches_trans p hdy ((mem_subtree p h y x).mp (List.mem_filter.mpr ⟨by simp,hyx⟩))
        exact False.elim (hdn (unique_child_branch p n h v hd hn hpd hc hdx hxo))
  have hbc : b ⊆ C := by
    intro x hx
    apply List.contains_iff_mem.mp
    apply connected_stays_on_side G b hbSpec.2 C.contains (hs.subset hcm) hx
      (List.contains_iff_mem.mpr hcm)
    intro a ha y hy hpa hpy
    exact no_cross a y (List.contains_iff_mem.mp hpa) (hbSpec.1.subset hy)
      (fun hh => Bool.noConfusion (hpy.symm.trans (List.contains_iff_mem.mpr hh)))
  have he : b = C := eq_of_sublist_ext hUd hbSpec.1 hC
    (fun _ => ⟨fun hx => hbc hx,fun hx => hs.subset hx⟩)
  change C ∈ inducedComponents G U
  rwa [← he]
end GDW

namespace GDW
def roots {n} (p : Parents n) := (List.finRange n).filter fun v => p v == v

theorem mem_roots {n} (p : Parents n) (r : Fin n) : r ∈ roots p ↔ p r = r := by
  simp [roots]

private theorem unique_root {n} (p : Parents n) (h : Stabilized p n)
    (a b x : Fin n) (ha : a ∈ roots p) (hb : b ∈ roots p)
    (hax : x ∈ subtree p a) (hbx : x ∈ subtree p b) : a = b := by
  have fa := (mem_roots p a).mp ha
  have fb := (mem_roots p b).mp hb
  rcases reaches_chain p ((mem_subtree p h a x).mp hax) ((mem_subtree p h b x).mp hbx) with
    ⟨i,hi⟩ | ⟨j,hj⟩
  · rw [repeat_fixed _ _ fb] at hi
    exact hi.symm
  · rw [repeat_fixed _ _ fa] at hj
    exact hj

theorem root_subtrees_perm {n} (p : Parents n) (h : Stabilized p n) :
    (((roots p).map (subtree p)).flatten).Perm (List.finRange n) := by
  have hnd : (roots p).Nodup := (List.nodup_finRange n).filter _
  have hn : ((List.map (subtree p) (roots p)).flatten).Nodup := by
    rw [List.Nodup,List.pairwise_flatten,List.pairwise_map]
    refine ⟨?_,hnd.imp_of_mem ?_⟩
    · intro b _
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp ‹b ∈ List.map (subtree p) (roots p)›
      exact (List.nodup_finRange n).filter _
    · intro a b ha hb hn x hx y hy he
      subst y
      exact hn (unique_root p h a b x ha hb hx hy)
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange n)).mpr
  intro x
  simp only [List.mem_finRange,iff_true,List.mem_flatten,List.mem_map]
  let r := Nat.repeat p n x
  exact ⟨subtree p r,⟨r,(mem_roots p r).mpr (h x),rfl⟩,(mem_subtree p h r x).mpr ⟨n,rfl⟩⟩

/-- The weak forest's root subtrees are the connected components. -/
theorem weak_roots_components {n} (G : Graph n) (p : Parents n) (hw : weak G p = true) :
    ((roots p).map (subtree p)).Perm (components G) := by
  have h := weak_stabilized G p hw
  let L := (roots p).map (subtree p)
  obtain ⟨B,hB,hBL⟩ := partitions_complete _ (List.nodup_finRange n) L (root_subtrees_perm p h) (by
    intro b hb
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨List.filter_sublist,List.ne_nil_of_mem ((mem_subtree p h r r).mpr (reaches_refl p r))⟩)
  have hBC : B ∈ (partitions (List.finRange n)).filter (fun p => p.all (connected G)) :=
    List.mem_filter.mpr ⟨hB,List.all_eq_true.mpr (by
      intro b hb
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp (hBL.mem_iff.mp hb)
      exact weak_subtree_connected G p hw r)⟩
  have hlen : B.length = (components G).length := by
    rw [hBL.length_eq,List.length_map]
    rw [roots,← List.countP_eq_length_filter]
    exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hw).1
  exact hBL.symm.trans (bond_partition_minimum G hBC hlen)
end GDW

namespace GDW
theorem subtree_subset_ancestor {n} (p : Parents n) (h : Stabilized p n)
    (a b : Fin n) (hab : Reaches p a b) : subtree p b ⊆ subtree p a := by
  intro x hx
  exact (mem_subtree p h a x).mpr (reaches_trans p hab ((mem_subtree p h b x).mp hx))

theorem subtree_injective {n} (p : Parents n) (h : Stabilized p n) :
    ∀ a b, subtree p a = subtree p b → a = b := by
  intro a b he
  have ha := (mem_subtree p h a a).mpr (reaches_refl p a)
  have hb := (mem_subtree p h b b).mpr (reaches_refl p b)
  exact stabilized_antisymm p n h ((mem_subtree p h a b).mp (he.symm ▸ hb))
    ((mem_subtree p h b a).mp (he ▸ ha))

theorem nonroot_not_component {n} (G : Graph n) (p : Parents n) (hw : weak G p = true)
    (c : Fin n) (hc : p c ≠ c) : subtree p c ∉ components G := by
  intro hcomp
  have h := weak_stabilized G p hw
  let r := Nat.repeat p n c
  have hr : r ∈ roots p := (mem_roots p r).mpr (h c)
  have hrc : c ∈ subtree p r := (mem_subtree p h r c).mpr ⟨n,rfl⟩
  have hcc : c ∈ subtree p c := (mem_subtree p h c c).mpr (reaches_refl p c)
  have hcomp' : subtree p r ∈ components G := (weak_roots_components G p hw).mem_iff.mp
    (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have he : subtree p r = subtree p c := components_unique G c hcomp' hcomp hrc hcc
  have hr' := subtree_injective p h r c he
  exact hc (hr' ▸ (mem_roots p r).mp hr)

theorem ordinary_subtrees_compatible {n} (G : Graph n) (p : Parents n) (hw : weak G p = true)
    (ho : ordinary G p = true) (a b : Fin n) : compatible G (subtree p a) (subtree p b) = true := by
  have h := weak_stabilized G p hw
  have hsub (x y : Fin n) (hxy : Reaches p y x) : (subtree p x).all (subtree p y).contains = true :=
    List.all_eq_true.mpr (fun _ hx => List.contains_iff_mem.mpr (subtree_subset_ancestor p h y x hxy hx))
  unfold compatible
  by_cases h₁ : Reaches p b a
  · simp only [hsub a b h₁,Bool.true_or]
  by_cases h₂ : Reaches p a b
  · simp only [hsub b a h₂,Bool.or_true,Bool.true_or]
  have hh : ((subtree p a).all fun x => (subtree p b).all fun y => x != y && !G.edge x y) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    have haa := (mem_subtree p h a x).mp hx
    have hbb := (mem_subtree p h b y).mp hy
    apply (Bool.and_eq_true _ _).mpr
    constructor
    · apply bne_iff_ne.mpr
      intro he
      subst y
      exact (reaches_chain p haa hbb).elim h₂ h₁
    · apply (Bool.not_eq_true' _).mpr
      apply Bool.eq_false_iff.mpr
      intro he
      have hrel := List.all_eq_true.mp (List.all_eq_true.mp ho x (by simp)) y (by simp)
      simp only [he,Bool.not_true,Bool.false_or,Bool.or_eq_true] at hrel
      rcases hrel with hxy | hyx
      · have hxy' := (descendant_iff_reaches h x y).mp hxy
        exact (reaches_chain p (reaches_trans p haa hxy') hbb).elim h₂ h₁
      · have hyx' := (descendant_iff_reaches h y x).mp hyx
        exact (reaches_chain p haa (reaches_trans p hbb hyx')).elim h₂ h₁
  simp only [hh,Bool.or_true]
end GDW

namespace GDW

def properTubes {n} (G : Graph n) :=
  (subsets (List.finRange n)).filter fun b => connected G b && !(components G).contains b

def retainedTubes {n} (G : Graph n) (p : Parents n) (keep : Fin n → Bool) :=
  let kept := ((List.finRange n).filter fun v => decide (p v ≠ v) && keep v).map (subtree p)
  (properTubes G).filter kept.contains

/-- Retaining any subfamily of the nonroot descendant sets of an ordinary
forest gives a tubing in the exact face enumeration of the Challenge. -/
theorem retainedTubes_is_tubing {n} (G : Graph n) (p : Parents n) (keep : Fin n → Bool)
    (hw : weak G p = true) (ho : ordinary G p = true) :
    retainedTubes G p keep ∈ ((subsets (properTubes G)).filter fun f =>
      f.all fun a => f.all (compatible G a)) := by
  apply List.mem_filter.mpr
  refine ⟨(mem_subsets_iff _ _).mpr List.filter_sublist,?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.mem_filter.mp hb).2)
  exact ordinary_subtrees_compatible G p hw ho x y

theorem retainedTubes_perm {n} (G : Graph n) (p : Parents n) (keep : Fin n → Bool)
    (hw : weak G p = true) :
    (retainedTubes G p keep).Perm
      (((List.finRange n).filter fun v => decide (p v ≠ v) && keep v).map (subtree p)) := by
  let K := ((List.finRange n).filter fun v => decide (p v ≠ v) && keep v).map (subtree p)
  have ht : (properTubes G).Nodup := (subset_nodup _ (List.nodup_finRange n)).filter _
  have hk : K.Nodup := by
    apply List.pairwise_map.mpr
    exact ((List.nodup_finRange n).filter _).imp (fun hn he =>
      hn (subtree_injective p (weak_stabilized G p hw) _ _ he))
  apply (List.perm_ext_iff_of_nodup (ht.filter _) hk).mpr
  intro b
  constructor
  · exact fun h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · intro h
    obtain ⟨v,hv,he⟩ := List.mem_map.mp h
    have hv' := (List.mem_filter.mp hv).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv'
    apply List.mem_filter.mpr
    refine ⟨?_, List.contains_iff_mem.mpr h⟩
    rw [← he]
    apply List.mem_filter.mpr
    refine ⟨(mem_subsets_iff _ _).mpr List.filter_sublist,?_⟩
    exact (Bool.and_eq_true _ _).mpr ⟨weak_subtree_connected G p hw v, (Bool.not_eq_true' _).mpr
      (Bool.eq_false_iff.mpr (fun hh => nonroot_not_component G p hw v hv'.1 (List.contains_iff_mem.mp hh)))⟩

end GDW

namespace GDW
/-- A vertex is uncovered inside a subtree when no retained tube
strictly within that subtree contains the vertex. -/
def locallyUncovered {n} (p : Parents n) (keep : Fin n → Bool) (r x : Fin n) :=
  ∀ c, c ≠ r → Reaches p r c → keep c = true → ¬Reaches p c x

theorem root_locally_uncovered {n} (p : Parents n) (h : Stabilized p n)
    (keep : Fin n → Bool) (r : Fin n) : locallyUncovered p keep r r := by
  intro c hcr hrc _ hcr'
  exact hcr (stabilized_antisymm p n h hcr' hrc)

/-- If omitted child edges are descents, the original root is the
highest-labeled uncovered vertex. This is the inverse rule for refinement. -/
theorem omitted_descents_root_max {n} (p : Parents n) (keep : Fin n → Bool)
    (label : Fin n → Nat) (r x : Fin n)
    (hdesc : ∀ c, p c ≠ c → keep c = false → label c < label (p c))
    (hreach : Reaches p r x) (hx : locallyUncovered p keep r x) : label x ≤ label r := by
  obtain ⟨k,hk⟩ := hreach
  induction k generalizing x with
  | zero =>
    change x = r at hk
    rw [hk]; exact Nat.le_refl _
  | succ k ih =>
    by_cases he : x = r
    · rw [he]; exact Nat.le_refl _
    have hn : p x ≠ x := by
      intro hh
      rw [repeat_fixed _ _ hh] at hk
      exact he hk
    have hm : keep x = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      exact hx x he ⟨k+1,hk⟩ hh (reaches_refl p x)
    have hl : locallyUncovered p keep r (p x) := by
      intro c hcr hrc hkeep hc
      exact hx c hcr hrc hkeep (reaches_trans p hc ⟨1,rfl⟩)
    rw [repeat_add] at hk
    exact Nat.le_trans (Nat.le_of_lt (hdesc x hn hm)) (ih (p x) hl hk)

end GDW

namespace GDW
theorem retained_subtree_mem {n} (G : Graph n) (p : Parents n) (keep : Fin n → Bool)
    (hw : weak G p = true) (v : Fin n) :
    subtree p v ∈ retainedTubes G p keep ↔ p v ≠ v ∧ keep v = true := by
  have hp := retainedTubes_perm G p keep hw
  rw [hp.mem_iff]
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := List.mem_map.mp h
    have hh := subtree_injective p (weak_stabilized G p hw) c v he
    subst c
    simpa only [List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq] using hc
  · intro h
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr
      ⟨by simp,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true h.1,h.2⟩⟩,rfl⟩

theorem uncovered_iff_tubes {n} (G : Graph n) (p : Parents n) (keep : Fin n → Bool)
    (hw : weak G p = true) (r x : Fin n) :
    locallyUncovered p keep r x ↔
      ∀ b ∈ retainedTubes G p keep, b ⊆ subtree p r → b ≠ subtree p r → x ∉ b := by
  have h := weak_stabilized G p hw
  constructor
  · intro hu b hb hsub hne hx
    obtain ⟨c,hc,he⟩ := List.mem_map.mp ((retainedTubes_perm G p keep hw).mem_iff.mp hb)
    subst b
    have hcr : c ≠ r := fun he => hne (congrArg (subtree p) he)
    have hrc := (mem_subtree p h r c).mp (hsub ((mem_subtree p h c c).mpr (reaches_refl p c)))
    have hk := (retained_subtree_mem G p keep hw c).mp hb |>.2
    exact hu c hcr hrc hk ((mem_subtree p h c x).mp hx)
  · intro hu c hcr hrc hk hcx
    have hn : p c ≠ c := by
      intro hf
      obtain ⟨i,hi⟩ := hrc
      rw [repeat_fixed _ _ hf] at hi
      exact hcr hi
    have hb := (retained_subtree_mem G p keep hw c).mpr ⟨hn,hk⟩
    exact hu (subtree p c) hb (subtree_subset_ancestor p h r c hrc)
      (fun he => hcr (subtree_injective p h c r he)) ((mem_subtree p h c x).mpr hcx)

theorem roots_equal_on_tubing {n} (G : Graph n) (p q : Parents n)
    (kp kq : Fin n → Bool) (label : Fin n → Nat)
    (hlabel : ∀ a b, label a = label b → a = b)
    (hp : weak G p = true) (hq : weak G q = true)
    (hdp : ∀ c, p c ≠ c → kp c = false → label c < label (p c))
    (hdq : ∀ c, q c ≠ c → kq c = false → label c < label (q c))
    (hT : retainedTubes G p kp = retainedTubes G q kq)
    (a b : Fin n) (hsub : subtree p a = subtree q b) : a = b := by
  have hs := weak_stabilized G p hp
  have ht := weak_stabilized G q hq
  have huv (x : Fin n) : locallyUncovered p kp a x ↔ locallyUncovered q kq b x := by
    rw [uncovered_iff_tubes G p kp hp,uncovered_iff_tubes G q kq hq,hT,hsub]
  have ha := (mem_subtree p hs a a).mpr (reaches_refl p a)
  have hb := (mem_subtree q ht b b).mpr (reaches_refl q b)
  have hab := omitted_descents_root_max q kq label b a hdq
    ((mem_subtree q ht b a).mp (hsub ▸ ha)) ((huv a).mp (root_locally_uncovered p hs kp a))
  have hba := omitted_descents_root_max p kp label a b hdp
    ((mem_subtree p hs a b).mp (hsub.symm ▸ hb)) ((huv b).mpr (root_locally_uncovered q ht kq b))
  exact hlabel a b (Nat.le_antisymm hab hba)
end GDW

namespace GDW
/-- A tubing can be obtained from at most one ordinary forest by deleting
only descending edges. The retained edge set is also uniquely determined. -/
theorem tubing_refinement_injective {n} (G : Graph n) (p q : Parents n)
    (kp kq : Fin n → Bool) (label : Fin n → Nat)
    (hlabel : ∀ a b, label a = label b → a = b)
    (hp : weak G p = true) (hq : weak G q = true)
    (hop : ordinary G p = true) (hoq : ordinary G q = true)
    (hdp : ∀ c, p c ≠ c → kp c = false → label c < label (p c))
    (hdq : ∀ c, q c ≠ c → kq c = false → label c < label (q c))
    (hT : retainedTubes G p kp = retainedTubes G q kq) :
    p = q ∧ ∀ v, p v ≠ v → kp v = kq v := by
  have hp' := weak_stabilized G p hp
  have hq' := weak_stabilized G q hq
  have sameRoot (a b : Fin n) (hs : subtree p a = subtree q b) : a = b :=
    roots_equal_on_tubing G p q kp kq label hlabel hp hq hdp hdq hT a b hs
  have sameWithin (k : Nat) (r x : Fin n)
      (hk : (subtree p r).length = k) (hs : subtree p r = subtree q r)
      (hx : x ∈ subtree p r) (hn : x ≠ r) : p x = q x := by
    induction k using Nat.strongRecOn generalizing r x with
    | ind k ih =>
      obtain ⟨c,hc,hpc,hcx⟩ := reaches_through_child p ((mem_subtree p hp' r x).mp hx) (Ne.symm hn)
      obtain ⟨d,hd,hqd,hdx⟩ := reaches_through_child q ((mem_subtree q hq' r x).mp (hs ▸ hx)) (Ne.symm hn)
      have hCp := ordinary_child_component G p hp hop r c hc hpc
      have hCq := ordinary_child_component G q hq hoq r d hd hqd
      rw [← hs] at hCq
      have hpx := (mem_subtree p hp' c x).mpr hcx
      have hqx := (mem_subtree q hq' d x).mpr hdx
      have hU : ((subtree p r).filter (· != r)).Nodup :=
        ((List.nodup_finRange n).filter _).filter _
      have hchild : subtree p c = subtree q d :=
        induced_unique G _ hU x hCp hCq hpx hqx
      have hes := sameRoot c d hchild
      subst d
      by_cases he : x = c
      · subst x
        exact hpc.trans hqd.symm
      · exact ih _ (hk ▸ (child_subtree_smaller p hp' r c hc hpc).2) c x rfl hchild hpx he
  have heq : p = q := by
    funext x
    let a := Nat.repeat p n x
    let b := Nat.repeat q n x
    have ha := (mem_roots p a).mpr (hp' x)
    have hb := (mem_roots q b).mpr (hq' x)
    have hax := (mem_subtree p hp' a x).mpr ⟨n,rfl⟩
    have hbx := (mem_subtree q hq' b x).mpr ⟨n,rfl⟩
    have hcompA := (weak_roots_components G p hp).mem_iff.mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
    have hcompB := (weak_roots_components G q hq).mem_iff.mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
    have hs := components_unique G x hcompA hcompB hax hbx
    have he := sameRoot a b hs
    by_cases hh : x = a
    · have hp0 := (mem_roots p a).mp ha
      have hq0 := he.symm ▸ (mem_roots q b).mp hb
      exact hh ▸ (hp0.trans hq0.symm)
    · exact sameWithin _ a x rfl (he.symm ▸ hs) hax hh
  refine ⟨heq,?_⟩
  subst q
  intro v hv
  apply Bool.eq_iff_iff.mpr
  rw [← (and_iff_right hv : (p v ≠ v ∧ kp v = true) ↔ kp v = true),
    ← (and_iff_right hv : (p v ≠ v ∧ kq v = true) ↔ kq v = true),
    ← retained_subtree_mem G p kp hp, ← retained_subtree_mem G p kq hq, hT]
end GDW

namespace GDW
private theorem countP_partition {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun v => p v && q v) + xs.countP (fun v => p v && !q v) = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] <;> omega

/-- Omitted edges account for the face dimension in the tubing sum. -/
theorem retainedTubes_dimension {n} (G : Graph n) (p : Parents n) (keep : Fin n → Bool)
    (hp : weak G p = true) :
    n - (components G).length - (retainedTubes G p keep).length =
      (List.finRange n).countP (fun v => decide (p v ≠ v) && !keep v) := by
  rw [(retainedTubes_perm G p keep hp).length_eq,List.length_map,← List.countP_eq_length_filter]
  have hroots := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp).1
  have hnonroot := countP_partition (List.finRange n) (fun _ => true) (fun v => p v == v)
  have hc : (List.finRange n).countP (fun _ => true) = n := by
    rw [List.countP_eq_length_filter,List.filter_eq_self.mpr (by simp),List.length_finRange]
  simp only [Bool.true_and,hroots,hc] at hnonroot
  have hneg : (fun v => !(p v == v)) = (fun v => decide (p v ≠ v)) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp
  rw [hneg] at hnonroot
  have hsum := countP_partition (List.finRange n) (fun v => decide (p v ≠ v)) keep
  omega
end GDW

namespace GDW
/-- For a parent map on n vertices, eventual arrival at fixed points
implies that n iterations already suffice. -/
theorem stabilized_of_eventually_fixed {n} (p : Parents n)
    (h : ∀ v, ∃ i, p (Nat.repeat p i v) = Nat.repeat p i v) : Stabilized p n := by
  intro v
  apply Classical.byContradiction
  intro hn
  let walk := (List.range (n+1)).map fun i => Nat.repeat p i v
  have hwalk : walk.Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range (n := n+1)).imp_of_mem
    intro i j hi hj hij he
    have hend := List.mem_range.mp hj
    let x := Nat.repeat p i v
    have hperiod : Nat.repeat p (j-i) x = x := by
      change Nat.repeat p (j-i) (Nat.repeat p i v) = Nat.repeat p i v
      rw [← repeat_add,show j-i+i = j by omega,he]
    obtain ⟨k,hk⟩ := h x
    have hl : k ≤ (k+1)*(j-i) := by
      have := Nat.mul_le_mul_left (k+1) (show 1 ≤ j-i by omega)
      omega
    have hrep := periodic_iter p x (j-i) hperiod (k+1)
    rw [show (k+1)*(j-i) = ((k+1)*(j-i)-k)+k by omega,repeat_add,repeat_fixed _ _ hk] at hrep
    have hfix : p x = x := by rwa [hrep] at hk
    have heq : Nat.repeat p n v = x := by
      calc
        Nat.repeat p n v = Nat.repeat p ((n-i)+i) v := congrArg (fun k => Nat.repeat p k v) (by omega)
        _ = Nat.repeat p (n-i) x := repeat_add p (n-i) i v
        _ = x := repeat_fixed _ _ hfix _
    exact hn (heq.symm ▸ hfix)
  have hlen := hwalk.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simp [walk] at hlen
  omega

end GDW

namespace GDW
/-- Reaching a target only uses parent pointers before the walk first
visits the target. This permits changing the parent of an attached root. -/
theorem reaches_agree_until {α : Type} (p q : α → α) (u v : α)
    (h : Reaches p u v)
    (hagree : ∀ x, Reaches p x v → Reaches p u x → x ≠ u → q x = p x) :
    Reaches q u v := by
  obtain ⟨k,hk⟩ := h
  induction k generalizing v with
  | zero =>
    change v = u at hk
    subst v
    exact reaches_refl q u
  | succ k ih =>
    by_cases hv : v = u
    · subst v
      exact reaches_refl q u
    have hpq := hagree v (reaches_refl p v) ⟨k+1,hk⟩ hv
    rw [repeat_add] at hk
    obtain ⟨i,hi⟩ := ih (p v) (fun x h₁ h₂ hn => hagree x
      (reaches_trans p h₁ ⟨1,rfl⟩) h₂ hn) hk
    refine ⟨i+1,?_⟩
    rw [repeat_add]
    change Nat.repeat q i (q v) = u
    rwa [hpq]

theorem reaches_of_root_update {α : Type} (p q : α → α) (r v : α)
    (hagree : ∀ x, x ≠ r → q x = p x)
    (hr : Reaches p r v) : Reaches q r v :=
  reaches_agree_until p q r v hr (fun x _ _ hn => hagree x hn)

/-- Attaching a previously fixed root preserves every internal ancestor
relation in the subtree. The new edge is used only past the old root. -/
theorem internal_reaches_of_root_update {α : Type} (p q : α → α) (r u v : α)
    (hagree : ∀ x, x ≠ r → q x = p x) (hfixed : p r = r)
    (h : Reaches p u v) : Reaches q u v := by
  apply reaches_agree_until p q u v h
  intro x _ hux hne
  apply hagree x
  intro he
  subst x
  obtain ⟨i,hi⟩ := hux
  rw [repeat_fixed _ _ hfixed] at hi
  exact hne hi
end GDW
