module
public import RootAttachment
public import TubingEnumeration
public import SignedSum
public import WeightedEnumeration
@[expose] public section
namespace GDW

def intervalWeight {n} (p : Parents n) (l B : List (Fin n)) (r : Fin n) : Nat :=
  B.countP (descends p l) +
    B.countP (fun x => (p x == x) && decide (orderLabel l x < orderLabel l r))

private theorem countP_replace_one {α : Type} (L : List α) (hL : L.Nodup) (a : α) (ha : a ∈ L)
    (p q : α → Bool) (h : ∀ x ∈ L, x ≠ a → p x = q x) :
    L.countP p + (q a).toNat = L.countP q + (p a).toNat := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hL
    rcases List.mem_cons.mp ha with rfl | ha
    · have hs : L.countP p = L.countP q := by
        apply List.countP_congr
        intro v hv
        rw [h v (List.mem_cons_of_mem _ hv) (fun e => hx (e ▸ hv))]
      simp only [List.countP_cons,hs]
      cases p a <;> cases q a <;> simp <;> omega
    · have hxa : x ≠ a := fun e => hx (e.symm ▸ ha)
      have hhead := h x List.mem_cons_self hxa
      have hr := ih ht ha (fun y hy hne => h y (List.mem_cons_of_mem _ hy) hne)
      simp only [List.countP_cons,hhead]
      cases q x <;> simp <;> omega

theorem weight_attach {n} (p : Parents n) (l B : List (Fin n)) (c r : Fin n)
    (hn : B.Nodup) (hc : c ∈ B) (hp : p c = c) (hne : c ≠ r) :
    intervalWeight (setParent p c r) l B r = intervalWeight p l B r := by
  let q := setParent p c r
  let R (s : Parents n) (x : Fin n) :=
    (s x == x) && decide (orderLabel l x < orderLabel l r)
  have hD := countP_replace_one B hn c hc (descends q l) (descends p l) (by
    intro x _ hx
    simp [descends,q,setParent_other _ _ _ _ hx])
  have hR := countP_replace_one B hn c hc (R q) (R p) (by
    intro x _ hx
    simp [R,q,setParent_other _ _ _ _ hx])
  have hdc : descends p l c = false := by simp [descends,hp]
  have hqc : q c = r := setParent_same _ _ _
  have hrq : R q c = false := by simp [R,hqc,Ne.symm hne]
  have hpq : R p c = descends q l c := by
    apply Bool.eq_iff_iff.mpr
    simp only [R,hp,beq_self_eq_true,Bool.true_and,decide_eq_true_eq,descends_label,hqc]
  rw [hdc] at hD
  rw [hpq,hrq] at hR
  change B.countP (descends q l) + B.countP (R q) =
    B.countP (descends p l) + B.countP (R p)
  simp only [Bool.toNat_false,Nat.add_zero] at hD hR
  omega

theorem weight_update_outside {n} (p : Parents n) (l B : List (Fin n)) (c r t : Fin n)
    (hc : c ∉ B) : intervalWeight (setParent p c r) l B t = intervalWeight p l B t := by
  unfold intervalWeight
  congr 1 <;> apply List.countP_congr <;> intro x hx <;>
    have hne : x ≠ c := fun e => hc (e ▸ hx) <;> simp [descends,setParent_other _ _ _ _ hne]

theorem count_roots_attach {n} (p : Parents n) (c r : Fin n) (hp : p c = c) (hne : c ≠ r) :
    (List.finRange n).countP (fun x => p x == x) =
      (List.finRange n).countP (fun x => setParent p c r x == x) + 1 := by
  have h := countP_replace_one (List.finRange n) (List.nodup_finRange n)
    c (List.mem_finRange c) (fun x => setParent p c r x == x) (fun x => p x == x) (by
      intro x _ hx; rw [setParent_other _ _ _ _ hx])
  have he : (r == c) = false := Bool.eq_false_iff.mpr (fun hh => hne (beq_iff_eq.mp hh).symm)
  simpa [hp,setParent_same,he] using h.symm


def PreservesBlocks {n} (p : Parents n) (P : WPartition n) :=
  ∀ b ∈ P, ∀ x ∈ b.1, p x ∈ b.1

theorem branch_in_block {n} (p : Parents n) (P : WPartition n) (h : PreservesBlocks p P)
    (b : List (Fin n) × Nat) (hb : b ∈ P) (u r c : Fin n) (hu : u ∈ b.1)
    (hc : MarkBranch p r u c) : c ∈ b.1 := by
  obtain ⟨i,hi⟩ := hc.2.1
  have hIter (k : Nat) : Nat.repeat p k u ∈ b.1 := by
    induction k with
    | zero => exact hu
    | succ k ih => exact h b hb _ ih
  exact hi ▸ hIter i

theorem different_blocks_disjoint {n} (G : Graph n) (P : WPartition n) (hP : P ∈ elements G)
    (a b : List (Fin n) × Nat) (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) :
    ∀ x ∈ a.1, x ∉ b.1 := by
  intro x hx hy
  exact hne (only_block_of_vertex P ((weighted_flatten_perm G P hP).symm.nodup
    (List.nodup_finRange n)) ha hb x hx hy)

theorem setParent_preserves_blocks {n} (G : Graph n) (P : WPartition n) (hP : P ∈ elements G)
    (p : Parents n) (hp : PreservesBlocks p P) (b : List (Fin n) × Nat) (hb : b ∈ P)
    (u target : Fin n) (hu : u ∈ b.1) (ht : target ∈ b.1) :
    PreservesBlocks (setParent p u target) P := by
  intro a ha x hx
  by_cases h : x = u
  · subst x
    rw [setParent_same]
    by_cases hbe : b = a
    · exact hbe ▸ ht
    · exact False.elim (different_blocks_disjoint G P hP b a hb ha hbe u hu hx)
  · rw [setParent_other _ _ _ _ h]
    exact hp a ha x hx

theorem weight_cut {n} (p : Parents n) (l B : List (Fin n)) (c r : Fin n)
    (hn : B.Nodup) (hc : c ∈ B) (hp : p c = r) (hne : c ≠ r) :
    intervalWeight (setParent p c c) l B r = intervalWeight p l B r := by
  have h := weight_attach (setParent p c c) l B c r hn hc (setParent_same _ _ _) hne
  have he : setParent (setParent p c c) c r = p := hp ▸ cut_reattach p c
  rw [he] at h
  exact h.symm

theorem neighbor_of_connected_nontrivial {n} (G : Graph n) (S : List (Fin n))
    (hs : connected G S = true) (hlen : 1 < S.length) (r : Fin n) (hr : r ∈ S) :
    ∃ u ∈ S, u ≠ r ∧ G.edge r u = true := by
  obtain ⟨x,hx,u,hu,hn,he⟩ := (connected_cut G S).mp hs |>.2 [r]
    (List.singleton_sublist.mpr hr) (by simp) (by simpa using hlen)
  have hxr : x = r := by simpa using hx
  subst x
  exact ⟨u,hu,by simpa using hn,he⟩

end GDW

namespace GDW
abbrev IntervalState (n : Nat) := Parents n × Parents n

def ValidMarked {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n)
    (s : IntervalState n) :=
  Admissible G s.1 ∧ PreservesBlocks s.1 P ∧
  ∀ b ∈ P, ∃ r ∈ b.1, (∀ v ∈ b.1, s.2 v = r) ∧ s.1 r = r ∧
    intervalWeight s.1 l b.1 r = b.2

def rootCount {n} (p : Parents n) := (List.finRange n).countP fun x => p x == x

def markedSign {n} (s : IntervalState n) := (-1 : Int)^(n - rootCount s.1)

private theorem all_pairs {α β : Type} (A : List α) (B : List β) :
    ∀ p : α × β, p ∈ A.flatMap (fun a => B.map fun b => (a,b)) ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  rintro ⟨a,b⟩
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a',ha,b',hb,rfl,rfl⟩
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨a,ha,b,hb,rfl,rfl⟩

noncomputable def markedStates {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n) :
    List (IntervalState n) := by
  classical
  exact ((allParents n).flatMap (fun p => (allParents n).map fun m => (p,m))).filter
    (fun s => decide (ValidMarked G l P s))

theorem mem_markedStates {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n)
    (s : IntervalState n) : s ∈ markedStates G l P ↔ ValidMarked G l P s := by
  classical
  unfold markedStates
  simp only [List.mem_filter,all_pairs,decide_eq_true_eq]
  exact ⟨And.right, fun hs => ⟨⟨allParents_complete s.1,allParents_complete s.2⟩,hs⟩⟩

theorem markedStates_nodup {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n) :
    (markedStates G l P).Nodup := by
  unfold markedStates
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  refine ⟨fun p _ => List.pairwise_map.mpr ((allParents_nodup n).imp fun h he =>
    h (congrArg Prod.snd he)),(allParents_nodup n).imp ?_⟩
  intro a b hn x hx y hy he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact hn (congrArg Prod.fst he)

private theorem rootCount_le {n} (p : Parents n) : rootCount p ≤ n := by
  have h := (List.filter_sublist (p := fun x => p x == x) (l := List.finRange n)).length_le
  simpa only [rootCount,List.countP_eq_length_filter,List.length_finRange] using h

theorem sign_attach {n} (p : Parents n) (m : Parents n) (c r : Fin n)
    (hc : p c = c) (hne : c ≠ r) : markedSign (setParent p c r,m) = -markedSign (p,m) := by
  have h := count_roots_attach p c r hc hne
  change rootCount p = rootCount (setParent p c r) + 1 at h
  have hp := rootCount_le p
  have he : n - rootCount (setParent p c r) = n - rootCount p + 1 := by omega
  simp only [markedSign,he,Int.pow_succ,Int.mul_neg,Int.mul_one]

theorem sign_cut {n} (p m : Parents n) (c r : Fin n) (hc : p c = r) (hne : c ≠ r) :
    markedSign (setParent p c c,m) = -markedSign (p,m) := by
  have h := sign_attach (setParent p c c) m c r (setParent_same _ _ _) hne
  have he : setParent (setParent p c c) c r = p := hc ▸ cut_reattach p c
  rw [he] at h
  omega

end GDW

namespace GDW
private theorem validMark_update {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n)
    (hP : P ∈ elements G) (s : IntervalState n) (hs : ValidMarked G l P s)
    (b : List (Fin n) × Nat) (hb : b ∈ P) (r c target : Fin n)
    (hr : r ∈ b.1) (hm : ∀ x ∈ b.1, s.2 x = r) (hc : c ∈ b.1) (hne : c ≠ r)
    (ht : target ∈ b.1) (hv : Admissible G (setParent s.1 c target))
    (hwt : intervalWeight (setParent s.1 c target) l b.1 r = intervalWeight s.1 l b.1 r) :
    ValidMarked G l P (setParent s.1 c target,s.2) := by
  refine ⟨hv,setParent_preserves_blocks G P hP s.1 hs.2.1 b hb c target hc ht,?_⟩
  intro a ha
  obtain ⟨v,hva,hma,hfix,hwa⟩ := hs.2.2 a ha
  by_cases he : a = b
  · subst a
    have heq : v = r := (hma v hva).symm.trans (hm v hva)
    subst v
    exact ⟨r,hr,hm,(setParent_other _ _ _ _ (Ne.symm hne)).trans hfix,hwt.trans hwa⟩
  · have hca := different_blocks_disjoint G P hP b a hb ha (Ne.symm he) c hc
    have hc' : v ≠ c := fun h => hca (h ▸ hva)
    exact ⟨v,hva,hma,(setParent_other _ _ _ _ hc').trans hfix,
      (weight_update_outside s.1 l a.1 c target v hca).trans hwa⟩

private noncomputable def pickNeighbor {n} (G : Graph n) (B : List (Fin n)) (r : Fin n) : Fin n := by
  classical
  exact if h : ∃ u ∈ B, u ≠ r ∧ G.edge r u = true then Classical.choose h else r

private theorem pickNeighbor_spec {n} (G : Graph n) (B : List (Fin n)) (r : Fin n)
    (h : ∃ u ∈ B, u ≠ r ∧ G.edge r u = true) :
    pickNeighbor G B r ∈ B ∧ pickNeighbor G B r ≠ r ∧ G.edge r (pickNeighbor G B r) = true := by
  unfold pickNeighbor
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private noncomputable def pickBranch {n} (p : Parents n) (r u : Fin n) : Fin n := by
  classical
  exact if h : ∃ c, MarkBranch p r u c then Classical.choose h else r

private theorem pickBranch_spec {n} (p : Parents n) (r u : Fin n)
    (h : ∃ c, MarkBranch p r u c) : MarkBranch p r u (pickBranch p r u) := by
  unfold pickBranch
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private noncomputable def markedMove {n} (G : Graph n) (B : List (Fin n)) (a : Fin n)
    (s : IntervalState n) : IntervalState n :=
  let r := s.2 a
  let u := pickNeighbor G B r
  let c := pickBranch s.1 r u
  (setParent s.1 c (if s.1 c = r then c else r),s.2)

private theorem move_data {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n) (hP : P ∈ elements G)
    (b : List (Fin n) × Nat) (hb : b ∈ P) (hbLen : 1 < b.1.length) (a : Fin n) (ha : a ∈ b.1)
    (s : IntervalState n) (hs : ValidMarked G l P s) :
    ValidMarked G l P (markedMove G b.1 a s) ∧
    markedMove G b.1 a (markedMove G b.1 a s) = s ∧
    markedSign (markedMove G b.1 a s) = -markedSign s := by
  obtain ⟨r,hr,hm,hfix,_⟩ := hs.2.2 b hb
  have he : s.2 a = r := hm a ha
  let u := pickNeighbor G b.1 r
  let c := pickBranch s.1 r u
  have hconn := List.all_eq_true.mp (List.mem_filter.mp ((mem_elements_iff G P).mp hP).1).2
    b.1 (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hu := pickNeighbor_spec G b.1 r (neighbor_of_connected_nontrivial G b.1 hconn hbLen r hr)
  have hc := pickBranch_spec s.1 r u (markBranch_exists s.1 r u hs.1.1 hu.2.1)
  have hcb := branch_in_block s.1 P hs.2.1 b hb u r c hu.1 hc
  have hnd := (weighted_block_sublist G hP b hb).1.nodup (List.nodup_finRange n)
  have expand (p : Parents n) : markedMove G b.1 a (p,s.2) =
      (setParent p (pickBranch p r u) (if p (pickBranch p r u) = r then pickBranch p r u else r),s.2) := by
    unfold markedMove
    simp only [he,u]
  obtain ⟨p,m⟩ := s
  change m a = r at he
  have hbase := expand p
  change markedMove G b.1 a (p,m) = (setParent p c (if p c = r then c else r),m) at hbase
  rw [hbase]
  by_cases hchild : p c = r
  · rw [ite_eq_left hchild]
    let q := setParent p c c
    have hnew : Admissible G q := admissible_cut G p c r hs.1 hchild hfix
    have hbranch := markBranch_after_cut p r u c hc hchild hfix
    have hsel : pickBranch q r u = c := markBranch_unique q r u _ _ hnew.1
      (pickBranch_spec q r u ⟨c,hbranch⟩) hbranch
    refine ⟨validMark_update G l P hP _ hs b hb r c c hr hm hcb hc.1 hcb hnew
      (weight_cut p l b.1 c r hnd hcb hchild hc.1),?_,sign_cut p m c r hchild hc.1⟩
    rw [expand q,hsel]
    have hnc : q c ≠ r := fun h => hc.1 ((setParent_same p c c).symm.trans h)
    rw [ite_eq_right hnc]
    exact congrArg (fun p => (p,m)) (hchild ▸ cut_reattach p c)
  · rw [ite_eq_right hchild]
    let q := setParent p c r
    have hpc : p c = c := (hc.2.2.resolve_left hchild).1
    have hnew : Admissible G q := admissible_attach G p c r hs.1 hpc hfix hc.1 ⟨u,hc.2.1,hu.2.2⟩
    have hbranch := markBranch_after_attach p r u c hc hpc hfix
    have hsel : pickBranch q r u = c := markBranch_unique q r u _ _ hnew.1
      (pickBranch_spec q r u ⟨c,hbranch⟩) hbranch
    refine ⟨validMark_update G l P hP _ hs b hb r c r hr hm hcb hc.1 hr hnew
      (weight_attach p l b.1 c r hnd hcb hpc hc.1),?_,sign_attach p m c r hpc hc.1⟩
    rw [expand q,hsel,ite_eq_left (setParent_same p c r)]
    congr 1
    funext x
    by_cases hx : x = c
    · subst x; rw [setParent_same,hpc]
    · rw [setParent_other _ _ _ _ hx]
      exact setParent_other _ _ _ _ hx

end GDW

namespace GDW
private theorem sum_of_lengths_le {α : Type} (p : List (List α × Nat))
    (h : ∀ a ∈ p, a.1.length ≤ 1) : (p.map fun a => a.1.length).sum ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    have ha := h a List.mem_cons_self
    have hp := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Every positive rank marked lower interval has zero total signed weight. -/
theorem marked_interval_cancel {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n)
    (hP : P ∈ elements G) (hlen : P.length < n) : ((markedStates G l P).map markedSign).sum = 0 := by
  have hex : ∃ a ∈ P, 1 < a.1.length := by
    apply Classical.byContradiction
    intro hn
    have h := sum_of_lengths_le P (fun a ha => Nat.le_of_not_gt (fun ht => hn ⟨a,ha,ht⟩))
    rw [element_cover G P hP] at h
    omega
  obtain ⟨b,hb,hbLen⟩ := hex
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (weighted_block_sublist G hP b hb).2
  apply signed_involution (markedStates G l P) (markedStates_nodup G l P)
    (markedMove G b.1 a) markedSign
  · intro s hs
    exact (mem_markedStates G l P _).mpr (move_data G l P hP b hb hbLen a ha s
      ((mem_markedStates G l P _).mp hs)).1
  · intro s hs
    exact (move_data G l P hP b hb hbLen a ha s ((mem_markedStates G l P _).mp hs)).2.1
  · intro s hs
    exact (move_data G l P hP b hb hbLen a ha s ((mem_markedStates G l P _).mp hs)).2.2
end GDW
