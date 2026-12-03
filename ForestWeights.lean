module
public import MarkedIntervals
public import RootRanks
@[expose] public section
namespace GDW

def weightedSubtree {n} (p : Parents n) (l : List (Fin n)) (r : Fin n) : List (Fin n) × Nat :=
  (subtree p r,(subtree p r).countP (descends p l))

def forestBlocks {n} (p : Parents n) (l : List (Fin n)) :=
  (roots p).map (weightedSubtree p l)

def ForestFor {n} (G : Graph n) (l : List (Fin n)) (q : WPartition n) (p : Parents n) :=
  Admissible G p ∧ (forestBlocks p l).Perm q

private theorem subtree_weight_lt {n} (p : Parents n) (l : List (Fin n)) (h : Stabilized p n)
    (r : Fin n) (hr : p r = r) : (subtree p r).countP (descends p l) < (subtree p r).length := by
  let s := subtree p r
  have hm : r ∈ s := (mem_subtree p h r r).mpr (reaches_refl p r)
  have hn : r ∉ s.filter (descends p l) := by
    intro hx
    exact descends_nonroot p l r (List.mem_filter.mp hx).2 hr
  have hsub : (s.filter (descends p l)).Sublist s := List.filter_sublist
  have hl := hsub.length_le
  rw [List.countP_eq_length_filter]
  apply Nat.lt_of_le_of_ne hl
  intro he
  exact hn ((hsub.eq_of_length he).symm ▸ hm)

theorem forestBlocks_valid {n} (G : Graph n) (p : Parents n) (l : List (Fin n))
    (hadm : Admissible G p) :
    ∀ a ∈ forestBlocks p l, a.1.Sublist (List.finRange n) ∧ connected G a.1 = true ∧ a.2 < a.1.length := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  exact ⟨List.filter_sublist,admissible_subtree_connected G p hadm r,
    subtree_weight_lt p l hadm.1 r ((mem_roots p r).mp hr)⟩

theorem forestPartition_exists {n} (G : Graph n) (p : Parents n) (l : List (Fin n))
    (hadm : Admissible G p) :
    ∃ q ∈ elements G, ForestFor G l q p ∧
      ∀ r ∈ elements G, ForestFor G l r p → r = q := by
  have hp : ((forestBlocks p l).map Prod.fst).flatten.Perm (List.finRange n) := by
    simpa only [forestBlocks,List.map_map,Function.comp_def,weightedSubtree] using root_subtrees_perm p hadm.1
  obtain ⟨q,hq,hq',hu⟩ := canonical_weighted_partition G _ hp (forestBlocks_valid G p l hadm)
  exact ⟨q,hq,⟨hadm,hq'.symm⟩,fun r hr hf => hu r hr hf.2.symm⟩

theorem rootCount_forestFor {n} (G : Graph n) (l : List (Fin n)) (q : WPartition n)
    (p : Parents n) (h : ForestFor G l q p) : rootCount p = q.length := by
  rw [← h.2.length_eq,forestBlocks,List.length_map,roots,rootCount,List.countP_eq_length_filter]

theorem weight_sum_forestFor {n} (G : Graph n) (l : List (Fin n)) (q : WPartition n)
    (p : Parents n) (h : ForestFor G l q p) :
    (q.map Prod.snd).sum = (List.finRange n).countP (descends p l) := by
  have sumEq {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp only [List.sum_cons]; omega
    | trans _ _ h h' => exact h.trans h'
  rw [← sumEq (h.2.map Prod.snd),forestBlocks,List.map_map]
  rw [← (root_subtrees_perm p h.1.1).countP_eq (p := descends p l)]
  simp only [List.countP_flatten,List.map_map,Function.comp_def,weightedSubtree]

end GDW

namespace GDW
def localRoots {n} (p : Parents n) (B : List (Fin n)) := B.filter (fun v => p v == v)

def rankOn {n} (p : Parents n) (l B : List (Fin n)) (r : Fin n) :=
  (localRoots p B).countP (fun v => decide (orderLabel l v < orderLabel l r))

theorem intervalWeight_eq_rank {n} (p : Parents n) (l B : List (Fin n)) (r : Fin n) :
    intervalWeight p l B r = B.countP (descends p l) + rankOn p l B r := by
  simp only [intervalWeight,rankOn,localRoots,List.countP_filter,Bool.and_comm]

private theorem rank_sorted {α : Type} [DecidableEq α] (score : α → Nat) (l : List α)
    (h : l.Pairwise (fun a b => score a < score b)) (r : α) (hr : r ∈ l) :
    l.countP (fun x => decide (score x < score r)) = markedRank r l := by
  induction l with
  | nil => simp at hr
  | cons a l ih =>
    obtain ⟨hhead,ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hr with rfl | hh
    · have hs : l.countP (fun x => decide (score x < score r)) = 0 := by
        rw [show l.countP (fun x => decide (score x < score r)) = l.countP (fun _ => false) by
          apply List.countP_congr
          intro x hx
          simp [Nat.not_lt_of_ge (Nat.le_of_lt (hhead x hx))]]
        simp
      simp [markedRank,hs]
    · have he : a ≠ r := fun e => by have h := hhead r hh; subst a; omega
      simp [markedRank,he,hhead r hh,ih ht hh,Nat.add_comm]

/-- Each possible root rank is attained by exactly one local root. -/
theorem rankOn_exists_unique {n} (p : Parents n) (l B : List (Fin n))
    (hB : B.Nodup) (hinj : ∀ x y, orderLabel l x = orderLabel l y → x = y)
    (k : Nat) (hk : k < (localRoots p B).length) :
    ∃ r ∈ localRoots p B, rankOn p l B r = k ∧
      ∀ s ∈ localRoots p B, rankOn p l B s = k → s = r := by
  let R := localRoots p B
  let score := orderLabel l
  let T := R.mergeSort (fun a b => decide (score a ≤ score b))
  have hperm : T.Perm R := List.mergeSort_perm _ _
  have hnd : T.Nodup := hperm.symm.nodup (hB.filter _)
  have hle : T.Pairwise (fun a b => score a ≤ score b) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b => decide (score a ≤ score b))
        (by intro a b c; simp only [decide_eq_true_eq]; exact Nat.le_trans)
        (by intro a b; apply (Bool.or_eq_true _ _).mpr; simpa using Nat.le_total (score a) (score b)) R)
  have hlt := hle.imp₂ (fun a b hle hn => Nat.lt_of_le_of_ne hle (fun h => hn (hinj a b h))) hnd
  have hrank (x : Fin n) (hx : x ∈ T) : rankOn p l B x = markedRank x T := by
    rw [rankOn,← hperm.countP_eq]
    exact rank_sorted score T hlt x hx
  obtain ⟨r,hr,hk',huni⟩ := exists_unique_mark T hnd k (hperm.length_eq.symm ▸ hk)
  refine ⟨r,hperm.mem_iff.mp hr,(hrank r hr).trans hk',?_⟩
  intro x hx hh
  have hxt := hperm.mem_iff.mpr hx
  exact huni x hxt ((hrank x hxt).symm.trans hh)

end GDW

namespace GDW
theorem rankOn_lt {n} (p : Parents n) (l B : List (Fin n)) (r : Fin n)
    (hr : r ∈ localRoots p B) : rankOn p l B r < (localRoots p B).length := by
  rw [rankOn,List.countP_eq_length_filter]
  have hs : ((localRoots p B).filter (fun x => decide (orderLabel l x < orderLabel l r))).Sublist
      (localRoots p B) := List.filter_sublist
  apply Nat.lt_of_le_of_ne hs.length_le
  intro he
  have hh := List.mem_filter.mp ((hs.eq_of_length he).symm ▸ hr)
  exact (Nat.lt_irrefl _) (of_decide_eq_true hh.2)

private theorem parent_iter_in_block {n} (p : Parents n) (B : List (Fin n))
    (hp : ∀ x ∈ B, p x ∈ B) (x : Fin n) (hx : x ∈ B) (i : Nat) : Nat.repeat p i x ∈ B := by
  induction i with
  | zero => exact hx
  | succ i ih => exact hp _ ih

private theorem parent_reaches_root {n} (p : Parents n) (r x : Fin n)
    (h : p r = r) (hx : Reaches p r x) : Reaches p r (p x) := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨k,?_⟩
  calc
    Nat.repeat p k (p x) = Nat.repeat p (k+1) x := (repeat_add p k 1 x).symm
    _ = r := by rw [repeat_step,hk,h]

theorem forestFor_preserves_of_below {n} (G : Graph n) (l : List (Fin n))
    (q P : WPartition n) (hq : q ∈ elements G) (hP : P ∈ elements G) (hb : below q P = true)
    (p : Parents n) (hf : ForestFor G l q p) : PreservesBlocks p P := by
  intro b hb' x hx
  let r := Nat.repeat p n x
  have hroot : r ∈ roots p := (mem_roots p r).mpr (hf.1.1 x)
  have hmem : weightedSubtree p l r ∈ q := hf.2.mem_iff.mp (List.mem_map.mpr ⟨r,hroot,rfl⟩)
  obtain ⟨c,hc,hsub,_⟩ := below_assigns_lower_block G q P hq hP hb _ hmem
  have hxR : x ∈ subtree p r := (mem_subtree p hf.1.1 r x).mpr ⟨n,rfl⟩
  have hxc := List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp hsub).2 x hxR)
  have he := only_block_of_vertex P ((weighted_flatten_perm G P hP).symm.nodup
    (List.nodup_finRange n)) hc hb' x hxc hx
  subst c
  have hpx : p x ∈ subtree p r := (mem_subtree p hf.1.1 r (p x)).mpr
    (parent_reaches_root p r x (hf.1.1 x) ⟨n,rfl⟩)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp hsub).2 _ hpx)

private theorem root_subtree_subset_block {n} (p : Parents n) (hs : Stabilized p n)
    (P : WPartition n) (hp : PreservesBlocks p P)
    (G : Graph n) (hP : P ∈ elements G) (b : List (Fin n) × Nat) (hb : b ∈ P)
    (r : Fin n) (hr : r ∈ b.1) : subtree p r ⊆ b.1 := by
  intro x hx
  have hxall : x ∈ (P.map Prod.fst).flatten := (weighted_flatten_perm G P hP).mem_iff.mpr (by simp)
  obtain ⟨a,ha,hxa⟩ := List.mem_flatten.mp hxall
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,hi⟩ := (mem_subtree p hs r x).mp hx
  have hra : r ∈ a'.1 := hi ▸ parent_iter_in_block p a'.1 (hp a' ha') x hxa i
  have he := only_block_of_vertex P ((weighted_flatten_perm G P hP).symm.nodup
    (List.nodup_finRange n)) ha' hb r hra hr
  exact he ▸ hxa

theorem localRoot_subtrees_cover {n} (G : Graph n) (p : Parents n) (hs : Stabilized p n)
    (P : WPartition n) (hp : PreservesBlocks p P) (hP : P ∈ elements G)
    (b : List (Fin n) × Nat) (hb : b ∈ P) :
    (((localRoots p b.1).map (subtree p)).flatten).Perm b.1 := by
  have hnd : b.1.Nodup := (weighted_block_sublist G hP b hb).1.nodup (List.nodup_finRange n)
  have hlocal : (localRoots p b.1).Sublist (roots p) :=
    ((weighted_block_sublist G hP b hb).1.filter (fun x => p x == x))
  have nd : (((roots p).map (subtree p)).flatten).Nodup :=
    (root_subtrees_perm p hs).symm.nodup (List.nodup_finRange n)
  have nth : (((localRoots p b.1).map (subtree p)).flatten).Nodup :=
    (flatten_sublist (hlocal.map (subtree p))).nodup nd
  apply (List.perm_ext_iff_of_nodup nth hnd).mpr
  intro x
  constructor
  · intro h
    obtain ⟨c,hc,hx⟩ := List.mem_flatten.mp h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hc
    exact root_subtree_subset_block p hs P hp G hP b hb r (List.mem_filter.mp hr).1 (he.symm ▸ hx)
  · intro hx
    let r := Nat.repeat p n x
    refine List.mem_flatten.mpr ⟨subtree p r,List.mem_map.mpr ⟨r,?_,rfl⟩,
      (mem_subtree p hs r x).mpr ⟨n,rfl⟩⟩
    exact List.mem_filter.mpr ⟨parent_iter_in_block p b.1 (hp b hb) x hx n,beq_iff_eq.mpr (hs x)⟩
end GDW

namespace GDW
theorem localForest_grouping {n} (G : Graph n) (l : List (Fin n))
    (q P : WPartition n) (_hq : q ∈ elements G) (hP : P ∈ elements G)
    (p : Parents n) (hf : ForestFor G l q p) (hp : PreservesBlocks p P)
    (b : List (Fin n) × Nat) (hb : b ∈ P) :
    ((localRoots p b.1).map (weightedSubtree p l)).Perm (lowerBlocks q b.1) := by
  have hloc : localRoots p b.1 = (roots p).filter b.1.contains := by
    apply eq_of_sublist_ext (List.nodup_finRange n)
      (List.filter_sublist.trans (weighted_block_sublist G hP b hb).1)
      (List.filter_sublist.trans List.filter_sublist)
    intro x
    simp only [List.mem_filter,List.mem_finRange,true_and,List.contains_iff_mem,and_comm]
  have htest (r : Fin n) (hr : r ∈ roots p) :
      b.1.contains r = ((weightedSubtree p l r).1.all b.1.contains) := by
    apply Bool.eq_iff_iff.mpr
    simp only [weightedSubtree,List.contains_iff_mem,List.all_eq_true]
    exact ⟨fun h x hx => root_subtree_subset_block p hf.1.1 P hp G hP b hb r h hx,
      fun h => h r ((mem_subtree p hf.1.1 _ _).mpr (reaches_refl p r))⟩
  rw [hloc,lowerBlocks]
  have hh : (roots p).filter b.1.contains =
      (roots p).filter (fun r => ((weightedSubtree p l r).1.all b.1.contains)) :=
    List.filter_congr htest
  rw [hh]
  let test (a : List (Fin n) × Nat) := a.1.all b.1.contains
  change (((roots p).filter (test ∘ weightedSubtree p l)).map (weightedSubtree p l)).Perm
    (q.filter test)
  rw [← List.filter_map]
  exact hf.2.filter _

theorem localForest_weights {n} (G : Graph n) (l : List (Fin n))
    (q P : WPartition n) (hq : q ∈ elements G) (hP : P ∈ elements G)
    (p : Parents n) (hf : ForestFor G l q p) (hp : PreservesBlocks p P)
    (b : List (Fin n) × Nat) (hb : b ∈ P) :
    (lowerBlocks q b.1).length = (localRoots p b.1).length ∧
    ((lowerBlocks q b.1).map Prod.snd).sum = b.1.countP (descends p l) := by
  have hg := localForest_grouping G l q P hq hP p hf hp b hb
  refine ⟨hg.length_eq.symm.trans (by simp),?_⟩
  have sumEq {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp only [List.sum_cons]; omega
    | trans _ _ h h' => exact h.trans h'
  rw [← sumEq (hg.map Prod.snd),
    ← (localRoot_subtrees_cover G p hf.1.1 P hp hP b hb).countP_eq (p := descends p l)]
  simp only [List.countP_flatten,List.map_map,Function.comp_def,weightedSubtree]

end GDW

namespace GDW
theorem marked_yields_lower {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n)
    (hP : P ∈ elements G) (s : IntervalState n) (hs : ValidMarked G l P s) :
    ∃ q ∈ elements G, below q P = true ∧ ForestFor G l q s.1 := by
  obtain ⟨q,hq,hf,_⟩ := forestPartition_exists G s.1 l hs.1
  refine ⟨q,hq,(below_iff_local_cover G q P hq hP).mpr ?_,hf⟩
  intro b hb
  have hperm := localForest_grouping G l q P hq hP s.1 hf hs.2.1 b hb
  have hw := localForest_weights G l q P hq hP s.1 hf hs.2.1 b hb
  have hcover := localRoot_subtrees_cover G s.1 hf.1.1 P hs.2.1 hP b hb
  have hc : (((lowerBlocks q b.1).map Prod.fst).flatten).Perm b.1 :=
    ((hperm.map Prod.fst).flatten).symm.trans (by
      simpa only [List.map_map,Function.comp_def,weightedSubtree] using hcover)
  obtain ⟨r,hr,_,hpr,hwt⟩ := hs.2.2 b hb
  rw [intervalWeight_eq_rank] at hwt
  have hk := rankOn_lt s.1 l b.1 r (List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr hpr⟩)
  exact ⟨hc,by omega,by omega⟩

theorem vertex_in_upper {n} (G : Graph n) (P : WPartition n) (hP : P ∈ elements G)
    (x : Fin n) : ∃ b ∈ P, x ∈ b.1 := by
  obtain ⟨b,hb,hx⟩ := List.mem_flatten.mp ((weighted_flatten_perm G P hP).mem_iff.mpr
    (List.mem_finRange x))
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact ⟨a,ha,hx⟩

private theorem mark_weight_spec {n} (G : Graph n) (l : List (Fin n))
    (hinj : ∀ x y, orderLabel l x = orderLabel l y → x = y)
    (q P : WPartition n) (hq : q ∈ elements G) (hP : P ∈ elements G)
    (hbelow : below q P = true) (p : Parents n) (hf : ForestFor G l q p)
    (hp : PreservesBlocks p P) (b : List (Fin n) × Nat) (hb : b ∈ P) :
    ∃ r ∈ b.1, p r = r ∧ intervalWeight p l b.1 r = b.2 ∧
      ∀ x ∈ b.1, p x = x → intervalWeight p l b.1 x = b.2 → x = r := by
  have hw := localForest_weights G l q P hq hP p hf hp b hb
  have hf' := (below_iff_local_cover G q P hq hP).mp hbelow b hb
  let k := b.2 - b.1.countP (descends p l)
  have hk : k < (localRoots p b.1).length := by dsimp [k]; omega
  have hnd := (weighted_block_sublist G hP b hb).1.nodup (List.nodup_finRange n)
  obtain ⟨r,hr,hrk,huni⟩ := rankOn_exists_unique p l b.1 hnd hinj k hk
  have hr' := List.mem_filter.mp hr
  refine ⟨r,hr'.1,beq_iff_eq.mp hr'.2,?_,?_⟩
  · rw [intervalWeight_eq_rank,hrk]
    dsimp [k]
    omega
  · intro x hx hpx hxw
    rw [intervalWeight_eq_rank] at hxw
    exact huni x (List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr hpx⟩) (by dsimp [k]; omega)

theorem exists_unique_interval_mark {n} (G : Graph n) (l : List (Fin n))
    (hinj : ∀ x y, orderLabel l x = orderLabel l y → x = y)
    (q P : WPartition n) (hq : q ∈ elements G) (hP : P ∈ elements G) (hb : below q P = true)
    (p : Parents n) (hf : ForestFor G l q p) :
    ∃ m : Parents n, ValidMarked G l P (p,m) ∧
      ∀ m', ValidMarked G l P (p,m') → m' = m := by
  classical
  have hp := forestFor_preserves_of_below G l q P hq hP hb p hf
  let mark (b : List (Fin n) × Nat) (ht : b ∈ P) := Classical.choose
    (mark_weight_spec G l hinj q P hq hP hb p hf hp b ht)
  let top (x : Fin n) := Classical.choose (vertex_in_upper G P hP x)
  have top_spec (x : Fin n) : top x ∈ P ∧ x ∈ (top x).1 :=
    Classical.choose_spec (vertex_in_upper G P hP x)
  let m (x : Fin n) : Fin n := mark (top x) (top_spec x).1
  have hm (b : List (Fin n) × Nat) (hb' : b ∈ P) (x : Fin n) (hx : x ∈ b.1) : m x = mark b hb' := by
    let f (b : {t // t ∈ P}) := mark b.val b.property
    have he := only_block_of_vertex P ((weighted_flatten_perm G P hP).symm.nodup
      (List.nodup_finRange n)) (top_spec x).1 hb' x (top_spec x).2 hx
    have ht : (⟨top x,(top_spec x).1⟩ : {t // t ∈ P}) = ⟨b,hb'⟩ := Subtype.ext he
    exact congrArg f ht
  refine ⟨m,⟨hf.1,hp,?_⟩,?_⟩
  · intro b hb'
    obtain ⟨hr,hpr,hrw,_⟩ := Classical.choose_spec
      (mark_weight_spec G l hinj q P hq hP hb p hf hp b hb')
    exact ⟨mark b hb',hr,hm b hb',hpr,hrw⟩
  · intro m' hm'
    funext x
    obtain ⟨r,hr,hmarks,hpr,hw⟩ := hm'.2.2 (top x) (top_spec x).1
    have hh := Classical.choose_spec
      (mark_weight_spec G l hinj q P hq hP hb p hf hp (top x) (top_spec x).1)
    exact (hmarks x (top_spec x).2).trans (hh.2.2.2 r hr hpr hw)
end GDW
