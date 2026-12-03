module
public import ForestWeights
@[expose] public section
namespace GDW

noncomputable def forestsFor {n} (G : Graph n) (l : List (Fin n)) (q : WPartition n) :
    List (Parents n) := by
  classical
  exact (allParents n).filter (fun p => decide (ForestFor G l q p))

theorem mem_forestsFor {n} (G : Graph n) (l : List (Fin n)) (q : WPartition n) (p : Parents n) :
    p ∈ forestsFor G l q ↔ ForestFor G l q p := by
  classical
  simp only [forestsFor,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨allParents_complete p,h⟩⟩

noncomputable def forestMobius {n} (G : Graph n) (l : List (Fin n)) (q : WPartition n) : Int :=
  (-1 : Int)^(n-q.length) * ((forestsFor G l q).length : Int)

private theorem flat_sum {α β : Type} (xs : List α) (f : α → List β) (wt : β → Int) :
    ((xs.flatMap f).map wt).sum = (xs.map fun x => ((f x).map wt).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem const_sum {α : Type} (xs : List α) (k : Int) :
    (xs.map fun _ => k).sum = k * (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.mul_add,Int.add_comm]

/-- Reindex one duplicate-free finite list by a proven bijective relation. -/
private theorem sum_bijection {α β : Type} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) (R : α → β → Prop)
    (forward : ∀ x ∈ xs, ∃ y ∈ ys, R x y ∧ ∀ z ∈ ys, R x z → z = y)
    (backward : ∀ y ∈ ys, ∃ x ∈ xs, R x y ∧ ∀ z ∈ xs, R z y → z = x)
    (f : α → Int) (g : β → Int) (hw : ∀ x ∈ xs, ∀ y ∈ ys, R x y → f x = g y) :
    (xs.map f).sum = (ys.map g).sum := by
  classical
  by_cases hn : xs = []
  · have he : ys = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy'
      obtain ⟨x,hx',_⟩ := backward y hy'
      simp [hn] at hx'
    simp [hn,he]
  obtain ⟨base,hbase⟩ := List.exists_mem_of_ne_nil xs hn
  let map (x : α) : β :=
    if h : x ∈ xs then Classical.choose (forward x h) else Classical.choose (forward base hbase)
  have hmap (x : α) (hx' : x ∈ xs) : map x ∈ ys ∧ R x (map x) ∧
      ∀ z ∈ ys, R x z → z = map x := by
    simpa only [map,dite_eq_left hx'] using Classical.choose_spec (forward x hx')
  have himg : (xs.map map).Perm ys := by
    apply (List.perm_ext_iff_of_nodup _ hy).mpr
    · intro y
      constructor
      · intro hy'
        obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy'
        exact (hmap x hx').1
      · intro hy'
        obtain ⟨x,hx',hR,_⟩ := backward y hy'
        exact List.mem_map.mpr ⟨x,hx',((hmap x hx').2.2 y hy' hR).symm⟩
    · apply List.pairwise_map.mpr
      apply hx.imp_of_mem
      intro a b ha hb hn he
      have hy' := hmap a ha
      obtain ⟨c,hc,_,hc'⟩ := backward (map a) hy'.1
      exact hn ((hc' a ha hy'.2.1).trans (hc' b hb (he.symm ▸ (hmap b hb).2.1)).symm)
  have hw' : xs.map f = (xs.map map).map g := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx' => hw x hx' (map x) (hmap x hx').1 (hmap x hx').2.1)
  rw [hw']
  exact sum_perm (himg.map g)

end GDW

namespace GDW
private noncomputable def lowerForests {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n) :=
  ((elements G).filter fun q => below q P).flatMap fun q =>
    (forestsFor G l q).map fun p => (q,p)

private theorem mem_lowerForests {n} (G : Graph n) (l : List (Fin n)) (P q : WPartition n) (p : Parents n) :
    (q,p) ∈ lowerForests G l P ↔ q ∈ elements G ∧ below q P = true ∧ ForestFor G l q p := by
  simp only [lowerForests,List.mem_flatMap,List.mem_filter,List.mem_map,Prod.mk.injEq,mem_forestsFor]
  constructor
  · rintro ⟨a,⟨ha,hbelow⟩,f,hf,rfl,rfl⟩
    exact ⟨ha,hbelow,hf⟩
  · rintro ⟨hq,hb,hf⟩
    exact ⟨q,⟨hq,hb⟩,p,hf,rfl,rfl⟩

private theorem forestsFor_nodup {n} (G : Graph n) (l : List (Fin n)) (q : WPartition n) :
    (forestsFor G l q).Nodup := (allParents_nodup n).filter _

private theorem lowerForests_nodup {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n) :
    (lowerForests G l P).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun q _ => List.pairwise_map.mpr
    ((forestsFor_nodup G l q).imp fun h he => h (congrArg Prod.snd he)),
    ((elements_nodup G).filter _).imp ?_⟩
  intro q r hn a ha b hb he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  exact hn (congrArg Prod.fst he)

theorem forestMobius_closed {n} (G : Graph n) (l : List (Fin n))
    (hinj : ∀ x y, orderLabel l x = orderLabel l y → x = y)
    (P : WPartition n) (hP : P ∈ elements G) (hpos : P.length < n) :
    (((elements G).filter (fun q => below q P)).map (forestMobius G l)).sum = 0 := by
  have heq :
      ((markedStates G l P).map markedSign).sum =
        ((lowerForests G l P).map fun a => (-1 : Int)^(n-a.1.length)).sum := by
    apply sum_bijection _ _ (markedStates_nodup G l P) (lowerForests_nodup G l P)
      (fun s a => s.1 = a.2)
    · intro s hs
      have hv := (mem_markedStates G l P s).mp hs
      obtain ⟨q,hq,hb,hf⟩ := marked_yields_lower G l P hP s hv
      refine ⟨(q,s.1),(mem_lowerForests G l P q s.1).mpr ⟨hq,hb,hf⟩,rfl,?_⟩
      rintro ⟨q',p'⟩ hq' he
      change s.1 = p' at he
      subst p'
      have hh := (mem_lowerForests G l P q' s.1).mp hq'
      obtain ⟨r,_,_,hu⟩ := forestPartition_exists G s.1 l hv.1
      exact Prod.ext ((hu q' hh.1 hh.2.2).trans (hu q hq hf).symm) rfl
    · rintro ⟨q,p⟩ ha
      obtain ⟨hq,hbelow,hf⟩ := (mem_lowerForests G l P q p).mp ha
      obtain ⟨m,hm,hu⟩ := exists_unique_interval_mark G l hinj q P hq hP hbelow p hf
      refine ⟨(p,m),(mem_markedStates G l P _).mpr hm,rfl,?_⟩
      rintro ⟨p',m'⟩ hs he
      change p' = p at he
      subst p'
      exact Prod.ext rfl (hu m' ((mem_markedStates G l P _).mp hs))
    · rintro ⟨p,m⟩ _ ⟨q,p'⟩ ha he
      change p = p' at he
      subst p'
      unfold markedSign
      rw [rootCount_forestFor G l q p ((mem_lowerForests G l P q p).mp ha).2.2]
  unfold lowerForests at heq
  rw [flat_sum] at heq
  simp only [List.map_map,Function.comp_def,const_sum] at heq
  unfold forestMobius
  rw [← heq]
  exact marked_interval_cancel G l P hP hpos

private theorem all_singletons {α : Type} (xs : List (List α × Nat))
    (hn : ∀ a ∈ xs, a.1 ≠ []) (he : (xs.map fun a => a.1.length).sum = xs.length) :
    ∀ a ∈ xs, a.1.length = 1 := by
  have mass (l : List (List α × Nat)) (h : ∀ a ∈ l, a.1 ≠ []) :
      l.length ≤ (l.map fun a => a.1.length).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := Nat.pos_of_ne_zero (fun e => h a List.mem_cons_self (List.length_eq_zero_iff.mp e))
      have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := fun x hx => hn x (List.mem_cons_of_mem _ hx)
    have hpos := Nat.pos_of_ne_zero (fun e => hn a List.mem_cons_self (List.length_eq_zero_iff.mp e))
    have hmass := mass xs ht
    simp only [List.map_cons,List.sum_cons,List.length_cons] at he
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih ht (by omega) b hb

private theorem identity_forestFor {n} (G : Graph n) (l : List (Fin n)) (P : WPartition n)
    (hP : P ∈ elements G) (h : P.length = n) : ForestFor G l P id := by
  have hs (r : Fin n) : subtree (id : Parents n) r = [r] := by
    apply eq_of_sublist_ext (List.nodup_finRange n) List.filter_sublist
      (List.singleton_sublist.mpr (List.mem_finRange r))
    intro x
    rw [List.mem_singleton]
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := (mem_subtree id (fun _ => rfl) r x).mp hx
      rw [repeat_fixed _ _ rfl] at hi
      exact hi
    · rintro rfl
      exact (mem_subtree id (fun _ => rfl) _ _).mpr (reaches_refl _ _)
  have hv (r : Fin n) : weightedSubtree id l r = ([r],0) := by
    simp [weightedSubtree,hs,descends]
  have hroot : roots (id : Parents n) = List.finRange n := by simp [roots]
  have hlist : forestBlocks id l = (List.finRange n).map (fun r => ([r],0)) := by
    rw [forestBlocks,hroot]
    exact List.map_congr_left (fun r _ => hv r)
  refine ⟨⟨fun _ => rfl,fun x hx => False.elim (hx rfl)⟩,?_⟩
  rw [hlist]
  have hnd : ((List.finRange n).map (fun r => ([r], (0 : Nat)))).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp fun hn he =>
      hn (List.cons.inj (congrArg Prod.fst he)).1)
  apply (List.perm_ext_iff_of_nodup hnd (weighted_list_nodup G P hP)).mpr
  have hone := all_singletons P (fun a ha => (weighted_block_sublist G hP a ha).2)
    ((element_cover G P hP).trans h.symm)
  intro a
  constructor
  · intro ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb,hxb⟩ := vertex_in_upper G P hP x
    have hbLen := hone b hb
    have hweight := (mem_elements_iff G P).mp hP |>.2 b hb
    have he : b.1 = [x] := by
      obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp hbLen
      rw [hy] at hxb
      rw [hy,List.mem_singleton.mp hxb]
    have hb0 : b.2 = 0 := by omega
    have hp : b = ([x],0) := Prod.ext he hb0
    exact hp ▸ hb
  · intro ha
    have hlen := hone a ha
    have hweight := (mem_elements_iff G P).mp hP |>.2 a ha
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
    exact List.mem_map.mpr ⟨x,List.mem_finRange x,Prod.ext hx.symm (by omega)⟩

theorem forestMobius_bottom {n} (G : Graph n) (l : List (Fin n))
    (P : WPartition n) (hP : P ∈ elements G) (h : P.length = n) :
    forestMobius G l P = 1 := by
  have hm : forestsFor G l P = [id] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup (forestsFor_nodup G l P) (by simp)).mpr
    intro p
    rw [mem_forestsFor,List.mem_singleton]
    constructor
    · intro hp
      have hw := rootCount_forestFor G l P p hp
      rw [h,rootCount,List.countP_eq_length_filter] at hw
      have hl : ((List.finRange n).filter (fun x => p x == x)).length = (List.finRange n).length :=
        hw.trans List.length_finRange.symm
      have hf := (List.filter_sublist (p := fun x => p x == x) (l := List.finRange n)).eq_of_length hl
      funext x
      have hx := List.mem_filter.mp (hf.symm ▸ List.mem_finRange x)
      exact beq_iff_eq.mp hx.2
    · rintro rfl
      exact identity_forestFor G l P hP h
  simp [forestMobius,h,hm]

end GDW

namespace GDW
open LabelOrders

private theorem weak_of_admissible {n} (G : Graph n) (p : Parents n)
    (h : Admissible G p) (hc : rootCount p = (components G).length) : weak G p = true := by
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨beq_iff_eq.mpr hc,?_⟩
  apply List.all_eq_true.mpr
  intro x _
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨beq_iff_eq.mpr (h.1 x),?_⟩
  apply (Bool.or_eq_true _ _).mpr
  by_cases hx : p x = x
  · exact .inl (beq_iff_eq.mpr hx)
  · obtain ⟨y,hy,he⟩ := h.2 x hx
    exact .inr (List.any_eq_true.mpr ⟨y,List.mem_finRange y,(Bool.and_eq_true _ _).mpr
      ⟨(descendant_iff_reaches h.1 _ _).mpr hy,he⟩⟩)

private noncomputable def selectedForests {n} (G : Graph n) (l : List (Fin n))
    (qs : List (WPartition n)) :=
  qs.flatMap fun q => (forestsFor G l q).map fun p => (q,p)

private theorem mem_selected {n} (G : Graph n) (l : List (Fin n)) (qs : List (WPartition n))
    (q : WPartition n) (p : Parents n) :
    (q,p) ∈ selectedForests G l qs ↔ q ∈ qs ∧ ForestFor G l q p := by
  simp only [selectedForests,List.mem_flatMap,List.mem_map,Prod.mk.injEq,mem_forestsFor]
  constructor
  · rintro ⟨a,ha,f,hf,rfl,rfl⟩
    exact ⟨ha,hf⟩
  · rintro ⟨hq,hf⟩
    exact ⟨q,hq,p,hf,rfl,rfl⟩

private theorem selected_nodup {n} (G : Graph n) (l : List (Fin n)) (qs : List (WPartition n))
    (h : qs.Nodup) : (selectedForests G l qs).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun q _ => List.pairwise_map.mpr
    ((forestsFor_nodup G l q).imp fun h he => h (congrArg Prod.snd he)),h.imp ?_⟩
  intro q r hn a ha b hb he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  exact hn (congrArg Prod.fst he)

private theorem sum_lengths {n} (G : Graph n) (l : List (Fin n)) (qs : List (WPartition n)) :
    (selectedForests G l qs).length = (qs.map fun q => (forestsFor G l q).length).sum := by
  induction qs with
  | nil => rfl
  | cons x xs ih => simp [selectedForests] at *

private theorem cast_sum_nat (L : List Nat) : ((L.sum : Nat) : Int) = (L.map Int.ofNat).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem constant_factor (a : Int) (xs : List Int) : a * xs.sum = (xs.map (a * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Int.mul_add,ih]

theorem muCoeff_eq_weak {n} (G : Graph n) (l : List (Fin n)) (hl : l ∈ labelings n) (j : Nat) :
    (-1 : Int)^(n - (components G).length) * muCoeff G j = (forestCount (weakForests G) l j : Int) := by
  obtain ⟨hlen,hnd,_⟩ := (mem_orders _ _ _ _).mp hl
  have hperm : l.Perm (List.finRange n) :=
    perm_of_full hnd (List.nodup_finRange n) (fun _ _ => List.mem_finRange _)
      (by simpa using hlen)
  have hinj := orderLabel_inj l (fun x => hperm.mem_iff.mpr (List.mem_finRange x))
  let test (q : WPartition n) :=
    (q.length == (components G).length) && ((q.map Prod.snd).sum == j)
  let qs := (elements G).filter test
  let ws := (weakForests G).filter (fun p => countEdges (parentEdge p) l == j)
  have hM : muCoeff G j = ((selectedForests G l qs).length : Int) *
      (-1 : Int)^(n-(components G).length) := by
    change (qs.map (mobius (elements G) n)).sum = _
    have he : qs.map (mobius (elements G) n) = qs.map (forestMobius G l) := by
      apply List.map_congr_left
      intro q hq
      exact identify_mobius_closed G _ (forestMobius_bottom G l)
        (forestMobius_closed G l hinj) q (List.mem_filter.mp hq).1
    rw [he,sum_lengths,cast_sum_nat,List.map_map,Int.mul_comm,constant_factor,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    have hc := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hq).2).1
    simp [forestMobius,hc,Function.comp_def]
  have hcount (q : WPartition n) (p : Parents n) (hp : ForestFor G l q p) :
      (q.map Prod.snd).sum = countEdges (parentEdge p) l := by
    rw [weight_sum_forestFor G l q p hp,countEdges_descends p l hnd,hperm.countP_eq]
  have hL : ((selectedForests G l qs).map Prod.snd).Perm ws := by
    have hn : ws.Nodup := ((allParents_nodup n).filter _).filter _
    apply (List.perm_ext_iff_of_nodup _ hn).mpr
    · intro p
      constructor
      · intro hp
        obtain ⟨⟨q,p'⟩,hm,he⟩ := List.mem_map.mp hp
        change p' = p at he
        subst p'
        obtain ⟨hq,hf⟩ := (mem_selected G l qs q p).mp hm
        obtain ⟨hrows,hw⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hq).2
        have hweak := weak_of_admissible G p hf.1 ((rootCount_forestFor G l q p hf).trans (beq_iff_eq.mp hrows))
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨allParents_complete p,hweak⟩,
          beq_iff_eq.mpr ((hcount q p hf).symm.trans (beq_iff_eq.mp hw))⟩
      · intro hm
        obtain ⟨hp,hd⟩ := List.mem_filter.mp hm
        have hw := (List.mem_filter.mp hp).2
        obtain ⟨q,hq,hf,_⟩ := forestPartition_exists G p l (weak_admissible G p hw)
        have hq' : q ∈ qs := List.mem_filter.mpr ⟨hq,(Bool.and_eq_true _ _).mpr
          ⟨beq_iff_eq.mpr ((rootCount_forestFor G l q p hf).symm.trans
            (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hw).1)),
            beq_iff_eq.mpr ((hcount q p hf).trans (beq_iff_eq.mp hd))⟩⟩
        exact List.mem_map.mpr ⟨(q,p),(mem_selected G l qs q p).mpr ⟨hq',hf⟩,rfl⟩
    · apply List.pairwise_map.mpr
      apply (selected_nodup G l qs ((elements_nodup G).filter _)).imp_of_mem
      rintro ⟨q,p⟩ ⟨r,p'⟩ ha hb hn he
      change p = p' at he
      subst p'
      obtain ⟨hq,hfq⟩ := (mem_selected G l qs q p).mp ha
      obtain ⟨hr,hfr⟩ := (mem_selected G l qs r p).mp hb
      obtain ⟨u,_,_,hu⟩ := forestPartition_exists G p l hfq.1
      exact hn (Prod.ext ((hu q (List.mem_filter.mp hq).1 hfq).trans
        (hu r (List.mem_filter.mp hr).1 hfr).symm) rfl)
  have hlen := hL.length_eq
  rw [List.length_map,← List.countP_eq_length_filter] at hlen
  change (selectedForests G l qs).length = forestCount (weakForests G) l j at hlen
  rw [hM,hlen,← Int.mul_assoc,Int.mul_comm ((-1 : Int) ^ _), Int.mul_assoc]
  have hunit (k : Nat) : (-1 : Int)^k * (-1 : Int)^k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [Int.pow_succ,Int.mul_neg,Int.neg_mul] using ih
  rw [hunit,Int.mul_one]
end GDW
