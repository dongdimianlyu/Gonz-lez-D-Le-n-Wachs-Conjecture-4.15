module
public import TubingRealization
public import FaceSum
public import ParentEnumeration
@[expose] public section
namespace GDW
open LabelOrders

def orderLabel {n} (l : List (Fin n)) (x : Fin n) := l.length - l.idxOf x

theorem orderLabel_inj {n} (l : List (Fin n)) (h : ∀ x : Fin n, x ∈ l)
    (x y : Fin n) (he : orderLabel l x = orderLabel l y) : x = y := by
  have hx := List.idxOf_lt_length_of_mem (h x)
  have hy := List.idxOf_lt_length_of_mem (h y)
  have he' : l.idxOf x = l.idxOf y := by unfold orderLabel at he; omega
  let elem (i : Fin l.length) := l[i.val]
  have hfin : (⟨l.idxOf x,hx⟩ : Fin l.length) = ⟨l.idxOf y,hy⟩ := Fin.ext he'
  exact (List.getElem_idxOf hx).symm.trans ((congrArg elem hfin).trans (List.getElem_idxOf hy))

private theorem disjoint_count {α : Type} (l : List α) (p q : α → Bool)
    (hn : ∀ x ∈ l, p x = true → q x = false) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    have hh := hn a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq,ht] at * <;> omega

def descends {n} (p : Parents n) (l : List (Fin n)) (x : Fin n) :=
  decide (l.idxOf (p x) < l.idxOf x)

theorem descends_label {n} (p : Parents n) (l : List (Fin n)) (x : Fin n) :
    descends p l x = true ↔ orderLabel l x < orderLabel l (p x) := by
  simp only [descends,decide_eq_true_eq,orderLabel]
  have hx : l.idxOf x ≤ l.length := List.idxOf_le_length
  have hy : l.idxOf (p x) ≤ l.length := List.idxOf_le_length
  omega

theorem descends_nonroot {n} (p : Parents n) (l : List (Fin n)) (x : Fin n) :
    descends p l x = true → p x ≠ x := by
  intro h he
  simp [descends,he] at h

theorem countEdges_descends {n} (p : Parents n) (l : List (Fin n)) (hd : l.Nodup) :
    countEdges (parentEdge p) l = l.countP (descends p l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    simp only [countEdges,List.countP_cons]
    have hhead : descends p (a::l) a = false := by simp [descends]
    rw [hhead,ih ht]
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
    have he : l.countP (descends p (a::l)) =
        l.countP (fun x => parentEdge p a x || descends p l x) := by
      apply List.countP_congr
      intro x hx
      have hax : x ≠ a := fun e => ha (e ▸ hx)
      by_cases hpa : p x = a
      · simp [descends,List.idxOf_cons,parentEdge,Ne.symm hax,hpa]
      · simp [descends,List.idxOf_cons,parentEdge,Ne.symm hax,hpa,Ne.symm hpa]
    rw [he,disjoint_count]
    intro x hx he'
    have hp : p x = a := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp he').2
    simp [descends,hp,List.idxOf_eq_length ha,
      Nat.not_lt_of_ge (List.idxOf_le_length : l.idxOf x ≤ l.length)]

end GDW

namespace GDW
open LabelOrders
private def damp {n} (l : List (Fin n)) (p : Parents n) := l.filter (descends p l)
private def keepComplement {n} (d : List (Fin n)) (x : Fin n) := !d.contains x
private def tubings {n} (G : Graph n) :=
  (subsets (properTubes G)).filter fun f => f.all fun a => f.all (compatible G a)
private def pairs {n} (G : Graph n) (l : List (Fin n)) :=
  (bForests G).flatMap fun p => (subsets (damp l p)).map fun d => (p,d)

private theorem mem_pairs {n} (G : Graph n) (l : List (Fin n)) (p : Parents n) (d : List (Fin n)) :
    (p,d) ∈ pairs G l ↔ p ∈ bForests G ∧ d.Sublist (damp l p) := by
  simp only [pairs,List.mem_flatMap,List.mem_map,Prod.mk.injEq,mem_subsets_iff]
  constructor
  · rintro ⟨q,hq,e,he,rfl,rfl⟩
    exact ⟨hq,he⟩
  · rintro ⟨hp,hd⟩
    exact ⟨p,hp,d,hd,rfl,rfl⟩

private theorem bvalid {n} (G : Graph n) (p : Parents n) (h : p ∈ bForests G) :
    weak G p = true ∧ ordinary G p = true :=
  ⟨(List.mem_filter.mp (List.mem_filter.mp h).1).2,(List.mem_filter.mp h).2⟩

private theorem pairs_nodup {n} (G : Graph n) (l : List (Fin n)) (hl : l.Nodup) :
    (pairs G l).Nodup := by
  have hb : (bForests G).Nodup := ((allParents_nodup n).filter _).filter _
  apply List.pairwise_flatMap.mpr
  refine ⟨fun p _ => List.pairwise_map.mpr
    ((subset_nodup _ (hl.filter _)).imp fun h e => h (congrArg Prod.snd e)),hb.imp ?_⟩
  intro p q hn a ha b hb h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  exact hn (congrArg Prod.fst h)

private theorem omitted_desc {n} (p : Parents n) (l d : List (Fin n))
    (hd : d.Sublist (damp l p)) (x : Fin n) (hx : keepComplement d x = false) :
    orderLabel l x < orderLabel l (p x) := by
  have hx' : x ∈ d := List.contains_iff_mem.mp ((Bool.not_eq_false' _).mp hx)
  exact (descends_label p l x).mp (List.mem_filter.mp (hd.subset hx')).2

private theorem image_injective {n} (G : Graph n) (l : List (Fin n)) (hl : l.Nodup)
    (hfull : ∀ x : Fin n, x ∈ l) (a b : Parents n × List (Fin n))
    (ha : a ∈ pairs G l) (hb : b ∈ pairs G l)
    (he : retainedTubes G a.1 (keepComplement a.2) =
      retainedTubes G b.1 (keepComplement b.2)) : a = b := by
  obtain ⟨p,d⟩ := a
  obtain ⟨q,e⟩ := b
  have ⟨hp,hd⟩ := (mem_pairs G l p d).mp ha
  have ⟨hq,he'⟩ := (mem_pairs G l q e).mp hb
  have h₁ := bvalid G p hp
  have h₂ := bvalid G q hq
  obtain ⟨rfl,hkeep⟩ := tubing_refinement_injective G p q (keepComplement d) (keepComplement e)
    (orderLabel l) (orderLabel_inj l hfull) h₁.1 h₂.1 h₁.2 h₂.2
    (fun x _ hx => omitted_desc p l d hd x hx)
    (fun x _ hx => omitted_desc q l e he' x hx) he
  congr 1
  apply eq_of_sublist_ext (hl.filter (descends p l)) hd he'
  intro x
  constructor
  · intro hx
    have hnp := descends_nonroot p l x (List.mem_filter.mp (hd.subset hx)).2
    have hk := (hkeep x hnp).symm
    change (!e.contains x) = (!d.contains x) at hk
    rw [List.contains_iff_mem.mpr hx] at hk
    exact List.contains_iff_mem.mp ((Bool.not_eq_false' _).mp hk)
  · intro hx
    have hnp := descends_nonroot p l x (List.mem_filter.mp (he'.subset hx)).2
    have hk := hkeep x hnp
    change (!d.contains x) = (!e.contains x) at hk
    rw [List.contains_iff_mem.mpr hx] at hk
    exact List.contains_iff_mem.mp ((Bool.not_eq_false' _).mp hk)

private theorem image_surjective {n} (G : Graph n) (l : List (Fin n))
    (hfull : ∀ x : Fin n, x ∈ l) (B : List (List (Fin n))) (hB : B ∈ tubings G) :
    ∃ a ∈ pairs G l, retainedTubes G a.1 (keepComplement a.2) = B := by
  obtain ⟨p,k,hw,ho,hdesc,hEq⟩ := tubing_refinement_surjective G (orderLabel l)
    (orderLabel_inj l hfull) B hB
  let d := (damp l p).filter (fun x => !k x)
  have hk (x : Fin n) (hx : p x ≠ x) : keepComplement d x = k x := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      cases hval : k x
      · have hm : x ∈ d := List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨hfull x,(descends_label p l x).mpr (hdesc x hx hval)⟩,by simp [hval]⟩
        have h' : d.contains x = true := List.contains_iff_mem.mpr hm
        simp only [keepComplement,h',Bool.not_true] at h
        contradiction
      · rfl
    · intro hk
      apply (Bool.not_eq_true' _).mpr
      apply Bool.eq_false_iff.mpr
      intro h
      have hm := (List.mem_filter.mp (List.contains_iff_mem.mp h : x ∈ d)).2
      simp [hk] at hm
  refine ⟨(p,d),(mem_pairs G l p d).mpr ⟨List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨allParents_complete p,hw⟩,ho⟩,List.filter_sublist⟩,?_⟩
  rw [← hEq]
  unfold retainedTubes
  have he : ((List.finRange n).filter fun v => decide (p v ≠ v) && keepComplement d v) =
      ((List.finRange n).filter fun v => decide (p v ≠ v) && k v) := by
    apply List.filter_congr
    intro x _
    by_cases hx : p x = x
    · simp [hx]
    · rw [hk x hx]
  rw [he]


private theorem tubing_image_perm {n} (G : Graph n) (l : List (Fin n)) (hl : l.Nodup)
    (hfull : ∀ x : Fin n, x ∈ l) :
    ((pairs G l).map fun a => retainedTubes G a.1 (keepComplement a.2)).Perm (tubings G) := by
  have ht : (tubings G).Nodup := (subset_nodup _ ((subset_nodup _ (List.nodup_finRange n)).filter _)).filter _
  apply (List.perm_ext_iff_of_nodup _ ht).mpr
  · intro B
    constructor
    · intro h
      obtain ⟨⟨p,d⟩,ha,rfl⟩ := List.mem_map.mp h
      have hv := bvalid G p ((mem_pairs G l p d).mp ha).1
      exact retainedTubes_is_tubing G p (keepComplement d) hv.1 hv.2
    · intro h
      obtain ⟨a,ha,he⟩ := image_surjective G l hfull B h
      exact List.mem_map.mpr ⟨a,ha,he⟩
  · apply List.pairwise_map.mpr
    apply (pairs_nodup G l hl).imp_of_mem
    intro a b ha hb hn he
    exact hn (image_injective G l hl hfull a b ha hb he)
end GDW

namespace GDW
open LabelOrders

private theorem omitted_count {n} (p : Parents n) (l d : List (Fin n)) (hl : l.Nodup)
    (h : d.Sublist (damp l p)) :
    (List.finRange n).countP (fun x => decide (p x ≠ x) && !keepComplement d x) = d.length := by
  have hs : d.Sublist l := h.trans List.filter_sublist
  have hd : d.Nodup := hs.nodup hl
  have hf : ((List.finRange n).filter d.contains).Perm d := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hd).mpr
    intro x
    simp
  rw [← hf.length_eq, List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  by_cases hx : x ∈ d
  · have hd := (List.mem_filter.mp (h.subset hx)).2
    simp [keepComplement,descends_nonroot p l x hd]
  · simp [keepComplement,hx]

private theorem image_dimension {n} (G : Graph n) (l : List (Fin n)) (hl : l.Nodup)
    (a : Parents n × List (Fin n)) (ha : a ∈ pairs G l) :
    n - (components G).length - (retainedTubes G a.1 (keepComplement a.2)).length = a.2.length := by
  obtain ⟨p,d⟩ := a
  obtain ⟨hp,hd⟩ := (mem_pairs G l p d).mp ha
  rw [retainedTubes_dimension G p _ (bvalid G p hp).1]
  exact omitted_count p l d hl hd

private theorem flatMap_sum_int {α β : Type} (ps : List α) (f : α → List β) (g : β → Int) :
    ((ps.flatMap f).map g).sum = (ps.map fun p => ((f p).map g).sum).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

/-- For every label order, ordinary graph forests give exactly the
coefficients of the Challenge tubing h-polynomial. -/
theorem hCoeff_eq_ordinary {n} (G : Graph n) (l : List (Fin n)) (hl : l ∈ labelings n) (j : Nat) :
    hCoeff G j = (forestCount (bForests G) l j : Int) := by
  obtain ⟨hlen,hnd,hsub⟩ := (mem_orders _ _ _ _).mp hl
  have hperm : l.Perm (List.finRange n) :=
    perm_of_full hnd (List.nodup_finRange n) (fun _ _ => List.mem_finRange _)
      (by simpa using hlen)
  have hfull (x : Fin n) : x ∈ l := hperm.mem_iff.mpr (List.mem_finRange x)
  have hm := sum_perm ((tubing_image_perm G l hnd hfull).map
    (fun b => faceTerm (n - (components G).length - b.length) j))
  rw [List.map_map] at hm
  have hdim : ((pairs G l).map ((fun b => faceTerm (n - (components G).length - b.length) j) ∘
        (fun a => retainedTubes G a.1 (keepComplement a.2)))) =
      ((pairs G l).map fun a => faceTerm a.2.length j) := by
    apply List.map_congr_left
    intro a ha
    exact congrArg (fun d => faceTerm d j) (image_dimension G l hnd a ha)
  rw [hdim] at hm
  change ((pairs G l).map fun a => faceTerm a.2.length j).sum = hCoeff G j at hm
  rw [← hm]
  unfold pairs
  rw [flatMap_sum_int]
  simp only [List.map_map,Function.comp_def,descending_face_sum]
  have hc (p : Parents n) : (damp l p).length = countEdges (parentEdge p) l := by
    rw [damp,← List.countP_eq_length_filter,countEdges_descends p l hnd]
  rw [show (fun p => if (damp l p).length = j then (1 : Int) else 0) =
      (fun p => if countEdges (parentEdge p) l = j then 1 else 0) from funext (fun p => by rw [hc])]
  let ps := bForests G
  change (ps.map fun p => if countEdges (parentEdge p) l = j then (1 : Int) else 0).sum =
    (ps.countP (fun p => countEdges (parentEdge p) l == j) : Int)
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,beq_iff_eq]
    split <;> omega

end GDW
