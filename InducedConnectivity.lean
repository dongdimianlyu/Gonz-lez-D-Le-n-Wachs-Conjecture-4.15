module
public import Definitions
@[expose] public section
namespace GDW

theorem mem_subsets_iff {α : Type} (a s : List α) :
    a ∈ subsets s ↔ a.Sublist s := by
  induction s generalizing a with
  | nil => simp [subsets]
  | cons x xs ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨b,h,rfl⟩)
      · exact h.cons x
      · exact h.cons_cons x
    · intro h
      cases h with
      | cons _ h => exact Or.inl h
      | cons_cons _ h => exact Or.inr ⟨_,h,rfl⟩

theorem subset_nodup {α : Type} (s : List α) (hs : s.Nodup) : (subsets s).Nodup := by
  induction s with
  | nil => simp [subsets]
  | cons x xs ih =>
    have ⟨hn,ht⟩ := List.nodup_cons.mp hs
    simp only [subsets,List.nodup_append]
    refine ⟨ih ht, ?_, ?_⟩
    · apply List.pairwise_map.mpr
      exact (ih ht).imp fun h e => h (List.cons.inj e).2
    · intro a ha b hb e
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      subst a
      exact hn (((mem_subsets_iff _ _).mp ha).subset (by simp))

theorem connected_cut {n} (G : Graph n) (s : List (Fin n)) :
    connected G s = true ↔ s ≠ [] ∧
      ∀ a, a.Sublist s → a ≠ [] → a.length < s.length →
        ∃ x ∈ a, ∃ y ∈ s, y ∉ a ∧ G.edge x y = true := by
  simp only [connected,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true, mem_subsets_iff]
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun a ha hn hl => ?_⟩
    have hh := h a ha
    have he : a.length ≠ s.length := by omega
    simpa [List.isEmpty_iff,hn,he,List.any_eq_true,Bool.and_eq_true] using hh
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun a ha => ?_⟩
    by_cases hn : a = []
    · simp [hn]
    by_cases he : a.length = s.length
    · simp [he]
    have hl := ha.length_le
    have hw := h a ha hn (by omega)
    simpa [List.isEmpty_iff,hn,he,List.any_eq_true,Bool.and_eq_true] using hw

end GDW

namespace GDW
theorem connected_filter_cut {n} (G : Graph n) (s : List (Fin n))
    (hs : connected G s = true) (pred : Fin n → Bool) (x y : Fin n)
    (hx : x ∈ s) (hy : y ∈ s) (hpx : pred x = true) (hpy : pred y = false) :
    ∃ a ∈ s, ∃ b ∈ s, pred a = true ∧ pred b = false ∧ G.edge a b = true := by
  let A := s.filter pred
  have ha : x ∈ A := List.mem_filter.mpr ⟨hx,hpx⟩
  have hb : y ∉ A := by simp [A,hpy]
  have hlen : A.length < s.length := by
    have h := List.filter_sublist (p := pred) (l := s)
    have hle := h.length_le
    apply Classical.byContradiction
    intro he
    change ¬ (s.filter pred).length < s.length at he
    have hh := h.eq_of_length (by omega)
    apply hb
    change y ∈ s.filter pred
    rwa [hh]
  obtain ⟨a,ha,b,hb',hb'',he⟩ :=
    (connected_cut G s).mp hs |>.2 A List.filter_sublist (List.ne_nil_of_mem ha) hlen
  obtain ⟨ha',hpa⟩ := List.mem_filter.mp ha
  exact ⟨a,ha',b,hb',hpa,by simpa [A,hb'] using hb'',he⟩
end GDW

namespace GDW
/-- A connected induced subgraph cannot meet both sides of a cut with no
crossing edge. Reusable for disjoint components and compatible tubings. -/
theorem connected_stays_on_side {n} (G : Graph n) (s : List (Fin n))
    (hs : connected G s = true) (pred : Fin n → Bool) {x y : Fin n}
    (hx : x ∈ s) (hy : y ∈ s) (hpx : pred x = true)
    (hn : ∀ a ∈ s, ∀ b ∈ s, pred a = true → pred b = false → G.edge a b = false) :
    pred y = true := by
  cases h : pred y with
  | true => rfl
  | false =>
    obtain ⟨a,ha,b,hb,pa,pb,he⟩ := connected_filter_cut G s hs pred x y hx hy hpx h
    rw [hn a ha b hb pa pb] at he
    contradiction

theorem connected_union {n} (G : Graph n) (U a b : List (Fin n))
    (ha : connected G a = true) (hb : connected G b = true)
    (hU : U.Nodup) (haU : a ⊆ U) (hbU : b ⊆ U) (x : Fin n) (hx : x ∈ a) (hx' : x ∈ b) :
    connected G (U.filter fun y => a.contains y || b.contains y) = true := by
  let s := U.filter fun y => a.contains y || b.contains y
  have hs (y : Fin n) : y ∈ s ↔ y ∈ a ∨ y ∈ b := by
    simp only [s,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]
    exact ⟨And.right,fun hy => ⟨hy.elim (fun h => haU h) (fun h => hbU h),hy⟩⟩
  apply (connected_cut G s).mpr
  refine ⟨List.ne_nil_of_mem ((hs x).mpr (Or.inl hx)),?_⟩
  intro c hc hcne hlt
  apply Classical.byContradiction
  intro hn
  have nocross (u v : Fin n) (hu : u ∈ s) (hv : v ∈ s) :
      c.contains u ≠ c.contains v → G.edge u v = false := by
    intro he
    cases hu' : c.contains u <;> cases hv' : c.contains v
    · exact False.elim (he (hu'.trans hv'.symm))
    · apply Bool.eq_false_iff.mpr
      intro hh
      exact hn ⟨v,List.contains_iff_mem.mp hv',u,hu,
        fun h => Bool.noConfusion (hu'.symm.trans (List.contains_iff_mem.mpr h)),
        (G.symm v u).trans hh⟩
    · apply Bool.eq_false_iff.mpr
      intro hh
      exact hn ⟨u,List.contains_iff_mem.mp hu',v,hv,
        fun h => Bool.noConfusion (hv'.symm.trans (List.contains_iff_mem.mpr h)),hh⟩
    · exact False.elim (he (hu'.trans hv'.symm))
  have stays (l : List (Fin n)) (hl : connected G l = true) (hsub : l ⊆ s)
      (hlx : x ∈ l) (y : Fin n) (hy : y ∈ l) : c.contains y = c.contains x := by
    cases h : c.contains x
    · have h' := connected_stays_on_side G l hl (fun v => !c.contains v) hlx hy
          (by simp only [h,Bool.not_false]) (by
            intro u hu v hv hu' hv'
            apply nocross u v (hsub hu) (hsub hv)
            intro he
            have hn : (!c.contains u) ≠ (!c.contains v) := by rw [hu',hv']; decide
            exact hn (congrArg Bool.not he))
      simpa [h] using h'
    · exact connected_stays_on_side G l hl c.contains hlx hy h (by
        intro u hu v hv hu' hv'
        exact nocross u v (hsub hu) (hsub hv) (fun he => Bool.noConfusion (hu'.symm.trans (he.trans hv'))))
  have hall (y : Fin n) (hy : y ∈ s) : c.contains y = c.contains x :=
    (hs y).mp hy |>.elim
      (stays a ha (fun {_} hz => (hs _).mpr (.inl hz)) hx y)
      (stays b hb (fun {_} hz => (hs _).mpr (.inr hz)) hx' y)
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil c hcne
  have hxx : c.contains x = true := (hall y (hc.subset hy)).symm.trans (List.contains_iff_mem.mpr hy)
  have hsub : s ⊆ c :=
    fun z hz => List.contains_iff_mem.mp ((hall z hz).trans hxx)
  have hsnd : s.Nodup := hU.filter _
  have := hsnd.length_le_of_subset hsub
  omega
end GDW

namespace GDW
theorem maximal_connected_contains {n} (G : Graph n) {U c a : List (Fin n)}
    (hu : U.Nodup) (hc : c.Sublist U) (ha : a.Sublist U)
    (hcc : connected G c = true) (haa : connected G a = true)
    (hmax : ∀ s, s.Sublist U → connected G s = true → c ⊆ s → s.length ≤ c.length)
    (x : Fin n) (hxc : x ∈ c) (hxa : x ∈ a) : a ⊆ c := by
  let s := U.filter fun y => c.contains y || a.contains y
  have hs : connected G s = true := connected_union G U c a hcc haa hu hc.subset ha.subset x hxc hxa
  have hcs : c ⊆ s := fun {_} h => List.mem_filter.mpr
    ⟨hc.subset h, by rw [List.contains_iff_mem.mpr h]; rfl⟩
  have hs' : s.Sublist U := List.filter_sublist
  have hl := hmax s hs' hs hcs
  have h : c.Sublist s := by
    have hf := hc.filter (fun y => c.contains y || a.contains y)
    rwa [List.filter_eq_self.mpr (fun _ hy => by rw [List.contains_iff_mem.mpr hy]; rfl)] at hf
  have he : c = s := h.eq_of_length (by have := h.length_le; omega)
  intro y hy
  rw [he]
  exact List.mem_filter.mpr
    ⟨ha.subset hy, by simp only [List.contains_iff_mem.mpr hy,Bool.or_true]⟩

def inducedComponents {n} (G : Graph n) (U : List (Fin n)) :=
  let tubes := (subsets U).filter (connected G)
  tubes.filter fun s => !(tubes.any fun u => s.length < u.length && s.all u.contains)

theorem induced_absorb {n} (G : Graph n) (U : List (Fin n)) (hu : U.Nodup) {c a : List (Fin n)}
    (hc : c ∈ inducedComponents G U) (ha : a.Sublist U)
    (haa : connected G a = true) (x : Fin n) (hxc : x ∈ c) (hxa : x ∈ a) :
    a ⊆ c := by
  unfold inducedComponents at hc
  obtain ⟨hc,hm⟩ := List.mem_filter.mp hc
  obtain ⟨hc,hcc⟩ := List.mem_filter.mp hc
  apply maximal_connected_contains G hu ((mem_subsets_iff _ _).mp hc)
    ha hcc haa _ x hxc hxa
  intro s hs hconn hsub
  apply Nat.le_of_not_gt
  intro hl
  have ht : ((subsets U).filter (connected G)).any
      (fun u => decide (c.length < u.length) && c.all u.contains) = true := List.any_eq_true.mpr
    ⟨s,List.mem_filter.mpr ⟨(mem_subsets_iff _ _).mpr hs,hconn⟩,
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hl,List.all_eq_true.mpr
        (fun _ hy => List.contains_iff_mem.mpr (hsub hy))⟩⟩
  rw [ht] at hm
  contradiction

theorem components_absorb {n} (G : Graph n) {c a : List (Fin n)}
    (hc : c ∈ components G) (ha : a.Sublist (List.finRange n))
    (haa : connected G a = true) (x : Fin n) (hxc : x ∈ c) (hxa : x ∈ a) :
    a ⊆ c := induced_absorb G _ (List.nodup_finRange n) hc ha haa x hxc hxa

end GDW

namespace GDW
theorem canonical_sublist {α : Type} [DecidableEq α] {U a : List α}
    (h : a.Sublist U) (hu : U.Nodup) : U.filter a.contains = a := by
  induction h with
  | slnil => rfl
  | cons x h ih =>
    rename_i l m
    have ⟨hn,ht⟩ := List.nodup_cons.mp hu
    have hx : l.contains x ≠ true := fun hh => hn (h.subset (List.contains_iff_mem.mp hh))
    rw [List.filter_cons_of_neg hx, ih ht]
  | cons_cons x h ih =>
    rename_i l m
    have ⟨hn,ht⟩ := List.nodup_cons.mp hu
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    calc
      m.filter (x::l).contains = m.filter l.contains := by
        apply List.filter_congr
        intro y hy
        have hne : y ≠ x := fun e => hn (e ▸ hy)
        simp only [List.contains_cons,beq_eq_false_iff_ne.mpr hne,Bool.false_or]
      _ = l := ih ht

theorem eq_of_sublist_ext {α : Type} [DecidableEq α] {U a b : List α}
    (hu : U.Nodup) (ha : a.Sublist U) (hb : b.Sublist U)
    (hab : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  rw [← canonical_sublist ha hu,← canonical_sublist hb hu]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem] using hab x

theorem max_by_length {α : Type} (l : List (List α)) (hl : l ≠ []) :
    ∃ c ∈ l, ∀ b ∈ l, b.length ≤ c.length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l = []
    · subst l
      exact ⟨a,by simp, by simp⟩
    · obtain ⟨c,hc,hcmax⟩ := ih h
      by_cases hle : a.length ≤ c.length
      · exact ⟨c,by simp [hc],by simpa using And.intro hle hcmax⟩
      · refine ⟨a,by simp,?_⟩
        intro b hb
        cases List.mem_cons.mp hb with
        | inl h => subst b; omega
        | inr h => have := hcmax b h; omega

theorem induced_spec {n} (G : Graph n) (U : List (Fin n)) (c : List (Fin n)) (hc : c ∈ inducedComponents G U) :
    c.Sublist U ∧ connected G c = true := by
  unfold inducedComponents at hc
  obtain ⟨h,hc'⟩ := List.mem_filter.mp (List.mem_filter.mp hc).1
  exact ⟨(mem_subsets_iff _ _).mp h,hc'⟩

theorem induced_cover {n} (G : Graph n) (U : List (Fin n)) (x : Fin n) (hx : x ∈ U) :
    ∃ c ∈ inducedComponents G U, x ∈ c := by
  let L := (subsets U).filter fun s => connected G s && s.contains x
  have hsingle : [x] ∈ L := by
    apply List.mem_filter.mpr
    refine ⟨(mem_subsets_iff _ _).mpr (List.singleton_sublist.mpr hx),?_⟩
    simp [connected,subsets]
  obtain ⟨c,hc,hmax⟩ := max_by_length L (List.ne_nil_of_mem hsingle)
  have ⟨hs,h⟩ := List.mem_filter.mp hc
  simp only [Bool.and_eq_true,List.contains_iff_mem] at h
  refine ⟨c, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hs,h.1⟩,?_⟩,h.2⟩
  apply (Bool.not_eq_true' _).mpr
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp ht
  obtain ⟨hb,hbconn⟩ := List.mem_filter.mp hb
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have hb' : b ∈ L := List.mem_filter.mpr ⟨hb,(Bool.and_eq_true _ _).mpr ⟨hbconn,hh.2 x h.2⟩⟩
  have := hmax b hb'
  omega

theorem components_spec {n} (G : Graph n) (c : List (Fin n)) (hc : c ∈ components G) :
    c.Sublist (List.finRange n) ∧ connected G c = true :=
  induced_spec G _ c hc

theorem component_cover {n} (G : Graph n) (x : Fin n) :
    ∃ c ∈ components G, x ∈ c := induced_cover G _ x (by simp)

theorem components_unique {n} (G : Graph n) {c b : List (Fin n)} (x : Fin n)
    (hc : c ∈ components G) (hb : b ∈ components G) (hx : x ∈ c) (hy : x ∈ b) :
    c = b := by
  have h₁ := components_spec G c hc
  have h₂ := components_spec G b hb
  exact eq_of_sublist_ext (List.nodup_finRange n) h₁.1 h₂.1 fun _ =>
    ⟨fun h => components_absorb G hb h₁.1 h₁.2 x hy hx h,
      fun h => components_absorb G hc h₂.1 h₂.2 x hx hy h⟩

end GDW

namespace GDW
/-- A root and any collection of connected branches touching it form a
connected set. The branches only need to cover the remaining vertices. -/
theorem connected_of_branches {n} (G : Graph n) (S : List (Fin n))
    (r : Fin n) (hr : r ∈ S) (branches : List (List (Fin n)))
    (hs : S.Nodup)
    (hcover : ∀ v ∈ S, v = r ∨ ∃ b ∈ branches, v ∈ b)
    (hbranch : ∀ b ∈ branches, connected G b = true ∧ b ⊆ S ∧
      ∃ x ∈ b, G.edge r x = true) : connected G S = true := by
  apply (connected_cut G S).mpr
  refine ⟨List.ne_nil_of_mem hr,?_⟩
  intro c hc hn hl
  apply Classical.byContradiction
  intro hno
  have hsame (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S)
      (he : G.edge u v = true) : c.contains u = c.contains v := by
    cases huc : c.contains u <;> cases hvc : c.contains v
    · rfl
    · exfalso
      exact hno ⟨v,List.contains_iff_mem.mp hvc,u,hu,
        fun hh => Bool.noConfusion (huc.symm.trans (List.contains_iff_mem.mpr hh)),
        (G.symm v u).trans he⟩
    · exfalso
      exact hno ⟨u,List.contains_iff_mem.mp huc,v,hv,
        fun hh => Bool.noConfusion (hvc.symm.trans (List.contains_iff_mem.mpr hh)),he⟩
    · rfl
  have same_root (v : Fin n) (hv : v ∈ S) : c.contains v = c.contains r := by
    obtain h | ⟨b,hb,hvb⟩ := hcover v hv
    · rw [h]
    obtain ⟨hconn,hsub,x,hxb,hre⟩ := hbranch b hb
    have hx := hsame r x hr (hsub hxb) hre
    rw [hx]
    cases hx' : c.contains x
    · have hvc := connected_stays_on_side G b hconn (fun a => !c.contains a) hxb hvb
          (by simp only [hx',Bool.not_false]) (by
            intro a ha d hd hpa hpd
            apply Bool.eq_false_iff.mpr
            intro he
            have heq := congrArg Bool.not (hsame a d (hsub ha) (hsub hd) he)
            exact Bool.noConfusion (hpa.symm.trans (heq.trans hpd)))
      exact (Bool.not_eq_true' _).mp hvc
    · exact connected_stays_on_side G b hconn c.contains hxb hvb hx' (by
        intro a ha d hd hpa hpd
        apply Bool.eq_false_iff.mpr
        intro he
        exact Bool.noConfusion (hpa.symm.trans ((hsame a d (hsub ha) (hsub hd) he).trans hpd)))
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil c hn
  have he := (same_root v (hc.subset hv)).symm.trans (List.contains_iff_mem.mpr hv)
  have hs' : S ⊆ c := fun {x} hx => List.contains_iff_mem.mp ((same_root x hx).trans he)
  have := hs.length_le_of_subset hs'
  omega

end GDW

namespace GDW
theorem induced_unique {n} (G : Graph n) (U : List (Fin n)) (hu : U.Nodup)
    {a b : List (Fin n)} (x : Fin n) (ha : a ∈ inducedComponents G U)
    (hb : b ∈ inducedComponents G U) (hxa : x ∈ a) (hxb : x ∈ b) : a = b := by
  obtain ⟨ha₀,ha₁⟩ := induced_spec G U a ha
  obtain ⟨hb₀,hb₁⟩ := induced_spec G U b hb
  exact eq_of_sublist_ext hu ha₀ hb₀ (fun _ =>
    ⟨fun h => induced_absorb G U hu hb ha₀ ha₁ x hxb hxa h,
      fun h => induced_absorb G U hu ha hb₀ hb₁ x hxa hxb h⟩)

theorem sublist_of_subset_canonical {α : Type} [DecidableEq α] {U a b : List α}
    (hu : U.Nodup) (ha : a.Sublist U) (hb : b.Sublist U) (h : a ⊆ b) : a.Sublist b := by
  have ht := ha.filter b.contains
  rw [canonical_sublist hb hu] at ht
  rwa [List.filter_eq_self.mpr fun x hx => List.contains_iff_mem.mpr (h hx)] at ht

theorem induced_localize {n} (G : Graph n) (U a : List (Fin n)) (hu : U.Nodup)
    (ha : a.Sublist U) (hconn : connected G a = true) :
    ∃ b : List (Fin n), b ∈ inducedComponents G U ∧ a.Sublist b ∧
      ∀ c ∈ inducedComponents G U, a ⊆ c → c = b := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil a ((connected_cut G a).mp hconn).1
  obtain ⟨b,hb,hxb⟩ := induced_cover G U x (ha.subset hx)
  refine ⟨b,hb,sublist_of_subset_canonical hu ha (induced_spec G U b hb).1
    (induced_absorb G U hu hb ha hconn x hxb hx),?_⟩
  intro c hc hac
  exact induced_unique G U hu x hc hb (hac hx) hxb
end GDW

namespace GDW
theorem pair_connected {n} (G : Graph n) (x y : Fin n) (he : G.edge x y = true) :
    connected G [x,y] = true := by
  have hxy : x ≠ y := by
    intro h
    subst y
    rw [G.loopless] at he
    contradiction
  have hyx := (G.symm y x).trans he
  simp [connected,subsets,he,hyx,hxy,Ne.symm hxy]

theorem induced_edge_closed {n} (G : Graph n) (U : List (Fin n)) (hu : U.Nodup)
    {b : List (Fin n)} (hb : b ∈ inducedComponents G U)
    (x y : Fin n) (hx : x ∈ b) (hy : y ∈ U) (he : G.edge x y = true) :
    y ∈ b := by
  have hx' := (induced_spec G U b hb).1.subset hx
  let a := U.filter (fun v => v == x || v == y)
  have ha : a = [x,y] ∨ a = [y,x] := by
    have hp : a.Perm [x,y] := by
      apply (List.perm_ext_iff_of_nodup (hu.filter _) _).mpr
      · intro v
        simp only [ List.mem_filter,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false]
        exact ⟨And.right,fun h => ⟨h.elim (fun e => e.symm ▸ hx') (fun e => e.symm ▸ hy),h⟩⟩
      · have hne : x ≠ y := by
          intro h
          subst y
          rw [G.loopless] at he
          contradiction
        simp [hne]
    have hlen := hp.length_eq
    have hhead (s : Fin n) (ss : List (Fin n)) (hs : a = s::ss) :
        s = x ∨ s = y := by
      have hh := hp.mem_iff.mp (show s ∈ a from hs.symm ▸ List.mem_cons_self)
      simpa using hh
    cases ha : a with
    | nil => simp [ha] at hlen
    | cons p ps =>
      cases hp' : ps with
      | nil => simp [ha,hp'] at hlen
      | cons q qs =>
        have ht : qs = [] := List.length_eq_zero_iff.mp (by rw [ha,hp'] at hlen; simp only [List.length_cons,List.length_nil] at hlen; omega)
        subst qs
        have hp'' : [p,q].Perm [x,y] := by simpa [ha,hp'] using hp
        have pn := hhead p [q] (by rw [ha,hp'])
        have qn := hp''.mem_iff.mp (show q ∈ [p,q] by simp)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at qn
        have hn : p ≠ q := by
          have h := hu.filter (fun v => v == x || v == y)
          change a.Nodup at h
          simpa [ha,hp'] using h
        rcases pn with rfl | rfl <;> rcases qn with rfl | rfl <;> simp_all
  have hc : connected G a = true := ha.elim (fun h => h.symm ▸ pair_connected G x y he)
    (fun h => h.symm ▸ pair_connected G y x ((G.symm y x).trans he))
  exact induced_absorb G U hu hb List.filter_sublist hc x hx
    (by simp [hx']) (by simp [hy])

end GDW

namespace GDW
theorem component_touches_deleted_root {n} (G : Graph n) (S : List (Fin n)) (r : Fin n)
    (hd : S.Nodup) (hS : connected G S = true) (hr : r ∈ S)
    (b : List (Fin n)) (hb : b ∈ inducedComponents G (S.filter (· != r))) :
    ∃ v ∈ b, G.edge r v = true := by
  let U := S.filter (· != r)
  obtain ⟨hsub,hconn⟩ := induced_spec G U b hb
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil b ((connected_cut G b).mp hconn).1
  have hvs := (List.mem_filter.mp (hsub.subset hv)).1
  have hnot : b.contains r = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have he := (List.mem_filter.mp (hsub.subset (List.contains_iff_mem.mp h))).2
    simp at he
  obtain ⟨x,hx,y,hy,hxb,hyb,hxy⟩ :=
    connected_filter_cut G S hS b.contains v r hvs hr (List.contains_iff_mem.mpr hv) hnot
  have hy' : y = r := by
    apply Classical.byContradiction
    intro he
    have hyU : y ∈ U := List.mem_filter.mpr ⟨hy,bne_iff_ne.mpr he⟩
    have hyb' := induced_edge_closed G U (hd.filter _) hb x y (List.contains_iff_mem.mp hxb) hyU hxy
    exact Bool.noConfusion (hyb.symm.trans (List.contains_iff_mem.mpr hyb'))
  exact ⟨x,List.contains_iff_mem.mp hxb,(G.symm r x).trans (hy' ▸ hxy)⟩
end GDW
