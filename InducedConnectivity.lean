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

theorem components_absorb {n} (G : Graph n) {c a : List (Fin n)}
    (hc : c ∈ components G) (ha : a.Sublist (List.finRange n))
    (haa : connected G a = true) (x : Fin n) (hxc : x ∈ c) (hxa : x ∈ a) :
    a ⊆ c := by
  unfold components at hc
  obtain ⟨hc,hm⟩ := List.mem_filter.mp hc
  obtain ⟨hc,hcc⟩ := List.mem_filter.mp hc
  apply maximal_connected_contains G (List.nodup_finRange n) ((mem_subsets_iff _ _).mp hc)
    ha hcc haa _ x hxc hxa
  intro s hs hconn hsub
  apply Nat.le_of_not_gt
  intro hl
  have ht : ((subsets (List.finRange n)).filter (connected G)).any
      (fun u => decide (c.length < u.length) && c.all u.contains) = true := List.any_eq_true.mpr
    ⟨s,List.mem_filter.mpr ⟨(mem_subsets_iff _ _).mpr hs,hconn⟩,
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hl,List.all_eq_true.mpr
        (fun _ hy => List.contains_iff_mem.mpr (hsub hy))⟩⟩
  rw [ht] at hm
  contradiction
end GDW
