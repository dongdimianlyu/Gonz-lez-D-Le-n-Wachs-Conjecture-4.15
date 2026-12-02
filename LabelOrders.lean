module
public import DescentCoefficients
@[expose] public section
namespace GDW.LabelOrders
/-- Enumerate vertex orders by choosing their largest-labeled vertex first.
A vertex's outgoing edges to later vertices are exactly its descents. -/
def orders {α : Type} [DecidableEq α] (U : List α) (live : α → Bool) :
    Nat → List (List α)
  | 0 => [[]]
  | k+1 => (U.filter live).flatMap fun v =>
      (orders U (fun x => live x && x != v) k).map (v :: ·)

def countEdges {α : Type} (edge : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (xs.countP (edge x)) + countEdges edge xs

def coeff {α : Type} (edge : α → α → Bool) (ls : List (List α)) (j : Int) : Nat :=
  ls.countP fun l => ((countEdges edge l : Nat) : Int) == j

theorem countEdges_append_one {α : Type} (edge : α → α → Bool) (l : List α) (v : α) :
    countEdges edge (l ++ [v]) = countEdges edge l + l.countP (fun x => edge x v) := by
  induction l with
  | nil => simp [countEdges]
  | cons x xs ih =>
    simp only [List.cons_append, countEdges, List.countP_append, List.countP_cons,
      List.countP_nil, Nat.zero_add, ih]
    omega

theorem countEdges_reverse {α : Type} (edge : α → α → Bool) (l : List α) :
    countEdges edge l.reverse = countEdges (fun x y => edge y x) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [List.reverse_cons, countEdges_append_one, ih, List.countP_reverse, countEdges,
      Nat.add_comm]

theorem mem_orders {α : Type} [DecidableEq α] (U : List α) (live : α → Bool)
    (k : Nat) (l : List α) : l ∈ orders U live k ↔
    l.length = k ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ U ∧ live x = true := by
  induction k generalizing live l with
  | zero =>
    cases l <;> simp [orders]
  | succ k ih =>
    cases l with
    | nil => simp [orders]
    | cons v l =>
      simp only [orders, List.mem_flatMap, List.mem_filter, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.nodup_cons, List.mem_cons]
      constructor
      · rintro ⟨x, hx, rest, hr, rfl, rfl⟩
        obtain ⟨h₁,h₂,h₃⟩ := (ih _ _).mp hr
        simp only [Bool.and_eq_true, bne_iff_ne] at h₃
        exact ⟨h₁, ⟨fun hm => (h₃ _ hm).2.2 rfl, h₂⟩, fun a ha =>
          ha.elim (fun e => e ▸ hx) (fun h => ⟨(h₃ a h).1,(h₃ a h).2.1⟩)⟩
      · rintro ⟨h₁,⟨hn,h₂⟩,h₃⟩
        refine ⟨v,h₃ v (.inl rfl),l,(ih _ _).mpr ⟨h₁,h₂,?_⟩,rfl,rfl⟩
        intro x hx
        have h := h₃ x (.inr hx)
        simp [h, show x ≠ v from fun e => hn (e ▸ hx)]

theorem orders_nodup {α : Type} [DecidableEq α] (U : List α) (hu : U.Nodup)
    (live : α → Bool) (k : Nat) : (orders U live k).Nodup := by
  induction k generalizing live with
  | zero => simp [orders]
  | succ k ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro v _
      apply List.pairwise_map.mpr
      exact (ih _).imp fun h e => h (List.cons.inj e).2
    · apply (hu.filter _).imp
      intro a b hab x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj e).1

def flip {α : Type} (e : α → α → Bool) := fun x y => e y x

theorem coeff_flip {α : Type} [DecidableEq α] (e : α → α → Bool) (U : List α)
    (hu : U.Nodup) (live : α → Bool) (k : Nat) (j : Int) :
    coeff e (orders U live k) j = coeff (flip e) (orders U live k) j := by
  let L := orders U live k
  have hr (l : List α) : l.reverse ∈ L ↔ l ∈ L := by
    simp [L, mem_orders, (List.reverse_perm l).nodup_iff]
  have hn := orders_nodup U hu live k
  have hp : (L.map List.reverse).Perm L := by
    apply (List.perm_ext_iff_of_nodup _ hn).mpr
    · intro a
      constructor
      · rintro h
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        exact (hr l).mpr hl
      · intro h
        exact List.mem_map.mpr ⟨a.reverse,(hr a).mpr h,by simp⟩
    · apply List.pairwise_map.mpr
      exact hn.imp fun h e => h (by simpa using congrArg List.reverse e)
  unfold coeff
  change L.countP _ = L.countP _
  rw [← hp.countP_eq (p := fun l => (countEdges e l : Int) == j)]
  simp [List.countP_map, Function.comp_def, countEdges_reverse]
  rfl

theorem perm_of_full {α : Type} [DecidableEq α] {a b : List α}
    (ha : a.Nodup) (hb : b.Nodup) (hs : a ⊆ b) (hl : a.length = b.length) : a.Perm b := by
  apply (List.perm_ext_iff_of_nodup ha hb).mpr
  intro x
  refine ⟨fun h => hs h, fun hx => ?_⟩
  apply Classical.byContradiction
  intro hn
  have hd : (x::a).Nodup := List.nodup_cons.mpr ⟨hn, ha⟩
  have ht := hd.length_le_of_subset (l₂ := b) (by
    intro y h
    rcases List.mem_cons.mp h with rfl | h
    · exact hx
    · exact hs h)
  simp only [List.length_cons] at ht
  omega

def dropVertex {α : Type} [DecidableEq α] (live : α → Bool) (v x : α) := live x && x != v

private theorem split_perm {α : Type} [DecidableEq α] (U : List α) (hu : U.Nodup)
    (live : α → Bool) (v : α) (hv : v ∈ U.filter live) :
    (U.filter live).Perm (v :: U.filter (dropVertex live v)) := by
  apply (List.perm_ext_iff_of_nodup (hu.filter _) _).mpr
  · intro a
    simp only [List.mem_cons,List.mem_filter,dropVertex,Bool.and_eq_true,bne_iff_ne] at *
    by_cases h : a = v <;> grind
  · exact List.nodup_cons.mpr ⟨by simp [dropVertex],hu.filter _⟩

def row {α : Type} [DecidableEq α] (U : List α) (live : α → Bool) (e : α → α → Bool) :=
  coeff e (orders U live (U.filter live).length)

theorem largest_recurrence {α : Type} [DecidableEq α] (U : List α) (hu : U.Nodup)
    (live : α → Bool) (e : α → α → Bool) (k : Nat) (hk : (U.filter live).length = k+1)
    (j : Int) : row U live e j = ((U.filter live).map fun v =>
      row U (dropVertex live v) e (j - (U.filter (dropVertex live v)).countP (e v))).sum := by
  unfold row
  rw [hk]
  simp only [orders,coeff,List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  have hlen := (split_perm U hu live v hv).length_eq
  simp only [List.length_cons, hk, Nat.add_right_cancel_iff] at hlen
  rw [← hlen]
  change ((List.map (v :: ·) (orders U (dropVertex live v) k)).countP _) = _
  rw [List.countP_map]
  apply List.countP_congr
  intro l hl
  obtain ⟨h₁,h₂,h₃⟩ := (mem_orders U (dropVertex live v) k l).mp hl
  have hp := perm_of_full h₂ (hu.filter (dropVertex live v))
    (fun x hx => List.mem_filter.mpr (h₃ x hx)) (h₁.trans hlen)
  simp only [Function.comp_apply, countEdges]
  rw [hp.countP_eq (p := e v)]
  simp only [beq_iff_eq, Int.natCast_add]
  omega

def size {α : Type} (e : α → α → Bool) (l : List α) := countEdges e l + countEdges (flip e) l

theorem size_perm {α : Type} (e : α → α → Bool) {a b : List α} (hp : a.Perm b) :
    size e a = size e b := by
  induction hp with
  | nil => rfl
  | cons x hp ih =>
    simp only [size,countEdges] at *
    rw [hp.countP_eq (p := e x),hp.countP_eq (p := flip e x)]
    omega
  | swap x y l =>
    simp only [size,countEdges,List.countP_cons]
    cases h : e x y <;> cases h' : e y x <;> simp [flip,h,h'] <;> omega
  | trans _ _ ha hb => exact ha.trans hb

theorem smallest_recurrence {α : Type} [DecidableEq α] (U : List α) (hu : U.Nodup)
    (live : α → Bool) (e : α → α → Bool) (k : Nat) (hk : (U.filter live).length = k+1)
    (j : Int) : row U live e j = ((U.filter live).map fun v =>
      row U (dropVertex live v) e (j - (U.filter (dropVertex live v)).countP (flip e v))).sum := by
  rw [show row U live e j = row U live (flip e) j from coeff_flip e U hu _ _ _,
      largest_recurrence U hu live (flip e) k hk]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact (coeff_flip e U hu _ _ _).symm

/-- All-labelings descent unimodality for every simple directed relation with
at most one incoming edge per vertex. Choosing live = true gives the full forest. -/
theorem forest_unimodal {α : Type} [DecidableEq α] (U : List α) (hu : U.Nodup)
    (e : α → α → Bool) (parent_bound : ∀ v ∈ U, U.countP (flip e v) ≤ 1)
    (live : α → Bool) : SymmetricUnimodal (size e (U.filter live)) (row U live e) := by
  generalize h : (U.filter live).length = k
  induction k generalizing live with
  | zero =>
    have hn := List.length_eq_zero_iff.mp h
    simp only [row,hn,List.length_nil,orders,
      countEdges,size,Int.ofNat_zero,Nat.zero_add]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      have : (0 : Int) ≠ j := by omega
      simp [coeff,countEdges,this]
    · intro j
      by_cases hj : j = 0
      · subst j; rfl
      · have hh : (0 : Int) ≠ -j := by omega
        simp [coeff,countEdges,hh,Ne.symm hj]
    · intro j hj
      have : (0 : Int) ≠ j := by omega
      simp [coeff,countEdges,this]
  | succ k ih =>
    let term (v : α) : DeletionTerm :=
      let tail := U.filter (dropVertex live v)
      ⟨size e tail,tail.countP (e v),tail.countP (flip e v),row U (dropVertex live v) e⟩
    apply vertex_deletion_step _ _ ((U.filter live).map term)
    · intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      have hp := split_perm U hu live v hv
      have hl := hp.length_eq
      simp only [h, List.length_cons, Nat.add_right_cancel_iff] at hl
      refine ⟨ih _ hl.symm, ?_, by simp [term], by simp [term], ?_⟩
      · have hd := size_perm e hp
        simp only [size,countEdges] at hd
        dsimp [term,size]
        omega
      · have ha := (List.filter_sublist (p := dropVertex live v) (l := U)).countP_le (p := flip e v)
        have hb := parent_bound v (List.mem_filter.mp hv).1
        dsimp [term]
        omega
    · intro j
      simpa [term,List.map_map,Function.comp_def] using largest_recurrence U hu live e k h j
    · intro j
      simpa [term,List.map_map,Function.comp_def] using smallest_recurrence U hu live e k h j

end GDW.LabelOrders
