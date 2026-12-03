module
public import InducedConnectivity
@[expose] public section
namespace GDW

/-- Disjoint nonadjacent branches cannot cover a connected set if there
are at least two nonempty branches. -/
theorem connected_cannot_cover {n} (G : Graph n) (S b : List (Fin n))
    (hs : connected G S = true) (hbS : b ⊆ S) (x : Fin n) (hx : x ∈ b)
    (hno : ∀ u ∈ b, ∀ v ∈ S, v ∉ b → G.edge u v = false) : S ⊆ b := by
  intro v hv
  apply List.contains_iff_mem.mp
  apply connected_stays_on_side G S hs b.contains (hbS hx) hv (List.contains_iff_mem.mpr hx)
  intro u _ w hw hpu hpw
  exact hno u (List.contains_iff_mem.mp hpu) w hw
    (fun h => Bool.noConfusion (hpw.symm.trans (List.contains_iff_mem.mpr h)))

/-- The maximal proper tubes have an uncovered vertex in any connected
ambient set. This supplies a valid root for the tubing refinement. -/
theorem uncovered_vertex {n} (G : Graph n) (S : List (Fin n)) (hs : connected G S = true)
    (hd : S.Nodup) (B : List (List (Fin n))) (hsub : ∀ b ∈ B, b.Sublist S)
    (hproper : ∀ b ∈ B, b.length < S.length) (hne : ∀ b ∈ B, b ≠ [])
    (hcompat : B.Pairwise (fun b c => ∀ u ∈ b, ∀ v ∈ c, u ≠ v ∧ G.edge u v = false)) :
    ∃ r ∈ S, ∀ b ∈ B, r ∉ b := by
  cases B with
  | nil =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil S ((connected_cut G S).mp hs).1
    exact ⟨x,hx,by simp⟩
  | cons b B =>
    apply Classical.byContradiction
    intro hn
    have hcover (r : Fin n) (hr : r ∈ S) : ∃ c ∈ b::B, r ∈ c := by
      apply Classical.byContradiction
      intro h
      exact hn ⟨r,hr,fun c hc hm => h ⟨c,hc,hm⟩⟩
    have hb : b ∈ b::B := by simp
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b (hne b hb)
    have hinc := connected_cannot_cover G S b hs (hsub b hb).subset x hx (by
      intro u hu v hv hvb
      obtain ⟨c,hc,hvc⟩ := hcover v hv
      cases List.mem_cons.mp hc with
      | inl he => subst c; exact False.elim (hvb hvc)
      | inr h => exact ((List.pairwise_cons.mp hcompat).1 c h u hu v hvc).2)
    have := hd.length_le_of_subset hinc
    have := hproper b hb
    omega

end GDW

namespace GDW

def compatible {n} (G : Graph n) (a b : List (Fin n)) : Bool :=
  a.all b.contains || b.all a.contains ||
    (a.all fun x => b.all fun y => x != y && !G.edge x y)

private def maximalTubes {n} (B : List (List (Fin n))) :=
  B.filter fun b => !(B.any fun c => decide (b.length < c.length) && b.all c.contains)

private theorem maximalTubes_contains {n} (B : List (List (Fin n)))
    {c : List (Fin n)} (hc : c ∈ B) :
    ∃ b ∈ maximalTubes B, c ⊆ b := by
  let C := B.filter fun b => c.all b.contains
  have hc' : c ∈ C := List.mem_filter.mpr ⟨hc,by simp [List.all_eq_true]⟩
  obtain ⟨b,hb,hlen⟩ := max_by_length C (List.ne_nil_of_mem hc')
  obtain ⟨hb,hcb⟩ := List.mem_filter.mp hb
  refine ⟨b,List.mem_filter.mpr ⟨hb,?_⟩,
    fun {_} hx => List.contains_iff_mem.mp (List.all_eq_true.mp hcb _ hx)⟩
  apply (Bool.not_eq_true' _).mpr
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨d,hd,hbd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hbd
  have hd' : d ∈ C := List.mem_filter.mpr
    ⟨hd,List.all_eq_true.mpr (fun x hx => hbd.2 x (List.contains_iff_mem.mp (List.all_eq_true.mp hcb x hx)))⟩
  have := hlen d hd'
  omega

/-- Any compatible family of proper tubes admits a root outside its union. -/
theorem tubing_has_root {n} (G : Graph n) (S : List (Fin n)) (hs : connected G S = true)
    (hd : S.Nodup) (B : List (List (Fin n))) (hnd : B.Nodup)
    (hsub : ∀ b ∈ B, b.Sublist S) (hproper : ∀ b ∈ B, b.length < S.length)
    (hne : ∀ b ∈ B, b ≠ []) (hp : B.Pairwise (fun a b => compatible G a b = true)) :
    ∃ r ∈ S, ∀ b ∈ B, r ∉ b := by
  let M := maximalTubes B
  have subM : M ⊆ B := List.filter_sublist.subset
  have maximal (a b : List (Fin n)) (ha : a ∈ M) (hb : b ∈ B) (h : a ⊆ b) : b.length ≤ a.length := by
    apply Nat.le_of_not_gt
    intro hlt
    have hn := (List.mem_filter.mp ha).2
    have hu : B.any (fun c => decide (a.length < c.length) && a.all c.contains) = true :=
      List.any_eq_true.mpr ⟨b,hb,(Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true hlt,List.all_eq_true.mpr (fun _ hx => List.contains_iff_mem.mpr (h hx))⟩⟩
    rw [hu] at hn
    contradiction
  have equal (a b : List (Fin n)) (ha : a ∈ M) (hb : b ∈ M) (h : a ⊆ b) : a = b := by
    have hlen₁ := maximal a b ha (subM hb) h
    have hlen₂ := ((hsub a (subM ha)).nodup hd).length_le_of_subset h
    have hre : b ⊆ a := by
      intro x hx
      apply Classical.byContradiction
      intro hnx
      have hnd' := List.nodup_cons.mpr ⟨hnx,(hsub a (subM ha)).nodup hd⟩
      have hlen := hnd'.length_le_of_subset (l₂ := b) (by
        intro y hy
        exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx) (fun hy => h hy))
      simp only [List.length_cons] at hlen
      omega
    exact eq_of_sublist_ext hd (hsub a (subM ha)) (hsub b (subM hb)) (fun _ =>
      ⟨fun hx => h hx,fun hy => hre hy⟩)
  have hpair : M.Pairwise (fun a b => ∀ u ∈ a, ∀ v ∈ b, u ≠ v ∧ G.edge u v = false) := by
    have hc : M.Pairwise (fun a b => compatible G a b = true) := hp.filter _
    have hnm : M.Nodup := hnd.filter _
    apply (hc.imp₂ (fun _ _ h₁ h₂ => And.intro h₁ h₂) hnm).imp_of_mem
    intro a b ha hb ⟨h,hn⟩ u hu v hv
    simp only [compatible,Bool.or_eq_true,List.all_eq_true,List.contains_iff_mem,
      Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
    rcases h with (hab | hba) | hh
    · exact False.elim (hn (equal a b ha hb (fun {_} hx => hab _ hx)))
    · exact False.elim (hn (equal b a hb ha (fun {_} hx => hba _ hx)).symm)
    · exact hh u hu v hv
  obtain ⟨r,hr,hM⟩ := uncovered_vertex G S hs hd M
    (fun b hb => hsub b (subM hb)) (fun b hb => hproper b (subM hb))
    (fun b hb => hne b (subM hb)) hpair
  refine ⟨r,hr,fun b hb hrb => ?_⟩
  obtain ⟨c,hc,hbc⟩ := maximalTubes_contains B hb
  exact hM c hc (hbc hrb)

end GDW

namespace GDW
/-- The first step in refining a tubing. Choosing any uncovered root
puts every tube into a unique component of the root deletion. -/
theorem tubing_root_decomposition {n} (G : Graph n) (S : List (Fin n))
    (hs : connected G S = true) (hd : S.Nodup) (B : List (List (Fin n)))
    (hnd : B.Nodup) (hsub : ∀ b ∈ B, b.Sublist S) (hproper : ∀ b ∈ B, b.length < S.length)
    (hconn : ∀ b ∈ B, connected G b = true)
    (hp : B.Pairwise (fun a b => compatible G a b = true)) :
    ∃ r ∈ S, (∀ b ∈ B, r ∉ b) ∧
      (∀ b ∈ B, ∃ c ∈ inducedComponents G (S.filter (· != r)), b.Sublist c ∧
        ∀ e ∈ inducedComponents G (S.filter (· != r)), b ⊆ e → e = c) := by
  obtain ⟨r,hr,hB⟩ := tubing_has_root G S hs hd B hnd hsub hproper
    (fun b hb => ((connected_cut G b).mp (hconn b hb)).1) hp
  refine ⟨r,hr,hB,?_⟩
  intro b hb
  have hb' : b.Sublist (S.filter (· != r)) := by
    have h := (hsub b hb).filter (· != r)
    have hf : (b.filter (· != r)) = b := List.filter_eq_self.mpr (by
      intro x hx
      exact bne_iff_ne.mpr (fun he => hB b hb (he ▸ hx)))
    rwa [hf] at h
  exact induced_localize G _ b (hd.filter _) hb' (hconn b hb)
end GDW
