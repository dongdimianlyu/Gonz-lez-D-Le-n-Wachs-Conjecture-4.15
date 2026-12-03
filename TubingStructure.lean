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
