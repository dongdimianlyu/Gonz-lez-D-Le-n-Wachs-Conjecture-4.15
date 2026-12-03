module
public import TubingStructure
@[expose] public section
namespace GDW

def properRestriction {n} (B : List (List (Fin n))) (S : List (Fin n)) :=
  B.filter fun t => decide (t.length < S.length) && t.all S.contains

def rootChildren {n} (G : Graph n) (S : List (Fin n)) (r : Fin n) :=
  inducedComponents G (S.filter (· != r))

/-- A plan records the recursive refinement of a tubing by its
largest uncovered vertex. Child ambient sets are precisely the
components after deleting this vertex. -/
inductive TubingPlan {n : Nat} (G : Graph n) (label : Fin n → Nat) :
    List (Fin n) → List (List (Fin n)) → Prop where
  | step (S B r) (hr : r ∈ S) (free : ∀ b ∈ B, r ∉ b)
      (highest : ∀ y ∈ S, (∀ b ∈ B, y ∉ b) → label y ≤ label r)
      (child : ∀ c ∈ rootChildren G S r, TubingPlan G label c (properRestriction B c)) :
      TubingPlan G label S B

private theorem max_by_label {α : Type} (l : List α) (score : α → Nat) (hn : l ≠ []) :
    ∃ r ∈ l, ∀ x ∈ l, score x ≤ score r := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l = []
    · subst l
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨r,hr,hm⟩ := ih h
      by_cases ha : score a ≤ score r
      · exact ⟨r,by simp [hr],by simpa using And.intro ha hm⟩
      · refine ⟨a,by simp,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (hm x hx) (by omega)

theorem rootChildren_smaller {n} (G : Graph n) (S : List (Fin n)) (r : Fin n)
    (hr : r ∈ S) (c : List (Fin n)) (hc : c ∈ rootChildren G S r) :
    c.Sublist S ∧ c.length < S.length := by
  have h := (induced_spec G _ c hc).1
  have hfil : (S.filter (· != r)).Sublist S := List.filter_sublist
  have hsub := h.trans hfil
  refine ⟨hsub,?_⟩
  have hle := hsub.length_le
  apply Nat.lt_of_le_of_ne hle
  intro he
  have hcr : r ∈ c := (hsub.eq_of_length he).symm ▸ hr
  have := (List.mem_filter.mp (h.subset hcr)).2
  simp at this

/-- Every tubing on a connected induced subgraph admits a recursive
largest-uncovered-vertex refinement plan. -/
theorem tubingPlan_exists {n} (G : Graph n) (label : Fin n → Nat) (S : List (Fin n))
    (hs : connected G S = true) (hd : S.Nodup) (B : List (List (Fin n)))
    (hnd : B.Nodup) (hsub : ∀ b ∈ B, b.Sublist S) (hproper : ∀ b ∈ B, b.length < S.length)
    (hconn : ∀ b ∈ B, connected G b = true)
    (hp : B.Pairwise (fun a b => compatible G a b = true)) : TubingPlan G label S B := by
  generalize hk : S.length = k
  induction k using Nat.strongRecOn generalizing S B with
  | ind k ih =>
    obtain ⟨r₀,hr₀,hfree₀⟩ := tubing_has_root G S hs hd B hnd hsub hproper
      (fun b hb => ((connected_cut G b).mp (hconn b hb)).1) hp
    classical
    let free := S.filter fun v => decide (∀ b ∈ B, v ∉ b)
    have hr₀' : r₀ ∈ free := List.mem_filter.mpr ⟨hr₀,decide_eq_true hfree₀⟩
    obtain ⟨r,hr,hmax⟩ := max_by_label free label (List.ne_nil_of_mem hr₀')
    obtain ⟨hrS,hrB⟩ := List.mem_filter.mp hr
    refine .step S B r hrS (of_decide_eq_true hrB)
      (fun y hy hfree => hmax y (List.mem_filter.mpr ⟨hy,decide_eq_true hfree⟩)) ?_
    intro c hc
    obtain ⟨hcs,hcl⟩ := rootChildren_smaller G S r hrS c hc
    have hconnc := (induced_spec G _ c hc).2
    apply ih c.length (hk ▸ hcl) c hconnc (hcs.nodup hd) (properRestriction B c)
      (hnd.filter _) _ _ _ (hp.filter _) rfl
    · intro b hb
      obtain ⟨hbB,hbTest⟩ := List.mem_filter.mp hb
      exact sublist_of_subset_canonical hd (hsub b hbB) hcs
        (fun _ hx => List.contains_iff_mem.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hbTest).2 _ hx))
    · intro b hb
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hb).2).1
    · intro b hb
      exact hconn b (List.mem_filter.mp hb).1

end GDW

namespace GDW
/-- Every tube stays entirely within one child ambient set after an
uncovered root is removed. -/
theorem tube_localize_at_root {n} (G : Graph n) (S b : List (Fin n)) (r : Fin n)
    (hd : S.Nodup) (hb : b.Sublist S) (hbr : r ∉ b) (hconn : connected G b = true) :
    ∃ c ∈ rootChildren G S r, b.Sublist c ∧
      ∀ e ∈ rootChildren G S r, b ⊆ e → e = c := by
  have hf : b.filter (· != r) = b := List.filter_eq_self.mpr (by
    intro v hv
    exact bne_iff_ne.mpr (fun e => hbr (e ▸ hv)))
  exact induced_localize G _ b (hd.filter _) (hf ▸ hb.filter (· != r)) hconn

/-- If the child ambient set was absent from the tubing, its uncovered
root is also uncovered at the parent step. -/
theorem child_root_uncovered {n} (G : Graph n) (S : List (Fin n)) (r : Fin n)
    (hd : S.Nodup) (B : List (List (Fin n))) (free : ∀ b ∈ B, r ∉ b)
    (hsub : ∀ b ∈ B, b.Sublist S) (hconn : ∀ b ∈ B, connected G b = true)
    (c : List (Fin n)) (hc : c ∈ rootChildren G S r) (hnot : c ∉ B)
    (x : Fin n) (hx : x ∈ c) (hfree : ∀ b ∈ properRestriction B c, x ∉ b) :
    ∀ b ∈ B, x ∉ b := by
  intro b hb hxb
  obtain ⟨d,hd',hbd,_⟩ := tube_localize_at_root G S b r hd (hsub b hb)
    (free b hb) (hconn b hb)
  have he := induced_unique G _ (hd.filter _) x hd' hc (hbd.subset hxb) hx
  subst d
  have hl : b.length < c.length :=
    Nat.lt_of_le_of_ne hbd.length_le (fun he => hnot ((hbd.eq_of_length he) ▸ hb))
  have hb' : b ∈ properRestriction B c := List.mem_filter.mpr
    ⟨hb,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true hl,
      List.all_eq_true.mpr (fun _ hy => List.contains_iff_mem.mpr (hbd.subset hy))⟩⟩
  exact hfree b hb' hxb

end GDW
