module
public import FaceSum
public import MarkedForest
@[expose] public section
namespace GDW

private theorem sum_neg (xs : List Int) : (xs.map Neg.neg).sum = -xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

/-- An involution preserving membership and negating weight cancels
a finite enumeration with no repeated objects. -/
theorem signed_involution {α : Type} (xs : List α) (hnd : xs.Nodup)
    (move : α → α) (weight : α → Int)
    (hc : ∀ a ∈ xs, move a ∈ xs) (hi : ∀ a ∈ xs, move (move a) = a)
    (hw : ∀ a ∈ xs, weight (move a) = -weight a) :
    (xs.map weight).sum = 0 := by
  have hm : (xs.map move).Nodup := by
    apply List.pairwise_map.mpr
    apply hnd.imp_of_mem
    intro a b ha hb hne he
    exact hne ((hi a ha).symm.trans ((congrArg move he).trans (hi b hb)))
  have hp : (xs.map move).Perm xs := by
    apply (List.perm_ext_iff_of_nodup hm hnd).mpr
    intro a
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact hc b hb
    · intro ha
      exact List.mem_map.mpr ⟨move a,hc a ha,hi a ha⟩
  have hsum := sum_perm (hp.map weight)
  rw [List.map_map] at hsum
  have he : (xs.map (weight ∘ move)) = (xs.map weight).map Neg.neg := by
    rw [List.map_map]
    exact List.map_congr_left hw
  rw [he,sum_neg] at hsum
  omega

/-- Count branches that remain external to the marked root. -/
def externalCount {n P neighbor} (s : @MarkedState n P neighbor) (roots : List (Fin n)) :=
  roots.countP fun v => !s.attached v

/-- If the toggled root appears exactly once, the two signed coefficients
at the same descent exponent are negatives of one another. -/
theorem signed_attachment_toggle {n P neighbor} (s : @MarkedState n P neighbor)
    (u : Fin n) (hu : neighbor u) (roots : List (Fin n)) (hr : roots.Nodup)
    (hm : P.root u ∈ roots) :
    (-1 : Int)^(externalCount (s.toggle u hu) roots) =
      -(-1 : Int)^(externalCount s roots) := by
  let c := P.root u
  let tail := roots.erase c
  have hp := List.perm_cons_erase hm
  rw [externalCount,externalCount,hp.countP_eq,hp.countP_eq]
  have htail : tail.countP (fun v => !(s.toggle u hu).attached v) =
      tail.countP (fun v => !s.attached v) := by
    apply List.countP_congr
    intro v hv
    have hne := (hr.mem_erase_iff.mp hv).1
    change v ≠ P.root u at hne
    simp only [MarkedState.toggle,hne,ite_false]
  change (-1 : Int)^((c::tail).countP (fun v => !(s.toggle u hu).attached v)) =
    -(-1 : Int)^((c::tail).countP (fun v => !s.attached v))
  simp only [List.countP_cons,htail]
  have hhead : (s.toggle u hu).attached c = !s.attached c := by simp [MarkedState.toggle,c]
  rw [hhead]
  dsimp only [c]
  cases s.attached (P.root u) <;> simp [Int.pow_succ]

/-- A coefficient in a fixed residual-forest fiber. The base exponent
accounts for all descents inside residual branches. -/
def markedWeight {n P neighbor} (s : @MarkedState n P neighbor)
    (roots : List (Fin n)) (smaller : Fin n → Bool) (base j : Nat) : Int :=
  if base + (roots.map fun v => MarkedState.contribution (s.attached v) (smaller v)).sum = j
  then (-1 : Int)^(externalCount s roots)
  else 0

theorem marked_fiber_cancel {n P neighbor} (states : List (@MarkedState n P neighbor))
    (hs : states.Nodup) (u : Fin n) (hu : neighbor u)
    (roots : List (Fin n)) (hr : roots.Nodup) (hm : P.root u ∈ roots)
    (smaller : Fin n → Bool) (base j : Nat)
    (hclosed : ∀ s ∈ states, s.toggle u hu ∈ states) :
    (states.map fun s => markedWeight s roots smaller base j).sum = 0 := by
  apply signed_involution states hs (fun s => s.toggle u hu) _ hclosed
  · intro s _
    exact s.toggle_twice u hu
  · intro s _
    unfold markedWeight
    rw [s.toggle_preserves_exponent u hu smaller roots, signed_attachment_toggle s u hu roots hr hm]
    split <;> simp

end GDW
