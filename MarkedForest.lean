module
public import Definitions
@[expose] public section
namespace GDW

/-- Parent pointers after removing the marked root. A candidate branch is
specified by all vertices with the same root. Lists fix an enumeration. -/
structure RootedPartition (n : Nat) where
  root : Fin n → Fin n
  parent : Fin n → Fin n
  fixed : ∀ v, root (root v) = root v
  reaches : ∀ v, ∃ k, Nat.repeat parent k v = root v
  stays : ∀ v, root (parent v) = root v
  top : ∀ v, parent (root v) = root v

/-- The marked root is represented separately from the n surviving vertices.
All internal branches must already be valid. The subjects of the toggle
are the roots of the fixed residual trees. -/
structure MarkedState {n : Nat} (P : RootedPartition n) (neighbor : Fin n → Prop) where
  attached : Fin n → Bool
  onlyRoots : ∀ v, attached v = true → P.root v = v
  touches : ∀ v, attached v = true → ∃ u, P.root u = v ∧ neighbor u

namespace MarkedState

def toggle {n P neighbor} (s : @MarkedState n P neighbor) (u : Fin n)
    (hu : neighbor u) : MarkedState P neighbor where
  attached v := if v = P.root u then !s.attached v else s.attached v
  onlyRoots v h := by
    split at h
    · rename_i hv
      rw [hv, P.fixed]
    · exact s.onlyRoots v h
  touches v h := by
    split at h
    · rename_i hv
      exact ⟨u, hv.symm, hu⟩
    · exact s.touches v h

theorem toggle_twice {n P neighbor} (s : @MarkedState n P neighbor) (u : Fin n)
    (hu : neighbor u) : (s.toggle u hu).toggle u hu = s := by
  cases s with
  | mk a h t =>
    unfold toggle
    congr
    funext v
    by_cases hv : v = P.root u <;> simp [hv]

theorem toggle_ne {n P neighbor} (s : @MarkedState n P neighbor) (u : Fin n)
    (hu : neighbor u) : s.toggle u hu ≠ s := by
  intro h
  have h' := congrArg (fun q : MarkedState P neighbor => q.attached (P.root u)) h
  simp [toggle] at h'

/-- Root rank and attachment descents split the same label comparisons. -/
def contribution (attached smaller : Bool) : Nat :=
  (attached && smaller).toNat + (!attached && smaller).toNat

theorem contribution_eq (a b : Bool) : contribution a b = b.toNat := by
  cases a <;> cases b <;> rfl

theorem toggle_preserves_exponent {n P neighbor} (s : @MarkedState n P neighbor)
    (u : Fin n) (hu : neighbor u) (smaller : Fin n → Bool) (roots : List (Fin n)) :
    (roots.map fun v => contribution ((s.toggle u hu).attached v) (smaller v)).sum =
    (roots.map fun v => contribution (s.attached v) (smaller v)).sum := by
  simp [contribution_eq]

end MarkedState
end GDW
