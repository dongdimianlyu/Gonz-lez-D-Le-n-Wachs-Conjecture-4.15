module

public import Lean

/-!
# Coefficient induction for rooted-forest descent enumerators

The minimum and maximum label recurrences remove one vertex. The two
exponents differ by exchanging its number of children and its number
of parents. For a rooted forest, the latter is at most one.
-/

@[expose] public section

namespace GDW

/-- A coefficient sequence supported between zero and `d`, symmetric about
`d / 2`, and weakly increasing up to that center. -/
def SymmetricUnimodal (d : Int) (a : Int → Nat) : Prop :=
  (∀ j, j < 0 ∨ d < j → a j = 0) ∧
  (∀ j, a (d - j) = a j) ∧
  (∀ j, 2 * (j + 1) ≤ d → a j ≤ a (j + 1))

namespace SymmetricUnimodal

theorem step_of_le_center_or_equal {d : Int} {a : Int → Nat}
    (ha : SymmetricUnimodal d a) {j : Int} (hj : 2 * (j + 1) ≤ d + 1) :
    a j ≤ a (j + 1) := by
  rcases Int.lt_or_eq_of_le hj with hlt | heq
  · exact ha.2.2 j (by omega)
  · have hmid : d - j = j + 1 := by omega
    have h := ha.2.1 j
    rw [hmid] at h
    exact Nat.le_of_eq h.symm

/-- Shifting by the child count moves the center far enough to give the
required coefficient inequality, including the equal middle pair. -/
theorem shifted_step {d e children parents j : Int} {a : Int → Nat}
    (ha : SymmetricUnimodal e a) (hd : d = e + children + parents)
    (hc : 0 ≤ children) (hp : parents ≤ 1) (hj : 2 * (j + 1) ≤ d) :
    a (j - children) ≤ a (j + 1 - children) := by
  have h := ha.step_of_le_center_or_equal (j := j - children) (by omega)
  rwa [show j - children + 1 = j + 1 - children by omega] at h

theorem zero (d : Int) : SymmetricUnimodal d (fun _ => 0) := by
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => Nat.le_refl 0⟩

theorem add {d : Int} {a b : Int → Nat}
    (ha : SymmetricUnimodal d a) (hb : SymmetricUnimodal d b) :
    SymmetricUnimodal d (fun j => a j + b j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    simp [ha.1 j hj, hb.1 j hj]
  · intro j
    simp [ha.2.1 j, hb.2.1 j]
  · intro j hj
    exact Nat.add_le_add (ha.2.2 j hj) (hb.2.2 j hj)

theorem sum {d : Int} (rows : List (Int → Nat))
    (hrows : ∀ a ∈ rows, SymmetricUnimodal d a) :
    SymmetricUnimodal d (fun j => (rows.map fun a => a j).sum) := by
  induction rows with
  | nil => exact zero d
  | cons a rest ih =>
    have ha := hrows a (by simp)
    have hrest := ih (fun b hb => hrows b (by simp [hb]))
    exact ha.add hrest

theorem of_mul {d : Int} {a : Int → Nat} {m : Nat} (hm : 0 < m)
    (h : SymmetricUnimodal d (fun j => m * a j)) :
    SymmetricUnimodal d a := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact (Nat.mul_eq_zero.mp (h.1 j hj)).resolve_left (Nat.ne_of_gt hm)
  · intro j
    exact Nat.eq_of_mul_eq_mul_left hm (h.2.1 j)
  · intro j hj
    exact Nat.le_of_mul_le_mul_left (h.2.2 j hj) hm

end SymmetricUnimodal

/-- One contribution from deleting a vertex. -/
structure DeletionTerm where
  remainingEdges : Int
  children : Int
  parents : Int
  coeff : Int → Nat

/-- The two extremal-label recurrences imply symmetry and unimodality of
the new enumerator once those properties hold after each vertex deletion. -/
theorem vertex_deletion_step (d : Int) (a : Int → Nat) (terms : List DeletionTerm)
    (hterms : ∀ t ∈ terms, SymmetricUnimodal t.remainingEdges t.coeff ∧
      d = t.remainingEdges + t.children + t.parents ∧
      0 ≤ t.children ∧ 0 ≤ t.parents ∧ t.parents ≤ 1)
    (hchildren : ∀ j, a j = (terms.map fun t => t.coeff (j - t.children)).sum)
    (hparents : ∀ j, a j = (terms.map fun t => t.coeff (j - t.parents)).sum) :
    SymmetricUnimodal d a := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [hchildren]
    clear hchildren hparents
    induction terms with
    | nil => rfl
    | cons t rest ih =>
      have ht := hterms t (by simp)
      have hzero : t.coeff (j - t.children) = 0 := ht.1.1 _ (by
        rcases ht.2 with ⟨hedges, hc, hp, _⟩
        omega)
      simp only [List.map_cons, List.sum_cons, hzero, Nat.zero_add]
      exact ih (fun u hu => hterms u (by simp [hu]))
  · intro j
    rw [hchildren (d - j), hparents j]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t hmem
    have ht := hterms t hmem
    rw [show d - j - t.children = t.remainingEdges - (j - t.parents) by
      have := ht.2.1
      omega]
    exact ht.1.2.1 _
  · intro j hj
    rw [hchildren j, hchildren (j + 1)]
    clear hchildren hparents
    induction terms with
    | nil => exact Nat.le_refl 0
    | cons t rest ih =>
      have ht := hterms t (by simp)
      exact Nat.add_le_add
        (ht.1.shifted_step ht.2.1 ht.2.2.1 ht.2.2.2.2 hj)
        (ih (fun u hu => hterms u (by simp [hu])))

/-- Transfer the inequalities from the sum over all labelings. The coefficient
identity uses multiplication by the positive number of labelings. -/
theorem of_labeling_sum {d : Int} {a : Int → Nat} {m : Nat}
    (hm : 0 < m) (rows : List (Int → Nat))
    (hrows : ∀ b ∈ rows, SymmetricUnimodal d b)
    (hcount : ∀ j, m * a j = (rows.map fun b => b j).sum) :
    SymmetricUnimodal d a := by
  apply SymmetricUnimodal.of_mul hm
  have h := SymmetricUnimodal.sum rows hrows
  rwa [show (fun j => m * a j) = (fun j => (rows.map fun b => b j).sum)
    from funext hcount]

end GDW
