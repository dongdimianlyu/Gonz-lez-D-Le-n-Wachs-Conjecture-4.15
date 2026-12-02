module
public import Support
@[expose] public section
namespace GDW

private theorem blocks_le {n} (G : Graph n) (q : WPartition n) (hq : q ∈ elements G) :
    q.length ≤ n := by have := element_mass G q hq; omega

/-- Any proposed signed forest count on weighted partitions is the actual
Möbius function once its lower-interval sums cancel at positive rank. -/
theorem identify_mobius {n} (G : Graph n) (candidate : WPartition n → Int)
    (bottom : ∀ p ∈ elements G, p.length = n → candidate p = 1)
    (cancel : ∀ p ∈ elements G, p.length < n →
      candidate p + (((elements G).filter fun q => p.length < q.length && below q p).map candidate).sum = 0)
    (p : WPartition n) (hp : p ∈ elements G) :
    mobius (elements G) n p = candidate p := by
  suffices h : ∀ fuel p, p ∈ elements G → n ≤ fuel + p.length →
      mobius (elements G) fuel p = candidate p from h n p hp (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro p hp hf
    exact (bottom p hp (by have := blocks_le G p hp; omega)).symm
  | succ fuel ih =>
    intro p hp hf
    by_cases hb : p.length = n
    · simp [mobius,hb,bottom p hp hb]
    · have hc := cancel p hp (by have := blocks_le G p hp; omega)
      simp only [mobius,beq_iff_eq,hb,ite_false]
      have hm : (((elements G).filter fun q => decide (p.length < q.length) && below q p).map
          (mobius (elements G) fuel)) =
          (((elements G).filter fun q => decide (p.length < q.length) && below q p).map candidate) := by
        apply List.map_congr_left
        intro q hq
        obtain ⟨hq, hlt⟩ := List.mem_filter.mp hq
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hlt
        exact ih q hq (by omega)
      rw [hm]
      omega

end GDW
