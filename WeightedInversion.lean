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

namespace GDW
private theorem underlying_decoration {n} (p : List (List (Fin n))) (q : WPartition n)
    (hq : q ∈ p.foldr (fun b tails => (List.range b.length).flatMap fun w =>
       tails.map ((b,w) :: ·)) [[]]) : q.map Prod.fst = p := by
  induction p generalizing q with
  | nil => simp at hq; subst q; rfl
  | cons b p ih =>
    simp only [List.foldr_cons,List.mem_flatMap,List.mem_map] at hq
    obtain ⟨_,_,rest,hr,rfl⟩ := hq
    simp [ih _ hr]

theorem element_cover {n} (G : Graph n) (q : WPartition n) (hq : q ∈ elements G) :
    (q.map (fun x => x.1.length)).sum = n := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hq
  have hlen := partition_mass (List.mem_filter.mp hp).1
  rw [← underlying_decoration p q h,List.map_map,List.length_finRange] at hlen
  exact hlen

/-- Comparability with a one-block top has the [number of blocks] weight
interval in the connected-partition recurrence. -/
theorem below_one_top {n} (G : Graph n) (q : WPartition n) (hq : q ∈ elements G)
    (w : Nat) :
    below q [(List.finRange n,w)] = true ↔
    (q.map Prod.snd).sum ≤ w ∧ w < (q.map Prod.snd).sum + q.length := by
  have hf : (q.filter fun x => x.1.all (List.finRange n).contains) = q := by
    apply List.filter_eq_self.mpr
    intro x _
    simp [List.all_eq_true]
  simp [below,hf,element_cover G q hq]

end GDW

namespace GDW
/-- Past the rank, fuel cannot affect any lower-interval calculation. -/
theorem mobius_stable {n} (G : Graph n) (p : WPartition n) (hp : p ∈ elements G)
    (k l : Nat) (hk : n ≤ k + p.length) (hl : n ≤ l + p.length) :
    mobius (elements G) k p = mobius (elements G) l p := by
  induction k generalizing p l with
  | zero =>
    have he : p.length = n := by have := element_mass G p hp; omega
    cases l <;> simp [mobius,he]
  | succ k ih =>
    cases l with
    | zero =>
      have he : p.length = n := by have := element_mass G p hp; omega
      simp [mobius,he]
    | succ l =>
      by_cases he : p.length = n
      · simp [mobius,he]
      · simp only [mobius,beq_iff_eq,he,ite_false]
        apply congrArg Neg.neg
        apply congrArg List.sum
        apply List.map_congr_left
        intro q hq
        obtain ⟨hq,ht⟩ := List.mem_filter.mp hq
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
        exact ih q hq l (by omega) (by omega)

/-- The coefficient window is the convolution with [length q] at a
one-block top, before factoring the lower intervals over blocks. -/
theorem one_top_recurrence {n} (G : Graph n) (hn : 1 < n) (w : Nat) :
    mobius (elements G) n [(List.finRange n,w)] =
      -(((elements G).filter fun q => 1 < q.length &&
          (q.map Prod.snd).sum ≤ w && w < (q.map Prod.snd).sum + q.length).map
        (mobius (elements G) n)).sum := by
  cases n with
  | zero => omega
  | succ n =>
    rw [mobius]
    have hn' : 1 ≠ n+1 := by omega
    simp only [List.length_cons,List.length_nil,Nat.zero_add,beq_iff_eq,hn',ite_false]
    have hf : ((elements G).filter fun q => 1 < q.length && below q [(List.finRange (n+1),w)]) =
        ((elements G).filter fun q => 1 < q.length &&
          (q.map Prod.snd).sum ≤ w && w < (q.map Prod.snd).sum + q.length) := by
      apply List.filter_congr
      intro q hq
      have ht := below_one_top G q hq w
      grind
    rw [hf]
    apply congrArg Neg.neg
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    obtain ⟨hq,ht⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    exact mobius_stable G q hq n (n+1) (by omega) (by omega)
end GDW
