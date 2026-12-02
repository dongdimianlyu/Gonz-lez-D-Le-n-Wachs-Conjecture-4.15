module
public import LabelOrders
@[expose] public section
namespace GDW.LabelOrders

private theorem sum_pointwise {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem count_indicator {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun x => (p x).toNat).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih,Nat.add_comm]

private theorem const_sum {α : Type} (l : List α) (a : Nat) :
    (l.map (fun _ => a)).sum = l.length * a := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem incidence_sum {α β : Type} (A : List α) (B : List β) (hit : α → β → Bool) :
    (A.map fun a => B.countP (hit a)).sum =
    (B.map fun b => A.countP (fun a => hit a b)).sum := by
  induction A with
  | nil => simp [const_sum]
  | cons a A ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    rw [sum_pointwise, count_indicator B (hit a)]
    simp [Bool.toNat, Nat.add_comm]

/-- If a label-independent family of parent relations has the given per-order
enumerator, its coefficients inherit unimodality. The averaging identity is
derived by double counting pairs of an order and a parent relation. -/
theorem average_family {α : Type} [DecidableEq α] (U : List α) (hu : U.Nodup)
    (F : List (α → α → Bool)) (d : Nat) (a : Int → Nat)
    (hd : ∀ e ∈ F, size e U = d)
    (hp : ∀ e ∈ F, ∀ v ∈ U, U.countP (flip e v) ≤ 1)
    (hfixed : ∀ l ∈ orders U (fun _ => true) U.length, ∀ j,
      F.countP (fun e => (countEdges e l : Int) == j) = a j) :
    GDW.SymmetricUnimodal d a := by
  let L := orders U (fun _ => true) U.length
  have hm : U ∈ L := (mem_orders ..).mpr ⟨rfl,hu,fun x hx => ⟨hx,rfl⟩⟩
  have hpos : 0 < L.length := List.length_pos_of_mem hm
  apply GDW.of_labeling_sum hpos (F.map fun e j => coeff e L j)
  · intro b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    have hh : U.filter (fun _ => true) = U := List.filter_eq_self.mpr (by simp)
    simpa [row,L,hh,hd e he] using forest_unimodal U hu e (hp e he) (fun _ => true)
  · intro j
    simp only [List.map_map,Function.comp_def,coeff]
    rw [incidence_sum F L]
    have hmap : (L.map fun l => F.countP fun e => (countEdges e l : Int) == j) =
        L.map (fun _ => a j) := List.map_congr_left (fun l hl => hfixed l hl j)
    rw [hmap]
    exact (const_sum L (a j)).symm

end GDW.LabelOrders
