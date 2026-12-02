module
public import Lean
@[expose] public section
namespace GDW
/-- Vertices are numbered only to enumerate finite sets canonically. -/
structure Graph (n : Nat) where
  edge : Fin n → Fin n → Bool
  symm : ∀ a b, edge a b = edge b a
  loopless : ∀ a, edge a a = false

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::l => let s := subsets l; s ++ s.map (a :: ·)

/-- A nonempty induced subgraph is connected iff every nontrivial cut has a crossing edge. -/
def connected {n} (G : Graph n) (s : List (Fin n)) : Bool :=
  !s.isEmpty && (subsets s).all fun a =>
    a.isEmpty || a.length == s.length ||
    a.any fun x => s.any fun y => !a.contains y && G.edge x y

def partitions {α : Type} : List α → List (List (List α))
  | [] => [[]]
  | a :: l => (partitions l).flatMap fun p =>
    ([a] :: p) :: (List.range p.length).map fun i => p.modify i (a :: ·)

abbrev WPartition (n : Nat) := List (List (Fin n) × Nat)

def elements {n} (G : Graph n) : List (WPartition n) :=
  ((partitions (List.finRange n)).filter fun p => p.all (connected G)).flatMap fun p =>
    p.foldr (fun b tails => (List.range b.length).flatMap fun w =>
      tails.map ((b,w) :: ·)) [[]]

def below {n} (a b : WPartition n) : Bool :=
  b.all fun (block,w) =>
    let parts := a.filter fun (s,_) => s.all block.contains
    (parts.map fun x => x.1.length).sum == block.length &&
    (parts.map Prod.snd).sum ≤ w && w < (parts.map Prod.snd).sum + parts.length

/-- Rank bounds the number of strict downward steps to the discrete partition. -/
def mobius {n} (all : List (WPartition n)) : Nat → WPartition n → Int
  | 0, _ => 1
  | fuel+1, p => if p.length == n then 1 else
    -(((all.filter fun q => p.length < q.length && below q p).map (mobius all fuel)).sum)

def components {n} (G : Graph n) : List (List (Fin n)) :=
  let tubes := (subsets (List.finRange n)).filter (connected G)
  tubes.filter fun s => !(tubes.any fun u => s.length < u.length && s.all u.contains)

def muCoeff {n} (G : Graph n) (j : Nat) : Int :=
  let all := elements G
  ((all.filter fun p => p.length == (components G).length &&
    (p.map Prod.snd).sum == j).map (mobius all n)).sum

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => choose n j + choose n (j+1)

/-- Tubings with c proper tubes index faces of dimension n-k-c. -/
def hCoeff {n} (G : Graph n) (j : Nat) : Int :=
  let comps := components G
  let d := n - comps.length
  let tubes := (subsets (List.finRange n)).filter fun s => connected G s && !comps.contains s
  let compatible := fun (a b : List (Fin n)) =>
    a.all b.contains || b.all a.contains ||
    (a.all fun x => b.all fun y => x != y && !G.edge x y)
  let families := (subsets tubes).filter fun f => f.all fun a => f.all (compatible a)
  (families.map fun f =>
    let i := d - f.length
    ((choose i j : Nat) : Int) * (-1 : Int)^(i-j)).sum

def difference {n} (G : Graph n) (j : Nat) : Int :=
  (-1 : Int)^(n-(components G).length) * muCoeff G j - hCoeff G j

def Conjecture415 : Prop := ∀ n (G : Graph n),
  let d := n - (components G).length
  (∀ j, 0 ≤ difference G j) ∧
  (∀ j ≤ d, difference G j = difference G (d-j)) ∧
  (∀ j, 2*(j+1) ≤ d → difference G j ≤ difference G (j+1)) ∧
  (∀ j, d < j → difference G j = 0)
end GDW
theorem GDW.conjecture415 : GDW.Conjecture415 := by sorry
