import Mathlib

/-!
# Prime decomposition of knot diagrams in polynomial time

Source: https://mathoverflow.net/questions/83375

The question asks for a polynomial time algorithm that decomposes a composite knot into prime knots.
The theorem solves the problem for diagrams. A knot diagram is given by its signed Gauss word: the list of crossings met
along the knot, each letter with the label of the crossing, whether the strand passes over, and the sign.
A diagram is a connected sum when some arc of the word is closed, that is, shares no crossing with the
rest; cutting it out gives the two summands. A diagram is prime if it has no such decomposition.

The function factor below is an explicit algorithm. It returns the list of prime factors together with the number of
comparisons of labels it has made. The theorem says that it is correct, that this number is at most
2 (N + 1) ^ 5 for a word of length N (twice the number of crossings), and that the prime factors are unique.
If the diagram is alternating, then so are the factors, and each factor with more than one crossing is reduced. By the
theorem of Menasco such a factor represents a prime knot, so for knots given by alternating diagrams
this is the decomposition of the knot itself.
-/

namespace OMA.S_mo_83375

/-- A letter of a Gauss word: the label of the crossing, over or under, and the sign of the crossing. -/
abbrev Letter : Type := ℕ × Bool × Bool

/-- A Gauss word. -/
abbrev Word : Type := List Letter

/-- Every crossing is met exactly twice. -/
def Gauss (w : Word) : Prop := ∀ a ∈ w, (w.map Prod.fst).count a.1 = 2

/-- The words have no crossing in common. -/
def Apart (u r : Word) : Prop := ∀ a ∈ u, ∀ b ∈ r, a.1 ≠ b.1

/-- A prime diagram: nonempty, and every closed arc u is empty or everything. -/
def PrimeWord (w : Word) : Prop :=
  w ≠ [] ∧ ∀ p u q : Word, w = p ++ u ++ q → Apart u (p ++ q) → u = [] ∨ p ++ q = []

/-- The knot passes alternately over and under. -/
def Alternating (w : Word) : Prop := w.IsChain fun a b => a.2.1 ≠ b.2.1

/-- There is no nugatory crossing: the two loops u and p ++ q at a crossing always have a crossing in common. -/
def Reduced (w : Word) : Prop :=
  ∀ (p : Word) (a : Letter) (u : Word) (b : Letter) (q : Word), w = p ++ a :: u ++ b :: q → a.1 = b.1 →
    ¬ Apart u (p ++ q)

/-- The word w is an iterated connected sum of the words in the list: the summand u is inserted as an arc
between p and q. -/
inductive Built : List Word → Word → Prop
  | nil : Built [] []
  | one (w : Word) : Built [w] w
  | sum {A B : List Word} {p u q : Word} : Built A (p ++ q) → Built B u → Apart u (p ++ q) →
      Built (A ++ B) (p ++ u ++ q)

/-- Search for a label in a word, with the number of comparisons. -/
def search (x : ℕ) : Word → Bool × ℕ
  | [] => (false, 0)
  | a :: l => if a.1 = x then (true, 1) else ((search x l).1, (search x l).2 + 1)

/-- Test whether two words have no crossing in common, with the number of comparisons. -/
def apart : Word → Word → Bool × ℕ
  | [], _ => (true, 0)
  | a :: u, r => if (search a.1 r).1 then (false, (search a.1 r).2)
      else ((apart u r).1, (search a.1 r).2 + (apart u r).2)

/-- All ways to cut a word in three pieces. -/
def cuts (w : Word) : List (Word × Word × Word) :=
  (List.range (w.length + 1)).flatMap fun i => (List.range (w.length + 1)).map fun j =>
    (w.take i, (w.drop i).take j, (w.drop i).drop j)

/-- The first cut whose middle piece is a closed arc, neither empty nor everything,
with the number of comparisons. -/
def find : List (Word × Word × Word) → Option (Word × Word × Word) × ℕ
  | [] => (none, 0)
  | (p, u, q) :: l => if u = [] ∨ p ++ q = [] then find l else
      if (apart u (p ++ q)).1 then (some (p, u, q), (apart u (p ++ q)).2)
      else ((find l).1, (apart u (p ++ q)).2 + (find l).2)

/-- Split along closed arcs as long as possible; the first argument bounds the depth. -/
def split : ℕ → Word → List Word × ℕ
  | 0, _ => ([], 0)
  | n + 1, w => if w = [] then ([], 0) else
      match find (cuts w) with
      | (none, c) => ([w], c)
      | (some (p, u, q), c) =>
          ((split n (p ++ q)).1 ++ (split n u).1, c + (split n (p ++ q)).2 + (split n u).2)

/-- The algorithm: the prime factors and the number of comparisons made. -/
def factor (w : Word) : List Word × ℕ := split w.length w

theorem main : ∀ w : Word,
    -- the output is a decomposition into prime diagrams, found in polynomial time
    Built (factor w).1 w ∧ (∀ v ∈ (factor w).1, PrimeWord v) ∧
    (factor w).2 ≤ 2 * (w.length + 1) ^ 5 ∧
    -- the factors are diagrams, reduced if they have more than one crossing, and alternating if w is
    (Gauss w → ∀ v ∈ (factor w).1, Gauss v ∧ (2 < v.length → Reduced v) ∧ (Alternating w → Alternating v)) ∧
    -- it is the only one up to order
    (∀ B : List Word, Built B w → (∀ v ∈ B, PrimeWord v) → B.Perm (factor w).1) ∧
    -- the algorithm recognizes prime diagrams
    (PrimeWord w ↔ (factor w).1 = [w]) := by
  sorry

end OMA.S_mo_83375
