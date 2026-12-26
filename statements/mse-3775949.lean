import Mathlib.GroupTheory.Perm.Sign

/-!
# An extremal diameter question about alternating groups

Source: https://math.stackexchange.com/questions/3775949 (Lazare, rev. 4, CC BY-SA)
Credit: @PianothShaveck

The question asks for research problems on symmetric **or** alternating
groups, with references. Here is a quantitative one. Is there an asymptotic
constant for the largest undirected Cayley diameter of A_n over generating
systems of 3-cycles, and is it 1/4? Equivalently, is the path of consecutive
triples extremal to leading order, with this constant?

Motivation: the quadratic diameter problem discussed around Conjecture 7 in
Chervov et al., arXiv:2509.19162. Distinguish the polynomial bound of
Bucić, He and Kučerák (Hexagon 2612.04299v2). The *order* O(n²) for generators
which are individual cycles of bounded length goes back to Driscoll and
Furst, Computing short generator sequences, 1987.

We supply a point of entry: explicit leading constants 1/4 and 1/3 on the
two sides. The lower bound uses consecutive triples. The upper bound
includes generation from connectivity. Conversely a generating system
is necessarily connected since A_n is transitive for n ≥ 3. No claim to
resolve the sharp asymptotic question or the general quadratic conjecture.

T lists all orderings of the triples. A word of budget k is a product of
at most k of the indicated cycles, both directions allowed. Even permutations
are specified by their sign. The two quantifier patterns concern the worst
diameter over all the generating systems, without choosing a maximizer.
-/

namespace OMA.S_mse_3775949

open Equiv Equiv.Perm Finset

variable {n : ℕ}

abbrev System3 (n : ℕ) := Fin n → Fin n → Fin n → Prop

def Triangles (T : System3 n) :=
  ∀ a b c, T a b c → a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ T b c a ∧ T c b a

/-- Connectivity of the triangles wholly within U, by the cut criterion. -/
def Joined (T : System3 n) (U : Finset (Fin n)) :=
  ∀ P : Fin n → Prop,
    (∀ a b c, T a b c → a ∈ U → b ∈ U → c ∈ U → P a → P b) →
    ∀ x y, x ∈ U → y ∈ U → P x → P y

def turn (a b c : Fin n) : Perm (Fin n) := swap a b * swap b c

inductive Word (T : System3 n) : Perm (Fin n) → ℕ → Prop
  | one : Word T 1 0
  | step {a b c : Fin n} : T a b c → Word T (turn a b c) 1
  | mul {p q : Perm (Fin n)} {i j : ℕ} :
      Word T p i → Word T q j → Word T (p * q) (i+j)
  | more {p : Perm (Fin n)} {i j : ℕ} : Word T p i → i ≤ j → Word T p j

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ T : System3 n, Triangles T → Joined T univ →
      ∀ p : Perm (Fin n), sign p = 1 →
        ∃ k, Word T p k ∧ 3*k ≤ n^2 + 4*n) ∧
    (∃ T : System3 n, Triangles T ∧ Joined T univ ∧
      ∃ p : Perm (Fin n), sign p = 1 ∧
        ∀ k, Word T p k → n*(n-1) ≤ 4*k+2) := by
  sorry

end OMA.S_mse_3775949
