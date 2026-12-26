import Mathlib

/-!
# Exact length of the shortest circular double-stranded DNA containing every k-letter site, k even

Orenstein and Shamir (2013), *Design of shortest double-stranded DNA sequences
covering all k-mers with applications to protein-binding microarrays and
synthetic enhancers*, §5, fourth open question.
https://pmc.ncbi.nlm.nih.gov/articles/PMC3694677/
https://lefttosolve.com/chemistry/p/shortest-double-stranded-dna-all-kmers-even

The catalogue specifies a closed formula using finitely many sums, products,
and powers of 2 and 4 with exponents linear in k and divisors of k, allowing
divisor sums. We make that formula class explicit: rational constants,
variables (k and currently bound divisors), sums and products, powers of 2
or 4 with rational affine exponents, and finite sums over positive
divisors of a variable. This includes factors such as k, d, 1/2, as well as
2^(k/2), and nested divisor sums. It excludes minimization over words, and
arbitrary functions of k. The chosen expression must be a single formula
that evaluates to the exact minimum for every positive even k.
This specific grammar is an interpretation of the catalogue's restriction;
the paper itself only asks for a closed formula. Review this convention
before accepting the statement.
-/

open scoped BigOperators

namespace OMA.S_shortest_double_stranded_dna_all_kmers_even

abbrev Letter := Fin 4
abbrev Word (n : ℕ) := Fin n → Letter

/-- Letters A,C,G,T are numbered 0,1,2,3. Complement exchanges A/T and C/G. -/
def complement (a : Letter) : Letter :=
  ⟨3 - a.val, by omega⟩

def revIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨k - 1 - i.val, by omega⟩

def revComp {k : ℕ} (w : Word k) : Word k :=
  fun i => complement (w (revIndex i))

/-- A k-mer occurs if its letters match a circular substring beginning
at some starting position in the word. -/
def Occurs {n k : ℕ} (w : Word n) (x : Word k) : Prop :=
  ∃ i : Fin n, ∀ j : Fin k,
    w ⟨(i.val + j.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ = x j

def RCComplete {n : ℕ} (k : ℕ) (w : Word n) : Prop :=
  ∀ x : Word k, Occurs w x ∨ Occurs w (revComp x)

/-- The least achievable circular length, expressed relationally to avoid
a totalized minimum for an empty set. -/
def IsMinimumLength (k n : ℕ) : Prop :=
  0 < n ∧ (∃ w : Word n, RCComplete k w) ∧
    ∀ m : ℕ, (∃ w : Word m, RCComplete k w) → n ≤ m

/-- A finite syntax tree for the allowed closed formulas. The base of the
exponential terms is fixed and the exponent is affine in the variables.
A divisor sum binds one extra variable at the end of the variable vector. -/
inductive Formula : ℕ → Type
  | const {n : ℕ} : ℚ → Formula n
  | var {n : ℕ} : Fin n → Formula n
  | add {n : ℕ} : Formula n → Formula n → Formula n
  | mul {n : ℕ} : Formula n → Formula n → Formula n
  | powTwo {n : ℕ} : ℚ → (Fin n → ℚ) → Formula n
  | powFour {n : ℕ} : ℚ → (Fin n → ℚ) → Formula n
  | sumDivisors {n : ℕ} : Fin n → Formula (n+1) → Formula n

noncomputable def affine {n : ℕ} (c : ℚ) (a : Fin n → ℚ) (x : Fin n → ℕ) : ℝ :=
  (c : ℝ) + ∑ i, (a i : ℝ) * (x i : ℝ)

noncomputable def Formula.eval {n : ℕ} (e : Formula n) (x : Fin n → ℕ) : ℝ :=
  match e with
  | .const a => (a : ℝ)
  | .var i => (x i : ℝ)
  | .add a b => a.eval x + b.eval x
  | .mul a b => a.eval x * b.eval x
  | .powTwo c a => Real.rpow 2 (affine c a x)
  | .powFour c a => Real.rpow 4 (affine c a x)
  | .sumDivisors i f =>
    ∑ d ∈ (x i).divisors, f.eval (Fin.snoc x d)

/-- Find a single expression for the exact optimum for every even k ≥ 2.
No fixed-degree fit or algorithm for computing each separate optimum is
sufficient; the formula must have the restricted syntax above. -/
theorem main :
    ∃ f : Formula 1, ∀ k : ℕ, 2 ≤ k → Even k →
      ∃ n : ℕ, IsMinimumLength k n ∧ f.eval (fun _ => k) = (n : ℝ) := by
  sorry

end OMA.S_shortest_double_stranded_dna_all_kmers_even
