import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The n-th number open problems

Source: https://math.stackexchange.com/questions/4932316
(Bertrand Haskell, CC BY-SA 4.0)
Credit: @PianothShaveck

Two examples from one array. Vary the dimension for Euclidean diagonals,
or vary the norm exponent and ask for the first dimension admitting an
integral diagonal. Both sequences start at index 1. We count diagonals
of all faces through the origin, excluding edges, once per support.
Distinct directions count even for equal lengths.

The requested first undetermined indices are 3 and 5, respectively.
The status of an open question is a bibliographical datum, not a Lean
predicate. The assertions below certify the preceding entries and exactly
identify the questions at the indicated indices. Neither open value is
claimed here.

* A(3) is 3 or 4, with 4 equivalent to a perfect cuboid.
  https://mathworld.wolfram.com/PerfectCuboid.html
  https://mathworld.wolfram.com/EulerBrick.html (Halcke).
* B(5) asks if fewer than four positive fifth powers suffice. The
  two-summand case is FLT for exponent 5. We isolate that classical
  theorem explicitly. The three-summand problem is (5,1,3) in
  https://powersums.jorisperrenet.com/research/fifth-powers/
  and https://github.com/google-deepmind/formal-conjectures/issues/3649 .
  See also https://mathworld.wolfram.com/DiophantineEquation4thPowers.html
  for Frye's fourth-power example.
-/

namespace OMA.S_mse_4932316

noncomputable section
open Finset

def diagonals {d : ℕ} (p : ℕ) (x : Fin d → ℕ) : Finset (Finset (Fin d)) :=
  open Classical in
  univ.filter fun s => 2 ≤ s.card ∧ ∃ c : ℕ, 0 < c ∧ ∑ i ∈ s, x i ^ p = c ^ p

def counts (p d : ℕ) : Set ℕ :=
  {m | ∃ x : Fin d → ℕ, (∀ i, 0 < x i) ∧ (diagonals p x).card = m}

def D (p d : ℕ) : ℕ := sSup (counts p d)

def A (d : ℕ) : ℕ := D 2 d

def B (p : ℕ) : ℕ := sInf {d | 0 < D p d}

def PowerSum (p d : ℕ) : Prop :=
  2 ≤ d ∧ ∃ x : Fin d → ℕ, (∀ i, 0 < x i) ∧ ∃ c : ℕ, 0 < c ∧ ∑ i, x i ^ p = c ^ p

def PerfectCuboid : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ IsSquare (x^2 + y^2) ∧
    IsSquare (x^2 + z^2) ∧ IsSquare (y^2 + z^2) ∧ IsSquare (x^2 + y^2 + z^2)

def ThreeFifths : Prop :=
  ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧ x^5 + y^5 + z^5 = t^5

theorem main :
    (∀ p : ℕ, 1 ≤ p →
      (∀ d, IsGreatest (counts p d) (D p d)) ∧
      IsLeast {d | 0 < D p d} (B p) ∧ IsLeast {d | PowerSum p d} (B p)) ∧
    A 1 = 0 ∧ A 2 = 1 ∧ (A 3 = 3 ∨ A 3 = 4) ∧ (A 3 = 4 ↔ PerfectCuboid) ∧
    B 1 = 2 ∧ B 2 = 2 ∧ B 3 = 3 ∧ B 4 = 3 ∧
    (B 5 = 2 ↔ ¬ FermatLastTheoremFor 5) ∧
    (B 5 ≤ 3 ↔ ¬ FermatLastTheoremFor 5 ∨ ThreeFifths) ∧
    (FermatLastTheoremFor 5 → (B 5 = 3 ∨ B 5 = 4) ∧ (B 5 = 3 ↔ ThreeFifths)) := by
  sorry

end
end OMA.S_mse_4932316
