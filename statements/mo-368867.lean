import Mathlib

/-!
# Which bases of l-adic cohomology can be described by finitely many bits

Source: https://mathoverflow.net/questions/368867

The question asks how to choose a basis of the l-adic cohomology of a smooth projective variety over an algebraically closed
field so that it can be described on the phone, by equations and other finite data.

The theorem treats varieties over the algebraic closure of a finite field, defined over the field with q elements. A message is a
finite string of field elements. A rule that reads messages and outputs cohomology classes without extra
choices is compatible with the Frobenius of the field, so conjugate messages give conjugate classes; this is the predicate Natural.
Cohomology enters as a vector space with a Frobenius operator whose eigenvalues have the absolute values
predicted by the Weil conjectures (Deligne); this is the predicate Weight.

Finite coefficients: one rule describes every class. Coefficients in a field of characteristic zero: in degree w and
twist j only the zero class can be described unless w = 2 j, and then a basis can be described if and only if some power of Frobenius
is the scalar by which it acts on classes of algebraic cycles.
-/

namespace OMA.S_mo_368867

/-- An algebraic closure of the field with p elements. -/
abbrev Fbar (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

/-- What can be said on the phone: a finite string of elements of the algebraically closed field
(coefficients of equations, coordinates of points, separators). -/
abbrev Message (p : ℕ) [Fact p.Prime] : Type := List (Fbar p)

/-- The Frobenius of the field with q elements, applied to all entries of a message. -/
noncomputable def frob {p : ℕ} [Fact p.Prime] (q : ℕ) (s : Message p) : Message p := s.map fun x => x ^ q

/-- A rule that turns some of the messages into elements of M. It is natural if it commutes with Frobenius, which acts on
M by G: conjugate messages describe conjugate elements. -/
def Natural {p : ℕ} [Fact p.Prime] (q : ℕ) {M : Type} (G : M → M) (rule : Message p → Option M) : Prop :=
  ∀ s, rule (frob q s) = (rule s).map G

/-- One natural rule describes all elements of S. -/
def Describable (p : ℕ) [Fact p.Prime] (q : ℕ) {M : Type} (G : M → M) (S : Set M) : Prop :=
  ∃ rule : Message p → Option M, Natural q G rule ∧ ∀ v ∈ S, ∃ s, rule s = some v

/-- The conclusion of the Weil conjectures for the Frobenius on cohomology in degree w: the characteristic polynomial has integral
coefficients and all its complex roots have absolute value q ^ (w / 2). -/
def Weight {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (q w : ℕ) (F : Module.End K V) : Prop :=
  ∃ P : Polynomial ℤ, P.map (Int.castRingHom K) = F.charpoly ∧
    ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ ^ 2 = (q : ℝ) ^ w

/-- The Frobenius on the Tate twist V(j). -/
def twist {K V : Type} [Field K] [AddCommGroup V] [Module K V] (q j : ℕ) (F : Module.End K V) :
    Module.End K V := ((q : K) ^ j)⁻¹ • F

theorem main : ∀ (p : ℕ) [Fact p.Prime] (e q : ℕ), 0 < e → q = p ^ e →
    -- one natural rule describes the elements of a finite set S if and only if their Frobenius orbits are finite
    (∀ (M : Type) (G : M → M) (S : Set M), S.Finite →
      (Describable p q G S ↔ ∀ v ∈ S, ∃ m, 0 < m ∧ G^[m] v = v)) ∧
    -- cohomology with finite coefficients: everything can be described
    (∀ (M : Type) [Finite M] (G : M → M), Function.Bijective G → Describable p q G Set.univ) ∧
    -- cohomology with coefficients in a field of characteristic zero, in degree w
    (∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (F : Module.End K V) (w : ℕ), Weight q w F →
      -- away from the middle twist only the zero class can be described
      (∀ (j : ℕ) (v : V), w ≠ 2 * j → Describable p q (twist q j F) {v} → v = 0) ∧
      -- a basis can be described if and only if a power of Frobenius is the scalar by which it acts on algebraic cycles
      (∀ j : ℕ, (∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
          Describable p q (twist q j F) (Set.range b)) ↔
        ∃ m, 0 < m ∧ F ^ m = (q : K) ^ (j * m) • (1 : Module.End K V))) := by
  sorry

end OMA.S_mo_368867
