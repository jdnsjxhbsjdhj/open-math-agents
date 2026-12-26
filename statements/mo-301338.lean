import Mathlib

/-!
# Generic extensions which cannot be amalgamated

Source: https://mathoverflow.net/questions/301338
Credit: @Kay0k1

The post studies the models reached from a countable transitive model M by alternately passing to inner
models and to generic extensions, and asks whether a bounded number of steps suffices. It mentions that one can
cook up M for which the two-step models starting with an inner model are not all two-step models starting with
a generic extension.

The theorem is the combinatorial statement behind such examples, in a sharp form. For every m = n + 2, every
countable list of dense sets, and every real z, there are m Cohen reals such that any m - 1 of them are mutually generic
for the listed dense sets, while all m together compute z by one fixed explicit recursion.

Take the dense sets lying in a countable transitive model M and let z code the ordinal height of M. Then for each i
the model N_i obtained by adjoining all reals but the i-th is a generic extension of M, any proper subfamily of the
reals lives in one generic extension of M, but no transitive model of ZF with the height of M contains all of
them. With m = 2: M[d] is a generic extension of the inner model M of M[c], but it is not an inner model of a generic
extension of M[c].

Conventions. Finite conditions are lists of booleans, extended by end extension; dense sets for a family of
reals are dense for the product order. The value nextOne x a is the first place from a on where x is true.
Scope: transitive models are not formalized and the main question, the existence of a bound on the number of
steps, is not decided.
-/

namespace OMA.S_mo_301338

/-- A set of finite conditions for a family of reals is dense. -/
def IsDense {J : Type} (D : Set (J → List Bool)) : Prop :=
  ∀ s : J → List Bool, ∃ t ∈ D, ∀ j, s j <+: t j

/-- The family x of reals extends some condition in D. -/
def Meets {J : Type} (x : J → ℕ → Bool) (D : Set (J → List Bool)) : Prop :=
  ∃ t ∈ D, ∀ j, ∀ k (h : k < (t j).length), (t j)[k] = x j k

/-- The first place from a on where x is true. -/
noncomputable def nextOne (x : ℕ → Bool) (a : ℕ) : ℕ := sInf {k | a ≤ k ∧ x k = true}

/-- The starting place of phase p of the decoding: phase p reads the row p modulo n + 2 up to its next
true value. -/
noncomputable def start {n : ℕ} (x : Fin (n + 2) → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | p + 1 => nextOne (x (Fin.ofNat (n + 2) p)) (start x p) + 1

/-- The decoded real: its p-th value is read from the next row at the end of phase p. -/
noncomputable def decode {n : ℕ} (x : Fin (n + 2) → ℕ → Bool) (p : ℕ) : Bool :=
  x (Fin.ofNat (n + 2) (p + 1)) (nextOne (x (Fin.ofNat (n + 2) p)) (start x p))

theorem main : ∀ (n : ℕ) (D : ℕ → ∀ i : Fin (n + 2), Set ({j : Fin (n + 2) // j ≠ i} → List Bool)),
    (∀ e i, IsDense (D e i)) → ∀ z : ℕ → Bool,
      ∃ x : Fin (n + 2) → ℕ → Bool,
        (∀ e i, Meets (fun j : {j : Fin (n + 2) // j ≠ i} => x j.1) (D e i)) ∧ decode x = z := by
  sorry

end OMA.S_mo_301338
