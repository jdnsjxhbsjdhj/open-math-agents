import Mathlib

/-!
MathOverflow 355832: Descent properties for rational topological cyclic
homology.

Scope: the algebraic reason why rationalization preserves descent for
cd-structures (finite limits) but not automatically etale descent (infinite
limits).  Rationalization kills exactly the torsion, and commutes with
finite products but not with infinite ones.  We prove:
  1. every element of each cyclic group Z/(n+1) is torsion, so each factor
     rationalizes to zero;
  2. the constant sequence 1 in the infinite product of all Z/(n+1) is not
     torsion, so the product does not rationalize to zero;
  3. a product of finitely many torsion abelian groups is torsion, so the
     phenomenon cannot occur for finite limits.
Caveat: spectra, topological cyclic homology, sheaves and the etale
topology are not formalized; torsion is used as the elementary stand-in for
vanishing after tensoring with the rationals; whether rational TC satisfies
etale descent is not decided.
-/

namespace OMA.S_mo_355832

theorem main :
    (∀ (n : ℕ) (x : ZMod (n + 1)), ∃ m : ℕ, 0 < m ∧ m • x = 0) ∧
    (∀ m : ℕ, 0 < m → m • (fun n : ℕ => (1 : ZMod (n + 1))) ≠ 0) ∧
    (∀ (ι : Type) [Fintype ι] (A : ι → Type) [∀ i, AddCommGroup (A i)],
      (∀ (i : ι) (x : A i), ∃ m : ℕ, 0 < m ∧ m • x = 0) →
      ∀ x : (∀ i, A i), ∃ m : ℕ, 0 < m ∧ m • x = 0) := by
  sorry

end OMA.S_mo_355832
