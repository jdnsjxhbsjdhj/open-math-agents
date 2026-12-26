import Mathlib

/-!
# The finite Hilbert space of the Connes-Lott electroweak model over M_1 + M_2

Source: https://mathoverflow.net/questions/490405
Credit: @Kay0k1

The algebra is M_1(C) + M_2(C), written as C x M_2(C). The statement classifies its finite
dimensional representations and gives the minimal faithful one, one lepton generation
(e_R ; nu_L, e_L), with its grading, Dirac operator, one forms and unbroken gauge elements.
-/

namespace OMA.S_mo_490405

open Matrix

abbrev A := ℂ × Matrix (Fin 2) (Fin 2) ℂ

/-- Index set of the lepton space: one right handed state and a left handed doublet. -/
abbrev Idx := Fin 1 ⊕ Fin 2

/-- The representation on the lepton space. -/
def rep (a : A) : Matrix Idx Idx ℂ := fromBlocks (a.1 • 1) 0 0 a.2

/-- Yukawa column: the right electron couples to the lower component of the doublet. -/
def yuk (m : ℂ) : Matrix (Fin 2) (Fin 1) ℂ := fun i _ => if i = 1 then m else 0

/-- Finite Dirac operator. -/
def dirac (m : ℂ) : Matrix Idx Idx ℂ := fromBlocks 0 (yuk m)ᴴ (yuk m) 0

/-- Chirality grading. -/
def gam : Matrix Idx Idx ℂ := fromBlocks 1 0 0 (-1)

theorem main :
    -- (1) classification of all finite dimensional representations of the algebra
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (π : A →ₐ[ℂ] Module.End ℂ V),
      ∃ (m n : ℕ) (e : V ≃ₗ[ℂ] (Fin m → ℂ) × (Fin 2 → Fin n → ℂ)),
        (∀ a v, e (π a v) = (a.1 • (e v).1, fun i => ∑ j, a.2 i j • (e v).2 j)) ∧
        Module.finrank ℂ V = m + 2 * n ∧
        (Function.Injective π → 3 ≤ Module.finrank ℂ V)) ∧
    -- (2) the lepton space is a faithful star representation of dimension three
    (Function.Injective rep ∧ rep 1 = 1 ∧ (∀ a b, rep (a * b) = rep a * rep b) ∧
      (∀ a b, rep (a + b) = rep a + rep b) ∧ (∀ a, rep (star a) = (rep a)ᴴ)) ∧
    -- (3) grading and Dirac operator form an even finite triple
    (∀ m : ℂ, (dirac m)ᴴ = dirac m ∧ gam * gam = 1 ∧ gam * dirac m = -(dirac m * gam) ∧
      ∀ a, gam * rep a = rep a * gam) ∧
    -- (4) one forms are all off diagonal matrices: two independent doublets (the Higgs field)
    (∀ m : ℂ, m ≠ 0 →
      (Submodule.span ℂ (Set.range fun p : A × A =>
          rep p.1 * (dirac m * rep p.2 - rep p.2 * dirac m)) : Set (Matrix Idx Idx ℂ))
        = {M | M.toBlocks₁₁ = 0 ∧ M.toBlocks₂₂ = 0}) ∧
    -- (5) elements commuting with the Dirac operator: symmetry breaking
    (∀ m : ℂ, m ≠ 0 → ∀ a : A,
      rep a * dirac m = dirac m * rep a ↔ a.2 0 1 = 0 ∧ a.2 1 0 = 0 ∧ a.2 1 1 = a.1) := by
  sorry

end OMA.S_mo_490405
