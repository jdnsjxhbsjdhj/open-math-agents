import Mathlib

/-!
# Fock versus non-Fock: coherent vacua with infinitely many modes

Source: https://mathoverflow.net/questions/395428
Credit: @Kay0k1

Bosonic Fock space over countably many modes is realised as square summable functions on
occupation numbers n : ℕ →₀ ℕ.  The annihilator of mode j acts by
(a j ψ) n = sqrt (n j + 1) * ψ (n + single j 1).
The shifted operators b j = a j - α j obey the same commutation relations as a j.
The theorem says that the shifted family has a nonzero normalisable vacuum (b j ψ = 0 for all j)
exactly when α is square summable.
-/

namespace OMA.S_mo_395428

/-- The annihilation operator of mode j on occupation number wave functions. -/
noncomputable def annihilate (j : ℕ) (ψ : (ℕ →₀ ℕ) → ℂ) : (ℕ →₀ ℕ) → ℂ :=
  fun n => (Real.sqrt (n j + 1) : ℂ) * ψ (n + Finsupp.single j 1)

theorem main :
    ∀ α : ℕ → ℂ,
      (∃ ψ : (ℕ →₀ ℕ) → ℂ,
        Summable (fun n => ‖ψ n‖ ^ 2) ∧ ψ ≠ 0 ∧
        ∀ j n, annihilate j ψ n = α j * ψ n) ↔
      Summable (fun j => ‖α j‖ ^ 2) := by
  sorry

end OMA.S_mo_395428
