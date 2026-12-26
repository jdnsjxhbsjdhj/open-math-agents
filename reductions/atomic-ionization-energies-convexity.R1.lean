import OMAStatements.S_atomic_ionization_energies_convexity
import Mathlib

/-!
Reduction of `atomic-ionization-energies-convexity` by proving the exact
zero-electron ground energy `atomEnergy 0 Z = 0` and splitting the conjecture
into its three standard physical regimes:
* `H1`: `N = 1` (helium-like two-electron ions, `2 * E(1, Z) ≤ E(2, Z)`);
* `H2`: neutral atoms and cations (`2 ≤ N ≤ Z`);
* `H3`: anions (`Z + 1 ≤ N`).
-/

namespace OMA.R_atomic_ionization_energies_convexity_R1

open OMA.S_atomic_ionization_energies_convexity
open BigOperators MeasureTheory

private lemma atomEnergy_zero (Z : ℕ) : atomEnergy 0 Z = 0 := by
  unfold atomEnergy groundEnergy
  let S : Set ℝ := {e | ∃ ψ : (Fin 0 → Fin 2) → (Fin 0 → E3) → ℂ,
    Admissible ψ ∧ normSq ψ ≠ 0 ∧
    e = (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ}
  have hS_sub : ∀ e ∈ S, e = 0 := by
    rintro e ⟨ψ, _, _, rfl⟩
    have hkin : kinetic ψ = 0 := by
      unfold kinetic
      simp
    have hpot : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ = 0 := by
      unfold potential coulomb
      simp
    rw [hkin, hpot, add_zero, zero_div]
  have hS_ne : S.Nonempty := by
    refine ⟨0, fun _ _ => 1, ?_, ?_, ?_⟩
    · refine ⟨fun _ => ⟨contDiff_const, HasCompactSupport.of_compactSpace _⟩, ?_⟩
      intro σ _ _
      have hσ : σ = 1 := Subsingleton.elim _ _
      subst hσ
      simp
    · unfold normSq
      have hsum : (∑ _ : Fin 0 → Fin 2, ∫ _ : Fin 0 → E3, ‖(1 : ℂ)‖ ^ 2) = 1 := by
        simp only [norm_one, one_pow, integral_const, smul_eq_mul, mul_one, Finset.sum_const,
          Finset.univ_unique, Finset.card_singleton, one_smul]
        change (Measure.pi (fun _ : Fin 0 => (volume : Measure E3)) Set.univ).toReal = 1
        rw [Measure.pi_univ]
        simp
      rw [hsum]
      norm_num
    · unfold kinetic potential coulomb
      simp
  have hSeq : S = {0} := by
    ext e
    constructor
    · exact hS_sub e
    · rintro rfl
      obtain ⟨e', he'⟩ := hS_ne
      rwa [← hS_sub e' he']
  change sInf S = 0
  rw [hSeq, csInf_singleton]

/-- `N = 1` (two-electron helium-like ions): `2 * E(1, Z) ≤ E(2, Z)` after using `E(0, Z) = 0`. -/
def H1 : Prop :=
  ∀ Z : ℕ, 1 ≤ Z → 2 * atomEnergy 1 Z ≤ atomEnergy 2 Z

/-- Neutral atoms and cations (`2 ≤ N ≤ Z`). -/
def H2 : Prop :=
  ∀ Z N : ℕ, 1 ≤ Z → 2 ≤ N → N ≤ Z →
    2 * atomEnergy N Z ≤ atomEnergy (N - 1) Z + atomEnergy (N + 1) Z

/-- Anions (`Z + 1 ≤ N`). -/
def H3 : Prop :=
  ∀ Z N : ℕ, 1 ≤ Z → Z + 1 ≤ N →
    2 * atomEnergy N Z ≤ atomEnergy (N - 1) Z + atomEnergy (N + 1) Z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_atomic_ionization_energies_convexity.main := by
  intro h1 h2 h3 Z N hZ hN
  by_cases hN1 : N = 1
  · subst hN1
    simpa [atomEnergy_zero Z] using h1 Z hZ
  · by_cases hle : N ≤ Z
    · exact h2 Z N hZ (by omega) hle
    · exact h3 Z N hZ (by omega)

end OMA.R_atomic_ionization_energies_convexity_R1
