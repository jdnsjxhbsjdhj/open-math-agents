import OMAReductions.R_oeis_a375575_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_oeis_a375575_R1_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → d < 10 →
    ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card) : ℕ) : ℤ) - 1 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)| < 10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → d < 10 →
    ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card) : ℕ) : ℤ) - 1 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)| < 10 * (((((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card) : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a375575_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_oeis_a375575_R1_H2_R1
