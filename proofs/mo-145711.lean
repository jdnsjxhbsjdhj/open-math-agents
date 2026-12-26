import OMAStatements.S_mo_145711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145711.main := by
  refine ⟨fun g g' r h ↦ by linarith, ?_, fun g r n hg hr ↦ ⟨by omega, pow_pos (by omega) _⟩⟩
  intro g g' r n hr h
  have hdvd1 : ((r : ℤ) - 1) ∣ (2 * (g' : ℤ) - 2 - (r : ℤ) * (2 * (g : ℤ) - 2)) :=
    ⟨(n : ℤ), by linarith⟩
  have h2Z : (2 : ℤ) ∣ (n : ℤ) * ((r : ℤ) - 1) := ⟨(g' : ℤ) - 1 - (r : ℤ) * ((g : ℤ) - 1), by linarith⟩
  have h2N : 2 ∣ n * (r - 1) := by
    have : ((n * (r - 1) : ℕ) : ℤ) = (n : ℤ) * ((r : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
    exact_mod_cast (this ▸ h2Z)
  refine ⟨hdvd1, h2N, fun ⟨k, hk⟩ ↦ ?_⟩
  have hodd : Odd (r - 1) := ⟨k - 1, by omega⟩
  have hcop : Nat.Coprime 2 (r - 1) := by
    rw [Nat.coprime_comm]
    exact (Nat.coprime_two_right.mpr hodd)
  have h2n : 2 ∣ n := hcop.dvd_of_dvd_mul_right h2N
  exact even_iff_two_dvd.mpr h2n
