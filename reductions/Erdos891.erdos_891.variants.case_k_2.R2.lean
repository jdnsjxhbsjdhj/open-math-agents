import FormalConjectures.ErdosProblems.«891»

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R2

open Nat Filter Finset
open scoped ArithmeticFunction.omega

/-- On these twelve residue classes, the witness can be taken to be the
multiple of six whose quotient is coprime to six. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    ((1 ≤ n % 36 ∧ n % 36 ≤ 6) ∨ (25 ≤ n % 36 ∧ n % 36 ≤ 30)) →
    ∃ m ∈ Ico n (n + 6), (m % 36 = 6 ∨ m % 36 = 30) ∧ 3 ≤ ω m

/-- The open remainder: the other twenty-four starting classes modulo 36. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    ¬ ((1 ≤ n % 36 ∧ n % 36 ≤ 6) ∨ (25 ≤ n % 36 ∧ n % 36 ≤ 30)) →
    ∃ m ∈ Ico n (n + 6), 3 ≤ ω m

private lemma three_factors_of_residue (m : ℕ) (hm : 7 ≤ m)
    (hr : m % 36 = 6 ∨ m % 36 = 30) : 3 ≤ ω m := by
  have he : 6 * (m / 6) = m := by omega
  have hq : 1 < m / 6 := by omega
  have hrem : (m / 6) % 6 = 1 ∨ (m / 6) % 6 = 5 := by omega
  have hc : Nat.Coprime 6 (m / 6) := by
    change Nat.gcd 6 (m / 6) = 1
    rw [Nat.gcd_rec]
    rcases hrem with h | h <;> rw [h] <;> decide
  have hs : ω (6 : ℕ) = 2 := by
    change ω (2 * 3) = 2
    rw [ArithmeticFunction.cardDistinctFactors_mul (by decide : Nat.Coprime 2 3),
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three]
  have hpos := ArithmeticFunction.cardDistinctFactors_pos.mpr hq
  rw [← he, ArithmeticFunction.cardDistinctFactors_mul hc, hs]
  omega

lemma h1_proved : H1 := by
  intro n hn hr
  obtain ⟨r, hrlo, hrhi, hnear, hrval⟩ :
      ∃ r : ℕ, n % 36 ≤ r ∧ r < 36 ∧ r - n % 36 < 6 ∧ (r = 6 ∨ r = 30) := by
    rcases hr with h | h
    · exact ⟨6, h.2, by decide, by omega, Or.inl rfl⟩
    · exact ⟨30, h.2, by decide, by omega, Or.inr rfl⟩
  let m := n + (r - n % 36)
  have hnm : n ≤ m := by dsimp [m]; omega
  have hm : m < n + 6 := by dsimp [m]; omega
  have hmr : m % 36 = r := by dsimp [m]; omega
  have hres : m % 36 = 6 ∨ m % 36 = 30 := by simpa only [hmr] using hrval
  exact ⟨m, Finset.mem_Ico.mpr ⟨hnm, hm⟩, hres,
    three_factors_of_residue m (hn.trans hnm) hres⟩

theorem main : H1 → H2 → type_of% @Erdos891.erdos_891.variants.case_k_2 := by
  intro h1 h2
  have hlarge : ∀ᶠ n : ℕ in atTop, 7 ≤ n := eventually_ge_atTop 7
  filter_upwards [hlarge, h2] with n hn hrest
  by_cases hr : (1 ≤ n % 36 ∧ n % 36 ≤ 6) ∨ (25 ≤ n % 36 ∧ n % 36 ≤ 30)
  · obtain ⟨m, hm, _, hω⟩ := h1 n hn hr
    exact ⟨m, hm, hω⟩
  · exact hrest hr

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R2
