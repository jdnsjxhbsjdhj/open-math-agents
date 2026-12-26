import OMAStatements.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic

/-!
# Split-Set Inclusion Product-Period Reduction for Grundy's Game (`R1`)

Reduces eventual periodicity of Grundy's nim-sequence `grundy` to two independent one-sided
eventual periodic inclusions for the split nim-sum set
`S(n) = { grundy a ^^^ grundy (n - a) | 0 < a ∧ 2 * a < n }`:
- `H1`: eventual upper inclusion (`∃ N₁ p₁ > 0, ∀ n ≥ N₁, S(n + p₁) ⊆ S(n)`),
- `H2`: eventual lower inclusion (`∃ N₂ p₂ > 0, ∀ n ≥ N₂, S(n) ⊆ S(n + p₂)`).

Iterating `H1` `p₂` times and `H2` `p₁` times yields exact equality `S(n + p₁ * p₂) = S(n)` for
all `n ≥ max N₁ N₂`, whence the complements agree and `sInf` gives `grundy (n + p₁ * p₂) = grundy n`.
-/

namespace OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R1

open OMA.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic

private lemma iter_upper {N₁ p₁ : ℕ}
    (h1 : ∀ n, N₁ ≤ n → ∀ a, 0 < a ∧ 2 * a < n + p₁ →
      ∃ b, 0 < b ∧ 2 * b < n ∧ grundy a ^^^ grundy (n + p₁ - a) = grundy b ^^^ grundy (n - b)) :
    ∀ k n, N₁ ≤ n → ∀ a, 0 < a ∧ 2 * a < n + k * p₁ →
      ∃ b, 0 < b ∧ 2 * b < n ∧ grundy a ^^^ grundy (n + k * p₁ - a) = grundy b ^^^ grundy (n - b) := by
  intro k
  induction k with
  | zero =>
    intro n _ a ha
    simp only [zero_mul, add_zero] at ha ⊢
    exact ⟨a, ha.1, ha.2, rfl⟩
  | succ k ih =>
    intro n hn a ha
    have hstep : n + (k + 1) * p₁ = (n + k * p₁) + p₁ := by ring
    rw [hstep] at ha ⊢
    obtain ⟨b, hb1, hb2, hbeq⟩ := h1 (n + k * p₁) (by omega) a ha
    obtain ⟨c, hc1, hc2, hceq⟩ := ih n hn b ⟨hb1, hb2⟩
    exact ⟨c, hc1, hc2, hbeq.trans hceq⟩

private lemma iter_lower {N₂ p₂ : ℕ}
    (h2 : ∀ n, N₂ ≤ n → ∀ a, 0 < a ∧ 2 * a < n →
      ∃ b, 0 < b ∧ 2 * b < n + p₂ ∧ grundy a ^^^ grundy (n - a) = grundy b ^^^ grundy (n + p₂ - b)) :
    ∀ k n, N₂ ≤ n → ∀ a, 0 < a ∧ 2 * a < n →
      ∃ b, 0 < b ∧ 2 * b < n + k * p₂ ∧ grundy a ^^^ grundy (n - a) = grundy b ^^^ grundy (n + k * p₂ - b) := by
  intro k
  induction k with
  | zero =>
    intro n _ a ha
    simp only [zero_mul, add_zero] at ha ⊢
    exact ⟨a, ha.1, ha.2, rfl⟩
  | succ k ih =>
    intro n hn a ha
    obtain ⟨b, hb1, hb2, hbeq⟩ := ih n hn a ha
    obtain ⟨c, hc1, hc2, hceq⟩ := h2 (n + k * p₂) (by omega) b ⟨hb1, hb2⟩
    have hstep : n + (k + 1) * p₂ = (n + k * p₂) + p₂ := by ring
    rw [hstep]
    exact ⟨c, hc1, hc2, hbeq.trans hceq⟩

/-- Eventual upper inclusion of Grundy split nim-sum sets with some positive period `p₁`. -/
def H1 : Prop :=
  ∃ N₁ p₁ : ℕ, 0 < p₁ ∧ ∀ n, N₁ ≤ n → ∀ a, 0 < a ∧ 2 * a < n + p₁ →
    ∃ b, 0 < b ∧ 2 * b < n ∧ grundy a ^^^ grundy (n + p₁ - a) = grundy b ^^^ grundy (n - b)

/-- Eventual lower inclusion of Grundy split nim-sum sets with some positive period `p₂`. -/
def H2 : Prop :=
  ∃ N₂ p₂ : ℕ, 0 < p₂ ∧ ∀ n, N₂ ≤ n → ∀ a, 0 < a ∧ 2 * a < n →
    ∃ b, 0 < b ∧ 2 * b < n + p₂ ∧ grundy a ^^^ grundy (n - a) = grundy b ^^^ grundy (n + p₂ - b)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic.main := by
  rintro ⟨N₁, p₁, hp₁, h1⟩ ⟨N₂, p₂, hp₂, h2⟩
  refine ⟨max N₁ N₂, p₁ * p₂, Nat.mul_pos hp₁ hp₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hup := iter_upper h1 p₂ n hn1
  have hlo := iter_lower h2 p₁ n hn2
  rw [Nat.mul_comm p₂ p₁] at hup
  rw [grundy.eq_def (n + p₁ * p₂), grundy.eq_def n]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hm a ha
    obtain ⟨b, hb1, hb2, hbeq⟩ := hlo a ha
    rw [hbeq]
    exact hm b ⟨hb1, hb2⟩
  · intro hm a ha
    obtain ⟨b, hb1, hb2, hbeq⟩ := hup a ha
    rw [hbeq]
    exact hm b ⟨hb1, hb2⟩

end OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R1
