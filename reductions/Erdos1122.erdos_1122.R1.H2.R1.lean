import OMAReductions.R_Erdos1122_erdos_1122_R1

namespace OMA.R_Erdos1122_erdos_1122_R1_H2_R1

open Filter

/-- On arbitrarily large scales the residual after removing a logarithmic
trend concentrates around a scale-dependent center. The trend may depend
on the tolerance and scale. -/
def H1 : Prop := ∀ f : ℕ → ℝ,
    (∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    ∀ ε : ℝ, 0 < ε → ∀ D N : ℕ, ∃ X : ℕ, N ≤ X ∧
      ∃ c m : ℝ, 0 ≤ c ∧ ∃ B : Finset ℕ, D * B.card < X ∧
        ∀ t : ℕ, X ≤ t → t ≤ 3 * X → t ∉ B →
          |f t - c * Real.log t - m| ≤ ε

/-- Finite packing lemma. Take multipliers congruent to one modulo
n(n+1) in [X/n, 3X/(n+1)]. Each exception spoils at most two choices. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ D N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ B : Finset ℕ, D * B.card < X → ∃ k : ℕ, 0 < k ∧
      n.Coprime k ∧ (n + 1).Coprime k ∧ X ≤ n * k ∧
      (n + 1) * k ≤ 3 * X ∧ n * k ∉ B ∧ (n + 1) * k ∉ B

theorem main : H1 → H2 → OMA.R_Erdos1122_erdos_1122_R1.H2 := by
  intro h₁ h₂ f hf hd n hn
  by_contra! h
  obtain ⟨D, N, pack⟩ := h₂ n hn
  obtain ⟨X, hX, c, m, hc, B, hB, good⟩ :=
    h₁ f hf hd ((f n - f (n + 1)) / 3) (by linarith) D N
  obtain ⟨k, hk, ha, hb, hlo, hhi, ua, ub⟩ := pack X hX B hB
  have hab : n * k ≤ (n + 1) * k := Nat.mul_le_mul_right k (by omega)
  have a := (abs_le.mp (good _ hlo (hab.trans hhi) ua)).2
  have b := (abs_le.mp (good _ (hlo.trans hab) hhi ub)).1
  have hl : Real.log (↑(n * k) : ℝ) ≤ Real.log (↑((n + 1) * k) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hab)
  rw [hf n hn k hk ha] at a
  rw [hf (n + 1) (by omega) k hk hb] at b
  linarith [mul_le_mul_of_nonneg_left hl hc]

end OMA.R_Erdos1122_erdos_1122_R1_H2_R1
