import OMAReductions.R_oeis_a330488_R1

namespace OMA.R_oeis_a330488_R1_H2_R1

/-- Bounded threshold existence `B < 2939`, certified by `q = 2939` giving primes `2939, 52901, 52903, 108751`. -/
def H1 : Prop :=
  ∀ B : ℕ, B < 2939 →
    ∃ q : ℕ, B < q ∧ q.Prime ∧ (18 * q - 1).Prime ∧ (18 * q + 1).Prime ∧ (37 * q + 8).Prime

/-- Remaining unbounded thresholds `2939 ≤ B`. -/
def H2 : Prop :=
  ∀ B : ℕ, 2939 ≤ B →
    ∃ q : ℕ, B < q ∧ q.Prime ∧ (18 * q - 1).Prime ∧ (18 * q + 1).Prime ∧ (37 * q + 8).Prime

theorem main : H1 → H2 → OMA.R_oeis_a330488_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a330488_R1.H2
  intro _
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set B := hfin.toFinset.sup id
  have hex : ∃ q : ℕ, B < q ∧ q.Prime ∧ (18 * q - 1).Prime ∧ (18 * q + 1).Prime ∧ (37 * q + 8).Prime := by
    by_cases hlt : B < 2939
    · exact h1 B hlt
    · exact h2 B (by omega)
  obtain ⟨q, hBq, hq⟩ := hex
  have hmem : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hq
  have hle : q ≤ B := Finset.le_sup (f := id) hmem
  omega

end OMA.R_oeis_a330488_R1_H2_R1
