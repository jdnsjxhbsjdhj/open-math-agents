import OMAReductions.R_oeis_a085044_R3_H2_R1_H2_R1_H1_R1

-- Step oeis-a085044.R3.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a085044.R3.H2.R1.H2.R1.H1.R1
-- Credit: @mattdax
-- H1 := ∀ s : ℕ, s ≤ 300 → Odd s →     (¬ ∃ b : ℕ, 0 < b ∧ b.Coprime s ∧ (2+b).Coprime s ∧       (2 : ℕ).divisors.card + b.divisors.card = (2+b).divisors.card) →     (¬ ∃ p q r j w : ℕ, 1 ≤ j ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧       Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime w ∧ q.Coprime w ∧ r.Coprime w ∧       p^(2*j) + r = 2^(2*j+1)*q ∧ s = p^j*w) →     ∃ k : ℕ, 1 ≤ k ∧ (2*s^2).divisors.card + k.divisors.card = (2*s^2 + k).divisors.card

/-- Each pair gives the required divisor counts for 2. For every odd s in
the stated interval at least one pair consists of numbers coprime to s. -/
private lemma cover (s : ℕ) (hs : s ≤ 300) (ho : Odd s) :
    ((74 : ℕ).Coprime s ∧ (76 : ℕ).Coprime s) ∨
      ((122 : ℕ).Coprime s ∧ (124 : ℕ).Coprime s) := by
  have h : ∀ i : Fin 301, i.val % 2 = 1 →
      ((74 : ℕ).Coprime i.val ∧ (76 : ℕ).Coprime i.val) ∨
      ((122 : ℕ).Coprime i.val ∧ (124 : ℕ).Coprime i.val) := by
    decide +kernel
  exact h ⟨s, by omega⟩ (Nat.odd_iff.mp ho)

theorem OMA.solution : OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro s hs ho h _
  exfalso
  apply h
  rcases cover s hs ho with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨74, by decide, h₁, h₂, by decide +kernel⟩
  · exact ⟨122, by decide, h₁, h₂, by decide +kernel⟩
