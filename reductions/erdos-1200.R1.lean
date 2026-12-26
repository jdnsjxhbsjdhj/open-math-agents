import OMAStatements.S_erdos_1200

/-!
Unconditionally discharges all even integers using the single prime `p = 2` with residue `0`
(at reciprocal-sum cost `1 / 2`), reducing the Erdős–Ruzsa covering problem to covering odd
integers by odd primes across even and odd cutoffs `x`.
-/

namespace OMA.R_erdos_1200_R1

open Filter

/-- Odd-integer covering by odd primes for even cutoffs `x = 2 * k`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p < 2 * k) ∧
      ∑ p ∈ P, (1 : ℝ) / p < C ∧
      ∃ a : ℕ → ℕ, ∀ n, 1 ≤ n → n < 2 * k → Odd n → ∃ p ∈ P, n ≡ a p [MOD p]

/-- Odd-integer covering by odd primes for odd cutoffs `x = 2 * k + 1`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p < 2 * k + 1) ∧
      ∑ p ∈ P, (1 : ℝ) / p < C ∧
      ∃ a : ℕ → ℕ, ∀ n, 1 ≤ n → n < 2 * k + 1 → Odd n → ∃ p ∈ P, n ≡ a p [MOD p]

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1200.main := by
  intro h1 h2
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hC1
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hC2
  refine ⟨max C1 C2 + 1, Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 4, fun x hx => ?_⟩⟩
  have hlift : ∀ (C : ℝ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p < x) →
      ∑ p ∈ P, (1 : ℝ) / p < C → C ≤ max C1 C2 →
      (∃ a : ℕ → ℕ, ∀ n, 1 ≤ n → n < x → Odd n → ∃ p ∈ P, n ≡ a p [MOD p]) →
      ∃ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p < x) ∧
        ∑ p ∈ Q, (1 : ℝ) / p < max C1 C2 + 1 ∧
        ∃ a' : ℕ → ℕ, ∀ n, 1 ≤ n → n < x → ∃ p ∈ Q, n ≡ a' p [MOD p] := by
    intro C P hP hsum hC ⟨a, ha⟩
    have h2not : 2 ∉ P := fun h => by
      have := (hP 2 h).2.1
      omega
    refine ⟨insert 2 P, ?_, ?_, fun p => if p = 2 then 0 else a p, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpP
      · exact ⟨Nat.prime_two, by omega⟩
      · exact ⟨(hP p hpP).1, (hP p hpP).2.2⟩
    · rw [Finset.sum_insert h2not]
      have hhalf : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf]
      linarith
    · intro n hn1 hnx
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
      · refine ⟨2, Finset.mem_insert_self 2 P, ?_⟩
        simp [Nat.ModEq]; omega
      · obtain ⟨p, hpP, hmod⟩ := ha n hn1 hnx hodd
        have hpne : p ≠ 2 := by
          have := (hP p hpP).2.1
          omega
        refine ⟨p, Finset.mem_insert_of_mem hpP, ?_⟩
        simpa [hpne] using hmod
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · obtain ⟨P, hP, hsum, ha⟩ := hN1 k (by omega)
    exact hlift C1 P hP hsum (le_max_left _ _) ha
  · obtain ⟨P, hP, hsum, ha⟩ := hN2 k (by omega)
    exact hlift C2 P hP hsum (le_max_right _ _) ha

end OMA.R_erdos_1200_R1
