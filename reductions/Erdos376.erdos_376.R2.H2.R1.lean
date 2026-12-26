import OMAReductions.R_Erdos376_erdos_376_R2

namespace OMA.R_Erdos376_erdos_376_R2_H2_R1

/-- Finite Kummer criterion. Above the kth digit the expansion is zero. -/
def H1 : Prop :=
  ∀ k n : ℕ, n < 7 ^ k → (∀ i : ℕ, i < k → n / 7 ^ i % 7 ≤ 3) →
    ¬ (7 : ℕ) ∣ n.centralBinom

/-- Two-prime counting problem. The ratio 9/5 is below the independent-digit
prediction 7^(log_3 2 + log_5 3 - 1) for growth per scale. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    M * 9 ^ k < 5 ^ k * ((Finset.range (7 ^ k)).filter
      (fun n : ℕ => n.centralBinom.Coprime 15)).card

/-- On arbitrarily large scales, retaining the low digits one at a time
keeps at least 5/9 of the previous population up to bounded additive error.
This is slightly weaker per digit than the uniform prediction 4/7. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    let A := fun j : ℕ => ((Finset.range (7 ^ k)).filter
      (fun n : ℕ => n.centralBinom.Coprime 15 ∧
        ∀ i : ℕ, i < j → n / 7 ^ i % 7 ≤ 3)).card
    ∀ j : ℕ, j < k → 5 * A j ≤ 9 * A (j + 1) + C

theorem main : H1 → H2 → H3 → OMA.R_Erdos376_erdos_376_R2.H2 := by
  intro carry growth sieve _pair
  obtain ⟨C, scales⟩ := sieve
  refine ⟨{n : ℕ | n.centralBinom.Coprime 15 ∧ ¬ (7 : ℕ) ∣ n.centralBinom},
    Set.infinite_of_forall_exists_gt ?_, ?_⟩
  · intro b
    obtain ⟨K, hK⟩ := growth (b + 1 + C)
    obtain ⟨k, hk, step⟩ := scales K
    let F := fun j : ℕ => (Finset.range (7 ^ k)).filter
      (fun n : ℕ => n.centralBinom.Coprime 15 ∧
        ∀ i : ℕ, i < j → n / 7 ^ i % 7 ≤ 3)
    change ∀ j : ℕ, j < k → 5 * (F j).card ≤ 9 * (F (j + 1)).card + C at step
    have start : (b + 1 + C) * 9 ^ k < 5 ^ k * (F 0).card := by
      simpa [F] using hK k hk
    -- Shifting the counts by C absorbs the additive loss at every step.
    have iter : ∀ j : ℕ, j ≤ k →
        5 ^ j * (F 0).card ≤ 9 ^ j * ((F j).card + C) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have localStep : 5 * ((F j).card + C) ≤ 9 * ((F (j+1)).card + C) := by
          have := step j hj
          omega
        calc
          _ = 5 * (5 ^ j * (F 0).card) := by ring
          _ ≤ 5 * (9 ^ j * ((F j).card + C)) :=
            Nat.mul_le_mul_left _ (ih (by omega))
          _ = 9 ^ j * (5 * ((F j).card + C)) := by ring
          _ ≤ 9 ^ j * (9 * ((F (j+1)).card + C)) := Nat.mul_le_mul_left _ localStep
          _ = _ := by ring
    have big := start.trans_le (iter k le_rfl)
    rw [Nat.mul_comm (b + 1 + C)] at big
    have size := Nat.lt_of_mul_lt_mul_left big
    by_contra! small
    have sub : F k ⊆ Finset.range (b + 1) := by
      intro n hn
      obtain ⟨hr, hp, hd⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (small n ⟨hp, carry k n (Finset.mem_range.mp hr) hd⟩))
    have bound := Finset.card_le_card sub
    rw [Finset.card_range] at bound
    omega
  · rintro n ⟨h, h7⟩
    change n.centralBinom.Coprime (3 * 5) at h
    obtain ⟨h3, h5⟩ := Nat.coprime_mul_iff_right.mp h
    exact ⟨(Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp h3.symm,
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mp h5.symm, h7⟩

end OMA.R_Erdos376_erdos_376_R2_H2_R1
