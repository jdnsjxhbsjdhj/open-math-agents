import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_c_R1

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1_H2_R1

/-- Local obstruction. Starting at 16, repeated squaring preserves 16 modulo 30,
so a prime translate must avoid the three forbidden residue classes. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → (n + 2 ^ (2 ^ k)).Prime →
    n % 2 = 1 ∧ n % 3 ≠ 2 ∧ n % 5 ≠ 4

/-- Open short-interval question. Does some bounded window to the right of
the tower see a jump of the prime counting function at unbounded indices?
The location of the jump inside the window may vary freely with the index. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    Nat.primeCounting (2 ^ (2 ^ k)) < Nat.primeCounting (2 ^ (2 ^ k) + B)

theorem main : H1 → H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1.H2 := by
  intro local_obs windows
  obtain ⟨B, hB⟩ := windows
  induction B with
  | zero =>
    obtain ⟨k, _, hk⟩ := hB 0
    exact (lt_irrefl _ hk).elim
  | succ B ih =>
    -- Either the right endpoint recurs, or eventually it contributes nothing.
    by_cases hits : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ (B + 1 + 2 ^ (2 ^ k)).Prime
    · obtain ⟨j, hj, hjp⟩ := hits 2
      obtain ⟨ha, hb, hc⟩ := local_obs _ _ hj hjp
      refine ⟨B + 1, ha, hb, hc, ?_⟩
      intro K
      obtain ⟨k, hk, hp⟩ := hits (max K 2)
      refine ⟨k, hk, ?_⟩
      intro p _ h7 hs hd
      rcases hp.eq_one_or_self_of_dvd p hd with he | he
      · omega
      · rw [← he] at hs
        nlinarith
    · push_neg at hits
      obtain ⟨L, hL⟩ := hits
      apply ih
      intro K
      obtain ⟨k, hk, hcount⟩ := hB (max K L)
      obtain ⟨hkK, hkL⟩ := max_le_iff.mp hk
      refine ⟨k, hkK, ?_⟩
      have hn := hL k hkL
      rw [Nat.add_comm (B + 1), ← Nat.add_assoc] at hn
      rw [← Nat.add_assoc] at hcount
      unfold Nat.primeCounting Nat.primeCounting' at hcount
      rw [Nat.count_succ_eq_count_iff.mpr hn] at hcount
      exact hcount

end OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1_H2_R1
