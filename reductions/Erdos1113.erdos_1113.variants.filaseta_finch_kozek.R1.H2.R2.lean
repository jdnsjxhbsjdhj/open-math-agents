import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1

namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R2
open Erdos1113

/-- Elementary periodicity by Fermat's little theorem, since p - 1 divides B!
for every odd prime p ≤ B. The terms at positive exponents are odd. -/
def H1 : Prop := ∀ k B i j : ℕ, i ≡ j [MOD B.factorial] →
  (∀ p : ℕ, p ≤ B → p.Prime → ¬ p ∣ k * 2 ^ (i + 1) + 1) → (∀ p : ℕ, p ≤ B → p.Prime → ¬ p ∣ k * 2 ^ (j + 1) + 1)

open scoped Classical in
/-- Open counting step. For some fixed sieve bound the rough indices have
lower asymptotic density zero. Only one sufficiently sparse prefix per
requested precision is needed. -/
def H2 : Prop := ∀ k : ℕ, k.IsSierpinskiNumber →
    ¬ k ≡ 78557 [MOD 70050435] → ¬ k ≡ 271129 [MOD 5592405] →
    ¬ k.IsPerfectPower → ∃ B : ℕ, ∀ d : ℕ, 0 < d → ∃ N : ℕ,
      d * ((Finset.range N).filter (fun i => (∀ p : ℕ, p ≤ B → p.Prime → ¬ p ∣ k * 2 ^ (i + 1) + 1))).card + d < N

theorem main : H1 → H2 →
    OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1.H2 := by
  classical
  intro period sparse k hk ha hb
  by_cases hp : k.IsPerfectPower
  · exact Or.inl hp
  right
  obtain ⟨B, hs⟩ := sparse k hk ha hb hp
  let m := B.factorial
  have hm : 0 < m := Nat.factorial_pos B
  obtain ⟨N, hN⟩ := hs (2 * m) (by positivity)
  let S := (Finset.range N).filter (fun i => (∀ p : ℕ, p ≤ B → p.Prime → ¬ p ∣ k * 2 ^ (i + 1) + 1))
  change 2 * m * S.card + 2 * m < N at hN
  refine ⟨insert 2 ((Finset.range (B+1)).filter Nat.Prime), ?_, ?_⟩
  · intro p h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Nat.prime_two
    exact (Finset.mem_filter.mp h).2
  intro n
  cases n with
  | zero =>
    refine ⟨2, Finset.mem_insert_self _ _, ?_⟩
    simp only [pow_zero, mul_one]
    have := hk.1
    omega
  | succ i =>
    by_cases h : (∀ p : ℕ, p ≤ B → p.Prime → ¬ p ∣ k * 2 ^ (i + 1) + 1)
    · let r := i % m
      have hr : r < m := Nat.mod_lt _ hm
      have hsub : (Finset.range (S.card + 1)).image (fun t => r + m * t) ⊆ S := by
        intro j hj
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, period k B i _ ?_ h⟩
        · have ht' : t ≤ S.card := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
          have hle := Nat.mul_le_mul_left m ht'
          rw [two_mul, add_mul] at hN
          omega
        · change i % m = (i % m + m * t) % m
          simp
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (by
        intro a b hab
        exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel hab)), Finset.card_range] at hc
      omega
    · push Not at h
      obtain ⟨p, hB, hprime, hd⟩ := h
      exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hprime⟩), hd⟩

end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R2
