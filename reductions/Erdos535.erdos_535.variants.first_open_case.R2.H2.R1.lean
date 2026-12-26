import OMAReductions.R_Erdos535_erdos_535_variants_first_open_case_R2

namespace OMA.R_Erdos535_erdos_535_variants_first_open_case_R2_H2_R1

open Filter ArithmeticFunction
open scoped Omega

/-- Cover by pairs (small-prime part, number of remaining prime factors).
For L = log₂ N one can split at √L. The small-prime exponent vectors have
at most (L+1)^(⌊√L⌋) possibilities, and each remaining factor costs
at least half of log₂ L bits. The slack in 8 allows for rounding and
recording the remaining factor count. -/
def H1 : Prop :=
  ∀ᶠ (N : ℕ) in atTop, ∃ (k : ℕ) (D : Finset (ℕ × ℕ)),
    (2 ^ k : ℕ) ^ Nat.log 2 (Nat.log 2 N) ≤ N ^ 8 ∧
    D.card ≤ 2 ^ k ∧
    (∀ p ∈ D, 0 < p.1 ∧ p.2 ≤ k) ∧
    ∀ a ∈ Finset.Icc 1 N, ∃ p ∈ D, ∃ b ∈ Finset.Icc 1 N,
      a = p.1 * b ∧ Ω b = p.2

/-- The three-petal strong sunflower estimate on a single Ω layer,
with the exponential base rounded up to a power of two. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (j : ℕ) (B : Finset ℕ), Erdos535.AllBigOmega j B →
    Erdos535.NoConstantPairwiseGcdCoprimeSubsets 3 B → B.card ≤ (2 ^ c) ^ j

theorem main : H1 → H2 → OMA.R_Erdos535_erdos_535_variants_first_open_case_R2.H2 := by
  rintro h₁ ⟨c, hc⟩
  refine ⟨8 * (1 + c), ?_⟩
  filter_upwards [h₁] with N hN
  obtain ⟨k, D, hk, hD, hp, cover⟩ := hN
  have bound : Erdos535.f 3 N ≤ 2 ^ k * (2 ^ c) ^ k := by
    unfold Erdos535.f
    apply csSup_le'
    rintro n ⟨A, hA, free, rfl⟩
    let B := fun p : ℕ × ℕ =>
      (Finset.Icc 1 N).filter fun b => p.1 * b ∈ A ∧ Ω b = p.2
    let F := fun p : ℕ × ℕ => (B p).image (p.1 * ·)
    have sub : A ⊆ D.biUnion F := by
      intro a ha
      obtain ⟨p, hpd, b, hb, rfl, he⟩ := cover a (hA ha)
      exact Finset.mem_biUnion.mpr ⟨p, hpd, Finset.mem_image.mpr
        ⟨b, Finset.mem_filter.mpr ⟨hb, ha, he⟩, rfl⟩⟩
    refine (Finset.card_le_card sub).trans ?_
    refine le_trans (Finset.card_biUnion_le_card_mul D F ((2 ^ c) ^ k) ?_)
      (Nat.mul_le_mul_right _ hD)
    intro p hpd
    obtain ⟨hd, hj⟩ := hp p hpd
    refine Finset.card_image_le.trans ((hc p.2 (B p) ?_ ?_).trans
      (Nat.pow_le_pow_right (by positivity) hj))
    · intro b hb
      obtain ⟨hi, _, he⟩ := Finset.mem_filter.mp hb
      exact ⟨(Finset.mem_Icc.mp hi).1, he⟩
    · rintro S hS hs ⟨d, _, pair, _⟩
      apply free (S.image (p.1 * ·))
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp (hS hb)).2.1
      · rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h), hs]
      · refine ⟨p.1 * d, ?_⟩
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        rw [Nat.gcd_mul_left, pair ha hb (fun e => hxy (congrArg (p.1 * ·) e))]
  refine (Nat.pow_le_pow_left bound _).trans ?_
  have e : (2 : ℕ) ^ k * (2 ^ c) ^ k = (2 ^ k) ^ (1 + c) := by
    rw [pow_add, pow_one, ← pow_mul, ← pow_mul, Nat.mul_comm c k]
  rw [e, ← pow_mul, Nat.mul_comm (1 + c), pow_mul, pow_mul N]
  exact Nat.pow_le_pow_left hk _

end OMA.R_Erdos535_erdos_535_variants_first_open_case_R2_H2_R1
