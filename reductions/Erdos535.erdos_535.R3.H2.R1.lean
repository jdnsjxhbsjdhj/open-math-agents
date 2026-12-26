import OMAReductions.R_Erdos535_erdos_535_R3

namespace OMA.R_Erdos535_erdos_535_R3_H2_R1

open Filter

/-- Arithmetic extraction. Group integers by their part supported on primes
up to the square root of log N and by Ω of the remaining factor. The small
prime exponents each have at most 1 + log₂ N choices, and every remaining
prime costs roughly half of log₂ log₂ N bits. Here t pays for the number
of classes and k counts the remaining factors in a largest class. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ (N : ℕ) in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ∃ (d k t : ℕ) (B : Finset ℕ), 0 < d ∧ Erdos535.AllBigOmega k B ∧
      (∀ b ∈ B, d * b ∈ A) ∧ A.card ≤ 2 ^ t * B.card ∧
      2 ^ ((t + k) * Nat.log 2 (Nat.log 2 N)) ≤ N ^ C

/-- Uniform Ω sunflower bound. Only equality of pairwise gcds is required
of the sunflower, with no coprimality condition on its quotients. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ c : ℕ, ∀ (k : ℕ) (B : Finset ℕ),
    Erdos535.AllBigOmega k B →
    (∀ S ⊆ B, S.card = r →
      ¬ ∃ g : ℕ, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = g) →
    B.card ≤ 2 ^ (c * k)

theorem main : H1 → H2 → OMA.R_Erdos535_erdos_535_R3.H2 := by
  rintro ⟨C, hC⟩ h r hr
  obtain ⟨c, hc⟩ := h r hr
  refine ⟨C * (c + 1), ?_⟩
  filter_upwards [hC] with N hN
  let F : Set ℕ := {n | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ ∃ g : ℕ, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = g) ∧ A.card = n}
  have hn : F.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro S hS hs
    have := Finset.card_le_card hS
    rw [Finset.card_empty] at this
    omega
  have hb : BddAbove F := by
    refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro n ⟨A, ha, _, rfl⟩
    exact Finset.card_le_card ha
  have hm : Erdos535.f r N ∈ F := Nat.sSup_mem hn hb
  obtain ⟨A, ha, bad, he⟩ := hm
  obtain ⟨d, k, t, B, hd, hk, sub, size, cost⟩ := hN A ha
  have bound : B.card ≤ 2 ^ (c * k) := by
    apply hc k B hk
    rintro S hS hs ⟨g, hg⟩
    apply bad (S.image (d * ·))
    · intro x hx
      obtain ⟨b, hbs, rfl⟩ := Finset.mem_image.mp hx
      exact sub b (hS hbs)
    · rw [Finset.card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left hd eq), hs]
    · refine ⟨d * g, ?_⟩
      intro x hx y hy hxy
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hy
      rw [Nat.gcd_mul_left, hg ha' hb' (fun e => hxy (congrArg (d * ·) e))]
  let M := Nat.log 2 (Nat.log 2 N)
  rw [← he, pow_mul N]
  calc
    A.card ^ M ≤ (2 ^ t * 2 ^ (c * k)) ^ M :=
      Nat.pow_le_pow_left (size.trans (Nat.mul_le_mul_left _ bound)) _
    _ ≤ (2 ^ ((t + k) * M)) ^ (c + 1) := by
      rw [← pow_add, ← pow_mul, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [show (t + k) * M * (c + 1) = (t + c * k + (c * t + k)) * M by ring]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ ≤ (N ^ C) ^ (c + 1) := Nat.pow_le_pow_left cost _

end OMA.R_Erdos535_erdos_535_R3_H2_R1
