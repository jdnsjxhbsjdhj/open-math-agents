import OMAReductions.R_Erdos396_erdos_396_R1_H2_R5

namespace OMA.R_Erdos396_erdos_396_R1_H2_R5_H2_R1

open Finset
open OMA.R_Erdos396_erdos_396_R1_H2_R5
open scoped Classical

/-- A carry through any digit boundary suffices (Kummer and Legendre). -/
def H1 : Prop :=
  ∀ p n a : ℕ, p.Prime → 0 < a → p ^ a ≤ 2 * (n % p ^ a) →
    (p.digits (2 * n)).sum < 2 * (p.digits n).sum

/-- Small prime tail. For each prime one can count the allowed low digits
in complete periods modulo p^j, taking j near log_p T. -/
def H2 : Prop :=
  ∀ k D : ℕ, 0 < D → ∃ r : ℕ, 2 ≤ r ∧
    ∀ M B : ℕ, k + 2 ≤ M → 2 * k + 2 ≤ B →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ N : ℕ, ∀ T ≥ N, D * ((range T).filter fun t =>
          ∃ i < k + 1, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ r ≤ T ∧
            p ∣ M * (t + 1) - 1 - i ∧
            ∀ a : ℕ, 0 < a → 2 * ((M * (t + 1) - 1) % p ^ a) < p ^ a).card ≤ T

/-- Positive lower bound for survival of the large prime sieve, uniform
in the fixed cutoff exponent. Only a bounded number of such prime factors
can occur per shift as T grows with M fixed. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, 0 < D ∧ ∀ r : ℕ, 2 ≤ r →
    ∀ L : ℕ, ∃ B ≥ L,
      let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
      ∀ N : ℕ, ∃ T ≥ N,
        T + D * ((range T).filter fun t =>
          ∃ i < k + 1, ∃ p : ℕ, p.Prime ∧ B < p ∧ T < p ^ r ∧
            p ∣ M * (t + 1) - 1 - i ∧
            ∀ a : ℕ, 0 < a → 2 * ((M * (t + 1) - 1) % p ^ a) < p ^ a).card ≤ D * T

lemma budget (M k B D T : ℕ) (hd : 0 < D) (hb : 4 * D * (k + 1) ≤ B)
    (ht : (M + 1) * (4 * D * (k + 1)) ^ 2 < T) :
    2 * D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T := by
  let c := 4 * D * (k + 1)
  have hdiv : c * (T / B) ≤ T :=
    (Nat.mul_le_mul_right _ hb).trans (Nat.mul_div_le T B)
  have hc : 0 < c := by unfold c; positivity
  change (M + 1) * c ^ 2 < T at ht
  have hct : c < T := by nlinarith [Nat.zero_le (M * c ^ 2)]
  have hs : c * (Nat.sqrt (M * T) + 1) < T := by
    by_contra! h
    have hle : T - c ≤ c * Nat.sqrt (M * T) := by rw [mul_add, mul_one] at h; omega
    have hsq := Nat.pow_le_pow_left hle 2
    rw [mul_pow] at hsq
    have hu := Nat.mul_le_mul_left (c ^ 2) (Nat.sqrt_le' (M * T))
    have he : T - c + c = T := by omega
    have htwo : 2 * c ≤ c ^ 2 := by
      have : 2 ≤ c := by unfold c; nlinarith
      nlinarith
    nlinarith [Nat.mul_lt_mul_of_pos_right ht (show 0 < T by omega),
      Nat.mul_le_mul_right T htwo, congrArg (fun x : ℕ => x ^ 2) he,
      congrArg (fun x : ℕ => x * c) he]
  unfold c at hs hdiv
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R5.H2 := by
  classical
  intro carry small large k hk
  obtain ⟨D, hd, hl⟩ := large k hk
  obtain ⟨r, hr, hs⟩ := small k (2 * D) (by omega)
  obtain ⟨B, hb, h⟩ := hl r hr (2 * k + 2 + 4 * D * (k + 1))
  have hB : 2 * k + 2 ≤ B := by omega
  refine ⟨B, hB, ?_⟩
  let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  obtain ⟨N, hn⟩ := hs M B (primorial_pow_ge_succ_succ hB) hB
    (fun _ hp hpM => primorial_pow_prime_dvd_le hp hpM)
  obtain ⟨T, ht, hlarge⟩ := h (N + (M + 1) * (4 * D * (k + 1)) ^ 2 + 1)
  have hsmall := hn T (by omega)
  have he := budget M k B D T hd (by omega) (by omega)
  let S := (range T).filter fun t =>
    ∃ i < k + 1, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ r ≤ T ∧
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ a : ℕ, 0 < a → 2 * ((M * (t + 1) - 1) % p ^ a) < p ^ a
  let A := (range T).filter fun t =>
    ∃ i < k + 1, ∃ p : ℕ, p.Prime ∧ B < p ∧ T < p ^ r ∧
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ a : ℕ, 0 < a → 2 * ((M * (t + 1) - 1) % p ^ a) < p ^ a
  refine ⟨T, range T \ (S ∪ A), sdiff_subset, ?_, ?_⟩
  · have hu := card_union_le S A
    have hsub : S ∪ A ⊆ range T := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [card_sdiff_of_subset hsub, card_range]
    change T + D * A.card ≤ D * T at hlarge
    change 2 * D * S.card ≤ T at hsmall
    change (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T - (S ∪ A).card
    by_contra! hbad
    have hz := Nat.mul_le_mul_left (2 * D)
      (show T ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) + (S.card + A.card) by omega)
    nlinarith
  · intro t ht' p hp hbp
    dsimp only
    intro hfac
    obtain ⟨i, hi, hpi⟩ := prime_dvd_descFactorial_exists hp hfac
    obtain ⟨ht₀, hout⟩ := mem_sdiff.mp ht'
    by_contra hfail
    have hncarry : ∀ a : ℕ, 0 < a → 2 * ((M * (t + 1) - 1) % p ^ a) < p ^ a :=
      fun a ha => lt_of_not_ge fun hw => hfail (carry p _ a hp ha hw)
    apply hout
    rcases le_or_gt (p ^ r) T with hpr | hpr
    · exact mem_union_left _ (mem_filter.mpr ⟨ht₀, i, hi, p, hp, hbp, hpr, hpi, hncarry⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht₀, i, hi, p, hp, hbp, hpr, hpi, hncarry⟩)

end OMA.R_Erdos396_erdos_396_R1_H2_R5_H2_R1
