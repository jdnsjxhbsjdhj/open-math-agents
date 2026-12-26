import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def localSum (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private def balance (k a m : ℕ) : Prop :=
  (2 ^ (a + 1) - 1) * σ 1 m = (k * 2 ^ a) * m

/-- A sum of 3^j consecutive powers starting at 1 has no prime divisor
congruent to 2 modulo 3. Split into three equal blocks and use the
order of the block ratio modulo the prime. -/
def H1 : Prop :=
  ∀ p e j q : ℕ, e + 1 = 3 ^ j → q.Prime → q ∣ localSum p e → q % 3 ≠ 2

/-- Bound the support in the residue class 1 modulo 3. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ a : ℕ, 0 < a → ∃ r : ℕ, ∀ m : ℕ,
    Odd m → balance k a m → (m.primeFactors.filter (fun q => q % 3 = 1)).card ≤ r

/-- Only count primes in the class 2 modulo 3 supplied by local sums
whose lengths are not powers of three. In particular all exact square
factors p^2 || m are omitted from the product. -/
def H3 : Prop := by
  classical
  exact ∀ k : ℕ, 3 ≤ k → ∀ a : ℕ, 0 < a → ∃ s : ℕ, ∀ m : ℕ,
    Odd m → balance k a m →
      ((∏ p ∈ m.primeFactors.filter (fun p => ¬ ∃ j : ℕ, m.factorization p + 1 = 3 ^ j),
        localSum p (m.factorization p)).primeFactors.filter (fun q => q % 3 = 2)).card ≤ s

theorem main : H1 → H2 → H3 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1.H2 := by
  classical
  intro localRule boundOne boundOther k hk a ha
  obtain ⟨r, hr⟩ := boundOne k hk a ha
  obtain ⟨s, hs⟩ := boundOther k hk a ha
  let d : ℕ := 2 ^ (a + 1) - 1
  refine ⟨r + s + d.primeFactors.card + 1, ?_⟩
  intro m hm hbal
  have hb : balance k a m := hbal
  have hm0 : m ≠ 0 := by obtain ⟨t, ht⟩ := hm; omega
  let S := m.primeFactors.filter (fun p => ¬ ∃ j : ℕ, m.factorization p + 1 = 3 ^ j)
  let f := fun p : ℕ => localSum p (m.factorization p)
  let P := ∏ p ∈ S, f p
  let A := m.primeFactors.filter (fun q => q % 3 = 1)
  let B := P.primeFactors.filter (fun q => q % 3 = 2)
  have hd : d ≠ 0 := by
    dsimp [d]
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ a := by positivity
    omega
  have hP : P ≠ 0 := by
    apply ne_of_gt
    apply prod_pos
    intro p _
    exact sum_pos' (fun i _ => Nat.zero_le _) ⟨0, mem_range.mpr (Nat.succ_pos _), by simp⟩
  have cover : m.primeFactors ⊆ ((A ∪ B) ∪ d.primeFactors) ∪ {3} := by
    intro q hq
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    simp only [mem_union, mem_singleton]
    by_cases h0 : q % 3 = 0
    · exact Or.inr ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
    left
    by_cases h1 : q % 3 = 1
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hq, h1⟩))
    have h2 : q % 3 = 2 := by omega
    have hprod : q ∣ d * σ 1 m := by
      change d * σ 1 m = _ at hb
      rw [hb]
      exact dvd_mul_of_dvd_right hdiv _
    rcases hp.dvd_mul.mp hprod with hqd | hqs
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp, hqd, hd⟩)
    have heq : σ 1 m = ∏ p ∈ m.primeFactors, f p := by
      simpa [f, localSum] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) hm0
    rw [heq] at hqs
    obtain ⟨p, hpm, hqp⟩ := (hp.prime.dvd_finsetProd_iff f).mp hqs
    have hS : p ∈ S := by
      refine mem_filter.mpr ⟨hpm, ?_⟩
      rintro ⟨j, hj⟩
      exact localRule p (m.factorization p) j q hj hp hqp h2
    have hqP : q ∣ P := hqp.trans (dvd_prod_of_mem f hS)
    exact Or.inl (Or.inr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hqP, hP⟩, h2⟩))
  have hA : A.card ≤ r := hr m hm hb
  have hB : B.card ≤ s := hs m hm hb
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hA hB)) le_rfl))
    (by simp)))

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1_H2_R1
