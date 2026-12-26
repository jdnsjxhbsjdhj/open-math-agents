import OMAReductions.R_Erdos1052_erdos_1052_R24

namespace OMA.R_Erdos1052_erdos_1052_R24_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R24

/-! Bound the largest prime by separating direct contributions from 2 from
contributions forced by a repeated odd prime. Bounded prime support then
allows the fixed-cardinality finiteness theorem to bound all exponents. -/


/-- An odd power base contributing to a larger odd prime must supply
at least twice that prime after adding one. -/
def H1 : Prop :=
  ∀ P q e : ℕ, P.Prime → 3 ≤ P → Odd q → q ≤ P →
    P ∣ 1 + q ^ e → 2 ≤ e ∧ 2 * P ≤ 1 + q ^ e

/-- Largest primes reached directly from the power of two. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    (P ∈ n.primeFactors ∧ ∀ r ∈ n.primeFactors, r ≤ P) → P ∣ 1 + 2 ^ padicValNat 2 n → P ≤ B

/-- Largest primes missed by the power of two and reached from a
strictly smaller repeated odd prime. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n P q : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    (P ∈ n.primeFactors ∧ ∀ r ∈ n.primeFactors, r ≤ P) → ¬ P ∣ 1 + 2 ^ padicValNat 2 n →
    q ∈ n.primeFactors → Odd q → q < P → 2 ≤ n.factorization q →
    2 * P ≤ 1 + q ^ n.factorization q → P ∣ 1 + q ^ n.factorization q → P ≤ B

lemma doubled : H1 := by
  intro P q e hp hP hq hle hd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have heven : 2 ∣ 1 + q ^ e := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (hq.pow).add_one
  have hc : Nat.Coprime 2 P :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hb := Nat.le_of_dvd (by positivity) (hc.mul_dvd_of_dvd_of_dvd heven hd)
  refine ⟨?_, hb⟩
  by_contra! h
  interval_cases e <;> simp at hb <;> omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R24.H2 := by
  rintro h1 ⟨B, hB⟩ ⟨C, hC⟩
  let M := max 2 (max B C)
  have hf := (Set.finite_Iic (M + 1)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha hprod _ _
  apply hA
  refine ⟨n, ?_, rfl⟩
  suffices hc : n.primeFactors.card ≤ M + 1 from
    Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hc) ⟨hn, rfl⟩
  have hs : n.primeFactors ⊆ range (M + 1) := by
    intro p hp
    let P := n.primeFactors.max' ⟨p, hp⟩
    have hl : (P ∈ n.primeFactors ∧ ∀ r ∈ n.primeFactors, r ≤ P) := ⟨max'_mem _ _, fun q hq => le_max' _ q hq⟩
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (hl.2 p hp).trans
    dsimp [M]
    by_cases hsmall : P ≤ 2
    · exact le_max_of_le_left hsmall
    apply le_max_of_le_right
    by_cases ht : P ∣ 1 + 2 ^ padicValNat 2 n
    · exact le_max_of_le_left (hB n P hn ha hl ht)
    have hprime := Nat.prime_of_mem_primeFactors hl.1
    have hd : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [hprod]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hl.1) _
    obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hd
    have hne : q ≠ 2 := by
      rintro rfl
      rw [Nat.factorization_def n Nat.prime_two] at hdq
      exact ht hdq
    have ho := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hne
    obtain ⟨he, hw⟩ := h1 P q _ hprime (by omega) ho (hl.2 q hq) hdq
    have hlt : q < P := by
      apply lt_of_le_of_ne (hl.2 q hq)
      intro h
      have hdq' : P ∣ q ^ n.factorization q := dvd_pow (show P ∣ q by rw [h]) (by omega)
      have := (Nat.dvd_add_iff_left hdq').mpr hdq
      exact hprime.not_dvd_one this
    exact le_max_of_le_right (hC n P q hn ha hl ht hq ho hlt he hw hdq)
  exact (card_le_card hs).trans (by simp)

end OMA.R_Erdos1052_erdos_1052_R24_H2_R1
