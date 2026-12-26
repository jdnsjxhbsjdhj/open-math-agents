import OMAReductions.R_Erdos1052_erdos_1052_R21

namespace OMA.R_Erdos1052_erdos_1052_R21_H2_R1

open Finset

/-- A telescoping estimate for the contribution of repeated odd prime factors. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ), 3 ≤ m →
    (∀ p ∈ S, Odd p ∧ m ≤ p) →
    ∑ p ∈ S, 1 / ((p : ℝ)^2 + 1) ≤ 1 / (2 * ((m : ℝ) - 1))

/-- The remaining arithmetic question concerns only primes dividing n exactly once. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → B < padicValNat 2 n →
    ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
      1 / ((p : ℝ) + 1) ≤ 3 / 16

theorem square_bound : H1 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro m hm hs
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    by_cases h : S.Nonempty
    · let p := S.min' h
      have hp : p ∈ S := S.min'_mem h
      obtain ⟨ho, hmp⟩ := hs p hp
      have hmp' : (m : ℝ) ≤ p := by exact_mod_cast hmp
      have ht := ih (S.erase p) (erase_ssubset hp) (p + 2) (by omega) (by
        intro q hq
        obtain ⟨hne, hmem⟩ := mem_erase.mp hq
        have hl : p ≤ q := S.min'_le q hmem
        refine ⟨(hs q hmem).1, ?_⟩
        obtain ⟨a, ha⟩ := ho
        obtain ⟨b, hb⟩ := (hs q hmem).1
        omega)
      rw [← add_sum_erase _ _ hp]
      refine (add_le_add le_rfl ht).trans ?_
      push_cast
      rw [show (p : ℝ) + 2 - 1 = p + 1 by ring]
      have hp' : (0 : ℝ) < p - 1 := by linarith
      calc
        _ ≤ 1 / (2 * ((p : ℝ) - 1)) := by
          field_simp
          nlinarith
        _ ≤ _ := by
          apply one_div_le_one_div_of_le <;> linarith
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact div_nonneg (by norm_num) (by linarith)

lemma deficit (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    1 - ∏ p ∈ S, f p / (f p + 1) ≤ ∑ p ∈ S, 1 / (f p + 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, sum_insert hp]
    have h := hf p
    have hsum : 0 ≤ ∑ q ∈ S, 1 / (f q + 1) :=
      sum_nonneg fun q _ => by have := hf q; positivity
    have he : f p / (f p + 1) + 1 / (f p + 1) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ f p / (f p + 1) by positivity),
      mul_nonneg (show 0 ≤ 1 / (f p + 1) by positivity) hsum]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R21.H2 := by
  rintro hsq ⟨B, hb⟩
  refine ⟨B, ?_⟩
  intro n hn ha hprod _ _ _
  by_contra! hB
  have hpos : 0 < n := hn.2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  let f := fun p : ℕ => (p : ℝ) ^ n.factorization p
  have hself : ∏ p ∈ n.primeFactors, f p = (n : ℝ) := by
    unfold f
    exact_mod_cast R_Erdos1052_erdos_1052_R21.prod_primeFactors_pow_self hpos.ne'
  have hplus : ∏ p ∈ n.primeFactors, (f p + 1) = 2 * (n : ℝ) := by
    unfold f
    simp_rw [add_comm _ (1 : ℝ)]
    exact_mod_cast hprod
  have hd := deficit n.primeFactors f (fun p => by unfold f; positivity)
  rw [prod_div_distrib, hself, hplus, show (n : ℝ) / (2 * n) = 1 / 2 by field_simp] at hd
  have he : 4 ≤ n.factorization 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have ht : 1 / (f 2 + 1) ≤ 1 / 17 := by
    have hl : (2 : ℝ)^4 ≤ f 2 := by
      unfold f
      push_cast
      exact pow_le_pow_right₀ (by norm_num) he
    apply one_div_le_one_div_of_le <;> linarith
  let S := n.primeFactors.erase 2
  let P := fun p : ℕ => n.factorization p = 1
  have hs := hb n hn hB
  have hsingle : ∑ p ∈ S.filter P, 1 / (f p + 1) ≤ 3 / 16 := by
    refine le_trans (sum_le_sum ?_) hs
    intro p hp
    have e : n.factorization p = 1 := (mem_filter.mp hp).2
    simp [f, e]
  have hr := hsq (S.filter fun p => ¬ P p) 3 le_rfl (by
    intro p hp
    obtain ⟨hne, hm⟩ := mem_erase.mp (mem_filter.mp hp).1
    have hpr := Nat.prime_of_mem_primeFactors hm
    exact ⟨hpr.odd_of_ne_two hne, by have := hpr.two_le; omega⟩)
  have hrep : ∑ p ∈ S.filter (fun p => ¬ P p), 1 / (f p + 1) ≤ 1 / 4 := by
    rw [show 1 / (2 * ((3 : ℕ) - 1 : ℝ)) = 1 / 4 by norm_num] at hr
    refine le_trans (sum_le_sum ?_) hr
    intro p hp
    obtain ⟨hm, hne⟩ := mem_filter.mp hp
    have hpf := mem_of_mem_erase hm
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have he' := hpr.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpf)
    unfold P at hne
    apply one_div_le_one_div_of_le (by positivity)
    unfold f
    exact add_le_add (pow_le_pow_right₀ (by exact_mod_cast hpr.one_le) (by omega)) le_rfl
  rw [← add_sum_erase _ _ h2, ← sum_filter_add_sum_filter_not S P] at hd
  linarith

end OMA.R_Erdos1052_erdos_1052_R21_H2_R1
