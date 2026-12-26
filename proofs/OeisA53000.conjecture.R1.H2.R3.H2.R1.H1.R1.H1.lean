import OMAReductions.R_OeisA53000_conjecture_R1_H2_R3_H2_R1_H1_R1

/-
For `10000 < n ≤ 11000`, every prime `p ∈ [2, n]` with `n ^ 2 < p ^ 3` satisfies `465 ≤ p ≤ 11000`
and is not divisible by any prime `q ≤ 103` (since `q < 465 ≤ p`). Bounding each `(p : ℝ)⁻¹` by
`((1000000 / p + 1 : ℕ) : ℝ) / 1000000` and summing over all `m ∈ [465, 11000]` coprime to the
primes `≤ 103`, a single `decide +kernel` check certifies `12 * sum ≤ 5 * 1000000`, giving `≤ 5 / 12`.
-/

namespace OMA.Proof_OeisA53000_R1_H2_R3_H2_R1_H1_R1_H1

open Finset

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private def isCand (m : ℕ) : Bool :=
  smallPrimes.all (fun q => m % q != 0)

private lemma smallPrimes_bounds : ∀ q ∈ smallPrimes, 2 ≤ q ∧ q < 465 := by
  decide

private lemma isCand_of_prime {p : ℕ} (hp : p.Prime) (hlo : 465 ≤ p) :
    isCand p = true := by
  unfold isCand
  rw [List.all_eq_true]
  intro q hq
  have ⟨hq2, hqlt⟩ := smallPrimes_bounds q hq
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hp).mp hdvd with hq1 | hqp
  · omega
  · omega

private def upperSumAux : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | m, k + 1, acc =>
    let add := if isCand m then 1000000 / m + 1 else 0
    upperSumAux (m + 1) k (acc + add)

private lemma upperSumAux_spec (m k acc : ℕ) :
    upperSumAux m k acc =
      acc + ∑ i ∈ Finset.range k, (if isCand (m + i) then 1000000 / (m + i) + 1 else 0) := by
  induction k generalizing m acc with
  | zero => simp [upperSumAux]
  | succ k ih =>
    rw [upperSumAux, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift :
        ∑ i ∈ Finset.range k, (if isCand (m + 1 + i) then 1000000 / (m + 1 + i) + 1 else 0) =
        ∑ i ∈ Finset.range k, (if isCand (m + (i + 1)) then 1000000 / (m + (i + 1)) + 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show m + 1 + i = m + (i + 1) by omega]
    rw [hshift]
    omega

private lemma upperSum_bound : 12 * upperSumAux 465 10536 0 ≤ 5 * 1000000 := by
  decide +kernel

private lemma inv_le_scaled (p : ℕ) (hp : 0 < p) :
    (p : ℝ)⁻¹ ≤ ((1000000 / p + 1 : ℕ) : ℝ) / (1000000 : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [inv_eq_one_div, div_le_div_iff₀ hpR (by norm_num : (0 : ℝ) < 1000000)]
  have hnat : 1000000 < p * (1000000 / p + 1) := by
    have hdiv := Nat.div_add_mod 1000000 p
    have hmod := Nat.mod_lt 1000000 hp
    nlinarith
  have hreal : (1000000 : ℝ) < (p : ℝ) * ((1000000 / p + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

end OMA.Proof_OeisA53000_R1_H2_R3_H2_R1_H1_R1_H1

open Finset OMA.Proof_OeisA53000_R1_H2_R3_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_OeisA53000_conjecture_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro n hlo hhi
  let S := (Icc 2 n).filter (fun p => p.Prime ∧ n ^ 2 < p ^ 3)
  let T := (Icc 465 11000).filter (fun m => isCand m = true)
  have hsub : S ⊆ T := by
    intro p hp
    simp only [S, T, mem_filter, mem_Icc] at hp ⊢
    obtain ⟨⟨_, hpn⟩, hprime, hcube⟩ := hp
    have h465 : 465 ≤ p := by
      by_contra hlt
      have hle : p ≤ 464 := by omega
      have h1 : p ^ 3 ≤ 464 ^ 3 := Nat.pow_le_pow_left hle 3
      have h2 : 10001 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact ⟨⟨h465, by omega⟩, isCand_of_prime hprime h465⟩
  have hle1 : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ ∑ m ∈ T, (m : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
  have hle2 : (∑ m ∈ T, (m : ℝ)⁻¹) ≤
      ∑ m ∈ Icc 465 11000, (if isCand m then ((1000000 / m + 1 : ℕ) : ℝ) / 1000000 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_pos : 0 < m := by have := (mem_Icc.mp hm).1; omega
    by_cases hc : isCand m = true
    · simp only [hc, ↓reduceIte]
      exact inv_le_scaled m hm_pos
    · simp [hc]
  have hsum_eq :
      (∑ m ∈ Icc 465 11000, (if isCand m then ((1000000 / m + 1 : ℕ) : ℝ) / 1000000 else 0)) =
      ((∑ i ∈ Finset.range 10536, (if isCand (465 + i) then 1000000 / (465 + i) + 1 else 0) : ℕ) : ℝ) / 1000000 := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_nbij (fun m => m - 465) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
      refine ⟨465 + i, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      have hadd : 465 + (m - 465) = m := by omega
      rw [hadd]
      by_cases hc : isCand m = true
      · simp [hc]
      · simp [hc]
  have hbound :
      ((∑ i ∈ Finset.range 10536, (if isCand (465 + i) then 1000000 / (465 + i) + 1 else 0) : ℕ) : ℝ) / 1000000 ≤
      (5 : ℝ) / 12 := by
    have hnat : 12 * ∑ i ∈ Finset.range 10536, (if isCand (465 + i) then 1000000 / (465 + i) + 1 else 0) ≤
        5 * 1000000 := by
      have hspec := upperSumAux_spec 465 10536 0
      rw [Nat.zero_add] at hspec
      rw [← hspec]
      exact upperSum_bound
    have hreal : (12 : ℝ) *
        ((∑ i ∈ Finset.range 10536, (if isCand (465 + i) then 1000000 / (465 + i) + 1 else 0) : ℕ) : ℝ) ≤
        5 * 1000000 := by
      exact_mod_cast hnat
    linarith
  linarith
