import OMAReductions.R_Erdos420_erdos_420_parts_ii_R1

namespace OMA.R_Erdos420_erdos_420_parts_ii_R1_H1_R1

open Finset Filter

private def Admissible (b : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ j ∈ b, ¬ p ∣ a + j

private def ModulusOK (b : Finset ℕ) (X M a : ℕ) : Prop :=
  0 < M ∧ a < M ∧ Squarefree M ∧ (M : ℝ) ≤ (X : ℝ) ^ (1 / 64 : ℝ) ∧
    (∀ q ∈ M.primeFactors, (q : ℝ) ≤ Real.log X / 2) ∧
    ∀ j ∈ b, (a + j).Coprime M

private def anchors (X M a : ℕ) : Finset ℕ :=
  (Icc X (2 * X)).filter (fun u ↦ u % M = a)

private noncomputable def roughAnchors (b : Finset ℕ) (ρ : ℝ) (X M a : ℕ) : Finset ℕ := by
  classical
  exact (anchors X M a).filter (fun u ↦
    ∀ j ∈ b, ∀ p ∈ (u + j).primeFactors, (X : ℝ) ^ ρ < (p : ℝ))

private noncomputable def goodAnchors (b : Finset ℕ) (ρ : ℝ) (m X M a : ℕ) : Finset ℕ :=
  (roughAnchors b ρ X M a).filter (fun u ↦ m ≤ (b.filter (fun j ↦ (u + j).Prime)).card)

private noncomputable def scale (b : Finset ℕ) (X M : ℕ) : ℝ :=
  (X : ℝ) / ((M : ℝ) * (1 + Real.log X) ^ b.card)


/-- Arbitrarily large admissible families, for instance multiples of k!
with multipliers from 1 through k. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ b : Finset ℕ, K ≤ b.card ∧ Admissible b ∧ ∀ j ∈ b, 0 < j

/-- A bounded sieve weight with a total mass upper bound and a lower
bound for each individual prime marginal. The constant C absorbs the
normalization of the weight on rough integers. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ K : ℕ, ∀ b : Finset ℕ, K ≤ b.card →
    Admissible b → (∀ j ∈ b, 0 < j) →
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ M a : ℕ,
      ModulusOK b X M a → ∃ w : ℕ → ℝ,
        (∀ u ∈ roughAnchors b ρ X M a, 0 ≤ w u ∧ w u ≤ C) ∧
        (∑ u ∈ roughAnchors b ρ X M a, w u) ≤ scale b X M ∧
        ∀ j ∈ b, ((m : ℝ) + 1) * scale b X M ≤
          (b.card : ℝ) * ∑ u ∈ roughAnchors b ρ X M a with (u + j).Prime, w u

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_ii_R1.H1 := by
  intro families sieve m hm
  obtain ⟨K, hK⟩ := sieve m hm
  obtain ⟨b, hb, had, hp⟩ := families (K + 1)
  have hb' : 0 < (b.card : ℝ) := by exact_mod_cast (show 0 < b.card by omega)
  obtain ⟨ρ, C, hr, hc, he⟩ := hK b (by omega) had hp
  refine ⟨b, had, hp, ρ, 1 / (b.card * C), hr, by positivity, ?_⟩
  filter_upwards [he] with X hX
  intro M a ha
  obtain ⟨w, hw, ht, hj⟩ := hX M a ha
  let s := roughAnchors b ρ X M a
  let N := fun u : ℕ ↦ (b.filter (fun j ↦ (u + j).Prime)).card
  let g := s.filter (fun u ↦ m ≤ N u)
  let T := scale b X M
  change 1 / ((b.card : ℝ) * C) * T ≤ (g.card : ℝ)
  have lower : ((m : ℝ) + 1) * T ≤ ∑ u ∈ s, (N u : ℝ) * w u := by
    apply le_of_mul_le_mul_left _ hb'
    calc
      _ = ∑ _j ∈ b, ((m : ℝ) + 1) * T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ b, (b.card : ℝ) * ∑ u ∈ s with (u + j).Prime, w u :=
        sum_le_sum hj
      _ = _ := by
        rw [← mul_sum]
        congr 1
        simp_rw [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
  have upper : (∑ u ∈ s, (N u : ℝ) * w u) ≤
      (m : ℝ) * T + (g.card : ℝ) * ((b.card : ℝ) * C) := by
    calc
      _ ≤ ∑ u ∈ s, ((m : ℝ) * w u + if m ≤ N u then (b.card : ℝ) * C else 0) := by
        apply sum_le_sum
        intro u hu
        obtain ⟨hu₀, huC⟩ := hw u hu
        split
        · apply le_add_of_nonneg_of_le (by positivity)
          exact mul_le_mul (by exact_mod_cast (show N u ≤ b.card from card_filter_le _ _))
            huC hu₀ (by positivity)
        · rw [add_zero]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N u ≤ m by omega)) hu₀
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

end OMA.R_Erdos420_erdos_420_parts_ii_R1_H1_R1
