import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1

namespace OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R2

open Finset Real
open scoped ArithmeticFunction.sigma Classical

/-- Large prime exponents have few possible configurations. This estimate is
independent of sigma. Each prime used costs at least B copies. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ B N : ℕ, 2 ≤ B ∧ ∀ n : ℕ, N ≤ n →
    ((n.divisors.filter fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ^ B ∣ a).card : ℝ) ≤
      (n : ℝ) ^ (1 / ((m : ℝ) * log (log (n : ℝ))))

/-- Uniform multiplicity on B-th-power-free inputs for each fixed B.
The height n allows all residual right hand sides up to n. -/
def H2 : Prop :=
  ∀ B : ℕ, 2 ≤ B → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ r : ℕ, 0 < r → r ≤ n →
    ((r.divisors.filter fun b => (∀ p : ℕ, p.Prime → ¬ p ^ B ∣ b) ∧
      b * σ 1 b = r).card : ℝ) ≤
      (n : ℝ) ^ (1 / ((m : ℝ) * log (log (n : ℝ))))

/-- Partition the prime powers in k at the exponent threshold B. -/
def H3 : Prop :=
  ∀ B k : ℕ, 2 ≤ B → 0 < k → ∃ a b : ℕ, k = a * b ∧ a.Coprime b ∧
    (∀ p : ℕ, p.Prime → p ∣ a → p ^ B ∣ a) ∧
    (∀ p : ℕ, p.Prime → ¬ p ^ B ∣ b)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1060_erdos_1060_parts_i_R1.H2 := by
  intro high low split m hm
  obtain ⟨B, N, hB, hh⟩ := high (2*m) (by omega)
  obtain ⟨M, hl⟩ := low B hB (2*m) (by omega)
  refine ⟨max 1 (max N M), ?_⟩
  intro n hn
  have hn' : 0 < n := by omega
  let A := n.divisors.filter fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ^ B ∣ a
  let R := fun a : ℕ => n / (a * σ 1 a)
  let F := fun r : ℕ => r.divisors.filter fun b =>
    (∀ p : ℕ, p.Prime → ¬ p ^ B ∣ b) ∧ b * σ 1 b = r
  let x := 1 / (((↑(2*m : ℕ) : ℝ)) * log (log (n : ℝ)))
  have cover : (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n) ⊆
      A.biUnion (fun a => (F (R a)).image (fun b => a*b)) := by
    intro k hk
    obtain ⟨hd, _, he⟩ := mem_filter.mp hk
    obtain ⟨a,b,rfl,hc,ha,hb⟩ := split B k hB (Nat.pos_of_mem_divisors hd)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      mul_mul_mul_comm] at he
    have hp : 0 < a * σ 1 a := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ he) hn'
    have hr : R a = b * σ 1 b := by
      unfold R
      exact Nat.div_eq_of_eq_mul_right hp he.symm
    refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_trans (dvd_mul_right a b) (Nat.mem_divisors.mp hd).1, hn'.ne'⟩, ha⟩,
      mem_image.mpr ⟨b, ?_, rfl⟩⟩
    have hne : b * σ 1 b ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at he
      omega
    rw [hr]
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hne⟩, hb, rfl⟩
  have bound (a : ℕ) : ((F (R a)).card : ℝ) ≤ (n : ℝ) ^ x := by
    by_cases hz : R a = 0
    · simp [hz, F, Real.rpow_nonneg]
    exact hl n (by omega) (R a) (Nat.pos_of_ne_zero hz) (Nat.div_le_self _ _)
  calc
    _ ≤ (↑(∑ a ∈ A, (F (R a)).card) : ℝ) := by
      exact_mod_cast (card_le_card cover).trans (card_biUnion_le.trans
        (sum_le_sum fun a _ => card_image_le))
    _ = ∑ a ∈ A, ((F (R a)).card : ℝ) := by simp
    _ ≤ ∑ _a ∈ A, (n : ℝ) ^ x := sum_le_sum fun a _ => bound a
    _ = (A.card : ℝ) * (n : ℝ) ^ x := by simp
    _ ≤ (n : ℝ) ^ x * (n : ℝ) ^ x :=
      mul_le_mul_of_nonneg_right (hh n (by omega)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
      congr 1
      unfold x
      push_cast
      rw [mul_assoc, div_mul_eq_div_div]
      ring

end OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R2
