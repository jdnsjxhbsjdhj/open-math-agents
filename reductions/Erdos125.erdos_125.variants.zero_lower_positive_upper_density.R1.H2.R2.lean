import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1

namespace OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2

open Nat Pointwise Filter

/-- Each of the k positions independently admits zero or one. -/
def H1 : Prop :=
  let block := fun b k : ℕ =>
    (Finset.range (b ^ k)).filter fun x => (digits b x).toFinset ⊆ {0, 1}
  ∀ b k : ℕ, 2 ≤ b → (block b k).card = 2 ^ k

/-- At arbitrarily large comparable scales, bound the number of equal-sum
quadruples by a constant times the random collision benchmark. -/
def H2 : Prop :=
  let block := fun b k : ℕ =>
    (Finset.range (b ^ k)).filter fun x => (digits b x).toFinset ⊆ {0, 1}
  ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ m n : ℕ, N ≤ n ∧
    3 ^ m ≤ 4 ^ n ∧ 4 ^ n < 3 ^ (m + 1) ∧
    Finset.addEnergy (block 3 m) (block 4 n) ≤ C * 4 ^ m

theorem main : H1 → H2 →
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1.H2 := by
  let block := fun b k : ℕ =>
    (Finset.range (b ^ k)).filter fun x => (digits b x).toFinset ⊆ {0, 1}
  rintro h ⟨C, hc, scales⟩
  let S := fun b : ℕ => {x : ℕ | (digits b x).toFinset ⊆ {0, 1}}
  change 0 < limsup (fun t : ℕ => (S 3 + S 4).partialDensity Set.univ t) atTop
  refine lt_of_lt_of_le (show (0 : ℝ) < 1 / (2 * C) by positivity) ?_
  refine le_limsup_of_frequently_le ?_ ⟨1, eventually_map.mpr (Eventually.of_forall fun t =>
    Set.partialDensity_le_one (S 3 + S 4) Set.univ t)⟩
  rw [frequently_atTop]
  intro N
  obtain ⟨m, n, hn, hmn, _, he⟩ := scales N
  have hp : n < 4 ^ n := Nat.lt_pow_self (by decide)
  refine ⟨2 * 4 ^ n, by omega, ?_⟩
  let U := block 3 m + block 4 n
  have e := Finset.le_card_add_mul_addEnergy (block 3 m) (block 4 n)
  rw [h 3 m (by decide), h 4 n (by decide), pow_right_comm 2 m 2,
    pow_right_comm 2 n 2] at e
  have size : 4 ^ n ≤ U.card * C := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 ^ m by positivity)
    calc
      _ ≤ U.card * (C * 4 ^ m) := e.trans (Nat.mul_le_mul_left _ he)
      _ = _ := by ring
  have sub : (↑U : Set ℕ) ⊆ (S 3 + S 4) ∩ Set.Iio (2 * 4 ^ n) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (show z ∈ U from hz)
    simp only [block, Finset.mem_filter, Finset.mem_range] at hx hy
    exact ⟨Set.add_mem_add hx.2 hy.2, show x + y < 2 * 4 ^ n by omega⟩
  have count := size.trans (Nat.mul_le_mul_right C (show U.card ≤
      ((S 3 + S 4) ∩ Set.Iio (2 * 4 ^ n)).ncard by
    simpa using Set.ncard_le_ncard sub (Set.finite_Iio _ |>.subset Set.inter_subset_right)))
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  nlinarith

end OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R2
