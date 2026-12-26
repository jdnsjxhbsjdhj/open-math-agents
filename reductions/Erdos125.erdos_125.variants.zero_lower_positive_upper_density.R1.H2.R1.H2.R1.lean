import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1

namespace OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1_H2_R1

open scoped Pointwise Classical

/-- Uniqueness and size bounds for binary choices of digits in any base. -/
def H1 : Prop :=
  let block (b k : ℕ) : Finset ℕ :=
    (Finset.range k).powerset.image fun s => ∑ i ∈ s, b ^ i
  ∀ b k : ℕ, 2 ≤ b → (block b k).card = 2 ^ k ∧ block b k ⊆ Finset.range (b ^ k)

/-- At arbitrarily large scales the number of pairs of representations
of the same sum is within a constant factor of the uniform benchmark. -/
def H2 : Prop :=
  let block (b k : ℕ) : Finset ℕ :=
    (Finset.range k).powerset.image fun s => ∑ i ∈ s, b ^ i
  ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ, ∃ k l : ℕ, M ≤ 3 ^ k + 4 ^ l ∧
    (3 ^ k + 4 ^ l) * Finset.addEnergy (block 3 k) (block 4 l) ≤
      C * ((2 ^ k) ^ 2 * (2 ^ l) ^ 2)

theorem main :
    H1 → H2 →
      OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1.H2 := by
  intro hd he
  let block (b k : ℕ) : Finset ℕ :=
    (Finset.range k).powerset.image fun s => ∑ i ∈ s, b ^ i
  obtain ⟨C, hC, h⟩ := he
  refine ⟨C, hC, fun M => ?_⟩
  obtain ⟨k, l, hM, hE⟩ := h M
  obtain ⟨ha, hra⟩ := hd 3 k (by decide)
  obtain ⟨hb, hrb⟩ := hd 4 l (by decide)
  let N : ℕ := 3 ^ k + 4 ^ l
  refine ⟨N, hM, by change 0 < N; unfold N; positivity, ?_⟩
  let S := (Finset.range N).filter fun n =>
    ∃ s t : Finset ℕ, n = (∑ i ∈ s, (3 : ℕ) ^ i) + (∑ j ∈ t, (4 : ℕ) ^ j)
  have hsub : block 3 k + block 4 l ⊆ S := by
    intro n hn
    obtain ⟨a, hA, b, hB, rfl⟩ := Finset.mem_add.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.add_lt_add (Finset.mem_range.mp (hra hA)) (Finset.mem_range.mp (hrb hB))), ?_⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨s, t, rfl⟩
  have hcs := Finset.le_card_add_mul_addEnergy (block 3 k) (block 4 l)
  rw [ha, hb] at hcs
  let P : ℕ := (2 ^ k) ^ 2 * (2 ^ l) ^ 2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P by unfold P; positivity)
  calc
    N * P ≤ N * ((block 3 k + block 4 l).card * Finset.addEnergy (block 3 k) (block 4 l)) :=
      Nat.mul_le_mul_left N hcs
    _ = (block 3 k + block 4 l).card * (N * Finset.addEnergy (block 3 k) (block 4 l)) :=
      mul_left_comm _ _ _
    _ ≤ S.card * (C * P) := Nat.mul_le_mul (Finset.card_le_card hsub) hE
    _ = C * S.card * P := by ring

end OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1_H2_R1
