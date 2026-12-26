import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2_H2_R1

open Finset EuclideanGeometry Erdos661

/-- Trimming either colour cannot introduce new distances. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A B : Finset ℝ²), n ≤ #A → n ≤ #B → Disjoint A B →
    minimalCrossDistances ℝ² n ≤ #(crossDistanceSet A B)

theorem trimming : H1 := by
  intro n A B ha hb hd
  obtain ⟨S, hs, hsn⟩ := exists_subset_card_eq ha
  obtain ⟨T, ht, htn⟩ := exists_subset_card_eq hb
  have h : minimalCrossDistances ℝ² n ≤ #(crossDistanceSet S T) :=
    Nat.sInf_le ⟨S, T, hsn, htn, hd.mono hs ht, rfl⟩
  refine h.trans (card_le_card ?_)
  exact image_subset_image (product_subset_product hs ht)

/-- Dyadic constructions beating the square grid by any fixed factor.
Squaring eliminates the square root of the logarithm. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∃ A B : Finset ℝ²,
    #A = 2 ^ k ∧ #B = 2 ^ k ∧ Disjoint A B ∧
    L * k * (#(crossDistanceSet A B)) ^ 2 ≤ (2 ^ k) ^ 2

/-- The sharp distinct-distance lower bound restricted to powers of two. -/
def H3 : Prop :=
  ∃ C K : ℕ, ∀ k ≥ K, ∀ P : Finset ℝ², #P = 2 ^ k →
    (2 ^ k) ^ 2 ≤ C * k * (distinctDistances P) ^ 2

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2.H2 := by
  intro trim build lower M
  obtain ⟨C, J, low⟩ := lower
  obtain ⟨K, up⟩ := build ((C + 1) * M ^ 2)
  refine ⟨2 ^ (max J K), ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (max J K) := by positivity
    omega
  let k := Nat.log 2 n + 1
  have hk : max J K ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) hn0).2 hn
  have hnk : n ≤ 2 ^ k := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hkn : 2 ^ k ≤ 2 * n := by
    unfold k
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn0)
  obtain ⟨A, B, ha, hb, hd, hu⟩ := up k (by unfold k; omega)
  have hc := trim n A B (ha.symm ▸ hnk) (hb.symm ▸ hnk) hd
  obtain ⟨P, hp⟩ := Infinite.exists_subset_card_eq ℝ² (2 * n)
  obtain ⟨Q, hq, he⟩ := Nat.sInf_mem (s := {m | ∃ S : Finset ℝ²,
    #S = 2 * n ∧ distinctDistances S = m}) ⟨_, P, hp, rfl⟩
  change distinctDistances Q = minimalDistinctDistances ℝ² (2 * n) at he
  obtain ⟨S, hs, hsk⟩ := exists_subset_card_eq (show 2 ^ k ≤ #Q by omega)
  have hsub : distinctDistances S ≤ distinctDistances Q := by
    apply card_le_card
    apply image_subset_image
    intro p h
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨hs hx, hs hy, hne⟩
  rw [← he]
  have hsq : (M * minimalCrossDistances ℝ² n) ^ 2 ≤ (distinctDistances Q) ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (C + 1) * k by unfold k; positivity)
    calc
      _ = (C + 1) * M ^ 2 * k * (minimalCrossDistances ℝ² n) ^ 2 := by ring
      _ ≤ (C + 1) * M ^ 2 * k * (#(crossDistanceSet A B)) ^ 2 := by gcongr
      _ ≤ (2 ^ k) ^ 2 := hu
      _ ≤ C * k * (distinctDistances S) ^ 2 := low k (by unfold k; omega) S hsk
      _ ≤ _ := by gcongr <;> omega
  nlinarith

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2_H2_R1
