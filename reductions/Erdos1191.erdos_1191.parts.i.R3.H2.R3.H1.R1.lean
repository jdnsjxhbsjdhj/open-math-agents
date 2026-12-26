import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3_H1_R1

open Set

/-- Diagonal compactness for binary sequences. Each initial segment of the
limit occurs arbitrarily far out in the original sequence. -/
def H1 : Prop :=
  ∀ F : ℕ → Finset ℕ, ∃ A : Set ℕ, ∀ n : ℕ, ∃ k ≥ n,
    ∀ x ≤ n, x ∈ A ↔ x ∈ F k

/-- Open local growth problem. If the normalised count is frequently low,
some such dip has at most as many new points in the next four octaves
as there were in the entire prefix. -/
def H2 : Prop :=
  ∀ (a : ℕ) (A : Set ℕ), IsSidon A →
    (∀ N : ℕ, ∃ j ≥ N, a * (A ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 512 * 2 ^ j) →
    ∀ N : ℕ, ∃ j ≥ N, a * (A ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 512 * 2 ^ j ∧
      (A ∩ Ioc (2 ^ j) (2 ^ (j + 4))).ncard ≤ (A ∩ Icc 1 (2 ^ j)).ncard

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3.H1 := by
  classical
  intro compact growth a att J
  by_contra! bad
  choose F hsub hsid hbad using fun k : ℕ => bad (J + k) (by omega)
  obtain ⟨A, hA⟩ := compact F
  have sid : IsSidon A := by
    intro x hx y hy z hz w hw he
    obtain ⟨k, _, hk⟩ := hA (x + y + z + w)
    exact hsid k x ((hk x (by omega)).mp hx) y ((hk y (by omega)).mp hy)
      z ((hk z (by omega)).mp hz) w ((hk w (by omega)).mp hw) he
  have dips : ∀ N : ℕ, ∃ j ≥ N,
      a * (A ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 512 * 2 ^ j := by
    intro N
    obtain ⟨K, _, hK⟩ := att N
    have hf : (A ∩ Icc 1 (2 ^ K)).Finite :=
      (finite_Icc _ _).subset inter_subset_right
    obtain ⟨j, hj, hc⟩ := hK hf.toFinset (by rw [hf.coe_toFinset]; exact inter_subset_right)
      (by rw [hf.coe_toFinset]; exact sid.subset inter_subset_left)
    obtain ⟨hn, hu⟩ := Finset.mem_Icc.mp hj
    have hp : (2 : ℕ) ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hu
    rw [hf.coe_toFinset, inter_assoc, inter_eq_right.mpr (Icc_subset_Icc_right hp)] at hc
    exact ⟨j, hn, hc⟩
  obtain ⟨j, hj, low, shell⟩ := growth a A sid dips (J + 4)
  obtain ⟨k, hk, agree⟩ := hA (2 ^ (j + 4))
  have ht : j + 4 < 2 ^ (j + 4) := Nat.lt_two_pow_self
  have high := hbad k (j + 4) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have eq : (F k : Set ℕ) ∩ Icc 1 (2 ^ (j + 4)) = A ∩ Icc 1 (2 ^ (j + 4)) := by
    ext x
    exact ⟨fun h => ⟨(agree x h.2.2).mpr h.1, h.2⟩,
      fun h => ⟨(agree x h.2.2).mp h.1, h.2⟩⟩
  rw [eq] at high
  have bound : (A ∩ Icc 1 (2 ^ (j + 4))).ncard ≤ 2 * (A ∩ Icc 1 (2 ^ j)).ncard := by
    have sub : A ∩ Icc 1 (2 ^ (j + 4)) ⊆
        (A ∩ Icc 1 (2 ^ j)) ∪ (A ∩ Ioc (2 ^ j) (2 ^ (j + 4))) := by
      rintro x ⟨hx, hl, hu⟩
      exact (le_or_gt x (2 ^ j)).imp (fun h => ⟨hx, hl, h⟩) (fun h => ⟨hx, h, hu⟩)
    have fin := ((finite_Icc 1 (2 ^ j)).inter_of_right A).union
      ((finite_Ioc (2 ^ j) (2 ^ (j + 4))).inter_of_right A)
    exact (ncard_le_ncard sub fin).trans ((ncard_union_le _ _).trans (by omega))
  apply (not_le.mpr high)
  calc
    _ ≤ (2 * a) * (2 * (A ∩ Icc 1 (2 ^ j)).ncard) ^ 2 * (2 * j) := by
      have : j + 4 ≤ 2 * j := by omega
      gcongr
    _ = 16 * (a * (A ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j) := by ring
    _ ≤ 16 * (512 * 2 ^ j) := Nat.mul_le_mul_left _ low
    _ = _ := by rw [pow_add]; ring

end OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R3_H1_R1
