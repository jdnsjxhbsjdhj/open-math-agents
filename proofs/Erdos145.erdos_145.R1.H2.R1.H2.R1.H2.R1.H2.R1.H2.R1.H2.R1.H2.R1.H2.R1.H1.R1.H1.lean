import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-
Counting points `v + j` (`0 < j < L`) divisible by `d ^ 2` with `d > L / 8` when
`65536 * v ≤ L ^ 3` and `256 ≤ L`:
Since `8 * d > L` and `128 * (L / 64) ≥ L`, we have `65536 * ((L / 64) * d ^ 2) ≥ 8 * L ^ 3`,
while `65536 * (v + L) ≤ 2 * L ^ 3`, so `v + j = q * d ^ 2` forces `1 ≤ q < L / 64`.
Each fixed `q ≥ 1` contributes at most `4` values of `d > L / 8` in `(v, v + L)`, giving
`8 * card ≤ 32 * (L / 64) ≤ L`.
-/

namespace OMA.Erdos145LowHeight

open Finset
open scoped Classical

private lemma card_fiber_le_four (v L q : ℕ) (hq : 1 ≤ q) :
    ((Ioo 0 L).filter fun j => ∃ d, L / 8 < d ∧ v + j = q * (d * d)).card ≤ 4 := by
  set F := (Ioo 0 L).filter fun j => ∃ d, L / 8 < d ∧ v + j = q * (d * d)
  by_cases hne : F.Nonempty
  · have hex : ∃ d, L / 8 < d ∧ ∃ j ∈ F, v + j = q * (d * d) := by
      obtain ⟨j, hj⟩ := hne
      obtain ⟨_, d, hd, hEq⟩ := mem_filter.mp hj
      exact ⟨d, hd, j, hj, hEq⟩
    let d0 := Nat.find hex
    have hd0 : L / 8 < d0 ∧ ∃ j ∈ F, v + j = q * (d0 * d0) := Nat.find_spec hex
    obtain ⟨j0, hj0F, hj0Eq⟩ := hd0.2
    have hj0L : 0 < j0 ∧ j0 < L := mem_Ioo.mp (mem_filter.mp hj0F).1
    have hsub : F ⊆ (Ico d0 (d0 + 4)).image (fun d => q * (d * d) - v) := by
      intro j hj
      have hjL : 0 < j ∧ j < L := mem_Ioo.mp (mem_filter.mp hj).1
      obtain ⟨d, hd, hEq⟩ := (mem_filter.mp hj).2
      have hd_ge : d0 ≤ d := Nat.find_min' hex ⟨hd, j, hj, hEq⟩
      have hd_lt : d < d0 + 4 := by
        by_contra hge
        have h4 : d0 + 4 ≤ d := by omega
        have h8 : L < 8 * d0 := by omega
        have hsq : (d0 + 4) * (d0 + 4) ≤ d * d := Nat.mul_le_mul h4 h4
        have hmul : q * ((d0 + 4) * (d0 + 4)) ≤ q * (d * d) := Nat.mul_le_mul_left q hsq
        have hgap : q * (d0 * d0) + (8 * d0 + 16) ≤ q * ((d0 + 4) * (d0 + 4)) := by nlinarith
        omega
      refine mem_image.mpr ⟨d, mem_Ico.mpr ⟨hd_ge, hd_lt⟩, ?_⟩
      omega
    calc
      F.card ≤ ((Ico d0 (d0 + 4)).image (fun d => q * (d * d) - v)).card := card_le_card hsub
      _ ≤ (Ico d0 (d0 + 4)).card := card_image_le
      _ = 4 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end OMA.Erdos145LowHeight

open Finset in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨256, ?_⟩
  intro L hL v hv
  let S := (Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j
  let F : ℕ → Finset ℕ := fun q =>
    (Ioo 0 L).filter fun j => ∃ d, L / 8 < d ∧ v + j = q * (d * d)
  have hsub : S ⊆ (Ico 1 (L / 64)).biUnion F := by
    intro j hj
    obtain ⟨hjIoo, d, hdIoc, hdvd⟩ := mem_filter.mp hj
    have hjL : 0 < j ∧ j < L := mem_Ioo.mp hjIoo
    have hd_gt : L / 8 < d := (mem_Ioc.mp hdIoc).1
    obtain ⟨q, hqEq⟩ := hdvd
    have hqEq' : v + j = q * (d * d) := by rw [hqEq, mul_comm]
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, zero_mul] at hqEq'
      omega
    have hq_lt : q < L / 64 := by
      have h8d : L < 8 * d := by omega
      have h64d2 : L ^ 2 ≤ 64 * (d * d) := by nlinarith
      have h128 : L ≤ 128 * (L / 64) := by omega
      have hcube : L ^ 3 ≤ 8192 * ((L / 64) * (d * d)) := by
        calc
          L ^ 3 = L * L ^ 2 := by ring
          _ ≤ (128 * (L / 64)) * (64 * (d * d)) := Nat.mul_le_mul h128 h64d2
          _ = 8192 * ((L / 64) * (d * d)) := by ring
      have hLcube : 65536 * L ≤ L ^ 3 := by
        have hsq : 65536 ≤ L ^ 2 := by nlinarith
        calc
          65536 * L ≤ L ^ 2 * L := Nat.mul_le_mul_right L hsq
          _ = L ^ 3 := by ring
      have hlt : q * (d * d) < (L / 64) * (d * d) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right hlt
    exact mem_biUnion.mpr ⟨q, mem_Ico.mpr ⟨hq_pos, hq_lt⟩, mem_filter.mpr ⟨hjIoo, d, hd_gt, hqEq'⟩⟩
  have hcard : S.card ≤ (L / 64) * 4 := by
    calc
      S.card ≤ ((Ico 1 (L / 64)).biUnion F).card := card_le_card hsub
      _ ≤ ∑ q ∈ Ico 1 (L / 64), (F q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ Ico 1 (L / 64), 4 :=
        sum_le_sum fun q hq => OMA.Erdos145LowHeight.card_fiber_le_four v L q (mem_Ico.mp hq).1
      _ = (Ico 1 (L / 64)).card * 4 := by simp
      _ ≤ (L / 64) * 4 := Nat.mul_le_mul_right 4 (by simp only [Nat.card_Ico]; exact Nat.sub_le _ 1)
  change 8 * S.card ≤ L
  omega
