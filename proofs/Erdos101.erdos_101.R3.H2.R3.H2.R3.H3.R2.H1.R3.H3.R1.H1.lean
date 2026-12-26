import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1
import Mathlib

/-! Double counting: the incidences between `A` and `B'` number `4 |A|`, so some point of `B'`
lies in at least `4 |A| / |B'|` of the sets `W u`; combined with `|B'|^2 ≤ C n` and
`12 n ≤ c |A|` this gives the bound. -/

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := by
  intro A B' W c C n hn hW hB hA
  classical
  have hsum : ∑ a ∈ B', (A.filter (fun u => a ∈ W u)).card = 4 * A.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    have h : ∀ u ∈ A, (∑ a ∈ B', if a ∈ W u then 1 else 0) = 4 := by
      intro u hu
      rw [← card_filter]
      have : B'.filter (fun a => a ∈ W u) = W u := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(hW u hu).1 h, h⟩⟩
      rw [this, (hW u hu).2]
    rw [sum_congr rfl h]
    simp [mul_comm]
  have hApos : 0 < A.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hA
    omega
  obtain ⟨u, hu⟩ := card_pos.mp hApos
  have hBne : B'.Nonempty := by
    apply card_pos.mp
    have := card_le_card (hW u hu).1
    rw [(hW u hu).2] at this
    omega
  obtain ⟨a, ha, hmax⟩ := exists_max_image B'
    (fun a => (A.filter (fun u => a ∈ W u)).card) hBne
  refine ⟨a, ha, ?_⟩
  set s := (A.filter (fun u => a ∈ W u)).card
  have hale : 4 * A.card ≤ B'.card * s := by
    rw [← hsum]
    simpa using sum_le_sum hmax
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * (2304 * n) = 16 * (12 * n) ^ 2 := by ring
    _ ≤ 16 * (c * A.card) ^ 2 := by gcongr
    _ = c ^ 2 * (4 * A.card) ^ 2 := by ring
    _ ≤ c ^ 2 * (B'.card * s) ^ 2 := by gcongr
    _ = c ^ 2 * B'.card ^ 2 * s ^ 2 := by ring
    _ ≤ c ^ 2 * (C * n) * s ^ 2 := by gcongr
    _ = n * (c ^ 2 * C * s ^ 2) := by ring
