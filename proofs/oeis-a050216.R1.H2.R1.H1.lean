import OMAReductions.R_oeis_a050216_R1_H2_R1
import Mathlib

open OMA.S_oeis_a050216

theorem OMA.solution : OMA.R_oeis_a050216_R1_H2_R1.H1 := by
  rintro n hn1 ⟨q₁, q₂, q₃, q₄, h12, h23, h34, hp1, hp2, hp3, hp4, hlo, hhi⟩
  unfold a
  rw [if_neg (by omega : n ≠ 0)]
  let S : Set ℕ := {q : ℕ | q.Prime ∧ pr n ^ 2 < q ∧ q < pr (n + 1) ^ 2}
  have hS_fin : S.Finite :=
    (Set.finite_lt_nat (pr (n + 1) ^ 2)).subset (fun q hq => hq.2.2)
  let F : Finset ℕ := {q₁, q₂, q₃, q₄}
  have hFS : (F : Set ℕ) ⊆ S := by
    intro q hq
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨hp1, hlo, by omega⟩
    · exact ⟨hp2, by omega, by omega⟩
    · exact ⟨hp3, by omega, by omega⟩
    · exact ⟨hp4, by omega, hhi⟩
  have hcard : F.card = 4 := by
    simp only [F]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_singleton]
  have hle : F.card ≤ S.ncard := by
    rw [← Set.ncard_coe_finset F]
    exact Set.ncard_le_ncard hFS hS_fin
  exact hcard ▸ hle
