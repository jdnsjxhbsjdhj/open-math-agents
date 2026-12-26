import OMAReductions.R_oeis_a036229_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a036229_R1_H2_R1.H1 := by
  intro n q hn hlen hdig
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    simp at hlen
    omega
  have hcons : Nat.digits 10 (10 * q + 1) = 1 :: Nat.digits 10 q := by
    rw [Nat.add_comm]
    exact Nat.digits_add 10 (by decide : 1 < 10) 1 q (by decide : 1 < 10) (Or.inr hq0)
  rw [hcons]
  refine ⟨by simp [hlen]; omega, ?_⟩
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hmem
  · exact Or.inl rfl
  · exact hdig d hmem
