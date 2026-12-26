import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

open scoped BigOperators

private lemma dirichlet_double_count (f : ℕ → ℝ) (Y : ℕ) :
    (∑ k ∈ Finset.Icc 1 Y, f k * ((Y / k : ℕ) : ℝ)) =
      ∑ n ∈ Finset.Icc 1 Y, ∑ d ∈ n.divisors, f d := by
  have hlhs :
      (∑ k ∈ Finset.Icc 1 Y, f k * ((Y / k : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 Y, ∑ _q ∈ Finset.Icc 1 (Y / k), f k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm, Nat.add_sub_cancel]
  rw [hlhs,
    Finset.sum_sigma' (Finset.Icc 1 Y) (fun k => Finset.Icc 1 (Y / k)) (fun k _ => f k),
    Finset.sum_sigma' (Finset.Icc 1 Y) (fun n => n.divisors) (fun _ d => f d)]
  refine Finset.sum_nbij'
    (fun x : Σ _ : ℕ, ℕ => (⟨x.1 * x.2, x.1⟩ : Σ _ : ℕ, ℕ))
    (fun y : Σ _ : ℕ, ℕ => (⟨y.2, y.1 / y.2⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨hk1, hkY⟩, ⟨hq1, hqY⟩⟩
    have hmul_pos : 1 ≤ x.1 * x.2 := Nat.mul_pos (by omega) (by omega)
    have hmul_le : x.1 * x.2 ≤ Y := by
      calc x.1 * x.2 ≤ x.1 * (Y / x.1) := Nat.mul_le_mul_left x.1 hqY
        _ ≤ Y := Nat.mul_div_le Y x.1
    exact ⟨⟨hmul_pos, hmul_le⟩, dvd_mul_right x.1 x.2, by omega⟩
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy ⊢
    rcases hy with ⟨⟨hn1, hnY⟩, ⟨hdvd, hn0⟩⟩
    have hd_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hd_le_n : y.2 ≤ y.1 := Nat.le_of_dvd (by omega) hdvd
    have hq_pos : 1 ≤ y.1 / y.2 := Nat.div_pos hd_le_n hd_pos
    have hq_le : y.1 / y.2 ≤ Y / y.2 := Nat.div_le_div_right hnY
    exact ⟨⟨hd_pos, le_trans hd_le_n hnY⟩, ⟨hq_pos, hq_le⟩⟩
  · rintro ⟨k, q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    have hk_pos : 0 < k := by omega
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
    exact Nat.mul_div_cancel_left q hk_pos
  · rintro ⟨n, d⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy
    rcases hy with ⟨_, ⟨hdvd, _⟩⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
    exact Nat.mul_div_cancel' hdvd
  · intro _ _
    rfl

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro f Y _
  exact OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.dirichlet_double_count f Y
