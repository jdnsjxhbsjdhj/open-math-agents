import OMAStatements.S_mo_211585
import Mathlib

open OMA.S_mo_211585

theorem OMA.solution : type_of% @OMA.S_mo_211585.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Paraboloid quadratic Taylor identity and cap thickness
    intro m ξ c δ hδ
    have htaylor : paraboloid m ξ - paraboloid m c - 2 * (∑ i : Fin m, c i * (ξ i - c i)) =
        ∑ i : Fin m, (ξ i - c i) ^ 2 := by
      unfold paraboloid
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    refine ⟨htaylor, fun hcap => ?_⟩
    rw [htaylor]
    refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _, ?_⟩
    calc ∑ i : Fin m, (ξ i - c i) ^ 2
        ≤ ∑ _i : Fin m, (δ / 4) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : |ξ i - c i| ^ 2 ≤ (Real.sqrt δ / 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hcap i) 2
          rw [sq_abs, div_pow, Real.sq_sqrt hδ] at h1
          linarith
      _ = (m : ℝ) * δ / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · -- (2) Dual tube O(1) phase bound
    intro m ξ c x xn η δ hδ hx hxn hξ hη
    have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have h1 : |∑ i : Fin m, x i * (ξ i - c i)| ≤ (m : ℝ) / 2 := by
      calc |∑ i : Fin m, x i * (ξ i - c i)|
          ≤ ∑ i : Fin m, |x i * (ξ i - c i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin m, |x i| * |ξ i - c i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ _i : Fin m, (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := mul_le_mul (hx i) (hξ i) (abs_nonneg _) (by positivity)
            calc |x i| * |ξ i - c i| ≤ (Real.sqrt δ)⁻¹ * (Real.sqrt δ / 2) := this
              _ = 1 / 2 := by field_simp [hsδ.ne']
        _ = (m : ℝ) / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : |xn * η| ≤ 2 := by
      rw [abs_mul]
      calc |xn| * |η| ≤ δ⁻¹ * (2 * δ) := mul_le_mul hxn hη (abs_nonneg _) (by positivity)
        _ = 2 := by field_simp [hδ.ne']
    exact (abs_add_le _ _).trans (by linarith)
  · -- (3) Ball weight domination 1 <= 2^{10n} (1 + d/R)^{-10n}
    intro n R d hR hd hdR
    have hpos : 0 < 1 + d / R := by positivity
    have hle2 : 1 + d / R ≤ 2 := by
      have : d / R ≤ 1 := (div_le_one hR).mpr hdR
      linarith
    have hpow_le : (1 + d / R) ^ (10 * n) ≤ (2 : ℝ) ^ (10 * n) :=
      pow_le_pow_left₀ hpos.le hle2 (10 * n)
    have hpow_pos : 0 < (1 + d / R) ^ (10 * n) := pow_pos hpos (10 * n)
    have hz : (1 + d / R) ^ (-(10 * (n : ℤ))) = ((1 + d / R) ^ (10 * n))⁻¹ := by
      rw [show -(10 * (n : ℤ)) = -((10 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [hz, ← div_eq_mul_inv]
    exact (one_le_div hpow_pos).mpr hpow_le
  · -- (4) Trivial l^2 decoupling bound via Cauchy-Schwarz
    intro M f
    calc ‖∑ j : Fin M, f j‖ ^ 2
        ≤ (∑ j : Fin M, ‖f j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ j : Fin M, (1 : ℝ) * ‖f j‖) ^ 2 := by simp
      _ ≤ (∑ _j : Fin M, (1 : ℝ) ^ 2) * (∑ j : Fin M, ‖f j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun j => ‖f j‖)
      _ = (M : ℝ) * ∑ j : Fin M, ‖f j‖ ^ 2 := by simp
