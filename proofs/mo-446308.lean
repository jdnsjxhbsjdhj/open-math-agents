import OMAStatements.S_mo_446308
import Mathlib

open OMA.S_mo_446308

theorem OMA.solution : type_of% @OMA.S_mo_446308.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Parabolic scaling exponent of mixed L^{q, r} norms
    intro n q r lam hlam
    refine ⟨?_, fun hcrit => by rw [show 2 - (n / q + 2 / r) = 0 by linarith, Real.rpow_zero]⟩
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 1; ring
  · -- (2) Aronson-Serrin exponent equivalence
    intro n q r hn hq hr
    constructor
    · intro h
      have h1 : n / q < 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hr]
      have h2 : 2 / r < 1 := by linarith [div_pos hn hq]
      exact ⟨(div_lt_one hq).mp h1, (div_lt_one hr).mp h2, by linarith⟩
    · rintro ⟨_, _, h⟩; linarith
  · -- (3) Young's inequality, Delta_2 doubling, and exact Legendre-Fenchel attainment
    intro p q a b hp hpq ha hb
    have hq : 1 < q := by
      have hp_pos : 0 < p := by linarith
      have hq_inv : 1 / q = 1 - 1 / p := by linarith
      have h1 : 0 < 1 - 1 / p := by
        have : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
        linarith
      have hq_pos : 0 < q := by
        by_contra hle; push Not at hle
        have : 1 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
        linarith
      have h2 : 1 / q < 1 := by linarith [div_pos one_pos hp_pos]
      exact (div_lt_one hq_pos).mp h2
    have hconj : p.HolderConjugate q := by
      refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
      simpa [one_div] using hpq
    refine ⟨?_, ?_, ?_⟩
    · have hy := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := 1 / q)
        (p₁ := a ^ p) (p₂ := b ^ q)
        (by positivity) (by positivity) (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb q) hpq
      have hl : (a ^ p) ^ (1 / p) * (b ^ q) ^ (1 / q) = a * b := by
        rw [← Real.rpow_mul ha, ← Real.rpow_mul hb,
            mul_one_div_cancel (by linarith : p ≠ 0),
            mul_one_div_cancel (by linarith : q ≠ 0),
            Real.rpow_one, Real.rpow_one]
      rw [hl] at hy
      unfold nPower
      have hr : 1 / p * a ^ p + 1 / q * b ^ q = a ^ p / p + b ^ q / q := by ring
      linarith
    · unfold nPower
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha]; ring
    · unfold nPower
      have hq_eq : q = p / (p - 1) := by
        have hp0 : p ≠ 0 := by linarith
        have hq0 : q ≠ 0 := by linarith
        have hp1 : p - 1 ≠ 0 := by linarith
        field_simp [hp0, hq0, hp1] at hpq ⊢; linarith
      have hmul : (p - 1) * q = p := by rw [hq_eq]; field_simp [(by linarith : p - 1 ≠ 0)]
      have hpow1 : a * a ^ (p - 1) = a ^ p := by
        by_cases ha0 : a = 0
        · subst ha0; rw [zero_mul, Real.zero_rpow (by linarith : p ≠ 0)]
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          conv_lhs => arg 1; rw [← Real.rpow_one a]
          rw [← Real.rpow_add hap]; congr 1; ring
      have hpow2 : (a ^ (p - 1)) ^ q = a ^ p := by
        rw [← Real.rpow_mul ha, hmul]
      rw [hpow1, hpow2]
      have : 1 - 1 / q = 1 / p := by linarith
      calc a ^ p - a ^ p / q = a ^ p * (1 - 1 / q) := by ring
        _ = a ^ p * (1 / p) := by rw [this]
        _ = a ^ p / p := by ring
  · -- (4) 1D p-Laplacian flux coercivity and monotonicity (p >= 2)
    intro p a b hp
    have hcoer : |a| ^ (p - 2) * a * a = |a| ^ p := by
      have haa : a * a = |a| ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; ring
      rw [mul_assoc, haa]
      by_cases ha0 : a = 0
      · subst ha0; simp [Real.zero_rpow (by linarith : p ≠ 0)]
      · have hap : 0 < |a| := abs_pos.mpr ha0
        rw [← Real.rpow_add hap]; congr 1; ring
    have hmono_fn : Monotone fun x : ℝ => |x| ^ (p - 2) * x := fun x y hxy => by
      have hpos_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ^ (p - 2) * u ≤ v ^ (p - 2) * v :=
        fun u v hu huv => by
          have hp2 : 0 ≤ p - 2 := by linarith
          exact mul_le_mul (Real.rpow_le_rpow hu huv hp2) huv hu (Real.rpow_nonneg (hu.trans huv) _)
      by_cases hx : 0 ≤ x
      · have hy : 0 ≤ y := hx.trans hxy
        dsimp only; rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact hpos_mono x y hx hxy
      · push Not at hx
        by_cases hy : 0 ≤ y
        · dsimp only
          have h1 : |x| ^ (p - 2) * x ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx.le
          have h2 : 0 ≤ |y| ^ (p - 2) * y :=
            mul_nonneg (Real.rpow_nonneg (abs_nonneg y) _) hy
          exact h1.trans h2
        · push Not at hy
          dsimp only; rw [abs_of_neg hx, abs_of_neg hy]
          have := hpos_mono (-y) (-x) (by linarith) (by linarith)
          linarith
    have hmono : 0 ≤ (|a| ^ (p - 2) * a - |b| ^ (p - 2) * b) * (a - b) := by
      by_cases hab : b ≤ a
      · exact mul_nonneg (sub_nonneg.mpr (hmono_fn hab)) (sub_nonneg.mpr hab)
      · push Not at hab
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono_fn hab.le)) (sub_nonpos.mpr hab.le)
    exact ⟨hcoer, hmono⟩
