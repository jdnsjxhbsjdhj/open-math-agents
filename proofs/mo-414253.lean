import OMAStatements.S_mo_414253

open OMA.S_mo_414253

namespace OMA.P_mo_414253

open PowerSeries

theorem coeff_one_add_X_pow (n m : ℕ) :
    coeff m ((1 + X : PowerSeries ℚ) ^ n) = (n.choose m : ℚ) := by
  have hright : (1 + X : PowerSeries ℚ) ^ n =
      (((1 : Polynomial ℚ) + Polynomial.X) ^ n).toPowerSeries := by
    simp
  rw [hright, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem step_identity (m r : ℕ) (x y A N : ℚ)
    (hx : ((2 * m + r + 2 : ℕ) : ℚ) * x = r * A)
    (hy : ((2 * m + r + 2 : ℕ) : ℚ) * y = (r + 2) * N)
    (hA : ((m : ℚ) + 1) * A = ((m : ℚ) + r + 2) * N) :
    ((2 * m + r + 3 : ℕ) : ℚ) * (x + y) = ((r : ℚ) + 1) * (N + A) := by
  push_cast at hx hy ⊢
  have hn : (2 * (m : ℚ) + r + 2) * ((m : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination ((m : ℚ) + 1) * (2 * m + r + 3) * hx +
    ((m : ℚ) + 1) * (2 * m + r + 3) * hy + ((r : ℚ) - (2 * m + r + 2)) * hA

/-- Ballot formula for the coefficients of powers of C, where C = 1 + X C^2. -/
theorem ballot (C : PowerSeries ℚ) (hC : C = 1 + X * C ^ 2) :
    ∀ m r : ℕ, ((2 * m + r : ℕ) : ℚ) * coeff m (C ^ r) = r * ((2 * m + r).choose m : ℚ) := by
  have hc0 : constantCoeff C = 1 := by
    rw [hC, map_add, map_mul, constantCoeff_X]
    simp
  have hrec : ∀ r m : ℕ, coeff (m + 1) (C ^ (r + 1)) =
      coeff (m + 1) (C ^ r) + coeff m (C ^ (r + 2)) := by
    intro r m
    have : C ^ (r + 1) = C ^ r + X * C ^ (r + 2) := by
      calc C ^ (r + 1) = C ^ r * C := pow_succ C r
        _ = C ^ r * (1 + X * C ^ 2) := by rw [← hC]
        _ = C ^ r + X * C ^ (r + 2) := by ring
    rw [this, map_add, coeff_succ_X_mul]
  intro m
  induction m with
  | zero =>
    intro r
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hc0]
    simp
  | succ m ih =>
    intro r
    induction r with
    | zero =>
      simp [coeff_one]
    | succ r ihr =>
      rw [hrec]
      have h1 := ihr
      have h2 := ih (r + 2)
      have hA : ((m : ℚ) + 1) * ((2 * m + r + 2).choose (m + 1) : ℚ) =
          ((m : ℚ) + r + 2) * ((2 * m + r + 2).choose m : ℚ) := by
        have h := Nat.choose_succ_right_eq (2 * m + r + 2) m
        have h' : 2 * m + r + 2 - m = m + r + 2 := by omega
        rw [h'] at h
        have hq := congrArg (Nat.cast : ℕ → ℚ) h
        push_cast at hq
        linear_combination hq
      have hpas : ((2 * m + r + 3).choose (m + 1) : ℚ) =
          ((2 * m + r + 2).choose m : ℚ) + ((2 * m + r + 2).choose (m + 1) : ℚ) := by
        rw [show 2 * m + r + 3 = (2 * m + r + 2) + 1 by ring, Nat.choose_succ_succ]
        push_cast
        ring
      rw [show 2 * (m + 1) + r = 2 * m + r + 2 by ring] at h1
      rw [show 2 * m + (r + 2) = 2 * m + r + 2 by ring] at h2
      rw [show 2 * (m + 1) + (r + 1) = 2 * m + r + 3 by ring, hpas]
      push_cast at h2 ⊢
      have key := step_identity m r (coeff (m + 1) (C ^ r)) (coeff m (C ^ (r + 2)))
        ((2 * m + r + 2).choose (m + 1) : ℚ) ((2 * m + r + 2).choose m : ℚ) h1
        (by push_cast; linear_combination h2) hA
      push_cast at key
      linear_combination key

end OMA.P_mo_414253

open OMA.P_mo_414253 in
theorem OMA.solution : type_of% @OMA.S_mo_414253.main := by
  constructor
  · refine ⟨PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries - 1, ?_, ?_⟩
    · have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
        PowerSeries.catalanSeries_sq_mul_X_add_one
      simp only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] at h
      rw [map_sub, ← h]
      simp [PowerSeries.constantCoeff_X]
    · have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
        PowerSeries.catalanSeries_sq_mul_X_add_one
      simp only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] at h
      set c := PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries
      rw [show 1 + (c - 1) = c by ring]
      calc c - 1 = (c ^ 2 * PowerSeries.X + 1) - 1 := by rw [h]
        _ = PowerSeries.X * c ^ 2 := by ring
  · intro h hh k m
    set C := 1 + h with hCdef
    have hC : C = 1 + PowerSeries.X * C ^ 2 := by
      rw [hCdef]
      nth_rewrite 1 [hh]
      ring
    have hk : h ^ k = PowerSeries.X ^ k * C ^ (2 * k) := by
      rw [hh, mul_pow, ← pow_mul]
    rw [hk, PowerSeries.coeff_X_pow_mul, coeff_one_add_X_pow]
    have hb := ballot C hC m (2 * k)
    rw [show 2 * m + 2 * k = 2 * (m + k) by ring] at hb
    push_cast at hb ⊢
    linear_combination hb / 2
