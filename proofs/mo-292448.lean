import OMAStatements.S_mo_292448

open OMA.S_mo_292448

theorem OMA.solution : type_of% @OMA.S_mo_292448.main := by
  intro R _ p hp Up Vp
  have hpos : 0 < p := hp
  have hdiv (k : ℕ) : p * k / p = k := Nat.mul_div_cancel_left k hpos
  have hv (g : PowerSeries R) (n : ℕ) :
      PowerSeries.coeff n (Vp g) =
        if p ∣ n then PowerSeries.coeff (n / p) g else 0 := by
    exact PowerSeries.coeff_mk n _
  have hmul (g : PowerSeries R) (k : ℕ) :
      PowerSeries.coeff (p * k) (Vp g) = PowerSeries.coeff k g := by
    rw [hv, if_pos (dvd_mul_right p k), hdiv]
  have hleft (g : PowerSeries R) : Up (Vp g) = g := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.mk
      (fun k => PowerSeries.coeff (p * k) (Vp g))) = PowerSeries.coeff n g
    rw [PowerSeries.coeff_mk, hmul]
  refine ⟨hleft, Function.LeftInverse.injective hleft,
    Function.LeftInverse.surjective hleft, ?_⟩
  intro f g h
  have hc (n : ℕ) :
      PowerSeries.coeff n f + PowerSeries.coeff n (Vp g) = 0 := by
    simpa using congrArg (PowerSeries.coeff n) h
  constructor
  · intro n hn
    simpa [hv, hn] using hc n
  · intro k
    exact eq_neg_of_add_eq_zero_left (by simpa [hmul] using hc (p * k))
