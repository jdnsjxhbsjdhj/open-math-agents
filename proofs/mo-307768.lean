import OMAStatements.S_mo_307768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307768.main := by
  intro d r hr P Q hP hQ hPd hQd hPr hQr
  have key : ∀ R : Polynomial ℤ, R.Monic → R.natDegree = d →
      (∀ z : ℂ, (R.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ r) →
      ∀ k : ℕ, |(R.coeff k : ℝ)| ≤ (Nat.choose d k : ℝ) * r ^ (d - k) := by
    intro R hR hRd hRr k
    have h := Polynomial.coeff_le_of_roots_le (f := Int.castRingHom ℂ) (B := r) k hR
      (IsAlgClosed.splits _) (fun z hz => hRr z (Polynomial.isRoot_of_mem_roots hz))
    rw [Polynomial.coeff_map, hRd] at h
    have e : ‖(Int.castRingHom ℂ) (R.coeff k)‖ = |(R.coeff k : ℝ)| := by
      simp [Complex.norm_intCast]
    rw [e] at h
    linarith
  refine ⟨key P hP hPd hPr, ?_⟩
  intro p hp hdiv
  ext k
  by_cases hk : k ≤ d
  · have h1 := key P hP hPd hPr k
    have h2 := key Q hQ hQd hQr k
    have h3 := hp k hk
    have h4 : |((P.coeff k - Q.coeff k : ℤ) : ℝ)| < (p : ℝ) := by
      push_cast
      calc |(P.coeff k : ℝ) - Q.coeff k| ≤ |(P.coeff k : ℝ)| + |(Q.coeff k : ℝ)| := abs_sub _ _
        _ < p := by linarith
    have h5 : |P.coeff k - Q.coeff k| < (p : ℤ) := by
      have : ((|P.coeff k - Q.coeff k| : ℤ) : ℝ) < ((p : ℤ) : ℝ) := by
        push_cast at h4 ⊢; exact h4
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd (hdiv k) h5
    linarith
  · have hk' : d < k := not_le.mp hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
