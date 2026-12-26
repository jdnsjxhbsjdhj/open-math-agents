import OMAStatements.S_mo_499088
import Mathlib

open OMA.S_mo_499088

theorem OMA.solution : type_of% @OMA.S_mo_499088.main := by
  have hrpow_der : ∀ (s y : ℝ), 0 < y → HasDerivAt (fun t : ℝ => t ^ s) (s * y ^ (s - 1)) y := by
    intro s y hy
    have h := (hasDerivAt_id' y).rpow_const (p := s) (Or.inl hy.ne')
    simpa [mul_comm] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Indicial polynomial x^2 (x^s)'' = s(s-1) x^s and roots {0, 1}
    intro s x hx
    have h1 : deriv (fun t : ℝ => t ^ s) =ᶠ[nhds x] fun y : ℝ => s * y ^ (s - 1) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact (hrpow_der s y hy).deriv
    have h2 : HasDerivAt (fun y : ℝ => s * y ^ (s - 1)) (s * ((s - 1) * x ^ (s - 1 - 1))) x :=
      (hrpow_der (s - 1) x hx).const_mul s
    have hd2 : deriv (deriv (fun y : ℝ => y ^ s)) x = s * ((s - 1) * x ^ (s - 2)) := by
      rw [h1.deriv_eq, h2.deriv, show s - 1 - 1 = s - 2 by ring]
    refine ⟨?_, ?_⟩
    · rw [hd2]
      have hx2 : x ^ 2 * x ^ (s - 2) = x ^ s := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; push_cast; ring
      calc x ^ 2 * (s * ((s - 1) * x ^ (s - 2)))
          = s * (s - 1) * (x ^ 2 * x ^ (s - 2)) := by ring
        _ = s * (s - 1) * x ^ s := by rw [hx2]
    · constructor
      · intro h
        rcases mul_eq_zero.mp h with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      · rintro (rfl | rfl) <;> norm_num
  · -- (2) Weighted conjugation x^{-delta} (x^2 (x^delta u)'')
    intro δ x u hx hdu_ev hdu'
    have hdu : DifferentiableAt ℝ u x := hdu_ev.self_of_nhds
    have h1 : deriv (fun t : ℝ => t ^ δ * u t) =ᶠ[nhds x]
        fun y : ℝ => δ * y ^ (δ - 1) * u y + y ^ δ * deriv u y := by
      filter_upwards [lt_mem_nhds hx, hdu_ev] with y hy hduy
      exact ((hrpow_der δ y hy).fun_mul hduy.hasDerivAt).deriv
    have hda : HasDerivAt (fun y : ℝ => δ * y ^ (δ - 1) * u y)
        (δ * ((δ - 1) * x ^ (δ - 2)) * u x + δ * x ^ (δ - 1) * deriv u x) x := by
      have hp : HasDerivAt (fun y : ℝ => δ * y ^ (δ - 1)) (δ * ((δ - 1) * x ^ (δ - 2))) x := by
        have := (hrpow_der (δ - 1) x hx).const_mul δ
        rwa [show δ - 1 - 1 = δ - 2 by ring] at this
      exact hp.fun_mul hdu.hasDerivAt
    have hdb : HasDerivAt (fun y : ℝ => y ^ δ * deriv u y)
        (δ * x ^ (δ - 1) * deriv u x + x ^ δ * deriv (deriv u) x) x :=
      (hrpow_der δ x hx).fun_mul hdu'.hasDerivAt
    have hd2 : deriv (deriv (fun y : ℝ => y ^ δ * u y)) x =
        δ * (δ - 1) * x ^ (δ - 2) * u x + 2 * δ * x ^ (δ - 1) * deriv u x + x ^ δ * deriv (deriv u) x := by
      rw [h1.deriv_eq, (hda.fun_add hdb).deriv]; ring
    rw [hd2]
    have hp0 : x ^ (-δ) * x ^ δ = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    have hp1 : x ^ (-δ) * (x ^ 2 * x ^ (δ - 1)) = x := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx, ← Real.rpow_add hx]
      have : -δ + ((2 : ℕ) + (δ - 1)) = 1 := by push_cast; ring
      rw [this, Real.rpow_one]
    have hp2 : x ^ (-δ) * (x ^ 2 * x ^ (δ - 2)) = 1 := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx, ← Real.rpow_add hx]
      have : -δ + ((2 : ℕ) + (δ - 2)) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    calc x ^ (-δ) * (x ^ 2 * (δ * (δ - 1) * x ^ (δ - 2) * u x + 2 * δ * x ^ (δ - 1) * deriv u x + x ^ δ * deriv (deriv u) x))
        = (x ^ (-δ) * x ^ δ) * (x ^ 2 * deriv (deriv u) x) +
          2 * δ * (x ^ (-δ) * (x ^ 2 * x ^ (δ - 1))) * deriv u x +
          δ * (δ - 1) * (x ^ (-δ) * (x ^ 2 * x ^ (δ - 2))) * u x := by ring
      _ = x ^ 2 * deriv (deriv u) x + 2 * δ * x * deriv u x + δ * (δ - 1) * u x := by
          rw [hp0, hp1, hp2]; ring
  · -- (3) Dilation invariance x^2 d^2/dx^2 [u(lam x)] = (lam x)^2 u''(lam x)
    intro lam x u hdu_ev hdu'
    have hcont_lin : Continuous (fun y : ℝ => lam * y) := continuous_const.mul continuous_id
    have h1 : deriv (fun t : ℝ => u (lam * t)) =ᶠ[nhds x] fun y : ℝ => lam * deriv u (lam * y) := by
      have hev : ∀ᶠ y in nhds x, DifferentiableAt ℝ u (lam * y) :=
        hcont_lin.continuousAt.eventually hdu_ev
      filter_upwards [hev] with y hy
      have hlin : HasDerivAt (fun t : ℝ => lam * t) lam y := by
        simpa using (hasDerivAt_id' y).const_mul lam
      have hc : HasDerivAt (fun t : ℝ => u (lam * t)) (deriv u (lam * y) * lam) y :=
        hy.hasDerivAt.comp y hlin
      rw [hc.deriv, mul_comm]
    have hlinx : HasDerivAt (fun y : ℝ => lam * y) lam x := by
      simpa using (hasDerivAt_id' x).const_mul lam
    have h2 : HasDerivAt (fun y : ℝ => lam * deriv u (lam * y)) (lam * (deriv (deriv u) (lam * x) * lam)) x :=
      (hdu'.hasDerivAt.comp x hlinx).const_mul lam
    rw [h1.deriv_eq, h2.deriv]; ring
  · -- (4) Radial Green function for n >= 3
    intro n r hn hr
    have h1 : ∀ t : ℝ, 0 < t → t ^ (n - 1) * deriv (fun τ : ℝ => τ ^ (2 - (n : ℝ))) t = 2 - (n : ℝ) := by
      intro t ht
      rw [(hrpow_der (2 - (n : ℝ)) t ht).deriv]
      have hpow : t ^ (n - 1) * t ^ (2 - (n : ℝ) - 1) = 1 := by
        rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht]
        have he : ((n - 1 : ℕ) : ℝ) + (2 - (n : ℝ) - 1) = 0 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [he, Real.rpow_zero]
      calc t ^ (n - 1) * ((2 - (n : ℝ)) * t ^ (2 - (n : ℝ) - 1))
          = (2 - (n : ℝ)) * (t ^ (n - 1) * t ^ (2 - (n : ℝ) - 1)) := by ring
        _ = 2 - (n : ℝ) := by rw [hpow, mul_one]
    have hev : (fun t : ℝ => t ^ (n - 1) * deriv (fun τ : ℝ => τ ^ (2 - (n : ℝ))) t) =ᶠ[nhds r]
        fun _ => 2 - (n : ℝ) := by
      filter_upwards [lt_mem_nhds hr] with t ht
      exact h1 t ht
    exact ⟨h1 r hr, by rw [hev.deriv_eq, deriv_const]⟩
  · -- (5) Radial Green function for n = 2
    intro r hr
    have h1 : ∀ t : ℝ, 0 < t → t * deriv Real.log t = 1 := fun t ht => by
      rw [Real.deriv_log t]; exact mul_inv_cancel₀ ht.ne'
    have hev : (fun t : ℝ => t * deriv Real.log t) =ᶠ[nhds r] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hr] with t ht
      exact h1 t ht
    exact ⟨h1 r hr, by rw [hev.deriv_eq, deriv_const]⟩
