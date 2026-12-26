import OMAStatements.S_mo_446075
import Mathlib

open OMA.S_mo_446075

theorem OMA.solution : type_of% @OMA.S_mo_446075.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Finite-group Haar averaging projection
    intro G V _ _ _ _ ρ
    dsimp only
    have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hinv : ∀ (h : G) (v : V),
        ρ h ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, ρ g v) =
          (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ρ g v := fun h v => by
      rw [map_smul, map_sum]
      congr 1
      have hmul : ∑ g : G, ρ h (ρ g v) = ∑ g : G, ρ (h * g) v :=
        Finset.sum_congr rfl fun g _ => by rw [map_mul]; rfl
      rw [hmul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => ρ g v)
    refine ⟨hinv, ?_, ?_⟩
    · intro v
      have hsum : ∑ g : G, ρ g ((Fintype.card G : ℝ)⁻¹ • ∑ k : G, ρ k v) =
          ∑ _ : G, ((Fintype.card G : ℝ)⁻¹ • ∑ k : G, ρ k v) :=
        Finset.sum_congr rfl fun g _ => hinv g v
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [← mul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    · intro v
      constructor
      · intro hp g; rw [← hp]; exact hinv g v
      · intro hfix
        have hsum : ∑ g : G, ρ g v = ∑ _ : G, v := Finset.sum_congr rfl fun g _ => hfix g
        rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul,
          inv_mul_cancel₀ hcard_ne, one_smul]
  · -- (2) Circle Haar average of constant
    intro c
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  · -- (3) Circle Haar average kills nontrivial Fourier modes
    intro n hn
    have hcn : (Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => (Complex.I * (n : ℂ))⁻¹ * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) θ := fun θ _ => by
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (n : ℂ) * (x : ℂ)) (Complex.I * (n : ℂ)) θ := by
        have := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (n : ℂ))
        simpa using this
      have h2 := h1.cexp.const_mul (Complex.I * (n : ℂ))⁻¹
      have hv : (Complex.I * (n : ℂ))⁻¹ * (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * (Complex.I * (n : ℂ))) =
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by field_simp [hcn]
      rwa [hv] at h2
    have hcont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (2 * Real.pi))]
    have hexp2pi : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_eq_one_iff]
      exact ⟨n, rfl⟩
    rw [hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  · -- (4) Translation invariance of periodic integral
    intro f α hcont hper
    rw [intervalIntegral.integral_comp_add_right f α]
    have := hper.intervalIntegral_add_eq α 0
    simpa [add_comm] using this
  · -- (5) Constant 1 is not Lebesgue integrable on R
    intro hint
    have hlt := (MeasureTheory.integrable_const_iff.mp hint).resolve_left one_ne_zero
    have hfin := hlt.measure_univ_lt_top
    rw [Real.volume_univ] at hfin
    exact lt_irrefl _ hfin
