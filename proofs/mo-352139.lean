import OMAStatements.S_mo_352139
import Mathlib

open OMA.S_mo_352139

theorem OMA.solution : type_of% @OMA.S_mo_352139.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Free 3D plane-wave eigenvalue equation
    intro m p x hm
    have hd_coord : ∀ j : Fin 3,
        deriv (deriv (fun s : ℝ => Complex.exp (Complex.I * ((p j * s + ∑ l ∈ Finset.univ.erase j, p l * x l : ℝ) : ℂ)))) (x j) =
        -((p j : ℂ) ^ 2) * Complex.exp (Complex.I * ((∑ l : Fin 3, p l * x l : ℝ) : ℂ)) := fun j => by
      set c_j : ℝ := ∑ l ∈ Finset.univ.erase j, p l * x l
      have harg_d : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => Complex.I * ((p j * τ + c_j : ℝ) : ℂ))
          (Complex.I * (p j : ℂ)) s := fun s => by
        have hr : HasDerivAt (fun τ : ℝ => p j * τ + c_j) (p j) s := by
          simpa using ((hasDerivAt_id' s).const_mul (p j)).add_const c_j
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr
        have hm := hc.const_mul Complex.I
        simpa [Function.comp_def] using hm
      have hd1 : deriv (fun s : ℝ => Complex.exp (Complex.I * ((p j * s + c_j : ℝ) : ℂ))) =
          fun s : ℝ => Complex.I * (p j : ℂ) * Complex.exp (Complex.I * ((p j * s + c_j : ℝ) : ℂ)) :=
        funext fun s => by
          have h := (harg_d s).cexp
          have hv : Complex.exp (Complex.I * ((p j * s + c_j : ℝ) : ℂ)) * (Complex.I * (p j : ℂ)) =
              Complex.I * (p j : ℂ) * Complex.exp (Complex.I * ((p j * s + c_j : ℝ) : ℂ)) := mul_comm _ _
          exact (hv ▸ h).deriv
      rw [hd1]
      have h2 := ((harg_d (x j)).cexp).const_mul (Complex.I * (p j : ℂ))
      rw [h2.deriv]
      have hsum_eq : p j * x j + c_j = ∑ l : Fin 3, p l * x l :=
        Finset.add_sum_erase Finset.univ (fun l => p l * x l) (Finset.mem_univ j)
      rw [hsum_eq]
      calc Complex.I * (p j : ℂ) * (Complex.exp (Complex.I * ((∑ l : Fin 3, p l * x l : ℝ) : ℂ)) * (Complex.I * (p j : ℂ)))
          = Complex.I ^ 2 * ((p j : ℂ) ^ 2) * Complex.exp (Complex.I * ((∑ l : Fin 3, p l * x l : ℝ) : ℂ)) := by ring
        _ = -((p j : ℂ) ^ 2) * Complex.exp (Complex.I * ((∑ l : Fin 3, p l * x l : ℝ) : ℂ)) := by
              rw [Complex.I_sq]; ring
    simp_rw [hd_coord, ← Finset.sum_mul, Finset.sum_neg_distrib]
    push_cast
    field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast hm]
  · -- (2) Outgoing 3D Helmholtz Green kernel PDE
    intro k r hr
    have harg_d : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => Complex.I * (k : ℂ) * (τ : ℂ))
        (Complex.I * (k : ℂ)) s := fun s => by
      have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul (Complex.I * (k : ℂ))
    have hd1_all : ∀ s : ℝ, 0 < s →
        deriv (helmK3 k) s = (Complex.I * (k : ℂ) - (s : ℂ)⁻¹) * helmK3 k s := fun s hs => by
      unfold helmK3
      have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have h := (harg_d s).cexp.fun_div (Complex.ofRealCLM.hasDerivAt (x := s)) hsc
      have hv : (Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * (Complex.I * (k : ℂ)) * (s : ℂ) -
            Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) * 1) / (s : ℂ) ^ 2 =
          (Complex.I * (k : ℂ) - (s : ℂ)⁻¹) *
            (Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) / (s : ℂ)) := by
        field_simp [hsc]
      exact (hv ▸ h).deriv
    have hfd1 : deriv (helmK3 k) =ᶠ[nhds r]
        fun s : ℝ => (Complex.I * (k : ℂ) - (s : ℂ)⁻¹) * helmK3 k s := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      exact hd1_all s hs
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hd2 : deriv (deriv (helmK3 k)) r =
        (((r : ℂ) ^ 2)⁻¹ + (Complex.I * (k : ℂ) - (r : ℂ)⁻¹) ^ 2) * helmK3 k r := by
      rw [hfd1.deriv_eq]
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) - (s : ℂ)⁻¹) (((r : ℂ) ^ 2)⁻¹) r := by
        have hi := (Complex.ofRealCLM.hasDerivAt (x := r)).inv hrc
        have h := hi.fun_neg.const_add (Complex.I * (k : ℂ))
        have hv : -(-1 / (r : ℂ) ^ 2) = ((r : ℂ) ^ 2)⁻¹ := by ring
        simpa [sub_eq_add_neg, hv] using h
      have h2 : HasDerivAt (helmK3 k) ((Complex.I * (k : ℂ) - (r : ℂ)⁻¹) * helmK3 k r) r := by
        unfold helmK3
        have h := (harg_d r).cexp.fun_div (Complex.ofRealCLM.hasDerivAt (x := r)) hrc
        have hv : (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ)) * (r : ℂ) -
              Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * 1) / (r : ℂ) ^ 2 =
            (Complex.I * (k : ℂ) - (r : ℂ)⁻¹) *
              (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ)) := by
          field_simp [hrc]
        exact hv ▸ h
      have hm := h1.fun_mul h2
      rw [hm.deriv]; ring
    rw [hd2, hd1_all r hr]
    push_cast
    field_simp [hrc]
    calc helmK3 k r * (1 + ((r : ℂ) * Complex.I * (k : ℂ) - 1) ^ 2 +
            ((r : ℂ) * Complex.I * (k : ℂ) - 1) * 2 + (r : ℂ) ^ 2 * (k : ℂ) ^ 2)
        = (r : ℂ) ^ 2 * ((Complex.I ^ 2 + 1) * (k : ℂ) ^ 2 * helmK3 k r) := by ring
      _ = (r : ℂ) ^ 2 * 0 := by rw [Complex.I_sq]; ring
  · -- (3) Modulus and asymptotics of Helmholtz kernel
    intro k
    have hnorm : ∀ r : ℝ, 0 < r → ‖helmK3 k r‖ = r⁻¹ := fun r hr => by
      unfold helmK3
      rw [norm_div, show Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr.le, one_div]
    have hinf : Filter.Tendsto (helmK3 k) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_inv_atTop_zero.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        exact (hnorm r hr).symm)
    have h0 : Filter.Tendsto (fun r : ℝ => ‖helmK3 k r‖) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hnorm r hr).symm)
    exact ⟨hnorm, hinf, h0⟩
  · -- (4) Abstract Lippmann-Schwinger algebraic equivalence
    intro X _ L G V φ ψ hGL hLG hLφ
    constructor
    · constructor
      · intro h
        refine ⟨ψ + G (V ψ), ?_, by abel⟩
        rw [map_add, hLG, h]
      · rintro ⟨χ, hLχ, hψ⟩
        rw [show L ψ + V ψ = L (χ - G (V ψ)) + V ψ by congr 2]
        rw [map_sub, hLχ, hLG, zero_sub, neg_add_cancel]
    · intro h
      rw [show L ψ + V ψ = L (φ - G (V ψ)) + V ψ by congr 2]
      rw [map_sub, hLφ, hLG, zero_sub, neg_add_cancel]
