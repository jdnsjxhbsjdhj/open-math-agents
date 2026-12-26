import OMAStatements.S_mo_186892
import Mathlib

open OMA.S_mo_186892

theorem OMA.solution : type_of% @OMA.S_mo_186892.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Weighted Euler identity via derivative at t = 1
    intro n d D f z hdiff hhom
    let γ : ℝ → Fin n → ℝ := fun t i => t ^ d i * z i
    have hγ1 : γ 1 = z := by ext i; simp [γ]
    have hγ_deriv : HasDerivAt γ (fun i => (d i : ℝ) * z i) 1 := by
      refine hasDerivAt_pi.mpr fun i => ?_
      have hp : HasDerivAt (fun t : ℝ => t ^ d i) ((d i : ℝ) * (1 : ℝ) ^ (d i - 1)) 1 :=
        hasDerivAt_pow (d i) 1
      have hm := hp.mul_const (z i)
      simpa [γ] using hm
    have hL : HasDerivAt (fun t => f (γ t))
        (fderiv ℝ f z (fun i => (d i : ℝ) * z i)) 1 := by
      have hf : HasFDerivAt f (fderiv ℝ f z) (γ 1) := by
        rw [hγ1]; exact hdiff.hasFDerivAt
      exact hf.comp_hasDerivAt 1 hγ_deriv
    have hR : HasDerivAt (fun t : ℝ => t ^ D * f z) ((D : ℝ) * f z) 1 := by
      have hp : HasDerivAt (fun t : ℝ => t ^ D) ((D : ℝ) * (1 : ℝ) ^ (D - 1)) 1 :=
        hasDerivAt_pow D 1
      simpa using hp.mul_const (f z)
    have hev : (fun t => f (γ t)) =ᶠ[nhds (1 : ℝ)] (fun t => t ^ D * f z) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hhom t ht
    have hEq : fderiv ℝ f z (fun i => (d i : ℝ) * z i) = (D : ℝ) * f z :=
      (hL.congr_of_eventuallyEq hev.symm).unique hR
    have hdecomp : (fun i : Fin n => (d i : ℝ) * z i) =
        ∑ i : Fin n, ((d i : ℝ) * z i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum] at hEq
    simpa only [map_smul, smul_eq_mul] using hEq
  · -- (2) Residue weight formulas, additivity, scaling exponent, and positivity
    intro n d D k m hD
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have h1 : resWeight d D k = (∑ i : Fin n, (d i : ℝ) * ((k i : ℝ) + 1)) / (D : ℝ) := by
      unfold resWeight
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h2 : resWeight d D (k + m) =
        resWeight d D k + ∑ i : Fin n, ((d i : ℝ) / (D : ℝ)) * (m i : ℝ) := by
      unfold resWeight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((d i : ℝ) / (D : ℝ)) * (((k i + m i : ℕ) : ℝ) + 1) = _
      push_cast; ring
    have h3 : (∑ i : Fin n, (d i : ℝ) * ((k i : ℝ) + 1)) - (D : ℝ) =
        (D : ℝ) * (resWeight d D k - 1) := by
      rw [h1]; field_simp [hDR.ne']
    refine ⟨h1, h2, h3, fun hd hn => ?_⟩
    unfold resWeight
    refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hdi : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd i)
    positivity
  · -- (3) Brieskorn-Pham weights
    intro n a L k hL ha
    unfold resWeight
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hai, hdvd⟩ := ha i
    have haiR : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : ((L / a i : ℕ) : ℝ) * (a i : ℝ) = (L : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hdiv : ((L / a i : ℕ) : ℝ) / (L : ℝ) = 1 / (a i : ℝ) := by
      field_simp [haiR, hLR]
      linarith
    rw [hdiv]; ring
  · -- (4) A_m quasi-homogeneity check
    intro m t z0 z1
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * (m + 1) = (m + 1) * 2 by ring]
    ring
