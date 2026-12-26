import OMAStatements.S_mo_302060
import Mathlib

open OMA.S_mo_302060

theorem OMA.solution : type_of% @OMA.S_mo_302060.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Normal infinite-index kernel of surjection onto Multiplicative Z
    intro G _ χ hsurj
    let e : G ⧸ χ.ker ≃* Multiplicative ℤ := QuotientGroup.quotientKerEquivOfSurjective χ hsurj
    have hinf : Infinite (G ⧸ χ.ker) := Infinite.of_injective e.symm e.symm.injective
    exact ⟨MonoidHom.normal_ker χ, ⟨e⟩, hinf⟩
  · -- (2) Product of commutators lies in ker(chi) for any abelian target
    intro G A _ _ χ L
    rw [MonoidHom.mem_ker]
    induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, map_inv, ih, mul_one]
      have hcomm : χ p.1 * χ p.2 * (χ p.1)⁻¹ * (χ p.2)⁻¹ = 1 := by
        rw [mul_comm (χ p.1) (χ p.2), mul_assoc (χ p.2), mul_inv_cancel, mul_one, mul_inv_cancel]
      exact hcomm
  · -- (3) Hyperbolic Laplacian eigenfunction y^s on H^2
    intro s y hy
    have hd1 : deriv (fun u : ℝ => u ^ s) =ᶠ[nhds y] fun u : ℝ => s * u ^ (s - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
      exact (Real.hasDerivAt_rpow_const (p := s) (Or.inl hu.ne')).deriv
    rw [hd1.deriv_eq]
    have hd2 := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hy.ne')).const_mul s
    rw [hd2.deriv]
    have hp : y ^ 2 * y ^ (s - 1 - 1) = y ^ s := by
      rw [show (y : ℝ) ^ (2 : ℕ) = y ^ (2 : ℝ) by exact (Real.rpow_natCast y 2).symm,
        ← Real.rpow_add hy]
      congr 1; ring
    calc y ^ 2 * (s * ((s - 1) * y ^ (s - 1 - 1)))
        = s * (s - 1) * (y ^ 2 * y ^ (s - 1 - 1)) := by ring
      _ = s * (s - 1) * y ^ s := by rw [hp]
  · -- (4) Eisenstein functional equation symmetry s(s-1) = (1-s)((1-s)-1)
    intro s; ring
  · -- (5) Critical line s = 1/2 + i t gives -(1/4 + t^2) <= -1/4
    intro t
    dsimp only
    have heq : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1) =
        ((-(1 / 4 + t ^ 2) : ℝ) : ℂ) := by
      have : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1) =
          -(1 / 4 : ℂ) + (t : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      rw [this, Complex.I_mul_I]; push_cast; ring
    rw [heq, Complex.ofReal_re]
    exact ⟨rfl, by nlinarith [sq_nonneg t]⟩
  · -- (6) SL(2, R) invariance of hyperbolic area density |w'|^2 / Im(w)^2 = 1 / Im(z)^2
    intro a b c d z hdet him
    dsimp only
    have hden_ne : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
      intro h0
      have him0 := congr_arg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at him0
      have hc0 : c = 0 := (mul_eq_zero.mp him0).resolve_right him.ne'
      subst hc0
      have hre0 := congr_arg Complex.re h0
      simp at hre0; subst hre0; simp at hdet
    have hns_pos : 0 < Complex.normSq ((c : ℂ) * z + (d : ℂ)) := Complex.normSq_pos.mpr hden_ne
    have him_eq : (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        z.im / Complex.normSq ((c : ℂ) * z + (d : ℂ)) := by
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        zero_mul, mul_zero, add_zero, zero_add, sub_zero]
      have : (a * z.re + b) * -(c * z.im) + a * z.im * (c * z.re + d) =
          (a * d - b * c) * z.im := by ring
      rw [this, hdet, one_mul, div_eq_mul_inv]
    rw [him_eq, norm_inv, norm_pow, ← Complex.normSq_eq_norm_sq]
    field_simp [hns_pos.ne', him.ne']
