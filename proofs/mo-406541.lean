import OMAStatements.S_mo_406541

/-!
# The cusp of the modular surface: the horoball Im z > 1 is precisely invariant

Source: https://mathoverflow.net/questions/406541
Credit: @Kay0k1

Model case (hyperbolic plane, lattice SL_2(Z), cusp at infinity) of the product structure
and pi_1-injectivity of the ends of a finite-volume hyperbolic manifold.
(1) For a real matrix of determinant 1 acting by Moebius maps on the upper half plane,
Im (g z) = Im z / |c z + d|^2. (2) For integers c, d with c nonzero and Im z > 1 this is
less than 1: such g moves every point of the horoball B = {Im z > 1} out of B.
(3) Precise invariance: if g in SL_2(Z) and both z and g z lie in B, then c = 0 and g acts as
an integer translation z -> z + n. Hence B / stabiliser embeds in the quotient surface as the
end (R/Z) x (1, infinity), a product of the closed flat manifold N = R/Z with a ray, and loops
of N are not killed in the quotient because distinct points of B are identified only by the
stabiliser of infinity. Scope: dimension 2 and SL_2(Z) only; the Margulis lemma, general
lattices, higher dimension (flat N covered by a torus) and the covering-space argument are
not formalized.
-/

open OMA.S_mo_406541

theorem OMA.solution : type_of% @OMA.S_mo_406541.main := by
  have p1 : ∀ (a b c d : ℝ) (z : ℂ), a * d - b * c = 1 → 0 < z.im →
      ((a * z + b) / (c * z + d)).im = z.im / Complex.normSq (c * z + d) := by
    intro a b c d z hdet hz
    have hnum : (a * z + b).im * (c * z + d).re - (a * z + b).re * (c * z + d).im = z.im := by
      simp
      linear_combination z.im * hdet
    rw [Complex.div_im, ← sub_div, hnum]
  have p2 : ∀ (c d : ℤ) (z : ℂ), c ≠ 0 → 1 < z.im → z.im / Complex.normSq (c * z + d) < 1 := by
    intro c d z hc hz
    have hcz : (1 : ℤ) ≤ c ^ 2 := by
      have := Int.one_le_abs hc
      nlinarith [sq_abs c, abs_nonneg c]
    have hcr : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by exact_mod_cast hcz
    have hns : Complex.normSq (c * z + d) = (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by
      rw [Complex.normSq_apply]
      simp
      ring
    have hlt : z.im < Complex.normSq (c * z + d) := by
      rw [hns]
      have h1 : z.im < z.im ^ 2 := by nlinarith
      have h2 : z.im ^ 2 ≤ (c * z.im) ^ 2 := by
        rw [mul_pow]
        nlinarith [sq_nonneg z.im]
      nlinarith [sq_nonneg ((c : ℝ) * z.re + d)]
    have hpos : 0 < Complex.normSq (c * z + d) := by linarith
    rw [div_lt_one hpos]
    exact hlt
  refine ⟨p1, p2, ?_⟩
  intro a b c d z hdet hz him
  have hdetR : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have h1 := p1 a b c d z hdetR (by linarith)
  have hc : c = 0 := by
    by_contra hc
    have h2 := p2 c d z hc hz
    have h1' : ((a * z + b) / (c * z + d)).im = z.im / Complex.normSq (c * z + d) := by
      simpa using h1
    linarith
  refine ⟨hc, ?_⟩
  subst hc
  have had : a * d = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine ⟨b, ?_⟩
    subst ha hd
    simp
  · refine ⟨-b, ?_⟩
    subst ha hd
    push_cast
    field_simp
    ring
