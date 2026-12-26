import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1
import Mathlib

/-!
# Finiteness of squarefree quadratic twists with rational 4-torsion

For a short Weierstrass curve `E : y² = x³ + A x + B` over `ℚ` and a nonzero integer `a`,
if `P = (x, y) ∈ E^a(ℚ)` has `4 • P = 0` and `2 • P ≠ 0`, then `y ≠ 0` and `2 • P` has
`y`-coordinate `0`. Expressing the doubling condition `y(2 • P) = 0` in terms of `u = x / a`
yields a fixed degree-6 polynomial `div4Poly E ∈ ℚ[X]` (with leading coefficient `-1 ≠ 0`)
such that `(div4Poly E).eval u = 0`. Moreover, `(y / a)² = a * (u³ + A u + B)` with `y ≠ 0`,
so `u` uniquely determines the squarefree natural number `a`. Hence at most 6 positive
squarefree twists admit a rational point of exact order 4.
-/

-- Credit: @ordinarybob

namespace OMA.P_Goldfeld_R1_H1_R2_H1_R1_H1

open EllipticCurveRank WeierstrassCurve WeierstrassCurve.Affine Polynomial

private lemma y_eq_zero_of_two_smul_eq_zero {W : Affine ℚ}
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    {x y : ℚ} {h : W.Nonsingular x y}
    (h2 : (2 : ℕ) • Point.some x y h = 0) :
    y = 0 := by
  have hadd : Point.some x y h + Point.some x y h = 0 := by
    simpa [two_smul] using h2
  have hneg : Point.some x y h = -Point.some x y h := eq_neg_of_add_eq_zero_left hadd
  rw [Point.neg_some] at hneg
  have hy : y = W.negY x y := by
    injection hneg
  simp only [Affine.negY, ha1, ha3, zero_mul, sub_zero] at hy
  linarith

private lemma two_smul_eq_zero_of_y_eq_zero {W : Affine ℚ}
    (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    {x : ℚ} (h : W.Nonsingular x 0) :
    (2 : ℕ) • Point.some x 0 h = 0 := by
  rw [two_smul]
  have hneg : -Point.some x 0 h = Point.some x 0 h := by
    rw [Point.neg_some]
    have hny : W.negY x 0 = 0 := by
      simp [Affine.negY, ha1, ha3]
    congr 1
  calc Point.some x 0 h + Point.some x 0 h
      = -Point.some x 0 h + Point.some x 0 h := by rw [hneg]
    _ = 0 := neg_add_cancel _

/-- Scaled 4-division polynomial in `u = x / a` for `E : y² = x³ + A x + B`. -/
noncomputable def div4Poly (E : RatEllipticCurve) : ℚ[X] :=
  -(X ^ 6) - C (5 * (E.A : ℚ)) * X ^ 4 - C (20 * (E.B : ℚ)) * X ^ 3 +
    C (5 * (E.A : ℚ) ^ 2) * X ^ 2 + C (4 * (E.A : ℚ) * (E.B : ℚ)) * X +
    C ((E.A : ℚ) ^ 3 + 8 * (E.B : ℚ) ^ 2)

private lemma div4Poly_ne_zero (E : RatEllipticCurve) : div4Poly E ≠ 0 := by
  intro h0
  have hc : (div4Poly E).coeff 6 = 0 := by rw [h0]; rfl
  have hc' : (div4Poly E).coeff 6 = -1 := by
    simp only [div4Poly, coeff_add, coeff_sub, coeff_neg, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_X_pow, coeff_C]
    norm_num
  linarith

private lemma div4Poly_eval (E : RatEllipticCurve) (u : ℚ) :
    (div4Poly E).eval u =
      (3 * u ^ 2 + (E.A : ℚ)) ^ 3 -
      12 * u * (3 * u ^ 2 + (E.A : ℚ)) * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) +
      8 * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) ^ 2 := by
  simp [div4Poly]
  ring

private lemma eq_of_squarefree_mul_sq_eq {a₁ a₂ m₁ m₂ : ℕ}
    (h₁ : Squarefree a₁) (h₂ : Squarefree a₂)
    (hm₁ : m₁ ≠ 0)
    (heq : a₁ * m₁ ^ 2 = a₂ * m₂ ^ 2) :
    a₁ = a₂ := by
  set g := Nat.gcd m₁ m₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m₂ (Nat.pos_of_ne_zero hm₁)
  set k₁ := m₁ / g
  set k₂ := m₂ / g
  have hcop : Nat.Coprime k₁ k₂ := Nat.coprime_div_gcd_div_gcd hg
  have hm1_eq : m₁ = g * k₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)).symm
  have hm2_eq : m₂ = g * k₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)).symm
  have hred : a₁ * k₁ ^ 2 = a₂ * k₂ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    calc g ^ 2 * (a₁ * k₁ ^ 2) = a₁ * (g * k₁) ^ 2 := by ring
      _ = a₁ * m₁ ^ 2 := by rw [← hm1_eq]
      _ = a₂ * m₂ ^ 2 := heq
      _ = a₂ * (g * k₂) ^ 2 := by rw [hm2_eq]
      _ = g ^ 2 * (a₂ * k₂ ^ 2) := by ring
  have hk1_dvd : k₁ * k₁ ∣ a₂ := by
    have hdvd : k₁ ^ 2 ∣ a₂ * k₂ ^ 2 := ⟨a₁, by linarith⟩
    have hcop2 : Nat.Coprime (k₁ ^ 2) (k₂ ^ 2) := hcop.pow 2 2
    simpa [sq] using hcop2.dvd_of_dvd_mul_right hdvd
  have hk2_dvd : k₂ * k₂ ∣ a₁ := by
    have hdvd : k₂ ^ 2 ∣ a₁ * k₁ ^ 2 := ⟨a₂, by linarith⟩
    have hcop2 : Nat.Coprime (k₂ ^ 2) (k₁ ^ 2) := hcop.symm.pow 2 2
    simpa [sq] using hcop2.dvd_of_dvd_mul_right hdvd
  have hk1 : k₁ = 1 := Nat.isUnit_iff.mp (h₂ k₁ hk1_dvd)
  have hk2 : k₂ = 1 := Nat.isUnit_iff.mp (h₁ k₂ hk2_dvd)
  rw [hk1, hk2] at hred
  simpa using hred

lemma eq_of_squarefree_rat_sq_ratio {a₁ a₂ : ℕ} {q : ℚ}
    (h₁ : Squarefree a₁) (h₂ : Squarefree a₂)
    (heq : (a₁ : ℚ) = (a₂ : ℚ) * q ^ 2) :
    a₁ = a₂ := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq_eq] at heq
  have hq_clear : (a₁ : ℚ) * (q.den : ℚ) ^ 2 = (a₂ : ℚ) * (q.num : ℚ) ^ 2 := by
    field_simp [hden_ne] at heq ⊢
    linarith
  have hz : (a₁ : ℤ) * (q.den : ℤ) ^ 2 = (a₂ : ℤ) * q.num ^ 2 := by
    exact_mod_cast hq_clear
  have hnat : a₁ * q.den ^ 2 = a₂ * q.num.natAbs ^ 2 := by
    have h1 := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  exact eq_of_squarefree_mul_sq_eq h₁ h₂ q.pos.ne' hnat

/-- A point of exact order 4 on `E^a(ℚ)` produces a root `u = x / a` of `div4Poly E`
together with a nonzero rational `t = y / a` satisfying `t² = a * (u³ + A u + B)`. -/
lemma exists_root_of_exact_order_four (E : RatEllipticCurve) {a : ℕ} (ha : a ≠ 0)
    (P : (E.quadraticTwist (a : ℤ)).Point)
    (h4 : (4 : ℕ) • P = 0) (h2 : (2 : ℕ) • P ≠ 0) :
    ∃ u ∈ (div4Poly E).roots.toFinset,
      ∃ t : ℚ, t ≠ 0 ∧ t ^ 2 = (a : ℚ) * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) := by
  have hqa : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  cases P with
  | zero =>
    exfalso
    rw [← Point.zero_def] at h2
    exact h2 (nsmul_zero 2)
  | some x y hns =>
    let W : Affine ℚ := E.quadraticTwist (a : ℤ)
    have ha1 : W.a₁ = 0 := rfl
    have ha2 : W.a₂ = 0 := rfl
    have ha3 : W.a₃ = 0 := rfl
    have hy : y ≠ 0 := by
      intro hy0
      subst hy0
      exact h2 (two_smul_eq_zero_of_y_eq_zero ha1 ha3 hns)
    have hny : y ≠ W.negY x y := by
      simp only [Affine.negY, ha1, ha3, zero_mul, sub_zero]
      intro h
      exact hy (by linarith)
    have hadd := Point.add_of_Y_ne (h₁ := hns) (h₂ := hns) hny
    have h22 : (2 : ℕ) • (Point.some x y hns + Point.some x y hns) = 0 := by
      rw [← two_nsmul, ← mul_nsmul]
      exact h4
    rw [hadd] at h22
    have hy2 : W.addY x x y (W.slope x x y y) = 0 :=
      y_eq_zero_of_two_smul_eq_zero ha1 ha3 h22
    -- Unfold `slope`, `addX`, `addY` for short Weierstrass curve `W`
    let L := W.slope x x y y
    have hL : L = (3 * x ^ 2 + (a : ℚ) ^ 2 * (E.A : ℚ)) / (2 * y) := by
      have hny' : y ≠ -y - W.a₁ * x - W.a₃ := by
        simpa [Affine.negY] using hny
      dsimp [L, Affine.slope]
      rw [if_pos rfl, if_neg hny']
      simp only [W, RatEllipticCurve.quadraticTwist, zero_mul, sub_zero, Int.cast_natCast]
      ring
    have hX2 : W.addX x x L = L ^ 2 - 2 * x := by
      simp [Affine.addX, ha1, ha2]
      ring
    have hY2_eq : L * (L ^ 2 - 3 * x) + y = 0 := by
      change W.addY x x y L = 0 at hy2
      simp only [Affine.addY, Affine.negY, Affine.negAddY, ha1, ha3, zero_mul, sub_zero] at hy2
      rw [hX2] at hy2
      linarith
    -- Curve equation for `(x, y)` on `W`
    have heqW : y ^ 2 = x ^ 3 + (a : ℚ) ^ 2 * (E.A : ℚ) * x + (a : ℚ) ^ 3 * (E.B : ℚ) := by
      have h1 := hns.1
      rw [equation_iff] at h1
      simp only [RatEllipticCurve.quadraticTwist, zero_mul, add_zero, Int.cast_natCast] at h1
      linarith
    let u : ℚ := x / (a : ℚ)
    let t : ℚ := y / (a : ℚ)
    have hx_eq : x = (a : ℚ) * u := by
      dsimp [u]
      field_simp [hqa]
    have ht_ne : t ≠ 0 := div_ne_zero hy hqa
    have ht_sq : t ^ 2 = (a : ℚ) * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) := by
      dsimp [t]
      rw [div_pow, heqW, hx_eq]
      field_simp [hqa]
    have hpoly_zero : (div4Poly E).eval u = 0 := by
      rw [div4Poly_eval]
      have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
      have hclear : (3 * x ^ 2 + (a : ℚ) ^ 2 * (E.A : ℚ)) ^ 3 -
          12 * x * (3 * x ^ 2 + (a : ℚ) ^ 2 * (E.A : ℚ)) * y ^ 2 + 8 * y ^ 4 = 0 := by
        rw [hL] at hY2_eq
        field_simp [h2y] at hY2_eq
        linarith
      have hfactor : (a : ℚ) ^ 6 *
          ((3 * u ^ 2 + (E.A : ℚ)) ^ 3 -
            12 * u * (3 * u ^ 2 + (E.A : ℚ)) * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) +
            8 * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) ^ 2) = 0 := by
        have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
        have hid : (a : ℚ) ^ 6 *
            ((3 * u ^ 2 + (E.A : ℚ)) ^ 3 -
              12 * u * (3 * u ^ 2 + (E.A : ℚ)) * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) +
              8 * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) ^ 2) =
            (3 * x ^ 2 + (a : ℚ) ^ 2 * (E.A : ℚ)) ^ 3 -
            12 * x * (3 * x ^ 2 + (a : ℚ) ^ 2 * (E.A : ℚ)) * y ^ 2 + 8 * y ^ 4 := by
          rw [hy4, heqW, hx_eq]
          ring
        rw [hid, hclear]
      exact (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero 6 hqa)
    refine ⟨u, ?_, t, ht_ne, ht_sq⟩
    rw [Multiset.mem_toFinset, mem_roots (div4Poly_ne_zero E), IsRoot.def]
    exact hpoly_zero

end OMA.P_Goldfeld_R1_H1_R2_H1_R1_H1

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R2_H1_R1.H1 := by
  intro E
  open OMA.P_Goldfeld_R1_H1_R2_H1_R1_H1 in
  let S : Set ℕ := {a : ℕ | Squarefree a ∧
    ∃ P : (E.quadraticTwist (a : ℤ)).Point, (4 : ℕ) • P = 0 ∧ (2 : ℕ) • P ≠ 0}
  let fiber (u : ℚ) : Set ℕ :=
    {a : ℕ | Squarefree a ∧
      ∃ t : ℚ, t ≠ 0 ∧ t ^ 2 = (a : ℚ) * (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ))}
  have hsub : S ⊆ ⋃ u ∈ ((div4Poly E).roots.toFinset : Set ℚ), fiber u := by
    intro a ⟨hsqf, P, h4, h2⟩
    obtain ⟨u, hu, t, ht_ne, ht_sq⟩ :=
      exists_root_of_exact_order_four E hsqf.ne_zero P h4 h2
    exact Set.mem_biUnion hu ⟨hsqf, t, ht_ne, ht_sq⟩
  refine ((Finset.finite_toSet (div4Poly E).roots.toFinset).biUnion fun u _ => ?_).subset hsub
  refine Set.Subsingleton.finite fun a₁ ⟨hsqf₁, t₁, ht₁, heq₁⟩ a₂ ⟨hsqf₂, t₂, ht₂, heq₂⟩ => ?_
  have hc_ne : u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ) ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at heq₁
    exact ht₁ (sq_eq_zero_iff.mp heq₁)
  have hratio : (a₁ : ℚ) = (a₂ : ℚ) * (t₁ / t₂) ^ 2 := by
    have h1 : (a₁ : ℚ) = t₁ ^ 2 / (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) :=
      (eq_div_iff hc_ne).mpr heq₁.symm
    have h2 : (a₂ : ℚ) = t₂ ^ 2 / (u ^ 3 + (E.A : ℚ) * u + (E.B : ℚ)) :=
      (eq_div_iff hc_ne).mpr heq₂.symm
    rw [h1, h2]
    field_simp [hc_ne, ht₂]
  exact eq_of_squarefree_rat_sq_ratio hsqf₁ hsqf₂ hratio
