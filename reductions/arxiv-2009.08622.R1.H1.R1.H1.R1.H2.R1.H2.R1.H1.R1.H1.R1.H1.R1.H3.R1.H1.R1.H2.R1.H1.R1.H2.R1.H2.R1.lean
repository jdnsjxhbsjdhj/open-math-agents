import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the parity step in the quadratic field `M = K[X]/(q)`, `q = X² + r X + (r² + A)`,
`K = ℚ(T)`, `ι : ℤ[T] → K`.  Write `W = x + y α` (`α` the root of `q`),
`n = N(W) = x² - r x y + (r² + A) y²`, `s = Tr(W) = 2x - r y`, so `Tr(W²) = s² - 2n` and
`s² - 4n = δ y²` with `δ = -3 r² - 4 A`.
H1 (integral root): `r = ι r₀` with `r₀ ∈ ℤ[T]`, and `δ₀ = -3 r₀² - 4 A₀ ≠ 0`.
H2 (trace and norm): `N(b E⁻¹) = b² n² / q₁²`, `N(b E) = b² q₁² / n²` and
`Tr(b E⁻¹) = b (s² - 2n) / q₁` lie in `ℤ[T]`.
H3 (arithmetic modulo `p`): these three relations force `v_p(q₁)` even when `p` is odd and
`δ₀ ≢ 0 (mod p)`.  Proof idea: remove the powers of `p` from `x, y` and their denominator;
if `v_p(q₁)` is odd then modulo `p`: `n ≡ 0`, `s ≡ 0`, `δ y² ≡ 0`, so `x ≡ y ≡ 0`.
The file proves the parity step with `N₂ = 2 · |content(δ₀)|`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- The root `r` of `g` lies in `ℤ[T]`, and the discriminant `δ₀` of `q` is nonzero. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∀ r : RatFunc ℚ, g.IsRoot r →
    ∃ r₀ : ℤ[X], (algebraMap ℚ[X] (RatFunc ℚ)) (r₀.map (Int.castRingHom ℚ)) = r ∧
      -3 * r₀ ^ 2 - 4 * P.1 ≠ 0

/-- Trace and norm relations in coordinates `W = x + y α`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∀ r : RatFunc ℚ, g.IsRoot r →
    let q : (RatFunc ℚ)[X] := X ^ 2 + C r * X + C (r ^ 2 + (genericCurve P).a₄)
    let φ : ℤ[X] →+* AdjoinRoot q := (AdjoinRoot.of q).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ q₁ : ℚ, q₁ ≠ 0 →
      ∀ E E' W : AdjoinRoot q, ∀ b : ℤ[X],
        E * E' = 1 →
        φ.IsIntegralElem (φ b * E) → φ.IsIntegralElem (φ b * E') →
        algebraMap ℚ (AdjoinRoot q) q₁ = E * W ^ 2 →
        ∃ x y : RatFunc ℚ, ∃ F₁ F₂ F₃ : ℤ[X],
          x ^ 2 - r * x * y + (r ^ 2 + (genericCurve P).a₄) * y ^ 2 ≠ 0 ∧
          (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 2 *
              (x ^ 2 - r * x * y + (r ^ 2 + (genericCurve P).a₄) * y ^ 2) ^ 2 =
            (q₁ : RatFunc ℚ) ^ 2 * (algebraMap ℚ[X] (RatFunc ℚ)) (F₁.map (Int.castRingHom ℚ)) ∧
          (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 2 * (q₁ : RatFunc ℚ) ^ 2 =
            (x ^ 2 - r * x * y + (r ^ 2 + (genericCurve P).a₄) * y ^ 2) ^ 2 *
              (algebraMap ℚ[X] (RatFunc ℚ)) (F₂.map (Int.castRingHom ℚ)) ∧
          (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) *
              ((2 * x - r * y) ^ 2 -
                2 * (x ^ 2 - r * x * y + (r ^ 2 + (genericCurve P).a₄) * y ^ 2)) =
            (q₁ : RatFunc ℚ) * (algebraMap ℚ[X] (RatFunc ℚ)) (F₃.map (Int.castRingHom ℚ))

/-- Arithmetic modulo `p` in `ℤ[T]`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ r₀ A₀ : ℤ[X],
    (-3 * r₀ ^ 2 - 4 * A₀).map (Int.castRingHom (ZMod p)) ≠ 0 →
    ∀ q₁ : ℚ, q₁ ≠ 0 → ∀ x y : RatFunc ℚ, ∀ b F₁ F₂ F₃ : ℤ[X],
      b.map (Int.castRingHom (ZMod p)) ≠ 0 →
      ∀ r A : RatFunc ℚ,
        (algebraMap ℚ[X] (RatFunc ℚ)) (r₀.map (Int.castRingHom ℚ)) = r →
        (algebraMap ℚ[X] (RatFunc ℚ)) (A₀.map (Int.castRingHom ℚ)) = A →
        x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2 ≠ 0 →
        (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 2 *
            (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) ^ 2 =
          (q₁ : RatFunc ℚ) ^ 2 * (algebraMap ℚ[X] (RatFunc ℚ)) (F₁.map (Int.castRingHom ℚ)) →
        (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 2 * (q₁ : RatFunc ℚ) ^ 2 =
          (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2) ^ 2 *
            (algebraMap ℚ[X] (RatFunc ℚ)) (F₂.map (Int.castRingHom ℚ)) →
        (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) *
            ((2 * x - r * y) ^ 2 - 2 * (x ^ 2 - r * x * y + (r ^ 2 + A) * y ^ 2)) =
          (q₁ : RatFunc ℚ) * (algebraMap ℚ[X] (RatFunc ℚ)) (F₃.map (Int.castRingHom ℚ)) →
        Even (padicValRat p q₁)

theorem main : H1 → H2 → H3 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 P hP g hcard r hroot q φ
  obtain ⟨r₀, hr₀, hδ⟩ := h1 P hP hcard r hroot
  have hc0 : (-3 * r₀ ^ 2 - 4 * P.1).content ≠ 0 := by
    rwa [Ne, Polynomial.content_eq_zero_iff]
  refine ⟨2 * (-3 * r₀ ^ 2 - 4 * P.1).content.natAbs,
    Nat.mul_pos two_pos (Int.natAbs_pos.mpr hc0), ?_⟩
  intro p hp hpN q₁ hq₁ E E' W b hEE hb hi hi' hc
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpN (dvd_mul_right 2 _)
  have hδp : (-3 * r₀ ^ 2 - 4 * P.1).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    apply hpN
    apply Dvd.dvd.mul_left
    apply Int.ofNat_dvd_left.mp
    rw [Polynomial.dvd_content_iff_C_dvd, Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have h := congrArg (fun f => f.coeff i) h0
    simp only [coeff_map, coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h
  obtain ⟨x, y, F₁, F₂, F₃, hn, e₁, e₂, e₃⟩ := h2 P hP hcard r hroot q₁ hq₁ E E' W b hEE hi hi' hc
  exact h3 p hp hp2 r₀ P.1 hδp q₁ hq₁ x y b F₁ F₂ F₃ hb r (genericCurve P).a₄ hr₀ rfl hn e₁ e₂ e₃

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
