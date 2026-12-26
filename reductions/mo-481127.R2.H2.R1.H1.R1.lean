import OMAReductions.R_mo_481127_R2_H2_R1

-- Reduction mo-481127.R2.H2.R1.H1.R1 of step mo-481127.R2.H2.R1.H1
-- Credit: @erubboli

/-!
The genus-two quotient Y² = 1 + 15 X⁵ from the original question
(https://mathoverflow.net/questions/481127), with X = A/D² = yz/x²
and Y = B/D⁵ = 1 + 3(y/x)⁵. We leave two rational-point exclusions,
expressed using integer numerators and a common weighted denominator.
Both have D a unit at 5, X ≡ 1 mod 5 and Y ≡ 4 mod 125.

The direction u < v matters: the weighted linear mean lies strictly below
z, so comparison of fifth powers forces 13y > -12x, even for mixed signs.
In particular x is positive. On the negative-y branch, positive X can
only occur for negative z, in which case X < 24/169. The bounds exclude
the elementary rational points (0, ±1) and (1, ±4).
-/

namespace OMA.R_mo_481127_R2_H2_R1_H1_R1

/-- Rational points with 0 < X < 1 and 1 < Y < 4 in the specified residue class. -/
def H1 : Prop := ∀ D A B : ℤ, 0 < D → ¬ 5 ∣ D → 5 ∣ A - D^2 → 125 ∣ B - 4*D^5 →
    0 < A → A < D^2 → D^5 < B → B < 4*D^5 → B^2 ≠ D^10 + 15*A^5

/-- Rational points with Y below 1 and nonzero X in the small-X region. -/
def H2 : Prop := ∀ D A B : ℤ, 0 < D → ¬ 5 ∣ D → 5 ∣ A - D^2 → 125 ∣ B - 4*D^5 →
    A ≠ 0 → 169*A < 24*D^2 → -2*D^5 < B → B < D^5 → B^2 ≠ D^10 + 15*A^5

lemma shape (x y z : ℤ) (h : 2*x^5 + 3*y^5 = 5*z^5) (hg : 2*x+3*y < 5*z)
    (hxy : y < x) : -12*x < 13*y := by
  have h5 : (2*x+3*y)^5 < (5*z)^5 := (show Odd 5 by decide).strictMono_pow hg
  let d := x-y
  let s := x+y
  have hd : 0 < d := sub_pos.mpr hxy
  have eq : 32*((5*z)^5 - (2*x+3*y)^5) =
      624*d^4*(25*s-d) + 6000*d^2*s^2*(5*s-d) := by
    unfold d s
    linear_combination -20000*h
  by_contra! hn
  have h1 : 25*s-d ≤ 0 := by unfold s d; omega
  have h2 : 5*s-d ≤ 0 := by unfold s d; omega
  have ha := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 624*d^4) h1
  have hb := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 6000*d^2*s^2) h2
  linarith only [ha,hb,eq,h5]

lemma quintic_projection (h₁ : H1) (h₂ : H2) (x y z : ℤ) (h : 2*x^5 + 3*y^5 = 5*z^5)
    (hg : 2*x+3*y < 5*z) (hyz : y < z) (hzx : z < x)
    (hx : ¬ 5 ∣ x) (hy : y ≠ 0) (hz : z ≠ 0)
    (hA : 5 ∣ y*z-x^2) (hB : 125 ∣ (x^5+3*y^5) - 4*x^5) : False := by
  have hs := shape x y z h hg (hyz.trans hzx)
  have hx0 : 0 < x := by omega
  have hpow : (x^5+3*y^5)^2 = x^10 + 15*(y*z)^5 := by
    linear_combination 3*y^5*h
  have hmono := (show Odd 5 by decide).strictMono_pow (R := ℤ)
  rcases lt_or_gt_of_ne hy with hy0 | hy0
  · have ht : 169*(y*z) < 24*x^2 := by
      have hzz : -2*x < 13*z := by omega
      nlinarith only [mul_lt_mul_of_neg_left hzz hy0,mul_lt_mul_of_pos_right hs hx0]
    have hl := hmono (show -x < y by omega)
    have hu := hmono hy0
    apply h₂ x (y*z) (x^5+3*y^5) hx0 hx hA hB (mul_ne_zero hy hz) ht _ _ hpow
    · linarith only [hl]
    · norm_num at hu; linarith only [hu]
  · have hz0 := hy0.trans hyz
    have hlt : y*z < x^2 := by
      rw [sq]
      exact mul_lt_mul (hyz.trans hzx) hzx.le hz0 hx0.le
    apply h₁ x (y*z) (x^5+3*y^5) hx0 hx hA hB (mul_pos hy0 hz0) hlt _ _ hpow
    · linarith only [pow_pos hy0 5]
    · linarith only [hmono (hyz.trans hzx)]

theorem main : H1 → H2 → OMA.R_mo_481127_R2_H2_R1.H1 := by
  intro h₁ h₂ u v z hu huv hz hc he
  have hd : (25 : ℤ) ∣ u-v := by simpa using (hc 0).mpr (by simp)
  obtain ⟨k,hk⟩ := hd
  have h : 2*(z+15*u)^5 + 3*(z-10*v)^5 = 5*z^5 := by linear_combination 150*he
  apply quintic_projection h₁ h₂ (z+15*u) (z-10*v) z h (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  · refine ⟨-2*v*z - 6*u*z - 45*u^2,?_⟩
    ring
  · have hy : z-10*v = (z+15*u) + 25*(10*k-u) := by omega
    rw [hy]
    generalize z+15*u = x
    generalize 10*k-u = t
    refine ⟨3*t*(x^4 + 50*x^3*t + 1250*x^2*t^2 + 15625*x*t^3 + 78125*t^4),?_⟩
    ring

end OMA.R_mo_481127_R2_H2_R1_H1_R1
