import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.R1.H4.

We split the remaining generic integers into four parts:
- H1: the extended finite base 3000 < |m| <= 6000 excluding {-5090, 3565, 5320} (5997 integers).
- H2: six unified fixed-difference and expanded small-parameter infinite families
  (|x - y| <= 20, |z| <= 25 even/odd, |u| <= 15 even/odd, and |x + y + z| <= 15).
- H3: two full shifted asymmetric polynomial-Pell master families (both even-sum and odd-sum),
  strictly generalizing the symmetric polynomial-Pell families in H4.
- H4: the strictly smaller generic residual (m in {-1058, -5090, 3565, 5320} or |m| > 6000)
  outside all previous and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 3000 < |m| <= 6000 except m in {-5090, 3565, 5320}. -/
def H1 : Prop :=
  ∀ m : ℤ, 3000 < |m| → |m| ≤ 6000 → m ≠ -5090 → m ≠ 3565 → m ≠ 5320 →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Six unified fixed-difference and expanded small-parameter infinite families. -/
def H2 : Prop :=
  (∀ z x d m : ℤ, |d| ≤ 20 →
    2 * m = g z + g x + g (x + d) →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ z u v m : ℤ, |z| ≤ 25 →
    2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ z u w m : ℤ, |z| ≤ 25 →
    2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1) →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ z u v m : ℤ, |u| ≤ 15 →
    2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ z u w m : ℤ, |u| ≤ 15 →
    2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1) →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ c x y m : ℤ, |c| ≤ 15 →
    2 * m = g x + g y + g (c - x - y) →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2)

/-- Two full shifted asymmetric polynomial-Pell master families (even-sum and odd-sum). -/
def H3 : Prop :=
  (∀ u c q a z0 z1 v0 v1 v2 T w m : ℤ,
    2*(3*u-1) = c*q^2*a^3 → q*w = c*T^3+v2*T^2+v1*T+v0 →
    2*a*v2+3*z1 = 0 →
    2*a^2*c*v1+a^2*v2^2+3*a*c*z0-a*c-3*z1^2 = 0 →
    2*a^3*c^2*v0+2*a^3*c*v1*v2-6*a*c*z0*z1+2*a*c*z1+z1^3 = 0 →
    2*m = (2*a^3*c*v0*v2+a^3*c*v1^2-3*a*c*z0^2+2*a*c*z0+3*z0*z1^2-z1^2)*T^2 +
      (2*a^3*c*v0*v1+3*z0^2*z1-2*z0*z1)*T + (a^3*c*v0^2+2*g u+g z0) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2) ∧
  (∀ u c q a z0 z1 v0 v1 v2 T w m : ℤ,
    6*u+1 = c*q^2*a^3 → q*(2*w+1) = 2*c*T^3+v2*T^2+v1*T+v0 →
    a*v2+3*z1 = 0 →
    4*a^2*c*v1+a^2*v2^2+12*a*c*z0-4*a*c-12*z1^2 = 0 →
    2*a^3*c^2*v0+a^3*c*v1*v2-12*a*c*z0*z1+4*a*c*z1+2*z1^3 = 0 →
    8*m = 4*g (u+1)+4*g u-(6*u+1) +
      (2*a^3*c*v0*v2+a^3*c*v1^2-12*a*c*z0^2+8*a*c*z0+12*z0*z1^2-4*z1^2)*T^2 +
      2*(a^3*c*v0*v1+6*z0^2*z1-4*z0*z1)*T + (a^3*c*v0^2+4*g z0) →
    ∃ z' u' v' : ℤ, 2*m = g z'+2*g u'+2*(3*u'-1)*v'^2)

/-- Remaining generic integers outside the extended base and all infinite families. -/
def H4 : Prop :=
  ∀ m : ℤ, (m = -1058 ∨ m = -5090 ∨ m = 3565 ∨ m = 5320 ∨ 6000 < |m|) →
    (∀ u b : ℤ, 2*m ≠ 4*u^2+(4*b-2)*u-b^3-b) →
    (∀ z x d : ℤ, |d| ≤ 20 → 2*m ≠ g z+g x+g (x+d)) →
    (∀ z u v : ℤ, |z| ≤ 25 →
      2*m ≠ g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m ≠ g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
    (∀ z u v : ℤ, |u| ≤ 15 →
      2*m ≠ g z+2*g u+2*(3*u-1)*v^2 ∧ 2*m ≠ g z+g (u+1)+g u+(6*u+1)*v*(v+1)) →
    (∀ c x y : ℤ, |c| ≤ 15 → 2*m ≠ g x+g y+g (c-x-y)) →
    (∀ u c q a z0 z1 v0 v1 v2 T w : ℤ,
      2*(3*u-1) = c*q^2*a^3 → q*w = c*T^3+v2*T^2+v1*T+v0 →
      2*a*v2+3*z1 = 0 →
      2*a^2*c*v1+a^2*v2^2+3*a*c*z0-a*c-3*z1^2 = 0 →
      2*a^3*c^2*v0+2*a^3*c*v1*v2-6*a*c*z0*z1+2*a*c*z1+z1^3 = 0 →
      2*m ≠ (2*a^3*c*v0*v2+a^3*c*v1^2-3*a*c*z0^2+2*a*c*z0+3*z0*z1^2-z1^2)*T^2 +
        (2*a^3*c*v0*v1+3*z0^2*z1-2*z0*z1)*T + (a^3*c*v0^2+2*g u+g z0)) →
    (∀ u c q a z0 z1 v0 v1 v2 T w : ℤ,
      6*u+1 = c*q^2*a^3 → q*(2*w+1) = 2*c*T^3+v2*T^2+v1*T+v0 →
      a*v2+3*z1 = 0 →
      4*a^2*c*v1+a^2*v2^2+12*a*c*z0-4*a*c-12*z1^2 = 0 →
      2*a^3*c^2*v0+a^3*c*v1*v2-12*a*c*z0*z1+4*a*c*z1+2*z1^3 = 0 →
      8*m ≠ 4*g (u+1)+4*g u-(6*u+1) +
        (2*a^3*c*v0*v2+a^3*c*v1^2-12*a*c*z0^2+8*a*c*z0+12*z0*z1^2-4*z1^2)*T^2 +
        2*(a^3*c*v0*v1+6*z0^2*z1-4*z0*z1)*T + (a^3*c*v0^2+4*g z0)) →
    ∃ z u v : ℤ, 2*m = g z+2*g u+2*(3*u-1)*v^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 m hdom _hv0 hfam3 _hsz _hsu _hcs _hme _hmo
  by_cases hbase : 3000 < |m| ∧ |m| ≤ 6000 ∧ m ≠ -5090 ∧ m ≠ 3565 ∧ m ≠ 5320
  · exact h1 m hbase.1 hbase.2.1 hbase.2.2.1 hbase.2.2.2.1 hbase.2.2.2.2
  · by_cases hdiff : ∃ z x d : ℤ, |d| ≤ 20 ∧ 2*m = g z+g x+g (x+d)
    · rcases hdiff with ⟨z, x, d, hd, h⟩
      exact h2.1 z x d m hd h
    · by_cases hsz2 : ∃ z u v : ℤ, |z| ≤ 25 ∧
          (2*m = g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m = g z+g (u+1)+g u+(6*u+1)*v*(v+1))
      · rcases hsz2 with ⟨z, u, v, hz, h | h⟩
        · exact h2.2.1 z u v m hz h
        · exact h2.2.2.1 z u v m hz h
      · by_cases hsu2 : ∃ z u v : ℤ, |u| ≤ 15 ∧
            (2*m = g z+2*g u+2*(3*u-1)*v^2 ∨ 2*m = g z+g (u+1)+g u+(6*u+1)*v*(v+1))
        · rcases hsu2 with ⟨z, u, v, hu, h | h⟩
          · exact h2.2.2.2.1 z u v m hu h
          · exact h2.2.2.2.2.1 z u v m hu h
        · by_cases hcs2 : ∃ c x y : ℤ, |c| ≤ 15 ∧ 2*m = g x+g y+g (c-x-y)
          · rcases hcs2 with ⟨c, x, y, hc, h⟩
            exact h2.2.2.2.2.2 c x y m hc h
          · by_cases hpe : ∃ u c q a z0 z1 v0 v1 v2 T w : ℤ,
                2*(3*u-1) = c*q^2*a^3 ∧ q*w = c*T^3+v2*T^2+v1*T+v0 ∧
                2*a*v2+3*z1 = 0 ∧
                2*a^2*c*v1+a^2*v2^2+3*a*c*z0-a*c-3*z1^2 = 0 ∧
                2*a^3*c^2*v0+2*a^3*c*v1*v2-6*a*c*z0*z1+2*a*c*z1+z1^3 = 0 ∧
                2*m = (2*a^3*c*v0*v2+a^3*c*v1^2-3*a*c*z0^2+2*a*c*z0+3*z0*z1^2-z1^2)*T^2 +
                  (2*a^3*c*v0*v1+3*z0^2*z1-2*z0*z1)*T + (a^3*c*v0^2+2*g u+g z0)
            · rcases hpe with ⟨u, c, q, a, z0, z1, v0, v1, v2, T, w, ha, hb, hc, hd, he, hm⟩
              exact h3.1 u c q a z0 z1 v0 v1 v2 T w m ha hb hc hd he hm
            · by_cases hpo : ∃ u c q a z0 z1 v0 v1 v2 T w : ℤ,
                  6*u+1 = c*q^2*a^3 ∧ q*(2*w+1) = 2*c*T^3+v2*T^2+v1*T+v0 ∧
                  a*v2+3*z1 = 0 ∧
                  4*a^2*c*v1+a^2*v2^2+12*a*c*z0-4*a*c-12*z1^2 = 0 ∧
                  2*a^3*c^2*v0+a^3*c*v1*v2-12*a*c*z0*z1+4*a*c*z1+2*z1^3 = 0 ∧
                  8*m = 4*g (u+1)+4*g u-(6*u+1) +
                    (2*a^3*c*v0*v2+a^3*c*v1^2-12*a*c*z0^2+8*a*c*z0+12*z0*z1^2-4*z1^2)*T^2 +
                    2*(a^3*c*v0*v1+6*z0^2*z1-4*z0*z1)*T + (a^3*c*v0^2+4*g z0)
              · rcases hpo with ⟨u, c, q, a, z0, z1, v0, v1, v2, T, w, ha, hb, hc, hd, he, hm⟩
                exact h3.2 u c q a z0 z1 v0 v1 v2 T w m ha hb hc hd he hm
              · have hrem : m = -1058 ∨ m = -5090 ∨ m = 3565 ∨ m = 5320 ∨ 6000 < |m| := by
                  rcases hdom with hm1 | hgt
                  · exact Or.inl hm1
                  · by_cases hm2 : m = -5090
                    · exact Or.inr (Or.inl hm2)
                    · by_cases hm3 : m = 3565
                      · exact Or.inr (Or.inr (Or.inl hm3))
                      · by_cases hm4 : m = 5320
                        · exact Or.inr (Or.inr (Or.inr (Or.inl hm4)))
                        · right; right; right; right
                          by_contra hle
                          exact hbase ⟨hgt, not_lt.mp hle, hm2, hm3, hm4⟩
                push_neg at hdiff hsz2 hsu2 hcs2 hpe hpo
                exact h4 m hrem hfam3 hdiff hsz2 hsu2 hcs2 hpe hpo

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1
