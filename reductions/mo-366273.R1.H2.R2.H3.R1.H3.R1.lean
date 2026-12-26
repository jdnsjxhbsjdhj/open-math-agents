import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.R1.H3.

We split the remaining generic integers into four parts:
- H1: the extended finite base 1000 < |m| <= 3000 with m != -1058 (3999 integers).
- H2: five unified small-parameter and constant-total-sum infinite families
  (|z| <= 10 even/odd, |u| <= 6 even/odd, and |x + y + z| <= 6 binary cubic norms).
- H3: three general cube-and-square-scaled polynomial-Pell master families
  (even-sum, odd-sum, and shifted asymmetric even-sum).
- H4: the strictly smaller generic residual (m = -1058 or |m| > 3000) outside
  all previous and new infinite families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 1000 < |m| <= 3000 except m = -1058. -/
def H1 : Prop :=
  ∀ m : ℤ, 1000 < |m| → |m| ≤ 3000 → m ≠ -1058 →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Five unified small-parameter and constant-total-sum infinite families. -/
def H2 : Prop :=
  (∀ z u v m : ℤ, |z| ≤ 10 →
    2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ z u w m : ℤ, |z| ≤ 10 →
    2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1) →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ z u v m : ℤ, |u| ≤ 6 →
    2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ z u w m : ℤ, |u| ≤ 6 →
    2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1) →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ c x y m : ℤ, |c| ≤ 6 →
    2 * m = g x + g y + g (c - x - y) →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2)

/-- Three general cube-and-square-scaled polynomial-Pell master families. -/
def H3 : Prop :=
  (∀ u c q al z0 v1 T wv m : ℤ,
    2 * (3 * u - 1) = c * q ^ 2 * al ^ 3 →
    3 * z0 - 1 = -2 * al * v1 →
    q * wv = c * T ^ 3 + v1 * T →
    2 * m = 2 * g u + g z0 + c * al * (al ^ 2 * v1 ^ 2 - z0 * (3 * z0 - 2)) * T ^ 2 →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ u c q al z0 v1 T w m : ℤ,
    6 * u + 1 = c * q ^ 2 * al ^ 3 →
    3 * z0 - 1 = -al * v1 →
    q * (2 * w + 1) = 2 * c * T ^ 3 + v1 * T →
    8 * m = 4 * g z0 + 4 * g (u + 1) + 4 * g u - (6 * u + 1) +
      c * al * (al ^ 2 * v1 ^ 2 - 12 * z0 ^ 2 + 8 * z0) * T ^ 2 →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2) ∧
  (∀ u c q al z0 z1 v0 v1 v2 T wv m : ℤ,
    2 * (3 * u - 1) = c * q ^ 2 * al ^ 3 →
    q * wv = c * T ^ 3 + v2 * T ^ 2 + v1 * T + v0 →
    2 * al * v2 + 3 * z1 = 0 →
    2 * al ^ 2 * c * v1 + al ^ 2 * v2 ^ 2 + 3 * al * c * z0 - al * c - 3 * z1 ^ 2 = 0 →
    2 * al ^ 3 * c ^ 2 * v0 + 2 * al ^ 3 * c * v1 * v2 -
      6 * al * c * z0 * z1 + 2 * al * c * z1 + z1 ^ 3 = 0 →
    2 * m =
      (2 * al ^ 3 * c * v0 * v2 + al ^ 3 * c * v1 ^ 2 - 3 * al * c * z0 ^ 2 +
        2 * al * c * z0 + 3 * z0 * z1 ^ 2 - z1 ^ 2) * T ^ 2 +
      (2 * al ^ 3 * c * v0 * v1 + 3 * z0 ^ 2 * z1 - 2 * z0 * z1) * T +
      (al ^ 3 * c * v0 ^ 2 + 2 * g u + g z0) →
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2)

/-- Remaining generic integers (m = -1058 or |m| > 3000) outside all families. -/
def H4 : Prop :=
  ∀ m : ℤ, (m = -1058 ∨ 3000 < |m|) →
    (∀ z v : ℤ, 2 * m ≠ g z + 2 * g v) →
    (∀ u b : ℤ, 2 * m ≠ 4 * u ^ 2 + (4 * b - 2) * u - b ^ 3 - b) →
    (∀ z u v : ℤ, |z| ≤ 10 →
      2 * m ≠ g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 ∧
      2 * m ≠ g z + g (u + 1) + g u + (6 * u + 1) * v * (v + 1)) →
    (∀ z u v : ℤ, |u| ≤ 6 →
      2 * m ≠ g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 ∧
      2 * m ≠ g z + g (u + 1) + g u + (6 * u + 1) * v * (v + 1)) →
    (∀ c x y : ℤ, |c| ≤ 6 → 2 * m ≠ g x + g y + g (c - x - y)) →
    (∀ u c q al z0 v1 T wv : ℤ,
      2 * (3 * u - 1) = c * q ^ 2 * al ^ 3 →
      3 * z0 - 1 = -2 * al * v1 →
      q * wv = c * T ^ 3 + v1 * T →
      2 * m ≠ 2 * g u + g z0 + c * al * (al ^ 2 * v1 ^ 2 - z0 * (3 * z0 - 2)) * T ^ 2) →
    (∀ u c q al z0 v1 T w : ℤ,
      6 * u + 1 = c * q ^ 2 * al ^ 3 →
      3 * z0 - 1 = -al * v1 →
      q * (2 * w + 1) = 2 * c * T ^ 3 + v1 * T →
      8 * m ≠ 4 * g z0 + 4 * g (u + 1) + 4 * g u - (6 * u + 1) +
        c * al * (al ^ 2 * v1 ^ 2 - 12 * z0 ^ 2 + 8 * z0) * T ^ 2) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_366273_R1_H2_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4 m hgt _hfam1 _hfam2 hfam3 hfix _hodd _hsq
  by_cases hbase : |m| ≤ 3000 ∧ m ≠ -1058
  · exact h1 m hgt hbase.1 hbase.2
  · by_cases hsz : ∃ z u v : ℤ, |z| ≤ 10 ∧
        (2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 ∨
         2 * m = g z + g (u + 1) + g u + (6 * u + 1) * v * (v + 1))
    · rcases hsz with ⟨z, u, v, hz, h | h⟩
      · exact h2.1 z u v m hz h
      · exact h2.2.1 z u v m hz h
    · by_cases hsu : ∃ z u v : ℤ, |u| ≤ 6 ∧
          (2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 ∨
           2 * m = g z + g (u + 1) + g u + (6 * u + 1) * v * (v + 1))
      · rcases hsu with ⟨z, u, v, hu, h | h⟩
        · exact h2.2.2.1 z u v m hu h
        · exact h2.2.2.2.1 z u v m hu h
      · by_cases hcs : ∃ c x y : ℤ, |c| ≤ 6 ∧ 2 * m = g x + g y + g (c - x - y)
        · rcases hcs with ⟨c, x, y, hc, h⟩
          exact h2.2.2.2.2 c x y m hc h
        · by_cases hme : ∃ u c q al z0 v1 T wv : ℤ,
              2 * (3 * u - 1) = c * q ^ 2 * al ^ 3 ∧
              3 * z0 - 1 = -2 * al * v1 ∧
              q * wv = c * T ^ 3 + v1 * T ∧
              2 * m = 2 * g u + g z0 + c * al * (al ^ 2 * v1 ^ 2 - z0 * (3 * z0 - 2)) * T ^ 2
          · rcases hme with ⟨u, c, q, al, z0, v1, T, wv, hu, hz, hw, hm⟩
            exact h3.1 u c q al z0 v1 T wv m hu hz hw hm
          · by_cases hmo : ∃ u c q al z0 v1 T w : ℤ,
                6 * u + 1 = c * q ^ 2 * al ^ 3 ∧
                3 * z0 - 1 = -al * v1 ∧
                q * (2 * w + 1) = 2 * c * T ^ 3 + v1 * T ∧
                8 * m = 4 * g z0 + 4 * g (u + 1) + 4 * g u - (6 * u + 1) +
                  c * al * (al ^ 2 * v1 ^ 2 - 12 * z0 ^ 2 + 8 * z0) * T ^ 2
            · rcases hmo with ⟨u, c, q, al, z0, v1, T, w, hu, hz, hw, hm⟩
              exact h3.2.1 u c q al z0 v1 T w m hu hz hw hm
            · by_cases hms : ∃ u c q al z0 z1 v0 v1 v2 T wv : ℤ,
                  2 * (3 * u - 1) = c * q ^ 2 * al ^ 3 ∧
                  q * wv = c * T ^ 3 + v2 * T ^ 2 + v1 * T + v0 ∧
                  2 * al * v2 + 3 * z1 = 0 ∧
                  2 * al ^ 2 * c * v1 + al ^ 2 * v2 ^ 2 + 3 * al * c * z0 - al * c - 3 * z1 ^ 2 = 0 ∧
                  2 * al ^ 3 * c ^ 2 * v0 + 2 * al ^ 3 * c * v1 * v2 -
                    6 * al * c * z0 * z1 + 2 * al * c * z1 + z1 ^ 3 = 0 ∧
                  2 * m =
                    (2 * al ^ 3 * c * v0 * v2 + al ^ 3 * c * v1 ^ 2 - 3 * al * c * z0 ^ 2 +
                      2 * al * c * z0 + 3 * z0 * z1 ^ 2 - z1 ^ 2) * T ^ 2 +
                    (2 * al ^ 3 * c * v0 * v1 + 3 * z0 ^ 2 * z1 - 2 * z0 * z1) * T +
                    (al ^ 3 * c * v0 ^ 2 + 2 * g u + g z0)
              · rcases hms with ⟨u, c, q, al, z0, z1, v0, v1, v2, T, wv, hu, hw, ha, hb, hc, hm⟩
                exact h3.2.2 u c q al z0 z1 v0 v1 v2 T wv m hu hw ha hb hc hm
              · have hrem : m = -1058 ∨ 3000 < |m| := by
                  by_cases hm1 : m = -1058
                  · exact Or.inl hm1
                  · right
                    by_contra hle
                    exact hbase ⟨not_lt.mp hle, hm1⟩
                have hv0 : ∀ z v : ℤ, 2 * m ≠ g z + 2 * g v := fun z v => (hfix z v).2.2.1
                push_neg at hsz hsu hcs hme hmo
                exact h4 m hrem hv0 hfam3 hsz hsu hcs hme hmo

end OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1
