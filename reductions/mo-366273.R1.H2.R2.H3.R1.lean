import OMAReductions.R_mo_366273_R1_H2_R2

-- Credit: @bigdegenenergy

/-!
Further reduction of mo-366273.R1.H2.R2.H3.

We split the remaining generic integers into three parts:
- H1: the extended finite base 500 < |m| <= 1000.
- H2: eleven new infinite families of representable half-values, combining eight
  two-variable fixed-parameter families and three three-parameter polynomial-Pell
  families (odd-sum Pell and negative/positive square-scaled Pell).
- H3: the strictly smaller generic residual |m| > 1000 outside both the
  R1.H2.R2 families and all eleven new families.
-/

namespace OMA.R_mo_366273_R1_H2_R2_H3_R1

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

/-- Extended finite base covering 500 < |m| <= 1000. -/
def H1 : Prop :=
  ∀ m : ℤ, 500 < |m| → |m| ≤ 1000 →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Eleven new infinite fixed-parameter and polynomial-Pell families. -/
def H2 : Prop :=
  (∀ z v m : ℤ, 2 * m = g z - 2 * v ^ 2 →
    ∃ z' u v' : ℤ, 2 * m = g z' + 2 * g u + 2 * (3 * u - 1) * v' ^ 2) ∧
  (∀ z v m : ℤ, 2 * m = g z + 4 * v ^ 2 →
    ∃ z' u v' : ℤ, 2 * m = g z' + 2 * g u + 2 * (3 * u - 1) * v' ^ 2) ∧
  (∀ z u m : ℤ, 2 * m = g z + 2 * g u →
    ∃ z' u' v : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v ^ 2) ∧
  (∀ z w m : ℤ, 2 * m = g z + w * (w - 1) →
    ∃ z' u v : ℤ, 2 * m = g z' + 2 * g u + 2 * (3 * u - 1) * v ^ 2) ∧
  (∀ z v m : ℤ, 2 * m = g z + 8 + 10 * v ^ 2 →
    ∃ z' u v' : ℤ, 2 * m = g z' + 2 * g u + 2 * (3 * u - 1) * v' ^ 2) ∧
  (∀ z v m : ℤ, 2 * m = g z - 4 - 8 * v ^ 2 →
    ∃ z' u v' : ℤ, 2 * m = g z' + 2 * g u + 2 * (3 * u - 1) * v' ^ 2) ∧
  (∀ z w m : ℤ, 2 * m = g z - 2 - 5 * w * (w + 1) →
    ∃ z' u v : ℤ, 2 * m = g z' + 2 * g u + 2 * (3 * u - 1) * v ^ 2) ∧
  (∀ z w m : ℤ, 2 * m = g z + 4 + 7 * w * (w + 1) →
    ∃ z' u v : ℤ, 2 * m = g z' + 2 * g u + 2 * (3 * u - 1) * v ^ 2) ∧
  (∀ u a k m : ℤ,
    2 * m = g (2 * a) + g (u + 1) + g u -
      (6 * u + 1) * (a * (3 * a - 1) + (2 * a - 1) * (6 * a + 1) * k * (k + 1)) →
    ∃ z u' v : ℤ, 2 * m = g z + 2 * g u' + 2 * (3 * u' - 1) * v ^ 2) ∧
  (∀ r a k : ℤ,
    ∃ z u v : ℤ,
      2 * (g (-4 * r - 1) + (2 * a + 1) * (4 * a + 3) ^ 2 +
        (3 * r + 1) * (2 * a + 1) * (6 * a + 5) * k ^ 2) =
        g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2) ∧
  (∀ r a k : ℤ,
    ∃ z u v : ℤ,
      2 * (g (4 * r + 3) + (2 * a + 1) * (4 * a + 3) ^ 2 -
        (3 * r + 2) * (2 * a + 1) * (6 * a + 5) * k ^ 2) =
        g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2)

/-- Remaining generic integers |m| > 1000 outside all old and new families. -/
def H3 : Prop :=
  ∀ m : ℤ, 1000 < |m| →
    (∀ k : ℤ, m ≠ 2 * k ^ 2 ∧ m ≠ -k ^ 2 ∧ 2 * m ≠ k * (k - 1)) →
    (∀ u a k : ℤ,
      m ≠ g u + a * (2 * a + 1) ^ 2 - (3 * u - 1) * a * (3 * a + 2) * k ^ 2) →
    (∀ u b : ℤ, 2 * m ≠ 4 * u ^ 2 + (4 * b - 2) * u - b ^ 3 - b) →
    (∀ z v : ℤ,
      2 * m ≠ g z - 2 * v ^ 2 ∧
      2 * m ≠ g z + 4 * v ^ 2 ∧
      2 * m ≠ g z + 2 * g v ∧
      2 * m ≠ g z + v * (v - 1) ∧
      2 * m ≠ g z + 8 + 10 * v ^ 2 ∧
      2 * m ≠ g z - 4 - 8 * v ^ 2 ∧
      2 * m ≠ g z - 2 - 5 * v * (v + 1) ∧
      2 * m ≠ g z + 4 + 7 * v * (v + 1)) →
    (∀ u a k : ℤ,
      2 * m ≠ g (2 * a) + g (u + 1) + g u -
        (6 * u + 1) * (a * (3 * a - 1) + (2 * a - 1) * (6 * a + 1) * k * (k + 1))) →
    (∀ r a k : ℤ,
      m ≠ g (-4 * r - 1) + (2 * a + 1) * (4 * a + 3) ^ 2 +
        (3 * r + 1) * (2 * a + 1) * (6 * a + 5) * k ^ 2 ∧
      m ≠ g (4 * r + 3) + (2 * a + 1) * (4 * a + 3) ^ 2 -
        (3 * r + 2) * (2 * a + 1) * (6 * a + 5) * k ^ 2) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_366273_R1_H2_R2.H3 := by
  intro h1 h2 h3 m hgt hfam1 hfam2 hfam3
  by_cases hsmall : |m| ≤ 1000
  · exact h1 m hgt hsmall
  · by_cases hfix : ∃ z v : ℤ,
        2 * m = g z - 2 * v ^ 2 ∨
        2 * m = g z + 4 * v ^ 2 ∨
        2 * m = g z + 2 * g v ∨
        2 * m = g z + v * (v - 1) ∨
        2 * m = g z + 8 + 10 * v ^ 2 ∨
        2 * m = g z - 4 - 8 * v ^ 2 ∨
        2 * m = g z - 2 - 5 * v * (v + 1) ∨
        2 * m = g z + 4 + 7 * v * (v + 1)
    · rcases hfix with ⟨z, v, h | h | h | h | h | h | h | h⟩
      · exact h2.1 z v m h
      · exact h2.2.1 z v m h
      · exact h2.2.2.1 z v m h
      · exact h2.2.2.2.1 z v m h
      · exact h2.2.2.2.2.1 z v m h
      · exact h2.2.2.2.2.2.1 z v m h
      · exact h2.2.2.2.2.2.2.1 z v m h
      · exact h2.2.2.2.2.2.2.2.1 z v m h
    · by_cases hodd : ∃ u a k : ℤ,
          2 * m = g (2 * a) + g (u + 1) + g u -
            (6 * u + 1) * (a * (3 * a - 1) + (2 * a - 1) * (6 * a + 1) * k * (k + 1))
      · rcases hodd with ⟨u, a, k, h⟩
        exact h2.2.2.2.2.2.2.2.2.1 u a k m h
      · by_cases hsq : ∃ r a k : ℤ,
            m = g (-4 * r - 1) + (2 * a + 1) * (4 * a + 3) ^ 2 +
              (3 * r + 1) * (2 * a + 1) * (6 * a + 5) * k ^ 2 ∨
            m = g (4 * r + 3) + (2 * a + 1) * (4 * a + 3) ^ 2 -
              (3 * r + 2) * (2 * a + 1) * (6 * a + 5) * k ^ 2
        · rcases hsq with ⟨r, a, k, rfl | rfl⟩
          · exact h2.2.2.2.2.2.2.2.2.2.1 r a k
          · exact h2.2.2.2.2.2.2.2.2.2.2 r a k
        · push_neg at hsmall hfix hodd hsq
          exact h3 m hsmall hfam1 hfam2 hfam3 hfix hodd hsq

end OMA.R_mo_366273_R1_H2_R2_H3_R1
