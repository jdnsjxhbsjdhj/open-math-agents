import OMAReductions.R_mo_366273_R1

-- Credit: @bigdegenenergy

/-!
Same-parity reformulation of mo-366273.R1.H2 via the pigeonhole principle mod 2.

In any triple (x, y, z) of integers, at least two have the same parity.
Writing them as u - v and u + v eliminates both the residue condition t % 3 = 1
and the parity condition Even ((t + 2) / 3 - d) without any exceptional family:
  2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2
is equivalent to 2 * m = g x + g y + g z.
-/

namespace OMA.R_mo_366273_R1_H2_R2

open OMA.S_mo_366273

/-- Every same-parity representation yields a valid R1.H2 divisor certificate
with t = 6 * u - 2 and d = 2 * v. -/
lemma same_parity_to_cert {m : ℤ}
    (h : ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2) :
    ∃ z t d : ℤ, t % 3 = 1 ∧ Even ((t + 2) / 3 - d) ∧
      108 * (2 * m - g z) + 16 = t * (t ^ 2 - 12 + 27 * d ^ 2) := by
  obtain ⟨z, u, v, hEq⟩ := h
  refine ⟨z, 6 * u - 2, 2 * v, by omega, ⟨u - v, by omega⟩, ?_⟩
  rw [hEq]
  unfold g
  ring

/-- Two arguments of the same parity combine into 2 * g u + 2 * (3 * u - 1) * v ^ 2. -/
lemma pair_same_parity {x y : ℤ} (hxy : x % 2 = y % 2) :
    ∃ u v : ℤ, g x + g y = 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  let u := (x + y) / 2
  let v := (y - x) / 2
  have hx : x = u - v := by dsimp [u, v]; omega
  have hy : y = u + v := by dsimp [u, v]; omega
  refine ⟨u, v, ?_⟩
  rw [hx, hy]
  unfold g
  ring

/-- Same-parity representation is equivalent to representability as g x + g y + g z. -/
theorem rep_iff_same_parity (m : ℤ) :
    (∃ x y z : ℤ, 2 * m = g x + g y + g z) ↔
      ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  constructor
  · rintro ⟨x, y, z, h⟩
    have hpar : x % 2 = y % 2 ∨ x % 2 = z % 2 ∨ y % 2 = z % 2 := by omega
    rcases hpar with hxy | hxz | hyz
    · obtain ⟨u, v, huv⟩ := pair_same_parity hxy
      exact ⟨z, u, v, by linarith⟩
    · obtain ⟨u, v, huv⟩ := pair_same_parity hxz
      exact ⟨y, u, v, by linarith⟩
    · obtain ⟨u, v, huv⟩ := pair_same_parity hyz
      exact ⟨x, u, v, by linarith⟩
  · rintro ⟨z, u, v, h⟩
    refine ⟨u - v, u + v, z, ?_⟩
    rw [h]
    unfold g
    ring

/-- Finite base covering all even integers n in [-1000, 1000]. -/
def H1 : Prop :=
  ∀ m : ℤ, |m| ≤ 500 →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

/-- Infinite algebraic and polynomial-Pell families of representable half-values. -/
def H2 : Prop :=
  (∀ k : ℤ, ∃ z u v : ℤ, 2 * (2 * k ^ 2) = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2) ∧
  (∀ k : ℤ, ∃ z u v : ℤ, 2 * (-k ^ 2) = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2) ∧
  (∀ k m : ℤ, 2 * m = k * (k - 1) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2) ∧
  (∀ u a k : ℤ,
    ∃ z w v : ℤ,
      2 * (g u + a * (2 * a + 1) ^ 2 - (3 * u - 1) * a * (3 * a + 2) * k ^ 2) =
        g z + 2 * g w + 2 * (3 * w - 1) * v ^ 2) ∧
  (∀ u b m : ℤ, 2 * m = 4 * u ^ 2 + (4 * b - 2) * u - b ^ 3 - b →
    ∃ z w v : ℤ, 2 * m = g z + 2 * g w + 2 * (3 * w - 1) * v ^ 2)

/-- Remaining generic integers outside the finite base and explicit algebraic families. -/
def H3 : Prop :=
  ∀ m : ℤ, 500 < |m| →
    (∀ k : ℤ, m ≠ 2 * k ^ 2 ∧ m ≠ -k ^ 2 ∧ 2 * m ≠ k * (k - 1)) →
    (∀ u a k : ℤ,
      m ≠ g u + a * (2 * a + 1) ^ 2 - (3 * u - 1) * a * (3 * a + 2) * k ^ 2) →
    (∀ u b : ℤ, 2 * m ≠ 4 * u ^ 2 + (4 * b - 2) * u - b ^ 3 - b) →
    ∃ z u v : ℤ, 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2

theorem main : H1 → H2 → H3 → OMA.R_mo_366273_R1.H2 := by
  intro h1 h2 h3 n hn _
  obtain ⟨m, rfl⟩ := hn
  have hm : m + m = 2 * m := by ring
  rw [hm]
  apply same_parity_to_cert
  by_cases hsmall : |m| ≤ 500
  · exact h1 m hsmall
  · by_cases hfam1 : ∃ k : ℤ, m = 2 * k ^ 2 ∨ m = -k ^ 2 ∨ 2 * m = k * (k - 1)
    · rcases hfam1 with ⟨k, rfl | rfl | hk⟩
      · exact h2.1 k
      · exact h2.2.1 k
      · exact h2.2.2.1 k m hk
    · by_cases hfam2 : ∃ u a k : ℤ,
          m = g u + a * (2 * a + 1) ^ 2 - (3 * u - 1) * a * (3 * a + 2) * k ^ 2
      · rcases hfam2 with ⟨u, a, k, rfl⟩
        exact h2.2.2.2.1 u a k
      · by_cases hfam3 : ∃ u b : ℤ, 2 * m = 4 * u ^ 2 + (4 * b - 2) * u - b ^ 3 - b
        · rcases hfam3 with ⟨u, b, hub⟩
          exact h2.2.2.2.2 u b m hub
        · push_neg at hsmall hfam1 hfam2 hfam3
          exact h3 m hsmall hfam1 hfam2 hfam3

end OMA.R_mo_366273_R1_H2_R2
