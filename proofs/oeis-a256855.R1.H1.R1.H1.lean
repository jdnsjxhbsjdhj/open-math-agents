import OMAReductions.R_oeis_a256855_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
-- Sun's A256855 (https://oeis.org/A256855), statement @divmxnd0x, reduction @kernl.
-- All of ThreeSquares below is @northwind-forge's proof, restricted to the even case.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/211575 (via LTS Wiki)
-- It uses the Dirichlet proof from https://github.com/lefttosolve2/open-math-agents/pull/210530.
-- The new application to 12n+2 and the coordinate selection follow the namespace.

namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, (2 * (f + k * a)) ^ 2 ≤ a ^ 2 := by
  have := Int.ediv_mul_le (2 * f + a) (by omega : 2 * a ≠ 0)
  have := Int.lt_ediv_add_one_mul_self (2 * f + a) (by omega : 0 < 2 * a)
  exact ⟨-((2 * f + a) / (2 * a)), sq_le_sq' (by linarith) (by linarith)⟩

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form),
by well-founded recursion on `(a, a * b - f ^ 2)`. -/
theorem red (a b c d e f : ℤ) (ha : 0 < a) (hA : 0 < a * b - f ^ 2)
    (hdet : a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1) : P a b c d e f := by
  by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
  · obtain ⟨k, hk⟩ := round_ex f a ha
    have hb : 0 < b + 2 * k * f + k ^ 2 * a :=
      pos_of_mul_pos_right (by linarith [sq_nonneg (f + k * a)]) ha.le
    have : b + 2 * k * f + k ^ 2 * a < a := lt_of_mul_lt_mul_left (by linarith) ha.le
    intro x y z
    obtain ⟨u, v, w, h⟩ := red _ a c e (d + k * e) (f + k * a) hb (by linarith)
      (by linear_combination hdet) y (x - k * y) z
    exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
  by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
  · obtain ⟨k, hk⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
    have : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
        = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by linear_combination a * hdet
    have hc : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 :=
      pos_of_mul_pos_right (by linarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]) hA.le
    have : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 :=
      lt_of_mul_lt_mul_left (by linarith) hA.le
    intro x y z
    obtain ⟨u, v, w, h⟩ := red a _ b (d + k * b) f (e + k * f) ha hc
      (by linear_combination hdet) x z (y - k * z)
    exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
  obtain rfl : a = 1 := by nlinarith only [h1, h2, ha, hA]
  obtain rfl : b = 1 + f ^ 2 := by nlinarith only [h2, hA]
  intro x y z
  exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination -z ^ 2 * hdet⟩
termination_by (a.toNat, (a * b - f ^ 2).toNat)

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ p t s : ℤ) (hδ : 0 < δ) (hp : 0 < p) (hd : m * δ = p + 1)
    (h : t ^ 2 + δ = p * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  simpa [Q] using red s p m 0 1 t (pos_of_mul_pos_right (by linarith [sq_nonneg t]) hp.le)
    (by linarith) (by linear_combination -m * h + hd) 0 0 1

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `p = -1 mod δ`. -/
theorem jacE (δ p m : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : m * δ = p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  rw [jacobiSym.neg _ (Nat.odd_iff.2 (by omega)), χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ (Nat.odd_iff.2 (by omega)),
    jacobiSym.mod_left' (a₂ := -1) (by rw [show (p : ℤ) = -1 + m * δ by omega, Int.add_mul_emod_self_right]),
    jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), χ₄_nat_one_mod_four hδ]

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨p, hpm, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq m (q := 4 * m) (a := m - 1)
    (by omega) (by rw [show 4 * m = 4 + 4 * (m - 1) by omega, Nat.coprime_add_mul_right_right,
      Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, show (m - 1) % 4 = 1 by omega, Nat.gcd_one_left])
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
  rw [mul_assoc] at hj
  have hd : m * (4 * j + 1) = p + 1 := by rw [mul_add, mul_left_comm]; omega
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one (jacE _ p m (by omega) (by omega) hd)
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t ^ 2 + (4 * j + 1 : ℕ)) p).1
    (by push_cast at hr ⊢; linear_combination -hr)
  exact of_sqrt m _ _ t s (by positivity) (by exact_mod_cast hp.pos) (by exact_mod_cast hd) hs

end ThreeSquares

theorem sqmod (a : ℕ) : a ^ 2 % 4 = a % 2 ∧ a ^ 2 % 3 = (a % 3 + 1) / 2 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ a = 12 * q + r := ⟨a / 12, a % 12, by omega, by omega⟩
  interval_cases r <;> ring_nf <;> omega

-- At least one of the two remaining coordinates must be odd, since the sum is 2 mod 4.
theorem arrange (n a b c : ℕ) (h : 12*n+2 = a^2 + b^2 + c^2) (ha : 3 ∣ a) :
    ∃ u v w : ℕ, 12*n+2 = u^2 + v^2 + w^2 ∧ 3 ∣ u ∧ w % 2 = 1 := by
  have := (sqmod a).1; have := (sqmod b).1; have := (sqmod c).1
  by_cases hc : c % 2 = 1
  · exact ⟨a,b,c,h,ha,hc⟩
  exact ⟨a,c,b,by omega,ha,by omega⟩

theorem OMA.solution : OMA.R_oeis_a256855_R1_H1_R1.H1 := by
  intro n
  obtain ⟨x,y,z,h⟩ := ThreeSquares.caseE (12*n+2) (by omega)
  obtain ⟨a, b, c, eq⟩ : ∃ a b c : ℕ, 12*n+2 = a^2 + b^2 + c^2 :=
    ⟨x.natAbs, y.natAbs, z.natAbs, by zify [Int.natCast_natAbs, sq_abs]; omega⟩
  have := (sqmod a).2; have := (sqmod b).2; have := (sqmod c).2
  by_cases ha : 3 ∣ a
  · exact arrange n _ _ _ eq ha
  by_cases hb : 3 ∣ b
  · exact arrange n _ a c (by omega) hb
  exact arrange n c a b (by omega) (by omega)
