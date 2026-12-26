import OMAReductions.R_oeis_a275656_R2
import Mathlib

-- Step oeis-a275656.R2.H1: hypothesis H1 of reduction oeis-a275656.R2
-- Port of ThreeSquares.three_squares from proofs/oeis-a275678.R2.H1.lean

/-!
Legendre's three-square theorem, the hard direction (Legendre 1798, Gauss 1801): a natural number
that is not of the form 4^s (8 t + 7) is a sum of three squares. Dirichlet's proof.

Plan of the proof.
* `red`: every positive ternary form a x^2 + b y^2 + c z^2 + 2 d y z + 2 e x z + 2 f x y of
  determinant one takes only values that are sums of three squares. Well-founded recursion on
  a + (a b - f^2): if 3 a^2 > 4 (a b - f^2), a shear in x, y (`round_ex`) and a swap lower a; if
  3 (a b - f^2)^2 > 4 a, a shear in y, z and a swap lower a b - f^2; otherwise a = a b - f^2 = 1
  and the form is (x + f y + e z)^2 + (y + (d - e f) z)^2 + z^2.
* `of_sqrt`: if delta > 0, b = delta m - 1 > 0 and b divides t^2 + delta, the form with
  a = (t^2 + delta) / b, c = m, d = 0, e = 1, f = t has determinant one and takes the value m.
* `dir`: a prime p = 4 m j + r (Dirichlet's theorem on primes in progressions, in Mathlib).
* `jac`: from delta | 1 - e p (e = -1 or -2) the symbol (p / delta) is one, reciprocity gives
  (-delta / p) = 1 and a square root of -delta modulo p.
* `caseE` (m = 2 mod 4): delta = 4 j + 1, delta m - 1 = p.
* `caseO` (m = 1, 3, 5 mod 8): c = 1 or 3 with (c m - 1) / 2 = r, delta = 8 j + c,
  delta m - 1 = 2 p; the root is made to work modulo 2 p.
* `OMA.solution`: strong induction removes factors 4.
No table, no kernel computation.
-/

namespace ThreeSquares

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, 4 * (f + k * a) ^ 2 ≤ a ^ 2 :=
  ⟨-((2 * f + a) / (2 * a)), by
    nlinarith [Int.ediv_mul_le (2 * f + a) (by omega : 2 * a ≠ 0),
      Int.lt_ediv_add_one_mul_self (2 * f + a) (by omega : 0 < 2 * a)]⟩

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form): every
value of a x^2 + b y^2 + c z^2 + 2 d y z + 2 e x z + 2 f x y is a sum of three squares. -/
theorem red (a b c d e f : ℤ) (ha : 0 < a) (hA : 0 < a * b - f ^ 2)
    (hdet : a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1) (x y z : ℤ) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
  · obtain ⟨k, hk⟩ := round_ex f a ha
    have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by nlinarith
    have hlt : b + 2 * k * f + k ^ 2 * a + (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 <
        a + a * b - f ^ 2 := by nlinarith
    obtain ⟨u, v, w, h⟩ := red _ a c e (d + k * e) (f + k * a) hb' (by linarith)
      (by linear_combination hdet) y (x - k * y) z
    exact ⟨u, v, w, by rw [h]; ring⟩
  · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
    · obtain ⟨k, hk⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
      have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by nlinarith
      have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
        nlinarith
      obtain ⟨u, v, w, h⟩ := red a _ b (d + k * b) f (e + k * f) ha hpos
        (by linear_combination hdet) x z (y - k * z)
      exact ⟨u, v, w, by rw [h]; ring⟩
    · obtain rfl : a = 1 := by nlinarith
      obtain rfl : b = 1 + f ^ 2 := by nlinarith
      exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination -(z ^ 2) * hdet⟩
termination_by (a + a * b - f ^ 2).toNat

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  simpa using red s (δ * m - 1) m 0 1 t (by nlinarith) (by linarith)
    (by linear_combination -m * h) 0 0 1

/-- A prime `p = 4 m j + r` (Dirichlet's theorem on primes in progressions, in Mathlib). -/
theorem dir (m r : ℕ) (hm : 0 < m) (h : r % 2 = 1) (hrm : IsCoprime (r : ℤ) m) :
    ∃ p j : ℕ, p.Prime ∧ (p : ℤ) = 4 * (m * j) + r := by
  have := (Nat.odd_iff.2 h).coprime_two_right
  obtain ⟨p, hpr, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq r (by omega : 4 * m ≠ 0)
    ((this.mul_right this).mul_right (Nat.isCoprime_iff_coprime.1 hrm))
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hpr.le).1 hmod.symm
  exact ⟨p, j, hp, by zify [hpr.le] at hj; linarith⟩

open scoped NumberTheorySymbols
open ZMod

/-- If `δ ∣ 1 - e p`, with `e = -1` and `δ = 1 mod 4` or `e = -2` and `δ = 1, 3 mod 8`, then
`(p / δ) = 1`; reciprocity gives `(-δ / p) = 1`, hence a square root of `-δ` modulo `p`. -/
theorem jac (δ p : ℕ) (e : ℤ) (hp : p.Prime) (hd : (δ : ℤ) ∣ 1 - e * p)
    (h : e = -1 ∧ δ % 4 = 1 ∨ e = -2 ∧ (δ % 8 = 1 ∨ δ % 8 = 3))
    (h4 : p % 4 = 1 ∨ δ % 4 = 3 ∧ p % 4 = 3) : ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + δ := by
  have e1 := jacobiSym.mod_left' (Int.modEq_iff_dvd.2 hd).eq
  have hδ : Odd δ := Nat.odd_iff.2 (by omega)
  rw [jacobiSym.mul_left, jacobiSym.one_left] at e1
  have hJ : J(-δ | p) = 1 := by
    rw [jacobiSym.neg _ (Nat.odd_iff.2 (by omega : p % 2 = 1)),
      ← jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp only [jacobiSym.at_neg_one hδ, jacobiSym.at_neg_two hδ, χ₄_nat_eq_if_mod_four,
        χ₈'_nat_eq_if_mod_eight] at e1 ⊢ <;> split_ifs at e1 ⊢ <;> omega
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨t, rfl⟩ := intCast_surjective r
  exact ⟨t, (intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast at hr ⊢; rw [sq, ← hr]; ring)⟩

/-- The case `m = 2 mod 4`, `m = r + 1`: `δ = 4 j + 1`, `δ m - 1 = p`. -/
theorem caseE (m r : ℕ) (h : m = r + 1) (hr : r % 4 = 1) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨p, j, hp, hj⟩ := dir m r (by omega) (by omega) ⟨-1, 1, by omega⟩
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by push_cast; linarith
  obtain ⟨t, s, hts⟩ := jac (4 * j + 1) p (-1) hp ⟨m, by linarith⟩ (by omega) (by omega)
  exact of_sqrt m (4 * j + 1 : ℕ) t s (by omega) (by linarith [hp.pos]) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `δ = 8 j + c`, `δ m - 1 = 2 p`; the root is made to
work modulo `2 p`. -/
theorem caseO (m c r : ℕ) (hm : 0 < m) (hcm : c * m = 2 * r + 1)
    (h : c = 1 ∧ r % 4 = 1 ∨ c = 3 ∧ r % 2 = 1) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨p, j, hp, hj⟩ := dir m r hm (by omega) ⟨-2, c, by linarith⟩
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by push_cast; linarith
  obtain ⟨t, s, hts⟩ := jac (8 * j + c) p (-2) hp ⟨m, by linarith⟩ (by omega) (by omega)
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' s
  · exact of_sqrt m (8 * j + c : ℕ) t k (by omega) (by linarith [hp.pos])
      (by linear_combination hts - k * hz)
  · exact of_sqrt m (8 * j + c : ℕ) (t + p) (k + t + p / 2 + 1) (by omega) (by linarith [hp.pos])
      (by linear_combination hts + ↑p * (by omega : (p : ℤ) = 2 * (p / 2) + 1) - (k + t + p / 2 + 1) * hz)

end ThreeSquares

theorem OMA.solution : OMA.R_oeis_a275656_R2.H1 := by
  refine fun m => Nat.strong_induction_on m fun m ih hm => ?_
  obtain rfl | h0 := Nat.eq_zero_or_pos m
  · exact ⟨0, 0, 0, rfl⟩
  by_cases h4 : m % 4 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
    obtain ⟨u, v, w, h⟩ := ih k (by omega) fun ⟨s, t, hst⟩ => hm ⟨s + 1, t, by rw [hst]; ring⟩
    exact ⟨2 * u, 2 * v, 2 * w, by rw [← h]; ring⟩
  · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
    obtain ⟨u, v, w, h⟩ : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
      by_cases he : m % 4 = 2
      · exact ThreeSquares.caseE m (m - 1) (by omega) (by omega)
      · by_cases h3 : m % 8 = 3
        · exact ThreeSquares.caseO m 1 ((m - 1) / 2) h0 (by omega) (by omega)
        · exact ThreeSquares.caseO m 3 ((3 * m - 1) / 2) h0 (by omega) (by omega)
    exact ⟨u.natAbs, v.natAbs, w.natAbs, by zify; simpa using h⟩
