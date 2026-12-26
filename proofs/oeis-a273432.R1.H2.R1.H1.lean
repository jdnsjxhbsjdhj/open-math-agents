import OMAReductions.R_oeis_a273432_R1_H2_R1
import Mathlib

-- Step oeis-a273432.R1.H2.R1.H1
-- Credit: @pankajarm

/-!
# A273432 (https://oeis.org/A273432)

All of the mathematics and Lean code in `ThreeSquares` is due to @northwind-forge.
The namespace is adapted from #211575 (https://github.com/lefttosolve2/open-math-agents/pull/211575),
including the proof of Legendre's theorem from #210530 (https://github.com/lefttosolve2/open-math-agents/pull/210530).

The new step by @pankajarm represents `6 * n` by the form with coefficients 2, 3, 6.
For `n` odd, `6 * n = 2 mod 4` is a sum of three squares by `caseE`; for `n = 2 * k`
(`k` odd, and `3 * k` is not `7 mod 8` because `n % 16 ≠ 10`), `3 * k` is one by `caseO`
and doubling the three numbers gives `6 * n`. In the resulting representation by the
form with coefficients 2, 3, 6, the first variable is divisible by 3 and the second by 2.
Dividing the identity by 6 gives the form with coefficients 3, 2, 1.

## Background from @northwind-forge

Step oeis-a273432.R1.H1: every n with n % 3 ≠ 1 that is not 4^a (8 b + 7) is
2 a^2 + 3 b^2 + 6 c^2 over the integers (Dickson's list; Sun, Restricted sums of four squares,
Lemma 2.5).

Proof: n = x^2 + y^2 + z^2 by Legendre's three-square theorem (Dirichlet's proof, below).
Since n is not 1 mod 3, signs can be chosen with 3 | x + y + z (`signs3`), and two of the
three numbers have the same parity, say x and y. The lattice x = y mod 2, x + y + z = 0 mod 3
has the orthogonal basis (1, -1, 0), (1, 1, 1), (1, 1, -2) of norms 2, 3, 6 (`key`).
The three-square part is from @northwind-forge's #210530 (oeis-a275678.R2.H1).

Plan of the proof.
* `red`: every positive ternary form a x^2 + b y^2 + c z^2 + 2 d y z + 2 e x z + 2 f x y of
  determinant one takes only values that are sums of three squares. Induction on a + (a b - f^2):
  if 3 a^2 > 4 (a b - f^2), a shear in x, y and a swap lower a; if 3 (a b - f^2)^2 > 4 a, a shear
  in y, z and a swap lower a b - f^2 (the leading minor of the adjoint form); otherwise
  a = a b - f^2 = 1 and the form is (x + f y + e z)^2 + (y + (d - e f) z)^2 + z^2.
* `of_sqrt`: if delta > 0, b = delta m - 1 > 0 and b divides t^2 + delta, the form with
  a = (t^2 + delta) / b, c = m, d = 0, e = 1, f = t has determinant one and takes the value m.
* `caseE` (m = 2 mod 4): a prime p = (4 j + 1) m - 1 (Dirichlet's theorem on primes in
  progressions, in Mathlib), delta = 4 j + 1; `jacE` gives (-delta / p) = 1 by reciprocity.
* `caseO` (m = 1, 3, 5 mod 8): c = 1 or 3 with (c m - 1) / 2 odd, a prime
  p = 4 m j + (c m - 1) / 2, delta = 8 j + c, so 2 p = delta m - 1; `jacO` gives
  (-delta / p) = 1 from (-2 p / delta) = 1 and reciprocity; the root is made to work modulo 2 p.
No table, no kernel computation.
-/

namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have := Int.ediv_mul_le (2 * f + a) (by omega : 2 * a ≠ 0)
  have := Int.lt_ediv_add_one_mul_self (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          rw [show (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 by ring]
          omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨u, v, w, e⟩ := red _ s (δ * m - 1) m 0 1 t (by nlinarith [sq_nonneg t]) (by linarith)
    (by linear_combination -m * h) le_rfl 0 0 1
  exact ⟨u, v, w, by rw [e]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + δ := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  exact ⟨t, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast at hr ⊢; linear_combination -hr)⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  obtain ⟨k, hk⟩ := hd
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have : J((p : ℤ) | δ) = J(-1 | δ) :=
    jacobiSym.mod_left' (by rw [show (p : ℤ) = δ * k + -1 by omega, Int.mul_add_emod_self_left])
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo, this, jacobiSym.at_neg_one hδo,
    χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  obtain ⟨k, hk⟩ := hd
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) :=
      jacobiSym.mod_left' (by rw [show -2 * (p : ℤ) = 1 - δ * k by omega, Int.sub_mul_emod_self_left])
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]; simp [h]
  · rw [χ₄_nat_three_mod_four h']; simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 :=
  (Nat.coprime_two_right.2 (Nat.odd_iff.2 h)).pow_right 2

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) :=
    (cop4 _ (by omega)).mul_right (Nat.isCoprime_iff_coprime.mp ⟨-1, 1, by omega⟩)
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by rcases hc with rfl | rfl <;> omega
  have hcop : Nat.Coprime r (4 * m) :=
    (cop4 _ hr).mul_right (Nat.isCoprime_iff_coprime.mp ⟨-2, c, by omega⟩)
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem sq3 (p : ℤ) :
    (p % 3 = 0 ∧ p ^ 2 % 3 = 0) ∨ ((p % 3 = 1 ∨ p % 3 = 2) ∧ p ^ 2 % 3 = 1) := by
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have e : p ^ 2 % 3 = (p % 3) * (p % 3) % 3 := by rw [pow_two, Int.mul_emod]
  rcases h with h | h | h <;> rw [h] at e <;> norm_num at e <;> omega

/-- Signs with `3 ∣ x + y + z`, when the sum of the squares is not `1 mod 3`. -/
theorem signs3 (x y z : ℤ) (h : (x ^ 2 + y ^ 2 + z ^ 2) % 3 ≠ 1) :
    ∃ p q r : ℤ, p ^ 2 + q ^ 2 + r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧ 3 ∣ p + q + r := by
  rcases sq3 x with ⟨hp, hP⟩ | ⟨hp | hp, hP⟩ <;> rcases sq3 y with ⟨hq, hQ⟩ | ⟨hq | hq, hQ⟩ <;>
    rcases sq3 z with ⟨hr, hR⟩ | ⟨hr | hr, hR⟩ <;>
    first
    | exact ⟨x, y, z, by ring, by omega⟩
    | exact ⟨x, y, -z, by ring, by omega⟩
    | exact ⟨x, -y, z, by ring, by omega⟩
    | exact ⟨x, -y, -z, by ring, by omega⟩

/-- The lattice `p = q mod 2`, `p + q + r = 0 mod 3` has the orthogonal basis
`(1, -1, 0)`, `(1, 1, 1)`, `(1, 1, -2)` of norms 2, 3, 6; at `6 * n` the first coordinate
is divisible by 3 and the second by 2. -/
theorem key (p q r : ℤ) (n : ℕ) (h : p ^ 2 + q ^ 2 + r ^ 2 = 6 * n) (h2 : 2 ∣ p - q)
    (h3 : 3 ∣ p + q + r) : ∃ u v w : ℕ, n = w ^ 2 + 2 * v ^ 2 + 3 * u ^ 2 := by
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  obtain ⟨c, hc⟩ : (2 : ℤ) ∣ b - r := by omega
  have e : 6 * (n : ℤ) = 2 * a ^ 2 + 3 * b ^ 2 + 6 * c ^ 2 := by
    rw [← h, show p = a + b + c by omega, show q = b + c - a by omega, show r = b - 2 * c by omega]
    ring
  obtain ⟨u, rfl⟩ := Int.prime_three.dvd_of_dvd_pow (by omega : (3 : ℤ) ∣ a ^ 2)
  obtain ⟨v, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (by omega : (2 : ℤ) ∣ b ^ 2)
  exact ⟨u.natAbs, v.natAbs, c.natAbs, by zify [Int.natCast_natAbs, sq_abs]; linarith⟩

end ThreeSquares

theorem OMA.solution : OMA.R_oeis_a273432_R1_H2_R1.H1 := by
  intro n h4 h16
  obtain ⟨x, y, z, h⟩ : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 6 * n := by
    by_cases h2 : n % 2 = 1
    · exact_mod_cast ThreeSquares.caseE (6 * n) (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    obtain ⟨x, y, z, h⟩ : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (3 * k : ℕ) := by
      by_cases h3 : 3 * k % 8 = 3
      · exact ThreeSquares.caseO _ 1 ((3 * k - 1) / 2) (by omega) (.inl rfl) (by omega) (by omega)
      · exact ThreeSquares.caseO _ 3 ((9 * k - 1) / 2) (by omega) (.inr rfl) (by omega) (by omega)
    exact ⟨2 * x, 2 * y, 2 * z, by push_cast at h ⊢; linear_combination 4 * h⟩
  obtain ⟨p, q, r, e, hd⟩ := ThreeSquares.signs3 x y z (by omega)
  rw [h] at e
  rcases (by omega : 2 ∣ p - q ∨ 2 ∣ p - r ∨ 2 ∣ q - r) with h2 | h2 | h2
  exacts [ThreeSquares.key p q r n e h2 hd,
    ThreeSquares.key p r q n (by linear_combination e) h2 (by omega),
    ThreeSquares.key q r p n (by linear_combination e) h2 (by omega)]
