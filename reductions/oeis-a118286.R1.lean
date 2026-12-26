import OMAStatements.S_oeis_a118286

-- Reduction oeis-a118286.R1 of A118286 (Noe conjecture on sums of three n-gonal numbers).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps:
-- (a) the case n = 0 (mod 4) of the direction InA118286 n -> both sets infinite, in full;
-- (b) the case n = 2 (mod 12) of that direction, from H1 (a statement about the sums of three
--     squares equal to 3 p^2) and Dirichlet theorem on primes in progressions (from Mathlib);
-- (c) every sum of three n-gonal numbers is a sum of three generalized ones, so whenever
--     infinitely many numbers are not sums of three generalized n-gonal numbers, infinitely
--     many are not sums of three n-gonal numbers either; and for the converse it is enough
--     that only finitely many numbers are not sums of three generalized n-gonal numbers.
-- What is left: H1 below, and the converse direction split by n mod 12 into H2 (n not 2 mod 3
-- and not 0 mod 4) and H3 (n = 5 or 11 mod 12).
--
-- Idea for (a). Write n = 4j with j at least 1. The k-th n-gonal number is
-- P(k) = (2j-1) k^2 - (2j-2) k, and (2j-1) P(k) + (j-1)^2 = ((2j-1) k - (j-1))^2.
-- So if m = P(a) + P(b) + P(c) then (2j-1) m + 3 (j-1)^2 is a sum of three squares.
-- Since 2j-1 is odd, one residue class r mod 8 makes (2j-1) m + 3 (j-1)^2 = 7 (mod 8) for
-- every m = r (mod 8); no sum of three squares is 7 mod 8. That class is infinite.
--
-- Idea for (b). Write n = 12t + 2 with t at least 1 and c = 6t - 1. Then P(k) = 6t k^2 - c k and
-- 24t P(k) + c^2 = (12t k - c)^2. Dirichlet gives arbitrarily large primes p with p = 1 (mod 3),
-- p = c (mod 4) and 8t dividing p^2 - c^2, and m = (p^2 - c^2) / (8t) then satisfies
-- 24t m + 3 c^2 = 3 p^2. If m were a sum of three generalized n-gonal numbers, 3 p^2 would be
-- x^2 + y^2 + z^2 with x = 12t a - c and so on, and each of x p, y p, z p is 7 mod 12, which H1
-- rules out. H1 follows on paper from the classical count r3(3 p^2) = 8 p for p = 1 (mod 3)
-- together with the Jacobi identity for the cube of the Dedekind eta function, which gives
-- sum of chi12(x) chi12(y) chi12(z) over x^2 + y^2 + z^2 = 3 p^2 equal to 8 chi_(-4)(p) p;
-- this is the square class 3 Z^2 used by Haensch and Kane (Research in Number Theory 4 (2018),
-- Theorem 1.5) for the same case.

namespace OMA.R_oeis_a118286_R1

open OMA.S_oeis_a118286

/-- For a prime p = 1 (mod 3), no way of writing 3 p^2 as x^2 + y^2 + z^2 has all three of
x p, y p, z p congruent to 5 or 7 mod 12. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 3 * (p : ℤ) ^ 2 →
    ¬ ((x * p % 12 = 5 ∨ x * p % 12 = 7) ∧ (y * p % 12 = 5 ∨ y * p % 12 = 7) ∧
      (z * p % 12 = 5 ∨ z * p % 12 = 7))

/-- For n at least 3 with n not 2 mod 3 and n not 0 mod 4, only finitely many numbers are not
sums of three generalized n-gonal numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 3 ≠ 2 → n % 4 ≠ 0 → {m : ℕ | ¬ IsSumThreeGenPolygonal n m}.Finite

/-- For n at least 3 with n = 5 or 11 mod 12, only finitely many numbers are not sums of three
generalized n-gonal numbers. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (n % 12 = 5 ∨ n % 12 = 11) → {m : ℕ | ¬ IsSumThreeGenPolygonal n m}.Finite

/-- The n-gonal number for n = 12t + 2, without the division. -/
theorem polygonal_twelve (t : ℕ) (k : ℤ) :
    polygonal (12 * t + 2) k = 6 * (t : ℤ) * k ^ 2 - (6 * (t : ℤ) - 1) * k := by
  unfold polygonal
  have h : ((((12 * t + 2 : ℕ) : ℤ) - 2) * k ^ 2 - (((12 * t + 2 : ℕ) : ℤ) - 4) * k) =
      2 * (6 * (t : ℤ) * k ^ 2 - (6 * (t : ℤ) - 1) * k) := by
    push_cast; ring
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Completing the square for n = 12t + 2. -/
theorem polygonal_twelve_sq (t : ℕ) (k : ℤ) :
    24 * (t : ℤ) * polygonal (12 * t + 2) k + (6 * (t : ℤ) - 1) ^ 2 =
      (12 * (t : ℤ) * k - (6 * (t : ℤ) - 1)) ^ 2 := by
  rw [polygonal_twelve]; ring

/-- If p = 1 (mod 3) and p = 6t - 1 (mod 4), then (12tk - (6t - 1)) p = 7 (mod 12). -/
theorem class_twelve (t : ℕ) (k : ℤ) (p : ℤ) (hp3 : p % 3 = 1)
    (hp4 : p % 4 = (6 * (t : ℤ) - 1) % 4) :
    (12 * (t : ℤ) * k - (6 * (t : ℤ) - 1)) * p % 12 = 7 := by
  obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' t
  · have hx : 12 * ((2 * u : ℕ) : ℤ) * k - (6 * ((2 * u : ℕ) : ℤ) - 1) =
        1 + 12 * (2 * (u : ℤ) * k - u) := by push_cast; ring
    have hp : p % 12 = 7 := by push_cast at hp4; omega
    rw [hx, Int.mul_emod, Int.add_mul_emod_self_left, hp]; norm_num
  · have hx : 12 * ((2 * u + 1 : ℕ) : ℤ) * k - (6 * ((2 * u + 1 : ℕ) : ℤ) - 1) =
        7 + 12 * ((2 * (u : ℤ) + 1) * k - u - 1) := by push_cast; ring
    have hp : p % 12 = 1 := by push_cast at hp4; omega
    rw [hx, Int.mul_emod, Int.add_mul_emod_self_left, hp]; norm_num

/-- The core step: if 24 t m + 3 (6t - 1)^2 = 3 p^2 for a prime p as above, then m is not a sum
of three generalized (12t + 2)-gonal numbers. -/
theorem not_gen_twelve (h1 : H1) (t : ℕ) (p m : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1)
    (hp4 : (p : ℤ) % 4 = (6 * (t : ℤ) - 1) % 4)
    (hm : 24 * (t : ℤ) * m + 3 * (6 * (t : ℤ) - 1) ^ 2 = 3 * (p : ℤ) ^ 2) :
    ¬ IsSumThreeGenPolygonal (12 * t + 2) m := by
  rintro ⟨a, b, c, h⟩
  have hp3' : (p : ℤ) % 3 = 1 := by omega
  refine h1 p hp hp3 (12 * t * a - (6 * t - 1)) (12 * t * b - (6 * t - 1))
    (12 * t * c - (6 * t - 1)) ?_ ⟨Or.inr (class_twelve t a p hp3' hp4),
      Or.inr (class_twelve t b p hp3' hp4), Or.inr (class_twelve t c p hp3' hp4)⟩
  rw [← polygonal_twelve_sq, ← polygonal_twelve_sq, ← polygonal_twelve_sq, ← hm, h]; ring

/-- Primes for the family: for every t ≥ 1 and every bound X there is a prime p > X with
p = 1 (mod 3), p = 6t - 1 (mod 4) and 8t dividing p^2 - (6t - 1)^2 (Dirichlet). -/
theorem exists_prime_twelve (t : ℕ) (ht : t ≠ 0) (X : ℕ) :
    ∃ p : ℕ, X < p ∧ p.Prime ∧ p % 3 = 1 ∧ (p : ℤ) % 4 = (6 * (t : ℤ) - 1) % 4 ∧
      8 * (t : ℤ) ∣ (p : ℤ) ^ 2 - (6 * (t : ℤ) - 1) ^ 2 := by
  obtain ⟨b, s, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht 3 (by norm_num)
  have h3s : Nat.Coprime 3 s := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have hA : IsCoprime ((4 * s : ℕ) : ℤ) ((3 ^ (b + 1) : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact Nat.Coprime.mul_right (by norm_num) h3s
  have hB : IsCoprime ((8 * s : ℕ) : ℤ) ((3 ^ b : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact Nat.Coprime.mul_right (by norm_num) h3s
  push_cast at hA hB ⊢
  set c : ℤ := 6 * ((3 : ℤ) ^ b * s) - 1 with hc
  obtain ⟨u, v, huv⟩ := hA
  set r : ℤ := c * (1 - 2 * u * (4 * s)) with hr
  have hr1 : r = c + 4 * s * (-2 * c * u) := by rw [hr]; ring
  have hr2 : r = -c + 3 ^ (b + 1) * (2 * c * v) := by rw [hr]; linear_combination (-2 * c) * huv
  have hcQ : IsCoprime c (4 * s * 3 ^ (b + 1)) :=
    ⟨c, -(3 * ((3 : ℤ) ^ b * s) - 1), by rw [hc]; ring⟩
  have hrQ : IsCoprime r (4 * s * 3 ^ (b + 1)) := by
    apply IsCoprime.mul_right
    · rw [hr1]; exact (IsCoprime.of_mul_right_left hcQ).add_mul_left_left _
    · rw [hr2]; exact (IsCoprime.of_mul_right_right hcQ).neg_left.add_mul_left_left _
  have hQ : (4 * s * 3 ^ (b + 1) : ℕ) ≠ 0 := by
    have : s ≠ 0 := by rintro rfl; simp at ht
    positivity
  obtain ⟨p, hpX, hp, hpr⟩ := Nat.forall_exists_prime_gt_and_zmodEq X hQ (by push_cast; exact hrQ)
  refine ⟨p, hpX, hp, ?_⟩
  have hd : ((4 * s * 3 ^ (b + 1) : ℕ) : ℤ) ∣ r - p := (Int.ModEq.dvd hpr)
  push_cast at hd
  obtain ⟨j, hj⟩ : (4 * s : ℤ) ∣ p - c := by
    have h' : (4 * s : ℤ) ∣ r - p := (Dvd.intro _ rfl).trans hd
    have h'' : (4 * s : ℤ) ∣ r - c := ⟨-2 * c * u, by rw [hr1]; ring⟩
    have := dvd_sub h'' h'
    rwa [show r - c - (r - p) = (p : ℤ) - c by ring] at this
  obtain ⟨w, hw⟩ : ((3 : ℤ) ^ (b + 1)) ∣ p + c := by
    have h' : ((3 : ℤ) ^ (b + 1)) ∣ r - p := (Dvd.intro_left _ rfl).trans hd
    have h'' : ((3 : ℤ) ^ (b + 1)) ∣ r + c := ⟨2 * c * v, by rw [hr2]; ring⟩
    have := dvd_sub h'' h'
    rwa [show r + c - (r - p) = (p : ℤ) + c by ring] at this
  refine ⟨?_, ?_, ?_⟩
  · have e : (p : ℤ) = 1 + 3 * ((3 : ℤ) ^ b * w - 2 * ((3 : ℤ) ^ b * s)) := by
      rw [pow_succ] at hw; rw [hc] at hw; linear_combination hw
    have : (p : ℤ) % 3 = 1 := by
      rw [e, Int.add_mul_emod_self_left]; norm_num
    omega
  · rw [show (p : ℤ) = c + 4 * (s * j) by linear_combination hj, Int.add_mul_emod_self_left]
  · have e1 : (p : ℤ) ^ 2 - c ^ 2 = (8 * s) * (j * (2 * s * j + c)) := by
      have : (p : ℤ) = c + 4 * s * j := by linear_combination hj
      rw [this]; ring
    have e2 : (p : ℤ) ^ 2 - c ^ 2 = 3 ^ b * (3 * (4 * s * j) * w) := by
      have : (p : ℤ) ^ 2 - c ^ 2 = (p - c) * (p + c) := by ring
      rw [this, hj, hw, pow_succ]; ring
    have := IsCoprime.mul_dvd hB ⟨_, e1⟩ ⟨_, e2⟩
    rw [show (8 : ℤ) * (3 ^ b * s) = 8 * s * 3 ^ b by ring]
    exact this

/-- H1 gives the case n = 12t + 2 (t ≥ 1) for generalized polygonal numbers. -/
theorem gen_infinite_twelve (h1 : H1) (t : ℕ) (ht : t ≠ 0) :
    {m : ℕ | ¬ IsSumThreeGenPolygonal (12 * t + 2) m}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨p, hpX, hp, hp3, hp4, ⟨q, hq⟩⟩ := exists_prime_twelve t ht (6 * t + 8 * t * (B + 1))
  have htp : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hpX' : (6 * t + 8 * t * (B + 1) : ℤ) < p := by exact_mod_cast hpX
  have hqB : (B : ℤ) + 1 < q := by
    have h8 : 8 * (t : ℤ) * (B + 1) < 8 * t * q := by
      have hc1 : 8 * (t : ℤ) * (B + 1) < p - (6 * t - 1) := by linarith
      have hc0 : (0 : ℤ) ≤ 8 * t * (B + 1) := by positivity
      have hc2 : (1 : ℤ) ≤ p + (6 * t - 1) := by linarith
      have hc3 := mul_le_mul_of_nonneg_left hc2 (by linarith : (0 : ℤ) ≤ p - (6 * t - 1))
      rw [← hq, show (p : ℤ) ^ 2 - (6 * t - 1) ^ 2 = (p - (6 * t - 1)) * (p + (6 * t - 1)) by ring]
      linarith
    have := lt_of_mul_lt_mul_left h8 (by positivity)
    linarith
  have hmem : q.toNat ∈ {m : ℕ | ¬ IsSumThreeGenPolygonal (12 * t + 2) m} := by
    apply not_gen_twelve h1 t p q.toNat hp hp3 hp4
    rw [Int.toNat_of_nonneg (by linarith)]
    linear_combination (-3) * hq
  have := hB hmem
  omega

/-- The n-gonal number for n = 4j, without the division. -/
theorem polygonal_four_mul (j : ℕ) (k : ℤ) :
    polygonal (4 * j) k = (2 * (j : ℤ) - 1) * k ^ 2 - (2 * (j : ℤ) - 2) * k := by
  unfold polygonal
  have h : ((((4 * j : ℕ) : ℤ) - 2) * k ^ 2 - (((4 * j : ℕ) : ℤ) - 4) * k) =
      2 * ((2 * (j : ℤ) - 1) * k ^ 2 - (2 * (j : ℤ) - 2) * k) := by
    push_cast; ring
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Completing the square for n = 4j. -/
theorem polygonal_four_mul_sq (j : ℕ) (k : ℤ) :
    (2 * (j : ℤ) - 1) * polygonal (4 * j) k + ((j : ℤ) - 1) ^ 2 =
      ((2 * (j : ℤ) - 1) * k - ((j : ℤ) - 1)) ^ 2 := by
  rw [polygonal_four_mul]; ring

/-- No sum of three squares is 7 modulo 8. -/
theorem three_sq_ne_seven (x y z : ZMod 8) : x ^ 2 + y ^ 2 + z ^ 2 ≠ 7 := by
  revert x y z; decide

/-- The residue used for the infinite family. -/
theorem odd_sq_mod_eight (J : ZMod 8) :
    (2 * J - 1) * ((2 * J - 1) * (7 - 3 * (J - 1) ^ 2)) + 3 * (J - 1) ^ 2 = 7 := by
  revert J; decide

/-- For n = 4j (j at least 1), the numbers m = 8t + r (with the residue r above) are not sums
of three generalized n-gonal numbers. -/
theorem not_gen_of_mod (j : ℕ) (m : ℕ)
    (hm : ((m : ℕ) : ZMod 8) = (2 * (j : ZMod 8) - 1) * (7 - 3 * ((j : ZMod 8) - 1) ^ 2)) :
    ¬ IsSumThreeGenPolygonal (4 * j) m := by
  rintro ⟨a, b, c, h⟩
  have ha := polygonal_four_mul_sq j a
  have hb := polygonal_four_mul_sq j b
  have hc := polygonal_four_mul_sq j c
  have key : (2 * (j : ℤ) - 1) * (m : ℤ) + 3 * ((j : ℤ) - 1) ^ 2 =
      ((2 * (j : ℤ) - 1) * a - ((j : ℤ) - 1)) ^ 2 + ((2 * (j : ℤ) - 1) * b - ((j : ℤ) - 1)) ^ 2 +
        ((2 * (j : ℤ) - 1) * c - ((j : ℤ) - 1)) ^ 2 := by
    rw [h, ← ha, ← hb, ← hc]; ring
  have key8 := congrArg (fun z : ℤ => (z : ZMod 8)) key
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at key8
  rw [hm, odd_sq_mod_eight] at key8
  exact three_sq_ne_seven _ _ _ key8.symm

/-- Case (a) for generalized polygonal numbers. -/
theorem gen_infinite_four_mul (j : ℕ) :
    {m : ℕ | ¬ IsSumThreeGenPolygonal (4 * j) m}.Infinite := by
  set r : ℕ := ((2 * (j : ZMod 8) - 1) * (7 - 3 * ((j : ZMod 8) - 1) ^ 2)).val with hr
  have hinj : Function.Injective (fun t : ℕ => 8 * t + r) := by
    intro s t hst; simp only at hst; omega
  refine Set.infinite_of_injective_forall_mem hinj ?_
  intro t
  apply not_gen_of_mod
  push_cast
  rw [hr, ZMod.natCast_zmod_val]
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8]; ring

/-- Part (c): a sum of three n-gonal numbers is a sum of three generalized ones. -/
theorem gen_of_ord (n m : ℕ) (h : IsSumThreePolygonal n m) : IsSumThreeGenPolygonal n m := by
  obtain ⟨a, b, c, h⟩ := h
  exact ⟨a, b, c, h⟩

theorem ord_infinite_of_gen (n : ℕ) (h : A118282EqNegOne n) : A118278EqNegOne n := by
  refine Set.Infinite.mono ?_ h
  intro m hm hord
  exact hm (gen_of_ord n m hord)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a118286.main := by
  intro h1 h2 h3 n hn
  constructor
  · intro hA
    rcases hA with h4 | h12
    · obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j := ⟨n / 4, by omega⟩
      have hg : A118282EqNegOne (4 * j) := gen_infinite_four_mul j
      exact ⟨ord_infinite_of_gen _ hg, hg⟩
    · obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t + 2 := ⟨n / 12, by omega⟩
      have hg : A118282EqNegOne (12 * t + 2) := gen_infinite_twelve h1 t (by omega)
      exact ⟨ord_infinite_of_gen _ hg, hg⟩
  · rintro ⟨_, hg⟩
    by_contra hA
    have hfin : {m : ℕ | ¬ IsSumThreeGenPolygonal n m}.Finite := by
      unfold InA118286 at hA
      by_cases h3n : n % 3 = 2
      · exact h3 n hn (by omega)
      · exact h2 n hn h3n (by omega)
    exact hg hfin

end OMA.R_oeis_a118286_R1
