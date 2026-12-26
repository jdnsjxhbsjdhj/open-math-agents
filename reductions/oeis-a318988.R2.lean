import OMAStatements.S_oeis_a318988

-- Reduction oeis-a318988.R2 of A318988 (no four consecutive tetrahedral numbers with equal totient).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here: a run of four starting at k contains runs of three starting at k and at
-- k + 1, and k, k + 1 are never both 2 (mod 36). A run of three at k = 10 (mod 12) is shown to
-- give a solution of the H1 system with v = k/2, and a run of three at k = 30 (mod 36) a
-- solution of the H2 system with m = k/6 (phi is multiplicative on explicit coprime factors of
-- the three tetrahedral numbers; the converses also hold but are not needed). The cases k at
-- most 4 are checked by computation.
-- Each H is about runs of three, so each is stronger than the target needs (a run of three need
-- not extend to a run of four): an H could fail while the target holds.
-- What is left:
-- H1: for v = 5 (mod 6) the system phi(2v+3) = 2 phi(v), phi(2v+1) = 2 phi(v+2) has no solution.
--     (The condition on v is needed: v = 91 solves the system, and 91 = 1 (mod 6).)
-- H2: for m = 5 (mod 6) the system phi(2m+1) = 2 phi(m), phi(6m+1) = 2 phi(3m+2) has no solution.
-- H3: no run of three starts at k > 5 with k mod 36 outside {2, 10, 22, 30, 34}.

namespace OMA.R_oeis_a318988_R2

open OMA.S_oeis_a318988

/-- For v ≡ 5 (mod 6) there is no v with φ(2v+3) = 2φ(v) and φ(2v+1) = 2φ(v+2). -/
def H1 : Prop :=
  ∀ v : ℕ, v % 6 = 5 →
    ¬ (Nat.totient (2 * v + 3) = 2 * Nat.totient v ∧
      Nat.totient (2 * v + 1) = 2 * Nat.totient (v + 2))

/-- For m ≡ 5 (mod 6) there is no m with φ(2m+1) = 2φ(m) and φ(6m+1) = 2φ(3m+2). -/
def H2 : Prop :=
  ∀ m : ℕ, m % 6 = 5 →
    ¬ (Nat.totient (2 * m + 1) = 2 * Nat.totient m ∧
      Nat.totient (6 * m + 1) = 2 * Nat.totient (3 * m + 2))

/-- No three consecutive tetrahedral numbers C(k+2,3), C(k+3,3), C(k+4,3) with k > 5 and
k mod 36 ∉ {2, 10, 22, 30, 34} have equal totient. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 < k → k % 36 ≠ 2 → k % 36 ≠ 10 → k % 36 ≠ 22 → k % 36 ≠ 30 → k % 36 ≠ 34 →
    ¬ (Nat.totient (Nat.choose (k + 2) 3) = Nat.totient (Nat.choose (k + 3) 3) ∧
      Nat.totient (Nat.choose (k + 3) 3) = Nat.totient (Nat.choose (k + 4) 3))

-- Elementary lemmas

theorem six_mul_tet (k : ℕ) : 6 * tet k = k * (k + 1) * (k + 2) := by
  have h1 := Nat.add_one_mul_choose_eq (k + 1) 2
  have h2 := Nat.add_one_mul_choose_eq k 1
  rw [Nat.choose_one_right] at h2
  unfold tet
  have h3 : (k + 2) * Nat.choose (k + 1) 2 = Nat.choose (k + 2) 3 * 3 := h1
  nlinarith [h2, h3]

theorem tet_eq (k x : ℕ) (h : k * (k + 1) * (k + 2) = 6 * x) : tet k = x := by
  have := six_mul_tet k
  omega

/-- Coprimality from a Bézout-type identity. -/
theorem cop {a b : ℕ} (x y : ℕ) (h : a * x = b * y + 1 ∨ b * y = a * x + 1) : Nat.Coprime a b := by
  have ha : Nat.gcd a b ∣ a * x := Dvd.dvd.mul_right (Nat.gcd_dvd_left a b) x
  have hb : Nat.gcd a b ∣ b * y := Dvd.dvd.mul_right (Nat.gcd_dvd_right a b) y
  rcases h with h | h
  · rw [h] at ha
    exact Nat.dvd_one.mp ((Nat.dvd_add_right hb).mp ha)
  · rw [h] at hb
    exact Nat.dvd_one.mp ((Nat.dvd_add_right ha).mp hb)

theorem phi_two_mul (w : ℕ) (h : 2 ∣ w) : Nat.totient (2 * w) = 2 * Nat.totient w :=
  Nat.totient_mul_of_prime_of_dvd Nat.prime_two h

theorem phi3 (a b c : ℕ) (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    Nat.totient (a * b * c) = Nat.totient a * Nat.totient b * Nat.totient c := by
  rw [Nat.totient_mul (Nat.Coprime.mul_left hac hbc), Nat.totient_mul hab]

-- Class k ≡ 10 (mod 12): k = 12t + 10, v = 6t + 5

/-- A run of three at k = 12t + 10 gives a solution of the H1 system with v = 6t + 5. -/
theorem classA (t : ℕ)
    (h0 : Nat.totient (tet (12 * t + 10)) = Nat.totient (tet (12 * t + 10 + 1)))
    (h1 : Nat.totient (tet (12 * t + 10 + 1)) = Nat.totient (tet (12 * t + 10 + 2))) :
    Nat.totient (2 * (6 * t + 5) + 3) = 2 * Nat.totient (6 * t + 5) ∧
      Nat.totient (2 * (6 * t + 5) + 1) = 2 * Nat.totient (6 * t + 5 + 2) := by
  -- v = 6t+5, A = 2v+1, B = 2v+3, P = v+2, w = 2t+2 = (v+1)/3
  have e0 : tet (12 * t + 10) = (6 * t + 5) * (12 * t + 11) * (2 * (2 * t + 2)) :=
    tet_eq _ _ (by ring)
  have e1 : tet (12 * t + 10 + 1) = (12 * t + 11) * (12 * t + 13) * (2 * t + 2) :=
    tet_eq _ _ (by ring)
  have e2 : tet (12 * t + 10 + 2) = (2 * (2 * t + 2)) * (6 * t + 7) * (12 * t + 13) :=
    tet_eq _ _ (by ring)
  have cvA : Nat.Coprime (6 * t + 5) (12 * t + 11) := cop 2 1 (Or.inr (by ring))
  have cv2 : Nat.Coprime (6 * t + 5) 2 := cop 1 (3 * t + 2) (Or.inl (by ring))
  have cvw : Nat.Coprime (6 * t + 5) (2 * t + 2) := cop 1 3 (Or.inr (by ring))
  have cA2 : Nat.Coprime (12 * t + 11) 2 := cop 1 (6 * t + 5) (Or.inl (by ring))
  have cAw : Nat.Coprime (12 * t + 11) (2 * t + 2) := cop 1 6 (Or.inr (by ring))
  have cAB : Nat.Coprime (12 * t + 11) (12 * t + 13) := cop (6 * t + 6) (6 * t + 5) (Or.inl (by ring))
  have cB2 : Nat.Coprime (12 * t + 13) 2 := cop 1 (6 * t + 6) (Or.inl (by ring))
  have cBw : Nat.Coprime (12 * t + 13) (2 * t + 2) := cop 1 6 (Or.inl (by ring))
  have cP2 : Nat.Coprime (6 * t + 7) 2 := cop 1 (3 * t + 3) (Or.inl (by ring))
  have cPw : Nat.Coprime (6 * t + 7) (2 * t + 2) := cop 1 3 (Or.inl (by ring))
  have cPB : Nat.Coprime (6 * t + 7) (12 * t + 13) := cop 2 1 (Or.inl (by ring))
  have d2 : 2 ∣ 2 * t + 2 := ⟨t + 1, by ring⟩
  rw [e0, e1, phi3 _ _ _ cvA (Nat.Coprime.mul_right cv2 cvw) (Nat.Coprime.mul_right cA2 cAw),
    phi3 _ _ _ cAB cAw cBw, phi_two_mul _ d2] at h0
  rw [e1, e2, phi3 _ _ _ cAB cAw cBw,
    phi3 _ _ _ (Nat.Coprime.mul_left cP2.symm cPw.symm) (Nat.Coprime.mul_left cB2.symm cBw.symm) cPB,
    phi_two_mul _ d2] at h1
  have pA : 0 < Nat.totient (12 * t + 11) := Nat.totient_pos.mpr (by omega)
  have pB : 0 < Nat.totient (12 * t + 13) := Nat.totient_pos.mpr (by omega)
  have pw : 0 < Nat.totient (2 * t + 2) := Nat.totient_pos.mpr (by omega)
  rw [show 2 * (6 * t + 5) + 3 = 12 * t + 13 by ring, show 2 * (6 * t + 5) + 1 = 12 * t + 11 by ring,
    show 6 * t + 5 + 2 = 6 * t + 7 by ring]
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pA pw)
    linarith [h0]
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pB pw)
    linarith [h1]

-- Class k ≡ 30 (mod 36): k = 36t + 30, m = 6t + 5

/-- A run of three at k = 36t + 30 gives a solution of the H2 system with m = 6t + 5. -/
theorem classD (t : ℕ)
    (h0 : Nat.totient (tet (36 * t + 30)) = Nat.totient (tet (36 * t + 30 + 1)))
    (h1 : Nat.totient (tet (36 * t + 30 + 1)) = Nat.totient (tet (36 * t + 30 + 2))) :
    Nat.totient (2 * (6 * t + 5) + 1) = 2 * Nat.totient (6 * t + 5) ∧
      Nat.totient (6 * (6 * t + 5) + 1) = 2 * Nat.totient (3 * (6 * t + 5) + 2) := by
  -- m = 6t+5, N = 6m+1, M = 2m+1, R = 3m+2, w = 18t+16 = 3m+1
  have e0 : tet (36 * t + 30) = (6 * t + 5) * (36 * t + 31) * (2 * (18 * t + 16)) :=
    tet_eq _ _ (by ring)
  have e1 : tet (36 * t + 30 + 1) = (36 * t + 31) * (18 * t + 16) * (12 * t + 11) :=
    tet_eq _ _ (by ring)
  have e2 : tet (36 * t + 30 + 2) = (2 * (18 * t + 16)) * (12 * t + 11) * (18 * t + 17) :=
    tet_eq _ _ (by ring)
  have cmN : Nat.Coprime (6 * t + 5) (36 * t + 31) := cop 6 1 (Or.inr (by ring))
  have cm2 : Nat.Coprime (6 * t + 5) 2 := cop 1 (3 * t + 2) (Or.inl (by ring))
  have cmw : Nat.Coprime (6 * t + 5) (18 * t + 16) := cop 3 1 (Or.inr (by ring))
  have cN2 : Nat.Coprime (36 * t + 31) 2 := cop 1 (18 * t + 15) (Or.inl (by ring))
  have cNw : Nat.Coprime (36 * t + 31) (18 * t + 16) := cop 1 2 (Or.inr (by ring))
  have cNM : Nat.Coprime (36 * t + 31) (12 * t + 11) := cop (6 * t + 5) (18 * t + 14) (Or.inl (by ring))
  have cwM : Nat.Coprime (18 * t + 16) (12 * t + 11) := cop 2 3 (Or.inr (by ring))
  have cM2 : Nat.Coprime (12 * t + 11) 2 := cop 1 (6 * t + 5) (Or.inl (by ring))
  have cR2 : Nat.Coprime (18 * t + 17) 2 := cop 1 (9 * t + 8) (Or.inl (by ring))
  have cwR : Nat.Coprime (18 * t + 16) (18 * t + 17) := cop 1 1 (Or.inr (by ring))
  have cMR : Nat.Coprime (12 * t + 11) (18 * t + 17) := cop 3 2 (Or.inr (by ring))
  have d2 : 2 ∣ 18 * t + 16 := ⟨9 * t + 8, by ring⟩
  rw [e0, e1, phi3 _ _ _ cmN (Nat.Coprime.mul_right cm2 cmw) (Nat.Coprime.mul_right cN2 cNw),
    phi3 _ _ _ cNw cNM cwM, phi_two_mul _ d2] at h0
  rw [e1, e2, phi3 _ _ _ cNw cNM cwM,
    phi3 _ _ _ (Nat.Coprime.mul_left cM2.symm cwM) (Nat.Coprime.mul_left cR2.symm cwR) cMR,
    phi_two_mul _ d2] at h1
  have pN : 0 < Nat.totient (36 * t + 31) := Nat.totient_pos.mpr (by omega)
  have pM : 0 < Nat.totient (12 * t + 11) := Nat.totient_pos.mpr (by omega)
  have pw : 0 < Nat.totient (18 * t + 16) := Nat.totient_pos.mpr (by omega)
  rw [show 2 * (6 * t + 5) + 1 = 12 * t + 11 by ring, show 6 * (6 * t + 5) + 1 = 36 * t + 31 by ring,
    show 3 * (6 * t + 5) + 2 = 18 * t + 17 by ring]
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pN pw)
    linarith [h0]
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pM pw)
    linarith [h1]

-- No run of three at j > 5 with j ≢ 2 (mod 36)

theorem no_triple (h1 : H1) (h2 : H2) (h3 : H3) (j : ℕ) (hj : 5 < j) (hj2 : j % 36 ≠ 2)
    (a : Nat.totient (tet j) = Nat.totient (tet (j + 1)))
    (b : Nat.totient (tet (j + 1)) = Nat.totient (tet (j + 2))) : False := by
  by_cases hA : j % 12 = 10
  · obtain ⟨t, rfl⟩ : ∃ t, j = 12 * t + 10 := ⟨j / 12, by omega⟩
    exact h1 (6 * t + 5) (by omega) (classA t a b)
  by_cases hD : j % 36 = 30
  · obtain ⟨t, rfl⟩ : ∃ t, j = 36 * t + 30 := ⟨j / 36, by omega⟩
    exact h2 (6 * t + 5) (by omega) (classD t a b)
  exact h3 j hj hj2 (by omega) (by omega) hD (by omega) ⟨a, b⟩

-- The reduction

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a318988.main := by
  rintro h1 h2 h3 ⟨k, hk, e0, e1, e2⟩
  by_cases hsmall : k ≤ 4
  · -- phi(tet 1..5) = 1, 2, 4, 8, 24: the first equality already fails
    interval_cases k <;> revert e0 <;> decide
  by_cases h36 : k % 36 = 2 ∨ k = 5
  · -- use the run of three starting at k + 1 (here k + 1 > 5 and k + 1 is not 2 mod 36)
    exact no_triple h1 h2 h3 (k + 1) (by omega) (by omega) e1 e2
  · exact no_triple h1 h2 h3 k (by omega) (by omega) e0 e1

end OMA.R_oeis_a318988_R2
