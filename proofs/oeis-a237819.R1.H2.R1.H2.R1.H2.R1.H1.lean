import OMAReductions.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a237819.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/p/oeis-a237819.R1.H2.R1.H2.R1.H2.R1.H1
-- Zhi-Wei Sun's A237819, part (i), https://oeis.org/A237819.
-- Finite step from @walterreade's reduction, receipt 142055.

/-!
# Short intervals in the bounded part of A237819

For increasing thresholds of m, the next-prime hypothesis forces q
past successive landmarks. In each range we cover every possible m
by intervals [p, p + d], with d ≤ 2q. The kernel checks primality of
the listed left endpoints and the overlap of consecutive intervals.
-/

namespace A237819Intervals

private def covers (d hi : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (hi < lo)
  | lo, p :: ps =>
    decide (p ≤ lo ∧ 1 < p ∧ p.minFac = p) && covers d hi (p + d + 1) ps

private theorem sound {d hi m : ℕ} (ps : List ℕ) (lo : ℕ)
    (ok : covers d hi lo ps = true) (hl : lo ≤ m) (hu : m ≤ hi) :
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ m ≤ p + d := by
  induction ps generalizing lo with
  | nil =>
    have := of_decide_eq_true (show decide (hi < lo) = true from ok)
    omega
  | cons p ps ih =>
    rw [covers, Bool.and_eq_true] at ok
    obtain ⟨h, hp⟩ := of_decide_eq_true ok.1
    by_cases le : m ≤ p + d
    · exact ⟨p, Nat.prime_def_minFac.mpr hp, h.trans hl, le⟩
    · exact ih (p + d + 1) ok.2 (by omega)

end A237819Intervals

open A237819Intervals

theorem OMA.solution : OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r h300 h53 _ _ _ _ _ nextSG m hm hgap
  have step (a b : ℕ) (hb : 1 < b ∧ b.minFac = b)
      (hb' : 1 < 2*b+1 ∧ (2*b+1).minFac = 2*b+1)
      (ha : a ≤ q) (bound : b^2 + 2 ≤ m + a^2) : b ≤ q := by
    by_contra! h
    have hr : r ≤ b := by
      by_contra! h'
      exact nextSG b h h' (Nat.prime_def_minFac.mpr hb) (Nat.prime_def_minFac.mpr hb')
    have := Nat.pow_le_pow_left hr 2
    have := Nat.pow_le_pow_left ha 2
    omega
  have band (lo hi d : ℕ) (ps : List ℕ) (ok : covers d hi lo ps = true)
      (hl : lo ≤ m) (hu : m ≤ hi) (hd : d ≤ 2*q) :
      ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ m ≤ p + 2*q := by
    obtain ⟨p, hp, hpm, hmp⟩ := sound ps lo ok hl hu
    exact ⟨p, hp, hpm, hmp.trans (Nat.add_le_add_left hd p)⟩
  by_cases h : m ≤ 4081
  · exact band 2 4081 106
      [2, 109, 211, 317, 421, 523, 619, 719, 823, 929, 1033, 1129, 1231, 1327, 1433, 1531,
       1637, 1741, 1847, 1951, 2053, 2153, 2251, 2357, 2459, 2557, 2663, 2767, 2861, 2963,
       3067, 3169, 3271, 3373, 3469, 3571, 3677, 3779, 3881, 3967, 4073]
      (by decide +kernel) (by omega) h (by omega)
  have h83 := step 53 83 (by decide +kernel) (by decide +kernel) h53 (by omega)
  by_cases h : m ≤ 5881
  · exact band 4082 5881 166
      [4079, 4243, 4409, 4567, 4733, 4889, 5051, 5209, 5351, 5507, 5669, 5827]
      (by decide +kernel) (by omega) h (by omega)
  have h113 := step 83 113 (by decide +kernel) (by decide +kernel) h83 (by omega)
  have h131 := step 113 131 (by decide +kernel) (by decide +kernel) h113 (by omega)
  by_cases h : m ≤ 12769
  · exact band 5882 12769 262
      [5881, 6143, 6397, 6659, 6917, 7177, 7433, 7691, 7951, 8209, 8467, 8719, 8971, 9227,
       9479, 9739, 9973, 10223, 10477, 10739, 10993, 11251, 11503, 11743, 11987, 12241,
       12503, 12763]
      (by decide +kernel) (by omega) h (by omega)
  have h173 := step 131 173 (by decide +kernel) (by decide +kernel) h131 (by omega)
  have h191 := step 173 191 (by decide +kernel) (by decide +kernel) h173 (by omega)
  by_cases h : m ≤ 17809
  · exact band 12770 17809 382
      [12763, 13127, 13499, 13879, 14251, 14633, 15013, 15391, 15773, 16141, 16519, 16901,
       17257, 17627]
      (by decide +kernel) (by omega) h (by omega)
  have h233 := step 191 233 (by decide +kernel) (by decide +kernel) h191 (by omega)
  have h251 := step 233 251 (by decide +kernel) (by decide +kernel) h233 (by omega)
  have h281 := step 251 281 (by decide +kernel) (by decide +kernel) h251 (by omega)
  have h293 := step 281 293 (by decide +kernel) (by decide +kernel) h281 (by omega)
  have h : m ≤ 43033 := by
    by_contra! bad
    have := step 293 359 (by decide +kernel) (by decide +kernel) h293 (by omega)
    omega
  exact band 17810 43033 586
      [17807, 18379, 18959, 19543, 20129, 20707, 21283, 21863, 22447, 23029, 23609, 24181,
       24767, 25349, 25933, 26513, 27091, 27673, 28229, 28813, 29399, 29983, 30559, 31139,
       31723, 32309, 32887, 33469, 34039, 34613, 35171, 35753, 36319, 36901, 37483, 38069,
       38653, 39239, 39821, 40387, 40973, 41549, 42131, 42709]
      (by decide +kernel) (by omega) h (by omega)
