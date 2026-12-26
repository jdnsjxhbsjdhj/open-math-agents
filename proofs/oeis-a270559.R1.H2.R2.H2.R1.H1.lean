import OMAReductions.R_oeis_a270559_R1_H2_R2_H2_R1

/-!
Proof of `oeis-a270559.R1.H2.R2.H2.R1.H1`.
For every `300 < n ≤ 600`, we exhibit `x ∈ {±1, ±2, ±3, ±4, ±5}` with `m = n - (x^4 + x^3) > 0`
such that every prime factor of `8*m + 1` is `≡ 1 or 3 (mod 8)` (so `(8*m + 1).factorization p = 0`
for all primes `p ≡ 5, 7 (mod 8)`) and either `m` is not a square or `8*m + 1` is composite.
-/

namespace OMA.P_oeis_a270559_R1_H2_R2_H2_R1_H1

private def noDivBin (n : ℕ) : ℕ → ℕ → Bool
  | 0, k => decide (n < k * k) || decide (n % k ≠ 0)
  | d + 1, lo => if n < lo * lo then true else noDivBin n d lo && noDivBin n d (lo + 2 ^ d)

private lemma noDivBin_sound (n : ℕ) : ∀ d lo, noDivBin n d lo = true →
    ∀ x, lo ≤ x → x < lo + 2 ^ d → n < x * x ∨ n % x ≠ 0
  | 0, lo, h, x, h1, h2 => by
    have hx : x = lo := by omega
    subst hx
    simp only [noDivBin, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h
  | d + 1, lo, h, x, h1, h2 => by
    simp only [noDivBin] at h
    by_cases hlt : n < lo * lo
    · left
      have hmul : lo * lo ≤ x * x := Nat.mul_le_mul h1 h1
      omega
    · rw [if_neg hlt, Bool.and_eq_true] at h
      by_cases hmid : x < lo + 2 ^ d
      · exact noDivBin_sound n d lo h.1 x h1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        exact noDivBin_sound n d (lo + 2 ^ d) h.2 x (by omega) (by omega)

private lemma noDivBin_false (n : ℕ) : ∀ d lo, noDivBin n d lo = false →
    ∃ x, lo ≤ x ∧ x * x ≤ n ∧ n % x = 0
  | 0, lo, h => by
    simp only [noDivBin, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_not] at h
    exact ⟨lo, le_refl lo, h.1, h.2⟩
  | d + 1, lo, h => by
    simp only [noDivBin] at h
    by_cases hlt : n < lo * lo
    · rw [if_pos hlt] at h; cases h
    · rw [if_neg hlt, Bool.and_eq_false_iff] at h
      rcases h with h1 | h2
      · exact noDivBin_false n d lo h1
      · obtain ⟨x, hx1, hx2, hx3⟩ := noDivBin_false n d (lo + 2 ^ d) h2
        exact ⟨x, le_trans (Nat.le_add_right lo (2 ^ d)) hx1, hx2, hx3⟩

private def isPrimeBin (d n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < (2 ^ d + 2) ^ 2) && noDivBin n d 2

private lemma isPrimeBin_sound (d n : ℕ) (h : isPrimeBin d n = true) : n.Prime := by
  simp only [isPrimeBin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hbound⟩, hnd⟩ := h
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmlt : n.minFac < 2 + 2 ^ d := by
    by_contra hge
    have hmul : (2 ^ d + 2) * (2 ^ d + 2) ≤ n.minFac * n.minFac :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hbound
    omega
  have hmdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases noDivBin_sound n d 2 hnd n.minFac hm.two_le hmlt with hlt | hne
  · omega
  · exact hne hmdvd

private lemma isPrimeBin_iff (d n : ℕ) (hn : n < (2 ^ d + 2) ^ 2) :
    isPrimeBin d n = true ↔ n.Prime := by
  refine ⟨isPrimeBin_sound d n, fun hp => ?_⟩
  simp only [isPrimeBin, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hp.two_le, hn⟩, ?_⟩
  cases hnd : noDivBin n d 2 with
  | true => rfl
  | false =>
    obtain ⟨x, hx2, hxsq, hxmod⟩ := noDivBin_false n d 2 hnd
    have hdvd : x ∣ n := Nat.dvd_of_mod_eq_zero hxmod
    have hxlt : x < n := by
      have : 2 * x ≤ x * x := Nat.mul_le_mul_right x hx2
      omega
    rcases hp.eq_one_or_self_of_dvd x hdvd with rfl | rfl <;> omega


private def stripFac (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | f + 1, m =>
    if m % d = 0 then
      let r := stripFac d f (m / d)
      (r.1 + 1, r.2)
    else (0, m)

private lemma stripFac_eq (d : ℕ) : ∀ f m, d ^ (stripFac d f m).1 * (stripFac d f m).2 = m
  | 0, m => by simp [stripFac]
  | f + 1, m => by
    simp only [stripFac]
    by_cases h : m % d = 0
    · rw [if_pos h]
      have ih := stripFac_eq d f (m / d)
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
      rw [pow_succ', mul_assoc, ih, hmul]
    · rw [if_neg h]; simp

private def stripList : List ℕ → ℕ → ℕ
  | [], t => t
  | q :: qs, t => stripList qs (stripFac q 8 t).2

private lemma stripList_sound :
    ∀ qs : List ℕ, (∀ q ∈ qs, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
      ∀ t : ℕ, ∃ A : ℕ, t = A * stripList qs t ∧
        ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → ¬ p ∣ A
  | [], _, t => ⟨1, (one_mul t).symm, fun p hp _ hd => by
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega⟩
  | q :: qs, hqs, t => by
    have hq : q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3) := hqs q (List.mem_cons_self ..)
    have hqs' : ∀ r ∈ qs, r.Prime ∧ (r % 8 = 1 ∨ r % 8 = 3) :=
      fun r hr => hqs r (List.mem_cons_of_mem q hr)
    set r := stripFac q 8 t
    have htr : q ^ r.1 * r.2 = t := stripFac_eq q 8 t
    obtain ⟨A, hA_eq, hA_nd⟩ := stripList_sound qs hqs' r.2
    refine ⟨q ^ r.1 * A, ?_, ?_⟩
    · simp only [stripList]
      calc t = q ^ r.1 * r.2 := htr.symm
        _ = q ^ r.1 * (A * stripList qs r.2) := congrArg (q ^ r.1 * ·) hA_eq
        _ = q ^ r.1 * A * stripList qs (stripFac q 8 t).2 := by rw [mul_assoc]
    · intro p hp hp57 hd
      rcases hp.dvd_mul.mp hd with hdq | hdA
      · have hdpq : p ∣ q := hp.dvd_of_dvd_pow hdq
        rcases hq.1.eq_one_or_self_of_dvd p hdpq with h1 | rfl
        · exact absurd h1 hp.ne_one
        · omega
      · exact hA_nd p hp hp57 hdA

private def strip13List : List ℕ := [3, 11, 17, 19, 41, 43, 59, 67]

private lemma strip13List_ok : ∀ q ∈ strip13List, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
  intro q hq
  simp only [strip13List, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨isPrimeBin_sound 5 _ (by decide), by decide⟩

private def allP13 (t : ℕ) : Bool :=
  let rem := stripList strip13List t
  decide (rem = 1) || ((decide (rem % 8 = 1) || decide (rem % 8 = 3)) && isPrimeBin 7 rem)

private lemma allP13_sound (t : ℕ) (h : allP13 t = true) :
    ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (t.factorization p) := by
  intro p hp hp57
  have hnd : ¬ p ∣ t := by
    obtain ⟨A, hA_eq, hA_nd⟩ := stripList_sound strip13List strip13List_ok t
    unfold allP13 at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro hd
    rw [hA_eq] at hd
    rcases hp.dvd_mul.mp hd with hdA | hdrem
    · exact hA_nd p hp hp57 hdA
    · rcases h with h1 | ⟨hmod, hprB⟩
      · rw [h1] at hdrem
        have := Nat.le_of_dvd (by decide) hdrem; have := hp.two_le; omega
      · have hremP : (stripList strip13List t).Prime := isPrimeBin_sound 7 _ hprB
        rcases hremP.eq_one_or_self_of_dvd p hdrem with h1 | heq
        · exact absurd h1 hp.ne_one
        · subst heq; omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnd]
  exact ⟨0, rfl⟩

private def xVal : ℕ → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => -2
  | 3 => 2
  | 4 => -3
  | 5 => 3
  | 6 => -4
  | 7 => 4
  | 8 => -5
  | _ => 5

private def xPoly : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 8
  | 3 => 24
  | 4 => 54
  | 5 => 108
  | 6 => 192
  | 7 => 320
  | 8 => 500
  | _ => 750

private lemma xVal_ne_zero : ∀ c : ℕ, xVal c ≠ 0
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => by decide
  | _ + 9 => by change (5 : ℤ) ≠ 0; decide

private lemma xPoly_eq : ∀ c : ℕ, (xPoly c : ℤ) = xVal c ^ 4 + xVal c ^ 3
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => by decide
  | _ + 9 => by change (750 : ℤ) = (5 : ℤ) ^ 4 + (5 : ℤ) ^ 3; decide

private def xCodeOfB0 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | 7 => 3
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 1
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 3
  | 21 => 0
  | 22 => 2
  | 23 => 1
  | 24 => 0
  | _ => 0

private def xCodeOfB1 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 2
  | 10 => 0
  | 11 => 2
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 1
  | 17 => 1
  | 18 => 0
  | 19 => 0
  | 20 => 1
  | 21 => 0
  | 22 => 2
  | 23 => 1
  | 24 => 0
  | _ => 0

private def xCodeOfB2 : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 2
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 2
  | 13 => 0
  | 14 => 2
  | 15 => 1
  | 16 => 0
  | 17 => 2
  | 18 => 0
  | 19 => 2
  | 20 => 0
  | 21 => 2
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | _ => 0

private def xCodeOfB3 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | 9 => 4
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 1
  | 16 => 0
  | 17 => 3
  | 18 => 0
  | 19 => 2
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | _ => 0

private def xCodeOfB4 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 1
  | 12 => 3
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 1
  | 17 => 1
  | 18 => 5
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 1
  | 24 => 0
  | _ => 0

private def xCodeOfB5 : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 0
  | 14 => 2
  | 15 => 1
  | 16 => 0
  | 17 => 2
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 1
  | 22 => 1
  | 23 => 0
  | 24 => 2
  | _ => 0

private def xCodeOfB6 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 0
  | 12 => 2
  | 13 => 1
  | 14 => 5
  | 15 => 0
  | 16 => 2
  | 17 => 1
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 0
  | 24 => 3
  | _ => 0

private def xCodeOfB7 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 0
  | 6 => 2
  | 7 => 1
  | 8 => 3
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 1
  | 14 => 0
  | 15 => 0
  | 16 => 1
  | 17 => 1
  | 18 => 0
  | 19 => 0
  | 20 => 1
  | 21 => 0
  | 22 => 2
  | 23 => 0
  | 24 => 0
  | _ => 0

private def xCodeOfB8 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 5
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 3
  | 10 => 1
  | 11 => 0
  | 12 => 2
  | 13 => 0
  | 14 => 2
  | 15 => 0
  | 16 => 2
  | 17 => 1
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 1
  | 24 => 0
  | _ => 0

private def xCodeOfB9 : ℕ → ℕ
  | 0 => 4
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | 4 => 0
  | 5 => 3
  | 6 => 0
  | 7 => 2
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 0
  | 14 => 2
  | 15 => 1
  | 16 => 0
  | 17 => 2
  | 18 => 0
  | 19 => 2
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 1
  | 24 => 0
  | _ => 0

private def xCodeOfB10 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 1
  | 16 => 1
  | 17 => 2
  | 18 => 2
  | 19 => 0
  | 20 => 0
  | 21 => 1
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | _ => 0

private def xCodeOfB11 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 3
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 2
  | 10 => 0
  | 11 => 2
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 1
  | 18 => 1
  | 19 => 3
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | _ => 0

private def xCodeOf (i : ℕ) : ℕ :=
  match i / 25 with
  | 0 => xCodeOfB0 (i % 25)
  | 1 => xCodeOfB1 (i % 25)
  | 2 => xCodeOfB2 (i % 25)
  | 3 => xCodeOfB3 (i % 25)
  | 4 => xCodeOfB4 (i % 25)
  | 5 => xCodeOfB5 (i % 25)
  | 6 => xCodeOfB6 (i % 25)
  | 7 => xCodeOfB7 (i % 25)
  | 8 => xCodeOfB8 (i % 25)
  | 9 => xCodeOfB9 (i % 25)
  | 10 => xCodeOfB10 (i % 25)
  | 11 => xCodeOfB11 (i % 25)
  | _ => 0

private def sqWitOfB0 : ℕ → ℕ
  | 0 => 17
  | 1 => 17
  | 2 => 17
  | 3 => 17
  | 4 => 17
  | 5 => 17
  | 6 => 17
  | 7 => 16
  | 8 => 17
  | 9 => 17
  | 10 => 17
  | 11 => 17
  | 12 => 17
  | 13 => 17
  | 14 => 17
  | 15 => 17
  | 16 => 17
  | 17 => 17
  | 18 => 17
  | 19 => 17
  | 20 => 17
  | 21 => 17
  | 22 => 17
  | 23 => 17
  | 24 => 18
  | _ => 0

private def sqWitOfB1 : ℕ → ℕ
  | 0 => 18
  | 1 => 18
  | 2 => 18
  | 3 => 18
  | 4 => 18
  | 5 => 18
  | 6 => 18
  | 7 => 18
  | 8 => 18
  | 9 => 18
  | 10 => 18
  | 11 => 18
  | 12 => 18
  | 13 => 18
  | 14 => 18
  | 15 => 18
  | 16 => 18
  | 17 => 18
  | 18 => 18
  | 19 => 18
  | 20 => 18
  | 21 => 18
  | 22 => 18
  | 23 => 18
  | 24 => 18
  | _ => 0

private def sqWitOfB2 : ℕ → ℕ
  | 0 => 18
  | 1 => 18
  | 2 => 18
  | 3 => 18
  | 4 => 18
  | 5 => 18
  | 6 => 18
  | 7 => 18
  | 8 => 18
  | 9 => 18
  | 10 => 0
  | 11 => 19
  | 12 => 18
  | 13 => 19
  | 14 => 18
  | 15 => 19
  | 16 => 19
  | 17 => 18
  | 18 => 19
  | 19 => 19
  | 20 => 19
  | 21 => 19
  | 22 => 19
  | 23 => 19
  | 24 => 19
  | _ => 0

private def sqWitOfB3 : ℕ → ℕ
  | 0 => 19
  | 1 => 19
  | 2 => 19
  | 3 => 19
  | 4 => 19
  | 5 => 19
  | 6 => 19
  | 7 => 19
  | 8 => 19
  | 9 => 18
  | 10 => 19
  | 11 => 19
  | 12 => 19
  | 13 => 19
  | 14 => 19
  | 15 => 19
  | 16 => 19
  | 17 => 19
  | 18 => 19
  | 19 => 19
  | 20 => 19
  | 21 => 19
  | 22 => 19
  | 23 => 19
  | 24 => 19
  | _ => 0

private def sqWitOfB4 : ℕ → ℕ
  | 0 => 20
  | 1 => 20
  | 2 => 20
  | 3 => 20
  | 4 => 19
  | 5 => 20
  | 6 => 20
  | 7 => 20
  | 8 => 20
  | 9 => 20
  | 10 => 20
  | 11 => 20
  | 12 => 19
  | 13 => 20
  | 14 => 20
  | 15 => 20
  | 16 => 20
  | 17 => 20
  | 18 => 17
  | 19 => 20
  | 20 => 20
  | 21 => 20
  | 22 => 20
  | 23 => 20
  | 24 => 20
  | _ => 0

private def sqWitOfB5 : ℕ → ℕ
  | 0 => 20
  | 1 => 20
  | 2 => 20
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | 6 => 20
  | 7 => 20
  | 8 => 20
  | 9 => 20
  | 10 => 20
  | 11 => 20
  | 12 => 20
  | 13 => 20
  | 14 => 20
  | 15 => 20
  | 16 => 21
  | 17 => 20
  | 18 => 21
  | 19 => 21
  | 20 => 21
  | 21 => 21
  | 22 => 21
  | 23 => 21
  | 24 => 21
  | _ => 0

private def sqWitOfB6 : ℕ → ℕ
  | 0 => 21
  | 1 => 21
  | 2 => 21
  | 3 => 21
  | 4 => 21
  | 5 => 21
  | 6 => 21
  | 7 => 21
  | 8 => 21
  | 9 => 21
  | 10 => 21
  | 11 => 21
  | 12 => 21
  | 13 => 21
  | 14 => 18
  | 15 => 21
  | 16 => 21
  | 17 => 21
  | 18 => 21
  | 19 => 21
  | 20 => 21
  | 21 => 21
  | 22 => 21
  | 23 => 21
  | 24 => 21
  | _ => 0

private def sqWitOfB7 : ℕ → ℕ
  | 0 => 21
  | 1 => 21
  | 2 => 21
  | 3 => 21
  | 4 => 21
  | 5 => 21
  | 6 => 21
  | 7 => 21
  | 8 => 21
  | 9 => 22
  | 10 => 22
  | 11 => 22
  | 12 => 22
  | 13 => 22
  | 14 => 22
  | 15 => 22
  | 16 => 22
  | 17 => 22
  | 18 => 22
  | 19 => 22
  | 20 => 22
  | 21 => 22
  | 22 => 22
  | 23 => 22
  | 24 => 22
  | _ => 0

private def sqWitOfB8 : ℕ → ℕ
  | 0 => 22
  | 1 => 22
  | 2 => 22
  | 3 => 19
  | 4 => 22
  | 5 => 22
  | 6 => 22
  | 7 => 22
  | 8 => 22
  | 9 => 22
  | 10 => 22
  | 11 => 22
  | 12 => 22
  | 13 => 22
  | 14 => 22
  | 15 => 22
  | 16 => 22
  | 17 => 22
  | 18 => 22
  | 19 => 22
  | 20 => 22
  | 21 => 22
  | 22 => 22
  | 23 => 22
  | 24 => 22
  | _ => 0

private def sqWitOfB9 : ℕ → ℕ
  | 0 => 21
  | 1 => 22
  | 2 => 22
  | 3 => 22
  | 4 => 23
  | 5 => 22
  | 6 => 23
  | 7 => 22
  | 8 => 23
  | 9 => 23
  | 10 => 23
  | 11 => 23
  | 12 => 23
  | 13 => 23
  | 14 => 23
  | 15 => 23
  | 16 => 23
  | 17 => 23
  | 18 => 23
  | 19 => 23
  | 20 => 23
  | 21 => 23
  | 22 => 23
  | 23 => 23
  | 24 => 23
  | _ => 0

private def sqWitOfB10 : ℕ → ℕ
  | 0 => 23
  | 1 => 23
  | 2 => 23
  | 3 => 23
  | 4 => 23
  | 5 => 23
  | 6 => 23
  | 7 => 23
  | 8 => 23
  | 9 => 23
  | 10 => 23
  | 11 => 23
  | 12 => 23
  | 13 => 23
  | 14 => 23
  | 15 => 23
  | 16 => 23
  | 17 => 23
  | 18 => 23
  | 19 => 23
  | 20 => 23
  | 21 => 23
  | 22 => 23
  | 23 => 23
  | 24 => 23
  | _ => 0

private def sqWitOfB11 : ℕ → ℕ
  | 0 => 23
  | 1 => 24
  | 2 => 23
  | 3 => 24
  | 4 => 23
  | 5 => 24
  | 6 => 24
  | 7 => 24
  | 8 => 24
  | 9 => 24
  | 10 => 24
  | 11 => 24
  | 12 => 24
  | 13 => 24
  | 14 => 24
  | 15 => 24
  | 16 => 24
  | 17 => 24
  | 18 => 24
  | 19 => 23
  | 20 => 24
  | 21 => 24
  | 22 => 24
  | 23 => 24
  | 24 => 24
  | _ => 0

private def sqWitOf (i : ℕ) : ℕ :=
  match i / 25 with
  | 0 => sqWitOfB0 (i % 25)
  | 1 => sqWitOfB1 (i % 25)
  | 2 => sqWitOfB2 (i % 25)
  | 3 => sqWitOfB3 (i % 25)
  | 4 => sqWitOfB4 (i % 25)
  | 5 => sqWitOfB5 (i % 25)
  | 6 => sqWitOfB6 (i % 25)
  | 7 => sqWitOfB7 (i % 25)
  | 8 => sqWitOfB8 (i % 25)
  | 9 => sqWitOfB9 (i % 25)
  | 10 => sqWitOfB10 (i % 25)
  | 11 => sqWitOfB11 (i % 25)
  | _ => 0

private def chk (i : ℕ) : Bool :=
  let n := 301 + i
  let xp := xPoly (xCodeOf i)
  let m := n - xp
  let s := sqWitOf i
  decide (xp < n) && allP13 (8 * m + 1) &&
  ((decide (s * s < m) && decide (m < (s + 1) * (s + 1))) || !isPrimeBin 7 (8 * m + 1))

private def chkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => chk lo && chkRange (lo + 1) c

private lemma chkRange_sound (lo c : ℕ) (h : chkRange lo c = true) :
    ∀ m, lo ≤ m → m < lo + c → chk m = true := by
  induction c generalizing lo with
  | zero => intro m h1 h2; omega
  | succ c ih =>
    simp only [chkRange, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases heq : m = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

private lemma chk_0 : chkRange 0 20 = true := by decide
private lemma chk_1 : chkRange 20 20 = true := by decide
private lemma chk_2 : chkRange 40 20 = true := by decide
private lemma chk_3 : chkRange 60 20 = true := by decide
private lemma chk_4 : chkRange 80 20 = true := by decide
private lemma chk_5 : chkRange 100 20 = true := by decide
private lemma chk_6 : chkRange 120 20 = true := by decide
private lemma chk_7 : chkRange 140 20 = true := by decide
private lemma chk_8 : chkRange 160 20 = true := by decide
private lemma chk_9 : chkRange 180 20 = true := by decide
private lemma chk_10 : chkRange 200 20 = true := by decide
private lemma chk_11 : chkRange 220 20 = true := by decide
private lemma chk_12 : chkRange 240 20 = true := by decide
private lemma chk_13 : chkRange 260 20 = true := by decide
private lemma chk_14 : chkRange 280 20 = true := by decide

private lemma chk_all (m : ℕ) (hm : m < 300) : chk m = true := by
  by_cases h_0_7 : m < 140
  ·
    by_cases h_0_3 : m < 60
    ·
      by_cases h_0_1 : m < 20
      ·
        exact chkRange_sound 0 20 chk_0 m (by omega) (by omega)
      ·
        by_cases h_1_2 : m < 40
        ·
          exact chkRange_sound 20 20 chk_1 m (by omega) (by omega)
        ·
          exact chkRange_sound 40 20 chk_2 m (by omega) (by omega)
    ·
      by_cases h_3_5 : m < 100
      ·
        by_cases h_3_4 : m < 80
        ·
          exact chkRange_sound 60 20 chk_3 m (by omega) (by omega)
        ·
          exact chkRange_sound 80 20 chk_4 m (by omega) (by omega)
      ·
        by_cases h_5_6 : m < 120
        ·
          exact chkRange_sound 100 20 chk_5 m (by omega) (by omega)
        ·
          exact chkRange_sound 120 20 chk_6 m (by omega) (by omega)
  ·
    by_cases h_7_11 : m < 220
    ·
      by_cases h_7_9 : m < 180
      ·
        by_cases h_7_8 : m < 160
        ·
          exact chkRange_sound 140 20 chk_7 m (by omega) (by omega)
        ·
          exact chkRange_sound 160 20 chk_8 m (by omega) (by omega)
      ·
        by_cases h_9_10 : m < 200
        ·
          exact chkRange_sound 180 20 chk_9 m (by omega) (by omega)
        ·
          exact chkRange_sound 200 20 chk_10 m (by omega) (by omega)
    ·
      by_cases h_11_13 : m < 260
      ·
        by_cases h_11_12 : m < 240
        ·
          exact chkRange_sound 220 20 chk_11 m (by omega) (by omega)
        ·
          exact chkRange_sound 240 20 chk_12 m (by omega) (by omega)
      ·
        by_cases h_13_14 : m < 280
        ·
          exact chkRange_sound 260 20 chk_13 m (by omega) (by omega)
        ·
          exact chkRange_sound 280 20 chk_14 m (by omega) (by omega)

theorem solve : OMA.R_oeis_a270559_R1_H2_R2_H2_R1.H1 := by
  intro n hlo hhi
  set i := n - 301
  have hni : 301 + i = n := by omega
  have hc := chk_all i (by omega)
  unfold chk at hc
  rw [hni] at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨hlt, hp13⟩, hsq_or_comp⟩ := hc
  set c := xCodeOf i
  set m := n - xPoly c
  refine ⟨xVal c, xVal_ne_zero c, m, by omega, ?_, allP13_sound (8 * m + 1) hp13, ?_⟩
  · rw [← xPoly_eq c]
    have hnat : n = xPoly c + m := by omega
    exact_mod_cast hnat
  · intro hpr
    rcases hsq_or_comp with ⟨h1, h2⟩ | hnp
    · rintro ⟨r, hr⟩
      by_cases hrs : r ≤ sqWitOf i
      · have := Nat.mul_le_mul hrs hrs; omega
      · have := Nat.mul_le_mul (by omega : sqWitOf i + 1 ≤ r) (by omega : sqWitOf i + 1 ≤ r); omega
    · have hlt_bound : 8 * m + 1 < (2 ^ 7 + 2) ^ 2 := by omega
      have htr := (isPrimeBin_iff 7 (8 * m + 1) hlt_bound).mpr hpr
      rw [hnp] at htr; cases htr

end OMA.P_oeis_a270559_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a270559_R1_H2_R2_H2_R1.H1 :=
  OMA.P_oeis_a270559_R1_H2_R2_H2_R1_H1.solve
