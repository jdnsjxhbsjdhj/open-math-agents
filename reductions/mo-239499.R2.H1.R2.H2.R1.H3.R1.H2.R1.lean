import OMAReductions.R_mo_239499_R2_H1_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branch-cofactor, mod-7 minimal-cofactor, Gaussian aligned-sign, and Pell-exponential
reduction for MO 239499 same-branch semiprime tail d > 240.

For any putative passing semiprime p * q = 4 + n ^ 2 dividing a single Aurifeuillean branch
B = 2 ^ d + eps * 2 ^ ((d + 1) / 2) + 1 (eps in {-1, 1}) with d > 240:
1. We establish 6 <= a * b, 5583773 <= p * q, and 2363 <= n.
2. For the branch cofactor k = B / (p * q), we prove k % 8 = 5, not 25 | k, exact mod-5 /
   mod-9 / mod-13 branch laws, the Pell-exponential identity
   (2 ^ ((d + 1) / 2) + eps) ^ 2 = 2 * k * n ^ 2 + 8 * k - 1, and prime-order laws for r | k.
3. Splitting by sign alignment in (2 ^ (d + 1) - n)(2 ^ (d + 1) + n):
   - H1 (opposite signs, 5 < k <= 25000): finite branch-cofactor exclusion range.
   - H2 (opposite signs, k = 5): mod-7 quadratic non-residue eliminates eps = -1 completely,
     forcing eps = 1, B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1, d % 24 = 7, not 3 | d, not 7 | d,
     not 13 | d, not 37 | d, n % 9 in {4, 5}, n % 7 in {2, 5}, and
     (2 ^ ((d + 1) / 2) + 1) ^ 2 = 10 * n ^ 2 + 39.
   - H3 (opposite signs, 25000 < k): large-cofactor tail with 25005 <= k and
     223 * n < 2 ^ ((d + 1) / 2).
   - H4 (aligned signs): Gaussian factorization yields u ^ 2 + v ^ 2 = k with u odd,
     v % 16 in {6, 10}, (n - 1)^2 + 4 <= 8 * k, ((n - 1)^2 + 4) * (4 + n^2) <= 8 * B,
     697381 <= k, and 2 ^ ((d - 1) / 2) < 3 * k.
-/

namespace OMA.R_mo_239499_R2_H1_R2_H2_R1_H3_R1_H2_R1

private theorem ab_ge_six {d a b : ℕ} (hd : 240 < d)
    (hd9 : d % 3 = 1 ∨ d % 9 = 3)
    (ha1 : 1 ≤ a) (hab : a < b) (hpar : a % 2 ≠ b % 2)
    (hmod1 : d % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2)
    (hmod9 : d % 9 = 3 → (a + b) % 3 = 1)
    (hsq_lb : ∀ s : ℕ, a * b = s ^ 2 → (16 * d - 15) * a < b) :
    6 ≤ a * b := by
  by_contra hlt
  have ha_le : a ≤ 2 := by nlinarith
  have hb_le : b ≤ 5 := by nlinarith
  interval_cases a <;> interval_cases b <;> try omega
  have h4 := hsq_lb 2 (by decide)
  omega

private theorem pow_two_mod_five (k : ℕ) :
    2 ^ k % 5 = 2 ^ (k % 4) % 5 := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, show 2 ^ 4 % 5 = 1 by decide, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 5), one_mul, Nat.mod_mod]

private theorem pow_two_mod_seven (k : ℕ) :
    2 ^ k % 7 = 2 ^ (k % 3) % 7 := by
  have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, show 2 ^ 3 % 7 = 1 by decide, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 7), one_mul, Nat.mod_mod]

private theorem pow_two_mod_nine (k : ℕ) :
    2 ^ k % 9 = 2 ^ (k % 6) % 9 := by
  have hdiv : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, show 2 ^ 6 % 9 = 1 by decide, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 9), one_mul, Nat.mod_mod]

private theorem pow_two_mod_thirteen (k : ℕ) :
    2 ^ k % 13 = 2 ^ (k % 12) % 13 := by
  have hdiv : k = 12 * (k / 12) + k % 12 := (Nat.div_add_mod k 12).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, show 2 ^ 12 % 13 = 1 by decide, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 13), one_mul, Nat.mod_mod]

private def aurBranch (d : ℕ) (isM : Bool) : ℕ :=
  if isM then 2 ^ d + 2 ^ ((d + 1) / 2) + 1 else 2 ^ d - 2 ^ ((d + 1) / 2) + 1

private theorem aurBranch_odd {d : ℕ} (hd_odd : d % 2 = 1) (isM : Bool) :
    aurBranch d isM % 2 = 1 := by
  unfold aurBranch
  by_cases hd1 : d = 1
  · subst hd1; cases isM <;> decide
  · have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    have h2t : 2 ∣ 2 ^ ((d + 1) / 2) := dvd_pow_self 2 (by omega)
    obtain ⟨u, hu⟩ := h2d
    obtain ⟨v, hv⟩ := h2t
    have hle : 2 ^ ((d + 1) / 2) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    cases isM <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem aurBranch_z_eq {d : ℕ} (hd_odd : d % 2 = 1) (isM : Bool) :
    let x : ℤ := 2 ^ ((d - 1) / 2)
    let e : ℤ := if isM then 1 else -1
    (aurBranch d isM : ℤ) = 2 * x ^ 2 + 2 * e * x + 1 := by
  intro x e
  have h2x : 2 * x = (2 : ℤ) ^ ((d + 1) / 2) := by
    dsimp [x]; rw [mul_comm, ← pow_succ]; congr 1; omega
  have h2x2 : 2 * x ^ 2 = (2 : ℤ) ^ d := by
    dsimp [x]; rw [← pow_mul, mul_comm, ← pow_succ]; congr 1; omega
  unfold aurBranch
  cases isM with
  | true =>
    simp only [↓reduceIte, e]
    push_cast; rw [← h2x2, ← h2x]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, e]
    have hle : 2 ^ ((d + 1) / 2) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.cast_add, Nat.cast_sub hle]; push_cast
    rw [← h2x2, ← h2x]; ring

private theorem aurBranch_dvd_of_dvd_exact {d0 d : ℕ} (hd0_odd : d0 % 2 = 1) (hd_odd : d % 2 = 1)
    (hdvd : d0 ∣ d) (isM0 : Bool) :
    aurBranch d0 isM0 ∣
      aurBranch d (if (d / d0) % 8 = 1 ∨ (d / d0) % 8 = 7 then isM0 else !isM0) := by
  obtain ⟨s, rfl⟩ := hdvd
  have hd0_pos : 0 < d0 := by omega
  rw [Nat.mul_div_cancel_left s hd0_pos]
  have hs_odd : s % 2 = 1 := by
    by_contra h2
    have h2s : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2s d0)
    omega
  set j := s / 2
  have hs_eq : s = 2 * j + 1 := by omega
  set x : ℤ := 2 ^ ((d0 - 1) / 2)
  set y : ℤ := 2 ^ ((d0 * s - 1) / 2)
  set e : ℤ := if isM0 then 1 else -1
  have he2 : e ^ 2 = 1 := by dsimp [e]; cases isM0 <;> norm_num
  set M := aurBranch d0 isM0
  have hMz : (M : ℤ) = 2 * x ^ 2 + 2 * e * x + 1 := aurBranch_z_eq hd0_odd isM0
  have h2y_eq : 2 * y = (2 * x) * (2 * x ^ 2) ^ j := by
    dsimp [x, y]
    have h1 : (2 : ℤ) * (2 ^ ((d0 - 1) / 2)) ^ 2 = (2 : ℤ) ^ d0 := by
      rw [← pow_mul, mul_comm, ← pow_succ]; congr 1; omega
    rw [h1, ← pow_mul]
    have h2 : (2 : ℤ) * 2 ^ ((d0 - 1) / 2) = 2 ^ ((d0 - 1) / 2 + 1) := by
      rw [mul_comm, ← pow_succ]
    have h3 : (2 : ℤ) * 2 ^ ((d0 * s - 1) / 2) = 2 ^ ((d0 * s - 1) / 2 + 1) := by
      rw [mul_comm, ← pow_succ]
    rw [h2, h3, ← pow_add]
    congr 1
    have hd0_eq : d0 = 2 * ((d0 - 1) / 2) + 1 := by omega
    have hmul_eq : d0 * s = 2 * ((d0 - 1) / 2 + d0 * j) + 1 := by
      rw [hs_eq]
      calc d0 * (2 * j + 1) = 2 * (d0 * j) + d0 := by ring
        _ = 2 * (d0 * j) + (2 * ((d0 - 1) / 2) + 1) := by rw [← hd0_eq]
        _ = 2 * ((d0 - 1) / 2 + d0 * j) + 1 := by ring
    rw [hmul_eq]; omega
  have hsq_mod : (2 * x ^ 2) ^ 2 ≡ -1 [ZMOD (M : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2 * x ^ 2 - 2 * e * x + 1), ?_⟩
    rw [hMz]; linear_combination -4 * x ^ 2 * he2
  have h4_mod : (2 * x ^ 2) ^ 4 ≡ 1 [ZMOD (M : ℤ)] := by
    have h1 := hsq_mod.pow 2
    simpa [← pow_mul] using h1
  have hstep_mod : (2 * x ^ 2) ^ j ≡ (2 * x ^ 2) ^ (j % 4) [ZMOD (M : ℤ)] := by
    conv_lhs => rw [← Nat.div_add_mod j 4, pow_add, pow_mul]
    have hq := (h4_mod.pow (j / 4)).mul_right ((2 * x ^ 2) ^ (j % 4))
    simpa using hq
  have h2y_r : 2 * y ≡ (2 * x) * (2 * x ^ 2) ^ (j % 4) [ZMOD (M : ℤ)] := by
    rw [h2y_eq]; exact hstep_mod.mul_left (2 * x)
  have finish : ∀ (isM : Bool) (e' : ℤ),
      e' = (if isM then 1 else -1) →
      (M : ℤ) ∣ (2 * y) ^ 2 + 2 * e' * (2 * y) + 2 →
      M ∣ aurBranch (d0 * s) isM := by
    intro isM e' he' hdiv
    have htarget : (aurBranch (d0 * s) isM : ℤ) = 2 * y ^ 2 + 2 * e' * y + 1 := by
      rw [he']; exact aurBranch_z_eq hd_odd isM
    have h2mul : (M : ℤ) ∣ 2 * (aurBranch (d0 * s) isM : ℤ) := by
      have : 2 * (aurBranch (d0 * s) isM : ℤ) = (2 * y) ^ 2 + 2 * e' * (2 * y) + 2 := by
        rw [htarget]; ring
      rwa [this]
    have h2mul_nat : M ∣ 2 * aurBranch (d0 * s) isM := by exact_mod_cast h2mul
    have hcop2 : Nat.Coprime M 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
        have := Nat.mod_eq_zero_of_dvd h2
        have := aurBranch_odd hd0_odd isM0
        omega)).symm
    exact hcop2.dvd_of_dvd_mul_left h2mul_nat
  have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hr with h0 | h1 | h2 | h3
  · rw [if_pos (Or.inl (by omega))]
    rw [h0, pow_zero, mul_one] at h2y_r
    apply finish isM0 e rfl
    have hmod : (2 * y) ^ 2 + 2 * e * (2 * y) + 2 ≡ (2 * x) ^ 2 + 2 * e * (2 * x) + 2 [ZMOD (M : ℤ)] :=
      ((h2y_r.pow 2).add (h2y_r.mul_left (2 * e))).add_right 2
    have h0' : (M : ℤ) ∣ (2 * x) ^ 2 + 2 * e * (2 * x) + 2 := ⟨2, by rw [hMz]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr h0'))
  · rw [if_neg (by omega)]
    rw [h1, pow_one] at h2y_r
    have hsimp : (2 * x) * (2 * x ^ 2) ≡ 2 * x + 2 * e [ZMOD (M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(2 * x - 2 * e), ?_⟩
      rw [hMz]; linear_combination -4 * x * he2
    have h2y' := h2y_r.trans hsimp
    apply finish (!isM0) (-e) (by dsimp [e]; cases isM0 <;> rfl)
    have hmod : (2 * y) ^ 2 + 2 * (-e) * (2 * y) + 2 ≡
        (2 * x + 2 * e) ^ 2 + 2 * (-e) * (2 * x + 2 * e) + 2 [ZMOD (M : ℤ)] :=
      ((h2y'.pow 2).add (h2y'.mul_left (2 * (-e)))).add_right 2
    have h0' : (M : ℤ) ∣ (2 * x + 2 * e) ^ 2 + 2 * (-e) * (2 * x + 2 * e) + 2 :=
      ⟨2, by rw [hMz]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr h0'))
  · rw [if_neg (by omega)]
    rw [h2] at h2y_r
    have h2y' : 2 * y ≡ -(2 * x) [ZMOD (M : ℤ)] := by
      have := hsq_mod.mul_left (2 * x)
      exact h2y_r.trans (by simpa using this)
    apply finish (!isM0) (-e) (by dsimp [e]; cases isM0 <;> rfl)
    have hmod : (2 * y) ^ 2 + 2 * (-e) * (2 * y) + 2 ≡
        (-(2 * x)) ^ 2 + 2 * (-e) * (-(2 * x)) + 2 [ZMOD (M : ℤ)] :=
      ((h2y'.pow 2).add (h2y'.mul_left (2 * (-e)))).add_right 2
    have h0' : (M : ℤ) ∣ (-(2 * x)) ^ 2 + 2 * (-e) * (-(2 * x)) + 2 :=
      ⟨2, by rw [hMz]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr h0'))
  · rw [if_pos (Or.inr (by omega))]
    rw [h3] at h2y_r
    have hcube : (2 * x ^ 2) ^ 3 ≡ -(2 * x ^ 2) [ZMOD (M : ℤ)] := by
      have : (2 * x ^ 2) ^ 3 = (2 * x ^ 2) ^ 2 * (2 * x ^ 2) := by ring
      rw [this]
      simpa using hsq_mod.mul_right (2 * x ^ 2)
    have hsimp : (2 * x) * (-(2 * x ^ 2)) ≡ -(2 * x + 2 * e) [ZMOD (M : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨2 * x - 2 * e, ?_⟩
      rw [hMz]; linear_combination 4 * x * he2
    have h2y' := (h2y_r.trans (hcube.mul_left (2 * x))).trans hsimp
    apply finish isM0 e rfl
    have hmod : (2 * y) ^ 2 + 2 * e * (2 * y) + 2 ≡
        (-(2 * x + 2 * e)) ^ 2 + 2 * e * (-(2 * x + 2 * e)) + 2 [ZMOD (M : ℤ)] :=
      ((h2y'.pow 2).add (h2y'.mul_left (2 * e))).add_right 2
    have h0' : (M : ℤ) ∣ (-(2 * x + 2 * e)) ^ 2 + 2 * e * (-(2 * x + 2 * e)) + 2 :=
      ⟨2, by rw [hMz]; ring⟩
    exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr h0'))

private theorem exists_aurBranch_dvd {d0 d : ℕ} (hd0_odd : d0 % 2 = 1) (hd_odd : d % 2 = 1)
    (hdvd : d0 ∣ d) (isM : Bool) :
    ∃ isM0 : Bool, aurBranch d0 isM0 ∣ aurBranch d isM := by
  by_cases hcond : (d / d0) % 8 = 1 ∨ (d / d0) % 8 = 7
  · refine ⟨isM, ?_⟩
    simpa [hcond] using aurBranch_dvd_of_dvd_exact hd0_odd hd_odd hdvd isM
  · refine ⟨!isM, ?_⟩
    simpa [hcond] using aurBranch_dvd_of_dvd_exact hd0_odd hd_odd hdvd (!isM)

private theorem aurifeuillean_prod_and_mod8 {d : ℕ} (hd_odd : d % 2 = 1) (hd5 : 5 ≤ d) :
    (2 ^ d - 2 ^ ((d + 1) / 2) + 1) * (2 ^ d + 2 ^ ((d + 1) / 2) + 1) = 4 ^ d + 1 ∧
    (2 ^ d - 2 ^ ((d + 1) / 2) + 1) % 8 = 1 ∧
    (2 ^ d + 2 ^ ((d + 1) / 2) + 1) % 8 = 1 := by
  set t := (d + 1) / 2
  have htd : t < d := by omega
  have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_lt htd)
  have hprod : (2 ^ d - 2 ^ t + 1) * (2 ^ d + 2 ^ t + 1) = 4 ^ d + 1 := by
    zify [hle]
    have h4d : ((4 : ℤ) ^ d) = ((2 : ℤ) ^ d) ^ 2 := by
      rw [← pow_mul, show d * 2 = 2 * d by ring, pow_mul]; norm_num
    have h2t : ((2 : ℤ) ^ t) ^ 2 = 2 * (2 : ℤ) ^ d := by
      rw [← pow_mul, show t * 2 = d + 1 by omega, pow_succ]; ring
    nlinarith
  have h8t : 8 ∣ 2 ^ t := by
    rw [show 2 ^ t = 8 * 2 ^ (t - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (t - 3) = t by omega]]
    exact dvd_mul_right 8 _
  have h8d : 8 ∣ 2 ^ d := by
    rw [show 2 ^ d = 8 * 2 ^ (d - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (d - 3) = d by omega]]
    exact dvd_mul_right 8 _
  obtain ⟨ut, hut⟩ := h8t
  obtain ⟨ud, hud⟩ := h8d
  refine ⟨hprod, by omega, by omega⟩

private theorem branch_mod_five {d : ℕ} (hd_odd : d % 2 = 1) (hd5 : 5 ≤ d) :
    (5 ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ↔ d % 8 = 3 ∨ d % 8 = 5) ∧
    (5 ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ↔ d % 8 = 1 ∨ d % 8 = 7) := by
  set t := (d + 1) / 2
  have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hLm : (2 ^ d - 2 ^ t + 1) % 5 = (5 + 2 ^ d % 5 - 2 ^ t % 5 + 1) % 5 := by
    have h1 := Nat.div_add_mod (2 ^ d) 5
    have h2 := Nat.div_add_mod (2 ^ t) 5
    omega
  have hMm : (2 ^ d + 2 ^ t + 1) % 5 = (2 ^ d % 5 + 2 ^ t % 5 + 1) % 5 := by omega
  rw [pow_two_mod_five d, pow_two_mod_five t] at hLm hMm
  have hcases : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
  constructor
  · rcases hcases with h | h | h | h
    · have hd4 : d % 4 = 1 := by omega
      have ht4 : t % 4 = 1 := by omega
      rw [hd4, ht4] at hLm; norm_num at hLm
      exact ⟨fun hx => absurd (Nat.mod_eq_zero_of_dvd hx) (by omega), fun hx => by omega⟩
    · have hd4 : d % 4 = 3 := by omega
      have ht4 : t % 4 = 2 := by omega
      rw [hd4, ht4] at hLm; norm_num at hLm
      exact ⟨fun _ => Or.inl h, fun _ => Nat.dvd_of_mod_eq_zero hLm⟩
    · have hd4 : d % 4 = 1 := by omega
      have ht4 : t % 4 = 3 := by omega
      rw [hd4, ht4] at hLm; norm_num at hLm
      exact ⟨fun _ => Or.inr h, fun _ => Nat.dvd_of_mod_eq_zero hLm⟩
    · have hd4 : d % 4 = 3 := by omega
      have ht4 : t % 4 = 0 := by omega
      rw [hd4, ht4] at hLm; norm_num at hLm
      exact ⟨fun hx => absurd (Nat.mod_eq_zero_of_dvd hx) (by omega), fun hx => by omega⟩
  · rcases hcases with h | h | h | h
    · have hd4 : d % 4 = 1 := by omega
      have ht4 : t % 4 = 1 := by omega
      rw [hd4, ht4] at hMm; norm_num at hMm
      exact ⟨fun _ => Or.inl h, fun _ => Nat.dvd_of_mod_eq_zero hMm⟩
    · have hd4 : d % 4 = 3 := by omega
      have ht4 : t % 4 = 2 := by omega
      rw [hd4, ht4] at hMm; norm_num at hMm
      exact ⟨fun hx => absurd (Nat.mod_eq_zero_of_dvd hx) (by omega), fun hx => by omega⟩
    · have hd4 : d % 4 = 1 := by omega
      have ht4 : t % 4 = 3 := by omega
      rw [hd4, ht4] at hMm; norm_num at hMm
      exact ⟨fun hx => absurd (Nat.mod_eq_zero_of_dvd hx) (by omega), fun hx => by omega⟩
    · have hd4 : d % 4 = 3 := by omega
      have ht4 : t % 4 = 0 := by omega
      rw [hd4, ht4] at hMm; norm_num at hMm
      exact ⟨fun _ => Or.inr h, fun _ => Nat.dvd_of_mod_eq_zero hMm⟩

private theorem branch_mod_thirteen {d : ℕ} (hd_odd : d % 2 = 1) (hd5 : 5 ≤ d) :
    ((d % 24 = 9 ∨ d % 24 = 15) → 13 ∣ 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∧
    ((d % 24 = 3 ∨ d % 24 = 21) → 13 ∣ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) := by
  set t := (d + 1) / 2
  have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hLm : (2 ^ d - 2 ^ t + 1) % 13 = (13 + 2 ^ d % 13 - 2 ^ t % 13 + 1) % 13 := by
    have h1 := Nat.div_add_mod (2 ^ d) 13
    have h2 := Nat.div_add_mod (2 ^ t) 13
    omega
  have hMm : (2 ^ d + 2 ^ t + 1) % 13 = (2 ^ d % 13 + 2 ^ t % 13 + 1) % 13 := by omega
  rw [pow_two_mod_thirteen d, pow_two_mod_thirteen t] at hLm hMm
  constructor
  · intro h
    rcases h with h | h
    · have hd12 : d % 12 = 9 := by omega
      have ht12 : t % 12 = 5 := by omega
      rw [hd12, ht12] at hLm; norm_num at hLm
      exact Nat.dvd_of_mod_eq_zero hLm
    · have hd12 : d % 12 = 3 := by omega
      have ht12 : t % 12 = 8 := by omega
      rw [hd12, ht12] at hLm; norm_num at hLm
      exact Nat.dvd_of_mod_eq_zero hLm
  · intro h
    rcases h with h | h
    · have hd12 : d % 12 = 3 := by omega
      have ht12 : t % 12 = 2 := by omega
      rw [hd12, ht12] at hMm; norm_num at hMm
      exact Nat.dvd_of_mod_eq_zero hMm
    · have hd12 : d % 12 = 9 := by omega
      have ht12 : t % 12 = 11 := by omega
      rw [hd12, ht12] at hMm; norm_num at hMm
      exact Nat.dvd_of_mod_eq_zero hMm

private theorem branch_mod_nine {d : ℕ} (hd_odd : d % 2 = 1) (hd5 : 5 ≤ d) :
    (d % 12 = 1 → (2 ^ d - 2 ^ ((d + 1) / 2) + 1) % 9 = 1 ∧ (2 ^ d + 2 ^ ((d + 1) / 2) + 1) % 9 = 5) ∧
    (d % 12 = 3 → (2 ^ d - 2 ^ ((d + 1) / 2) + 1) % 9 = 5 ∧ (2 ^ d + 2 ^ ((d + 1) / 2) + 1) % 9 = 4) ∧
    (d % 12 = 7 → (2 ^ d - 2 ^ ((d + 1) / 2) + 1) % 9 = 5 ∧ (2 ^ d + 2 ^ ((d + 1) / 2) + 1) % 9 = 1) ∧
    (d % 12 = 9 → (2 ^ d - 2 ^ ((d + 1) / 2) + 1) % 9 = 4 ∧ (2 ^ d + 2 ^ ((d + 1) / 2) + 1) % 9 = 5) := by
  set t := (d + 1) / 2
  have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hLm : (2 ^ d - 2 ^ t + 1) % 9 = (9 + 2 ^ d % 9 - 2 ^ t % 9 + 1) % 9 := by
    have h1 := Nat.div_add_mod (2 ^ d) 9
    have h2 := Nat.div_add_mod (2 ^ t) 9
    omega
  have hMm : (2 ^ d + 2 ^ t + 1) % 9 = (2 ^ d % 9 + 2 ^ t % 9 + 1) % 9 := by omega
  rw [pow_two_mod_nine d, pow_two_mod_nine t] at hLm hMm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hd6 : d % 6 = 1 := by omega
    have ht6 : t % 6 = 1 := by omega
    rw [hd6, ht6] at hLm hMm; norm_num at hLm hMm; exact ⟨hLm, hMm⟩
  · intro h
    have hd6 : d % 6 = 3 := by omega
    have ht6 : t % 6 = 2 := by omega
    rw [hd6, ht6] at hLm hMm; norm_num at hLm hMm; exact ⟨hLm, hMm⟩
  · intro h
    have hd6 : d % 6 = 1 := by omega
    have ht6 : t % 6 = 4 := by omega
    rw [hd6, ht6] at hLm hMm; norm_num at hLm hMm; exact ⟨hLm, hMm⟩
  · intro h
    have hd6 : d % 6 = 3 := by omega
    have ht6 : t % 6 = 5 := by omega
    rw [hd6, ht6] at hLm hMm; norm_num at hLm hMm; exact ⟨hLm, hMm⟩

private theorem prime_factor_of_four_pow_add_one {d r : ℕ} (hd_odd : d % 2 = 1)
    (hr : r.Prime) (hdvd : r ∣ 4 ^ d + 1) :
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ d := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h0 := Nat.mod_eq_zero_of_dvd hdvd
    have h4 : 2 ∣ 4 ^ d := (show 2 ∣ 4 by decide).trans (dvd_pow_self 4 (by omega))
    obtain ⟨u, hu⟩ := h4
    omega
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hr.two_le
    omega
  have hz := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) r).mpr hdvd
  push_cast at hz
  have hneg : (2 : ZMod r) ^ (2 * d) = -1 := by
    have h4 : (4 : ZMod r) ^ d = (2 : ZMod r) ^ (2 * d) := by rw [pow_mul]; norm_num
    linear_combination hz - h4
  have hr4 : r % 4 = 1 := by
    have hsq : IsSquare (-1 : ZMod r) := ⟨(2 : ZMod r) ^ d, by
      rw [← pow_two, ← pow_mul, show d * 2 = 2 * d by omega]; exact hneg.symm⟩
    have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := r)).mp hsq
    have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    omega
  have h4d : orderOf (2 : ZMod r) ∣ 4 * d := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4 * d = 2 * d * 2 by ring, pow_mul, hneg, neg_one_sq]
  have hnot2d : ¬ orderOf (2 : ZMod r) ∣ 2 * d := by
    intro hd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hneg] at h1
    exact htwo (by linear_combination -h1)
  set o := orderOf (2 : ZMod r)
  have hnot8 : ¬ 8 ∣ o := by
    intro h8
    have := Nat.mod_eq_zero_of_dvd (h8.trans h4d)
    omega
  have h4 : 4 ∣ o := by
    by_contra hnot4
    have hcase : o % 2 = 1 ∨ o % 4 = 2 := by omega
    rcases hcase with hodd | h2
    · have hcop : Nat.Coprime o 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hdvd' : o ∣ 2 * (2 * d) := by rwa [show 2 * (2 * d) = 4 * d by ring]
      exact hnot2d (hcop.dvd_of_dvd_mul_left hdvd')
    · obtain ⟨u, hu⟩ : ∃ u, o = 2 * u := ⟨o / 2, by omega⟩
      have hu_odd : u % 2 = 1 := by omega
      have hu_dvd : u ∣ 2 * d := by
        rw [hu, show 4 * d = 2 * (2 * d) by ring] at h4d
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4d
      have hcop : Nat.Coprime u 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hud : u ∣ d := hcop.dvd_of_dvd_mul_left hu_dvd
      exact hnot2d (hu ▸ Nat.mul_dvd_mul_left 2 hud)
  have hdiv4 : o / 4 ∣ d := by
    have : 4 * (o / 4) ∣ 4 * d := by rwa [show 4 * (o / 4) = o by omega]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) this
  exact ⟨hr4, by omega, hdiv4⟩

private theorem branch_pell_eq {d n k B : ℕ} {ε : ℤ}
    (hd_odd : d % 2 = 1) (hd5 : 5 ≤ d)
    (heps : (ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
            (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1))
    (hB : (4 + n ^ 2) * k = B) :
    ((2 : ℤ) ^ ((d + 1) / 2) + ε) ^ 2 = 2 * (k : ℤ) * (n : ℤ) ^ 2 + 8 * (k : ℤ) - 1 := by
  set t := (d + 1) / 2
  have h2t : 2 * t = d + 1 := by omega
  have hpow : ((2 : ℤ) ^ t) ^ 2 = 2 * (2 : ℤ) ^ d := by
    rw [← pow_mul, show t * 2 = d + 1 by omega, pow_succ]; ring
  have hBz : (B : ℤ) = (2 : ℤ) ^ d + ε * (2 : ℤ) ^ t + 1 := by
    rcases heps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
    · push_cast; ring
  have heps2 : ε ^ 2 = 1 := by rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hBk : (4 + (n : ℤ) ^ 2) * (k : ℤ) = (B : ℤ) := by exact_mod_cast hB
  linear_combination hpow + heps2 - 2 * hBz - 2 * hBk

private theorem aligned_sign_gaussian_bound {d n k B : ℕ} {ε σ : ℤ}
    (hd_odd : d % 2 = 1) (hd240 : 240 < d) (hn : n % 2 = 1) (hn2363 : 2363 ≤ n)
    (heps : (ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
            (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1))
    (hB : (4 + n ^ 2) * k = B)
    (hk8 : k % 8 = 5)
    (hsigma : σ = 1 ∨ σ = -1)
    (hsign : ((4 + n ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (d + 1) - σ * (n : ℤ)) :
    (∃ u v : ℤ,
      u ^ 2 + v ^ 2 = (k : ℤ) ∧
      Int.gcd u v = 1 ∧
      u % 2 = 1 ∧
      v % 16 = (if ε = 1 then 6 else 10) ∧
      σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε ∧
      σ * (n : ℤ) * v + 2 * u = (2 : ℤ) ^ ((d - 1) / 2) ∧
      σ * (n : ℤ) * u - 2 * v = (2 : ℤ) ^ ((d - 1) / 2) + ε) ∧
    (n - 1) ^ 2 + 4 ≤ 8 * k ∧
    ((n - 1) ^ 2 + 4) * (4 + n ^ 2) ≤ 8 * B ∧
    697381 ≤ k ∧
    2 ^ ((d - 1) / 2) < 3 * k := by
  set t := (d + 1) / 2
  have h2t : 2 * t = d + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  set A : ℤ := (2 : ℤ) ^ (t - 1)
  have ht1_eq : t - 1 = (d - 1) / 2 := by omega
  have h2A : 2 * A = (2 : ℤ) ^ t := by
    dsimp [A]
    rw [mul_comm, ← pow_succ, show t - 1 + 1 = t by omega]
  have h2A2 : 2 * A ^ 2 = (2 : ℤ) ^ d := by
    dsimp [A]
    rw [← pow_mul, mul_comm, ← pow_succ, show (t - 1) * 2 + 1 = d by omega]
  have h4A2 : 4 * A ^ 2 = (2 : ℤ) ^ (d + 1) := by
    rw [pow_succ (2 : ℤ) d, ← h2A2]; ring
  have heps2 : ε ^ 2 = 1 := by rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hsig2 : σ ^ 2 = 1 := by rcases hsigma with rfl | rfl <;> norm_num
  have hBz : (B : ℤ) = 2 * A ^ 2 + 2 * ε * A + 1 := by
    rcases heps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hcast : ((2 ^ d - 2 ^ t + 1 : ℕ) : ℤ) = (2 : ℤ) ^ d - (2 : ℤ) ^ t + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
      rw [hcast, ← h2A2, ← h2A]; ring
    · push_cast
      rw [← h2A2, ← h2A]
  set Nz : ℤ := 4 + (n : ℤ) ^ 2
  have hNz_eq : ((4 + n ^ 2 : ℕ) : ℤ) = Nz := by simp [Nz]
  have hNz_pos : (0 : ℤ) < Nz := by dsimp [Nz]; positivity
  have hNB : Nz * (k : ℤ) = (B : ℤ) := by
    rw [← hNz_eq]
    exact_mod_cast hB
  obtain ⟨q0, hq0⟩ := hsign
  rw [hNz_eq, ← h4A2] at hq0
  set X : ℤ := σ * (n : ℤ) * (A + ε) + 2 * A
  set Y : ℤ := σ * (n : ℤ) * A - 2 * (A + ε)
  have hX_eq : X = Nz * (2 * A * (k : ℤ) - (A + ε) * q0) := by
    dsimp [X]
    linear_combination -2 * A * hNB - 2 * A * hBz - (A + ε) * hq0
  have hY_eq : Y = Nz * ((2 * A - 2 * ε) * (k : ℤ) - A * q0) := by
    dsimp [Y]
    linear_combination -(2 * A - 2 * ε) * hNB - (2 * A - 2 * ε) * hBz - A * hq0 + 4 * A * heps2
  set u : ℤ := 2 * A * (k : ℤ) - (A + ε) * q0
  set v : ℤ := (2 * A - 2 * ε) * (k : ℤ) - A * q0
  have hXu : X = Nz * u := hX_eq
  have hYv : Y = Nz * v := hY_eq
  have huv_sq : u ^ 2 + v ^ 2 = (k : ℤ) := by
    have hsum : Nz ^ 2 * (u ^ 2 + v ^ 2) = Nz ^ 2 * (k : ℤ) := by
      have h1 : X ^ 2 + Y ^ 2 = Nz * (2 * A ^ 2 + 2 * ε * A + 1) := by
        dsimp [X, Y, Nz]
        linear_combination ((A + ε) ^ 2 + A ^ 2) * (n : ℤ) ^ 2 * hsig2 + (4 + (n : ℤ) ^ 2) * heps2
      linear_combination -(X + Nz * u) * hXu - (Y + Nz * v) * hYv + h1 - Nz * hBz - Nz * hNB
    have hne : Nz ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hsum
  have hlin1 : σ * (n : ℤ) * u - 2 * v = A + ε := by
    have h1 : Nz * (σ * (n : ℤ) * u - 2 * v) = Nz * (A + ε) := by
      have hXY : σ * (n : ℤ) * X - 2 * Y = Nz * (A + ε) := by
        dsimp [X, Y, Nz]
        linear_combination (A + ε) * (n : ℤ) ^ 2 * hsig2
      linear_combination -(σ * (n : ℤ)) * hXu + 2 * hYv + hXY
    exact mul_left_cancel₀ (ne_of_gt hNz_pos) h1
  have hlin2 : σ * (n : ℤ) * v + 2 * u = A := by
    have h1 : Nz * (σ * (n : ℤ) * v + 2 * u) = Nz * A := by
      have hXY : σ * (n : ℤ) * Y + 2 * X = Nz * A := by
        dsimp [X, Y, Nz]
        linear_combination A * (n : ℤ) ^ 2 * hsig2
      linear_combination -(σ * (n : ℤ)) * hYv - 2 * hXu + hXY
    exact mul_left_cancel₀ (ne_of_gt hNz_pos) h1
  have hbez : σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε := by
    linear_combination hlin1 - hlin2
  have hgcd : Int.gcd u v = 1 := by
    set g := Int.gcd u v
    have hgu : (g : ℤ) ∣ u := Int.gcd_dvd_left u v
    have hgv : (g : ℤ) ∣ v := Int.gcd_dvd_right u v
    have hgeps : (g : ℤ) ∣ ε := by
      rw [← hbez]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub hgu hgv) _)
        (dvd_mul_of_dvd_right (dvd_add hgu hgv) _)
    have hg1 : g ∣ 1 := by
      rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have h1 : (g : ℤ) ∣ 1 := by simpa using hgeps
        exact_mod_cast h1
      · exact_mod_cast hgeps
    exact Nat.dvd_one.mp hg1
  have h16A : (16 : ℤ) ∣ A := by
    dsimp [A]
    have hsplit : t - 1 = 4 + (t - 5) := by omega
    rw [hsplit, pow_add]
    exact dvd_mul_of_dvd_left (by norm_num) _
  obtain ⟨A', hA'⟩ := h16A
  have hv_even : (2 : ℤ) ∣ v := by
    have h2div : (2 : ℤ) ∣ σ * (n : ℤ) * v := ⟨8 * A' - u, by linear_combination hlin2 + hA'⟩
    obtain ⟨w, hw⟩ := h2div
    refine ⟨v / 2, ?_⟩
    by_contra hne
    have hv1 : v = 2 * (v / 2) + 1 := by omega
    have hn1 : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by omega
    rcases hsigma with rfl | rfl
    · have : 2 * (2 * ((n / 2 : ℕ) : ℤ) * (v / 2) + ((n / 2 : ℕ) : ℤ) + (v / 2)) + 1 = 2 * w := by
        linear_combination hw - (2 * ((n / 2 : ℕ) : ℤ) + 1) * hv1 - (v : ℤ) * hn1
      omega
    · have : -(2 * (2 * ((n / 2 : ℕ) : ℤ) * (v / 2) + ((n / 2 : ℕ) : ℤ) + (v / 2)) + 1) = 2 * w := by
        linear_combination hw + (2 * ((n / 2 : ℕ) : ℤ) + 1) * hv1 + (v : ℤ) * hn1
      omega
  obtain ⟨v', hv'⟩ := hv_even
  have hu_odd : u % 2 = 1 := by
    by_contra hne
    have hu0 : u = 2 * (u / 2) := by omega
    have h2k : (k : ℤ) = 2 * (2 * (u / 2) ^ 2 + 2 * v' ^ 2) := by
      rw [hu0, hv'] at huv_sq
      linarith only [huv_sq]
    omega
  have hv_mod16 : v % 16 = (if ε = 1 then 6 else 10) := by
    have hcomb : -(4 + (n : ℤ) ^ 2) * v' = A + ε - σ * (n : ℤ) * (8 * A') := by
      have hlin2' : σ * (n : ℤ) * (2 * v') + 2 * u = 16 * A' := by rwa [hA', hv'] at hlin2
      have hu_eq : u = 8 * A' - σ * (n : ℤ) * v' := by linarith only [hlin2']
      linear_combination hlin1 - σ * (n : ℤ) * hu_eq + 2 * hv' + (n : ℤ) ^ 2 * v' * hsig2
    have hN8z : (4 + (n : ℤ) ^ 2) % 8 = 5 := by
      have hn8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      have hnat : (4 + n ^ 2) % 8 = 5 := by
        rw [Nat.add_mod, Nat.pow_mod]
        rcases hn8 with h | h | h | h <;> norm_num [h]
      exact_mod_cast hnat
    have hmod8 : (-(4 + (n : ℤ) ^ 2) * v') % 8 = ε % 8 := by
      rw [hcomb, hA']
      have : 16 * A' + ε - σ * (n : ℤ) * (8 * A') = ε + 8 * (2 * A' - σ * (n : ℤ) * A') := by ring
      rw [this]
      omega
    have hN_split : 4 + (n : ℤ) ^ 2 = 8 * ((4 + (n : ℤ) ^ 2) / 8) + 5 := by omega
    have hv'8 : (-5 * v') % 8 = ε % 8 := by
      rw [hN_split] at hmod8
      have : -(8 * ((4 + (n : ℤ) ^ 2) / 8) + 5) * v' =
          (-5 * v') + 8 * (-((4 + (n : ℤ) ^ 2) / 8) * v') := by ring
      rw [this] at hmod8
      omega
    rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte]
      have : v' % 8 = 5 := by omega
      omega
    · simp only [↓reduceIte]
      have : v' % 8 = 3 := by omega
      omega
  have hdiff_ne : u - v ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_sub] at hbez
    rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hdiff_sq : (1 : ℤ) ≤ (u - v) ^ 2 := by
    have hpos : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    omega
  have hnsq_le_z : ((n : ℤ) - 1) ^ 2 + 4 ≤ 8 * (k : ℤ) := by
    have h1 : (n : ℤ) * |u - v| = |2 * (u + v) + ε| := by
      have hmul : |σ * (n : ℤ) * (u - v)| = |2 * (u + v) + ε| := by
        congr 1; linarith
      rw [abs_mul, abs_mul] at hmul
      have habs_sig : |σ| = 1 := by rcases hsigma with rfl | rfl <;> norm_num
      have habs_n : |(n : ℤ)| = (n : ℤ) := abs_of_nonneg (Int.natCast_nonneg n)
      rw [habs_sig, one_mul, habs_n] at hmul
      exact hmul
    have habs_diff : (1 : ℤ) ≤ |u - v| := by
      have hpos : 0 < |u - v| := abs_pos.mpr hdiff_ne
      omega
    have habs_eps : |ε| = 1 := by rcases heps with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    have htri : |2 * (u + v) + ε| ≤ 2 * |u + v| + 1 := by
      calc |2 * (u + v) + ε| ≤ |2 * (u + v)| + |ε| := abs_add_le _ _
        _ = 2 * |u + v| + 1 := by rw [abs_mul, habs_eps]; norm_num
    have hle1 : (n : ℤ) - 1 ≤ 2 * |u + v| := by
      have hmul_le : (n : ℤ) * 1 ≤ (n : ℤ) * |u - v| :=
        mul_le_mul_of_nonneg_left habs_diff (Int.natCast_nonneg n)
      linarith
    have hsq1 : ((n : ℤ) - 1) ^ 2 ≤ (2 * |u + v|) ^ 2 := by
      have hnn : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
      nlinarith only [hle1, hnn]
    have hsq2 : (2 * |u + v|) ^ 2 = 4 * (u + v) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    have hpar : 4 * (u + v) ^ 2 + 4 * (u - v) ^ 2 = 8 * (u ^ 2 + v ^ 2) := by ring
    linarith [huv_sq, hdiff_sq, hsq1, hsq2, hpar]
  have hnsq_le : (n - 1) ^ 2 + 4 ≤ 8 * k := by
    have h1 : 1 ≤ n := by omega
    zify [h1]; exact hnsq_le_z
  have hfourth : ((n - 1) ^ 2 + 4) * (4 + n ^ 2) ≤ 8 * B := by
    calc ((n - 1) ^ 2 + 4) * (4 + n ^ 2)
        ≤ (8 * k) * (4 + n ^ 2) := Nat.mul_le_mul_right (4 + n ^ 2) hnsq_le
      _ = 8 * ((4 + n ^ 2) * k) := by ring
      _ = 8 * B := by rw [hB]
  have hk_lb : 697381 ≤ k := by
    have h1 : 2362 ≤ n - 1 := by omega
    have hsq : 5579044 ≤ (n - 1) ^ 2 := by
      calc 5579044 = 2362 * 2362 := by norm_num
        _ ≤ (n - 1) * (n - 1) := Nat.mul_le_mul h1 h1
        _ = (n - 1) ^ 2 := by rw [pow_two]
    omega
  have hk_exp : 2 ^ ((d - 1) / 2) < 3 * k := by
    have h98 : 8 * (4 + n ^ 2) ≤ 9 * ((n - 1) ^ 2 + 4) := by
      have hn1 : 1 ≤ n := by omega
      have hn2363z : (2363 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2363
      zify [hn1]
      nlinarith only [hn2363z]
    have hB_ge : 2 ^ (d - 1) < B := by
      have hle1 : 2 ^ t ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
        rw [← pow_succ', show d - 1 + 1 = d by omega]
      rcases heps with ⟨_, hBeq⟩ | ⟨_, hBeq⟩
      · rw [hBeq, h2d]; omega
      · rw [hBeq, h2d]
        have h1 : 0 ≤ 2 ^ (d - 1) := Nat.zero_le _
        have h2 : 0 ≤ 2 ^ t := Nat.zero_le _
        linarith only [h1, h2]
    have hsq_lt : (2 ^ ((d - 1) / 2)) ^ 2 < (3 * k) ^ 2 := by
      have hpow_d1 : (2 ^ ((d - 1) / 2)) ^ 2 = 2 ^ (d - 1) := by
        rw [← pow_mul, show (d - 1) / 2 * 2 = d - 1 by omega]
      rw [hpow_d1]
      have h1 : 8 * B ≤ 72 * k ^ 2 := by
        calc 8 * B = 8 * ((4 + n ^ 2) * k) := by rw [hB]
          _ = 8 * (4 + n ^ 2) * k := by ring
          _ ≤ 9 * ((n - 1) ^ 2 + 4) * k := Nat.mul_le_mul_right k h98
          _ ≤ 9 * (8 * k) * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 9 hnsq_le)
          _ = 72 * k ^ 2 := by ring
      have h3k : (3 * k) ^ 2 = 9 * k ^ 2 := by ring
      omega
    by_contra hle
    have hle' : 3 * k ≤ 2 ^ ((d - 1) / 2) := by omega
    have := Nat.pow_le_pow_left hle' 2
    omega
  have hA_eq : A = (2 : ℤ) ^ ((d - 1) / 2) := by dsimp [A]; rw [ht1_eq]
  rw [hA_eq] at hlin1 hlin2
  exact ⟨⟨u, v, huv_sq, hgcd, hu_odd, hv_mod16, hbez, hlin2, hlin1⟩, hnsq_le, hfourth, hk_lb, hk_exp⟩

private theorem large_k_n_bound {d n k B : ℕ} {ε : ℤ}
    (hd_odd : d % 2 = 1) (hd240 : 240 < d)
    (heps : (ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
            (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1))
    (hB : (4 + n ^ 2) * k = B) (hk25005 : 25005 ≤ k) :
    223 * n < 2 ^ ((d + 1) / 2) := by
  set t := (d + 1) / 2
  have h2t : 2 * t = d + 1 := by omega
  have ht121 : 121 ≤ t := by omega
  have hpow : (2 ^ t) ^ 2 = 2 * 2 ^ d := by
    rw [← pow_mul, show t * 2 = d + 1 by omega, pow_succ]; ring
  have h2B : 2 * B ≤ (2 ^ t) ^ 2 + 2 * 2 ^ t + 2 := by
    rcases heps with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · omega
  have h2t_big : 8001 ≤ 2 ^ t := by
    calc 8001 ≤ 2 ^ 13 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hsq_lt : (223 * n) ^ 2 < (2 ^ t) ^ 2 := by
    have h1 : 50010 * (4 + n ^ 2) ≤ 2 * B := by
      calc 50010 * (4 + n ^ 2) = 2 * ((4 + n ^ 2) * 25005) := by ring
        _ ≤ 2 * ((4 + n ^ 2) * k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hk25005)
        _ = 2 * B := by rw [hB]
    have h2 : 49729 * (2 * B) < 50010 * (2 ^ t) ^ 2 := by
      have hquad : 500 * 2 ^ t + 500 < (2 ^ t) ^ 2 := by nlinarith only [h2t_big]
      omega
    have h3 : 50010 * (223 * n) ^ 2 = 49729 * (50010 * n ^ 2) := by ring
    omega
  by_contra hle
  have hle' : 2 ^ t ≤ 223 * n := by omega
  have := Nat.pow_le_pow_left hle' 2
  omega

private theorem n_ge_2363 {d a b n : ℕ} (hd : 241 ≤ d) (ha : 1 ≤ a) (hab : a < b)
    (hab6 : 6 ≤ a * b) (hn : n % 2 = 1)
    (hdioph : 16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3) : 2363 ≤ n := by
  have hab_sum : 5 ≤ a + b := by
    by_contra h
    have ha_le : a ≤ 2 := by omega
    have hb_le : b ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;> omega
  have hd_sq : 58081 ≤ d ^ 2 := by
    calc 58081 = 241 * 241 := by norm_num
      _ ≤ d * d := Nat.mul_le_mul hd hd
      _ = d ^ 2 := by rw [pow_two]
  have hdab : 58081 * 6 ≤ d ^ 2 * (a * b) := Nat.mul_le_mul hd_sq hab6
  have hds : 241 * 5 ≤ d * (a + b) := Nat.mul_le_mul hd hab_sum
  have h1' : 16 * (58081 * 6) + 4 * (241 * 5) ≤ 16 * d ^ 2 * a * b + 4 * d * (a + b) := by
    have h16 : 16 * d ^ 2 * a * b = 16 * (d ^ 2 * (a * b)) := by ring
    have h4 : 4 * d * (a + b) = 4 * (d * (a + b)) := by ring
    omega
  have hpq_lb : 5580597 ≤ 4 + n ^ 2 := by omega
  by_contra hlt
  have hn_le : n ≤ 2361 := by omega
  have hnsq : n ^ 2 ≤ 5574321 := by
    calc n ^ 2 = n * n := by rw [pow_two]
      _ ≤ 2361 * 2361 := Nat.mul_le_mul hn_le hn_le
      _ = 5574321 := by norm_num
  omega

private theorem n_le_two_pow {d n : ℕ} (hd240 : 240 < d)
    (h5N : 5 * (4 + n ^ 2) ≤ 2 ^ d + 2 ^ ((d + 1) / 2) + 1) : n ≤ 2 ^ (d + 1) := by
  have hMlt : 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ≤ 2 ^ (d + 1) := by
    have hle : 2 ^ ((d + 1) / 2) + 1 ≤ 2 ^ d := by
      have h1' : 2 ^ ((d + 1) / 2 + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have h2' : 2 ^ ((d + 1) / 2 + 1) = 2 * 2 ^ ((d + 1) / 2) := by rw [pow_succ]; ring
      have h3' : 1 ≤ 2 ^ ((d + 1) / 2) := Nat.one_le_two_pow
      omega
    rw [pow_succ]; omega
  have hn_sq : n ≤ n ^ 2 := by simpa [pow_two] using Nat.le_mul_self n
  omega

private theorem mod8_of_mul5 {a b : ℕ} (ha : a % 8 = 5) (hab : (a * b) % 8 = 1) : b % 8 = 5 := by
  rw [Nat.mul_mod, ha] at hab; omega

private theorem mod9_of_mul4 {n k B : ℕ} (ht : 3 ∣ n) (hBk : (4 + n ^ 2) * k = B)
    (hB9 : B % 9 = 4 ∨ B % 9 = 5) : k % 9 = 1 ∨ k % 9 = 8 := by
  obtain ⟨t, rfl⟩ := ht
  have hN9 : (4 + (3 * t) ^ 2) % 9 = 4 := by
    rw [show 4 + (3 * t) ^ 2 = 4 + 9 * t ^ 2 by ring]; omega
  have hmul9 := congrArg (· % 9) hBk
  rw [Nat.mul_mod, hN9] at hmul9
  omega

private theorem mod12_of_odd_dvd3 {d : ℕ} (h2 : d % 2 = 1) (h3 : 3 ∣ d) :
    d % 12 = 3 ∨ d % 12 = 9 := by
  obtain ⟨t, rfl⟩ := h3; omega

private theorem k5_mod7_and_branch_laws {d p q n B : ℕ} {ε : ℤ}
    (hd240 : 240 < d) (hd_odd : d % 2 = 1) (hd_mod9 : d % 3 = 1 ∨ d % 9 = 3)
    (hnot3d : ¬ 3 ∣ d)
    (hp : p.Prime) (hq : q.Prime) (hp965 : 965 ≤ p) (hplt : p < q)
    (h4dp : 4 * d ∣ p - 1) (h4dq : 4 * d ∣ q - 1)
    (hEq : p * q = 4 + n ^ 2)
    (hBeps : (ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
             (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1))
    (hBk : (4 + n ^ 2) * 5 = B)
    (h5_holds : (ε = -1 ∧ (d % 8 = 3 ∨ d % 8 = 5)) ∨ (ε = 1 ∧ (d % 8 = 1 ∨ d % 8 = 7))) :
    ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ∧
    d % 24 = 7 ∧ ¬ 7 ∣ d ∧ ¬ 13 ∣ d ∧ ¬ 37 ∣ d ∧
    (n % 9 = 4 ∨ n % 9 = 5) ∧ (n % 7 = 2 ∨ n % 7 = 5) := by
  have hd5 : 5 ≤ d := by omega
  have hd3_1 : d % 3 = 1 := by
    rcases hd_mod9 with h1' | h9'
    · exact h1'
    · exfalso; exact hnot3d ⟨d / 3, by omega⟩
  obtain ⟨h9_1, _, h9_7, _⟩ := branch_mod_nine hd_odd hd5
  have hN9_opts : (4 + n ^ 2) % 9 = 2 ∨ (4 + n ^ 2) % 9 = 4 ∨
      (4 + n ^ 2) % 9 = 5 ∨ (4 + n ^ 2) % 9 = 8 := by
    rw [Nat.add_mod, Nat.pow_mod]
    have : n % 9 < 9 := Nat.mod_lt n (by decide)
    interval_cases (n % 9) <;> decide
  have hmul9 := congrArg (· % 9) hBk
  rw [Nat.mul_mod] at hmul9
  have hB9_eq : (4 + n ^ 2) % 9 = 2 ∧
      ((ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1 ∧ d % 24 = 13) ∨
       (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ∧ d % 24 = 7)) := by
    rcases hBeps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hd8 : d % 8 = 3 ∨ d % 8 = 5 := by
        rcases h5_holds with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · norm_num at h
      have hd24 : d % 24 = 13 ∨ d % 24 = 19 := by omega
      rcases hd24 with hd24 | hd24
      · have hB1 := (h9_1 (by omega)).1
        rw [hB1] at hmul9
        exact ⟨by omega, Or.inl ⟨rfl, rfl, hd24⟩⟩
      · have hB5 := (h9_7 (by omega)).1
        rw [hB5] at hmul9
        omega
    · have hd8 : d % 8 = 1 ∨ d % 8 = 7 := by
        rcases h5_holds with ⟨h, _⟩ | ⟨_, h⟩
        · norm_num at h
        · exact h
      have hd24 : d % 24 = 1 ∨ d % 24 = 7 := by omega
      rcases hd24 with hd24 | hd24
      · have hB5 := (h9_1 (by omega)).2
        rw [hB5] at hmul9
        omega
      · have hB1 := (h9_7 (by omega)).2
        rw [hB1] at hmul9
        exact ⟨by omega, Or.inr ⟨rfl, rfl, hd24⟩⟩
  have hn9 : n % 9 = 4 ∨ n % 9 = 5 := by
    have h2' := hB9_eq.1
    rw [Nat.add_mod, Nat.pow_mod] at h2'
    have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
    set r := n % 9
    interval_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at h2'
  -- Mod-7 elimination of eps = -1 and residue restriction for eps = 1
  have hmul7 := congrArg (· % 7) hBk
  rw [Nat.mul_mod] at hmul7
  have hB7_elim : ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1 ∧ d % 24 = 7 ∧ (n % 7 = 2 ∨ n % 7 = 5) := by
    rcases hB9_eq.2 with ⟨rfl, rfl, hd24⟩ | ⟨rfl, rfl, hd24⟩
    · exfalso
      set t := (d + 1) / 2
      have hle : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hB7 : (2 ^ d - 2 ^ t + 1) % 7 = (7 + 2 ^ d % 7 - 2 ^ t % 7 + 1) % 7 := by
        have h1 := Nat.div_add_mod (2 ^ d) 7
        have h2 := Nat.div_add_mod (2 ^ t) 7
        omega
      rw [pow_two_mod_seven d, pow_two_mod_seven t,
        show d % 3 = 1 by omega, show t % 3 = 1 by omega] at hB7
      norm_num at hB7
      rw [hB7] at hmul7
      have hN7 : (4 + n ^ 2) % 7 = 3 := by omega
      rw [Nat.add_mod, Nat.pow_mod] at hN7
      have hlt : n % 7 < 7 := Nat.mod_lt n (by decide)
      set r := n % 7
      interval_cases r <;> norm_num at hN7
    · set t := (d + 1) / 2
      have hB7 : (2 ^ d + 2 ^ t + 1) % 7 = (2 ^ d % 7 + 2 ^ t % 7 + 1) % 7 := by omega
      rw [pow_two_mod_seven d, pow_two_mod_seven t,
        show d % 3 = 1 by omega, show t % 3 = 1 by omega] at hB7
      norm_num at hB7
      rw [hB7] at hmul7
      have hN7 : (4 + n ^ 2) % 7 = 1 := by omega
      rw [Nat.add_mod, Nat.pow_mod] at hN7
      have hlt : n % 7 < 7 := Nat.mod_lt n (by decide)
      set r := n % 7
      have hn7 : r = 2 ∨ r = 5 := by
        interval_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hN7
      exact ⟨rfl, rfl, hd24, hn7⟩
  obtain ⟨rfl, hBeq, hd24, hn7⟩ := hB7_elim
  have hM_eq : (p * q) * 5 = aurBranch d true := by
    unfold aurBranch; simp only [↓reduceIte]; rw [hEq, hBk, hBeq]
  have hno_small_prime : ∀ s : ℕ, s.Prime → s ≠ 5 → s < 965 → ¬ s ∣ aurBranch d true := by
    intro s hs hs5 hslt hsdvd
    rw [← hM_eq] at hsdvd
    rcases hs.dvd_mul.mp hsdvd with hspq | hs5'
    · rcases hs.dvd_mul.mp hspq with hsp | hsq
      · have := (Nat.prime_dvd_prime_iff_eq hs hp).mp hsp; omega
      · have := (Nat.prime_dvd_prime_iff_eq hs hq).mp hsq; omega
    · have := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 5)).mp hs5'; omega
  have hnot7 : ¬ 7 ∣ d := by
    intro h7
    obtain ⟨isM0, hdiv⟩ := exists_aurBranch_dvd (by decide : 7 % 2 = 1) hd_odd h7 true
    cases isM0
    · exact hno_small_prime 113 (by norm_num) (by decide) (by decide)
        (dvd_trans (show 113 ∣ aurBranch 7 false from ⟨1, by unfold aurBranch; norm_num⟩) hdiv)
    · exact hno_small_prime 29 (by norm_num) (by decide) (by decide)
        (dvd_trans (show 29 ∣ aurBranch 7 true from ⟨5, by unfold aurBranch; norm_num⟩) hdiv)
  have hnot13 : ¬ 13 ∣ d := by
    intro h13
    obtain ⟨isM0, hdiv⟩ := exists_aurBranch_dvd (by decide : 13 % 2 = 1) hd_odd h13 true
    cases isM0
    · have h1613 : 1613 ∣ (p * q) * 5 :=
        hM_eq ▸ dvd_trans (show 1613 ∣ aurBranch 13 false from ⟨5, by unfold aurBranch; norm_num⟩) hdiv
      have h1613p : Nat.Prime 1613 := by norm_num
      rcases h1613p.dvd_mul.mp h1613 with h1613pq | h1613_5
      · have h4d_1612 : 4 * d ∣ 1612 := by
          rcases h1613p.dvd_mul.mp h1613pq with h1613p' | h1613q'
          · have heq := (Nat.prime_dvd_prime_iff_eq h1613p hp).mp h1613p'
            rwa [← heq] at h4dp
          · have heq := (Nat.prime_dvd_prime_iff_eq h1613p hq).mp h1613q'
            rwa [← heq] at h4dq
        have hd403 : d ∣ 403 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h4d_1612
        obtain ⟨u, hu⟩ := hd403
        have hu1 : u = 1 := by nlinarith only [hd240, hu]
        have hd_eq : d = 403 := by rw [hu1, mul_one] at hu; exact hu.symm
        rw [hd_eq] at hd24
        norm_num at hd24
      · exact (by norm_num : ¬ 1613 ∣ 5) h1613_5
    · exact hno_small_prime 53 (by norm_num) (by decide) (by decide)
        (dvd_trans (show 53 ∣ aurBranch 13 true from ⟨157, by unfold aurBranch; norm_num⟩) hdiv)
  have hnot37 : ¬ 37 ∣ d := by
    intro h37
    obtain ⟨isM0, hdiv⟩ := exists_aurBranch_dvd (by decide : 37 % 2 = 1) hd_odd h37 true
    cases isM0
    · exact hno_small_prime 149 (by norm_num) (by decide) (by decide)
        (dvd_trans (show 149 ∣ aurBranch 37 false from ⟨922405565, by unfold aurBranch; norm_num⟩) hdiv)
    · exact hno_small_prime 593 (by norm_num) (by decide) (by decide)
        (dvd_trans (show 593 ∣ aurBranch 37 true from ⟨231769777, by unfold aurBranch; norm_num⟩) hdiv)
  exact ⟨rfl, hBeq, hd24, hnot7, hnot13, hnot37, hn9, hn7⟩

/-- Finite opposite-sign branch-cofactor exclusion range 5 < k <= 25000. -/
def H1 : Prop :=
  ∀ d p q n k B : ℕ, ∀ ε : ℤ,
    240 < d → d % 2 = 1 → ¬ 9 ∣ d →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    (d % 3 = 1 ∨ d % 9 = 3) →
    p.Prime → q.Prime → 965 ≤ p → p < q →
    ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
    ((p * q) % 5 = 3 ∨ (p * q) % 5 = 4) →
    4 * d ∣ p - 1 → 4 * d ∣ q - 1 →
    Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
    ((ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
     (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1)) →
    (4 + n ^ 2) * k = B →
    5 < k → k ≤ 25000 → k % 8 = 5 → ¬ 25 ∣ k →
    (3 ∣ d → k % 9 = 1 ∨ k % 9 = 8) →
    (3 ∣ d → 3 ∣ n) →
    (∀ r : ℕ, r.Prime → r ∣ k →
      r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ d) →
    n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Isolated minimal branch-cofactor case k = 5 (opposite signs), with eps = -1 eliminated
mod 7, forcing B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1, d % 24 = 7, not 3 | d, not 7 | d,
not 13 | d, not 37 | d, n % 9 in {4, 5}, n % 7 in {2, 5}, and the Pell-exponential equation
(2 ^ ((d + 1) / 2) + 1) ^ 2 = 10 * n ^ 2 + 39. -/
def H2 : Prop :=
  ∀ d p q n a b : ℕ,
    240 < d → d % 2 = 1 → ¬ 9 ∣ d →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    ¬ 3 ∣ d → ¬ 7 ∣ d → ¬ 13 ∣ d → ¬ 37 ∣ d → d % 24 = 7 →
    p.Prime → q.Prime → 965 ≤ p → p + 4 * d ≤ q →
    ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
    ((p * q) % 5 = 3 ∨ (p * q) % 5 = 4) →
    1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
    p = 4 * d * a + 1 → q = 4 * d * b + 1 →
    2363 ≤ n → (n % 9 = 4 ∨ n % 9 = 5) → (n % 7 = 2 ∨ n % 7 = 5) →
    16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3 →
    (8 * a * b * d + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
    (∀ s : ℕ, a * b = s ^ 2 → (16 * d - 15) * a < b) →
    13 ≤ orderOf (2 : ZMod p) / 4 → 13 ≤ orderOf (2 : ZMod q) / 4 →
    Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
    (4 + n ^ 2) * 5 = 2 ^ d + 2 ^ ((d + 1) / 2) + 1 →
    ((2 : ℤ) ^ ((d + 1) / 2) + 1) ^ 2 = 10 * (n : ℤ) ^ 2 + 39 →
    ((p ∣ 2 ^ (d + 1) - n ∧ q ∣ 2 ^ (d + 1) + n) ∨
     (p ∣ 2 ^ (d + 1) + n ∧ q ∣ 2 ^ (d + 1) - n)) →
    n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Opposite-sign large branch-cofactor tail k > 25000 (hence 25005 <= k and
223 * n < 2 ^ ((d + 1) / 2)), carrying all modular, prime-order, and Pell laws. -/
def H3 : Prop :=
  ∀ d p q n a b k B : ℕ, ∀ ε : ℤ,
    240 < d → d % 2 = 1 → ¬ 9 ∣ d →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    (d % 3 = 1 ∨ d % 9 = 3) →
    p.Prime → q.Prime → 965 ≤ p → p + 4 * d ≤ q →
    ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
    ((p * q) % 5 = 3 ∨ (p * q) % 5 = 4) →
    1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
    p = 4 * d * a + 1 → q = 4 * d * b + 1 →
    2363 ≤ n →
    16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3 →
    (8 * a * b * d + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
    (∀ s : ℕ, a * b = s ^ 2 → (16 * d - 15) * a < b) →
    13 ≤ orderOf (2 : ZMod p) / 4 → 13 ≤ orderOf (2 : ZMod q) / 4 →
    Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
    ((ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
     (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1)) →
    (4 + n ^ 2) * k = B →
    25005 ≤ k → 223 * n < 2 ^ ((d + 1) / 2) →
    k % 8 = 5 → ¬ 25 ∣ k →
    (5 ∣ k ↔ (ε = -1 ∧ (d % 8 = 3 ∨ d % 8 = 5)) ∨ (ε = 1 ∧ (d % 8 = 1 ∨ d % 8 = 7))) →
    (3 ∣ d → ((ε = -1 ∧ (d % 24 = 9 ∨ d % 24 = 15)) ∨
              (ε = 1 ∧ (d % 24 = 3 ∨ d % 24 = 21))) → 13 ∣ k) →
    (3 ∣ d → k % 9 = 1 ∨ k % 9 = 8) →
    ((2 : ℤ) ^ ((d + 1) / 2) + ε) ^ 2 = 2 * (k : ℤ) * (n : ℤ) ^ 2 + 8 * (k : ℤ) - 1 →
    (∀ r : ℕ, r.Prime → r ∣ k →
      r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ d) →
    ((p ∣ 2 ^ (d + 1) - n ∧ q ∣ 2 ^ (d + 1) + n) ∨
     (p ∣ 2 ^ (d + 1) + n ∧ q ∣ 2 ^ (d + 1) - n)) →
    n % 2 = 1 → p * q ≠ 4 + n ^ 2

/-- Aligned-sign same-branch tail (p * q divides 2 ^ (d + 1) - sigma * n), carrying the
Gaussian cofactor decomposition with exact mod-16 parity laws, fourth-root bound
((n - 1)^2 + 4)*(4 + n^2) <= 8 * B, 697381 <= k, and 2 ^ ((d - 1) / 2) < 3 * k. -/
def H4 : Prop :=
  ∀ d p q n a b k B : ℕ, ∀ ε σ : ℤ,
    240 < d → d % 2 = 1 → ¬ 9 ∣ d →
    (∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) →
    (d % 3 = 1 ∨ d % 9 = 3) →
    p.Prime → q.Prime → 965 ≤ p → p + 4 * d ≤ q →
    ((p % 8 = 1 ∧ q % 8 = 5) ∨ (p % 8 = 5 ∧ q % 8 = 1)) →
    ((p * q) % 5 = 3 ∨ (p * q) % 5 = 4) →
    1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
    p = 4 * d * a + 1 → q = 4 * d * b + 1 →
    2363 ≤ n →
    16 * d ^ 2 * a * b + 4 * d * (a + b) = n ^ 2 + 3 →
    (8 * a * b * d + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
    (∀ s : ℕ, a * b = s ^ 2 → (16 * d - 15) * a < b) →
    13 ≤ orderOf (2 : ZMod p) / 4 → 13 ≤ orderOf (2 : ZMod q) / 4 →
    Nat.lcm (orderOf (2 : ZMod p) / 4) (orderOf (2 : ZMod q) / 4) = d →
    ((ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
     (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1)) →
    (4 + n ^ 2) * k = B →
    k % 8 = 5 → ¬ 25 ∣ k →
    (5 ∣ k ↔ (ε = -1 ∧ (d % 8 = 3 ∨ d % 8 = 5)) ∨ (ε = 1 ∧ (d % 8 = 1 ∨ d % 8 = 7))) →
    (3 ∣ d → ((ε = -1 ∧ (d % 24 = 9 ∨ d % 24 = 15)) ∨
              (ε = 1 ∧ (d % 24 = 3 ∨ d % 24 = 21))) → 13 ∣ k) →
    (3 ∣ d → k % 9 = 1 ∨ k % 9 = 8) →
    ((2 : ℤ) ^ ((d + 1) / 2) + ε) ^ 2 = 2 * (k : ℤ) * (n : ℤ) ^ 2 + 8 * (k : ℤ) - 1 →
    (∀ r : ℕ, r.Prime → r ∣ k →
      r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ d) →
    (σ = 1 ∨ σ = -1) →
    ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (d + 1) - σ * (n : ℤ) →
    (∃ u v : ℤ, u ^ 2 + v ^ 2 = (k : ℤ) ∧ Int.gcd u v = 1 ∧
      u % 2 = 1 ∧ v % 16 = (if ε = 1 then 6 else 10) ∧
      σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε ∧
      σ * (n : ℤ) * v + 2 * u = (2 : ℤ) ^ ((d - 1) / 2) ∧
      σ * (n : ℤ) * u - 2 * v = (2 : ℤ) ^ ((d - 1) / 2) + ε) →
    (n - 1) ^ 2 + 4 ≤ 8 * k →
    ((n - 1) ^ 2 + 4) * (4 + n ^ 2) ≤ 8 * B →
    697381 ≤ k →
    2 ^ ((d - 1) / 2) < 3 * k →
    n % 2 = 1 → p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R2_H1_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 d p q n a b hd240 hd_odd hd9 hd_pr hd_mod9 hp hq hp965 hgap hmod8 hpq5
    ha1 hab hpar hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
    hdp13 hdq13 hd_eq hpq_d hbranch h5N _ _ hnot25 _ _ _ _ _ hp_sp hq_sp hn hEq
  have hd5 : 5 ≤ d := by omega
  have hab6 : 6 ≤ a * b :=
    ab_ge_six hd240 hd_mod9 ha1 hab hpar hmod3_1 (fun h => (hmod3_9 h).2) hsq_lb
  have hplt : p < q := by omega
  have h4dp : 4 * d ∣ p - 1 := ⟨a, by omega⟩
  have h4dq : 4 * d ∣ q - 1 := ⟨b, by omega⟩
  have h3d_3n : 3 ∣ d → 3 ∣ n := fun h3d => by
    have hd9_3 : d % 9 = 3 := by
      rcases hd_mod9 with h1' | h3'
      · exfalso; rw [Nat.mod_eq_zero_of_dvd h3d] at h1'; norm_num at h1'
      · exact h3'
    exact (hmod3_9 hd9_3).1
  have hn2363 : 2363 ≤ n := n_ge_2363 (Nat.succ_le_of_lt hd240) ha1 hab hab6 hn hdioph
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (ne_of_lt hplt)
  have hN8 : (p * q) % 8 = 5 := by
    rw [Nat.mul_mod]
    rcases hmod8 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [h1', h2']
  obtain ⟨haur_prod, hL8, hM8⟩ := aurifeuillean_prod_and_mod8 hd_odd hd5
  obtain ⟨h5L, h5M⟩ := branch_mod_five hd_odd hd5
  obtain ⟨h13L, h13M⟩ := branch_mod_thirteen hd_odd hd5
  obtain ⟨h9_1, h9_3, h9_7, h9_9⟩ := branch_mod_nine hd_odd hd5
  have hcop5_pq : Nat.Coprime 5 (p * q) := by
    refine (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr ?_
    intro h5
    have h0 := Nat.mod_eq_zero_of_dvd h5
    rcases hpq5 with h | h <;> (rw [h0] at h; norm_num at h)
  have hcop13_pq : Nat.Coprime 13 (p * q) := by
    refine (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr ?_
    intro h13
    rcases (by decide : Nat.Prime 13).dvd_mul.mp h13 with h13p | h13q
    · have h13e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hp).mp h13p
      omega
    · have h13e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hq).mp h13q
      omega
  have hn_le_pow : n ≤ 2 ^ (d + 1) := n_le_two_pow hd240 h5N
  have handle_branch : ∀ (B : ℕ) (ε : ℤ),
      ((ε = -1 ∧ B = 2 ^ d - 2 ^ ((d + 1) / 2) + 1) ∨
       (ε = 1 ∧ B = 2 ^ d + 2 ^ ((d + 1) / 2) + 1)) →
      p * q ∣ B → False := by
    intro B ε hBeps hpqB
    obtain ⟨k, hk_eq⟩ := hpqB
    have hBk : (4 + n ^ 2) * k = B := by rw [← hEq, ← hk_eq]
    have hB_dvd : B ∣ 4 ^ d + 1 := by
      rcases hBeps with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨2 ^ d + 2 ^ ((d + 1) / 2) + 1, haur_prod.symm⟩
      · exact ⟨2 ^ d - 2 ^ ((d + 1) / 2) + 1, by rw [mul_comm]; exact haur_prod.symm⟩
    have hB8 : B % 8 = 1 := by
      rcases hBeps with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hL8
      · exact hM8
    have hk8 : k % 8 = 5 := mod8_of_mul5 hN8 (hk_eq ▸ hB8)
    have hk_dvd_c : k ∣ (4 ^ d + 1) / (p * q) := by
      obtain ⟨B', hB'⟩ := hB_dvd
      have h1' : 4 ^ d + 1 = p * q * (k * B') := by rw [hB', hk_eq]; ring
      rw [h1', Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
      exact dvd_mul_right k B'
    have hnot25k : ¬ 25 ∣ k := fun h25 => hnot25 (h25.trans hk_dvd_c)
    have h5k : 5 ∣ k ↔ (ε = -1 ∧ (d % 8 = 3 ∨ d % 8 = 5)) ∨
        (ε = 1 ∧ (d % 8 = 1 ∨ d % 8 = 7)) := by
      have h5iff : 5 ∣ k ↔ 5 ∣ B := by
        constructor
        · intro h5; exact h5.trans ⟨p * q, by rw [hk_eq, mul_comm]⟩
        · intro h5; exact hcop5_pq.dvd_of_dvd_mul_left (hk_eq ▸ h5)
      rw [h5iff]
      rcases hBeps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h5L]; constructor
        · intro h; exact Or.inl ⟨rfl, h⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩); exact h; norm_num at h
      · rw [h5M]; constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩); norm_num at h; exact h
    have h13k : 3 ∣ d → ((ε = -1 ∧ (d % 24 = 9 ∨ d % 24 = 15)) ∨
        (ε = 1 ∧ (d % 24 = 3 ∨ d % 24 = 21))) → 13 ∣ k := by
      intro _ hcond
      have h13B : 13 ∣ B := by
        rcases hBeps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hcond with ⟨_, h⟩ | ⟨h, _⟩
          · exact h13L h
          · norm_num at h
        · rcases hcond with ⟨h, _⟩ | ⟨_, h⟩
          · norm_num at h
          · exact h13M h
      exact hcop13_pq.dvd_of_dvd_mul_left (hk_eq ▸ h13B)
    have hk9_3 : 3 ∣ d → k % 9 = 1 ∨ k % 9 = 8 := by
      intro h3d
      have hB9 : B % 9 = 4 ∨ B % 9 = 5 := by
        rcases mod12_of_odd_dvd3 hd_odd h3d with hd12 | hd12 <;> rcases hBeps with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (h9_3 hd12).1
        · exact Or.inl (h9_3 hd12).2
        · exact Or.inl (h9_9 hd12).1
        · exact Or.inr (h9_9 hd12).2
      exact mod9_of_mul4 (h3d_3n h3d) hBk hB9
    have hpell_k : ((2 : ℤ) ^ ((d + 1) / 2) + ε) ^ 2 =
        2 * (k : ℤ) * (n : ℤ) ^ 2 + 8 * (k : ℤ) - 1 :=
      branch_pell_eq hd_odd hd5 hBeps hBk
    have hk_pr : ∀ r : ℕ, r.Prime → r ∣ k →
        r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ d := by
      intro r hr hrk
      exact prime_factor_of_four_pow_add_one hd_odd hr
        ((hrk.trans ⟨p * q, by rw [hk_eq, mul_comm]⟩).trans hB_dvd)
    have handle_opp :
        ((p ∣ 2 ^ (d + 1) - n ∧ q ∣ 2 ^ (d + 1) + n) ∨
         (p ∣ 2 ^ (d + 1) + n ∧ q ∣ 2 ^ (d + 1) - n)) → False := by
      intro hopp
      by_cases hk5 : k = 5
      · subst hk5
        have hnot3d : ¬ 3 ∣ d := fun h3d => by
          rcases hk9_3 h3d with h' | h' <;> norm_num at h'
        have h5_holds := h5k.mp (dvd_refl 5)
        obtain ⟨rfl, hBeq, hd24, hnot7, hnot13, hnot37, hn9, hn7⟩ :=
          k5_mod7_and_branch_laws hd240 hd_odd hd_mod9 hnot3d hp hq hp965 hplt
            h4dp h4dq hEq hBeps hBk h5_holds
        have hBk' : (4 + n ^ 2) * 5 = 2 ^ d + 2 ^ ((d + 1) / 2) + 1 := hBeq ▸ hBk
        have hpell5 : ((2 : ℤ) ^ ((d + 1) / 2) + 1) ^ 2 = 10 * (n : ℤ) ^ 2 + 39 := by
          norm_num at hpell_k; linarith only [hpell_k]
        exact h2 d p q n a b hd240 hd_odd hd9 hd_pr hnot3d hnot7 hnot13 hnot37 hd24
          hp hq hp965 hgap hmod8 hpq5 ha1 hab hpar hab6 hpeq hqeq
          hn2363 hn9 hn7 hdioph hpell hsq_lb hdp13 hdq13 hd_eq hBk' hpell5 hopp hn hEq
      · by_cases hk25000 : k ≤ 25000
        · exact h1 d p q n k B ε hd240 hd_odd hd9 hd_pr hd_mod9 hp hq hp965 hplt
            hmod8 hpq5 h4dp h4dq hd_eq hBeps hBk (by omega) hk25000 hk8 hnot25k
            hk9_3 h3d_3n hk_pr hn hEq
        · have hk25005 : 25005 ≤ k := by omega
          have h223n : 223 * n < 2 ^ ((d + 1) / 2) :=
            large_k_n_bound hd_odd hd240 hBeps hBk hk25005
          exact h3 d p q n a b k B ε hd240 hd_odd hd9 hd_pr hd_mod9
            hp hq hp965 hgap hmod8 hpq5 ha1 hab hpar hab6
            hpeq hqeq hn2363 hdioph hpell hsq_lb hdp13 hdq13 hd_eq hBeps hBk hk25005 h223n
            hk8 hnot25k h5k h13k hk9_3 hpell_k hk_pr hopp hn hEq
    rcases hp_sp with hpm | hpp
    · rcases hq_sp with hqm | hqp
      · have hpqm : p * q ∣ 2 ^ (d + 1) - n := hcop_pq.mul_dvd_of_dvd_of_dvd hpm hqm
        have hsignz : ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (d + 1) - 1 * (n : ℤ) := by
          have hz : ((p * q : ℕ) : ℤ) ∣ ((2 ^ (d + 1) - n : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr hpqm
          rw [Nat.cast_sub hn_le_pow] at hz
          simpa using hz
        have hsignz' : ((4 + n ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (d + 1) - 1 * (n : ℤ) := by
          rwa [hEq] at hsignz
        obtain ⟨hgauss, hbc, hbB, hk_lb, hk_exp⟩ :=
          aligned_sign_gaussian_bound hd_odd hd240 hn hn2363 hBeps hBk hk8 (Or.inl rfl) hsignz'
        exact h4 d p q n a b k B ε 1 hd240 hd_odd hd9 hd_pr hd_mod9
          hp hq hp965 hgap hmod8 hpq5 ha1 hab hpar hab6 hpeq hqeq
          hn2363 hdioph hpell hsq_lb hdp13 hdq13 hd_eq hBeps hBk hk8 hnot25k h5k h13k hk9_3
          hpell_k hk_pr (Or.inl rfl) hsignz hgauss hbc hbB hk_lb hk_exp hn hEq
      · exact handle_opp (Or.inl ⟨hpm, hqp⟩)
    · rcases hq_sp with hqm | hqp
      · exact handle_opp (Or.inr ⟨hpp, hqm⟩)
      · have hpqp : p * q ∣ 2 ^ (d + 1) + n := hcop_pq.mul_dvd_of_dvd_of_dvd hpp hqp
        have hsignz : ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (d + 1) - (-1) * (n : ℤ) := by
          have hz : ((p * q : ℕ) : ℤ) ∣ ((2 ^ (d + 1) + n : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.mpr hpqp
          push_cast at hz
          simpa [sub_neg_eq_add] using hz
        have hsignz' : ((4 + n ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (d + 1) - (-1) * (n : ℤ) := by
          rwa [hEq] at hsignz
        obtain ⟨hgauss, hbc, hbB, hk_lb, hk_exp⟩ :=
          aligned_sign_gaussian_bound hd_odd hd240 hn hn2363 hBeps hBk hk8 (Or.inr rfl) hsignz'
        exact h4 d p q n a b k B ε (-1) hd240 hd_odd hd9 hd_pr hd_mod9
          hp hq hp965 hgap hmod8 hpq5 ha1 hab hpar hab6 hpeq hqeq
          hn2363 hdioph hpell hsq_lb hdp13 hdq13 hd_eq hBeps hBk hk8 hnot25k h5k h13k hk9_3
          hpell_k hk_pr (Or.inr rfl) hsignz hgauss hbc hbB hk_lb hk_exp hn hEq
  rcases hbranch with hpqL | hpqM
  · exact handle_branch (2 ^ d - 2 ^ ((d + 1) / 2) + 1) (-1) (Or.inl ⟨rfl, rfl⟩) hpqL
  · exact handle_branch (2 ^ d + 2 ^ ((d + 1) / 2) + 1) 1 (Or.inr ⟨rfl, rfl⟩) hpqM

end OMA.R_mo_239499_R2_H1_R2_H2_R1_H3_R1_H2_R1
