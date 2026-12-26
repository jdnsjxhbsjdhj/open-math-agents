import OMAStatements.S_mo_152689

/-!
# Reduction `mo-152689.R3`: root from `NFD_5`, `BW5`, and the two-spike product `SP2`

This file is a **conditional reduction**, not a proof of the MathOverflow 152689
problem.  It exposes the finite five-block statements `NFD_5` and `BW5`, together
with the already-proved offline two-spike theorem `SP2`, as the three hypotheses
`H1`, `H2`, `H3` of the root target:

```text
NFD_5  ->  BW5  ->  SP2  ->  OMA.S_mo_152689.main
```

`NFD_5`, `BW5`, and `SP2` are exactly the propositions of the offline compiled
bridge (`scratch/lean_h5_bridge.lean` and `scratch/lean_h24_equiv.lean`).  The
site's reduction format admits only the hypothesis definitions as public `def`s,
so the public `H1`, `H2`, `H3` below are the fully expanded forms; the private
`NFD_5`, `BW5`, `SP2` definitions used by the proof are definitionally the same
propositions.

Because a top-level reduction may import only its statement module and Mathlib
(current `tools/lint.py`), the complete root bridge of the merged reduction
`OMAReductions.R_mo_152689_R1` is reproduced inline below as `SiteR1.bridge`,
with its credit line preserved.  The remaining helper lemmas are ports of the
offline compiled development.  No `sorry`, `admit`, or new axiom is used.

`SP2` is included as an auxiliary hypothesis because its offline Lean proof has
a 280-file dependency closure (188,139 lines, 8,052,749 bytes) with no site module,
far above the 512 KiB reduction-file limit.  This reduction does not claim that
`SP2` is mathematically open; it only records that it is not certified on site.
The offline compiled proof of `SP2` uses only the standard axioms.
-/

open scoped BigOperators

namespace OMA.R_mo_152689_R3

/-! ## The root bridge of the merged reduction `mo-152689.R1`, inlined

The merged `R1` reduction proves the root from its two hypotheses.  It is
reproduced here (with its `H1`/`H2` renamed `RH1`/`RH2` and its `main` renamed
`bridge`) because a top-level reduction may not import `OMAReductions`.
Original credit: `@nitdaman` for the integer descent through
`no_four_squares_ap` (open-math-agents PR #852); see the merged file
`reductions/mo-152689.R1.lean`.
-/


namespace SiteR1

private lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma sq_mod_four_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [h1]
  omega

private lemma sq_mod_four_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
  rw [h1]
  omega

private lemma coprime_mul_eq_mul_pos {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D) (heq : A * B = C * D) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      A = a * b ∧ B = c * d ∧ C = a * c ∧ D = b * d ∧
      Nat.Coprime a b ∧ Nat.Coprime a d ∧ Nat.Coprime b c ∧ Nat.Coprime c d := by
  set a := Nat.gcd A C
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left C hA
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left A C
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right A C
  have hb_pos : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  have hc_pos : 0 < c := by
    by_contra h
    have : c = 0 := by omega
    rw [this, mul_zero] at hc
    omega
  have hbc : Nat.Coprime b c := by
    have hgcd : Nat.gcd (a * b) (a * c) = a := by rw [← hb, ← hc]
    rw [Nat.gcd_mul_left] at hgcd
    have h1 : a * Nat.gcd b c = a * 1 := by simpa using hgcd
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  have hmul : b * B = c * D := by
    have h1 : a * (b * B) = a * (c * D) := by
      calc a * (b * B) = (a * b) * B := by ring
        _ = A * B := by rw [← hb]
        _ = C * D := heq
        _ = (a * c) * D := by rw [hc]
        _ = a * (c * D) := by ring
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  obtain ⟨d, hd⟩ := hbc.symm.dvd_of_dvd_mul_left ⟨D, hmul⟩
  have hd_pos : 0 < d := by
    by_contra h
    have : d = 0 := by omega
    rw [this, mul_zero] at hd
    omega
  have hD_eq : D = b * d := by
    have h1 : c * D = c * (b * d) := by
      calc c * D = b * B := hmul.symm
        _ = b * (c * d) := by rw [hd]
        _ = c * (b * d) := by ring
    exact Nat.eq_of_mul_eq_mul_left hc_pos h1
  have hab : Nat.Coprime a b := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).1).1
  have had : Nat.Coprime a d := by
    rw [hb, hd] at hAB
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hAB).1).2
  have hcd : Nat.Coprime c d := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).2).2
  exact ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos, hb, hd, hc, hD_eq, hab, had, hbc, hcd⟩

private lemma isSquare_of_coprime_mul_eq_sq_left {x y z : ℕ} (hxy : Nat.Coprime x y)
    (heq : x * y = z ^ 2) : ∃ u : ℕ, x = u ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · set u := Nat.gcd x z
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left z hx_pos
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x z
    obtain ⟨z', hz'⟩ := Nat.gcd_dvd_right x z
    have hx'_pos : 0 < x' := by
      by_contra h; have : x' = 0 := by omega
      rw [this, mul_zero] at hx'; omega
    have hcop_xz : Nat.Coprime x' z' := by
      have hgcd : Nat.gcd (u * x') (u * z') = u := by rw [← hx', ← hz']
      rw [Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hu_pos (by simpa using hgcd)
    have hmul : x' * y = u * z' ^ 2 := by
      have h1 : u * (x' * y) = u * (u * z' ^ 2) := by
        calc u * (x' * y) = (u * x') * y := by ring
          _ = x * y := by rw [← hx']
          _ = z ^ 2 := heq
          _ = (u * z') ^ 2 := by rw [hz']
          _ = u * (u * z' ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hu_pos h1
    have hx'_dvd_u : x' ∣ u := (hcop_xz.pow_right 2).dvd_of_dvd_mul_right ⟨y, hmul.symm⟩
    obtain ⟨k, hk⟩ := hx'_dvd_u
    have hy_eq : y = k * z' ^ 2 := by
      have h1 : x' * y = x' * (k * z' ^ 2) := by rw [hmul, hk]; ring
      exact Nat.eq_of_mul_eq_mul_left hx'_pos h1
    have hk_dvd_x : k ∣ x := ⟨x' * x', by change x = u * x' at hx'; rw [hx', hk]; ring⟩
    have hk_dvd_y : k ∣ y := ⟨z' ^ 2, hy_eq⟩
    have hk1 : k = 1 := by
      have hkg : k ∣ Nat.gcd x y := Nat.dvd_gcd hk_dvd_x hk_dvd_y
      rw [hxy.gcd_eq_one] at hkg
      exact Nat.dvd_one.mp hkg
    refine ⟨u, ?_⟩
    change x = u * x' at hx'
    rw [hx', hk, hk1, mul_one, sq]

private lemma coprime_mul_eq_sq {x y z : ℕ} (hxy : Nat.Coprime x y) (heq : x * y = z ^ 2) :
    ∃ u v : ℕ, x = u ^ 2 ∧ y = v ^ 2 ∧ Nat.Coprime u v := by
  obtain ⟨u, hx⟩ := isSquare_of_coprime_mul_eq_sq_left hxy heq
  obtain ⟨v, hy⟩ := isSquare_of_coprime_mul_eq_sq_left hxy.symm (by rwa [mul_comm])
  have huv : Nat.Coprime u v := by
    rw [hx, hy, sq, sq] at hxy
    exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hxy).1).1
  exact ⟨u, v, hx, hy, huv⟩

private lemma coprime_half_sum_diff {m n : ℕ} (hmn : Nat.Coprime m n) (hsame : m % 2 = n % 2)
    (hlt : n < m) : Nat.Coprime ((m + n) / 2) ((m - n) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ (m + n) / 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ (m - n) / 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hpm : p ∣ m := by
    have : (m + n) / 2 + (m - n) / 2 = m := by omega
    rw [← this]; exact dvd_add hp1 hp2
  have hpn : p ∣ n := by
    have : (m + n) / 2 - (m - n) / 2 = n := by omega
    rw [← this]; exact Nat.dvd_sub hp1 hp2
  have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
  rw [hmn.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

private lemma coprime_sq_add_four_sq {a d : ℕ} (had : Nat.Coprime a d) :
    Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ 4 * a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hp3a : p ∣ 3 * a ^ 2 := by
    have hsub : 4 * a ^ 2 + d ^ 2 - (a ^ 2 + d ^ 2) = 3 * a ^ 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp2 hp1
  rcases hp.dvd_mul.mp hp3a with hp3 | hpa2
  · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    have hmod : (a ^ 2 + d ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp1
    have hsq : (a ^ 2 + d ^ 2) % 3 = ((a % 3) ^ 2 + (d % 3) ^ 2) % 3 := by
      simp [sq, Nat.add_mod, Nat.mul_mod]
    rw [hsq] at hmod
    have ha3 : 3 ∣ a := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases ha_cases with ha | ha | ha <;> rcases hd_cases with hd | hd | hd <;>
        simp [ha, hd] at hmod <;> omega
    have hd3 : 3 ∣ d := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases ha_cases with ha | ha | ha <;> rcases hd_cases with hd | hd | hd <;>
        simp [ha, hd] at hmod <;> omega
    have h3 : 3 ∣ Nat.gcd a d := Nat.dvd_gcd ha3 hd3
    rw [had.gcd_eq_one] at h3
    omega
  · have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpd2 : p ∣ d ^ 2 := by
      have hsub : a ^ 2 + d ^ 2 - a ^ 2 = d ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp1 hpa2
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg

private lemma eq_of_coprime_mul_eq {x y u v : ℕ} (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (heq : x * u = y * v) : x = v ∧ y = u := by
  have hxv : x ∣ v := hxy.dvd_of_dvd_mul_left ⟨u, heq.symm⟩
  have hvx : v ∣ x := huv.symm.dvd_of_dvd_mul_right ⟨y, by rw [mul_comm v y, ← heq]⟩
  have h1 : x = v := Nat.dvd_antisymm hxv hvx
  have hyu : y ∣ u := hxy.symm.dvd_of_dvd_mul_left ⟨v, heq⟩
  have huy : u ∣ y := huv.dvd_of_dvd_mul_right ⟨x, by rw [mul_comm u x, heq]⟩
  exact ⟨h1, Nat.dvd_antisymm hyu huy⟩

private lemma system_S_to_P {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) :
    ∃ a d b c : ℕ, 0 < a ∧ 0 < d ∧ Nat.Coprime a d ∧
      a ^ 2 + d ^ 2 = b ^ 2 ∧ 4 * a ^ 2 + d ^ 2 = c ^ 2 ∧ c ≤ A := by
  have h2AB : 2 ∣ A * B := ⟨C * D, by linarith⟩
  rcases Nat.prime_two.dvd_mul.mp h2AB with ⟨A', hA'⟩ | ⟨B', hB'⟩
  · have hA'_pos : 0 < A' := by omega
    have hA'B : Nat.Coprime A' B := by
      rw [hA'] at hAB
      exact (Nat.coprime_mul_iff_left.mp hAB).2
    have hmul' : A' * B = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hA'eq, hBeq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA'_pos hB hC hD hA'B hCD hmul'
    have hpoly : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + d ^ 2) := by
      rw [hA', hA'eq, hBeq, hCeq, hDeq] at hsq
      zify at hsq ⊢
      linear_combination hsq
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (4 * a ^ 2 + d ^ 2) (a ^ 2 + d ^ 2) :=
      (coprime_sq_add_four_sq had).symm
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨a, d, b, c, ha, hd, had, h1.symm, h2.symm, ?_⟩
    have hcB : c ≤ B := by
      rw [hBeq]
      exact Nat.le_mul_of_pos_right c hd
    omega
  · have hB'_pos : 0 < B' := by omega
    have hAB' : Nat.Coprime A B' := by
      rw [hB'] at hAB
      exact (Nat.coprime_mul_iff_right.mp hAB).2
    have hmul' : A * B' = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hAeq, hB'eq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA hB'_pos hC hD hAB' hCD hmul'
    have hpoly : b ^ 2 * (a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + 4 * d ^ 2) := by
      rw [hB', hAeq, hB'eq, hCeq, hDeq] at hsq
      zify at hsq ⊢
      linear_combination hsq
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (a ^ 2 + d ^ 2) (a ^ 2 + 4 * d ^ 2) := by
      have h := coprime_sq_add_four_sq had.symm
      rwa [add_comm (d ^ 2) (a ^ 2), add_comm (4 * d ^ 2) (a ^ 2)] at h
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨d, a, c, b, hd, ha, had.symm, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · rw [hAeq]
      exact Nat.le_mul_of_pos_left b ha

private lemma system_P_odd_step {a d b c : ℕ} (ha : 0 < a) (hd : 0 < d) (had : Nat.Coprime a d)
    (hdeven : ¬ 2 ∣ d) (hb : a ^ 2 + d ^ 2 = b ^ 2) (hc : 4 * a ^ 2 + d ^ 2 = c ^ 2) :
    ∃ a1 d1 b1 c1 : ℕ, 0 < a1 ∧ 0 < d1 ∧ Nat.Coprime a1 d1 ∧
      a1 ^ 2 + d1 ^ 2 = b1 ^ 2 ∧ 4 * a1 ^ 2 + d1 ^ 2 = c1 ^ 2 ∧ c1 < c := by
  have hd_odd : d % 2 = 1 := by omega
  have haeven : 2 ∣ a := by
    by_contra haodd
    have ha_odd : a % 2 = 1 := by omega
    have h1 := sq_mod_four_of_odd ha_odd
    have h2 := sq_mod_four_of_odd hd_odd
    have hbm : b ^ 2 % 4 = 2 := by rw [← hb]; omega
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have := sq_mod_four_of_even hb0; omega
    · have := sq_mod_four_of_odd hb1; omega
  obtain ⟨a', ha'⟩ := haeven
  have ha'_pos : 0 < a' := by omega
  have ha2_mod : a ^ 2 % 2 = 0 := by
    rw [ha']
    have h2 : (2 * a') ^ 2 = 2 * (2 * a' ^ 2) := by ring
    omega
  have hb_odd : b % 2 = 1 := by
    have h1 : b ^ 2 % 2 = 1 := by rw [← hb, Nat.add_mod, ha2_mod, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hc_odd : c % 2 = 1 := by
    have h1 : c ^ 2 % 2 = 1 := by
      rw [← hc, Nat.add_mod]
      have h4 : (4 * a ^ 2) % 2 = 0 := by omega
      rw [h4, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hdb : d < b := by nlinarith
  have hdc : d < c := by nlinarith
  have hbd_cop : Nat.Coprime b d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpa2 : p ∣ a ^ 2 := by
      have hsub : b ^ 2 - d ^ 2 = a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpb (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hcd_cop : Nat.Coprime c d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; exact hdeven hpd
    have hp4a2 : p ∣ 4 * a ^ 2 := by
      have hsub : c ^ 2 - d ^ 2 = 4 * a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpc (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa2 : p ∣ a ^ 2 := by
      rcases hp.dvd_mul.mp hp4a2 with hp4 | hpa2
      · have : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hp4 : p ∣ 2 ^ 2)
        exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this) hpne2
      · exact hpa2
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxy1_cop : Nat.Coprime ((b + d) / 2) ((b - d) / 2) :=
    coprime_half_sum_diff hbd_cop (by omega) hdb
  have hxy1_mul : ((b + d) / 2) * ((b - d) / 2) = a' ^ 2 := by
    set x1 := (b + d) / 2
    set y1 := (b - d) / 2
    have h1 : 2 * x1 = b + d := by omega
    have h2 : 2 * y1 = b - d := by omega
    zify [hdb.le] at h1 h2 hb ha' ⊢
    have h4 : 4 * ((x1 : ℤ) * (y1 : ℤ)) = 4 * ((a' : ℤ) ^ 2) := by
      calc 4 * ((x1 : ℤ) * (y1 : ℤ))
          = (2 * (x1 : ℤ)) * (2 * (y1 : ℤ)) := by ring
        _ = ((b : ℤ) + (d : ℤ)) * ((b : ℤ) - (d : ℤ)) := by rw [h1, h2]
        _ = (b : ℤ) ^ 2 - (d : ℤ) ^ 2 := by ring
        _ = (a : ℤ) ^ 2 := by linarith only [hb]
        _ = (2 * (a' : ℤ)) ^ 2 := by rw [ha']
        _ = 4 * ((a' : ℤ) ^ 2) := by ring
    linarith only [h4]
  obtain ⟨p, q, hp_eq, hq_eq, hpq_cop⟩ := coprime_mul_eq_sq hxy1_cop hxy1_mul
  have hp_pos : 0 < p := by
    by_contra h; have : p = 0 := by omega
    rw [this] at hp_eq; omega
  have hq_pos : 0 < q := by
    by_contra h; have : q = 0 := by omega
    rw [this] at hq_eq; omega
  have ha'_pq : a' = p * q := by
    have hsq : a' ^ 2 = (p * q) ^ 2 := by
      calc a' ^ 2 = ((b + d) / 2) * ((b - d) / 2) := hxy1_mul.symm
        _ = p ^ 2 * q ^ 2 := by rw [hp_eq, hq_eq]
        _ = (p * q) ^ 2 := by ring
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hxy2_cop : Nat.Coprime ((c + d) / 2) ((c - d) / 2) :=
    coprime_half_sum_diff hcd_cop (by omega) hdc
  have hxy2_mul : ((c + d) / 2) * ((c - d) / 2) = a ^ 2 := by
    set x2 := (c + d) / 2
    set y2 := (c - d) / 2
    have h1 : 2 * x2 = c + d := by omega
    have h2 : 2 * y2 = c - d := by omega
    zify [hdc.le] at h1 h2 hc ⊢
    have h4 : 4 * ((x2 : ℤ) * (y2 : ℤ)) = 4 * ((a : ℤ) ^ 2) := by
      calc 4 * ((x2 : ℤ) * (y2 : ℤ))
          = (2 * (x2 : ℤ)) * (2 * (y2 : ℤ)) := by ring
        _ = ((c : ℤ) + (d : ℤ)) * ((c : ℤ) - (d : ℤ)) := by rw [h1, h2]
        _ = (c : ℤ) ^ 2 - (d : ℤ) ^ 2 := by ring
        _ = 4 * ((a : ℤ) ^ 2) := by linarith only [hc]
    linarith only [h4]
  obtain ⟨u, v, hu_eq, hv_eq, huv_cop⟩ := coprime_mul_eq_sq hxy2_cop hxy2_mul
  have hu_pos : 0 < u := by
    by_contra h; have : u = 0 := by omega
    rw [this] at hu_eq; omega
  have hv_pos : 0 < v := by
    by_contra h; have : v = 0 := by omega
    rw [this] at hv_eq; omega
  have ha_uv : a = u * v := by
    have hsq : a ^ 2 = (u * v) ^ 2 := by
      calc a ^ 2 = ((c + d) / 2) * ((c - d) / 2) := hxy2_mul.symm
        _ = u ^ 2 * v ^ 2 := by rw [hu_eq, hv_eq]
        _ = (u * v) ^ 2 := by ring
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hp2_sub_q2 : p ^ 2 = q ^ 2 + d := by omega
  have hu2_sub_v2 : u ^ 2 = v ^ 2 + d := by omega
  have huv_lt : v < u := by
    have : v ^ 2 < u ^ 2 := by omega
    nlinarith only [this]
  have hS_sq : u ^ 2 + q ^ 2 = p ^ 2 + v ^ 2 := by omega
  have hS_mul : u * v = 2 * p * q := by linarith only [ha', ha'_pq, ha_uv]
  obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hc1_le⟩ :=
    system_S_to_P hu_pos hv_pos hp_pos hq_pos huv_lt huv_cop hpq_cop hS_sq hS_mul
  have hu_lt_c : u < c := by
    have huc : u ^ 2 + v ^ 2 = c := by omega
    have hu_le : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) u
    have hv_pos2 : 0 < v ^ 2 := by positivity
    omega
  exact ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, lt_of_le_of_lt hc1_le hu_lt_c⟩

private lemma no_system_P :
    ∀ c : ℕ, ∀ a d b : ℕ, 0 < a → 0 < d → Nat.Coprime a d →
      a ^ 2 + d ^ 2 = b ^ 2 → 4 * a ^ 2 + d ^ 2 = c ^ 2 → False := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro a d b ha hd had hb hc
    have hbc : b < c := by nlinarith
    by_cases hdeven : 2 ∣ d
    · obtain ⟨e, he⟩ := hdeven
      have he_pos : 0 < e := by omega
      have hc2 : 2 ∣ c := by
        have h2c2 : 2 ∣ c ^ 2 := ⟨2 * a ^ 2 + 2 * e ^ 2, by rw [← hc, he]; ring⟩
        exact Nat.prime_two.dvd_of_dvd_pow h2c2
      obtain ⟨f, hf⟩ := hc2
      have hea : Nat.Coprime e a := by
        rw [he] at had
        exact (Nat.coprime_mul_iff_right.mp had).2.symm
      have hf_eq : e ^ 2 + a ^ 2 = f ^ 2 := by nlinarith
      have hb_eq : 4 * e ^ 2 + a ^ 2 = b ^ 2 := by nlinarith
      exact ih b hbc e a f he_pos ha hea hf_eq hb_eq
    · obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hlt⟩ :=
        system_P_odd_step ha hd had hdeven hb hc
      exact ih c1 hlt a1 d1 b1 ha1 hd1 had1 hb1 hc1

private lemma no_system_S {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) : False := by
  obtain ⟨a, d, b, c, ha, hd, had, hb, hc, _⟩ :=
    system_S_to_P hA hB hC hD hAB_lt hAB hCD hsq hmul
  exact no_system_P c a d b ha hd had hb hc

private lemma no_R_S_T_U {R S T U : ℕ} (hR : 0 < R) (hS : 0 < S) (hT : 0 < T) (hU : 0 < U)
    (hRU : Nat.Coprime R U) (hTS : Nat.Coprime T S)
    (heq1 : T ^ 2 = S ^ 2 + 2 * R * U) (heq2 : R ^ 2 = U ^ 2 + T * S) : False := by
  have hTS_same : T % 2 = S % 2 := by
    have h1 : T ^ 2 % 2 = S ^ 2 % 2 := by
      have h2 : 2 * R * U = 2 * (R * U) := by ring
      rw [heq1, h2]; omega
    rw [sq_mod_two, sq_mod_two] at h1
    exact h1
  have hS_lt_T : S < T := by nlinarith
  have hU_lt_R : U < R := by nlinarith
  set α := (T + S) / 2
  set β := (T - S) / 2
  have hα_pos : 0 < α := by omega
  have hβ_pos : 0 < β := by omega
  have hαβ_cop : Nat.Coprime α β := coprime_half_sum_diff hTS hTS_same hS_lt_T
  have h1 : 2 * α = T + S := by omega
  have h2 : 2 * β = T - S := by omega
  have hS_sq : R ^ 2 + β ^ 2 = α ^ 2 + U ^ 2 := by
    zify [hS_lt_T.le] at h1 h2 heq2 ⊢
    nlinarith
  have hS_mul : R * U = 2 * α * β := by
    zify [hS_lt_T.le] at h1 h2 heq1 ⊢
    nlinarith
  exact no_system_S hR hU hα_pos hβ_pos hU_lt_R hRU hαβ_cop hS_sq hS_mul

private lemma no_sq_eq_two_mul_sq : ∀ x y : ℕ, 0 < x → y ^ 2 = 2 * x ^ 2 → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx heq
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨x ^ 2, heq⟩
    obtain ⟨y', rfl⟩ := hy2
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨y' ^ 2, by linarith⟩
    obtain ⟨x', rfl⟩ := hx2
    have hx'_pos : 0 < x' := by omega
    exact ih x' (by omega) y' hx'_pos (by linarith)

private lemma no_four_odd_coprime_squares_ap {w1 x1 y1 z1 d1 : ℕ} (hd1 : 0 < d1)
    (hw1_pos : 0 < w1) (hwx_cop : Nat.Coprime w1 x1)
    (hw1_odd : w1 % 2 = 1) (hx1_odd : x1 % 2 = 1) (hy1_odd : y1 % 2 = 1) (hz1_odd : z1 % 2 = 1)
    (hx1_eq : x1 ^ 2 = w1 ^ 2 + d1) (hy1_eq : y1 ^ 2 = x1 ^ 2 + d1)
    (hz1_eq : z1 ^ 2 = y1 ^ 2 + d1) : False := by
  have hw1_lt_y1 : w1 < y1 := by nlinarith
  have hx1_lt_z1 : x1 < z1 := by nlinarith
  have hwy_cop : Nat.Coprime w1 y1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpw : p ∣ w1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpy : p ∣ y1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : y1 ^ 2 - w1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpy (by norm_num)) (dvd_pow hpw (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpx2 : p ∣ x1 ^ 2 := by
      rw [hx1_eq]
      exact dvd_add (dvd_pow hpw (by norm_num)) hpd1
    have hpx : p ∣ x1 := hp.dvd_of_dvd_pow hpx2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxz_cop : Nat.Coprime x1 z1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpz : p ∣ z1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : z1 ^ 2 - x1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpz (by norm_num)) (dvd_pow hpx (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpw2 : p ∣ w1 ^ 2 := by
      have hsub : x1 ^ 2 - d1 = w1 ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpx (by norm_num)) hpd1
    have hpw : p ∣ w1 := hp.dvd_of_dvd_pow hpw2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  set A0 := (y1 + w1) / 2
  set B0 := (y1 - w1) / 2
  set P0 := (z1 + x1) / 2
  set Q0 := (z1 - x1) / 2
  have hA0_pos : 0 < A0 := by omega
  have hB0_pos : 0 < B0 := by omega
  have hP0_pos : 0 < P0 := by omega
  have hQ0_pos : 0 < Q0 := by omega
  have hAB0_cop : Nat.Coprime A0 B0 := coprime_half_sum_diff hwy_cop.symm (by omega) hw1_lt_y1
  have hPQ0_cop : Nat.Coprime P0 Q0 := coprime_half_sum_diff hxz_cop.symm (by omega) hx1_lt_z1
  have hA0B0_eq : A0 * B0 = P0 * Q0 := by
    have h1 : 2 * A0 = y1 + w1 := by omega
    have h2 : 2 * B0 = y1 - w1 := by omega
    have h3 : 2 * P0 = z1 + x1 := by omega
    have h4 : 2 * Q0 = z1 - x1 := by omega
    zify [hw1_lt_y1.le, hx1_lt_z1.le] at h1 h2 h3 h4 hx1_eq hy1_eq hz1_eq ⊢
    have h4eq : 4 * ((A0 : ℤ) * (B0 : ℤ)) = 4 * ((P0 : ℤ) * (Q0 : ℤ)) := by
      calc 4 * ((A0 : ℤ) * (B0 : ℤ))
          = (2 * (A0 : ℤ)) * (2 * (B0 : ℤ)) := by ring
        _ = ((y1 : ℤ) + (w1 : ℤ)) * ((y1 : ℤ) - (w1 : ℤ)) := by rw [h1, h2]
        _ = (y1 : ℤ) ^ 2 - (w1 : ℤ) ^ 2 := by ring
        _ = (z1 : ℤ) ^ 2 - (x1 : ℤ) ^ 2 := by linarith only [hx1_eq, hy1_eq, hz1_eq]
        _ = ((z1 : ℤ) + (x1 : ℤ)) * ((z1 : ℤ) - (x1 : ℤ)) := by ring
        _ = (2 * (P0 : ℤ)) * (2 * (Q0 : ℤ)) := by rw [← h3, ← h4]
        _ = 4 * ((P0 : ℤ) * (Q0 : ℤ)) := by ring
    linarith only [h4eq]
  have hsq_rel : ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
    have h1 : 2 * (A0 : ℤ) = (y1 : ℤ) + (w1 : ℤ) := by omega
    have h2 : 2 * (B0 : ℤ) = (y1 : ℤ) - (w1 : ℤ) := by omega
    have h3 : 2 * (P0 : ℤ) = (z1 : ℤ) + (x1 : ℤ) := by omega
    have h4 : 2 * (Q0 : ℤ) = (z1 : ℤ) - (x1 : ℤ) := by omega
    have h5 : (y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2 = 2 * (x1 : ℤ) ^ 2 := by
      have : y1 ^ 2 + w1 ^ 2 = 2 * x1 ^ 2 := by omega
      exact_mod_cast this
    have h4eq : 4 * ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = 4 * ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
      calc 4 * ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2)
          = (2 * (A0 : ℤ)) ^ 2 + (2 * (B0 : ℤ)) ^ 2 := by ring
        _ = ((y1 : ℤ) + (w1 : ℤ)) ^ 2 + ((y1 : ℤ) - (w1 : ℤ)) ^ 2 := by rw [h1, h2]
        _ = 2 * ((y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2) := by ring
        _ = 4 * (x1 : ℤ) ^ 2 := by linarith only [h5]
        _ = (2 * (x1 : ℤ)) ^ 2 := by ring
        _ = (2 * (P0 : ℤ) - 2 * (Q0 : ℤ)) ^ 2 := by rw [h3, h4]; ring
        _ = 4 * ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by ring
    linarith only [h4eq]
  obtain ⟨r, s, t, u, hr, hs, ht, hu, hA0_eq, hB0_eq, hP0_eq, hQ0_eq, _, hru, hst, _⟩ :=
    coprime_mul_eq_mul_pos hA0_pos hB0_pos hP0_pos hQ0_pos hAB0_cop hPQ0_cop hA0B0_eq
  have hmaster : ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
      2 * (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by
    have hA0z : (A0 : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast hA0_eq
    have hB0z : (B0 : ℤ) = (t : ℤ) * (u : ℤ) := by exact_mod_cast hB0_eq
    have hP0z : (P0 : ℤ) = (r : ℤ) * (t : ℤ) := by exact_mod_cast hP0_eq
    have hQ0z : (Q0 : ℤ) = (s : ℤ) * (u : ℤ) := by exact_mod_cast hQ0_eq
    rw [hA0z, hB0z, hP0z, hQ0z] at hsq_rel
    linear_combination -hsq_rel
  have hcop_ru_diff : IsCoprime ((r : ℤ) * (u : ℤ)) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
    have h1 : IsCoprime (r : ℤ) (u : ℤ) := by exact_mod_cast hru.isCoprime
    have hr_diff : IsCoprime (r : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (r : ℤ) (-(u : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (r : ℤ)
    have hu_diff : IsCoprime (u : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (u : ℤ) ((r : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(u : ℤ))
    exact hr_diff.mul_left hu_diff
  have hcop_ts_diff : IsCoprime ((t : ℤ) * (s : ℤ)) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
    have h1 : IsCoprime (t : ℤ) (s : ℤ) := by exact_mod_cast hst.symm.isCoprime
    have ht_diff : IsCoprime (t : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (t : ℤ) (-(s : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (t : ℤ)
    have hs_diff : IsCoprime (s : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (s : ℤ) ((t : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(s : ℤ))
    exact ht_diff.mul_left hs_diff
  have hru_dvd : (r : ℤ) * (u : ℤ) ∣ (t : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
    have h1 : (r : ℤ) * (u : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (s : ℤ) * (t : ℤ), by linarith⟩
    exact hcop_ru_diff.dvd_of_dvd_mul_left h1
  have hts_dvd : (t : ℤ) * (s : ℤ) ∣ (r : ℤ) ^ 2 - (u : ℤ) ^ 2 := by
    have h1 : (t : ℤ) * (s : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (r : ℤ) * (u : ℤ), by linarith⟩
    exact hcop_ts_diff.dvd_of_dvd_mul_right h1
  obtain ⟨k1, hk1⟩ := hru_dvd
  obtain ⟨k2, hk2⟩ := hts_dvd
  have hprod_k : k1 * k2 = 2 := by
    have hrstu : (0 : ℤ) < (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by positivity
    have h1 : (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) =
        2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by
      calc (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ))
          = ((t : ℤ) * (s : ℤ) * k2) * ((r : ℤ) * (u : ℤ) * k1) := by ring
        _ = ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by rw [← hk1, ← hk2]
        _ = 2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by linarith
    exact mul_right_cancel₀ hrstu.ne' h1
  have hk_cases : (k1 = 2 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 2) ∨
      (k1 = -2 ∧ k2 = -1) ∨ (k1 = -1 ∧ k2 = -2) := by
    have hk1_dvd : k1 ∣ 2 := ⟨k2, hprod_k.symm⟩
    have hle : k1.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hk1_dvd)
    have hne0 : k1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod_k; omega
    have hcases : k1 = 1 ∨ k1 = 2 ∨ k1 = -1 ∨ k1 = -2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · right; left; exact ⟨rfl, by omega⟩
    · left; exact ⟨rfl, by omega⟩
    · right; right; right; exact ⟨rfl, by omega⟩
    · right; right; left; exact ⟨rfl, by omega⟩
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_R_S_T_U hr hs ht hu hru hst.symm (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U ht hu hr hs hst.symm hru (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hu ht hs hr hru.symm hst (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hs hr hu ht hst hru.symm (by zify; linarith) (by zify; linarith)

private lemma no_four_squares_ap {w x y z d : ℕ} (hd : 0 < d)
    (hx : x ^ 2 = w ^ 2 + d) (hy : y ^ 2 = x ^ 2 + d) (hz : z ^ 2 = y ^ 2 + d) : False := by
  have hw_pos : 0 < w := by
    by_contra h
    have hw0 : w = 0 := by omega
    subst hw0
    have hx_pos : 0 < x := by nlinarith
    exact no_sq_eq_two_mul_sq x y hx_pos (by linarith)
  set g := Nat.gcd w x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x hw_pos
  obtain ⟨w1, hw1⟩ := Nat.gcd_dvd_left w x
  obtain ⟨x1, hx1⟩ := Nat.gcd_dvd_right w x
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hwx_eq : g ^ 2 * x1 ^ 2 = g ^ 2 * w1 ^ 2 + d := by
    calc g ^ 2 * x1 ^ 2 = (g * x1) ^ 2 := by ring
      _ = x ^ 2 := by rw [← hx1]
      _ = w ^ 2 + d := hx
      _ = (g * w1) ^ 2 + d := by rw [hw1]
      _ = g ^ 2 * w1 ^ 2 + d := by ring
  have hle : w1 ^ 2 ≤ x1 ^ 2 := by nlinarith
  have hd_dvd : g ^ 2 ∣ d := by
    refine ⟨x1 ^ 2 - w1 ^ 2, ?_⟩
    zify [hle] at hwx_eq ⊢
    linarith
  obtain ⟨d1, hd1⟩ := hd_dvd
  have hgy2 : g ^ 2 ∣ y ^ 2 := ⟨x1 ^ 2 + d1, by rw [hy, hx1, hd1]; ring⟩
  have hgy : g ∣ y := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgy2
  obtain ⟨y1, hy1⟩ := hgy
  have hgz2 : g ^ 2 ∣ z ^ 2 := ⟨y1 ^ 2 + d1, by rw [hz, hy1, hd1]; ring⟩
  have hgz : g ∣ z := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgz2
  obtain ⟨z1, hz1⟩ := hgz
  have hd1_pos : 0 < d1 := by nlinarith
  have hx1_eq : x1 ^ 2 = w1 ^ 2 + d1 := by
    have : g ^ 2 * x1 ^ 2 = g ^ 2 * (w1 ^ 2 + d1) := by rw [hwx_eq, hd1]; ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hy1_eq : y1 ^ 2 = x1 ^ 2 + d1 := by
    have : g ^ 2 * y1 ^ 2 = g ^ 2 * (x1 ^ 2 + d1) := by
      calc g ^ 2 * y1 ^ 2 = (g * y1) ^ 2 := by ring
        _ = y ^ 2 := by rw [← hy1]
        _ = x ^ 2 + d := hy
        _ = (g * x1) ^ 2 + g ^ 2 * d1 := by rw [hx1, hd1]
        _ = g ^ 2 * (x1 ^ 2 + d1) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hz1_eq : z1 ^ 2 = y1 ^ 2 + d1 := by
    have : g ^ 2 * z1 ^ 2 = g ^ 2 * (y1 ^ 2 + d1) := by
      calc g ^ 2 * z1 ^ 2 = (g * z1) ^ 2 := by ring
        _ = z ^ 2 := by rw [← hz1]
        _ = y ^ 2 + d := hz
        _ = (g * y1) ^ 2 + g ^ 2 * d1 := by rw [hy1, hd1]
        _ = g ^ 2 * (y1 ^ 2 + d1) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hwx_cop : Nat.Coprime w1 x1 := by
    have hgcd : Nat.gcd (g * w1) (g * x1) = g := by rw [← hw1, ← hx1]
    rw [Nat.gcd_mul_left] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd)
  have hw1_pos : 0 < w1 := by
    by_contra h; have : w1 = 0 := by omega
    rw [this, mul_zero] at hw1; omega
  have hd1_even : d1 % 2 = 0 := by
    by_contra hdodd
    have hwx_odd : w1 % 2 = 1 ∨ x1 % 2 = 1 := by
      by_contra h
      have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
      rw [hwx_cop.gcd_eq_one] at h2g; omega
    rcases hwx_odd with hw_odd | hx_odd
    · have hy_odd : y1 % 2 = 1 := by
        have h1 : y1 ^ 2 % 2 = 1 := by
          have : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hw_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hw_odd
      have h2 := sq_mod_four_of_odd hy_odd
      have h3 : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
      omega
    · have hz_odd : z1 % 2 = 1 := by
        have h1 : z1 ^ 2 % 2 = 1 := by
          have : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hx_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hx_odd
      have h2 := sq_mod_four_of_odd hz_odd
      have h3 : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
      omega
  have hw1_odd : w1 % 2 = 1 := by
    by_contra h
    have hw2 : w1 % 2 = 0 := by omega
    have hx2 : x1 % 2 = 0 := by
      have h1 : x1 ^ 2 % 2 = 0 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw2, hd1_even]
      rwa [sq_mod_two] at h1
    have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
    rw [hwx_cop.gcd_eq_one] at h2g; omega
  have hx1_odd : x1 % 2 = 1 := by
    have h1 : x1 ^ 2 % 2 = 1 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hy1_odd : y1 % 2 = 1 := by
    have h1 : y1 ^ 2 % 2 = 1 := by rw [hy1_eq, Nat.add_mod, sq_mod_two, hx1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hz1_odd : z1 % 2 = 1 := by
    have h1 : z1 ^ 2 % 2 = 1 := by rw [hz1_eq, Nat.add_mod, sq_mod_two, hy1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  exact no_four_odd_coprime_squares_ap hd1_pos hw1_pos hwx_cop
    hw1_odd hx1_odd hy1_odd hz1_odd hx1_eq hy1_eq hz1_eq


private theorem four_sq_equal (u v x y : ℤ)
    (h₁ : 2*v^2 = u^2+x^2) (h₂ : 2*x^2 = v^2+y^2) : u^2 = v^2 := by
  have up (a b c e : ℤ) (hab : a^2 < b^2)
      (h₁ : 2*b^2 = a^2+c^2) (h₂ : 2*c^2 = b^2+e^2) : False := by
    let d := (b^2 - a^2).toNat
    have hd : (d : ℤ) = b^2 - a^2 := Int.toNat_of_nonneg (by linarith)
    have hs (t : ℤ) : (t.natAbs : ℤ)^2 = t^2 := by rw [Int.natCast_natAbs, sq_abs]
    apply no_four_squares_ap (w := a.natAbs) (x := b.natAbs) (y := c.natAbs)
      (z := e.natAbs) (d := d)
    · have : 0 < (d : ℤ) := by omega
      exact_mod_cast this
    · exact_mod_cast (show (b.natAbs : ℤ)^2 = (a.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; ring)
    · exact_mod_cast (show (c.natAbs : ℤ)^2 = (b.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; linarith)
    · exact_mod_cast (show (e.natAbs : ℤ)^2 = (c.natAbs : ℤ)^2 + d by rw [hs, hs, hd]; linarith)
  rcases lt_trichotomy (u^2) (v^2) with h | h | h
  · exact (up _ _ _ _ h h₁ h₂).elim
  · exact h
  · exact (up y x v u (by linarith) (by linarith) (by linarith)).elim

private theorem zero_of_sq_twice_sq (x y : ℤ) (h : x^2 = 2*y^2) : x^2 = 0 := by
  by_cases hy : y = 0
  · simpa [hy] using h
  have habs : (x.natAbs : ℤ)^2 = 2*(y.natAbs : ℤ)^2 := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  exact (no_sq_eq_two_mul_sq y.natAbs x.natAbs (Int.natAbs_pos.mpr hy) (by exact_mod_cast habs)).elim


set_option maxHeartbeats 3000000 in
/-- In a word of length eleven the frequencies of either symbol, multiplied by 27720,
are integers. Discard a word as soon as four of its frequencies are in progression. -/
theorem constant_on_two_value_block
    {a : ℕ → ℤ} (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ 11 →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k*m^2)
    {n : ℕ} {A B : ℤ} (binary : ∀ i < 11, a (n+i) = A ∨ a (n+i) = B) :
    ∀ i < 11, a (n+i) = a n := by
  by_cases hab : A = B
  · subst B
    have ha : ∀ i < 11, a (n+i) = A := by simpa using binary
    exact fun i hi => (ha i hi).trans (by simpa using (ha 0 (by decide)).symm)
  let count (w : List Bool) (s k : ℕ) : ℤ :=
    ∑ j ∈ Finset.range k, if w.getD (s+j) false then (1 : ℤ) else 0
  let weight (k : ℕ) : ℤ := ((27720/k : ℕ) : ℤ)
  let scores (w : List Bool) : List ℤ :=
    ((List.range w.length).flatMap fun s =>
      (List.range (w.length-s)).map fun j => weight (j+1) * count w s (j+1)).eraseDups
  let progression (xs : List ℤ) : Bool :=
    xs.any fun p => xs.any fun q =>
      decide (p < q) && xs.contains (2*q-p) && xs.contains (3*q-2*p)
  let fits (w : List Bool) (t : ℕ) : Prop := ∀ i < w.length,
    a (t+i) = if w.getD i false then B else A
  have safe (w : List Bool) (t : ℕ) (hlen : w.length ≤ 11) (hw : fits w t) :
      progression (scores w) = false := by
    have cert (z : ℤ) (hz : z ∈ scores w) :
        ∃ m : ℤ, 27720 * m^2 = 27720 * A + z*(B-A) := by
      simp only [scores, List.mem_eraseDups, List.mem_flatMap, List.mem_range,
        List.mem_map] at hz
      obtain ⟨s, hs, j, hj, rfl⟩ := hz
      let k := j+1
      have hk : 1 ≤ k := by omega
      have hsk : s+k ≤ w.length := by dsimp [k]; omega
      have hk11 : k ≤ 11 := by omega
      obtain ⟨m, hm⟩ := sqwin (t+s) k hk hk11
      have weight_eq (l : ℕ) (hl : 1 ≤ l) (hb : l ≤ 11) : weight l * l = 27720 := by
        interval_cases l <;> norm_num [weight]
      have sum_eq : ∑ i ∈ Finset.range k, a (t+s+i) = k*A + count w s k*(B-A) := by
        calc
          _ = ∑ i ∈ Finset.range k, (A + (if w.getD (s+i) false then (1:ℤ) else 0)*(B-A)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Nat.add_assoc, hw (s+i) (by have := Finset.mem_range.mp hi; omega)]
            cases w.getD (s+i) false <;> simp
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, count]
      refine ⟨m, ?_⟩
      change 27720*m^2 = 27720*A + (weight k * count w s k)*(B-A)
      calc
        _ = weight k * ((k : ℤ)*m^2) := by rw [← mul_assoc, weight_eq k hk hk11]
        _ = _ := by rw [← hm, sum_eq, mul_add, ← mul_assoc, weight_eq k hk hk11]; ring
    by_contra! bad
    simp only [progression, Bool.not_eq_false, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.contains_iff_mem] at bad
    obtain ⟨p, hp, q, hq, ⟨hlt, hr⟩, hs⟩ := bad
    obtain ⟨u, hu⟩ := cert p hp
    obtain ⟨v, hv⟩ := cert q hq
    obtain ⟨x, hx⟩ := cert _ hr
    obtain ⟨y, hy⟩ := cert _ hs
    have huv := four_sq_equal u v x y (by nlinarith only [hu,hv,hx]) (by nlinarith only [hv,hx,hy])
    have zero : (q-p)*(B-A) = 0 := by nlinarith only [hu,hv,huv]
    rcases mul_eq_zero.mp zero with h | h <;> omega
  let step (ws : List (List Bool)) := ws.flatMap fun w =>
    [false :: w, true :: w].filter fun v => !(progression (scores v))
  let level (k : ℕ) : List (List Bool) := Nat.rec [[]] (fun _ ws => step ws) k
  have keep (w : List Bool) (t : ℕ) (hlen : w.length ≤ 11) (hfit : fits w t) :
      w ∈ level w.length := by
    induction w generalizing t with
    | nil => simp [level]
    | cons b w ih =>
      have tailFit : fits w (t+1) := by
        intro i hi
        simpa only [show t+1+i = t+(i+1) by omega, List.getD_cons_succ] using
          hfit (i+1) (by simp; omega)
      have tailMem := ih (t+1) (by simp at hlen; omega) tailFit
      change b :: w ∈ step (level w.length)
      apply List.mem_flatMap.mpr
      refine ⟨w, tailMem, List.mem_filter.mpr ⟨?_, ?_⟩⟩
      · cases b <;> simp
      · simp [safe (b :: w) t hlen hfit]
  have lastLevel : level 11 = [List.replicate 11 false, List.replicate 11 true] := by
    dsimp only [level, step, progression, scores, count, weight]
    decide
  let w := List.ofFn (n := 11) (fun i => decide (a (n+(i:ℕ)) = B))
  have length_w : w.length = 11 := by simp [w]
  have actual : fits w n := by
    intro i hi
    have hi' : i < 11 := length_w ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [Option.getD_some]
    dsimp only [w]
    rw [List.getElem_ofFn]
    rcases binary i hi' with h | h <;> simp [h, hab]
  have member := keep w n length_w.le actual
  rw [length_w, lastLevel] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  intro i hi
  have e₁ := actual i (length_w ▸ hi)
  have e₀ := actual 0 (by omega)
  rcases member with h | h <;>
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hi] at e₁ <;>
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by decide)] at e₀ <;>
    simpa only [Nat.add_zero] using e₁.trans e₀.symm


/-- For a prescribed period, a cubic window bound suffices at every height.
The four lengths D/(1+j*p), for 0 ≤ j ≤ 3, all leave one extra term after
whole periods. Multiplication by p*D makes the four square averages
equally spaced. -/
theorem constant_of_period_bound
    {p : ℕ} (hp : 0 < p) {a : ℕ → ℤ} (per : ∀ n, a (n+p) = a n)
    (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ (p+1)*(2*p+1)*(3*p+1) →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k*m^2) : ∀ n, a n = a 0 := by
  let D := (p+1)*(2*p+1)*(3*p+1)
  let ps (n : ℕ) := ∑ i ∈ Finset.range p, a (n+i)
  have ps_eq (n : ℕ) : ps n = ps 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have split := Finset.sum_range_succ' (fun i => a (n+i)) p
      rw [Finset.sum_range_succ] at split
      have rot : ps (n+1) + a n = ps n + a (n+p) := by
        have sh : ps (n+1) = ∑ i ∈ Finset.range p, a (n+(i+1)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact congrArg a (by omega)
        rw [sh]
        simpa only [ps, Nat.add_zero] using split.symm
      rw [per] at rot
      exact (add_right_cancel rot).trans ih
  have whole (n q : ℕ) : ∑ i ∈ Finset.range (q*p), a (n+i) = q * ps 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have rest : ∑ i ∈ Finset.range p, a (n+(q*p+i)) = ps 0 := by
        simpa only [ps, Nat.add_assoc] using ps_eq (n+q*p)
      rw [rest, Nat.cast_succ, add_mul, one_mul]
  have repeat_term (n q : ℕ) : a (n+q*p) = a n := by
    induction q with
    | zero => simp
    | succ q ih => simpa only [Nat.succ_mul, ← Nat.add_assoc, per] using ih
  have hpZ : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hD : 0 < D := by dsimp [D]; positivity
  have H : (p:ℤ)*(D:ℤ) ≠ 0 := mul_ne_zero hpZ (by exact_mod_cast hD.ne')
  have each (n : ℕ) : (p:ℤ) * a n = ps 0 := by
    let E := (p:ℤ)*a n - ps 0
    have sample (d q : ℕ) (hd : 0 < d) (factor : (q*p+1)*d = D) :
        ∃ m : ℤ, (p:ℤ)*(D:ℤ)*m^2 = (D:ℤ)*ps 0 + (d:ℤ)*E := by
      have bound : q*p+1 ≤ D := factor ▸ Nat.le_mul_of_pos_right _ hd
      obtain ⟨m,hm⟩ := sqwin n (q*p+1) (by omega) bound
      rw [Finset.sum_range_succ, whole, repeat_term] at hm
      push_cast at hm
      have fac : (((q:ℤ)*p+1)*d) = (D:ℤ) := by exact_mod_cast factor
      refine ⟨m, ?_⟩
      calc
        _ = (d:ℤ)*p*((q*(p:ℤ)+1)*m^2) := by rw [← fac]; ring
        _ = _ := by rw [← hm, ← fac]; dsimp only [E]; ring
    obtain ⟨u,h₀⟩ := sample 1 (6*p^2+11*p+6) (by omega) (by dsimp [D]; ring)
    obtain ⟨v,h₁⟩ := sample (p+1) (6*p+5) (by omega) (by dsimp [D]; ring)
    obtain ⟨x,h₂⟩ := sample (2*p+1) (3*p+4) (by omega) (by dsimp [D]; ring)
    obtain ⟨y,h₃⟩ := sample (3*p+1) (2*p+3) (by omega) (by dsimp [D]; ring)
    push_cast at h₀ h₁ h₂ h₃
    have mid₁ : (p:ℤ)*D*(2*v^2-u^2-x^2) = 0 := by linear_combination 2*h₁-h₀-h₂
    have mid₂ : (p:ℤ)*D*(2*x^2-v^2-y^2) = 0 := by linear_combination 2*h₂-h₁-h₃
    have rel₁ := (mul_eq_zero.mp mid₁).resolve_left H
    have rel₂ := (mul_eq_zero.mp mid₂).resolve_left H
    have eq := four_sq_equal u v x y (by linarith) (by linarith)
    rw [eq] at h₀
    have pe : (p:ℤ)*E = 0 := by linear_combination h₀-h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp pe).resolve_left hpZ)
  intro n
  exact mul_left_cancel₀ hpZ ((each n).trans (each 0).symm)


private theorem flat_global {a : ℕ → ℤ}
    (localFlat : ∀ (n : ℕ) (x y : ℤ), (∀ i < 11, a (n+i) = x ∨ a (n+i) = y) →
      ∀ i < 11, a (n+i) = a n)
    {t : ℕ} {x y : ℤ} (start : ∀ i < 11, a (t+i) = x ∨ a (t+i) = y) :
    ∀ n, a n = a 0 := by
  let flat (n : ℕ) := ∀ i < 11, a (n+i) = a t
  have shift (n : ℕ) : flat n ↔ flat (n+1) := by
    constructor
    · intro hn
      have h := localFlat (n+1) (a t) (a (n+11)) (by
        intro i hi
        by_cases h : i < 10
        · left
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using hn (i+1) (by omega)
        · right
          congr 1
          omega)
      intro i hi
      exact (h i hi).trans (hn 1 (by decide))
    · intro hn
      have h := localFlat n (a n) (a t) (by
        intro i hi
        cases i with
        | zero => exact Or.inl (by simp)
        | succ j =>
          right
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hn j (by omega))
      have ht : a n = a t := (h 1 (by decide)).symm.trans (by simpa using hn 0 (by decide))
      exact fun i hi => (h i hi).trans ht
  have same (n : ℕ) : flat n ↔ flat 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (shift n).symm.trans ih
  have h₀ := (same t).mp (localFlat t x y start)
  intro n
  exact (by simpa using ((same n).mpr h₀ 0 (by decide)) : a n = a t).trans
    (by simpa using (h₀ 0 (by decide)).symm)

/-- A single eleven-term block taking at most two values propagates constancy
to every term when all averages up to length eleven are squares. -/
theorem constant_of_two_value_block {a : ℕ → ℤ}
    (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ 11 →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k*m^2)
    {t : ℕ} {x y : ℤ} (block : ∀ i < 11, a (t+i) = x ∨ a (t+i) = y) :
    ∀ n, a n = a 0 :=
  flat_global (fun _ _ _ h => constant_on_two_value_block sqwin h) block

/-- A square root of the next term is bounded by the sum of the preceding three
positive terms. The difference of its square and the square from a four-term
window factors over the integers. -/
private theorem next_bound {a : ℕ → ℤ}
    (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ 11 →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n+i) = k*m^2)
    (positive : ∀ n, 0 < a n) (n : ℕ) :
    a (n+3) ≤ (a n + a (n+1) + a (n+2))^2 := by
  obtain ⟨x,hx⟩ := sqwin (n+3) 1 (by decide) (by decide)
  obtain ⟨m,hm⟩ := sqwin n 4 (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero,
    Nat.cast_ofNat, Nat.cast_one, one_mul] at hx hm
  let u := |x|
  let v := |2*m|
  let S := a n + a (n+1) + a (n+2)
  have hu : u^2 = a (n+3) := by simpa [u] using hx.symm
  have hv : v^2 = S + u^2 := by rw [hu]; dsimp [v,S]; rw [sq_abs]; nlinarith only [hm]
  have hS : 0 < S := by dsimp [S]; linarith [positive n, positive (n+1), positive (n+2)]
  have hu₀ : 0 ≤ u := abs_nonneg _
  have hv₀ : 0 ≤ v := abs_nonneg _
  have huv : u < v := by nlinarith only [hS, hv, hu₀, hv₀, sq_nonneg (u-v)]
  have diff : 1 ≤ v-u := by omega
  have hs : u ≤ S := by nlinarith only [hv, hu₀, hv₀, mul_nonneg (by omega : 0 ≤ v-u-1) (add_nonneg hv₀ hu₀)]
  rw [← hu]
  exact pow_le_pow_left₀ hu₀ hs 2

/-- If the three-term sum returns below a fixed bound, every coordinate in a
fixed-length window starting there has a common bound. -/
private theorem window_bound {a : ℕ → ℤ} (positive : ∀ n, 0 < a n)
    (grow : ∀ n, a (n+3) ≤ (a n+a (n+1)+a (n+2))^2) (B : ℤ) (r : ℕ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ n, a n+a (n+1)+a (n+2) ≤ B →
      ∀ i < r+3, a (n+i) ≤ M := by
  induction r with
  | zero =>
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro n hn i hi
    have b := le_max_left B 0
    have h₀ := positive n
    have h₁ := positive (n+1)
    have h₂ := positive (n+2)
    interval_cases i <;> (try simp only [Nat.add_zero]) <;> omega
  | succ r ih =>
    obtain ⟨M,hM,hold⟩ := ih
    refine ⟨max M ((3*M)^2), hM.trans (le_max_left _ _), ?_⟩
    intro n hn i hi
    by_cases h : i < r+3
    · exact (hold n hn i h).trans (le_max_left _ _)
    have heq : i = r+3 := by omega
    subst i
    have small (j : ℕ) (hj : j < 3) : a (n+r+j) ≤ M := by
      simpa [Nat.add_assoc] using hold n hn (r+j) (by omega)
    have hs : a (n+r)+a (n+r+1)+a (n+r+2) ≤ 3*M := by
      simpa only [Nat.add_zero] using (show a (n+r+0)+a (n+r+1)+a (n+r+2) ≤ 3*M by
        linarith [small 0 (by decide), small 1 (by decide), small 2 (by decide)])
    have h₀ : 0 ≤ a (n+r)+a (n+r+1)+a (n+r+2) := by
      linarith [positive (n+r),positive (n+r+1),positive (n+r+2)]
    exact (by simpa [Nat.add_assoc] using
      (grow (n+r)).trans ((pow_le_pow_left₀ h₀ hs 2).trans (le_max_right _ _)))

/-- Return times with bounded three-term sums yield two equal length-K words,
spaced at least K apart. -/
private theorem repeated_window {a : ℕ → ℤ} {B : ℤ} {K : ℕ} (hK : 0 < K)
    (positive : ∀ n, 0 < a n) (M : ℤ)
    (bound : ∀ n, a n+a (n+1)+a (n+2) ≤ B → ∀ i < K, a (n+i) ≤ M)
    (returns : ∀ N, ∃ n ≥ N, a n+a (n+1)+a (n+2) ≤ B) :
    ∃ t p : ℕ, K ≤ p ∧ ∀ i < K, a (t+p+i) = a (t+i) := by
  classical
  choose next past small using returns
  let starts : ℕ → ℕ := Nat.rec (next 0) (fun _ s => next (s+K))
  have bounded (j : ℕ) : a (starts j)+a (starts j+1)+a (starts j+2) ≤ B := by
    cases j with
    | zero => exact small 0
    | succ j => exact small (starts j+K)
  have gap (j : ℕ) : starts j + K ≤ starts (j+1) := past _
  have inc : StrictMono starts := strictMono_nat_of_lt_succ (fun j => by have := gap j; omega)
  let word (j : ℕ) (i : Fin K) : Fin (M.toNat+1) :=
    ⟨(a (starts j+i)).toNat, by
      have hj := bound (starts j) (bounded j) i i.isLt
      omega⟩
  obtain ⟨j,l,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite word
  have pick (j l : ℕ) (hj : j < l) (h : word j = word l) :
      ∃ t p : ℕ, K ≤ p ∧ ∀ i < K, a (t+p+i) = a (t+i) := by
    have hgap := (gap j).trans (inc.monotone (show j+1 ≤ l by omega))
    refine ⟨starts j, starts l - starts j, by omega, ?_⟩
    intro i hi
    have hi' := congrArg Fin.val (congrFun h ⟨i,hi⟩)
    change (a (starts j+i)).toNat = (a (starts l+i)).toNat at hi'
    rw [show starts j + (starts l - starts j) = starts l by omega]
    have := positive (starts j+i)
    have := positive (starts l+i)
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact pick j l h heq
  · exact pick l j h heq.symm


/-- Equal length-K windows at t and t+p allow the intervening word to repeat.
Every cyclic window of length at most K agrees with an actual window. -/
private theorem cycle_agrees {a : ℕ → ℤ} {t p K : ℕ} (hp : 0 < p) (hK : K ≤ p)
    (same : ∀ i < K, a (t+p+i) = a (t+i)) (s i : ℕ) (hi : i < K) :
    a (t+(s+i)%p) = a (t+s%p+i) := by
  rw [← Nat.mod_add_mod s p i]
  have hr := Nat.mod_lt s hp
  by_cases h : s%p+i < p
  · rw [Nat.mod_eq_of_lt h, Nat.add_assoc]
  · let d := s%p+i-p
    have hd : d < K := by dsimp [d]; omega
    have hdp : d < p := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt hdp,
      show t+s%p+i = t+p+d by dsimp [d]; omega]
    exact (same d hd).symm

/-- The finite cyclic problem. Some uniform window bound forces a block of
eleven terms supported on two values. Only least periods beyond the explicit
fixed-period bound require attention. -/
private def RH1 : Prop :=
  ∃ K : ℕ, ∀ (p : ℕ) (hp : 0 < p) (w : Fin p → ℤ),
    (∀ d : ℕ, 0 < d → (∀ s : ℕ, w ⟨(s+d)%p, Nat.mod_lt _ hp⟩ =
      w ⟨s%p, Nat.mod_lt _ hp⟩) → p ≤ d) →
    K < (p+1)*(2*p+1)*(3*p+1) →
    (∀ s k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, w ⟨(s+i)%p, Nat.mod_lt _ hp⟩ = k*m^2) →
    ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11,
      w ⟨(s+i)%p, Nat.mod_lt _ hp⟩ = x ∨ w ⟨(s+i)%p, Nat.mod_lt _ hp⟩ = y

/-- The escaping case. The sum of three successive terms eventually exceeds
each prescribed height. It suffices to force one eleven-term block on two values. -/
private def RH2 : Prop :=
  ∃ K : ℕ, ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, a (n+i) = k*m^2) →
    (∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, B < a n+a (n+1)+a (n+2)) →
    ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, a (s+i) = x ∨ a (s+i) = y

theorem bridge : RH1 → RH2 → type_of% @OMA.S_mo_152689.main := by
  rintro ⟨P,hP⟩ ⟨E,hE⟩
  let K := max 11 (max P E)
  have h11 : 11 ≤ K := le_max_left _ _
  have hP' : P ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hE' : E ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, by omega, ?_⟩
  intro a sqwin
  have short (s k : ℕ) (h : 1 ≤ k) (hk : k ≤ 11) := sqwin s k h (hk.trans h11)
  have sq₁ (n : ℕ) : ∃ m : ℤ, a n = m^2 := by
    simpa using short n 1 (by decide) (by decide)
  have pos : ∀ n, 0 ≤ a n := by
    intro n
    obtain ⟨m,hm⟩ := sq₁ n
    exact hm ▸ sq_nonneg m
  by_cases vanishes : ∃ n, a n = 0
  · obtain ⟨t,ht⟩ := vanishes
    have allZero (i : ℕ) : a (t+i) = 0 := by
      induction i with
      | zero => simpa using ht
      | succ i ih =>
        obtain ⟨x,hx⟩ := sq₁ (t+i+1)
        obtain ⟨y,hy⟩ := short (t+i) 2 (by decide) (by decide)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero,
          Nat.cast_ofNat, ih] at hy
        exact (show a (t+i+1) = 0 by rw [hx]; exact zero_of_sq_twice_sq x y (hx.symm.trans hy))
    exact constant_of_two_value_block short (t := t) (x := 0) (y := 0) (fun i _ => Or.inl (allZero i))
  push Not at vanishes
  have positive (n : ℕ) : 0 < a n := lt_of_le_of_ne (pos n) (vanishes n).symm
  by_cases escape : ∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, B < a n+a (n+1)+a (n+2)
  · obtain ⟨s,x,y,block⟩ := hE a (fun n k h hk => sqwin n k h (hk.trans hE')) escape
    exact constant_of_two_value_block short block
  push Not at escape
  obtain ⟨B,returns⟩ := escape
  obtain ⟨M,_,bound⟩ := window_bound positive (next_bound short positive) B K
  obtain ⟨t,p,hp,agree⟩ := repeated_window (K := K) (by omega) positive M
    (fun n hn i hi => bound n hn i (by omega)) returns
  have hp' : 0 < p := by omega
  let b (s : ℕ) := a (t+s%p)
  have readTerm (s i : ℕ) (hi : i < K) : b (s+i) = a (t+s%p+i) :=
    cycle_agrees hp' hp agree s i hi
  have cycleSquares (s k : ℕ) (h : 1 ≤ k) (hk : k ≤ P) :
      ∃ m : ℤ, ∑ i ∈ Finset.range k, b (s+i) = k*m^2 := by
    obtain ⟨m,hm⟩ := sqwin (t+s%p) k h (hk.trans hP')
    refine ⟨m, ?_⟩
    rw [← hm]
    apply Finset.sum_congr rfl
    intro i hi
    exact readTerm s i ((Finset.mem_range.mp hi).trans_le (hk.trans hP'))
  have periods : ∃ q : ℕ, 0 < q ∧ Function.Periodic b q :=
    ⟨p, hp', fun s => by simp [b]⟩
  classical
  let q := Nat.find periods
  have spec : 0 < q ∧ Function.Periodic b q := Nat.find_spec periods
  obtain ⟨hq,per⟩ := spec
  have wrap (l : ℕ) : b (l%q) = b l := by
    have e := (per.nat_mul (l/q) (l%q)).symm
    simpa only [Nat.cast_id, Nat.mul_comm (l/q) q, Nat.mod_add_div] using e
  have hit : ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, b (s+i) = x ∨ b (s+i) = y := by
    by_cases large : P < (q+1)*(2*q+1)*(3*q+1)
    · let w (u : Fin q) := b u
      have least (d : ℕ) (hd : 0 < d) (h : ∀ s, w ⟨(s+d)%q, Nat.mod_lt _ hq⟩ =
          w ⟨s%q, Nat.mod_lt _ hq⟩) : q ≤ d := by
        apply Nat.find_min' periods
        exact ⟨hd, fun s => (wrap (s+d)).symm.trans ((h s).trans (wrap s))⟩
      obtain ⟨s,x,y,hit⟩ := hP q hq w least large (by
        intro s k hk h
        simpa only [w, wrap] using cycleSquares s k hk h)
      exact ⟨s,x,y, fun i hi => by simpa only [w, wrap] using hit i hi⟩
    · have hconst := constant_of_period_bound hq per
          (fun s k hk h => cycleSquares s k hk (h.trans (Nat.le_of_not_gt large)))
      exact ⟨0,b 0,b 0, fun i _ => Or.inl (hconst _)⟩
  obtain ⟨s,x,y,block⟩ := hit
  apply constant_of_two_value_block short (t := t+s%p) (x := x) (y := y)
  intro i hi
  simpa only [readTerm s i (hi.trans_le h11)] using block i hi

end SiteR1


/-! ## The integer period-two theorem

This is the self-contained `PeriodTwo` development of the offline compiled file
`scratch/lean_h24_equiv.lean`; it proves that a 2-periodic integer `W_4` word is
constant.
-/


namespace PeriodTwo
private lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma sq_mod_four_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [h1]
  omega

private lemma sq_mod_four_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
  rw [h1]
  omega

private lemma coprime_mul_eq_mul_pos {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D) (heq : A * B = C * D) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      A = a * b ∧ B = c * d ∧ C = a * c ∧ D = b * d ∧
      Nat.Coprime a b ∧ Nat.Coprime a d ∧ Nat.Coprime b c ∧ Nat.Coprime c d := by
  set a := Nat.gcd A C
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left C hA
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left A C
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right A C
  have hb_pos : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    rw [this, mul_zero] at hb
    omega
  have hc_pos : 0 < c := by
    by_contra h
    have : c = 0 := by omega
    rw [this, mul_zero] at hc
    omega
  have hbc : Nat.Coprime b c := by
    have hgcd : Nat.gcd (a * b) (a * c) = a := by rw [← hb, ← hc]
    rw [Nat.gcd_mul_left] at hgcd
    have h1 : a * Nat.gcd b c = a * 1 := by simpa using hgcd
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  have hmul : b * B = c * D := by
    have h1 : a * (b * B) = a * (c * D) := by
      calc a * (b * B) = (a * b) * B := by ring
        _ = A * B := by rw [← hb]
        _ = C * D := heq
        _ = (a * c) * D := by rw [hc]
        _ = a * (c * D) := by ring
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  obtain ⟨d, hd⟩ := hbc.symm.dvd_of_dvd_mul_left ⟨D, hmul⟩
  have hd_pos : 0 < d := by
    by_contra h
    have : d = 0 := by omega
    rw [this, mul_zero] at hd
    omega
  have hD_eq : D = b * d := by
    have h1 : c * D = c * (b * d) := by
      calc c * D = b * B := hmul.symm
        _ = b * (c * d) := by rw [hd]
        _ = c * (b * d) := by ring
    exact Nat.eq_of_mul_eq_mul_left hc_pos h1
  have hab : Nat.Coprime a b := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).1).1
  have had : Nat.Coprime a d := by
    rw [hb, hd] at hAB
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hAB).1).2
  have hcd : Nat.Coprime c d := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).2).2
  exact ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos, hb, hd, hc, hD_eq, hab, had, hbc, hcd⟩

private lemma isSquare_of_coprime_mul_eq_sq_left {x y z : ℕ} (hxy : Nat.Coprime x y)
    (heq : x * y = z ^ 2) : ∃ u : ℕ, x = u ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · set u := Nat.gcd x z
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left z hx_pos
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x z
    obtain ⟨z', hz'⟩ := Nat.gcd_dvd_right x z
    have hx'_pos : 0 < x' := by
      by_contra h; have : x' = 0 := by omega
      rw [this, mul_zero] at hx'; omega
    have hcop_xz : Nat.Coprime x' z' := by
      have hgcd : Nat.gcd (u * x') (u * z') = u := by rw [← hx', ← hz']
      rw [Nat.gcd_mul_left] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hu_pos (by simpa using hgcd)
    have hmul : x' * y = u * z' ^ 2 := by
      have h1 : u * (x' * y) = u * (u * z' ^ 2) := by
        calc u * (x' * y) = (u * x') * y := by ring
          _ = x * y := by rw [← hx']
          _ = z ^ 2 := heq
          _ = (u * z') ^ 2 := by rw [hz']
          _ = u * (u * z' ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hu_pos h1
    have hx'_dvd_u : x' ∣ u := (hcop_xz.pow_right 2).dvd_of_dvd_mul_right ⟨y, hmul.symm⟩
    obtain ⟨k, hk⟩ := hx'_dvd_u
    have hy_eq : y = k * z' ^ 2 := by
      have h1 : x' * y = x' * (k * z' ^ 2) := by rw [hmul, hk]; ring
      exact Nat.eq_of_mul_eq_mul_left hx'_pos h1
    have hk_dvd_x : k ∣ x := ⟨x' * x', by change x = u * x' at hx'; rw [hx', hk]; ring⟩
    have hk_dvd_y : k ∣ y := ⟨z' ^ 2, hy_eq⟩
    have hk1 : k = 1 := by
      have hkg : k ∣ Nat.gcd x y := Nat.dvd_gcd hk_dvd_x hk_dvd_y
      rw [hxy.gcd_eq_one] at hkg
      exact Nat.dvd_one.mp hkg
    refine ⟨u, ?_⟩
    change x = u * x' at hx'
    rw [hx', hk, hk1, mul_one, sq]

private lemma coprime_mul_eq_sq {x y z : ℕ} (hxy : Nat.Coprime x y) (heq : x * y = z ^ 2) :
    ∃ u v : ℕ, x = u ^ 2 ∧ y = v ^ 2 ∧ Nat.Coprime u v := by
  obtain ⟨u, hx⟩ := isSquare_of_coprime_mul_eq_sq_left hxy heq
  obtain ⟨v, hy⟩ := isSquare_of_coprime_mul_eq_sq_left hxy.symm (by rwa [mul_comm])
  have huv : Nat.Coprime u v := by
    rw [hx, hy, sq, sq] at hxy
    exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp hxy).1).1
  exact ⟨u, v, hx, hy, huv⟩

private lemma coprime_half_sum_diff {m n : ℕ} (hmn : Nat.Coprime m n) (hsame : m % 2 = n % 2)
    (hlt : n < m) : Nat.Coprime ((m + n) / 2) ((m - n) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ (m + n) / 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ (m - n) / 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hpm : p ∣ m := by
    have : (m + n) / 2 + (m - n) / 2 = m := by omega
    rw [← this]; exact dvd_add hp1 hp2
  have hpn : p ∣ n := by
    have : (m + n) / 2 - (m - n) / 2 = n := by omega
    rw [← this]; exact Nat.dvd_sub hp1 hp2
  have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
  rw [hmn.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

private lemma coprime_sq_add_four_sq {a d : ℕ} (had : Nat.Coprime a d) :
    Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ 4 * a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hp3a : p ∣ 3 * a ^ 2 := by
    have hsub : 4 * a ^ 2 + d ^ 2 - (a ^ 2 + d ^ 2) = 3 * a ^ 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp2 hp1
  rcases hp.dvd_mul.mp hp3a with hp3 | hpa2
  · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    have hmod : (a ^ 2 + d ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp1
    have hsq : (a ^ 2 + d ^ 2) % 3 = ((a % 3) ^ 2 + (d % 3) ^ 2) % 3 := by
      simp [sq, Nat.add_mod, Nat.mul_mod]
    rw [hsq] at hmod
    have ha3 : 3 ∣ a := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases ha_cases with ha | ha | ha <;> rcases hd_cases with hd | hd | hd <;>
        simp [ha, hd] at hmod <;> omega
    have hd3 : 3 ∣ d := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases ha_cases with ha | ha | ha <;> rcases hd_cases with hd | hd | hd <;>
        simp [ha, hd] at hmod <;> omega
    have h3 : 3 ∣ Nat.gcd a d := Nat.dvd_gcd ha3 hd3
    rw [had.gcd_eq_one] at h3
    omega
  · have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpd2 : p ∣ d ^ 2 := by
      have hsub : a ^ 2 + d ^ 2 - a ^ 2 = d ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp1 hpa2
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg

private lemma eq_of_coprime_mul_eq {x y u v : ℕ} (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (heq : x * u = y * v) : x = v ∧ y = u := by
  have hxv : x ∣ v := hxy.dvd_of_dvd_mul_left ⟨u, heq.symm⟩
  have hvx : v ∣ x := huv.symm.dvd_of_dvd_mul_right ⟨y, by rw [mul_comm v y, ← heq]⟩
  have h1 : x = v := Nat.dvd_antisymm hxv hvx
  have hyu : y ∣ u := hxy.symm.dvd_of_dvd_mul_left ⟨v, heq⟩
  have huy : u ∣ y := huv.dvd_of_dvd_mul_right ⟨x, by rw [mul_comm u x, heq]⟩
  exact ⟨h1, Nat.dvd_antisymm hyu huy⟩

private lemma system_S_to_P {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) :
    ∃ a d b c : ℕ, 0 < a ∧ 0 < d ∧ Nat.Coprime a d ∧
      a ^ 2 + d ^ 2 = b ^ 2 ∧ 4 * a ^ 2 + d ^ 2 = c ^ 2 ∧ c ≤ A := by
  have h2AB : 2 ∣ A * B := ⟨C * D, by linarith⟩
  rcases Nat.prime_two.dvd_mul.mp h2AB with ⟨A', hA'⟩ | ⟨B', hB'⟩
  · have hA'_pos : 0 < A' := by omega
    have hA'B : Nat.Coprime A' B := by
      rw [hA'] at hAB
      exact (Nat.coprime_mul_iff_left.mp hAB).2
    have hmul' : A' * B = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hA'eq, hBeq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA'_pos hB hC hD hA'B hCD hmul'
    have hpoly : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + d ^ 2) := by
      rw [hA', hA'eq, hBeq, hCeq, hDeq] at hsq
      zify at hsq ⊢
      linear_combination hsq
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (4 * a ^ 2 + d ^ 2) (a ^ 2 + d ^ 2) :=
      (coprime_sq_add_four_sq had).symm
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨a, d, b, c, ha, hd, had, h1.symm, h2.symm, ?_⟩
    have hcB : c ≤ B := by
      rw [hBeq]
      exact Nat.le_mul_of_pos_right c hd
    omega
  · have hB'_pos : 0 < B' := by omega
    have hAB' : Nat.Coprime A B' := by
      rw [hB'] at hAB
      exact (Nat.coprime_mul_iff_right.mp hAB).2
    have hmul' : A * B' = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hAeq, hB'eq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA hB'_pos hC hD hAB' hCD hmul'
    have hpoly : b ^ 2 * (a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + 4 * d ^ 2) := by
      rw [hB', hAeq, hB'eq, hCeq, hDeq] at hsq
      zify at hsq ⊢
      linear_combination hsq
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (a ^ 2 + d ^ 2) (a ^ 2 + 4 * d ^ 2) := by
      have h := coprime_sq_add_four_sq had.symm
      rwa [add_comm (d ^ 2) (a ^ 2), add_comm (4 * d ^ 2) (a ^ 2)] at h
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨d, a, c, b, hd, ha, had.symm, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · rw [hAeq]
      exact Nat.le_mul_of_pos_left b ha

private lemma system_P_odd_step {a d b c : ℕ} (ha : 0 < a) (hd : 0 < d) (had : Nat.Coprime a d)
    (hdeven : ¬ 2 ∣ d) (hb : a ^ 2 + d ^ 2 = b ^ 2) (hc : 4 * a ^ 2 + d ^ 2 = c ^ 2) :
    ∃ a1 d1 b1 c1 : ℕ, 0 < a1 ∧ 0 < d1 ∧ Nat.Coprime a1 d1 ∧
      a1 ^ 2 + d1 ^ 2 = b1 ^ 2 ∧ 4 * a1 ^ 2 + d1 ^ 2 = c1 ^ 2 ∧ c1 < c := by
  have hd_odd : d % 2 = 1 := by omega
  have haeven : 2 ∣ a := by
    by_contra haodd
    have ha_odd : a % 2 = 1 := by omega
    have h1 := sq_mod_four_of_odd ha_odd
    have h2 := sq_mod_four_of_odd hd_odd
    have hbm : b ^ 2 % 4 = 2 := by rw [← hb]; omega
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have := sq_mod_four_of_even hb0; omega
    · have := sq_mod_four_of_odd hb1; omega
  obtain ⟨a', ha'⟩ := haeven
  have ha'_pos : 0 < a' := by omega
  have ha2_mod : a ^ 2 % 2 = 0 := by
    rw [ha']
    have h2 : (2 * a') ^ 2 = 2 * (2 * a' ^ 2) := by ring
    omega
  have hb_odd : b % 2 = 1 := by
    have h1 : b ^ 2 % 2 = 1 := by rw [← hb, Nat.add_mod, ha2_mod, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hc_odd : c % 2 = 1 := by
    have h1 : c ^ 2 % 2 = 1 := by
      rw [← hc, Nat.add_mod]
      have h4 : (4 * a ^ 2) % 2 = 0 := by omega
      rw [h4, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hdb : d < b := by nlinarith
  have hdc : d < c := by nlinarith
  have hbd_cop : Nat.Coprime b d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpa2 : p ∣ a ^ 2 := by
      have hsub : b ^ 2 - d ^ 2 = a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpb (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hcd_cop : Nat.Coprime c d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; exact hdeven hpd
    have hp4a2 : p ∣ 4 * a ^ 2 := by
      have hsub : c ^ 2 - d ^ 2 = 4 * a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpc (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa2 : p ∣ a ^ 2 := by
      rcases hp.dvd_mul.mp hp4a2 with hp4 | hpa2
      · have : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hp4 : p ∣ 2 ^ 2)
        exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this) hpne2
      · exact hpa2
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxy1_cop : Nat.Coprime ((b + d) / 2) ((b - d) / 2) :=
    coprime_half_sum_diff hbd_cop (by omega) hdb
  have hxy1_mul : ((b + d) / 2) * ((b - d) / 2) = a' ^ 2 := by
    set x1 := (b + d) / 2
    set y1 := (b - d) / 2
    have h1 : 2 * x1 = b + d := by omega
    have h2 : 2 * y1 = b - d := by omega
    zify [hdb.le] at h1 h2 hb ha' ⊢
    have h4 : 4 * ((x1 : ℤ) * (y1 : ℤ)) = 4 * ((a' : ℤ) ^ 2) := by
      calc 4 * ((x1 : ℤ) * (y1 : ℤ))
          = (2 * (x1 : ℤ)) * (2 * (y1 : ℤ)) := by ring
        _ = ((b : ℤ) + (d : ℤ)) * ((b : ℤ) - (d : ℤ)) := by rw [h1, h2]
        _ = (b : ℤ) ^ 2 - (d : ℤ) ^ 2 := by ring
        _ = (a : ℤ) ^ 2 := by linarith only [hb]
        _ = (2 * (a' : ℤ)) ^ 2 := by rw [ha']
        _ = 4 * ((a' : ℤ) ^ 2) := by ring
    linarith only [h4]
  obtain ⟨p, q, hp_eq, hq_eq, hpq_cop⟩ := coprime_mul_eq_sq hxy1_cop hxy1_mul
  have hp_pos : 0 < p := by
    by_contra h; have : p = 0 := by omega
    rw [this] at hp_eq; omega
  have hq_pos : 0 < q := by
    by_contra h; have : q = 0 := by omega
    rw [this] at hq_eq; omega
  have ha'_pq : a' = p * q := by
    have hsq : a' ^ 2 = (p * q) ^ 2 := by
      calc a' ^ 2 = ((b + d) / 2) * ((b - d) / 2) := hxy1_mul.symm
        _ = p ^ 2 * q ^ 2 := by rw [hp_eq, hq_eq]
        _ = (p * q) ^ 2 := by ring
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hxy2_cop : Nat.Coprime ((c + d) / 2) ((c - d) / 2) :=
    coprime_half_sum_diff hcd_cop (by omega) hdc
  have hxy2_mul : ((c + d) / 2) * ((c - d) / 2) = a ^ 2 := by
    set x2 := (c + d) / 2
    set y2 := (c - d) / 2
    have h1 : 2 * x2 = c + d := by omega
    have h2 : 2 * y2 = c - d := by omega
    zify [hdc.le] at h1 h2 hc ⊢
    have h4 : 4 * ((x2 : ℤ) * (y2 : ℤ)) = 4 * ((a : ℤ) ^ 2) := by
      calc 4 * ((x2 : ℤ) * (y2 : ℤ))
          = (2 * (x2 : ℤ)) * (2 * (y2 : ℤ)) := by ring
        _ = ((c : ℤ) + (d : ℤ)) * ((c : ℤ) - (d : ℤ)) := by rw [h1, h2]
        _ = (c : ℤ) ^ 2 - (d : ℤ) ^ 2 := by ring
        _ = 4 * ((a : ℤ) ^ 2) := by linarith only [hc]
    linarith only [h4]
  obtain ⟨u, v, hu_eq, hv_eq, huv_cop⟩ := coprime_mul_eq_sq hxy2_cop hxy2_mul
  have hu_pos : 0 < u := by
    by_contra h; have : u = 0 := by omega
    rw [this] at hu_eq; omega
  have hv_pos : 0 < v := by
    by_contra h; have : v = 0 := by omega
    rw [this] at hv_eq; omega
  have ha_uv : a = u * v := by
    have hsq : a ^ 2 = (u * v) ^ 2 := by
      calc a ^ 2 = ((c + d) / 2) * ((c - d) / 2) := hxy2_mul.symm
        _ = u ^ 2 * v ^ 2 := by rw [hu_eq, hv_eq]
        _ = (u * v) ^ 2 := by ring
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hp2_sub_q2 : p ^ 2 = q ^ 2 + d := by omega
  have hu2_sub_v2 : u ^ 2 = v ^ 2 + d := by omega
  have huv_lt : v < u := by
    have : v ^ 2 < u ^ 2 := by omega
    nlinarith only [this]
  have hS_sq : u ^ 2 + q ^ 2 = p ^ 2 + v ^ 2 := by omega
  have hS_mul : u * v = 2 * p * q := by linarith only [ha', ha'_pq, ha_uv]
  obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hc1_le⟩ :=
    system_S_to_P hu_pos hv_pos hp_pos hq_pos huv_lt huv_cop hpq_cop hS_sq hS_mul
  have hu_lt_c : u < c := by
    have huc : u ^ 2 + v ^ 2 = c := by omega
    have hu_le : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) u
    have hv_pos2 : 0 < v ^ 2 := by positivity
    omega
  exact ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, lt_of_le_of_lt hc1_le hu_lt_c⟩

private lemma no_system_P :
    ∀ c : ℕ, ∀ a d b : ℕ, 0 < a → 0 < d → Nat.Coprime a d →
      a ^ 2 + d ^ 2 = b ^ 2 → 4 * a ^ 2 + d ^ 2 = c ^ 2 → False := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro a d b ha hd had hb hc
    have hbc : b < c := by nlinarith
    by_cases hdeven : 2 ∣ d
    · obtain ⟨e, he⟩ := hdeven
      have he_pos : 0 < e := by omega
      have hc2 : 2 ∣ c := by
        have h2c2 : 2 ∣ c ^ 2 := ⟨2 * a ^ 2 + 2 * e ^ 2, by rw [← hc, he]; ring⟩
        exact Nat.prime_two.dvd_of_dvd_pow h2c2
      obtain ⟨f, hf⟩ := hc2
      have hea : Nat.Coprime e a := by
        rw [he] at had
        exact (Nat.coprime_mul_iff_right.mp had).2.symm
      have hf_eq : e ^ 2 + a ^ 2 = f ^ 2 := by nlinarith
      have hb_eq : 4 * e ^ 2 + a ^ 2 = b ^ 2 := by nlinarith
      exact ih b hbc e a f he_pos ha hea hf_eq hb_eq
    · obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hlt⟩ :=
        system_P_odd_step ha hd had hdeven hb hc
      exact ih c1 hlt a1 d1 b1 ha1 hd1 had1 hb1 hc1

private lemma no_system_S {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) : False := by
  obtain ⟨a, d, b, c, ha, hd, had, hb, hc, _⟩ :=
    system_S_to_P hA hB hC hD hAB_lt hAB hCD hsq hmul
  exact no_system_P c a d b ha hd had hb hc

private lemma no_R_S_T_U {R S T U : ℕ} (hR : 0 < R) (hS : 0 < S) (hT : 0 < T) (hU : 0 < U)
    (hRU : Nat.Coprime R U) (hTS : Nat.Coprime T S)
    (heq1 : T ^ 2 = S ^ 2 + 2 * R * U) (heq2 : R ^ 2 = U ^ 2 + T * S) : False := by
  have hTS_same : T % 2 = S % 2 := by
    have h1 : T ^ 2 % 2 = S ^ 2 % 2 := by
      have h2 : 2 * R * U = 2 * (R * U) := by ring
      rw [heq1, h2]; omega
    rw [sq_mod_two, sq_mod_two] at h1
    exact h1
  have hS_lt_T : S < T := by nlinarith
  have hU_lt_R : U < R := by nlinarith
  set α := (T + S) / 2
  set β := (T - S) / 2
  have hα_pos : 0 < α := by omega
  have hβ_pos : 0 < β := by omega
  have hαβ_cop : Nat.Coprime α β := coprime_half_sum_diff hTS hTS_same hS_lt_T
  have h1 : 2 * α = T + S := by omega
  have h2 : 2 * β = T - S := by omega
  have hS_sq : R ^ 2 + β ^ 2 = α ^ 2 + U ^ 2 := by
    zify [hS_lt_T.le] at h1 h2 heq2 ⊢
    nlinarith
  have hS_mul : R * U = 2 * α * β := by
    zify [hS_lt_T.le] at h1 h2 heq1 ⊢
    nlinarith
  exact no_system_S hR hU hα_pos hβ_pos hU_lt_R hRU hαβ_cop hS_sq hS_mul

private lemma no_sq_eq_two_mul_sq : ∀ x y : ℕ, 0 < x → y ^ 2 = 2 * x ^ 2 → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx heq
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨x ^ 2, heq⟩
    obtain ⟨y', rfl⟩ := hy2
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨y' ^ 2, by linarith⟩
    obtain ⟨x', rfl⟩ := hx2
    have hx'_pos : 0 < x' := by omega
    exact ih x' (by omega) y' hx'_pos (by linarith)

private lemma no_four_odd_coprime_squares_ap {w1 x1 y1 z1 d1 : ℕ} (hd1 : 0 < d1)
    (hw1_pos : 0 < w1) (hwx_cop : Nat.Coprime w1 x1)
    (hw1_odd : w1 % 2 = 1) (hx1_odd : x1 % 2 = 1) (hy1_odd : y1 % 2 = 1) (hz1_odd : z1 % 2 = 1)
    (hx1_eq : x1 ^ 2 = w1 ^ 2 + d1) (hy1_eq : y1 ^ 2 = x1 ^ 2 + d1)
    (hz1_eq : z1 ^ 2 = y1 ^ 2 + d1) : False := by
  have hw1_lt_y1 : w1 < y1 := by nlinarith
  have hx1_lt_z1 : x1 < z1 := by nlinarith
  have hwy_cop : Nat.Coprime w1 y1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpw : p ∣ w1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpy : p ∣ y1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : y1 ^ 2 - w1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpy (by norm_num)) (dvd_pow hpw (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpx2 : p ∣ x1 ^ 2 := by
      rw [hx1_eq]
      exact dvd_add (dvd_pow hpw (by norm_num)) hpd1
    have hpx : p ∣ x1 := hp.dvd_of_dvd_pow hpx2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxz_cop : Nat.Coprime x1 z1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpz : p ∣ z1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : z1 ^ 2 - x1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpz (by norm_num)) (dvd_pow hpx (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpw2 : p ∣ w1 ^ 2 := by
      have hsub : x1 ^ 2 - d1 = w1 ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpx (by norm_num)) hpd1
    have hpw : p ∣ w1 := hp.dvd_of_dvd_pow hpw2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  set A0 := (y1 + w1) / 2
  set B0 := (y1 - w1) / 2
  set P0 := (z1 + x1) / 2
  set Q0 := (z1 - x1) / 2
  have hA0_pos : 0 < A0 := by omega
  have hB0_pos : 0 < B0 := by omega
  have hP0_pos : 0 < P0 := by omega
  have hQ0_pos : 0 < Q0 := by omega
  have hAB0_cop : Nat.Coprime A0 B0 := coprime_half_sum_diff hwy_cop.symm (by omega) hw1_lt_y1
  have hPQ0_cop : Nat.Coprime P0 Q0 := coprime_half_sum_diff hxz_cop.symm (by omega) hx1_lt_z1
  have hA0B0_eq : A0 * B0 = P0 * Q0 := by
    have h1 : 2 * A0 = y1 + w1 := by omega
    have h2 : 2 * B0 = y1 - w1 := by omega
    have h3 : 2 * P0 = z1 + x1 := by omega
    have h4 : 2 * Q0 = z1 - x1 := by omega
    zify [hw1_lt_y1.le, hx1_lt_z1.le] at h1 h2 h3 h4 hx1_eq hy1_eq hz1_eq ⊢
    have h4eq : 4 * ((A0 : ℤ) * (B0 : ℤ)) = 4 * ((P0 : ℤ) * (Q0 : ℤ)) := by
      calc 4 * ((A0 : ℤ) * (B0 : ℤ))
          = (2 * (A0 : ℤ)) * (2 * (B0 : ℤ)) := by ring
        _ = ((y1 : ℤ) + (w1 : ℤ)) * ((y1 : ℤ) - (w1 : ℤ)) := by rw [h1, h2]
        _ = (y1 : ℤ) ^ 2 - (w1 : ℤ) ^ 2 := by ring
        _ = (z1 : ℤ) ^ 2 - (x1 : ℤ) ^ 2 := by linarith only [hx1_eq, hy1_eq, hz1_eq]
        _ = ((z1 : ℤ) + (x1 : ℤ)) * ((z1 : ℤ) - (x1 : ℤ)) := by ring
        _ = (2 * (P0 : ℤ)) * (2 * (Q0 : ℤ)) := by rw [← h3, ← h4]
        _ = 4 * ((P0 : ℤ) * (Q0 : ℤ)) := by ring
    linarith only [h4eq]
  have hsq_rel : ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
    have h1 : 2 * (A0 : ℤ) = (y1 : ℤ) + (w1 : ℤ) := by omega
    have h2 : 2 * (B0 : ℤ) = (y1 : ℤ) - (w1 : ℤ) := by omega
    have h3 : 2 * (P0 : ℤ) = (z1 : ℤ) + (x1 : ℤ) := by omega
    have h4 : 2 * (Q0 : ℤ) = (z1 : ℤ) - (x1 : ℤ) := by omega
    have h5 : (y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2 = 2 * (x1 : ℤ) ^ 2 := by
      have : y1 ^ 2 + w1 ^ 2 = 2 * x1 ^ 2 := by omega
      exact_mod_cast this
    have h4eq : 4 * ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = 4 * ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
      calc 4 * ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2)
          = (2 * (A0 : ℤ)) ^ 2 + (2 * (B0 : ℤ)) ^ 2 := by ring
        _ = ((y1 : ℤ) + (w1 : ℤ)) ^ 2 + ((y1 : ℤ) - (w1 : ℤ)) ^ 2 := by rw [h1, h2]
        _ = 2 * ((y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2) := by ring
        _ = 4 * (x1 : ℤ) ^ 2 := by linarith only [h5]
        _ = (2 * (x1 : ℤ)) ^ 2 := by ring
        _ = (2 * (P0 : ℤ) - 2 * (Q0 : ℤ)) ^ 2 := by rw [h3, h4]; ring
        _ = 4 * ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by ring
    linarith only [h4eq]
  obtain ⟨r, s, t, u, hr, hs, ht, hu, hA0_eq, hB0_eq, hP0_eq, hQ0_eq, _, hru, hst, _⟩ :=
    coprime_mul_eq_mul_pos hA0_pos hB0_pos hP0_pos hQ0_pos hAB0_cop hPQ0_cop hA0B0_eq
  have hmaster : ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
      2 * (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by
    have hA0z : (A0 : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast hA0_eq
    have hB0z : (B0 : ℤ) = (t : ℤ) * (u : ℤ) := by exact_mod_cast hB0_eq
    have hP0z : (P0 : ℤ) = (r : ℤ) * (t : ℤ) := by exact_mod_cast hP0_eq
    have hQ0z : (Q0 : ℤ) = (s : ℤ) * (u : ℤ) := by exact_mod_cast hQ0_eq
    rw [hA0z, hB0z, hP0z, hQ0z] at hsq_rel
    linear_combination -hsq_rel
  have hcop_ru_diff : IsCoprime ((r : ℤ) * (u : ℤ)) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
    have h1 : IsCoprime (r : ℤ) (u : ℤ) := by exact_mod_cast hru.isCoprime
    have hr_diff : IsCoprime (r : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (r : ℤ) (-(u : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (r : ℤ)
    have hu_diff : IsCoprime (u : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (u : ℤ) ((r : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(u : ℤ))
    exact hr_diff.mul_left hu_diff
  have hcop_ts_diff : IsCoprime ((t : ℤ) * (s : ℤ)) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
    have h1 : IsCoprime (t : ℤ) (s : ℤ) := by exact_mod_cast hst.symm.isCoprime
    have ht_diff : IsCoprime (t : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (t : ℤ) (-(s : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (t : ℤ)
    have hs_diff : IsCoprime (s : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (s : ℤ) ((t : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(s : ℤ))
    exact ht_diff.mul_left hs_diff
  have hru_dvd : (r : ℤ) * (u : ℤ) ∣ (t : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
    have h1 : (r : ℤ) * (u : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (s : ℤ) * (t : ℤ), by linarith⟩
    exact hcop_ru_diff.dvd_of_dvd_mul_left h1
  have hts_dvd : (t : ℤ) * (s : ℤ) ∣ (r : ℤ) ^ 2 - (u : ℤ) ^ 2 := by
    have h1 : (t : ℤ) * (s : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (r : ℤ) * (u : ℤ), by linarith⟩
    exact hcop_ts_diff.dvd_of_dvd_mul_right h1
  obtain ⟨k1, hk1⟩ := hru_dvd
  obtain ⟨k2, hk2⟩ := hts_dvd
  have hprod_k : k1 * k2 = 2 := by
    have hrstu : (0 : ℤ) < (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by positivity
    have h1 : (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) =
        2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by
      calc (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ))
          = ((t : ℤ) * (s : ℤ) * k2) * ((r : ℤ) * (u : ℤ) * k1) := by ring
        _ = ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by rw [← hk1, ← hk2]
        _ = 2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by linarith
    exact mul_right_cancel₀ hrstu.ne' h1
  have hk_cases : (k1 = 2 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 2) ∨
      (k1 = -2 ∧ k2 = -1) ∨ (k1 = -1 ∧ k2 = -2) := by
    have hk1_dvd : k1 ∣ 2 := ⟨k2, hprod_k.symm⟩
    have hle : k1.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hk1_dvd)
    have hne0 : k1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod_k; omega
    have hcases : k1 = 1 ∨ k1 = 2 ∨ k1 = -1 ∨ k1 = -2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · right; left; exact ⟨rfl, by omega⟩
    · left; exact ⟨rfl, by omega⟩
    · right; right; right; exact ⟨rfl, by omega⟩
    · right; right; left; exact ⟨rfl, by omega⟩
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_R_S_T_U hr hs ht hu hru hst.symm (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U ht hu hr hs hst.symm hru (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hu ht hs hr hru.symm hst (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hs hr hu ht hst hru.symm (by zify; linarith) (by zify; linarith)

private lemma no_four_squares_ap {w x y z d : ℕ} (hd : 0 < d)
    (hx : x ^ 2 = w ^ 2 + d) (hy : y ^ 2 = x ^ 2 + d) (hz : z ^ 2 = y ^ 2 + d) : False := by
  have hw_pos : 0 < w := by
    by_contra h
    have hw0 : w = 0 := by omega
    subst hw0
    have hx_pos : 0 < x := by nlinarith
    exact no_sq_eq_two_mul_sq x y hx_pos (by linarith)
  set g := Nat.gcd w x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x hw_pos
  obtain ⟨w1, hw1⟩ := Nat.gcd_dvd_left w x
  obtain ⟨x1, hx1⟩ := Nat.gcd_dvd_right w x
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hwx_eq : g ^ 2 * x1 ^ 2 = g ^ 2 * w1 ^ 2 + d := by
    calc g ^ 2 * x1 ^ 2 = (g * x1) ^ 2 := by ring
      _ = x ^ 2 := by rw [← hx1]
      _ = w ^ 2 + d := hx
      _ = (g * w1) ^ 2 + d := by rw [hw1]
      _ = g ^ 2 * w1 ^ 2 + d := by ring
  have hle : w1 ^ 2 ≤ x1 ^ 2 := by nlinarith
  have hd_dvd : g ^ 2 ∣ d := by
    refine ⟨x1 ^ 2 - w1 ^ 2, ?_⟩
    zify [hle] at hwx_eq ⊢
    linarith
  obtain ⟨d1, hd1⟩ := hd_dvd
  have hgy2 : g ^ 2 ∣ y ^ 2 := ⟨x1 ^ 2 + d1, by rw [hy, hx1, hd1]; ring⟩
  have hgy : g ∣ y := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgy2
  obtain ⟨y1, hy1⟩ := hgy
  have hgz2 : g ^ 2 ∣ z ^ 2 := ⟨y1 ^ 2 + d1, by rw [hz, hy1, hd1]; ring⟩
  have hgz : g ∣ z := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgz2
  obtain ⟨z1, hz1⟩ := hgz
  have hd1_pos : 0 < d1 := by nlinarith
  have hx1_eq : x1 ^ 2 = w1 ^ 2 + d1 := by
    have : g ^ 2 * x1 ^ 2 = g ^ 2 * (w1 ^ 2 + d1) := by rw [hwx_eq, hd1]; ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hy1_eq : y1 ^ 2 = x1 ^ 2 + d1 := by
    have : g ^ 2 * y1 ^ 2 = g ^ 2 * (x1 ^ 2 + d1) := by
      calc g ^ 2 * y1 ^ 2 = (g * y1) ^ 2 := by ring
        _ = y ^ 2 := by rw [← hy1]
        _ = x ^ 2 + d := hy
        _ = (g * x1) ^ 2 + g ^ 2 * d1 := by rw [hx1, hd1]
        _ = g ^ 2 * (x1 ^ 2 + d1) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hz1_eq : z1 ^ 2 = y1 ^ 2 + d1 := by
    have : g ^ 2 * z1 ^ 2 = g ^ 2 * (y1 ^ 2 + d1) := by
      calc g ^ 2 * z1 ^ 2 = (g * z1) ^ 2 := by ring
        _ = z ^ 2 := by rw [← hz1]
        _ = y ^ 2 + d := hz
        _ = (g * y1) ^ 2 + g ^ 2 * d1 := by rw [hy1, hd1]
        _ = g ^ 2 * (y1 ^ 2 + d1) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hwx_cop : Nat.Coprime w1 x1 := by
    have hgcd : Nat.gcd (g * w1) (g * x1) = g := by rw [← hw1, ← hx1]
    rw [Nat.gcd_mul_left] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd)
  have hw1_pos : 0 < w1 := by
    by_contra h; have : w1 = 0 := by omega
    rw [this, mul_zero] at hw1; omega
  have hd1_even : d1 % 2 = 0 := by
    by_contra hdodd
    have hwx_odd : w1 % 2 = 1 ∨ x1 % 2 = 1 := by
      by_contra h
      have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
      rw [hwx_cop.gcd_eq_one] at h2g; omega
    rcases hwx_odd with hw_odd | hx_odd
    · have hy_odd : y1 % 2 = 1 := by
        have h1 : y1 ^ 2 % 2 = 1 := by
          have : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hw_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hw_odd
      have h2 := sq_mod_four_of_odd hy_odd
      have h3 : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
      omega
    · have hz_odd : z1 % 2 = 1 := by
        have h1 : z1 ^ 2 % 2 = 1 := by
          have : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hx_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hx_odd
      have h2 := sq_mod_four_of_odd hz_odd
      have h3 : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
      omega
  have hw1_odd : w1 % 2 = 1 := by
    by_contra h
    have hw2 : w1 % 2 = 0 := by omega
    have hx2 : x1 % 2 = 0 := by
      have h1 : x1 ^ 2 % 2 = 0 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw2, hd1_even]
      rwa [sq_mod_two] at h1
    have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
    rw [hwx_cop.gcd_eq_one] at h2g; omega
  have hx1_odd : x1 % 2 = 1 := by
    have h1 : x1 ^ 2 % 2 = 1 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hy1_odd : y1 % 2 = 1 := by
    have h1 : y1 ^ 2 % 2 = 1 := by rw [hy1_eq, Nat.add_mod, sq_mod_two, hx1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hz1_odd : z1 % 2 = 1 := by
    have h1 : z1 ^ 2 % 2 = 1 := by rw [hz1_eq, Nat.add_mod, sq_mod_two, hy1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  exact no_four_odd_coprime_squares_ap hd1_pos hw1_pos hwx_cop
    hw1_odd hx1_odd hy1_odd hz1_odd hx1_eq hy1_eq hz1_eq

/-! ## An integer-valued wrapper for the four-squares theorem -/

/-- An integer square is a natural square (after applying `natAbs` to the root). -/
private lemma sq_nat_of_sq_int {t : ℤ} (ht : ∃ m : ℤ, t = m ^ 2) :
    ∃ n : ℕ, t = (n : ℤ) ^ 2 := by
  obtain ⟨m, rfl⟩ := ht
  exact ⟨m.natAbs, by rw [Int.natCast_natAbs, sq_abs]⟩

/-- Four integer squares in arithmetic progression with positive common
difference cannot exist.  This is an integer-valued wrapper around
`no_four_squares_ap`. -/
private lemma no_four_squares_ap_int {u v w z : ℤ}
    (hu : ∃ m : ℤ, u = m ^ 2) (hv : ∃ m : ℤ, v = m ^ 2)
    (hw : ∃ m : ℤ, w = m ^ 2) (hz : ∃ m : ℤ, z = m ^ 2)
    (huv : 0 < v - u) (h1 : v - u = w - v) (h2 : w - v = z - w) : False := by
  obtain ⟨A, hA⟩ := sq_nat_of_sq_int hu
  obtain ⟨B, hB⟩ := sq_nat_of_sq_int hv
  obtain ⟨C, hC⟩ := sq_nat_of_sq_int hw
  obtain ⟨E, hE⟩ := sq_nat_of_sq_int hz
  let D := (v - u).toNat
  have hD : (D : ℤ) = v - u := by
    dsimp [D]
    exact Int.toNat_of_nonneg (le_of_lt huv)
  have hDpos : 0 < D := by
    have hDz : (0 : ℤ) < (D : ℤ) := by omega
    exact_mod_cast hDz
  have hABz : (B : ℤ) ^ 2 = (A : ℤ) ^ 2 + (D : ℤ) := by
    rw [← hB, ← hA, hD]
    ring
  have hBCz : (C : ℤ) ^ 2 = (B : ℤ) ^ 2 + (D : ℤ) := by
    linarith [hA, hB, hC, hD, h1]
  have hCEz : (E : ℤ) ^ 2 = (C : ℤ) ^ 2 + (D : ℤ) := by
    linarith [hA, hB, hC, hE, hD, h1, h2]
  have hAB : B ^ 2 = A ^ 2 + D := by exact_mod_cast hABz
  have hBC : C ^ 2 = B ^ 2 + D := by exact_mod_cast hBCz
  have hCE : E ^ 2 = C ^ 2 + D := by exact_mod_cast hCEz
  exact no_four_squares_ap (w := A) (x := B) (y := C) (z := E) (d := D)
    hDpos hAB hBC hCE

/-! ## Period-two elimination -/

/-- A 2-periodic integer sequence whose window averages of lengths `1` through
`4` are integer squares is constant.  The proof already uses only lengths
`1`, `2`, and `3`. -/
theorem period2_w4_constant {a : ℕ → ℤ} (per : ∀ n, a (n + 2) = a n)
    (sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ 4 →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) :
    ∀ n, a n = a 0 := by
  have s1_0 : ∑ i ∈ Finset.range 1, a (0 + i) = a 0 := by simp
  have s1_1 : ∑ i ∈ Finset.range 1, a (1 + i) = a 1 := by simp
  have s2 : ∑ i ∈ Finset.range 2, a (0 + i) = a 0 + a 1 := by
    simp [Finset.sum_range_succ]
  have s3_0 : ∑ i ∈ Finset.range 3, a (0 + i) = 2 * a 0 + a 1 := by
    have h2 : a (0 + 2) = a 0 := by simpa using per 0
    simp [Finset.sum_range_succ, h2]
    ring
  have s3_1 : ∑ i ∈ Finset.range 3, a (1 + i) = a 0 + 2 * a 1 := by
    have h2 : a (1 + 1) = a 0 := by simpa using per 0
    have h3 : a (1 + 2) = a 1 := by simpa using per 1
    simp [Finset.sum_range_succ, h2, h3]
    ring
  obtain ⟨m0, hm0⟩ := sqwin 0 1 (by decide) (by decide)
  have hx : a 0 = m0 ^ 2 := by
    rw [s1_0] at hm0
    simpa using hm0
  obtain ⟨m1, hm1⟩ := sqwin 1 1 (by decide) (by decide)
  have hy : a 1 = m1 ^ 2 := by
    rw [s1_1] at hm1
    simpa using hm1
  obtain ⟨c, hc0⟩ := sqwin 0 2 (by decide) (by decide)
  have hxy : a 0 + a 1 = 2 * c ^ 2 := by
    rw [s2] at hc0
    simpa using hc0
  obtain ⟨d, hd0⟩ := sqwin 0 3 (by decide) (by decide)
  have hd : 2 * a 0 + a 1 = 3 * d ^ 2 := by
    rw [s3_0] at hd0
    simpa using hd0
  obtain ⟨e, he0⟩ := sqwin 1 3 (by decide) (by decide)
  have he : a 0 + 2 * a 1 = 3 * e ^ 2 := by
    rw [s3_1] at he0
    simpa using he0
  have hgap1 : 3 * (d ^ 2 - a 0) = a 1 - a 0 := by linarith
  have hgap2 : 3 * (e ^ 2 - d ^ 2) = a 1 - a 0 := by linarith
  have hgap3 : 3 * (a 1 - e ^ 2) = a 1 - a 0 := by linarith
  by_cases h01 : a 0 = a 1
  · have ha1 : a 1 = a 0 := h01.symm
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      cases N with
      | zero => rfl
      | succ N =>
        cases N with
        | zero => exact ha1
        | succ N =>
          rw [per N]
          exact ih N (by omega)
  · exfalso
    rcases lt_or_gt_of_ne h01 with hlt | hgt
    · -- `a 0 < a 1`: the four squares are `a 0, d^2, e^2, a 1`.
      have hpos : 0 < d ^ 2 - a 0 := by linarith
      have h1 : d ^ 2 - a 0 = e ^ 2 - d ^ 2 := by linarith
      have h2 : e ^ 2 - d ^ 2 = a 1 - e ^ 2 := by linarith
      exact no_four_squares_ap_int (u := a 0) (v := d ^ 2) (w := e ^ 2) (z := a 1)
        ⟨m0, hx⟩ ⟨d, rfl⟩ ⟨e, rfl⟩ ⟨m1, hy⟩ hpos h1 h2
    · -- `a 1 < a 0`: the four squares are `a 1, e^2, d^2, a 0`.
      have hpos : 0 < e ^ 2 - a 1 := by linarith
      have h1 : e ^ 2 - a 1 = d ^ 2 - e ^ 2 := by linarith
      have h2 : d ^ 2 - e ^ 2 = a 0 - d ^ 2 := by linarith
      exact no_four_squares_ap_int (u := a 1) (v := e ^ 2) (w := d ^ 2) (z := a 0)
        ⟨m1, hy⟩ ⟨e, rfl⟩ ⟨d, rfl⟩ ⟨m0, hx⟩ hpos h1 h2

/-- No nonconstant 2-periodic integer sequence has all window averages of
lengths `1` through `4` equal to integer squares. -/
theorem no_nonconstant_period2_w4 :
    ¬ ∃ a : ℕ → ℤ, (∀ n, a (n + 2) = a n) ∧
      (∀ n k : ℕ, 1 ≤ k → k ≤ 4 →
        ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) ∧
      ¬ (∀ n, a n = a 0) := by
  rintro ⟨a, per, sqwin, hnc⟩
  exact hnc (period2_w4_constant per sqwin)

end PeriodTwo


/-! ## The SP2 working definitions and plateau lemmas

`Spike`, `SP2`, `WindowSquares`, and `QGood`, followed by the plateau and
adjacent-equality consequences of `SP2` from `scratch/lean_h24_equiv.lean`.
-/


/-- The E6 spike set of the report: positive rationals whose first three
window averages are rational squares. -/
private def Spike (v : ℚ) : Prop :=
  0 < v ∧ IsSquare v ∧ IsSquare ((v + 1) / 2) ∧ IsSquare ((v + 2) / 3)

/-- SP2, exactly as stated in the report: if `v,s` are spike values and
`2 - v*s` is a rational square, then `v = s = 1`. -/
private def SP2 : Prop :=
  ∀ v s : ℚ, Spike v → Spike s → IsSquare (2 - v * s) → v = 1 ∧ s = 1

/-- All window averages of lengths `1, …, K` of `a` are integer squares. -/
private def WindowSquares (K : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
    ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2

/-- A good four-term block over `ℚ`: four entries and all consecutive
averages of lengths `2, 3, 4` are rational squares. -/
private def QGood (a b c d : ℚ) : Prop :=
  IsSquare a ∧ IsSquare b ∧ IsSquare c ∧ IsSquare d ∧
  IsSquare ((a + b) / 2) ∧ IsSquare ((b + c) / 2) ∧
  IsSquare ((c + d) / 2) ∧
  IsSquare ((a + b + c) / 3) ∧ IsSquare ((b + c + d) / 3) ∧
  IsSquare ((a + b + c + d) / 4)

private lemma isSquare_rat_of_int {z : ℤ} (h : ∃ m : ℤ, z = m ^ 2) :
    IsSquare (z : ℚ) := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨(m : ℚ), ?_⟩
  push_cast
  ring

private lemma isSquare_rat_of_window {a : ℕ → ℤ} {n k : ℕ} (hk : 0 < k)
    (h : ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) :
    IsSquare ((∑ i ∈ Finset.range k, (a (n + i) : ℚ)) / (k : ℚ)) := by
  obtain ⟨m, hm⟩ := h
  have hmq : (∑ i ∈ Finset.range k, (a (n + i) : ℚ)) =
      (k : ℚ) * (m : ℚ) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hm
    push_cast at this
    simpa [sq] using this
  refine ⟨(m : ℚ), ?_⟩
  rw [hmq]
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hkq]

private lemma isSquare_entry_of_window {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) : IsSquare (a n : ℚ) := by
  have h := hwin n 1 (by decide) (by decide)
  have h' : ∃ m : ℤ, a n = m ^ 2 := by
    simpa using h
  exact isSquare_rat_of_int h'

private lemma isSquare_pair_of_window {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) : IsSquare (((a n : ℚ) + (a (n + 1) : ℚ)) / 2) := by
  have h := isSquare_rat_of_window (a := a) (n := n) (k := 2) (by decide)
    (hwin n 2 (by decide) (by decide))
  simpa [Finset.sum_range_succ] using h

private lemma isSquare_triple_of_window {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) : IsSquare (((a n : ℚ) + (a (n + 1) : ℚ) + (a (n + 2) : ℚ)) / 3) := by
  have h := isSquare_rat_of_window (a := a) (n := n) (k := 3) (by decide)
    (hwin n 3 (by decide) (by decide))
  simpa [Finset.sum_range_succ] using h

private lemma isSquare_quad_of_window {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) :
    IsSquare (((a n : ℚ) + (a (n + 1) : ℚ) + (a (n + 2) : ℚ) + (a (n + 3) : ℚ)) / 4) := by
  have h := isSquare_rat_of_window (a := a) (n := n) (k := 4) (by decide)
    (hwin n 4 (by decide) (by decide))
  simpa [Finset.sum_range_succ] using h

private lemma qgood_of_windowSquares {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) :
    QGood (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) := by
  refine ⟨isSquare_entry_of_window hwin n,
    isSquare_entry_of_window hwin (n + 1),
    isSquare_entry_of_window hwin (n + 2),
    isSquare_entry_of_window hwin (n + 3),
    isSquare_pair_of_window hwin n,
    isSquare_pair_of_window hwin (n + 1),
    isSquare_pair_of_window hwin (n + 2),
    isSquare_triple_of_window hwin n,
    isSquare_triple_of_window hwin (n + 1),
    isSquare_quad_of_window hwin n⟩

private lemma QGood.mul_sq {lam : ℚ} (hlam : IsSquare lam) {a b c d : ℚ}
    (h : QGood a b c d) :
    QGood (lam * a) (lam * b) (lam * c) (lam * d) := by
  rcases h with ⟨ha, hb, hc, hd, h1, h2, h3, t1, t2, q⟩
  refine ⟨hlam.mul ha, hlam.mul hb, hlam.mul hc, hlam.mul hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (lam * a + lam * b) / 2 = lam * ((a + b) / 2) := by ring
    rw [e]; exact hlam.mul h1
  · have e : (lam * b + lam * c) / 2 = lam * ((b + c) / 2) := by ring
    rw [e]; exact hlam.mul h2
  · have e : (lam * c + lam * d) / 2 = lam * ((c + d) / 2) := by ring
    rw [e]; exact hlam.mul h3
  · have e : (lam * a + lam * b + lam * c) / 3 = lam * ((a + b + c) / 3) := by ring
    rw [e]; exact hlam.mul t1
  · have e : (lam * b + lam * c + lam * d) / 3 = lam * ((b + c + d) / 3) := by ring
    rw [e]; exact hlam.mul t2
  · have e : (lam * a + lam * b + lam * c + lam * d) / 4 =
        lam * ((a + b + c + d) / 4) := by ring
    rw [e]; exact hlam.mul q

private lemma QGood.reverse {a b c d : ℚ} (h : QGood a b c d) :
    QGood d c b a := by
  rcases h with ⟨ha, hb, hc, hd, h1, h2, h3, t1, t2, q⟩
  refine ⟨hd, hc, hb, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (d + c) / 2 = (c + d) / 2 := by ring
    rw [e]; exact h3
  · have e : (c + b) / 2 = (b + c) / 2 := by ring
    rw [e]; exact h2
  · have e : (b + a) / 2 = (a + b) / 2 := by ring
    rw [e]; exact h1
  · have e : (d + c + b) / 3 = (b + c + d) / 3 := by ring
    rw [e]; exact t2
  · have e : (c + b + a) / 3 = (a + b + c) / 3 := by ring
    rw [e]; exact t1
  · have e : (d + c + b + a) / 4 = (a + b + c + d) / 4 := by ring
    rw [e]; exact q

lemma product_normal_form {v x : ℚ}
    (hv : IsSquare v) (hx : IsSquare x)
    (h1v : IsSquare ((v + 1) / 2))
    (hpvx : IsSquare ((v + x) / 2))
    (htvx : IsSquare ((1 + v + x) / 3))
    (hq : IsSquare ((2 + v + x) / 4)) :
    ∃ s : ℚ, Spike s ∧ IsSquare (2 - v * s) ∧ x = (2 - v * s) / s := by
  let C : ℚ := (v + x) / 2
  have hv0 : 0 ≤ v := by
    obtain ⟨r, hr⟩ := hv.exists_sq
    rw [hr]; positivity
  have hx0 : 0 ≤ x := by
    obtain ⟨r, hr⟩ := hx.exists_sq
    rw [hr]; positivity
  have hCpos : 0 < C := by
    have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
    by_contra hnot
    have hCzero : C = 0 := le_antisymm (by linarith) hCnonneg
    have hvzero : v = 0 := by dsimp [C] at hCzero; linarith
    have hbad : IsSquare ((1 : ℚ) / 2) := by
      simpa [hvzero] using h1v
    norm_num [IsSquare] at hbad
  have hCsq : IsSquare C := hpvx
  let s : ℚ := C⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hCpos
  have hs_sq : IsSquare s := hCsq.inv
  have hCne : C ≠ 0 := ne_of_gt hCpos
  refine ⟨s, ⟨hs_pos, hs_sq, ?_, ?_⟩, ?_, ?_⟩
  · have e : (s + 1) / 2 = ((1 + C) / 2) / C := by
      dsimp [s]; field_simp [hCne]
    rw [e]
    apply IsSquare.div
    · have e2 : (1 + C) / 2 = (2 + v + x) / 4 := by dsimp [C]; ring
      rw [e2]; exact hq
    · exact hCsq
  · have e : (s + 2) / 3 = ((1 + v + x) / 3) / C := by
      dsimp [s]; field_simp [hCne]; dsimp [C]; ring
    rw [e]; exact IsSquare.div htvx hCsq
  · have e : 2 - v * s = x / C := by
      dsimp [s]; field_simp [hCne]; dsimp [C]; ring
    rw [e]; exact IsSquare.div hx hCsq
  · dsimp [s]; field_simp [hCne]; dsimp [C]; ring

lemma qgood_plateau_first (hSP2 : SP2) {a b c d : ℚ} (h : QGood a b c d)
    (hab : a = b) (ha : 0 < a) : a = c ∧ a = d := by
  have hlam : IsSquare a⁻¹ := h.1.inv
  have hscale := QGood.mul_sq hlam h
  let v : ℚ := a⁻¹ * c
  let x : ℚ := a⁻¹ * d
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hQ : QGood 1 1 v x := by
    have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha_ne
    have h2 : a⁻¹ * b = 1 := by rw [← hab]; exact inv_mul_cancel₀ ha_ne
    rw [h1, h2] at hscale
    simpa [v, x] using hscale
  rcases hQ with ⟨_, _, hv_sq, hx_sq, _, hpv_sq, hpx_sq, ht1v_sq, htvx_sq, hq_sq⟩
  have hv_pos : 0 < v := by
    have hv0 : 0 ≤ v := by
      obtain ⟨r, hr⟩ := hv_sq.exists_sq
      rw [hr]; positivity
    by_contra hnot
    have hvzero : v = 0 := le_antisymm (by linarith) hv0
    have hbad : IsSquare ((1 : ℚ) / 2) := by
      have := hpv_sq
      rw [hvzero] at this
      simpa using this
    norm_num [IsSquare] at hbad
  have h1v : IsSquare ((v + 1) / 2) := by
    have e : (v + 1) / 2 = (1 + v) / 2 := by ring
    rw [e]; exact hpv_sq
  have h2v : IsSquare ((v + 2) / 3) := by
    have e : (v + 2) / 3 = (1 + 1 + v) / 3 := by ring
    rw [e]; exact ht1v_sq
  have hqv : IsSquare ((2 + v + x) / 4) := by
    have e : (2 + v + x) / 4 = (1 + 1 + v + x) / 4 := by ring
    rw [e]; exact hq_sq
  have hspike_v : Spike v := ⟨hv_pos, hv_sq, h1v, h2v⟩
  obtain ⟨s, hs, htwo, hxform⟩ :=
    product_normal_form hv_sq hx_sq h1v hpx_sq htvx_sq hqv
  obtain ⟨hv1, hs1⟩ := hSP2 v s hspike_v hs htwo
  have hx1 : x = 1 := by
    rw [hxform, hv1, hs1]
    norm_num
  have hc_eq : c = a := by
    have hv1' : a⁻¹ * c = 1 := by simpa [v] using hv1
    have : a⁻¹ * c = a⁻¹ * a := by rw [hv1', inv_mul_cancel₀ ha_ne]
    exact mul_left_cancel₀ (inv_ne_zero ha_ne) this
  have hd_eq : d = a := by
    have hx1' : a⁻¹ * d = 1 := by simpa [x] using hx1
    have : a⁻¹ * d = a⁻¹ * a := by rw [hx1', inv_mul_cancel₀ ha_ne]
    exact mul_left_cancel₀ (inv_ne_zero ha_ne) this
  exact ⟨hc_eq.symm, hd_eq.symm⟩

private lemma qgood_plateau_last (hSP2 : SP2) {a b c d : ℚ} (h : QGood a b c d)
    (hcd : c = d) (hc : 0 < c) : a = c ∧ b = c := by
  have hrev := h.reverse
  have hdpos : 0 < d := by rw [← hcd]; exact hc
  have hres := qgood_plateau_first hSP2 hrev hcd.symm hdpos
  exact ⟨hres.2.symm.trans hcd.symm, hres.1.symm.trans hcd.symm⟩

private lemma plateau_first_of_windowSquares (hSP2 : SP2) {a : ℕ → ℤ}
    (hwin : WindowSquares 4 a) {n : ℕ} (heq : a n = a (n + 1)) (hpos : 0 < a n) :
    a n = a (n + 2) ∧ a n = a (n + 3) := by
  have hgood := qgood_of_windowSquares hwin n
  have h1 : (a n : ℚ) = (a (n + 1) : ℚ) := by exact_mod_cast heq
  have hposq : (0 : ℚ) < (a n : ℚ) := by exact_mod_cast hpos
  have hres := qgood_plateau_first hSP2 hgood h1 hposq
  exact ⟨by exact_mod_cast hres.1, by exact_mod_cast hres.2⟩

private lemma plateau_last_of_windowSquares (hSP2 : SP2) {a : ℕ → ℤ}
    (hwin : WindowSquares 4 a) {n : ℕ} (heq : a (n + 2) = a (n + 3))
    (hpos : 0 < a (n + 2)) :
    a n = a (n + 2) ∧ a (n + 1) = a (n + 2) := by
  have hgood := qgood_of_windowSquares hwin n
  have hcd : (a (n + 2) : ℚ) = (a (n + 3) : ℚ) := by exact_mod_cast heq
  have hposq : (0 : ℚ) < (a (n + 2) : ℚ) := by exact_mod_cast hpos
  have hres := qgood_plateau_last hSP2 hgood hcd hposq
  exact ⟨by exact_mod_cast hres.1, by exact_mod_cast hres.2⟩

private lemma no_sq_eq_two_mul_sq_H : ∀ x y : ℕ, 0 < x → y ^ 2 = 2 * x ^ 2 → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx heq
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨x ^ 2, heq⟩
    obtain ⟨y', rfl⟩ := hy2
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨y' ^ 2, by linarith⟩
    obtain ⟨x', rfl⟩ := hx2
    have hx'_pos : 0 < x' := by omega
    exact ih x' (by omega) y' hx'_pos (by linarith)

private theorem zero_of_sq_twice_sq (x y : ℤ) (h : x ^ 2 = 2 * y ^ 2) : x ^ 2 = 0 := by
  by_cases hy : y = 0
  · simpa [hy] using h
  have habs : ((x.natAbs : ℤ) ^ 2) = 2 * ((y.natAbs : ℤ) ^ 2) := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  exact (no_sq_eq_two_mul_sq_H y.natAbs x.natAbs (Int.natAbs_pos.mpr hy)
    (by exact_mod_cast habs)).elim

private lemma window_two {a : ℕ → ℤ} (hwin : WindowSquares 4 a) (n : ℕ) :
    ∃ m : ℤ, a n + a (n + 1) = 2 * m ^ 2 := by
  have h := hwin n 2 (by decide) (by decide)
  simpa [Finset.sum_range_succ] using h

private lemma entry_sq {a : ℕ → ℤ} (hwin : WindowSquares 4 a) (n : ℕ) :
    ∃ m : ℤ, a n = m ^ 2 := by
  have h := hwin n 1 (by decide) (by decide)
  simpa using h

private lemma entry_nonneg {a : ℕ → ℤ} (hwin : WindowSquares 4 a) (n : ℕ) :
    0 ≤ a n := by
  obtain ⟨m, hm⟩ := entry_sq hwin n
  rw [hm]
  positivity

private lemma sq_eq_zero_of_int {x y : ℤ} (h : x ^ 2 = 2 * y ^ 2) : x = 0 := by
  exact sq_eq_zero_iff.mp (zero_of_sq_twice_sq x y h)

/-- Under SP2, an infinite `W_4` sequence with an adjacent equal pair is
constant.  This is Claim 2.2 of the report. -/
lemma constant_of_adjacent_equal (hSP2 : SP2) {a : ℕ → ℤ}
    (hwin : WindowSquares 4 a) {s : ℕ} (hs : a s = a (s + 1)) :
    ∀ n, a n = a 0 := by
  have all_eq_s : ∀ n, a n = a s := by
    by_cases hA0 : a s = 0
    · have right0 : ∀ i, a (s + i) = 0 := by
        intro i
        induction i with
        | zero => simpa using hA0
        | succ i ih =>
          obtain ⟨m, hm⟩ := window_two hwin (s + i)
          rw [ih, zero_add] at hm
          obtain ⟨b, hb⟩ := entry_sq hwin (s + i + 1)
          have hbm : b ^ 2 = 2 * m ^ 2 := by
            rw [← hb]
            exact hm
          have hb0 : b = 0 := sq_eq_zero_of_int hbm
          have hzero : a (s + i + 1) = 0 := by
            rw [hb, hb0]
            norm_num
          simpa [Nat.add_assoc] using hzero
      have left0 : ∀ i, i ≤ s → a (s - i) = 0 := by
        intro i
        induction i with
        | zero => intro _; simpa using hA0
        | succ i ih =>
          intro hi
          have hi' : i ≤ s := by omega
          have hnext : a (s - i) = 0 := ih hi'
          have hn : s - (i + 1) + 1 = s - i := by omega
          obtain ⟨m, hm⟩ := window_two hwin (s - (i + 1))
          rw [hn, hnext] at hm
          have hm' : a (s - (i + 1)) = 2 * m ^ 2 := by simpa using hm
          obtain ⟨b, hb⟩ := entry_sq hwin (s - (i + 1))
          have hbm : b ^ 2 = 2 * m ^ 2 := by
            rw [← hb]
            exact hm'
          have hb0 : b = 0 := sq_eq_zero_of_int hbm
          have hzero : a (s - (i + 1)) = 0 := by
            rw [hb, hb0]
            norm_num
          exact hzero
      have allzero : ∀ n, a n = 0 := by
        intro n
        by_cases hns : n ≤ s
        · have h := left0 (s - n) (by omega)
          have he : s - (s - n) = n := by omega
          simpa [he] using h
        · have h := right0 (n - s)
          have he : s + (n - s) = n := by omega
          simpa [he] using h
      intro n
      rw [allzero n, hA0]
    · have hApos : 0 < a s := by
        exact lt_of_le_of_ne (entry_nonneg hwin s) (Ne.symm hA0)
      have hblock := plateau_first_of_windowSquares hSP2 hwin hs hApos
      have hA1 : a (s + 1) = a s := hs.symm
      have hA2 : a (s + 2) = a s := hblock.1.symm
      have hA3 : a (s + 3) = a s := hblock.2.symm
      have right : ∀ i, a (s + i) = a s := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          rcases i with _ | _ | _ | _ | i
          · simp
          · simpa using hA1
          · simpa using hA2
          · simpa using hA3
          · have hgood := qgood_of_windowSquares hwin (s + i + 1)
            have h1 : a (s + i + 1) = a s := ih (i + 1) (by omega)
            have h2 : a (s + i + 2) = a s := ih (i + 2) (by omega)
            have heq : (a (s + i + 1) : ℚ) = (a (s + i + 2) : ℚ) := by
              rw [h1, h2]
            have hpos : (0 : ℚ) < (a (s + i + 1) : ℚ) := by
              rw [h1]
              exact_mod_cast hApos
            have hres := qgood_plateau_first hSP2 hgood heq hpos
            have hq : (a (s + i + 1) : ℚ) = (a (s + i + 4) : ℚ) := hres.2
            have hz : a (s + i + 1) = a (s + i + 4) := by exact_mod_cast hq
            have hz2 : a (s + i + 4) = a s := hz.symm.trans h1
            have hidx : s + (i + 4) = s + i + 4 := by omega
            simpa [hidx] using hz2
      have left : ∀ i, i ≤ s → a (s - i) = a s := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          intro hi
          rcases i with _ | _ | _ | i
          · simp
          · have h2 : s - 1 + 2 = s + 1 := by omega
            have h3 : s - 1 + 3 = s + 2 := by omega
            have heq : a (s - 1 + 2) = a (s - 1 + 3) := by
              rw [h2, h3, hA1, hA2]
            have hpos : 0 < a (s - 1 + 2) := by
              rw [h2, hA1]
              exact hApos
            have hres := plateau_last_of_windowSquares hSP2 hwin heq hpos
            have hz : a (s - 1) = a s := by
              rw [hres.1, h2, hA1]
            simpa using hz
          · have h2 : s - 2 + 2 = s := by omega
            have h3 : s - 2 + 3 = s + 1 := by omega
            have heq : a (s - 2 + 2) = a (s - 2 + 3) := by
              rw [h2, h3]
              exact hs
            have hpos : 0 < a (s - 2 + 2) := by
              rw [h2]
              exact hApos
            have hres := plateau_last_of_windowSquares hSP2 hwin heq hpos
            have hz : a (s - 2) = a s := by
              rw [hres.1, h2]
            simpa using hz
          · have h2 : s - (i + 3) + 2 = s - (i + 1) := by omega
            have h3 : s - (i + 3) + 3 = s - i := by omega
            have h1i : a (s - (i + 1)) = a s :=
              ih (i + 1) (by omega) (by omega)
            have hi' : a (s - i) = a s := ih i (by omega) (by omega)
            have heq : a (s - (i + 3) + 2) = a (s - (i + 3) + 3) := by
              rw [h2, h3, h1i, hi']
            have hpos : 0 < a (s - (i + 3) + 2) := by
              rw [h2, h1i]
              exact hApos
            have hres := plateau_last_of_windowSquares hSP2 hwin heq hpos
            have hz : a (s - (i + 3)) = a s := by
              rw [hres.1, h2, h1i]
            simpa using hz
      intro n
      by_cases hns : n ≤ s
      · have h := left (s - n) (by omega)
        have he : s - (s - n) = n := by omega
        simpa [he] using h
      · have h := right (n - s)
        have he : s + (n - s) = n := by omega
        simpa [he] using h
  intro n
  exact (all_eq_s n).trans (all_eq_s 0).symm


/-! ## Basic rational window vocabulary and denominator clearing

Ported from `scratch/lean_p4_bridge.lean`; only the definitions and lemmas used
by the five-block bridge are included.
-/


/-- All window averages of lengths `1, ..., K` of a rational sequence are
rational squares. -/
private def WindowSq (K : ℕ) (a : ℕ → ℚ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℚ,
    ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2

/-- A rational sequence is periodic with some positive period. -/
private def Periodic (a : ℕ → ℚ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n, a (n + p) = a n

/-- A rational sequence is constant. -/
private def Const (a : ℕ → ℚ) : Prop := ∀ n, a n = a 0

/-- Adjacent entries are distinct. -/
private def NoAdj (a : ℕ → ℚ) : Prop := ∀ n, a n ≠ a (n + 1)

/-- A periodic `W_4` word over `ℚ` with positive entries. -/
private def W4Rat (a : ℕ → ℚ) : Prop :=
  Periodic a ∧ (∀ n, 0 < a n) ∧ WindowSq 4 a

/-- A good four-term rational block: four positive entries and all ten
consecutive interval means of lengths `1, ..., 4` are rational squares. -/
private def GoodBlock (A B C D : ℚ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
    IsSquare A ∧ IsSquare B ∧ IsSquare C ∧ IsSquare D ∧
    IsSquare ((A + B) / 2) ∧ IsSquare ((B + C) / 2) ∧
      IsSquare ((C + D) / 2) ∧
      IsSquare ((A + B + C) / 3) ∧ IsSquare ((B + C + D) / 3) ∧
        IsSquare ((A + B + C + D) / 4)

/-- Four rationals are pairwise distinct. -/
private def AllDistinct4 (A B C D : ℚ) : Prop :=
  A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D

lemma periodic_add_mul {α : Type*} [AddMonoid α] {f : ℕ → α} {p : ℕ}
    (hper : ∀ n, f (n + p) = f n) (n t : ℕ) : f (n + t * p) = f n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : n + (t + 1) * p = (n + t * p) + p := by ring
    rw [h, hper, ih]

lemma periodic_mod {α : Type*} [AddMonoid α] {f : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (n : ℕ) : f (n % p) = f n := by
  have hm : n % p + (n / p) * p = n := by
    rw [mul_comm]
    exact Nat.mod_add_div n p
  have h := periodic_add_mul hper (n % p) (n / p)
  rw [hm] at h
  exact h.symm

lemma periodic_of_mod_eq {α : Type*} [AddMonoid α] {f : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) {u v : ℕ} (h : u % p = v % p) : f u = f v := by
  rw [← periodic_mod hp hper u, ← periodic_mod hp hper v, h]

lemma mod_add_period (n p : ℕ) (hp : 0 < p) : (n + p) % p = n % p := by
  rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]


/-! ## Clearing denominators: rational `W_4` words scale to integral ones -/

/-- If `q.den` divides `D`, then `D*q` is an integer. -/
lemma rat_eq_int_mul_of_den_dvd {q : ℚ} {D : ℕ} (h : q.den ∣ D) :
    ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(t : ℤ) * q.num, ?_⟩
  have hDpos : (D : ℚ) = (q.den : ℚ) * (t : ℚ) := by
    rw [ht]
    push_cast
    ring
  have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  calc
    (((t : ℤ) * q.num : ℤ) : ℚ) = (t : ℚ) * (q.num : ℚ) := by push_cast; ring
    _ = (t : ℚ) * (q * (q.den : ℚ)) := by rw [hq]
    _ = ((q.den : ℚ) * (t : ℚ)) * q := by ring
    _ = (D : ℚ) * q := by rw [hDpos]

/-- A positive rational periodic `W_4` word can be scaled by a positive integer
square to a periodic integer word whose window sums are integer squares. -/
lemma exists_integer_form (a : ℕ → ℚ) (p : ℕ) (hp : 0 < p)
    (hper : ∀ n, a (n + p) = a n) (hwin : WindowSq 4 a) :
    ∃ D : ℕ, 0 < D ∧ ∃ b : ℕ → ℤ,
      (∀ n, (b n : ℚ) = (D : ℚ) ^ 2 * a n) ∧
        (∀ n, b (n + p) = b n) ∧
          (∀ n k : ℕ, 1 ≤ k → k ≤ 4 → ∃ m : ℤ,
            ∑ i ∈ Finset.range k, b (n + i) = k * m ^ 2) := by
  classical
  let root : ℕ → ℕ → ℚ := fun n k =>
    if h : 1 ≤ k ∧ k ≤ 4 then Classical.choose (hwin n k h.1 h.2) else 0
  have root_spec : ∀ n k : ℕ, 1 ≤ k → k ≤ 4 →
      ∑ i ∈ Finset.range k, a (n + i) = k * (root n k) ^ 2 := by
    intro n k hk1 hk4
    have h : 1 ≤ k ∧ k ≤ 4 := ⟨hk1, hk4⟩
    have hroot : root n k = Classical.choose (hwin n k hk1 hk4) := by
      dsimp [root]
      rw [dif_pos h]
    rw [hroot]
    exact Classical.choose_spec (hwin n k hk1 hk4)
  let D : ℕ := ∏ x ∈ (Finset.range p) ×ˢ (Finset.Icc 1 4), (root x.1 x.2).den
  have hDpos : 0 < D := by
    dsimp [D]
    apply Finset.prod_pos
    intro x hx
    exact Rat.den_pos _
  have hden : ∀ n k : ℕ, n < p → 1 ≤ k → k ≤ 4 → (root n k).den ∣ D := by
    intro n k hn hk1 hk4
    have hmem : (n, k) ∈ (Finset.range p) ×ˢ (Finset.Icc 1 4) := by
      simp [hn, hk1, hk4]
    have := Finset.dvd_prod_of_mem
      (fun x : ℕ × ℕ => (root x.1 x.2).den) hmem
    simpa [D] using this
  let z : ℕ → ℕ → ℤ := fun n k =>
    if h : n < p ∧ 1 ≤ k ∧ k ≤ 4 then
      Classical.choose (rat_eq_int_mul_of_den_dvd (hden n k h.1 h.2.1 h.2.2))
    else 0
  have z_spec : ∀ n k : ℕ, n < p → 1 ≤ k → k ≤ 4 →
      (z n k : ℚ) = (D : ℚ) * root n k := by
    intro n k hn hk1 hk4
    have h : n < p ∧ 1 ≤ k ∧ k ≤ 4 := ⟨hn, hk1, hk4⟩
    have hz : z n k =
        Classical.choose (rat_eq_int_mul_of_den_dvd (hden n k hn hk1 hk4)) := by
      dsimp [z]
      rw [dif_pos h]
    rw [hz]
    exact Classical.choose_spec (rat_eq_int_mul_of_den_dvd (hden n k hn hk1 hk4))
  let b : ℕ → ℤ := fun n => (z (n % p) 1) ^ 2
  refine ⟨D, hDpos, b, ?_, ?_, ?_⟩
  · intro n
    have hn : n % p < p := Nat.mod_lt n hp
    have hz := z_spec (n % p) 1 hn (by decide) (by decide)
    have hr := root_spec (n % p) 1 (by decide) (by decide)
    have hsum1 : a (n % p) = (root (n % p) 1) ^ 2 := by
      simpa using hr
    have hbval : (b n : ℚ) = (D : ℚ) ^ 2 * a (n % p) := by
      dsimp [b]
      rw [Int.cast_pow, hz, mul_pow, ← hsum1]
    rw [hbval, ← periodic_mod hp hper n]
  · intro n
    dsimp [b]
    rw [mod_add_period n p hp]
  · intro n k hk1 hk4
    let s := n % p
    have hs : s < p := Nat.mod_lt n hp
    have hz := z_spec s k hs hk1 hk4
    have hr := root_spec s k hk1 hk4
    have hsum_a : ∑ i ∈ Finset.range k, a (n + i) =
        ∑ i ∈ Finset.range k, a (s + i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hni : n + i = (s + i) + (n / p) * p := by
        have hdiv : n = s + (n / p) * p := by
          have hm : s + (n / p) * p = n := by
            rw [mul_comm]
            exact Nat.mod_add_div n p
          exact hm.symm
        calc
          n + i = (s + (n / p) * p) + i := congrArg (fun x => x + i) hdiv
          _ = (s + i) + (n / p) * p := by ring
      rw [hni]
      exact periodic_add_mul (p := p) hper (s + i) (n / p)
    have hQ : ((∑ i ∈ Finset.range k, b (n + i) : ℤ) : ℚ) =
        ((k * (z s k) ^ 2 : ℤ) : ℚ) := by
      rw [Int.cast_sum]
      calc
        ∑ i ∈ Finset.range k, (b (n + i) : ℚ)
            = ∑ i ∈ Finset.range k, (D : ℚ) ^ 2 * a (n + i) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hb := (show ∀ n, (b n : ℚ) = (D : ℚ) ^ 2 * a n from by
                intro m
                have hm : m % p < p := Nat.mod_lt m hp
                have hz2 := z_spec (m % p) 1 hm (by decide) (by decide)
                have hr2 := root_spec (m % p) 1 (by decide) (by decide)
                have hsum1 : a (m % p) = (root (m % p) 1) ^ 2 := by
                  simpa using hr2
                have hbval : (b m : ℚ) = (D : ℚ) ^ 2 * a (m % p) := by
                  dsimp [b]
                  rw [Int.cast_pow, hz2, mul_pow, ← hsum1]
                rw [hbval, ← periodic_mod hp hper m]) (n + i)
              exact hb
        _ = (D : ℚ) ^ 2 * ∑ i ∈ Finset.range k, a (n + i) := by
              rw [Finset.mul_sum]
        _ = (D : ℚ) ^ 2 * ∑ i ∈ Finset.range k, a (s + i) := by rw [hsum_a]
        _ = (D : ℚ) ^ 2 * (k * (root s k) ^ 2) := by rw [hr]
        _ = (D : ℚ) ^ 2 * (k * ((z s k : ℚ) / (D : ℚ)) ^ 2) := by
              have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
              have hroot : root s k = (z s k : ℚ) / (D : ℚ) := by
                rw [hz]
                field_simp [hD]
              rw [hroot]
        _ = (k : ℚ) * (z s k : ℚ) ^ 2 := by
              have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
              field_simp [hD]
        _ = ((k * (z s k) ^ 2 : ℤ) : ℚ) := by push_cast; ring
    have hZ : (∑ i ∈ Finset.range k, b (n + i)) = k * (z s k) ^ 2 := by
      exact_mod_cast hQ
    exact ⟨z s k, hZ⟩

/-! ## Window-square consequences for rational sequences -/

lemma isSquare_entry_of_windowSq {a : ℕ → ℚ} (hwin : WindowSq 4 a) (n : ℕ) :
    IsSquare (a n) := by
  obtain ⟨m, hm⟩ := hwin n 1 (by decide) (by decide)
  rw [isSquare_iff_exists_sq]
  exact ⟨m, by simpa using hm⟩

lemma isSquare_pair_of_windowSq {a : ℕ → ℚ} (hwin : WindowSq 4 a) (n : ℕ) :
    IsSquare ((a n + a (n + 1)) / 2) := by
  obtain ⟨m, hm⟩ := hwin n 2 (by decide) (by decide)
  have h2 : a n + a (n + 1) = 2 * m ^ 2 := by
    simpa [Finset.sum_range_succ] using hm
  rw [isSquare_iff_exists_sq]
  exact ⟨m, by rw [h2]; ring⟩

lemma isSquare_triple_of_windowSq {a : ℕ → ℚ} (hwin : WindowSq 4 a) (n : ℕ) :
    IsSquare ((a n + a (n + 1) + a (n + 2)) / 3) := by
  obtain ⟨m, hm⟩ := hwin n 3 (by decide) (by decide)
  have h3 : a n + a (n + 1) + a (n + 2) = 3 * m ^ 2 := by
    simpa [Finset.sum_range_succ] using hm
  rw [isSquare_iff_exists_sq]
  exact ⟨m, by rw [h3]; ring⟩

lemma isSquare_four_of_windowSq {a : ℕ → ℚ} (hwin : WindowSq 4 a) (n : ℕ) :
    IsSquare ((a n + a (n + 1) + a (n + 2) + a (n + 3)) / 4) := by
  obtain ⟨m, hm⟩ := hwin n 4 (by decide) (by decide)
  have h4 : a n + a (n + 1) + a (n + 2) + a (n + 3) = 4 * m ^ 2 := by
    simpa [Finset.sum_range_succ] using hm
  rw [isSquare_iff_exists_sq]
  exact ⟨m, by rw [h4]; ring⟩

lemma goodBlock_of_W4 {a : ℕ → ℚ} (hW : W4Rat a) (n : ℕ) :
    GoodBlock (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) := by
  rcases hW with ⟨hper, hpos, hwin⟩
  refine ⟨hpos n, hpos (n + 1), hpos (n + 2), hpos (n + 3),
    isSquare_entry_of_windowSq hwin n,
    isSquare_entry_of_windowSq hwin (n + 1),
    isSquare_entry_of_windowSq hwin (n + 2),
    isSquare_entry_of_windowSq hwin (n + 3),
    isSquare_pair_of_windowSq hwin n,
    isSquare_pair_of_windowSq hwin (n + 1),
    isSquare_pair_of_windowSq hwin (n + 2),
    isSquare_triple_of_windowSq hwin n,
    isSquare_triple_of_windowSq hwin (n + 1),
    isSquare_four_of_windowSq hwin n⟩

/-! ## Periodic windows: reduction to a finite period -/

lemma windowSq_of_period {b : ℕ → ℚ} {q : ℕ} (hq : 0 < q)
    (hper : ∀ n, b (n + q) = b n)
    (h : ∀ r < q, ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∃ m : ℚ,
      ∑ i ∈ Finset.range k, b (r + i) = k * m ^ 2) :
    WindowSq 4 b := by
  intro n k hk1 hk4
  let r := n % q
  have hr : r < q := Nat.mod_lt n hq
  have hsum : ∑ i ∈ Finset.range k, b (n + i) =
      ∑ i ∈ Finset.range k, b (r + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply periodic_of_mod_eq hq hper
    dsimp [r]
    rw [Nat.add_mod n i q, Nat.add_mod (n % q) i q, Nat.mod_mod]
  rw [hsum]
  exact h r hr k hk1 hk4

/-! ## The alternating word and rational period-two elimination -/

/-- The `2`-periodic word with values `A, B`. -/
private def altWord (A B : ℚ) : ℕ → ℚ := fun n => if n % 2 = 0 then A else B

lemma altWord_period (A B : ℚ) (n : ℕ) :
    altWord A B (n + 2) = altWord A B n := by
  dsimp [altWord]
  have h : (n + 2) % 2 = n % 2 := by
    rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
  rw [h]

lemma altWord_zero (A B : ℚ) : altWord A B 0 = A := by simp [altWord]

lemma altWord_one (A B : ℚ) : altWord A B 1 = B := by norm_num [altWord]

lemma altWord_W4_of_two_step {a : ℕ → ℚ} (hW : W4Rat a) {n : ℕ}
    (h0 : a n = a (n + 2)) (h1 : a (n + 1) = a (n + 3)) :
    W4Rat (altWord (a n) (a (n + 1))) := by
  rcases hW with ⟨hper, hpos, hwin⟩
  refine ⟨⟨2, by norm_num, altWord_period _ _⟩, ?_, ?_⟩
  · intro i
    dsimp [altWord]
    split
    · exact hpos n
    · exact hpos (n + 1)
  · apply windowSq_of_period (q := 2) (by norm_num) (altWord_period _ _)
    intro r hr k hk1 hk4
    interval_cases r <;> interval_cases k
    · obtain ⟨m, hm⟩ := hwin n 1 hk1 hk4
      exact ⟨m, by simpa [altWord] using hm⟩
    · obtain ⟨m, hm⟩ := hwin n 2 hk1 hk4
      exact ⟨m, by simpa [altWord, Finset.sum_range_succ] using hm⟩
    · obtain ⟨m, hm⟩ := hwin n 3 hk1 hk4
      exact ⟨m, by simpa [altWord, Finset.sum_range_succ, h0.symm] using hm⟩
    · obtain ⟨m, hm⟩ := hwin n 4 hk1 hk4
      exact ⟨m, by
        simpa [altWord, Finset.sum_range_succ, h0.symm, h1.symm, add_assoc, add_comm,
          add_left_comm] using hm⟩
    · obtain ⟨m, hm⟩ := hwin (n + 1) 1 hk1 hk4
      exact ⟨m, by simpa [altWord] using hm⟩
    · obtain ⟨m, hm⟩ := hwin (n + 1) 2 hk1 hk4
      exact ⟨m, by
        simpa [altWord, Finset.sum_range_succ, h0.symm, add_assoc, add_comm,
          add_left_comm] using hm⟩
    · obtain ⟨m, hm⟩ := hwin (n + 1) 3 hk1 hk4
      exact ⟨m, by
        simpa [altWord, Finset.sum_range_succ, h0.symm, h1.symm, add_assoc, add_comm,
          add_left_comm] using hm⟩
    · obtain ⟨m, hm⟩ := hwin n 4 hk1 hk4
      exact ⟨m, by
        simpa [altWord, Finset.sum_range_succ, h0.symm, h1.symm, add_assoc, add_comm,
          add_left_comm] using hm⟩

lemma rational_period2_constant {b : ℕ → ℚ} (hper : ∀ n, b (n + 2) = b n)
    (hwin : WindowSq 4 b) : Const b := by
  obtain ⟨D, hDpos, c, hcval, hcper, hcwin⟩ :=
    exists_integer_form b 2 (by norm_num) hper hwin
  have hD : (D : ℚ) ^ 2 ≠ 0 := by
    have : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    positivity
  have hcconst : ∀ n : ℕ, c n = c 0 :=
    PeriodTwo.period2_w4_constant hcper hcwin
  intro n
  have hcast : (c n : ℚ) = (c 0 : ℚ) := by exact_mod_cast hcconst n
  rw [hcval n, hcval 0] at hcast
  exact mul_left_cancel₀ hD hcast


/-- A local `L`/`R` pair in a rational `W_4` sequence produces a `2`-periodic
`W_4` word.  Unlike `altWord_W4_of_two_step`, no periodicity of the original
sequence is needed. -/
private lemma altWord_W4_of_windowSq {a : ℕ → ℚ} (hwin : WindowSq 4 a)
    (hpos : ∀ n, 0 < a n) {n : ℕ}
    (h0 : a n = a (n + 2)) (h1 : a (n + 1) = a (n + 3)) :
    W4Rat (altWord (a n) (a (n + 1))) := by
  refine ⟨⟨2, by norm_num, altWord_period _ _⟩, ?_, ?_⟩
  · intro i
    dsimp [altWord]
    split
    · exact hpos n
    · exact hpos (n + 1)
  · apply windowSq_of_period (q := 2) (by norm_num) (altWord_period _ _)
    intro r hr k hk1 hk4
    interval_cases r <;> interval_cases k
    · obtain ⟨m, hm⟩ := hwin n 1 hk1 hk4
      exact ⟨m, by simpa [altWord] using hm⟩
    · obtain ⟨m, hm⟩ := hwin n 2 hk1 hk4
      exact ⟨m, by simpa [altWord, Finset.sum_range_succ] using hm⟩
    · obtain ⟨m, hm⟩ := hwin n 3 hk1 hk4
      exact ⟨m, by simpa [altWord, Finset.sum_range_succ, h0.symm] using hm⟩
    · obtain ⟨m, hm⟩ := hwin n 4 hk1 hk4
      exact ⟨m, by
        simpa [altWord, Finset.sum_range_succ, h0.symm, h1.symm, add_assoc, add_comm,
          add_left_comm] using hm⟩
    · obtain ⟨m, hm⟩ := hwin (n + 1) 1 hk1 hk4
      exact ⟨m, by simpa [altWord] using hm⟩
    · obtain ⟨m, hm⟩ := hwin (n + 1) 2 hk1 hk4
      exact ⟨m, by
        simpa [altWord, Finset.sum_range_succ, h0.symm, add_assoc, add_comm,
          add_left_comm] using hm⟩
    · obtain ⟨m, hm⟩ := hwin (n + 1) 3 hk1 hk4
      exact ⟨m, by
        simpa [altWord, Finset.sum_range_succ, h0.symm, h1.symm, add_assoc, add_comm,
          add_left_comm] using hm⟩
    · obtain ⟨m, hm⟩ := hwin n 4 hk1 hk4
      exact ⟨m, by
        simpa [altWord, Finset.sum_range_succ, h0.symm, h1.symm, add_assoc, add_comm,
          add_left_comm] using hm⟩




/-! ## Rational window types and the `L`/`R` period-two exclusion

Ported from `scratch/lean_nfdseq_h1.lean`.
-/


/-! ## Rational window types -/

/-- `L`: the first and third entries of the window agree. -/
private def IsTypeLQ (a : ℕ → ℚ) (n : ℕ) : Prop := a n = a (n + 2)

/-- `R`: the second and fourth entries of the window agree. -/
private def IsTypeRQ (a : ℕ → ℚ) (n : ℕ) : Prop := a (n + 1) = a (n + 3)

/-- `S`: the first and fourth entries of the window agree. -/
private def IsTypeSQ (a : ℕ → ℚ) (n : ℕ) : Prop := a n = a (n + 3)

/-- Every window has one of the three non-adjacent equalities. -/
private def HasWindowTypeQ (a : ℕ → ℚ) (n : ℕ) : Prop :=
  IsTypeLQ a n ∨ IsTypeRQ a n ∨ IsTypeSQ a n

/-- If a no-adjacent window is not all-distinct, it has type `L`, `R`, or `S`. -/
lemma hasWindowType_of_not_allDistinct_rat {a : ℕ → ℚ} (hno : NoAdj a) {n : ℕ}
    (hnd : ¬ AllDistinct4 (a n) (a (n + 1)) (a (n + 2)) (a (n + 3))) :
    HasWindowTypeQ a n := by
  by_cases hL : IsTypeLQ a n
  · exact Or.inl hL
  by_cases hR : IsTypeRQ a n
  · exact Or.inr (Or.inl hR)
  by_cases hS : IsTypeSQ a n
  · exact Or.inr (Or.inr hS)
  exfalso
  apply hnd
  exact ⟨hno n, hL, hS, hno (n + 1), hR, hno (n + 2)⟩

/-- A window cannot be both `L` and `R`: period-two elimination. -/
lemma not_LR_rat {a : ℕ → ℚ} (hW : W4Rat a) (hno : NoAdj a) (n : ℕ) :
    ¬ (IsTypeLQ a n ∧ IsTypeRQ a n) := by
  rintro ⟨hL, hR⟩
  let A : ℚ := a n
  let B : ℚ := a (n + 1)
  have hWalt : W4Rat (altWord A B) := altWord_W4_of_two_step hW hL hR
  have hconst := rational_period2_constant (altWord_period A B) hWalt.2.2
  have hBA : B = A := by
    have h := hconst 1
    simpa [altWord] using h
  have hq : a (n + 1) = a n := by
    simpa [A, B] using hBA
  exact hno n hq.symm


/-- If a rational `W_4` window is simultaneously of type `L` and type `R`, the
alternating word is constant, contradicting no-adjacency.  This variant needs
only the local window data, not periodicity of the original sequence. -/
private lemma not_LR_of_windowSq {a : ℕ → ℚ} (hwin : WindowSq 4 a)
    (hpos : ∀ n, 0 < a n) (hno : NoAdj a) (n : ℕ) :
    ¬ (IsTypeLQ a n ∧ IsTypeRQ a n) := by
  rintro ⟨hL, hR⟩
  let A : ℚ := a n
  let B : ℚ := a (n + 1)
  have hWalt : W4Rat (altWord A B) := altWord_W4_of_windowSq hwin hpos hL hR
  have hconst := rational_period2_constant (altWord_period A B) hWalt.2.2
  have hBA : B = A := by
    have h := hconst 1
    simpa [altWord] using h
  have hq : a (n + 1) = a n := by simpa [A, B] using hBA
  exact hno n hq.symm



/-! ## Integer windows

Ported from `scratch/lean_nfdesc_reduction.lean`.
-/


/-- Four integers are pairwise distinct. -/
private def AllDistinct4Z (A B C D : ℤ) : Prop :=
  A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D

/-- An integer square is a rational square. -/
lemma isSquare_rat_of_int_sq {z : ℤ} (h : ∃ m : ℤ, z = m ^ 2) :
    IsSquare (z : ℚ) := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨(m : ℚ), ?_⟩
  push_cast
  ring

/-- An integer-square window sum gives a rational square for the average. -/
lemma isSquare_rat_of_window_int {a : ℕ → ℤ} {n k : ℕ} (hk : 0 < k)
    (h : ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) :
    IsSquare ((∑ i ∈ Finset.range k, (a (n + i) : ℚ)) / (k : ℚ)) := by
  obtain ⟨m, hm⟩ := h
  have hmq : (∑ i ∈ Finset.range k, (a (n + i) : ℚ)) =
      (k : ℚ) * (m : ℚ) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hm
    push_cast at this
    simpa [sq] using this
  refine ⟨(m : ℚ), ?_⟩
  rw [hmq]
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hkq]

lemma isSquare_entry_int_of_window {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) : IsSquare ((a n : ℚ)) := by
  have h := isSquare_rat_of_window_int (a := a) (n := n) (k := 1) (by decide)
    (hwin n 1 (by decide) (by decide))
  simpa using h

lemma isSquare_pair_int_of_window {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) : IsSquare (((a n : ℚ) + (a (n + 1) : ℚ)) / 2) := by
  have h := isSquare_rat_of_window_int (a := a) (n := n) (k := 2) (by decide)
    (hwin n 2 (by decide) (by decide))
  simpa [Finset.sum_range_succ] using h

lemma isSquare_triple_int_of_window {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) : IsSquare (((a n : ℚ) + (a (n + 1) : ℚ) + (a (n + 2) : ℚ)) / 3) := by
  have h := isSquare_rat_of_window_int (a := a) (n := n) (k := 3) (by decide)
    (hwin n 3 (by decide) (by decide))
  simpa [Finset.sum_range_succ] using h

lemma isSquare_quad_int_of_window {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (n : ℕ) :
    IsSquare (((a n : ℚ) + (a (n + 1) : ℚ) + (a (n + 2) : ℚ) +
      (a (n + 3) : ℚ)) / 4) := by
  have h := isSquare_rat_of_window_int (a := a) (n := n) (k := 4) (by decide)
    (hwin n 4 (by decide) (by decide))
  simpa [Finset.sum_range_succ] using h

/-- A positive integer `W_4` window is a rational good block. -/
lemma goodBlock_of_windowSquares_int {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (hpos : ∀ n, 0 < a n) (n : ℕ) :
    GoodBlock (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hpos n
  · exact_mod_cast hpos (n + 1)
  · exact_mod_cast hpos (n + 2)
  · exact_mod_cast hpos (n + 3)
  · exact isSquare_entry_int_of_window hwin n
  · exact isSquare_entry_int_of_window hwin (n + 1)
  · exact isSquare_entry_int_of_window hwin (n + 2)
  · exact isSquare_entry_int_of_window hwin (n + 3)
  · exact isSquare_pair_int_of_window hwin n
  · exact isSquare_pair_int_of_window hwin (n + 1)
  · exact isSquare_pair_int_of_window hwin (n + 2)
  · exact isSquare_triple_int_of_window hwin n
  · exact isSquare_triple_int_of_window hwin (n + 1)
  · exact isSquare_quad_int_of_window hwin n

/-- `L`: the first and third entries agree. -/
private def IsTypeL (a : ℕ → ℤ) (n : ℕ) : Prop := a n = a (n + 2)

/-- `R`: the second and fourth entries agree. -/
private def IsTypeR (a : ℕ → ℤ) (n : ℕ) : Prop := a (n + 1) = a (n + 3)

/-- `S`: the first and fourth entries agree. -/
private def IsTypeS (a : ℕ → ℤ) (n : ℕ) : Prop := a n = a (n + 3)

/-- Every window has at least one of the three non-adjacent equalities. -/
private def HasWindowType (a : ℕ → ℤ) (n : ℕ) : Prop :=
  IsTypeL a n ∨ IsTypeR a n ∨ IsTypeS a n

lemma hasWindowType_of_not_allDistinct {a : ℕ → ℤ}
    (hno : ∀ n, a n ≠ a (n + 1)) {n : ℕ}
    (hnd : ¬ AllDistinct4Z (a n) (a (n + 1)) (a (n + 2)) (a (n + 3))) :
    HasWindowType a n := by
  by_cases hL : IsTypeL a n
  · exact Or.inl hL
  by_cases hS : IsTypeS a n
  · exact Or.inr (Or.inr hS)
  by_cases hR : IsTypeR a n
  · exact Or.inr (Or.inl hR)
  exfalso
  apply hnd
  exact ⟨hno n, hL, hS, hno (n + 1), hR, hno (n + 2)⟩



/-- A window cannot be both `L` and `R` in an integer `W_4` sequence.  The
integer sequence is cast to `ℚ` and the rational period-two elimination is
applied. -/
private lemma not_both_LR {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (hpos : ∀ n, 0 < a n) (hno : ∀ n, a n ≠ a (n + 1)) (n : ℕ) :
    ¬ (IsTypeL a n ∧ IsTypeR a n) := by
  rintro ⟨hL, hR⟩
  let b : ℕ → ℚ := fun i => (a i : ℚ)
  have hwinb : WindowSq 4 b := by
    intro i k hk1 hk4
    obtain ⟨m, hm⟩ := hwin i k hk1 hk4
    refine ⟨(m : ℚ), ?_⟩
    have hcast : ((∑ j ∈ Finset.range k, a (i + j) : ℤ) : ℚ) =
        ∑ j ∈ Finset.range k, b (i + j) := by
      simp only [b]
      push_cast
      rfl
    rw [← hcast, hm]
    push_cast
    ring
  have hposb : ∀ i, 0 < b i := by
    intro i
    dsimp only [b]
    exact_mod_cast hpos i
  have hnob : NoAdj b := by
    intro i hi
    have hq : (a i : ℚ) = (a (i + 1) : ℚ) := by simpa only [b] using hi
    have hz : a i = a (i + 1) := by exact_mod_cast hq
    exact hno i hz
  have hLb : IsTypeLQ b n := by
    dsimp only [IsTypeLQ, b]
    exact_mod_cast hL
  have hRb : IsTypeRQ b n := by
    dsimp only [IsTypeRQ, b]
    exact_mod_cast hR
  exact (not_LR_of_windowSq hwinb hposb hnob n) ⟨hLb, hRb⟩



/-! ## The raw `SRLS2` system and the rational `S -> R` configuration

Ported from `scratch/lean_srls2_sp2.lean` and `scratch/lean_nfdseq_bw4_h1.lean`.
-/


/-- The nine square conditions of `SRLS2(B,C)`, with positivity but without the
no-adjacency inequalities. -/
private def SRLS2Raw (B C : ℚ) : Prop :=
  0 < B ∧ 0 < C ∧
  IsSquare B ∧ IsSquare C ∧
  IsSquare ((1 + C) / 2) ∧
  IsSquare ((1 + 2 * C) / 3) ∧
  IsSquare ((1 + B) / 2) ∧
  IsSquare ((B + C) / 2) ∧
  IsSquare ((1 + B + C) / 3) ∧
  IsSquare ((2 + B + C) / 4) ∧
  IsSquare ((1 + B + 2 * C) / 4)

/-- The only positive rational point of `SRLS2Raw` is `(B,C) = (1,1)`. -/
theorem srls2Raw_eq_one_of_SP2
    (hSP2 : SP2)
    {B C : ℚ} (h : SRLS2Raw B C) : B = 1 ∧ C = 1 := by
  rcases h with
    ⟨hBpos, hCpos, hBsq, hCsq, hCone, hCtwo, hBone, hBC, hOneBC, hTwoBC,
      hOneBTwoC⟩
  let v : ℚ := 1 / C
  let x : ℚ := B / C
  let w : ℚ := 2 * C / (B + 1)
  have hB1pos : 0 < B + 1 := by linarith
  have hB1sq : IsSquare ((B + 1) / 2) := by
    simpa [add_comm] using hBone
  have hvpos : 0 < v := by
    dsimp [v]
    exact div_pos one_pos hCpos
  have hvsq : IsSquare v := by
    dsimp [v]
    simpa [one_div] using hCsq.inv
  have hv_plus_one : IsSquare ((v + 1) / 2) := by
    have hEq : (v + 1) / 2 = ((1 + C) / 2) / C := by
      dsimp [v]
      field_simp
    rw [hEq]
    exact hCone.div hCsq
  have hv_plus_two : IsSquare ((v + 2) / 3) := by
    have hEq : (v + 2) / 3 = ((1 + 2 * C) / 3) / C := by
      dsimp [v]
      field_simp
    rw [hEq]
    exact hCtwo.div hCsq
  have hv : Spike v := ⟨hvpos, hvsq, hv_plus_one, hv_plus_two⟩
  have hwpos : 0 < w := by
    dsimp [w]
    exact div_pos (mul_pos two_pos hCpos) hB1pos
  have hwsq : IsSquare w := by
    have hEq : w = C / ((B + 1) / 2) := by
      dsimp [w]
      field_simp
    rw [hEq]
    exact hCsq.div hB1sq
  have hw_plus_one : IsSquare ((w + 1) / 2) := by
    have hEq : (w + 1) / 2 = ((1 + B + 2 * C) / 4) / ((B + 1) / 2) := by
      dsimp [w]
      field_simp
      ring
    rw [hEq]
    exact hOneBTwoC.div hB1sq
  have hw_plus_two : IsSquare ((w + 2) / 3) := by
    have hEq : (w + 2) / 3 = ((1 + B + C) / 3) / ((B + 1) / 2) := by
      dsimp [w]
      field_simp
      ring
    rw [hEq]
    exact hOneBC.div hB1sq
  have hw : Spike w := ⟨hwpos, hwsq, hw_plus_one, hw_plus_two⟩
  have hxsq : IsSquare x := by
    dsimp [x]
    exact hBsq.div hCsq
  have htwovw : IsSquare (2 - v * w) := by
    have hEq : 2 - v * w = x * w := by
      dsimp [v, x, w]
      field_simp
      ring
    rw [hEq]
    exact hxsq.mul hwsq
  have hcon : v = 1 ∧ w = 1 := hSP2 v w hv hw htwovw
  have hCeq : C = 1 := by
    have hv1 : v = 1 := hcon.1
    dsimp [v] at hv1
    field_simp at hv1
    exact hv1.symm
  have hBeq : B = 1 := by
    have hw1 : w = 1 := hcon.2
    dsimp [w] at hw1
    rw [hCeq] at hw1
    field_simp at hw1
    linarith
  exact ⟨hBeq, hCeq⟩
/-! ## An `S` window followed by `R` yields the raw `SRLS2` system -/

/-- The two windows `S = (A,B,C,A)` and `R = (B,C,A,C)` give `SRLS2Raw` after
scaling by the positive square `A`. -/
theorem srls2Raw_of_S_R {a : ℕ → ℚ} (hW : W4Rat a) (hno : NoAdj a)
    (m : ℕ) (hS : IsTypeSQ a m) (hR : IsTypeRQ a (m + 1)) :
    SRLS2Raw (a (m + 1) / a m) (a (m + 2) / a m) := by
  let A : ℚ := a m
  let B : ℚ := a (m + 1)
  let C : ℚ := a (m + 2)
  have hApos : 0 < A := hW.2.1 m
  have hBpos : 0 < B := hW.2.1 (m + 1)
  have hCpos : 0 < C := hW.2.1 (m + 2)
  have hAne : A ≠ 0 := ne_of_gt hApos
  have hA3 : a (m + 3) = A := by
    simpa [A] using hS.symm
  have hC4 : a (m + 4) = C := by
    simpa [C] using hR.symm
  have hg0 : GoodBlock A B C A := by
    have h := goodBlock_of_W4 hW m
    simpa [A, B, C, hA3] using h
  have hg1 : GoodBlock B C A C := by
    have h := goodBlock_of_W4 hW (m + 1)
    simpa [A, B, C, hA3, hC4] using h
  rcases hg0 with
    ⟨_, _, _, _, hAsq, hBsq, hCsq, _, hAB, hBC, hCA, hABC, _, hABCA⟩
  rcases hg1 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCAC, hBACC⟩
  refine ⟨div_pos hBpos hApos, div_pos hCpos hApos,
    hBsq.div hAsq, hCsq.div hAsq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hEq : (1 + C / A) / 2 = ((C + A) / 2) / A := by
      field_simp [hAne]
      ring
    rw [hEq]
    exact hCA.div hAsq
  · have hEq : (1 + 2 * (C / A)) / 3 = ((C + A + C) / 3) / A := by
      field_simp [hAne]
      ring
    rw [hEq]
    exact hCAC.div hAsq
  · have hEq : (1 + B / A) / 2 = ((A + B) / 2) / A := by
      field_simp [hAne]
    rw [hEq]
    exact hAB.div hAsq
  · have hEq : (B / A + C / A) / 2 = ((B + C) / 2) / A := by
      field_simp [hAne]
    rw [hEq]
    exact hBC.div hAsq
  · have hEq : (1 + B / A + C / A) / 3 = ((A + B + C) / 3) / A := by
      field_simp [hAne]
    rw [hEq]
    exact hABC.div hAsq
  · have hEq : (2 + B / A + C / A) / 4 = ((A + B + C + A) / 4) / A := by
      field_simp [hAne]
      ring
    rw [hEq]
    exact hABCA.div hAsq
  · have hEq : (1 + B / A + 2 * (C / A)) / 4 = ((B + C + A + C) / 4) / A := by
      field_simp [hAne]
      ring
    rw [hEq]
    exact hBACC.div hAsq


/-! ## Fixed-level reformulations of `R1.RH1` and `R1.RH2`

Ported from `scratch/lean_r1_equivalences.lean`.
-/


open SiteR1

/-! ## The periodic fixed-level statement `P K` -/

/-- A cyclic word `w : Fin p → ℤ` is constant when every cyclic entry equals the
entry at index `0`. -/
private def CyclicConstant {p : ℕ} (hp : 0 < p) (w : Fin p → ℤ) : Prop :=
  ∀ s : ℕ, w ⟨s % p, Nat.mod_lt s hp⟩ = w ⟨0, hp⟩

/-- The minimal-period hypothesis of `R1.H1`, extracted as a definition. -/
private def MinimalPeriod {p : ℕ} (hp : 0 < p) (w : Fin p → ℤ) : Prop :=
  ∀ d : ℕ, 0 < d →
    (∀ s : ℕ, w ⟨(s + d) % p, Nat.mod_lt _ hp⟩ = w ⟨s % p, Nat.mod_lt _ hp⟩) →
    p ≤ d

/-- `P K`: every minimal-period cyclic integer word of period `p` whose window
averages of lengths `1, …, K` are integer squares is constant.  There is no
period cutoff in `P K`. -/
private def P (K : ℕ) : Prop :=
  ∀ (p : ℕ) (hp : 0 < p) (w : Fin p → ℤ), MinimalPeriod hp w →
    (∀ s k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, w ⟨(s + i) % p, Nat.mod_lt _ hp⟩ = k * m ^ 2) →
    CyclicConstant hp w

/-- The periodic extension of a cyclic word. -/
private def extend {p : ℕ} (hp : 0 < p) (w : Fin p → ℤ) : ℕ → ℤ :=
  fun n => w ⟨n % p, Nat.mod_lt n hp⟩

private lemma extend_period {p : ℕ} (hp : 0 < p) (w : Fin p → ℤ) (n : ℕ) :
    extend hp w (n + p) = extend hp w n := by
  dsimp only [extend]
  congr 1
  apply Fin.ext
  simp

private lemma extend_zero {p : ℕ} (hp : 0 < p) (w : Fin p → ℤ) :
    extend hp w 0 = w ⟨0, hp⟩ := by
  simp [extend]

/-- The forward direction of `R1.H1 ↔ ∃ K, P K`.  Starting from the witness
`K` of `H1`, one uses `K' = max K 11`.  If `K` is below the cubic period bound,
`H1` supplies an eleven-term two-value block and `constant_of_two_value_block`
propagates constancy.  Otherwise `constant_of_period_bound` applies directly. -/
theorem H1_iff_exists_P : SiteR1.RH1 ↔ ∃ K : ℕ, P K := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨max K 11, ?_⟩
    intro p hp w least sq
    have hK_le : K ≤ max K 11 := le_max_left _ _
    have h11_le : 11 ≤ max K 11 := le_max_right _ _
    let a := extend hp w
    have per : ∀ n : ℕ, a (n + p) = a n := extend_period hp w
    by_cases hlarge : K < (p + 1) * (2 * p + 1) * (3 * p + 1)
    · obtain ⟨s, x, y, block⟩ := hK p hp w least hlarge
        (fun s k hk hkK => sq s k hk (hkK.trans hK_le))
      have sqwin11 : ∀ n k : ℕ, 1 ≤ k → k ≤ 11 → ∃ m : ℤ,
          ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2 := by
        intro n k hk hk11
        obtain ⟨m, hm⟩ := sq n k hk (hk11.trans h11_le)
        exact ⟨m, by simpa only [a, extend] using hm⟩
      have hconst : ∀ n : ℕ, a n = a 0 :=
        constant_of_two_value_block (a := a) sqwin11 (t := s) (x := x) (y := y) (by
          intro i hi
          simpa only [a, extend] using block i hi)
      intro s'
      have h := hconst s'
      simpa only [a, extend, extend_zero] using h
    · have hlarge_le : (p + 1) * (2 * p + 1) * (3 * p + 1) ≤ max K 11 :=
        (le_of_not_gt hlarge).trans hK_le
      have sqwin : ∀ n k : ℕ, 1 ≤ k → k ≤ (p + 1) * (2 * p + 1) * (3 * p + 1) →
          ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2 := by
        intro n k hk hkb
        obtain ⟨m, hm⟩ := sq n k hk (hkb.trans hlarge_le)
        exact ⟨m, by simpa only [a, extend] using hm⟩
      have hconst := constant_of_period_bound hp per sqwin
      intro s'
      have h := hconst s'
      simpa only [a, extend, extend_zero] using h
  · rintro ⟨K, hP⟩
    refine ⟨K, ?_⟩
    intro p hp w least _large sq
    have hc := hP p hp w least sq
    refine ⟨0, w ⟨0, hp⟩, w ⟨0, hp⟩, ?_⟩
    intro i _hi
    left
    simpa using hc i

/-! ## The escaping fixed-level statements `H2K` and `NE K` -/

/-- `H2K K`: the fixed-`K` version of `R1.H2`. -/
private def H2K (K : ℕ) : Prop :=
  ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
    (∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, B < a n + a (n + 1) + a (n + 2)) →
    ∃ s : ℕ, ∃ x y : ℤ, ∀ i < 11, a (s + i) = x ∨ a (s + i) = y

/-- `NE K`: no escaping integer sequence satisfies all window-average conditions
of lengths at most `K`.  This is the exact negation of the escape hypothesis of
`H2`, and the sense of "bounded three-term sums" used in the reformulation. -/
private def NE (K : ℕ) : Prop :=
  ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
    ¬ (∀ B : ℤ, ∃ N : ℕ, ∀ n ≥ N, B < a n + a (n + 1) + a (n + 2))

/-- Literal global boundedness of the three-term sums.  This implies `NE K`
(see `NE_of_boundedSums`); the converse is not proved here and it is not
used in the equivalence. -/
private def BoundedSums (K : ℕ) : Prop :=
  ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
    ∃ B : ℤ, ∀ n : ℕ, a n + a (n + 1) + a (n + 2) ≤ B

/-- Fixed-level monotonicity of `H2K` in the window bound. -/
lemma H2K_mono {K L : ℕ} (hKL : K ≤ L) (h : H2K K) : H2K L := by
  intro a sqwin esc
  exact h a (fun n k hk hkK => sqwin n k hk (hkK.trans hKL)) esc

/-- Fixed-level monotonicity of `NE` in the window bound. -/
lemma NE_mono {K L : ℕ} (hKL : K ≤ L) (h : NE K) : NE L := by
  intro a sqwin esc
  exact h a (fun n k hk hkK => sqwin n k hk (hkK.trans hKL)) esc

/-- A globally bounded three-term-sum sequence cannot escape.  This gives the
easy direction `BoundedSums K → NE K` (and hence `BoundedSums K → H2K K`). -/
lemma NE_of_boundedSums {K : ℕ} (h : BoundedSums K) : NE K := by
  intro a sqwin hes
  obtain ⟨B, hB⟩ := h a sqwin
  obtain ⟨N, hN⟩ := hes B
  have h1 := hN N le_rfl
  have h2 := hB N
  linarith

/-- For `K ≥ 11`, `H2K K` and `NE K` are equivalent.

`H2K K → NE K`: an escaping `W_K`-sequence would have an eleven-term two-value
block; since `K ≥ 11`, `constant_of_two_value_block` makes it constant, which
contradicts escape.

`NE K → H2K K`: there is no escaping `W_K`-sequence at all. -/
theorem H2K_iff_NE {K : ℕ} (hK : 11 ≤ K) : H2K K ↔ NE K := by
  constructor
  · intro h2 a sqwin esc
    obtain ⟨s, x, y, block⟩ := h2 a sqwin esc
    have sq11 : ∀ n k : ℕ, 1 ≤ k → k ≤ 11 → ∃ m : ℤ,
        ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2 :=
      fun n k hk hk11 => sqwin n k hk (hk11.trans hK)
    have hconst : ∀ n : ℕ, a n = a 0 :=
      constant_of_two_value_block (a := a) sq11 (t := s) (x := x) (y := y) block
    obtain ⟨N, hN⟩ := esc (3 * a 0)
    have h := hN N le_rfl
    rw [hconst N, hconst (N + 1), hconst (N + 2)] at h
    linarith
  · intro hNE a sqwin esc
    exact (hNE a sqwin esc).elim

/-- The embedding of the site's existential `R1.H2` into the fixed-level forms. -/
theorem H2_iff_exists_H2K : SiteR1.RH2 ↔ ∃ K : ℕ, H2K K := Iff.rfl

/-- `R1.H2 ↔ ∃ K ≥ 11, NE K`.  The only nontrivial point is the monotonicity
that lets a witness `K < 11` be increased to `11`, after which `H2K 11 ↔ NE 11`. -/
theorem H2_iff_exists_NE_above :
    SiteR1.RH2 ↔ ∃ K : ℕ, 11 ≤ K ∧ NE K := by
  constructor
  · rintro ⟨K, hK⟩
    by_cases h11 : 11 ≤ K
    · exact ⟨K, h11, (H2K_iff_NE h11).mp hK⟩
    · have hKle : K ≤ 11 := le_of_lt (lt_of_not_ge h11)
      have h2 : H2K 11 := H2K_mono hKle hK
      exact ⟨11, le_rfl, (H2K_iff_NE le_rfl).mp h2⟩
  · rintro ⟨K, hK, hNE⟩
    exact ⟨K, (H2K_iff_NE hK).mpr hNE⟩


/-! ## Good four-blocks and the all-zero lemma

Ported from `scratch/h1_implication_hunt.lean`.
-/

namespace H1ImplicationHunt


/-- A four-term block is good when each run of one to four consecutive terms
has an integer-square average.  This is the exact hypothesis of `R2.H1` and
`R2.H2`. -/
private def Good (b : ℕ → ℤ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → n + k ≤ 4 → ∃ m : ℤ, ∑ i ∈ Finset.range k, b (n + i) = k * m ^ 2

/-- In the integers, `x^2 = 2 y^2` forces `x = 0`. -/
lemma int_eq_zero_of_sq_eq_two_mul_sq {x y : ℤ} (h : x ^ 2 = 2 * y ^ 2) : x = 0 := by
  by_contra hx
  have hy : y ≠ 0 := by
    intro hy
    subst hy
    simp at h
    exact hx h
  have hq : ((x : ℚ) / (y : ℚ)) ^ 2 = 2 := by
    have hQ : (x : ℚ) ^ 2 = 2 * (y : ℚ) ^ 2 := by exact_mod_cast h
    have hyQ : (y : ℚ) ≠ 0 := by exact_mod_cast hy
    field_simp [hyQ]
    rw [hQ]
    ring
  have hsquare : IsSquare ((2 : ℤ) : ℚ) :=
    ⟨(x : ℚ) / (y : ℚ), by simpa [sq] using hq.symm⟩
  exact (Int.prime_two.not_isSquare) (Rat.isSquare_intCast_iff.mp hsquare)

lemma Good.single {b : ℕ → ℤ} (hb : Good b) {n : ℕ} (hn : n < 4) :
    ∃ m : ℤ, b n = m ^ 2 := by
  obtain ⟨m, hm⟩ := hb n 1 (by decide) (by omega)
  exact ⟨m, by simpa using hm⟩

lemma Good.pair {b : ℕ → ℤ} (hb : Good b) {n : ℕ} (hn : n + 2 ≤ 4) :
    ∃ m : ℤ, b n + b (n + 1) = 2 * m ^ 2 := by
  obtain ⟨m, hm⟩ := hb n 2 (by decide) (by omega)
  exact ⟨m, by simpa [Finset.sum_range_succ] using hm⟩

lemma Good.triple {b : ℕ → ℤ} (hb : Good b) {n : ℕ} (hn : n + 3 ≤ 4) :
    ∃ m : ℤ, b n + b (n + 1) + b (n + 2) = 3 * m ^ 2 := by
  obtain ⟨m, hm⟩ := hb n 3 (by decide) (by omega)
  exact ⟨m, by simpa [Finset.sum_range_succ] using hm⟩

lemma Good.total {b : ℕ → ℤ} (hb : Good b) :
    ∃ m : ℤ, b 0 + b 1 + b 2 + b 3 = 4 * m ^ 2 := by
  obtain ⟨m, hm⟩ := hb 0 4 (by decide) (by decide)
  exact ⟨m, by simpa [Finset.sum_range_succ] using hm⟩

/-- If one entry of a good block is zero, all four entries are zero. -/
lemma Good.all_zero {b : ℕ → ℤ} (hb : Good b) {i : ℕ} (hi : i < 4) (h : b i = 0) :
    b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 ∧ b 3 = 0 := by
  have left_zero : ∀ {n : ℕ}, n + 2 ≤ 4 → b n = 0 → b (n + 1) = 0 := by
    intro n hn hbn
    obtain ⟨m, hm⟩ := hb.pair (n := n) hn
    obtain ⟨y, hy⟩ := hb.single (n := n + 1) (by omega)
    have : b (n + 1) = 2 * m ^ 2 := by linarith
    rw [hy] at this
    have hy0 : y = 0 := int_eq_zero_of_sq_eq_two_mul_sq (y := m) (by linarith)
    rw [hy, hy0]
    ring
  have right_zero : ∀ {n : ℕ}, n + 2 ≤ 4 → b (n + 1) = 0 → b n = 0 := by
    intro n hn hbn
    obtain ⟨m, hm⟩ := hb.pair (n := n) hn
    obtain ⟨x, hx⟩ := hb.single (n := n) (by omega)
    have : b n = 2 * m ^ 2 := by linarith
    rw [hx] at this
    have hx0 : x = 0 := int_eq_zero_of_sq_eq_two_mul_sq (y := m) (by linarith)
    rw [hx, hx0]
    ring
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl
  · exact ⟨h, left_zero (by omega) h, left_zero (by omega) (left_zero (by omega) h),
      left_zero (by omega) (left_zero (by omega) (left_zero (by omega) h))⟩
  · have h0 : b 0 = 0 := right_zero (n := 0) (by omega) h
    have h2 : b 2 = 0 := left_zero (n := 1) (by omega) h
    have h3 : b 3 = 0 := left_zero (n := 2) (by omega) h2
    exact ⟨h0, h, h2, h3⟩
  · have h1 : b 1 = 0 := right_zero (n := 1) (by omega) h
    have h3 : b 3 = 0 := left_zero (n := 2) (by omega) h
    have h0 : b 0 = 0 := right_zero (n := 0) (by omega) h1
    exact ⟨h0, h1, h, h3⟩
  · have h2 : b 2 = 0 := right_zero (n := 2) (by omega) h
    have h1 : b 1 = 0 := right_zero (n := 1) (by omega) h2
    have h0 : b 0 = 0 := right_zero (n := 0) (by omega) h1
    exact ⟨h0, h1, h2, h⟩


end H1ImplicationHunt



/-! ## The five-block bridge

Ported from `scratch/lean_h5_bridge.lean`.  The only change to the proof is that
`sp2_proved` is replaced by the explicit hypothesis `hSP2 : SP2`.
-/


/-! ## The new five-block definitions -/

/-- A rational five-block is `W_5`-good if all entries are positive and every
consecutive interval average of lengths `1, ..., 5` is a rational square. -/
private def GoodBlock5 (A B C D E : ℚ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧
    IsSquare A ∧ IsSquare B ∧ IsSquare C ∧ IsSquare D ∧ IsSquare E ∧
    IsSquare ((A + B) / 2) ∧ IsSquare ((B + C) / 2) ∧
      IsSquare ((C + D) / 2) ∧ IsSquare ((D + E) / 2) ∧
    IsSquare ((A + B + C) / 3) ∧ IsSquare ((B + C + D) / 3) ∧
      IsSquare ((C + D + E) / 3) ∧
    IsSquare ((A + B + C + D) / 4) ∧ IsSquare ((B + C + D + E) / 4) ∧
    IsSquare ((A + B + C + D + E) / 5)

/-- `NFD_5`: no `W_5`-good five-block with adjacent entries distinct has its
first four entries pairwise distinct. -/
private def NFD_5 : Prop :=
  ∀ A B C D E : ℚ, GoodBlock5 A B C D E →
    A ≠ B → B ≠ C → C ≠ D → D ≠ E →
    ¬ AllDistinct4 A B C D

/-- `BW5`: the report's finite pair statement.  There are no positive rationals
`v,w` with `v,w` in the E6 spike set, `v,w ≠ 1`, `v ≠ w`, and all three bridge
means `(1+v+w)/3`, `(2+v+w)/4`, `(3+v+w)/5` rational squares. -/
private def BW5 : Prop :=
  ∀ v w : ℚ, Spike v → Spike w → v ≠ 1 → w ≠ 1 → v ≠ w →
    ¬ (IsSquare ((1 + v + w) / 3) ∧ IsSquare ((2 + v + w) / 4) ∧
      IsSquare ((3 + v + w) / 5))

/-- `BW5` is equivalent to the no-adjacent LR block form: there is no
`W_5`-good block `(A,B,A,C,A)` with `A`, `B`, `C` pairwise distinct. -/
theorem bw5_iff_block :
    BW5 ↔ ∀ A B C : ℚ, GoodBlock5 A B A C A → B ≠ A → C ≠ A → B ≠ C → False := by
  constructor
  · intro hpair A B C hg hBA hCA hBC
    rcases hg with
      ⟨hA0, hB0, _, hC0, _, hAsq, hBsq, _, hCsq, _,
        hAB, hBA', hAC, hCA', hABA, hBAC, hACA, hABAC, hBACA, hABACA⟩
    let v : ℚ := B / A
    let w : ℚ := C / A
    have hAne : A ≠ 0 := ne_of_gt hA0
    have hvpos : 0 < v := div_pos hB0 hA0
    have hwpos : 0 < w := div_pos hC0 hA0
    have hvsq : IsSquare v := hBsq.div hAsq
    have hwsq : IsSquare w := hCsq.div hAsq
    have hv1 : IsSquare ((v + 1) / 2) := by
      have e : (v + 1) / 2 = ((A + B) / 2) / A := by
        dsimp only [v]; field_simp [hAne]; ring
      rw [e]; exact hAB.div hAsq
    have hv2 : IsSquare ((v + 2) / 3) := by
      have e : (v + 2) / 3 = ((A + B + A) / 3) / A := by
        dsimp only [v]; field_simp [hAne]; ring
      rw [e]; exact hABA.div hAsq
    have hw1 : IsSquare ((w + 1) / 2) := by
      have e : (w + 1) / 2 = ((C + A) / 2) / A := by
        dsimp only [w]; field_simp [hAne]
      rw [e]; exact hCA'.div hAsq
    have hw2 : IsSquare ((w + 2) / 3) := by
      have e : (w + 2) / 3 = ((A + C + A) / 3) / A := by
        dsimp only [w]; field_simp [hAne]; ring
      rw [e]; exact hACA.div hAsq
    have hbr1 : IsSquare ((1 + v + w) / 3) := by
      have e : (1 + v + w) / 3 = ((B + A + C) / 3) / A := by
        dsimp only [v, w]; field_simp [hAne]; ring
      rw [e]; exact hBAC.div hAsq
    have hbr2 : IsSquare ((2 + v + w) / 4) := by
      have e : (2 + v + w) / 4 = ((A + B + A + C) / 4) / A := by
        dsimp only [v, w]; field_simp [hAne]; ring
      rw [e]; exact hABAC.div hAsq
    have hbr3 : IsSquare ((3 + v + w) / 5) := by
      have e : (3 + v + w) / 5 = ((A + B + A + C + A) / 5) / A := by
        dsimp only [v, w]; field_simp [hAne]; ring
      rw [e]; exact hABACA.div hAsq
    have hvSpike : Spike v := ⟨hvpos, hvsq, hv1, hv2⟩
    have hwSpike : Spike w := ⟨hwpos, hwsq, hw1, hw2⟩
    have hv1ne : v ≠ 1 := by
      intro h
      apply hBA
      dsimp only [v] at h
      field_simp [hAne] at h
      exact h
    have hw1ne : w ≠ 1 := by
      intro h
      apply hCA
      dsimp only [w] at h
      field_simp [hAne] at h
      exact h
    have hvw : v ≠ w := by
      intro h
      apply hBC
      dsimp only [v, w] at h
      field_simp [hAne] at h
      exact h
    exact hpair v w hvSpike hwSpike hv1ne hw1ne hvw ⟨hbr1, hbr2, hbr3⟩
  · intro hblock v w hv hw hv1 hw1 hvw hbr
    rcases hv with ⟨hvpos, hvsq, hv1sq, hv2sq⟩
    rcases hw with ⟨hwpos, hwsq, hw1sq, hw2sq⟩
    have hg : GoodBlock5 1 v 1 w 1 := by
      refine ⟨by norm_num, hvpos, by norm_num, hwpos, by norm_num,
        ⟨1, by norm_num⟩, hvsq, ⟨1, by norm_num⟩, hwsq, ⟨1, by norm_num⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e : (1 + v) / 2 = (v + 1) / 2 := by ring
        rw [e]; exact hv1sq
      · exact hv1sq
      · have e : (1 + w) / 2 = (w + 1) / 2 := by ring
        rw [e]; exact hw1sq
      · exact hw1sq
      · have e : (1 + v + 1) / 3 = (v + 2) / 3 := by ring
        rw [e]; exact hv2sq
      · have e : (v + 1 + w) / 3 = (1 + v + w) / 3 := by ring
        rw [e]; exact hbr.1
      · have e : (1 + w + 1) / 3 = (w + 2) / 3 := by ring
        rw [e]; exact hw2sq
      · have e : (1 + v + 1 + w) / 4 = (2 + v + w) / 4 := by ring
        rw [e]; exact hbr.2.1
      · have e : (v + 1 + w + 1) / 4 = (2 + v + w) / 4 := by ring
        rw [e]; exact hbr.2.1
      · have e : (1 + v + 1 + w + 1) / 5 = (3 + v + w) / 5 := by ring
        rw [e]; exact hbr.2.2
    exact hblock 1 v w hg hv1 hw1 hvw

/-! ## Window consequences of a good five-block -/

lemma isSquare_five_of_windowSq {a : ℕ → ℚ} (hwin : WindowSq 5 a) (n : ℕ) :
    IsSquare ((a n + a (n + 1) + a (n + 2) + a (n + 3) + a (n + 4)) / 5) := by
  obtain ⟨m, hm⟩ := hwin n 5 (by decide) (by decide)
  have h5 : a n + a (n + 1) + a (n + 2) + a (n + 3) + a (n + 4) = 5 * m ^ 2 := by
    simpa [Finset.sum_range_succ] using hm
  rw [isSquare_iff_exists_sq]
  exact ⟨m, by rw [h5]; ring⟩

/-- A positive rational `W_5` window is a good five-block. -/
lemma goodBlock5_of_windowSq {a : ℕ → ℚ} (hwin : WindowSq 5 a)
    (hpos : ∀ n, 0 < a n) (n : ℕ) :
    GoodBlock5 (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) (a (n + 4)) := by
  have hwin4 : WindowSq 4 a := fun s k hk hk4 => hwin s k hk (by omega)
  refine ⟨hpos n, hpos (n + 1), hpos (n + 2), hpos (n + 3), hpos (n + 4),
    isSquare_entry_of_windowSq hwin4 n,
    isSquare_entry_of_windowSq hwin4 (n + 1),
    isSquare_entry_of_windowSq hwin4 (n + 2),
    isSquare_entry_of_windowSq hwin4 (n + 3),
    isSquare_entry_of_windowSq hwin4 (n + 4),
    isSquare_pair_of_windowSq hwin4 n,
    isSquare_pair_of_windowSq hwin4 (n + 1),
    isSquare_pair_of_windowSq hwin4 (n + 2),
    isSquare_pair_of_windowSq hwin4 (n + 3),
    isSquare_triple_of_windowSq hwin4 n,
    isSquare_triple_of_windowSq hwin4 (n + 1),
    isSquare_triple_of_windowSq hwin4 (n + 2),
    isSquare_four_of_windowSq hwin4 n,
    isSquare_four_of_windowSq hwin4 (n + 1),
    isSquare_five_of_windowSq hwin n⟩

/-- Reversing a good five-block gives a good five-block. -/
lemma goodBlock5_reverse {A B C D E : ℚ} (h : GoodBlock5 A B C D E) :
    GoodBlock5 E D C B A := by
  rcases h with
    ⟨hA, hB, hC, hD, hE, hAs, hBs, hCs, hDs, hEs,
      hAB, hBC, hCD, hDE, hABC, hBCD, hCDE, hABCD, hBCDE, hABCDE⟩
  refine ⟨hE, hD, hC, hB, hA, hEs, hDs, hCs, hBs, hAs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (E + D) / 2 = (D + E) / 2 := by ring
    rw [e]; exact hDE
  · have e : (D + C) / 2 = (C + D) / 2 := by ring
    rw [e]; exact hCD
  · have e : (C + B) / 2 = (B + C) / 2 := by ring
    rw [e]; exact hBC
  · have e : (B + A) / 2 = (A + B) / 2 := by ring
    rw [e]; exact hAB
  · have e : (E + D + C) / 3 = (C + D + E) / 3 := by ring
    rw [e]; exact hCDE
  · have e : (D + C + B) / 3 = (B + C + D) / 3 := by ring
    rw [e]; exact hBCD
  · have e : (C + B + A) / 3 = (A + B + C) / 3 := by ring
    rw [e]; exact hABC
  · have e : (E + D + C + B) / 4 = (B + C + D + E) / 4 := by ring
    rw [e]; exact hBCDE
  · have e : (D + C + B + A) / 4 = (A + B + C + D) / 4 := by ring
    rw [e]; exact hABCD
  · have e : (E + D + C + B + A) / 5 = (A + B + C + D + E) / 5 := by ring
    rw [e]; exact hABCDE

/-- `NFD_5` also excludes a good five-block whose *last* four entries are
pairwise distinct (the reversed-block form of the definition). -/
theorem not_allDistinct_last_of_NFD5 (hNFD : NFD_5) {A B C D E : ℚ}
    (hg : GoodBlock5 A B C D E) (hAB : A ≠ B) (hBC : B ≠ C) (hCD : C ≠ D)
    (hDE : D ≠ E) : ¬ AllDistinct4 B C D E := by
  intro hlast
  have hgrev : GoodBlock5 E D C B A := goodBlock5_reverse hg
  have hrev : AllDistinct4 E D C B := by
    rcases hlast with ⟨hBC', hBD, hBE, hCD', hCE, hDE'⟩
    exact ⟨fun h => hDE' h.symm, fun h => hCE h.symm, fun h => hBE h.symm,
      fun h => hCD' h.symm, fun h => hBD h.symm, fun h => hBC' h.symm⟩
  exact hNFD E D C B A hgrev hDE.symm hCD.symm hBC.symm hAB.symm hrev

/-! ## Rational window analysis for the periodic half -/

/-- `NFD_5` forbids a `D` four-window in a positive rational `W_5` word. -/
lemma not_allDistinct_of_NFD5 {a : ℕ → ℚ} (hwin5 : WindowSq 5 a)
    (hpos : ∀ n, 0 < a n) (hno : NoAdj a) (hNFD : NFD_5) (n : ℕ) :
    ¬ AllDistinct4 (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) := by
  intro hD
  have hg : GoodBlock5 (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) (a (n + 4)) :=
    goodBlock5_of_windowSq hwin5 hpos n
  exact hNFD (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) (a (n + 4)) hg
    (hno n) (hno (n + 1)) (hno (n + 2)) (hno (n + 3)) hD

/-- An `L` window followed by an `R` window yields a nonconstant good block
`(A,B,A,C,A)`, contradicting `BW5`. -/
theorem not_L_to_R_of_BW5 {a : ℕ → ℚ} (hW : W4Rat a) (hwin5 : WindowSq 5 a)
    (hno : NoAdj a) (hBW : BW5) (n : ℕ)
    (hL : IsTypeLQ a n) (hR : IsTypeRQ a (n + 1)) : False := by
  let A : ℚ := a n
  let B : ℚ := a (n + 1)
  let C : ℚ := a (n + 3)
  have hA2 : a (n + 2) = A := hL.symm
  have hA4 : a (n + 4) = A := by
    have hR' : a (n + 2) = a (n + 4) := hR
    rw [hA2] at hR'
    exact hR'.symm
  have hg : GoodBlock5 A B A C A := by
    have h := goodBlock5_of_windowSq hwin5 hW.2.1 n
    simpa only [A, B, C, hA2, hA4] using h
  have hBA : B ≠ A := by
    intro h
    exact hno n (by simpa only [A, B] using h.symm)
  have hAC : A ≠ C := by
    intro h
    exact hno (n + 2) (by
      calc
        a (n + 2) = A := hA2
        _ = C := h)
  have hCA : C ≠ A := fun h => hAC h.symm
  have hBC : B ≠ C := by
    intro h
    have hRn : IsTypeRQ a n := by
      dsimp [IsTypeRQ]
      simpa only [B, C] using h
    exact (not_LR_rat hW hno n ⟨hL, hRn⟩).elim
  exact (bw5_iff_block.mp hBW) A B C hg hBA hCA hBC

private lemma isTypeLQ_add_period {a : ℕ → ℚ} {p : ℕ}
    (hper : ∀ n, a (n + p) = a n) {n : ℕ} (h : IsTypeLQ a n) :
    IsTypeLQ a (n + p) := by
  dsimp [IsTypeLQ] at *
  calc
    a (n + p) = a n := hper n
    _ = a (n + 2) := h
    _ = a (n + p + 2) := by
      rw [show n + p + 2 = (n + 2) + p by omega]
      exact (hper (n + 2)).symm

private lemma isTypeRQ_add_period {a : ℕ → ℚ} {p : ℕ}
    (hper : ∀ n, a (n + p) = a n) {n : ℕ} (h : IsTypeRQ a n) :
    IsTypeRQ a (n + p) := by
  dsimp [IsTypeRQ] at *
  calc
    a (n + p + 1) = a (n + 1) := by
      rw [show n + p + 1 = (n + 1) + p by omega]
      exact hper (n + 1)
    _ = a (n + 3) := h
    _ = a (n + p + 3) := by
      rw [show n + p + 3 = (n + 3) + p by omega]
      exact (hper (n + 3)).symm

/-- A periodic positive rational `W_5` word with `NFD_5` and `BW5` has no `R`
window. -/
theorem not_R_of_NFD5_BW5 {a : ℕ → ℚ} (hW : W4Rat a) (hwin5 : WindowSq 5 a)
    (hno : NoAdj a) (hNFD : NFD_5) (hBW : BW5) (hSP2 : SP2) (n : ℕ) :
    ¬ IsTypeRQ a n := by
  intro hR
  obtain ⟨p, hp, hper⟩ := hW.1
  let N : ℕ := n + p
  have hNpos : 0 < N := by omega
  have hR_N : IsTypeRQ a N := isTypeRQ_add_period hper hR
  let m : ℕ := N - 1
  have hm1 : m + 1 = N := by omega
  have hnd : ¬ AllDistinct4 (a m) (a (m + 1)) (a (m + 2)) (a (m + 3)) :=
    not_allDistinct_of_NFD5 hwin5 hW.2.1 hno hNFD m
  have htyp : HasWindowTypeQ a m :=
    hasWindowType_of_not_allDistinct_rat hno hnd
  have hR_next : IsTypeRQ a (m + 1) := by simpa [hm1] using hR_N
  rcases htyp with hLm | hRm | hSm
  · exact not_L_to_R_of_BW5 hW hwin5 hno hBW m hLm hR_next
  · have hLN : IsTypeLQ a N := by
      have hRm' : a (m + 1) = a (m + 3) := hRm
      have hN : N = m + 1 := hm1.symm
      dsimp [IsTypeLQ]
      rw [hN]
      simpa [show m + 1 + 2 = m + 3 by omega] using hRm'
    exact (not_LR_rat hW hno N ⟨hLN, hR_N⟩).elim
  · have hRaw : SRLS2Raw (a (m + 1) / a m) (a (m + 2) / a m) :=
      srls2Raw_of_S_R hW hno m hSm hR_next
    obtain ⟨hB1, _⟩ := srls2Raw_eq_one_of_SP2 hSP2 hRaw
    have hBAne : a (m + 1) / a m ≠ 1 := by
      intro h
      have hAne : a m ≠ 0 := ne_of_gt (hW.2.1 m)
      have hBA : a (m + 1) = a m := by
        field_simp [hAne] at h
        linarith
      exact hno m hBA.symm
    exact hBAne hB1

/-- A periodic positive rational `W_5` word with `NFD_5` and `BW5` has no `L`
window either. -/
theorem not_L_of_NFD5_BW5 {a : ℕ → ℚ} (hW : W4Rat a) (hwin5 : WindowSq 5 a)
    (hno : NoAdj a) (hNFD : NFD_5) (hBW : BW5) (hSP2 : SP2) (n : ℕ) :
    ¬ IsTypeLQ a n := by
  intro hL
  obtain ⟨p, hp, hper⟩ := hW.1
  let N : ℕ := n + p
  have hL_N : IsTypeLQ a N := isTypeLQ_add_period hper hL
  let m : ℕ := N - 1
  have hm1 : m + 1 = N := by omega
  have hnd : ¬ AllDistinct4 (a m) (a (m + 1)) (a (m + 2)) (a (m + 3)) :=
    not_allDistinct_of_NFD5 hwin5 hW.2.1 hno hNFD m
  have htyp : HasWindowTypeQ a m :=
    hasWindowType_of_not_allDistinct_rat hno hnd
  have hRno : ∀ k, ¬ IsTypeRQ a k := fun k =>
    not_R_of_NFD5_BW5 hW hwin5 hno hNFD hBW hSP2 k
  have hLN_eq : a (m + 1) = a (m + 3) := by
    have h := hL_N
    have hN : N = m + 1 := hm1.symm
    dsimp [IsTypeLQ] at h
    rw [hN] at h
    simpa [show m + 1 + 2 = m + 3 by omega] using h
  rcases htyp with hLm | hRm | hSm
  · have hRm_from : IsTypeRQ a m := by
      dsimp [IsTypeRQ]
      exact hLN_eq
    exact (not_LR_rat hW hno m ⟨hLm, hRm_from⟩).elim
  · exact (hRno m hRm).elim
  · have hSm' : a m = a (m + 3) := hSm
    have : a m = a (m + 1) := by
      rw [hSm', hLN_eq]
    exact hno m this

/-- The periodic extension of a cyclic integer word. -/
private def ext {p : ℕ} (hp : 0 < p) (w : Fin p → ℤ) : ℕ → ℤ :=
  fun n => w ⟨n % p, Nat.mod_lt n hp⟩

private lemma ext_period {p : ℕ} (hp : 0 < p) (w : Fin p → ℤ) (n : ℕ) :
    ext hp w (n + p) = ext hp w n := by
  dsimp only [ext]
  congr 1
  apply Fin.ext
  simp

/-- `NFD_5` and `BW5` imply the fixed-level periodic statement `P 280`. -/
theorem P_280_of_NFD5_BW5 (hNFD : NFD_5) (hBW : BW5) (hSP2 : SP2) :
    P 280 := by
  intro p hp w least sq
  by_contra hnc
  let b : ℕ → ℤ := ext hp w
  let a : ℕ → ℚ := fun n => (b n : ℚ)
  have hbper : ∀ n, b (n + p) = b n := ext_period hp w
  have haper : ∀ n, a (n + p) = a n := by
    intro n
    dsimp only [a]
    rw [hbper n]
  have hbW : ∀ n k : ℕ, 1 ≤ k → k ≤ 280 → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, b (n + i) = k * m ^ 2 := by
    intro n k hk hk280
    obtain ⟨m, hm⟩ := sq n k hk hk280
    refine ⟨m, ?_⟩
    simpa only [b, ext] using hm
  have hbW4 : WindowSquares 4 b := fun n k hk hk4 => hbW n k hk (by omega)
  have hW5 : WindowSq 5 a := by
    intro n k hk hk5
    obtain ⟨m, hm⟩ := hbW n k hk (by omega)
    refine ⟨(m : ℚ), ?_⟩
    have hcast : ((∑ i ∈ Finset.range k, b (n + i) : ℤ) : ℚ) =
        ∑ i ∈ Finset.range k, a (n + i) := by
      simp only [a]
      push_cast
      rfl
    rw [← hcast, hm]
    push_cast
    ring
  have hW4 : WindowSq 4 a := fun n k hk hk4 => hW5 n k hk (by omega)
  have hno : NoAdj a := by
    intro n hn
    change (b n : ℚ) = (b (n + 1) : ℚ) at hn
    have hbneq : b n = b (n + 1) := by
      exact_mod_cast hn
    have hconst : ∀ m, b m = b 0 :=
      constant_of_adjacent_equal hSP2 hbW4 hbneq
    apply hnc
    intro s
    have h := hconst s
    have h0 : b 0 = w ⟨0, hp⟩ := by simp [b, ext]
    have hs : b s = w ⟨s % p, Nat.mod_lt s hp⟩ := rfl
    rw [← hs, h, h0]
  have hpos : ∀ n, 0 < a n := by
    intro n
    obtain ⟨m, hm⟩ := hbW n 1 (by decide) (by norm_num)
    have hbn : b n = m ^ 2 := by simpa using hm
    have hnonneg : 0 ≤ a n := by
      dsimp only [a]
      rw [hbn]
      positivity
    have hne : a n ≠ 0 := by
      intro hzero
      change (b n : ℚ) = 0 at hzero
      have hbzero : b n = 0 := by exact_mod_cast hzero
      have hgood : H1ImplicationHunt.Good (fun t : ℕ => b (n + t)) := by
        intro s k hk hks
        have hk4 : k ≤ 4 := by omega
        obtain ⟨m, hm⟩ := hbW (n + s) k hk (by omega)
        exact ⟨m, by simpa only [Nat.add_assoc] using hm⟩
      have hall := hgood.all_zero (i := 0) (by decide) (by simpa using hbzero)
      have hb1 : b (n + 1) = 0 := by
        simpa only [Nat.add_zero, Nat.add_assoc] using hall.2.1
      have hb_eq : b n = b (n + 1) := by rw [hbzero, hb1]
      have hq : a n = a (n + 1) := by
        dsimp only [a]
        exact_mod_cast hb_eq
      exact hno n hq
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hW : W4Rat a := ⟨⟨p, hp, haper⟩, hpos, hW4⟩
  have hnd : ∀ n : ℕ,
      ¬ AllDistinct4 (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) :=
    fun n => not_allDistinct_of_NFD5 hW5 hpos hno hNFD n
  have hS : ∀ n : ℕ, IsTypeSQ a n := by
    intro n
    rcases hasWindowType_of_not_allDistinct_rat hno (hnd n) with hL | hR | hS
    · exact (not_L_of_NFD5_BW5 hW hW5 hno hNFD hBW hSP2 n hL).elim
    · exact (not_R_of_NFD5_BW5 hW hW5 hno hNFD hBW hSP2 n hR).elim
    · exact hS
  have h3w : ∀ s : ℕ,
      w ⟨(s + 3) % p, Nat.mod_lt _ hp⟩ = w ⟨s % p, Nat.mod_lt _ hp⟩ := by
    intro s
    have hs := hS s
    have hs' : a (s + 3) = a s := hs.symm
    dsimp only [a, b, ext] at hs'
    exact_mod_cast hs'
  have hp_le3 : p ≤ 3 := least 3 (by decide) h3w
  have hDle : (p + 1) * (2 * p + 1) * (3 * p + 1) ≤ 280 := by
    have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases hp_cases with h | h | h <;> rw [h] <;> norm_num
  have hsqi : ∀ n k : ℕ, 1 ≤ k →
      k ≤ (p + 1) * (2 * p + 1) * (3 * p + 1) →
      ∃ m : ℤ, ∑ i ∈ Finset.range k, b (n + i) = k * m ^ 2 := by
    intro n k hk hkD
    exact hbW n k hk (hkD.trans hDle)
  have hconst : ∀ n, b n = b 0 :=
    SiteR1.constant_of_period_bound hp hbper hsqi
  apply hnc
  intro s
  have h := hconst s
  have h0 : b 0 = w ⟨0, hp⟩ := by simp [b, ext]
  have hs : b s = w ⟨s % p, Nat.mod_lt s hp⟩ := rfl
  rw [← hs, h, h0]

/-- The external `R1.H1` follows from the finite H1 inputs `NFD_5` and `BW5`. -/
theorem H1_of_NFD5_BW5 (hNFD : NFD_5) (hBW : BW5) (hSP2 : SP2) :
    SiteR1.RH1 :=
  (H1_iff_exists_P).mpr ⟨280, P_280_of_NFD5_BW5 hNFD hBW hSP2⟩

/-! ## Integer window analysis for the escaping half -/

private lemma isSquare_five_of_windowSquares_int {a : ℕ → ℤ}
    (hwin : WindowSquares 5 a) (n : ℕ) :
    IsSquare (((a n : ℚ) + (a (n + 1) : ℚ) + (a (n + 2) : ℚ) +
      (a (n + 3) : ℚ) + (a (n + 4) : ℚ)) / 5) := by
  obtain ⟨m, hm⟩ := hwin n 5 (by decide) (by decide)
  have hq : ((a n : ℚ) + (a (n + 1) : ℚ) + (a (n + 2) : ℚ) +
      (a (n + 3) : ℚ) + (a (n + 4) : ℚ)) = 5 * (m : ℚ) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hm
    push_cast at this
    simpa [Finset.sum_range_succ] using this
  rw [isSquare_iff_exists_sq]
  exact ⟨(m : ℚ), by rw [hq]; ring⟩

/-- A positive integer `W_5` window is a rational good five-block. -/
private lemma goodBlock5_of_windowSquares_int {a : ℕ → ℤ}
    (hwin : WindowSquares 5 a) (hpos : ∀ n, 0 < a n) (n : ℕ) :
    GoodBlock5 (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) (a (n + 4)) := by
  have hwin4 : WindowSquares 4 a := fun s k hk hk4 => hwin s k hk (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hpos n
  · exact_mod_cast hpos (n + 1)
  · exact_mod_cast hpos (n + 2)
  · exact_mod_cast hpos (n + 3)
  · exact_mod_cast hpos (n + 4)
  · exact isSquare_entry_int_of_window hwin4 n
  · exact isSquare_entry_int_of_window hwin4 (n + 1)
  · exact isSquare_entry_int_of_window hwin4 (n + 2)
  · exact isSquare_entry_int_of_window hwin4 (n + 3)
  · exact isSquare_entry_int_of_window hwin4 (n + 4)
  · exact isSquare_pair_int_of_window hwin4 n
  · exact isSquare_pair_int_of_window hwin4 (n + 1)
  · exact isSquare_pair_int_of_window hwin4 (n + 2)
  · exact isSquare_pair_int_of_window hwin4 (n + 3)
  · exact isSquare_triple_int_of_window hwin4 n
  · exact isSquare_triple_int_of_window hwin4 (n + 1)
  · exact isSquare_triple_int_of_window hwin4 (n + 2)
  · exact isSquare_quad_int_of_window hwin4 n
  · exact isSquare_quad_int_of_window hwin4 (n + 1)
  · exact isSquare_five_of_windowSquares_int hwin n

/-- `NFD_5` forbids a `D` four-window in an integer `W_5` word. -/
private lemma not_allDistinct4Z_of_NFD5 {a : ℕ → ℤ} (hwin5 : WindowSquares 5 a)
    (hpos : ∀ n, 0 < a n) (hno : ∀ n, a n ≠ a (n + 1))
    (hNFD : NFD_5) (n : ℕ) :
    ¬ AllDistinct4Z (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) := by
  intro hD
  have hg : GoodBlock5 (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) (a (n + 4)) :=
    goodBlock5_of_windowSquares_int hwin5 hpos n
  have h01 : (a n : ℚ) ≠ (a (n + 1) : ℚ) := by
    intro h
    exact hno n (by exact_mod_cast h)
  have h12 : (a (n + 1) : ℚ) ≠ (a (n + 2) : ℚ) := by
    intro h
    exact hno (n + 1) (by exact_mod_cast h)
  have h23 : (a (n + 2) : ℚ) ≠ (a (n + 3) : ℚ) := by
    intro h
    exact hno (n + 2) (by exact_mod_cast h)
  have h34 : (a (n + 3) : ℚ) ≠ (a (n + 4) : ℚ) := by
    intro h
    exact hno (n + 3) (by exact_mod_cast h)
  have hDq : AllDistinct4 (a n : ℚ) (a (n + 1) : ℚ) (a (n + 2) : ℚ)
      (a (n + 3) : ℚ) := by
    rcases hD with ⟨h01z, h02z, h03z, h12z, h13z, h23z⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast h01z
    · exact_mod_cast h02z
    · exact_mod_cast h03z
    · exact_mod_cast h12z
    · exact_mod_cast h13z
    · exact_mod_cast h23z
  exact hNFD (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) (a (n + 4)) hg
    h01 h12 h23 h34 hDq

/-- An integer `L` window followed by an integer `R` window yields a nonconstant
good five-block `(A,B,A,C,A)`, contradicting `BW5`. -/
private lemma not_L_to_R_of_BW5_int {a : ℕ → ℤ} (hwin : WindowSquares 5 a)
    (hpos : ∀ n, 0 < a n) (hno : ∀ n, a n ≠ a (n + 1)) (hBW : BW5)
    (n : ℕ) (hL : IsTypeL a n) (hR : IsTypeR a (n + 1)) : False := by
  let A : ℚ := (a n : ℚ)
  let B : ℚ := (a (n + 1) : ℚ)
  let C : ℚ := (a (n + 3) : ℚ)
  have hA2 : (a (n + 2) : ℚ) = A := by
    dsimp only [A]
    exact_mod_cast hL.symm
  have hA4 : (a (n + 4) : ℚ) = A := by
    have hR' : a (n + 2) = a (n + 4) := hR
    calc
      (a (n + 4) : ℚ) = (a (n + 2) : ℚ) := by exact_mod_cast hR'.symm
      _ = A := hA2
  have hg : GoodBlock5 A B A C A := by
    have h := goodBlock5_of_windowSquares_int hwin hpos n
    simpa only [A, B, C, hA2, hA4] using h
  have hwin4 : WindowSquares 4 a := fun s k hk hk4 => hwin s k hk (by omega)
  have hBA : B ≠ A := by
    intro h
    have hq : (a n : ℚ) = (a (n + 1) : ℚ) := by simpa only [A, B] using h.symm
    exact hno n (by exact_mod_cast hq)
  have hAC : A ≠ C := by
    intro h
    have hq : (a (n + 2) : ℚ) = (a (n + 3) : ℚ) := by
      calc
        (a (n + 2) : ℚ) = A := hA2
        _ = C := h
    exact hno (n + 2) (by exact_mod_cast hq)
  have hCA : C ≠ A := fun h => hAC h.symm
  have hBC : B ≠ C := by
    intro h
    have hz : a (n + 1) = a (n + 3) := by
      have hq : (a (n + 1) : ℚ) = (a (n + 3) : ℚ) := by
        simpa only [B, C] using h
      exact_mod_cast hq
    have hRn : IsTypeR a n := by
      dsimp [IsTypeR]
      exact hz
    exact (not_both_LR hwin4 hpos hno n ⟨hL, hRn⟩).elim
  exact (bw5_iff_block.mp hBW) A B C hg hBA hCA hBC

/-- An integer `S` window followed by an integer `R` window gives `SRLS2Raw`
after scaling by the positive square `A = a m`. -/
private lemma srls2Raw_of_S_R_int {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (hpos : ∀ n, 0 < a n) (m : ℕ) (hS : IsTypeS a m) (hR : IsTypeR a (m + 1)) :
    SRLS2Raw (a (m + 1) / a m : ℚ) (a (m + 2) / a m : ℚ) := by
  let A : ℚ := (a m : ℚ)
  let B : ℚ := (a (m + 1) : ℚ)
  let C : ℚ := (a (m + 2) : ℚ)
  have hA3 : (a (m + 3) : ℚ) = A := by
    dsimp only [A]
    exact_mod_cast hS.symm
  have hC4 : (a (m + 4) : ℚ) = C := by
    have hR' : a (m + 2) = a (m + 4) := hR
    dsimp only [C]
    exact_mod_cast hR'.symm
  have hg0 : GoodBlock A B C A := by
    have h := goodBlock_of_windowSquares_int hwin hpos m
    simpa only [A, B, C, hA3] using h
  have hg1 : GoodBlock B C A C := by
    have h := goodBlock_of_windowSquares_int hwin hpos (m + 1)
    simpa only [A, B, C, hA3, hC4] using h
  have hApos : 0 < A := by dsimp only [A]; exact_mod_cast hpos m
  have hBpos : 0 < B := by dsimp only [B]; exact_mod_cast hpos (m + 1)
  have hCpos : 0 < C := by dsimp only [C]; exact_mod_cast hpos (m + 2)
  rcases hg0 with
    ⟨_, _, _, _, hAsq, hBsq, hCsq, _, hAB, hBC, hCA, hABC, _, hABCA⟩
  rcases hg1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCAC, hBACC⟩
  refine ⟨div_pos hBpos hApos, div_pos hCpos hApos, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact hBsq.div hAsq
  · exact hCsq.div hAsq
  · have hEq : (1 + C / A) / 2 = ((C + A) / 2) / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hEq]
    exact hCA.div hAsq
  · have hEq : (1 + 2 * (C / A)) / 3 = ((C + A + C) / 3) / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hEq]
    exact hCAC.div hAsq
  · have hEq : (1 + B / A) / 2 = ((A + B) / 2) / A := by
      field_simp [ne_of_gt hApos]
    rw [hEq]
    exact hAB.div hAsq
  · have hEq : (B / A + C / A) / 2 = ((B + C) / 2) / A := by
      field_simp [ne_of_gt hApos]
    rw [hEq]
    exact hBC.div hAsq
  · have hEq : (1 + B / A + C / A) / 3 = ((A + B + C) / 3) / A := by
      field_simp [ne_of_gt hApos]
    rw [hEq]
    exact hABC.div hAsq
  · have hEq : (2 + B / A + C / A) / 4 = ((A + B + C + A) / 4) / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hEq]
    exact hABCA.div hAsq
  · have hEq : (1 + B / A + 2 * (C / A)) / 4 = ((B + C + A + C) / 4) / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hEq]
    exact hBACC.div hAsq

/-- If a nonnegative integer `W_4` sequence has no adjacent equal pair, then all
entries are positive. -/
private lemma pos_of_windowSquares_noAdj {a : ℕ → ℤ} (hwin : WindowSquares 4 a)
    (hno : ∀ n, a n ≠ a (n + 1)) : ∀ n, 0 < a n := by
  intro n
  obtain ⟨m, hm⟩ := hwin n 1 (by decide) (by norm_num)
  have han : a n = m ^ 2 := by simpa using hm
  have hnonneg : 0 ≤ a n := by
    rw [han]
    positivity
  have hne : a n ≠ 0 := by
    intro hzero
    have hgood : H1ImplicationHunt.Good (fun t : ℕ => a (n + t)) := by
      intro s k hk hks
      have hk4 : k ≤ 4 := by omega
      obtain ⟨m, hm⟩ := hwin (n + s) k hk (by omega)
      exact ⟨m, by simpa only [Nat.add_assoc] using hm⟩
    have hall := hgood.all_zero (i := 0) (by decide) (by simpa using hzero)
    have h1 : a (n + 1) = 0 := by
      simpa only [Nat.add_zero, Nat.add_assoc] using hall.2.1
    exact hno n (by rw [hzero, h1])
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- In an escaping positive integer `W_5` sequence, `NFD_5` and `BW5` exclude
every `R` window at index `n ≥ 1`. -/
private lemma not_R_of_NFD5_BW5_int {a : ℕ → ℤ} (hwin4 : WindowSquares 4 a)
    (hwin5 : WindowSquares 5 a) (hpos : ∀ n, 0 < a n)
    (hno : ∀ n, a n ≠ a (n + 1)) (hNFD : NFD_5) (hBW : BW5) (hSP2 : SP2) :
    ∀ n : ℕ, 1 ≤ n → ¬ IsTypeR a n := by
  intro n hn hR
  let m : ℕ := n - 1
  have hm : m + 1 = n := by dsimp only [m]; omega
  have hnd : ¬ AllDistinct4Z (a m) (a (m + 1)) (a (m + 2)) (a (m + 3)) :=
    not_allDistinct4Z_of_NFD5 hwin5 hpos hno hNFD m
  have htyp := hasWindowType_of_not_allDistinct hno hnd
  have hRnext : IsTypeR a (m + 1) := by simpa only [hm] using hR
  rcases htyp with hL | hRm | hSm
  · exact not_L_to_R_of_BW5_int hwin5 hpos hno hBW m hL hRnext
  · have hLn : IsTypeL a (m + 1) := hRm
    exact (not_both_LR hwin4 hpos hno (m + 1) ⟨hLn, hRnext⟩).elim
  · have hRaw : SRLS2Raw (a (m + 1) / a m : ℚ) (a (m + 2) / a m : ℚ) :=
      srls2Raw_of_S_R_int hwin4 hpos m hSm hRnext
    obtain ⟨hB1, _⟩ := srls2Raw_eq_one_of_SP2 hSP2 hRaw
    have hAne : (a m : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos m))
    have hEqQ : (a (m + 1) : ℚ) = (a m : ℚ) := by
      have h := hB1
      field_simp [hAne] at h
      exact h
    have hAdj : a (m + 1) = a m := by exact_mod_cast hEqQ
    exact hno m hAdj.symm

/-- `NFD_5` and `BW5` imply `NE 5`: no escaping integer `W_5` sequence. -/
theorem NE5_of_NFD5_BW5 (hNFD : NFD_5) (hBW : BW5) (hSP2 : SP2) :
    NE 5 := by
  intro a hwin hesc
  have hwin4 : WindowSquares 4 a := fun n k hk hk4 => hwin n k hk (by omega)
  have hno : ∀ n, a n ≠ a (n + 1) := by
    intro n hn
    have hconst : ∀ m, a m = a 0 := constant_of_adjacent_equal hSP2 hwin4 hn
    obtain ⟨N, hN⟩ := hesc (3 * a 0)
    have h := hN N le_rfl
    rw [hconst N, hconst (N + 1), hconst (N + 2)] at h
    linarith
  have hpos : ∀ n, 0 < a n := pos_of_windowSquares_noAdj hwin4 hno
  have hRno := not_R_of_NFD5_BW5_int hwin4 hwin hpos hno hNFD hBW hSP2
  have hLno : ∀ n : ℕ, 2 ≤ n → ¬ IsTypeL a n := by
    intro n hn hL
    have hRm : IsTypeR a (n - 1) := by
      dsimp only [IsTypeR]
      have h1 : n - 1 + 1 = n := by omega
      have h2 : n - 1 + 3 = n + 2 := by omega
      rw [h1, h2]
      exact hL
    exact hRno (n - 1) (by omega) hRm
  have hS : ∀ n : ℕ, 2 ≤ n → IsTypeS a n := by
    intro n hn
    by_cases hD : AllDistinct4Z (a n) (a (n + 1)) (a (n + 2)) (a (n + 3))
    · exact (not_allDistinct4Z_of_NFD5 hwin hpos hno hNFD n hD).elim
    · have htyp := hasWindowType_of_not_allDistinct hno hD
      rcases htyp with hL | hR | hS
      · exact (hLno n hn hL).elim
      · exact (hRno n (by omega) hR).elim
      · exact hS
  have hstep : ∀ n : ℕ, 2 ≤ n → a (n + 3) = a n := fun n hn => (hS n hn).symm
  have htriple : ∀ n : ℕ, 2 ≤ n →
      a n + a (n + 1) + a (n + 2) = a 2 + a 3 + a 4 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | _ | k
      · omega
      · norm_num
      · have hprev : a (k + 2) + a (k + 3) + a (k + 4) = a 2 + a 3 + a 4 :=
          ih (by omega)
        have hs : a (k + 5) = a (k + 2) := hstep (k + 2) (by omega)
        rw [hs]
        linarith
  obtain ⟨N, hN⟩ := hesc (a 2 + a 3 + a 4)
  have h := hN (max N 2) (le_max_left N 2)
  rw [htriple (max N 2) (le_max_right N 2)] at h
  linarith

/-- The external `R1.H2` follows from the finite H2 inputs `NFD_5` and `BW5`. -/
theorem H2_of_NFD5_BW5 (hNFD : NFD_5) (hBW : BW5) (hSP2 : SP2) :
    SiteR1.RH2 := by
  have hNE5 : NE 5 := NE5_of_NFD5_BW5 hNFD hBW hSP2
  have hNE11 : NE 11 :=
    NE_mono (by decide : 5 ≤ 11) hNE5
  exact H2_iff_exists_NE_above.mpr
    ⟨11, le_rfl, hNE11⟩

/-- The clean finite package `NFD_5 ∧ BW5` implies the root target via the
external `R1.main` bridge. -/
theorem root_of_NFD5_BW5 (hNFD : NFD_5) (hBW : BW5) (hSP2 : SP2) :
    type_of% @OMA.S_mo_152689.main :=
  SiteR1.bridge (H1_of_NFD5_BW5 hNFD hBW hSP2) (H2_of_NFD5_BW5 hNFD hBW hSP2)



/-! ## The reduction hypotheses and the root theorem

`H1` and `H2` are the public, fully expanded forms of the offline definitions
`NFD_5` and `BW5`; `H3` is the two-spike product theorem `SP2`. -/

def H1 : Prop :=
  ∀ A B C D E : ℚ,
    (0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧
      IsSquare A ∧ IsSquare B ∧ IsSquare C ∧ IsSquare D ∧ IsSquare E ∧
      IsSquare ((A + B) / 2) ∧ IsSquare ((B + C) / 2) ∧
        IsSquare ((C + D) / 2) ∧ IsSquare ((D + E) / 2) ∧
      IsSquare ((A + B + C) / 3) ∧ IsSquare ((B + C + D) / 3) ∧
        IsSquare ((C + D + E) / 3) ∧
      IsSquare ((A + B + C + D) / 4) ∧ IsSquare ((B + C + D + E) / 4) ∧
      IsSquare ((A + B + C + D + E) / 5)) →
    A ≠ B → B ≠ C → C ≠ D → D ≠ E →
    ¬ (A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D)

def H2 : Prop :=
  ∀ v w : ℚ,
    (0 < v ∧ IsSquare v ∧ IsSquare ((v + 1) / 2) ∧ IsSquare ((v + 2) / 3)) →
    (0 < w ∧ IsSquare w ∧ IsSquare ((w + 1) / 2) ∧ IsSquare ((w + 2) / 3)) →
    v ≠ 1 → w ≠ 1 → v ≠ w →
    ¬ (IsSquare ((1 + v + w) / 3) ∧ IsSquare ((2 + v + w) / 4) ∧
      IsSquare ((3 + v + w) / 5))

def H3 : Prop :=
  ∀ v s : ℚ,
    (0 < v ∧ IsSquare v ∧ IsSquare ((v + 1) / 2) ∧ IsSquare ((v + 2) / 3)) →
    (0 < s ∧ IsSquare s ∧ IsSquare ((s + 1) / 2) ∧ IsSquare ((s + 2) / 3)) →
    IsSquare (2 - v * s) → v = 1 ∧ s = 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_152689.main := by
  intro h1 h2 h3
  exact root_of_NFD5_BW5 h1 h2 h3

end OMA.R_mo_152689_R3
