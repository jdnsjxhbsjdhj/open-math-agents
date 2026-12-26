import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean

/-!
# Eliminating `p1 = 107, p2 = 131` (all `p3`) in `ω(m) = 6`

Proof of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3` using the 6-modulus `expGe2Mod` (`3, 7, 19, 31, 43, 67`)
in `checkP6Loop` and `p3 ≥ 191` upper-bound cutoff.
-/

open ArithmeticFunction

private abbrev B : ℕ := 1000000000000

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma zmul_mod {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = ((((a * b) % q : ℕ) : ZMod q)) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma euler_bad_211 : (3 : ZMod 211) ^ ((211 - 1) / 2) ≠ 1 := by
  have : NeZero 211 := ⟨by norm_num⟩
  have p2 : (3 : ZMod 211) ^ 2 = (9 : ZMod 211) := by
    rw [sq]; exact zmul_mod (by decide : (3 * 3) % 211 = 9)
  have p4 : (3 : ZMod 211) ^ 4 = (81 : ZMod 211) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, p2]
    exact zmul_mod (by decide : (9 * 9) % 211 = 81)
  have p8 : (3 : ZMod 211) ^ 8 = (20 : ZMod 211) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, p4]
    exact zmul_mod (by decide : (81 * 81) % 211 = 20)
  have p16 : (3 : ZMod 211) ^ 16 = (189 : ZMod 211) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, p8]
    exact zmul_mod (by decide : (20 * 20) % 211 = 189)
  have p32 : (3 : ZMod 211) ^ 32 = (62 : ZMod 211) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, p16]
    exact zmul_mod (by decide : (189 * 189) % 211 = 62)
  have p64 : (3 : ZMod 211) ^ 64 = (46 : ZMod 211) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, p32]
    exact zmul_mod (by decide : (62 * 62) % 211 = 46)
  have hval : (3 : ZMod 211) ^ ((211 - 1) / 2) = (210 : ZMod 211) := by
    have hexp : (211 - 1) / 2 = 1 + 8 + 32 + 64 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_one, p8, p32, p64]
    rw [show (3 : ZMod 211) * (20 : ZMod 211) = (60 : ZMod 211) from
      zmul_mod (by decide : (3 * 20) % 211 = 60)]
    rw [show (60 : ZMod 211) * (62 : ZMod 211) = (133 : ZMod 211) from
      zmul_mod (by decide : (60 * 62) % 211 = 133)]
    exact zmul_mod (by decide : (133 * 46) % 211 = 210)
  intro h
  rw [hval] at h
  change ((210 : ℕ) : ZMod 211) = ((1 : ℕ) : ZMod 211) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma five_dvd_sigma_four {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1) :
    5 ∣ sigma 1 (p ^ 4) := by
  have hval : sigma 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 4 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [hp1, hp5]
    ring
  rw [hval]
  have hpow : ∀ k : ℕ, p ^ k % 5 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hmod]
  apply Nat.dvd_of_mod_eq_zero
  have h2 := hpow 2
  have h3 := hpow 3
  have h4 := hpow 4
  omega

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) < p * p ^ k := by
  rw [mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  have hpos : 0 < p * p ^ k := Nat.mul_pos hp.pos (pow_pos hp.pos k)
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) ≤ p * p ^ k :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_prime_pow_mul_sub_le p (2 * e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha := mul_sub_one_sigma_prime_pow p a hp
  have hb := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]; ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]; ring

private lemma prime_pow_sigma_lower6 {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 6 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp7 : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
  zify [hp1, hp7]; ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hval : sigma 1 (p ^ (2 * 1)) = p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 2 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [hp1, hp3]; ring
  rw [hval, mul_comm]

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private def lbStep (L num den : ℕ) : ℕ := (L * num) / den

private def ubStep (U num den : ℕ) : ℕ := (U * num + den - 1) / den

private lemma lbStep_spec {L A SA num den X SX : ℕ}
    (hL : L * A ≤ B * SA) (hX : num * X ≤ den * SX) (hden : 0 < den) :
    lbStep L num den * (A * X) ≤ B * (SA * SX) := by
  have hdiv : lbStep L num den * den ≤ L * num := Nat.div_mul_le_self (L * num) den
  have hmul : lbStep L num den * (A * X) * den ≤ B * (SA * SX) * den := by
    calc lbStep L num den * (A * X) * den
        = (lbStep L num den * den) * (A * X) := by ring
      _ ≤ (L * num) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = (L * A) * (num * X) := by ring
      _ ≤ (B * SA) * (den * SX) := Nat.mul_le_mul hL hX
      _ = B * (SA * SX) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hden

private lemma ubStep_spec {U A SA num den X SX : ℕ}
    (hU : B * SA ≤ U * A) (hX : den * SX ≤ num * X) (hden : 0 < den) :
    B * (SA * SX) ≤ ubStep U num den * (A * X) := by
  have hdiv : U * num ≤ ubStep U num den * den := by
    unfold ubStep
    have hdm := Nat.div_add_mod (U * num + den - 1) den
    have hlt := Nat.mod_lt (U * num + den - 1) hden
    have hcomm : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den :=
      mul_comm _ _
    omega
  have hmul : B * (SA * SX) * den ≤ ubStep U num den * (A * X) * den := by
    calc B * (SA * SX) * den
        = (B * SA) * (den * SX) := by ring
      _ ≤ (U * A) * (num * X) := Nat.mul_le_mul hU hX
      _ = (U * num) * (A * X) := by ring
      _ ≤ (ubStep U num den * den) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = ubStep U num den * (A * X) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hden

private lemma elim_lower27 {m N D : ℕ} (hm0 : m ≠ 0) (hD : 0 < D)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by omega
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [heq]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : M * sigma 1 (m ^ 2) < N * m ^ 2) :
    27 * M ≤ 26 * N := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (M * sigma 1 (m ^ 2)) := by ring
      _ < 26 * (N * m ^ 2) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [h27m]; ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private def expGe2Mod (p : ℕ) : Bool :=
  p % 3 == 1 || p % 7 == 2 || p % 7 == 4 ||
  p % 19 == 7 || p % 19 == 11 ||
  p % 31 == 5 || p % 31 == 25 ||
  p % 43 == 6 || p % 43 == 36 ||
  p % 67 == 29 || p % 67 == 37

private def allOdd (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else allOdd f hi d lo && allOdd f hi d (lo + 2 ^ (d + 1))

private lemma of_allOdd {f : ℕ → Bool} {hi : ℕ} :
    ∀ (d lo p : ℕ), allOdd f hi d lo = true →
      lo ≤ p → p < lo + 2 ^ (d + 1) → lo % 2 = p % 2 → p < hi →
      f p = true := by
  intro d
  induction d with
  | zero =>
    intro lo p h hlo hpow hpar hhi
    have heq : p = lo := by omega
    subst heq
    simp only [allOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [allOdd, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ (d + 1)
    · exact ih lo p h.1 hlo hlt hpar hhi
    · have hpow' : p < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p h.2 (by omega) hpow' hpar' hhi

private def checkP6Loop (L p5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) then true
    else (hasSmallDiv u smallDivs ||
      (expGe2Mod u && decide (27 * B * u ^ 4 ≤ 26 * L * (u ^ 4 + u ^ 3 + u ^ 2 + u + 1)))) &&
      checkP6Loop L p5 fuel (u - 2)

private lemma false_of_checkP6Loop {L p5 p6 e6 : ℕ}
    (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 2)
    (hlo4 : 2 ≤ e6 → 26 * L * (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 4) :
    ∀ (fuel u : ℕ), p6 ≤ u → u % 2 = 1 → checkP6Loop L p5 fuel u = true → False := by
  intro fuel
  induction fuel with
  | zero => intro u _ _ h; simp [checkP6Loop] at h
  | succ fuel ih =>
    intro u hpu huo hchk
    unfold checkP6Loop at hchk
    have hnotle : ¬ u ≤ p5 := by omega
    simp only [hnotle, ↓reduceIte] at hchk
    have hfail : ¬ (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) := by
      apply not_le_of_gt
      have hq := quad_ratio_mono hpu
      have h1 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 ≤ 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by
        calc 26 * L * (u ^ 2 + u + 1) * p6 ^ 2
            = (26 * L) * ((u ^ 2 + u + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * L) * (u ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by ring
      have h2 : 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 < 27 * B * p6 ^ 2 * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpu) 2)
      have h3 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 < 27 * B * u ^ 2 * p6 ^ 2 := by
        have : 27 * B * p6 ^ 2 * u ^ 2 = 27 * B * u ^ 2 * p6 ^ 2 := by ring
        exact lt_of_le_of_lt h1 (this ▸ h2)
      exact Nat.lt_of_mul_lt_mul_right h3
    have hfail' : decide (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) = false :=
      decide_eq_false hfail
    rw [hfail'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hchk
    have hne : p6 ≠ u := by
      intro hequ
      subst hequ
      rcases hchk.1 with hdiv | ⟨hmod, hle4⟩
      · exact not_prime_of_hasSmallDiv hdiv smallDivs_ge2 hp6
      · exact absurd hle4 (not_le_of_gt (hlo4 (hge2_6 hmod)))
    have h2u : 2 < u := by have := hp6.two_le; omega
    exact ih (u - 2) (by omega) (by omega) hchk.2

private def checkP6 (U L p5 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L) then true
  else if decide (27 * B ≤ 26 * U) then false
  else
    let hi := (27 * B) / (27 * B - 26 * U)
    let u := if hi % 2 == 0 then hi - 1 else hi
    checkP6Loop L p5 16 u

private lemma false_of_checkP6 {m A SA p5 p6 e6 U L : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6) (he6 : 1 ≤ e6)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU : B * SA ≤ U * A) (hL : L * A ≤ B * SA)
    (hm2 : m ^ 2 = A * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP6 U L p5 = true) : False := by
  unfold checkP6 at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L
  · have hself : p6 ^ (2 * e6) ≤ sigma 1 (p6 ^ (2 * e6)) :=
      self_le_sigma_one (pow_ne_zero _ hp6.ne_zero)
    have hcomb : L * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L * m ^ 2 = (L * A) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ (B * SA) * sigma 1 (p6 ^ (2 * e6)) := Nat.mul_le_mul hL hself
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hApos : 0 < A := by omega
  have hUpos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, zero_mul] at hU
    have hSApos : 0 < SA := by
      have hm2pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
      have hsigpos : 0 < sigma 1 (m ^ 2) :=
        lt_of_lt_of_le hm2pos (self_le_sigma_one (pow_ne_zero 2 hm0))
      rw [hsig] at hsigpos
      exact Nat.pos_of_mul_pos_right hsigpos
    have : 0 < B * SA := Nat.mul_pos (by decide) hSApos
    omega
  have hstrict : (B * (p6 - 1)) * sigma 1 (m ^ 2) < (U * p6) * m ^ 2 := by
    have hlt6 := sigma_prime_pow_mul_sub_lt p6 (2 * e6) hp6
    calc (B * (p6 - 1)) * sigma 1 (m ^ 2)
        = (B * SA) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
      _ ≤ (U * A) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul_right _ hU
      _ < (U * A) * (p6 * p6 ^ (2 * e6)) :=
          Nat.mul_lt_mul_of_pos_left hlt6 (Nat.mul_pos hUpos hApos)
      _ = (U * p6) * m ^ 2 := by rw [hm2]; ring
  have hMlt : B * (p6 - 1) < m ^ 2 := by
    have h6le : p6 - 1 ≤ p6 ^ (2 * e6) :=
      le_trans (Nat.sub_le p6 1) (Nat.le_self_pow (by omega) p6)
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le hBA h6le (pow_pos hp6.pos _)
  have hup : 27 * B * (p6 - 1) ≤ 26 * U * p6 := by
    have := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [this]
  have hden_pos : 0 < 27 * B - 26 * U := by omega
  have hmul : (27 * B - 26 * U) * p6 ≤ 27 * B := by
    have hp6_1 : 1 ≤ p6 := hp6.one_le
    have hgt : 26 * U ≤ 27 * B := by omega
    zify [hp6_1, hgt] at hup ⊢
    nlinarith only [hup]
  set hi := (27 * B) / (27 * B - 26 * U)
  have hp6_hi : p6 ≤ hi := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if hi % 2 == 0 then hi - 1 else hi
  have hp6_u : p6 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp6_hi
  have hu_odd : u % 2 = 1 := by
    have : 2 ≤ hi := le_trans hp6.two_le hp6_hi
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · simp only [beq_iff_eq] at hev; omega
  have hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 2 := by
    by_contra hge
    have hl6 := prime_pow_sigma_lower2 hp6 he6
    have hcomb : (L * (p6 ^ 2 + p6 + 1)) * m ^ 2 ≤ (B * p6 ^ 2) * sigma 1 (m ^ 2) := by
      calc (L * (p6 ^ 2 + p6 + 1)) * m ^ 2
          = (L * A) * ((p6 ^ 2 + p6 + 1) * p6 ^ (2 * e6)) := by rw [hm2]; ring
        _ ≤ (B * SA) * (p6 ^ 2 * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul hL hl6
        _ = (B * p6 ^ 2) * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (Nat.mul_pos (by decide) (pow_pos hp6.pos 2)) heq hcomb
      (by linarith only [Nat.le_of_not_lt hge])
  have hlo4 : 2 ≤ e6 → 26 * L * (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 4 := by
    intro he6_2
    by_contra hge
    have hl6 := prime_pow_sigma_lower4 hp6 he6_2
    have hcomb : (L * (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1)) * m ^ 2 ≤ (B * p6 ^ 4) * sigma 1 (m ^ 2) := by
      calc (L * (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1)) * m ^ 2
          = (L * A) * ((p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1) * p6 ^ (2 * e6)) := by rw [hm2]; ring
        _ ≤ (B * SA) * (p6 ^ 4 * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul hL hl6
        _ = (B * p6 ^ 4) * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (Nat.mul_pos (by decide) (pow_pos hp6.pos 4)) heq hcomb
      (by linarith only [Nat.le_of_not_lt hge])
  exact false_of_checkP6Loop hp6 hp6o h56 hge2_6 hlo hlo4 16 u hp6_u hu_odd hchk

private def p5Elim (U4 L4 p5 : ℕ) : Bool :=
  if hasSmallDiv p5 smallDivs then true
  else
    let s1 := p5 ^ 2 + p5 + 1
    let k1 := p5 ^ 2
    let s2 := p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k2 := p5 ^ 4
    let U5 := ubStep U4 p5 (p5 - 1)
    if expGe2Mod p5 then
      checkP6 U5 (lbStep L4 s2 k2) p5
    else
      let L5 := lbStep L4 s1 k1
      if checkP6 U5 L5 p5 then true
      else
        checkP6 (ubStep U4 s1 k1) L5 p5 &&
        checkP6 U5 (lbStep L4 s2 k2) p5

private lemma false_of_p5Elim {m A SA p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1)
    (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p5Elim U4 L4 p5 = true) : False := by
  unfold p5Elim at hchk
  by_cases hdiv : hasSmallDiv p5 smallDivs = true
  · exact absurd hp5 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p5 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA5 : B < A * p5 ^ (2 * e5) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp5.pos _))
  have hp5_sub_pos : 0 < p5 - 1 := by have := hp5.two_le; omega
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * e5) hp5) hp5_sub_pos
  by_cases hmod : expGe2Mod p5 = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he5_2 := hge2_5 hmod
    have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
    exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hge2_6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk
  · have hmod' : expGe2Mod p5 = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL5_1 := lbStep_spec hL4 (prime_pow_sigma_lower2 hp5 he5) (pow_pos hp5.pos 2)
    by_cases hfast : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = true
    · exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hge2_6 hBA5 hU5_gen hL5_1 hm2 hsig heq hfast
    have hfast' : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he5_1 : e5 = 1
    · have hU5_1 := ubStep_spec hU4 (prime_pow_sigma_ub1 hp5 he5_1) (pow_pos hp5.pos 2)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hge2_6 hBA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
    · have he5_2 : 2 ≤ e5 := by omega
      have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hge2_6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk.2

private def checkP5Range (U4 L4 p4 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L4) then true
  else if decide (27 * B ≤ 26 * U4) then false
  else
    let h := 27 * B - 26 * U4
    let M0 := max (p4 + 2) ((52 * U4) / h + 2)
    let M1 := if M0 % 2 == 0 then M0 + 1 else M0
    let M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * B * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
    decide (2 ≤ M) &&
    decide (26 * U4 * M * (M + 2) < 27 * B * (M - 1) * (M + 1)) &&
    decide (M ≤ p4 + 2 + 2 ^ 10) &&
    allOdd (p5Elim U4 L4) M 9 (p4 + 2)

private lemma false_of_checkP5Range {m A SA p4 p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5Range U4 L4 p4 = true) : False := by
  unfold checkP5Range at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L4
  · have h5 := self_le_sigma_one (pow_ne_zero (2 * e5) hp5.ne_zero)
    have h6 := self_le_sigma_one (pow_ne_zero (2 * e6) hp6.ne_zero)
    have hcomb : L4 * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L4 * m ^ 2 = ((L4 * A) * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ ((B * SA) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hL4 h5) h6
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L4) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U4
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U4) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set h := 27 * B - 26 * U4
  set M0 := max (p4 + 2) ((52 * U4) / h + 2)
  set M1 := if M0 % 2 == 0 then M0 + 1 else M0
  set M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * B * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hM2, hMub⟩, hMcov⟩, hall⟩
  have hp5_lt : p5 < M := by
    by_contra hge
    have hp5M : M ≤ p5 := by omega
    have hp6M : M + 2 ≤ p6 := by omega
    have hu5 := up_mono (e := e5) hp5 (by omega) hp5M
    have hu6 := up_mono (e := e6) hp6 (by omega) hp6M
    have hU : (B * (M - 1) * (M + 1)) * sigma 1 (m ^ 2) ≤ (U4 * M * (M + 2)) * m ^ 2 := by
      calc (B * (M - 1) * (M + 1)) * sigma 1 (m ^ 2)
          = ((B * SA) * ((M - 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M + 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ ((U4 * A) * (M * p5 ^ (2 * e5))) * ((M + 2) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hU4 hu5) hu6
        _ = (U4 * M * (M + 2)) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * (M - 1) * (M + 1) < m ^ 2 := by
      have h5le : M - 1 ≤ p5 ^ (2 * e5) :=
        le_trans (le_trans (Nat.sub_le M 1) hp5M) (Nat.le_self_pow (by omega) p5)
      have h6le : M + 1 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hBA h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by linarith only [hMub])
  have helim := of_allOdd 9 (p4 + 2) p5 hall (by omega)
    (lt_of_lt_of_le hp5_lt hMcov) (by omega) hp5_lt
  exact false_of_p5Elim hm0 hp5 hp6 hp6o h56 he5 he6 hge2_5 hge2_6 hBA hU4 hL4 hm2 hsig heq helim

private def p4Elim (U3 L3 p4 : ℕ) : Bool :=
  if hasSmallDiv p4 smallDivs then true
  else
    let s1 := p4 ^ 2 + p4 + 1
    let k1 := p4 ^ 2
    let s2 := p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
    let k2 := p4 ^ 4
    let U4 := ubStep U3 p4 (p4 - 1)
    if expGe2Mod p4 then
      checkP5Range U4 (lbStep L3 s2 k2) p4
    else
      let L4 := lbStep L3 s1 k1
      if checkP5Range U4 L4 p4 then true
      else
        checkP5Range (ubStep U3 s1 k1) L4 p4 &&
        checkP5Range U4 (lbStep L3 s2 k2) p4

private lemma false_of_p4Elim {m A SA p4 p5 p6 e4 e5 e6 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p4Elim U3 L3 p4 = true) : False := by
  unfold p4Elim at hchk
  by_cases hdiv : hasSmallDiv p4 smallDivs = true
  · exact absurd hp4 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p4 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA4 : B < A * p4 ^ (2 * e4) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp4.pos _))
  have hp4_sub_pos : 0 < p4 - 1 := by have := hp4.two_le; omega
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * e4) hp4) hp4_sub_pos
  by_cases hmod : expGe2Mod p4 = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he4_2 := hge2_4 hmod
    have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
    exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hge2_6
      hBA4 hU4_gen hL4_2 hm2 hsig heq hchk
  · have hmod' : expGe2Mod p4 = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL4_1 := lbStep_spec hL3 (prime_pow_sigma_lower2 hp4 he4) (pow_pos hp4.pos 2)
    by_cases hfast : checkP5Range (ubStep U3 p4 (p4 - 1))
        (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = true
    · exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hge2_6
        hBA4 hU4_gen hL4_1 hm2 hsig heq hfast
    have hfast' : checkP5Range (ubStep U3 p4 (p4 - 1))
        (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he4_1 : e4 = 1
    · have hU4_1 := ubStep_spec hU3 (prime_pow_sigma_ub1 hp4 he4_1) (pow_pos hp4.pos 2)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hge2_6
        hBA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
    · have he4_2 : 2 ≤ e4 := by omega
      have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hge2_6
        hBA4 hU4_gen hL4_2 hm2 hsig heq hchk.2

private def checkP4Range (p3 M4 U3 L3 : ℕ) : Bool :=
  allOdd (p4Elim U3 L3) M4 7 (p3 + 2)

private lemma false_of_checkP4Range {m A SA p3 p4 p5 p6 e4 e5 e6 M4 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM4_ge : 2 ≤ M4) (hM4_cov : M4 ≤ p3 + 2 + 2 ^ 8)
    (hMub : 26 * U3 * M4 * (M4 + 2) * (M4 + 4) < 27 * B * (M4 - 1) * (M4 + 1) * (M4 + 3))
    (hchk : checkP4Range p3 M4 U3 L3 = true) : False := by
  have hp4_lt : p4 < M4 := by
    by_contra hge
    have hp4M : M4 ≤ p4 := by omega
    have hp5M : M4 + 2 ≤ p5 := by omega
    have hp6M : M4 + 4 ≤ p6 := by omega
    have hu4 := up_mono (e := e4) hp4 (by omega) hp4M
    have hu5 := up_mono (e := e5) hp5 (by omega) hp5M
    have hu6 := up_mono (e := e6) hp6 (by omega) hp6M
    have hU : (B * (M4 - 1) * (M4 + 1) * (M4 + 3)) * sigma 1 (m ^ 2) ≤
        (U3 * M4 * (M4 + 2) * (M4 + 4)) * m ^ 2 := by
      calc (B * (M4 - 1) * (M4 + 1) * (M4 + 3)) * sigma 1 (m ^ 2)
          = (((B * SA) * ((M4 - 1) * sigma 1 (p4 ^ (2 * e4)))) *
              ((M4 + 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M4 + 3) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ (((U3 * A) * (M4 * p4 ^ (2 * e4))) * ((M4 + 2) * p5 ^ (2 * e5))) *
              ((M4 + 4) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU3 hu4) hu5) hu6
        _ = (U3 * M4 * (M4 + 2) * (M4 + 4)) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * (M4 - 1) * (M4 + 1) * (M4 + 3) < m ^ 2 := by
      have h4le : M4 - 1 ≤ p4 ^ (2 * e4) :=
        le_trans (le_trans (Nat.sub_le M4 1) hp4M) (Nat.le_self_pow (by omega) p4)
      have h5le : M4 + 1 ≤ p5 ^ (2 * e5) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      have h6le : M4 + 3 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le hBA h4le (pow_pos hp4.pos _))
          h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by linarith only [hMub])
  have helim := of_allOdd 7 (p3 + 2) p4 hchk (by omega) (lt_of_lt_of_le hp4_lt hM4_cov)
    (by omega) hp4_lt
  exact false_of_p4Elim hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4 he5 he6
    hge2_4 hge2_5 hge2_6 hBA hU3 hL3 hm2 hsig heq helim

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = ((((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = ((((sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2))) * sigma 1 (p3 ^ (2 * m.factorization p3))) *
      sigma 1 (p4 ^ (2 * m.factorization p4))) * sigma 1 (p5 ^ (2 * m.factorization p5))) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = ((((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45
  have h16 := h15.trans h56; have h24 := h23.trans h34; have h25 := h24.trans h45
  have h26 := h25.trans h56; have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma h_chk_a_137 : checkP4Range 137 225 1024677786327 1024677786302 = true := by decide +kernel
private lemma h_chk_a_139 : checkP4Range 139 223 1024569389227 1024569389204 = true := by decide +kernel
private lemma h_chk_a_149 : checkP4Range 149 215 1024071348497 1024071348480 = true := by decide +kernel
private lemma h_chk_a_151 : checkP4Range 151 213 1023979709003 1023979708987 = true := by decide +kernel
private lemma h_chk_a_157 : checkP4Range 157 209 1023718888904 1023718888890 = true := by decide +kernel
private lemma h_chk_a_163 : checkP4Range 163 205 1023477388812 1023477388800 = true := by decide +kernel
private lemma h_chk_a_167_1 : checkP4Range 167 203 1023325867832 1023325867829 = true := by decide +kernel
private lemma h_chk_a_167_2 : checkP4Range 167 203 1023326087550 1023326087539 = true := by decide +kernel
private lemma h_chk_a_173 : checkP4Range 173 201 1023112330534 1023112132931 = true := by decide +kernel
private lemma h_chk_a_179 : checkP4Range 179 199 1022912984103 1022912984094 = true := by decide +kernel
private lemma h_chk_a_181 : checkP4Range 181 197 1022849488573 1022849488565 = true := by decide +kernel
private lemma h_chk_b_137 : checkP4Range 137 225 1024678242126 1024678242101 = true := by decide +kernel
private lemma h_chk_b_139 : checkP4Range 139 223 1024569844977 1024569844955 = true := by decide +kernel
private lemma h_chk_b_149 : checkP4Range 149 215 1024071804026 1024071804009 = true := by decide +kernel
private lemma h_chk_b_151 : checkP4Range 151 213 1023980164491 1023980164475 = true := by decide +kernel
private lemma h_chk_b_157 : checkP4Range 157 209 1023719344276 1023719344262 = true := by decide +kernel
private lemma h_chk_b_163 : checkP4Range 163 205 1023477844077 1023477844065 = true := by decide +kernel
private lemma h_chk_b_167 : checkP4Range 167 203 1023326542747 1023326323027 = true := by decide +kernel
private lemma h_chk_b_173 : checkP4Range 173 201 1023112785636 1023112588034 = true := by decide +kernel
private lemma h_chk_b_179 : checkP4Range 179 199 1022913439117 1022913439108 = true := by decide +kernel
private lemma h_chk_b_181 : checkP4Range 181 197 1022849943559 1022849943551 = true := by decide +kernel


private lemma dvd_sigma_two_of_mod {p q : ℕ} (hp : p.Prime) (hq : q ∣ p ^ 2 + p + 1) :
    q ∣ sigma 1 (p ^ 2) := by
  have hval : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 2 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [hp1, hp3]; ring
  rw [hval]; exact hq

private lemma dvd_quad_mod {p q r : ℕ} (hr : (r ^ 2 + r + 1) % q = 0) (hp : p % q = r) :
    q ∣ p ^ 2 + p + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have h1 : (p ^ 2 + p + 1) % q = ((p % q) ^ 2 + (p % q) + 1) % q := by
    simp [sq, Nat.add_mod, Nat.mul_mod]
  rw [h1, hp, hr]


private lemma sigma_prime_pow_mul_sub_le_of_ge {p q : ℕ} (e : ℕ) (hp : p.Prime)
    (hq : 1 < q) (hqp : q ≤ p) :
    (q - 1) * sigma 1 (p ^ e) ≤ q * p ^ e := by
  have h1 := sigma_prime_pow_mul_sub_le p e hp
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    zify [show 1 ≤ q by omega, hp.one_le]
    nlinarith
  have h3 : (q - 1) * sigma 1 (p ^ e) * p ≤ q * p ^ e * p := by
    calc (q - 1) * sigma 1 (p ^ e) * p
        = sigma 1 (p ^ e) * ((q - 1) * p) := by ring
      _ ≤ sigma 1 (p ^ e) * (q * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = ((p - 1) * sigma 1 (p ^ e)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right _ h1
      _ = q * p ^ e * p := by ring
  exact Nat.le_of_mul_le_mul_right h3 hp.pos

private lemma gap_191_193 {p : ℕ} (hp : p.Prime) (hgt : 191 < p) : 193 ≤ p := by
  by_contra hlt; push Not at hlt
  have : p = 192 := by omega
  subst this; exact absurd hp (by norm_num)

private lemma gap_193_197 {p : ℕ} (hp : p.Prime) (hgt : 193 < p) : 197 ≤ p := by
  by_contra hlt; push Not at hlt
  interval_cases p <;> exact absurd hp (by norm_num)

private lemma gap_197_199 {p : ℕ} (hp : p.Prime) (hgt : 197 < p) : 199 ≤ p := by
  by_contra hlt; push Not at hlt
  have : p = 198 := by omega
  subst this; exact absurd hp (by norm_num)

private lemma p3_cases {p : ℕ} (hp : p.Prime) (hlo : 131 < p) (hhi : p < 191) :
    p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 := by
  interval_cases p <;> first | (simp; done) | exact absurd hp (by norm_num)

theorem OMA.solution :
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro m hodd hc6 hge1 h1d_h hge2 hle2 hm3 hm7 _h841 _h6889 hs_e
    _hs3 hs5 _hs7 _hs17 hs19 _hs29 hs31 _hs41 hs43 _hs53 hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hc6
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp4_o := hodd_p hp4 h4d
  have hp5_o := hodd_p hp5 h5d
  have hp6_o := hodd_p hp6 h6d
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 107 := by
    have hm1' := hmem_p (by norm_num) h1d_h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
    have hle : p1 ≤ 107 := by
      rcases hm1' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge1 p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 131 := by
    have hlo : 131 ≤ p2 := hge2 p2 hp2 h2d h12
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle2
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    have hhi : p2 ≤ 131 := by
      rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, h23, hgtq, hqhi, h34, h45, h56]
    exact le_antisymm hhi hlo
  subst hp2_eq
  obtain ⟨hm2, hsig⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he_ge1 : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he4_1 := he_ge1 hp4 h4d
  have he5_1 := he_ge1 hp5 h5d
  have he6_1 := he_ge1 hp6 h6d
  have hd1_sig : sigma 1 (107 ^ (2 * m.factorization 107)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  have he1_2 : 2 ≤ m.factorization 107 :=
    (hp1.pow_dvd_iff_le_factorization hm0).mp (hm7 107 hp1 h1d (Or.inl (by decide)))
  have he1_3 : 3 ≤ m.factorization 107 := by
    by_contra hlt
    have he1_eq : m.factorization 107 = 2 := by omega
    have hnot211 : ¬ 211 ∣ sigma 1 (m ^ 2) :=
      hs_e 211 (by norm_num) (by norm_num) euler_bad_211
    have hd := hd1_sig
    rw [he1_eq] at hd
    have hval : sigma 1 (107 ^ (2 * 2)) = 132316201 :=
      sigma_prime_pow_val 107 4 132316201 hp1 (by norm_num)
    rw [hval] at hd
    exact hnot211 (dvd_trans (by decide : 211 ∣ 132316201) hd)

  have hds_any : ∀ {p : ℕ}, p.Prime → p ∣ m → sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2) := by
    intro p hp hd
    have hmp := hmem_p hp hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmp
    rw [hsig]
    rcases hmp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have hge2_p : ∀ {p : ℕ}, p.Prime → p ∣ m → expGe2Mod p = true → 2 ≤ m.factorization p := by
    intro p hp hd hmod
    have hkill : ∀ {q r : ℕ}, ¬ q ∣ sigma 1 (m ^ 2) → (r ^ 2 + r + 1) % q = 0 → p % q = r → 2 ≤ m.factorization p := by
      intro q r hnq hr hpr
      by_contra hlt
      have he1 := he_ge1 hp hd
      have heq1 : m.factorization p = 1 := by omega
      have hds := hds_any hp hd
      rw [heq1, mul_one] at hds
      exact hnq (dvd_trans (dvd_sigma_two_of_mod hp (dvd_quad_mod hr hpr)) hds)
    simp only [expGe2Mod, Bool.or_eq_true, beq_iff_eq] at hmod
    rcases hmod with (((((((((h3 | h72) | h74) | h19a) | h19b) | h31a) | h31b) | h43a) | h43b) | h67a) | h67b
    · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm3 p hp hd h3)
    · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd (Or.inl h72))
    · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd (Or.inr h74))
    · exact hkill hs19 (by decide) h19a
    · exact hkill hs19 (by decide) h19b
    · exact hkill hs31 (by decide) h31a
    · exact hkill hs31 (by decide) h31b
    · exact hkill hs43 (by decide) h43a
    · exact hkill hs43 (by decide) h43b
    · exact hkill hs67 (by decide) h67a
    · exact hkill hs67 (by decide) h67b
  have hge2_4 := hge2_p hp4 h4d
  have hge2_5 := hge2_p hp5 h5d
  have hge2_6 := hge2_p hp6 h6d
  have h0 : B * 1 ≤ B * 1 := le_rfl
  have hU1 := ubStep_spec h0 (sigma_prime_pow_mul_sub_le 107 (2 * m.factorization 107) hp1) (by decide)
  have hL1 := lbStep_spec h0 (prime_pow_sigma_lower6 hp1 he1_3) (by decide)
  have hU1_eq : ubStep B 107 (107 - 1) = 1009433962265 := by decide
  have hL1_eq : lbStep B (107 ^ 6 + 107 ^ 5 + 107 ^ 4 + 107 ^ 3 + 107 ^ 2 + 107 + 1) (107 ^ 6) = 1009433962264 := by decide
  rw [hU1_eq] at hU1; rw [hL1_eq] at hL1
  have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le 131 (2 * m.factorization 131) hp2) (by decide)
  have hU2_eq : ubStep 1009433962265 131 (131 - 1) = 1017198838898 := by decide
  rw [hU2_eq] at hU2

  have hBA0_pre : B < (107 ^ (2 * m.factorization 107) * 131 ^ (2 * m.factorization 131)) := by
    have h1 : 107 ^ 6 ≤ 107 ^ (2 * m.factorization 107) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 131 ^ 2 ≤ 131 ^ (2 * m.factorization 131) :=
      Nat.pow_le_pow_right (by decide) (by have := he_ge1 hp2 h2d; omega)
    have hprod : 107 ^ 6 * 131 ^ 2 ≤ 107 ^ (2 * m.factorization 107) * 131 ^ (2 * m.factorization 131) :=
      Nat.mul_le_mul h1 h2
    have hB_lt : B < 107 ^ 6 * 131 ^ 2 := by norm_num
    exact lt_of_lt_of_le hB_lt hprod
  by_cases hcut : 191 ≤ p3
  · have hq4 : 193 ≤ p4 := gap_191_193 hp4 (lt_of_le_of_lt hcut h34)
    have hq5 : 197 ≤ p5 := gap_193_197 hp5 (lt_of_le_of_lt hq4 h45)
    have hq6 : 199 ≤ p6 := gap_197_199 hp6 (lt_of_le_of_lt hq5 h56)
    have hUc3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le_of_ge (2 * m.factorization p3) hp3 (by decide) hcut) (by decide)
    have hUc3_eq : ubStep 1017198838898 191 (191 - 1) = 1022552516998 := by decide
    rw [hUc3_eq] at hUc3
    have hUc4 := ubStep_spec hUc3 (sigma_prime_pow_mul_sub_le_of_ge (2 * m.factorization p4) hp4 (by decide) hq4) (by decide)
    have hUc4_eq : ubStep 1022552516998 193 (193 - 1) = 1027878311358 := by decide
    rw [hUc4_eq] at hUc4
    have hUc5 := ubStep_spec hUc4 (sigma_prime_pow_mul_sub_le_of_ge (2 * m.factorization p5) hp5 (by decide) hq5) (by decide)
    have hUc5_eq : ubStep 1027878311358 197 (197 - 1) = 1033122588457 := by decide
    rw [hUc5_eq] at hUc5
    have hUc6 := ubStep_spec hUc5 (sigma_prime_pow_mul_sub_le_of_ge (2 * m.factorization p6) hp6 (by decide) hq6) (by decide)
    have hUc6_eq : ubStep 1033122588457 199 (199 - 1) = 1038340379308 := by decide
    rw [hUc6_eq] at hUc6
    have hUc6' : B * sigma 1 (m ^ 2) ≤ 1038340379308 * m ^ 2 := by
      rw [hsig, hm2]
      simpa [one_mul] using hUc6
    have hm2_gt : B < m ^ 2 := by
      have h3456 : 1 ≤ p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
          p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp3.pos) (Nat.pow_pos hp4.pos))
          (Nat.pow_pos hp5.pos)) (Nat.pow_pos hp6.pos)
      have hle_m2 : 107 ^ (2 * m.factorization 107) * 131 ^ (2 * m.factorization 131) ≤ m ^ 2 := by
        rw [hm2]
        have : (107 ^ (2 * m.factorization 107) * 131 ^ (2 * m.factorization 131)) * 1 ≤
            (107 ^ (2 * m.factorization 107) * 131 ^ (2 * m.factorization 131)) *
            (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
          Nat.mul_le_mul_left _ h3456
        simpa [mul_assoc] using this
      exact lt_of_lt_of_le hBA0_pre hle_m2
    have hmul26 : B * (26 * sigma 1 (m ^ 2)) ≤ 26 * 1038340379308 * m ^ 2 := by
      calc B * (26 * sigma 1 (m ^ 2)) = 26 * (B * sigma 1 (m ^ 2)) := by ring
        _ ≤ 26 * (1038340379308 * m ^ 2) := Nat.mul_le_mul_left 26 hUc6'
        _ = 26 * 1038340379308 * m ^ 2 := by ring
    rw [heq] at hmul26
    have hgap : 26 * 1038340379308 + 1 ≤ 27 * B := by decide
    have hsub : B * (27 * m ^ 2 - 1) + B = 27 * B * m ^ 2 := by
      have : 1 ≤ 27 * m ^ 2 := by omega
      zify [this]; ring
    have h1 : 27 * B * m ^ 2 ≤ 26 * 1038340379308 * m ^ 2 + B := by
      rw [← hsub]; exact Nat.add_le_add_right hmul26 B
    have h2 : 26 * 1038340379308 * m ^ 2 + m ^ 2 ≤ 26 * 1038340379308 * m ^ 2 + B := by
      calc 26 * 1038340379308 * m ^ 2 + m ^ 2 = (26 * 1038340379308 + 1) * m ^ 2 := by ring
        _ ≤ 27 * B * m ^ 2 := Nat.mul_le_mul_right _ hgap
        _ ≤ 26 * 1038340379308 * m ^ 2 + B := h1
    omega
  push Not at hcut
  set A0 := (107 ^ (2 * m.factorization 107) * 131 ^ (2 * m.factorization 131)) *
    p3 ^ (2 * m.factorization p3)
  set SA0 := (sigma 1 (107 ^ (2 * m.factorization 107)) *
    sigma 1 (131 ^ (2 * m.factorization 131))) * sigma 1 (p3 ^ (2 * m.factorization p3))
  have hBA0 : B < A0 := by
    have h3 : 1 ≤ p3 ^ (2 * m.factorization p3) := Nat.one_le_pow _ _ hp3.pos
    have : (107 ^ (2 * m.factorization 107) * 131 ^ (2 * m.factorization 131)) * 1 ≤ A0 :=
      Nat.mul_le_mul_left _ h3
    linarith
  have hp3_cases : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 := p3_cases hp3 h23 hcut
  by_cases he2_eq1 : m.factorization 131 = 1
  · have hU2 := ubStep_spec hU1 (prime_pow_sigma_ub1 hp2 he2_eq1) (by decide)
    have hL2 := lbStep_spec hL1 (prime_pow_sigma_lower2 hp2 (he_ge1 hp2 h2d)) (by decide)
    have hU2_eq : ubStep 1009433962265 (131 ^ 2 + 131 + 1) (131 ^ 2) = 1017198386426 := by decide
    have hL2_eq : lbStep 1009433962264 (131 ^ 2 + 131 + 1) (131 ^ 2) = 1017198386424 := by decide
    rw [hU2_eq] at hU2; rw [hL2_eq] at hL2
    rcases hp3_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he3_2 : 2 ≤ m.factorization 137 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 137 (2 * m.factorization 137) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198386426 137 (137 - 1) = 1024677786327 := by decide
      have hL3_eq : lbStep 1017198386424 (137 ^ 4 + 137 ^ 3 + 137 ^ 2 + 137 + 1) (137 ^ 4) = 1024677786302 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_137
    · have he3_2 : 2 ≤ m.factorization 139 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 139 (2 * m.factorization 139) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198386426 139 (139 - 1) = 1024569389227 := by decide
      have hL3_eq : lbStep 1017198386424 (139 ^ 4 + 139 ^ 3 + 139 ^ 2 + 139 + 1) (139 ^ 4) = 1024569389204 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_139
    · have he3_2 : 2 ≤ m.factorization 149 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 149 (2 * m.factorization 149) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198386426 149 (149 - 1) = 1024071348497 := by decide
      have hL3_eq : lbStep 1017198386424 (149 ^ 4 + 149 ^ 3 + 149 ^ 2 + 149 + 1) (149 ^ 4) = 1024071348480 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_149
    · have he3_2 : 2 ≤ m.factorization 151 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 151 (2 * m.factorization 151) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198386426 151 (151 - 1) = 1023979709003 := by decide
      have hL3_eq : lbStep 1017198386424 (151 ^ 4 + 151 ^ 3 + 151 ^ 2 + 151 + 1) (151 ^ 4) = 1023979708987 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_151
    · have he3_2 : 2 ≤ m.factorization 157 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 157 (2 * m.factorization 157) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198386426 157 (157 - 1) = 1023718888904 := by decide
      have hL3_eq : lbStep 1017198386424 (157 ^ 4 + 157 ^ 3 + 157 ^ 2 + 157 + 1) (157 ^ 4) = 1023718888890 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_157
    · have he3_2 : 2 ≤ m.factorization 163 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 163 (2 * m.factorization 163) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198386426 163 (163 - 1) = 1023477388812 := by decide
      have hL3_eq : lbStep 1017198386424 (163 ^ 4 + 163 ^ 3 + 163 ^ 2 + 163 + 1) (163 ^ 4) = 1023477388800 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_163
    · by_cases he3_eq1 : m.factorization 167 = 1
      · have hU3 := ubStep_spec hU2 (prime_pow_sigma_ub1 hp3 he3_eq1) (by decide)
        have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower2 hp3 (he_ge1 hp3 h3d)) (by decide)
        have hU3_eq : ubStep 1017198386426 (167 ^ 2 + 167 + 1) (167 ^ 2) = 1023325867832 := by decide
        have hL3_eq : lbStep 1017198386424 (167 ^ 2 + 167 + 1) (167 ^ 2) = 1023325867829 := by decide
        rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
        exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
          he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
          (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
          hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_167_1
      · have he3_1 := he_ge1 hp3 h3d
        have he3_2 : 2 ≤ m.factorization 167 := by omega
        have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 167 (2 * m.factorization 167) hp3) (by decide)
        have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
        have hU3_eq : ubStep 1017198386426 167 (167 - 1) = 1023326087550 := by decide
        have hL3_eq : lbStep 1017198386424 (167 ^ 4 + 167 ^ 3 + 167 ^ 2 + 167 + 1) (167 ^ 4) = 1023326087539 := by decide
        rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
        exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
          he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
          (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
          hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_167_2
    · have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 173 (2 * m.factorization 173) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower2 hp3 (he_ge1 hp3 h3d)) (by decide)
      have hU3_eq : ubStep 1017198386426 173 (173 - 1) = 1023112330534 := by decide
      have hL3_eq : lbStep 1017198386424 (173 ^ 2 + 173 + 1) (173 ^ 2) = 1023112132931 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_173
    · have he3_2 : 2 ≤ m.factorization 179 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 179 (2 * m.factorization 179) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198386426 179 (179 - 1) = 1022912984103 := by decide
      have hL3_eq : lbStep 1017198386424 (179 ^ 4 + 179 ^ 3 + 179 ^ 2 + 179 + 1) (179 ^ 4) = 1022912984094 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_179
    · have he3_2 : 2 ≤ m.factorization 181 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 181 (2 * m.factorization 181) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198386426 181 (181 - 1) = 1022849488573 := by decide
      have hL3_eq : lbStep 1017198386424 (181 ^ 4 + 181 ^ 3 + 181 ^ 2 + 181 + 1) (181 ^ 4) = 1022849488565 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_a_181
  · have he2_1 := he_ge1 hp2 h2d
    have he2_2 : 2 ≤ m.factorization 131 := by omega
    have he2_3 : 3 ≤ m.factorization 131 := by
      by_contra hlt
      have he2_eq : m.factorization 131 = 2 := by omega
      have hd : sigma 1 (131 ^ (2 * m.factorization 131)) ∣ sigma 1 (m ^ 2) := by
        rw [hsig]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
      rw [he2_eq] at hd
      exact hs5 (dvd_trans (five_dvd_sigma_four hp2 (by decide)) hd)
    have hL2 := lbStep_spec hL1 (prime_pow_sigma_lower6 hp2 he2_3) (by decide)
    have hL2_eq : lbStep 1009433962264 (131 ^ 6 + 131 ^ 5 + 131 ^ 4 + 131 ^ 3 + 131 ^ 2 + 131 + 1) (131 ^ 6) = 1017198838896 := by decide
    rw [hL2_eq] at hL2
    rcases hp3_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he3_2 : 2 ≤ m.factorization 137 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 137 (2 * m.factorization 137) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198838898 137 (137 - 1) = 1024678242126 := by decide
      have hL3_eq : lbStep 1017198838896 (137 ^ 4 + 137 ^ 3 + 137 ^ 2 + 137 + 1) (137 ^ 4) = 1024678242101 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_137
    · have he3_2 : 2 ≤ m.factorization 139 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 139 (2 * m.factorization 139) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198838898 139 (139 - 1) = 1024569844977 := by decide
      have hL3_eq : lbStep 1017198838896 (139 ^ 4 + 139 ^ 3 + 139 ^ 2 + 139 + 1) (139 ^ 4) = 1024569844955 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_139
    · have he3_2 : 2 ≤ m.factorization 149 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 149 (2 * m.factorization 149) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198838898 149 (149 - 1) = 1024071804026 := by decide
      have hL3_eq : lbStep 1017198838896 (149 ^ 4 + 149 ^ 3 + 149 ^ 2 + 149 + 1) (149 ^ 4) = 1024071804009 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_149
    · have he3_2 : 2 ≤ m.factorization 151 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 151 (2 * m.factorization 151) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198838898 151 (151 - 1) = 1023980164491 := by decide
      have hL3_eq : lbStep 1017198838896 (151 ^ 4 + 151 ^ 3 + 151 ^ 2 + 151 + 1) (151 ^ 4) = 1023980164475 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_151
    · have he3_2 : 2 ≤ m.factorization 157 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 157 (2 * m.factorization 157) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198838898 157 (157 - 1) = 1023719344276 := by decide
      have hL3_eq : lbStep 1017198838896 (157 ^ 4 + 157 ^ 3 + 157 ^ 2 + 157 + 1) (157 ^ 4) = 1023719344262 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_157
    · have he3_2 : 2 ≤ m.factorization 163 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 163 (2 * m.factorization 163) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198838898 163 (163 - 1) = 1023477844077 := by decide
      have hL3_eq : lbStep 1017198838896 (163 ^ 4 + 163 ^ 3 + 163 ^ 2 + 163 + 1) (163 ^ 4) = 1023477844065 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_163
    · have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 167 (2 * m.factorization 167) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower2 hp3 (he_ge1 hp3 h3d)) (by decide)
      have hU3_eq : ubStep 1017198838898 167 (167 - 1) = 1023326542747 := by decide
      have hL3_eq : lbStep 1017198838896 (167 ^ 2 + 167 + 1) (167 ^ 2) = 1023326323027 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_167
    · have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 173 (2 * m.factorization 173) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower2 hp3 (he_ge1 hp3 h3d)) (by decide)
      have hU3_eq : ubStep 1017198838898 173 (173 - 1) = 1023112785636 := by decide
      have hL3_eq : lbStep 1017198838896 (173 ^ 2 + 173 + 1) (173 ^ 2) = 1023112588034 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_173
    · have he3_2 : 2 ≤ m.factorization 179 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 179 (2 * m.factorization 179) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198838898 179 (179 - 1) = 1022913439117 := by decide
      have hL3_eq : lbStep 1017198838896 (179 ^ 4 + 179 ^ 3 + 179 ^ 2 + 179 + 1) (179 ^ 4) = 1022913439108 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_179
    · have he3_2 : 2 ≤ m.factorization 181 := hge2_p hp3 h3d (by decide)
      have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 181 (2 * m.factorization 181) hp3) (by decide)
      have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
      have hU3_eq : ubStep 1017198838898 181 (181 - 1) = 1022849943559 := by decide
      have hL3_eq : lbStep 1017198838896 (181 ^ 4 + 181 ^ 3 + 181 ^ 2 + 181 + 1) (181 ^ 4) = 1022849943551 := by decide
      rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
      exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
        he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
        (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
        hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_b_181
