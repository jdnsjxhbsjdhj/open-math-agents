-- Credit: @longvvy
import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Ruling out `p₁ = 109, p₂ = 113, 127 ≤ p₃ ≤ 131` for `ω(m) = 6`

Since `p₃` is prime, `p₃ ∈ {127, 131}`. For `p₁ = 109`, `109 ≡ 1 (mod 3)` and
`31 ∣ σ(109⁴)` force `109³ ∣ m`. For `p₂ = 113`, `991 ∣ σ(113²)` with
`3⁴⁹⁵ ≡ -1 (mod 991)` rules out `v₁₁₃(m) = 1`, and `7 ∣ σ(113⁶)` rules out
`v₁₁₃(m) = 3`, giving `v₁₁₃(m) = 2` or `v₁₁₃(m) ≥ 4`.

- When `p₃ = 127`, `127 ≡ 1 (mod 3)` gives `127² ∣ m`, bounding `p₄ < 255`.
  A verified fixed-point branch-and-bound certificate at scale `B = 10¹⁵` rules
  out all 23 candidate primes for `p₄` (splitting `e₆ = 1` vs `e₆ ≥ 2`
  on single candidate values of `p₆` when needed).
- When `p₃ = 131`, `5 ∣ σ(131⁴)` and `127 ∣ σ(131⁶)` (with `3⁶³ ≡ -1 (mod 127)`)
  force `v₁₃₁(m) = 1` or `v₁₃₁(m) ≥ 4`. Both branches are cleared by verified
  fixed-point certificates, with the unique tight pair `(p₄, p₅) = (139, 211)`
  closed by `41 ∣ σ(139⁴)`, `29 ∣ σ(139⁶)`, `5 ∣ σ(211⁴)`, `7 ∣ σ(211⁶)`, and
  the split `v₁₁₃(m) = 2` vs `v₁₁₃(m) ≥ 4`.
-/

open ArithmeticFunction

private abbrev Scale : ℕ := 1000000000000000

private lemma le_sigma_self {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmod_mul_mod {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc (a : ZMod q) * (b : ZMod q)
      = ((a * b : ℕ) : ZMod q) := by push_cast; rfl
    _ = (((a * b) % q : ℕ) : ZMod q) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma euler_bad_991 : (3 : ZMod 991) ^ ((991 - 1) / 2) ≠ 1 := by
  have : NeZero 991 := ⟨by norm_num⟩
  have h2 : (3 : ZMod 991) ^ 2 = (9 : ZMod 991) := by
    rw [sq]; exact zmod_mul_mod (by decide : (3 * 3) % 991 = 9)
  have h4 : (3 : ZMod 991) ^ 4 = (81 : ZMod 991) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]
    exact zmod_mul_mod (by decide : (9 * 9) % 991 = 81)
  have h8 : (3 : ZMod 991) ^ 8 = (615 : ZMod 991) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, h4]
    exact zmod_mul_mod (by decide : (81 * 81) % 991 = 615)
  have h16 : (3 : ZMod 991) ^ 16 = (654 : ZMod 991) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]
    exact zmod_mul_mod (by decide : (615 * 615) % 991 = 654)
  have h32 : (3 : ZMod 991) ^ 32 = (595 : ZMod 991) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, h16]
    exact zmod_mul_mod (by decide : (654 * 654) % 991 = 595)
  have h64 : (3 : ZMod 991) ^ 64 = (238 : ZMod 991) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, h32]
    exact zmod_mul_mod (by decide : (595 * 595) % 991 = 238)
  have h128 : (3 : ZMod 991) ^ 128 = (157 : ZMod 991) := by
    rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, h64]
    exact zmod_mul_mod (by decide : (238 * 238) % 991 = 157)
  have h256 : (3 : ZMod 991) ^ 256 = (865 : ZMod 991) := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, h128]
    exact zmod_mul_mod (by decide : (157 * 157) % 991 = 865)
  have hval : (3 : ZMod 991) ^ ((991 - 1) / 2) = (990 : ZMod 991) := by
    have hexp : (991 - 1) / 2 = 1 + 2 + 4 + 8 + 32 + 64 + 128 + 256 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
      pow_one, h2, h4, h8, h32, h64, h128, h256]
    rw [show (3 : ZMod 991) * (9 : ZMod 991) = (27 : ZMod 991) from
      zmod_mul_mod (by decide : (3 * 9) % 991 = 27)]
    rw [show (27 : ZMod 991) * (81 : ZMod 991) = (205 : ZMod 991) from
      zmod_mul_mod (by decide : (27 * 81) % 991 = 205)]
    rw [show (205 : ZMod 991) * (615 : ZMod 991) = (218 : ZMod 991) from
      zmod_mul_mod (by decide : (205 * 615) % 991 = 218)]
    rw [show (218 : ZMod 991) * (595 : ZMod 991) = (880 : ZMod 991) from
      zmod_mul_mod (by decide : (218 * 595) % 991 = 880)]
    rw [show (880 : ZMod 991) * (238 : ZMod 991) = (339 : ZMod 991) from
      zmod_mul_mod (by decide : (880 * 238) % 991 = 339)]
    rw [show (339 : ZMod 991) * (157 : ZMod 991) = (700 : ZMod 991) from
      zmod_mul_mod (by decide : (339 * 157) % 991 = 700)]
    exact zmod_mul_mod (by decide : (700 * 865) % 991 = 990)
  intro h
  rw [hval] at h
  change ((990 : ℕ) : ZMod 991) = ((1 : ℕ) : ZMod 991) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_127 : (3 : ZMod 127) ^ ((127 - 1) / 2) ≠ 1 := by
  have : NeZero 127 := ⟨by norm_num⟩
  have h2 : (3 : ZMod 127) ^ 2 = (9 : ZMod 127) := by
    rw [sq]; exact zmod_mul_mod (by decide : (3 * 3) % 127 = 9)
  have h4 : (3 : ZMod 127) ^ 4 = (81 : ZMod 127) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]
    exact zmod_mul_mod (by decide : (9 * 9) % 127 = 81)
  have h8 : (3 : ZMod 127) ^ 8 = (84 : ZMod 127) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, h4]
    exact zmod_mul_mod (by decide : (81 * 81) % 127 = 84)
  have h16 : (3 : ZMod 127) ^ 16 = (71 : ZMod 127) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]
    exact zmod_mul_mod (by decide : (84 * 84) % 127 = 71)
  have h32 : (3 : ZMod 127) ^ 32 = (88 : ZMod 127) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, h16]
    exact zmod_mul_mod (by decide : (71 * 71) % 127 = 88)
  have hval : (3 : ZMod 127) ^ ((127 - 1) / 2) = (126 : ZMod 127) := by
    have hexp : (127 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 32 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add,
      pow_one, h2, h4, h8, h16, h32]
    rw [show (3 : ZMod 127) * (9 : ZMod 127) = (27 : ZMod 127) from
      zmod_mul_mod (by decide : (3 * 9) % 127 = 27)]
    rw [show (27 : ZMod 127) * (81 : ZMod 127) = (28 : ZMod 127) from
      zmod_mul_mod (by decide : (27 * 81) % 127 = 28)]
    rw [show (28 : ZMod 127) * (84 : ZMod 127) = (66 : ZMod 127) from
      zmod_mul_mod (by decide : (28 * 84) % 127 = 66)]
    rw [show (66 : ZMod 127) * (71 : ZMod 127) = (114 : ZMod 127) from
      zmod_mul_mod (by decide : (66 * 71) % 127 = 114)]
    exact zmod_mul_mod (by decide : (114 * 88) % 127 = 126)
  intro h
  rw [hval] at h
  change ((126 : ℕ) : ZMod 127) = ((1 : ℕ) : ZMod 127) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

/-! ### Prime-power sigma inequalities -/

private lemma sigma_geom (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hk1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hk1, hk2]
    ring

private lemma sigma_eval (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.eq_of_mul_eq_mul_left hpos ((sigma_geom p k hp).trans hv.symm)

private lemma sigma_ub_strict (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) < p * p ^ k := by
  rw [sigma_geom p k hp, pow_succ']
  have : 0 < p * p ^ k := Nat.mul_pos hp.pos (pow_pos hp.pos k)
  omega

private lemma sigma_ub_le (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) ≤ p * p ^ k :=
  (sigma_ub_strict p k hp).le

private lemma sigma_ub_at {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [hM1.le, (lt_of_lt_of_le hM1 hMp).le]; linarith
  have hsig := sigma_ub_le p (2 * e) hp
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma sigma_ratio_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc, sigma_geom p a hp, ← mul_assoc, sigma_geom p b hp]
  have hpa : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have hpb : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  have hle : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast Nat.pow_le_pow_right hp.pos hab
  zify [hpa, hpb]
  have hr : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma sigma_lb_ge1 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hm := sigma_ratio_mono p 2 (2 * e) hp (by omega)
  have hv : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    refine sigma_eval p 2 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have h3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [h1, h3]; ring
  rw [hv] at hm
  linarith only [hm]

private lemma sigma_lb_ge2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have hm := sigma_ratio_mono p 4 (2 * e) hp (by omega)
  have hv : sigma 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_eval p 4 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have h5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [h1, h5]; ring
  rw [hv] at hm
  linarith only [hm]

private lemma sigma_lb_ge3 {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 6 * sigma 1 (p ^ (2 * e)) := by
  have hm := sigma_ratio_mono p 6 (2 * e) hp (by omega)
  have hv : sigma 1 (p ^ 6) = p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_eval p 6 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have h7 : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
    zify [h1, h7]; ring
  rw [hv] at hm
  linarith only [hm]

private lemma sigma_lb_ge4 {p e : ℕ} (hp : p.Prime) (he : 4 ≤ e) :
    (p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 8 * sigma 1 (p ^ (2 * e)) := by
  have hm := sigma_ratio_mono p 8 (2 * e) hp (by omega)
  have hv : sigma 1 (p ^ 8) = p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_eval p 8 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have h9 : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p hp.pos
    zify [h1, h9]; ring
  rw [hv] at hm
  linarith only [hm]

private lemma sigma_ub_eq1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hv : sigma 1 (p ^ (2 * 1)) = p ^ 2 + p + 1 := by
    refine sigma_eval p 2 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have h3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [h1, h3]; ring
  rw [hv, mul_comm]

private lemma sigma_ub_eq2 {p e : ℕ} (hp : p.Prime) (he : e = 2) :
    p ^ 4 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hv : sigma 1 (p ^ (2 * 2)) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_eval p 4 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have h5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [h1, h5]; ring
  rw [hv, mul_comm]

private lemma quad_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have h1 : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have h2 : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [h1, h2]

/-! ### Fixed-point arithmetic steps -/

private def mulLo (L num den : ℕ) : ℕ := (L * num) / den
private def mulHi (U num den : ℕ) : ℕ := (U * num + den - 1) / den

private lemma mulLo_sound {L A SA num den X SX : ℕ}
    (hL : L * A ≤ Scale * SA) (hX : num * X ≤ den * SX) (hd : 0 < den) :
    mulLo L num den * (A * X) ≤ Scale * (SA * SX) := by
  have hdiv : mulLo L num den * den ≤ L * num := Nat.div_mul_le_self (L * num) den
  have hmul : mulLo L num den * (A * X) * den ≤ Scale * (SA * SX) * den := by
    calc mulLo L num den * (A * X) * den
        = (mulLo L num den * den) * (A * X) := by ring
      _ ≤ (L * num) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = (L * A) * (num * X) := by ring
      _ ≤ (Scale * SA) * (den * SX) := Nat.mul_le_mul hL hX
      _ = Scale * (SA * SX) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hd

private lemma mulHi_sound {U A SA num den X SX : ℕ}
    (hU : Scale * SA ≤ U * A) (hX : den * SX ≤ num * X) (hd : 0 < den) :
    Scale * (SA * SX) ≤ mulHi U num den * (A * X) := by
  have hdiv : U * num ≤ mulHi U num den * den := by
    unfold mulHi
    have hdm := Nat.div_add_mod (U * num + den - 1) den
    have hlt := Nat.mod_lt (U * num + den - 1) hd
    have hcm : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den := mul_comm _ _
    omega
  have hmul : Scale * (SA * SX) * den ≤ mulHi U num den * (A * X) * den := by
    calc Scale * (SA * SX) * den
        = (Scale * SA) * (den * SX) := by ring
      _ ≤ (U * A) * (num * X) := Nat.mul_le_mul hU hX
      _ = (U * num) * (A * X) := by ring
      _ ≤ (mulHi U num den * den) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = mulHi U num den * (A * X) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hd

/-! ### Target contradiction lemmas -/

private lemma elim_lb_target {m N D : ℕ} (hm0 : m ≠ 0) (hD : 0 < D)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm2 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by omega
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_ub_target {m N D : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm2 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [heq]; zify [hm2]; ring
  linarith only [h1, h2, h3, hDm]

private lemma ub_ratio_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2) (hbound : M * sigma 1 (m ^ 2) < N * m ^ 2) :
    27 * M ≤ 26 * N := by
  have hm2 : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (M * sigma 1 (m ^ 2)) := by ring
      _ < 26 * (N * m ^ 2) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hgem : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge; linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by zify [hm2]; ring
  linarith only [h1, hgem, hdiff, hM_lt]

/-! ### Verified composite & congruence filters -/

private def hasDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasDiv n ds

private lemma not_prime_of_hasDiv {n : ℕ} {ds : List ℕ}
    (h : hasDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasDiv] at h
  | cons d ds ih =>
    simp only [hasDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def checkDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 47]

private lemma checkDivs_ge2 : ∀ d ∈ checkDivs, 2 ≤ d := by decide

private def forcedSq (p : ℕ) : Bool :=
  (p % 3 == 1) || (p % 7 == 2) || (p % 7 == 4)

private def oddTree (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else oddTree f hi d lo && oddTree f hi d (lo + 2 ^ (d + 1))

private lemma oddTree_sound {f : ℕ → Bool} {hi : ℕ} :
    ∀ (d lo p : ℕ), oddTree f hi d lo = true →
      lo ≤ p → p < lo + 2 ^ (d + 1) → lo % 2 = p % 2 → p < hi →
      f p = true := by
  intro d
  induction d with
  | zero =>
    intro lo p h hlo hpow hpar hhi
    have heq : p = lo := by omega
    subst heq
    simp only [oddTree, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [oddTree, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ (d + 1)
    · exact ih lo p h.1 hlo hlt hpar hhi
    · have hpow' : p < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p % 2 := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p h.2 (by omega) hpow' hpar' hhi

/-! ### Branch-and-bound checker over `(p₄, p₅, p₆)` -/

private def p6SingleOk (U L u : ℕ) : Bool :=
  let s1 := u ^ 2 + u + 1
  let k1 := u ^ 2
  let s2 := u ^ 4 + u ^ 3 + u ^ 2 + u + 1
  let k2 := u ^ 4
  if forcedSq u then
    decide (27 * Scale ≤ 26 * mulLo L s2 k2)
  else
    decide (26 * mulHi U s1 k1 < 27 * Scale) && decide (27 * Scale ≤ 26 * mulLo L s2 k2)

private lemma false_of_p6SingleOk {m A SA p6 e6 U L : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (he6 : 1 ≤ e6)
    (hsq6 : forcedSq p6 = true → 2 ≤ e6)
    (hSA_lt : Scale < A)
    (hU : Scale * SA ≤ U * A) (hL : L * A ≤ Scale * SA)
    (hm2 : m ^ 2 = A * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p6SingleOk U L p6 = true) : False := by
  unfold p6SingleOk at hchk
  have hDm : Scale < m ^ 2 :=
    lt_of_lt_of_le hSA_lt (by rw [hm2]; exact Nat.le_mul_of_pos_right A (pow_pos hp6.pos _))
  by_cases hmod : forcedSq p6 = true
  · rw [hmod] at hchk; simp only [↓reduceIte, decide_eq_true_eq] at hchk
    have hL2 := mulLo_sound hL (sigma_lb_ge2 hp6 (hsq6 hmod)) (pow_pos hp6.pos 4)
    have hcomb : mulLo L (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1) (p6 ^ 4) * m ^ 2 ≤
        Scale * sigma 1 (m ^ 2) := by
      rw [hsig, hm2]; exact hL2
    exact elim_lb_target hm0 (by decide) heq hcomb hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases he1 : e6 = 1
    · have hU1 := mulHi_sound hU (sigma_ub_eq1 hp6 he1) (pow_pos hp6.pos 2)
      have hcomb : Scale * sigma 1 (m ^ 2) ≤
          mulHi U (p6 ^ 2 + p6 + 1) (p6 ^ 2) * m ^ 2 := by
        rw [hsig, hm2]; exact hU1
      exact elim_ub_target hm0 heq hDm hcomb hchk.1
    · have hL2 := mulLo_sound hL (sigma_lb_ge2 (e := e6) hp6 (by omega)) (pow_pos hp6.pos 4)
      have hcomb : mulLo L (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1) (p6 ^ 4) * m ^ 2 ≤
          Scale * sigma 1 (m ^ 2) := by
        rw [hsig, hm2]; exact hL2
      exact elim_lb_target hm0 (by decide) heq hcomb hchk.2

private def p6Walk (U L p5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * Scale * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) then true
    else (hasDiv u checkDivs || p6SingleOk U L u) && p6Walk U L p5 fuel (u - 2)

private lemma false_of_p6Walk {m A SA U L p5 p6 e6 : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6) (he6 : 1 ≤ e6)
    (hsq6 : forcedSq p6 = true → 2 ≤ e6)
    (hSA_lt : Scale < A)
    (hU : Scale * SA ≤ U * A) (hL : L * A ≤ Scale * SA)
    (hm2 : m ^ 2 = A * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * Scale * p6 ^ 2) :
    ∀ (fuel u : ℕ), p6 ≤ u → u % 2 = 1 → p6Walk U L p5 fuel u = true → False := by
  intro fuel
  induction fuel with
  | zero => intro u _ _ h; simp [p6Walk] at h
  | succ fuel ih =>
    intro u hpu huo hchk
    unfold p6Walk at hchk
    have hnotle : ¬ u ≤ p5 := by omega
    simp only [hnotle, ↓reduceIte] at hchk
    have hfail : ¬ (27 * Scale * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) := by
      apply not_le_of_gt
      have hq := quad_mono hpu
      have h1 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 ≤ 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by
        calc 26 * L * (u ^ 2 + u + 1) * p6 ^ 2
            = (26 * L) * ((u ^ 2 + u + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * L) * (u ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by ring
      have h2 : 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 < 27 * Scale * p6 ^ 2 * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpu) 2)
      have h3 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 < 27 * Scale * u ^ 2 * p6 ^ 2 := by
        have : 27 * Scale * p6 ^ 2 * u ^ 2 = 27 * Scale * u ^ 2 * p6 ^ 2 := by ring
        exact lt_of_le_of_lt h1 (this ▸ h2)
      exact Nat.lt_of_mul_lt_mul_right h3
    rw [decide_eq_false hfail] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hchk
    by_cases hpeq : p6 = u
    · subst hpeq
      rcases hchk.1 with hd | hsing
      · exact not_prime_of_hasDiv hd checkDivs_ge2 hp6
      · exact false_of_p6SingleOk hm0 hp6 he6 hsq6 hSA_lt hU hL hm2 hsig heq hsing
    · have h2u : 2 < u := by have := hp6.two_le; omega
      exact ih (u - 2) (by omega) (by omega) hchk.2

private def checkP6 (U L p5 : ℕ) : Bool :=
  if decide (27 * Scale ≤ 26 * L) then true
  else if decide (27 * Scale ≤ 26 * U) then false
  else
    let hi := (27 * Scale) / (27 * Scale - 26 * U)
    let u := if hi % 2 == 0 then hi - 1 else hi
    p6Walk U L p5 4 u

private lemma false_of_checkP6 {m A SA p5 p6 e6 U L : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6) (he6 : 1 ≤ e6)
    (hsq6 : forcedSq p6 = true → 2 ≤ e6)
    (hSA_lt : Scale < A)
    (hU : Scale * SA ≤ U * A) (hL : L * A ≤ Scale * SA)
    (hm2 : m ^ 2 = A * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP6 U L p5 = true) : False := by
  unfold checkP6 at hchk
  by_cases hlb : 27 * Scale ≤ 26 * L
  · have hcomb : L * m ^ 2 ≤ Scale * sigma 1 (m ^ 2) := by
      calc L * m ^ 2 = (L * A) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ (Scale * SA) * sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul hL (le_sigma_self (pow_ne_zero _ hp6.ne_zero))
        _ = Scale * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lb_target hm0 (by decide) heq hcomb hlb
  rw [decide_eq_false hlb] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub : 27 * Scale ≤ 26 * U
  · simp [hub] at hchk
  rw [decide_eq_false hub] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hApos : 0 < A := by omega
  have hUpos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, zero_mul] at hU
    have hsigpos : 0 < sigma 1 (m ^ 2) :=
      lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2) (le_sigma_self (pow_ne_zero 2 hm0))
    rw [hsig] at hsigpos
    have : 0 < Scale * SA := Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_right hsigpos)
    omega
  have hstrict : (Scale * (p6 - 1)) * sigma 1 (m ^ 2) < (U * p6) * m ^ 2 := by
    calc (Scale * (p6 - 1)) * sigma 1 (m ^ 2)
        = (Scale * SA) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
      _ ≤ (U * A) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul_right _ hU
      _ < (U * A) * (p6 * p6 ^ (2 * e6)) :=
          Nat.mul_lt_mul_of_pos_left (sigma_ub_strict p6 (2 * e6) hp6) (Nat.mul_pos hUpos hApos)
      _ = (U * p6) * m ^ 2 := by rw [hm2]; ring
  have hMlt : Scale * (p6 - 1) < m ^ 2 := by
    have hle : p6 - 1 ≤ p6 ^ (2 * e6) :=
      le_trans (Nat.sub_le p6 1) (Nat.le_self_pow (by omega) p6)
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le hSA_lt hle (pow_pos hp6.pos _)
  have hup : 27 * Scale * (p6 - 1) ≤ 26 * U * p6 := by
    have := ub_ratio_strict hm0 heq hMlt hstrict; linarith only [this]
  have hden : 0 < 27 * Scale - 26 * U := by omega
  have hmul : (27 * Scale - 26 * U) * p6 ≤ 27 * Scale := by
    zify [hp6.one_le, (show 26 * U ≤ 27 * Scale by omega)] at hup ⊢
    nlinarith only [hup]
  set hi := (27 * Scale) / (27 * Scale - 26 * U)
  have hp6_hi : p6 ≤ hi := (Nat.le_div_iff_mul_le hden).mpr (by rw [mul_comm]; exact hmul)
  set u := if hi % 2 == 0 then hi - 1 else hi
  have hp6_u : p6 ≤ u := by
    dsimp only [u]; split_ifs with h
    · simp only [beq_iff_eq] at h; omega
    · exact hp6_hi
  have hu_odd : u % 2 = 1 := by
    have : 2 ≤ hi := le_trans hp6.two_le hp6_hi
    dsimp only [u]; split_ifs with h <;> (simp only [beq_iff_eq] at h; omega)
  have hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * Scale * p6 ^ 2 := by
    by_contra hge
    have hcomb : (L * (p6 ^ 2 + p6 + 1)) * m ^ 2 ≤ (Scale * p6 ^ 2) * sigma 1 (m ^ 2) := by
      calc (L * (p6 ^ 2 + p6 + 1)) * m ^ 2
          = (L * A) * ((p6 ^ 2 + p6 + 1) * p6 ^ (2 * e6)) := by rw [hm2]; ring
        _ ≤ (Scale * SA) * (p6 ^ 2 * sigma 1 (p6 ^ (2 * e6))) :=
            Nat.mul_le_mul hL (sigma_lb_ge1 hp6 he6)
        _ = (Scale * p6 ^ 2) * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lb_target hm0 (Nat.mul_pos (by decide) (pow_pos hp6.pos 2)) heq hcomb
      (by linarith only [Nat.le_of_not_lt hge])
  exact false_of_p6Walk hm0 hp6 hp6o h56 he6 hsq6 hSA_lt hU hL hm2 hsig heq hlo 4 u hp6_u hu_odd hchk

private def checkP5 (U4 L4 p5 : ℕ) : Bool :=
  if hasDiv p5 checkDivs then true
  else
    let s1 := p5 ^ 2 + p5 + 1
    let k1 := p5 ^ 2
    let s2 := p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k2 := p5 ^ 4
    if forcedSq p5 then
      checkP6 (mulHi U4 p5 (p5 - 1)) (mulLo L4 s2 k2) p5
    else
      let U5 := mulHi U4 p5 (p5 - 1)
      let L5 := mulLo L4 s1 k1
      if checkP6 U5 L5 p5 then true
      else
        checkP6 (mulHi U4 s1 k1) L5 p5 &&
        checkP6 U5 (mulLo L4 s2 k2) p5

private lemma false_of_checkP5 {m A SA p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1)
    (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hsq5 : forcedSq p5 = true → 2 ≤ e5)
    (hsq6 : forcedSq p6 = true → 2 ≤ e6)
    (hSA_lt : Scale < A)
    (hU4 : Scale * SA ≤ U4 * A) (hL4 : L4 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5 U4 L4 p5 = true) : False := by
  unfold checkP5 at hchk
  by_cases hdiv : hasDiv p5 checkDivs = true
  · exact absurd hp5 (not_prime_of_hasDiv hdiv checkDivs_ge2)
  rw [Bool.eq_false_iff.mpr hdiv] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hSA5 : Scale < A * p5 ^ (2 * e5) :=
    lt_of_lt_of_le hSA_lt (Nat.le_mul_of_pos_right A (pow_pos hp5.pos _))
  have hU5 := mulHi_sound hU4 (sigma_ub_le p5 (2 * e5) hp5) (Nat.sub_pos_of_lt hp5.one_lt)
  by_cases hmod : forcedSq p5 = true
  · rw [hmod] at hchk; simp only [↓reduceIte] at hchk
    have hL5 := mulLo_sound hL4 (sigma_lb_ge2 hp5 (hsq5 hmod)) (pow_pos hp5.pos 4)
    exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hsq6 hSA5 hU5 hL5 hm2 hsig heq hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL5_1 := mulLo_sound hL4 (sigma_lb_ge1 hp5 he5) (pow_pos hp5.pos 2)
    by_cases hfast : checkP6 (mulHi U4 p5 (p5 - 1))
        (mulLo L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = true
    · exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hsq6 hSA5 hU5 hL5_1 hm2 hsig heq hfast
    rw [Bool.eq_false_iff.mpr hfast] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he1 : e5 = 1
    · have hU5_1 := mulHi_sound hU4 (sigma_ub_eq1 hp5 he1) (pow_pos hp5.pos 2)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hsq6 hSA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
    · have hL5_2 := mulLo_sound hL4 (sigma_lb_ge2 (e := e5) hp5 (by omega)) (pow_pos hp5.pos 4)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hsq6 hSA5 hU5 hL5_2 hm2 hsig heq hchk.2

private def checkP5Range (U4 L4 depth p4 skip : ℕ) : Bool :=
  if decide (27 * Scale ≤ 26 * L4) then true
  else if decide (27 * Scale ≤ 26 * U4) then false
  else
    let h := 27 * Scale - 26 * U4
    let M0 := max (p4 + 2) ((52 * U4) / h + 2)
    let M1 := if M0 % 2 == 0 then M0 + 1 else M0
    let M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * Scale * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
    decide (2 ≤ M) &&
    decide (26 * U4 * M * (M + 2) < 27 * Scale * (M - 1) * (M + 1)) &&
    decide (M ≤ p4 + 2 + 2 ^ (depth + 1)) &&
    oddTree (fun p5 => if p5 == skip then true else checkP5 U4 L4 p5) M depth (p4 + 2)

private lemma false_of_checkP5Range {m A SA p4 p5 p6 e5 e6 U4 L4 depth skip : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hne_skip : p5 ≠ skip)
    (hsq5 : forcedSq p5 = true → 2 ≤ e5)
    (hsq6 : forcedSq p6 = true → 2 ≤ e6)
    (hSA_lt : Scale < A)
    (hU4 : Scale * SA ≤ U4 * A) (hL4 : L4 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5Range U4 L4 depth p4 skip = true) : False := by
  unfold checkP5Range at hchk
  by_cases hlb : 27 * Scale ≤ 26 * L4
  · have h5 := le_sigma_self (pow_ne_zero (2 * e5) hp5.ne_zero)
    have h6 := le_sigma_self (pow_ne_zero (2 * e6) hp6.ne_zero)
    have hcomb : L4 * m ^ 2 ≤ Scale * sigma 1 (m ^ 2) := by
      calc L4 * m ^ 2 = ((L4 * A) * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ ((Scale * SA) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hL4 h5) h6
        _ = Scale * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lb_target hm0 (by decide) heq hcomb hlb
  rw [decide_eq_false hlb] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub : 27 * Scale ≤ 26 * U4
  · simp [hub] at hchk
  rw [decide_eq_false hub] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set h := 27 * Scale - 26 * U4
  set M0 := max (p4 + 2) ((52 * U4) / h + 2)
  set M1 := if M0 % 2 == 0 then M0 + 1 else M0
  set M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * Scale * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hM2, hMub⟩, hMcov⟩, hall⟩
  have hp5_lt : p5 < M := by
    by_contra hge
    have hp5M : M ≤ p5 := by omega
    have hp6M : M + 2 ≤ p6 := by omega
    have hu5 := sigma_ub_at (e := e5) hp5 (by omega) hp5M
    have hu6 := sigma_ub_at (e := e6) hp6 (by omega) hp6M
    have hU : (Scale * (M - 1) * (M + 1)) * sigma 1 (m ^ 2) ≤ (U4 * M * (M + 2)) * m ^ 2 := by
      calc (Scale * (M - 1) * (M + 1)) * sigma 1 (m ^ 2)
          = ((Scale * SA) * ((M - 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M + 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ ((U4 * A) * (M * p5 ^ (2 * e5))) * ((M + 2) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hU4 hu5) hu6
        _ = (U4 * M * (M + 2)) * m ^ 2 := by rw [hm2]; ring
    have hDm : Scale * (M - 1) * (M + 1) < m ^ 2 := by
      have h5le : M - 1 ≤ p5 ^ (2 * e5) :=
        le_trans (le_trans (Nat.sub_le M 1) hp5M) (Nat.le_self_pow (by omega) p5)
      have h6le : M + 1 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hSA_lt h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_ub_target hm0 heq hDm hU (by linarith only [hMub])
  have helim := oddTree_sound depth (p4 + 2) p5 hall (by omega)
    (lt_of_lt_of_le hp5_lt hMcov) (by omega) hp5_lt
  have hbeq : (p5 == skip) = false := beq_eq_false_iff_ne.mpr hne_skip
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at helim
  exact false_of_checkP5 hm0 hp5 hp6 hp6o h56 he5 he6 hsq5 hsq6 hSA_lt hU4 hL4 hm2 hsig heq helim

private def checkP4 (U0 L0 depth p4 : ℕ) : Bool :=
  let s1 := p4 ^ 2 + p4 + 1
  let k1 := p4 ^ 2
  let s2 := p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k2 := p4 ^ 4
  if forcedSq p4 then
    checkP5Range (mulHi U0 p4 (p4 - 1)) (mulLo L0 s2 k2) depth p4 0
  else
    let U4 := mulHi U0 p4 (p4 - 1)
    let L4 := mulLo L0 s1 k1
    if checkP5Range U4 L4 depth p4 0 then true
    else
      checkP5Range (mulHi U0 s1 k1) L4 depth p4 0 &&
      checkP5Range U4 (mulLo L0 s2 k2) depth p4 0

private lemma false_of_checkP4 {m A SA p4 p5 p6 e4 e5 e6 U0 L0 depth : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hsq4 : forcedSq p4 = true → 2 ≤ e4)
    (hsq5 : forcedSq p5 = true → 2 ≤ e5)
    (hsq6 : forcedSq p6 = true → 2 ≤ e6)
    (hSA_lt : Scale < A)
    (hU0 : Scale * SA ≤ U0 * A) (hL0 : L0 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP4 U0 L0 depth p4 = true) : False := by
  unfold checkP4 at hchk
  have hSA4 : Scale < A * p4 ^ (2 * e4) :=
    lt_of_lt_of_le hSA_lt (Nat.le_mul_of_pos_right A (pow_pos hp4.pos _))
  have hU4 := mulHi_sound hU0 (sigma_ub_le p4 (2 * e4) hp4) (Nat.sub_pos_of_lt hp4.one_lt)
  have hne0 : p5 ≠ 0 := hp5.ne_zero
  by_cases hmod : forcedSq p4 = true
  · rw [hmod] at hchk; simp only [↓reduceIte] at hchk
    have hL4 := mulLo_sound hL0 (sigma_lb_ge2 hp4 (hsq4 hmod)) (pow_pos hp4.pos 4)
    exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hne0 hsq5 hsq6
      hSA4 hU4 hL4 hm2 hsig heq hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL4_1 := mulLo_sound hL0 (sigma_lb_ge1 hp4 he4) (pow_pos hp4.pos 2)
    by_cases hfast : checkP5Range (mulHi U0 p4 (p4 - 1))
        (mulLo L0 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) depth p4 0 = true
    · exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hne0 hsq5 hsq6
        hSA4 hU4 hL4_1 hm2 hsig heq hfast
    rw [Bool.eq_false_iff.mpr hfast] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he1 : e4 = 1
    · have hU4_1 := mulHi_sound hU0 (sigma_ub_eq1 hp4 he1) (pow_pos hp4.pos 2)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hne0 hsq5 hsq6
        hSA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
    · have hL4_2 := mulLo_sound hL0 (sigma_lb_ge2 (e := e4) hp4 (by omega)) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hne0 hsq5 hsq6
        hSA4 hU4 hL4_2 hm2 hsig heq hchk.2

/-! ### Six-prime factorization helpers -/

private lemma decompose6 {m : ℕ} (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hst : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hst <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hst).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hst).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf⟩

private lemma split_sigma6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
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
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b →
      Nat.Coprime (a ^ (2 * m.factorization a)) (b ^ (2 * m.factorization b)) :=
    fun ha hb hlt => (ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow _ _
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 := Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12) (hcop hp1 hp3 h13)) (hcop hp1 hp4 h14)) (hcop hp1 hp5 h15)) (hcop hp1 hp6 h16)
  have c2 := Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23) (hcop hp2 hp4 h24)) (hcop hp2 hp5 h25)) (hcop hp2 hp6 h26)
  have c3 := Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34) (hcop hp3 hp5 h35)) (hcop hp3 hp6 h36)
  have c4 := Nat.Coprime.mul_right (hcop hp4 hp5 h45) (hcop hp4 hp6 h46)
  have c5 := hcop hp5 hp6 h56
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

/-! ### Prime-power divisibility witnesses -/

private lemma prime_991 : Nat.Prime 991 := by norm_num
private lemma prime_127 : Nat.Prime 127 := by norm_num

private lemma sigma_109_4 (hp : Nat.Prime 109) : sigma 1 (109 ^ 4) = 31 * 4595651 :=
  sigma_eval 109 4 (31 * 4595651) hp (by norm_num)
private lemma sigma_113_2 (hp : Nat.Prime 113) : sigma 1 (113 ^ 2) = 991 * 13 :=
  sigma_eval 113 2 (991 * 13) hp (by norm_num)
private lemma sigma_113_6 (hp : Nat.Prime 113) : sigma 1 (113 ^ 6) = 7 * 300077229649 :=
  sigma_eval 113 6 (7 * 300077229649) hp (by norm_num)
private lemma sigma_131_4 (hp : Nat.Prime 131) : sigma 1 (131 ^ 4) = 5 * 59353061 :=
  sigma_eval 131 4 (5 * 59353061) hp (by norm_num)
private lemma sigma_131_6 (hp : Nat.Prime 131) : sigma 1 (131 ^ 6) = 127 * 40100703931 :=
  sigma_eval 131 6 (127 * 40100703931) hp (by norm_num)
private lemma sigma_139_4 (hp : Nat.Prime 139) : sigma 1 (139 ^ 4) = 41 * 9170881 :=
  sigma_eval 139 4 (41 * 9170881) hp (by norm_num)
private lemma sigma_139_6 (hp : Nat.Prime 139) : sigma 1 (139 ^ 6) = 29 * 250510836689 :=
  sigma_eval 139 6 (29 * 250510836689) hp (by norm_num)
private lemma sigma_211_4 (hp : Nat.Prime 211) : sigma 1 (211 ^ 4) = 5 * 398311621 :=
  sigma_eval 211 4 (5 * 398311621) hp (by norm_num)
private lemma sigma_211_6 (hp : Nat.Prime 211) : sigma 1 (211 ^ 6) = 7 * 12666594056131 :=
  sigma_eval 211 6 (7 * 12666594056131) hp (by norm_num)

/-! ### Verified `p₄` certificates for `p₃ = 127` and `p₃ = 131` -/

private lemma p4_cases_127 {p : ℕ} (hp : p.Prime) (hlo : 127 < p) (hhi : p < 255) :
    p = 131 ∨
    p = 137 ∨
    p = 139 ∨
    p = 149 ∨
    p = 151 ∨
    p = 157 ∨
    p = 163 ∨
    p = 167 ∨
    p = 173 ∨
    p = 179 ∨
    p = 181 ∨
    p = 191 ∨
    p = 193 ∨
    p = 197 ∨
    p = 199 ∨
    p = 211 ∨
    p = 223 ∨
    p = 227 ∨
    p = 229 ∨
    p = 233 ∨
    p = 239 ∨
    p = 241 ∨
    p = 251 := by
  by_contra h
  simp only [not_or] at h
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

private lemma p4_cases_131_1 {p : ℕ} (hp : p.Prime) (hlo : 131 < p) (hhi : p < 251) :
    p = 137 ∨
    p = 139 ∨
    p = 149 ∨
    p = 151 ∨
    p = 157 ∨
    p = 163 ∨
    p = 167 ∨
    p = 173 ∨
    p = 179 ∨
    p = 181 ∨
    p = 191 ∨
    p = 193 ∨
    p = 197 ∨
    p = 199 ∨
    p = 211 ∨
    p = 223 ∨
    p = 227 ∨
    p = 229 ∨
    p = 233 ∨
    p = 239 ∨
    p = 241 := by
  by_contra h
  simp only [not_or] at h
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

private lemma p4_cases_131_4 {p : ℕ} (hp : p.Prime) (hlo : 131 < p) (hhi : p < 251) :
    p = 137 ∨
    p = 139 ∨
    p = 149 ∨
    p = 151 ∨
    p = 157 ∨
    p = 163 ∨
    p = 167 ∨
    p = 173 ∨
    p = 179 ∨
    p = 181 ∨
    p = 191 ∨
    p = 193 ∨
    p = 197 ∨
    p = 199 ∨
    p = 211 ∨
    p = 223 ∨
    p = 227 ∨
    p = 229 ∨
    p = 233 ∨
    p = 239 ∨
    p = 241 := by
  by_contra h
  simp only [not_or] at h
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

private lemma poly_109_6 : 109 ^ 6 + 109 ^ 5 + 109 ^ 4 + 109 ^ 3 + 109 ^ 2 + 109 + 1 = 1692628815571 := by norm_num
private lemma poly_113_4 : 113 ^ 4 + 113 ^ 3 + 113 ^ 2 + 113 + 1 = 164503141 := by norm_num
private lemma poly_113_8 : 113 ^ 8 + 113 ^ 7 + 113 ^ 6 + 113 ^ 5 + 113 ^ 4 + 113 ^ 3 + 113 ^ 2 + 113 + 1 = 26821803017716681 := by norm_num
private lemma poly_127_4 : 127 ^ 4 + 127 ^ 3 + 127 ^ 2 + 127 + 1 = 262209281 := by norm_num
private lemma poly_131_2 : 131 ^ 2 + 131 + 1 = 17293 := by norm_num
private lemma poly_131_8 : 131 ^ 8 + 131 ^ 7 + 131 ^ 6 + 131 ^ 5 + 131 ^ 4 + 131 ^ 3 + 131 ^ 2 + 131 + 1 = 87397358880306289 := by norm_num
private lemma poly_139_8 : 139 ^ 8 + 139 ^ 7 + 139 ^ 6 + 139 ^ 5 + 139 ^ 4 + 139 ^ 3 + 139 ^ 2 + 139 + 1 = 140363476394377041 := by norm_num
private lemma poly_211_8 : 211 ^ 8 + 211 ^ 7 + 211 ^ 6 + 211 ^ 5 + 211 ^ 4 + 211 ^ 3 + 211 ^ 2 + 211 + 1 = 3947506037811057969 := by norm_num

private abbrev U127 : ℕ := 1026352014571262
private abbrev L127 : ℕ := 1026352014484481
private abbrev U131_1 : ℕ := 1026102896232662
private abbrev L131_1 : ℕ := 1026102896176960
private abbrev U131_4 : ℕ := 1026103352665855
private abbrev L131_4 : ℕ := 1026103352610152

private lemma cert127_131 : checkP4 U127 L127 8 131 = true := by decide
private lemma cert127_137 : checkP4 U127 L127 8 137 = true := by decide
private lemma cert127_139 : checkP4 U127 L127 8 139 = true := by decide
private lemma cert127_149 : checkP4 U127 L127 7 149 = true := by decide
private lemma cert127_151 : checkP4 U127 L127 7 151 = true := by decide
private lemma cert127_157 : checkP4 U127 L127 7 157 = true := by decide
private lemma cert127_163 : checkP4 U127 L127 7 163 = true := by decide
private lemma cert127_167 : checkP4 U127 L127 7 167 = true := by decide
private lemma cert127_173 : checkP4 U127 L127 7 173 = true := by decide
private lemma cert127_179 : checkP4 U127 L127 7 179 = true := by decide
private lemma cert127_181 : checkP4 U127 L127 7 181 = true := by decide
private lemma cert127_191 : checkP4 U127 L127 6 191 = true := by decide
private lemma cert127_193 : checkP4 U127 L127 6 193 = true := by decide
private lemma cert127_197 : checkP4 U127 L127 6 197 = true := by decide
private lemma cert127_199 : checkP4 U127 L127 6 199 = true := by decide
private lemma cert127_211 : checkP4 U127 L127 6 211 = true := by decide
private lemma cert127_223 : checkP4 U127 L127 5 223 = true := by decide
private lemma cert127_227 : checkP4 U127 L127 5 227 = true := by decide
private lemma cert127_229 : checkP4 U127 L127 5 229 = true := by decide
private lemma cert127_233 : checkP4 U127 L127 5 233 = true := by decide
private lemma cert127_239 : checkP4 U127 L127 4 239 = true := by decide
private lemma cert127_241 : checkP4 U127 L127 4 241 = true := by decide
private lemma cert127_251 : checkP4 U127 L127 2 251 = true := by decide

private lemma cert131_1_137 : checkP4 U131_1 L131_1 8 137 = true := by decide
private lemma cert131_1_149 : checkP4 U131_1 L131_1 7 149 = true := by decide
private lemma cert131_1_151 : checkP4 U131_1 L131_1 7 151 = true := by decide
private lemma cert131_1_157 : checkP4 U131_1 L131_1 7 157 = true := by decide
private lemma cert131_1_163 : checkP4 U131_1 L131_1 7 163 = true := by decide
private lemma cert131_1_167 : checkP4 U131_1 L131_1 7 167 = true := by decide
private lemma cert131_1_173 : checkP4 U131_1 L131_1 7 173 = true := by decide
private lemma cert131_1_179 : checkP4 U131_1 L131_1 7 179 = true := by decide
private lemma cert131_1_181 : checkP4 U131_1 L131_1 6 181 = true := by decide
private lemma cert131_1_191 : checkP4 U131_1 L131_1 6 191 = true := by decide
private lemma cert131_1_193 : checkP4 U131_1 L131_1 6 193 = true := by decide
private lemma cert131_1_197 : checkP4 U131_1 L131_1 6 197 = true := by decide
private lemma cert131_1_199 : checkP4 U131_1 L131_1 6 199 = true := by decide
private lemma cert131_1_211 : checkP4 U131_1 L131_1 5 211 = true := by decide
private lemma cert131_1_223 : checkP4 U131_1 L131_1 5 223 = true := by decide
private lemma cert131_1_227 : checkP4 U131_1 L131_1 5 227 = true := by decide
private lemma cert131_1_229 : checkP4 U131_1 L131_1 5 229 = true := by decide
private lemma cert131_1_233 : checkP4 U131_1 L131_1 4 233 = true := by decide
private lemma cert131_1_239 : checkP4 U131_1 L131_1 4 239 = true := by decide
private lemma cert131_1_241 : checkP4 U131_1 L131_1 3 241 = true := by decide
private lemma cert131_1_139_skip :
    checkP5Range 1033538424466233 1033538424410126 8 139 211 = true := by decide
private lemma cert131_1_139_211_e2 :
    checkP6 1038460035954947 1038460035954936 211 = true := by decide
private lemma cert131_1_139_211_e4 :
    checkP6 1038460036011311 1038460036011299 211 = true := by decide

private lemma cert131_4_137 : checkP4 U131_4 L131_4 8 137 = true := by decide
private lemma cert131_4_149 : checkP4 U131_4 L131_4 7 149 = true := by decide
private lemma cert131_4_151 : checkP4 U131_4 L131_4 7 151 = true := by decide
private lemma cert131_4_157 : checkP4 U131_4 L131_4 7 157 = true := by decide
private lemma cert131_4_163 : checkP4 U131_4 L131_4 7 163 = true := by decide
private lemma cert131_4_167 : checkP4 U131_4 L131_4 7 167 = true := by decide
private lemma cert131_4_173 : checkP4 U131_4 L131_4 7 173 = true := by decide
private lemma cert131_4_179 : checkP4 U131_4 L131_4 7 179 = true := by decide
private lemma cert131_4_181 : checkP4 U131_4 L131_4 6 181 = true := by decide
private lemma cert131_4_191 : checkP4 U131_4 L131_4 6 191 = true := by decide
private lemma cert131_4_193 : checkP4 U131_4 L131_4 6 193 = true := by decide
private lemma cert131_4_197 : checkP4 U131_4 L131_4 6 197 = true := by decide
private lemma cert131_4_199 : checkP4 U131_4 L131_4 6 199 = true := by decide
private lemma cert131_4_211 : checkP4 U131_4 L131_4 5 211 = true := by decide
private lemma cert131_4_223 : checkP4 U131_4 L131_4 5 223 = true := by decide
private lemma cert131_4_227 : checkP4 U131_4 L131_4 5 227 = true := by decide
private lemma cert131_4_229 : checkP4 U131_4 L131_4 5 229 = true := by decide
private lemma cert131_4_233 : checkP4 U131_4 L131_4 4 233 = true := by decide
private lemma cert131_4_239 : checkP4 U131_4 L131_4 4 239 = true := by decide
private lemma cert131_4_241 : checkP4 U131_4 L131_4 3 241 = true := by decide
private lemma cert131_4_139_skip :
    checkP5Range 1033538884206912 1033538884150805 8 139 211 = true := by decide
private lemma cert131_4_139_211_e2 :
    checkP6 1038460497884867 1038460497884856 211 = true := by decide
private lemma cert131_4_139_211_e4 :
    checkP6 1038460497941231 1038460497941219 211 = true := by decide

theorem OMA.solution :
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro m hodd hc6 hge109 h109d h113d hgt113 hle131 hm3 hm7 _h841 _h6889 hs_e
    _hs3 hs5 hs7 _hs17 _hs19 hs29 hs31 hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ := decompose6 hc6
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun _ hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp4o := hodd_p hp4 h4d
  have hp5o := hodd_p hp5 h5d
  have hp6o := hodd_p hp6 h6d
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 109 := by
    have hm1' := hmem_p (by norm_num) h109d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
    have hle : p1 ≤ 109 := by
      rcases hm1' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge109 p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 113 := by
    have hm2' := hmem_p (by norm_num) h113d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
    have hle : p2 ≤ 113 := by
      rcases hm2' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    interval_cases p2 <;> exact absurd hp2 (by norm_num)
  subst hp2_eq
  have hp3_lo : 127 ≤ p3 := hgt113 p3 hp3 h3d h23
  have hp3_hi : p3 ≤ 131 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle131
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
  have hp3_cases : p3 = 127 ∨ p3 = 131 := by
    interval_cases p3 <;> first | left; rfl | right; rfl | exact absurd hp3 (by norm_num)
  obtain ⟨hm2, hsig⟩ := split_sigma6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he_ge1 : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he2_1 := he_ge1 hp2 h2d
  have he3_1 := he_ge1 hp3 h3d
  have he4_1 := he_ge1 hp4 h4d
  have he5_1 := he_ge1 hp5 h5d
  have he6_1 := he_ge1 hp6 h6d
  have he1_2 : 2 ≤ m.factorization 109 :=
    (hp1.pow_dvd_iff_le_factorization hm0).mp (hm3 109 hp1 h1d (by decide))
  have he1_3 : 3 ≤ m.factorization 109 := by
    by_contra hlt
    have he1_eq : m.factorization 109 = 2 := by linarith only [hlt, he1_2]
    have hd1 : sigma 1 (109 ^ (2 * m.factorization 109)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
    rw [he1_eq] at hd1
    have hval : sigma 1 (109 ^ (2 * 2)) = 31 * 4595651 := sigma_109_4 hp1
    rw [hval] at hd1
    exact hs31 (dvd_trans (dvd_mul_right 31 4595651) hd1)
  have he2_2 : 2 ≤ m.factorization 113 := by
    by_contra hlt
    have he2_eq : m.factorization 113 = 1 := by linarith only [hlt, he2_1]
    have hnot : ¬ 991 ∣ sigma 1 (m ^ 2) :=
      hs_e 991 prime_991 (by decide) euler_bad_991
    have hd2 : sigma 1 (113 ^ (2 * m.factorization 113)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    rw [he2_eq] at hd2
    have hval : sigma 1 (113 ^ (2 * 1)) = 991 * 13 := sigma_113_2 hp2
    rw [hval] at hd2
    exact hnot (dvd_trans (dvd_mul_right 991 13) hd2)
  have he2_ne3 : m.factorization 113 ≠ 3 := by
    intro he2_eq
    have hd2 : sigma 1 (113 ^ (2 * m.factorization 113)) ∣ sigma 1 (m ^ 2) := by
      rw [hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    rw [he2_eq] at hd2
    have hval : sigma 1 (113 ^ (2 * 3)) = 7 * 300077229649 := sigma_113_6 hp2
    rw [hval] at hd2
    exact hs7 (dvd_trans (dvd_mul_right 7 300077229649) hd2)
  have hsq_p : ∀ {p : ℕ}, p.Prime → p ∣ m → forcedSq p = true → 2 ≤ m.factorization p := by
    intro p hp hd hmod
    simp only [forcedSq, Bool.or_eq_true, beq_iff_eq] at hmod
    have hsq : p ^ 2 ∣ m := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    exact (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have hsq4 := hsq_p hp4 h4d
  have hsq5 := hsq_p hp5 h5d
  have hsq6 := hsq_p hp6 h6d
  have hU_p4_cut : ∀ {A0 SA0 U0 M4 : ℕ},
      Scale < A0 → Scale * SA0 ≤ U0 * A0 →
      m ^ 2 = ((A0 * p4 ^ (2 * m.factorization p4)) * p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) →
      sigma 1 (m ^ 2) = ((SA0 * sigma 1 (p4 ^ (2 * m.factorization p4))) *
        sigma 1 (p5 ^ (2 * m.factorization p5))) * sigma 1 (p6 ^ (2 * m.factorization p6)) →
      1 < M4 → 26 * (U0 * M4 * (M4 + 2) * (M4 + 4)) < 27 * (Scale * (M4 - 1) * (M4 + 1) * (M4 + 3)) →
      p4 < M4 := by
    intro A0 SA0 U0 M4 hSA0 hU0 hm2' hsig' hM1 hrat
    by_contra hge
    have hp4M : M4 ≤ p4 := by omega
    have hp5M : M4 + 2 ≤ p5 := by omega
    have hp6M : M4 + 4 ≤ p6 := by omega
    have hu4 := sigma_ub_at (e := m.factorization p4) hp4 hM1 hp4M
    have hu5 := sigma_ub_at (e := m.factorization p5) hp5 (by omega) hp5M
    have hu6 := sigma_ub_at (e := m.factorization p6) hp6 (by omega) hp6M
    have hU : (Scale * (M4 - 1) * (M4 + 1) * (M4 + 3)) * sigma 1 (m ^ 2) ≤
        (U0 * M4 * (M4 + 2) * (M4 + 4)) * m ^ 2 := by
      calc (Scale * (M4 - 1) * (M4 + 1) * (M4 + 3)) * sigma 1 (m ^ 2)
          = (((Scale * SA0) * ((M4 - 1) * sigma 1 (p4 ^ (2 * m.factorization p4)))) *
              ((M4 + 1) * sigma 1 (p5 ^ (2 * m.factorization p5)))) *
              ((M4 + 3) * sigma 1 (p6 ^ (2 * m.factorization p6))) := by rw [hsig']; ring
        _ ≤ (((U0 * A0) * (M4 * p4 ^ (2 * m.factorization p4))) *
              ((M4 + 2) * p5 ^ (2 * m.factorization p5))) *
              ((M4 + 4) * p6 ^ (2 * m.factorization p6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU0 hu4) hu5) hu6
        _ = (U0 * M4 * (M4 + 2) * (M4 + 4)) * m ^ 2 := by rw [hm2']; ring
    have hDm : Scale * (M4 - 1) * (M4 + 1) * (M4 + 3) < m ^ 2 := by
      have h4le : M4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      have h5le : M4 + 1 ≤ p5 ^ (2 * m.factorization p5) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      have h6le : M4 + 3 ≤ p6 ^ (2 * m.factorization p6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2']
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le hSA0 h4le (pow_pos hp4.pos _))
          h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_ub_target hm0 heq hDm hU hrat
  rcases hp3_cases with rfl | rfl
  · -- Branch 1: p3 = 127
    have he3_2 : 2 ≤ m.factorization 127 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm3 127 hp3 h3d (by decide))
    set A0 := (109 ^ (2 * m.factorization 109) * 113 ^ (2 * m.factorization 113)) *
      127 ^ (2 * m.factorization 127)
    set SA0 := (sigma 1 (109 ^ (2 * m.factorization 109)) * sigma 1 (113 ^ (2 * m.factorization 113))) *
      sigma 1 (127 ^ (2 * m.factorization 127))
    have hSA0_lt : Scale < A0 := by
      have h1 : 109 ^ 6 ≤ 109 ^ (2 * m.factorization 109) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 113 ^ 4 ≤ 113 ^ (2 * m.factorization 113) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 127 ^ 4 ≤ 127 ^ (2 * m.factorization 127) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le (by norm_num : Scale < (109 ^ 6 * 113 ^ 4) * 127 ^ 4)
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
    have hU0 : Scale * SA0 ≤ U127 * A0 := by
      have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
      have h1 := mulHi_sound h0 (sigma_ub_le 109 (2 * m.factorization 109) hp1) (by decide)
      have h2 := mulHi_sound h1 (sigma_ub_le 113 (2 * m.factorization 113) hp2) (by decide)
      have h3 := mulHi_sound h2 (sigma_ub_le 127 (2 * m.factorization 127) hp3) (by decide)
      have hev : mulHi (mulHi (mulHi Scale 109 (109 - 1)) 113 (113 - 1)) 127 (127 - 1) = U127 := by decide
      rw [hev] at h3
      simpa [A0, SA0, one_mul, mul_assoc] using h3
    have hL0 : L127 * A0 ≤ Scale * SA0 := by
      have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
      have h1 := mulLo_sound h0 (sigma_lb_ge3 hp1 he1_3) (by decide)
      have h2 := mulLo_sound h1 (sigma_lb_ge2 hp2 he2_2) (by decide)
      have h3 := mulLo_sound h2 (sigma_lb_ge2 hp3 he3_2) (by decide)
      rw [poly_109_6, poly_113_4, poly_127_4] at h3
      have hev : mulLo (mulLo (mulLo Scale 1692628815571 (109 ^ 6)) 164503141 (113 ^ 4))
          262209281 (127 ^ 4) = L127 := by decide
      rw [hev] at h3
      simpa [A0, SA0, one_mul, mul_assoc] using h3
    have hp4_lt : p4 < 255 :=
      hU_p4_cut hSA0_lt hU0 hm2 hsig (by decide) (by norm_num)
    have hchk : ∃ depth : ℕ, checkP4 U127 L127 depth p4 = true := by
      rcases p4_cases_127 hp4 h34 hp4_lt with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, cert127_131⟩
      · exact ⟨_, cert127_137⟩
      · exact ⟨_, cert127_139⟩
      · exact ⟨_, cert127_149⟩
      · exact ⟨_, cert127_151⟩
      · exact ⟨_, cert127_157⟩
      · exact ⟨_, cert127_163⟩
      · exact ⟨_, cert127_167⟩
      · exact ⟨_, cert127_173⟩
      · exact ⟨_, cert127_179⟩
      · exact ⟨_, cert127_181⟩
      · exact ⟨_, cert127_191⟩
      · exact ⟨_, cert127_193⟩
      · exact ⟨_, cert127_197⟩
      · exact ⟨_, cert127_199⟩
      · exact ⟨_, cert127_211⟩
      · exact ⟨_, cert127_223⟩
      · exact ⟨_, cert127_227⟩
      · exact ⟨_, cert127_229⟩
      · exact ⟨_, cert127_233⟩
      · exact ⟨_, cert127_239⟩
      · exact ⟨_, cert127_241⟩
      · exact ⟨_, cert127_251⟩
    obtain ⟨depth, hchk⟩ := hchk
    exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56
      he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq hchk
  · -- Branch 2: p3 = 131
    have hd3_of : ∀ {k : ℕ}, m.factorization 131 = k →
        sigma 1 (131 ^ (2 * k)) ∣ sigma 1 (m ^ 2) := by
      intro k hk
      have hd : sigma 1 (131 ^ (2 * m.factorization 131)) ∣ sigma 1 (m ^ 2) := by
        rw [hsig]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_left _ _) _) _) _
      rwa [hk] at hd
    have he3_ne2 : m.factorization 131 ≠ 2 := by
      intro he3_eq
      have hd := hd3_of he3_eq
      rw [show 2 * 2 = 4 by rfl, sigma_131_4 hp3] at hd
      exact hs5 (dvd_trans (dvd_mul_right 5 59353061) hd)
    have he3_ne3 : m.factorization 131 ≠ 3 := by
      intro he3_eq
      have hd := hd3_of he3_eq
      rw [show 2 * 3 = 6 by rfl, sigma_131_6 hp3] at hd
      exact hs_e 127 prime_127 (by decide) euler_bad_127 (dvd_trans (dvd_mul_right 127 40100703931) hd)
    have h139_211_bounds : p4 = 139 → 4 ≤ m.factorization 139 ∧ (p5 = 211 → 4 ≤ m.factorization 211) := by
      intro hp4eq
      subst hp4eq
      have hd4_of : ∀ {k : ℕ}, m.factorization 139 = k →
          sigma 1 (139 ^ (2 * k)) ∣ sigma 1 (m ^ 2) := by
        intro k hk
        have hd : sigma 1 (139 ^ (2 * m.factorization 139)) ∣ sigma 1 (m ^ 2) := by
          rw [hsig]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        rwa [hk] at hd
      have he4_2 : 2 ≤ m.factorization 139 :=
        (hp4.pow_dvd_iff_le_factorization hm0).mp (hm3 139 hp4 h4d (by decide))
      have he4_ne2 : m.factorization 139 ≠ 2 := by
        intro h
        have hd := hd4_of h
        rw [show 2 * 2 = 4 by rfl, sigma_139_4 hp4] at hd
        exact hs41 (dvd_trans (dvd_mul_right 41 9170881) hd)
      have he4_ne3 : m.factorization 139 ≠ 3 := by
        intro h
        have hd := hd4_of h
        rw [show 2 * 3 = 6 by rfl, sigma_139_6 hp4] at hd
        exact hs29 (dvd_trans (dvd_mul_right 29 250510836689) hd)
      have he4_4 : 4 ≤ m.factorization 139 := by
        by_contra hlt
        rcases Nat.eq_or_lt_of_le he4_2 with h2 | hgt2
        · exact he4_ne2 h2.symm
        · exact he4_ne3 (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hgt2)
      refine ⟨he4_4, ?_⟩
      intro hp5eq
      subst hp5eq
      have hd5_of : ∀ {k : ℕ}, m.factorization 211 = k →
          sigma 1 (211 ^ (2 * k)) ∣ sigma 1 (m ^ 2) := by
        intro k hk
        have hd : sigma 1 (211 ^ (2 * m.factorization 211)) ∣ sigma 1 (m ^ 2) := by
          rw [hsig]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        rwa [hk] at hd
      have he5_2 : 2 ≤ m.factorization 211 :=
        (hp5.pow_dvd_iff_le_factorization hm0).mp (hm3 211 hp5 h5d (by decide))
      have he5_ne2 : m.factorization 211 ≠ 2 := by
        intro h
        have hd := hd5_of h
        rw [show 2 * 2 = 4 by rfl, sigma_211_4 hp5] at hd
        exact hs5 (dvd_trans (dvd_mul_right 5 398311621) hd)
      have he5_ne3 : m.factorization 211 ≠ 3 := by
        intro h
        have hd := hd5_of h
        rw [show 2 * 3 = 6 by rfl, sigma_211_6 hp5] at hd
        exact hs7 (dvd_trans (dvd_mul_right 7 12666594056131) hd)
      by_contra hlt
      rcases Nat.eq_or_lt_of_le he5_2 with h2 | hgt2
      · exact he5_ne2 h2.symm
      · exact he5_ne3 (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hgt2)
    set A0 := (109 ^ (2 * m.factorization 109) * 113 ^ (2 * m.factorization 113)) *
      131 ^ (2 * m.factorization 131)
    set SA0 := (sigma 1 (109 ^ (2 * m.factorization 109)) * sigma 1 (113 ^ (2 * m.factorization 113))) *
      sigma 1 (131 ^ (2 * m.factorization 131))
    by_cases he3_1_eq : m.factorization 131 = 1
    · -- Branch 2a: e3 = 1
      have hSA0_lt : Scale < A0 := by
        have h1 : 109 ^ 6 ≤ 109 ^ (2 * m.factorization 109) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 113 ^ 4 ≤ 113 ^ (2 * m.factorization 113) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 131 ^ 2 ≤ 131 ^ (2 * m.factorization 131) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_lt_of_le (by norm_num : Scale < (109 ^ 6 * 113 ^ 4) * 131 ^ 2)
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
      have hU0 : Scale * SA0 ≤ U131_1 * A0 := by
        have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
        have h1 := mulHi_sound h0 (sigma_ub_le 109 (2 * m.factorization 109) hp1) (by decide)
        have h2 := mulHi_sound h1 (sigma_ub_le 113 (2 * m.factorization 113) hp2) (by decide)
        have h3 := mulHi_sound h2 (sigma_ub_eq1 hp3 he3_1_eq) (by decide)
        rw [poly_131_2] at h3
        have hev : mulHi (mulHi (mulHi Scale 109 (109 - 1)) 113 (113 - 1)) 17293 (131 ^ 2) = U131_1 := by decide
        rw [hev] at h3
        simpa [A0, SA0, one_mul, mul_assoc] using h3
      have hL0 : L131_1 * A0 ≤ Scale * SA0 := by
        have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
        have h1 := mulLo_sound h0 (sigma_lb_ge3 hp1 he1_3) (by decide)
        have h2 := mulLo_sound h1 (sigma_lb_ge2 hp2 he2_2) (by decide)
        have h3 := mulLo_sound h2 (sigma_lb_ge1 hp3 he3_1) (by decide)
        rw [poly_109_6, poly_113_4, poly_131_2] at h3
        have hev : mulLo (mulLo (mulLo Scale 1692628815571 (109 ^ 6)) 164503141 (113 ^ 4))
            17293 (131 ^ 2) = L131_1 := by decide
        rw [hev] at h3
        simpa [A0, SA0, one_mul, mul_assoc] using h3
      have handle_131_1_139 : p4 = 139 → False := by
        intro hp4eq
        obtain ⟨he4_4, h211⟩ := h139_211_bounds hp4eq
        have hSA4 : Scale < A0 * p4 ^ (2 * m.factorization p4) :=
          lt_of_lt_of_le hSA0_lt (Nat.le_mul_of_pos_right A0 (pow_pos hp4.pos _))
        have hU4_raw := mulHi_sound hU0 (sigma_ub_le p4 (2 * m.factorization p4) hp4) (Nat.sub_pos_of_lt hp4.one_lt)
        have hL4_raw := mulLo_sound hL0 (sigma_lb_ge4 (hp4eq ▸ hp4) he4_4) (pow_pos (by decide : 0 < 139) 8)
        rw [hp4eq] at hU4_raw
        rw [poly_139_8] at hL4_raw
        have hU4 : Scale * (SA0 * sigma 1 (139 ^ (2 * m.factorization 139))) ≤
            1033538424466233 * (A0 * 139 ^ (2 * m.factorization 139)) := by
          have hev : mulHi U131_1 139 (139 - 1) = 1033538424466233 := by decide
          rw [← hev]; exact hU4_raw
        have hL4 : 1033538424410126 * (A0 * 139 ^ (2 * m.factorization 139)) ≤
            Scale * (SA0 * sigma 1 (139 ^ (2 * m.factorization 139))) := by
          have hev : mulLo L131_1 140363476394377041 (139 ^ 8) = 1033538424410126 := by decide
          rw [← hev]; exact hL4_raw
        by_cases hp5eq : p5 = 211
        · have he5_4 := h211 hp5eq
          have hSA5 : Scale < (A0 * p4 ^ (2 * m.factorization p4)) * p5 ^ (2 * m.factorization p5) :=
            lt_of_lt_of_le hSA4 (Nat.le_mul_of_pos_right _ (pow_pos hp5.pos _))
          by_cases he2_eq2 : m.factorization 113 = 2
          · have hU0' : Scale * SA0 ≤ 1026102896176969 * A0 := by
              have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
              have h1 := mulHi_sound h0 (sigma_ub_le 109 (2 * m.factorization 109) hp1) (by decide)
              have h2 := mulHi_sound h1 (sigma_ub_eq2 hp2 he2_eq2) (by decide)
              have h3 := mulHi_sound h2 (sigma_ub_eq1 hp3 he3_1_eq) (by decide)
              rw [poly_113_4, poly_131_2] at h3
              have hev : mulHi (mulHi (mulHi Scale 109 (109 - 1)) 164503141 (113 ^ 4)) 17293 (131 ^ 2) = 1026102896176969 := by decide
              rw [hev] at h3
              simpa [A0, SA0, one_mul, mul_assoc] using h3
            have hU4' := mulHi_sound hU0' (sigma_ub_le p4 (2 * m.factorization p4) hp4) (Nat.sub_pos_of_lt hp4.one_lt)
            have hU5' := mulHi_sound hU4' (sigma_ub_le p5 (2 * m.factorization p5) hp5) (Nat.sub_pos_of_lt hp5.one_lt)
            have hL5' := mulLo_sound hL4 (sigma_lb_ge4 (hp5eq ▸ hp5) he5_4) (pow_pos (by decide : 0 < 211) 8)
            rw [poly_211_8] at hL5'
            have hevU : mulHi (mulHi 1026102896176969 139 (139 - 1)) 211 (211 - 1) = 1038460035954947 := by decide
            have hevL : mulLo 1033538424410126 3947506037811057969 (211 ^ 8) = 1038460035954936 := by decide
            rw [hp4eq, hp5eq, hevU] at hU5'
            rw [hevL] at hL5'
            exact false_of_checkP6 hm0 hp6 hp6o (hp5eq ▸ h56) he6_1 hsq6
              (by simpa [hp4eq, hp5eq] using hSA5) hU5' hL5'
              (by simpa [hp4eq, hp5eq] using hm2) (by simpa [hp4eq, hp5eq] using hsig) heq cert131_1_139_211_e2
          · have he2_4 : 4 ≤ m.factorization 113 := by
              by_contra hlt
              rcases Nat.eq_or_lt_of_le he2_2 with h2 | hgt2
              · exact he2_eq2 h2.symm
              · exact he2_ne3 (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hgt2)
            have hL0' : 1026102896232653 * A0 ≤ Scale * SA0 := by
              have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
              have h1 := mulLo_sound h0 (sigma_lb_ge3 hp1 he1_3) (by decide)
              have h2 := mulLo_sound h1 (sigma_lb_ge4 hp2 he2_4) (by decide)
              have h3 := mulLo_sound h2 (sigma_lb_ge1 hp3 he3_1) (by decide)
              rw [poly_109_6, poly_113_8, poly_131_2] at h3
              have hev : mulLo (mulLo (mulLo Scale 1692628815571 (109 ^ 6)) 26821803017716681 (113 ^ 8)) 17293 (131 ^ 2) = 1026102896232653 := by decide
              rw [hev] at h3
              simpa [A0, SA0, one_mul, mul_assoc] using h3
            have hL4' := mulLo_sound hL0' (sigma_lb_ge4 (hp4eq ▸ hp4) he4_4) (pow_pos (by decide : 0 < 139) 8)
            have hL5' := mulLo_sound hL4' (sigma_lb_ge4 (hp5eq ▸ hp5) he5_4) (pow_pos (by decide : 0 < 211) 8)
            rw [poly_139_8, poly_211_8] at hL5'
            have hU5' := mulHi_sound hU4 (sigma_ub_le 211 (2 * m.factorization 211) (hp5eq ▸ hp5)) (Nat.sub_pos_of_lt (by decide : 1 < 211))
            have hevU : mulHi 1033538424466233 211 (211 - 1) = 1038460036011311 := by decide
            have hevL : mulLo (mulLo 1026102896232653 140363476394377041 (139 ^ 8)) 3947506037811057969 (211 ^ 8) = 1038460036011299 := by decide
            rw [hevL] at hL5'
            rw [hevU] at hU5'
            exact false_of_checkP6 hm0 hp6 hp6o (hp5eq ▸ h56) he6_1 hsq6
              (by simpa [hp4eq, hp5eq] using hSA5) hU5' hL5'
              (by simpa [hp4eq, hp5eq] using hm2) (by simpa [hp4eq, hp5eq] using hsig) heq cert131_1_139_211_e4
        · exact false_of_checkP5Range hm0 hp5 hp6 (hp4eq ▸ hp4o) hp5o hp6o (hp4eq ▸ h45) h56
            he5_1 he6_1 hp5eq hsq5 hsq6 (by rwa [hp4eq] at hSA4) hU4 hL4 (by rwa [hp4eq] at hm2) (by rwa [hp4eq] at hsig) heq cert131_1_139_skip
      have hp4_lt : p4 < 251 :=
        hU_p4_cut hSA0_lt hU0 hm2 hsig (by decide) (by norm_num)
      rcases p4_cases_131_1 hp4 h34 hp4_lt with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_137
      · exact handle_131_1_139 rfl
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_149
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_151
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_157
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_163
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_167
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_173
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_179
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_181
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_191
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_193
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_197
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_199
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_211
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_223
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_227
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_229
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_233
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_239
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_1_241
    · -- Branch 2b: e3 >= 4
      have he3_4 : 4 ≤ m.factorization 131 := by
        by_contra hlt
        rcases Nat.eq_or_lt_of_le he3_1 with h1 | hgt1
        · exact he3_1_eq h1.symm
        · rcases Nat.eq_or_lt_of_le hgt1 with h2 | hgt2
          · exact he3_ne2 h2.symm
          · exact he3_ne3 (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hgt2)
      have hSA0_lt : Scale < A0 := by
        have h1 : 109 ^ 6 ≤ 109 ^ (2 * m.factorization 109) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 113 ^ 4 ≤ 113 ^ (2 * m.factorization 113) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 131 ^ 8 ≤ 131 ^ (2 * m.factorization 131) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_lt_of_le (by norm_num : Scale < (109 ^ 6 * 113 ^ 4) * 131 ^ 8)
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
      have hU0 : Scale * SA0 ≤ U131_4 * A0 := by
        have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
        have h1 := mulHi_sound h0 (sigma_ub_le 109 (2 * m.factorization 109) hp1) (by decide)
        have h2 := mulHi_sound h1 (sigma_ub_le 113 (2 * m.factorization 113) hp2) (by decide)
        have h3 := mulHi_sound h2 (sigma_ub_le 131 (2 * m.factorization 131) hp3) (by decide)
        have hev : mulHi (mulHi (mulHi Scale 109 (109 - 1)) 113 (113 - 1)) 131 (131 - 1) = U131_4 := by decide
        rw [hev] at h3
        simpa [A0, SA0, one_mul, mul_assoc] using h3
      have hL0 : L131_4 * A0 ≤ Scale * SA0 := by
        have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
        have h1 := mulLo_sound h0 (sigma_lb_ge3 hp1 he1_3) (by decide)
        have h2 := mulLo_sound h1 (sigma_lb_ge2 hp2 he2_2) (by decide)
        have h3 := mulLo_sound h2 (sigma_lb_ge4 hp3 he3_4) (by decide)
        rw [poly_109_6, poly_113_4, poly_131_8] at h3
        have hev : mulLo (mulLo (mulLo Scale 1692628815571 (109 ^ 6)) 164503141 (113 ^ 4))
            87397358880306289 (131 ^ 8) = L131_4 := by decide
        rw [hev] at h3
        simpa [A0, SA0, one_mul, mul_assoc] using h3
      have handle_131_4_139 : p4 = 139 → False := by
        intro hp4eq
        obtain ⟨he4_4, h211⟩ := h139_211_bounds hp4eq
        have hSA4 : Scale < A0 * p4 ^ (2 * m.factorization p4) :=
          lt_of_lt_of_le hSA0_lt (Nat.le_mul_of_pos_right A0 (pow_pos hp4.pos _))
        have hU4_raw := mulHi_sound hU0 (sigma_ub_le p4 (2 * m.factorization p4) hp4) (Nat.sub_pos_of_lt hp4.one_lt)
        have hL4_raw := mulLo_sound hL0 (sigma_lb_ge4 (hp4eq ▸ hp4) he4_4) (pow_pos (by decide : 0 < 139) 8)
        rw [hp4eq] at hU4_raw
        rw [poly_139_8] at hL4_raw
        have hU4 : Scale * (SA0 * sigma 1 (139 ^ (2 * m.factorization 139))) ≤
            1033538884206912 * (A0 * 139 ^ (2 * m.factorization 139)) := by
          have hev : mulHi U131_4 139 (139 - 1) = 1033538884206912 := by decide
          rw [← hev]; exact hU4_raw
        have hL4 : 1033538884150805 * (A0 * 139 ^ (2 * m.factorization 139)) ≤
            Scale * (SA0 * sigma 1 (139 ^ (2 * m.factorization 139))) := by
          have hev : mulLo L131_4 140363476394377041 (139 ^ 8) = 1033538884150805 := by decide
          rw [← hev]; exact hL4_raw
        by_cases hp5eq : p5 = 211
        · have he5_4 := h211 hp5eq
          have hSA5 : Scale < (A0 * p4 ^ (2 * m.factorization p4)) * p5 ^ (2 * m.factorization p5) :=
            lt_of_lt_of_le hSA4 (Nat.le_mul_of_pos_right _ (pow_pos hp5.pos _))
          by_cases he2_eq2 : m.factorization 113 = 2
          · have hU0' : Scale * SA0 ≤ 1026103352610161 * A0 := by
              have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
              have h1 := mulHi_sound h0 (sigma_ub_le 109 (2 * m.factorization 109) hp1) (by decide)
              have h2 := mulHi_sound h1 (sigma_ub_eq2 hp2 he2_eq2) (by decide)
              have h3 := mulHi_sound h2 (sigma_ub_le 131 (2 * m.factorization 131) hp3) (by decide)
              rw [poly_113_4] at h3
              have hev : mulHi (mulHi (mulHi Scale 109 (109 - 1)) 164503141 (113 ^ 4)) 131 (131 - 1) = 1026103352610161 := by decide
              rw [hev] at h3
              simpa [A0, SA0, one_mul, mul_assoc] using h3
            have hU4' := mulHi_sound hU0' (sigma_ub_le p4 (2 * m.factorization p4) hp4) (Nat.sub_pos_of_lt hp4.one_lt)
            have hU5' := mulHi_sound hU4' (sigma_ub_le p5 (2 * m.factorization p5) hp5) (Nat.sub_pos_of_lt hp5.one_lt)
            have hL5' := mulLo_sound hL4 (sigma_lb_ge4 (hp5eq ▸ hp5) he5_4) (pow_pos (by decide : 0 < 211) 8)
            rw [poly_211_8] at hL5'
            have hevU : mulHi (mulHi 1026103352610161 139 (139 - 1)) 211 (211 - 1) = 1038460497884867 := by decide
            have hevL : mulLo 1033538884150805 3947506037811057969 (211 ^ 8) = 1038460497884856 := by decide
            rw [hp4eq, hp5eq, hevU] at hU5'
            rw [hevL] at hL5'
            exact false_of_checkP6 hm0 hp6 hp6o (hp5eq ▸ h56) he6_1 hsq6
              (by simpa [hp4eq, hp5eq] using hSA5) hU5' hL5'
              (by simpa [hp4eq, hp5eq] using hm2) (by simpa [hp4eq, hp5eq] using hsig) heq cert131_4_139_211_e2
          · have he2_4 : 4 ≤ m.factorization 113 := by
              by_contra hlt
              rcases Nat.eq_or_lt_of_le he2_2 with h2 | hgt2
              · exact he2_eq2 h2.symm
              · exact he2_ne3 (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hgt2)
            have hL0' : 1026103352665845 * A0 ≤ Scale * SA0 := by
              have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
              have h1 := mulLo_sound h0 (sigma_lb_ge3 hp1 he1_3) (by decide)
              have h2 := mulLo_sound h1 (sigma_lb_ge4 hp2 he2_4) (by decide)
              have h3 := mulLo_sound h2 (sigma_lb_ge4 hp3 he3_4) (by decide)
              rw [poly_109_6, poly_113_8, poly_131_8] at h3
              have hev : mulLo (mulLo (mulLo Scale 1692628815571 (109 ^ 6)) 26821803017716681 (113 ^ 8)) 87397358880306289 (131 ^ 8) = 1026103352665845 := by decide
              rw [hev] at h3
              simpa [A0, SA0, one_mul, mul_assoc] using h3
            have hL4' := mulLo_sound hL0' (sigma_lb_ge4 (hp4eq ▸ hp4) he4_4) (pow_pos (by decide : 0 < 139) 8)
            have hL5' := mulLo_sound hL4' (sigma_lb_ge4 (hp5eq ▸ hp5) he5_4) (pow_pos (by decide : 0 < 211) 8)
            rw [poly_139_8, poly_211_8] at hL5'
            have hU5' := mulHi_sound hU4 (sigma_ub_le 211 (2 * m.factorization 211) (hp5eq ▸ hp5)) (Nat.sub_pos_of_lt (by decide : 1 < 211))
            have hevU : mulHi 1033538884206912 211 (211 - 1) = 1038460497941231 := by decide
            have hevL : mulLo (mulLo 1026103352665845 140363476394377041 (139 ^ 8)) 3947506037811057969 (211 ^ 8) = 1038460497941219 := by decide
            rw [hevL] at hL5'
            rw [hevU] at hU5'
            exact false_of_checkP6 hm0 hp6 hp6o (hp5eq ▸ h56) he6_1 hsq6
              (by simpa [hp4eq, hp5eq] using hSA5) hU5' hL5'
              (by simpa [hp4eq, hp5eq] using hm2) (by simpa [hp4eq, hp5eq] using hsig) heq cert131_4_139_211_e4
        · exact false_of_checkP5Range hm0 hp5 hp6 (hp4eq ▸ hp4o) hp5o hp6o (hp4eq ▸ h45) h56
            he5_1 he6_1 hp5eq hsq5 hsq6 (by rwa [hp4eq] at hSA4) hU4 hL4 (by rwa [hp4eq] at hm2) (by rwa [hp4eq] at hsig) heq cert131_4_139_skip
      have hp4_lt : p4 < 251 :=
        hU_p4_cut hSA0_lt hU0 hm2 hsig (by decide) (by norm_num)
      rcases p4_cases_131_4 hp4 h34 hp4_lt with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_137
      · exact handle_131_4_139 rfl
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_149
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_151
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_157
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_163
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_167
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_173
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_179
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_181
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_191
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_193
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_197
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_199
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_211
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_223
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_227
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_229
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_233
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_239
      · exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4_1 he5_1 he6_1 hsq4 hsq5 hsq6 hSA0_lt hU0 hL0 hm2 hsig heq cert131_4_241
