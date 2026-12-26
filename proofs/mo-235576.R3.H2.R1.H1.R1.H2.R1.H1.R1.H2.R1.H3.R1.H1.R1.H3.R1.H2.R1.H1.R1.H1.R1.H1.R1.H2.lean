-- Credit: @longvvy
import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Ruling out `p₁ = 107, p₂ = 109, p₃ = 127` for `ω(m) = 6`

The congruence and forbidden-prime hypotheses force high initial exponents:
- `107² ∣ m` (`107 ≡ 2 (mod 7)`), `211 ∣ σ(107⁴)` (`3¹⁰⁵ ≡ -1 (mod 211)`), and
  `29 ∣ σ(107⁶)` give `e₁ ≥ 4`.
- `109² ∣ m` (`109 ≡ 1 (mod 3)`) and `31 ∣ σ(109⁴)` give `e₂ ≥ 3`.
- `127² ∣ m` (`127 ≡ 1 (mod 3)`), `σ(127⁴) = 262209281` (prime by Lucas primality
  with base `3`, and `3¹³¹¹⁰⁴⁶⁴⁰ ≡ -1`), and `7 ∣ σ(127⁶)` give `e₃ ≥ 4`.

With fixed-point scale `B = 10¹⁵`, the abundance product of `{107, 109, 127}` lies
in `[1026866133129228/B, 1026866133129237/B]`, forcing `131 ≤ p₄ ≤ 263`. Using `5 ∣ σ(131⁴)`
(`e₄ ≠ 2` for `p₄ = 131`) and `691 ∣ σ(149⁴)` (`3³⁴⁵ ≡ -1 (mod 691)`, giving
`e₄ ≥ 3` for `p₄ = 149`), a verified fixed-point branch-and-bound certificate
rules out all 25 primes for `p₄` and every pair `(p₅, p₆)`.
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

private lemma euler_bad_211 : (3 : ZMod 211) ^ ((211 - 1) / 2) ≠ 1 := by
  have : NeZero 211 := ⟨by norm_num⟩
  have h2 : (3 : ZMod 211) ^ 2 = (9 : ZMod 211) := by
    rw [sq]; exact zmod_mul_mod (by decide : (3 * 3) % 211 = 9)
  have h4 : (3 : ZMod 211) ^ 4 = (81 : ZMod 211) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]
    exact zmod_mul_mod (by decide : (9 * 9) % 211 = 81)
  have h8 : (3 : ZMod 211) ^ 8 = (20 : ZMod 211) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, h4]
    exact zmod_mul_mod (by decide : (81 * 81) % 211 = 20)
  have h16 : (3 : ZMod 211) ^ 16 = (189 : ZMod 211) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]
    exact zmod_mul_mod (by decide : (20 * 20) % 211 = 189)
  have h32 : (3 : ZMod 211) ^ 32 = (62 : ZMod 211) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, h16]
    exact zmod_mul_mod (by decide : (189 * 189) % 211 = 62)
  have h64 : (3 : ZMod 211) ^ 64 = (46 : ZMod 211) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, h32]
    exact zmod_mul_mod (by decide : (62 * 62) % 211 = 46)
  have hval : (3 : ZMod 211) ^ 105 = (210 : ZMod 211) := by
    have hexp : 105 = 1 + 8 + 32 + 64 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_one, h8, h32, h64]
    rw [show (3 : ZMod 211) * (20 : ZMod 211) = (60 : ZMod 211) from
      zmod_mul_mod (by decide : (3 * 20) % 211 = 60)]
    rw [show (60 : ZMod 211) * (62 : ZMod 211) = (133 : ZMod 211) from
      zmod_mul_mod (by decide : (60 * 62) % 211 = 133)]
    exact zmod_mul_mod (by decide : (133 * 46) % 211 = 210)
  intro h
  rw [show (211 - 1) / 2 = 105 by decide, hval] at h
  change ((210 : ℕ) : ZMod 211) = ((1 : ℕ) : ZMod 211) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_691 : (3 : ZMod 691) ^ ((691 - 1) / 2) ≠ 1 := by
  have : NeZero 691 := ⟨by norm_num⟩
  have h2 : (3 : ZMod 691) ^ 2 = (9 : ZMod 691) := by
    rw [sq]; exact zmod_mul_mod (by decide : (3 * 3) % 691 = 9)
  have h4 : (3 : ZMod 691) ^ 4 = (81 : ZMod 691) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]
    exact zmod_mul_mod (by decide : (9 * 9) % 691 = 81)
  have h8 : (3 : ZMod 691) ^ 8 = (342 : ZMod 691) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, h4]
    exact zmod_mul_mod (by decide : (81 * 81) % 691 = 342)
  have h16 : (3 : ZMod 691) ^ 16 = (185 : ZMod 691) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]
    exact zmod_mul_mod (by decide : (342 * 342) % 691 = 185)
  have h32 : (3 : ZMod 691) ^ 32 = (366 : ZMod 691) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, h16]
    exact zmod_mul_mod (by decide : (185 * 185) % 691 = 366)
  have h64 : (3 : ZMod 691) ^ 64 = (593 : ZMod 691) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, h32]
    exact zmod_mul_mod (by decide : (366 * 366) % 691 = 593)
  have h128 : (3 : ZMod 691) ^ 128 = (621 : ZMod 691) := by
    rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, h64]
    exact zmod_mul_mod (by decide : (593 * 593) % 691 = 621)
  have h256 : (3 : ZMod 691) ^ 256 = (63 : ZMod 691) := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, h128]
    exact zmod_mul_mod (by decide : (621 * 621) % 691 = 63)
  have hval : (3 : ZMod 691) ^ 345 = (690 : ZMod 691) := by
    have hexp : 345 = 1 + 8 + 16 + 64 + 256 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_one, h8, h16, h64, h256]
    rw [show (3 : ZMod 691) * (342 : ZMod 691) = (335 : ZMod 691) from
      zmod_mul_mod (by decide : (3 * 342) % 691 = 335)]
    rw [show (335 : ZMod 691) * (185 : ZMod 691) = (476 : ZMod 691) from
      zmod_mul_mod (by decide : (335 * 185) % 691 = 476)]
    rw [show (476 : ZMod 691) * (593 : ZMod 691) = (340 : ZMod 691) from
      zmod_mul_mod (by decide : (476 * 593) % 691 = 340)]
    exact zmod_mul_mod (by decide : (340 * 63) % 691 = 690)
  intro h
  rw [show (691 - 1) / 2 = 345 by decide, hval] at h
  change ((690 : ℕ) : ZMod 691) = ((1 : ℕ) : ZMod 691) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma zmod_262209281_order : (3 : ZMod 262209281) ^ (262209281 - 1) = 1 ∧
    (3 : ZMod 262209281) ^ ((262209281 - 1) / 2) ≠ 1 ∧
    (3 : ZMod 262209281) ^ ((262209281 - 1) / 5) ≠ 1 ∧
    (3 : ZMod 262209281) ^ ((262209281 - 1) / 127) ≠ 1 ∧
    (3 : ZMod 262209281) ^ ((262209281 - 1) / 1613) ≠ 1 := by
  have : NeZero 262209281 := ⟨by norm_num⟩
  have hneq : ∀ v : ℕ, 1 < v → v < 262209281 → ((v : ℕ) : ZMod 262209281) ≠ 1 := by
    intro v h1 hlt h
    change ((v : ℕ) : ZMod 262209281) = ((1 : ℕ) : ZMod 262209281) at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by norm_num)] at hv
    omega
  have h2 : (3 : ZMod 262209281) ^ 2 = (9 : ZMod 262209281) := by
    rw [sq]; exact zmod_mul_mod (by decide : (3 * 3) % 262209281 = 9)
  have h4 : (3 : ZMod 262209281) ^ 4 = (81 : ZMod 262209281) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]
    exact zmod_mul_mod (by decide : (9 * 9) % 262209281 = 81)
  have h8 : (3 : ZMod 262209281) ^ 8 = (6561 : ZMod 262209281) := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, h4]
    exact zmod_mul_mod (by decide : (81 * 81) % 262209281 = 6561)
  have h16 : (3 : ZMod 262209281) ^ 16 = (43046721 : ZMod 262209281) := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, h8]
    exact zmod_mul_mod (by decide : (6561 * 6561) % 262209281 = 43046721)
  have h32 : (3 : ZMod 262209281) ^ 32 = (48279610 : ZMod 262209281) := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, h16]
    exact zmod_mul_mod (by decide : (43046721 * 43046721) % 262209281 = 48279610)
  have h64 : (3 : ZMod 262209281) ^ 64 = (63303517 : ZMod 262209281) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, pow_add, h32]
    exact zmod_mul_mod (by decide : (48279610 * 48279610) % 262209281 = 63303517)
  have h128 : (3 : ZMod 262209281) ^ 128 = (371124 : ZMod 262209281) := by
    rw [show (128 : ℕ) = 64 + 64 by rfl, pow_add, h64]
    exact zmod_mul_mod (by decide : (63303517 * 63303517) % 262209281 = 371124)
  have h256 : (3 : ZMod 262209281) ^ 256 = (73150851 : ZMod 262209281) := by
    rw [show (256 : ℕ) = 128 + 128 by rfl, pow_add, h128]
    exact zmod_mul_mod (by decide : (371124 * 371124) % 262209281 = 73150851)
  have h512 : (3 : ZMod 262209281) ^ 512 = (87226899 : ZMod 262209281) := by
    rw [show (512 : ℕ) = 256 + 256 by rfl, pow_add, h256]
    exact zmod_mul_mod (by decide : (73150851 * 73150851) % 262209281 = 87226899)
  have h1024 : (3 : ZMod 262209281) ^ 1024 = (220402862 : ZMod 262209281) := by
    rw [show (1024 : ℕ) = 512 + 512 by rfl, pow_add, h512]
    exact zmod_mul_mod (by decide : (87226899 * 87226899) % 262209281 = 220402862)
  have h2048 : (3 : ZMod 262209281) ^ 2048 = (254774143 : ZMod 262209281) := by
    rw [show (2048 : ℕ) = 1024 + 1024 by rfl, pow_add, h1024]
    exact zmod_mul_mod (by decide : (220402862 * 220402862) % 262209281 = 254774143)
  have h4096 : (3 : ZMod 262209281) ^ 4096 = (218784376 : ZMod 262209281) := by
    rw [show (4096 : ℕ) = 2048 + 2048 by rfl, pow_add, h2048]
    exact zmod_mul_mod (by decide : (254774143 * 254774143) % 262209281 = 218784376)
  have h8192 : (3 : ZMod 262209281) ^ 8192 = (16579036 : ZMod 262209281) := by
    rw [show (8192 : ℕ) = 4096 + 4096 by rfl, pow_add, h4096]
    exact zmod_mul_mod (by decide : (218784376 * 218784376) % 262209281 = 16579036)
  have h16384 : (3 : ZMod 262209281) ^ 16384 = (147160393 : ZMod 262209281) := by
    rw [show (16384 : ℕ) = 8192 + 8192 by rfl, pow_add, h8192]
    exact zmod_mul_mod (by decide : (16579036 * 16579036) % 262209281 = 147160393)
  have h32768 : (3 : ZMod 262209281) ^ 32768 = (1313001 : ZMod 262209281) := by
    rw [show (32768 : ℕ) = 16384 + 16384 by rfl, pow_add, h16384]
    exact zmod_mul_mod (by decide : (147160393 * 147160393) % 262209281 = 1313001)
  have h65536 : (3 : ZMod 262209281) ^ 65536 = (207812707 : ZMod 262209281) := by
    rw [show (65536 : ℕ) = 32768 + 32768 by rfl, pow_add, h32768]
    exact zmod_mul_mod (by decide : (1313001 * 1313001) % 262209281 = 207812707)
  have h131072 : (3 : ZMod 262209281) ^ 131072 = (102430246 : ZMod 262209281) := by
    rw [show (131072 : ℕ) = 65536 + 65536 by rfl, pow_add, h65536]
    exact zmod_mul_mod (by decide : (207812707 * 207812707) % 262209281 = 102430246)
  have h262144 : (3 : ZMod 262209281) ^ 262144 = (179167808 : ZMod 262209281) := by
    rw [show (262144 : ℕ) = 131072 + 131072 by rfl, pow_add, h131072]
    exact zmod_mul_mod (by decide : (102430246 * 102430246) % 262209281 = 179167808)
  have h524288 : (3 : ZMod 262209281) ^ 524288 = (43622240 : ZMod 262209281) := by
    rw [show (524288 : ℕ) = 262144 + 262144 by rfl, pow_add, h262144]
    exact zmod_mul_mod (by decide : (179167808 * 179167808) % 262209281 = 43622240)
  have h1048576 : (3 : ZMod 262209281) ^ 1048576 = (134939301 : ZMod 262209281) := by
    rw [show (1048576 : ℕ) = 524288 + 524288 by rfl, pow_add, h524288]
    exact zmod_mul_mod (by decide : (43622240 * 43622240) % 262209281 = 134939301)
  have h2097152 : (3 : ZMod 262209281) ^ 2097152 = (121328741 : ZMod 262209281) := by
    rw [show (2097152 : ℕ) = 1048576 + 1048576 by rfl, pow_add, h1048576]
    exact zmod_mul_mod (by decide : (134939301 * 134939301) % 262209281 = 121328741)
  have h4194304 : (3 : ZMod 262209281) ^ 4194304 = (204417148 : ZMod 262209281) := by
    rw [show (4194304 : ℕ) = 2097152 + 2097152 by rfl, pow_add, h2097152]
    exact zmod_mul_mod (by decide : (121328741 * 121328741) % 262209281 = 204417148)
  have h8388608 : (3 : ZMod 262209281) ^ 8388608 = (64141477 : ZMod 262209281) := by
    rw [show (8388608 : ℕ) = 4194304 + 4194304 by rfl, pow_add, h4194304]
    exact zmod_mul_mod (by decide : (204417148 * 204417148) % 262209281 = 64141477)
  have h16777216 : (3 : ZMod 262209281) ^ 16777216 = (162740560 : ZMod 262209281) := by
    rw [show (16777216 : ℕ) = 8388608 + 8388608 by rfl, pow_add, h8388608]
    exact zmod_mul_mod (by decide : (64141477 * 64141477) % 262209281 = 162740560)
  have h33554432 : (3 : ZMod 262209281) ^ 33554432 = (12642202 : ZMod 262209281) := by
    rw [show (33554432 : ℕ) = 16777216 + 16777216 by rfl, pow_add, h16777216]
    exact zmod_mul_mod (by decide : (162740560 * 162740560) % 262209281 = 12642202)
  have h67108864 : (3 : ZMod 262209281) ^ 67108864 = (61733031 : ZMod 262209281) := by
    rw [show (67108864 : ℕ) = 33554432 + 33554432 by rfl, pow_add, h33554432]
    exact zmod_mul_mod (by decide : (12642202 * 12642202) % 262209281 = 61733031)
  have hd2 : (3 : ZMod 262209281) ^ 131104640 = (262209280 : ZMod 262209281) := by
    have hexp : 131104640 = 128 + 256 + 512 + 1024 + 2048 + 4096 + 8192 + 16384 + 1048576 + 4194304 + 8388608 + 16777216 + 33554432 + 67108864 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, h128, h256, h512, h1024, h2048, h4096, h8192, h16384, h1048576, h4194304, h8388608, h16777216, h33554432, h67108864]
    rw [show (371124 : ZMod 262209281) * (73150851 : ZMod 262209281) = (198518189 : ZMod 262209281) from
      zmod_mul_mod (by decide : (371124 * 73150851) % 262209281 = 198518189)]
    rw [show (198518189 : ZMod 262209281) * (87226899 : ZMod 262209281) = (260125619 : ZMod 262209281) from
      zmod_mul_mod (by decide : (198518189 * 87226899) % 262209281 = 260125619)]
    rw [show (260125619 : ZMod 262209281) * (220402862 : ZMod 262209281) = (65920401 : ZMod 262209281) from
      zmod_mul_mod (by decide : (260125619 * 220402862) % 262209281 = 65920401)]
    rw [show (65920401 : ZMod 262209281) * (254774143 : ZMod 262209281) = (78199044 : ZMod 262209281) from
      zmod_mul_mod (by decide : (65920401 * 254774143) % 262209281 = 78199044)]
    rw [show (78199044 : ZMod 262209281) * (218784376 : ZMod 262209281) = (74586731 : ZMod 262209281) from
      zmod_mul_mod (by decide : (78199044 * 218784376) % 262209281 = 74586731)]
    rw [show (74586731 : ZMod 262209281) * (16579036 : ZMod 262209281) = (13477407 : ZMod 262209281) from
      zmod_mul_mod (by decide : (74586731 * 16579036) % 262209281 = 13477407)]
    rw [show (13477407 : ZMod 262209281) * (147160393 : ZMod 262209281) = (259837472 : ZMod 262209281) from
      zmod_mul_mod (by decide : (13477407 * 147160393) % 262209281 = 259837472)]
    rw [show (259837472 : ZMod 262209281) * (134939301 : ZMod 262209281) = (39939562 : ZMod 262209281) from
      zmod_mul_mod (by decide : (259837472 * 134939301) % 262209281 = 39939562)]
    rw [show (39939562 : ZMod 262209281) * (204417148 : ZMod 262209281) = (161115038 : ZMod 262209281) from
      zmod_mul_mod (by decide : (39939562 * 204417148) % 262209281 = 161115038)]
    rw [show (161115038 : ZMod 262209281) * (64141477 : ZMod 262209281) = (244130623 : ZMod 262209281) from
      zmod_mul_mod (by decide : (161115038 * 64141477) % 262209281 = 244130623)]
    rw [show (244130623 : ZMod 262209281) * (162740560 : ZMod 262209281) = (109909665 : ZMod 262209281) from
      zmod_mul_mod (by decide : (244130623 * 162740560) % 262209281 = 109909665)]
    rw [show (109909665 : ZMod 262209281) * (12642202 : ZMod 262209281) = (240388568 : ZMod 262209281) from
      zmod_mul_mod (by decide : (109909665 * 12642202) % 262209281 = 240388568)]
    exact zmod_mul_mod (by decide : (240388568 * 61733031) % 262209281 = 262209280)
  have hd5 : (3 : ZMod 262209281) ^ 52441856 = (260144641 : ZMod 262209281) := by
    have hexp : 52441856 = 256 + 512 + 4096 + 8192 + 2097152 + 16777216 + 33554432 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, h256, h512, h4096, h8192, h2097152, h16777216, h33554432]
    rw [show (73150851 : ZMod 262209281) * (87226899 : ZMod 262209281) = (107399227 : ZMod 262209281) from
      zmod_mul_mod (by decide : (73150851 * 87226899) % 262209281 = 107399227)]
    rw [show (107399227 : ZMod 262209281) * (218784376 : ZMod 262209281) = (141724206 : ZMod 262209281) from
      zmod_mul_mod (by decide : (107399227 * 218784376) % 262209281 = 141724206)]
    rw [show (141724206 : ZMod 262209281) * (16579036 : ZMod 262209281) = (163745722 : ZMod 262209281) from
      zmod_mul_mod (by decide : (141724206 * 16579036) % 262209281 = 163745722)]
    rw [show (163745722 : ZMod 262209281) * (121328741 : ZMod 262209281) = (242168523 : ZMod 262209281) from
      zmod_mul_mod (by decide : (163745722 * 121328741) % 262209281 = 242168523)]
    rw [show (242168523 : ZMod 262209281) * (162740560 : ZMod 262209281) = (75349845 : ZMod 262209281) from
      zmod_mul_mod (by decide : (242168523 * 162740560) % 262209281 = 75349845)]
    exact zmod_mul_mod (by decide : (75349845 * 12642202) % 262209281 = 260144641)
  have hd127 : (3 : ZMod 262209281) ^ 2064640 = (22752085 : ZMod 262209281) := by
    have hexp : 2064640 = 256 + 32768 + 65536 + 131072 + 262144 + 524288 + 1048576 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, h256, h32768, h65536, h131072, h262144, h524288, h1048576]
    rw [show (73150851 : ZMod 262209281) * (1313001 : ZMod 262209281) = (143092832 : ZMod 262209281) from
      zmod_mul_mod (by decide : (73150851 * 1313001) % 262209281 = 143092832)]
    rw [show (143092832 : ZMod 262209281) * (207812707 : ZMod 262209281) = (33465327 : ZMod 262209281) from
      zmod_mul_mod (by decide : (143092832 * 207812707) % 262209281 = 33465327)]
    rw [show (33465327 : ZMod 262209281) * (102430246 : ZMod 262209281) = (8776723 : ZMod 262209281) from
      zmod_mul_mod (by decide : (33465327 * 102430246) % 262209281 = 8776723)]
    rw [show (8776723 : ZMod 262209281) * (179167808 : ZMod 262209281) = (191667563 : ZMod 262209281) from
      zmod_mul_mod (by decide : (8776723 * 179167808) % 262209281 = 191667563)]
    rw [show (191667563 : ZMod 262209281) * (43622240 : ZMod 262209281) = (205262338 : ZMod 262209281) from
      zmod_mul_mod (by decide : (191667563 * 43622240) % 262209281 = 205262338)]
    exact zmod_mul_mod (by decide : (205262338 * 134939301) % 262209281 = 22752085)
  have hd1613 : (3 : ZMod 262209281) ^ 162560 = (180095694 : ZMod 262209281) := by
    have hexp : 162560 = 256 + 512 + 2048 + 4096 + 8192 + 16384 + 131072 := by decide
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, h256, h512, h2048, h4096, h8192, h16384, h131072]
    rw [show (73150851 : ZMod 262209281) * (87226899 : ZMod 262209281) = (107399227 : ZMod 262209281) from
      zmod_mul_mod (by decide : (73150851 * 87226899) % 262209281 = 107399227)]
    rw [show (107399227 : ZMod 262209281) * (254774143 : ZMod 262209281) = (137379859 : ZMod 262209281) from
      zmod_mul_mod (by decide : (107399227 * 254774143) % 262209281 = 137379859)]
    rw [show (137379859 : ZMod 262209281) * (218784376 : ZMod 262209281) = (96957867 : ZMod 262209281) from
      zmod_mul_mod (by decide : (137379859 * 218784376) % 262209281 = 96957867)]
    rw [show (96957867 : ZMod 262209281) * (16579036 : ZMod 262209281) = (1119175 : ZMod 262209281) from
      zmod_mul_mod (by decide : (96957867 * 16579036) % 262209281 = 1119175)]
    rw [show (1119175 : ZMod 262209281) * (147160393 : ZMod 262209281) = (125881898 : ZMod 262209281) from
      zmod_mul_mod (by decide : (1119175 * 147160393) % 262209281 = 125881898)]
    exact zmod_mul_mod (by decide : (125881898 * 102430246) % 262209281 = 180095694)
  have hfull : (3 : ZMod 262209281) ^ 262209280 = 1 := by
    rw [show (262209280 : ℕ) = 131104640 + 131104640 by rfl, pow_add, hd2]
    exact zmod_mul_mod (by decide : (262209280 * 262209280) % 262209281 = 1)
  refine ⟨by simpa using hfull, ?_, ?_, ?_, ?_⟩
  · rw [show (262209281 - 1) / 2 = 131104640 by decide, hd2]; exact hneq 262209280 (by norm_num) (by norm_num)
  · rw [show (262209281 - 1) / 5 = 52441856 by decide, hd5]; exact hneq 260144641 (by norm_num) (by norm_num)
  · rw [show (262209281 - 1) / 127 = 2064640 by decide, hd127]; exact hneq 22752085 (by norm_num) (by norm_num)
  · rw [show (262209281 - 1) / 1613 = 162560 by decide, hd1613]; exact hneq 180095694 (by norm_num) (by norm_num)

private lemma prime_262209281 : Nat.Prime 262209281 := by
  obtain ⟨hfull, h2, h5, h127, h1613⟩ := zmod_262209281_order
  refine lucas_primality 262209281 (3 : ZMod 262209281) hfull ?_
  intro r hr hdiv
  have hfac : 262209281 - 1 = 2 ^ 8 * 5 * 127 * 1613 := by norm_num
  rw [hfac] at hdiv
  have hcase : r = 2 ∨ r = 5 ∨ r = 127 ∨ r = 1613 := by
    rcases hr.dvd_mul.mp hdiv with h1 | h1613'
    · rcases hr.dvd_mul.mp h1 with h2' | h127'
      · rcases hr.dvd_mul.mp h2' with h2p | h5'
        · left; exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h2p)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h5'
      · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h127'
    · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h1613'
  rcases hcase with rfl | rfl | rfl | rfl
  · exact h2
  · exact h5
  · exact h127
  · exact h1613

private lemma euler_bad_262209281 : (3 : ZMod 262209281) ^ ((262209281 - 1) / 2) ≠ 1 :=
  zmod_262209281_order.2.1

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
    have hk : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [h1, hk]; ring
  rw [hv] at hm
  linarith only [hm]

private lemma sigma_lb_ge2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have hm := sigma_ratio_mono p 4 (2 * e) hp (by omega)
  have hv : sigma 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_eval p 4 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have hk : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
    zify [h1, hk]; ring
  rw [hv] at hm
  linarith only [hm]

private lemma sigma_lb_ge3 {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 6 * sigma 1 (p ^ (2 * e)) := by
  have hm := sigma_ratio_mono p 6 (2 * e) hp (by omega)
  have hv : sigma 1 (p ^ 6) = p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_eval p 6 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have hk : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
    zify [h1, hk]; ring
  rw [hv] at hm
  linarith only [hm]

private lemma sigma_lb_ge4 {p e : ℕ} (hp : p.Prime) (he : 4 ≤ e) :
    (p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 8 * sigma 1 (p ^ (2 * e)) := by
  have hm := sigma_ratio_mono p 8 (2 * e) hp (by omega)
  have hv : sigma 1 (p ^ 8) = p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    refine sigma_eval p 8 _ hp ?_
    have h1 : 1 ≤ p := hp.one_le
    have hk : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p hp.pos
    zify [h1, hk]; ring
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

private def checkDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 41]

private lemma checkDivs_ge2 : ∀ d ∈ checkDivs, 2 ≤ d := by decide

private def isComp (n : ℕ) : Bool := hasDiv n checkDivs || (n == 3018839)

private lemma not_prime_of_isComp {n : ℕ} (h : isComp n = true) : ¬ n.Prime := by
  simp only [isComp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with hd | rfl
  · exact not_prime_of_hasDiv hd checkDivs_ge2
  · intro hp
    have hd : 971 ∣ 3018839 := by decide
    rcases hp.eq_one_or_self_of_dvd 971 hd with h1 | hs <;> omega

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

private def p6Walk (L p5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * Scale * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) then true
    else isComp u && p6Walk L p5 fuel (u - 2)

private lemma false_of_p6Walk {L p5 p6 : ℕ}
    (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6)
    (hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * Scale * p6 ^ 2) :
    ∀ (fuel u : ℕ), p6 ≤ u → u % 2 = 1 → p6Walk L p5 fuel u = true → False := by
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
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    have hne : p6 ≠ u := fun h => not_prime_of_isComp hchk.1 (h ▸ hp6)
    have h2u : 2 < u := by have := hp6.two_le; omega
    exact ih (u - 2) (by omega) (by omega) hchk.2

private def checkP6 (U L p5 : ℕ) : Bool :=
  if decide (27 * Scale ≤ 26 * L) then true
  else if decide (27 * Scale ≤ 26 * U) then false
  else
    let hi := (27 * Scale) / (27 * Scale - 26 * U)
    let u := if hi % 2 == 0 then hi - 1 else hi
    p6Walk L p5 12 u

private lemma false_of_checkP6 {m A SA p5 p6 e6 U L : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6) (he6 : 1 ≤ e6)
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
  exact false_of_p6Walk hp6 hp6o h56 hlo 12 u hp6_u hu_odd hchk

private def checkP5 (U4 L4 p5 : ℕ) : Bool :=
  if isComp p5 then true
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
    (hSA_lt : Scale < A)
    (hU4 : Scale * SA ≤ U4 * A) (hL4 : L4 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5 U4 L4 p5 = true) : False := by
  unfold checkP5 at hchk
  by_cases hdiv : isComp p5 = true
  · exact absurd hp5 (not_prime_of_isComp hdiv)
  rw [Bool.eq_false_iff.mpr hdiv] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hSA5 : Scale < A * p5 ^ (2 * e5) :=
    lt_of_lt_of_le hSA_lt (Nat.le_mul_of_pos_right A (pow_pos hp5.pos _))
  have hU5 := mulHi_sound hU4 (sigma_ub_le p5 (2 * e5) hp5) (Nat.sub_pos_of_lt hp5.one_lt)
  by_cases hmod : forcedSq p5 = true
  · rw [hmod] at hchk; simp only [↓reduceIte] at hchk
    have hL5 := mulLo_sound hL4 (sigma_lb_ge2 hp5 (hsq5 hmod)) (pow_pos hp5.pos 4)
    exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5 hL5 hm2 hsig heq hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL5_1 := mulLo_sound hL4 (sigma_lb_ge1 hp5 he5) (pow_pos hp5.pos 2)
    by_cases hfast : checkP6 (mulHi U4 p5 (p5 - 1))
        (mulLo L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = true
    · exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5 hL5_1 hm2 hsig heq hfast
    rw [Bool.eq_false_iff.mpr hfast] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he1 : e5 = 1
    · have hU5_1 := mulHi_sound hU4 (sigma_ub_eq1 hp5 he1) (pow_pos hp5.pos 2)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
    · have hL5_2 := mulLo_sound hL4 (sigma_lb_ge2 (e := e5) hp5 (by omega)) (pow_pos hp5.pos 4)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hSA5 hU5 hL5_2 hm2 hsig heq hchk.2

private def checkP5Range (U4 L4 p4 : ℕ) : Bool :=
  if decide (27 * Scale ≤ 26 * L4) then true
  else if decide (27 * Scale ≤ 26 * U4) then false
  else
    let h := 27 * Scale - 26 * U4
    let M0 := max (p4 + 2) ((52 * U4) / h + 2)
    let M1 := if M0 % 2 == 0 then M0 + 1 else M0
    let M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * Scale * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
    decide (2 ≤ M) &&
    decide (26 * U4 * M * (M + 2) < 27 * Scale * (M - 1) * (M + 1)) &&
    decide (M ≤ p4 + 2 + 2 ^ 9) &&
    oddTree (checkP5 U4 L4) M 8 (p4 + 2)

private lemma false_of_checkP5Range {m A SA p4 p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hsq5 : forcedSq p5 = true → 2 ≤ e5)
    (hSA_lt : Scale < A)
    (hU4 : Scale * SA ≤ U4 * A) (hL4 : L4 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5Range U4 L4 p4 = true) : False := by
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
  have helim := oddTree_sound 8 (p4 + 2) p5 hall (by omega)
    (lt_of_lt_of_le hp5_lt hMcov) (by omega) hp5_lt
  exact false_of_checkP5 hm0 hp5 hp6 hp6o h56 he5 he6 hsq5 hSA_lt hU4 hL4 hm2 hsig heq helim

private def checkP4 (U0 L0 p4 : ℕ) : Bool :=
  let s1 := p4 ^ 2 + p4 + 1
  let k1 := p4 ^ 2
  let s2 := p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k2 := p4 ^ 4
  let s3 := p4 ^ 6 + p4 ^ 5 + p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
  let k3 := p4 ^ 6
  if p4 == 131 then
    checkP5Range (mulHi U0 s1 k1) (mulLo L0 s1 k1) p4 &&
    checkP5Range (mulHi U0 p4 (p4 - 1)) (mulLo L0 s3 k3) p4
  else if p4 == 149 then
    checkP5Range (mulHi U0 p4 (p4 - 1)) (mulLo L0 s3 k3) p4
  else if forcedSq p4 then
    checkP5Range (mulHi U0 p4 (p4 - 1)) (mulLo L0 s2 k2) p4
  else
    let U4 := mulHi U0 p4 (p4 - 1)
    let L4 := mulLo L0 s1 k1
    if checkP5Range U4 L4 p4 then true
    else
      checkP5Range (mulHi U0 s1 k1) L4 p4 &&
      checkP5Range U4 (mulLo L0 s2 k2) p4

private lemma false_of_checkP4 {m A SA p4 p5 p6 e4 e5 e6 U0 L0 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hsq4 : forcedSq p4 = true → 2 ≤ e4)
    (hsq5 : forcedSq p5 = true → 2 ≤ e5)
    (h131_ne2 : p4 = 131 → e4 ≠ 2)
    (h149_ge3 : p4 = 149 → 3 ≤ e4)
    (hSA_lt : Scale < A)
    (hU0 : Scale * SA ≤ U0 * A) (hL0 : L0 * A ≤ Scale * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP4 U0 L0 p4 = true) : False := by
  unfold checkP4 at hchk
  have hSA4 : Scale < A * p4 ^ (2 * e4) :=
    lt_of_lt_of_le hSA_lt (Nat.le_mul_of_pos_right A (pow_pos hp4.pos _))
  have hU4 := mulHi_sound hU0 (sigma_ub_le p4 (2 * e4) hp4) (Nat.sub_pos_of_lt hp4.one_lt)
  by_cases h131 : p4 = 131
  · simp only [h131, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    have hne2 := h131_ne2 h131
    subst h131
    by_cases he1 : e4 = 1
    · have hU4_1 := mulHi_sound hU0 (sigma_ub_eq1 hp4 he1) (pow_pos hp4.pos 2)
      have hL4_1 := mulLo_sound hL0 (sigma_lb_ge1 hp4 he4) (pow_pos hp4.pos 2)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5
        hSA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
    · have hL4_3 := mulLo_sound hL0 (sigma_lb_ge3 (e := e4) hp4 (by omega)) (pow_pos hp4.pos 6)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5
        hSA4 hU4 hL4_3 hm2 hsig heq hchk.2
  rw [show (p4 == 131) = false from beq_false_of_ne h131] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h149 : p4 = 149
  · simp only [h149, beq_self_eq_true, ↓reduceIte] at hchk
    have hge3 := h149_ge3 h149
    subst h149
    have hL4_3 := mulLo_sound hL0 (sigma_lb_ge3 hp4 hge3) (pow_pos hp4.pos 6)
    exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5
      hSA4 hU4 hL4_3 hm2 hsig heq hchk
  rw [show (p4 == 149) = false from beq_false_of_ne h149] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hmod : forcedSq p4 = true
  · rw [hmod] at hchk; simp only [↓reduceIte] at hchk
    have hL4 := mulLo_sound hL0 (sigma_lb_ge2 hp4 (hsq4 hmod)) (pow_pos hp4.pos 4)
    exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5
      hSA4 hU4 hL4 hm2 hsig heq hchk
  · rw [Bool.eq_false_iff.mpr hmod] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL4_1 := mulLo_sound hL0 (sigma_lb_ge1 hp4 he4) (pow_pos hp4.pos 2)
    by_cases hfast : checkP5Range (mulHi U0 p4 (p4 - 1))
        (mulLo L0 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = true
    · exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5
        hSA4 hU4 hL4_1 hm2 hsig heq hfast
    rw [Bool.eq_false_iff.mpr hfast] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he1 : e4 = 1
    · have hU4_1 := mulHi_sound hU0 (sigma_ub_eq1 hp4 he1) (pow_pos hp4.pos 2)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5
        hSA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
    · have hL4_2 := mulLo_sound hL0 (sigma_lb_ge2 (e := e4) hp4 (by omega)) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hsq5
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

/-! ### Verified `p₄ ∈ [131, 263]` certificate -/

private lemma p4_cases {p : ℕ} (hp : p.Prime) (hlo : 127 < p) (hhi : p < 267) :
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
    p = 251 ∨
    p = 257 ∨
    p = 263 := by
  by_contra h
  simp only [not_or] at h
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

private abbrev U0 : ℕ := 1026866133129237
private abbrev L0 : ℕ := 1026866133129228

private lemma cert_131 : checkP4 U0 L0 131 = true := by decide
private lemma cert_137 : checkP4 U0 L0 137 = true := by decide
private lemma cert_139 : checkP4 U0 L0 139 = true := by decide
private lemma cert_149 : checkP4 U0 L0 149 = true := by decide
private lemma cert_151 : checkP4 U0 L0 151 = true := by decide
private lemma cert_157 : checkP4 U0 L0 157 = true := by decide
private lemma cert_163 : checkP4 U0 L0 163 = true := by decide
private lemma cert_167 : checkP4 U0 L0 167 = true := by decide
private lemma cert_173 : checkP4 U0 L0 173 = true := by decide
private lemma cert_179 : checkP4 U0 L0 179 = true := by decide
private lemma cert_181 : checkP4 U0 L0 181 = true := by decide
private lemma cert_191 : checkP4 U0 L0 191 = true := by decide
private lemma cert_193 : checkP4 U0 L0 193 = true := by decide
private lemma cert_197 : checkP4 U0 L0 197 = true := by decide
private lemma cert_199 : checkP4 U0 L0 199 = true := by decide
private lemma cert_211 : checkP4 U0 L0 211 = true := by decide
private lemma cert_223 : checkP4 U0 L0 223 = true := by decide
private lemma cert_227 : checkP4 U0 L0 227 = true := by decide
private lemma cert_229 : checkP4 U0 L0 229 = true := by decide
private lemma cert_233 : checkP4 U0 L0 233 = true := by decide
private lemma cert_239 : checkP4 U0 L0 239 = true := by decide
private lemma cert_241 : checkP4 U0 L0 241 = true := by decide
private lemma cert_251 : checkP4 U0 L0 251 = true := by decide
private lemma cert_257 : checkP4 U0 L0 257 = true := by decide
private lemma cert_263 : checkP4 U0 L0 263 = true := by decide

theorem OMA.solution :
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m hodd hc6 hge107 h107d h109d hge127 hle127 hm3 hm7 _h841 _h6889 hs_e
    _hs3 hs5 hs7 _hs17 _hs19 hs29 hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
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
  have hp1_eq : p1 = 107 := by
    have hm1' := hmem_p (by norm_num) h107d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
    have hle : p1 ≤ 107 := by
      rcases hm1' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge107 p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 109 := by
    have hm2' := hmem_p (by norm_num) h109d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
    have hle : p2 ≤ 109 := by
      rcases hm2' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    interval_cases p2; exact absurd hp2 (by norm_num)
  subst hp2_eq
  have hp3_eq : p3 = 127 := by
    have hlo : 127 ≤ p3 := hge127 p3 hp3 h3d h23
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle127
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    have hhi : p3 ≤ 127 := by
      rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
    exact le_antisymm hhi hlo
  subst hp3_eq
  obtain ⟨hm2, hsig⟩ := split_sigma6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he_ge1 : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he4_1 := he_ge1 hp4 h4d
  have he5_1 := he_ge1 hp5 h5d
  have he6_1 := he_ge1 hp6 h6d
  have hd1 : sigma 1 (107 ^ (2 * m.factorization 107)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  have hd2 : sigma 1 (109 ^ (2 * m.factorization 109)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have hd3 : sigma 1 (127 ^ (2 * m.factorization 127)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hd4 : sigma 1 (p4 ^ (2 * m.factorization p4)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have he1_2 : 2 ≤ m.factorization 107 :=
    (hp1.pow_dvd_iff_le_factorization hm0).mp (hm7 107 hp1 h1d (Or.inl (by decide)))
  have he1_ne2 : m.factorization 107 ≠ 2 := by
    intro he; rw [he] at hd1
    have hval : sigma 1 (107 ^ (2 * 2)) = 132316201 := sigma_eval 107 4 132316201 hp1 (by norm_num)
    rw [hval] at hd1
    exact hs_e 211 (by norm_num) (by norm_num) euler_bad_211 (dvd_trans (by decide : 211 ∣ 132316201) hd1)
  have he1_ne3 : m.factorization 107 ≠ 3 := by
    intro he; rw [he] at hd1
    have hval : sigma 1 (107 ^ (2 * 3)) = 1514888185357 := sigma_eval 107 6 1514888185357 hp1 (by norm_num)
    rw [hval] at hd1
    exact hs29 (dvd_trans (by decide : 29 ∣ 1514888185357) hd1)
  have he1_4 : 4 ≤ m.factorization 107 := by omega
  have he2_2 : 2 ≤ m.factorization 109 :=
    (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 109 hp2 h2d (by decide))
  have he2_ne2 : m.factorization 109 ≠ 2 := by
    intro he; rw [he] at hd2
    have hval : sigma 1 (109 ^ (2 * 2)) = 142465181 := sigma_eval 109 4 142465181 hp2 (by norm_num)
    rw [hval] at hd2
    exact hs31 (dvd_trans (by decide : 31 ∣ 142465181) hd2)
  have he2_3 : 3 ≤ m.factorization 109 := by omega
  have he3_2 : 2 ≤ m.factorization 127 :=
    (hp3.pow_dvd_iff_le_factorization hm0).mp (hm3 127 hp3 h3d (by decide))
  have he3_ne2 : m.factorization 127 ≠ 2 := by
    intro he; rw [he] at hd3
    have hval : sigma 1 (127 ^ (2 * 2)) = 262209281 := sigma_eval 127 4 262209281 hp3 (by norm_num)
    rw [hval] at hd3
    exact hs_e 262209281 prime_262209281 (by norm_num) euler_bad_262209281 hd3
  have he3_ne3 : m.factorization 127 ≠ 3 := by
    intro he; rw [he] at hd3
    have hval : sigma 1 (127 ^ (2 * 3)) = 4229173493377 := sigma_eval 127 6 4229173493377 hp3 (by norm_num)
    rw [hval] at hd3
    exact hs7 (dvd_trans (by decide : 7 ∣ 4229173493377) hd3)
  have he3_4 : 4 ≤ m.factorization 127 := by omega
  have h131_ne2 : p4 = 131 → m.factorization p4 ≠ 2 := by
    intro hp he; rw [he, hp] at hd4
    have hval : sigma 1 (131 ^ (2 * 2)) = 296765305 := sigma_eval 131 4 296765305 (by norm_num) (by norm_num)
    rw [hval] at hd4
    exact hs5 (dvd_trans (by decide : 5 ∣ 296765305) hd4)
  have h149_ge3 : p4 = 149 → 3 ≤ m.factorization p4 := by
    intro hp
    have hge2 : 2 ≤ m.factorization p4 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm7 p4 hp4 h4d (Or.inl (by omega)))
    have hne2 : m.factorization p4 ≠ 2 := by
      intro he; rw [he, hp] at hd4
      have hval : sigma 1 (149 ^ (2 * 2)) = 496214701 := sigma_eval 149 4 496214701 (by norm_num) (by norm_num)
      rw [hval] at hd4
      exact hs_e 691 (by norm_num) (by norm_num) euler_bad_691 (dvd_trans (by decide : 691 ∣ 496214701) hd4)
    omega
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
  set A0 := (107 ^ (2 * m.factorization 107) * 109 ^ (2 * m.factorization 109)) *
    127 ^ (2 * m.factorization 127)
  set SA0 := (sigma 1 (107 ^ (2 * m.factorization 107)) * sigma 1 (109 ^ (2 * m.factorization 109))) *
    sigma 1 (127 ^ (2 * m.factorization 127))
  have hSA0_lt : Scale < A0 := by
    have h1 : 107 ^ 8 ≤ 107 ^ (2 * m.factorization 107) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 109 ^ 6 ≤ 109 ^ (2 * m.factorization 109) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 127 ^ 8 ≤ 127 ^ (2 * m.factorization 127) := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod : (107 ^ 8 * 109 ^ 6) * 127 ^ 8 ≤ A0 :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact lt_of_lt_of_le (by norm_num : Scale < (107 ^ 8 * 109 ^ 6) * 127 ^ 8) hprod
  have hU0 : Scale * SA0 ≤ U0 * A0 := by
    have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
    have h1 := mulHi_sound h0 (sigma_ub_le 107 (2 * m.factorization 107) hp1) (by decide)
    have h2 := mulHi_sound h1 (sigma_ub_le 109 (2 * m.factorization 109) hp2) (by decide)
    have h3 := mulHi_sound h2 (sigma_ub_le 127 (2 * m.factorization 127) hp3) (by decide)
    have hev : mulHi (mulHi (mulHi Scale 107 (107 - 1)) 109 (109 - 1)) 127 (127 - 1) = U0 := by
      decide
    rw [hev] at h3
    simpa [A0, SA0, one_mul, mul_assoc] using h3
  have hL0 : L0 * A0 ≤ Scale * SA0 := by
    have h0 : Scale * 1 ≤ Scale * 1 := le_rfl
    have h1 := mulLo_sound h0 (sigma_lb_ge4 hp1 he1_4) (by decide)
    have h2 := mulLo_sound h1 (sigma_lb_ge3 hp2 he2_3) (by decide)
    have h3 := mulLo_sound h2 (sigma_lb_ge4 hp3 he3_4) (by decide)
    have hev : mulLo (mulLo (mulLo Scale
        (107 ^ 8 + 107 ^ 7 + 107 ^ 6 + 107 ^ 5 + 107 ^ 4 + 107 ^ 3 + 107 ^ 2 + 107 + 1) (107 ^ 8))
        (109 ^ 6 + 109 ^ 5 + 109 ^ 4 + 109 ^ 3 + 109 ^ 2 + 109 + 1) (109 ^ 6))
        (127 ^ 8 + 127 ^ 7 + 127 ^ 6 + 127 ^ 5 + 127 ^ 4 + 127 ^ 3 + 127 ^ 2 + 127 + 1) (127 ^ 8) = L0 := by decide
    rw [hev] at h3
    simpa [A0, SA0, one_mul, mul_assoc] using h3
  have hp4_lt : p4 < 267 := by
    by_contra hge
    clear h1d h2d h3d h4d h5d h6d h107d h109d hge107 hge127 hle127 hm3 hm7 hs_e hs5 hs7 hs29 hs31 hd1 hd2 hd3 hd4 hsq_p hsq4 hsq5 h131_ne2 h149_ge3
    have hp4M : 267 ≤ p4 := by omega
    have hp5M : 269 ≤ p5 := by omega
    have hp6M : 271 ≤ p6 := by omega
    have hu4 := sigma_ub_at (e := m.factorization p4) hp4 (by decide) hp4M
    have hu5 := sigma_ub_at (e := m.factorization p5) hp5 (by decide) hp5M
    have hu6 := sigma_ub_at (e := m.factorization p6) hp6 (by decide) hp6M
    have hU : (Scale * 266 * 268 * 270) * sigma 1 (m ^ 2) ≤
        (U0 * 267 * 269 * 271) * m ^ 2 := by
      calc (Scale * 266 * 268 * 270) * sigma 1 (m ^ 2)
          = (((Scale * SA0) * (266 * sigma 1 (p4 ^ (2 * m.factorization p4)))) *
              (268 * sigma 1 (p5 ^ (2 * m.factorization p5)))) *
              (270 * sigma 1 (p6 ^ (2 * m.factorization p6))) := by rw [hsig]; ring
        _ ≤ (((U0 * A0) * (267 * p4 ^ (2 * m.factorization p4))) *
              (269 * p5 ^ (2 * m.factorization p5))) *
              (271 * p6 ^ (2 * m.factorization p6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU0 hu4) hu5) hu6
        _ = (U0 * 267 * 269 * 271) * m ^ 2 := by rw [hm2]; ring
    have hDm : Scale * 266 * 268 * 270 < m ^ 2 := by
      have h4le : 266 ≤ p4 ^ (2 * m.factorization p4) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      have h5le : 268 ≤ p5 ^ (2 * m.factorization p5) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      have h6le : 270 ≤ p6 ^ (2 * m.factorization p6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le hSA0_lt h4le (pow_pos hp4.pos _))
          h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_ub_target hm0 heq hDm hU (by norm_num)
  have hchk : checkP4 U0 L0 p4 = true := by
    rcases p4_cases hp4 h34 hp4_lt with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_131
    · exact cert_137
    · exact cert_139
    · exact cert_149
    · exact cert_151
    · exact cert_157
    · exact cert_163
    · exact cert_167
    · exact cert_173
    · exact cert_179
    · exact cert_181
    · exact cert_191
    · exact cert_193
    · exact cert_197
    · exact cert_199
    · exact cert_211
    · exact cert_223
    · exact cert_227
    · exact cert_229
    · exact cert_233
    · exact cert_239
    · exact cert_241
    · exact cert_251
    · exact cert_257
    · exact cert_263
  exact false_of_checkP4 hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56
    he4_1 he5_1 he6_1 hsq4 hsq5 h131_ne2 h149_ge3 hSA0_lt hU0 hL0 hm2 hsig heq hchk
