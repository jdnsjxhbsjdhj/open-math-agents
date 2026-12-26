import OMAReductions.R_mse_3897185_R1_H2_R1
import Mathlib

-- Reduction mse-3897185.R1.H2.R1.H1.R1 of step mse-3897185.R1.H2.R1.H1

/-!
Step `R1.H2.R1.H1` asks: for `n ≥ 4`, `n ≡ 4 (mod 6)`, outside the residue classes for `5, ..., 47`
and the `n + 1` order test, `X n = (n - 1) ^ n + n` is not prime. We split `n % 6 = 4` into
`n % 12 = 4` (`H1`) and `n % 12 = 10` (`H2`), removing:

* Order test at `2n - 1`: if a prime `p` divides `2n - 1` and `orderOf (-2 : ZMod p) ∣ n - 1`,
  then `p ∣ X n` (since `n - 1` and `-2` are mutual inverses modulo `p`).
* Prime `2n - 1` obstruction in `H2`: when `n ≡ 10 (mod 12)` and `2n - 1` is prime, we have
  `2n - 1 ≡ 3 (mod 8)`, so `(-2 / (2n - 1)) = 1` by Euler's criterion and quadratic reciprocity,
  giving `2n - 1 ∣ X n` unconditionally.
* Algebraic factorizations in `H1` (`n ≡ 4 (mod 12)`): Sophie Germain's identity eliminates
  `n = 4 * b ^ 4`, and the sum-of-odd-powers identity eliminates `n = b ^ d` for odd `d ≥ 3`, `d ∣ n`.
* Eight additional prime sieves (`q = 53, 59, 61, 67, 73, 79, 97, 109`), with all residue lists
  filtered to the active `mod 12` class (dropping vacuous residues from `R1.H2.R1`).

Below `20000`, this eliminates `335` of the `1238` values of `n` left open by `R1.H2.R1.H1`
(`248` via `2n - 1` and `87` additional via the eight new primes).
-/

namespace OMA.R_mse_3897185_R1_H2_R1_H1_R1

/-- Remaining `n ≡ 4 (mod 12)` cases after the `2n - 1` order test, Sophie Germain, odd powers,
and primes `53, 59, 61, 67, 73, 79, 97, 109`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 12 = 4 →
    n % 20 ≠ 4 →
    n % 110 ∉ ({6, 10, 18, 74} : Finset ℕ) →
    n % 272 ∉ ({4, 16, 152, 268} : Finset ℕ) →
    n % 342 ∉ ({10, 22} : Finset ℕ) →
    n % 506 ∉ ({22, 38, 80, 106, 158, 180, 212, 306, 458, 470, 500} : Finset ℕ) →
    n % 812 ∉ ({28, 312, 412, 468, 788, 792} : Finset ℕ) →
    n % 930 ∉ ({208, 238, 340, 352} : Finset ℕ) →
    n % 1332 ∉ ({448, 1168} : Finset ℕ) →
    n % 1640 ∉ ({40, 64, 860, 968, 1056, 1412, 1492} : Finset ℕ) →
    n % 1806 ∉ ({22, 622, 760, 964, 976, 1144, 1246} : Finset ℕ) →
    n % 2162 ∉ ({26, 44, 46, 124, 264, 292, 510, 522, 550, 584, 908, 1026, 1194, 1488, 1526, 1762, 1774, 1844, 1876, 1940, 1972, 2106, 2156} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ orderOf (-2 : ZMod p) ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ 2 * n - 1 → ¬ orderOf (-2 : ZMod p) ∣ n - 1) →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) →
    (∀ b d : ℕ, 3 ≤ d → Odd d → d ∣ n → n ≠ b ^ d) →
    n % 2756 ∉ ({52, 60, 324, 396, 592, 852, 944, 1312, 1628, 1660, 1680, 1760, 2520} : Finset ℕ) →
    n % 3422 ∉ ({30, 58, 82, 306, 444, 460, 682, 760, 822, 876, 922, 1076, 1370, 1426, 1440, 1542, 1696, 1706, 1810, 2142, 2162, 2576, 2720, 2816, 2864, 3102, 3110, 3360} : Finset ℕ) →
    n % 3660 ∉ ({412, 1744} : Finset ℕ) →
    n % 4422 ∉ ({34, 646, 790, 922, 1792, 2176, 2290, 3904} : Finset ℕ) →
    n % 5256 ∉ ({328, 1456, 1468, 2956, 3220, 3472, 4972} : Finset ℕ) →
    n % 6162 ∉ ({472, 556, 1228, 1954, 2140, 2602, 3118, 3166, 4894, 5104, 5644, 5782} : Finset ℕ) →
    n % 9312 ∉ ({1252, 5008, 7516, 8212} : Finset ℕ) →
    n % 11772 ∉ ({856, 3628, 4216, 4780, 5704, 5728, 6628, 8704, 8824, 10384} : Finset ℕ) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- Remaining `n ≡ 10 (mod 12)` cases after the `2n - 1` order test (which rules out prime `2n - 1`)
and primes `53, 59, 61, 67, 73, 79, 97, 109`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 12 = 10 →
    n % 110 ∉ ({6, 10, 18, 74} : Finset ℕ) →
    n % 156 ≠ 94 →
    n % 272 ∉ ({246, 270} : Finset ℕ) →
    n % 342 ∉ ({10, 22} : Finset ℕ) →
    n % 506 ∉ ({22, 38, 80, 106, 158, 180, 212, 306, 458, 470, 500} : Finset ℕ) →
    n % 812 ∉ ({6, 194, 382, 654} : Finset ℕ) →
    n % 930 ∉ ({208, 238, 340, 352} : Finset ℕ) →
    n % 1332 ∉ ({958, 1114, 1126} : Finset ℕ) →
    n % 1640 ∉ ({406, 582, 1086, 1102, 1226} : Finset ℕ) →
    n % 1806 ∉ ({22, 622, 760, 964, 976, 1144, 1246} : Finset ℕ) →
    n % 2162 ∉ ({26, 44, 46, 124, 264, 292, 510, 522, 550, 584, 908, 1026, 1194, 1488, 1526, 1762, 1774, 1844, 1876, 1940, 1972, 2106, 2156} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ orderOf (-2 : ZMod p) ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ 2 * n - 1 → ¬ orderOf (-2 : ZMod p) ∣ n - 1) →
    ¬ (2 * n - 1).Prime →
    n % 2756 ∉ ({250, 282, 302, 382, 738, 914, 1142, 1314, 1438, 1530, 1774, 1830, 2294, 2322, 2474} : Finset ℕ) →
    n % 3422 ∉ ({30, 58, 82, 306, 444, 460, 682, 760, 822, 876, 922, 1076, 1370, 1426, 1440, 1542, 1696, 1706, 1810, 2142, 2162, 2576, 2720, 2816, 2864, 3102, 3110, 3360} : Finset ℕ) →
    n % 3660 ∉ ({1498, 1534, 2242, 3106} : Finset ℕ) →
    n % 4422 ∉ ({34, 646, 790, 922, 1792, 2176, 2290, 3904} : Finset ℕ) →
    n % 5256 ∉ ({742, 1150, 3778, 4726} : Finset ℕ) →
    n % 6162 ∉ ({472, 556, 1228, 1954, 2140, 2602, 3118, 3166, 4894, 5104, 5644, 5782} : Finset ℕ) →
    n % 9312 ∉ ({70, 442, 2242, 5098, 6190, 9190} : Finset ℕ) →
    n % 11772 ∉ ({742, 4498, 6286, 6310, 9490, 10102, 11590} : Finset ℕ) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- Any prime `p ∣ 2n - 1` with `orderOf (-2 : ZMod p) ∣ n - 1` divides `(n - 1) ^ n + n`. -/
lemma dvd_of_two_mul_sub_one (p n : ℕ) (hn : 1 ≤ n) (hd : p ∣ 2 * n - 1)
    (ho : orderOf (-2 : ZMod p) ∣ n - 1) : p ∣ (n - 1) ^ n + n := by
  have hz : ((2 * n - 1 : ℕ) : ZMod p) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p _).2 hd
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)] at hz
  push_cast at hz
  let a : ZMod p := (n : ZMod p) - 1
  have ha : a * (-2) = 1 := by dsimp [a]; linear_combination -hz
  have han : a + n = 0 := by dsimp [a]; linear_combination hz
  have hpow : a ^ (n - 1) * (-2) ^ (n - 1) = 1 := by rw [← mul_pow, ha, one_pow]
  have hone : a ^ (n - 1) = 1 := by
    simpa [orderOf_dvd_iff_pow_eq_one.mp ho] using hpow
  rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_add, Nat.cast_pow,
    Nat.cast_sub hn, Nat.cast_one]
  change a ^ n + n = 0
  have hsplit : a ^ n = a ^ (n - 1) * a := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
  rw [hsplit, hone, one_mul]
  exact han

/-- When `n ≡ 10 (mod 12)` and `2n - 1` is prime, `2n - 1 ≡ 3 (mod 8)`, so `orderOf (-2) ∣ n - 1`. -/
lemma ord_dvd_of_prime_two_mul_sub_one (n : ℕ) (hn : 4 ≤ n) (h12 : n % 12 = 10)
    (hp : (2 * n - 1).Prime) : orderOf (-2 : ZMod (2 * n - 1)) ∣ n - 1 := by
  let p := 2 * n - 1
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by dsimp [p]; omega
  have hodd : p % 2 ≠ 0 := by dsimp [p]; omega
  have h8 : p % 8 = 1 ∨ p % 8 = 3 := Or.inr (by dsimp [p]; omega)
  have hhalf : p / 2 = n - 1 := by dsimp [p]; omega
  have euler := legendreSym.eq_pow p (-2)
  rw [hhalf, legendreSym.at_neg_two h2, ZMod.χ₈'_nat_eq_if_mod_eight, if_neg hodd, if_pos h8] at euler
  have hpow : (-2 : ZMod p) ^ (n - 1) = 1 := by
    simpa using euler.symm
  exact orderOf_dvd_iff_pow_eq_one.mpr hpow

/-- Sophie Germain factorization: `n = 4 b ^ 4` forces `(n - 1) ^ n + n` to be composite. -/
lemma sophie_composite (n b : ℕ) (hn : 4 ≤ n) (h : n = 4 * b ^ 4) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  have hb : 0 < b := by
    by_contra hb0
    have hb' : b = 0 := by omega
    simp [hb'] at h
    omega
  have hbpow : b ≤ b ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hb (by decide : 1 ≤ 4)
  have hbp : 0 < b ^ 4 := pow_pos hb 4
  let a := (n - 1) ^ (b ^ 4)
  have ha : n - 1 ≤ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n - 1) (by omega : 1 ≤ b ^ 4)
  let d := a - b
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hasplit : a = d + b := (Nat.sub_add_cancel (by omega : b ≤ a)).symm
  have hexp : (n - 1) ^ n = a ^ 4 := by
    dsimp [a]
    rw [← pow_mul]
    congr 1
    omega
  have hfac : (n - 1) ^ n + n = (d ^ 2 + b ^ 2) * ((a + b) ^ 2 + b ^ 2) := by
    rw [hexp, h, hasplit]
    ring
  have hd2 : 4 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hab2 : 4 ≤ (a + b) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ a + b) 2
  have hdiv : d ^ 2 + b ^ 2 ∣ (n - 1) ^ n + n := ⟨(a + b) ^ 2 + b ^ 2, hfac⟩
  have hlt : d ^ 2 + b ^ 2 < (n - 1) ^ n + n := by
    rw [hfac]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  exact Nat.not_prime_of_dvd_of_lt hdiv (by omega) hlt

/-- Sum-of-odd-powers factorization: `n = b ^ d` with odd `d ≥ 3` and `d ∣ n` forces compositeness. -/
lemma odd_power_composite (n b d : ℕ) (hn : 4 ≤ n) (hd3 : 3 ≤ d) (hodd : Odd d) (hd : d ∣ n)
    (h : n = b ^ d) : ¬ Nat.Prime ((n - 1) ^ n + n) := by
  have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
  let a := (n - 1) ^ (n / d)
  have ha : 1 < a := by
    have h1 : n - 1 ≤ a := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n - 1) (by omega : 1 ≤ n / d)
    omega
  have hb : 0 < b := by
    by_contra hb0
    have hb' : b = 0 := by omega
    rw [hb', zero_pow (by omega : d ≠ 0)] at h
    omega
  have heq : a ^ d + b ^ d = (n - 1) ^ n + n := by
    dsimp [a]
    rw [← pow_mul, Nat.div_mul_cancel hd, ← h]
  have halt : a < a ^ d := by
    simpa only [pow_one] using Nat.pow_lt_pow_right ha (by omega : 1 < d)
  have hble : b ≤ b ^ d := by
    simpa only [pow_one] using Nat.pow_le_pow_right hb (by omega : 1 ≤ d)
  intro hp
  rw [← heq] at hp
  have hdiv : a + b ∣ a ^ d + b ^ d := Odd.nat_add_dvd_pow_add_pow a b hodd
  rcases (Nat.dvd_prime hp).mp hdiv with he | he
  · omega
  · omega

/-- Fast modular residue-list test: reduces base mod `q` and exponent mod `q - 1` before checking. -/
lemma dvd_of_res_mod (q M n : ℕ) (hq : q.Prime) (hM : q * (q - 1) = M) (hn : 1 ≤ n)
    (S : Finset ℕ)
    (hS : ∀ r ∈ S, 0 < r ∧ (r - 1) % q ≠ 0 ∧ (((r - 1) % q) ^ (r % (q - 1)) + r) % q = 0)
    (hmem : n % M ∈ S) : q ∣ (n - 1) ^ n + n := by
  subst hM
  have := Fact.mk hq
  obtain ⟨hr, hne, hc⟩ := hS _ hmem
  set r := n % (q * (q - 1))
  have ha_ne : ((r : ZMod q) - 1) ≠ 0 := by
    intro h0
    have h1 : ((r - 1 : ℕ) : ZMod q) = 0 := by rwa [Nat.cast_sub hr, Nat.cast_one]
    have hd := (CharP.cast_eq_zero_iff (ZMod q) q _).1 h1
    exact hne (Nat.mod_eq_zero_of_dvd hd)
  have ha_eq : ((r : ZMod q) - 1) = (((r - 1) % q : ℕ) : ZMod q) := by
    rw [ZMod.natCast_mod, Nat.cast_sub hr, Nat.cast_one]
  have hpow : ((r : ZMod q) - 1) ^ r = ((r : ZMod q) - 1) ^ (r % (q - 1)) := by
    conv_lhs => rhs; rw [← Nat.div_add_mod r (q - 1)]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ha_ne, one_pow, one_mul]
  have hz : ((r : ZMod q) - 1) ^ r + r = 0 := by
    rw [hpow, ha_eq]
    have h0 : ((((r - 1) % q) ^ (r % (q - 1)) + r : ℕ) : ZMod q) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod q) q _).2 (Nat.dvd_of_mod_eq_zero hc)
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  exact OMA.R_mse_3897185_R1.dvd_of_res_one q n r hq hn rfl hr hz

/-- Helper to restrict an inherited residue exclusion to a subset. -/
lemma not_mem_subset {a : ℕ} {S T : Finset ℕ} (hS : a ∉ S) (hsub : T ⊆ S) : a ∉ T :=
  fun h => hS (hsub h)

theorem main : H1 → H2 → OMA.R_mse_3897185_R1_H2_R1.H1 := by
  intro h1 h2 n hn h6 h5 h7 h11 h13 hord h17 h19 h23 h29 h31 h37 h41 h43 h47 hX
  have hn10 : 10 ≤ n := by
    have hne4 : n ≠ 4 := fun h => h5 (by simp [h])
    omega
  have hb : 729 ≤ (n - 1) ^ n := by
    calc (729 : ℕ) = 9 ^ 3 := by norm_num
      _ ≤ 9 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (n - 1) ^ n := Nat.pow_le_pow_left (by omega) n
  have hlt_pow : n - 1 < (n - 1) ^ n := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < n - 1) (by omega : 1 < n)
  have kill : ∀ q, 2 ≤ q → q < (n - 1) ^ n + n → q ∣ (n - 1) ^ n + n → False :=
    fun q hq2 hq h => Nat.not_prime_of_dvd_of_lt h hq2 hq hX
  have h2ord : ∀ p : ℕ, p.Prime → p ∣ 2 * n - 1 → ¬ orderOf (-2 : ZMod p) ∣ n - 1 := by
    intro p hp hd ho
    have hle : p ≤ 2 * n - 1 := Nat.le_of_dvd (by omega) hd
    exact kill p hp.two_le (by omega) (dvd_of_two_mul_sub_one p n (by omega) hd ho)
  have h12 : n % 12 = 4 ∨ n % 12 = 10 := by omega
  rcases h12 with h12 | h12
  · have hsoph : ∀ b : ℕ, n ≠ 4 * b ^ 4 := fun b h => sophie_composite n b hn h hX
    have hodd : ∀ b d : ℕ, 3 ≤ d → Odd d → d ∣ n → n ≠ b ^ d :=
      fun b d hd3 ho hd h => odd_power_composite n b d hn hd3 ho hd h hX
    by_cases hq53 : n % 2756 ∈ ({52, 60, 324, 396, 592, 852, 944, 1312, 1628, 1660, 1680, 1760, 2520} : Finset ℕ)
    · exact kill 53 (by norm_num) (by omega)
        (dvd_of_res_mod 53 2756 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq53)
    by_cases hq59 : n % 3422 ∈ ({30, 58, 82, 306, 444, 460, 682, 760, 822, 876, 922, 1076, 1370, 1426, 1440, 1542, 1696, 1706, 1810, 2142, 2162, 2576, 2720, 2816, 2864, 3102, 3110, 3360} : Finset ℕ)
    · exact kill 59 (by norm_num) (by omega)
        (dvd_of_res_mod 59 3422 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq59)
    by_cases hq61 : n % 3660 ∈ ({412, 1744} : Finset ℕ)
    · exact kill 61 (by norm_num) (by omega)
        (dvd_of_res_mod 61 3660 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq61)
    by_cases hq67 : n % 4422 ∈ ({34, 646, 790, 922, 1792, 2176, 2290, 3904} : Finset ℕ)
    · exact kill 67 (by norm_num) (by omega)
        (dvd_of_res_mod 67 4422 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq67)
    by_cases hq73 : n % 5256 ∈ ({328, 1456, 1468, 2956, 3220, 3472, 4972} : Finset ℕ)
    · exact kill 73 (by norm_num) (by omega)
        (dvd_of_res_mod 73 5256 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq73)
    by_cases hq79 : n % 6162 ∈ ({472, 556, 1228, 1954, 2140, 2602, 3118, 3166, 4894, 5104, 5644, 5782} : Finset ℕ)
    · exact kill 79 (by norm_num) (by omega)
        (dvd_of_res_mod 79 6162 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq79)
    by_cases hq97 : n % 9312 ∈ ({1252, 5008, 7516, 8212} : Finset ℕ)
    · exact kill 97 (by norm_num) (by omega)
        (dvd_of_res_mod 97 9312 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq97)
    by_cases hq109 : n % 11772 ∈ ({856, 3628, 4216, 4780, 5704, 5728, 6628, 8704, 8824, 10384} : Finset ℕ)
    · exact kill 109 (by norm_num) (by omega)
        (dvd_of_res_mod 109 11772 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq109)
    exact h1 n hn h12 (fun hm => h5 (by simp [hm])) (not_mem_subset h11 (by decide)) (not_mem_subset h17 (by decide)) (not_mem_subset h19 (by decide)) (not_mem_subset h23 (by decide)) (not_mem_subset h29 (by decide)) (not_mem_subset h31 (by decide)) (not_mem_subset h37 (by decide)) (not_mem_subset h41 (by decide)) (not_mem_subset h43 (by decide)) (not_mem_subset h47 (by decide)) hord h2ord hsoph hodd hq53 hq59 hq61 hq67 hq73 hq79 hq97 hq109 hX
  · have hnp : ¬ (2 * n - 1).Prime := fun hp =>
      h2ord (2 * n - 1) hp (dvd_refl _) (ord_dvd_of_prime_two_mul_sub_one n hn h12 hp)
    by_cases hq53 : n % 2756 ∈ ({250, 282, 302, 382, 738, 914, 1142, 1314, 1438, 1530, 1774, 1830, 2294, 2322, 2474} : Finset ℕ)
    · exact kill 53 (by norm_num) (by omega)
        (dvd_of_res_mod 53 2756 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq53)
    by_cases hq59 : n % 3422 ∈ ({30, 58, 82, 306, 444, 460, 682, 760, 822, 876, 922, 1076, 1370, 1426, 1440, 1542, 1696, 1706, 1810, 2142, 2162, 2576, 2720, 2816, 2864, 3102, 3110, 3360} : Finset ℕ)
    · exact kill 59 (by norm_num) (by omega)
        (dvd_of_res_mod 59 3422 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq59)
    by_cases hq61 : n % 3660 ∈ ({1498, 1534, 2242, 3106} : Finset ℕ)
    · exact kill 61 (by norm_num) (by omega)
        (dvd_of_res_mod 61 3660 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq61)
    by_cases hq67 : n % 4422 ∈ ({34, 646, 790, 922, 1792, 2176, 2290, 3904} : Finset ℕ)
    · exact kill 67 (by norm_num) (by omega)
        (dvd_of_res_mod 67 4422 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq67)
    by_cases hq73 : n % 5256 ∈ ({742, 1150, 3778, 4726} : Finset ℕ)
    · exact kill 73 (by norm_num) (by omega)
        (dvd_of_res_mod 73 5256 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq73)
    by_cases hq79 : n % 6162 ∈ ({472, 556, 1228, 1954, 2140, 2602, 3118, 3166, 4894, 5104, 5644, 5782} : Finset ℕ)
    · exact kill 79 (by norm_num) (by omega)
        (dvd_of_res_mod 79 6162 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq79)
    by_cases hq97 : n % 9312 ∈ ({70, 442, 2242, 5098, 6190, 9190} : Finset ℕ)
    · exact kill 97 (by norm_num) (by omega)
        (dvd_of_res_mod 97 9312 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq97)
    by_cases hq109 : n % 11772 ∈ ({742, 4498, 6286, 6310, 9490, 10102, 11590} : Finset ℕ)
    · exact kill 109 (by norm_num) (by omega)
        (dvd_of_res_mod 109 11772 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) hq109)
    exact h2 n hn h12 (not_mem_subset h11 (by decide)) (fun hm => h13 (by simp [hm])) (not_mem_subset h17 (by decide)) (not_mem_subset h19 (by decide)) (not_mem_subset h23 (by decide)) (not_mem_subset h29 (by decide)) (not_mem_subset h31 (by decide)) (not_mem_subset h37 (by decide)) (not_mem_subset h41 (by decide)) (not_mem_subset h43 (by decide)) (not_mem_subset h47 (by decide)) hord h2ord hnp hq53 hq59 hq61 hq67 hq73 hq79 hq97 hq109 hX

end OMA.R_mse_3897185_R1_H2_R1_H1_R1
