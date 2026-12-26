import OMAReductions.R_oeis_a162657_R3_H2_R1

/-
Proof of `oeis-a162657.R3.H2.R1.H1`: for every `1 ≤ n ≤ 300` with `¬ Nat.Coprime (sigma 1 n) n`
and a prime factor `q` of multiplicity 1 (`n = N * q`, `¬ q ∣ N`), there exist `k, u > 0` with
`sigma 1 (n * k) = k * u` and `Nat.Coprime u n`.
Method: An explicit 301-entry table supplies `(k, u, facs)` for every `1 ≤ n ≤ 300` having a
multiplicity-1 prime factor (`k = 1` when `gcd(σ(n), n) = 1`; `k ≤ 3168` for 162/163 remaining
cases; `k = 6115200, u = 949` for `n = 210`). Certified multiplicative `sigma 1 (prodFacs facs) =
sigmaFacs facs` and structural `gcdAux` verify all entries via `decide +kernel`.
-/

namespace OeisA162657R3H2R1H1Proof

open ArithmeticFunction

private def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f + 1, a, b => if b == 0 then a else gcdAux f b (a % b)

private theorem gcdAux_eq_gcd :
    ∀ (k a b : ℕ), b < 2 ^ k → gcdAux (2 * k + 1) a b = Nat.gcd a b := by
  intro k
  induction k with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0; simp [gcdAux]
  | succ k ih =>
    intro a b hb
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [heq]
    unfold gcdAux
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb_ne : (b == 0) = false := beq_false_of_ne hb0
      simp only [hb_ne, Bool.false_eq_true, ↓reduceIte]
      unfold gcdAux
      by_cases hr0 : a % b = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        rw [Nat.gcd_comm, Nat.gcd_rec, hr0, Nat.gcd_zero_left]
      · have hr_ne : (a % b == 0) = false := beq_false_of_ne hr0
        simp only [hr_ne, Bool.false_eq_true, ↓reduceIte]
        have hlt : b % (a % b) < 2 ^ k := by
          set r := a % b
          have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have hrb : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
          have h2k : b < 2 * 2 ^ k := by rw [pow_succ'] at hb; exact hb
          by_cases h2 : 2 * r ≤ b
          · have h1 : b % r < r := Nat.mod_lt b hrpos
            omega
          · have hdiv : b / r = 1 := by apply Nat.div_eq_of_lt_le <;> omega
            have hrem : b % r = b - r := by
              have h := Nat.div_add_mod b r; rw [hdiv, mul_one] at h; omega
            omega
        rw [ih (a % b) (b % (a % b)) hlt]
        have h1 : Nat.gcd (a % b) (b % (a % b)) = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
        have h2 : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [h1, h2]

private def hasDivSmall (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivSmall n (d + 1) f

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && !hasDivSmall n 2 20

private theorem hasDivSmall_false_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d, 2 ≤ d → hasDivSmall p d fuel = false := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    unfold hasDivSmall
    by_cases hgt : d * d > p
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hndvd : ¬ d ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · rw [hself] at hgt
          have : p * p > p := by nlinarith [hp.two_le]
          exact hgt this
      have hrem : (p % d == 0) = false := by
        simp [Nat.dvd_iff_mod_eq_zero.mpr.mt hndvd]
      simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega)

private theorem hasDivSmall_true_of_not_prime {n : ℕ} (hn2 : 2 ≤ n) (hnlt : n < 400)
    (hnp : ¬ n.Prime) : hasDivSmall n 2 20 = true := by
  have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmsq : n.minFac * n.minFac ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : n.minFac < 20 := by nlinarith
  have hm_ge : 2 ≤ n.minFac := hmf.two_le
  suffices ∀ fuel d, 2 ≤ d → d ≤ n.minFac → n.minFac < d + fuel →
      hasDivSmall n d fuel = true from this 20 2 (by decide) hm_ge (by omega)
  intro fuel
  induction fuel with
  | zero => intro d _ _ h; omega
  | succ f ih =>
    intro d hd hle hlt
    unfold hasDivSmall
    have hnotgt : ¬ d * d > n := by nlinarith
    simp only [hnotgt, ↓reduceIte]
    by_cases hdiv : n % d == 0
    · simp [hdiv]
    · simp only [hdiv, Bool.false_eq_true, ↓reduceIte]
      have hdne : d ≠ n.minFac := by
        intro heq
        subst heq
        have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmdvd
        simp [h0] at hdiv
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem isPrimeFast_iff {n : ℕ} (hnlt : n < 400) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hn2, hnd⟩
    by_contra hnp
    have ht := hasDivSmall_true_of_not_prime hn2 hnlt hnp
    rw [hnd] at ht
    simp at ht
  · intro hp
    exact ⟨hp.two_le, hasDivSmall_false_of_prime hp 20 2 (by decide)⟩

private def prodFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => pe.1 ^ pe.2 * prodFacs rest

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => p ^ (e + 1) + sigmaPow p e

private def sigmaFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => sigmaPow pe.1 pe.2 * sigmaFacs rest

private def checkFacsGt (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | pe :: rest =>
    decide (lo < pe.1) && decide (pe.1 < 400) && isPrimeFast pe.1 &&
    checkFacsGt pe.1 rest

private theorem sigma_prime_pow_eq {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, sigma 1 (p ^ e) = sigmaPow p e := by
  intro e
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPow]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, sigmaPow, add_comm]

private theorem checkFacsGt_coprime {p : ℕ} (hp : p.Prime) :
    ∀ (l : List (ℕ × ℕ)) (lo : ℕ), p ≤ lo → checkFacsGt lo l = true →
      Nat.Coprime p (prodFacs l) := by
  intro l
  induction l with
  | nil => intro _ _ _; simp [prodFacs]
  | cons pe rest ih =>
    intro lo hle hchk
    unfold checkFacsGt at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hlo, hbd⟩, hpb⟩, hrest⟩ := hchk
    have hq : pe.1.Prime := (isPrimeFast_iff hbd).mp hpb
    have hne : p ≠ pe.1 := by omega
    have hcop1 : Nat.Coprime p (pe.1 ^ pe.2) :=
      ((Nat.coprime_primes hp hq).mpr hne).pow_right pe.2
    have hcop2 : Nat.Coprime p (prodFacs rest) := ih pe.1 (by omega) hrest
    exact hcop1.mul_right hcop2

private theorem sigma_prodFacs_eq :
    ∀ (l : List (ℕ × ℕ)) (lo : ℕ), checkFacsGt lo l = true →
      sigma 1 (prodFacs l) = sigmaFacs l := by
  intro l
  induction l with
  | nil => intro _ _; simp [prodFacs, sigmaFacs]
  | cons pe rest ih =>
    intro lo hchk
    unfold checkFacsGt at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨_, hbd⟩, hpb⟩, hrest⟩ := hchk
    have hp : pe.1.Prime := (isPrimeFast_iff hbd).mp hpb
    have hcop : Nat.Coprime (pe.1 ^ pe.2) (prodFacs rest) :=
      (checkFacsGt_coprime hp rest pe.1 (le_refl _) hrest).pow_left pe.2
    simp only [prodFacs, sigmaFacs]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime_pow_eq hp pe.2, ih pe.1 hrest]

private def hasSimplePrime (n : ℕ) : Bool :=
  (List.range 301).any fun p =>
    isPrimeFast p && (n % p == 0) && (n % (p * p) != 0)

private theorem hasSimplePrime_of_factor {n N q : ℕ} (hn300 : n ≤ 300) (hq : q.Prime)
    (hnd : ¬ q ∣ N) (heq : n = N * q) : hasSimplePrime n = true := by
  unfold hasSimplePrime
  rw [List.any_eq_true]
  have hqle : q ≤ 300 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp at heq; subst heq; exact absurd (dvd_zero q) hnd
    · have : q ≤ N * q := Nat.le_mul_of_pos_left q hN0
      omega
  refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
  have hqp : isPrimeFast q = true := (isPrimeFast_iff (by omega)).mpr hq
  have hdvd : n % q = 0 := by rw [heq]; exact Nat.mul_mod_left N q
  have hnd2 : ¬ q * q ∣ n := by
    intro h
    obtain ⟨t, ht⟩ := h
    rw [heq] at ht
    have hN : N = q * t := by
      have h1 : N * q = (q * t) * q := by linarith
      exact Nat.eq_of_mul_eq_mul_right hq.pos h1
    exact hnd ⟨t, hN⟩
  have hmod2 : n % (q * q) ≠ 0 := Nat.dvd_iff_mod_eq_zero.mpr.mt hnd2
  simp [hqp, hdvd, hmod2]

private def witnessTable : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
  (0, 0, []),
  (0, 0, []),
  (1, 3, [(2, 1)]),
  (1, 4, [(3, 1)]),
  (0, 0, []),
  (1, 6, [(5, 1)]),
  (3, 13, [(2, 1), (3, 2)]),
  (1, 8, [(7, 1)]),
  (0, 0, []),
  (0, 0, []),
  (2, 21, [(2, 2), (5, 1)]),
  (1, 12, [(11, 1)]),
  (4, 31, [(2, 4), (3, 1)]),
  (1, 14, [(13, 1)]),
  (8, 31, [(2, 4), (7, 1)]),
  (3, 26, [(3, 2), (5, 1)]),
  (0, 0, []),
  (1, 18, [(17, 1)]),
  (26, 49, [(2, 2), (3, 2), (13, 1)]),
  (1, 20, [(19, 1)]),
  (24, 63, [(2, 5), (3, 1), (5, 1)]),
  (1, 32, [(3, 1), (7, 1)]),
  (4, 45, [(2, 3), (11, 1)]),
  (1, 24, [(23, 1)]),
  (3, 65, [(2, 3), (3, 2)]),
  (0, 0, []),
  (2, 49, [(2, 2), (13, 1)]),
  (0, 0, []),
  (7, 57, [(2, 2), (7, 2)]),
  (1, 30, [(29, 1)]),
  (6, 91, [(2, 2), (3, 2), (5, 1)]),
  (1, 32, [(31, 1)]),
  (0, 0, []),
  (3, 52, [(3, 2), (11, 1)]),
  (2, 63, [(2, 2), (17, 1)]),
  (1, 48, [(5, 1), (7, 1)]),
  (0, 0, []),
  (1, 38, [(37, 1)]),
  (4, 75, [(2, 3), (19, 1)]),
  (1, 56, [(3, 1), (13, 1)]),
  (2, 93, [(2, 4), (5, 1)]),
  (1, 42, [(41, 1)]),
  (32, 127, [(2, 6), (3, 1), (7, 1)]),
  (1, 44, [(43, 1)]),
  (4, 93, [(2, 4), (11, 1)]),
  (18, 121, [(2, 1), (3, 4), (5, 1)]),
  (8, 93, [(2, 4), (23, 1)]),
  (1, 48, [(47, 1)]),
  (4, 127, [(2, 6), (3, 1)]),
  (0, 0, []),
  (1, 93, [(2, 1), (5, 2)]),
  (9, 80, [(3, 3), (17, 1)]),
  (2, 105, [(2, 3), (13, 1)]),
  (1, 54, [(53, 1)]),
  (3, 121, [(2, 1), (3, 4)]),
  (1, 72, [(5, 1), (11, 1)]),
  (8, 127, [(2, 6), (7, 1)]),
  (1, 80, [(3, 1), (19, 1)]),
  (2, 105, [(2, 2), (29, 1)]),
  (1, 60, [(59, 1)]),
  (156, 217, [(2, 4), (3, 2), (5, 1), (13, 1)]),
  (1, 62, [(61, 1)]),
  (32, 127, [(2, 6), (31, 1)]),
  (1, 104, [(3, 2), (7, 1)]),
  (0, 0, []),
  (1, 84, [(5, 1), (13, 1)]),
  (312, 217, [(2, 4), (3, 2), (11, 1), (13, 1)]),
  (1, 68, [(67, 1)]),
  (2, 135, [(2, 3), (17, 1)]),
  (3, 104, [(3, 2), (23, 1)]),
  (14, 171, [(2, 2), (5, 1), (7, 2)]),
  (1, 72, [(71, 1)]),
  (0, 0, []),
  (1, 74, [(73, 1)]),
  (2, 133, [(2, 2), (37, 1)]),
  (1, 124, [(3, 1), (5, 2)]),
  (4, 155, [(2, 4), (19, 1)]),
  (1, 96, [(7, 1), (11, 1)]),
  (8, 217, [(2, 4), (3, 1), (13, 1)]),
  (1, 80, [(79, 1)]),
  (2, 189, [(2, 5), (5, 1)]),
  (0, 0, []),
  (2, 147, [(2, 2), (41, 1)]),
  (1, 84, [(83, 1)]),
  (21, 247, [(2, 2), (3, 2), (7, 2)]),
  (1, 108, [(5, 1), (17, 1)]),
  (4, 165, [(2, 3), (43, 1)]),
  (3, 130, [(3, 2), (29, 1)]),
  (4, 189, [(2, 5), (11, 1)]),
  (1, 90, [(89, 1)]),
  (792, 341, [(2, 4), (3, 4), (5, 1), (11, 1)]),
  (7, 114, [(7, 2), (13, 1)]),
  (8, 189, [(2, 5), (23, 1)]),
  (1, 128, [(3, 1), (31, 1)]),
  (16, 189, [(2, 5), (47, 1)]),
  (5, 124, [(5, 2), (19, 1)]),
  (584, 259, [(2, 8), (3, 1), (73, 1)]),
  (1, 98, [(97, 1)]),
  (1, 171, [(2, 1), (7, 2)]),
  (3, 160, [(3, 3), (11, 1)]),
  (0, 0, []),
  (1, 102, [(101, 1)]),
  (2376, 341, [(2, 4), (3, 4), (11, 1), (17, 1)]),
  (1, 104, [(103, 1)]),
  (2, 217, [(2, 4), (13, 1)]),
  (3, 208, [(3, 2), (5, 1), (7, 1)]),
  (2, 189, [(2, 2), (53, 1)]),
  (1, 108, [(107, 1)]),
  (0, 0, []),
  (1, 110, [(109, 1)]),
  (8, 279, [(2, 4), (5, 1), (11, 1)]),
  (1, 152, [(3, 1), (37, 1)]),
  (8, 255, [(2, 7), (7, 1)]),
  (1, 114, [(113, 1)]),
  (12, 325, [(2, 3), (3, 2), (19, 1)]),
  (1, 144, [(5, 1), (23, 1)]),
  (2, 225, [(2, 3), (29, 1)]),
  (6, 280, [(2, 1), (3, 3), (13, 1)]),
  (4, 225, [(2, 3), (59, 1)]),
  (1, 144, [(7, 1), (17, 1)]),
  (6, 403, [(2, 4), (3, 2), (5, 1)]),
  (0, 0, []),
  (2, 217, [(2, 2), (61, 1)]),
  (3, 182, [(3, 2), (41, 1)]),
  (32, 255, [(2, 7), (31, 1)]),
  (0, 0, []),
  (8, 403, [(2, 4), (3, 2), (7, 1)]),
  (1, 128, [(127, 1)]),
  (0, 0, []),
  (1, 176, [(3, 1), (43, 1)]),
  (48, 441, [(2, 5), (3, 1), (5, 1), (13, 1)]),
  (1, 132, [(131, 1)]),
  (12, 403, [(2, 4), (3, 2), (11, 1)]),
  (1, 160, [(7, 1), (19, 1)]),
  (4, 255, [(2, 3), (67, 1)]),
  (3, 242, [(3, 4), (5, 1)]),
  (2, 279, [(2, 4), (17, 1)]),
  (1, 138, [(137, 1)]),
  (24, 403, [(2, 4), (3, 2), (23, 1)]),
  (1, 140, [(139, 1)]),
  (16, 381, [(2, 6), (5, 1), (7, 1)]),
  (3, 208, [(3, 2), (47, 1)]),
  (8, 279, [(2, 4), (71, 1)]),
  (1, 168, [(11, 1), (13, 1)]),
  (0, 0, []),
  (5, 186, [(5, 2), (29, 1)]),
  (2, 259, [(2, 2), (73, 1)]),
  (3, 247, [(3, 2), (7, 2)]),
  (2, 285, [(2, 3), (37, 1)]),
  (1, 150, [(149, 1)]),
  (3, 403, [(2, 1), (3, 2), (5, 2)]),
  (1, 152, [(151, 1)]),
  (4, 315, [(2, 5), (19, 1)]),
  (9, 242, [(3, 4), (17, 1)]),
  (32, 381, [(2, 6), (7, 1), (11, 1)]),
  (1, 192, [(5, 1), (31, 1)]),
  (39, 427, [(2, 2), (3, 2), (13, 2)]),
  (1, 158, [(157, 1)]),
  (16, 315, [(2, 5), (79, 1)]),
  (27, 242, [(3, 4), (53, 1)]),
  (2, 381, [(2, 6), (5, 1)]),
  (1, 192, [(7, 1), (23, 1)]),
  (12, 455, [(2, 3), (3, 5)]),
  (1, 164, [(163, 1)]),
  (2, 315, [(2, 3), (41, 1)]),
  (90, 496, [(2, 1), (3, 3), (5, 2), (11, 1)]),
  (4, 315, [(2, 3), (83, 1)]),
  (1, 168, [(167, 1)]),
  (546, 589, [(2, 4), (3, 2), (7, 2), (13, 1)]),
  (0, 0, []),
  (48, 567, [(2, 5), (3, 1), (5, 1), (17, 1)]),
  (1, 260, [(3, 2), (19, 1)]),
  (4, 341, [(2, 4), (43, 1)]),
  (1, 174, [(173, 1)]),
  (6, 455, [(2, 2), (3, 2), (29, 1)]),
  (1, 248, [(5, 2), (7, 1)]),
  (4, 381, [(2, 6), (11, 1)]),
  (3, 260, [(3, 2), (59, 1)]),
  (2, 315, [(2, 2), (89, 1)]),
  (1, 180, [(179, 1)]),
  (216, 637, [(2, 5), (3, 5), (5, 1)]),
  (1, 182, [(181, 1)]),
  (140, 513, [(2, 3), (5, 1), (7, 2), (13, 1)]),
  (1, 248, [(3, 1), (61, 1)]),
  (8, 381, [(2, 6), (23, 1)]),
  (1, 228, [(5, 1), (37, 1)]),
  (128, 511, [(2, 8), (3, 1), (31, 1)]),
  (1, 216, [(11, 1), (17, 1)]),
  (16, 381, [(2, 6), (47, 1)]),
  (1, 320, [(3, 3), (7, 1)]),
  (240, 651, [(2, 5), (3, 1), (5, 2), (19, 1)]),
  (1, 192, [(191, 1)]),
  (4, 511, [(2, 8), (3, 1)]),
  (1, 194, [(193, 1)]),
  (2, 343, [(2, 2), (97, 1)]),
  (594, 616, [(2, 1), (3, 4), (5, 1), (11, 1), (13, 1)]),
  (0, 0, []),
  (1, 198, [(197, 1)]),
  (96, 635, [(2, 6), (3, 3), (11, 1)]),
  (1, 200, [(199, 1)]),
  (0, 0, []),
  (1, 272, [(3, 1), (67, 1)]),
  (2, 357, [(2, 2), (101, 1)]),
  (1, 240, [(7, 1), (29, 1)]),
  (54, 605, [(2, 3), (3, 4), (17, 1)]),
  (1, 252, [(5, 1), (41, 1)]),
  (8, 403, [(2, 4), (103, 1)]),
  (3, 320, [(3, 3), (23, 1)]),
  (2, 441, [(2, 5), (13, 1)]),
  (1, 240, [(11, 1), (19, 1)]),
  (6115200, 949, [(2, 8), (3, 2), (5, 3), (7, 3), (13, 1)]),
  (1, 212, [(211, 1)]),
  (2, 405, [(2, 3), (53, 1)]),
  (9, 320, [(3, 3), (71, 1)]),
  (4, 405, [(2, 3), (107, 1)]),
  (1, 264, [(5, 1), (43, 1)]),
  (0, 0, []),
  (1, 256, [(7, 1), (31, 1)]),
  (2, 385, [(2, 2), (109, 1)]),
  (1, 296, [(3, 1), (73, 1)]),
  (8, 567, [(2, 5), (5, 1), (11, 1)]),
  (1, 252, [(13, 1), (17, 1)]),
  (8, 589, [(2, 4), (3, 1), (37, 1)]),
  (1, 224, [(223, 1)]),
  (7, 513, [(2, 5), (7, 2)]),
  (0, 0, []),
  (2, 399, [(2, 2), (113, 1)]),
  (1, 228, [(227, 1)]),
  (16, 635, [(2, 6), (3, 1), (19, 1)]),
  (1, 230, [(229, 1)]),
  (16, 567, [(2, 5), (5, 1), (23, 1)]),
  (3, 416, [(3, 2), (7, 1), (11, 1)]),
  (2, 465, [(2, 4), (29, 1)]),
  (1, 234, [(233, 1)]),
  (180, 847, [(2, 3), (3, 4), (5, 1), (13, 1)]),
  (1, 288, [(5, 1), (47, 1)]),
  (4, 465, [(2, 4), (59, 1)]),
  (1, 320, [(3, 1), (79, 1)]),
  (14, 513, [(2, 2), (7, 2), (17, 1)]),
  (1, 240, [(239, 1)]),
  (54, 847, [(2, 5), (3, 4), (5, 1)]),
  (1, 242, [(241, 1)]),
  (1, 399, [(2, 1), (11, 2)]),
  (0, 0, []),
  (2, 465, [(2, 3), (61, 1)]),
  (1, 342, [(5, 1), (7, 2)]),
  (6, 637, [(2, 2), (3, 2), (41, 1)]),
  (1, 280, [(13, 1), (19, 1)]),
  (32, 511, [(2, 8), (31, 1)]),
  (3, 364, [(3, 2), (83, 1)]),
  (48, 819, [(2, 5), (3, 1), (5, 3)]),
  (1, 252, [(251, 1)]),
  (3168, 935, [(2, 7), (3, 4), (7, 1), (11, 1)]),
  (1, 288, [(11, 1), (23, 1)]),
  (128, 511, [(2, 8), (127, 1)]),
  (27, 484, [(3, 4), (5, 1), (17, 1)]),
  (0, 0, []),
  (1, 258, [(257, 1)]),
  (12, 715, [(2, 3), (3, 2), (43, 1)]),
  (1, 304, [(7, 1), (37, 1)]),
  (4, 651, [(2, 4), (5, 1), (13, 1)]),
  (3, 400, [(3, 3), (29, 1)]),
  (4, 495, [(2, 3), (131, 1)]),
  (1, 264, [(263, 1)]),
  (312, 889, [(2, 6), (3, 2), (11, 1), (13, 1)]),
  (1, 324, [(5, 1), (53, 1)]),
  (32, 635, [(2, 6), (7, 1), (19, 1)]),
  (9, 400, [(3, 3), (89, 1)]),
  (4, 527, [(2, 4), (67, 1)]),
  (1, 270, [(269, 1)]),
  (6, 847, [(2, 2), (3, 4), (5, 1)]),
  (1, 272, [(271, 1)]),
  (2, 567, [(2, 5), (17, 1)]),
  (39, 488, [(3, 2), (7, 1), (13, 2)]),
  (2, 483, [(2, 2), (137, 1)]),
  (1, 372, [(5, 2), (11, 1)]),
  (216, 847, [(2, 5), (3, 4), (23, 1)]),
  (1, 278, [(277, 1)]),
  (4, 525, [(2, 3), (139, 1)]),
  (1, 416, [(3, 2), (31, 1)]),
  (192, 1023, [(2, 9), (3, 1), (5, 1), (7, 1)]),
  (1, 282, [(281, 1)]),
  (432, 847, [(2, 5), (3, 4), (47, 1)]),
  (1, 284, [(283, 1)]),
  (8, 567, [(2, 5), (71, 1)]),
  (5, 496, [(3, 1), (5, 2), (19, 1)]),
  (8, 651, [(2, 4), (11, 1), (13, 1)]),
  (7, 342, [(7, 2), (41, 1)]),
  (0, 0, []),
  (0, 0, []),
  (10, 651, [(2, 2), (5, 2), (29, 1)]),
  (1, 392, [(3, 1), (97, 1)]),
  (2, 555, [(2, 3), (73, 1)]),
  (1, 294, [(293, 1)]),
  (1188, 1045, [(2, 3), (3, 4), (7, 2), (11, 1)]),
  (5, 372, [(5, 2), (59, 1)]),
  (2, 589, [(2, 4), (37, 1)]),
  (18, 728, [(2, 1), (3, 5), (11, 1)]),
  (2, 525, [(2, 2), (149, 1)]),
  (1, 336, [(13, 1), (23, 1)]),
  (4, 961, [(2, 4), (3, 1), (5, 2)])
  ]

private def checkTable : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | n, (k, u, facs) :: rest =>
    let ok :=
      if n == 0 || !hasSimplePrime n then true
      else
        decide (0 < k) &&
        checkFacsGt 0 facs &&
        (prodFacs facs == n * k) &&
        (sigmaFacs facs == k * u) &&
        (gcdAux 19 u n == 1)
    ok && checkTable (n + 1) rest

private theorem checkTable_true : checkTable 0 witnessTable = true := by
  decide +kernel

private theorem checkTable_sound :
    ∀ (l : List (ℕ × ℕ × List (ℕ × ℕ))) (m : ℕ),
      checkTable m l = true →
      ∀ j, j < l.length →
        0 < m + j → m + j ≤ 300 → hasSimplePrime (m + j) = true →
        let ent := l.getD j (0, 0, [])
        0 < ent.1 ∧ sigma 1 ((m + j) * ent.1) = ent.1 * ent.2.1 ∧ Nat.Coprime ent.2.1 (m + j) := by
  intro l
  induction l with
  | nil => intro _ _ j hj; simp at hj
  | cons ent rest ih =>
    intro m hchk j hj
    rcases ent with ⟨k, u, facs⟩
    unfold checkTable at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrest⟩ := hchk
    cases j with
    | zero =>
      intro hn0 hn300 hsp
      have hne0 : (m == 0) = false := beq_false_of_ne (by omega)
      have hsp' : hasSimplePrime m = true := by simpa using hsp
      simp only [hne0, hsp', Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hk0, hfacs⟩, hprod⟩, hsig⟩, hgcd⟩ := hok
      have hsig_eq : sigma 1 (m * k) = k * u := by
        rw [← hprod, sigma_prodFacs_eq facs 0 hfacs, hsig]
      have hcop : Nat.Coprime u m := by
        have h1 := gcdAux_eq_gcd 9 u m (by omega)
        rw [h1] at hgcd
        exact hgcd
      simpa using ⟨hk0, hsig_eq, hcop⟩
    | succ j' =>
      intro hn0 hn300 hsp
      have hres := ih (m + 1) hrest j' (by simp only [List.length_cons] at hj; omega)
        (by omega) (by omega) (by simpa [show m + 1 + j' = m + (j' + 1) by omega] using hsp)
      simpa [show m + 1 + j' = m + (j' + 1) by omega] using hres

end OeisA162657R3H2R1H1Proof

theorem OMA.solution : OMA.R_oeis_a162657_R3_H2_R1.H1 := by
  intro n hn0 hn300 _ hfac _
  obtain ⟨N, q, hq, hnd, heq⟩ := hfac
  have hsp : OeisA162657R3H2R1H1Proof.hasSimplePrime n = true :=
    OeisA162657R3H2R1H1Proof.hasSimplePrime_of_factor hn300 hq hnd heq
  have hlen : OeisA162657R3H2R1H1Proof.witnessTable.length = 301 := by decide +kernel
  have h := OeisA162657R3H2R1H1Proof.checkTable_sound
    OeisA162657R3H2R1H1Proof.witnessTable 0 OeisA162657R3H2R1H1Proof.checkTable_true
    n (by omega) (by omega) (by omega) (by simpa using hsp)
  set ent := OeisA162657R3H2R1H1Proof.witnessTable.getD n (0, 0, [])
  exact ⟨ent.1, ent.2.1, h.1, by simpa using h.2.1, by simpa using h.2.2⟩
