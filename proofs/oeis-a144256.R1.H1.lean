import OMAReductions.R_oeis_a144256_R1
import Mathlib

-- Step oeis-a144256.R1.H1: small bases 2 ≤ n < 16 for all k ≥ log 127 / log 16
-- Credit: @longvvy

/-!
Proof of `OMA.R_oeis_a144256_R1.H1`:

For each fixed base `n ∈ {2, ..., 15}`:
1. For large exponents `k ≥ K_n`, where `2 * n ^ K_n ≤ (n + 1) ^ K_n`, Bertrand's postulate
   (`Nat.exists_prime_lt_and_le_two_mul`) applied to `m = ⌊n^k⌋₊` yields a prime `p` with
   `n^k < m + 1 ≤ p ≤ 2 * m ≤ 2 * n^k ≤ (n + 1)^k`.
2. For `log 127 / log 16 ≤ k ≤ K_n`, we exhibit a finite increasing ladder of primes
   `p_0 < p_1 < ... < p_r` with `n^(log 127 / log 16) ≤ p_0 ≤ (n + 1)^(log 127 / log 16)`,
   `n^K_n ≤ p_r`, and consecutive overlaps `p_{i+1}^a ≤ p_i^b` for a fixed pair `(a, b)`
   satisfying `n^b ≤ (n + 1)^a`. Large primes in each ladder are Proth primes
   `q = k * 2^e + 1` (`0 < k < 2^e`) certified by a single modular exponentiation witness
   `w^(k * 2^(e-1)) ≡ q - 1 (mod q)`, and small primes are certified by trial division.
   All ladder checks are verified inside the Lean kernel with structurally recursive
   binary exponentiation.
-/

namespace OMA.P_oeis_a144256_R1_H1

private def fastPowAux (fuel a e acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then acc * a else acc
      fastPowAux fuel' (a * a) (e / 2) acc'

private lemma pow_eq_odd_even (a e : ℕ) :
    a ^ e = (if e % 2 = 1 then a else 1) * (a * a) ^ (e / 2) := by
  have he : e = e % 2 + 2 * (e / 2) := (Nat.mod_add_div e 2).symm
  have h1 : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
    rw [← sq, ← pow_mul]
  rw [h1]
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · simp only [h, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, one_mul]
    conv_lhs => rw [he, h, zero_add]
  · simp only [h, ↓reduceIte]
    conv_lhs => rw [he, h, pow_add, pow_one]

private lemma fastPowAux_eq : ∀ fuel a e acc, e < 2 ^ fuel →
    fastPowAux fuel a e acc = acc * a ^ e
  | 0, a, e, acc, he => by
    have : e = 0 := by omega
    subst this
    simp [fastPowAux]
  | fuel' + 1, a, e, acc, he => by
    unfold fastPowAux
    by_cases h0 : e = 0
    · subst h0
      simp
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel' := by
        rw [pow_succ] at he
        omega
      rw [fastPowAux_eq fuel' (a * a) (e / 2) _ hdiv]
      rcases Nat.mod_two_eq_zero_or_one e with hm | hm
      · simp only [hm, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
        rw [pow_eq_odd_even a e, hm]
        simp
      · simp only [hm, ↓reduceIte]
        rw [pow_eq_odd_even a e, hm]
        simp [mul_assoc]

private def modPowAux (fuel a e m acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc % m
  | fuel' + 1 =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * a) % m else acc
      modPowAux fuel' ((a * a) % m) (e / 2) m acc'

private lemma modPowAux_eq : ∀ fuel a e m acc, e < 2 ^ fuel →
    modPowAux fuel a e m acc = (acc * a ^ e) % m
  | 0, a, e, m, acc, he => by
    have : e = 0 := by omega
    subst this
    simp [modPowAux]
  | fuel' + 1, a, e, m, acc, he => by
    unfold modPowAux
    by_cases h0 : e = 0
    · subst h0
      simp
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel' := by
        rw [pow_succ] at he
        omega
      rw [modPowAux_eq fuel' ((a * a) % m) (e / 2) m _ hdiv]
      rcases Nat.mod_two_eq_zero_or_one e with hm | hm
      · simp only [hm, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
        rw [pow_eq_odd_even a e, hm]
        simp only [show (0 : ℕ) ≠ 1 by omega, ↓reduceIte, one_mul]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      · simp only [hm, ↓reduceIte]
        rw [pow_eq_odd_even a e, hm]
        simp only [↓reduceIte]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod,
            ← Nat.mul_mod, mul_assoc]

private def noDivAux (fuel p d : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivAux fuel' p (d + 1)

private lemma noDivAux_sound : ∀ fuel p d, noDivAux fuel p d = true →
    ∀ c, d ≤ c → c * c ≤ p → ¬ c ∣ p
  | 0, _, _, h, _, _, _ => by simp [noDivAux] at h
  | fuel' + 1, p, d, h, c, hdc, hcp => by
    unfold noDivAux at h
    split_ifs at h with hlt hmod
    · have : d * d ≤ c * c := Nat.mul_le_mul hdc hdc
      omega
    · rcases eq_or_lt_of_le hdc with rfl | hgt
      · intro hdvd
        have : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at hmod
      · exact noDivAux_sound fuel' p (d + 1) h c (by omega) hcp

private def isPrimeSmall (p : ℕ) : Bool :=
  (2 ≤ p) && noDivAux 100 p 2

private lemma prime_of_isPrimeSmall {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp2, hnd⟩ := h
  by_contra hnp
  have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  exact noDivAux_sound 100 p 2 hnd p.minFac hm_prime.two_le (by simpa [sq] using hm_sq) hm_dvd

private lemma two_pow_dvd_of_dvd_mul_pow {d k e : ℕ} (hk : 0 < k) (he : 1 ≤ e)
    (hd : d ∣ k * 2 ^ e) (hnd : ¬ d ∣ k * 2 ^ (e - 1)) : 2 ^ e ∣ d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
    have hpos : 0 < k * 2 ^ e := Nat.mul_pos hk (by positivity)
    omega
  have hk0 : k ≠ 0 := by omega
  have h1 : k * 2 ^ e ≠ 0 := by positivity
  have h2 : k * 2 ^ (e - 1) ≠ 0 := by positivity
  have hle1 : d.factorization ≤ (k * 2 ^ e).factorization :=
    (Nat.factorization_le_iff_dvd hd0 h1).mpr hd
  have hnotle : ¬ d.factorization ≤ (k * 2 ^ (e - 1)).factorization := by
    intro hle
    exact hnd ((Nat.factorization_le_iff_dvd hd0 h2).mp hle)
  have hf2_gt : (k * 2 ^ (e - 1)).factorization 2 < d.factorization 2 := by
    by_contra hcon
    push Not at hcon
    apply hnotle
    intro p
    by_cases hp2 : p = 2
    · subst hp2; exact hcon
    · have := hle1 p
      rw [Nat.factorization_mul hk0 (by positivity), Nat.factorization_pow] at this
      rw [Nat.factorization_mul hk0 (by positivity), Nat.factorization_pow]
      have h0 : (Nat.factorization 2) p = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two]
        simp [hp2]
      simpa [h0] using this
  have hf2_e : (k * 2 ^ (e - 1)).factorization 2 = k.factorization 2 + (e - 1) := by
    rw [Nat.factorization_mul hk0 (by positivity), Nat.factorization_pow]
    simp [Nat.Prime.factorization Nat.prime_two]
  have he_le : e ≤ d.factorization 2 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr he_le

private lemma proth_prime {k e a : ℕ} (hk : 0 < k) (hke : k < 2 ^ e) (he : 1 ≤ e)
    (hpow : a ^ (k * 2 ^ (e - 1)) % (k * 2 ^ e + 1) = k * 2 ^ e) :
    (k * 2 ^ e + 1).Prime := by
  set q := k * 2 ^ e + 1 with hq_def
  set m := k * 2 ^ (e - 1) with hm_def
  have hq_eq : k * 2 ^ e = 2 * m := by
    rw [hm_def]
    have h2 : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = 1 + (e - 1) by omega, pow_add, pow_one]
    rw [h2]; ring
  have hq3 : 3 ≤ q := by
    have : 2 ≤ 2 ^ e := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) he
      simpa using this
    nlinarith
  have hq_odd : q % 2 = 1 := by omega
  by_contra hnp
  set r := q.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ q := Nat.minFac_dvd q
  have hr_ne2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hr_dvd
    have : 2 ∣ q := hr_dvd
    omega
  have hr_ge3 : 3 ≤ r := by
    have := hr_prime.two_le
    omega
  have : Fact r.Prime := ⟨hr_prime⟩
  have hdvd_succ : q ∣ a ^ m + 1 := by
    have hdiv := Nat.div_add_mod (a ^ m) q
    rw [hpow] at hdiv
    refine ⟨a ^ m / q + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  have hrdvd_succ : r ∣ a ^ m + 1 := dvd_trans hr_dvd hdvd_succ
  set x : ZMod r := (a : ZMod r)
  have hxm : x ^ m = -1 := by
    have h0 : ((a ^ m + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrdvd_succ
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx_eq1 : x ^ (k * 2 ^ e) = 1 := by
    rw [hq_eq, mul_comm, pow_mul, hxm]
    norm_num
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by positivity)] at hx_eq1
    exact zero_ne_one hx_eq1
  have hx_ne1 : x ^ m ≠ 1 := by
    rw [hxm]
    intro h
    have h2 : (2 : ZMod r) = 0 := by
      have : (1 : ZMod r) + 1 = 0 := by
        calc (1 : ZMod r) + 1 = (-1 : ZMod r) + 1 := congrArg (· + 1) h.symm
          _ = 0 := neg_add_cancel 1
      norm_num at this
      exact this
    have : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2)
    have : r ≤ 2 := Nat.le_of_dvd (by omega) this
    omega
  have hd1 : orderOf x ∣ k * 2 ^ e := orderOf_dvd_of_pow_eq_one hx_eq1
  have hnd1 : ¬ orderOf x ∣ m := fun hd =>
    hx_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have h2e_dvd_ord : 2 ^ e ∣ orderOf x :=
    two_pow_dvd_of_dvd_mul_pow hk he hd1 hnd1
  have hfermat : x ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne0
  have hord_dvd_r : orderOf x ∣ r - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have h2e_dvd_r : 2 ^ e ∣ r - 1 := dvd_trans h2e_dvd_ord hord_dvd_r
  have h2e_lt_r : 2 ^ e < r := by
    have : 2 ^ e ≤ r - 1 := Nat.le_of_dvd (by omega) h2e_dvd_r
    omega
  have hr_sq : r ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have h2e_sq : (2 ^ e) ^ 2 < r ^ 2 := Nat.pow_lt_pow_left h2e_lt_r (by omega)
  have hq_le : q ≤ (2 ^ e) ^ 2 := by
    have h1 : k ≤ 2 ^ e - 1 := by omega
    have h2 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
    calc q = k * 2 ^ e + 1 := rfl
      _ ≤ (2 ^ e - 1) * 2 ^ e + 1 := by gcongr
      _ = 2 ^ e * 2 ^ e - 2 ^ e + 1 := by rw [Nat.sub_mul, one_mul]
      _ ≤ 2 ^ e * 2 ^ e := by
        have : 2 ^ e ≤ 2 ^ e * 2 ^ e := Nat.le_mul_self (2 ^ e)
        omega
      _ = (2 ^ e) ^ 2 := by rw [sq]
  omega

private inductive Cert where
  | small
  | proth (k e wit : ℕ)

private structure Step where
  q : ℕ
  u : ℕ
  v : ℕ
  cert : Cert

private def checkCert (q : ℕ) : Cert → Bool
  | .small => isPrimeSmall q
  | .proth k e wit =>
    let p2 := fastPowAux 6 2 e 1
    let p2m := fastPowAux 6 2 (e - 1) 1
    (0 < k) && (1 ≤ e) && (e ≤ 24) && (k < p2) && (q == k * p2 + 1) &&
      (modPowAux 48 wit (k * p2m) q 1 == k * p2)

private lemma prime_of_checkCert {q : ℕ} {c : Cert} (h : checkCert q c = true) : q.Prime := by
  cases c with
  | small => exact prime_of_isPrimeSmall h
  | proth k e wit =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hk, he1⟩, he24⟩, hkp2⟩, hqeq⟩, hmp⟩ := h
    have he6 : e < 2 ^ 6 := by omega
    have hem6 : e - 1 < 2 ^ 6 := by omega
    rw [fastPowAux_eq 6 2 e 1 he6, one_mul] at hkp2 hqeq hmp
    rw [fastPowAux_eq 6 2 (e - 1) 1 hem6, one_mul] at hmp
    have hmul_lt : k * 2 ^ (e - 1) < 2 ^ 48 := by
      have h2e : 2 ^ e ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) he24
      have h2em : 2 ^ (e - 1) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by omega) (by omega)
      have hk_lt : k < 2 ^ 24 := lt_of_lt_of_le hkp2 h2e
      calc k * 2 ^ (e - 1) < 2 ^ 24 * 2 ^ 23 := by
            exact Nat.mul_lt_mul_of_lt_of_le hk_lt h2em (by positivity)
        _ = 2 ^ 47 := by rw [← pow_add]
        _ < 2 ^ 48 := by norm_num
    rw [modPowAux_eq 48 wit (k * 2 ^ (e - 1)) q 1 hmul_lt, one_mul, hqeq] at hmp
    rw [hqeq]
    exact proth_prime hk hkp2 he1 hmp

private def checkRatio (a b p q u v : ℕ) : Bool :=
  (0 < u) && (0 < v) && (v * q ≤ u * p) &&
    (fastPowAux 8 u a 1 ≤ fastPowAux 8 v a 1 * fastPowAux 8 p (b - a) 1)

private lemma pow_le_of_checkRatio {a b p q u v : ℕ}
    (ha : a < 2 ^ 8) (hba : b - a < 2 ^ 8) (hab : a ≤ b)
    (h : checkRatio a b p q u v = true) : q ^ a ≤ p ^ b := by
  simp only [checkRatio, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hv⟩, hvq⟩, hpow⟩ := h
  rw [fastPowAux_eq 8 u a 1 ha, fastPowAux_eq 8 v a 1 ha,
      fastPowAux_eq 8 p (b - a) 1 hba, one_mul, one_mul, one_mul] at hpow
  have hmul : v ^ a * q ^ a ≤ v ^ a * p ^ b := by
    calc v ^ a * q ^ a = (v * q) ^ a := by rw [← mul_pow]
      _ ≤ (u * p) ^ a := Nat.pow_le_pow_left hvq a
      _ = u ^ a * p ^ a := by rw [mul_pow]
      _ ≤ (v ^ a * p ^ (b - a)) * p ^ a := Nat.mul_le_mul_right _ hpow
      _ = v ^ a * (p ^ (b - a) * p ^ a) := by ring
      _ = v ^ a * p ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos hv a)

private def lastPrime (p : ℕ) : List Step → ℕ
  | [] => p
  | s :: rest => lastPrime s.q rest

private def checkChain (a b p : ℕ) : List Step → Bool
  | [] => true
  | s :: rest =>
    checkCert s.q s.cert && checkRatio a b p s.q s.u s.v && checkChain a b s.q rest

private lemma checkChain_append {a b p : ℕ} (s1 s2 : List Step)
    (h1 : checkChain a b p s1 = true)
    (h2 : checkChain a b (lastPrime p s1) s2 = true) :
    checkChain a b p (s1 ++ s2) = true := by
  induction s1 generalizing p with
  | nil => simpa [lastPrime] using h2
  | cons s rest ih =>
    simp only [checkChain, Bool.and_eq_true, List.cons_append] at h1 ⊢
    exact ⟨h1.1, ih h1.2 h2⟩

private lemma lastPrime_append {p : ℕ} (s1 s2 : List Step) :
    lastPrime p (s1 ++ s2) = lastPrime (lastPrime p s1) s2 := by
  induction s1 generalizing p with
  | nil => rfl
  | cons s rest ih => exact ih

private lemma ladder_cover {n a b : ℕ} (ha : 0 < a) (ha8 : a < 2 ^ 8)
    (hba8 : b - a < 2 ^ 8) (hab_le : a ≤ b) (hnab : n ^ b ≤ (n + 1) ^ a) :
    ∀ (p : ℕ) (steps : List Step),
      p.Prime → checkChain a b p steps = true →
      ∀ (k : ℝ), 0 ≤ k → (p : ℝ) ≤ ((n : ℝ) + 1) ^ k →
      (n : ℝ) ^ k ≤ (lastPrime p steps : ℝ) →
      ∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ k ≤ (q : ℝ) ∧ (q : ℝ) ≤ ((n : ℝ) + 1) ^ k
  | p, [], hp, _, k, _, hlo, hhi => ⟨p, hp, hhi, hlo⟩
  | p, s :: rest, hp, hch, k, hk0, hlo, hhi => by
    simp only [checkChain, Bool.and_eq_true] at hch
    obtain ⟨⟨hcert, hrat⟩, hrest⟩ := hch
    by_cases hk : (n : ℝ) ^ k ≤ (p : ℝ)
    · exact ⟨p, hp, hk, hlo⟩
    · push Not at hk
      have hq_prime : s.q.Prime := prime_of_checkCert hcert
      have hq_pow : s.q ^ a ≤ p ^ b := pow_le_of_checkRatio ha8 hba8 hab_le hrat
      have hq_pow_r : (s.q : ℝ) ^ a ≤ (p : ℝ) ^ b := by exact_mod_cast hq_pow
      have hnab_r : (n : ℝ) ^ b ≤ ((n : ℝ) + 1) ^ a := by exact_mod_cast hnab
      have hq_le : (s.q : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
        apply le_of_pow_le_pow_left₀ (by omega : a ≠ 0) (by positivity)
        calc (s.q : ℝ) ^ a ≤ (p : ℝ) ^ b := hq_pow_r
          _ ≤ ((n : ℝ) ^ k) ^ b := by
            exact pow_le_pow_left₀ (by positivity) (le_of_lt hk) b
          _ = ((n : ℝ) ^ k) ^ (b : ℝ) := (Real.rpow_natCast _ b).symm
          _ = (n : ℝ) ^ (k * (b : ℝ)) := (Real.rpow_mul (by positivity) k b).symm
          _ = (n : ℝ) ^ ((b : ℝ) * k) := by rw [mul_comm]
          _ = ((n : ℝ) ^ (b : ℝ)) ^ k := Real.rpow_mul (by positivity) b k
          _ = ((n : ℝ) ^ b) ^ k := by rw [Real.rpow_natCast]
          _ ≤ (((n : ℝ) + 1) ^ a) ^ k := Real.rpow_le_rpow (by positivity) hnab_r hk0
          _ = (((n : ℝ) + 1) ^ (a : ℝ)) ^ k := by rw [Real.rpow_natCast]
          _ = ((n : ℝ) + 1) ^ ((a : ℝ) * k) := (Real.rpow_mul (by positivity) a k).symm
          _ = ((n : ℝ) + 1) ^ (k * (a : ℝ)) := by rw [mul_comm]
          _ = (((n : ℝ) + 1) ^ k) ^ (a : ℝ) := Real.rpow_mul (by positivity) k a
          _ = (((n : ℝ) + 1) ^ k) ^ a := Real.rpow_natCast _ a
      exact ladder_cover ha ha8 hba8 hab_le hnab s.q rest hq_prime hrest k hk0 hq_le hhi

private lemma bertrand_case {n K : ℕ} (hn : 2 ≤ n) (hK : 1 ≤ K)
    (hpow : 2 * n ^ K ≤ (n + 1) ^ K) {k : ℝ} (hk : (K : ℝ) ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hk1 : (1 : ℝ) ≤ k := le_trans hK1 hk
  have hx_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ k := by
    calc (1 : ℝ) = (1 : ℝ) ^ k := by simp
      _ ≤ (n : ℝ) ^ k := Real.rpow_le_rpow (by positivity) hn1 (by linarith)
  set x : ℝ := (n : ℝ) ^ k
  set m : ℕ := ⌊x⌋₊
  have hm_pos : 1 ≤ m := (Nat.one_le_floor_iff x).mpr hx_ge1
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
  refine ⟨p, hp, ?_, ?_⟩
  · have h1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ p)
    linarith
  · have h1 : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp2m
    have h2 : (m : ℝ) ≤ x := Nat.floor_le (by positivity)
    have h3 : 2 * x ≤ ((n : ℝ) + 1) ^ k := by
      have hpow_r : (2 : ℝ) * (n : ℝ) ^ K ≤ ((n : ℝ) + 1) ^ K := by exact_mod_cast hpow
      have hdiv_K : (2 : ℝ) ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ K := by
        rw [div_pow, le_div_iff₀ (pow_pos hn_pos K)]
        exact hpow_r
      have hbase_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
        rw [one_le_div hn_pos]; linarith
      have hdiv_k : (2 : ℝ) ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ k := by
        calc (2 : ℝ) ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ K := hdiv_K
          _ = (((n : ℝ) + 1) / (n : ℝ)) ^ (K : ℝ) := (Real.rpow_natCast _ K).symm
          _ ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ k :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hk
      rw [Real.div_rpow (by positivity) (by positivity),
          le_div_iff₀ (Real.rpow_pos_of_pos hn_pos k)] at hdiv_k
      exact hdiv_k
    linarith

private lemma threshold_gt_one : (1 : ℝ) < Real.log 127 / Real.log 16 := by
  have h16 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  rw [one_lt_div h16]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma k0_le_div {u d : ℕ} (hd : 0 < d) (h : 127 ^ d ≤ 16 ^ u) :
    Real.log 127 / Real.log 16 ≤ (u : ℝ) / (d : ℝ) := by
  have h16 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  have hd_r : (0 : ℝ) < (d : ℝ) := by positivity
  rw [div_le_div_iff₀ h16 hd_r]
  have hlog : Real.log ((127 : ℝ) ^ d) ≤ Real.log ((16 : ℝ) ^ u) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  simpa [Real.log_pow, mul_comm] using hlog

private lemma div_le_k0 {u d : ℕ} (hd : 0 < d) (h : 16 ^ u ≤ 127 ^ d) :
    (u : ℝ) / (d : ℝ) ≤ Real.log 127 / Real.log 16 := by
  have h16 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  have hd_r : (0 : ℝ) < (d : ℝ) := by positivity
  rw [div_le_div_iff₀ hd_r h16]
  have hlog : Real.log ((16 : ℝ) ^ u) ≤ Real.log ((127 : ℝ) ^ d) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  simpa [Real.log_pow, mul_comm] using hlog

private lemma le_rpow_of_nat_pow_le {x y u d : ℕ} (hd : 0 < d) (h : x ^ d ≤ y ^ u) :
    (x : ℝ) ≤ (y : ℝ) ^ ((u : ℝ) / (d : ℝ)) := by
  apply le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity)
  have h1 : (x : ℝ) ^ d ≤ (y : ℝ) ^ u := by exact_mod_cast h
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  calc (x : ℝ) ^ d ≤ (y : ℝ) ^ u := h1
    _ = (y : ℝ) ^ (u : ℝ) := (Real.rpow_natCast _ u).symm
    _ = (y : ℝ) ^ ((u : ℝ) / (d : ℝ) * (d : ℝ)) := by rw [div_mul_cancel₀ _ hd_ne]
    _ = ((y : ℝ) ^ ((u : ℝ) / (d : ℝ))) ^ (d : ℝ) := Real.rpow_mul (by positivity) _ _
    _ = ((y : ℝ) ^ ((u : ℝ) / (d : ℝ))) ^ d := Real.rpow_natCast _ d

private lemma rpow_le_of_nat_pow_le {x y u d : ℕ} (hd : 0 < d) (h : x ^ u ≤ y ^ d) :
    (x : ℝ) ^ ((u : ℝ) / (d : ℝ)) ≤ (y : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity)
  have h1 : (x : ℝ) ^ u ≤ (y : ℝ) ^ d := by exact_mod_cast h
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  calc ((x : ℝ) ^ ((u : ℝ) / (d : ℝ))) ^ d
      = ((x : ℝ) ^ ((u : ℝ) / (d : ℝ))) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
    _ = (x : ℝ) ^ ((u : ℝ) / (d : ℝ) * (d : ℝ)) := (Real.rpow_mul (by positivity) _ _).symm
    _ = (x : ℝ) ^ (u : ℝ) := by rw [div_mul_cancel₀ _ hd_ne]
    _ = (x : ℝ) ^ u := Real.rpow_natCast _ u
    _ ≤ (y : ℝ) ^ d := h1

private lemma frac_le_k0 : (103 : ℝ) / 59 ≤ Real.log 127 / Real.log 16 := by
  simpa using div_le_k0 (u := 103) (d := 59) (by omega) (by norm_num)

private lemma sixteen_rpow_k0 : ((15 : ℝ) + 1) ^ (Real.log 127 / Real.log 16) = 127 := by
  have h16 : (Real.log 16 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [show (15 : ℝ) + 1 = 16 by norm_num, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16)]
  rw [mul_div_cancel₀ _ h16, Real.exp_log (by norm_num : (0 : ℝ) < 127)]

private lemma case_fixed {n K a b p0 : ℕ} {steps : List Step}
    (hn : 2 ≤ n) (hK : 1 ≤ K) (hK6 : K < 2 ^ 6) (ha : 0 < a) (ha8 : a < 2 ^ 8)
    (hb8 : b < 2 ^ 8) (hba8 : b - a < 2 ^ 8) (hab_le : a ≤ b)
    (hnab : fastPowAux 8 n b 1 ≤ fastPowAux 8 (n + 1) a 1)
    (hbert : 2 * fastPowAux 6 n K 1 ≤ fastPowAux 6 (n + 1) K 1)
    (hlast : fastPowAux 6 n K 1 ≤ lastPrime p0 steps)
    (hp0 : isPrimeSmall p0 = true)
    (hch : checkChain a b p0 steps = true)
    (hp0_le : (p0 : ℝ) ≤ ((n : ℝ) + 1) ^ (Real.log 127 / Real.log 16))
    {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
  rw [fastPowAux_eq 8 n b 1 hb8, fastPowAux_eq 8 (n + 1) a 1 ha8, one_mul, one_mul] at hnab
  rw [fastPowAux_eq 6 n K 1 hK6, fastPowAux_eq 6 (n + 1) K 1 hK6, one_mul, one_mul] at hbert
  rw [fastPowAux_eq 6 n K 1 hK6, one_mul] at hlast
  by_cases hbig : (K : ℝ) ≤ k
  · exact bertrand_case hn hK hbert hbig
  · push Not at hbig
    have hk0 : 0 ≤ k := le_trans (le_of_lt (lt_trans (by norm_num) threshold_gt_one)) hk
    have hlo : (p0 : ℝ) ≤ ((n : ℝ) + 1) ^ k :=
      le_trans hp0_le (Real.rpow_le_rpow_of_exponent_le (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith) hk)
    have hhi : (n : ℝ) ^ k ≤ (lastPrime p0 steps : ℝ) := by
      calc (n : ℝ) ^ k ≤ (n : ℝ) ^ (K : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (le_of_lt hbig)
        _ = (n : ℝ) ^ K := Real.rpow_natCast _ K
        _ = ((n ^ K : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (lastPrime p0 steps : ℝ) := by exact_mod_cast hlast
    exact ladder_cover ha ha8 hba8 hab_le hnab p0 steps (prime_of_isPrimeSmall hp0) hch k hk0 hlo hhi

private lemma p0_le_of_check {n p0 : ℕ}
    (h : fastPowAux 7 p0 59 1 ≤ fastPowAux 7 (n + 1) 103 1) :
    (p0 : ℝ) ≤ ((n : ℝ) + 1) ^ (Real.log 127 / Real.log 16) := by
  rw [fastPowAux_eq 7 p0 59 1 (by omega), fastPowAux_eq 7 (n + 1) 103 1 (by omega),
      one_mul, one_mul] at h
  have h1 : (p0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ ((103 : ℝ) / 59) :=
    le_rpow_of_nat_pow_le (u := 103) (d := 59) (by omega) h
  have h2 : ((n + 1 : ℕ) : ℝ) ^ ((103 : ℝ) / 59) ≤ ((n : ℝ) + 1) ^ (Real.log 127 / Real.log 16) := by
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) frac_le_k0
  exact le_trans h1 h2

private def steps_2 : List Step := [
  ]

private theorem check_chain_2 : checkChain 53 84 5 steps_2 = true := by decide
private theorem check_p0_2 : fastPowAux 7 5 59 1 ≤ fastPowAux 7 (2 + 1) 103 1 := by decide
private theorem case_n2 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (2 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((2 : ℝ) + 1) ^ k :=
  case_fixed (n := 2) (K := 2) (a := 53) (b := 84) (p0 := 5) (steps := steps_2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) check_chain_2 (p0_le_of_check check_p0_2) hk

private def steps_3 : List Step := [
  ⟨17, 5, 3, .proth 2 3 3⟩,
  ⟨31, 2, 1, .small⟩
]

private theorem check_chain_3 : checkChain 65 82 11 steps_3 = true := by decide
private theorem check_p0_3 : fastPowAux 7 11 59 1 ≤ fastPowAux 7 (3 + 1) 103 1 := by decide
private theorem case_n3 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (3 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((3 : ℝ) + 1) ^ k :=
  case_fixed (n := 3) (K := 3) (a := 65) (b := 82) (p0 := 11) (steps := steps_3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) check_chain_3 (p0_le_of_check check_p0_3) hk

private def steps_4 : List Step := [
  ⟨17, 3, 2, .proth 2 3 3⟩,
  ⟨23, 3, 2, .small⟩,
  ⟨37, 13, 8, .small⟩,
  ⟨61, 5, 3, .small⟩,
  ⟨113, 13, 7, .proth 7 4 3⟩,
  ⟨241, 32, 15, .proth 15 4 7⟩,
  ⟨577, 12, 5, .proth 18 5 5⟩
]

private theorem check_chain_4 : checkChain 56 65 13 steps_4 = true := by decide
private theorem check_p0_4 : fastPowAux 7 13 59 1 ≤ fastPowAux 7 (4 + 1) 103 1 := by decide
private theorem case_n4 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (4 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((4 : ℝ) + 1) ^ k :=
  case_fixed (n := 4) (K := 4) (a := 56) (b := 65) (p0 := 13) (steps := steps_4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) check_chain_4 (p0_le_of_check check_p0_4) hk

private def steps_5 : List Step := [
  ⟨23, 4, 3, .small⟩,
  ⟨31, 7, 5, .small⟩,
  ⟨41, 4, 3, .proth 5 3 3⟩,
  ⟨61, 3, 2, .small⟩,
  ⟨97, 35, 22, .proth 6 4 5⟩,
  ⟨113, 3, 2, .proth 7 4 3⟩,
  ⟨191, 17, 10, .small⟩,
  ⟨257, 3, 2, .proth 8 5 3⟩,
  ⟨449, 7, 4, .proth 14 5 3⟩,
  ⟨769, 7, 4, .proth 24 5 7⟩
]

private theorem check_chain_5 : checkChain 53 59 19 steps_5 = true := by decide
private theorem check_p0_5 : fastPowAux 7 19 59 1 ≤ fastPowAux 7 (5 + 1) 103 1 := by decide
private theorem case_n5 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (5 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((5 : ℝ) + 1) ^ k :=
  case_fixed (n := 5) (K := 4) (a := 53) (b := 59) (p0 := 19) (steps := steps_5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) check_chain_5 (p0_le_of_check check_p0_5) hk

private def steps_6 : List Step := [
  ⟨37, 4, 3, .small⟩,
  ⟨41, 4, 3, .proth 5 3 3⟩,
  ⟨53, 4, 3, .small⟩,
  ⟨73, 7, 5, .small⟩,
  ⟨97, 4, 3, .proth 6 4 5⟩,
  ⟨113, 4, 3, .proth 7 4 3⟩,
  ⟨167, 34, 23, .small⟩,
  ⟨257, 17, 11, .proth 8 5 3⟩,
  ⟨353, 3, 2, .proth 11 5 3⟩,
  ⟨577, 18, 11, .proth 18 5 5⟩,
  ⟨929, 5, 3, .proth 29 5 3⟩,
  ⟨1601, 7, 4, .proth 25 6 3⟩,
  ⟨2753, 7, 4, .proth 43 6 3⟩,
  ⟨4993, 11, 6, .proth 39 7 5⟩,
  ⟨9857, 2, 1, .proth 77 7 3⟩
]

private theorem check_chain_6 : checkChain 35 38 29 steps_6 = true := by decide
private theorem check_p0_6 : fastPowAux 7 29 59 1 ≤ fastPowAux 7 (6 + 1) 103 1 := by decide
private theorem case_n6 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (6 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((6 : ℝ) + 1) ^ k :=
  case_fixed (n := 6) (K := 5) (a := 35) (b := 38) (p0 := 29) (steps := steps_6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) check_chain_6 (p0_le_of_check check_p0_6) hk

private def steps_7_0 : List Step := [
  ⟨41, 5, 4, .proth 5 3 3⟩,
  ⟨47, 5, 4, .small⟩,
  ⟨61, 13, 10, .small⟩,
  ⟨79, 13, 10, .small⟩,
  ⟨97, 4, 3, .proth 6 4 5⟩,
  ⟨113, 4, 3, .proth 7 4 3⟩,
  ⟨151, 11, 8, .small⟩,
  ⟨193, 4, 3, .proth 12 4 5⟩,
  ⟨257, 4, 3, .proth 8 5 3⟩,
  ⟨353, 7, 5, .proth 11 5 3⟩,
  ⟨449, 4, 3, .proth 14 5 3⟩,
  ⟨673, 3, 2, .proth 21 5 5⟩,
  ⟨769, 3, 2, .proth 12 6 7⟩,
  ⟨1153, 3, 2, .proth 18 6 5⟩,
  ⟨1601, 3, 2, .proth 25 6 3⟩,
  ⟨2113, 3, 2, .proth 33 6 5⟩,
  ⟨3457, 5, 3, .proth 54 6 5⟩,
  ⟨4993, 3, 2, .proth 39 7 5⟩,
  ⟨7937, 5, 3, .proth 62 7 3⟩,
  ⟨14593, 35, 19, .proth 114 7 5⟩
]
private theorem check_chain_7_0 : checkChain 44 47 37 steps_7_0 = true := by decide
private theorem last_p_7_0 : lastPrime 37 steps_7_0 = 14593 := by rfl
private def steps_7_1 : List Step := [
  ⟨26881, 13, 7, .proth 105 8 11⟩,
  ⟨51713, 2, 1, .proth 202 8 3⟩,
  ⟨102913, 2, 1, .proth 201 9 5⟩,
  ⟨220673, 13, 6, .proth 431 9 3⟩
]
private theorem check_chain_7_1 : checkChain 44 47 14593 steps_7_1 = true := by decide
private theorem last_p_7_1 : lastPrime 14593 steps_7_1 = 220673 := by rfl
private def steps_7 : List Step := steps_7_0 ++ (steps_7_1)
private theorem check_chain_7 : checkChain 44 47 37 steps_7 = true := by
  unfold steps_7
  refine checkChain_append _ _ check_chain_7_0 ?_
  rw [last_p_7_0]
  exact check_chain_7_1
private theorem last_p_7 : lastPrime 37 steps_7 = 220673 := by
  unfold steps_7
  rw [lastPrime_append, last_p_7_0]
  exact last_p_7_1
private theorem check_p0_7 : fastPowAux 7 37 59 1 ≤ fastPowAux 7 (7 + 1) 103 1 := by decide
private theorem case_n7 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (7 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((7 : ℝ) + 1) ^ k :=
  case_fixed (n := 7) (K := 6) (a := 44) (b := 47) (p0 := 37) (steps := steps_7)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_7]; decide) (by decide) check_chain_7 (p0_le_of_check check_p0_7) hk

private def steps_8_0 : List Step := [
  ⟨53, 21, 17, .small⟩,
  ⟨61, 5, 4, .small⟩,
  ⟨73, 5, 4, .small⟩,
  ⟨89, 5, 4, .small⟩,
  ⟨113, 9, 7, .proth 7 4 3⟩,
  ⟨139, 5, 4, .small⟩,
  ⟨181, 17, 13, .small⟩,
  ⟨241, 4, 3, .proth 15 4 7⟩,
  ⟨257, 4, 3, .proth 8 5 3⟩,
  ⟨349, 15, 11, .small⟩,
  ⟨449, 4, 3, .proth 14 5 3⟩,
  ⟨577, 4, 3, .proth 18 5 5⟩,
  ⟨769, 4, 3, .proth 24 5 7⟩,
  ⟨1117, 16, 11, .small⟩,
  ⟨1601, 13, 9, .proth 25 6 3⟩,
  ⟨2113, 3, 2, .proth 33 6 5⟩,
  ⟨3137, 3, 2, .proth 49 6 3⟩,
  ⟨4481, 3, 2, .proth 35 7 3⟩,
  ⟨6529, 3, 2, .proth 51 7 7⟩,
  ⟨10369, 8, 5, .proth 81 7 11⟩
]
private theorem check_chain_8_0 : checkChain 53 56 43 steps_8_0 = true := by decide
private theorem last_p_8_0 : lastPrime 43 steps_8_0 = 10369 := by rfl
private def steps_8_1 : List Step := [
  ⟨15361, 3, 2, .proth 60 8 7⟩,
  ⟨26113, 12, 7, .proth 102 8 5⟩,
  ⟨46337, 16, 9, .proth 181 8 3⟩,
  ⟨84481, 11, 6, .proth 165 9 7⟩,
  ⟨159233, 17, 9, .proth 311 9 3⟩,
  ⟨310273, 39, 20, .proth 303 10 5⟩
]
private theorem check_chain_8_1 : checkChain 53 56 10369 steps_8_1 = true := by decide
private theorem last_p_8_1 : lastPrime 10369 steps_8_1 = 310273 := by rfl
private def steps_8 : List Step := steps_8_0 ++ (steps_8_1)
private theorem check_chain_8 : checkChain 53 56 43 steps_8 = true := by
  unfold steps_8
  refine checkChain_append _ _ check_chain_8_0 ?_
  rw [last_p_8_0]
  exact check_chain_8_1
private theorem last_p_8 : lastPrime 43 steps_8 = 310273 := by
  unfold steps_8
  rw [lastPrime_append, last_p_8_0]
  exact last_p_8_1
private theorem check_p0_8 : fastPowAux 7 43 59 1 ≤ fastPowAux 7 (8 + 1) 103 1 := by decide
private theorem case_n8 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (8 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((8 : ℝ) + 1) ^ k :=
  case_fixed (n := 8) (K := 6) (a := 53) (b := 56) (p0 := 43) (steps := steps_8)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_8]; decide) (by decide) check_chain_8 (p0_le_of_check check_p0_8) hk

private def steps_9_0 : List Step := [
  ⟨61, 6, 5, .small⟩,
  ⟨73, 6, 5, .small⟩,
  ⟨89, 11, 9, .small⟩,
  ⟨97, 6, 5, .proth 6 4 5⟩,
  ⟨113, 6, 5, .proth 7 4 3⟩,
  ⟨139, 5, 4, .small⟩,
  ⟨173, 5, 4, .small⟩,
  ⟨193, 5, 4, .proth 12 4 5⟩,
  ⟨241, 5, 4, .proth 15 4 7⟩,
  ⟨257, 5, 4, .proth 8 5 3⟩,
  ⟨331, 13, 10, .small⟩,
  ⟨353, 5, 4, .proth 11 5 3⟩,
  ⟨449, 9, 7, .proth 14 5 3⟩,
  ⟨577, 4, 3, .proth 18 5 5⟩,
  ⟨769, 4, 3, .proth 24 5 7⟩,
  ⟨1051, 26, 19, .small⟩,
  ⟨1409, 11, 8, .proth 22 6 3⟩,
  ⟨1601, 4, 3, .proth 25 6 3⟩,
  ⟨2113, 4, 3, .proth 33 6 5⟩,
  ⟨2753, 4, 3, .proth 43 6 3⟩
]
private theorem check_chain_9_0 : checkChain 21 22 53 steps_9_0 = true := by decide
private theorem last_p_9_0 : lastPrime 53 steps_9_0 = 2753 := by rfl
private def steps_9_1 : List Step := [
  ⟨3457, 4, 3, .proth 54 6 5⟩,
  ⟨4993, 13, 9, .proth 39 7 5⟩,
  ⟨7297, 3, 2, .proth 57 7 5⟩,
  ⟨10753, 3, 2, .proth 84 7 5⟩,
  ⟨15361, 3, 2, .proth 60 8 7⟩,
  ⟨23297, 11, 7, .proth 91 8 3⟩,
  ⟨36353, 8, 5, .proth 142 8 3⟩,
  ⟨59393, 18, 11, .proth 232 8 3⟩,
  ⟨96769, 5, 3, .proth 189 9 11⟩,
  ⟨163841, 12, 7, .proth 320 9 3⟩,
  ⟨286721, 7, 4, .proth 280 10 3⟩,
  ⟨520193, 20, 11, .proth 508 10 3⟩,
  ⟨964609, 13, 7, .proth 942 10 11⟩,
  ⟨1847297, 23, 12, .proth 902 11 3⟩,
  ⟨3655681, 95, 48, .proth 1785 11 11⟩,
  ⟨7475201, 39, 19, .proth 1825 12 3⟩
]
private theorem check_chain_9_1 : checkChain 21 22 2753 steps_9_1 = true := by decide
private theorem last_p_9_1 : lastPrime 2753 steps_9_1 = 7475201 := by rfl
private def steps_9 : List Step := steps_9_0 ++ (steps_9_1)
private theorem check_chain_9 : checkChain 21 22 53 steps_9 = true := by
  unfold steps_9
  refine checkChain_append _ _ check_chain_9_0 ?_
  rw [last_p_9_0]
  exact check_chain_9_1
private theorem last_p_9 : lastPrime 53 steps_9 = 7475201 := by
  unfold steps_9
  rw [lastPrime_append, last_p_9_0]
  exact last_p_9_1
private theorem check_p0_9 : fastPowAux 7 53 59 1 ≤ fastPowAux 7 (9 + 1) 103 1 := by decide
private theorem case_n9 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (9 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((9 : ℝ) + 1) ^ k :=
  case_fixed (n := 9) (K := 7) (a := 21) (b := 22) (p0 := 53) (steps := steps_9)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_9]; decide) (by decide) check_chain_9 (p0_le_of_check check_p0_9) hk

private def steps_10_0 : List Step := [
  ⟨71, 7, 6, .small⟩,
  ⟨83, 13, 11, .small⟩,
  ⟨97, 13, 11, .proth 6 4 5⟩,
  ⟨113, 6, 5, .proth 7 4 3⟩,
  ⟨137, 17, 14, .small⟩,
  ⟨167, 11, 9, .small⟩,
  ⟨193, 6, 5, .proth 12 4 5⟩,
  ⟨239, 31, 25, .small⟩,
  ⟨257, 5, 4, .proth 8 5 3⟩,
  ⟨317, 5, 4, .small⟩,
  ⟨353, 5, 4, .proth 11 5 3⟩,
  ⟨449, 159, 125, .proth 14 5 3⟩,
  ⟨577, 293, 228, .proth 18 5 5⟩,
  ⟨673, 5, 4, .proth 21 5 5⟩,
  ⟨769, 5, 4, .proth 24 5 7⟩,
  ⟨929, 5, 4, .proth 29 5 3⟩,
  ⟨1217, 21, 16, .proth 19 6 3⟩,
  ⟨1601, 4, 3, .proth 25 6 3⟩,
  ⟨2113, 4, 3, .proth 33 6 5⟩,
  ⟨2753, 4, 3, .proth 43 6 3⟩
]
private theorem check_chain_10_0 : checkChain 73 76 61 steps_10_0 = true := by decide
private theorem last_p_10_0 : lastPrime 61 steps_10_0 = 2753 := by rfl
private def steps_10_1 : List Step := [
  ⟨3457, 4, 3, .proth 54 6 5⟩,
  ⟨4481, 4, 3, .proth 35 7 3⟩,
  ⟨4993, 4, 3, .proth 39 7 5⟩,
  ⟨6529, 4, 3, .proth 51 7 7⟩,
  ⟨7937, 4, 3, .proth 62 7 3⟩,
  ⟨11393, 13, 9, .proth 89 7 3⟩,
  ⟨15361, 7, 5, .proth 60 8 7⟩,
  ⟨22273, 16, 11, .proth 87 8 5⟩,
  ⟨32257, 3, 2, .proth 126 8 5⟩,
  ⟨49409, 72, 47, .proth 193 8 3⟩,
  ⟨76801, 14, 9, .proth 150 9 11⟩,
  ⟨120833, 19, 12, .proth 236 9 3⟩,
  ⟨188417, 8, 5, .proth 368 9 3⟩,
  ⟨310273, 28, 17, .proth 303 10 5⟩,
  ⟨520193, 42, 25, .proth 508 10 3⟩,
  ⟨890881, 12, 7, .proth 870 10 7⟩,
  ⟨1546241, 7, 4, .proth 755 11 3⟩,
  ⟨2775041, 70, 39, .proth 1355 11 3⟩,
  ⟨5066753, 11, 6, .proth 1237 12 3⟩,
  ⟨9547777, 49, 26, .proth 2331 12 5⟩
]
private theorem check_chain_10_1 : checkChain 73 76 2753 steps_10_1 = true := by decide
private theorem last_p_10_1 : lastPrime 2753 steps_10_1 = 9547777 := by rfl
private def steps_10_2 : List Step := [
  ⟨18399233, 27, 14, .proth 2246 13 3⟩,
  ⟨36585473, 173, 87, .proth 4466 13 3⟩,
  ⟨74711041, 45, 22, .proth 4560 14 7⟩,
  ⟨156991489, 40, 19, .proth 9582 14 11⟩
]
private theorem check_chain_10_2 : checkChain 73 76 9547777 steps_10_2 = true := by decide
private theorem last_p_10_2 : lastPrime 9547777 steps_10_2 = 156991489 := by rfl
private def steps_10 : List Step := steps_10_0 ++ (steps_10_1 ++ (steps_10_2))
private theorem check_chain_10 : checkChain 73 76 61 steps_10 = true := by
  unfold steps_10
  refine checkChain_append _ _ check_chain_10_0 ?_
  rw [last_p_10_0]
  refine checkChain_append _ _ check_chain_10_1 ?_
  rw [last_p_10_1]
  exact check_chain_10_2
private theorem last_p_10 : lastPrime 61 steps_10 = 156991489 := by
  unfold steps_10
  rw [lastPrime_append, last_p_10_0]
  rw [lastPrime_append, last_p_10_1]
  exact last_p_10_2
private theorem check_p0_10 : fastPowAux 7 61 59 1 ≤ fastPowAux 7 (10 + 1) 103 1 := by decide
private theorem case_n10 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (10 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((10 : ℝ) + 1) ^ k :=
  case_fixed (n := 10) (K := 8) (a := 73) (b := 76) (p0 := 61) (steps := steps_10)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_10]; decide) (by decide) check_chain_10 (p0_le_of_check check_p0_10) hk

private def steps_11_0 : List Step := [
  ⟨83, 7, 6, .small⟩,
  ⟨97, 34, 29, .proth 6 4 5⟩,
  ⟨113, 7, 6, .proth 7 4 3⟩,
  ⟨131, 7, 6, .small⟩,
  ⟨151, 7, 6, .small⟩,
  ⟨181, 181, 151, .small⟩,
  ⟨193, 6, 5, .proth 12 4 5⟩,
  ⟨233, 29, 24, .small⟩,
  ⟨257, 6, 5, .proth 8 5 3⟩,
  ⟨313, 39, 32, .small⟩,
  ⟨353, 6, 5, .proth 11 5 3⟩,
  ⟨433, 16, 13, .small⟩,
  ⟨449, 6, 5, .proth 14 5 3⟩,
  ⟨557, 36, 29, .small⟩,
  ⟨673, 5, 4, .proth 21 5 5⟩,
  ⟨769, 5, 4, .proth 24 5 7⟩,
  ⟨929, 5, 4, .proth 29 5 3⟩,
  ⟨1153, 5, 4, .proth 18 6 5⟩,
  ⟨1409, 5, 4, .proth 22 6 3⟩,
  ⟨1601, 5, 4, .proth 25 6 3⟩
]
private theorem check_chain_11_0 : checkChain 83 86 73 steps_11_0 = true := by decide
private theorem last_p_11_0 : lastPrime 73 steps_11_0 = 1601 := by rfl
private def steps_11_1 : List Step := [
  ⟨2089, 47, 36, .small⟩,
  ⟨2753, 29, 22, .proth 43 6 3⟩,
  ⟨3457, 9, 7, .proth 54 6 5⟩,
  ⟨4481, 4, 3, .proth 35 7 3⟩,
  ⟨4993, 4, 3, .proth 39 7 5⟩,
  ⟨6529, 4, 3, .proth 51 7 7⟩,
  ⟨7937, 4, 3, .proth 62 7 3⟩,
  ⟨10753, 11, 8, .proth 84 7 5⟩,
  ⟨14593, 11, 8, .proth 114 7 5⟩,
  ⟨19457, 4, 3, .proth 76 8 3⟩,
  ⟨26881, 7, 5, .proth 105 8 11⟩,
  ⟨37889, 10, 7, .proth 148 8 3⟩,
  ⟨51713, 7, 5, .proth 202 8 3⟩,
  ⟨76289, 31, 21, .proth 149 9 3⟩,
  ⟨113153, 3, 2, .proth 221 9 3⟩,
  ⟨170497, 35, 23, .proth 333 9 5⟩,
  ⟨254977, 3, 2, .proth 249 10 5⟩,
  ⟨394241, 14, 9, .proth 385 10 3⟩,
  ⟨623617, 19, 12, .proth 609 10 5⟩,
  ⟨995329, 8, 5, .proth 972 10 7⟩
]
private theorem check_chain_11_1 : checkChain 83 86 1601 steps_11_1 = true := by decide
private theorem last_p_11_1 : lastPrime 1601 steps_11_1 = 995329 := by rfl
private def steps_11_2 : List Step := [
  ⟨1628161, 18, 11, .proth 795 11 7⟩,
  ⟨2721793, 57, 34, .proth 1329 11 5⟩,
  ⟨4632577, 29, 17, .proth 1131 12 5⟩,
  ⟨8040449, 33, 19, .proth 1963 12 3⟩,
  ⟨14282753, 151, 85, .proth 3487 12 3⟩,
  ⟨25796609, 29, 16, .proth 3149 13 3⟩,
  ⟨47800321, 517, 279, .proth 5835 13 11⟩,
  ⟨90439681, 36, 19, .proth 5520 14 7⟩,
  ⟨175292417, 95, 49, .proth 10699 14 3⟩,
  ⟨348061697, 139, 70, .proth 10622 15 3⟩
]
private theorem check_chain_11_2 : checkChain 83 86 995329 steps_11_2 = true := by decide
private theorem last_p_11_2 : lastPrime 995329 steps_11_2 = 348061697 := by rfl
private def steps_11 : List Step := steps_11_0 ++ (steps_11_1 ++ (steps_11_2))
private theorem check_chain_11 : checkChain 83 86 73 steps_11 = true := by
  unfold steps_11
  refine checkChain_append _ _ check_chain_11_0 ?_
  rw [last_p_11_0]
  refine checkChain_append _ _ check_chain_11_1 ?_
  rw [last_p_11_1]
  exact check_chain_11_2
private theorem last_p_11 : lastPrime 73 steps_11 = 348061697 := by
  unfold steps_11
  rw [lastPrime_append, last_p_11_0]
  rw [lastPrime_append, last_p_11_1]
  exact last_p_11_2
private theorem check_p0_11 : fastPowAux 7 73 59 1 ≤ fastPowAux 7 (11 + 1) 103 1 := by decide
private theorem case_n11 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (11 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((11 : ℝ) + 1) ^ k :=
  case_fixed (n := 11) (K := 8) (a := 83) (b := 86) (p0 := 73) (steps := steps_11)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_11]; decide) (by decide) check_chain_11 (p0_le_of_check check_p0_11) hk

private def steps_12_0 : List Step := [
  ⟨89, 8, 7, .small⟩,
  ⟨97, 8, 7, .proth 6 4 5⟩,
  ⟨109, 8, 7, .small⟩,
  ⟨113, 8, 7, .proth 7 4 3⟩,
  ⟨131, 29, 25, .small⟩,
  ⟨151, 7, 6, .small⟩,
  ⟨173, 7, 6, .small⟩,
  ⟨193, 7, 6, .proth 12 4 5⟩,
  ⟨227, 13, 11, .small⟩,
  ⟨257, 7, 6, .proth 8 5 3⟩,
  ⟨293, 7, 6, .small⟩,
  ⟨349, 31, 26, .small⟩,
  ⟨353, 6, 5, .proth 11 5 3⟩,
  ⟨421, 6, 5, .small⟩,
  ⟨449, 6, 5, .proth 14 5 3⟩,
  ⟨541, 23, 19, .small⟩,
  ⟨641, 6, 5, .proth 20 5 3⟩,
  ⟨769, 6, 5, .proth 24 5 7⟩,
  ⟨929, 11, 9, .proth 29 5 3⟩,
  ⟨1153, 36, 29, .proth 18 6 5⟩
]
private theorem check_chain_12_0 : checkChain 63 65 83 steps_12_0 = true := by decide
private theorem last_p_12_0 : lastPrime 83 steps_12_0 = 1153 := by rfl
private def steps_12_1 : List Step := [
  ⟨1409, 5, 4, .proth 22 6 3⟩,
  ⟨1601, 5, 4, .proth 25 6 3⟩,
  ⟨2017, 24, 19, .small⟩,
  ⟨2113, 5, 4, .proth 33 6 5⟩,
  ⟨2689, 14, 11, .proth 42 6 13⟩,
  ⟨3329, 5, 4, .proth 52 6 3⟩,
  ⟨3457, 5, 4, .proth 27 7 5⟩,
  ⟨4463, 22, 17, .small⟩,
  ⟨4993, 5, 4, .proth 39 7 5⟩,
  ⟨6529, 17, 13, .proth 51 7 7⟩,
  ⟨7937, 5, 4, .proth 62 7 3⟩,
  ⟨10369, 17, 13, .proth 81 7 11⟩,
  ⟨13697, 4, 3, .proth 107 7 3⟩,
  ⟨18433, 23, 17, .proth 72 8 5⟩,
  ⟨23297, 4, 3, .proth 91 8 3⟩,
  ⟨31489, 11, 8, .proth 123 8 7⟩,
  ⟨41729, 4, 3, .proth 163 8 3⟩,
  ⟨58369, 7, 5, .proth 228 8 7⟩,
  ⟨81409, 7, 5, .proth 159 9 7⟩,
  ⟨115201, 10, 7, .proth 225 9 13⟩
]
private theorem check_chain_12_1 : checkChain 63 65 1153 steps_12_1 = true := by decide
private theorem last_p_12_1 : lastPrime 1153 steps_12_1 = 115201 := by rfl
private def steps_12_2 : List Step := [
  ⟨163841, 10, 7, .proth 320 9 3⟩,
  ⟨238081, 16, 11, .proth 465 9 11⟩,
  ⟨345089, 16, 11, .proth 337 10 3⟩,
  ⟨514049, 73, 49, .proth 502 10 3⟩,
  ⟨778241, 44, 29, .proth 760 10 3⟩,
  ⟨1196033, 83, 54, .proth 584 11 3⟩,
  ⟨1847297, 14, 9, .proth 902 11 3⟩,
  ⟨2912257, 30, 19, .proth 1422 11 5⟩,
  ⟨4632577, 8, 5, .proth 1131 12 5⟩,
  ⟨7475201, 13, 8, .proth 1825 12 3⟩,
  ⟨12230657, 18, 11, .proth 2986 12 3⟩,
  ⟨20512769, 47, 28, .proth 2504 13 3⟩,
  ⟨34988033, 29, 17, .proth 4271 13 3⟩,
  ⟨60669953, 59, 34, .proth 7406 13 3⟩,
  ⟨107020289, 30, 17, .proth 6532 14 3⟩,
  ⟨192086017, 70, 39, .proth 11724 14 5⟩,
  ⟨351797249, 163, 89, .proth 10736 15 3⟩,
  ⟨656965633, 127, 68, .proth 20049 15 5⟩,
  ⟨1251278849, 40, 21, .proth 19093 16 3⟩,
  ⟨2431451137, 35, 18, .proth 37101 16 5⟩
]
private theorem check_chain_12_2 : checkChain 63 65 115201 steps_12_2 = true := by decide
private theorem last_p_12_2 : lastPrime 115201 steps_12_2 = 2431451137 := by rfl
private def steps_12_3 : List Step := [
  ⟨4827906049, 139, 70, .proth 36834 17 11⟩,
  ⟨9798156289, 274, 135, .proth 74754 17 7⟩
]
private theorem check_chain_12_3 : checkChain 63 65 2431451137 steps_12_3 = true := by decide
private theorem last_p_12_3 : lastPrime 2431451137 steps_12_3 = 9798156289 := by rfl
private def steps_12 : List Step := steps_12_0 ++ (steps_12_1 ++ (steps_12_2 ++ (steps_12_3)))
private theorem check_chain_12 : checkChain 63 65 83 steps_12 = true := by
  unfold steps_12
  refine checkChain_append _ _ check_chain_12_0 ?_
  rw [last_p_12_0]
  refine checkChain_append _ _ check_chain_12_1 ?_
  rw [last_p_12_1]
  refine checkChain_append _ _ check_chain_12_2 ?_
  rw [last_p_12_2]
  exact check_chain_12_3
private theorem last_p_12 : lastPrime 83 steps_12 = 9798156289 := by
  unfold steps_12
  rw [lastPrime_append, last_p_12_0]
  rw [lastPrime_append, last_p_12_1]
  rw [lastPrime_append, last_p_12_2]
  exact last_p_12_3
private theorem check_p0_12 : fastPowAux 7 83 59 1 ≤ fastPowAux 7 (12 + 1) 103 1 := by decide
private theorem case_n12 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (12 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((12 : ℝ) + 1) ^ k :=
  case_fixed (n := 12) (K := 9) (a := 63) (b := 65) (p0 := 83) (steps := steps_12)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_12]; decide) (by decide) check_chain_12 (p0_le_of_check check_p0_12) hk

private def steps_13_0 : List Step := [
  ⟨109, 9, 8, .small⟩,
  ⟨113, 8, 7, .proth 7 4 3⟩,
  ⟨127, 8, 7, .small⟩,
  ⟨139, 8, 7, .small⟩,
  ⟨157, 8, 7, .small⟩,
  ⟨181, 15, 13, .small⟩,
  ⟨193, 8, 7, .proth 12 4 5⟩,
  ⟨223, 22, 19, .small⟩,
  ⟨257, 7, 6, .proth 8 5 3⟩,
  ⟨293, 7, 6, .small⟩,
  ⟨337, 7, 6, .small⟩,
  ⟨353, 7, 6, .proth 11 5 3⟩,
  ⟨409, 7, 6, .small⟩,
  ⟨449, 7, 6, .proth 14 5 3⟩,
  ⟨523, 7, 6, .small⟩,
  ⟨577, 7, 6, .proth 18 5 5⟩,
  ⟨673, 7, 6, .proth 21 5 5⟩,
  ⟨769, 6, 5, .proth 24 5 7⟩,
  ⟨929, 29, 24, .proth 29 5 3⟩,
  ⟨1129, 79, 65, .small⟩
]
private theorem check_chain_13_0 : checkChain 35 36 97 steps_13_0 = true := by decide
private theorem last_p_13_0 : lastPrime 97 steps_13_0 = 1129 := by rfl
private def steps_13_1 : List Step := [
  ⟨1217, 6, 5, .proth 19 6 3⟩,
  ⟨1409, 6, 5, .proth 22 6 3⟩,
  ⟨1601, 6, 5, .proth 25 6 3⟩,
  ⟨1973, 37, 30, .small⟩,
  ⟨2113, 6, 5, .proth 33 6 5⟩,
  ⟨2621, 36, 29, .small⟩,
  ⟨3137, 5, 4, .proth 49 6 3⟩,
  ⟨3457, 5, 4, .proth 54 6 5⟩,
  ⟨4363, 313, 248, .small⟩,
  ⟨4993, 5, 4, .proth 39 7 5⟩,
  ⟨6367, 88, 69, .small⟩,
  ⟨7937, 5, 4, .proth 62 7 3⟩,
  ⟨9857, 5, 4, .proth 77 7 3⟩,
  ⟨12289, 5, 4, .proth 96 7 11⟩,
  ⟨16001, 17, 13, .proth 125 7 3⟩,
  ⟨19457, 5, 4, .proth 76 8 3⟩,
  ⟨25601, 25, 19, .proth 100 8 3⟩,
  ⟨32257, 4, 3, .proth 126 8 5⟩,
  ⟨41729, 4, 3, .proth 163 8 3⟩,
  ⟨51713, 4, 3, .proth 202 8 3⟩
]
private theorem check_chain_13_1 : checkChain 35 36 1129 steps_13_1 = true := by decide
private theorem last_p_13_1 : lastPrime 1129 steps_13_1 = 51713 := by rfl
private def steps_13_2 : List Step := [
  ⟨67073, 4, 3, .proth 131 9 3⟩,
  ⟨87553, 4, 3, .proth 171 9 5⟩,
  ⟨120833, 29, 21, .proth 236 9 3⟩,
  ⟨168449, 53, 38, .proth 329 9 3⟩,
  ⟨235009, 7, 5, .proth 459 9 7⟩,
  ⟨331777, 17, 12, .proth 324 10 5⟩,
  ⟨473089, 10, 7, .proth 462 10 13⟩,
  ⟨685057, 29, 20, .proth 669 10 5⟩,
  ⟨995329, 16, 11, .proth 972 10 7⟩,
  ⟨1454081, 19, 13, .proth 710 11 3⟩,
  ⟨2148353, 34, 23, .proth 1049 11 3⟩,
  ⟨3237889, 47, 31, .proth 1581 11 11⟩,
  ⟨4907009, 23, 15, .proth 1198 12 3⟩,
  ⟨7569409, 17, 11, .proth 1848 12 17⟩,
  ⟨11898881, 250, 159, .proth 2905 12 3⟩,
  ⟨18841601, 27, 17, .proth 2300 13 3⟩,
  ⟨30375937, 50, 31, .proth 3708 13 5⟩,
  ⟨49635329, 67, 41, .proth 6059 13 3⟩,
  ⟨82149377, 48, 29, .proth 5014 14 3⟩,
  ⟨138231809, 69, 41, .proth 8437 14 3⟩
]
private theorem check_chain_13_2 : checkChain 35 36 51713 steps_13_2 = true := by decide
private theorem last_p_13_2 : lastPrime 51713 steps_13_2 = 138231809 := by rfl
private def steps_13_3 : List Step := [
  ⟨235978753, 41, 24, .proth 14403 14 5⟩,
  ⟨408616961, 26, 15, .proth 12470 15 3⟩,
  ⟨719880193, 37, 21, .proth 21969 15 5⟩,
  ⟨1288568833, 77, 43, .proth 19662 16 5⟩,
  ⟨2346319873, 122, 67, .proth 35802 16 5⟩,
  ⟨4346216449, 1217, 657, .proth 33159 17 19⟩,
  ⟨8193441793, 115, 61, .proth 62511 17 5⟩,
  ⟨15724707841, 119, 62, .proth 119970 17 7⟩,
  ⟨30753423361, 221, 113, .proth 117315 18 7⟩,
  ⟨61308928001, 311, 156, .proth 233875 18 3⟩,
  ⟨124652093441, 61, 30, .proth 237755 19 3⟩,
  ⟨258640183297, 83, 40, .proth 493317 19 5⟩
]
private theorem check_chain_13_3 : checkChain 35 36 138231809 steps_13_3 = true := by decide
private theorem last_p_13_3 : lastPrime 138231809 steps_13_3 = 258640183297 := by rfl
private def steps_13 : List Step := steps_13_0 ++ (steps_13_1 ++ (steps_13_2 ++ (steps_13_3)))
private theorem check_chain_13 : checkChain 35 36 97 steps_13 = true := by
  unfold steps_13
  refine checkChain_append _ _ check_chain_13_0 ?_
  rw [last_p_13_0]
  refine checkChain_append _ _ check_chain_13_1 ?_
  rw [last_p_13_1]
  refine checkChain_append _ _ check_chain_13_2 ?_
  rw [last_p_13_2]
  exact check_chain_13_3
private theorem last_p_13 : lastPrime 97 steps_13 = 258640183297 := by
  unfold steps_13
  rw [lastPrime_append, last_p_13_0]
  rw [lastPrime_append, last_p_13_1]
  rw [lastPrime_append, last_p_13_2]
  exact last_p_13_3
private theorem check_p0_13 : fastPowAux 7 97 59 1 ≤ fastPowAux 7 (13 + 1) 103 1 := by decide
private theorem case_n13 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (13 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((13 : ℝ) + 1) ^ k :=
  case_fixed (n := 13) (K := 10) (a := 35) (b := 36) (p0 := 97) (steps := steps_13)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_13]; decide) (by decide) check_chain_13 (p0_le_of_check check_p0_13) hk

private def steps_14_0 : List Step := [
  ⟨127, 9, 8, .small⟩,
  ⟨139, 9, 8, .small⟩,
  ⟨157, 17, 15, .small⟩,
  ⟨179, 122, 107, .small⟩,
  ⟨193, 8, 7, .proth 12 4 5⟩,
  ⟨211, 8, 7, .small⟩,
  ⟨241, 8, 7, .proth 15 4 7⟩,
  ⟨257, 8, 7, .proth 8 5 3⟩,
  ⟨293, 8, 7, .small⟩,
  ⟨337, 15, 13, .small⟩,
  ⟨353, 8, 7, .proth 11 5 3⟩,
  ⟨409, 29, 25, .small⟩,
  ⟨449, 7, 6, .proth 14 5 3⟩,
  ⟨523, 7, 6, .small⟩,
  ⟨577, 7, 6, .proth 18 5 5⟩,
  ⟨673, 7, 6, .proth 21 5 5⟩,
  ⟨769, 7, 6, .proth 24 5 7⟩,
  ⟨911, 19, 16, .small⟩,
  ⟨1087, 37, 31, .small⟩,
  ⟨1217, 7, 6, .proth 19 6 3⟩
]
private theorem check_chain_14_0 : checkChain 77 79 113 steps_14_0 = true := by decide
private theorem last_p_14_0 : lastPrime 113 steps_14_0 = 1217 := by rfl
private def steps_14_1 : List Step := [
  ⟨1409, 6, 5, .proth 22 6 3⟩,
  ⟨1601, 6, 5, .proth 25 6 3⟩,
  ⟨1933, 23, 19, .small⟩,
  ⟨2113, 6, 5, .proth 33 6 5⟩,
  ⟨2557, 17, 14, .small⟩,
  ⟨2753, 6, 5, .proth 43 6 3⟩,
  ⟨3329, 11, 9, .proth 52 6 3⟩,
  ⟨3457, 6, 5, .proth 27 7 5⟩,
  ⟨4271, 194, 157, .small⟩,
  ⟨4993, 6, 5, .proth 39 7 5⟩,
  ⟨6229, 383, 307, .small⟩,
  ⟨7681, 5, 4, .proth 60 7 13⟩,
  ⟨9601, 5, 4, .proth 75 7 13⟩,
  ⟨12161, 19, 15, .proth 95 7 3⟩,
  ⟨15361, 14, 11, .proth 120 7 7⟩,
  ⟨19457, 14, 11, .proth 76 8 3⟩,
  ⟨23297, 5, 4, .proth 91 8 3⟩,
  ⟨26881, 5, 4, .proth 105 8 11⟩,
  ⟨32257, 5, 4, .proth 126 8 5⟩,
  ⟨41729, 13, 10, .proth 163 8 3⟩
]
private theorem check_chain_14_1 : checkChain 77 79 1217 steps_14_1 = true := by decide
private theorem last_p_14_1 : lastPrime 1217 steps_14_1 = 41729 := by rfl
private def steps_14_2 : List Step := [
  ⟨51713, 5, 4, .proth 202 8 3⟩,
  ⟨67073, 13, 10, .proth 131 9 3⟩,
  ⟨87553, 4, 3, .proth 171 9 5⟩,
  ⟨115201, 4, 3, .proth 225 9 13⟩,
  ⟨155137, 23, 17, .proth 303 9 5⟩,
  ⟨211457, 15, 11, .proth 413 9 3⟩,
  ⟨286721, 11, 8, .proth 280 10 3⟩,
  ⟨394241, 11, 8, .proth 385 10 3⟩,
  ⟨534529, 11, 8, .proth 522 10 11⟩,
  ⟨747521, 7, 5, .proth 730 10 3⟩,
  ⟨1054721, 17, 12, .proth 515 11 3⟩,
  ⟨1509377, 43, 30, .proth 737 11 3⟩,
  ⟨2148353, 10, 7, .proth 1049 11 3⟩,
  ⟨3133441, 54, 37, .proth 1530 11 7⟩,
  ⟨4620289, 87, 59, .proth 1128 12 13⟩,
  ⟨6873089, 61, 41, .proth 1678 12 3⟩,
  ⟨10334209, 146, 97, .proth 2523 12 11⟩,
  ⟨15630337, 38, 25, .proth 3816 12 5⟩,
  ⟨23961601, 23, 15, .proth 2925 13 7⟩,
  ⟨37232641, 101, 65, .proth 4545 13 7⟩
]
private theorem check_chain_14_2 : checkChain 77 79 41729 steps_14_2 = true := by decide
private theorem last_p_14_2 : lastPrime 41729 steps_14_2 = 37232641 := by rfl
private def steps_14_3 : List Step := [
  ⟨58531841, 184, 117, .proth 7145 13 3⟩,
  ⟨93110273, 35, 22, .proth 5683 14 3⟩,
  ⟨149962753, 1216, 755, .proth 9153 14 5⟩,
  ⟨244432897, 75, 46, .proth 14919 14 5⟩,
  ⟨403603457, 180, 109, .proth 12317 15 3⟩,
  ⟨675217409, 87, 52, .proth 20606 15 3⟩,
  ⟨1144717313, 256, 151, .proth 17467 16 3⟩,
  ⟨1966473217, 55, 32, .proth 30006 16 5⟩,
  ⟨3427926017, 129, 74, .proth 52306 16 3⟩,
  ⟨6062080001, 191, 108, .proth 46250 17 3⟩,
  ⟨10880679937, 219, 122, .proth 83013 17 5⟩,
  ⟨19826737153, 82, 45, .proth 75633 18 5⟩,
  ⟨36701995009, 311, 168, .proth 140007 18 23⟩,
  ⟨69035622401, 348, 185, .proth 131675 19 3⟩,
  ⟨131991601153, 174, 91, .proth 251754 19 5⟩,
  ⟨256663093249, 492, 253, .proth 489546 19 7⟩,
  ⟨507811725313, 461, 233, .proth 484287 20 5⟩,
  ⟨1022695047169, 723, 359, .proth 975318 20 7⟩,
  ⟨2097349132289, 121, 59, .proth 1000094 21 3⟩,
  ⟨4382414340097, 1891, 905, .proth 2089698 21 5⟩
]
private theorem check_chain_14_3 : checkChain 77 79 37232641 steps_14_3 = true := by decide
private theorem last_p_14_3 : lastPrime 37232641 steps_14_3 = 4382414340097 := by rfl
private def steps_14 : List Step := steps_14_0 ++ (steps_14_1 ++ (steps_14_2 ++ (steps_14_3)))
private theorem check_chain_14 : checkChain 77 79 113 steps_14 = true := by
  unfold steps_14
  refine checkChain_append _ _ check_chain_14_0 ?_
  rw [last_p_14_0]
  refine checkChain_append _ _ check_chain_14_1 ?_
  rw [last_p_14_1]
  refine checkChain_append _ _ check_chain_14_2 ?_
  rw [last_p_14_2]
  exact check_chain_14_3
private theorem last_p_14 : lastPrime 113 steps_14 = 4382414340097 := by
  unfold steps_14
  rw [lastPrime_append, last_p_14_0]
  rw [lastPrime_append, last_p_14_1]
  rw [lastPrime_append, last_p_14_2]
  exact last_p_14_3
private theorem check_p0_14 : fastPowAux 7 113 59 1 ≤ fastPowAux 7 (14 + 1) 103 1 := by decide
private theorem case_n14 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (14 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((14 : ℝ) + 1) ^ k :=
  case_fixed (n := 14) (K := 11) (a := 77) (b := 79) (p0 := 113) (steps := steps_14)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_14]; decide) (by decide) check_chain_14 (p0_le_of_check check_p0_14) hk

private def steps_15_0 : List Step := [
  ⟨139, 10, 9, .small⟩,
  ⟨151, 10, 9, .small⟩,
  ⟨167, 9, 8, .small⟩,
  ⟨181, 9, 8, .small⟩,
  ⟨193, 9, 8, .proth 12 4 5⟩,
  ⟨211, 9, 8, .small⟩,
  ⟨239, 17, 15, .small⟩,
  ⟨257, 9, 8, .proth 8 5 3⟩,
  ⟨293, 65, 57, .small⟩,
  ⟨331, 8, 7, .small⟩,
  ⟨353, 8, 7, .proth 11 5 3⟩,
  ⟨401, 8, 7, .small⟩,
  ⟨449, 8, 7, .proth 14 5 3⟩,
  ⟨509, 8, 7, .small⟩,
  ⟨577, 8, 7, .proth 18 5 5⟩,
  ⟨641, 8, 7, .proth 20 5 3⟩,
  ⟨673, 8, 7, .proth 21 5 5⟩,
  ⟨769, 7, 6, .proth 24 5 7⟩,
  ⟨887, 7, 6, .small⟩,
  ⟨1039, 27, 23, .small⟩
]
private theorem check_chain_15_0 : checkChain 42 43 127 steps_15_0 = true := by decide
private theorem last_p_15_0 : lastPrime 127 steps_15_0 = 1039 := by rfl
private def steps_15_1 : List Step := [
  ⟨1217, 20, 17, .proth 19 6 3⟩,
  ⟨1409, 7, 6, .proth 22 6 3⟩,
  ⟨1601, 7, 6, .proth 25 6 3⟩,
  ⟨1907, 56, 47, .small⟩,
  ⟨2113, 7, 6, .proth 33 6 5⟩,
  ⟨2531, 115, 96, .small⟩,
  ⟨2753, 6, 5, .proth 43 6 3⟩,
  ⟨3137, 6, 5, .proth 49 6 3⟩,
  ⟨3457, 6, 5, .proth 54 6 5⟩,
  ⟨4177, 23, 19, .small⟩,
  ⟨4993, 6, 5, .proth 39 7 5⟩,
  ⟨6113, 60, 49, .small⟩,
  ⟨7297, 6, 5, .proth 57 7 5⟩,
  ⟨7937, 6, 5, .proth 62 7 3⟩,
  ⟨9601, 11, 9, .proth 75 7 13⟩,
  ⟨11777, 16, 13, .proth 92 7 3⟩,
  ⟨14593, 5, 4, .proth 114 7 5⟩,
  ⟨17921, 5, 4, .proth 70 8 3⟩,
  ⟨22273, 5, 4, .proth 87 8 5⟩,
  ⟨26881, 5, 4, .proth 105 8 11⟩
]
private theorem check_chain_15_1 : checkChain 42 43 1039 steps_15_1 = true := by decide
private theorem last_p_15_1 : lastPrime 1039 steps_15_1 = 26881 := by rfl
private def steps_15_2 : List Step := [
  ⟨32257, 5, 4, .proth 126 8 5⟩,
  ⟨40961, 14, 11, .proth 160 8 3⟩,
  ⟨51713, 9, 7, .proth 202 8 3⟩,
  ⟨65537, 9, 7, .proth 128 9 3⟩,
  ⟨84481, 13, 10, .proth 165 9 7⟩,
  ⟨102913, 5, 4, .proth 201 9 5⟩,
  ⟨133633, 13, 10, .proth 261 9 5⟩,
  ⟨176641, 41, 31, .proth 345 9 7⟩,
  ⟨235009, 153, 115, .proth 459 9 7⟩,
  ⟨310273, 4, 3, .proth 303 10 5⟩,
  ⟨417793, 27, 20, .proth 408 10 5⟩,
  ⟨566273, 19, 14, .proth 553 10 3⟩,
  ⟨772097, 15, 11, .proth 754 10 3⟩,
  ⟨1062913, 29, 21, .proth 519 11 5⟩,
  ⟨1454081, 11, 8, .proth 710 11 3⟩,
  ⟨2021377, 7, 5, .proth 987 11 5⟩,
  ⟨2836481, 24, 17, .proth 1385 11 3⟩,
  ⟨4012033, 17, 12, .proth 1959 11 5⟩,
  ⟨5738497, 33, 23, .proth 1401 12 5⟩,
  ⟨8286209, 13, 9, .proth 2023 12 3⟩
]
private theorem check_chain_15_2 : checkChain 42 43 26881 steps_15_2 = true := by decide
private theorem last_p_15_2 : lastPrime 26881 steps_15_2 = 8286209 := by rfl
private def steps_15_3 : List Step := [
  ⟨12070913, 35, 24, .proth 2947 12 3⟩,
  ⟨17735681, 25, 17, .proth 2165 13 3⟩,
  ⟨26370049, 58, 39, .proth 3219 13 7⟩,
  ⟨39510017, 3, 2, .proth 4823 13 3⟩,
  ⟨59908097, 138, 91, .proth 7313 13 3⟩,
  ⟨91176961, 26, 17, .proth 5565 14 11⟩,
  ⟨140935169, 99, 64, .proth 8602 14 3⟩,
  ⟨219774977, 25, 16, .proth 13414 14 3⟩,
  ⟨347078657, 109, 69, .proth 10592 15 3⟩,
  ⟨554106881, 91, 57, .proth 16910 15 3⟩,
  ⟨894468097, 113, 70, .proth 27297 15 5⟩,
  ⟨1460600833, 49, 30, .proth 22287 16 5⟩,
  ⟨2412445697, 38, 23, .proth 36811 16 3⟩,
  ⟨4034854913, 189, 113, .proth 61567 16 3⟩,
  ⟨6831210497, 149, 88, .proth 52118 17 3⟩,
  ⟨11709054977, 12, 7, .proth 89333 17 3⟩,
  ⟨20327694337, 125, 72, .proth 77544 18 5⟩,
  ⟨35765616641, 139, 79, .proth 136435 18 3⟩,
  ⟨63786975233, 626, 351, .proth 243328 18 3⟩,
  ⟨115340738561, 132, 73, .proth 219995 19 3⟩
]
private theorem check_chain_15_3 : checkChain 42 43 8286209 steps_15_3 = true := by decide
private theorem last_p_15_3 : lastPrime 8286209 steps_15_3 = 115340738561 := by rfl
private def steps_15_4 : List Step := [
  ⟨211525042177, 1049, 572, .proth 403452 19 5⟩,
  ⟨393549447169, 387, 208, .proth 375318 20 11⟩,
  ⟨743137345537, 355, 188, .proth 708711 20 5⟩,
  ⟨1424643588097, 370, 193, .proth 679323 21 5⟩,
  ⟨2773814870017, 919, 472, .proth 1322658 21 5⟩,
  ⟨5487017852929, 453, 229, .proth 1308207 22 11⟩,
  ⟨11031971627009, 1904, 947, .proth 2630227 22 3⟩
]
private theorem check_chain_15_4 : checkChain 42 43 115340738561 steps_15_4 = true := by decide
private theorem last_p_15_4 : lastPrime 115340738561 steps_15_4 = 11031971627009 := by rfl
private def steps_15 : List Step := steps_15_0 ++ (steps_15_1 ++ (steps_15_2 ++ (steps_15_3 ++ (steps_15_4))))
private theorem check_chain_15 : checkChain 42 43 127 steps_15 = true := by
  unfold steps_15
  refine checkChain_append _ _ check_chain_15_0 ?_
  rw [last_p_15_0]
  refine checkChain_append _ _ check_chain_15_1 ?_
  rw [last_p_15_1]
  refine checkChain_append _ _ check_chain_15_2 ?_
  rw [last_p_15_2]
  refine checkChain_append _ _ check_chain_15_3 ?_
  rw [last_p_15_3]
  exact check_chain_15_4
private theorem last_p_15 : lastPrime 127 steps_15 = 11031971627009 := by
  unfold steps_15
  rw [lastPrime_append, last_p_15_0]
  rw [lastPrime_append, last_p_15_1]
  rw [lastPrime_append, last_p_15_2]
  rw [lastPrime_append, last_p_15_3]
  exact last_p_15_4
private theorem case_n15 {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (15 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((15 : ℝ) + 1) ^ k :=
  case_fixed (n := 15) (K := 11) (a := 42) (b := 43) (p0 := 127) (steps := steps_15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by rw [last_p_15]; decide) (by decide) check_chain_15 (by push_cast; rw [sixteen_rpow_k0]) hk

theorem main : OMA.R_oeis_a144256_R1.H1 := by
  intro n hn2 hn16 k hk
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using case_n2 hk
  · simpa using case_n3 hk
  · simpa using case_n4 hk
  · simpa using case_n5 hk
  · simpa using case_n6 hk
  · simpa using case_n7 hk
  · simpa using case_n8 hk
  · simpa using case_n9 hk
  · simpa using case_n10 hk
  · simpa using case_n11 hk
  · simpa using case_n12 hk
  · simpa using case_n13 hk
  · simpa using case_n14 hk
  · simpa using case_n15 hk

end OMA.P_oeis_a144256_R1_H1

theorem OMA.solution : OMA.R_oeis_a144256_R1.H1 := OMA.P_oeis_a144256_R1_H1.main
