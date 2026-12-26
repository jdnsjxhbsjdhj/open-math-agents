import OMAReductions.R_OeisA245211_conjecture_R1_H1_R2_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R1.H1.R2.H2.R1.H2: `n = m p` with `m` powerful, `p ∤ m` prime,
`gcd(m, F(m)) > 1`, `gcd(2p+1, m) > 1` and `D ≤ K·gcd(m, F(m))`, where `F(m) = ∑_{d ∣ m} d τ(d)`,
`K = 2τ(m)+1`, `D = K m - 2F(m) ≥ 1`.

* `ω(m) ≤ 1` is impossible: `F(r^a) ≡ 1 (mod r)`, so `gcd(r^a, F(r^a)) = 1` (and `F(1) = 1`).
* For every prime power `r^e ∥ m` with cofactor `s`, `r^e ≤ 2F(s) + (r-1)^2 D` (`famC`, from
  `r^e ∣ 2F(s) + (r-1)^2 D`), which is passed on to the two remaining cases `ω(m) = 2` and `ω(m) ≥ 3`. -/

open Finset OeisA245211

namespace OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1_H2_R1

theorem sum_closedP (r e : ℕ) :
    ((r : ℤ) - 1) ^ 2 * (((∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j : ℕ)) : ℤ) =
      ((e : ℤ) + 1) * (r : ℤ) ^ 2 * (r : ℤ) ^ e - ((e : ℤ) + 2) * r * (r : ℤ) ^ e + 1 := by
  induction e with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [mul_add, ih]
    ring

/-- Integer core: `2 F + D = (2a+3) r^a`, `a ≥ 2`, `1 ≤ D`, `D ∣ 2a+3` is impossible. -/
theorem primepow_core (R Fn D : ℤ) (a : ℕ) (hR : 2 ≤ R) (ha : 2 ≤ a)
    (hFn : (R - 1) ^ 2 * Fn = ((a : ℤ) + 1) * R ^ 2 * R ^ a - ((a : ℤ) + 2) * R * R ^ a + 1)
    (hD1 : 1 ≤ D) (hDK : D ∣ 2 * (a : ℤ) + 3) (hE : 2 * Fn + D = (2 * (a : ℤ) + 3) * R ^ a) : False := by
  have hD2 : D ≤ 2 * (a : ℤ) + 3 := Int.le_of_dvd (by positivity) hDK
  have hid : D * (R - 1) ^ 2 + 2 = R ^ a * ((R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2) := by
    linear_combination ((R - 1) ^ 2 : ℤ) * hE - 2 * hFn
  have hN2 : R ^ 2 ≤ R ^ a := pow_le_pow_right₀ (by linarith) ha
  have hNpos : 0 < R ^ a := by positivity
  have hA : (2 : ℤ) ≤ a := by exact_mod_cast ha
  rcases lt_trichotomy R (2 * (a : ℤ) + 1) with h | h | h
  · -- bracket ≤ 0
    have hB : (R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2 ≤ 0 := by
      rcases eq_or_lt_of_le hR with h2 | h2
      · rw [← h2]; nlinarith
      · nlinarith
    have : R ^ a * ((R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hNpos.le hB
    nlinarith [sq_nonneg (R - 1)]
  · -- R = 2a+1: then D (R-1)^2 + 2 = 2 R^a
    have hid2 : D * (R - 1) ^ 2 + 2 = 2 * R ^ a := by rw [hid, h]; ring
    rcases eq_or_lt_of_le ha with h2 | h3
    · subst h2
      have hR5 : R = 5 := by rw [h]; norm_num
      subst hR5
      have hD3 : D = 3 := by nlinarith
      subst hD3
      norm_num at hDK
    · have hN3 : R ^ 3 ≤ R ^ a := pow_le_pow_right₀ (by linarith) h3
      have h4 : D * (R - 1) ^ 2 ≤ (R + 2) * (R - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
  · -- bracket ≥ R + 1
    have hB : R + 1 ≤ (R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2 := by nlinarith
    have h1 : R ^ a * (R + 1) ≤ R ^ a * ((R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2) :=
      mul_le_mul_of_nonneg_left hB hNpos.le
    have h2 : R ^ 2 * (R + 1) ≤ R ^ a * (R + 1) := mul_le_mul_of_nonneg_right hN2 (by linarith)
    have h3 : D * (R - 1) ^ 2 ≤ (R + 1) * (R - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith

/-- Prime powers: for `m = r^a`, `a ≥ 2`, `2 F(m) + D = (2 τ(m) + 1) m` with `1 ≤ D ≤ 2 τ(m) + 1` is impossible. -/
theorem primepow_none (r a D : ℕ) (hr : r.Prime) (ha : 2 ≤ a) (hD1 : 1 ≤ D) (hDK : D ∣ 2 * (r ^ a).divisors.card + 1)
    (hE : 2 * (∑ d ∈ (r ^ a).divisors, d * d.divisors.card) + D = (2 * (r ^ a).divisors.card + 1) * r ^ a) : False := by
  have hc : (r ^ a).divisors.card = a + 1 := by
    rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]
  have hF : (∑ d ∈ (r ^ a).divisors, d * d.divisors.card) = ∑ j ∈ Finset.range (a + 1), (j + 1) * r ^ j := by
    rw [Nat.divisors_prime_pow hr, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    have hcj : (r ^ j).divisors.card = j + 1 := by
      rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]
    simp [hcj, mul_comm]
  rw [hc, hF] at hE; rw [hc] at hDK
  have hcl := sum_closedP r a
  apply primepow_core r _ D a (by exact_mod_cast hr.two_le) ha hcl (by exact_mod_cast hD1)
    (by have := Int.natCast_dvd_natCast.mpr hDK; push_cast at this; exact this)
  have : ((2 * (∑ j ∈ Finset.range (a + 1), (j + 1) * r ^ j) + D : ℕ) : ℤ) = (((2 * (a + 1) + 1) * r ^ a : ℕ) : ℤ) := by
    rw [hE]
  push_cast at this ⊢; linarith


theorem sum_closedC (r e : ℕ) :
    ((r : ℤ) - 1) ^ 2 * (((∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j : ℕ)) : ℤ) =
      ((e : ℤ) + 1) * (r : ℤ) ^ 2 * (r : ℤ) ^ e - ((e : ℤ) + 2) * r * (r : ℤ) ^ e + 1 := by
  induction e with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [mul_add, ih]
    ring

theorem full_prime_powC {r e : ℕ} (hr : r.Prime) :
    (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) =
    ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := by
  rw [Nat.divisors_prime_pow hr, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  have hc : (r ^ j).divisors.card = j + 1 := by
    rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]
  simp [hc, mul_comm]

theorem full_mulC {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * d.divisors.card) =
    (∑ d ∈ m.divisors, d * d.divisors.card) * ∑ d ∈ n.divisors, d * d.divisors.card := by
  rw [h.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    x.val.1 * x.val.2 * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (f := fun x : ℕ × ℕ => x.1 * x.2 * (x.1 * x.2).divisors.card)]
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

/-- Core over `ℤ`: `2 F(r^a) F(s) = K r^a s - D` with `D ≥ 0`, `F(s) ≥ 1` gives `r^a ≤ 2 F(s) + (r-1)^2 D`. -/
theorem famC_core (R A N s Fs Fn K D : ℤ) (hFn : (R - 1) ^ 2 * Fn = (A + 1) * R ^ 2 * N - (A + 2) * R * N + 1)
    (hN : 0 < N) (hFs : 1 ≤ Fs) (hD : 0 ≤ D) (hE : 2 * (Fn * Fs) = K * (N * s) - D) :
    N ≤ 2 * Fs + (R - 1) ^ 2 * D := by
  have hid : 2 * Fs + (R - 1) ^ 2 * D =
      N * ((R - 1) ^ 2 * K * s - 2 * Fs * ((A + 1) * R ^ 2 - (A + 2) * R)) := by
    linear_combination ((R - 1) ^ 2 : ℤ) * hE - (2 * Fs : ℤ) * hFn
  have hpos : 0 < 2 * Fs + (R - 1) ^ 2 * D := by positivity
  set c := (R - 1) ^ 2 * K * s - 2 * Fs * ((A + 1) * R ^ 2 - (A + 2) * R)
  have hc : 1 ≤ c := by
    by_contra h; push Not at h
    have : N * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le (by omega)
    linarith
  nlinarith

/-- Family C: for `m = r^a s` (`r` prime, `r ∤ s`) and `2 F(m) + D = (2 τ(m) + 1) m`,
`r^a ≤ 2 F(s) + (r-1)^2 D`. -/
theorem famC (m r a s D : ℕ) (hr : r.Prime) (hrs : ¬ r ∣ s) (hm : m = r ^ a * s) (hs : 0 < s)
    (hE : 2 * (∑ d ∈ m.divisors, d * d.divisors.card) + D = (2 * m.divisors.card + 1) * m) :
    r ^ a ≤ 2 * (∑ d ∈ s.divisors, d * d.divisors.card) + (r - 1) ^ 2 * D := by
  have hcop : (r ^ a).Coprime s := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrs)
  rw [hm, full_mulC hcop, full_prime_powC hr] at hE
  set Fs := ∑ d ∈ s.divisors, d * d.divisors.card
  set Fn := ∑ j ∈ Finset.range (a + 1), (j + 1) * r ^ j with hFn
  have hFs : 1 ≤ Fs := by
    have := Finset.single_le_sum (f := fun d => d * d.divisors.card) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hs.ne')
    simp at this; omega
  have hcl := sum_closedC r a
  rw [← hFn] at hcl
  have hEZ : 2 * ((Fn : ℤ) * Fs) = ((2 * (r ^ a * s).divisors.card + 1 : ℕ) : ℤ) * ((r : ℤ) ^ a * s) - D := by
    have : ((2 * (Fn * Fs) + D : ℕ) : ℤ) = (((2 * (r ^ a * s).divisors.card + 1) * (r ^ a * s) : ℕ) : ℤ) := by
      rw [hE]
    push_cast at this ⊢; linarith
  have key := famC_core r a ((r : ℤ) ^ a) s Fs Fn _ D hcl (by have := hr.pos; positivity)
    (by exact_mod_cast hFs) (by positivity) hEZ
  have h1 : (1 : ℤ) ≤ r := by exact_mod_cast hr.one_lt.le
  have : (((r - 1 : ℕ) : ℤ)) = (r : ℤ) - 1 := by push_cast [Nat.cast_sub hr.one_lt.le]; ring
  have key' : ((r ^ a : ℕ) : ℤ) ≤ ((2 * Fs + (r - 1) ^ 2 * D : ℕ) : ℤ) := by
    push_cast [this]; exact key
  exact_mod_cast key'

/-- `F(r^a) ≡ 1 (mod r)`, so a prime power is coprime to its `F`. -/
theorem primepow_coprime (r a : ℕ) (hr : r.Prime) :
    (r ^ a).Coprime (∑ d ∈ (r ^ a).divisors, d * d.divisors.card) := by
  apply Nat.Coprime.pow_left
  rw [Nat.Prime.coprime_iff_not_dvd hr, full_prime_powC hr, Finset.sum_range_succ']
  intro h
  have h2 : r ∣ ∑ i ∈ Finset.range a, (i + 1 + 1) * r ^ (i + 1) :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (dvd_pow_self r (Nat.succ_ne_zero i)) _
  have h3 : r ∣ (0 + 1) * r ^ 0 := (Nat.dvd_add_right h2).mp h
  simp at h3
  exact hr.one_lt.ne' h3

/-- `ω(m) = 2` in step OeisA245211.conjecture.R1.H1.R2.H2.R1.H2, with the bound of family C at both primes. -/
def H1 : Prop := ∀ m p : ℕ, p.Prime → m.Coprime p → (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
  0 < m → (∀ r ℓ : ℕ, r.Prime → r ∣ (m*p) → ℓ.Prime → 2 < ℓ →
      (¬ ℓ * (ℓ-1) ∣ (m*p).factorization r + 1) ∧
      (ℓ ∣ (m*p).factorization r + 1 → (r : ZMod ℓ)^((m*p).factorization r + 1) ≠ 1)) →
  ¬ m.Coprime (∑ d ∈ m.divisors, d * d.divisors.card) → ¬ (2 * p + 1).Coprime m →
  2 * (∑ d ∈ m.divisors, d * d.divisors.card) < (2 * m.divisors.card + 1) * m →
  (2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card) ≤
    (2 * m.divisors.card + 1) * Nat.gcd m (∑ d ∈ m.divisors, d * d.divisors.card) →
  (∀ r e s : ℕ, r.Prime → ¬ r ∣ s → m = r ^ e * s →
    r ^ e ≤ 2 * (∑ d ∈ s.divisors, d * d.divisors.card) +
      (r - 1) ^ 2 * ((2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card))) →
  m.primeFactors.card = 2 → a (m*p) ≠ m*p

/-- `ω(m) ≥ 3` in step OeisA245211.conjecture.R1.H1.R2.H2.R1.H2, with the bound of family C at every prime. -/
def H2 : Prop := ∀ m p : ℕ, p.Prime → m.Coprime p → (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
  0 < m → (∀ r ℓ : ℕ, r.Prime → r ∣ (m*p) → ℓ.Prime → 2 < ℓ →
      (¬ ℓ * (ℓ-1) ∣ (m*p).factorization r + 1) ∧
      (ℓ ∣ (m*p).factorization r + 1 → (r : ZMod ℓ)^((m*p).factorization r + 1) ≠ 1)) →
  ¬ m.Coprime (∑ d ∈ m.divisors, d * d.divisors.card) → ¬ (2 * p + 1).Coprime m →
  2 * (∑ d ∈ m.divisors, d * d.divisors.card) < (2 * m.divisors.card + 1) * m →
  (2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card) ≤
    (2 * m.divisors.card + 1) * Nat.gcd m (∑ d ∈ m.divisors, d * d.divisors.card) →
  (∀ r e s : ℕ, r.Prime → ¬ r ∣ s → m = r ^ e * s →
    r ^ e ≤ 2 * (∑ d ∈ s.divisors, d * d.divisors.card) +
      (r - 1) ^ 2 * ((2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card))) →
  3 ≤ m.primeFactors.card → a (m*p) ≠ m*p

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 m p hp hmp hpow hm hs hc hA hlt hB ha
  have hE : 2 * (∑ d ∈ m.divisors, d * d.divisors.card) +
      ((2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card)) =
      (2 * m.divisors.card + 1) * m := by omega
  have hfam : ∀ r e s : ℕ, r.Prime → ¬ r ∣ s → m = r ^ e * s →
      r ^ e ≤ 2 * (∑ d ∈ s.divisors, d * d.divisors.card) +
        (r - 1) ^ 2 * ((2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card)) := by
    intro r e s hr hrs hms
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; omega
      · exact h
    exact famC m r e s _ hr hrs hms hs0 hE
  rcases Nat.lt_or_ge m.primeFactors.card 2 with hω | hω
  · exfalso
    have hm0 : m ≠ 0 := hm.ne'
    rcases Nat.lt_or_ge m.primeFactors.card 1 with h0 | h0
    · have hpf : m.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      have hm1 : m = 1 := by
        rcases Nat.primeFactors_eq_empty.mp hpf with h | h
        · exact absurd h hm0
        · exact h
      subst hm1
      exact hc (Nat.coprime_one_left _)
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show m.primeFactors.card = 1 by omega)
      have hrm : r ∈ m.primeFactors := by rw [hr]; exact Finset.mem_singleton_self r
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
      have huniq : ∀ {d : ℕ}, d.Prime → d ∣ m → d = r := by
        intro d hd hdm
        have : d ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdm, hm0⟩
        rw [hr] at this; exact Finset.mem_singleton.mp this
      have hmr := Nat.eq_prime_pow_of_unique_prime_dvd hm0 huniq
      generalize m.primeFactorsList.length = k at hmr
      subst hmr
      exact hc (primepow_coprime r k hrp)
  · rcases Nat.lt_or_ge m.primeFactors.card 3 with h3 | h3
    · exact h1 m p hp hmp hpow hm hs hc hA hlt hB hfam (by omega) ha
    · exact h2 m p hp hmp hpow hm hs hc hA hlt hB hfam h3 ha

end OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1_H2_R1
