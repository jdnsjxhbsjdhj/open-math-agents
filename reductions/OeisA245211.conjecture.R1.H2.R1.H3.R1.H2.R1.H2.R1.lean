import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

/-! Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H2.R1.H2 (mixed cofactors with at least three distinct primes, every prime above `4K`).
Removes `family7` (one large prime power): `m = r^e s` with `r` prime, `r ∤ s`, `r ∤ F(s)`,
`D ≥ 2 K s ((r-1)^2 K s + 4 F(s))` and `2 K m ≤ r D` (`D = K m - 4 F(m)`, `K = 4 τ(m) + 1`). For those no
`p, q ≥ 1` at all solve the equation: with `P = 2p+1 ≤ Q = 2q+1`, `P ≤ 2Km/D < r`, so `r^e ∣ Q`; writing
`Q = r^e w`, `(D P - K m) w = K s (P - 1)`, and the identity `(r-1)^2 D = r^e g - 4 F(s)` (from
`(r-1)^2 F(r^e) = (e+1) r^(e+2) - (e+2) r^(e+1) + 1`) gives `(r-1)^2 (D P - K m) = r^e c - 4 F(s) P` with
`c ≥ 1`, so `r^e < ((r-1)^2 K s + 4 F(s)) P`; with `D P < 2 K m` this forces `D < 2 K s ((r-1)^2 K s + 4 F(s))`.
Also removes `family0` (`K m ≤ 4 F(m)`: then `F (2p+1)(2q+1) > 4 F p q ≥ K m p q`) and `family8` (CRT): for
`m = a b` coprime, `w ≥ 1`, `w F(a) = a h + ρ` and `16 w K^3 gcd(m, F) m^2 + 8 F(b) ρ K m D ≤ a D^2` there is no solution:
`X = D P - K m` has `w X + 4 P F(b) ρ ≡ 0 (mod a)`, so `a ≤ w X + 4 P F(b) ρ`, while `m / gcd(m, X) ∣ Q` gives `X ≤ 4 K gcd(m, F) P^2`.
When no prime `r` of `m` divides `F(m / r^(v_r m))`, that is `gcd(m, F m) = 1` (as `F(r^e) ≡ 1 mod r`), the case is
proved here (`coprime_case`, three-factor argument): `F m ∣ K p q`, and three primes `r` of `m` give three factors
`F(r^(v_r m)) ≥ 2 r + 1 > K` of `F m`, while no three numbers above `K` have a product dividing `K p q` (`p ≠ q`
primes above `K / 2`, `K` odd). What remains is `gcd(m, F m) > 1` (some prime `r` of `m` divides `F(m / r^(v_r m))`),
split by `ω(m) = 3` (`H1`) and `ω(m) ≥ 4` (`H2`). `H2` also gets, proved here (`four_wise`), that of any four distinct
primes `r` of `m` one has `F(r^(v_r m)) ∣ K m`: a factor `F(r^v)` of `F m ∣ K m p q` not dividing `K m` is divisible by
`p` or `q`, and `p^3, q^3, p^2 q^2 ∤ K m p q`. -/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- copies of two lemmas of the module `R1.H2.R1.H3.R1`
lemma sum_closed' (r e : ℕ) :
    ((r : ℤ) - 1) ^ 2 * (((∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j : ℕ)) : ℤ) =
      ((e : ℤ) + 1) * (r : ℤ) ^ 2 * (r : ℤ) ^ e - ((e : ℤ) + 2) * r * (r : ℤ) ^ e + 1 := by
  induction e with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [mul_add, ih]
    ring

lemma sum_mod_r' (r e : ℕ) : ∃ M, ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j = r * M + 1 := by
  rw [Finset.sum_range_succ']
  refine ⟨∑ i ∈ Finset.range e, (i + 1 + 1) * r ^ i, ?_⟩
  rw [Finset.mul_sum]
  simp only [pow_succ, zero_add, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Family 7 core over `ℤ`: `N = r^e ∣ Q`, `P ≤ Q`, and `D ≥ 2 K s ((r-1)^2 K s + 4 F(s))` is impossible. -/
lemma family7_core (R E N s Fs Fn K P Q w : ℤ) (hR : 3 ≤ R) (hN : 0 < N) (hs : 0 < s) (hFs : 0 ≤ Fs)
    (hK : 0 < K) (hFn : (R - 1) ^ 2 * Fn = (E + 1) * R ^ 2 * N - (E + 2) * R * N + 1)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQw : Q = N * w)
    (Eq : (K * N * s - 4 * Fn * Fs) * P * Q = K * N * s * (P + Q - 1))
    (hb : 2 * K * s * ((R - 1) ^ 2 * K * s + 4 * Fs) ≤ K * N * s - 4 * Fn * Fs) : False := by
  set D := K * N * s - 4 * Fn * Fs with hDdef
  have hKs : 0 < K * s := mul_pos hK hs
  have hR1 : 0 < (R - 1) ^ 2 := by nlinarith
  have hA : 0 < (R - 1) ^ 2 * (K * s) := mul_pos hR1 hKs
  have hKNs : 0 < K * N * s := by have := mul_pos hK hN; exact mul_pos this hs
  have hbpos : 0 < 2 * K * s * ((R - 1) ^ 2 * K * s + 4 * Fs) := by
    have : 0 < (R - 1) ^ 2 * K * s + 4 * Fs := by nlinarith
    have : 0 < 2 * K * s := by nlinarith
    positivity
  have hDpos : 0 < D := by linarith
  have hw : 0 < w := by
    rcases lt_or_ge 0 w with h | h
    · exact h
    · nlinarith
  have hXw : (D * P - K * N * s) * w = K * s * (P - 1) := by
    have h1 : N * ((D * P - K * N * s) * w - K * s * (P - 1)) = 0 := by
      rw [hQw] at Eq; linear_combination Eq
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hN.ne'
    · linarith
  have hX : 0 < D * P - K * N * s := by
    have : 0 < (D * P - K * N * s) * w := by rw [hXw]; nlinarith
    exact pos_of_mul_pos_left this hw.le
  set c := ((R - 1) ^ 2 * K * s - 4 * Fs * ((E + 1) * R ^ 2 - (E + 2) * R)) * P - (R - 1) ^ 2 * K * s
    with hcdef
  have hid : (R - 1) ^ 2 * (D * P - K * N * s) = N * c - 4 * Fs * P := by
    rw [hcdef, hDdef]; linear_combination (-4 * Fs * P) * hFn
  have hc : 1 ≤ c := by
    by_contra hcon
    push Not at hcon
    have : N * c ≤ 0 := by nlinarith
    have : 0 < (R - 1) ^ 2 * (D * P - K * N * s) := mul_pos hR1 hX
    nlinarith
  have hNle : N ≤ (R - 1) ^ 2 * (K * s * (P - 1)) + 4 * Fs * P := by
    have h1 : N ≤ N * c := by nlinarith
    have h2 : D * P - K * N * s ≤ (D * P - K * N * s) * w := by nlinarith
    have h3 : (R - 1) ^ 2 * (D * P - K * N * s) ≤ (R - 1) ^ 2 * (K * s * (P - 1)) := by
      rw [← hXw]; exact mul_le_mul_of_nonneg_left h2 hR1.le
    linarith
  have hDP : D * P < 2 * (K * N * s) := by
    have h1 := mul_lt_mul_of_pos_left (show P + Q - 1 < 2 * Q by linarith) hKNs
    have : D * P * Q < 2 * (K * N * s) * Q := by
      have e1 : K * N * s * (2 * Q) = 2 * (K * N * s) * Q := by ring
      linarith
    exact lt_of_mul_lt_mul_right this (by linarith)
  have h4 : N * D ≤ ((R - 1) ^ 2 * (K * s * (P - 1)) + 4 * Fs * P) * D :=
    mul_le_mul_of_nonneg_right hNle hDpos.le
  have h5 : ((R - 1) ^ 2 * (K * s * (P - 1)) + 4 * Fs * P) * D < ((R - 1) ^ 2 * (K * s) + 4 * Fs) * (D * P) := by
    have e1 : ((R - 1) ^ 2 * (K * s) + 4 * Fs) * (D * P) - ((R - 1) ^ 2 * (K * s * (P - 1)) + 4 * Fs * P) * D =
        (R - 1) ^ 2 * (K * s) * D := by ring
    have : 0 < (R - 1) ^ 2 * (K * s) * D := mul_pos hA hDpos
    linarith
  have h6 : ((R - 1) ^ 2 * (K * s) + 4 * Fs) * (D * P) ≤ ((R - 1) ^ 2 * (K * s) + 4 * Fs) * (2 * (K * N * s)) := by
    have : 0 ≤ (R - 1) ^ 2 * (K * s) + 4 * Fs := by linarith
    exact mul_le_mul_of_nonneg_left hDP.le this
  have e2 : ((R - 1) ^ 2 * (K * s) + 4 * Fs) * (2 * (K * N * s)) = N * (2 * K * s * ((R - 1) ^ 2 * K * s + 4 * Fs)) := by
    ring
  have h7 : N * D < N * (2 * K * s * ((R - 1) ^ 2 * K * s + 4 * Fs)) := by linarith
  have := lt_of_mul_lt_mul_left h7 hN.le
  linarith

/-- With `P ≤ Q` the smaller cofactor is below `r` once `2 K m ≤ r D`. -/
lemma family7_small (D Km P Q R : ℤ) (hD : 0 < D) (hP : 1 ≤ P) (hPQ : P ≤ Q)
    (Eq : D * P * Q = Km * (P + Q - 1)) (hl : 2 * Km ≤ R * D) (hKm : 0 < Km) : P < R := by
  have : D * P * Q < 2 * Km * Q := by nlinarith
  have hDP : D * P < 2 * Km := lt_of_mul_lt_mul_right this (by linarith)
  have : D * P < R * D := by linarith
  nlinarith

theorem family7_le (r e s Fs K p q : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r) (hs : 0 < s) (hFs : ¬ r ∣ Fs)
    (hK : 1 ≤ K)
    (hb : 2 * K * s * ((r - 1) ^ 2 * K * s + 4 * Fs) + 4 * (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) * Fs ≤
      K * r ^ e * s)
    (hl : 2 * (K * r ^ e * s) + r * (4 * (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) * Fs) ≤
      r * (K * r ^ e * s))
    (hp : 1 ≤ p) (hpq : p ≤ q)
    (h : (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) * Fs * (2 * p + 1) * (2 * q + 1) =
      K * (r ^ e * s) * p * q) : False := by
  set Fn := ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j with hFndef
  have hFnZ := sum_closed' r e
  rw [← hFndef] at hFnZ
  have hZ : ((Fn : ℤ) * Fs * (2 * p + 1) * (2 * q + 1)) = K * ((r : ℤ) ^ e * s) * p * q := by
    exact_mod_cast h
  have Eq : ((K : ℤ) * r ^ e * s - 4 * Fn * Fs) * (2 * p + 1) * (2 * q + 1) =
      K * r ^ e * s * ((2 * p + 1) + (2 * q + 1) - 1) := by linear_combination (-4) * hZ
  have hbZ : 2 * (K : ℤ) * s * (((r : ℤ) - 1) ^ 2 * K * s + 4 * Fs) ≤ K * r ^ e * s - 4 * Fn * Fs := by
    have h1 : ((2 * K * s * ((r - 1) ^ 2 * K * s + 4 * Fs) + 4 * Fn * Fs : ℕ) : ℤ) ≤ ((K * r ^ e * s : ℕ) : ℤ) := by
      exact_mod_cast hb
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at h1
    linarith
  have hlZ : 2 * ((K : ℤ) * r ^ e * s) ≤ r * ((K : ℤ) * r ^ e * s - 4 * Fn * Fs) := by
    have h1 : ((2 * (K * r ^ e * s) + r * (4 * Fn * Fs) : ℕ) : ℤ) ≤ ((r * (K * r ^ e * s) : ℕ) : ℤ) := by
      exact_mod_cast hl
    push_cast at h1
    linarith
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
  have hKZ : (0 : ℤ) < K := by exact_mod_cast hK
  have hNZ : (0 : ℤ) < (r : ℤ) ^ e := by have := hr.pos; positivity
  have hr3Z : (3 : ℤ) ≤ r := by exact_mod_cast hr3
  have hR1 : (0 : ℤ) < ((r : ℤ) - 1) ^ 2 := by nlinarith
  have hDpos : (0 : ℤ) < K * r ^ e * s - 4 * Fn * Fs := by
    have h1 : (0 : ℤ) < ((r : ℤ) - 1) ^ 2 * K * s + 4 * Fs := by
      have := mul_pos (mul_pos hR1 hKZ) hsZ; positivity
    have : (0 : ℤ) < 2 * K * s * (((r : ℤ) - 1) ^ 2 * K * s + 4 * Fs) := by positivity
    linarith
  have hPr : ((2 * p + 1 : ℕ) : ℤ) < r := by
    push_cast
    exact family7_small _ (K * r ^ e * s) _ _ _ hDpos (by omega) (by omega) Eq hlZ
      (by positivity)
  have hPr' : 2 * p + 1 < r := by exact_mod_cast hPr
  -- `r^e ∣ 2q+1`
  have hcopFn : Nat.Coprime r Fn := by
    obtain ⟨M, hM⟩ := sum_mod_r' r e
    rw [← hFndef] at hM
    rw [hM, Nat.coprime_mul_left_add_right]; exact Nat.coprime_one_right r
  have hcopFs : Nat.Coprime r Fs := (Nat.Prime.coprime_iff_not_dvd hr).mpr hFs
  have hcopP : Nat.Coprime r (2 * p + 1) :=
    (Nat.Prime.coprime_iff_not_dvd hr).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hPr')
  have hcop : Nat.Coprime (r ^ e) (Fn * Fs * (2 * p + 1)) :=
    Nat.Coprime.pow_left e (Nat.Coprime.mul_right (Nat.Coprime.mul_right hcopFn hcopFs) hcopP)
  have hdvd : r ^ e ∣ Fn * Fs * (2 * p + 1) * (2 * q + 1) := by
    rw [h]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_mul_right _ _) K) p) q
  obtain ⟨w, hw⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have hwZ : ((2 * q + 1 : ℕ) : ℤ) = (r : ℤ) ^ e * w := by exact_mod_cast hw
  push_cast at hwZ
  exact family7_core r e (r ^ e) s Fs Fn K (2 * p + 1) (2 * q + 1) w (by exact_mod_cast hr3) hNZ hsZ
    (by positivity) hKZ (by rw [hFnZ]) (by omega) (by omega) hwZ Eq hbZ

theorem family7 (r e s Fs K p q : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r) (hs : 0 < s) (hFs : ¬ r ∣ Fs)
    (hK : 1 ≤ K)
    (hb : 2 * K * s * ((r - 1) ^ 2 * K * s + 4 * Fs) + 4 * (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) * Fs ≤
      K * r ^ e * s)
    (hl : 2 * (K * r ^ e * s) + r * (4 * (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) * Fs) ≤
      r * (K * r ^ e * s))
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j) * Fs * (2 * p + 1) * (2 * q + 1) ≠
      K * (r ^ e * s) * p * q := by
  intro h
  rcases le_total p q with hpq | hqp
  · exact family7_le r e s Fs K p q hr hr3 hs hFs hK hb hl hp hpq h
  · exact family7_le r e s Fs K q p hr hr3 hs hFs hK hb hl hq hqp (by linear_combination h)

/-- Family 7 in the form used by the remainder: `m = r^e s`, `r ∤ F(s)`, and the two size conditions. -/
theorem no_family7 (m r e s p q : ℕ) (hm0 : 0 < m) (hr : r.Prime) (hr3 : 3 ≤ r) (he : 0 < e) (hrs : ¬ r ∣ s)
    (hm : m = r ^ e * s) (hFs : ¬ r ∣ ∑ d ∈ s.divisors, d * d.divisors.card)
    (hA : 2 * (4 * m.divisors.card + 1) * s * ((r - 1) ^ 2 * (4 * m.divisors.card + 1) * s +
        4 * ∑ d ∈ s.divisors, d * d.divisors.card) +
      4 * (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) * (∑ d ∈ s.divisors, d * d.divisors.card) ≤
        (4 * m.divisors.card + 1) * r ^ e * s)
    (hB : 2 * ((4 * m.divisors.card + 1) * r ^ e * s) +
      r * (4 * (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) * (∑ d ∈ s.divisors, d * d.divisors.card)) ≤
        r * ((4 * m.divisors.card + 1) * r ^ e * s))
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hm; omega
    · exact h
  have hcop : (r ^ e).Coprime s := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrs)
  rw [OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.full_prime_pow hr] at hA hB
  rw [hm, OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.full_mul hcop,
    OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.full_prime_pow hr]
  rw [hm] at hA hB
  exact family7 r e s _ _ p q hr hr3 hs hFs (by omega) hA hB hp hq


/-- Family 0: `K m ≤ 4 F(m)` leaves no solution, since `F (2p+1)(2q+1) > 4 F p q`. -/
theorem family0 (Fm K m p q : ℕ) (h0 : K * m ≤ 4 * Fm) (hF : 0 < Fm) (_hp : 1 ≤ p) (_hq : 1 ≤ q) :
    Fm * (2 * p + 1) * (2 * q + 1) ≠ K * m * p * q := by
  intro h
  have h1 : K * m * (p * q) ≤ 4 * Fm * (p * q) := Nat.mul_le_mul_right _ h0
  have h2 : 4 * Fm * (p * q) < Fm * (2 * p + 1) * (2 * q + 1) := by nlinarith
  have : K * m * p * q = K * m * (p * q) := by ring
  omega

/-- Family 8 core (CRT): `m = a b`, `w F(a) = a h + ρ`, `D + 4 F = K m`, `P ≤ Q` and the size condition
exclude `D P Q = K m (P + Q - 1)`. -/
theorem family8_core (m a b Fa Fb K D G w h ρ P Q : ℕ) (hm : m = a * b) (ha : 0 < a) (hb0 : 0 < b)
    (hK : 0 < K) (hw1 : 0 < w) (hw : w * Fa = a * h + ρ) (hG : G = Nat.gcd m (Fa * Fb)) (hD : D + 4 * (Fa * Fb) = K * m)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (Eq : D * P * Q = K * m * (P + Q - 1))
    (hb : 16 * w * K ^ 3 * G * m ^ 2 + 8 * Fb * ρ * K * m * D ≤ a * D ^ 2) : False := by
  have hm0 : 0 < m := by rw [hm]; positivity
  have hQ : 0 < Q := by omega
  -- `K m < D P`
  have hEqZ : (D : ℤ) * P * Q = K * m * (P + Q - 1) := by
    have h1 : ((D * P * Q : ℕ) : ℤ) = ((K * m * (P + Q - 1) : ℕ) : ℤ) := by rw [Eq]
    push_cast [Nat.cast_sub (show 1 ≤ P + Q by omega)] at h1
    exact h1
  have hlt : K * m < D * P := by
    have hKm : (0 : ℤ) < K * m := by positivity
    have hP2 : (2 : ℤ) ≤ P := by exact_mod_cast hP
    have hP1 : (1 : ℤ) ≤ (P : ℤ) - 1 := by linarith
    have e : (D : ℤ) * P * Q - K * m * Q = K * m * ((P : ℤ) - 1) := by linear_combination hEqZ
    have : (0 : ℤ) < K * m * ((P : ℤ) - 1) := by positivity
    have : ((K : ℤ) * m) * Q < (D * P) * Q := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  obtain ⟨X, hX⟩ : ∃ X, D * P = K * m + X := ⟨D * P - K * m, by omega⟩
  have hX0 : 0 < X := by omega
  have hXQZ : (X : ℤ) * Q = K * m * (P - 1) := by
    have : ((D * P : ℕ) : ℤ) = ((K * m + X : ℕ) : ℤ) := by rw [hX]
    push_cast at this; linear_combination hEqZ - (Q : ℤ) * this
  have hXFZ : (X : ℤ) + 4 * (Fa * Fb) * P = K * m * (P - 1) := by
    have h1 : ((D * P : ℕ) : ℤ) = ((K * m + X : ℕ) : ℤ) := by rw [hX]
    have h2 : ((D + 4 * (Fa * Fb) : ℕ) : ℤ) = ((K * m : ℕ) : ℤ) := by rw [hD]
    push_cast at h1 h2; linear_combination (-1 : ℤ) * h1 + (P : ℤ) * h2
  -- natural-number forms
  obtain ⟨P1, rfl⟩ : ∃ P1, P = P1 + 1 := ⟨P - 1, by omega⟩
  have hXQ : X * Q = K * m * P1 := by
    have : ((X * Q : ℕ) : ℤ) = ((K * m * P1 : ℕ) : ℤ) := by
      push_cast at hXQZ ⊢; linear_combination hXQZ
    exact_mod_cast this
  have hXF : X + 4 * (Fa * Fb) * (P1 + 1) = K * m * P1 := by
    have : ((X + 4 * (Fa * Fb) * (P1 + 1) : ℕ) : ℤ) = ((K * m * P1 : ℕ) : ℤ) := by
      push_cast at hXFZ ⊢; linear_combination hXFZ
    exact_mod_cast this
  -- the gcd `d = gcd m X` bounds `X`
  set d := Nat.gcd m X with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hm0
  have hmd : m / d ∣ Q := by
    have hcop : Nat.Coprime (m / d) (X / d) := Nat.coprime_div_gcd_div_gcd hd0
    apply hcop.dvd_of_dvd_mul_left
    have h1 : m ∣ X * Q := ⟨K * P1, by rw [hXQ]; ring⟩
    have em : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m X)).symm
    have eX : X = d * (X / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m X)).symm
    rw [em, eX, mul_assoc] at h1
    exact Nat.dvd_of_mul_dvd_mul_left hd0 h1
  have hmd0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m X)) hd0
  have hXle : X ≤ K * d * P1 := by
    have hQge : m / d ≤ Q := Nat.le_of_dvd hQ hmd
    have em : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m X)).symm
    have h1 : X * (m / d) ≤ X * Q := Nat.mul_le_mul_left _ hQge
    have h2 : X * (m / d) ≤ (K * d * P1) * (m / d) := by
      calc X * (m / d) ≤ X * Q := h1
        _ = K * m * P1 := hXQ
        _ = K * (d * (m / d)) * P1 := by rw [← em]
        _ = (K * d * P1) * (m / d) := by ring
    exact Nat.le_of_mul_le_mul_right h2 hmd0
  have hdle : d ≤ G * (4 * (P1 + 1)) := by
    have hd1 : d ∣ m * (K * P1) := Dvd.dvd.mul_right (Nat.gcd_dvd_left m X) _
    have hd2 : d ∣ (Fa * Fb) * (4 * (P1 + 1)) := by
      have h3 : d ∣ X + 4 * (Fa * Fb) * (P1 + 1) := by
        rw [hXF, show K * m * P1 = m * (K * P1) by ring]; exact hd1
      have h4 := (Nat.dvd_add_right (Nat.gcd_dvd_right m X)).mp h3
      rwa [show 4 * (Fa * Fb) * (P1 + 1) = (Fa * Fb) * (4 * (P1 + 1)) by ring] at h4
    have hd3 : d ∣ m * (4 * (P1 + 1)) := Dvd.dvd.mul_right (Nat.gcd_dvd_left m X) _
    have h5 : d ∣ Nat.gcd (m * (4 * (P1 + 1))) ((Fa * Fb) * (4 * (P1 + 1))) := Nat.dvd_gcd hd3 hd2
    rw [Nat.gcd_mul_right, ← hG] at h5
    exact Nat.le_of_dvd (by rw [hG]; exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hm0) (by omega)) h5
  -- the CRT step: `a ∣ w X + 4 P F(b) ρ`
  have hcrt : a ≤ w * X + 4 * (P1 + 1) * Fb * ρ := by
    have hZ : (a : ℤ) * (w * K * b * P1 - 4 * (P1 + 1) * Fb * h) = w * X + 4 * (P1 + 1) * Fb * ρ := by
      have h1 : ((X + 4 * (Fa * Fb) * (P1 + 1) : ℕ) : ℤ) = ((K * m * P1 : ℕ) : ℤ) := by rw [hXF]
      have h2 : ((w * Fa : ℕ) : ℤ) = ((a * h + ρ : ℕ) : ℤ) := by rw [hw]
      have h3 : ((m : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) := by rw [hm]
      push_cast at h1 h2 h3
      rw [h3] at h1
      linear_combination (-(w : ℤ)) * h1 + (4 * (P1 + 1) * Fb : ℤ) * h2
    have hpos : (0 : ℤ) < w * X + 4 * (P1 + 1) * Fb * ρ := by
      have : (0 : ℤ) < w * X := by positivity
      have : (0 : ℤ) ≤ 4 * (P1 + 1) * Fb * ρ := by positivity
      linarith
    have hc : (1 : ℤ) ≤ w * K * b * P1 - 4 * (P1 + 1) * Fb * h := by
      by_contra hc; push Not at hc
      have : (a : ℤ) * (w * K * b * P1 - 4 * (P1 + 1) * Fb * h) ≤ 0 := by
        have : (w * K * b * P1 - 4 * (P1 + 1) * Fb * h : ℤ) ≤ 0 := by omega
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      linarith
    have : (a : ℤ) ≤ w * X + 4 * (P1 + 1) * Fb * ρ := by nlinarith
    exact_mod_cast this
  -- sizes
  have hDP : D * (P1 + 1) + 1 ≤ 2 * (K * m) := by
    have h1 : (D : ℤ) * (P1 + 1) * Q < 2 * (K * m) * Q := by
      push_cast at hEqZ
      have hKm : (0 : ℤ) < K * m := by positivity
      have hQP : (0 : ℤ) < (Q : ℤ) - P1 := by
        have : P1 + 1 ≤ Q := hPQ
        have : ((P1 + 1 : ℕ) : ℤ) ≤ Q := by exact_mod_cast this
        push_cast at this; linarith
      have : (0 : ℤ) < K * m * ((Q : ℤ) - P1) := mul_pos hKm hQP
      linarith
    have := lt_of_mul_lt_mul_right h1 (by positivity)
    have : D * (P1 + 1) < 2 * (K * m) := by exact_mod_cast this
    omega
  have hmain : a ≤ 4 * w * K * G * (P1 * (P1 + 1)) + 4 * (P1 + 1) * Fb * ρ := by
    have h1 : w * X ≤ w * (K * (G * (4 * (P1 + 1))) * P1) :=
      Nat.mul_le_mul_left _ (hXle.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdle)))
    have : w * (K * (G * (4 * (P1 + 1))) * P1) = 4 * w * K * G * (P1 * (P1 + 1)) := by ring
    omega
  -- `a D^2 ≤ 4wKG (PD)^2 + 4 F(b) ρ D (PD)` against `hb` with `PD + 1 ≤ 2Km`
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0] at hlt; omega
    · exact h0
  set T := D * (P1 + 1) with hT
  have hA : a * D ^ 2 ≤ 4 * w * K * G * T ^ 2 + 4 * Fb * ρ * D * T := by
    have h1 : a * D ^ 2 ≤ (4 * w * K * G * (P1 * (P1 + 1)) + 4 * (P1 + 1) * Fb * ρ) * D ^ 2 :=
      Nat.mul_le_mul_right _ hmain
    have h2 : (4 * w * K * G * (P1 * (P1 + 1)) + 4 * (P1 + 1) * Fb * ρ) * D ^ 2 ≤
        4 * w * K * G * T ^ 2 + 4 * Fb * ρ * D * T := by
      rw [hT]
      have : P1 * (P1 + 1) ≤ (P1 + 1) * (P1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ P1)
      have e1 : (4 * w * K * G * (P1 * (P1 + 1)) + 4 * (P1 + 1) * Fb * ρ) * D ^ 2 =
          4 * w * K * G * (P1 * (P1 + 1)) * D ^ 2 + 4 * Fb * ρ * D * (D * (P1 + 1)) := by ring
      have e2 : 4 * w * K * G * (D * (P1 + 1)) ^ 2 = 4 * w * K * G * ((P1 + 1) * (P1 + 1)) * D ^ 2 := by ring
      rw [e1, e2]
      have := Nat.mul_le_mul_right (D ^ 2) (Nat.mul_le_mul_left (4 * w * K * G) this)
      omega
    exact h1.trans h2
  have hB : 4 * w * K * G * (T + 1) ^ 2 + 4 * Fb * ρ * D * (T + 1) ≤ a * D ^ 2 := by
    have h1 : (T + 1) ^ 2 ≤ (2 * (K * m)) ^ 2 := Nat.pow_le_pow_left hDP 2
    have h2 : 4 * w * K * G * (T + 1) ^ 2 ≤ 4 * w * K * G * (2 * (K * m)) ^ 2 := Nat.mul_le_mul_left _ h1
    have h3 : 4 * Fb * ρ * D * (T + 1) ≤ 4 * Fb * ρ * D * (2 * (K * m)) := Nat.mul_le_mul_left _ hDP
    have e1 : 16 * w * K ^ 3 * G * m ^ 2 = 4 * w * K * G * (2 * (K * m)) ^ 2 := by ring
    have e2 : 8 * Fb * ρ * K * m * D = 4 * Fb * ρ * D * (2 * (K * m)) := by ring
    omega
  -- so `4wKG (2T+1) + 4 F(b) ρ D ≤ 0`
  have hC : 4 * w * K * G * (2 * T + 1) + 4 * Fb * ρ * D ≤ 0 := by
    have e : 4 * w * K * G * (T + 1) ^ 2 + 4 * Fb * ρ * D * (T + 1) =
        (4 * w * K * G * T ^ 2 + 4 * Fb * ρ * D * T) + (4 * w * K * G * (2 * T + 1) + 4 * Fb * ρ * D) := by ring
    omega
  have hwKG : 4 * w * K * G * (2 * T + 1) = 0 := by omega
  have hFr : 4 * Fb * ρ * D = 0 := by omega
  have hz : 4 * w * K * G * T ^ 2 + 4 * Fb * ρ * D * T = 0 := by
    have e1 : 4 * w * K * G * T ^ 2 = 0 := by
      rcases Nat.eq_zero_or_pos (4 * w * K * G) with h | h
      · rw [h]; ring
      · have : 0 < 4 * w * K * G * (2 * T + 1) := by positivity
        omega
    have e2 : 4 * Fb * ρ * D * T = 0 := by rw [hFr]; ring
    omega
  have : 0 < a * D ^ 2 := by positivity
  omega

/-- Family 0 for the parent equation. -/
theorem no_family0 (m p q : ℕ) (hm0 : 0 < m)
    (h0 : (4 * m.divisors.card + 1) * m ≤ 4 * ∑ d ∈ m.divisors, d * d.divisors.card)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  have hF : 0 < ∑ d ∈ m.divisors, d * d.divisors.card := by
    have := Finset.single_le_sum (f := fun d => d * d.divisors.card) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hm0.ne')
    simp at this; omega
  exact family0 _ _ _ _ _ h0 hF hp hq

lemma sol_eq (Fm K m p q : ℕ) (hD : 4 * Fm < K * m) (h : Fm * (2 * p + 1) * (2 * q + 1) = K * m * p * q) :
    (K * m - 4 * Fm) * (2 * p + 1) * (2 * q + 1) = K * m * ((2 * p + 1) + (2 * q + 1) - 1) := by
  have hZ : ((Fm * (2 * p + 1) * (2 * q + 1) : ℕ) : ℤ) = ((K * m * p * q : ℕ) : ℤ) := by rw [h]
  push_cast at hZ
  have : (((K * m - 4 * Fm) * (2 * p + 1) * (2 * q + 1) : ℕ) : ℤ) =
      ((K * m * ((2 * p + 1) + (2 * q + 1) - 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hD.le, Nat.cast_sub (show 1 ≤ (2 * p + 1) + (2 * q + 1) by omega)]
    linear_combination (-4 : ℤ) * hZ
  exact_mod_cast this

/-- Family 8 (CRT) for the parent equation. -/
theorem no_family8 (m a b w h ρ p q : ℕ) (hm0 : 0 < m) (hcop : a.Coprime b) (hm : m = a * b)
    (hw1 : 0 < w) (hw : w * (∑ d ∈ a.divisors, d * d.divisors.card) = a * h + ρ)
    (hD : 4 * (∑ d ∈ m.divisors, d * d.divisors.card) < (4 * m.divisors.card + 1) * m)
    (hb : 16 * w * (4 * m.divisors.card + 1) ^ 3 * Nat.gcd m (∑ d ∈ m.divisors, d * d.divisors.card) * m ^ 2 +
        8 * (∑ d ∈ b.divisors, d * d.divisors.card) * ρ * (4 * m.divisors.card + 1) * m *
          ((4 * m.divisors.card + 1) * m - 4 * (∑ d ∈ m.divisors, d * d.divisors.card)) ≤
      a * ((4 * m.divisors.card + 1) * m - 4 * (∑ d ∈ m.divisors, d * d.divisors.card)) ^ 2)
    (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hFm : (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ d ∈ a.divisors, d * d.divisors.card) * (∑ d ∈ b.divisors, d * d.divisors.card) := by
    rw [hm]; exact OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.full_mul hcop
  intro hsol
  have key : ∀ p q : ℕ, 1 ≤ p → p ≤ q →
      (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) =
        (4 * m.divisors.card + 1) * m * p * q → False := by
    intro p q hp hpq hs
    have E := sol_eq _ _ _ _ _ hD hs
    refine family8_core m a b _ _ (4 * m.divisors.card + 1) _ (Nat.gcd m (∑ d ∈ m.divisors, d * d.divisors.card))
      w h ρ (2 * p + 1) (2 * q + 1) hm ha hb0 (by omega) hw1 hw (by rw [hFm]) ?_ (by omega) (by omega) E hb
    rw [← hFm]; omega
  rcases le_total p q with hpq | hqp
  · exact key p q hp hpq hsol
  · exact key q p hq hqp (by linear_combination hsol)
/-- Two numbers above `K`, both divisible by `ℓ`, whose product divides `K ℓ o`. -/
theorem two_same (K l o X Y : ℕ) (hl : l.Prime) (ho : o.Prime) (hlo : l ≠ o) (hK : Odd K)
    (hKl : K < 2 * l) (hX : K < X) (hY : K < Y) (hlX : l ∣ X) (hlY : l ∣ Y)
    (hdvd : X * Y ∣ K * (l * o)) : False := by
  obtain ⟨x, rfl⟩ := hlX
  obtain ⟨y, rfl⟩ := hlY
  have h1 : l * (x * y) ∣ K * o := by
    have e1 : l * x * (l * y) = l * (l * (x * y)) := by ring
    have e2 : K * (l * o) = l * (K * o) := by ring
    rw [e1, e2] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hl.pos hdvd
  have hlK : l ∣ K := by
    have : l ∣ K * o := (Dvd.intro _ rfl).trans h1
    rcases (Nat.Prime.dvd_mul hl).mp this with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl ho).mp h) hlo
  obtain ⟨c, hc⟩ := hlK
  have hl2 := hl.two_le
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · subst hc; rw [mul_zero] at hK; exact absurd hK (by decide)
    · rfl
    · exfalso; rw [hc] at hKl; nlinarith
  subst hc1
  rw [mul_one] at hc
  subst hc
  have h2 : x * y ∣ o := Nat.dvd_of_mul_dvd_mul_left hl.pos h1
  have hx : 1 < x := by
    by_contra h; push Not at h; interval_cases x <;> omega
  have hy : 1 < y := by
    by_contra h; push Not at h; interval_cases y <;> omega
  rcases (Nat.dvd_prime ho).mp h2 with h | h
  · have : 1 < x * y := Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl hx⟩
    omega
  · exact Nat.not_prime_mul (by omega) (by omega) (h ▸ ho)

/-- No three numbers above `K` have a product dividing `K p q`, for distinct primes `p, q > K/2` and `K` odd. -/
theorem three_impossible (K p q A₁ A₂ A₃ : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hK : Odd K)
    (hKp : K < 2 * p) (hKq : K < 2 * q) (h₁ : K < A₁) (h₂ : K < A₂) (h₃ : K < A₃)
    (hdvd : A₁ * A₂ * A₃ ∣ K * (p * q)) : False := by
  have hK0 : 0 < K := hK.pos
  have lab : ∀ A : ℕ, K < A → A ∣ K * (p * q) → p ∣ A ∨ q ∣ A := by
    intro A hA hAd
    by_contra hcon
    push Not at hcon
    have hcp : A.Coprime p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcon.1))
    have hcq : A.Coprime q := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hcon.2))
    have hAK : A ∣ K := (Nat.Coprime.mul_right hcp hcq).dvd_of_dvd_mul_right hAd
    exact absurd (Nat.le_of_dvd hK0 hAK) (by omega)
  have d12 : A₁ * A₂ ∣ K * (p * q) := (Dvd.intro A₃ rfl).trans hdvd
  have d13 : A₁ * A₃ ∣ K * (p * q) := (Dvd.intro A₂ (by ring)).trans hdvd
  have d23 : A₂ * A₃ ∣ K * (p * q) := (Dvd.intro A₁ (by ring)).trans hdvd
  have d1 : A₁ ∣ K * (p * q) := (Dvd.intro A₂ rfl).trans d12
  have d2 : A₂ ∣ K * (p * q) := (Dvd.intro_left A₁ rfl).trans d12
  have d3 : A₃ ∣ K * (p * q) := (Dvd.intro_left A₁ rfl).trans d13
  have swap : ∀ X Y : ℕ, X * Y ∣ K * (p * q) → X * Y ∣ K * (q * p) := by
    intro X Y h; rwa [mul_comm q p]
  rcases lab A₁ h₁ d1 with a | a <;> rcases lab A₂ h₂ d2 with b | b
  · exact two_same K p q A₁ A₂ hp hq hpq hK hKp h₁ h₂ a b d12
  · rcases lab A₃ h₃ d3 with c | c
    · exact two_same K p q A₁ A₃ hp hq hpq hK hKp h₁ h₃ a c d13
    · exact two_same K q p A₂ A₃ hq hp hpq.symm hK hKq h₂ h₃ b c (swap _ _ d23)
  · rcases lab A₃ h₃ d3 with c | c
    · exact two_same K p q A₂ A₃ hp hq hpq hK hKp h₂ h₃ b c d23
    · exact two_same K q p A₁ A₃ hq hp hpq.symm hK hKq h₁ h₃ a c (swap _ _ d13)
  · exact two_same K q p A₁ A₂ hq hp hpq.symm hK hKq h₁ h₂ a b (swap _ _ d12)


open ArithmeticFunction in
theorem F_prod (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, d * d.divisors.card =
      ∏ r ∈ m.primeFactors, ∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card := by
  have key : ∀ n : ℕ, ((pmul ArithmeticFunction.id (ArithmeticFunction.sigma 0)) * ArithmeticFunction.zeta) n = ∑ d ∈ n.divisors, d * d.divisors.card := by
    intro n
    have h := coe_mul_zeta_apply (f := pmul ArithmeticFunction.id (ArithmeticFunction.sigma 0)) (x := n)
    rw [natCoe_nat] at h
    rw [h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pmul_apply, id_apply, sigma_zero_apply]
  have hf : IsMultiplicative ((pmul ArithmeticFunction.id (ArithmeticFunction.sigma 0)) * ArithmeticFunction.zeta) :=
    (isMultiplicative_id.pmul (isMultiplicative_sigma)).mul isMultiplicative_zeta
  rw [← key, hf.multiplicative_factorization _ hm, Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_congr rfl fun r _ => key _

theorem F_pow_ge (r e : ℕ) (hr : r.Prime) (he : 0 < e) :
    2 * r + 1 ≤ ∑ d ∈ (r ^ e).divisors, d * d.divisors.card := by
  rw [OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.full_prime_pow hr]
  have hsub : Finset.range 2 ⊆ Finset.range (e + 1) := Finset.range_subset_range.mpr (by omega)
  have h2 : ∑ j ∈ Finset.range 2, (j + 1) * r ^ j = 2 * r + 1 := by
    simp [Finset.sum_range_succ]; ring
  rw [← h2]
  exact Finset.sum_le_sum_of_subset hsub



lemma F_split (m r : ℕ) (hr : r.Prime) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card) *
        (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card) := by
  have hcop : (r ^ m.factorization r).Coprime (m / r ^ m.factorization r) :=
    (Nat.coprime_ordCompl hr hm).pow_left _
  have h := OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.full_mul hcop
  rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd m r)] at h

lemma F_pp_not_dvd (r e : ℕ) (hr : r.Prime) :
    ¬ r ∣ ∑ d ∈ (r ^ e).divisors, d * d.divisors.card := by
  rw [OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.full_prime_pow hr]
  obtain ⟨M, hM⟩ := OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1.sum_mod_r r e
  rw [hM]
  intro h
  have h1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_right r M)).mp h
  exact hr.one_lt.ne' (Nat.dvd_one.mp h1)

/-- The `gcd (m, F m) = 1` half: when no prime `r` of `m` divides `F(m / r^(v_r m))`, `F m` is coprime to `m`,
so `F m ∣ K p q`; three primes of `m` give three factors `F(r^(v_r m)) ≥ 2 r + 1 > K`, impossible. -/
theorem coprime_case (m p q : ℕ) (hm0 : 0 < m)
    (hsp : ∀ r ∈ m.primeFactors, ¬ r ∣ (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card))
    (hcard : 3 ≤ m.primeFactors.card)
    (hrm : ∀ r ∈ m.primeFactors, 2 * m.divisors.card < r)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hτp : 2 * m.divisors.card < p) (hτq : 2 * m.divisors.card < q) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  intro hsol
  have hcop : Nat.Coprime m (∑ d ∈ m.divisors, d * d.divisors.card) := by
    apply Nat.coprime_of_dvd
    intro k hk hkm hkF
    have hkmem : k ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkm, hm0.ne'⟩
    rw [F_split m k hk hm0.ne'] at hkF
    rcases (Nat.Prime.dvd_mul hk).mp hkF with h | h
    · exact F_pp_not_dvd k _ hk h
    · exact hsp k hkmem h
  have hdvd : (∑ d ∈ m.divisors, d * d.divisors.card) ∣ (4 * m.divisors.card + 1) * (p * q) := by
    have h1 : (∑ d ∈ m.divisors, d * d.divisors.card) ∣ (4 * m.divisors.card + 1) * (p * q) * m := by
      refine ⟨(2 * p + 1) * (2 * q + 1), ?_⟩
      symm; rw [← mul_assoc, hsol]; ring
    exact hcop.symm.dvd_of_dvd_mul_right h1
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < m.primeFactors.card)
  have hsub : ({a, b, c} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hprod := Finset.prod_dvd_prod_of_subset _ _
    (fun r => ∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card) hsub
  rw [← F_prod m hm0.ne', Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, ← mul_assoc] at hprod
  have hge : ∀ r ∈ m.primeFactors,
      4 * m.divisors.card + 1 < ∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < m.factorization r :=
      hrp.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hr)
    have := F_pow_ge r _ hrp hpos
    have := hrm r hr
    omega
  exact three_impossible (4 * m.divisors.card + 1) p q _ _ _ hp hq hpq ⟨2 * m.divisors.card, by ring⟩
    (by omega) (by omega) (hge a ha) (hge b hb) (hge c hc) (hprod.trans hdvd)

/-- Three numbers divisible by the prime `l` cannot have a product dividing `K m l o` (`l ∤ m`, `l ≠ o`, `K < 2 l`). -/
theorem three_share (K m l o X Y Z W : ℕ) (hK : 0 < K) (hl : l.Prime) (ho : o.Prime) (hlo : l ≠ o)
    (hlm : ¬ l ∣ m) (hKl : K < 2 * l) (a : l ∣ X) (b : l ∣ Y) (c : l ∣ Z)
    (h : X * Y * Z * W ∣ K * m * (l * o)) : False := by
  obtain ⟨x, rfl⟩ := a
  obtain ⟨y, rfl⟩ := b
  obtain ⟨z, rfl⟩ := c
  have h1 : l * (l ^ 2 * (x * y * z * W)) ∣ l * (K * (m * o)) := by
    have e1 : l * x * (l * y) * (l * z) * W = l * (l ^ 2 * (x * y * z * W)) := by ring
    have e2 : K * m * (l * o) = l * (K * (m * o)) := by ring
    rwa [e1, e2] at h
  have h2 : l ^ 2 ∣ K * (m * o) :=
    (Dvd.intro _ rfl).trans (Nat.dvd_of_mul_dvd_mul_left hl.pos h1)
  have hcm : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd hl).mpr hlm
  have hco : Nat.Coprime l o := (Nat.coprime_primes hl ho).mpr hlo
  have hc : Nat.Coprime (l ^ 2) (m * o) := (hcm.mul_right hco).pow_left 2
  have h3 : l ^ 2 ≤ K := Nat.le_of_dvd hK (hc.dvd_of_dvd_mul_right h2)
  have := hl.two_le
  nlinarith

/-- Two numbers divisible by `l` and two divisible by `o` cannot have a product dividing `K m l o`. -/
theorem two_two (K m l o X Y Z W : ℕ) (hK : 0 < K) (hl : l.Prime) (ho : o.Prime) (_hlo : l ≠ o)
    (hlm : ¬ l ∣ m) (hom : ¬ o ∣ m) (hKl : K < 2 * l) (a : l ∣ X) (b : l ∣ Y) (c : o ∣ Z) (d : o ∣ W)
    (h : X * Y * Z * W ∣ K * m * (l * o)) : False := by
  obtain ⟨x, rfl⟩ := a
  obtain ⟨y, rfl⟩ := b
  obtain ⟨z, rfl⟩ := c
  obtain ⟨w, rfl⟩ := d
  have hlo0 : 0 < l * o := Nat.mul_pos hl.pos ho.pos
  have h1 : (l * o) * ((l * o) * (x * y * z * w)) ∣ (l * o) * (K * m) := by
    have e1 : l * x * (l * y) * (o * z) * (o * w) = (l * o) * ((l * o) * (x * y * z * w)) := by ring
    have e2 : K * m * (l * o) = (l * o) * (K * m) := by ring
    rwa [e1, e2] at h
  have h2 : l * o ∣ K * m := (Dvd.intro _ rfl).trans (Nat.dvd_of_mul_dvd_mul_left hlo0 h1)
  have hc : Nat.Coprime (l * o) m :=
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlm) ((Nat.Prime.coprime_iff_not_dvd ho).mpr hom)
  have h3 : l * o ≤ K := Nat.le_of_dvd hK (hc.dvd_of_dvd_mul_right h2)
  have := ho.two_le
  nlinarith

/-- Of four factors of `K m p q`, whose product divides it, one divides `K m` (`p ≠ q` primes not dividing `m`,
`K < 2 p`, `K < 2 q`): a factor not dividing `K m` is divisible by `p` or `q`, and `p^3`, `q^3`, `p^2 q^2` do not
divide `K m p q`. -/
theorem four_impossible (K m p q X1 X2 X3 X4 : ℕ) (hK : 0 < K) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) (hKp : K < 2 * p) (hKq : K < 2 * q)
    (h : X1 * X2 * X3 * X4 ∣ K * m * (p * q))
    (n1 : ¬ X1 ∣ K * m) (n2 : ¬ X2 ∣ K * m) (n3 : ¬ X3 ∣ K * m) (n4 : ¬ X4 ∣ K * m) : False := by
  have lab : ∀ Y : ℕ, Y ∣ K * m * (p * q) → ¬ Y ∣ K * m → p ∣ Y ∨ q ∣ Y := by
    intro Y hY hn
    by_contra hcon
    push Not at hcon
    have hcp : Y.Coprime p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcon.1)
    have hcq : Y.Coprime q := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hcon.2)
    exact hn ((Nat.Coprime.mul_right hcp hcq).dvd_of_dvd_mul_right hY)
  have d1 : X1 ∣ K * m * (p * q) := (Dvd.intro (X2 * X3 * X4) (by ring)).trans h
  have d2 : X2 ∣ K * m * (p * q) := (Dvd.intro (X1 * X3 * X4) (by ring)).trans h
  have d3 : X3 ∣ K * m * (p * q) := (Dvd.intro (X1 * X2 * X4) (by ring)).trans h
  have d4 : X4 ∣ K * m * (p * q) := (Dvd.intro (X1 * X2 * X3) (by ring)).trans h
  rcases lab X1 d1 n1 with a1 | a1 <;> rcases lab X2 d2 n2 with a2 | a2 <;>
    rcases lab X3 d3 n3 with a3 | a3 <;> rcases lab X4 d4 n4 with a4 | a4 <;>
  first
    | exact three_share K m p q X1 X2 X3 X4 hK hp hq hpq hpm hKp a1 a2 a3 h
    | exact three_share K m q p X1 X2 X3 X4 hK hq hp hpq.symm hqm hKq a1 a2 a3 (by rw [mul_comm q p]; exact h)
    | exact three_share K m p q X1 X2 X4 X3 hK hp hq hpq hpm hKp a1 a2 a4 (by rw [show X1*X2*X4*X3 = X1*X2*X3*X4 by ring]; exact h)
    | exact three_share K m q p X1 X2 X4 X3 hK hq hp hpq.symm hqm hKq a1 a2 a4 (by rw [show X1*X2*X4*X3 = X1*X2*X3*X4 by ring, mul_comm q p]; exact h)
    | exact three_share K m p q X1 X3 X4 X2 hK hp hq hpq hpm hKp a1 a3 a4 (by rw [show X1*X3*X4*X2 = X1*X2*X3*X4 by ring]; exact h)
    | exact three_share K m q p X1 X3 X4 X2 hK hq hp hpq.symm hqm hKq a1 a3 a4 (by rw [show X1*X3*X4*X2 = X1*X2*X3*X4 by ring, mul_comm q p]; exact h)
    | exact three_share K m p q X2 X3 X4 X1 hK hp hq hpq hpm hKp a2 a3 a4 (by rw [show X2*X3*X4*X1 = X1*X2*X3*X4 by ring]; exact h)
    | exact three_share K m q p X2 X3 X4 X1 hK hq hp hpq.symm hqm hKq a2 a3 a4 (by rw [show X2*X3*X4*X1 = X1*X2*X3*X4 by ring, mul_comm q p]; exact h)
    | exact two_two K m p q X1 X2 X3 X4 hK hp hq hpq hpm hqm hKp a1 a2 a3 a4 h
    | exact two_two K m p q X1 X3 X2 X4 hK hp hq hpq hpm hqm hKp a1 a3 a2 a4 (by rw [show X1*X3*X2*X4 = X1*X2*X3*X4 by ring]; exact h)
    | exact two_two K m p q X1 X4 X2 X3 hK hp hq hpq hpm hqm hKp a1 a4 a2 a3 (by rw [show X1*X4*X2*X3 = X1*X2*X3*X4 by ring]; exact h)
    | exact two_two K m p q X2 X3 X1 X4 hK hp hq hpq hpm hqm hKp a2 a3 a1 a4 (by rw [show X2*X3*X1*X4 = X1*X2*X3*X4 by ring]; exact h)
    | exact two_two K m p q X2 X4 X1 X3 hK hp hq hpq hpm hqm hKp a2 a4 a1 a3 (by rw [show X2*X4*X1*X3 = X1*X2*X3*X4 by ring]; exact h)
    | exact two_two K m p q X3 X4 X1 X2 hK hp hq hpq hpm hqm hKp a3 a4 a1 a2 (by rw [show X3*X4*X1*X2 = X1*X2*X3*X4 by ring]; exact h)

/-- With the parent equation, of any four distinct primes `a, b, c, d` of `m`, one of `F(a^v), F(b^v), F(c^v), F(d^v)`
divides `K m`. -/
theorem four_wise (m p q : ℕ) (hm0 : 0 < m) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hmp : m.Coprime p) (hmq : m.Coprime q)
    (hτp : 2 * m.divisors.card < p) (hτq : 2 * m.divisors.card < q)
    (hsol : (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) =
      (4 * m.divisors.card + 1) * m * p * q) :
    ∀ a ∈ m.primeFactors, ∀ b ∈ m.primeFactors, ∀ c ∈ m.primeFactors, ∀ d ∈ m.primeFactors,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∑ x ∈ (a ^ m.factorization a).divisors, x * x.divisors.card) ∣ (4 * m.divisors.card + 1) * m ∨
      (∑ x ∈ (b ^ m.factorization b).divisors, x * x.divisors.card) ∣ (4 * m.divisors.card + 1) * m ∨
      (∑ x ∈ (c ^ m.factorization c).divisors, x * x.divisors.card) ∣ (4 * m.divisors.card + 1) * m ∨
      (∑ x ∈ (d ^ m.factorization d).divisors, x * x.divisors.card) ∣ (4 * m.divisors.card + 1) * m := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4⟩ := hcon
  have hF : (∑ x ∈ m.divisors, x * x.divisors.card) ∣ (4 * m.divisors.card + 1) * m * (p * q) :=
    ⟨(2 * p + 1) * (2 * q + 1), by symm; rw [← mul_assoc, hsol]; ring⟩
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hprod := Finset.prod_dvd_prod_of_subset _ _
    (fun r => ∑ x ∈ (r ^ m.factorization r).divisors, x * x.divisors.card) hsub
  rw [← F_prod m hm0.ne', Finset.prod_insert (by simp [hab, hac, had]), Finset.prod_insert (by simp [hbc, hbd]),
    Finset.prod_pair hcd, ← mul_assoc, ← mul_assoc] at hprod
  have hpm : ¬ p ∣ m := fun h => (Nat.Prime.coprime_iff_not_dvd hp).mp hmp.symm h
  have hqm : ¬ q ∣ m := fun h => (Nat.Prime.coprime_iff_not_dvd hq).mp hmq.symm h
  exact four_impossible (4 * m.divisors.card + 1) m p q _ _ _ _ (by omega) hp hq hpq hpm hqm (by omega) (by omega)
    (hprod.trans hF) n1 n2 n3 n4

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H2.R1.H2 outside `family7`, with `gcd(m, F m) > 1` (some prime `r` of `m` divides `F(m / r^(v_r m))`) and exactly three distinct primes in `m`. -/
def H1 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∃ r ∈ m.primeFactors, r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → m.primeFactors.card = 3 →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * K * (e + 1) * s * (F s) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ F s → m = r ^ e * s →
    16 * (e + 1) * (K * s) * (4 * F s) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * (K * s) ^ 2 *
      (4 * F s) * r ^ 6 * r ^ (c + 1)) →
  (∀ r ∈ m.primeFactors, 4 * K < r) →
  ¬ (4 * (K + 2) * (F m) + m ≤ (K * K + K) * m ∧
    2 * K * (K + 1) * Nat.gcd m (F m) < m) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ F s →
    t * (K * s) < 8 * t * (F s) +
      (2 * K * s * (K * s +
        4 * F s) + 4 * F s)) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H2.R1.H2 outside `family7`, with `gcd(m, F m) > 1` (some prime `r` of `m` divides `F(m / r^(v_r m))`), at least four distinct primes in `m`, and of any four of them one `r` with `F(r^(v_r m)) ∣ K m`. -/
def H2 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∃ r ∈ m.primeFactors, r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → 4 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * K * (e + 1) * s * (F s) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ F s → m = r ^ e * s →
    16 * (e + 1) * (K * s) * (4 * F s) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * (K * s) ^ 2 *
      (4 * F s) * r ^ 6 * r ^ (c + 1)) →
  (∀ r ∈ m.primeFactors, 4 * K < r) →
  ¬ (4 * (K + 2) * (F m) + m ≤ (K * K + K) * m ∧
    2 * K * (K + 1) * Nat.gcd m (F m) < m) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ F s →
    t * (K * s) < 8 * t * (F s) +
      (2 * K * s * (K * s +
        4 * F s) + 4 * F s)) →
  (∀ a ∈ m.primeFactors, ∀ b ∈ m.primeFactors, ∀ c ∈ m.primeFactors, ∀ d ∈ m.primeFactors,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    F (a ^ m.factorization a) ∣ K * m ∨ F (b ^ m.factorization b) ∣ K * m ∨
      F (c ^ m.factorization c) ∣ K * m ∨ F (d ^ m.factorization d) ∣ K * m) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m p q
  by_cases h0 : 4 * (∑ d ∈ m.divisors, d * d.divisors.card) < (4 * m.divisors.card + 1) * m
  swap
  · push Not at h0
    intro hsq hcard hrm hp hq
    intros
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
    exact no_family0 m p q hm0 h0 hp.one_lt.le hq.one_lt.le
  by_cases h8 : (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * (∑ d ∈ a.divisors, d * d.divisors.card) = a * h + ρ →
      a * ((4 * m.divisors.card + 1) * m - 4 * (∑ d ∈ m.divisors, d * d.divisors.card)) ^ 2 < 16 * w * (4 * m.divisors.card + 1) ^ 3 * Nat.gcd m ((∑ d ∈ m.divisors, d * d.divisors.card)) * m ^ 2 + 8 * (∑ d ∈ b.divisors, d * d.divisors.card) * ρ * (4 * m.divisors.card + 1) * m * ((4 * m.divisors.card + 1) * m - 4 * (∑ d ∈ m.divisors, d * d.divisors.card)))
  swap
  · push Not at h8
    obtain ⟨a, b, w, h, ρ, hab, hm, hw1, hw, hb⟩ := h8
    intro hsq hcard hrm hp hq
    intros
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
    exact no_family8 m a b w h ρ p q hm0 hab hm hw1 hw h0 hb hp.one_lt.le hq.one_lt.le
  by_cases h7 : (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ (∑ d ∈ s.divisors, d * d.divisors.card) →
      ¬ (2 * (4 * m.divisors.card + 1) * s * ((r - 1) ^ 2 * (4 * m.divisors.card + 1) * s + 4 * (∑ d ∈ s.divisors, d * d.divisors.card)) + 4 * (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) * (∑ d ∈ s.divisors, d * d.divisors.card) ≤ (4 * m.divisors.card + 1) * r ^ e * s ∧
        2 * ((4 * m.divisors.card + 1) * r ^ e * s) + r * (4 * (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) * (∑ d ∈ s.divisors, d * d.divisors.card)) ≤ r * ((4 * m.divisors.card + 1) * r ^ e * s)))
  · by_cases hsp : (∀ r ∈ m.primeFactors, ¬ r ∣ (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card))
    · intro hsq hcard hrm hp hq hmp hmq hpq hτp hτq
      intros
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
      exact coprime_case m p q hm0 hsp hcard (fun r hr => (hrm r hr).1) hp hq hpq hτp hτq
    · push Not at hsp
      intro hsq hcard hrm hp hq hmp hmq hpq hτp hτq
      rcases (show m.primeFactors.card = 3 ∨ 4 ≤ m.primeFactors.card by omega) with h3 | h4
      · exact h1 m p q h0 h8 h7 hsp hsq h3 hrm hp hq hmp hmq hpq hτp hτq
      · intro t1 t2 t3 t4 t5 t6 hsol
        have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
        exact h2 m p q h0 h8 h7 hsp hsq h4 hrm hp hq hmp hmq hpq hτp hτq t1 t2 t3 t4 t5 t6
          (four_wise m p q hm0 hp hq hpq hmp hmq hτp hτq hsol) hsol
  · push Not at h7
    obtain ⟨r, e, s, hr, he, hrs, hm, hFs, hA, hB⟩ := h7
    intro hsq hcard hrm hp hq
    intros
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
    have hrm' : r ∈ m.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hr, ?_, hm0.ne'⟩
      rw [hm]; exact Dvd.dvd.mul_right (dvd_pow_self r he.ne') s
    have hτ : 1 ≤ m.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm0.ne'⟩⟩
    have hr3 : 3 ≤ r := by have := (hrm r hrm').1; omega
    exact no_family7 m r e s p q hm0 hr hr3 he hrs hm hFs hA hB hp.one_lt.le hq.one_lt.le

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1
