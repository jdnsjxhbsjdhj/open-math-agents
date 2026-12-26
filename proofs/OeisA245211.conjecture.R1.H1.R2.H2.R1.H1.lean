import OMAReductions.R_OeisA245211_conjecture_R1_H1_R2_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R1.H1.R2.H2.R1.H1: `n = m p` with `m` powerful, `p ∤ m` prime, `gcd(m, F(m)) = 1`,
`m ∣ 2p+1` and `D ∣ K`, where `F(x) = ∑_{d ∣ x} d τ(d)`, `K = 2τ(m)+1` and `D = K m - 2F(m) ≥ 1`. No such `n` is a
fixed point.

The fixed-point equation gives `p D = F(m)`, and `D ∣ K` gives `D ≤ K`.
* `m = 1`: the equation reads `2p+1 = 3p`.
* `m = r^a` (`a ≥ 2`): `D (r-1)^2 + 2 = r^a ((r-1)^2 - 2a(r-1) + 2)` leaves no `1 ≤ D ∣ 2a+3` (`primepow_none`).
* `ω(m) ≥ 2`: for `m = r^a s` with `r ∤ s`, `2F(m) < K m` together with `F(r^a) ≥ (a+1) r^a + a r^(a-1)` and
  `F(s) ≥ s τ(s)` forces `r > 2a τ(s)`, hence `r^a > 2(a+1)τ(s) + 1 = K` because `a ≥ 2` (`prime_bound`, `pow_gt_K`).
  Take two primes `r ≠ t` of `m`: then `F(r^a) ≥ r^a > K` and `F(s) ≥ s ≥ t^b > K`. Since `p` is prime and
  `p D = F(r^a) F(s)`, one of `F(r^a)`, `F(s)` divides `D ≤ K`: a contradiction. -/

open Finset OeisA245211

namespace A245211PowerfulCoprime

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


/-- `x τ(x) ≤ F(x)`. -/
theorem F_ge (x : ℕ) (hx : 0 < x) : x * x.divisors.card ≤ ∑ d ∈ x.divisors, d * d.divisors.card :=
  Finset.single_le_sum (f := fun d => d * d.divisors.card) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self x hx.ne')

theorem F_ge_self (x : ℕ) (hx : 0 < x) : x ≤ ∑ d ∈ x.divisors, d * d.divisors.card := by
  have h1 := F_ge x hx
  have h2 : 1 ≤ x.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx.ne'⟩
  nlinarith

/-- `F(r^(k+2)) ≥ (k+3) r^(k+2) + (k+2) r^(k+1)`. -/
theorem Fpow_lower (r k : ℕ) (hr : r.Prime) :
    (k + 3) * (r ^ (k + 1) * r) + (k + 2) * r ^ (k + 1) ≤ ∑ d ∈ (r ^ (k + 2)).divisors, d * d.divisors.card := by
  rw [full_prime_powC hr, Finset.sum_range_succ, Finset.sum_range_succ]
  have hA : r ^ (k + 2) = r ^ (k + 1) * r := pow_succ r (k + 1)
  have key : (k + 3) * (r ^ (k + 1) * r) + (k + 2) * r ^ (k + 1) =
      (k + 1 + 1) * r ^ (k + 1) + (k + 2 + 1) * r ^ (k + 2) := by rw [hA]; ring
  rw [key]
  exact (Nat.le_add_left _ _).trans (le_of_eq (add_assoc _ _ _).symm)

theorem tau_split (r a s : ℕ) (hr : r.Prime) (hrs : ¬ r ∣ s) :
    (r ^ a * s).divisors.card = (a + 1) * s.divisors.card := by
  have hcop : (r ^ a).Coprime s := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrs)
  rw [Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]

/-- If `m = r^a s` (`r ∤ s`, `a ≥ 2`) satisfies `2F(m) < K m`, then `r > 2a τ(s)`. -/
theorem prime_bound (r a s : ℕ) (hr : r.Prime) (hrs : ¬ r ∣ s) (hs : 0 < s) (ha : 2 ≤ a)
    (hlt : 2 * (∑ d ∈ (r ^ a * s).divisors, d * d.divisors.card) <
      (2 * (r ^ a * s).divisors.card + 1) * (r ^ a * s)) :
    2 * a * s.divisors.card < r := by
  have hcop : (r ^ a).Coprime s := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrs)
  rw [full_mulC hcop, tau_split r a s hr hrs] at hlt
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  have hF1 := Fpow_lower r k hr
  have hF2 := F_ge s hs
  set A := r ^ (k + 1)
  set T := s.divisors.card
  set Fr := ∑ d ∈ (r ^ (k + 2)).divisors, d * d.divisors.card
  set Fs := ∑ d ∈ s.divisors, d * d.divisors.card
  have hrA : r ^ (k + 2) = A * r := pow_succ r (k + 1)
  rw [hrA] at hlt
  by_contra hcon
  push Not at hcon
  have h1 : ((k + 3) * (A * r) + (k + 2) * A) * (s * T) ≤ Fr * Fs := Nat.mul_le_mul hF1 hF2
  have h2 : r * (A * s) ≤ (2 * (k + 2) * T) * (A * s) := Nat.mul_le_mul_right _ hcon
  have h3 : (2 * ((k + 2 + 1) * T) + 1) * (A * r * s) ≤ 2 * (Fr * Fs) := by
    have e1 : (2 * ((k + 2 + 1) * T) + 1) * (A * r * s) =
        2 * ((k + 3) * (A * r) * (s * T)) + r * (A * s) := by ring
    have e2 : 2 * (((k + 3) * (A * r) + (k + 2) * A) * (s * T)) =
        2 * ((k + 3) * (A * r) * (s * T)) + (2 * (k + 2) * T) * (A * s) := by ring
    omega
  omega

/-- `r > 2a τ(s)` with `a ≥ 2` gives `r^a > 2(a+1) τ(s) + 1`. -/
theorem pow_gt_K (r a T : ℕ) (ha : 2 ≤ a) (hT : 1 ≤ T) (h : 2 * a * T < r) : 2 * ((a + 1) * T) + 1 < r ^ a := by
  have hr1 : 1 ≤ r := by nlinarith
  have h2 : r ^ 2 ≤ r ^ a := Nat.pow_le_pow_right hr1 ha
  have h3 : 2 * ((a + 1) * T) + 1 < r * r := by nlinarith
  nlinarith [sq r]

/-- The prime-power decomposition `m = r^a s` at a prime `r ∣ m` of a powerful `m`, with `K < r^a`. -/
theorem split_at (m r : ℕ) (hm : 0 < m) (hr : r.Prime) (hrd : r ∣ m) (hpow : ∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m)
    (hlt : 2 * (∑ d ∈ m.divisors, d * d.divisors.card) < (2 * m.divisors.card + 1) * m) :
    ∃ a s : ℕ, m = r ^ a * s ∧ ¬ r ∣ s ∧ 0 < s ∧ 2 * m.divisors.card + 1 < r ^ a := by
  have hm0 : m ≠ 0 := hm.ne'
  refine ⟨m.factorization r, m / r ^ m.factorization r, (Nat.ordProj_mul_ordCompl_eq_self m r).symm,
    Nat.not_dvd_ordCompl hr hm0, Nat.ordCompl_pos r hm0, ?_⟩
  have ha : 2 ≤ m.factorization r := (hr.pow_dvd_iff_le_factorization hm0).mp (hpow r hr hrd)
  have hms := (Nat.ordProj_mul_ordCompl_eq_self m r).symm
  have hrs := Nat.not_dvd_ordCompl hr hm0
  have hs := Nat.ordCompl_pos r hm0
  generalize m.factorization r = a at ha hms hrs hs ⊢
  generalize m / r ^ a = s at hms hrs hs ⊢
  subst hms
  have hb := prime_bound r a s hr hrs hs ha hlt
  rw [tau_split r a s hr hrs]
  exact pow_gt_K r a _ ha (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hs.ne'⟩) hb

end A245211PowerfulCoprime

open A245211PowerfulCoprime in
theorem OMA.solution : OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro m p hp hmp hpow hm hs hc hmdvd hlt hDK ha
  have E := OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1.fixed_eq hp hmp hm ha
  have hm0 : m ≠ 0 := hm.ne'
  have hp2 : 2 ≤ p := hp.two_le
  have hE : 2 * (∑ d ∈ m.divisors, d * d.divisors.card) +
      ((2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card)) =
      (2 * m.divisors.card + 1) * m := by omega
  have hDle : (2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card) ≤
      2 * m.divisors.card + 1 := Nat.le_of_dvd (by omega) hDK
  have hpD : p * ((2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card)) =
      ∑ d ∈ m.divisors, d * d.divisors.card := by
    set F := ∑ d ∈ m.divisors, d * d.divisors.card
    set D := (2 * m.divisors.card + 1) * m - 2 * F
    have e : D + 2 * F = (2 * m.divisors.card + 1) * m := by omega
    nlinarith
  rcases Nat.lt_or_ge m.primeFactors.card 2 with hω | hω
  · rcases Nat.lt_or_ge m.primeFactors.card 1 with h0 | h0
    · have hpf : m.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      have hm1 : m = 1 := by
        rcases Nat.primeFactors_eq_empty.mp hpf with h | h
        · exact absurd h hm0
        · exact h
      subst hm1
      simp at E
      omega
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show m.primeFactors.card = 1 by omega)
      have hrm : r ∈ m.primeFactors := by rw [hr]; exact Finset.mem_singleton_self r
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
      have hrd : r ∣ m := Nat.dvd_of_mem_primeFactors hrm
      have huniq : ∀ {d : ℕ}, d.Prime → d ∣ m → d = r := by
        intro d hd hdm
        have : d ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdm, hm0⟩
        rw [hr] at this; exact Finset.mem_singleton.mp this
      have hmr := Nat.eq_prime_pow_of_unique_prime_dvd hm0 huniq
      generalize m.primeFactorsList.length = k at hmr
      have hk2 : 2 ≤ k := by
        have h := hpow r hrp hrd
        rw [hmr] at h
        exact (Nat.pow_dvd_pow_iff_le_right hrp.one_lt).mp h
      subst hmr
      exact primepow_none r k _ hrp hk2 (by omega) hDK hE
  · generalize (2 * m.divisors.card + 1) * m - 2 * (∑ d ∈ m.divisors, d * d.divisors.card) = D at hpD hDle
    obtain ⟨r, hrm⟩ : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, htm, htr⟩ := Finset.exists_mem_ne hω r
    have hrp := Nat.prime_of_mem_primeFactors hrm
    have htp := Nat.prime_of_mem_primeFactors htm
    have hrd := Nat.dvd_of_mem_primeFactors hrm
    have htd := Nat.dvd_of_mem_primeFactors htm
    obtain ⟨a, s, hms, hrs, hs0, hKa⟩ := split_at m r hm hrp hrd hpow hlt
    obtain ⟨b, s', hms', hts', hs0', hKb⟩ := split_at m t hm htp htd hpow hlt
    -- t^b divides s
    have htb_s : t ^ b ∣ s := by
      have h1 : t ^ b ∣ r ^ a * s := by rw [← hms]; exact ⟨s', hms'⟩
      have hcop : (t ^ b).Coprime (r ^ a) :=
        Nat.Coprime.pow b a ((Nat.coprime_primes htp hrp).mpr htr)
      exact hcop.dvd_of_dvd_mul_left h1
    have hFs : t ^ b ≤ ∑ d ∈ s.divisors, d * d.divisors.card :=
      (Nat.le_of_dvd hs0 htb_s).trans (F_ge_self s hs0)
    have hFr : r ^ a ≤ ∑ d ∈ (r ^ a).divisors, d * d.divisors.card :=
      F_ge_self _ (pow_pos hrp.pos a)
    have hcop : (r ^ a).Coprime s := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hrp).mpr hrs)
    have hFm : (∑ d ∈ m.divisors, d * d.divisors.card) =
        (∑ d ∈ (r ^ a).divisors, d * d.divisors.card) * (∑ d ∈ s.divisors, d * d.divisors.card) := by
      rw [hms]; exact full_mulC hcop
    rw [hFm] at hpD
    set Fr := ∑ d ∈ (r ^ a).divisors, d * d.divisors.card
    set Fs := ∑ d ∈ s.divisors, d * d.divisors.card
    have hdvd : p ∣ Fr * Fs := ⟨D, hpD.symm⟩
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with ⟨x, hx⟩ | ⟨y, hy⟩
    · -- Fr = p x, so D = x Fs
      rw [hx] at hpD
      have hDx : D = x * Fs := by
        have : p * D = p * (x * Fs) := by rw [hpD]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      have hx1 : 1 ≤ x := by
        rcases Nat.eq_zero_or_pos x with h | h
        · subst h; have := pow_pos hrp.pos a; simp at hx; omega
        · exact h
      have : Fs ≤ D := by rw [hDx]; exact Nat.le_mul_of_pos_left Fs hx1
      omega
    · rw [hy] at hpD
      have hDy : D = Fr * y := by
        have : p * D = p * (Fr * y) := by rw [hpD]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      have hy1 : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with h | h
        · subst h; simp at hy; omega
        · exact h
      have : Fr ≤ D := by rw [hDy]; exact Nat.le_mul_of_pos_right Fr hy1
      omega
