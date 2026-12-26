import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2_H1_R2
import Mathlib

-- Credit: @longvvy

/-!
# Erdos50.erdos_50.R2.H1.R2.H1.R2.H1

Weak two-sided Mertens bound for `Z m = ∏_{p ≤ m} (1 - 1/p)⁻¹`:
there exists `C > 0` (we take `C = exp 7`) such that for all `m ≥ 2`,
`1 + log m ≤ C * Z m` and `Z m ≤ C * (1 + log m)`.

Proof sketch:
1. Lower bound: expand each `(1 - 1/p)⁻¹ ≥ ∑_{k=0}^m p^{-k}` and match unique
   prime factorizations of integers `1 ≤ n ≤ m` to obtain
   `Z m ≥ ∑_{n=1}^m 1/n ≥ max 1 (log (m + 1))`, hence `1 + log m ≤ 2 * Z m`.
2. Upper bound:
   - `log (1 - 1/p)⁻¹ = log (1 + 1/(p-1)) ≤ 1/(p-1) = 1/p + 1/(p(p-1))`,
     so `log (Z m) ≤ 1 + ∑_{p ≤ m} 1/p`.
   - From `∏_{p ≤ n} p^{⌊n/p⌋} ∣ n! ≤ n^n` and `Chebyshev.theta_le_log4_mul_x`,
     Mertens' first upper bound gives `S n := ∑_{p ≤ n} log p / p ≤ log n + log 4`.
   - Discrete summation by parts with `1 - log k / log(k+1) ≤ log log(k+1) - log log k`
     gives `∑_{p ≤ m} 1/p ≤ log log m + 6`.
   - Exponentiating yields `Z m ≤ exp 7 * log m ≤ exp 7 * (1 + log m)`.
-/

namespace OMAe50Mertens

private abbrev P (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter Nat.Prime

private lemma one_sub_inv_pos_of_prime {p : ℕ} (hp : p.Prime) : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  linarith [inv_lt_one_of_one_lt₀ hp1]

private lemma Z_pos (m : ℕ) :
    0 < ∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹ :=
  Finset.prod_pos fun _ hp => inv_pos.mpr (one_sub_inv_pos_of_prime (Finset.mem_filter.mp hp).2)

private lemma geom_sum_le_inv (m : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ k ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ k ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hpos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := one_sub_inv_pos_of_prime hp
  have hx0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  rw [inv_eq_one_div (1 - (p : ℝ)⁻¹), le_div_iff₀ hpos]
  have hgeom : (∑ k ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ k) * (1 - (p : ℝ)⁻¹) =
      1 - ((p : ℝ)⁻¹) ^ (m + 1) := by
    have := mul_geom_sum (p : ℝ)⁻¹ (m + 1)
    linarith
  linarith [pow_nonneg hx0 (m + 1)]

private lemma harmonic_le_prod (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ ≤ ∏ p ∈ P m, ∑ k ∈ Finset.range (m + 1), ((p : ℝ)⁻¹) ^ k := by
  rw [Finset.prod_sum]
  let φ : ℕ → ∀ p ∈ P m, ℕ := fun n p _ => n.factorization p
  have hmem : ∀ n ∈ Finset.Icc 1 m, φ n ∈ (P m).pi (fun _ => Finset.range (m + 1)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) hdvd
    have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hprime.two_le _
    have hlt : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
    dsimp [φ]
    omega
  have hval : ∀ n ∈ Finset.Icc 1 m,
      ∏ p ∈ (P m).attach, ((p.1 : ℝ)⁻¹) ^ (φ n p.1 p.2) = (n : ℝ)⁻¹ := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    calc
      ∏ p ∈ (P m).attach, ((p.1 : ℝ)⁻¹) ^ (n.factorization p.1)
          = ∏ p ∈ P m, ((p : ℝ)⁻¹) ^ (n.factorization p) :=
            Finset.prod_attach (P m) (fun p => ((p : ℝ)⁻¹) ^ (n.factorization p))
      _ = (∏ p ∈ P m, (p : ℝ) ^ (n.factorization p))⁻¹ := by
            simp_rw [inv_pow, Finset.prod_inv_distrib]
      _ = ((∏ p ∈ P m, p ^ (n.factorization p) : ℕ) : ℝ)⁻¹ := by
            simp [Nat.cast_prod, Nat.cast_pow]
      _ = ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ)⁻¹ := by
            congr 2
            symm
            apply Finset.prod_subset
            · intro p hp
              rw [Finset.mem_filter, Finset.mem_range]
              have hpr := Nat.prime_of_mem_primeFactors hp
              have hd := Nat.dvd_of_mem_primeFactors hp
              exact ⟨by have := Nat.le_of_dvd (by omega) hd; omega, hpr⟩
            · intro p _ hp
              have : n.factorization p = 0 := by
                by_contra hne
                exact hp (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
              simp [this]
      _ = (n : ℝ)⁻¹ := by
            congr 1
            exact_mod_cast (Nat.prod_factorization_pow_eq_self hn0)
  have hinj : Set.InjOn φ (Finset.Icc 1 m) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hfac : a.factorization = b.factorization := by
      ext p
      by_cases hp : p ∈ P m
      · exact congrFun (congrFun hab p) hp
      · have hzero : ∀ n, 1 ≤ n → n ≤ m → n.factorization p = 0 := by
          intro n h1 h2
          by_contra hne
          have hmem' : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
          rw [Nat.support_factorization] at hmem'
          have hpr := Nat.prime_of_mem_primeFactors hmem'
          have hd := Nat.dvd_of_mem_primeFactors hmem'
          apply hp
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by have := Nat.le_of_dvd h1 hd; omega, hpr⟩
        rw [hzero a ha.1 ha.2, hzero b hb.1 hb.2]
    exact Nat.eq_of_factorization_eq ha0 hb0 (fun p => by rw [hfac])
  calc
    ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹
        = ∑ n ∈ Finset.Icc 1 m, ∏ p ∈ (P m).attach, ((p.1 : ℝ)⁻¹) ^ (φ n p.1 p.2) :=
          Finset.sum_congr rfl fun n hn => (hval n hn).symm
    _ = ∑ f ∈ (Finset.Icc 1 m).image φ, ∏ p ∈ (P m).attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ f ∈ (P m).pi (fun _ => Finset.range (m + 1)),
          ∏ p ∈ (P m).attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro f hf
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf
            exact hmem n hn
          · intro f _ _
            exact Finset.prod_nonneg fun _ _ => by positivity

private lemma log_succ_le_harmonic (m : ℕ) :
    Real.log (m + 1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hstep : Real.log ((m + 1 : ℕ) + 1 : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have harg : (((m + 1 : ℕ) + 1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 + ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp
      rw [harg]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((m + 1 : ℕ) : ℝ)⁻¹ by positivity)]
    have hsum : ∑ n ∈ Finset.Icc 1 (m + 1), (n : ℝ)⁻¹ =
        ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ + ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rw [hsum]
    push_cast at hstep ⊢
    linarith

private lemma lower_bound (m : ℕ) (hm : 2 ≤ m) :
    1 + Real.log m ≤ 2 * ∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h1 : ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ ≤ ∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹ :=
    (harmonic_le_prod m).trans
      (Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => by positivity)
        (fun p hp => geom_sum_le_inv m (Finset.mem_filter.mp hp).2))
  have hlog : Real.log m ≤ ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ :=
    (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by linarith)).trans
      (log_succ_le_harmonic m)
  have hone : (1 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ := by
    have h := Finset.single_le_sum (s := Finset.Icc 1 m) (a := 1)
      (f := fun n : ℕ => (n : ℝ)⁻¹) (fun n _ => by positivity)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simpa only [Nat.cast_one, inv_one] using h
  linarith

private lemma pow_div_dvd_factorial (n p : ℕ) : p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    by_cases hp : p = 0
    · simp [hp]
    have hpos : 0 < p := Nat.pos_of_ne_zero hp
    by_cases hdvd : p ∣ n + 1
    · have hdiv : (n + 1) / p = n / p + 1 := by
        obtain ⟨k, hk⟩ := hdvd
        have h1 : (n + 1) / p = k := by rw [hk, Nat.mul_div_cancel_left k hpos]
        have h2 : n / p = k - 1 := by
          cases k with
          | zero => simp at hk
          | succ k' =>
            have hn_eq : n = (p - 1) + p * k' := by
              rw [Nat.mul_succ] at hk; omega
            rw [hn_eq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]
            omega
        cases k with
        | zero => simp at hk
        | succ k' => omega
      rw [hdiv, pow_succ']
      exact Nat.mul_dvd_mul hdvd ih
    · have hdiv : (n + 1) / p = n / p := by
        have hmod : n % p < p - 1 := by
          have hlt := Nat.mod_lt n hpos
          by_contra hge
          have heq : n % p = p - 1 := by omega
          apply hdvd
          refine ⟨n / p + 1, ?_⟩
          have := Nat.div_add_mod n p
          rw [mul_add, mul_one]
          omega
        have : n + 1 = (n % p + 1) + p * (n / p) := by
          have := Nat.div_add_mod n p
          omega
        rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv]
      exact dvd_mul_of_dvd_right ih (n + 1)

private lemma prod_pow_div_dvd_factorial (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p ^ (n / p)) ∣ n.factorial := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hpr : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ (n / p)) (∏ q ∈ S, q ^ (n / q)) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes hpr (hS' q hq)).mpr (fun h => hpS (h ▸ hq))).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (pow_div_dvd_factorial n p) (ih hS')

private lemma mertens_first_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ P n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hprod_dvd : (∏ p ∈ P n, p ^ (n / p)) ∣ n.factorial :=
    prod_pow_div_dvd_factorial n (P n) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hprod_le : (∏ p ∈ P n, p ^ (n / p)) ≤ n ^ n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) hprod_dvd).trans (Nat.factorial_le_pow n)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P n, (p : ℝ) ^ (n / p) :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _
  have hlog_le : ∑ p ∈ P n, ((n / p : ℕ) : ℝ) * Real.log p ≤ n * Real.log n := by
    have h1 : Real.log (∏ p ∈ P n, (p : ℝ) ^ (n / p)) ≤ Real.log ((n : ℝ) ^ n) := by
      apply Real.log_le_log hprod_pos
      exact_mod_cast hprod_le
    rw [Real.log_prod (fun p hp => (pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _).ne'),
      Real.log_pow] at h1
    simpa [Real.log_pow] using h1
  have hsum_ge : (n : ℝ) * (∑ p ∈ P n, Real.log p / p) - ∑ p ∈ P n, Real.log p ≤
      ∑ p ∈ P n, ((n / p : ℕ) : ℝ) * Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hpp : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hlt : n < p * (n / p + 1) := Nat.lt_mul_div_succ n hpr.pos
    have hdiv : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt' : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hpp]
      linarith
    have := mul_le_mul_of_nonneg_right hdiv hlp
    calc
      (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * Real.log p := this
  have htheta : ∑ p ∈ P n, Real.log p ≤ Real.log 4 * n := by
    have heq : ∑ p ∈ P n, Real.log p = Chebyshev.theta n := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      congr 1
    rw [heq]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have htot : (n : ℝ) * ∑ p ∈ P n, Real.log p / p ≤ (n : ℝ) * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left htot hn_pos

private lemma abel_primes (m : ℕ) (hm : 2 ≤ m) :
    let S : ℕ → ℝ := fun k => ∑ p ∈ P k, Real.log p / p
    ∑ p ∈ P m, (p : ℝ)⁻¹ =
      S m / Real.log m + ∑ k ∈ Finset.Ico 2 m, S k * ((Real.log k)⁻¹ - (Real.log (k + 1))⁻¹) := by
  intro S
  induction m, hm using Nat.le_induction with
  | base =>
    have hP2 : P 2 = {2} := by decide
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [S, hP2]
    field_simp
  | succ m hm ih =>
    have hP_succ : P (m + 1) = if (m + 1).Prime then insert (m + 1) (P m) else P m := by
      by_cases hpr : (m + 1).Prime
      · rw [if_pos hpr]
        ext p
        simp only [P, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases he : p = m + 1
          · exact Or.inl he
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by omega, hpr⟩
          · exact ⟨by omega, h2⟩
      · rw [if_neg hpr]
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hge
          have he : p = m + 1 := by omega
          exact hpr (he ▸ h2)
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
    have hnotmem : m + 1 ∉ P m := by
      simp [P]
    have hlog_m1 : Real.log (m + 1 : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega))).ne'
    have hS_diff : S (m + 1) - S m =
        if (m + 1).Prime then Real.log (m + 1 : ℝ) / (m + 1 : ℝ) else 0 := by
      dsimp only [S]
      rw [hP_succ]
      split_ifs with hpr
      · rw [Finset.sum_insert hnotmem]
        push_cast; ring
      · simp
    have hinv_diff : (∑ p ∈ P (m + 1), (p : ℝ)⁻¹) - ∑ p ∈ P m, (p : ℝ)⁻¹ =
        if (m + 1).Prime then ((m + 1 : ℝ))⁻¹ else 0 := by
      rw [hP_succ]
      split_ifs with hpr
      · rw [Finset.sum_insert hnotmem]
        push_cast; ring
      · simp
    have hrel : (∑ p ∈ P (m + 1), (p : ℝ)⁻¹) - ∑ p ∈ P m, (p : ℝ)⁻¹ =
        (S (m + 1) - S m) / Real.log (m + 1 : ℝ) := by
      rw [hinv_diff, hS_diff]
      split_ifs with hpr
      · field_simp
      · simp
    have hIco : ∑ k ∈ Finset.Ico 2 (m + 1), S k * ((Real.log k)⁻¹ - (Real.log (k + 1))⁻¹) =
        ∑ k ∈ Finset.Ico 2 m, S k * ((Real.log k)⁻¹ - (Real.log (k + 1))⁻¹) +
          S m * ((Real.log m)⁻¹ - (Real.log (m + 1))⁻¹) := by
      rw [Finset.sum_Ico_succ_top hm]
    have hstep : S (m + 1) / Real.log (m + 1 : ℝ) +
          S m * ((Real.log m)⁻¹ - (Real.log (m + 1))⁻¹) =
        S m / Real.log m + (S (m + 1) - S m) / Real.log (m + 1 : ℝ) := by
      ring
    push_cast at hrel hstep hIco ⊢
    linarith

private lemma telescope_Ico (f : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Ico 2 m, (f (k + 1) - f k) = f m - f 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma sum_inv_primes_upper (m : ℕ) (hm : 2 ≤ m) :
    ∑ p ∈ P m, (p : ℝ)⁻¹ ≤ Real.log (Real.log m) + 6 := by
  let S : ℕ → ℝ := fun k => ∑ p ∈ P k, Real.log p / p
  rw [abel_primes m hm]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hfirst : S m / Real.log m ≤ 3 := by
    have hlm : Real.log (2 : ℝ) ≤ Real.log m :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    have hlm_pos : 0 < Real.log m := lt_of_lt_of_le hlog2_pos hlm
    have hSm : S m ≤ Real.log m + Real.log 4 := mertens_first_upper m (by omega)
    rw [div_le_iff₀ hlm_pos]
    linarith
  have hsum_bound : ∑ k ∈ Finset.Ico 2 m, S k * ((Real.log k)⁻¹ - (Real.log (k + 1))⁻¹) ≤
      ∑ k ∈ Finset.Ico 2 m,
        ((Real.log (Real.log (k + 1)) - Real.log (Real.log k)) +
          Real.log 4 * ((Real.log k)⁻¹ - (Real.log (k + 1))⁻¹)) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hlk_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hlk1_pos : 0 < Real.log ((k : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
    have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by linarith)
    have hdiff_nn : 0 ≤ (Real.log (k : ℝ))⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹ := by
      have := inv_anti₀ hlk_pos hlk_le
      linarith
    have hSk : S k ≤ Real.log k + Real.log 4 := mertens_first_upper k (by omega)
    have hmul : S k * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) ≤
        (Real.log k + Real.log 4) * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) :=
      mul_le_mul_of_nonneg_right hSk hdiff_nn
    have hconc : Real.log (k : ℝ) * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) ≤
        Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log (k : ℝ)) := by
      have h1 : Real.log (k : ℝ) * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) =
          1 - Real.log (k : ℝ) / Real.log ((k : ℝ) + 1) := by
        field_simp
      rw [h1, ← Real.log_div hlk1_pos.ne' hlk_pos.ne']
      have hinv := Real.log_le_sub_one_of_pos (div_pos hlk_pos hlk1_pos)
      rw [Real.log_div hlk_pos.ne' hlk1_pos.ne'] at hinv
      rw [Real.log_div hlk1_pos.ne' hlk_pos.ne']
      linarith
    linarith
  have htelescope_log :
      ∑ k ∈ Finset.Ico 2 m, (Real.log (Real.log (k + 1)) - Real.log (Real.log k)) =
        Real.log (Real.log m) - Real.log (Real.log 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      telescope_Ico (fun k => Real.log (Real.log (k : ℝ))) m hm
  have htelescope_inv :
      ∑ k ∈ Finset.Ico 2 m, Real.log 4 * ((Real.log k)⁻¹ - (Real.log (k + 1))⁻¹) =
        Real.log 4 * ((Real.log 2)⁻¹ - (Real.log m)⁻¹) := by
    rw [← Finset.mul_sum]
    congr 1
    have h := telescope_Ico (fun k => -(Real.log (k : ℝ))⁻¹) m hm
    calc
      ∑ k ∈ Finset.Ico 2 m, ((Real.log (k : ℝ))⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹)
          = ∑ k ∈ Finset.Ico 2 m, (-(Real.log ((k + 1 : ℕ) : ℝ))⁻¹ - -(Real.log (k : ℝ))⁻¹) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              push_cast; ring
      _ = -(Real.log (m : ℝ))⁻¹ - -(Real.log (2 : ℝ))⁻¹ := h
      _ = (Real.log (2 : ℝ))⁻¹ - (Real.log (m : ℝ))⁻¹ := by ring
  have hinv_bd : Real.log 4 * ((Real.log 2)⁻¹ - (Real.log m)⁻¹) ≤ 2 := by
    have hm_pos : 0 ≤ (Real.log m)⁻¹ :=
      inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
    have hmul : Real.log 4 * (Real.log 2)⁻¹ = 2 := by
      rw [hlog4_eq]; field_simp
    nlinarith
  have hll2 : -Real.log (Real.log 2) ≤ 1 := by
    have h1 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp1
    have h3 : -1 ≤ Real.log (Real.log 2) := by
      have := Real.log_le_log (Real.exp_pos (-1)) (h2.trans h1.le)
      rwa [Real.log_exp] at this
    linarith
  rw [Finset.sum_add_distrib, htelescope_log, htelescope_inv] at hsum_bound
  linarith

private lemma tail_inv_mul_pred (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 2 m, ((n : ℝ) * (n - 1 : ℝ))⁻¹ = 1 - (m : ℝ)⁻¹ := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), ih]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

private lemma upper_bound (m : ℕ) (hm : 2 ≤ m) :
    ∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp 7 * (1 + Real.log m) := by
  have hlogZ : Real.log (∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹) ≤ 1 + ∑ p ∈ P m, (p : ℝ)⁻¹ := by
    rw [Real.log_prod (fun p hp => (inv_pos.mpr (one_sub_inv_pos_of_prime (Finset.mem_filter.mp hp).2)).ne')]
    have hterm : ∀ p ∈ P m,
        Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤ (p : ℝ)⁻¹ + ((p : ℝ) * (p - 1 : ℝ))⁻¹ := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      have hp0 : (0 : ℝ) < p := by linarith
      have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have heq : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + ((p : ℝ) - 1)⁻¹ := by field_simp; ring
      rw [heq]
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((p : ℝ) - 1)⁻¹ by positivity)
      have hfrac : ((p : ℝ) - 1)⁻¹ = (p : ℝ)⁻¹ + ((p : ℝ) * (p - 1 : ℝ))⁻¹ := by
        field_simp; ring
      linarith
    have htail : ∑ p ∈ P m, ((p : ℝ) * (p - 1 : ℝ))⁻¹ ≤ 1 := by
      calc
        ∑ p ∈ P m, ((p : ℝ) * (p - 1 : ℝ))⁻¹
            ≤ ∑ n ∈ Finset.Icc 2 m, ((n : ℝ) * (n - 1 : ℝ))⁻¹ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro p hp
                rw [Finset.mem_filter, Finset.mem_range] at hp
                rw [Finset.mem_Icc]
                exact ⟨hp.2.two_le, by omega⟩
              · intro n hn _
                rw [Finset.mem_Icc] at hn
                have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
                exact inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
        _ = 1 - (m : ℝ)⁻¹ := tail_inv_mul_pred m (by omega)
        _ ≤ 1 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m)]
    calc
      ∑ p ∈ P m, Real.log ((1 - (p : ℝ)⁻¹)⁻¹)
          ≤ ∑ p ∈ P m, ((p : ℝ)⁻¹ + ((p : ℝ) * (p - 1 : ℝ))⁻¹) := Finset.sum_le_sum hterm
      _ = ∑ p ∈ P m, (p : ℝ)⁻¹ + ∑ p ∈ P m, ((p : ℝ) * (p - 1 : ℝ))⁻¹ := Finset.sum_add_distrib
      _ ≤ 1 + ∑ p ∈ P m, (p : ℝ)⁻¹ := by linarith
  have hlog_bound : Real.log (∏ p ∈ P m, (1 - (p : ℝ)⁻¹)⁻¹) ≤ 7 + Real.log (Real.log m) := by
    linarith [hlogZ, sum_inv_primes_upper m hm]
  have hlm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (Z_pos m), Real.exp_add, Real.exp_log hlm_pos] at hexp
  have he7 : 0 < Real.exp 7 := Real.exp_pos 7
  linarith

end OMAe50Mertens

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2_H1_R2.H1 := by
  refine ⟨Real.exp 7, Real.exp_pos 7, fun m hm => ?_⟩
  have hC2 : (2 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  refine ⟨?_, OMAe50Mertens.upper_bound m hm⟩
  exact (OMAe50Mertens.lower_bound m hm).trans
    (mul_le_mul_of_nonneg_right hC2 (OMAe50Mertens.Z_pos m).le)
