-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2404_02329_R1

/-!
# Proof of H1 for Fiori's Conjecture 9 (arXiv:2404.02329)

Proves `OMA.R_arxiv_2404_02329_R1.H1`: for every `n > 3` and `a < n` with `Nat.Coprime a n`,
if `n ≤ 100 ∨ a.Prime ∨ (a + n).Prime ∨ (a + 2 * n).Prime`, then there exists a prime `p`
with `p ≡ a [MOD n]` and `p < 3 φ(n) log(n) log(φ(n))`.

The proof consists of two parts:
1. A universal elementary totient-logarithm theorem (`three_mul_lt_fioriBound`): for all `n ≥ 7`,
   `3 * n < 3 * φ(n) * log(n) * log(φ(n))`. Using Euler's product formula and an order-preserving
   enumeration of `n.primeFactors`, we establish the pure natural-number inequalities
   `n ≤ (k + 1) * φ(n)`, `(k + 1)! ≤ n`, and `k! ≤ φ(n)` (where `k = n.primeFactors.card`),
   deduce `4 ≤ φ(n)` for all `n ≥ 7`, and close all cases `k = 1, 2, 3, ≥ 4` from
   `Real.log_two_gt_d9`. This immediately resolves all `n ≥ 7` with
   `a.Prime ∨ (a + n).Prime ∨ (a + 2 * n).Prime`.
2. A kernel-verified finite check for all `4 ≤ n ≤ 100` and all coprime `a < n`, using the
   elementary rational lower bound `log x > m * (693 / 1000) + (x - 2 ^ m) / x` (proved from
   `Real.log_two_gt_d9` and `Real.one_sub_inv_le_log_of_pos`) together with a structurally
   recursive prime and totient checker verified purely by `rfl`.
-/

namespace OMA.P_arxiv_2404_02329_R1_H1

/-! ### Section 1: Elementary prime-factor and totient inequalities -/

private lemma prod_fin_succ_eq_factorial (k : ℕ) :
    (∏ i : Fin k, (i.val + 1)) = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ, mul_comm]

private lemma prod_fin_add_two_eq_factorial (k : ℕ) :
    (∏ i : Fin k, (i.val + 2)) = (k + 1).factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ]
    ring

private lemma orderEmbOfFin_ge_add_two {s : Finset ℕ} {k : ℕ} (hk : s.card = k)
    (hs : ∀ x ∈ s, 2 ≤ x) : ∀ i : Fin k, i.val + 2 ≤ s.orderEmbOfFin hk i := by
  intro ⟨m, hm⟩
  induction m with
  | zero =>
    exact hs _ (Finset.orderEmbOfFin_mem s hk ⟨0, hm⟩)
  | succ m ih =>
    have hlt : s.orderEmbOfFin hk ⟨m, Nat.lt_of_succ_lt hm⟩ < s.orderEmbOfFin hk ⟨m + 1, hm⟩ :=
      (s.orderEmbOfFin hk).strictMono (by exact Nat.lt_succ_self m)
    have hprev := ih (Nat.lt_of_succ_lt hm)
    dsimp only at hprev ⊢
    omega

private lemma prod_eq_prod_orderEmbOfFin (s : Finset ℕ) {k : ℕ} (hk : s.card = k) (g : ℕ → ℕ) :
    (∏ p ∈ s, g p) = ∏ i : Fin k, g (s.orderEmbOfFin hk i) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hk]
  rw [Finset.prod_map]
  rfl

private lemma primeFactors_ge_two {n p : ℕ} (hp : p ∈ n.primeFactors) : 2 ≤ p :=
  (Nat.prime_of_mem_primeFactors hp).two_le

private lemma factorial_succ_le_prod_primeFactors (n : ℕ) :
    (n.primeFactors.card + 1).factorial ≤ ∏ p ∈ n.primeFactors, p := by
  let k := n.primeFactors.card
  rw [prod_eq_prod_orderEmbOfFin n.primeFactors rfl (fun p => p),
    ← prod_fin_add_two_eq_factorial k]
  exact Finset.prod_le_prod' fun i _ =>
    orderEmbOfFin_ge_add_two (s := n.primeFactors) rfl (fun _ hp => primeFactors_ge_two hp) i

private lemma factorial_succ_le_self {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card + 1).factorial ≤ n :=
  le_trans (factorial_succ_le_prod_primeFactors n)
    (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))

private lemma factorial_le_prod_primeFactors_pred (n : ℕ) :
    n.primeFactors.card.factorial ≤ ∏ p ∈ n.primeFactors, (p - 1) := by
  let k := n.primeFactors.card
  rw [prod_eq_prod_orderEmbOfFin n.primeFactors rfl (fun p => p - 1),
    ← prod_fin_succ_eq_factorial k]
  exact Finset.prod_le_prod' fun i _ => by
    have hge :=
      orderEmbOfFin_ge_add_two (s := n.primeFactors) rfl (fun _ hp => primeFactors_ge_two hp) i
    omega

private lemma factorial_le_totient {n : ℕ} (hn : 1 ≤ n) :
    n.primeFactors.card.factorial ≤ n.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul n]
  have hPpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => by have := primeFactors_ge_two hp; omega
  have hPle : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hdiv : 1 ≤ n / ∏ p ∈ n.primeFactors, p := Nat.div_pos hPle hPpos
  calc n.primeFactors.card.factorial
      ≤ ∏ p ∈ n.primeFactors, (p - 1) := factorial_le_prod_primeFactors_pred n
    _ = 1 * ∏ p ∈ n.primeFactors, (p - 1) := (one_mul _).symm
    _ ≤ (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1) :=
        Nat.mul_le_mul_right _ hdiv

private lemma prod_primeFactors_le_card_succ_mul_pred (n : ℕ) :
    (∏ p ∈ n.primeFactors, p) ≤
      (n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1) := by
  let k := n.primeFactors.card
  let f := n.primeFactors.orderEmbOfFin (rfl : n.primeFactors.card = k)
  have hP : (∏ p ∈ n.primeFactors, p) = ∏ i : Fin k, f i :=
    prod_eq_prod_orderEmbOfFin n.primeFactors rfl id
  have hQ : (∏ p ∈ n.primeFactors, (p - 1)) = ∏ i : Fin k, (f i - 1) :=
    prod_eq_prod_orderEmbOfFin n.primeFactors rfl (fun p => p - 1)
  have hmul : (∏ i : Fin k, (f i * (i.val + 1))) ≤
      ∏ i : Fin k, ((f i - 1) * (i.val + 2)) := by
    refine Finset.prod_le_prod' fun i _ => ?_
    have hge : i.val + 2 ≤ f i :=
      orderEmbOfFin_ge_add_two (s := n.primeFactors) rfl (fun _ hp => primeFactors_ge_two hp) i
    have hsub : (f i - 1) * (i.val + 2) + (i.val + 2) = f i * (i.val + 2) := by
      have : f i - 1 + 1 = f i := by omega
      calc (f i - 1) * (i.val + 2) + (i.val + 2)
          = (f i - 1 + 1) * (i.val + 2) := by ring
        _ = f i * (i.val + 2) := by rw [this]
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_fin_succ_eq_factorial, prod_fin_add_two_eq_factorial, ← hP, ← hQ] at hmul
  rw [Nat.factorial_succ] at hmul
  have hmul' : (∏ p ∈ n.primeFactors, p) * k.factorial ≤
      ((k + 1) * ∏ p ∈ n.primeFactors, (p - 1)) * k.factorial := by
    calc (∏ p ∈ n.primeFactors, p) * k.factorial
        ≤ (∏ p ∈ n.primeFactors, (p - 1)) * ((k + 1) * k.factorial) := hmul
      _ = ((k + 1) * ∏ p ∈ n.primeFactors, (p - 1)) * k.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hmul' (Nat.factorial_pos k)

private lemma self_le_primeFactors_card_succ_mul_totient (n : ℕ) :
    n ≤ (n.primeFactors.card + 1) * n.totient := by
  have hQpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by have := primeFactors_ge_two hp; omega
  have h1 : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      ((n.primeFactors.card + 1) * n.totient) * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc n * ∏ p ∈ n.primeFactors, (p - 1)
        = n.totient * ∏ p ∈ n.primeFactors, p := (Nat.totient_mul_prod_primeFactors n).symm
      _ ≤ n.totient * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (prod_primeFactors_le_card_succ_mul_pred n)
      _ = ((n.primeFactors.card + 1) * n.totient) * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h1 hQpos

private lemma two_le_totient_of_four_le {n : ℕ} (hn : 4 ≤ n) : 2 ≤ n.totient := by
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨r, hr⟩ := Nat.totient_even (by omega : 2 < n)
  omega

private lemma four_le_totient_of_seven_le {n : ℕ} (hn : 7 ≤ n) : 4 ≤ n.totient := by
  by_contra hlt
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨r, hr⟩ := Nat.totient_even (by omega : 2 < n)
  have hphi2 : n.totient = 2 := by omega
  have hk_le : n.primeFactors.card ≤ 2 := by
    by_contra hk3
    have h6 : 6 ≤ n.primeFactors.card.factorial :=
      Nat.factorial_le (by omega : 3 ≤ n.primeFactors.card)
    have hfac := factorial_le_totient (by omega : 1 ≤ n)
    omega
  have hbound := self_le_primeFactors_card_succ_mul_totient n
  have hle6 : n ≤ 6 := by
    calc n ≤ (n.primeFactors.card + 1) * n.totient := hbound
      _ ≤ (2 + 1) * 2 := by rw [hphi2]; exact Nat.mul_le_mul_right 2 (by omega)
      _ = 6 := by norm_num
  omega

private lemma two_pow_le_factorial {m : ℕ} (hm : 4 ≤ m) : 2 ^ m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma ten_le_of_card_primeFactors_eq_two {n : ℕ} (hn : 7 ≤ n)
    (hk : n.primeFactors.card = 2) : 10 ≤ n := by
  let f := n.primeFactors.orderEmbOfFin hk
  have hp0 : (f ⟨0, by omega⟩).Prime :=
    Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors hk ⟨0, by omega⟩)
  have hp1 : (f ⟨1, by omega⟩).Prime :=
    Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors hk ⟨1, by omega⟩)
  have hlt : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ :=
    f.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hprod : (∏ p ∈ n.primeFactors, p) = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ := by
    rw [prod_eq_prod_orderEmbOfFin n.primeFactors hk (fun p => p)]
    simp [Fin.prod_univ_two, f]
  have hdvd : f ⟨0, by omega⟩ * f ⟨1, by omega⟩ ∣ n := by
    rw [← hprod]
    exact Nat.prod_primeFactors_dvd n
  have hle : f ⟨0, by omega⟩ * f ⟨1, by omega⟩ ≤ n := Nat.le_of_dvd (by omega) hdvd
  have h2 : 2 ≤ f ⟨0, by omega⟩ := hp0.two_le
  have hne4 : f ⟨1, by omega⟩ ≠ 4 := fun h => by
    have : Nat.Prime 4 := h ▸ hp1
    norm_num at this
  by_cases h6 : f ⟨0, by omega⟩ = 2 ∧ f ⟨1, by omega⟩ = 3
  · rw [h6.1, h6.2] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    omega
  · have hge10 : 10 ≤ f ⟨0, by omega⟩ * f ⟨1, by omega⟩ := by
      have : f ⟨0, by omega⟩ = 2 ∧ 5 ≤ f ⟨1, by omega⟩ ∨
          3 ≤ f ⟨0, by omega⟩ ∧ 5 ≤ f ⟨1, by omega⟩ := by omega
      rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> nlinarith
    omega

/-! ### Section 2: Universal elementary Fiori bound for `n ≥ 7` -/

private lemma log_two_gt_693 : (693 : ℝ) / 1000 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_ge_div_mul_log_two {x a b : ℕ} (ha : 0 < a)
    (hpow : 2 ^ b ≤ x ^ a) :
    ((b : ℝ) / (a : ℝ)) * Real.log 2 ≤ Real.log (x : ℝ) := by
  have hpowR : ((2 : ℝ) ^ b) ≤ ((x : ℝ) ^ a) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  rw [div_mul_eq_mul_div, div_le_iff₀ haR]
  linarith

private lemma self_lt_totient_mul_log_mul_log {n : ℕ} (hn : 7 ≤ n) :
    (n : ℝ) < (n.totient : ℝ) * Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
  have hphi4 : 4 ≤ n.totient := four_le_totient_of_seven_le hn
  have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast (by omega : 0 < n.totient)
  have hndiv : (n : ℝ) ≤ ((n.primeFactors.card + 1 : ℕ) : ℝ) * (n.totient : ℝ) := by
    exact_mod_cast self_le_primeFactors_card_succ_mul_totient n
  have hlog2 : (693 : ℝ) / 1000 < Real.log 2 := log_two_gt_693
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hk_pos : 1 ≤ n.primeFactors.card := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hlog_prod :
      ((n.primeFactors.card + 1 : ℕ) : ℝ) < Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
    have hlog_phi4 : (2 : ℝ) * Real.log 2 ≤ Real.log (n.totient : ℝ) := by
      have h := log_ge_div_mul_log_two (x := n.totient) (a := 1) (b := 2) (by omega)
        (by norm_num; omega)
      simpa using h
    by_cases hk1 : n.primeFactors.card = 1
    · rw [hk1]
      have hlog_n : ((5 : ℝ) / 2) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have hpow : 2 ^ 5 ≤ n ^ 2 := by nlinarith
        simpa using log_ge_div_mul_log_two (x := n) (a := 2) (b := 5) (by omega) hpow
      have hprod_ge : 5 * (Real.log 2) ^ 2 ≤ Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
        have h1 : 0 ≤ ((5 : ℝ) / 2) * Real.log 2 := by positivity
        have h2 : 0 ≤ (2 : ℝ) * Real.log 2 := by positivity
        have hm := mul_le_mul hlog_n hlog_phi4 h2 (le_trans h1 hlog_n)
        linarith
      have hsq : ((693 : ℝ) / 1000) ^ 2 < (Real.log 2) ^ 2 := by nlinarith
      norm_num at hsq ⊢
      linarith
    · by_cases hk2 : n.primeFactors.card = 2
      · have hn10 : 10 ≤ n := ten_le_of_card_primeFactors_eq_two hn hk2
        rw [hk2]
        have hlog_n : ((13 : ℝ) / 4) * Real.log 2 ≤ Real.log (n : ℝ) := by
          have hpow : 2 ^ 13 ≤ n ^ 4 := by
            have h10 : 10 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn10 4
            omega
          simpa using log_ge_div_mul_log_two (x := n) (a := 4) (b := 13) (by omega) hpow
        have hprod_ge : ((13 : ℝ) / 2) * (Real.log 2) ^ 2 ≤
            Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
          have h1 : 0 ≤ ((13 : ℝ) / 4) * Real.log 2 := by positivity
          have h2 : 0 ≤ (2 : ℝ) * Real.log 2 := by positivity
          have hm := mul_le_mul hlog_n hlog_phi4 h2 (le_trans h1 hlog_n)
          linarith
        have hsq : ((693 : ℝ) / 1000) ^ 2 < (Real.log 2) ^ 2 := by nlinarith
        norm_num at hsq ⊢
        linarith
      · by_cases hk3 : n.primeFactors.card = 3
        · have hn24 : 24 ≤ n := by
            have h := factorial_succ_le_self (by omega : 1 ≤ n)
            rw [hk3] at h
            simpa [Nat.factorial] using h
          have hphi6 : 6 ≤ n.totient := by
            have h := factorial_le_totient (by omega : 1 ≤ n)
            rw [hk3] at h
            simpa [Nat.factorial] using h
          rw [hk3]
          have hlog_n : (4 : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
            have h := log_ge_div_mul_log_two (x := n) (a := 1) (b := 4) (by omega)
              (by norm_num; omega)
            simpa using h
          have hlog_phi : ((5 : ℝ) / 2) * Real.log 2 ≤ Real.log (n.totient : ℝ) := by
            have hpow : 2 ^ 5 ≤ n.totient ^ 2 := by nlinarith
            simpa using log_ge_div_mul_log_two (x := n.totient) (a := 2) (b := 5)
              (by omega) hpow
          have hprod_ge : 10 * (Real.log 2) ^ 2 ≤
              Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
            have h1 : 0 ≤ (4 : ℝ) * Real.log 2 := by positivity
            have h2 : 0 ≤ ((5 : ℝ) / 2) * Real.log 2 := by positivity
            have hm := mul_le_mul hlog_n hlog_phi h2 (le_trans h1 hlog_n)
            linarith
          have hsq : ((693 : ℝ) / 1000) ^ 2 < (Real.log 2) ^ 2 := by nlinarith
          norm_num at hsq ⊢
          linarith
        · have hk4 : 4 ≤ n.primeFactors.card := by omega
          have hpow_n : 2 ^ (n.primeFactors.card + 1) ≤ n :=
            le_trans (two_pow_le_factorial (by omega)) (factorial_succ_le_self (by omega))
          have hphi16 : 16 ≤ n.totient := by
            have h24 : 24 ≤ n.primeFactors.card.factorial := Nat.factorial_le hk4
            have hfac := factorial_le_totient (by omega : 1 ≤ n)
            omega
          have hlog_n : ((n.primeFactors.card + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
            have h := log_ge_div_mul_log_two (x := n) (a := 1) (b := n.primeFactors.card + 1)
              (by omega) (by simpa using hpow_n)
            simpa using h
          have hlog_phi : (4 : ℝ) * Real.log 2 ≤ Real.log (n.totient : ℝ) := by
            have h := log_ge_div_mul_log_two (x := n.totient) (a := 1) (b := 4)
              (by omega) (by norm_num; omega)
            simpa using h
          have hkR_pos : (0 : ℝ) < ((n.primeFactors.card + 1 : ℕ) : ℝ) := by positivity
          have hprod_ge : ((n.primeFactors.card + 1 : ℕ) : ℝ) * (4 * (Real.log 2) ^ 2) ≤
              Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
            have h1 : 0 ≤ ((n.primeFactors.card + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
            have h2 : 0 ≤ (4 : ℝ) * Real.log 2 := by positivity
            have hm := mul_le_mul hlog_n hlog_phi h2 (le_trans h1 hlog_n)
            linarith
          have h4sq : (1 : ℝ) < 4 * (Real.log 2) ^ 2 := by nlinarith
          have hstrict : ((n.primeFactors.card + 1 : ℕ) : ℝ) <
              ((n.primeFactors.card + 1 : ℕ) : ℝ) * (4 * (Real.log 2) ^ 2) := by
            nlinarith
          exact lt_of_lt_of_le hstrict hprod_ge
  calc (n : ℝ)
      ≤ ((n.primeFactors.card + 1 : ℕ) : ℝ) * (n.totient : ℝ) := hndiv
    _ < (Real.log (n : ℝ) * Real.log (n.totient : ℝ)) * (n.totient : ℝ) :=
        mul_lt_mul_of_pos_right hlog_prod hphi_pos
    _ = (n.totient : ℝ) * Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by ring

private lemma three_mul_lt_fioriBound {n : ℕ} (hn : 7 ≤ n) :
    3 * (n : ℝ) < 3 * (n.totient : ℝ) * Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
  linarith [self_lt_totient_mul_log_mul_log hn]

private lemma fiori_of_first_three_prime {n a : ℕ} (hn : 7 ≤ n) (ha : a < n)
    (hprime : a.Prime ∨ (a + n).Prime ∨ (a + 2 * n).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧
      (p : ℝ) < 3 * (n.totient : ℝ) * Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
  have hB := three_mul_lt_fioriBound hn
  rcases hprime with hp0 | hp1 | hp2
  · refine ⟨a, hp0, Nat.ModEq.refl a, ?_⟩
    have haR : (a : ℝ) < (n : ℝ) := by exact_mod_cast ha
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  · refine ⟨a + n, hp1, ?_, ?_⟩
    · simp [Nat.ModEq]
    · have hlt : (a + n : ℕ) < 3 * n := by omega
      have hltR : ((a + n : ℕ) : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hlt
      linarith
  · refine ⟨a + 2 * n, hp2, ?_, ?_⟩
    · simp [Nat.ModEq]
    · have hlt : (a + 2 * n : ℕ) < 3 * n := by omega
      have hltR : ((a + 2 * n : ℕ) : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hlt
      linarith

/-! ### Section 3: Certified rational lower bound on `3 φ(n) log(n) log(φ(n))` -/

private def log2LB (x : ℕ) : ℕ :=
  if x < 4 then 1
  else if x < 8 then 2
  else if x < 16 then 3
  else if x < 32 then 4
  else if x < 64 then 5
  else 6

private lemma one_le_log2LB (x : ℕ) : 1 ≤ log2LB x := by
  unfold log2LB
  split_ifs <;> omega

private lemma pow_log2LB_le {x : ℕ} (hx : 2 ≤ x) : 2 ^ log2LB x ≤ x := by
  unfold log2LB
  split_ifs <;> omega

private def logLBNum (x : ℕ) : ℕ :=
  693 * log2LB x * x + 1000 * (x - 2 ^ log2LB x)

private lemma logLBNum_pos {x : ℕ} (hx : 2 ≤ x) : 0 < logLBNum x := by
  unfold logLBNum
  have hm := one_le_log2LB x
  nlinarith

private lemma logLBNum_div_lt_log {x : ℕ} (hx : 2 ≤ x) :
    (logLBNum x : ℝ) / (1000 * (x : ℝ)) < Real.log (x : ℝ) := by
  set m := log2LB x
  have hm1 : 1 ≤ m := one_le_log2LB x
  have hpow : 2 ^ m ≤ x := pow_log2LB_le hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hypos : (0 : ℝ) < (x : ℝ) / (2 : ℝ) ^ m := div_pos hxpos h2pos
  have hsplit : (x : ℝ) = (2 : ℝ) ^ m * ((x : ℝ) / (2 : ℝ) ^ m) := by
    field_simp
  have hlog_eq : Real.log (x : ℝ) = (m : ℝ) * Real.log 2 + Real.log ((x : ℝ) / (2 : ℝ) ^ m) := by
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (ne_of_gt h2pos) (ne_of_gt hypos), Real.log_pow]
  have hlog2_strict : (m : ℝ) * ((693 : ℝ) / 1000) < (m : ℝ) * Real.log 2 := by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact mul_lt_mul_of_pos_left log_two_gt_693 hmR
  have hlogy : 1 - ((x : ℝ) / (2 : ℝ) ^ m)⁻¹ ≤ Real.log ((x : ℝ) / (2 : ℝ) ^ m) :=
    Real.one_sub_inv_le_log_of_pos hypos
  have hcast : ((logLBNum x : ℕ) : ℝ) =
      693 * (m : ℝ) * (x : ℝ) + 1000 * ((x : ℝ) - (2 : ℝ) ^ m) := by
    have hdef : logLBNum x = 693 * m * x + 1000 * (x - 2 ^ m) := rfl
    rw [hdef]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hpow, Nat.cast_pow]
  have hfrac : (logLBNum x : ℝ) / (1000 * (x : ℝ)) =
      (m : ℝ) * ((693 : ℝ) / 1000) + (1 - ((x : ℝ) / (2 : ℝ) ^ m)⁻¹) := by
    rw [hcast]
    field_simp
  rw [hfrac, hlog_eq]
  linarith

private lemma lt_fioriBound_of_nat_le {n p : ℕ} (hn : 4 ≤ n)
    (hbound : p * (1000000 * n) ≤ 3 * logLBNum n * logLBNum n.totient) :
    (p : ℝ) < 3 * (n.totient : ℝ) * Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
  have hphi2 : 2 ≤ n.totient := two_le_totient_of_four_le hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast (by omega : 0 < n.totient)
  have hln_pos : (0 : ℝ) < (logLBNum n : ℝ) / (1000 * (n : ℝ)) := by
    have : (0 : ℝ) < (logLBNum n : ℝ) := by exact_mod_cast logLBNum_pos (by omega : 2 ≤ n)
    positivity
  have hlp_pos : (0 : ℝ) < (logLBNum n.totient : ℝ) / (1000 * (n.totient : ℝ)) := by
    have : (0 : ℝ) < (logLBNum n.totient : ℝ) := by exact_mod_cast logLBNum_pos hphi2
    positivity
  have hln_lt : (logLBNum n : ℝ) / (1000 * (n : ℝ)) < Real.log (n : ℝ) :=
    logLBNum_div_lt_log (by omega : 2 ≤ n)
  have hlp_lt : (logLBNum n.totient : ℝ) / (1000 * (n.totient : ℝ)) < Real.log (n.totient : ℝ) :=
    logLBNum_div_lt_log hphi2
  have hprod_lt :
      ((logLBNum n : ℝ) / (1000 * (n : ℝ))) *
        ((logLBNum n.totient : ℝ) / (1000 * (n.totient : ℝ))) <
      Real.log (n : ℝ) * Real.log (n.totient : ℝ) :=
    mul_lt_mul'' hln_lt hlp_lt (le_of_lt hln_pos) (le_of_lt hlp_pos)
  have h3_lt :
      3 * (n.totient : ℝ) *
        (((logLBNum n : ℝ) / (1000 * (n : ℝ))) *
          ((logLBNum n.totient : ℝ) / (1000 * (n.totient : ℝ)))) <
      3 * (n.totient : ℝ) * Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hprod_lt (by positivity : (0 : ℝ) < 3 * (n.totient : ℝ))
    linarith
  have halg :
      3 * (n.totient : ℝ) *
        (((logLBNum n : ℝ) / (1000 * (n : ℝ))) *
          ((logLBNum n.totient : ℝ) / (1000 * (n.totient : ℝ)))) =
      (3 * (logLBNum n : ℝ) * (logLBNum n.totient : ℝ)) / (1000000 * (n : ℝ)) := by
    field_simp
    ring
  have hboundR : (p : ℝ) * (1000000 * (n : ℝ)) ≤
      3 * (logLBNum n : ℝ) * (logLBNum n.totient : ℝ) := by
    exact_mod_cast hbound
  have hp_le : (p : ℝ) ≤
      (3 * (logLBNum n : ℝ) * (logLBNum n.totient : ℝ)) / (1000000 * (n : ℝ)) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 1000000 * (n : ℝ))).mpr hboundR
  rw [halg] at h3_lt
  exact lt_of_le_of_lt hp_le h3_lt

/-! ### Section 4: Structurally recursive kernel checker for `4 ≤ n ≤ 100` -/

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdFuel fuel b (a % b)

private lemma gcdFuel_eq : ∀ fuel a b : ℕ, b ≤ fuel → gcdFuel fuel a b = Nat.gcd a b
  | 0, a, b, hb => by
    have hb0 : b = 0 := by omega
    subst hb0
    simp [gcdFuel]
  | fuel + 1, a, 0, _ => by
    simp [gcdFuel]
  | fuel + 1, a, b + 1, hb => by
    have hlt : a % (b + 1) ≤ fuel := by
      have := Nat.mod_lt a (by omega : 0 < b + 1)
      omega
    calc gcdFuel (fuel + 1) a (b + 1)
        = gcdFuel fuel (b + 1) (a % (b + 1)) := rfl
      _ = Nat.gcd (b + 1) (a % (b + 1)) := gcdFuel_eq fuel (b + 1) (a % (b + 1)) hlt
      _ = Nat.gcd (a % (b + 1)) (b + 1) := Nat.gcd_comm _ _
      _ = Nat.gcd (b + 1) a := (Nat.gcd_rec (b + 1) a).symm
      _ = Nat.gcd a (b + 1) := Nat.gcd_comm _ _

private def totientAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => totientAux n k + if Nat.beq (gcdFuel k n k) 1 then 1 else 0

private lemma totientAux_eq (n k : ℕ) :
    totientAux n k = ((Finset.range k).filter (fun a => n.Coprime a)).card := by
  induction k with
  | zero => simp [totientAux]
  | succ k ih =>
    simp only [totientAux, Finset.range_add_one, Finset.filter_insert]
    have hgcd : gcdFuel k n k = Nat.gcd n k := gcdFuel_eq k n k le_rfl
    rw [hgcd]
    by_cases hcop : n.Coprime k
    · have hbeq : Nat.beq (Nat.gcd n k) 1 = true := Nat.beq_eq.mpr hcop
      rw [hbeq, if_pos rfl, if_pos hcop, Finset.card_insert_of_notMem (by simp), ih]
    · have hbeq : Nat.beq (Nat.gcd n k) 1 = false := by
        cases hb : Nat.beq (Nat.gcd n k) 1
        · rfl
        · exact absurd (Nat.beq_eq.mp hb) hcop
      rw [hbeq, if_neg (by decide), if_neg hcop, add_zero, ih]

private def totientFast (n : ℕ) : ℕ := totientAux n n

private lemma totientFast_eq (n : ℕ) : totientFast n = n.totient := by
  unfold totientFast
  rw [totientAux_eq, Nat.totient_eq_card_coprime]

private def noOddDivFrom (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.blt p (d * d) then true
    else if Nat.beq (p % d) 0 then false
    else noOddDivFrom p (d + 2) fuel

private lemma noOddDivFrom_sound :
    ∀ fuel p d : ℕ, d % 2 = 1 → p < (d + 2 * fuel) * (d + 2 * fuel) →
      noOddDivFrom p d fuel = true →
      ∀ k, k % 2 = 1 → d ≤ k → k * k ≤ p → ¬ k ∣ p
  | 0, p, d, _, hbound, _, k, _, hdk, hkk => by
    simp only [mul_zero, add_zero] at hbound
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, p, d, hdodd, hbound, hres, k, hkodd, hdk, hkk => by
    unfold noOddDivFrom at hres
    cases hblt : Nat.blt p (d * d)
    · rw [hblt] at hres
      cases hmod : Nat.beq (p % d) 0
      · rw [hmod] at hres
        have hnd : p % d ≠ 0 := fun h => by
          have : Nat.beq (p % d) 0 = true := Nat.beq_eq.mpr h
          rw [this] at hmod
          cases hmod
        by_cases hkd : k = d
        · subst hkd
          intro hdvd
          exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
        · have hstep : d + 2 ≤ k := by omega
          have hbound' : p < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
            have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
            rwa [this]
          exact noOddDivFrom_sound fuel p (d + 2) (by omega) hbound' hres k hkodd hstep hkk
      · rw [hmod] at hres
        cases hres
    · have hlt : p < d * d := Nat.blt_eq.mp hblt
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega

private def isPrimeFast (p : ℕ) : Bool :=
  if Nat.blt p 2 then false
  else if Nat.beq p 2 then true
  else if Nat.beq (p % 2) 0 then false
  else if Nat.ble 1600 p then false
  else noOddDivFrom p 3 20

private lemma isPrimeFast_sound {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  unfold isPrimeFast at h
  cases hlt2 : Nat.blt p 2
  · rw [hlt2] at h
    have hp2 : 2 ≤ p := by
      by_contra hlt
      have : Nat.blt p 2 = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hlt2
      cases hlt2
    cases heq2 : Nat.beq p 2
    · rw [heq2] at h
      have hne2 : p ≠ 2 := fun heq => by
        have : Nat.beq p 2 = true := Nat.beq_eq.mpr heq
        rw [this] at heq2
        cases heq2
      cases heven : Nat.beq (p % 2) 0
      · rw [heven] at h
        have hodd : p % 2 ≠ 0 := fun h0 => by
          have : Nat.beq (p % 2) 0 = true := Nat.beq_eq.mpr h0
          rw [this] at heven
          cases heven
        cases hbig : Nat.ble 1600 p
        · rw [hbig] at h
          have hlt1600 : p < 1600 := by
            by_contra hge
            have : Nat.ble 1600 p = true := Nat.ble_eq.mpr (by omega)
            rw [this] at hbig
            cases hbig
          by_contra hnp
          have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
          have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
          have hmf_sq : p.minFac * p.minFac ≤ p := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            rwa [sq] at this
          have hmf_ne2 : p.minFac ≠ 2 := fun h2 => by
            rw [h2] at hmf_dvd
            exact hodd (Nat.mod_eq_zero_of_dvd hmf_dvd)
          have hmf_ge3 : 3 ≤ p.minFac := by
            have := hmf_prime.two_le
            omega
          have hmf_odd : p.minFac % 2 = 1 := by
            by_contra hnotodd
            have h2dvd : 2 ∣ p.minFac := Nat.dvd_of_mod_eq_zero (by omega)
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmf_prime).mp h2dvd
            omega
          exact noOddDivFrom_sound 20 p 3 rfl (by omega) h p.minFac hmf_odd hmf_ge3 hmf_sq hmf_dvd
        · rw [hbig] at h
          cases h
      · rw [heven] at h
        cases h
    · have hp_eq2 : p = 2 := Nat.beq_eq.mp heq2
      subst hp_eq2
      exact Nat.prime_two
  · rw [hlt2] at h
    cases h

private def searchAP (n a rhs k : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let p := a + k * n
    if isPrimeFast p && Nat.ble (p * (1000000 * n)) rhs then true
    else searchAP n a rhs (k + 1) fuel

private lemma searchAP_sound :
    ∀ fuel n a rhs k : ℕ, searchAP n a rhs k fuel = true →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧ p * (1000000 * n) ≤ rhs
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, n, a, rhs, k, h => by
    unfold searchAP at h
    dsimp only at h
    cases hchk : isPrimeFast (a + k * n) && Nat.ble ((a + k * n) * (1000000 * n)) rhs
    · rw [hchk] at h
      exact searchAP_sound fuel n a rhs (k + 1) h
    · rw [Bool.and_eq_true] at hchk
      refine ⟨a + k * n, isPrimeFast_sound hchk.1, ?_, Nat.ble_eq.mp hchk.2⟩
      simp [Nat.ModEq]

private def checkResidues (n rhs : ℕ) : ℕ → Bool
  | 0 => true
  | a + 1 =>
    (if Nat.beq (gcdFuel a n a) 1 then searchAP n a rhs 0 25 else true) &&
    checkResidues n rhs a

private lemma checkResidues_sound :
    ∀ m n rhs a : ℕ, checkResidues n rhs m = true → a < m → Nat.Coprime a n →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧ p * (1000000 * n) ≤ rhs
  | 0, _, _, a, _, ha, _ => by omega
  | m + 1, n, rhs, a, h, ha, hcop => by
    unfold checkResidues at h
    rw [Bool.and_eq_true] at h
    by_cases ham : a = m
    · subst ham
      have hgcd : gcdFuel a n a = 1 := by
        rw [gcdFuel_eq a n a le_rfl, Nat.gcd_comm]
        exact hcop
      have hbeq : Nat.beq (gcdFuel a n a) 1 = true := Nat.beq_eq.mpr hgcd
      have hsrch : searchAP n a rhs 0 25 = true := by simpa [hbeq] using h.1
      exact searchAP_sound 25 n a rhs 0 hsrch
    · exact checkResidues_sound m n rhs a h.2 (by omega) hcop

private def checkModuli (lo : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    let n := lo + count
    let rhs := 3 * logLBNum n * logLBNum (totientFast n)
    checkResidues n rhs n && checkModuli lo count

private lemma checkModuli_sound :
    ∀ count lo n a : ℕ, checkModuli lo count = true →
      lo ≤ n → n < lo + count → a < n → Nat.Coprime a n →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧
        p * (1000000 * n) ≤ 3 * logLBNum n * logLBNum n.totient
  | 0, lo, n, _, _, hlo, hhi, _, _ => by omega
  | count + 1, lo, n, a, h, hlo, hhi, ha, hcop => by
    unfold checkModuli at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    by_cases hneq : n = lo + count
    · subst hneq
      rw [← totientFast_eq (lo + count)]
      exact checkResidues_sound (lo + count) (lo + count)
        (3 * logLBNum (lo + count) * logLBNum (totientFast (lo + count))) a h.1 ha hcop
    · exact checkModuli_sound count lo n a h.2 hlo (by omega) ha hcop

private lemma check_4_13 : checkModuli 4 10 = true := rfl
private lemma check_14_23 : checkModuli 14 10 = true := rfl
private lemma check_24_33 : checkModuli 24 10 = true := rfl
private lemma check_34_43 : checkModuli 34 10 = true := rfl
private lemma check_44_53 : checkModuli 44 10 = true := rfl
private lemma check_54_63 : checkModuli 54 10 = true := rfl
private lemma check_64_73 : checkModuli 64 10 = true := rfl
private lemma check_74_83 : checkModuli 74 10 = true := rfl
private lemma check_84_92 : checkModuli 84 9 = true := rfl
private lemma check_93_100 : checkModuli 93 8 = true := rfl

private lemma fiori_of_le_100 {n a : ℕ} (hn4 : 4 ≤ n) (hn100 : n ≤ 100)
    (ha : a < n) (hcop : Nat.Coprime a n) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧
      (p : ℝ) < 3 * (n.totient : ℝ) * Real.log (n : ℝ) * Real.log (n.totient : ℝ) := by
  have hnat : ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD n] ∧
      p * (1000000 * n) ≤ 3 * logLBNum n * logLBNum n.totient := by
    by_cases h1 : n < 14
    · exact checkModuli_sound 10 4 n a check_4_13 hn4 h1 ha hcop
    · by_cases h2 : n < 24
      · exact checkModuli_sound 10 14 n a check_14_23 (by omega) h2 ha hcop
      · by_cases h3 : n < 34
        · exact checkModuli_sound 10 24 n a check_24_33 (by omega) h3 ha hcop
        · by_cases h4 : n < 44
          · exact checkModuli_sound 10 34 n a check_34_43 (by omega) h4 ha hcop
          · by_cases h5 : n < 54
            · exact checkModuli_sound 10 44 n a check_44_53 (by omega) h5 ha hcop
            · by_cases h6 : n < 64
              · exact checkModuli_sound 10 54 n a check_54_63 (by omega) h6 ha hcop
              · by_cases h7 : n < 74
                · exact checkModuli_sound 10 64 n a check_64_73 (by omega) h7 ha hcop
                · by_cases h8 : n < 84
                  · exact checkModuli_sound 10 74 n a check_74_83 (by omega) h8 ha hcop
                  · by_cases h9 : n < 93
                    · exact checkModuli_sound 9 84 n a check_84_92 (by omega) h9 ha hcop
                    · exact checkModuli_sound 8 93 n a check_93_100 (by omega) (by omega) ha hcop
  obtain ⟨p, hp, hmod, hbound⟩ := hnat
  exact ⟨p, hp, hmod, lt_fioriBound_of_nat_le hn4 hbound⟩

end OMA.P_arxiv_2404_02329_R1_H1

theorem OMA.solution : OMA.R_arxiv_2404_02329_R1.H1 := by
  intro n hn a ha hcop hcase
  by_cases hle : n ≤ 100
  · exact OMA.P_arxiv_2404_02329_R1_H1.fiori_of_le_100 (by omega) hle ha hcop
  · rcases hcase with hle' | hprime
    · exact absurd hle' hle
    · exact OMA.P_arxiv_2404_02329_R1_H1.fiori_of_first_three_prime (by omega) ha hprime
