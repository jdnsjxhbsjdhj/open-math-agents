import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1
import Mathlib

-- Step mse-1595838.R1.H2.R2.H2.R1.H1
-- Credit: @chrisneeley

namespace OMA.Proof_mse_1595838_R1_H2_R2_H2_R1_H1

private def fibPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := fibPair n
    (p.2, p.1 + p.2)

private lemma fibPair_eq (n : ℕ) : fibPair n = (Nat.fib n, Nat.fib (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fibPair, ih, Nat.fib_add_two]

private def stripPow (d : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, e, r => (e, r)
  | fuel + 1, e, r =>
    if r % d = 0 then stripPow d fuel (e + 1) (r / d)
    else (e, r)

private lemma stripPow_eq (d fuel e r : ℕ) :
    d ^ (stripPow d fuel e r).1 * (stripPow d fuel e r).2 = d ^ e * r := by
  induction fuel generalizing e r with
  | zero => rfl
  | succ fuel ih =>
    simp only [stripPow]
    split_ifs with h
    · rw [ih]
      have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero h
      calc d ^ (e + 1) * (r / d)
          = d ^ e * (d * (r / d)) := by ring
        _ = d ^ e * r := by rw [Nat.mul_div_cancel' hdvd]
    · rfl

private def stripLoop (d : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, phiS, r => (phiS, r)
  | fuel + 1, phiS, r =>
    if r % d = 0 then
      let res := stripPow d 300 0 r
      if 0 < res.1 ∧ res.2 % d ≠ 0 then
        stripLoop (d + 1) fuel (phiS * (d ^ (res.1 - 1) * (d - 1))) res.2
      else
        (0, r)
    else
      stripLoop (d + 1) fuel phiS r

private lemma prime_of_dvd_no_smaller {d r : ℕ} (hd : 2 ≤ d) (hdvd : d ∣ r)
    (hsmall : ∀ q, q.Prime → q < d → ¬ q ∣ r) : d.Prime := by
  have hmp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : d.minFac ∣ r := dvd_trans (Nat.minFac_dvd d) hdvd
  have hle : d.minFac ≤ d := Nat.minFac_le (by omega)
  have hnotlt : ¬ d.minFac < d := fun hlt => hsmall d.minFac hmp hlt hmd
  have heq : d.minFac = d := by omega
  rwa [← heq]

private lemma stripLoop_spec (d fuel phiS r : ℕ) (hd : 2 ≤ d) (hr : 0 < r)
    (hsmall : ∀ q, q.Prime → q < d → ¬ q ∣ r)
    (hne : (stripLoop d fuel phiS r).1 ≠ 0) :
    0 < (stripLoop d fuel phiS r).2 ∧
    phiS * r.totient = (stripLoop d fuel phiS r).1 * (stripLoop d fuel phiS r).2.totient ∧
    ∀ q, q.Prime → q < d + fuel → ¬ q ∣ (stripLoop d fuel phiS r).2 := by
  induction fuel generalizing d phiS r with
  | zero =>
    refine ⟨hr, rfl, ?_⟩
    simpa [stripLoop] using hsmall
  | succ fuel ih =>
    simp only [stripLoop] at hne ⊢
    split_ifs at hne ⊢ with hmod hcond
    · rcases hcond with ⟨hepos, hr'mod⟩
      set res := stripPow d 300 0 r with hres_def
      have heq : d ^ res.1 * res.2 = r := by
        simpa [pow_zero, one_mul] using stripPow_eq d 300 0 r
      have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero hmod
      have hprime : d.Prime := prime_of_dvd_no_smaller hd hdvd hsmall
      have hr'pos : 0 < res.2 := by
        by_contra h0
        have hzero : res.2 = 0 := by omega
        rw [hzero, mul_zero] at heq
        omega
      have hndvd : ¬ d ∣ res.2 := fun h => hr'mod (Nat.mod_eq_zero_of_dvd h)
      have hcop : Nat.Coprime (d ^ res.1) res.2 :=
        (hprime.coprime_iff_not_dvd.mpr hndvd).pow_left res.1
      have htot : r.totient = (d ^ (res.1 - 1) * (d - 1)) * res.2.totient := by
        rw [← heq, Nat.totient_mul hcop, Nat.totient_prime_pow hprime hepos]
      have hsmall' : ∀ q, q.Prime → q < d + 1 → ¬ q ∣ res.2 := by
        intro q hq hqlt hqdvd
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hqlt) with hlt | rfl
        · exact hsmall q hq hlt (heq ▸ dvd_mul_of_dvd_right hqdvd _)
        · exact hndvd hqdvd
      have hrec := ih (d + 1) (phiS * (d ^ (res.1 - 1) * (d - 1))) res.2
        (by omega) hr'pos hsmall' hne
      refine ⟨hrec.1, ?_, ?_⟩
      · rw [htot, ← mul_assoc, hrec.2.1]
      · intro q hq hqlt
        exact hrec.2.2 q hq (by omega)
    · exact absurd rfl hne
    · have hndvd : ¬ d ∣ r := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      have hsmall' : ∀ q, q.Prime → q < d + 1 → ¬ q ∣ r := by
        intro q hq hqlt hqdvd
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hqlt) with hlt | rfl
        · exact hsmall q hq hlt hqdvd
        · exact hndvd hqdvd
      have hrec := ih (d + 1) phiS r (by omega) hr hsmall' hne
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      intro q hq hqlt
      exact hrec.2.2 q hq (by omega)

private lemma totient_lower_card (B r : ℕ) (hB : 1 ≤ B) (hr : 0 < r)
    (hfac : ∀ q, q.Prime → q ≤ B → ¬ q ∣ r) :
    B ^ r.primeFactors.card * r ≤ (B + 1) ^ r.primeFactors.card * r.totient ∧
    (B + 1) ^ r.primeFactors.card ≤ r := by
  induction r using Nat.recOnPrimePow with
  | zero => omega
  | one => simp
  | prime_pow_mul a p k hp hpa hk ih =>
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp at hr
    have hp_gt : B + 1 ≤ p := by
      by_contra hlt
      have hle : p ≤ B := by omega
      have hdvd : p ∣ p ^ k * a := dvd_mul_of_dvd_left (dvd_pow_self p hk.ne') a
      exact hfac p hp hle hdvd
    have ha_fac : ∀ q, q.Prime → q ≤ B → ¬ q ∣ a := fun q hq hqle hqdvd =>
      hfac q hq hqle (dvd_mul_of_dvd_right hqdvd _)
    obtain ⟨ih1, ih2⟩ := ih ha_pos ha_fac
    have hcop : Nat.Coprime (p ^ k) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    have htot : (p ^ k * a).totient = p ^ (k - 1) * (p - 1) * a.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hk]
    have hpf : (p ^ k * a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) ha_pos.ne',
          Nat.primeFactors_pow p hk.ne', hp.primeFactors]
      ext q; simp
    have hp_not_mem : p ∉ a.primeFactors := by
      rw [Nat.mem_primeFactors]; intro h; exact hpa h.2.1
    have hcard : (p ^ k * a).primeFactors.card = a.primeFactors.card + 1 := by
      rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
    rw [hcard, htot]
    have hstep1 : B * p ^ k ≤ (B + 1) * (p ^ (k - 1) * (p - 1)) := by
      have hpk : p ^ k = p ^ (k - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      rw [hpk]
      have hbp : B * p ≤ (B + 1) * (p - 1) := by
        have : B * p + (B + 1) ≤ (B + 1) * p := by nlinarith
        have : (B + 1) * (p - 1) + (B + 1) = (B + 1) * p := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      calc B * (p ^ (k - 1) * p)
          = p ^ (k - 1) * (B * p) := by ring
        _ ≤ p ^ (k - 1) * ((B + 1) * (p - 1)) := Nat.mul_le_mul_left _ hbp
        _ = (B + 1) * (p ^ (k - 1) * (p - 1)) := by ring
    have hstep2 : B + 1 ≤ p ^ k := le_trans hp_gt (Nat.le_self_pow hk.ne' p)
    constructor
    · calc B ^ (a.primeFactors.card + 1) * (p ^ k * a)
          = (B * p ^ k) * (B ^ a.primeFactors.card * a) := by ring
        _ ≤ ((B + 1) * (p ^ (k - 1) * (p - 1))) * ((B + 1) ^ a.primeFactors.card * a.totient) :=
            Nat.mul_le_mul hstep1 ih1
        _ = (B + 1) ^ (a.primeFactors.card + 1) * (p ^ (k - 1) * (p - 1) * a.totient) := by ring
    · calc (B + 1) ^ (a.primeFactors.card + 1)
          = (B + 1) * (B + 1) ^ a.primeFactors.card := by ring
        _ ≤ p ^ k * a := Nat.mul_le_mul hstep2 ih2

private lemma totient_lower_bound {B t r : ℕ} (hB : 1 ≤ B) (hr : 0 < r)
    (hfac : ∀ q, q.Prime → q ≤ B → ¬ q ∣ r)
    (hlt : r < (B + 1) ^ (t + 1)) :
    B ^ t * r ≤ (B + 1) ^ t * r.totient := by
  obtain ⟨h1, h2⟩ := totient_lower_card B r hB hr hfac
  set c := r.primeFactors.card
  have hclt : c < t + 1 := by
    have hpow : (B + 1) ^ c < (B + 1) ^ (t + 1) := lt_of_le_of_lt h2 hlt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < B + 1)).mp hpow
  have hcle : c ≤ t := by omega
  have hpowle : B ^ (t - c) ≤ (B + 1) ^ (t - c) := Nat.pow_le_pow_left (by omega) _
  calc B ^ t * r
      = B ^ (t - c) * (B ^ c * r) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcle]
    _ ≤ (B + 1) ^ (t - c) * ((B + 1) ^ c * r.totient) := Nat.mul_le_mul hpowle h1
    _ = (B + 1) ^ t * r.totient := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hcle]

private def countPow (base : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, t, _, _ => t
  | fuel + 1, t, pw, r =>
    if r < pw then t
    else countPow base fuel (t + 1) (pw * base) r

private def stripBounds (B a : ℕ) : ℕ × ℕ × ℕ :=
  let (phiS, r) := stripLoop 2 (B - 1) 1 a
  let t := countPow (B + 1) 100 0 (B + 1) r
  (phiS, r, t)

private lemma stripBounds_spec {B a : ℕ} (hB : 2 ≤ B) (ha : 0 < a)
    (hne : (stripBounds B a).1 ≠ 0)
    (hlt : (stripBounds B a).2.1 < (B + 1) ^ ((stripBounds B a).2.2 + 1)) :
    B ^ (stripBounds B a).2.2 * ((stripBounds B a).1 * (stripBounds B a).2.1) ≤
      (B + 1) ^ (stripBounds B a).2.2 * a.totient ∧
    a.totient ≤ (stripBounds B a).1 * (stripBounds B a).2.1 := by
  dsimp only [stripBounds] at hne hlt ⊢
  have hsmall0 : ∀ q, q.Prime → q < 2 → ¬ q ∣ a := fun q hq hlt2 => by
    have := hq.two_le; omega
  obtain ⟨hrpos, htot, hfac⟩ := stripLoop_spec 2 (B - 1) 1 a (by omega) ha hsmall0 hne
  rw [one_mul] at htot
  have hfac' : ∀ q, q.Prime → q ≤ B → ¬ q ∣ (stripLoop 2 (B - 1) 1 a).2 := by
    intro q hq hqle
    exact hfac q hq (by omega)
  have hlo := totient_lower_bound (by omega : 1 ≤ B) hrpos hfac' hlt
  constructor
  · calc B ^ (countPow (B + 1) 100 0 (B + 1) (stripLoop 2 (B - 1) 1 a).2) *
          ((stripLoop 2 (B - 1) 1 a).1 * (stripLoop 2 (B - 1) 1 a).2)
        = (stripLoop 2 (B - 1) 1 a).1 *
          (B ^ (countPow (B + 1) 100 0 (B + 1) (stripLoop 2 (B - 1) 1 a).2) *
            (stripLoop 2 (B - 1) 1 a).2) := by ring
      _ ≤ (stripLoop 2 (B - 1) 1 a).1 *
          ((B + 1) ^ (countPow (B + 1) 100 0 (B + 1) (stripLoop 2 (B - 1) 1 a).2) *
            (stripLoop 2 (B - 1) 1 a).2.totient) := Nat.mul_le_mul_left _ hlo
      _ = (B + 1) ^ (countPow (B + 1) 100 0 (B + 1) (stripLoop 2 (B - 1) 1 a).2) * a.totient := by
          rw [htot]; ring
  · rw [htot]
    exact Nat.mul_le_mul_left _ (Nat.totient_le _)

private def checkPairB (B fm fn : ℕ) : Bool :=
  let (phiSm, rm, tm) := stripBounds B fm
  let (phiSn, rn, tn) := stripBounds B fn
  phiSm != 0 && phiSn != 0 &&
  rm < (B + 1) ^ (tm + 1) && rn < (B + 1) ^ (tn + 1) &&
  ( (B + 1) ^ tm * (phiSn * rn) < B ^ tm * (phiSm * rm) ||
    (B + 1) ^ tn * (phiSm * rm) < B ^ tn * (phiSn * rn) )

private lemma checkPairB_sound {B fm fn : ℕ} (hB : 2 ≤ B) (hfm : 0 < fm) (hfn : 0 < fn)
    (h : checkPairB B fm fn = true) : fm.totient ≠ fn.totient := by
  simp only [checkPairB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5 | h5⟩
  · have hbm := stripBounds_spec hB hfm h1 h3
    have hbn := stripBounds_spec hB hfn h2 h4
    intro heq
    have hle1 : (B + 1) ^ (stripBounds B fm).2.2 * fn.totient ≤
        (B + 1) ^ (stripBounds B fm).2.2 * ((stripBounds B fn).1 * (stripBounds B fn).2.1) :=
      Nat.mul_le_mul_left _ hbn.2
    rw [← heq] at hle1
    exact absurd (lt_of_le_of_lt hle1 (lt_of_lt_of_le h5 hbm.1)) (lt_irrefl _)
  · have hbm := stripBounds_spec hB hfm h1 h3
    have hbn := stripBounds_spec hB hfn h2 h4
    intro heq
    have hle1 : (B + 1) ^ (stripBounds B fn).2.2 * fm.totient ≤
        (B + 1) ^ (stripBounds B fn).2.2 * ((stripBounds B fm).1 * (stripBounds B fm).2.1) :=
      Nat.mul_le_mul_left _ hbm.2
    rw [heq] at hle1
    exact absurd (lt_of_le_of_lt hle1 (lt_of_lt_of_le h5 hbn.1)) (lt_irrefl _)

private def checkPair (fm fn : ℕ) : Bool :=
  checkPairB 300 fm fn || checkPairB 1000 fm fn || checkPairB 5000 fm fn

private lemma checkPair_sound {fm fn : ℕ} (hfm : 0 < fm) (hfn : 0 < fn)
    (h : checkPair fm fn = true) : fm.totient ≠ fn.totient := by
  simp only [checkPair, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact checkPairB_sound (by omega) hfm hfn h
  · exact checkPairB_sound (by omega) hfm hfn h
  · exact checkPairB_sound (by omega) hfm hfn h

private def checkM (m : ℕ) : Bool :=
  let fm := (fibPair m).1
  let (phiSm, rm, tm) := stripBounds 300 fm
  let fastOk := phiSm != 0 && rm < 301 ^ (tm + 1)
  if fastOk && 301 ^ tm * (fibPair (m - 2)).1 < 300 ^ tm * (phiSm * rm) then
    true
  else
    let lo := max 9 (m / 2 + 1)
    let hi := m - 2
    (List.range (hi + 1 - lo)).all fun i =>
      let n := lo + i
      let fn := (fibPair n).1
      (fastOk && 301 ^ tm * fn < 300 ^ tm * (phiSm * rm)) || checkPair fm fn

lemma checkM_sound {m : ℕ} (hm : 11 ≤ m) (h : checkM m = true) :
    ∀ n, 8 < n → n + 2 ≤ m → m < 2 * n → (Nat.fib n).totient ≠ (Nat.fib m).totient := by
  intro n hn hnm hm2
  have hfm_pos : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
  have hfn_pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hfm_eq : (fibPair m).1 = Nat.fib m := by rw [fibPair_eq]
  have hfn_eq : (fibPair n).1 = Nat.fib n := by rw [fibPair_eq]
  have hfm2_eq : (fibPair (m - 2)).1 = Nat.fib (m - 2) := by rw [fibPair_eq]
  dsimp only [checkM] at h
  rw [hfm_eq, hfm2_eq] at h
  split_ifs at h with hfast
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hfast
    rcases hfast with ⟨⟨hne, hlt⟩, hgt⟩
    have hbm := stripBounds_spec (B := 300) (by omega) hfm_pos hne hlt
    have hfib_le : Nat.fib n ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
    have htot_le : (Nat.fib n).totient ≤ Nat.fib (m - 2) :=
      le_trans (Nat.totient_le _) hfib_le
    have hmul : 301 ^ (stripBounds 300 (Nat.fib m)).2.2 * (Nat.fib n).totient ≤
        301 ^ (stripBounds 300 (Nat.fib m)).2.2 * Nat.fib (m - 2) :=
      Nat.mul_le_mul_left _ htot_le
    intro heq
    rw [heq] at hmul
    exact absurd (lt_of_le_of_lt hmul (lt_of_lt_of_le hgt hbm.1)) (lt_irrefl _)
  · rw [List.all_eq_true] at h
    set lo := max 9 (m / 2 + 1)
    set hi := m - 2
    have hlo_le : lo ≤ n := by omega
    have hn_le : n ≤ hi := by omega
    have hmem : n - lo ∈ List.range (hi + 1 - lo) := by
      rw [List.mem_range]; omega
    have hitem := h (n - lo) hmem
    have hadd : lo + (n - lo) = n := by omega
    simp only [hadd, hfn_eq, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hitem
    rcases hitem with ⟨⟨hne, hlt⟩, hgt⟩ | hpair
    · have hbm := stripBounds_spec (B := 300) (by omega) hfm_pos hne hlt
      have htot_le : (Nat.fib n).totient ≤ Nat.fib n := Nat.totient_le _
      have hmul : 301 ^ (stripBounds 300 (Nat.fib m)).2.2 * (Nat.fib n).totient ≤
          301 ^ (stripBounds 300 (Nat.fib m)).2.2 * Nat.fib n :=
        Nat.mul_le_mul_left _ htot_le
      intro heq
      rw [heq] at hmul
      exact absurd (lt_of_le_of_lt hmul (lt_of_lt_of_le hgt hbm.1)) (lt_irrefl _)
    · exact (checkPair_sound hfm_pos hfn_pos hpair).symm

private def checkAllH1 : Bool :=
  (List.range 290).all fun i => checkM (11 + i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
lemma checkAllH1_true : checkAllH1 = true := by decide

end OMA.Proof_mse_1595838_R1_H2_R2_H2_R1_H1

open OMA.Proof_mse_1595838_R1_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R2_H2_R1.H1 := by
  intro n k hn hk hkn hle
  have hm_ge : 11 ≤ n + k := by omega
  have hm_mem : (n + k) - 11 ∈ List.range 290 := by
    rw [List.mem_range]; omega
  have hall := List.all_eq_true.mp checkAllH1_true ((n + k) - 11) hm_mem
  have hadd : 11 + ((n + k) - 11) = n + k := by omega
  rw [hadd] at hall
  exact checkM_sound hm_ge hall n hn (by omega) (by omega)

