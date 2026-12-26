import OMAReductions.R_oeis_a248369_R1_H2_R1
import Mathlib

-- Step oeis-a248369.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a248369.R1.H2.R1
-- Credit: @mattdax

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Adapted from @kent234535's proof of oeis-a237614.R1.H1.
-- The prime list, sieve bound, checkpoints and query certificates are regenerated below.
-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357804
-- Adapt the prime-index check from the proof of A259731. It certifies
-- 1850 one-based indices using the prime bit and the count strictly below it.
-- Check the gap against m. For each exception check every positive m < n².
namespace GapCert

private def isPrimeTinyAux (n d rem : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    if d * d > n then true
    else !(n % d == 0) && isPrimeTinyAux n (d + 1) rem'

private lemma isPrimeTinyAux_sound (n : ℕ) :
    ∀ d rem, isPrimeTinyAux n d rem = true → ∀ k, d ≤ k → k < d + rem → k * k ≤ n → ¬ (k ∣ n)
  | _, 0, _, _, h1, h2, _, _ => by omega
  | d, rem + 1, h, k, hk1, hk2, hksq, hdvd => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1; omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      rcases h with ⟨hnd, hrest⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at hnd
      · exact isPrimeTinyAux_sound n (d + 1) rem hrest k hlt (by omega) hksq hdvd

private def isPrimeTiny (n : ℕ) : Bool :=
  decide (2 ≤ n) && isPrimeTinyAux n 2 26

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 653) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 26 := by nlinarith
  exact isPrimeTinyAux_sound n 2 26 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

private lemma isPrimeTiny_complete (n : ℕ) (hn : 2 ≤ n) :
    ∀ d rem, 2 ≤ d → isPrimeTinyAux n d rem = false → ¬ n.Prime
  | _, 0, _, h => by simp [isPrimeTinyAux] at h
  | d, rem + 1, hd2, h => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · rw [if_pos hgt] at h; contradiction
    · rw [if_neg hgt, Bool.and_eq_false_iff] at h
      rcases h with hdiv | hrest
      · have hmod : n % d = 0 := by simpa using hdiv
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hd_lt : d < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
      · exact isPrimeTiny_complete n hn (d + 1) rem (by omega) hrest

private lemma isPrimeTiny_false {n : ℕ} (h : isPrimeTiny n = false) : ¬ n.Prime := by
  dsimp [isPrimeTiny] at h
  cases hb : decide (2 ≤ n)
  · intro hp; have := hp.two_le; simp only [decide_eq_false_iff_not] at hb; omega
  · rw [hb, Bool.true_and] at h
    rw [decide_eq_true_eq] at hb
    exact isPrimeTiny_complete n hb 2 26 (by decide) h

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
   631, 641, 643, 647, 653]

private lemma smallPrimes_complete :
    (List.range 654).all (fun p => !isPrimeTiny p || smallPrimes.contains p) = true := by decide +kernel

private lemma smallPrimes_ok :
    smallPrimes.all (fun p => isPrimeTiny p && decide (2 ≤ p) && decide (p ≤ 653)) = true := by decide +kernel

private lemma smallPrimes_spec {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 2 ≤ p ∧ p ≤ 653 := by
  have h := List.all_eq_true.mp smallPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isPrimeTiny_sound h.2 h.1.1, h.1.2, h.2⟩

private lemma mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 653) : p ∈ smallPrimes := by
  have h := List.all_eq_true.mp smallPrimes_complete p (List.mem_range.mpr (by omega))
  have ht : isPrimeTiny p = true := by
    cases hb : isPrimeTiny p
    · exact absurd hp (isPrimeTiny_false hb)
    · rfl
  simp only [ht, Bool.not_true, Bool.false_or] at h
  exact List.contains_iff_mem.mp h

private def doubleStep (step m : ℕ) : ℕ := m ||| (m <<< step)

private lemma doubleStep_sound {p step m : ℕ} (hstep : p ∣ step)
    (hm : ∀ j, m.testBit j = true → p ∣ j) :
    ∀ j, (doubleStep step m).testBit j = true → p ∣ j := by
  intro j hj
  rw [doubleStep, Nat.testBit_or, Bool.or_eq_true] at hj
  rcases hj with h1 | h2
  · exact hm j h1
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hd := hm (j - step) h2.2
    rw [← Nat.sub_add_cancel h2.1]
    exact dvd_add hd hstep

private lemma doubleStep_covers {p step m : ℕ} (hstep : p ∣ step)
    (hm : ∀ j < step, p ∣ j → m.testBit j = true) :
    ∀ j < 2 * step, p ∣ j → (doubleStep step m).testBit j = true := by
  intro j hj hdiv
  rw [doubleStep, Nat.testBit_or, Bool.or_eq_true]
  by_cases hlt : j < step
  · exact Or.inl (hm j hlt hdiv)
  · right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, hm (j - step) (by omega) (Nat.dvd_sub hdiv hstep)⟩

private def makePeriodAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | t + 1, step, m =>
    match Nat.ble 17037 step with
    | true => m
    | false => makePeriodAux t (Nat.mul 2 step) (doubleStep step m)

private lemma makePeriodAux_sound {p : ℕ} :
    ∀ t step m, p ∣ step → (∀ j, m.testBit j = true → p ∣ j) →
      ∀ j, (makePeriodAux t step m).testBit j = true → p ∣ j
  | 0, _, m, _, hm, j, hj => hm j hj
  | t + 1, step, m, hs, hm, j, hj => by
    dsimp [makePeriodAux] at hj
    cases hble : Nat.ble 17037 step
    · rw [hble] at hj
      dsimp only at hj
      exact makePeriodAux_sound t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2)
        (doubleStep_sound hs hm) j hj
    · rw [hble] at hj
      dsimp only at hj
      exact hm j hj

private lemma makePeriodAux_covers {p : ℕ} :
    ∀ t step m, p ∣ step → 17037 ≤ 2 ^ t * step →
      (∀ j < step, p ∣ j → m.testBit j = true) →
      ∀ j < 17037, p ∣ j → (makePeriodAux t step m).testBit j = true
  | 0, step, m, _, hpow, hm, j, hj, hdiv => by
    have hlt : j < step := by simp at hpow; omega
    exact hm j hlt hdiv
  | t + 1, step, m, hs, hpow, hm, j, hj, hdiv => by
    dsimp [makePeriodAux]
    cases hble : Nat.ble 17037 step
    · dsimp only
      have hpow' : 17037 ≤ 2 ^ t * (2 * step) := by
        rw [pow_succ'] at hpow; linarith
      exact makePeriodAux_covers t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2) hpow'
        (doubleStep_covers hs hm) j hj hdiv
    · dsimp only
      have hle : 17037 ≤ step := Nat.ble_eq.mp hble
      exact hm j (by omega) hdiv

private def makePeriodMask (p : ℕ) : ℕ := makePeriodAux 14 p 1

private lemma makePeriodMask_sound {p : ℕ} :
    ∀ j, (makePeriodMask p).testBit j = true → p ∣ j := by
  intro j hj
  refine makePeriodAux_sound 14 p 1 dvd_rfl (fun k hk => ?_) j hj
  have hk0 : k = 0 := by
    by_contra hne
    have hlt : (1 : ℕ) < 2 ^ k := one_lt_pow₀ (by decide) hne
    have hf := Nat.testBit_lt_two_pow hlt
    rw [hf] at hk; contradiction
  subst hk0; exact dvd_zero p

private lemma makePeriodMask_covers {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ j < 17037, p ∣ j → (makePeriodMask p).testBit j = true := by
  refine makePeriodAux_covers 14 p 1 dvd_rfl (by nlinarith [show 2 ^ 14 = 16384 by decide]) (fun j hj hdiv => ?_)
  rcases hdiv with ⟨t, rfl⟩
  have ht0 : t = 0 := by
    cases t with
    | zero => rfl
    | succ u => nlinarith
  subst ht0; rw [Nat.mul_zero]; rfl

private def periodMasks : List (ℕ × ℕ) := smallPrimes.map (fun p => (p, makePeriodMask p))

private def WMask : ℕ := (1 <<< 16384) - 1

private lemma WMask_testBit (i : ℕ) : WMask.testBit i = decide (i < 16384) := by
  simp only [WMask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private def sieveZeroAux : List (ℕ × ℕ) → ℕ
  | [] => 3
  | (p, pm) :: rest =>
    let twoP := Nat.mul 2 p
    ((pm >>> twoP) <<< twoP) ||| sieveZeroAux rest

private lemma testBit_three (i : ℕ) : (3 : ℕ).testBit i = decide (i < 2) := by
  rcases Nat.lt_trichotomy i 2 with h | rfl | h
  · interval_cases i <;> decide
  · have := Nat.testBit_lt_two_pow (show (3 : ℕ) < 2 ^ 2 by decide); simp [this]
  · have hlt : (3 : ℕ) < 2 ^ i := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h.le)
    have := Nat.testBit_lt_two_pow hlt; simp [this, show ¬ (i < 2) by omega]

private lemma sieveZeroAux_testBit (ps : List (ℕ × ℕ)) (i : ℕ) :
    (sieveZeroAux ps).testBit i = true ↔ i < 2 ∨ ∃ x ∈ ps, 2 * x.1 ≤ i ∧ x.2.testBit i = true := by
  induction ps with
  | nil => simp [sieveZeroAux, testBit_three]
  | cons x xs ih =>
    rcases x with ⟨p, pm⟩
    simp only [sieveZeroAux, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]
    have hshift : (((pm >>> (Nat.mul 2 p)) <<< (Nat.mul 2 p)).testBit i = true) ↔ 2 * p ≤ i ∧ pm.testBit i = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
      change 2 * p ≤ i ∧ pm.testBit (2 * p + (i - 2 * p)) = true ↔ 2 * p ≤ i ∧ pm.testBit i = true
      constructor
      · rintro ⟨hle, hb⟩; rw [show 2 * p + (i - 2 * p) = i by omega] at hb; exact ⟨hle, hb⟩
      · rintro ⟨hle, hb⟩; refine ⟨hle, ?_⟩; rw [show 2 * p + (i - 2 * p) = i by omega]; exact hb
    rw [hshift]
    tauto

private def segInvZero : ℕ := WMask ^^^ (sieveZeroAux periodMasks &&& WMask)

private lemma segInvZero_testBit {i : ℕ} (hi : i < 16384) :
    segInvZero.testBit i = true ↔ i.Prime := by
  have hw : WMask.testBit i = true := by simp [WMask_testBit, hi]
  have hxor : segInvZero.testBit i = true ↔ (sieveZeroAux periodMasks).testBit i = false := by
    simp only [segInvZero, Nat.testBit_xor, Nat.testBit_and, hw, Bool.and_true]
    cases (sieveZeroAux periodMasks).testBit i <;> decide
  rw [hxor]
  constructor
  · intro hfalse
    have hnot : ¬ (i < 2 ∨ ∃ x ∈ periodMasks, 2 * x.1 ≤ i ∧ x.2.testBit i = true) := by
      intro htr
      have := (sieveZeroAux_testBit periodMasks i).mpr htr
      rw [this] at hfalse; contradiction
    have hi2 : 2 ≤ i := by omega
    by_contra hnp
    have hq_pr := Nat.minFac_prime (n := i) (by omega)
    have hq_sq : i.minFac * i.minFac ≤ i := by
      simpa [sq] using Nat.minFac_sq_le_self (n := i) (by omega) hnp
    have hq_dvd := Nat.minFac_dvd i
    have hq_le : i.minFac ≤ 653 := by nlinarith [hq_pr.two_le]
    have hq_mem : i.minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : (i.minFac, makePeriodMask i.minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨i.minFac, hq_mem, rfl⟩
    have hq_ne : i.minFac ≠ i := fun heq => hnp (heq ▸ hq_pr)
    have h2q : 2 * i.minFac ≤ i := by
      rcases hq_dvd with ⟨t, ht⟩
      have ht2 : 2 ≤ t := by
        cases t with
        | zero => simp at ht; omega
        | succ u =>
          cases u with
          | zero => simp at ht; exact absurd ht.symm hq_ne
          | succ _ => omega
      nlinarith
    have hcov := makePeriodMask_covers hq_pr.two_le i (by omega) hq_dvd
    exact hnot (Or.inr ⟨(i.minFac, makePeriodMask i.minFac), hpm_mem, h2q, hcov⟩)
  · intro hip
    cases hb : (sieveZeroAux periodMasks).testBit i
    · rfl
    · exfalso
      rcases (sieveZeroAux_testBit periodMasks i).mp hb with hi2 | ⟨⟨p, pm⟩, hmem, h2p, hbit⟩
      · have := hip.two_le; omega
      · rw [periodMasks, List.mem_map] at hmem
        rcases hmem with ⟨q, hq_mem, heq⟩
        injection heq with hpq hpm
        subst hpq hpm
        have hqp := (smallPrimes_spec hq_mem).1
        have hq2 := hqp.two_le
        have hdvd := makePeriodMask_sound i hbit
        rcases hip.eq_one_or_self_of_dvd q hdvd with h1 | hself
        · omega
        · omega

private lemma segInvZero_lt : segInvZero < 2 ^ 16384 := by
  have hmod : segInvZero % 2 ^ 16384 = segInvZero := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 16384
    · simp [hi]
    · have hw : WMask.testBit i = false := by simp [WMask_testBit, hi]
      simp [hi, segInvZero, Nat.testBit_xor, Nat.testBit_and, hw]
  rw [← hmod]
  exact Nat.mod_lt _ (by positivity)

private def sieveHiAux (B : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, pm) :: rest => (pm >>> (Nat.mod B p)) ||| sieveHiAux B rest

private lemma sieveHiAux_testBit (B : ℕ) (ps : List (ℕ × ℕ)) (i : ℕ) :
    (sieveHiAux B ps).testBit i = true ↔ ∃ x ∈ ps, x.2.testBit (B % x.1 + i) = true := by
  induction ps with
  | nil => simp [sieveHiAux]
  | cons x xs ih =>
    rcases x with ⟨p, pm⟩
    simp only [sieveHiAux, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp,
      Nat.testBit_shiftRight]
    rfl

private def segInvHi (B : ℕ) : ℕ := WMask ^^^ (sieveHiAux B periodMasks &&& WMask)

private lemma segInvHi_testBit {B i : ℕ} (hBlo : 16384 ≤ B) (hBhi : B + 16384 ≤ 426409) (hi : i < 16384) :
    (segInvHi B).testBit i = true ↔ (B + i).Prime := by
  have hw : WMask.testBit i = true := by simp [WMask_testBit, hi]
  have hxor : (segInvHi B).testBit i = true ↔ (sieveHiAux B periodMasks).testBit i = false := by
    simp only [segInvHi, Nat.testBit_xor, Nat.testBit_and, hw, Bool.and_true]
    cases (sieveHiAux B periodMasks).testBit i <;> decide
  rw [hxor]
  constructor
  · intro hfalse
    have hnot : ¬ ∃ x ∈ periodMasks, x.2.testBit (B % x.1 + i) = true := by
      intro htr
      have := (sieveHiAux_testBit B periodMasks i).mpr htr
      rw [this] at hfalse; contradiction
    by_contra hnp
    have hq_pr := Nat.minFac_prime (n := B + i) (by omega)
    have hq_sq : (B + i).minFac * (B + i).minFac ≤ B + i := by
      simpa [sq] using Nat.minFac_sq_le_self (n := B + i) (by omega) hnp
    have hq_dvd := Nat.minFac_dvd (B + i)
    have hq_le : (B + i).minFac ≤ 653 := by nlinarith [hq_pr.two_le]
    have hq_mem : (B + i).minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : ((B + i).minFac, makePeriodMask (B + i).minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨(B + i).minFac, hq_mem, rfl⟩
    have hdvd_rem : (B + i).minFac ∣ B % (B + i).minFac + i := by
      have hdm := Nat.div_add_mod B (B + i).minFac
      have hsub : (B + i).minFac * (B / (B + i).minFac) + (B % (B + i).minFac + i) = B + i := by omega
      have hd1 : (B + i).minFac ∣ (B + i).minFac * (B / (B + i).minFac) := dvd_mul_right _ _
      exact (Nat.dvd_add_right hd1).mp (hsub.symm ▸ hq_dvd)
    have hlt_rem : B % (B + i).minFac + i < 17037 := by
      have hm := Nat.mod_lt B hq_pr.pos
      omega
    have hcov := makePeriodMask_covers hq_pr.two_le (B % (B + i).minFac + i) hlt_rem hdvd_rem
    exact hnot ⟨((B + i).minFac, makePeriodMask (B + i).minFac), hpm_mem, hcov⟩
  · intro hbp
    cases hb : (sieveHiAux B periodMasks).testBit i
    · rfl
    · exfalso
      rcases (sieveHiAux_testBit B periodMasks i).mp hb with ⟨⟨p, pm⟩, hmem, hbit⟩
      rw [periodMasks, List.mem_map] at hmem
      rcases hmem with ⟨q, hq_mem, heq⟩
      injection heq with hpq hpm
      subst hpq hpm
      have hqspec := smallPrimes_spec hq_mem
      have hdvd_rem := makePeriodMask_sound (B % q + i) hbit
      have hdvd_sum : q ∣ B + i := by
        have hdm := Nat.div_add_mod B q
        have hsub : q * (B / q) + (B % q + i) = B + i := by omega
        rw [← hsub]
        exact dvd_add (dvd_mul_right _ _) hdvd_rem
      rcases hbp.eq_one_or_self_of_dvd q hdvd_sum with h1 | hself <;> omega

private lemma segInvHi_lt (B : ℕ) : segInvHi B < 2 ^ 16384 := by
  have hmod : segInvHi B % 2 ^ 16384 = segInvHi B := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 16384
    · simp [hi]
    · have hw : WMask.testBit i = false := by simp [WMask_testBit, hi]
      simp [hi, segInvHi, Nat.testBit_xor, Nat.testBit_and, hw]
  rw [← hmod]
  exact Nat.mod_lt _ (by positivity)

private def doubleMask (P : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | t + 1, m => doubleMask (Nat.mul 2 P) t (m ||| (m <<< P))

private lemma doubleMask_lt :
    ∀ t P m, 0 < P → m < 2 ^ P → doubleMask P t m < 2 ^ (2 ^ t * P)
  | 0, P, m, _, hm => by simpa [doubleMask] using hm
  | t + 1, P, m, hP, hm => by
    dsimp [doubleMask]
    have hlt2 : (m ||| (m <<< P)) < 2 ^ (2 * P) := by
      have hmod : (m ||| (m <<< P)) % 2 ^ (2 * P) = (m ||| (m <<< P)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow]
        by_cases hi : i < 2 * P
        · simp [hi]
        · have h1 : m.testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
          have h2 : (m <<< P).testBit i = false := by
            rw [Nat.testBit_shiftLeft]
            by_cases hpi : P ≤ i
            · have hm2 : m.testBit (i - P) = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hpi, hm2]
            · simp [hpi]
          simp [hi, Nat.testBit_or, h1, h2]
      rw [← hmod]
      exact Nat.mod_lt _ (by positivity)
    have hrec := doubleMask_lt t (2 * P) (m ||| (m <<< P)) (by omega) hlt2
    rwa [show 2 ^ t * (2 * P) = 2 ^ (t + 1) * P by rw [pow_succ']; ring] at hrec

private lemma doubleMask_testBit :
    ∀ t P m, 0 < P → m < 2 ^ P → ∀ j < 2 ^ t * P, (doubleMask P t m).testBit j = m.testBit (j % P)
  | 0, P, m, _, _, j, hj => by
    simp only [pow_zero, one_mul] at hj
    simp [doubleMask, Nat.mod_eq_of_lt hj]
  | t + 1, P, m, hP, hm, j, hj => by
    dsimp [doubleMask]
    have hlt2 : (m ||| (m <<< P)) < 2 ^ (2 * P) := by
      have h := doubleMask_lt 1 P m hP hm
      simpa [doubleMask] using h
    have hj' : j < 2 ^ t * (2 * P) := by rw [pow_succ'] at hj; linarith
    rw [doubleMask_testBit t (2 * P) (m ||| (m <<< P)) (by omega) hlt2 j hj']
    rw [Nat.testBit_or]
    have hjmod : j % (2 * P) < 2 * P := Nat.mod_lt j (by omega)
    by_cases hltP : j % (2 * P) < P
    · have hsr : (m <<< P).testBit (j % (2 * P)) = false := by
        rw [Nat.testBit_shiftLeft]
        simp [show ¬ (P ≤ j % (2 * P)) by omega]
      have hmodP : (j % (2 * P)) % P = j % P := Nat.mod_mod_of_dvd j ⟨2, Nat.mul_comm 2 P⟩
      have heq : j % (2 * P) = j % P := by rw [← Nat.mod_eq_of_lt hltP, hmodP]
      rw [hsr, Bool.or_false, heq]
    · have hgeP : P ≤ j % (2 * P) := by omega
      have hf : m.testBit (j % (2 * P)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hgeP))
      rw [hf, Bool.false_or, Nat.testBit_shiftLeft]
      simp only [hgeP, decide_true, Bool.true_and]
      have heq : j % (2 * P) - P = j % P := by
        have h1 : (j % (2 * P)) % P = j % P := Nat.mod_mod_of_dvd j ⟨2, Nat.mul_comm 2 P⟩
        have hdm := Nat.div_add_mod (j % (2 * P)) P
        have hdiv : (j % (2 * P)) / P = 1 := by
          have : 1 ≤ (j % (2 * P)) / P := Nat.div_pos hgeP hP
          have : (j % (2 * P)) / P < 2 := Nat.div_lt_iff_lt_mul hP |>.mpr (by linarith)
          omega
        rw [hdiv, Nat.mul_one, h1] at hdm
        rw [← hdm, Nat.add_sub_cancel_left]
      rw [heq]

private def mkSwarMask (k : ℕ) : ℕ :=
  let W := 2 ^ k
  doubleMask (2 * W) (13 - k) ((1 <<< W) - 1)

private lemma mkSwarMask_lt (k : ℕ) (hk : k ≤ 13) : mkSwarMask k < 2 ^ 16384 := by
  dsimp [mkSwarMask]
  have hlt_m : (1 <<< 2 ^ k) - 1 < 2 ^ (2 * 2 ^ k) := by
    rw [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ 2 ^ k ≤ 2 ^ (2 * 2 ^ k) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ 2 ^ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  have h := doubleMask_lt (13 - k) (2 * 2 ^ k) ((1 <<< 2 ^ k) - 1) (by positivity) hlt_m
  have hpow : 2 ^ (13 - k) * (2 * 2 ^ k) = 16384 := by
    calc
      2 ^ (13 - k) * (2 * 2 ^ k) = 2 * (2 ^ (13 - k) * 2 ^ k) := by ring
      _ = 2 * 2 ^ (13 - k + k) := by rw [← pow_add]
      _ = 2 * 2 ^ 13 := by rw [Nat.sub_add_cancel hk]
      _ = 16384 := by decide
  rwa [hpow] at h

private lemma mkSwarMask_testBit (k : ℕ) (hk : k ≤ 13) (j : ℕ) :
    (mkSwarMask k).testBit j = if j < 16384 then decide (j % (2 * 2 ^ k) < 2 ^ k) else false := by
  by_cases hj : j < 16384
  · rw [if_pos hj]
    dsimp [mkSwarMask]
    have hlt_m : (1 <<< 2 ^ k) - 1 < 2 ^ (2 * 2 ^ k) := by
      rw [Nat.shiftLeft_eq, one_mul]
      have h1 : 2 ^ 2 ^ k ≤ 2 ^ (2 * 2 ^ k) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 ≤ 2 ^ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    have hpow : 2 ^ (13 - k) * (2 * 2 ^ k) = 16384 := by
      calc
        2 ^ (13 - k) * (2 * 2 ^ k) = 2 * (2 ^ (13 - k) * 2 ^ k) := by ring
        _ = 2 * 2 ^ (13 - k + k) := by rw [← pow_add]
        _ = 2 * 2 ^ 13 := by rw [Nat.sub_add_cancel hk]
        _ = 16384 := by decide
    rw [doubleMask_testBit (13 - k) (2 * 2 ^ k) ((1 <<< 2 ^ k) - 1) (by positivity) hlt_m j (by omega)]
    simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  · rw [if_neg hj]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (mkSwarMask_lt k hk) (Nat.pow_le_pow_right (by decide) (by omega)))

private def swM0 : ℕ := mkSwarMask 0
private def swM1 : ℕ := mkSwarMask 1
private def swM2 : ℕ := mkSwarMask 2
private def swM3 : ℕ := mkSwarMask 3
private def swM4 : ℕ := mkSwarMask 4
private def swM5 : ℕ := mkSwarMask 5
private def swM6 : ℕ := mkSwarMask 6
private def swM7 : ℕ := mkSwarMask 7
private def swM8 : ℕ := mkSwarMask 8
private def swM9 : ℕ := mkSwarMask 9
private def swM10 : ℕ := mkSwarMask 10
private def swM11 : ℕ := mkSwarMask 11
private def swM12 : ℕ := mkSwarMask 12
private def swM13 : ℕ := mkSwarMask 13

private def swarStep (mask shift x : ℕ) : ℕ :=
  (x &&& mask) + ((x >>> shift) &&& mask)

private def swarMask : ℕ → ℕ
  | 0 => swM0 | 1 => swM1 | 2 => swM2 | 3 => swM3
  | 4 => swM4 | 5 => swM5 | 6 => swM6 | 7 => swM7
  | 8 => swM8 | 9 => swM9 | 10 => swM10 | 11 => swM11
  | 12 => swM12 | _ => swM13

private def swarShift : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096 | _ => 8192

private def swarRun (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => swarStep (swarMask k) (swarShift k) (swarRun x k)

private def swarPop (x : ℕ) : ℕ := swarRun x 14

private def laneSum (W : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | cnt + 1, x => x % 2 ^ W + laneSum W cnt (x >>> W)

private lemma shiftRight_add (x a b : ℕ) : (x >>> a) >>> b = x >>> (a + b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_shiftRight, Nat.add_assoc]

private lemma laneSum_step_aux (W : ℕ) (hW : 0 < W) :
    ∀ cnt bound x mask,
      2 * bound < 2 ^ (2 * W) →
      x < 2 ^ (2 * W * cnt) →
      (∀ i < 2 * cnt, (x >>> (i * W)) % 2 ^ W ≤ bound) →
      (∀ j < 2 * W * cnt, mask.testBit j = decide (j % (2 * W) < W)) →
      (∀ j, 2 * W * cnt ≤ j → mask.testBit j = false) →
      let x' := swarStep mask W x
      x' < 2 ^ (2 * W * cnt) ∧
      (∀ i < cnt, (x' >>> (i * (2 * W))) % 2 ^ (2 * W) ≤ 2 * bound) ∧
      laneSum (2 * W) cnt x' = laneSum W (2 * cnt) x
  | 0, bound, x, mask, _, hx, _, _, hm_hi => by
    have hx0 : x = 0 := by simp at hx; exact hx
    have hm0 : mask = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      simpa using hm_hi j (Nat.zero_le j)
    subst hx0 hm0
    simp [swarStep, laneSum]
  | cnt + 1, bound, x, mask, h2b, hx, hlanes, hm_lo, hm_hi => by
    set x_hi := x >>> (2 * W)
    set mask_hi := mask >>> (2 * W)
    have hx_hi_lt : x_hi < 2 ^ (2 * W * cnt) := by
      rw [show x_hi = x / 2 ^ (2 * W) from Nat.shiftRight_eq_div_pow x (2 * W)]
      apply Nat.div_lt_of_lt_mul
      rwa [← pow_add, show 2 * W + 2 * W * cnt = 2 * W * (cnt + 1) by ring]
    have hm_lo' : ∀ j < 2 * W * cnt, mask_hi.testBit j = decide (j % (2 * W) < W) := by
      intro j hj
      rw [show mask_hi = mask >>> (2 * W) from rfl, Nat.testBit_shiftRight]
      rw [hm_lo (2 * W + j) (by nlinarith)]
      simp [Nat.add_mod_left]
    have hm_hi' : ∀ j, 2 * W * cnt ≤ j → mask_hi.testBit j = false := by
      intro j hj
      rw [show mask_hi = mask >>> (2 * W) from rfl, Nat.testBit_shiftRight]
      exact hm_hi (2 * W + j) (by nlinarith)
    have hlanes_hi : ∀ i < 2 * cnt, (x_hi >>> (i * W)) % 2 ^ W ≤ bound := by
      intro i hi
      rw [show x_hi = x >>> (2 * W) from rfl, shiftRight_add,
        show 2 * W + i * W = (i + 2) * W by ring]
      exact hlanes (i + 2) (by omega)
    have hrec := laneSum_step_aux W hW cnt bound x_hi mask_hi h2b hx_hi_lt hlanes_hi hm_lo' hm_hi'
    rcases hrec with ⟨hx'_hi_lt, hlanes'_hi, hsum_hi⟩
    have hmodA : (x &&& mask) % 2 ^ (2 * W) = x % 2 ^ W := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_mod_two_pow]
      by_cases hj2 : j < 2 * W
      · have hm_j := hm_lo j (by nlinarith)
        rw [Nat.mod_eq_of_lt hj2] at hm_j
        rw [hm_j]
        by_cases hjW : j < W
        · simp [hj2, hjW]
        · simp [hj2, hjW]
      · simp [hj2, show ¬ (j < W) by omega]
    have hmodB : ((x >>> W) &&& mask) % 2 ^ (2 * W) = (x >>> W) % 2 ^ W := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_mod_two_pow]
      by_cases hj2 : j < 2 * W
      · have hm_j := hm_lo j (by nlinarith)
        rw [Nat.mod_eq_of_lt hj2] at hm_j
        rw [hm_j]
        by_cases hjW : j < W
        · simp [hj2, hjW]
        · simp [hj2, hjW]
      · simp [hj2, show ¬ (j < W) by omega]
    have hdivA : (x &&& mask) >>> (2 * W) = x_hi &&& mask_hi := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp [x_hi, mask_hi, Nat.testBit_shiftRight, Nat.testBit_and]
    have hdivB : ((x >>> W) &&& mask) >>> (2 * W) = (x_hi >>> W) &&& mask_hi := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp [x_hi, mask_hi, Nat.testBit_shiftRight, Nat.testBit_and,
        show W + (2 * W + j) = 2 * W + (W + j) by omega]
    have ha_le : x % 2 ^ W ≤ bound := by simpa using hlanes 0 (by omega)
    have hb_le : (x >>> W) % 2 ^ W ≤ bound := by simpa using hlanes 1 (by omega)
    have hsum_lo : x % 2 ^ W + (x >>> W) % 2 ^ W < 2 ^ (2 * W) := by omega
    have hsplitA : x &&& mask = 2 ^ (2 * W) * (x_hi &&& mask_hi) + x % 2 ^ W := by
      have hdm := Nat.div_add_mod (x &&& mask) (2 ^ (2 * W))
      rw [← Nat.shiftRight_eq_div_pow, hdivA, hmodA] at hdm
      exact hdm.symm
    have hsplitB : (x >>> W) &&& mask = 2 ^ (2 * W) * ((x_hi >>> W) &&& mask_hi) + (x >>> W) % 2 ^ W := by
      have hdm := Nat.div_add_mod ((x >>> W) &&& mask) (2 ^ (2 * W))
      rw [← Nat.shiftRight_eq_div_pow, hdivB, hmodB] at hdm
      exact hdm.symm
    have hxp : swarStep mask W x =
        2 ^ (2 * W) * swarStep mask_hi W x_hi + (x % 2 ^ W + (x >>> W) % 2 ^ W) := by
      dsimp [swarStep]
      rw [hsplitA, hsplitB]
      ring
    have hx'_mod : swarStep mask W x % 2 ^ (2 * W) = x % 2 ^ W + (x >>> W) % 2 ^ W := by
      rw [hxp, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lo]
    have hx'_div : swarStep mask W x >>> (2 * W) = swarStep mask_hi W x_hi := by
      rw [Nat.shiftRight_eq_div_pow, hxp, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt hsum_lo, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [hxp, show 2 * W * (cnt + 1) = 2 * W + 2 * W * cnt by ring, pow_add]
      nlinarith [show 0 < 2 ^ (2 * W) by positivity]
    · intro i hi
      cases i with
      | zero => simpa [hx'_mod] using (by omega : x % 2 ^ W + (x >>> W) % 2 ^ W ≤ 2 * bound)
      | succ j =>
        rw [show (j + 1) * (2 * W) = 2 * W + j * (2 * W) by ring,
          ← shiftRight_add (swarStep mask W x) (2 * W) (j * (2 * W)), hx'_div]
        exact hlanes'_hi j (by omega)
    · dsimp [laneSum]
      rw [hx'_mod, hx'_div, hsum_hi]
      have hl_unfold : laneSum W (2 * (cnt + 1)) x =
          x % 2 ^ W + ((x >>> W) % 2 ^ W + laneSum W (2 * cnt) (x >>> (W + W))) := by
        rw [show 2 * (cnt + 1) = (2 * cnt + 1) + 1 by omega]
        dsimp [laneSum]
        rw [shiftRight_add x W W]
      have hxr : x_hi = x >>> (W + W) := congrArg (x >>> ·) (by omega)
      rw [hl_unfold, ← hxr]
      ring

private def popBits (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => popBits x n + if x.testBit n then 1 else 0

private lemma popBits_shiftRight (x : ℕ) :
    ∀ n, popBits (x >>> 1) n + (if x.testBit 0 then 1 else 0) = popBits x (n + 1)
  | 0 => by simp [popBits]
  | n + 1 => by
    have ih := popBits_shiftRight x n
    have h1 : popBits (x >>> 1) (n + 1) =
        popBits (x >>> 1) n + if x.testBit (n + 1) then 1 else 0 := by
      rw [popBits, Nat.testBit_shiftRight, show 1 + n = n + 1 by omega]
    have h2 : popBits x (n + 2) = popBits x (n + 1) + if x.testBit (n + 1) then 1 else 0 := rfl
    rw [h1, h2, ← ih]
    omega

private lemma laneSum_one_eq_popBits : ∀ n x, laneSum 1 n x = popBits x n
  | 0, _ => rfl
  | n + 1, x => by
    dsimp [laneSum]
    have hx0 : x % 2 = if x.testBit 0 then 1 else 0 := by
      have htb := Nat.testBit_mod_two_pow x 1 0
      simp only [pow_one] at htb
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · simp [h] at htb ⊢
      · simp [h] at htb ⊢
    rw [hx0, laneSum_one_eq_popBits n (x >>> 1)]
    calc (if x.testBit 0 then 1 else 0) + popBits (x >>> 1) n
        = popBits (x >>> 1) n + (if x.testBit 0 then 1 else 0) := Nat.add_comm _ _
      _ = popBits x (n + 1) := popBits_shiftRight x n

private lemma lt_two_pow_self : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow_self n
    rw [pow_succ']
    omega

private lemma swar_stage (k : ℕ) (hk : k ≤ 13) (x : ℕ)
    (hx : x < 2 ^ 16384)
    (hlanes : ∀ i < 2 ^ (14 - k), (x >>> (i * 2 ^ k)) % 2 ^ (2 ^ k) ≤ 2 ^ k) :
    let x' := swarStep (mkSwarMask k) (2 ^ k) x
    x' < 2 ^ 16384 ∧
    (∀ i < 2 ^ (13 - k), (x' >>> (i * 2 ^ (k + 1))) % 2 ^ (2 ^ (k + 1)) ≤ 2 ^ (k + 1)) ∧
    laneSum (2 ^ (k + 1)) (2 ^ (13 - k)) x' = laneSum (2 ^ k) (2 ^ (14 - k)) x := by
  have hpow : 2 * 2 ^ k * 2 ^ (13 - k) = 16384 := by
    calc
      2 * 2 ^ k * 2 ^ (13 - k) = 2 * (2 ^ k * 2 ^ (13 - k)) := by ring
      _ = 2 * 2 ^ (k + (13 - k)) := by rw [← pow_add]
      _ = 2 * 2 ^ 13 := by rw [Nat.add_sub_cancel' hk]
      _ = 16384 := by decide
  have hexp : 2 * 2 ^ (13 - k) = 2 ^ (14 - k) := by
    rw [show 14 - k = (13 - k) + 1 by omega, pow_succ']
  have h2W : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
  have hlt_bnd : 2 * 2 ^ k < 2 ^ (2 * 2 ^ k) := lt_two_pow_self (2 * 2 ^ k)
  have hx' : x < 2 ^ (2 * 2 ^ k * 2 ^ (13 - k)) := by rwa [hpow]
  have hm_lo : ∀ j < 2 * 2 ^ k * 2 ^ (13 - k),
      (mkSwarMask k).testBit j = decide (j % (2 * 2 ^ k) < 2 ^ k) := by
    intro j hj
    rw [hpow] at hj
    rw [mkSwarMask_testBit k hk j, if_pos hj]
  have hm_hi : ∀ j, 2 * 2 ^ k * 2 ^ (13 - k) ≤ j → (mkSwarMask k).testBit j = false := by
    intro j hj
    rw [hpow] at hj
    rw [mkSwarMask_testBit k hk j, if_neg (by omega)]
  have hlanes' : ∀ i < 2 * 2 ^ (13 - k), (x >>> (i * 2 ^ k)) % 2 ^ (2 ^ k) ≤ 2 ^ k := by
    intro i hi; exact hlanes i (by omega)
  have hres := laneSum_step_aux (2 ^ k) (by positivity) (2 ^ (13 - k)) (2 ^ k) x (mkSwarMask k)
    hlt_bnd hx' hlanes' hm_lo hm_hi
  rw [hpow, h2W, hexp] at hres
  exact hres

private lemma swarMask_eq (k : ℕ) (hk : k ≤ 13) : swarMask k = mkSwarMask k := by
  interval_cases k <;> rfl

private lemma swarShift_eq (k : ℕ) (hk : k ≤ 13) : swarShift k = 2 ^ k := by
  interval_cases k <;> rfl

private lemma swarRun_spec (x : ℕ) (hx : x < 2 ^ 16384) :
    ∀ k ≤ 14,
      swarRun x k < 2 ^ 16384 ∧
      (∀ i < 2 ^ (14 - k), (swarRun x k >>> (i * 2 ^ k)) % 2 ^ (2 ^ k) ≤ 2 ^ k) ∧
      laneSum (2 ^ k) (2 ^ (14 - k)) (swarRun x k) = popBits x 16384
  | 0, _ => by
    refine ⟨hx, ?_, ?_⟩
    · intro i _
      have : (x >>> (i * 2 ^ 0)) % 2 ^ (2 ^ 0) < 2 := Nat.mod_lt _ (by decide)
      omega
    · dsimp [swarRun]
      exact laneSum_one_eq_popBits 16384 x
  | k + 1, hk => by
    obtain ⟨hxk, hlk, hsk⟩ := swarRun_spec x hx k (by omega)
    obtain ⟨hx', hl', hs'⟩ := swar_stage k (by omega) (swarRun x k) hxk hlk
    have hrun : swarRun x (k + 1) = swarStep (mkSwarMask k) (2 ^ k) (swarRun x k) := by
      dsimp [swarRun]
      rw [swarMask_eq k (by omega), swarShift_eq k (by omega)]
    have hsub : 14 - (k + 1) = 13 - k := by omega
    rw [hrun, hsub]
    exact ⟨hx', hl', by rw [hs', hsk]⟩

private lemma swarPop_eq {x : ℕ} (hx : x < 2 ^ 16384) : swarPop x = popBits x 16384 := by
  obtain ⟨h14, _, hsum⟩ := swarRun_spec x hx 14 le_rfl
  dsimp [swarPop]
  have hfinal : laneSum (2 ^ 14) (2 ^ 0) (swarRun x 14) = swarRun x 14 := by
    rw [pow_zero]
    dsimp [laneSum]
    exact Nat.mod_eq_of_lt h14
  rw [← hfinal, hsum]

private def countRange (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => countRange B len + if (B + len).Prime then 1 else 0

private lemma count_prime_add (B : ℕ) :
    ∀ len, Nat.count Nat.Prime (B + len) = Nat.count Nat.Prime B + countRange B len
  | 0 => rfl
  | len + 1 => by
    rw [← Nat.add_assoc, Nat.count_succ, count_prime_add B len, countRange, Nat.add_assoc]

private lemma popBits_mask_eq {B inv : ℕ} (hinv_lt : inv < 2 ^ 16384)
    (hinv_spec : ∀ i < 16384, inv.testBit i = true ↔ (B + i).Prime)
    {len : ℕ} (hlen : len ≤ 16384) :
    swarPop (inv &&& ((1 <<< len) - 1)) = countRange B len := by
  set y := inv &&& ((1 <<< len) - 1)
  have hy_lt : y < 2 ^ 16384 := by
    have hmod : y % 2 ^ 16384 = y := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 16384
      · simp [hi]
      · have hf : inv.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hinv_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, y, Nat.testBit_and, hf]
    rw [← hmod]
    exact Nat.mod_lt _ (by positivity)
  rw [swarPop_eq hy_lt]
  have hpop : ∀ n ≤ 16384, popBits y n = countRange B (min n len) := by
    intro n hn
    induction n with
    | zero => simp [popBits, countRange]
    | succ m ih =>
      have ihm := ih (by omega)
      dsimp [popBits]
      rw [ihm]
      by_cases hml : m < len
      · have hmin : min (m + 1) len = m + 1 := by omega
        have hmin0 : min m len = m := by omega
        rw [hmin, hmin0, countRange]
        have hbit : y.testBit m = true ↔ (B + m).Prime := by
          simp only [y, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨h1, _⟩; exact (hinv_spec m (by omega)).mp h1
          · intro hp; exact ⟨(hinv_spec m (by omega)).mpr hp, hml⟩
        by_cases hp : (B + m).Prime
        · have hb : y.testBit m = true := hbit.mpr hp
          simp [hp, hb]
        · have hb : y.testBit m = false := by cases hc : y.testBit m <;> simp_all
          simp [hp, hb]
      · have hmin : min (m + 1) len = len := by omega
        have hmin0 : min m len = len := by omega
        rw [hmin, hmin0]
        have hf : y.testBit m = false := by
          simp [y, Nat.shiftLeft_eq, one_mul, show ¬ (m < len) by omega]
        simp [hf]
  simpa [hlen] using hpop 16384 le_rfl

private lemma popBits_full_eq {B inv : ℕ} (hinv_lt : inv < 2 ^ 16384)
    (hinv_spec : ∀ i < 16384, inv.testBit i = true ↔ (B + i).Prime) :
    swarPop inv = countRange B 16384 := by
  rw [swarPop_eq hinv_lt]
  have hpop : ∀ n ≤ 16384, popBits inv n = countRange B n := by
    intro n hn
    induction n with
    | zero => simp [popBits, countRange]
    | succ m ih =>
      dsimp [popBits, countRange]
      rw [ih (by omega)]
      by_cases hp : (B + m).Prime
      · have hb : inv.testBit m = true := (hinv_spec m (by omega)).mpr hp
        simp [hp, hb]
      · have hb : inv.testBit m = false := by cases hc : inv.testBit m <;> simp_all
        simp [hp, hb]
  exact hpop 16384 le_rfl

private def segInv (b : ℕ) : ℕ :=
  if b == 0 then segInvZero else segInvHi (16384 * b)

private lemma segInv_spec {b : ℕ} (hb : b < 26) :
    segInv b < 2 ^ 16384 ∧ ∀ i < 16384, (segInv b).testBit i = true ↔ (16384 * b + i).Prime := by
  dsimp [segInv]
  cases b with
  | zero => exact ⟨segInvZero_lt, fun i hi => by simpa using segInvZero_testBit hi⟩
  | succ k =>
    have hne : ((k + 1 : ℕ) == 0) = false := rfl
    rw [hne, if_neg Bool.false_ne_true]
    have hlo : 16384 ≤ 16384 * (k + 1) := Nat.le_mul_of_pos_right 16384 (Nat.succ_pos k)
    have hhi : 16384 * (k + 1) + 16384 ≤ 426409 := by omega
    exact ⟨segInvHi_lt _, fun i hi => segInvHi_testBit hlo hhi hi⟩

-- Lookup by a one-based index. Only the entries in the certified mask are used.
-- The table consists of blocks of 128 base-2^19 digits.
private def primeAtData (q : ℕ) : ℕ :=
  if q < 135 then
    if q < 67 then
      if q < 33 then
        if q < 16 then
          if q < 8 then
            if q < 4 then
              if q < 2 then
                if q < 1 then
                  0x58a00af40159802ab0054a00a84014a802930051a00a1c014180281004ee009ac013480265004be00964012b802510049600904011d8023900466008b401118021d004160082400fe801f7003e6007ac00f3801df003a60073c00e6801c900382006ec00db801b10035e0069400d180199003220063400c28017f002f6005d400b780167002c20057400ad8015100296004f4009c801370026600494008d801190022a0043c00868010700202003ec0078800ef001d2003940071800df001a60031c0062800c10017e002d40059800ad0014e0028c004e800970012a0022c004480083000fe001c400368006b000ce00194003080059000a60013c00248004700086000f4001d800350005e000ac0014800250003e00074000b8001300022000340005800070000a0000c000100000
                else
                  0xc9a0192403238064100c7a018bc03158062300c3e0185c03088060d00c0e017ec02f9805e700bb60175402e8805cf00b960172402df805b300b5a016ac02d38059f00b320165402c98058f00b02015dc02b28055d00aae0154402978052900a4e0146c028b8051500a220142c028480503009fe013f40275804e1009aa0133c0266804c700982012f40258804a9009460127402498048b00902011fc023480463008ba011540227804490088a0110c021f8042d0084e01094020d804190081e010240203803fd007f600fd401f8803e5007be00f5c01e8803cb0078e00ee401d9803ad0075200e8401cb8038f0071600ddc01b980371006da00d7c01ad80359006aa00d1c019e8033b0066e00cd40195803290063a00c4c018280301005f200bd40177802e7005c600b74016b802cf
              else
                if q < 3 then
                  0x14ae02924051e80a390146202884050f80a13013fa027dc04fa809ef013d60278c04ec809c70135a026a404d18099b0131e0262404c280977012e2025ac04af80959012aa0253c04a68094901286024d404978092b0124a0248c048e809070120a023e4047a808ef011d202384046e808db011960230c045f808bd0115a02294044f8089b01106021c404348085f010ba0216404298085101082020fc0419808290104e0208c0410808150101e0201403fb807ed00fd601f8403ed807d300f9e01f3403e4807c300f7601ed403cf8079d00f1a01e2c03bc8077300eda01d8403ab8075500ea201d3c03a58074500e6e01c9c038f8071300e1201bf4037d806f700de201b7c036c806d300d9a01b14035d806b900d5a01a8c03508069d00d0a01a0c033f8067900cca0196c032a80653
                else
                  0x1c96038ec071a80e2f01c4e03884070e80e1701c12037fc06fe80df301bce0379406ed80dd501ba60373406e480dc701b7a036dc06d580da301b1a0362c06c380d8501b02035e406b480d5501a9e034fc069e80d2d01a5603484068f80d1301a1e0340c068080cfb019ee033c4067580ce5019c60331c065d80cb90196a032cc064e80c950192203224064180c77018e6031b4063080c5f018b603104061880c2f0184a03044060580c07017f602fd405f480be1017ba02f3c05e580bc30177202edc05cd80b990172602e3405c480b7b016de02d9405ae80b57016a202d1c059f80b2d0165202c8c058d80b150162202c0c057980af1015da02b9c057280ad90159e02b04055e80ab50155602aa4054f80a990152e02a4c054580a8501502029fc053d80a75014de0299c053180a61
            else
              if q < 6 then
                if q < 5 then
                  0x24fa049e4093981271024be0494c0923812410246e048c4091581229024460487c090e8120d023f6047d408f7811e7023ae0474408e2811c3023560469c08d2811a1023360463408c181181022de045a408b18115f022b20451c08a2811390225a0449c088a8110b0220a043f40879810f1021ce043240860810bb02162042bc0852810a30213a0424c0848810870210a041ec083c81073020d204144081f8103d02072040ac0812810210203e0403c080180ffd01ff603fbc07f480fd901fa603f4407dd80fb501f6603eb407d380fa301f4203e5407bf80f6b01ece03d6c07ac80f5301e9e03d3407a380f4301e6203ca4079280f1701e1a03c2c078380ef901dde03bb4076d80ed501da203b0c075c80eb701d6203a6c074a80e8f01d0e039f4073a80e7101cd603974072c80e57
                else
                  0x2da605b3c0b61816bd02d6a05abc0b548169f02d2e05a4c0b3a8166f02cda059a40b2a8164f02c8a058f40b1c8163302c4a0586c0b0c8161502c260583c0b048160702bee0575c0ae6815c502b82056ec0ada8159b02b2e056440ac78158302afe055f40ab58156702aca0557c0aa48154302a82054f40a9b8152b02a52054940a8f8151702a220542c0a82814e7029c6053540a65814bd0296e052c40a508149f02932052340a3a81471028de051ac0a2c8144d0288a050ec0a198142f028420506c09ff813f9027e604fb409f5813df027b204f5409e1813bb0275e04e7c09ce813930272204e2c09c381381026f604db409b481367026ba04d5c09a7813490268a04d0c099b8132d0264e04c64098681307025fa04b7c0968812cd0258204afc095c812b50256604abc094b8128f
              else
                if q < 7 then
                  0x366e06cc40d9781b250364606c140d7f81afb035e606b8c0d6b81ad50359e06b240d5c81ab10355a06aac0d5381a930351206a1c0d3e81a7b034d6069a40d2881a4d0347e068d40d1781a2d03446068840d0b81a110340a0680c0cfe819ed033b60673c0ce3819b503362066ac0cd4819a3033320665c0cc981981032f20656c0ca8819490328a064cc0c988191b0322a063f40c7a818eb031ca0637c0c6c818d7031a20631c0c60818b903166062b40c538189d031360623c0c428187f030fa061dc0c3881867030aa061340c248184303076060dc0c1a8181d030260601c0bff817f502fe605fa40bf0817d502f9605f240bdf817b902f6605e940bcf8179b02f2a05e340bbd8177702ec605d740ba08173302e4e05c8c0b878170902df205bdc0b76816eb02dca05b840b6d816d9
                else
                  0x3fa607eec0fda81faf03f4a07e740fcc81f9703f2207e140fbd81f7503ece07d440fa581f4903e7207c6c0f8781f0d03e0207bf40f7b81eef03dc607b740f6581ec703d8a07b040f5d81ead03d4207a540f4781e8903ce2079b40f2781e4d03c92078f40f1781e2b03c4a0785c0f0981e0b03c0e078040efc81df503bc20776c0eeb81dc503b6e076cc0ed381da503b3e076640eca81d8903b0e075f40ebd81d7503ae2075a40eb181d5d03aa60752c0ea081d3f03a72074d40e9181d2103a36074240e7c81cf3039c2073240e5b81cb50394a0728c0e4c81c8d03916072040e3981c550389e0712c0e2281c3d03866070b40e1581c27038320704c0e0481bf7037de06f640deb81bd10378a06efc0dd381b9d0372206e0c0dbf81b73036d606d940dac81b550369e06d1c0da081b3b
          else
            if q < 12 then
              if q < 10 then
                if q < 9 then
                  0x489a0910c12208243d0485209064120b8240b0480a08fe411f9823ef047c608f7411ea823c90478a08efc11d8823ad0474e08e5411c782383046d608d8c11ac82353046a208d14119a823330465e08ca411938230b0461208c0c117b822ed045ca08b84116d822bd0456e08a8c114f8229d0452208a1c11428227f044ea089cc1133822630449e0892c111c82231044560889411108221b0441e088241101821fb043ea087c410f4821e5043ba0875c10e3821c10436a086cc10d7821a10432e0865410c28217d042e60857c10ad821590429e0852410a0821350422608434107f820fb041de083b41073820e30418a0830c105c820b1041560828410448207d040ee081a4103282063040be0814410268204704066080b41014820270403a0806c100881fff03fe607fac0ff381fe1
                else
                  0x51b20a3541460828bd051760a27c144b82881050ea0a19c14308285d050b60a14414248283f0507a0a0c414108281f050360a04c1406828070500609fbc13f1827d104f8a09f0413dc827b304f5e09e9c13ce8279b04f2a09dfc13bb8277304eda09dac13af8275504ea609d34139b8273504e3209c5c137a826ef04dba09b541365826c904d8609acc13568269f04d3609a3c13418268104cf6099bc13348266504cb20994c13258263f04c76098d413148262704c2a0983c13058260504bf2097dc12f0825d904b9e0973412de825b104b560967c12ce8259704b260963412c08257304a9e0952c12a18253d04a620949c128c8251304a0e09404127d824f7049ea0937c126e824d9049ae093341265824c504976092d41257824a10493609214123f8247d048f2091ac12338245f
              else
                if q < 11 then
                  0x5b8e0b71416da82db305b520b68416ce82d8905ae20b59416b082d4d05a920b50c169d82d1f05a3a0b41c167f82cef059d20b38c167082cdb0599e0b32c165b82cb30595a0b27c164982c87059020b1dc163482c59058ae0b104161c82c350585e0b08c160b82c0f058120aff415fc82bf3057d60af9c15e682bbd057520ae9415d182b990572e0ae3415bd82b6f056da0ada415aa82b4f056960acfc159e82b33056620ac9c158982afb055e20abac157182add0559a0ab14155d82ab90553a0aa5c154582a89055060a9cc153682a6b054ca0a97c152a82a4f0545e0a894150e82a13054020a7cc14f6829e9053c60a75c14ea829c30537e0a6ac14d3829a1053360a63c14c382983052ea0a5bc14b482965052ba0a51c149f82923052420a444148282903051ee0a3b4146f828db
                else
                  0x32350000000000190b800000000000000000000000000000c7540000031c300000000000000000000632200000000000000000000000018ae80000000000c50c000000000000000000000000310900000000000000030ef000000c37c00000000000000000000000000000000000000000000000000000c1f4183c83071060ce0c16c182c83055060760c0dc1814830230601a0c00417fc82ff505fda0bf9c17ee82fdb05fa20bf3c17e182fb305f560be9417c182f8105efa0bdd417b782f5705ea20bd3417a582f4505e820bca4179382f1105e160bc24178282eeb05dce0bb4c176682ec305d820badc175882ea505d460ba74174b82e9305d0a0b9fc173c82e6f05cb60b95c171f82e3905c6e0b8cc171682e2505c3e0b864170682e0705c060b80416ef82dd3
            else
              if q < 14 then
                if q < 13 then
                  0xdc1c00000000000000000000000000000000000000000000000000000000000000366d00000000000000036530000000000000000000000000d8c4000000000000000000000000000000000000000000035bf000000d6dc1ad080000000000000000000000000000000000000000000000000000000000000000000d4cc000000000000000000000000000000000000000000034bb0000000000000000000000000d22c00000346d000000000000000000000000000000000000000000000000000000000000000cfac000000000000000000019d680000000000ce0c000000000000000000000000000000000000000000000000665e000000000000000000000000000000000065a2000000000032c900000000000000000000000000000000000000000000000000000326b
                else
                  0x3b71000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000754a0000000000000000000000000000000000000000000000003a27000000e8540000000000000000000000000000000000000000000000000000000000000039a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038d500000000000000000000000000000000000000000000e1bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dea400000000000000000000000000000000000000000000000
              else
                if q < 15 then
                  0x10244000000000000001018400000000000000100fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e1a000000000000000000000000000000000000000fb14000000000000000fae4000000000000000000000000000000000000001f19800000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6441ec280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e6e80000000000f2fc0000000000792e0000000000000000000000000000000000000000000000003c2900000000001e08800000000000000000000000
                else
                  0x116bc000000000000000000000000000000000000000000000000000000000000000000000001141400000000000000000000000044bf0000000000000000000000000000000000000000000000000000044510000000000000000000000000000000000000000000000000000000000000010f9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042d30000000000000000000000000000000000000000000000000000042610000000000000004243000000000000000000000000000000000041f9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081ee000000000040db
        else
          if q < 24 then
            if q < 20 then
              if q < 18 then
                if q < 17 then
                  0x950e00000000000000000001295c000004a410000000000000000000000001279c0000000000000000000000000000000000000000000000000000000000000000000000000000000004919000000000000000000000000000000000000000000000000000000000000001216c242c8485500000120f400000000000000000002405800000000000000000000000000000000000000000008f6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000469d000000000000000000000000119e40000000000000000000000000000000000000023098000008c06000000000045f500000000000000045c7
                else
                  0x4f090000013bec0000000000000000000000004eb50000000000000000000000000000027458000009cf200000000000000000000000000000000000000138740000000000000000000000004df90000000000000004dcf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133cc00000000000000000000000000000000000000263c800000000000000000004c5500000000002616800000000000000000000000000000000000000000000000000000000000000000000000000004bbf0000012ed4000000000000000000000000000000000000000000000000000012c940000000000000000000000000000
              else
                if q < 19 then
                  0x1523c00000000000000000000000000000a8a600000000000000000000000000000000000000000000000053fb0000000000000000000000000000029d58000000000000000000000000000014e04000000000000000000000000000000000000000000052ff00000000000000052c900000000000000052b1000000000000000000000000000000000000000a4c200000000000000000000000000000000000000000000000000000a3ea1478c0000000000000000000000000000000000000000000000000000145e428b88000000000144d400000000000000000000000000000000000000000000000000000000000000000000000000000000050830000000000000005047000000000000000000000000000000000000000000000000000004fcf0000000000000004fa9
                else
                  0x5975000001655c0000000000000000000000000000000000000000000000000000000002c698000000000000000000000000b15200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ea40000057890000000000000000000000000000000000000000000000000000000000000015c040000056f30000015b540000000000ad3600000000000000000000000000000000000000000000000000000000000000000000000000000000000000560f0000000000000000000000001576400000000000000156a400000000000000000000000000000000000000000000000000000000000000000000000000002a7e8000000000000000000000000000000000000000000
            else
              if q < 22 then
                if q < 21 then
                  0x17834000005dfd00000000000000000000000000000000000000000000000000000000000000000002eb380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001703c0000000000000016ff4000005bf10000000000000000000000000000000000000000000000000000000000000000000000005b19000000000000000000000000000000000000000000016a8c0000000000000000000000000000000001696c00000000000000000000000000000b42600000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x18a0c0000000000000018944000000000000001889c000000000000000000000000000000000187340000000000000000000000006191000000000000000616f000000000030aa800000000000000000000000000000000000000000000000000000000060bf00000182b400000000000000000000000060650000000000000000000000000000000000000000000000000000000000000017ecc00000000000000000002fbb80000000000000000000000000000000000000000000000017c24000005ed9000000000000000000000000000000000000000bce600000000000000
              else
                if q < 23 then
                  0x6871000000000000000685d00000000000000000000000000000000000000000001a05c00000000000000000000000067cd00000000000000000000000000000000000000000000000000000673f000000000000000000000000000000000066f500000000003368800000000000000000000000000000000000000000000000000000000000000cc9a0000000000000000000198a4000000000000000000000000000000000000000000000000000019684000000000000000000000000655f000001954c00000000000000000000000000000000000000000000000000001936c000000000000000000000000000000000000000000000000000000000000000000000000000000000642700000000000000000000000000000000000000
                else
                  0xdafe00000000006d610000000000000000000000001b4ac0000000000000000000367e86cf50d9d6000000000000000000000000000006c9b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af8400000000000000000000000000000000000000000006b5f0000000000000006b390000000000000006b11000001ac14000000000000001ab04000006a930000000000000006a7b0000000000000000000000001a8dc0000000000000000000000000000000001a714000000000000000000000000699700000000000000000000d2ca00000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 28 then
              if q < 26 then
                if q < 25 then
                  0x72cb00000000000000000000000000000000000000000000000000000724300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c58c00000000000000000000000000000e22a0000000000000000000000003867800000000000000000000000000000000038438707900000000000000000000e09e1c0e40000000000000000000000006ffd000001bfd40000000000000000000000000000000001befc0000000000000000000000000000000000000000000000000000000000000000000000000000379780000000000000000000000000000000000000000000000000000000006e95000001ba2400000000000000000000000000000000000000370b86e15
                else
                  0x3c3c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000076b70000000000000000000000001d9bc000000000000001d8fc000000000000000000000000000000000000000000000000ebb2000000000000000000000000000000000000000000000000000000000000003aaf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d05400000000000000000000000000000000000000000000000000000000039c08000000000000000000000000000000000000000000
              else
                if q < 27 then
                  0x7d59000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8e600000000000000000001f0c40000000000000000000000000000000001efa4000007bc7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007aa100000000003d49800000000000000000000000000000000000000000000000000003d0a87a11000001e81400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000790700000000000000000000f1b2000000000000000000000000000000000
                else
                  0x826f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202ac4052800000000000000000000000000000000000000000000000000000000080150000000000000000000000000000000000000000000000003fc680000000000000000000000000000000003fa1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fcce00000000007e47000000000000000000000000000000000000000000000000000000000
            else
              if q < 30 then
                if q < 29 then
                  0x872b0000000000438b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000850d000000000000000000000000000000000084a9000000000000000000000000000000000000000000000000000000000000002104c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x8a7900000000000000000000000000000000000000000000000000000000000000227d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 31 then
                  0x48ec8000000000000000000000000000000000000000000000000000000000000000000000000000091130000000000000000000000000000000000000000000000000000000000000000000000000000000002410c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023b6c00000000000000000000000000000000000000000000000000000000000000000011cc60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  if q < 32 then
                    0x955d00000000000000095350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                    0x9bdd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a7500000000000000000000000000000000009a130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c61898bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if q < 50 then
          if q < 41 then
            if q < 37 then
              if q < 35 then
                if q < 34 then
                  0x288bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0d914192000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ff5000000000000000000000000000000000000000000000000000009f89000000000000000000000000000000000000000000000000000009f050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d15
                else
                  0x28a54000000000
              else
                if q < 36 then
                  0xabaf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a50c000000000000002a46c0000000000000000000000000000000000000000000a8970000000000000000000150aa000000000000000000000000000000000000000000053f18000000000000000000000000000000000000000000000000000000000a759
                else
                  0x162ca000000000000000000000000000000000000000000000000b0fb0000000000000000000000000000000000b08d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aefd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aced
            else
              if q < 39 then
                if q < 38 then
                  0xb80f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005af68b5e700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001693a0000000000b47700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x2e8ac5d148000000000000000000000000000000000000000000000002e6dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 40 then
                  0xc29300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c18d00000000000000000000000000000000000000000000000000000c1190000000000000000000000000000000000000000000000000000000000000030244000000000000000000000000000000000000000000000001803200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fa68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f7340000000000000000000000000000
                else
                  0xc6a10000000000000000000000000000000000c64100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 45 then
              if q < 43 then
                if q < 42 then
                  0xcc9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0xd2b300000000000000000000000034a0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a19a00000000000000000000000000000000000000000006834800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 44 then
                  0xd7fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6e100000000000000000000000000000000000000000000000000000d65d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d42700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0xdd6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db43000000000000000000000000000000000000000000000000000000000000000000000000da8d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9a900000000000000000000000000000000000000000000000000000d94f000000000000000000000000000000000000000000000000000000000
            else
              if q < 47 then
                if q < 46 then
                  0x38c440000000001c5e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a180000000000000000000000000000000000000000000000000000000000000000000000000000e0710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bde200000000000000000000000000000de9d0000037a0c0000000000000000000000000000000000000000000000000000378a40000000000000000000000000000
                else
                  0x73318000000000000000000000001cc4200000000000000000003982400000e5a5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e45500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 48 then
                  0x3aaec000000000000000000000000000000000000000000000000000000000000000000000000000074f38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  if q < 49 then
                    0xf3d1000000000000000f38b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                    0
        else
          if q < 58 then
            if q < 54 then
              if q < 52 then
                if q < 51 then
                  0xfc9b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x4003c00000000000000000000000000001ff8e0000000000000000000000000000000000000000000000000000
              else
                if q < 53 then
                  0x2127a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001081100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x10bbb00000000000000000000000000000000010b7d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 56 then
                if q < 55 then
                  0x1153900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x4642c00000000000000000000000000002319200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 57 then
                  0x4820c00000000000000000000000000000000000000000011ff90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x1258d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 62 then
              if q < 60 then
                if q < 59 then
                  0x95008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049c540000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x12f31000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b8e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 61 then
                  0
                else
                  0x4e10c00001381f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 64 then
                if q < 63 then
                  0
                else
                  0xa13a800000000000000000000000
              else
                if q < 65 then
                  0
                else
                  if q < 66 then
                    0
                  else
                    0
    else
      if q < 101 then
        if q < 84 then
          if q < 75 then
            if q < 71 then
              if q < 69 then
                if q < 68 then
                  0x5707c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0
              else
                if q < 70 then
                  0x2ceba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0
            else
              if q < 73 then
                if q < 72 then
                  0x17527000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0
              else
                if q < 74 then
                  0x601ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0
          else
            if q < 79 then
              if q < 77 then
                if q < 76 then
                  0x31972000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0
              else
                if q < 78 then
                  0
                else
                  0
            else
              if q < 81 then
                if q < 80 then
                  0
                else
                  0x6a544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 82 then
                  0x1afa5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  if q < 83 then
                    0
                  else
                    0xdcf180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if q < 92 then
            if q < 88 then
              if q < 86 then
                if q < 85 then
                  0
                else
                  0x1c5df0000000000000000000000000000000000000000000000000000000000000000000000000000000007142c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 87 then
                  0
                else
                  0x1d2fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 90 then
                if q < 89 then
                  0xea1580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9a880000
                else
                  0x777ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d92300000000000000000000000000000000000000
              else
                if q < 91 then
                  0x3c88a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0
          else
            if q < 96 then
              if q < 94 then
                if q < 93 then
                  0
                else
                  0
              else
                if q < 95 then
                  0
                else
                  0
            else
              if q < 98 then
                if q < 97 then
                  0x80f3c0000000000000000000000000000000000000000002034500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x835c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 99 then
                  0x41e9a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  if q < 100 then
                    0
                  else
                    0
      else
        if q < 118 then
          if q < 109 then
            if q < 105 then
              if q < 103 then
                if q < 102 then
                  0
                else
                  0
              else
                if q < 104 then
                  0
                else
                  0
            else
              if q < 107 then
                if q < 106 then
                  0
                else
                  0
              else
                if q < 108 then
                  0x24337
                else
                  0
          else
            if q < 113 then
              if q < 111 then
                if q < 110 then
                  0x25097000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0
              else
                if q < 112 then
                  0
                else
                  0
            else
              if q < 115 then
                if q < 114 then
                  0
                else
                  0
              else
                if q < 116 then
                  0
                else
                  if q < 117 then
                    0
                  else
                    0
        else
          if q < 126 then
            if q < 122 then
              if q < 120 then
                if q < 119 then
                  0
                else
                  0
              else
                if q < 121 then
                  0
                else
                  0
            else
              if q < 124 then
                if q < 123 then
                  0
                else
                  0
              else
                if q < 125 then
                  0
                else
                  0
          else
            if q < 130 then
              if q < 128 then
                if q < 127 then
                  0
                else
                  0
              else
                if q < 129 then
                  0
                else
                  0
            else
              if q < 132 then
                if q < 131 then
                  0
                else
                  0
              else
                if q < 133 then
                  0
                else
                  if q < 134 then
                    0
                  else
                    0
  else
    if q < 203 then
      if q < 169 then
        if q < 152 then
          if q < 143 then
            if q < 139 then
              if q < 137 then
                if q < 136 then
                  0
                else
                  0
              else
                if q < 138 then
                  0
                else
                  0
            else
              if q < 141 then
                if q < 140 then
                  0
                else
                  0
              else
                if q < 142 then
                  0
                else
                  0
          else
            if q < 147 then
              if q < 145 then
                if q < 144 then
                  0
                else
                  0
              else
                if q < 146 then
                  0
                else
                  0
            else
              if q < 149 then
                if q < 148 then
                  0
                else
                  0
              else
                if q < 150 then
                  0
                else
                  if q < 151 then
                    0
                  else
                    0
        else
          if q < 160 then
            if q < 156 then
              if q < 154 then
                if q < 153 then
                  0
                else
                  0
              else
                if q < 155 then
                  0
                else
                  0
            else
              if q < 158 then
                if q < 157 then
                  0
                else
                  0
              else
                if q < 159 then
                  0
                else
                  0
          else
            if q < 164 then
              if q < 162 then
                if q < 161 then
                  0x3846b0000000000000000000
                else
                  0
              else
                if q < 163 then
                  0x391c10000000000000000000
                else
                  0
            else
              if q < 166 then
                if q < 165 then
                  0
                else
                  0
              else
                if q < 167 then
                  0
                else
                  if q < 168 then
                    0
                  else
                    0
      else
        if q < 186 then
          if q < 177 then
            if q < 173 then
              if q < 171 then
                if q < 170 then
                  0
                else
                  0x3c7a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 172 then
                  0
                else
                  0
            else
              if q < 175 then
                if q < 174 then
                  0xf577c0000000000000000000000000000
                else
                  0
              else
                if q < 176 then
                  0
                else
                  0
          else
            if q < 181 then
              if q < 179 then
                if q < 178 then
                  0
                else
                  0
              else
                if q < 180 then
                  0
                else
                  0
            else
              if q < 183 then
                if q < 182 then
                  0
                else
                  0
              else
                if q < 184 then
                  0
                else
                  if q < 185 then
                    0
                  else
                    0
        else
          if q < 194 then
            if q < 190 then
              if q < 188 then
                if q < 187 then
                  0
                else
                  0
              else
                if q < 189 then
                  0
                else
                  0
            else
              if q < 192 then
                if q < 191 then
                  0
                else
                  0
              else
                if q < 193 then
                  0
                else
                  0
          else
            if q < 198 then
              if q < 196 then
                if q < 195 then
                  0
                else
                  0
              else
                if q < 197 then
                  0
                else
                  0
            else
              if q < 200 then
                if q < 199 then
                  0
                else
                  0
              else
                if q < 201 then
                  0
                else
                  if q < 202 then
                    0
                  else
                    0
    else
      if q < 237 then
        if q < 220 then
          if q < 211 then
            if q < 207 then
              if q < 205 then
                if q < 204 then
                  0
                else
                  0
              else
                if q < 206 then
                  0
                else
                  0
            else
              if q < 209 then
                if q < 208 then
                  0
                else
                  0
              else
                if q < 210 then
                  0
                else
                  0
          else
            if q < 215 then
              if q < 213 then
                if q < 212 then
                  0
                else
                  0
              else
                if q < 214 then
                  0
                else
                  0
            else
              if q < 217 then
                if q < 216 then
                  0
                else
                  0
              else
                if q < 218 then
                  0
                else
                  if q < 219 then
                    0
                  else
                    0
        else
          if q < 228 then
            if q < 224 then
              if q < 222 then
                if q < 221 then
                  0
                else
                  0
              else
                if q < 223 then
                  0
                else
                  0
            else
              if q < 226 then
                if q < 225 then
                  0
                else
                  0
              else
                if q < 227 then
                  0
                else
                  0
          else
            if q < 232 then
              if q < 230 then
                if q < 229 then
                  0
                else
                  0
              else
                if q < 231 then
                  0
                else
                  0
            else
              if q < 234 then
                if q < 233 then
                  0
                else
                  0
              else
                if q < 235 then
                  0
                else
                  if q < 236 then
                    0
                  else
                    0
      else
        if q < 254 then
          if q < 245 then
            if q < 241 then
              if q < 239 then
                if q < 238 then
                  0
                else
                  0
              else
                if q < 240 then
                  0
                else
                  0
            else
              if q < 243 then
                if q < 242 then
                  0
                else
                  0
              else
                if q < 244 then
                  0
                else
                  0
          else
            if q < 249 then
              if q < 247 then
                if q < 246 then
                  0
                else
                  0
              else
                if q < 248 then
                  0
                else
                  0
            else
              if q < 251 then
                if q < 250 then
                  0
                else
                  0
              else
                if q < 252 then
                  0
                else
                  if q < 253 then
                    0
                  else
                    0
        else
          if q < 262 then
            if q < 258 then
              if q < 256 then
                if q < 255 then
                  0
                else
                  0
              else
                if q < 257 then
                  0
                else
                  0
            else
              if q < 260 then
                if q < 259 then
                  0
                else
                  0
              else
                if q < 261 then
                  0
                else
                  0
          else
            if q < 266 then
              if q < 264 then
                if q < 263 then
                  0
                else
                  0
              else
                if q < 265 then
                  0
                else
                  0
            else
              if q < 268 then
                if q < 267 then
                  0
                else
                  0
              else
                if q < 269 then
                  0x18d46c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  if q < 270 then
                    0
                  else
                    0xc880a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def primeAt (n : ℕ) : ℕ :=
  (primeAtData (n / 128) >>> (19 * (n % 128))) % (2 ^ 19)

private def indexed (q : ℕ × ℕ) : Prop :=
  primeAt q.1 = Nat.nth Nat.Prime (q.1 - 1)

private def checkQueryList (inv cnt base : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (j, p) :: rest =>
    let off := p - base
    let pc := cnt + swarPop (inv &&& ((1 <<< off) - 1))
    Nat.beq (primeAt j) p && Nat.ble base p && Nat.blt p (base + 16384) &&
    inv.testBit off && Nat.beq pc (j - 1) && checkQueryList inv cnt base rest

private lemma checkQueryList_sound {b inv cnt : ℕ}
    (hb : b < 26) (hinv_eq : inv = segInv b)
    (hcnt : Nat.count Nat.Prime (16384 * b) = cnt) :
    ∀ qs : List (ℕ × ℕ), checkQueryList inv cnt (16384 * b) qs = true →
      ∀ p ∈ qs, indexed p
  | [], _, _, hp => by simp at hp
  | (j, v) :: rest, hchk, p, hp => by
    dsimp [checkQueryList] at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hval, hlo⟩, hhi⟩, hbit⟩, hbeq⟩, hrest⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · rcases segInv_spec hb with ⟨hlt, hspec⟩
      rw [← hinv_eq] at hlt hspec
      have hoff : v - 16384 * b < 16384 := by omega
      have hsum : 16384 * b + (v - 16384 * b) = v := by omega
      have hprime := (hspec _ hoff).mp hbit
      rw [hsum] at hprime
      have hpop := popBits_mask_eq hlt hspec hoff.le
      have hpc : Nat.count Nat.Prime v = j - 1 := by
        rw [← hsum, count_prime_add, hcnt, ← hpop]
        exact Nat.eq_of_beq_eq_true hbeq
      change primeAt j = Nat.nth Nat.Prime (j - 1)
      rw [← hpc, Nat.nth_count hprime]
      exact Nat.eq_of_beq_eq_true hval
    · exact checkQueryList_sound hb hinv_eq hcnt rest hrest p hp_rest

private def checkBuckets (b cnt : ℕ) : List (List (ℕ × ℕ)) → Option ℕ
  | [] => some cnt
  | qs :: rest =>
    let inv := segInv b
    if checkQueryList inv cnt (16384 * b) qs then
      checkBuckets (b + 1) (cnt + swarPop inv) rest
    else none

private lemma checkBuckets_append :
    ∀ b cnt A B out,
      checkBuckets b cnt A = some out →
      checkBuckets b cnt (A ++ B) = checkBuckets (b + A.length) out B
  | b, cnt, [], B, out, hA => by
    simp only [checkBuckets, Option.some.injEq] at hA
    subst hA
    simp
  | b, cnt, qs :: A', B, out, hA => by
    dsimp [checkBuckets] at hA ⊢
    by_cases hq : checkQueryList (segInv b) cnt (16384 * b) qs = true
    · rw [if_pos hq] at hA ⊢
      have hrec := checkBuckets_append (b + 1) (cnt + swarPop (segInv b)) A' B out hA
      simpa [Nat.add_assoc, Nat.add_comm 1 A'.length] using hrec
    · rw [if_neg hq] at hA
      contradiction

private lemma checkBuckets_sound :
    ∀ bs b cnt out,
      b + bs.length ≤ 26 →
      Nat.count Nat.Prime (16384 * b) = cnt →
      checkBuckets b cnt bs = some out →
      ∀ p ∈ bs.flatten, indexed p
  | [], _, _, _, _, _, hchk, p, hp => by simp at hp
  | qs :: rest, b, cnt, out, hlen, hcnt, hchk, p, hp => by
    dsimp [checkBuckets] at hchk
    by_cases hq : checkQueryList (segInv b) cnt (16384 * b) qs = true
    · rw [if_pos hq] at hchk
      rcases segInv_spec (b := b) (by simp only [List.length_cons] at hlen; omega) with ⟨hlt, hspec⟩
      have hcnt' : Nat.count Nat.Prime (16384 * (b + 1)) = cnt + swarPop (segInv b) := by
        have hpop := popBits_full_eq hlt hspec
        rw [show 16384 * (b + 1) = 16384 * b + 16384 by ring, count_prime_add, hcnt, hpop]
      simp only [List.flatten_cons, List.mem_append] at hp
      rcases hp with hp_q | hp_r
      · exact checkQueryList_sound (b := b) (by simp only [List.length_cons] at hlen; omega) rfl hcnt qs hq p hp_q
      · exact checkBuckets_sound rest (b + 1) (cnt + swarPop (segInv b)) out (by simp only [List.length_cons] at hlen; omega) hcnt' hchk p hp_r
    · rw [if_neg hq] at hchk
      contradiction

set_option maxRecDepth 32768 in
private def bChunk0 : List (List (ℕ × ℕ)) :=
  [[(1, 2), (2, 3), (3, 5), (4, 7), (5, 11), (6, 13), (7, 17), (8, 19), (9, 23), (10, 29), (11,
   31), (12, 37), (13, 41), (14, 43), (15, 47), (16, 53), (17, 59), (18, 61), (19, 67), (20,
   71), (21, 73), (22, 79), (23, 83), (24, 89), (25, 97), (26, 101), (27, 103), (28, 107), (29,
   109), (30, 113), (31, 127), (32, 131), (33, 137), (34, 139), (35, 149), (36, 151), (37, 157),
   (38, 163), (39, 167), (40, 173), (41, 179), (42, 181), (43, 191), (44, 193), (45, 197), (46,
   199), (47, 211), (48, 223), (49, 227), (50, 229), (51, 233), (52, 239), (53, 241), (54, 251),
   (55, 257), (56, 263), (57, 269), (58, 271), (59, 277), (60, 281), (61, 283), (62, 293), (63,
   307), (64, 311), (65, 313), (66, 317), (67, 331), (68, 337), (69, 347), (70, 349), (71, 353),
   (72, 359), (73, 367), (74, 373), (75, 379), (76, 383), (77, 389), (78, 397), (79, 401), (80,
   409), (81, 419), (82, 421), (83, 431), (84, 433), (85, 439), (86, 443), (87, 449), (88, 457),
   (89, 461), (90, 463), (91, 467), (92, 479), (93, 487), (94, 491), (95, 499), (96, 503), (97,
   509), (98, 521), (99, 523), (100, 541), (101, 547), (102, 557), (103, 563), (104, 569), (105,
   571), (106, 577), (107, 587), (108, 593), (109, 599), (110, 601), (111, 607), (112, 613),
   (113, 617), (114, 619), (115, 631), (116, 641), (117, 643), (118, 647), (119, 653), (120,
   659), (121, 661), (122, 673), (123, 677), (124, 683), (125, 691), (126, 701), (127, 709),
   (128, 719), (129, 727), (130, 733), (131, 739), (132, 743), (133, 751), (134, 757), (135,
   761), (136, 769), (137, 773), (138, 787), (139, 797), (140, 809), (141, 811), (142, 821),
   (143, 823), (144, 827), (145, 829), (146, 839), (147, 853), (148, 857), (149, 859), (150,
   863), (151, 877), (152, 881), (153, 883), (154, 887), (155, 907), (156, 911), (157, 919),
   (158, 929), (159, 937), (160, 941), (161, 947), (162, 953), (163, 967), (164, 971), (165,
   977), (166, 983), (167, 991), (168, 997), (169, 1009), (170, 1013), (171, 1019), (172, 1021),
   (173, 1031), (174, 1033), (175, 1039), (176, 1049), (177, 1051), (178, 1061), (179, 1063),
   (180, 1069), (181, 1087), (182, 1091), (183, 1093), (184, 1097), (185, 1103), (186, 1109),
   (187, 1117), (188, 1123), (189, 1129), (190, 1151), (191, 1153), (192, 1163), (193, 1171),
   (194, 1181), (195, 1187), (196, 1193), (197, 1201), (198, 1213), (199, 1217), (200, 1223),
   (201, 1229), (202, 1231), (203, 1237), (204, 1249), (205, 1259), (206, 1277), (207, 1279),
   (208, 1283), (209, 1289), (210, 1291), (211, 1297), (212, 1301), (213, 1303), (214, 1307),
   (215, 1319), (216, 1321), (217, 1327), (218, 1361), (219, 1367), (220, 1373), (221, 1381),
   (222, 1399), (223, 1409), (224, 1423), (225, 1427), (226, 1429), (227, 1433), (228, 1439),
   (229, 1447), (230, 1451), (231, 1453), (232, 1459), (233, 1471), (234, 1481), (235, 1483),
   (236, 1487), (237, 1489), (238, 1493), (239, 1499), (240, 1511), (241, 1523), (242, 1531),
   (243, 1543), (244, 1549), (245, 1553), (246, 1559), (247, 1567), (248, 1571), (249, 1579),
   (250, 1583), (251, 1597), (252, 1601), (253, 1607), (254, 1609), (255, 1613), (256, 1619),
   (257, 1621), (258, 1627), (259, 1637), (260, 1657), (261, 1663), (262, 1667), (263, 1669),
   (264, 1693), (265, 1697), (266, 1699), (267, 1709), (268, 1721), (269, 1723), (270, 1733),
   (271, 1741), (272, 1747), (273, 1753), (274, 1759), (275, 1777), (276, 1783), (277, 1787),
   (278, 1789), (279, 1801), (280, 1811), (281, 1823), (282, 1831), (283, 1847), (284, 1861),
   (285, 1867), (286, 1871), (287, 1873), (288, 1877), (289, 1879), (290, 1889), (291, 1901),
   (292, 1907), (293, 1913), (294, 1931), (295, 1933), (296, 1949), (297, 1951), (298, 1973),
   (299, 1979), (300, 1987), (301, 1993), (302, 1997), (303, 1999), (304, 2003), (305, 2011),
   (306, 2017), (307, 2027), (308, 2029), (309, 2039), (310, 2053), (311, 2063), (312, 2069),
   (313, 2081), (314, 2083), (315, 2087), (316, 2089), (317, 2099), (318, 2111), (319, 2113),
   (320, 2129), (321, 2131), (322, 2137), (323, 2141), (324, 2143), (325, 2153), (326, 2161),
   (327, 2179), (328, 2203), (329, 2207), (330, 2213), (331, 2221), (332, 2237), (333, 2239),
   (334, 2243), (335, 2251), (336, 2267), (337, 2269), (338, 2273), (339, 2281), (340, 2287),
   (341, 2293), (342, 2297), (343, 2309), (344, 2311), (345, 2333), (346, 2339), (347, 2341),
   (348, 2347), (349, 2351), (350, 2357), (351, 2371), (352, 2377), (353, 2381), (354, 2383),
   (355, 2389), (356, 2393), (357, 2399), (358, 2411), (359, 2417), (360, 2423), (361, 2437),
   (362, 2441), (363, 2447), (364, 2459), (365, 2467), (366, 2473), (367, 2477), (368, 2503),
   (369, 2521), (370, 2531), (371, 2539), (372, 2543), (373, 2549), (374, 2551), (375, 2557),
   (376, 2579), (377, 2591), (378, 2593), (379, 2609), (380, 2617), (381, 2621), (382, 2633),
   (383, 2647), (384, 2657), (385, 2659), (386, 2663), (387, 2671), (388, 2677), (389, 2683),
   (390, 2687), (391, 2689), (392, 2693), (393, 2699), (394, 2707), (395, 2711), (396, 2713),
   (397, 2719), (398, 2729), (399, 2731), (400, 2741), (401, 2749), (402, 2753), (403, 2767),
   (404, 2777), (405, 2789), (406, 2791), (407, 2797), (408, 2801), (409, 2803), (410, 2819),
   (411, 2833), (412, 2837), (413, 2843), (414, 2851), (415, 2857), (416, 2861), (417, 2879),
   (418, 2887), (419, 2897), (420, 2903), (421, 2909), (422, 2917), (423, 2927), (424, 2939),
   (425, 2953), (426, 2957), (427, 2963), (428, 2969), (429, 2971), (430, 2999), (431, 3001),
   (432, 3011), (433, 3019), (434, 3023), (435, 3037), (436, 3041), (437, 3049), (438, 3061),
   (439, 3067), (440, 3079), (441, 3083), (442, 3089), (443, 3109), (444, 3119), (445, 3121),
   (446, 3137), (447, 3163), (448, 3167), (449, 3169), (450, 3181), (451, 3187), (452, 3191),
   (453, 3203), (454, 3209), (455, 3217), (456, 3221), (457, 3229), (458, 3251), (459, 3253),
   (460, 3257), (461, 3259), (462, 3271), (463, 3299), (464, 3301), (465, 3307), (466, 3313),
   (467, 3319), (468, 3323), (469, 3329), (470, 3331), (471, 3343), (472, 3347), (473, 3359),
   (474, 3361), (475, 3371), (476, 3373), (477, 3389), (478, 3391), (479, 3407), (480, 3413),
   (481, 3433), (482, 3449), (483, 3457), (484, 3461), (485, 3463), (486, 3467), (487, 3469),
   (488, 3491), (489, 3499), (490, 3511), (491, 3517), (492, 3527), (493, 3529), (494, 3533),
   (495, 3539), (496, 3541), (497, 3547), (498, 3557), (499, 3559), (500, 3571), (501, 3581),
   (502, 3583), (503, 3593), (504, 3607), (505, 3613), (506, 3617), (507, 3623), (508, 3631),
   (509, 3637), (510, 3643), (511, 3659), (512, 3671), (513, 3673), (514, 3677), (515, 3691),
   (516, 3697), (517, 3701), (518, 3709), (519, 3719), (520, 3727), (521, 3733), (522, 3739),
   (523, 3761), (524, 3767), (525, 3769), (526, 3779), (527, 3793), (528, 3797), (529, 3803),
   (530, 3821), (531, 3823), (532, 3833), (533, 3847), (534, 3851), (535, 3853), (536, 3863),
   (537, 3877), (538, 3881), (539, 3889), (540, 3907), (541, 3911), (542, 3917), (543, 3919),
   (544, 3923), (545, 3929), (546, 3931), (547, 3943), (548, 3947), (549, 3967), (550, 3989),
   (551, 4001), (552, 4003), (553, 4007), (554, 4013), (555, 4019), (556, 4021), (557, 4027),
   (558, 4049), (559, 4051), (560, 4057), (561, 4073), (562, 4079), (563, 4091), (564, 4093),
   (565, 4099), (566, 4111), (567, 4127), (568, 4129), (569, 4133), (570, 4139), (571, 4153),
   (572, 4157), (573, 4159), (574, 4177), (575, 4201), (576, 4211), (577, 4217), (578, 4219),
   (579, 4229), (580, 4231), (581, 4241), (582, 4243), (583, 4253), (584, 4259), (585, 4261),
   (586, 4271), (587, 4273), (588, 4283), (589, 4289), (590, 4297), (591, 4327), (592, 4337),
   (593, 4339), (594, 4349), (595, 4357), (596, 4363), (597, 4373), (598, 4391), (599, 4397),
   (600, 4409), (601, 4421), (602, 4423), (603, 4441), (604, 4447), (605, 4451), (606, 4457),
   (607, 4463), (608, 4481), (609, 4483), (610, 4493), (611, 4507), (612, 4513), (613, 4517),
   (614, 4519), (615, 4523), (616, 4547), (617, 4549), (618, 4561), (619, 4567), (620, 4583),
   (621, 4591), (622, 4597), (623, 4603), (624, 4621), (625, 4637), (626, 4639), (627, 4643),
   (628, 4649), (629, 4651), (630, 4657), (631, 4663), (632, 4673), (633, 4679), (634, 4691),
   (635, 4703), (636, 4721), (637, 4723), (638, 4729), (639, 4733), (640, 4751), (641, 4759),
   (642, 4783), (643, 4787), (644, 4789), (645, 4793), (646, 4799), (647, 4801), (648, 4813),
   (649, 4817), (650, 4831), (651, 4861), (652, 4871), (653, 4877), (654, 4889), (655, 4903),
   (656, 4909), (657, 4919), (658, 4931), (659, 4933), (660, 4937), (661, 4943), (662, 4951),
   (663, 4957), (664, 4967), (665, 4969), (666, 4973), (667, 4987), (668, 4993), (669, 4999),
   (670, 5003), (671, 5009), (672, 5011), (673, 5021), (674, 5023), (675, 5039), (676, 5051),
   (677, 5059), (678, 5077), (679, 5081), (680, 5087), (681, 5099), (682, 5101), (683, 5107),
   (684, 5113), (685, 5119), (686, 5147), (687, 5153), (688, 5167), (689, 5171), (690, 5179),
   (691, 5189), (692, 5197), (693, 5209), (694, 5227), (695, 5231), (696, 5233), (697, 5237),
   (698, 5261), (699, 5273), (700, 5279), (701, 5281), (702, 5297), (703, 5303), (704, 5309),
   (705, 5323), (706, 5333), (707, 5347), (708, 5351), (709, 5381), (710, 5387), (711, 5393),
   (712, 5399), (713, 5407), (714, 5413), (715, 5417), (716, 5419), (717, 5431), (718, 5437),
   (719, 5441), (720, 5443), (721, 5449), (722, 5471), (723, 5477), (724, 5479), (725, 5483),
   (726, 5501), (727, 5503), (728, 5507), (729, 5519), (730, 5521), (731, 5527), (732, 5531),
   (733, 5557), (734, 5563), (735, 5569), (736, 5573), (737, 5581), (738, 5591), (739, 5623),
   (740, 5639), (741, 5641), (742, 5647), (743, 5651), (744, 5653), (745, 5657), (746, 5659),
   (747, 5669), (748, 5683), (749, 5689), (750, 5693), (751, 5701), (752, 5711), (753, 5717),
   (754, 5737), (755, 5741), (756, 5743), (757, 5749), (758, 5779), (759, 5783), (760, 5791),
   (761, 5801), (762, 5807), (763, 5813), (764, 5821), (765, 5827), (766, 5839), (767, 5843),
   (768, 5849), (769, 5851), (770, 5857), (771, 5861), (772, 5867), (773, 5869), (774, 5879),
   (775, 5881), (776, 5897), (777, 5903), (778, 5923), (779, 5927), (780, 5939), (781, 5953),
   (782, 5981), (783, 5987), (784, 6007), (785, 6011), (786, 6029), (787, 6037), (788, 6043),
   (789, 6047), (790, 6053), (791, 6067), (792, 6073), (793, 6079), (794, 6089), (795, 6091),
   (796, 6101), (797, 6113), (798, 6121), (799, 6131), (800, 6133), (801, 6143), (802, 6151),
   (803, 6163), (804, 6173), (805, 6197), (806, 6199), (807, 6203), (808, 6211), (809, 6217),
   (810, 6221), (811, 6229), (812, 6247), (813, 6257), (814, 6263), (815, 6269), (816, 6271),
   (817, 6277), (818, 6287), (819, 6299), (820, 6301), (821, 6311), (822, 6317), (823, 6323),
   (824, 6329), (825, 6337), (826, 6343), (827, 6353), (828, 6359), (829, 6361), (830, 6367),
   (831, 6373), (832, 6379), (833, 6389), (834, 6397), (835, 6421), (836, 6427), (837, 6449),
   (838, 6451), (839, 6469), (840, 6473), (841, 6481), (842, 6491), (843, 6521), (844, 6529),
   (845, 6547), (846, 6551), (847, 6553), (848, 6563), (849, 6569), (850, 6571), (851, 6577),
   (852, 6581), (853, 6599), (854, 6607), (855, 6619), (856, 6637), (857, 6653), (858, 6659),
   (859, 6661), (860, 6673), (861, 6679), (862, 6689), (863, 6691), (864, 6701), (865, 6703),
   (866, 6709), (867, 6719), (868, 6733), (869, 6737), (870, 6761), (871, 6763), (872, 6779),
   (873, 6781), (874, 6791), (875, 6793), (876, 6803), (877, 6823), (878, 6827), (879, 6829),
   (880, 6833), (881, 6841), (882, 6857), (883, 6863), (884, 6869), (885, 6871), (886, 6883),
   (887, 6899), (888, 6907), (889, 6911), (890, 6917), (891, 6947), (892, 6949), (893, 6959),
   (894, 6961), (895, 6967), (896, 6971), (897, 6977), (898, 6983), (899, 6991), (900, 6997),
   (901, 7001), (902, 7013), (903, 7019), (904, 7027), (905, 7039), (906, 7043), (907, 7057),
   (908, 7069), (909, 7079), (910, 7103), (911, 7109), (912, 7121), (913, 7127), (914, 7129),
   (915, 7151), (916, 7159), (917, 7177), (918, 7187), (919, 7193), (920, 7207), (921, 7211),
   (922, 7213), (923, 7219), (924, 7229), (925, 7237), (926, 7243), (927, 7247), (928, 7253),
   (929, 7283), (930, 7297), (931, 7307), (932, 7309), (933, 7321), (934, 7331), (935, 7333),
   (936, 7349), (937, 7351), (938, 7369), (939, 7393), (940, 7411), (941, 7417), (942, 7433),
   (943, 7451), (944, 7457), (945, 7459), (946, 7477), (947, 7481), (948, 7487), (949, 7489),
   (950, 7499), (951, 7507), (952, 7517), (953, 7523), (954, 7529), (955, 7537), (956, 7541),
   (957, 7547), (958, 7549), (959, 7559), (960, 7561), (961, 7573), (962, 7577), (963, 7583),
   (964, 7589), (965, 7591), (966, 7603), (967, 7607), (968, 7621), (969, 7639), (970, 7643),
   (971, 7649), (972, 7669), (973, 7673), (974, 7681), (975, 7687), (976, 7691), (977, 7699),
   (978, 7703), (979, 7717), (980, 7723), (981, 7727), (982, 7741), (983, 7753), (984, 7757),
   (985, 7759), (986, 7789), (987, 7793), (988, 7817), (989, 7823), (990, 7829), (991, 7841),
   (992, 7853), (993, 7867), (994, 7873), (995, 7877), (996, 7879), (997, 7883), (998, 7901),
   (999, 7907), (1000, 7919), (1001, 7927), (1002, 7933), (1003, 7937), (1004, 7949), (1005,
   7951), (1006, 7963), (1007, 7993), (1008, 8009), (1009, 8011), (1010, 8017), (1011, 8039),
   (1012, 8053), (1013, 8059), (1014, 8069), (1015, 8081), (1016, 8087), (1017, 8089), (1018,
   8093), (1019, 8101), (1020, 8111), (1021, 8117), (1022, 8123), (1023, 8147), (1024, 8161),
   (1025, 8167), (1026, 8171), (1027, 8179), (1028, 8191), (1029, 8209), (1030, 8219), (1031,
   8221), (1032, 8231), (1033, 8233), (1034, 8237), (1035, 8243), (1036, 8263), (1037, 8269),
   (1038, 8273), (1039, 8287), (1040, 8291), (1041, 8293), (1042, 8297), (1043, 8311), (1044,
   8317), (1045, 8329), (1046, 8353), (1047, 8363), (1048, 8369), (1049, 8377), (1050, 8387),
   (1051, 8389), (1052, 8419), (1053, 8423), (1054, 8429), (1055, 8431), (1056, 8443), (1057,
   8447), (1058, 8461), (1059, 8467), (1060, 8501), (1061, 8513), (1062, 8521), (1063, 8527),
   (1064, 8537), (1065, 8539), (1066, 8543), (1067, 8563), (1068, 8573), (1069, 8581), (1070,
   8597), (1071, 8599), (1072, 8609), (1073, 8623), (1074, 8627), (1075, 8629), (1076, 8641),
   (1077, 8647), (1078, 8663), (1079, 8669), (1080, 8677), (1081, 8681), (1082, 8689), (1083,
   8693), (1084, 8699), (1085, 8707), (1086, 8713), (1087, 8719), (1088, 8731), (1089, 8737),
   (1090, 8741), (1091, 8747), (1092, 8753), (1093, 8761), (1094, 8779), (1095, 8783), (1096,
   8803), (1097, 8807), (1098, 8819), (1099, 8821), (1100, 8831), (1101, 8837), (1102, 8839),
   (1103, 8849), (1104, 8861), (1105, 8863), (1106, 8867), (1107, 8887), (1108, 8893), (1109,
   8923), (1110, 8929), (1111, 8933), (1112, 8941), (1113, 8951), (1114, 8963), (1115, 8969),
   (1116, 8971), (1117, 8999), (1118, 9001), (1119, 9007), (1120, 9011), (1121, 9013), (1122,
   9029), (1123, 9041), (1124, 9043), (1125, 9049), (1126, 9059), (1127, 9067), (1128, 9091),
   (1129, 9103), (1130, 9109), (1131, 9127), (1132, 9133), (1133, 9137), (1134, 9151), (1135,
   9157), (1136, 9161), (1137, 9173), (1138, 9181), (1139, 9187), (1140, 9199), (1141, 9203),
   (1142, 9209), (1143, 9221), (1144, 9227), (1145, 9239), (1146, 9241), (1147, 9257), (1148,
   9277), (1149, 9281), (1150, 9283), (1151, 9293), (1152, 9311), (1153, 9319), (1154, 9323),
   (1155, 9337), (1156, 9341), (1157, 9343), (1158, 9349), (1159, 9371), (1160, 9377), (1161,
   9391), (1162, 9397), (1163, 9403), (1164, 9413), (1165, 9419), (1166, 9421), (1167, 9431),
   (1168, 9433), (1169, 9437), (1170, 9439), (1171, 9461), (1172, 9463), (1173, 9467), (1174,
   9473), (1175, 9479), (1176, 9491), (1177, 9497), (1178, 9511), (1179, 9521), (1180, 9533),
   (1181, 9539), (1182, 9547), (1183, 9551), (1184, 9587), (1185, 9601), (1186, 9613), (1187,
   9619), (1188, 9623), (1189, 9629), (1190, 9631), (1191, 9643), (1192, 9649), (1193, 9661),
   (1194, 9677), (1195, 9679), (1196, 9689), (1197, 9697), (1198, 9719), (1199, 9721), (1200,
   9733), (1201, 9739), (1202, 9743), (1203, 9749), (1204, 9767), (1205, 9769), (1206, 9781),
   (1207, 9787), (1208, 9791), (1209, 9803), (1210, 9811), (1211, 9817), (1212, 9829), (1213,
   9833), (1214, 9839), (1215, 9851), (1216, 9857), (1217, 9859), (1218, 9871), (1219, 9883),
   (1220, 9887), (1221, 9901), (1222, 9907), (1223, 9923), (1224, 9929), (1225, 9931), (1226,
   9941), (1227, 9949), (1228, 9967), (1229, 9973), (1230, 10007), (1231, 10009), (1232, 10037),
   (1233, 10039), (1234, 10061), (1235, 10067), (1236, 10069), (1237, 10079), (1238, 10091),
   (1239, 10093), (1240, 10099), (1241, 10103), (1242, 10111), (1243, 10133), (1244, 10139),
   (1245, 10141), (1246, 10151), (1247, 10159), (1248, 10163), (1249, 10169), (1250, 10177),
   (1251, 10181), (1252, 10193), (1253, 10211), (1254, 10223), (1255, 10243), (1256, 10247),
   (1257, 10253), (1258, 10259), (1259, 10267), (1260, 10271), (1261, 10273), (1262, 10289),
   (1263, 10301), (1264, 10303), (1265, 10313), (1266, 10321), (1267, 10331), (1268, 10333),
   (1269, 10337), (1270, 10343), (1271, 10357), (1272, 10369), (1273, 10391), (1274, 10399),
   (1275, 10427), (1276, 10429), (1277, 10433), (1278, 10453), (1279, 10457), (1280, 10459),
   (1281, 10463), (1282, 10477), (1283, 10487), (1284, 10499), (1285, 10501), (1286, 10513),
   (1287, 10529), (1288, 10531), (1289, 10559), (1290, 10567), (1291, 10589), (1292, 10597),
   (1293, 10601), (1294, 10607), (1295, 10613), (1296, 10627), (1297, 10631), (1298, 10639),
   (1299, 10651), (1300, 10657), (1301, 10663), (1302, 10667), (1303, 10687), (1304, 10691),
   (1305, 10709), (1306, 10711), (1307, 10723), (1308, 10729), (1309, 10733), (1310, 10739),
   (1311, 10753), (1312, 10771), (1313, 10781), (1314, 10789), (1315, 10799), (1316, 10831),
   (1317, 10837), (1318, 10847), (1319, 10853), (1320, 10859), (1321, 10861), (1322, 10867),
   (1323, 10883), (1324, 10889), (1325, 10891), (1326, 10903), (1327, 10909), (1328, 10937),
   (1329, 10939), (1330, 10949), (1331, 10957), (1332, 10973), (1333, 10979), (1334, 10987),
   (1335, 10993), (1336, 11003), (1337, 11027), (1338, 11047), (1339, 11057), (1340, 11059),
   (1341, 11069), (1342, 11071), (1343, 11083), (1344, 11087), (1345, 11093), (1346, 11113),
   (1347, 11117), (1348, 11119), (1349, 11131), (1350, 11149), (1351, 11159), (1352, 11161),
   (1353, 11171), (1354, 11173), (1355, 11177), (1356, 11197), (1357, 11213), (1358, 11239),
   (1359, 11243), (1360, 11251), (1361, 11257), (1362, 11261), (1363, 11273), (1364, 11279),
   (1365, 11287), (1366, 11299), (1367, 11311), (1368, 11317), (1369, 11321), (1370, 11329),
   (1371, 11351), (1372, 11353), (1373, 11369), (1374, 11383), (1375, 11393), (1376, 11399),
   (1377, 11411), (1378, 11423), (1379, 11437), (1380, 11443), (1381, 11447), (1382, 11467),
   (1383, 11471), (1384, 11483), (1385, 11489), (1386, 11491), (1387, 11497), (1388, 11503),
   (1389, 11519), (1390, 11527), (1391, 11549), (1392, 11551), (1393, 11579), (1394, 11587),
   (1395, 11593), (1396, 11597), (1397, 11617), (1398, 11621), (1399, 11633), (1400, 11657),
   (1401, 11677), (1402, 11681), (1403, 11689), (1404, 11699), (1405, 11701), (1406, 11717),
   (1407, 11719), (1408, 11731), (1409, 11743), (1410, 11777), (1411, 11779), (1412, 11783),
   (1413, 11789), (1414, 11801), (1415, 11807), (1416, 11813), (1417, 11821), (1418, 11827),
   (1419, 11831), (1420, 11833), (1421, 11839), (1422, 11863), (1423, 11867), (1424, 11887),
   (1425, 11897), (1426, 11903), (1427, 11909), (1428, 11923), (1429, 11927), (1430, 11933),
   (1431, 11939), (1432, 11941), (1433, 11953), (1434, 11959), (1435, 11969), (1436, 11971),
   (1437, 11981), (1438, 11987), (1439, 12007), (1440, 12011), (1441, 12037), (1442, 12041),
   (1443, 12043), (1444, 12049), (1445, 12071), (1446, 12073), (1447, 12097), (1448, 12101),
   (1449, 12107), (1450, 12109), (1451, 12113), (1452, 12119), (1453, 12143), (1454, 12149),
   (1455, 12157), (1456, 12161), (1457, 12163), (1458, 12197), (1459, 12203), (1460, 12211),
   (1461, 12227), (1462, 12239), (1463, 12241), (1464, 12251), (1465, 12253), (1466, 12263),
   (1467, 12269), (1468, 12277), (1469, 12281), (1470, 12289), (1471, 12301), (1472, 12323),
   (1473, 12329), (1474, 12343), (1475, 12347), (1476, 12373), (1477, 12377), (1478, 12379),
   (1479, 12391), (1480, 12401), (1481, 12409), (1482, 12413), (1494, 12511), (1496, 12527),
   (1500, 12553), (1506, 12611), (1509, 12637), (1515, 12689), (1520, 12739), (1522, 12757),
   (1529, 12823), (1532, 12853), (1536, 12907), (1548, 13001), (1551, 13009), (1559, 13103),
   (1570, 13187), (1573, 13229), (1578, 13291), (1592, 13421), (1594, 13451), (1600, 13499),
   (1610, 13619), (1625, 13729), (1626, 13751), (1628, 13759), (1638, 13873), (1644, 13907),
   (1648, 13933), (1662, 14087), (1674, 14249), (1694, 14447), (1704, 14549), (1728, 14753),
   (1742, 14869), (1744, 14887), (1755, 15013), (1776, 15217), (1797, 15377), (1800, 15401),
   (1811, 15511), (1814, 15551), (1817, 15581), (1837, 15749), (1838, 15761), (1857, 15923),
   (1866, 16057), (1870, 16069), (1879, 16141)], [(1906, 16447), (1910, 16481), (1914, 16529),
   (1920, 16603), (1923, 16631), (1948, 16889), (1956, 16963), (1960, 16993), (1972, 17107),
   (1998, 17383), (2012, 17489), (2024, 17599), (2030, 17669), (2046, 17839), (2048, 17863),
   (2052, 17909), (2055, 17923), (2057, 17939), (2066, 18041), (2072, 18077), (2103, 18353),
   (2113, 18443), (2118, 18493), (2120, 18517), (2121, 18521), (2122, 18523), (2136, 18713),
   (2154, 18919), (2160, 19009), (2162, 19031), (2167, 19079), (2182, 19237), (2194, 19381),
   (2196, 19391), (2213, 19501), (2216, 19541), (2221, 19577), (2230, 19699), (2252, 19919),
   (2256, 19961), (2262, 19997), (2271, 20089), (2273, 20107), (2280, 20149), (2286, 20219),
   (2288, 20233), (2304, 20393), (2308, 20431), (2320, 20551), (2324, 20611), (2342, 20789),
   (2345, 20849), (2346, 20857), (2358, 20963), (2359, 20981), (2371, 21089), (2380, 21169),
   (2384, 21193), (2388, 21247), (2398, 21377), (2405, 21419), (2412, 21499), (2423, 21587),
   (2430, 21647), (2441, 21757), (2458, 21929), (2462, 21977), (2468, 22031), (2487, 22171),
   (2490, 22229), (2492, 22259), (2494, 22273), (2508, 22409), (2510, 22441), (2535, 22697),
   (2541, 22739), (2554, 22871), (2556, 22901), (2575, 23059), (2582, 23131), (2590, 23203),
   (2600, 23321), (2616, 23537), (2618, 23549), (2622, 23567), (2661, 23911), (2676, 24061),
   (2678, 24077), (2691, 24179), (2700, 24281), (2702, 24329), (2713, 24439), (2718, 24499),
   (2732, 24677), (2738, 24749), (2740, 24767), (2753, 24917), (2756, 24943), (2760, 24977),
   (2766, 25037), (2774, 25127), (2778, 25169), (2782, 25219), (2824, 25639), (2842, 25819),
   (2854, 25939), (2856, 25951), (2862, 26017), (2874, 26153), (2879, 26189), (2893, 26321),
   (2896, 26357), (2904, 26431), (2916, 26573), (2922, 26647), (2932, 26717), (2936, 26737),
   (2959, 26981), (2964, 27031), (2970, 27077), (2978, 27191), (2984, 27259), (2988, 27283),
   (2990, 27329), (2994, 27397), (2996, 27409), (3000, 27449), (3004, 27487), (3014, 27617),
   (3036, 27803), (3043, 27883), (3044, 27893), (3045, 27901), (3050, 27947), (3056, 28001),
   (3059, 28031), (3072, 28181), (3073, 28183), (3082, 28297), (3084, 28309), (3097, 28463),
   (3114, 28607), (3122, 28661), (3124, 28669), (3130, 28729), (3131, 28751), (3136, 28793),
   (3137, 28807), (3145, 28879), (3151, 28949), (3158, 29027), (3180, 29251), (3192, 29387),
   (3209, 29569), (3222, 29717), (3249, 30047), (3263, 30169), (3274, 30271), (3278, 30319),
   (3284, 30391), (3303, 30631), (3325, 30841), (3335, 30937), (3340, 30983), (3366, 31237),
   (3368, 31249), (3369, 31253), (3381, 31379), (3384, 31393), (3408, 31687), (3410, 31721),
   (3418, 31793), (3423, 31859), (3444, 32089), (3468, 32327), (3471, 32359), (3497, 32579),
   (3505, 32653)], [(3516, 32789), (3529, 32933), (3530, 32939), (3576, 33391), (3622, 33811),
   (3636, 33961), (3644, 34061), (3693, 34583), (3696, 34603), (3762, 35317), (3776, 35449),
   (3863, 36451), (3878, 36571), (3918, 36931), (3936, 37139), (3953, 37337), (4008, 37897),
   (4032, 38197), (4036, 38237), (4116, 39103), (4117, 39107), (4152, 39443), (4160, 39541),
   (4196, 39901), (4224, 40213), (4264, 40709), (4276, 40841), (4288, 40949), (4307, 41161),
   (4308, 41177), (4342, 41519), (4354, 41621), (4480, 42841), (4493, 42979), (4503, 43093),
   (4508, 43159), (4518, 43291), (4522, 43331), (4572, 43951), (4608, 44269), (4656, 44797),
   (4692, 45197), (4700, 45307), (4711, 45413), (4780, 46199), (4783, 46237), (4812, 46567),
   (4813, 46573), (4860, 47119), (4902, 47543), (4913, 47657), (4914, 47659), (4998, 48589),
   (5033, 48973)], [(5055, 49177), (5066, 49297), (5080, 49433), (5092, 49549), (5116, 49811),
   (5200, 50753), (5208, 50849), (5317, 51973), (5352, 52369), (5441, 53353), (5451, 53453),
   (5490, 53891), (5496, 53939), (5524, 54311), (5580, 54877), (5592, 55009), (5616, 55291),
   (5644, 55631), (5656, 55721), (5680, 55949), (5696, 56131), (5748, 56687), (5766, 56873),
   (5778, 56963), (5780, 56989), (5787, 57073), (5824, 57457), (5841, 57667), (5883, 58099),
   (5886, 58129), (5920, 58453), (5948, 58789), (5950, 58889), (5955, 58913), (5961, 58979),
   (6049, 59879), (6066, 60091), (6264, 62347), (6268, 62417), (6468, 64667), (6539, 65479)]]

set_option maxRecDepth 32768 in
private lemma chkB0 : checkBuckets 0 0 bChunk0 = some 6542 := by
  decide +kernel

set_option maxRecDepth 32768 in
private def bChunk1 : List (List (ℕ × ℕ)) :=
  [[(6546, 65551), (6736, 67601), (6763, 67901), (6808, 68477), (6816, 68539), (7028, 70969),
   (7115, 71881), (7122, 71947), (7280, 73721), (7290, 73859), (7404, 75149), (7442, 75541),
   (7509, 76289), (7602, 77369), (7628, 77617), (7828, 79903), (7830, 79939)], [(8069, 82549),
   (8634, 89119), (8887, 91997), (9208, 95527), (9401, 97829)], [(9450, 98411), (9727, 101561),
   (10350, 108881), (10488, 110501), (10652, 112331), (10717, 113123)], [(10962, 115979),
   (10980, 116191), (11256, 119549), (11265, 119633), (11289, 119851), (11400, 121123), (11510,
   122363), (11647, 123973)]]

set_option maxRecDepth 32768 in
private lemma chkB1 : checkBuckets 4 6542 bChunk1 = some 12251 := by
  decide +kernel

set_option maxRecDepth 32768 in
private def bChunk2 : List (List (ℕ × ℕ)) :=
  [[(12320, 131909), (12330, 132047), (12542, 134513), (12575, 134989)], [(13696, 148279),
   (14000, 151703)], [], []]

set_option maxRecDepth 32768 in
private lemma chkB2 : checkBuckets 8 12251 bChunk2 = some 17704 := by
  decide +kernel

set_option maxRecDepth 32768 in
private def bChunk3 : List (List (ℕ × ℕ)) :=
  [[], [], [(20484, 230507), (20740, 233921)], [(21852, 247717), (22150, 251359)]]

set_option maxRecDepth 32768 in
private lemma chkB3 : checkBuckets 12 17704 bChunk3 = some 23000 := by
  decide +kernel

set_option maxRecDepth 32768 in
private def bChunk4 : List (List (ℕ × ℕ)) :=
  [[], [], [], []]

set_option maxRecDepth 32768 in
private lemma chkB4 : checkBuckets 16 23000 bChunk4 = some 28223 := by
  decide +kernel

set_option maxRecDepth 32768 in
private def bChunk5 : List (List (ℕ × ℕ)) :=
  [[], [], [], []]

set_option maxRecDepth 32768 in
private lemma chkB5 : checkBuckets 20 28223 bChunk5 = some 33335 := by
  decide +kernel

set_option maxRecDepth 32768 in
private def bChunk6 : List (List (ℕ × ℕ)) :=
  [[(34362, 406811)], [(34663, 410629)]]

set_option maxRecDepth 32768 in
private lemma chkB6 : checkBuckets 24 33335 bChunk6 = some 35851 := by
  decide +kernel

private def allBuckets : List (List (ℕ × ℕ)) :=
  bChunk0 ++ (bChunk1 ++ (bChunk2 ++ (bChunk3 ++ (bChunk4 ++ (bChunk5 ++ (bChunk6))))))

private lemma allBuckets_ok : checkBuckets 0 0 allBuckets = some 35851 := by
  dsimp [allBuckets]
  rw [checkBuckets_append 0 _ bChunk0 _ _ chkB0]
  rw [show 0 + bChunk0.length = 4 from rfl]
  rw [checkBuckets_append 4 _ bChunk1 _ _ chkB1]
  rw [show 4 + bChunk1.length = 8 from rfl]
  rw [checkBuckets_append 8 _ bChunk2 _ _ chkB2]
  rw [show 8 + bChunk2.length = 12 from rfl]
  rw [checkBuckets_append 12 _ bChunk3 _ _ chkB3]
  rw [show 12 + bChunk3.length = 16 from rfl]
  rw [checkBuckets_append 16 _ bChunk4 _ _ chkB4]
  rw [show 16 + bChunk4.length = 20 from rfl]
  rw [checkBuckets_append 20 _ bChunk5 _ _ chkB5]
  rw [show 20 + bChunk5.length = 24 from rfl]
  exact chkB6

private lemma allBuckets_len : allBuckets.length = 26 := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/214068 (via LTS Wiki)
-- Credit: @Qwer2077
-- Adapt the coverage-mask argument to the selected prime indices.
private def indexMask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j, _) :: rest => (1 <<< j) ||| indexMask rest

private lemma indexMask_sound (j : ℕ) :
    ∀ qs, (indexMask qs).testBit j = true → ∃ v, (j, v) ∈ qs
  | [], h => by simp [indexMask] at h
  | (k, v) :: rest, h => by
    rw [indexMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with he | ht
    · have hkj : k = j := by
        simpa only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] using he
      subst k
      exact ⟨v, List.mem_cons_self ..⟩
    · obtain ⟨x, hx⟩ := indexMask_sound j rest ht
      exact ⟨x, List.mem_cons_of_mem _ hx⟩

private def known : ℕ :=
  0x80000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000004000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000004000000000000000000000000001000000000000000000000000000200000201000000000000000000000000000000000000000000000000000000000000000000001000040000000000000000000000000000000000000000000000000000000000002000000000000000100000000000000000000000000000000000000001000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000040000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000100000040000000000000000000000200000000000000004000000001000000000000000000000000000040100000000000000000000000000000000000000040800000000000000000000100000000000000000000000000000000000000000000000000001010000000000080000010000000000000000000000000000000000000000000000040800000000000000001000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000040002000000000000000000000208500000010000000048000000000200010000000008140040001000000000000100010000010010000001000001001000000000000010000001040000000008020000000000000000000001000000002000000000000000000000000001010000000000000000000010000010010004008000020000000040000000000000000000060040000000001000000000003000000090000000000000000080101000000001000000000001000000001000000000000440108020010000000000000000000000000000000400400000001800010010010000000001000000100000000101000000003000000000000000000011000001000000000000020001000040000000004000800000000000000000000100040000000000000001200000000000101000400000000001000000000006001002020000009000001000008405000001200340000010802000008000104400800200000040020001001000004082030c140400020014030009043810000040111451040410800001100410010120008400414004000100000000004440411200141000420050080050002000000000450001004040800014002080000050005480001044000200408010204011100800c006400011001100014102804110000040212000140040008504000100074200800000010402914000410010004000001001101000000904440000008044020000600002480120000100000801400100000100400004004001104016000401050004240080900112050824114007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe

set_option maxRecDepth 32768 in
private lemma known_verified : indexMask allBuckets.flatten = known := by decide +kernel

private lemma at_index {j : ℕ} (h : known.testBit j = true) :
    primeAt j = Nat.nth Nat.Prime (j - 1) := by
  rw [← known_verified] at h
  obtain ⟨v, hv⟩ := indexMask_sound j allBuckets.flatten h
  exact checkBuckets_sound allBuckets 0 0 35851
    (by rw [allBuckets_len]) (Nat.count_zero _) allBuckets_ok (j, v) hv

private def witnessData (q : ℕ) : ℕ :=
  if q < 1 then
    0x47e0498044c044e0452095404280dbc041a0f4e0df80eb208d0040e03f803e2087008f003ee03de03b203d80d2603cc03c203c00848079c0374038a038006a80328035a032402e402e602e8030e02f202fa02e209ba030802b202dc059405f0059c05fc02aa02a007fe029a08ee025c0258056c0524048002400234022a01e201ec01f801ea01ca01ce01c205d601be03b805ca03e40180017a035c01b201a4016a01600164015e02fc01420138012c027c0000011a000000de00e400ec023000da01c000ce02d000cc017400ca00ac009e0098015c00820000006600e4006200dc0052005c0000004600300000000000000000000000000000000000000000
  else
    if q < 2 then
      0x30202bf821ba1578099e09a4096c097e2c8809be09cc092a14580936145009261e96094c13d813fc08cc0910090412fc090008d628f808b608941db208a81cec0886087212cc08701c7a12ac10b410a810c010d4125c302a11dc1254085808180812084612000804119c078007dc07ee077a07a4077207ce07b4104023f80fc010141038074a0fa8074e072e069e06f0068a06c00f6016fe06d00d740ec00d8c067e15d806661692065a066c06700d500e7015720d0c062a06381c700d28058205ba05be0588060c057c05a0132613320bb80c000564055e0ba805500c6c054c0b64054a0b74053e0b5811a60ac40ac809fc051e051604d616c004da04800482
    else
      0x2ae40c961a981aa00c7835802ad2286e863a0c0c0c0a555c0c000c2a19440c340c3a1a500be40bb20bc60bae0b6a0bac0ba20b3a0b2e0b260b280b1a0b9a187c24ea160c18780ade0b080ada0ad60ace1694163015f00ab216400aac15940a8e15cc0a740a8c0a380a3e5004

private def witness (n : ℕ) : ℕ :=
  (witnessData (n / 128) >>> (16 * (n % 128))) % (2 ^ 16)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/358441
-- Apply the same completeness check to a strict bound and divisibility of m itself.
open OMA.S_oeis_a248369

private def exceptional : Finset ℕ := {12, 19, 36, 38}

private def upper (n : ℕ) := n ^ 2 - 1

private lemma certifiedGap (n m : ℕ) (h : known.testBit m = true)
    (h' : known.testBit (m + n) = true) :
    primeAt (m + n) - primeAt m = prime (m + n) - prime m := by
  rw [at_index h, at_index h']
  rfl

private def hit (n m : ℕ) : Bool :=
  known.testBit m && known.testBit (m + n) &&
    decide (primeAt (m + n) - primeAt m ∣ m)

private def miss (n m : ℕ) : Bool :=
  known.testBit m && known.testBit (m + n) &&
    decide (¬ primeAt (m + n) - primeAt m ∣ m)

private def valid (n : ℕ) : Bool :=
  if n ∈ exceptional then (List.range' 1 (upper n)).all (miss n)
  else Nat.blt 0 (witness n) && Nat.ble (witness n) (upper n) && hit n (witness n)

set_option maxRecDepth 32768 in
private theorem verified : (List.range' 10 300).all valid = true := by decide +kernel

theorem gapBound (n : ℕ) (hl : 9 < n) (hu : n ≤ 309) :
    (∃ m : ℕ, 0 < m ∧ m < n ^ 2 ∧ prime (m + n) - prime m ∣ m) ↔
      n ∉ exceptional := by
  have hmem : n ∈ List.range' 10 300 :=
    List.mem_range'.mpr ⟨n - 10, by omega, by omega⟩
  have h := List.all_eq_true.mp verified n hmem
  unfold valid at h
  constructor
  · rintro ⟨m, hm, hb, hd⟩ hE
    rw [if_pos hE] at h
    have hm' : m ∈ List.range' 1 (upper n) :=
      List.mem_range'.mpr ⟨m - 1, by unfold upper; omega, by omega⟩
    have ht := List.all_eq_true.mp h m hm'
    simp only [miss, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.2 (by rw [certifiedGap n m ht.1.1 ht.1.2]; exact hd)
  · intro hE
    rw [if_neg hE] at h
    simp only [hit, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hm, hb⟩, ⟨hj, hk⟩, hd⟩
    unfold upper at hb
    rw [certifiedGap n (witness n) hj hk] at hd
    exact ⟨witness n, hm, by omega, hd⟩

end GapCert

theorem OMA.solution : OMA.R_oeis_a248369_R1_H2_R1.H1 := GapCert.gapBound
