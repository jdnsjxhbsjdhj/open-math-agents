import OMAReductions.R_oeis_a248366_R1_H2_R1
import Mathlib

-- Step oeis-a248366.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a248366.R1.H2.R1
-- Credit: @mattdax

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Adapted from @kent234535's proof of oeis-a237614.R1.H1.
-- The prime list, sieve bound, checkpoints and query certificates are regenerated below.
-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357804
-- Adapt the prime-index check from the proof of A259731. It certifies
-- 1190 one-based indices using the prime bit and the count strictly below it.
-- Check the gap against m + n. For each exception check every positive m ≤ n².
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
  decide (2 ≤ n) && isPrimeTinyAux n 2 22

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 444) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 22 := by nlinarith
  exact isPrimeTinyAux_sound n 2 22 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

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
    exact isPrimeTiny_complete n hb 2 22 (by decide) h

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443]

private lemma smallPrimes_complete :
    (List.range 445).all (fun p => !isPrimeTiny p || smallPrimes.contains p) = true := by decide +kernel

private lemma smallPrimes_ok :
    smallPrimes.all (fun p => isPrimeTiny p && decide (2 ≤ p) && decide (p ≤ 444)) = true := by decide +kernel

private lemma smallPrimes_spec {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 2 ≤ p ∧ p ≤ 444 := by
  have h := List.all_eq_true.mp smallPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isPrimeTiny_sound h.2 h.1.1, h.1.2, h.2⟩

private lemma mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 444) : p ∈ smallPrimes := by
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
    match Nat.ble 16828 step with
    | true => m
    | false => makePeriodAux t (Nat.mul 2 step) (doubleStep step m)

private lemma makePeriodAux_sound {p : ℕ} :
    ∀ t step m, p ∣ step → (∀ j, m.testBit j = true → p ∣ j) →
      ∀ j, (makePeriodAux t step m).testBit j = true → p ∣ j
  | 0, _, m, _, hm, j, hj => hm j hj
  | t + 1, step, m, hs, hm, j, hj => by
    dsimp [makePeriodAux] at hj
    cases hble : Nat.ble 16828 step
    · rw [hble] at hj
      dsimp only at hj
      exact makePeriodAux_sound t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2)
        (doubleStep_sound hs hm) j hj
    · rw [hble] at hj
      dsimp only at hj
      exact hm j hj

private lemma makePeriodAux_covers {p : ℕ} :
    ∀ t step m, p ∣ step → 16828 ≤ 2 ^ t * step →
      (∀ j < step, p ∣ j → m.testBit j = true) →
      ∀ j < 16828, p ∣ j → (makePeriodAux t step m).testBit j = true
  | 0, step, m, _, hpow, hm, j, hj, hdiv => by
    have hlt : j < step := by simp at hpow; omega
    exact hm j hlt hdiv
  | t + 1, step, m, hs, hpow, hm, j, hj, hdiv => by
    dsimp [makePeriodAux]
    cases hble : Nat.ble 16828 step
    · dsimp only
      have hpow' : 16828 ≤ 2 ^ t * (2 * step) := by
        rw [pow_succ'] at hpow; linarith
      exact makePeriodAux_covers t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2) hpow'
        (doubleStep_covers hs hm) j hj hdiv
    · dsimp only
      have hle : 16828 ≤ step := Nat.ble_eq.mp hble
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
    ∀ j < 16828, p ∣ j → (makePeriodMask p).testBit j = true := by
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
    have hq_le : i.minFac ≤ 444 := by nlinarith [hq_pr.two_le]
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

private lemma segInvHi_testBit {B i : ℕ} (hBlo : 16384 ≤ B) (hBhi : B + 16384 ≤ 197136) (hi : i < 16384) :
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
    have hq_le : (B + i).minFac ≤ 444 := by nlinarith [hq_pr.two_le]
    have hq_mem : (B + i).minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : ((B + i).minFac, makePeriodMask (B + i).minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨(B + i).minFac, hq_mem, rfl⟩
    have hdvd_rem : (B + i).minFac ∣ B % (B + i).minFac + i := by
      have hdm := Nat.div_add_mod B (B + i).minFac
      have hsub : (B + i).minFac * (B / (B + i).minFac) + (B % (B + i).minFac + i) = B + i := by omega
      have hd1 : (B + i).minFac ∣ (B + i).minFac * (B / (B + i).minFac) := dvd_mul_right _ _
      exact (Nat.dvd_add_right hd1).mp (hsub.symm ▸ hq_dvd)
    have hlt_rem : B % (B + i).minFac + i < 16828 := by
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

private lemma segInv_spec {b : ℕ} (hb : b < 12) :
    segInv b < 2 ^ 16384 ∧ ∀ i < 16384, (segInv b).testBit i = true ↔ (16384 * b + i).Prime := by
  dsimp [segInv]
  cases b with
  | zero => exact ⟨segInvZero_lt, fun i hi => by simpa using segInvZero_testBit hi⟩
  | succ k =>
    have hne : ((k + 1 : ℕ) == 0) = false := rfl
    rw [hne, if_neg Bool.false_ne_true]
    have hlo : 16384 ≤ 16384 * (k + 1) := Nat.le_mul_of_pos_right 16384 (Nat.succ_pos k)
    have hhi : 16384 * (k + 1) + 16384 ≤ 197136 := by omega
    exact ⟨segInvHi_lt _, fun i hi => segInvHi_testBit hlo hhi hi⟩

-- Lookup by a one-based index. Only the entries in the certified mask are used.
-- The table consists of blocks of 128 base-2^18 digits.
private def primeAtData (q : ℕ) : ℕ :=
  if q < 68 then
    if q < 34 then
      if q < 17 then
        if q < 8 then
          if q < 4 then
            if q < 2 then
              if q < 1 then
                0xb1402bd00acc02ab00a9402a100a54029300a34028700a0c0281009dc026b009a402650097c02590095c02510092c0241008ec0239008cc022d0088c021d0082c0209007f401f7007cc01eb0079c01df0074c01cf0073401c90070401bb006dc01b1006bc01a50068c019900644018d00614017f005ec0175005bc016700584015d0056c01510052c013d004e40137004cc01250046c011900454010f0043401070040400fb003c400ef003a400e50038c00df0034c00c70031400c1002fc00b5002cc00ad0029c00a300274009700254008b002240083001fc0071001b4006b0019c00650018400590014c004f0012400470010c003d000ec0035000bc002b000a400250007c001d0005c001300044000d0002c0007000140003000080000
              else
                0x193406490191c0641018f4062f018ac06230187c061701844060d0181c05fb017cc05e70176c05d50174405cf0172c05c9016fc05b3016b405ab0169c059f0166405950164c058f01604057701594055d0155c0551014bc05290149c051b0145c051501444050b014240503013fc04fd013ac04e10135404cf0133404c70130404bd012c404a90128c049d0124c048b01204047f011a404630117404550113c0449011140443010fc042d0109c04250106c04190103c04090101c03fd00fec03f500fc403e500f7c03d700f4403cb00f1c03b900ecc03ad00ea403a100e5c038f00e2c037700dcc037100db4035f00d6c035900d54034700cf4033b00cdc033500cac032900c74031300c14030100be402f500bbc02e700b8c02dd00b5c02cf
            else
              if q < 3 then
                0x295c0a49028f40a39028c40a210287c0a13027f409f7027d409ef027ac09e30276409c7026b409a90268c099b0263c0989026140977025c4096b0257c095902554094f0253409490250c0935024bc092b0249409230247409070241408f9023d408ef023a408e10237408db0232c08c3022fc08bd022b408a50227c089b0220c0871021a4085f0217408590214c085102104083f020cc08290209c08230208408150203c080501fdc07ed01fac07e101f6c07d301f3c07cd01f2407c301eec07b501e7c079d01e34078b01de4077301db4076101d5c075501d44074f01d2c074501cdc072701c7c071301c2406fd01bec06f701bc406df01b6406d301b3406c501aec06b901ab406a301a84069d01a140683019fc067901994065b019540653
              else
                0x392c0e3b038d40e2f0389c0e21038740e17038240dff037f40df30379c0de50376c0dd50374c0dcd037240dc7036f40db7036ac0da3036340d8b0361c0d85036040d79035a40d550353c0d3f034f40d2d034ac0d210347c0d130343c0d03034040cfb033dc0cf1033ac0ce50338c0cc7032ec0cb9032d40cb3032740c95032440c890320c0c77031cc0c6d031840c5f0316c0c41030c40c2f030940c110302c0c0702fec0bf502fa40be102f740bcf02f2c0bc302ee40bb702e6c0b9902e4c0b8d02e240b7b02dbc0b6502d740b5702d440b4702cfc0b2d02ca40b2302c6c0b1502c440b0302bcc0af102bb40ae702b940ad902b3c0ac102af40ab502aac0aa902a7c0a9902a5c0a9302a2c0a8502a040a7f029ec0a75029bc0a670298c0a61
          else
            if q < 6 then
              if q < 5 then
                0x49f41279049cc12710497c12530491c1241048dc1231048ac12290488c121f04874120d047ec11f5047bc11e70475c11d10471411c3046ac11a70469411a10466c118d0460c1181045bc11690458c115f045641147045141139044b4112704454110b0441410fd043cc10f10439c10c90430410bb042c410af0429410a304274109304244108704214107b041e41073041a41051040fc103d040e4102b0409410210407c100f0400c0ffd03fec0fef03fa40fd903f4c0fd103eec0fb503ecc0fad03e9c0fa303e840f9503dfc0f6b03d9c0f5b03d640f5303d3c0f4d03d1c0f4303cc40f2903c940f1703c340f0b03c1c0ef903bbc0eed03b6c0ed503b440ec303ae40eb703ac40e9b03a540e8f03a1c0e7d039d40e71039ac0e5d039640e57
              else
                0x5b4c000000000000000000000005aa4000000000169300000166f059b4166905954164f05914163d058e4163305894161b0586416150584c160f058241607057dc15d70573415c50570415bb056d4159b0565c15910563c1583055fc157d055ac156705594155f05524154305504153d054dc152b054a415250547c151705444150b0541414e70538c14d50532c14bd052dc14b105284149f05264148d051d41471051bc146b05164144d05114143b050cc142f05084141b04ffc13f904fcc13ed04fac13df04f6413d504f0c13bb04ebc139f04e74139304e44138b04e1c138104dec136d04da4136704d74135704d3c134904d14134304cdc132d04c9c131904c34130704bf412df04b4412cd04b0412bf04ae412b504acc12af04a5c128f
            else
              if q < 7 then
                0x1b3100000000000000000000000000000000000000000000000000000000000000006ab40000000000000000000000000000000000000000000000000000001a35000000000000000000000000000000001a03067f419ed0000000000000000000000000000000000000000000000664c000000000000000000194900000000000000191b0000018fd0000000000000000000000018d70000000000000000000000018ad00000000000000188f0000000000000000000000000000000000000000000000000018370000000000000000000000017f50000017e90000000000000000000000017b905ecc17a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000016e1000000000
              else
                0x7dec0000000000000000001f49000000000000000000000000000000001eef07b8c000007b2c0000000000000000000000000001e95000001e89000000000000000000000000000000000000000000000000000000000000000000000000000001ddb000001dc5000001db3000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d350748c00000000000000000000000000000000000000000000000000000000000722c0000000000000000001c4b000000000000000000000001c2700000000000000000000000000000000000000000000000000000000000000000000000000000000006d641b55000000000000000000
        else
          if q < 12 then
            if q < 10 then
              if q < 9 then
                0x240b0000000000000023ef08f8c000000000000000000000000000000000000000000000238300000000000000235300000234500000000000000232900000000008c2400000000022ed00000000000000000000000000000000000000000000000000227f00000000000000000000000000000000000000000000000000221b0000000000000000000000000000000000000000000000000021c1000000000000000000000000000000000000085cc215f0000000000853c21490000000000000000000000000000000000000000000000000000000000000000000020a1000000000000000000000002063000000000081340000000000000000000000000000000000001fff000001feb000000000
              else
                0x27ef00000000000000000000000000009ebc000000000000000000000000000277300000000000000000000000000000000000000000000000000000009b74000000000000000000000000000000000000000000000268100000000000000000000000000000000263f0000000000000026270000000000000000000000025f70000000000000000000000000000000000000000000000964c000000000000000000000000000253d0000000000000000000000000000000024f70000024df0000000000000000000000024c5000000000000000000000002485000000000000000000000000000
            else
              if q < 11 then
                0xb5840000000002d43000002d1f0000000000000000000000000000b3842cdb0000000000000000000000000000b24c00000b2042c77000000000000000000000002c35000002c230000000000000000000afe400000000000000000000000000000000000000000000000000adec0000000000000000000000000000000000000000000000000000000000000000000000000000000002ac50000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f3000000000000000000000000000000000000000000000000000000000002983000000000000000000000000000000000000000002911000000000000000000000000000
              else
                0x321d0000000000000000000000031ed00000000000000000000000000000000000000000000000000316d0000031610000000000000000000000000000000000000000000000000000000000030ef0000000000000000000000030c70c2fc00000000000000000030910000000000000000000000000000c16400000c0ec0000000003023000000000000000000000000000000000000000002fcf000000000000002fa5000000000000002f75000002f57000000000000000000000002f290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9e40000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 14 then
              if q < 13 then
                0x37010000000000000036d10000036bb0000036af00000000000000366d0000000000000000000000000000000036370000000000000000000000000000d7bc000000000000000000000000000000000000000000000000000000358100000357b0d5dc00000000000000000000000000000000000000000000035090000000000000000000000000000000000000000000000000000000d204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000338300000000000000000000000335f0000033470000000000000000000cc9400000000032f300000000000000000000000000000000000000000000000000329900000327b000000000000000000
              else
                0xee9c0000000000000000000000000003b71000000000000000000000003b2d000000000000000000000000000000000000000000000000000000000000000000000000000003a6d000000000000000000000003a31000003a27000003a150000000000000039ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000e56c00000000000000000000000000000000e47400000000000000000000000000038d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037df00000000000000000000000000000000377500000000000000374900000373f
            else
              if q < 15 then
                0x40450000000000000000000000040210000000000000000000000000000000000000000000000fe4400000fdf400000000000000000000000fd040000000003f37000000000000000000000000000000003ed7000000000000003ebf000000000000003e87000000000000000000000000000000000000000000000000000000000000000000003df3000003dc9000000000000000000000003d9d0000000000f6140000000000000000000000000000000000000000000000000000000000000003d0d0000000000000000000000000000f31c0000000003ca7000003c89000000000000000000000000000000000000000000000000000000000003c0d000000000000000000
              else
                if q < 16 then
                  0x457f0000045770000000000000000000000000000000000000000000000000044f9000000000000000000112f444ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043e700000000010f1c000000000000000000000000000438d0000043690000000000000000000000000000000000000000000000000042e3000000000000000000000000000000004291000000000000000000000000000000000000000000000000000000000000000000004207000000000107cc00000000000000000041bd000000000000000000000000000000000000000000000000000000000000000000000000000000000103dc00000000040db
                else
                  0x12b0c000012a3c0000000004a810000000000000000000000000000000000000000000000000000000000000000000000000000049ab00000000000000496900000495500000000000000000000000000000000490300000000000000000000000000000000000000000486d00000000000000000000000000000000000000000000000000480700000000000000000011f7447cb0000000000000000000000000000000000000000047710000000000000000000000000000000000000000000000000000000000046f90000046df00000000000000000000000000011aa4469d00000000011a0400000000000000000000000000000000000046330000000000000000000000000000000045f50000045e3000000000
      else
        if q < 25 then
          if q < 21 then
            if q < 19 then
              if q < 18 then
                0x4f7b000000000000000000000000000000004f25000000000000000000000004ed7000004ecd000000000000000000000000000000000000000000000000000000000004e53000000000138dc0000000000000000000000000000000000000000000000000000004dcf000000000000000000000000000000004d81000000000000004d510000000000000000000000000001343c0000000000000000000000000000000000000000000000000000004c73000000000000000000000004c330000000000000000001303c0000000000000000000000000000000000000000000000000000004bbf000000000000004bad00000000000000000000000000000000000012cc40000000000000000000000000000000
              else
                0x54350000000000000000000000053fb0000000000000053e90000000000000000000000000000000053870000000000000000000000000000000000000000000000000052ff0000000000000000000000000000000000000000000000000052970000000000000000000000000000000052431489c00000000000001485400000000000000000000000000000000000000000000051a700000000000000518f0000000000000051490000000000000000000000051110000000000000050fb0000000000000000000000000000000000000000000000000000000000000001411400000000000000000000001400c0000000000000000000000000000000000004fa9
            else
              if q < 20 then
                0x165ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000580f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057130000000000000000000000056f30000056d50000000000000000000000000000000000000000000000000000000000000000000000000000000001588c00000000000001582c00000000000000000000000000000000000055a900000000000000000000000000000000555100000553d000000000000000000000000000153f400000000000000000000000000054b3000000000
              else
                0x177c40000000000000000000000000000000000000000000000000000000000000000000000000000000005d47000000000000000000000000000000000000173e45ced000000000173440000000000000000000000172240000000000000000005c6f000000000000000000000000000000000000000000000000000000000000000000005bf1000000000000000000000000000000005b79000000000000005b3d000005b25000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a5b000000000000000000000000000000005a11000005a010000000000000059ed0000000001676c0000000000000000000000
          else
            if q < 23 then
              if q < 22 then
                0x63170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062270000000000000000000000061f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060e90000060d90000060bf000000000000000000000000000000000000000006053000000000000000000000000000000000000000000000000000000000005f99000000000000000000000000000000005f47000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x68c500000000000000000000000687100000000000000000000000000000000000000000683f00000683900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000671f00000000019c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000652100000650b0000064f700000000000000000000000000000000000000000648d00000000000000000000000000000000000000000000000000000000000000000000000018fbc0000
            else
              if q < 24 then
                0x6cf5000006ccb000000000000000000000006c9b0000000001b23c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b570000000000000000000000000000000000000000000000000000001aa8c0000000000000000000000000000000000000000000000000000006a070000000000000000000000000000000069bb0000000000000000000000069830000000000000000000000000000000000000000000000000000000000000000000000000000068d7
              else
                0x72cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071830000000000000000000000000000000000000000000000000000001c3b400000000070c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e3b000006e29000000000
        else
          if q < 29 then
            if q < 27 then
              if q < 26 then
                0x1decc000000000000000000775f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074fb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073c1000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x1f63c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ba1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a59000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 28 then
                0x80db000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e7d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x84a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 31 then
              if q < 30 then
                0x2348c0000000000000000000000000000000233140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ab50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002258c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000881f000000000000000000000000000000000000
              else
                0x9113000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 32 then
                0x25c54000000000000000000000025b94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000949f00000000000000946900000000000000000000000000000000000000000000024fbc000000000000000000000000000000024e5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009275
              else
                if q < 33 then
                  0x272bc9ca3000000000000000000000000000000000000000000000000009c23000000000000000000000000000000000000000009bb10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098f500000000000000000000000000000000000000000000000000000000000986b000000000000000000000000000000000000000000000000000000
                else
                  0x9f6d000000000000009f3b000000000000000000000000000000000000000000000000000000000000000000009e6f000000000000000000000000000278b40000000000000000000000000000000000000000000000000000000000000000000000000000000009d2d000000000
    else
      if q < 51 then
        if q < 42 then
          if q < 38 then
            if q < 36 then
              if q < 35 then
                0xa72d00000000000000000000000000000000a6e700000000000000000000000000000000000000000000000000000000000000000000a64b00000000000000000000000000000000000000000000000000a5d900000000000000000000000000000000000000000000000000000000000000000000a55300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a459000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0xac45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 37 then
                0xb01500000affd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad5d000000000000000000000000000000000000
              else
                0x2db84000000000000000000000000000000000000000000000000000000b659000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 40 then
              if q < 39 then
                0xbd5f0000000000000000002f474000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9a700000000000000b98d0000000000000000000000000000000000000000000000000000002e3e4000000000000000000000000000b8bd00000000000000000000000000000000000000000b82d000000000
              else
                0xc03b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf8900000000000000000000000bf5d00000bf3900000000000000000000000000000000000000000beb7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 41 then
                0xc6a100000000000000000000000000000000c64100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c45500000000000000000000000000000000000000000c3d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2bd
              else
                0x3354400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003308c000000000000000000000000000cbd700000cbd100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9af00000000000000c989000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if q < 46 then
            if q < 44 then
              if q < 43 then
                0xd2fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0e700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfa900000000000000000000000000000000000000000000000000000000000000033c2c000000000000000000cee3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x362b4000000000000000000000000000d84d00000000000000000000000000000000000000000000000000000000000d7b100000d7a700000000000000000000000000035d14000000000000000000d711000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 45 then
                0xdd1700000000000000dcdf00000000000000000000000000000000dca900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dac300000000000000000000000000000000000000000000000000000000000000000000da1d00000000000000000000000000000000000000000000000000000000000d99f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0xdfb500000000000000000000000000000000000000000000000000df3d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 48 then
              if q < 47 then
                0xe53700000000000000000000000000000000000000000000000000000000000000000000e45500000000000000e43b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e327
              else
                0xe8db00000000000000000000000000000000e869
            else
              if q < 49 then
                0xf3730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c46c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 50 then
                  0xf8f90000000003e37400000000000000000000000000000000000000000000000000000000000000000003e19400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003de4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d82c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0xfdc9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if q < 59 then
          if q < 55 then
            if q < 53 then
              if q < 52 then
                0x1048d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001003f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x106070000000000000105e900000000000000000000000000000000000000000000000001056b000000000000000000000000000000000000000000000000000000
            else
              if q < 54 then
                0x42efc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x11129000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 57 then
              if q < 56 then
                0
              else
                0
            else
              if q < 58 then
                0
              else
                0
        else
          if q < 63 then
            if q < 61 then
              if q < 60 then
                0
              else
                0x4da1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c99400000000000000000000000000000000000000004c72c0000000000000000000000000000000
            else
              if q < 62 then
                0x13c1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x140fb000000000000000000000000000000000000501dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cbb000000000
          else
            if q < 65 then
              if q < 64 then
                0
              else
                0x14b390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148e7000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 66 then
                0
              else
                if q < 67 then
                  0
                else
                  0x15bff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else
    if q < 102 then
      if q < 85 then
        if q < 76 then
          if q < 72 then
            if q < 70 then
              if q < 69 then
                0x586cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x16793000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 71 then
                0x16ef5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d77000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0
          else
            if q < 74 then
              if q < 73 then
                0x17803000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0
            else
              if q < 75 then
                0
              else
                0x626840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if q < 80 then
            if q < 78 then
              if q < 77 then
                0x63d540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0x19345000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 79 then
                0x19919000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0
          else
            if q < 82 then
              if q < 81 then
                0
              else
                0
            else
              if q < 83 then
                0
              else
                if q < 84 then
                  0
                else
                  0x6ff4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f8440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if q < 93 then
          if q < 89 then
            if q < 87 then
              if q < 86 then
                0
              else
                0x1caa500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if q < 88 then
                0
              else
                0
          else
            if q < 91 then
              if q < 90 then
                0
              else
                0
            else
              if q < 92 then
                0
              else
                0
        else
          if q < 97 then
            if q < 95 then
              if q < 94 then
                0
              else
                0
            else
              if q < 96 then
                0x802540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0
          else
            if q < 99 then
              if q < 98 then
                0x20cd1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0
            else
              if q < 100 then
                0
              else
                if q < 101 then
                  0
                else
                  0
    else
      if q < 119 then
        if q < 110 then
          if q < 106 then
            if q < 104 then
              if q < 103 then
                0
              else
                0
            else
              if q < 105 then
                0
              else
                0
          else
            if q < 108 then
              if q < 107 then
                0
              else
                0
            else
              if q < 109 then
                0
              else
                0x94db40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if q < 114 then
            if q < 112 then
              if q < 111 then
                0
              else
                0
            else
              if q < 113 then
                0x26173000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                0
          else
            if q < 116 then
              if q < 115 then
                0
              else
                0
            else
              if q < 117 then
                0
              else
                if q < 118 then
                  0
                else
                  0
      else
        if q < 128 then
          if q < 123 then
            if q < 121 then
              if q < 120 then
                0
              else
                0
            else
              if q < 122 then
                0
              else
                0
          else
            if q < 125 then
              if q < 124 then
                0
              else
                0
            else
              if q < 126 then
                0
              else
                if q < 127 then
                  0
                else
                  0
        else
          if q < 132 then
            if q < 130 then
              if q < 129 then
                0
              else
                0
            else
              if q < 131 then
                0
              else
                0
          else
            if q < 134 then
              if q < 133 then
                0
              else
                0
            else
              if q < 135 then
                0x2e92b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if q < 136 then
                  0
                else
                  0x2f6db000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def primeAt (n : ℕ) : ℕ :=
  (primeAtData (n / 128) >>> (18 * (n % 128))) % (2 ^ 18)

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
    (hb : b < 12) (hinv_eq : inv = segInv b)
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
      b + bs.length ≤ 12 →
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
   (754, 5737), (755, 5741), (756, 5743), (758, 5779), (761, 5801), (767, 5843), (770, 5857),
   (790, 6053), (791, 6067), (792, 6073), (798, 6121), (800, 6133), (806, 6199), (818, 6287),
   (822, 6317), (828, 6359), (834, 6397), (836, 6427), (840, 6473), (845, 6547), (856, 6637),
   (857, 6653), (858, 6659), (866, 6709), (879, 6829), (894, 6961), (900, 6997), (901, 7001),
   (920, 7207), (926, 7243), (931, 7307), (945, 7459), (946, 7477), (966, 7603), (968, 7621),
   (970, 7643), (988, 7817), (990, 7829), (997, 7883), (999, 7907), (1000, 7919), (1008, 8009),
   (1013, 8059), (1026, 8171), (1028, 8191), (1037, 8269), (1040, 8291), (1046, 8353), (1062,
   8521), (1063, 8527), (1066, 8543), (1067, 8563), (1076, 8641), (1088, 8731), (1100, 8831),
   (1112, 8941), (1115, 8969), (1118, 9001), (1122, 9029), (1124, 9043), (1128, 9091), (1139,
   9187), (1140, 9199), (1144, 9227), (1158, 9349), (1164, 9413), (1170, 9439), (1172, 9463),
   (1180, 9533), (1187, 9619), (1198, 9719), (1204, 9767), (1208, 9791), (1216, 9857), (1227,
   9949), (1240, 10099), (1247, 10159), (1254, 10223), (1286, 10513), (1296, 10627), (1310,
   10739), (1330, 10949), (1349, 11131), (1361, 11257), (1366, 11299), (1368, 11317), (1374,
   11383), (1375, 11393), (1377, 11411), (1384, 11483), (1385, 11489), (1392, 11551), (1394,
   11587), (1397, 11617), (1425, 11897), (1446, 12073), (1452, 12119), (1454, 12149), (1458,
   12197), (1462, 12239), (1472, 12323), (1475, 12347), (1477, 12377), (1484, 12433), (1489,
   12479), (1490, 12487), (1496, 12527), (1510, 12641), (1512, 12653), (1524, 12781), (1530,
   12829), (1540, 12923), (1542, 12953), (1554, 13043), (1557, 13093), (1562, 13127), (1564,
   13151), (1570, 13187), (1593, 13441), (1606, 13577), (1617, 13687), (1618, 13691), (1620,
   13697), (1633, 13807), (1640, 13879), (1648, 13933), (1652, 13999), (1654, 14011), (1656,
   14033), (1660, 14081), (1664, 14143), (1666, 14153), (1670, 14197), (1678, 14303), (1704,
   14549), (1711, 14621), (1719, 14683), (1738, 14831), (1742, 14869), (1744, 14887), (1746,
   14897), (1752, 14957), (1770, 15149), (1776, 15217), (1783, 15271), (1796, 15373), (1810,
   15497), (1812, 15527), (1815, 15559), (1822, 15629), (1837, 15749), (1840, 15773), (1846,
   15817), (1848, 15859), (1864, 16007), (1868, 16063), (1872, 16087), (1880, 16183), (1883,
   16193), (1889, 16253), (1891, 16273)], [(1902, 16417), (1908, 16453), (1920, 16603), (1923,
   16631), (1942, 16829), (1947, 16883), (1950, 16903), (1966, 17041), (1974, 17123), (1986,
   17257), (1988, 17293), (1995, 17351), (1998, 17383), (2022, 17581), (2023, 17597), (2028,
   17657), (2040, 17783), (2042, 17791), (2050, 17891), (2052, 17909), (2060, 17971), (2069,
   18049), (2072, 18077), (2073, 18089), (2080, 18143), (2082, 18169), (2096, 18289), (2106,
   18379), (2107, 18397), (2112, 18439), (2124, 18541), (2134, 18691), (2142, 18773), (2144,
   18793), (2148, 18859), (2166, 19073), (2169, 19087), (2171, 19139), (2183, 19249), (2192,
   19373), (2196, 19391), (2209, 19471), (2214, 19507), (2220, 19571), (2233, 19727), (2240,
   19793), (2244, 19841), (2252, 19919), (2265, 20023), (2268, 20051), (2282, 20173), (2284,
   20183), (2290, 20261), (2298, 20347), (2304, 20393), (2313, 20483), (2319, 20549), (2334,
   20731), (2338, 20753), (2344, 20809), (2348, 20879), (2352, 20903), (2363, 21013), (2367,
   21031), (2368, 21059), (2376, 21143), (2388, 21247), (2400, 21383), (2408, 21481), (2412,
   21499), (2418, 21557), (2434, 21683), (2441, 21757), (2448, 21821), (2450, 21841), (2458,
   21929), (2467, 22027), (2471, 22051), (2490, 22229), (2492, 22259), (2498, 22291), (2520,
   22543), (2557, 22907), (2565, 23003), (2568, 23021), (2572, 23041), (2574, 23057), (2582,
   23131), (2602, 23333), (2604, 23357), (2608, 23417), (2616, 23537), (2632, 23663), (2637,
   23689), (2643, 23761), (2646, 23789), (2647, 23801), (2656, 23879), (2675, 24049), (2708,
   24391), (2716, 24473), (2730, 24659), (2740, 24767), (2742, 24793), (2744, 24809), (2768,
   25073), (2774, 25127), (2798, 25367), (2817, 25583), (2834, 25741), (2844, 25847), (2846,
   25867), (2848, 25889), (2897, 26371), (2900, 26399), (2924, 26681), (2926, 26687), (2936,
   26737), (2942, 26821), (2944, 26839), (2962, 27011), (2968, 27067), (2976, 27143), (2989,
   27299), (3002, 27479), (3033, 27791), (3036, 27803), (3042, 27851), (3044, 27893), (3074,
   28201), (3076, 28219), (3144, 28871), (3147, 28909), (3160, 29059), (3192, 29387), (3216,
   29633), (3242, 29947), (3300, 30559), (3305, 30643), (3376, 31321), (3404, 31649), (3449,
   32143), (3476, 32381)], [(3536, 32987), (3636, 33961), (3720, 34847), (3751, 35171), (3780,
   35509), (3829, 36037), (3837, 36131), (3900, 36781), (3936, 37139), (3968, 37493), (3997,
   37783), (4005, 37871), (4016, 37993), (4020, 38047), (4069, 38629), (4075, 38677), (4108,
   39019), (4122, 39157), (4190, 39857), (4200, 39971), (4212, 40099), (4213, 40111), (4226,
   40237), (4245, 40493), (4252, 40559), (4268, 40763), (4272, 40813), (4400, 42073), (4424,
   42323), (4440, 42457), (4452, 42571), (4468, 42727), (4476, 42797), (4590, 44101), (4616,
   44381), (4678, 45053), (4680, 45077), (4824, 46681), (4837, 46817), (4866, 47149), (4876,
   47293), (4883, 47353), (4896, 47501), (4900, 47527), (4981, 48413), (4986, 48479), (5022,
   48823), (5032, 48953), (5034, 48989), (5040, 49033)], [(5060, 49211), (5120, 49853), (5148,
   50129), (5158, 50261), (5200, 50753), (5208, 50849), (5280, 51593), (5284, 51631), (5334,
   52177), (5336, 52183), (5343, 52259), (5367, 52561), (5404, 52963), (5409, 53003), (5424,
   53161), (5452, 53479), (5502, 54011), (5596, 55057), (5601, 55109), (5608, 55207), (5610,
   55217), (5624, 55373), (5631, 55469), (5654, 55711), (5668, 55837), (5684, 56003), (5728,
   56489), (5736, 56543), (5740, 56599), (5796, 57149), (5808, 57269), (5888, 58151), (5916,
   58427), (5920, 58453), (5936, 58679), (6016, 59497), (6024, 59611), (6211, 61723), (6262,
   62323), (6319, 62987), (6351, 63377), (6373, 63589), (6389, 63709), (6392, 63737), (6492,
   64969)]]

set_option maxRecDepth 32768 in
private lemma chkB0 : checkBuckets 0 0 bChunk0 = some 6542 := by
  decide +kernel

set_option maxRecDepth 32768 in
private def bChunk1 : List (List (ℕ × ℕ)) :=
  [[(6552, 65599), (6612, 66293), (6648, 66701), (6668, 66923), (6680, 67049), (6684, 67079),
   (6817, 68543), (6930, 69929), (7687, 78283), (7697, 78437), (7789, 79493), (7920, 80923),
   (7938, 81083), (7970, 81463)], [(8025, 82039), (8034, 82171), (8208, 84199), (8262, 84793),
   (8630, 89087), (8767, 90547), (8892, 92051), (9036, 93559), (9064, 93941), (9272, 96259)],
   [(9655, 100769), (9791, 102229), (9872, 103237), (10000, 104729), (10805, 114193), (10841,
   114643)], [(11040, 116953), (11080, 117413)]]

set_option maxRecDepth 32768 in
private lemma chkB1 : checkBuckets 4 6542 bChunk1 = some 12251 := by
  decide +kernel

set_option maxRecDepth 32768 in
private def bChunk2 : List (List (ℕ × ℕ)) :=
  [[(12261, 131221), (12528, 134353)], [(14061, 152429), (14360, 156019)], [], [(17226, 190763),
   (17520, 194267)]]

set_option maxRecDepth 32768 in
private lemma chkB2 : checkBuckets 8 12251 bChunk2 = some 17704 := by
  decide +kernel

private def allBuckets : List (List (ℕ × ℕ)) :=
  bChunk0 ++ (bChunk1 ++ (bChunk2))

private lemma allBuckets_ok : checkBuckets 0 0 allBuckets = some 17704 := by
  dsimp [allBuckets]
  rw [checkBuckets_append 0 _ bChunk0 _ _ chkB0]
  rw [show 0 + bChunk0.length = 4 from rfl]
  rw [checkBuckets_append 4 _ bChunk1 _ _ chkB1]
  rw [show 4 + bChunk1.length = 8 from rfl]
  exact chkB2

private lemma allBuckets_len : allBuckets.length = 12 := by decide +kernel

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
  0x10000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000000000000000000200000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000008000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000010000000000000000000000000000000000010000000000000000000000000000000800000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000010000000000000000000000000000000000000000000402000000000000040000000400010000000000000000000000000000000020000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000020000000000000000000000000000000011001000010000000010000000000000010000000000000010000000000000000000000001200020000080000000800000000000004000000000000800000000000000000000000000000000000000000000010100000000000000000001000110000001000000000000000000010010000000000000110100000000001000100040000081000502100000000000000000000000400000000000100000010002100000000080000081400000000000110000000000000000010100000000004010000001000000000000001000010500400000000420000000000000000000110008100400000020010000000000000000000000000000000000014000000000000001000000400000000000000000000000000010100010010001000001000000000000000000000000000000011000102000040030010040000000000000000400100000000820000000000011002020000001000000010000000010000000000000002020000000000010000000800000010000000000000000000010000000000000000000000001000000000000001000000200000000001000000100000000000000000210000000000000040000010000010000000100090000000000000000140000001412000000040020010104000141005000001200000000000150040002000040000041000001500400101000000008000100c8210001011400004051202000000001000004140000880405020400041101001001018801110440008201040414001200101102001042001100800a400011404010010c01000503201014050010c00000481400404000484000090010400a09011100014120004094001000810400010544000080810000004045115101020016004002000004142400500410014001061029004450400002000000250302c1420020000400004001004000000040810008010110400810141040011801144900100100100cc000412014002101a050000540000600084100003040008004070021141044004141c00004825ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe

set_option maxRecDepth 32768 in
private lemma known_verified : indexMask allBuckets.flatten = known := by decide +kernel

private lemma at_index {j : ℕ} (h : known.testBit j = true) :
    primeAt j = Nat.nth Nat.Prime (j - 1) := by
  rw [← known_verified] at h
  obtain ⟨v, hv⟩ := indexMask_sound j allBuckets.flatten h
  exact checkBuckets_sound allBuckets 0 0 17704
    (by rw [allBuckets_len]) (Nat.count_zero _) allBuckets_ok (j, v) hv

private def witnessData (q : ℕ) : ℕ :=
  if q < 1 then
    0x3f509ba0f9d03e803e703de03e503b208b903ca03b108ec03a307ce1aa116b003590358036f0860038507ae079b03360317033206af02de02ff02e202f902dc02c702c202c1067c02bd02a8029502900591028602a10654027d100c0273025202510572055f0b5402330230022d020c01eb01e8047301d001bf01c20427044c0efd07360761092c017f05ae01a30172034d01a0015b0164018d031601370136014f0134012d014602bd01260297010c00e300e200e703de010301e600d1020800b702d000bf00a40000014e0095008200910126007f007c00e100c60117004a00000046003f00360039000000230022001700160000000a0005000100010000
  else
    if q < 2 then
      0x8d9089414df1450088713aa08a113a8087b14261e6d130c087908761e1108642a591f221f5912d82a3508561e0708020819080c081507f8083b07c407cb109c1095076e07e712480783124625b7113007631082075b074c10750750263f23680717071e072d06ea06f7068e06b706800fe506d00feb0fb00fa50676065106700ef5064606610ec40d7915ea0ea70dd00639061c0615061a05c505b605c305d205d105d8057505a60ce90572056914d61375055e0561055605510caa05450c900bd90bba131313020bad05320c4b0b6c0b01051012e5051e0b510aee04df04d804a3047804cb0434045b1164042b042615e10416040d04100a4d0404093b1458
    else
      0xad636ed0ab818cf0ab418e5434a18af18f818f518760a5716600a730a6015ff166c0a531616184315e80a050a0809fd0a0c0989098209a3099a09a70948223f091e2fe50922093f0928090f21b609091530152108c014f70890

private def witness (n : ℕ) : ℕ :=
  (witnessData (n / 128) >>> (16 * (n % 128))) % (2 ^ 16)

open OMA.S_oeis_a248366

private def exceptional : Finset ℕ := {5, 10, 15, 27}

private def upper (n : ℕ) := n ^ 2

private lemma certifiedGap (n m : ℕ) (h : known.testBit m = true)
    (h' : known.testBit (m + n) = true) :
    primeAt (m + n) - primeAt m = prime (m + n) - prime m := by
  rw [at_index h, at_index h']
  rfl

private def hit (n m : ℕ) : Bool :=
  known.testBit m && known.testBit (m + n) &&
    decide (primeAt (m + n) - primeAt m ∣ m + n)

private def miss (n m : ℕ) : Bool :=
  known.testBit m && known.testBit (m + n) &&
    decide (¬ primeAt (m + n) - primeAt m ∣ m + n)

private def valid (n : ℕ) : Bool :=
  if n ∈ exceptional then (List.range' 1 (upper n)).all (miss n)
  else Nat.blt 0 (witness n) && Nat.ble (witness n) (upper n) && hit n (witness n)

set_option maxRecDepth 32768 in
private theorem verified : (List.range' 1 300).all valid = true := by decide +kernel

theorem gapBound (n : ℕ) (hl : 0 < n) (hu : n ≤ 300) :
    (∃ m : ℕ, 0 < m ∧ m ≤ n ^ 2 ∧ prime (m + n) - prime m ∣ m + n) ↔
      n ∉ exceptional := by
  have hmem : n ∈ List.range' 1 300 :=
    List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩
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

theorem OMA.solution : OMA.R_oeis_a248366_R1_H2_R1.H1 := GapCert.gapBound
