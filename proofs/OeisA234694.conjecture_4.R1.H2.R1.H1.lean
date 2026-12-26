import OMAReductions.R_OeisA234694_conjecture_4_R1_H2_R1
import Mathlib

-- Step OeisA234694.conjecture_4.R1.H2.R1.H1: hypothesis H1 of reduction OeisA234694.conjecture_4.R1.H2.R1
-- Credit: @mattdax

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Adapted from @kent234535's proof of oeis-a237614.R1.H1.
-- The prime list, sieve bound, checkpoints and query certificates are regenerated below.
-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357804
-- Adapt the prime-index check from the proof of A259731. It certifies
-- 265 one-based indices using the prime bit and the count strictly below it.
-- The same table also supplies both primes asserted in each conclusion.
namespace PrimeDifferences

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
  decide (2 ≤ n) && isPrimeTinyAux n 2 17

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 257) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 17 := by nlinarith
  exact isPrimeTinyAux_sound n 2 17 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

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
    exact isPrimeTiny_complete n hb 2 17 (by decide) h

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]

private lemma smallPrimes_complete :
    (List.range 258).all (fun p => !isPrimeTiny p || smallPrimes.contains p) = true := by decide +kernel

private lemma smallPrimes_ok :
    smallPrimes.all (fun p => isPrimeTiny p && decide (2 ≤ p) && decide (p ≤ 257)) = true := by decide +kernel

private lemma smallPrimes_spec {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 2 ≤ p ∧ p ≤ 257 := by
  have h := List.all_eq_true.mp smallPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isPrimeTiny_sound h.2 h.1.1, h.1.2, h.2⟩

private lemma mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 257) : p ∈ smallPrimes := by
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
    match Nat.ble 16641 step with
    | true => m
    | false => makePeriodAux t (Nat.mul 2 step) (doubleStep step m)

private lemma makePeriodAux_sound {p : ℕ} :
    ∀ t step m, p ∣ step → (∀ j, m.testBit j = true → p ∣ j) →
      ∀ j, (makePeriodAux t step m).testBit j = true → p ∣ j
  | 0, _, m, _, hm, j, hj => hm j hj
  | t + 1, step, m, hs, hm, j, hj => by
    dsimp [makePeriodAux] at hj
    cases hble : Nat.ble 16641 step
    · rw [hble] at hj
      dsimp only at hj
      exact makePeriodAux_sound t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2)
        (doubleStep_sound hs hm) j hj
    · rw [hble] at hj
      dsimp only at hj
      exact hm j hj

private lemma makePeriodAux_covers {p : ℕ} :
    ∀ t step m, p ∣ step → 16641 ≤ 2 ^ t * step →
      (∀ j < step, p ∣ j → m.testBit j = true) →
      ∀ j < 16641, p ∣ j → (makePeriodAux t step m).testBit j = true
  | 0, step, m, _, hpow, hm, j, hj, hdiv => by
    have hlt : j < step := by simp at hpow; omega
    exact hm j hlt hdiv
  | t + 1, step, m, hs, hpow, hm, j, hj, hdiv => by
    dsimp [makePeriodAux]
    cases hble : Nat.ble 16641 step
    · dsimp only
      have hpow' : 16641 ≤ 2 ^ t * (2 * step) := by
        rw [pow_succ'] at hpow; linarith
      exact makePeriodAux_covers t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2) hpow'
        (doubleStep_covers hs hm) j hj hdiv
    · dsimp only
      have hle : 16641 ≤ step := Nat.ble_eq.mp hble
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
    ∀ j < 16641, p ∣ j → (makePeriodMask p).testBit j = true := by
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
    have hq_le : i.minFac ≤ 257 := by nlinarith [hq_pr.two_le]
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

private lemma segInvHi_testBit {B i : ℕ} (hBlo : 16384 ≤ B) (hBhi : B + 16384 ≤ 66049) (hi : i < 16384) :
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
    have hq_le : (B + i).minFac ≤ 257 := by nlinarith [hq_pr.two_le]
    have hq_mem : (B + i).minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : ((B + i).minFac, makePeriodMask (B + i).minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨(B + i).minFac, hq_mem, rfl⟩
    have hdvd_rem : (B + i).minFac ∣ B % (B + i).minFac + i := by
      have hdm := Nat.div_add_mod B (B + i).minFac
      have hsub : (B + i).minFac * (B / (B + i).minFac) + (B % (B + i).minFac + i) = B + i := by omega
      have hd1 : (B + i).minFac ∣ (B + i).minFac * (B / (B + i).minFac) := dvd_mul_right _ _
      exact (Nat.dvd_add_right hd1).mp (hsub.symm ▸ hq_dvd)
    have hlt_rem : B % (B + i).minFac + i < 16641 := by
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

private lemma segInv_spec {b : ℕ} (hb : b < 4) :
    segInv b < 2 ^ 16384 ∧ ∀ i < 16384, (segInv b).testBit i = true ↔ (16384 * b + i).Prime := by
  dsimp [segInv]
  cases b with
  | zero => exact ⟨segInvZero_lt, fun i hi => by simpa using segInvZero_testBit hi⟩
  | succ k =>
    have hne : ((k + 1 : ℕ) == 0) = false := rfl
    rw [hne, if_neg Bool.false_ne_true]
    have hlo : 16384 ≤ 16384 * (k + 1) := Nat.le_mul_of_pos_right 16384 (Nat.succ_pos k)
    have hhi : 16384 * (k + 1) + 16384 ≤ 66049 := by omega
    exact ⟨segInvHi_lt _, fun i hi => segInvHi_testBit hlo hhi hi⟩

-- Lookup by a one-based index. Only the entries in the certified mask are used.
-- The table consists of blocks of 128 base-2^16 digits.
private def primeAtData (q : ℕ) : ℕ :=
  if q < 23 then
    if q < 11 then
      if q < 5 then
        if q < 2 then
          if q < 1 then
            0x2a5000000000000028d0000000000000000026b00000000025f025902570000024b0241000000000233022d02230000020b00000000000001f3000001e701df000001cf01cd000001c101bb01b701b101af01a5000000000191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b00070005000000020000
          else
            0x4d504cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a10000000000000000000000000000035f00000000035500000000000000000000032b00000000031303050301000002f500000000000002dd000002cf
        else
          if q < 3 then
            0
          else
            if q < 4 then
              0
            else
              0x1223000000000000000011f50000000011d711d10000000011ab0000000011a1119b000000001181116f0000116300000000000000000000112d112700000000000010fd000000000000000010c10000000010af000000000000000010910000000000000000000000000000103f103d0000000010250000101f0000000000000ffb000000000fd90000000000000000000000000fa70fa30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if q < 8 then
          if q < 6 then
            0x169700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015bb00000000000000000000000000000000000000000000155f00000000154100000000000000000000151f000000000000000014e700000000000014bd000014b10000000000000000147500000000146b00000000144500000000142f14210000000013f913f3000013eb0000000000000000000000000000139d00000000000000000000137b0000000000000000000000001349000000001337132d00000000000013070000000000000000000012bf000012b512b300000000128f
          else
            if q < 7 then
              0x1763000000000000000000000000000000000000000000000000000000000000
            else
              0
        else
          if q < 9 then
            0
          else
            if q < 10 then
              0
            else
              0
    else
      if q < 17 then
        if q < 14 then
          if q < 12 then
            0
          else
            if q < 13 then
              0
            else
              0
        else
          if q < 15 then
            0
          else
            if q < 16 then
              0
            else
              0
      else
        if q < 20 then
          if q < 18 then
            0
          else
            if q < 19 then
              0
            else
              0
        else
          if q < 21 then
            0
          else
            if q < 22 then
              0
            else
              0
  else
    if q < 35 then
      if q < 29 then
        if q < 26 then
          if q < 24 then
            0
          else
            if q < 25 then
              0
            else
              0
        else
          if q < 27 then
            0
          else
            if q < 28 then
              0
            else
              0x87bb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000866300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008461000000008441000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if q < 32 then
          if q < 30 then
            0x8a3500008a19000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089230000000000008909000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 31 then
              0x9185000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f4b000000000000000000000000000000000000000000000000000000008ebd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d8500000000000000000000
            else
              0x97b70000000000000000000000000000000000000000974300000000000000000000000000000000000096fb000000000000000000000000000000000000000000000000963d00000000000000000000000095e900000000000000000000000000000000000000000000000000000000955d000000000000000000000000000000000000000094e70000000000000000000000000000000000000000000000000000000000000000940900000000000093e50000000000000000000000000000000000000000000000000000931f0000000000000000000092e70000000000000000000000000000000000000000000000000000000000000000
        else
          if q < 33 then
            0x9c6700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a9d0000000000009a7500009a5700000000000000000000000000000000000000000000000000000000000000000000999b000000000000000000009949000000000000993b00009929000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097d9
          else
            if q < 34 then
              0xa2830000000000000000000000000000a22fa22900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a09d00000000000000000000000000000000000000000000a00d000000000000000000000000000000000000000000000000000000000000000000009f6d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e17000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0xa72d00000000000000000000000000000000a6df00000000a6cd00000000000000000000000000000000000000000000a64b000000000000000000000000000000000000000000000000000000000000000000000000000000000000a58b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a44d00000000000000000000a40f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2af00000000000000000000
    else
      if q < 41 then
        if q < 38 then
          if q < 36 then
            0xac9300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab73000000000000ab190000ab0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9eb000000000000000000000000000000000000a985000000000000000000000000000000000000a8e500000000000000000000a89700000000000000000000000000000000000000000000000000000000a7e30000000000000000000000000000000000000000a76b00000000
          else
            if q < 37 then
              0xb15b000000000000000000000000000000000000000000000000000000000000000000000000b087000000000000000000000000000000000000000000000000affd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae8fae8b0000000000000000ae5900000000000000000000ae130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0xb7a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5fd00000000000000000000000000000000b5990000000000000000b56f000000000000000000000000000000000000b4e50000b4dd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b38700000000000000000000b32d000000000000b309000000000000000000000000000000000000000000000000
        else
          if q < 39 then
            0xbd6700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc5d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb2d00000000000000000000000000000000000000000000000000000000000000000000ba65000000000000000000000000000000000000ba0d000000000000b9e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b89300000000000000000000000000000000
          else
            if q < 40 then
              0xc28900000000000000000000c24d0000000000000000000000000000c1ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfd5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000beb7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0xc839000000000000000000000000c7fd000000000000000000000000000000000000c7750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4b70000000000000000000000000000000000000000000000000000c41f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if q < 44 then
          if q < 42 then
            0xcc9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cabb00000000000000000000000000000000000000000000ca4b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if q < 43 then
              0xd1bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d06f00000000000000000000000000000000000000000000cfef000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0xd591000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if q < 45 then
            0
          else
            if q < 46 then
              0xded1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0xe7530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def primeAt (n : ℕ) : ℕ :=
  (primeAtData (n / 128) >>> (16 * (n % 128))) % (2 ^ 16)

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
    (hb : b < 4) (hinv_eq : inv = segInv b)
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
      b + bs.length ≤ 4 →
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
  [[(1, 2), (3, 5), (4, 7), (5, 11), (6, 13), (7, 17), (8, 19), (9, 23), (10, 29), (11, 31),
   (12, 37), (13, 41), (14, 43), (15, 47), (16, 53), (17, 59), (18, 61), (19, 67), (20, 71),
   (21, 73), (22, 79), (23, 83), (24, 89), (25, 97), (26, 101), (27, 103), (28, 107), (29, 109),
   (30, 113), (31, 127), (32, 131), (33, 137), (34, 139), (35, 149), (36, 151), (37, 157), (38,
   163), (39, 167), (40, 173), (41, 179), (42, 181), (43, 191), (44, 193), (45, 197), (46, 199),
   (47, 211), (48, 223), (49, 227), (50, 229), (51, 233), (52, 239), (53, 241), (54, 251), (55,
   257), (56, 263), (57, 269), (58, 271), (59, 277), (60, 281), (61, 283), (62, 293), (63, 307),
   (64, 311), (65, 313), (66, 317), (67, 331), (68, 337), (69, 347), (70, 349), (71, 353), (72,
   359), (73, 367), (74, 373), (75, 379), (76, 383), (77, 389), (78, 397), (79, 401), (82, 421),
   (83, 431), (84, 433), (85, 439), (86, 443), (87, 449), (89, 461), (90, 463), (92, 479), (93,
   487), (95, 499), (99, 523), (101, 547), (102, 557), (103, 563), (106, 577), (107, 587), (109,
   599), (110, 601), (111, 607), (114, 619), (119, 653), (123, 677), (128, 719), (130, 733),
   (134, 757), (136, 769), (137, 773), (138, 787), (141, 811), (147, 853), (150, 863), (158,
   929), (202, 1231), (203, 1237), (552, 4003), (553, 4007), (560, 4057), (563, 4091), (567,
   4127), (569, 4133), (572, 4157), (573, 4159), (581, 4241), (586, 4271), (589, 4289), (594,
   4349), (598, 4391), (599, 4397), (605, 4451), (607, 4463), (608, 4481), (611, 4507), (612,
   4513), (615, 4523), (618, 4561), (619, 4567), (622, 4597), (627, 4643), (640, 4751), (643,
   4787), (644, 4789), (646, 4799), (652, 4871), (656, 4909), (657, 4919), (660, 4937), (667,
   4987), (673, 5021), (681, 5099), (683, 5107), (684, 5113), (687, 5153), (688, 5167), (691,
   5189), (694, 5227), (697, 5237), (702, 5297), (704, 5309), (708, 5351), (713, 5407), (719,
   5441), (722, 5471), (734, 5563), (759, 5783), (783, 5987)], [], [(3626, 33857), (3629,
   33889), (3676, 34403), (3711, 34747), (3739, 35081), (3743, 35107), (3766, 35353), (3768,
   35381), (3845, 36229), (3874, 36541), (3889, 36683), (3946, 37253), (3984, 37607), (3990,
   37663), (4004, 37861), (4008, 37897), (4025, 38119), (4036, 38237), (4051, 38377), (4058,
   38461), (4071, 38651), (4081, 38723), (4092, 38839), (4096, 38873), (4128, 39209), (4130,
   39227), (4134, 39241), (4140, 39323), (4158, 39511), (4160, 39541), (4164, 39581), (4208,
   40039), (4242, 40471), (4272, 40813), (4290, 40973), (4302, 41117), (4341, 41513), (4342,
   41519), (4350, 41603), (4357, 41647), (4392, 41999), (4398, 42061), (4430, 42379), (4452,
   42571), (4464, 42701), (4467, 42719), (4476, 42797), (4482, 42859), (4493, 42979), (4508,
   43159), (4514, 43237), (4524, 43397), (4534, 43499), (4562, 43789), (4564, 43801), (4568,
   43891), (4598, 44179), (4633, 44563), (4639, 44633), (4644, 44683), (4645, 44687), (4678,
   45053), (4691, 45191), (4710, 45403), (4748, 45833), (4752, 45869), (4758, 45959), (4788,
   46301), (4790, 46309), (4800, 46447), (4805, 46489), (4814, 46589), (4852, 47017), (4872,
   47251), (4906, 47591), (4910, 47629), (4920, 47717), (4938, 47917), (4964, 48221), (4988,
   48487), (5022, 48823), (5047, 49109)], [(5100, 49663), (5108, 49741), (5114, 49801), (5154,
   50207), (5168, 50359), (5190, 50593), (5228, 51061), (5238, 51197), (5245, 51257), (5298,
   51787), (5310, 51899), (5352, 52369), (5408, 52999), (5430, 53231), (5442, 53359), (5472,
   53693), (5564, 54673), (5784, 57041), (5988, 59219)]]

set_option maxRecDepth 32768 in
private lemma chkB0 : checkBuckets 0 0 bChunk0 = some 6542 := by
  decide +kernel

private def allBuckets : List (List (ℕ × ℕ)) :=
  bChunk0

private lemma allBuckets_ok : checkBuckets 0 0 allBuckets = some 6542 := by
  exact chkB0

private lemma allBuckets_len : allBuckets.length = 4 := by decide +kernel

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
  0x1000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000100000000000000000000001000000040040000100000000000001000000000040040000000000002040100000000040000100040000000004101000000000000080000040000000100000100000040001004400000001000010000000004021005000000041100000000040000800400000003082000000004000000114000000401004100020041009001000004000000041000000002040600000000040040001000000040000000100000000001140001045000000011002008004080010020001100041000000000400000000000002000400000020000000000000000001400000880000008000000010000000000024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000008000004004821142499a020813105900084c99a0c42420328903000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000404827450884ece8b6fcfffffffffffffffffffa

set_option maxRecDepth 32768 in
private lemma known_verified : indexMask allBuckets.flatten = known := by decide +kernel

private lemma at_index {j : ℕ} (h : known.testBit j = true) :
    primeAt j = Nat.nth Nat.Prime (j - 1) := by
  rw [← known_verified] at h
  obtain ⟨v, hv⟩ := indexMask_sound j allBuckets.flatten h
  exact checkBuckets_sound allBuckets 0 0 6542
    (by rw [allBuckets_len]) (Nat.count_zero _) allBuckets_ok (j, v) hv

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

-- Each row stores t = n - k (8 bits) and the one-based indices of the
-- desired primes m - 1 and prime(m) - m (13 bits each). The checks do
-- not assume that any index or any entry of this data is accurate.
private def dataRowBlock (i : ℕ) : ℕ :=
  cond (Nat.blt i 512)
    (cond (Nat.blt i 256)
      (cond (Nat.blt i 128)
        (cond (Nat.blt i 64)
          (0x73f88cc35cfe2330e74f88e465d7023d2073f88cc3dd3e2391a74f88e46dcb82300172e08c00dcb82300474f88e475d362371a72e08c015cb82300673f88cc45cfe2331272e08c01dcb82300875c08f48dd362371e72e08c025d6c23c24798893505cfe2331473f88cc55cb82300a72e08c02dfce2636a7cb095d5dcfe233167f88991adcb82300c73f88cc5ded42524e72e08c035cb82300e7910928fdcfe2331872e08c03dd6c23c2874d88dc85d362372275c08f4a5cb82301073f88cc65d3e239247e2097d95cfe2331a72e08c045cb82301274d88dc8dcfe2331c73f88cc75d7023d2c72e08c04dcfe2331e74d88dc95c5a2290171688a40dc5a229047cb095d75c542280171508a00dc5422804)
          (0x74f88e415d362370174d88dc0dd362370474f88e41dd3e2390874d88dc15d362370674f88e425e4424a2e74d88dc1dd362370875b08f045d3e2390a74d88dc25f202564675c08f44de6224d3275b08f04dd362370a74d88dc2dd6c23c1474f88e435d3e2390e7828914a5d362370c74f88e43dd6c23c1674d88dc35d362370e75b08f05dd3e2391074d88dc3dd7023d187828914add6c23c1874f88e445cfe2330173f88cc0dcfe2330475c08f46620a2869673f88cc15cfe2330675c08f46dd3e2391473f88cc1dcfe2330874d88dc4dd6c23c1c73f88cc25d362371474d88dc55d6c23c1e74f88e45dcfe2330a73f88cc2dd36237167910928ddd3e2391874d88dc5dcfe2330c81109a9bde4424a38))
        (cond (Nat.blt i 192)
          (0x791092875e0a24514782891455e4424a1e7dc89750e1ec28482798893485e0a2451683809cd9df7225d4478289145e05826b5c7c80958e5f202563a7e989812de0a2451879109287de6224d247c80958ede4424a207b50948c5ed425232782891465fce26352791092885e0a2451a78289146de6224d2681609ad7de0a2451c782891475f202563e7e2097d2dd7023d0175c08f40dd6c23c0175b08f00dd6c23c0475c08f415d7023d0675b08f015d6c23c0675c08f41dd7023d0875b08f01dd6c23c0875c08f425f202564075b08f025e0a245207988934add7023d0a75c08f42dd6c23c0a75b08f02de0a245227f3898d65d7023d0c7910928a5d3e2390174f88e40dd3e2390475b08f035d6c23c0e)
          (0x81609ad35f7225d367b509487de4424a0a79109282ded4252207cb095cadf2c2572c798893445e4424a0c7b5094885ed425222791092835e4424a0e79889344de0a2450178289140de0a2450479889345600026748782891415e0a245067cb095cbde6224d1678289141de0a24508791092845e4424a12782891425fe2264487f3898d1de6224d1879109284de0a2450a78289142de4424a14791092855f2c25732798893465e0a2450c7cb095ccde4424a16782891435e0a2450e79109285de6224d1c78289143dfce2634a7dc8974fde4424a1881609ad5de0a245107c80958d5fa6260467b50948aded42522c782891445e0a245127b50948b5e4424a1a79109286df202563678289144de4424a1c)))
      (cond (Nat.blt i 384)
        (cond (Nat.blt i 320)
          (0x7c8095865f2c2571c7b509483df202561a7c809586df2c2571e7dc8974a5ed4252107c8095875f8825f2e87b0a11adf202561e7b5094845ed4252127f3898cde0e0273527dc8974adf7225d2c7b509484dfce263387dc8974b5ed4252147b509485619c280667c809587dfa6260347cb095c85ed4252167f88990f608826e4c7b509485de6224d0179889340de6224d047e2097cc5ed425218798893415e6224d067e2097cce05826b4879889341de6224d087b5094865f2025624798893425ed42521a7b509486df2c257267c8095895e4424a0179109280de4424a0481109a925ed42521e791092815e4424a067c809589dfe22644279109281de4424a087cb095ca5f2025628791092825f8825f38)
          (0x7cb095c25fa6260207c809581df20256087dc897465f2c2570a7c8095825f7225d1a7dc89746dfce2632881109a8d5f202560a7c809582e0002672e7cb095c35f2c2570e7e2097c7df202560c7cb095c3df8825f207c8095835f202560e7e9898095f2c257107c809583df8825f228670a0175fa6260267cb095c45f20256107e989809df7225d208db0a6e2608826e407c8095845ed4252017b509480ded4252047cb095c56000267327b5094815ed425206800099ccdf20256147b509481ded4252087cb095c5df7225d247b5094825f20256167e98980adf2c257187c809585ded42520a7b509482dfa62602e8670a018df20256187cb095c65ed42520c7dc89749df2c2571a7b5094835ed42520e))
        (cond (Nat.blt i 448)
          (0x7f3898c5e04426a247dc897415f7225d067e2097c2dfce263187dc89741df7225d087e9898045f8825f0c7dc89742604426a267e2097c35f8825f0e7e989804df7225d0a7dc89742dfa6260147e9898055fce2631c7f3898c75f7225d0c83809ccedfa6260167dc897435f7225d0e7e2097c45f8825f127dc89743e000267227f889907dfa6260187e2097c4df7225d1081109a8adf8825f147e2097c5608826e347dc897445f7225d129128ab24df8825f167e989806e2e6290727dc89744dfa62601c7e9898075f7225d147dc897455f8825f1881109a8bdf2c257017cb095c0df2c257047f3898c8dfce263247cb095c15f20256017c809580df20256047cb095c1df2c257087c8095815f2025606)
          (0x7f889900dfe226404800099c261ea283467f8899015fce263017f3898c0dfce263047f889901dfe2264087f3898c15fce263067f88990260002670c7f3898c1dfce26308800099c35fe22640a7f3898c2605826b1a800099c3e0e02732e81109a865fce2630a7f3898c2e000267107f8899035fe22640e82209b88dfce2630c7f889903dfa6260017e989800dfa62600482209b895fe2264107e9898015fa6260068670a0116000267147e989801dfa62600882209b89e05826b207e9898026000267167f3898c45fce26312800099c5df8825f017e2097c0df8825f047f3898c4e000267187e2097c15f8825f067f3898c562e6290667e2097c1df8825f08800099c65f7225d017dc89740df7225d04))))
    (cond (Nat.blt i 768)
      (cond (Nat.blt i 640)
        (cond (Nat.blt i 576)
          (0x87a8a0ce61ea2833a8670a00c608826e0c83809cc662e62905282209b83608826e0e83809cc6e05826b0181609ac0e05826b0483809cc762f82915681609ac1604426a0181109a80e04426a0481609ac1e05826b0881109a81604426a0681609ac2620a2864081109a81e04426a0882209b84e05826b0a81109a82608826e1482209b8560e02732087a8a0cfe04426a0a81109a82e08826e1681609ac3605826b0e82209b85e04426a0c81609ac3e4a62b08881109a83604426a0e8ea0a85b605826b1081109a83e0e0273248db0a6d9e58a2be9e81609ac4604426a1083809cc9600026701800099c0e0002670481109a84604426a12800099c160002670681609ac5608826e1e800099c1dfe226401)
          (0x87a8a0cae1ea2832c83809cc160e02730687a8a0cb61ea2832e83809cc1e0e0273088670a00962e62904683809cc264322a96a8a70a30fe19c2802687b0a10be0e02730a83809cc2e2e6290488828a18c620a2863290c8aa5ae0e02730c8828a18ce43e2ab6e83809cc360e02730e8670a00a619c2802a83809cc3e1ec2843287a8a0cc61ea2833287b0a10ce0e02731087a8a0cce5182b6868670a00ae19c2802c83809cc460e0273128670a00b619c2802e8828a18de08826e0182209b80e08826e048a70a31160e02731482209b81608826e068a70a311e31a2945482209b81e08826e0887a8a0cde29c28c4882209b8261ec284388828a18ee1ea283389128ab1de08826e0a82209b82e19c28030))
        (cond (Nat.blt i 704)
          (0x8670a004e2e6290388be0a44ee19c280148670a00562f82913c8b98a40e629c28c308828a188619c2801687b0a107e29c28c328670a005e1ec284208a70a30ce1ea283208b98a40f619c2801887b0a10861ec2842287a8a0c861ea2832297a0b123636c29b4c8670a00662e62903e9298ac1b619c2801a8670a006e1ec2842487a8a0c8e19c2801c8670a00766942cf9e87b0a109619c2801e87a8a0c9620a286288b98a40fe1ec284269230abdb61ea2832687b0a109e20a2862a87a8a0c9e29c28c3a9230abdbe1ec284288670a007e1ea283288a70a30ee19c2802087b0a10a61ec2842a87a8a0ca61ea2832a8670a008619c280228b98a410e4322a9668c68a51260e02730183809cc0e0e027304)
          (0x87a8a0c2e29c28c228db0a6cf61ec2840c9298ac17e1ea2830c87b0a10361ec2840e87a8a0c361ea2830e87b0a103e20a2861287a8a0c3e8fa2f7ca90f8aad561ec284108828a184e19c280018670a000e19c2800487b0a10461ec284128670a001619c280068a70a309e20a286168670a001e19c2800887a8a0c4e1ec284148670a00261ea2831487a8a0c5620a286188a70a30a619c2800a8670a002e1ea2831687b0a105e5e82c48687a8a0c5e19c2800c8c68a50e61ec284188670a003619c2800e8b98a40d620a2861c8670a003e29c28c2e87b0a106620a2861e87a8a0c6619c2801087b0a106e1ea2831a87a8a0c6e1ec2841c8670a004619c2801287a8a0c761ec2841e8db0a6d1e1ea2831e)))
      (cond (Nat.blt i 896)
        (cond (Nat.blt i 832)
          (0x9128ab11e2e62901c8a70a304629c28c129330acd5e2e62901e90f8aad1e3a82a1368a70a304e31a2942490c8aa51629c28c148a70a30564a62b0548c68a50964cc2b35a8be0a448629c28c168b98a407e31a294268a70a305e2e6290208c68a509e36c29b329628af9b629c28c188b98a40862e6290228ea0a84ee4cc2b35c9128ab13636c29b348a70a306620a286018828a180e20a286048a70a306e2e6290248828a181620a286068a70a307636c29b368828a181e1ec2840187b0a100e1ea2830187a8a0c0e1ea2830487b0a10161ec2840687a8a0c161ea2830687b0a101e1ec2840887a8a0c1e1ea2830887b0a102620a2860c87a8a0c2629c28c208828a18361ec2840a87b0a102e1ea2830a)
          (0x8b98a40262f82910c8ea0a849e4322a9388be0a44362e62900a8b98a402e36c29b208be0a443e31a294148c68a50562e62900c8db0a6c862f8291108b98a40362e62900e9460ad94e4322a93c8b98a403e2f8291129230abd1648c2af468db0a6c8e2e6290108be0a444e29c28c018a70a300e29c28c048b98a40462e6290128a70a301629c28c0690f8aacfe2f8291168a70a301e29c28c088be0a445e2e6290148a70a302643e2ab4290c8aa4fe2f8291189950b25ee29c28c0a8a70a302e4cc2b3528b98a405e36c29b2a8be0a446629c28c0c9298ac13e2e6290188a70a303629c28c0e8c68a507e2f82911c8a70a303e31a294208b98a40662f82911e8db0a6cb629c28c108b98a406e31a29422))
        (cond (Nat.blt i 960)
          (0x8db0a6c3636c29b0e97a0b11763a82a1188db0a6c3e43e2ab2ea9b0c3f2e59c2c05690c8aa4ae36c29b108ea0a84665182b64690c8aa4b63a82a11a8db0a6c4636c29b1290f8aacbe3a82a11c8ea0a847648c2af3a8db0a6c4e3a82a11e9670b016631a294018c68a500e31a294049460ad92643e2ab308c68a501631a2940690f8aacc643e2ab328c68a501e31a294088ea0a847e4322a9308c68a502636c29b1890c8aa4c64322a93290f8aacd62f8291018be0a440e2f8291048db0a6c6676e2de8a8be0a44162f8291068db0a6c6e43e2ab368be0a441e2e6290018b98a400e2e6290048be0a442636c29b1e8b98a40162e6290068ea0a84962f82910a8b98a401e2e62900890c8aa4de3a82a126)
          (0x9128ab08e44a2ac249670b01363a82a10c90c8aa4864322a9228ea0a84363a82a10e9b20b49ae52c2b9408ea0a843e44a2ac2690f8aac9636c29b018db0a6c0e36c29b049460ad8fe43e2ab268db0a6c1636c29b068ea0a84463a82a1128db0a6c1e36c29b089128ab0a64322a9268db0a6c2676e2de8090c8aa49e3a82a1148ea0a845636c29b0a8db0a6c2e4322a9289128ab0ae3a82a1169460ad90e36c29b0c8ea0a845e4322a92a))))

private def dataRow (i : ℕ) : ℕ :=
  (dataRowBlock i >>> (34 * (i % 64))) % 17179869184

private def certPrime (j p : ℕ) : Bool :=
  known.testBit j && Nat.beq (primeAt j) p

private lemma certPrime_sound {j p : ℕ} (h : certPrime j p = true) : Nat.Prime p := by
  simp only [certPrime, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [← Nat.eq_of_beq_eq_true h2, at_index h1]
  exact Nat.prime_nth_prime _

private def pairOK (n k a b : ℕ) : Bool :=
  let m := k + primeAt (n - k)
  decide (0 < k ∧ k < n) && known.testBit (n - k) && known.testBit m &&
    certPrime a (m - 1) && certPrime b (primeAt m - m)

private lemma pairOK_sound {n k a b : ℕ} (h : pairOK n k a b = true) :
    0 < k ∧ k < n ∧
    let m := k + Nat.nth Nat.Prime (n - k - 1)
    Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) - m) := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, hu⟩, ht⟩, hm⟩, ha⟩, hb⟩ := h
  refine ⟨hl, hu, ?_⟩
  rw [← at_index ht]
  exact ⟨certPrime_sound ha, by rw [← at_index hm]; exact certPrime_sound hb⟩

private def row (i : ℕ) : Bool :=
  let n := 4001 + i
  let w := dataRow i
  decide (1000 ≤ i) || pairOK n (n - w % 256) ((w >>> 8) % 8192) (w >>> 21)

private theorem verify_6_0 : checkTree row 6 0 = true :=
  by decide +kernel
private theorem verify_6_64 : checkTree row 6 64 = true :=
  by decide +kernel
private theorem verify_6_128 : checkTree row 6 128 = true :=
  by decide +kernel
private theorem verify_6_192 : checkTree row 6 192 = true :=
  by decide +kernel
private theorem verify_6_256 : checkTree row 6 256 = true :=
  by decide +kernel
private theorem verify_6_320 : checkTree row 6 320 = true :=
  by decide +kernel
private theorem verify_6_384 : checkTree row 6 384 = true :=
  by decide +kernel
private theorem verify_6_448 : checkTree row 6 448 = true :=
  by decide +kernel
private theorem verify_6_512 : checkTree row 6 512 = true :=
  by decide +kernel
private theorem verify_6_576 : checkTree row 6 576 = true :=
  by decide +kernel
private theorem verify_6_640 : checkTree row 6 640 = true :=
  by decide +kernel
private theorem verify_6_704 : checkTree row 6 704 = true :=
  by decide +kernel
private theorem verify_6_768 : checkTree row 6 768 = true :=
  by decide +kernel
private theorem verify_6_832 : checkTree row 6 832 = true :=
  by decide +kernel
private theorem verify_6_896 : checkTree row 6 896 = true :=
  by decide +kernel
private theorem verify_6_960 : checkTree row 6 960 = true :=
  by decide +kernel
private theorem verify_7_0 : checkTree row 7 0 = true :=
  checkTree_merge row 6 0 verify_6_0 verify_6_64
private theorem verify_7_128 : checkTree row 7 128 = true :=
  checkTree_merge row 6 128 verify_6_128 verify_6_192
private theorem verify_7_256 : checkTree row 7 256 = true :=
  checkTree_merge row 6 256 verify_6_256 verify_6_320
private theorem verify_7_384 : checkTree row 7 384 = true :=
  checkTree_merge row 6 384 verify_6_384 verify_6_448
private theorem verify_7_512 : checkTree row 7 512 = true :=
  checkTree_merge row 6 512 verify_6_512 verify_6_576
private theorem verify_7_640 : checkTree row 7 640 = true :=
  checkTree_merge row 6 640 verify_6_640 verify_6_704
private theorem verify_7_768 : checkTree row 7 768 = true :=
  checkTree_merge row 6 768 verify_6_768 verify_6_832
private theorem verify_7_896 : checkTree row 7 896 = true :=
  checkTree_merge row 6 896 verify_6_896 verify_6_960
private theorem verify_8_0 : checkTree row 8 0 = true :=
  checkTree_merge row 7 0 verify_7_0 verify_7_128
private theorem verify_8_256 : checkTree row 8 256 = true :=
  checkTree_merge row 7 256 verify_7_256 verify_7_384
private theorem verify_8_512 : checkTree row 8 512 = true :=
  checkTree_merge row 7 512 verify_7_512 verify_7_640
private theorem verify_8_768 : checkTree row 8 768 = true :=
  checkTree_merge row 7 768 verify_7_768 verify_7_896
private theorem verify_9_0 : checkTree row 9 0 = true :=
  checkTree_merge row 8 0 verify_8_0 verify_8_256
private theorem verify_9_512 : checkTree row 9 512 = true :=
  checkTree_merge row 8 512 verify_8_512 verify_8_768
private theorem verify_10_0 : checkTree row 10 0 = true :=
  checkTree_merge row 9 0 verify_9_0 verify_9_512


private theorem interval (n : ℕ) (hl : 4000 < n) (hu : n ≤ 5000) :
    ∃ k, 0 < k ∧ k < n ∧
    let m := k + Nat.nth Nat.Prime (n - k - 1)
    Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) - m) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 4001 ≤ n by omega)
  have h := checkTree_sound row 10 0 verify_10_0 i (Nat.zero_le _) (by omega)
  simp only [row, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with he | hp
  · omega
  · exact ⟨_, pairOK_sound hp⟩

end PrimeDifferences

theorem OMA.solution : OMA.R_OeisA234694_conjecture_4_R1_H2_R1.H1 := by
  intro n hl hu
  exact PrimeDifferences.interval n hl hu
