import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R1_H2_R1
import Mathlib

-- Step OeisA237578.conjecture_3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA237578.conjecture_3.R1.H2.R1.H2.R1
-- Credit: @mattdax

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
-- Adapted from @kent234535's proof of oeis-a237614.R1.H1.
-- The prime list, sieve bound, checkpoints and query certificates are regenerated below.
-- Credit: @kent234535
-- Adapt the segmented count proof to check primality of each count.
-- The 1000 pairs below have k ≤ 86, kn ≤ 1723182.
-- A popcount through the inclusive position kn yields π(kn), which is
-- checked for primality by trial division up to the square root.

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
  decide (2 ≤ n) && isPrimeTinyAux n 2 37

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 1318) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 37 := by nlinarith
  exact isPrimeTinyAux_sound n 2 37 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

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
    exact isPrimeTiny_complete n hb 2 37 (by decide) h

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
   631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
   751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
   877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
   1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303,
   1307]

private lemma smallPrimes_complete :
    (List.range 1319).all (fun p => !isPrimeTiny p || smallPrimes.contains p) = true := by decide +kernel

private lemma smallPrimes_ok :
    smallPrimes.all (fun p => isPrimeTiny p && decide (2 ≤ p) && decide (p ≤ 1318)) = true := by decide +kernel

private lemma smallPrimes_spec {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime ∧ 2 ≤ p ∧ p ≤ 1318 := by
  have h := List.all_eq_true.mp smallPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isPrimeTiny_sound h.2 h.1.1, h.1.2, h.2⟩

private lemma mem_smallPrimes {p : ℕ} (hp : p.Prime) (hle : p ≤ 1318) : p ∈ smallPrimes := by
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
    match Nat.ble 17702 step with
    | true => m
    | false => makePeriodAux t (Nat.mul 2 step) (doubleStep step m)

private lemma makePeriodAux_sound {p : ℕ} :
    ∀ t step m, p ∣ step → (∀ j, m.testBit j = true → p ∣ j) →
      ∀ j, (makePeriodAux t step m).testBit j = true → p ∣ j
  | 0, _, m, _, hm, j, hj => hm j hj
  | t + 1, step, m, hs, hm, j, hj => by
    dsimp [makePeriodAux] at hj
    cases hble : Nat.ble 17702 step
    · rw [hble] at hj
      dsimp only at hj
      exact makePeriodAux_sound t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2)
        (doubleStep_sound hs hm) j hj
    · rw [hble] at hj
      dsimp only at hj
      exact hm j hj

private lemma makePeriodAux_covers {p : ℕ} :
    ∀ t step m, p ∣ step → 17702 ≤ 2 ^ t * step →
      (∀ j < step, p ∣ j → m.testBit j = true) →
      ∀ j < 17702, p ∣ j → (makePeriodAux t step m).testBit j = true
  | 0, step, m, _, hpow, hm, j, hj, hdiv => by
    have hlt : j < step := by simp at hpow; omega
    exact hm j hlt hdiv
  | t + 1, step, m, hs, hpow, hm, j, hj, hdiv => by
    dsimp [makePeriodAux]
    cases hble : Nat.ble 17702 step
    · dsimp only
      have hpow' : 17702 ≤ 2 ^ t * (2 * step) := by
        rw [pow_succ'] at hpow; linarith
      exact makePeriodAux_covers t (2 * step) (doubleStep step m) (dvd_mul_of_dvd_right hs 2) hpow'
        (doubleStep_covers hs hm) j hj hdiv
    · dsimp only
      have hle : 17702 ≤ step := Nat.ble_eq.mp hble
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
    ∀ j < 17702, p ∣ j → (makePeriodMask p).testBit j = true := by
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
    have hq_le : i.minFac ≤ 1318 := by nlinarith [hq_pr.two_le]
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

private lemma segInvHi_testBit {B i : ℕ} (hBlo : 16384 ≤ B) (hBhi : B + 16384 ≤ 1737124) (hi : i < 16384) :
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
    have hq_le : (B + i).minFac ≤ 1318 := by nlinarith [hq_pr.two_le]
    have hq_mem : (B + i).minFac ∈ smallPrimes := mem_smallPrimes hq_pr hq_le
    have hpm_mem : ((B + i).minFac, makePeriodMask (B + i).minFac) ∈ periodMasks :=
      List.mem_map.mpr ⟨(B + i).minFac, hq_mem, rfl⟩
    have hdvd_rem : (B + i).minFac ∣ B % (B + i).minFac + i := by
      have hdm := Nat.div_add_mod B (B + i).minFac
      have hsub : (B + i).minFac * (B / (B + i).minFac) + (B % (B + i).minFac + i) = B + i := by omega
      have hd1 : (B + i).minFac ∣ (B + i).minFac * (B / (B + i).minFac) := dvd_mul_right _ _
      exact (Nat.dvd_add_right hd1).mp (hsub.symm ▸ hq_dvd)
    have hlt_rem : B % (B + i).minFac + i < 17702 := by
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

private lemma segInv_spec {b : ℕ} (hb : b < 106) :
    segInv b < 2 ^ 16384 ∧ ∀ i < 16384, (segInv b).testBit i = true ↔ (16384 * b + i).Prime := by
  dsimp [segInv]
  cases b with
  | zero => exact ⟨segInvZero_lt, fun i hi => by simpa using segInvZero_testBit hi⟩
  | succ k =>
    have hne : ((k + 1 : ℕ) == 0) = false := rfl
    rw [hne, if_neg Bool.false_ne_true]
    have hlo : 16384 ≤ 16384 * (k + 1) := Nat.le_mul_of_pos_right 16384 (Nat.succ_pos k)
    have hhi : 16384 * (k + 1) + 16384 ≤ 1737124 := by omega
    exact ⟨segInvHi_lt _, fun i hi => segInvHi_testBit hlo hhi hi⟩

private def countPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && isPrimeTinyAux n 2 361

private lemma countPrime_sound {n : ℕ} (hn : n ≤ 130000) (h : countPrime n = true) : n.Prime := by
  dsimp [countPrime] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 361 := by nlinarith
  exact isPrimeTinyAux_sound n 2 361 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

private def goodPair (p : ℕ × ℕ) : Prop :=
  0 < p.2 ∧ (p.2 - 3) ^ 2 < 9 * p.1 ∧ (Nat.primeCounting (p.2 * p.1)).Prime

private def checkQueryList (inv cnt base : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (n, k) :: rest =>
    let m := k * n
    let off := m - base
    let pc := cnt + swarPop (inv &&& ((1 <<< (off + 1)) - 1))
    Nat.blt 0 k && Nat.blt ((k - 3) ^ 2) (9 * n) &&
    Nat.ble base m && Nat.blt m (base + 16384) &&
    Nat.ble pc 130000 && countPrime pc && checkQueryList inv cnt base rest

private lemma checkQueryList_sound {b inv cnt : ℕ}
    (hb : b < 106) (hinv_eq : inv = segInv b)
    (hcnt : Nat.count Nat.Prime (16384 * b) = cnt) :
    ∀ qs : List (ℕ × ℕ), checkQueryList inv cnt (16384 * b) qs = true →
      ∀ p ∈ qs, goodPair p
  | [], _, _, hp => by simp at hp
  | (n, k) :: rest, hchk, p, hp => by
    dsimp [checkQueryList] at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hk, hbd⟩, hlo⟩, hhi⟩, hmax⟩, htest⟩, hrest⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · rcases segInv_spec hb with ⟨hlt, hspec⟩
      rw [← hinv_eq] at hlt hspec
      have hpop := popBits_mask_eq hlt hspec (show k * n - 16384 * b + 1 ≤ 16384 by omega)
      have hpc : Nat.primeCounting (k * n) =
          cnt + swarPop (inv &&& ((1 <<< (k * n - 16384 * b + 1)) - 1)) := by
        rw [Nat.primeCounting, Nat.primeCounting',
          show k * n + 1 = 16384 * b + (k * n - 16384 * b + 1) by omega,
          count_prime_add, hcnt, hpop]
      refine ⟨hk, hbd, ?_⟩
      change (Nat.primeCounting (k * n)).Prime
      rw [hpc]
      exact countPrime_sound hmax htest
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
      b + bs.length ≤ 106 →
      Nat.count Nat.Prime (16384 * b) = cnt →
      checkBuckets b cnt bs = some out →
      ∀ p ∈ bs.flatten, goodPair p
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

private def bChunk0 : List (List (ℕ × ℕ)) :=
  [[], [(20047, 1), (20048, 1), (20049, 1), (20050, 1), (20063, 1), (20064, 1), (20065, 1),
   (20066, 1), (20067, 1), (20068, 1), (20069, 1), (20070, 1), (20107, 1), (20108, 1), (20109,
   1), (20110, 1), (20111, 1), (20112, 1), (20161, 1), (20162, 1), (20163, 1), (20164, 1),
   (20165, 1), (20166, 1), (20167, 1), (20168, 1), (20169, 1), (20170, 1), (20171, 1), (20172,
   1), (20231, 1), (20232, 1), (20297, 1), (20298, 1), (20299, 1), (20300, 1), (20301, 1),
   (20302, 1), (20303, 1), (20304, 1), (20305, 1), (20306, 1), (20307, 1), (20308, 1), (20309,
   1), (20310, 1), (20311, 1), (20312, 1), (20313, 1), (20314, 1), (20315, 1), (20316, 1),
   (20317, 1), (20318, 1), (20319, 1), (20320, 1), (20321, 1), (20322, 1), (20341, 1), (20342,
   1), (20343, 1), (20344, 1), (20345, 1), (20346, 1), (20441, 1), (20442, 1), (20477, 1),
   (20478, 1), (20719, 1), (20720, 1), (20721, 1), (20722, 1), (20723, 1), (20724, 1), (20725,
   1), (20726, 1), (20727, 1), (20728, 1), (20729, 1), (20730, 1), (20759, 1), (20760, 1),
   (20761, 1), (20762, 1), (20763, 1), (20764, 1), (20765, 1), (20766, 1), (20767, 1), (20768,
   1), (20769, 1), (20770, 1), (20773, 1), (20774, 1), (20775, 1), (20776, 1), (20777, 1),
   (20778, 1), (20779, 1), (20780, 1), (20781, 1), (20782, 1), (20783, 1), (20784, 1), (20785,
   1), (20786, 1), (20787, 1), (20788, 1), (20873, 1), (20874, 1), (20875, 1), (20876, 1),
   (20877, 1), (20878, 1), (20899, 1), (20900, 1), (20901, 1), (20902, 1), (20959, 1), (20960,
   1), (20961, 1), (20962, 1)], [(20076, 2), (20082, 2), (20083, 2), (20084, 2), (20139, 2),
   (20140, 2), (20141, 2), (20145, 2), (20146, 2), (20147, 2), (20148, 2), (20149, 2), (20150,
   2), (20151, 2), (20152, 2), (20153, 2), (20154, 2), (20155, 2), (20156, 2), (20157, 2),
   (20158, 2), (20159, 2), (20160, 2), (20230, 2), (20233, 2), (20234, 2), (20235, 2), (20242,
   2), (20243, 2), (20289, 2), (20290, 2), (20291, 2), (20347, 2), (20348, 2), (20401, 2),
   (20402, 2), (20403, 2), (20404, 2), (20405, 2), (20406, 2), (20410, 2), (20411, 2), (20449,
   2), (20450, 2), (20451, 2), (20481, 2), (20482, 2), (20483, 2), (20484, 2), (20485, 2),
   (20486, 2), (20526, 2), (20527, 2), (20528, 2), (20676, 2), (20677, 2), (20678, 2), (20734,
   2), (20735, 2), (20736, 2), (20737, 2), (20738, 2), (20739, 2), (20746, 2), (20747, 2),
   (20748, 2), (20749, 2), (20750, 2), (20751, 2), (20752, 2), (20753, 2), (20799, 2), (20800,
   2), (20801, 2), (20824, 2), (20825, 2), (20860, 2), (20861, 2), (20862, 2), (20863, 2),
   (20864, 2), (20922, 2), (20923, 2), (20924, 2), (20992, 2), (20993, 2), (20994, 2), (20995,
   2), (20996, 2), (20997, 2), (20998, 2), (20999, 2)], [(20034, 3), (20051, 3), (20052, 3),
   (20053, 3), (20075, 3), (20077, 3), (20078, 3), (20079, 3), (20080, 3), (20081, 3), (20115,
   3), (20116, 3), (20117, 3), (20125, 3), (20126, 3), (20127, 3), (20173, 3), (20216, 3),
   (20244, 3), (20274, 3), (20275, 3), (20276, 3), (20277, 3), (20278, 3), (20279, 3), (20280,
   3), (20281, 3), (20282, 3), (20283, 3), (20284, 3), (20285, 3), (20286, 3), (20292, 3),
   (20293, 3), (20294, 3), (20295, 3), (20351, 3), (20352, 3), (20412, 3), (20413, 3), (20414,
   3), (20415, 3), (20416, 3), (20417, 3), (20453, 3), (20454, 3), (20537, 3), (20543, 3),
   (20551, 3), (20552, 3), (20575, 3), (20576, 3), (20607, 3), (20608, 3), (20609, 3), (20610,
   3), (20611, 3), (20612, 3), (20624, 3), (20625, 3), (20626, 3), (20660, 3), (20714, 3),
   (20758, 3), (20808, 3), (20809, 3), (20810, 3), (20811, 3), (20812, 3), (20813, 3), (20814,
   3), (20815, 3), (20816, 3), (20817, 3), (20818, 3), (20819, 3), (20823, 3), (20836, 3),
   (20837, 3), (20838, 3), (20839, 3), (20840, 3), (20841, 3), (20842, 3), (20843, 3), (20844,
   3), (20921, 3), (20931, 3), (20932, 3), (20933, 3), (20974, 3), (20975, 3)], [(20018, 4),
   (20019, 4), (20086, 4), (20119, 4), (20120, 4), (20121, 4), (20122, 4), (20123, 4), (20124,
   4), (20128, 4), (20185, 4), (20186, 4), (20196, 4), (20197, 4), (20254, 4), (20261, 4),
   (20270, 4), (20427, 4), (20428, 4), (20429, 4), (20430, 4), (20431, 4)], [(20480, 4), (20494,
   4), (20495, 4), (20496, 4), (20497, 4), (20498, 4), (20499, 4), (20500, 4), (20591, 4),
   (20592, 4), (20593, 4), (20616, 4), (20617, 4), (20638, 4), (20639, 4), (20665, 4), (20666,
   4), (20667, 4), (20668, 4), (20669, 4), (20670, 4), (20671, 4), (20672, 4), (20673, 4),
   (20674, 4), (20691, 4), (20692, 4), (20693, 4), (20694, 4), (20695, 4), (20700, 4), (20701,
   4), (20702, 4), (20805, 4), (20905, 4), (20925, 4), (20935, 4), (20936, 4), (20937, 4),
   (20938, 4), (20939, 4), (20940, 4), (20965, 4), (20966, 4), (20967, 4)], [(20026, 5), (20027,
   5), (20028, 5), (20029, 5), (20030, 5), (20056, 5), (20057, 5), (20058, 5), (20072, 5),
   (20092, 5), (20093, 5), (20097, 5), (20098, 5), (20211, 5), (20212, 5), (20217, 5), (20326,
   5), (20327, 5), (20328, 5), (20349, 5), (20362, 5), (20363, 5), (20364, 5), (20365, 5),
   (20366, 5), (20425, 5), (20426, 5), (20446, 5), (20472, 5), (20473, 5), (20493, 5), (20507,
   5), (20531, 5), (20532, 5), (20533, 5), (20536, 5), (20538, 5), (20539, 5), (20540, 5),
   (20560, 5), (20561, 5), (20562, 5), (20613, 5), (20614, 5), (20615, 5), (20647, 5), (20680,
   5), (20681, 5), (20796, 5), (20833, 5), (20834, 5)], [(20017, 6), (20031, 6), (20032, 6),
   (20038, 6), (20104, 6), (20105, 6), (20106, 6), (20137, 6), (20181, 6), (20182, 6), (20183,
   6), (20184, 6), (20187, 6), (20213, 6), (20228, 6), (20255, 6), (20263, 6), (20269, 6),
   (20356, 6), (20357, 6), (20359, 6), (20360, 6), (20361, 6), (20369, 6), (20379, 6), (20423,
   6), (20424, 6), (20475, 6), (20476, 6), (20534, 6), (20564, 6), (20565, 6), (20566, 6),
   (20570, 6), (20571, 6), (20604, 6), (20605, 6), (20632, 6), (20633, 6), (20687, 6), (20744,
   6), (20745, 6), (20771, 6), (20772, 6), (20798, 6), (20830, 6), (20918, 6), (20934, 6),
   (20942, 6), (20943, 6), (20971, 6), (20972, 6), (20973, 6), (20976, 6), (20977, 6), (20988,
   6)], [(20043, 7), (20044, 7), (20045, 7), (20059, 7), (20133, 7), (20134, 7), (20194, 7),
   (20236, 7), (20252, 7), (20262, 7), (20264, 7), (20386, 7), (20387, 7), (20400, 7), (20420,
   7), (20421, 7), (20437, 7), (20487, 7), (20510, 7), (20517, 7), (20518, 7), (20547, 7),
   (20559, 7), (20563, 7), (20567, 7), (20641, 7), (20642, 7), (20675, 7), (20696, 7), (20697,
   7), (20705, 7), (20711, 7), (20807, 7), (20845, 7), (20846, 7), (20847, 7), (20865, 7),
   (20882, 7), (20883, 7), (20884, 7), (20904, 7), (20906, 7), (20958, 7), (21000, 7)], [(20021,
   8), (20046, 8), (20061, 8), (20062, 8), (20101, 8), (20142, 8), (20205, 8), (20221, 8),
   (20239, 8), (20240, 8), (20248, 8), (20249, 8), (20370, 8), (20371, 8), (20383, 8), (20384,
   8), (20385, 8), (20388, 8), (20397, 8), (20432, 8), (20433, 8)], [(20502, 8), (20524, 8),
   (20525, 8), (20585, 8), (20603, 8), (20621, 8), (20622, 8), (20623, 8), (20636, 8), (20648,
   8), (20649, 8), (20650, 8), (20684, 8), (20710, 8), (20712, 8), (20856, 8), (20890, 8),
   (20891, 8), (20892, 8), (20893, 8), (20917, 8), (20919, 8), (20920, 8), (20950, 8), (20951,
   8), (20956, 8), (20957, 8), (20969, 8), (20985, 8), (20987, 8)], [(20036, 9), (20054, 9),
   (20102, 9), (20103, 9), (20202, 9), (20203, 9), (20204, 9), (20210, 9), (20215, 9), (20253,
   9), (20367, 9), (20398, 9), (20457, 9), (20501, 9), (20659, 9), (20709, 9), (20754, 9),
   (20806, 9), (20855, 9), (20857, 9), (20870, 9), (20871, 9), (20907, 9), (20928, 9), (20930,
   9), (20947, 9)], [(20002, 10), (20003, 10), (20074, 10), (20085, 10), (20099, 10), (20100,
   10), (20174, 10), (20176, 10), (20180, 10), (20195, 10), (20201, 10), (20229, 10), (20241,
   10), (20260, 10), (20268, 10), (20334, 10), (20407, 10), (20408, 10), (20409, 10), (20447,
   10), (20448, 10), (20461, 10), (20522, 10), (20556, 10), (20557, 10), (20558, 10), (20568,
   10), (20569, 10), (20584, 10), (20595, 10), (20597, 10), (20598, 10), (20629, 10), (20656,
   10), (20657, 10), (20658, 10), (20664, 10), (20707, 10), (20802, 10), (20803, 10), (20979,
   10), (20980, 10), (20984, 10), (20989, 10), (20990, 10), (20991, 10)], [(20094, 11), (20095,
   11), (20113, 11), (20209, 11), (20219, 11), (20257, 11), (20258, 11), (20259, 11), (20331,
   11), (20332, 11), (20333, 11), (20376, 11), (20377, 11), (20466, 11), (20529, 11), (20542,
   11), (20577, 11), (20596, 11), (20627, 11), (20630, 11), (20643, 11), (20690, 11), (20794,
   11), (20826, 11)], [(20004, 12), (20178, 12), (20353, 12), (20373, 12), (20393, 12), (20395,
   12), (20435, 12), (20436, 12), (20868, 11), (20872, 11), (20949, 11), (20955, 11)], [(20016,
   13), (20025, 13), (20042, 13), (20071, 13), (20136, 13), (20488, 12), (20548, 12), (20590,
   12), (20654, 12), (20662, 12), (20663, 12), (20717, 12), (20731, 12), (20743, 12), (20859,
   12), (20879, 12), (20880, 12), (20881, 12), (20895, 12), (20896, 12), (20944, 12), (20945,
   12), (20952, 12), (20954, 12), (20964, 12)]]

set_option maxRecDepth 8192 in
private lemma chkB0 : checkBuckets 0 0 bChunk0 = some 23000 := by
  decide +kernel

private def bChunk1 : List (List (ℕ × ℕ)) :=
  [[(20175, 13), (20177, 13), (20192, 13), (20214, 13), (20220, 13), (20222, 13), (20226, 13),
   (20245, 13), (20250, 13), (20382, 13), (20422, 13), (20443, 13), (20444, 13), (20469, 13),
   (20516, 13), (20519, 13), (20546, 13), (20573, 13), (20708, 13), (20733, 13), (20793, 13),
   (20866, 13), (20885, 13), (20909, 13), (20948, 13), (20968, 13), (20986, 13)], [(20005, 14),
   (20006, 14), (20009, 14), (20035, 14), (20087, 14), (20118, 14), (20227, 14), (20266, 14),
   (20267, 14), (20323, 14), (20474, 14), (20628, 14), (20652, 14), (20682, 14), (20732, 14),
   (20740, 14), (20822, 14), (20831, 14), (20913, 14), (20929, 14)], [(20007, 15), (20091, 15),
   (20132, 15), (20179, 15), (20200, 15), (20208, 15), (20287, 15), (20288, 15), (20340, 15),
   (20390, 15), (20468, 15), (20574, 15), (20582, 15), (20583, 15), (20601, 15), (20606, 15),
   (20644, 15), (20685, 15)], [(20033, 16), (20143, 16), (20144, 16), (20190, 16), (20247, 16),
   (20272, 16), (20372, 16), (20391, 16), (20756, 15), (20827, 15), (20888, 15), (20914, 15),
   (20927, 15), (20941, 15)], [(20012, 17), (20088, 17), (20223, 17), (20549, 16), (20550, 16),
   (20755, 16), (20757, 16), (20797, 16), (20804, 16), (20820, 16), (20828, 16), (20832, 16),
   (20848, 16), (20867, 16), (20869, 16), (20908, 16)], [(20337, 17), (20394, 17), (20399, 17),
   (20462, 17), (20463, 17), (20471, 17), (20506, 17), (20511, 17), (20512, 17), (20578, 17),
   (20599, 17), (20618, 17), (20645, 17), (20661, 17)], [(20096, 18), (20193, 18), (20206, 18),
   (20336, 18), (20350, 18), (20354, 18), (20439, 18), (20589, 18), (20602, 18), (20653, 18),
   (20821, 18), (20835, 18), (20898, 18), (20903, 18)], [(20008, 19), (20040, 19), (20138, 19),
   (20238, 19), (20329, 19), (20445, 19), (20464, 19), (20479, 19), (20520, 19), (20587, 19),
   (20683, 19), (20686, 19)], [(20392, 20), (20419, 20), (20438, 20), (20458, 20), (20713, 19),
   (20792, 19), (20889, 19), (20911, 19), (20912, 19)], [(20020, 21), (20073, 21), (20089, 21),
   (20090, 21), (20114, 21), (20130, 21), (20251, 21), (20535, 20), (20541, 20), (20572, 20),
   (20581, 20), (20586, 20), (20651, 20), (20688, 20), (20704, 20), (20716, 20), (20852, 20),
   (20853, 20), (20854, 20), (20858, 20)], [(20023, 22), (20055, 22), (20338, 21), (20355, 21),
   (20378, 21), (20380, 21), (20389, 21), (20514, 21), (20600, 21), (20703, 21), (20894, 21)],
   [(20188, 22), (20237, 22), (20335, 22), (20358, 22), (20460, 22), (20509, 22), (20523, 22),
   (20718, 22)], [(20001, 23), (20129, 23), (20246, 23), (20368, 23), (20470, 23), (20588, 23),
   (20646, 23), (20910, 22)], [(20189, 24), (20325, 24), (20381, 24), (20452, 24), (20791, 23),
   (20915, 23)], [(20207, 25), (20490, 24), (20505, 24), (20508, 24), (20544, 24), (20554, 24),
   (20620, 24), (20790, 24)], [(20022, 26), (20396, 25), (20679, 25), (20795, 25)]]

set_option maxRecDepth 8192 in
private lemma chkB1 : checkBuckets 16 23000 bChunk1 = some 43390 := by
  decide +kernel

private def bChunk2 : List (List (ℕ × ℕ)) :=
  [[(20198, 26), (20459, 26), (20555, 26), (20580, 26)], [(20374, 27), (20521, 27), (20926, 26),
   (20946, 26), (20982, 26), (20983, 26)], [(20060, 28), (20131, 28), (20271, 28), (20634, 27),
   (20635, 27), (20953, 27), (20978, 27)], [(20199, 29), (20256, 29), (20324, 29), (20491, 28),
   (20515, 28), (20886, 28)], [(20011, 30), (20339, 29), (20530, 29), (20640, 29)], [(20418,
   30), (20553, 30), (20594, 30)], [(20273, 31), (20467, 31)], [(20135, 32), (20191, 32),
   (20224, 32), (20655, 31), (20916, 31)], [(20579, 32), (20619, 32), (20829, 32), (20963, 32)],
   [(20039, 34), (20375, 33), (20440, 33), (20492, 33), (20789, 33)], [(20296, 34)], [],
   [(20637, 35), (20698, 35), (20741, 35), (20850, 35)], [(20010, 37), (20265, 37), (20503, 36),
   (20689, 36), (20699, 36)], [(20742, 37), (20970, 36)], [(20013, 39), (20024, 39)]]

set_option maxRecDepth 8192 in
private lemma chkB2 : checkBuckets 32 43390 bChunk2 = some 62946 := by
  decide +kernel

private def bChunk3 : List (List (ℕ × ℕ)) :=
  [[(20041, 40), (20455, 39), (20849, 38)], [(20981, 39)], [(20218, 41), (20489, 40)], [(20015,
   42), (20225, 42)], [(20014, 43)], [], [], [], [(20434, 45), (20631, 45)], [(20330, 46)],
   [(20545, 47)], [], [], [(20715, 49)], [(20887, 49)], [(20706, 50)]]

set_option maxRecDepth 8192 in
private lemma chkB3 : checkBuckets 48 62946 bChunk3 = some 82025 := by
  decide +kernel

private def bChunk4 : List (List (ℕ × ℕ)) :=
  [[], [], [], [], [], [(20465, 56)], [], [], [], [], [], [], [], [], [], []]

set_option maxRecDepth 8192 in
private lemma chkB4 : checkBuckets 64 82025 bChunk4 = some 100786 := by
  decide +kernel

private def bChunk5 : List (List (ℕ × ℕ)) :=
  [[], [], [], [(20504, 67)], [], [(20513, 68)], [(20851, 68)], [], [(20897, 69)], [], [], [],
   [], [], [], []]

set_option maxRecDepth 8192 in
private lemma chkB5 : checkBuckets 80 100786 bChunk5 = some 119268 := by
  decide +kernel

private def bChunk6 : List (List (ℕ × ℕ)) :=
  [[(20456, 77)], [], [], [], [], [], [], [], [], [(20037, 86)]]

set_option maxRecDepth 8192 in
private lemma chkB6 : checkBuckets 96 119268 bChunk6 = some 130666 := by
  decide +kernel

private def allBuckets : List (List (ℕ × ℕ)) :=
  bChunk0 ++ (bChunk1 ++ (bChunk2 ++ (bChunk3 ++ (bChunk4 ++ (bChunk5 ++ (bChunk6))))))

private lemma allBuckets_ok : checkBuckets 0 0 allBuckets = some 130666 := by
  dsimp [allBuckets]
  rw [checkBuckets_append 0 _ bChunk0 _ _ chkB0]
  rw [show 0 + bChunk0.length = 16 from rfl]
  rw [checkBuckets_append 16 _ bChunk1 _ _ chkB1]
  rw [show 16 + bChunk1.length = 32 from rfl]
  rw [checkBuckets_append 32 _ bChunk2 _ _ chkB2]
  rw [show 32 + bChunk2.length = 48 from rfl]
  rw [checkBuckets_append 48 _ bChunk3 _ _ chkB3]
  rw [show 48 + bChunk3.length = 64 from rfl]
  rw [checkBuckets_append 64 _ bChunk4 _ _ chkB4]
  rw [show 64 + bChunk4.length = 80 from rfl]
  rw [checkBuckets_append 80 _ bChunk5 _ _ chkB5]
  rw [show 80 + bChunk5.length = 96 from rfl]
  exact chkB6

private lemma allBuckets_len : allBuckets.length = 106 := by decide +kernel

private def allWitnesses : List (ℕ × ℕ) := allBuckets.flatten

set_option maxRecDepth 8192 in
private lemma allN_ok :
    (List.range' 20001 1000).all (fun n => allWitnesses.any (fun p => p.1 == n)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA237578_conjecture_3_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2
  have hmem : n ∈ List.range' 20001 1000 :=
    List.mem_range'.mpr ⟨n - 20001, by omega, by omega⟩
  have hany := List.all_eq_true.mp allN_ok n hmem
  rw [List.any_eq_true] at hany
  rcases hany with ⟨⟨m, k⟩, hmk, hmeq⟩
  have hmn : m = n := by simpa using hmeq
  subst n
  exact ⟨k, checkBuckets_sound allBuckets 0 0 130666
    (by rw [allBuckets_len]) (Nat.count_zero _) allBuckets_ok (m, k) hmk⟩
