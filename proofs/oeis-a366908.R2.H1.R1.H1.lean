import OMAReductions.R_oeis_a366908_R2_H1_R1

/-!
# Proof of `oeis-a366908.R2.H1.R1.H1`

We certify the exact initial segment `a(2), ..., a(585)` of OEIS A366908 using a GMP-bitmask
sieve certificate. At each step `n`, minimality of `m = a(n)` is certified in O(1) GMP
operations via geometric-series divisibility masks `multMask p m = (2^(q*p) - 1) / (2^p - 1)`:
every candidate `k < m` with `gcd(k, n) > 1` is covered by the union of the already-used
bitmask, `(0, 585)`, the multiples of divisors of `a(n - 1)`, and the multiples of `rad(n + 1)`.
Since every prime `q ≤ 300` satisfies `2 * q - 1 ≤ 585`, checking `¬ q ∣ a(2 * q - 1)` on the
certified sequence closes `H1`.
-/

namespace OMA.P_oeis_a366908_R2_H1_R1_H1

open OMA.S_oeis_a366908

private def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

private lemma forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

private def strip (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => strip m k (a / Nat.gcd a m)

private lemma strip_eq_one_imp (m : ℕ) (hm : 0 < m) :
    ∀ k a : ℕ, 0 < a → strip m k a = 1 → a.primeFactors ⊆ m.primeFactors := by
  intro k
  induction k with
  | zero =>
    intro a _ h1
    simp only [strip] at h1
    subst h1
    simp
  | succ k ih =>
    intro a ha h1
    simp only [strip] at h1
    set g := Nat.gcd a m
    have hga : g ∣ a := Nat.gcd_dvd_left a m
    have hgm : g ∣ m := Nat.gcd_dvd_right a m
    have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hga ha
    have ha'0 : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha hga) hg0
    have hsub := ih (a / g) ha'0 h1
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hmul : g * (a / g) = a := Nat.mul_div_cancel' hga
    rw [← hmul] at hp'
    rcases hp'.1.dvd_mul.mp hp'.2.1 with hpg | hpa'
    · exact Nat.mem_primeFactors.mpr ⟨hp'.1, hpg.trans hgm, by omega⟩
    · exact hsub (Nat.mem_primeFactors.mpr ⟨hp'.1, hpa', by omega⟩)

private lemma primeFactors_subset_imp_strip (m : ℕ) (_hm : 0 < m) :
    ∀ k a : ℕ, 0 < a → a ≤ 2 ^ k → a.primeFactors ⊆ m.primeFactors → strip m k a = 1 := by
  intro k
  induction k with
  | zero =>
    intro a ha hle _
    have : a = 1 := by simp at hle; omega
    subst this
    rfl
  | succ k ih =>
    intro a ha hle hsub
    simp only [strip]
    by_cases ha1 : a = 1
    · subst ha1
      have : 1 / Nat.gcd 1 m = 1 := by simp
      rw [this]
      exact ih 1 (by omega) (Nat.one_le_pow k 2 (by omega)) (by simp)
    · set g := Nat.gcd a m
      have hga : g ∣ a := Nat.gcd_dvd_left a m
      have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hga ha
      have ha'0 : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha hga) hg0
      have hp : a.minFac.Prime := Nat.minFac_prime ha1
      have hpa : a.minFac ∣ a := Nat.minFac_dvd a
      have hpm : a.minFac ∣ m :=
        (Nat.mem_primeFactors.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩))).2.1
      have hpg : a.minFac ∣ g := Nat.dvd_gcd hpa hpm
      have hg2 : 2 ≤ g := le_trans hp.two_le (Nat.le_of_dvd hg0 hpg)
      have hdiv_le : a / g ≤ 2 ^ k := by
        have h1 : a / g ≤ a / 2 := Nat.div_le_div_left hg2 (by omega)
        have h2 : a ≤ 2 * 2 ^ k := by simpa [pow_succ'] using hle
        omega
      have hsub' : (a / g).primeFactors ⊆ m.primeFactors := by
        intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        have hdiv : a / g ∣ a := Nat.div_dvd_of_dvd hga
        exact hsub (Nat.mem_primeFactors.mpr ⟨hq'.1, hq'.2.1.trans hdiv, by omega⟩)
      exact ih (a / g) ha'0 hdiv_le hsub'

private lemma strip10_iff {a m : ℕ} (ha0 : 0 < a) (ha : a ≤ 1024) (hm : 0 < m) :
    strip m 10 a = 1 ↔ a.primeFactors ⊆ m.primeFactors :=
  ⟨strip_eq_one_imp m hm 10 a ha0, primeFactors_subset_imp_strip m hm 10 a ha0 (by norm_num; exact ha)⟩

private lemma testBit_one_shl (x m : ℕ) : (1 <<< x).testBit m = decide (x = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma testBit_add_pow_two_lt (a n i : ℕ) (hi : i < n) :
    (a + (1 <<< n)).testBit i = a.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
  have hpow : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
    have : n = i + (1 + (n - i - 1)) := by omega
    conv_lhs => rw [this]
    rw [pow_add, pow_add, pow_one]
  rw [hpow, Nat.add_mul_div_left _ _ (by positivity), Nat.and_comm 1, Nat.and_comm 1,
    Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]

private lemma testBit_mask_lt (m k : ℕ) (hk : k < m) : ((1 <<< m) - 1).testBit k = true := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have h2 : 1 ≤ 2 ^ (m - k) := Nat.one_le_pow (m - k) 2 (by omega)
  have hmul : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
  have hdecomp : 2 ^ m - 1 = (2 ^ k - 1) + 2 ^ k * (2 ^ (m - k) - 1) := by
    rw [hmul]
    zify [h1, h2, show 1 ≤ 2 ^ k * 2 ^ (m - k) from Nat.mul_pos h1 h2]
    ring
  rw [hdecomp, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have heven : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
    have : m - k = 1 + (m - k - 1) := by omega
    conv_lhs => rw [this]
    rw [pow_add, pow_one]
  rw [heven, Nat.and_comm 1, Nat.and_one_is_mod]
  have hpos : 1 ≤ 2 ^ (m - k - 1) := Nat.one_le_pow _ 2 (by omega)
  have hmod : (2 * 2 ^ (m - k - 1) - 1) % 2 = 1 := by omega
  rw [hmod]
  rfl

private def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: xs => maskOf xs ||| (1 <<< x)

private lemma testBit_maskOf (l : List ℕ) (m : ℕ) : (maskOf l).testBit m = true ↔ m ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons x xs ih =>
    simp only [maskOf, Nat.testBit_lor, testBit_one_shl, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons, ih]
    tauto

-- Exact geometric-series divisibility bitmask: bit k = 1 iff p ∣ k (for k < q * p).
private def geomMask (p q : ℕ) : ℕ :=
  ((1 <<< (q * p)) - 1) / ((1 <<< p) - 1)

private lemma geomMask_succ (p q : ℕ) (hp : 0 < p) :
    geomMask p (q + 1) = geomMask p q + (1 <<< (q * p)) := by
  unfold geomMask
  have hd : 0 < (1 <<< p) - 1 := by
    rw [Nat.shiftLeft_eq, one_mul]
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    omega
  have h1 : (1 <<< ((q + 1) * p)) - 1 =
      ((1 <<< (q * p)) - 1) + (1 <<< (q * p)) * ((1 <<< p) - 1) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have hpow1 : 1 ≤ 2 ^ (q * p) := Nat.one_le_pow _ 2 (by omega)
    have hpow2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ 2 (by omega)
    have hmul : 2 ^ ((q + 1) * p) = 2 ^ (q * p) * 2 ^ p := by
      rw [Nat.add_mul, one_mul, pow_add]
    rw [hmul]
    zify [hpow1, hpow2, show 1 ≤ 2 ^ (q * p) * 2 ^ p from Nat.mul_pos hpow1 hpow2]
    ring
  rw [h1, Nat.add_mul_div_right _ _ hd]

private lemma geomMask_lt (p q : ℕ) (hp : 0 < p) : geomMask p q < 1 <<< (q * p) := by
  induction q with
  | zero =>
    unfold geomMask
    simp
  | succ q ih =>
    rw [geomMask_succ p q hp]
    simp only [Nat.shiftLeft_eq, one_mul] at ih ⊢
    have hpow : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    have hmul : 2 ^ ((q + 1) * p) = 2 ^ (q * p) * 2 ^ p := by
      rw [Nat.add_mul, one_mul, pow_add]
    rw [hmul]
    nlinarith

private lemma testBit_geomMask (p q k : ℕ) (hp : 0 < p) :
    (geomMask p q).testBit k = true ↔ p ∣ k ∧ k < q * p := by
  induction q with
  | zero =>
    unfold geomMask
    simp
  | succ q ih =>
    rw [geomMask_succ p q hp]
    have hlt := geomMask_lt p q hp
    have hor : geomMask p q + (1 <<< (q * p)) = geomMask p q ||| (1 <<< (q * p)) := by
      have hdiv : geomMask p q / 2 ^ (q * p) = 0 := by
        apply Nat.div_eq_of_lt
        simpa [Nat.shiftLeft_eq] using hlt
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_lor, testBit_one_shl]
      by_cases hi : i < q * p
      · have hb : (decide (q * p = i)) = false := by simp; omega
        rw [hb, Bool.or_false]
        exact testBit_add_pow_two_lt (geomMask p q) (q * p) i hi
      · have hzero : (geomMask p q).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa [Nat.shiftLeft_eq] using hlt)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hzero, Bool.false_or]
        by_cases heq : i = q * p
        · subst heq
          simp only [decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.shiftLeft_eq, one_mul, Nat.add_div_right _ (by positivity), hdiv]
          simp
        · have hgt : q * p < i := by omega
          have hb : decide (q * p = i) = false := by simp; omega
          rw [hb]
          apply Nat.testBit_lt_two_pow
          have h1 : geomMask p q + (1 <<< (q * p)) < 2 * 2 ^ (q * p) := by
            simp only [Nat.shiftLeft_eq, one_mul] at hlt ⊢; omega
          have h2 : 2 * 2 ^ (q * p) ≤ 2 ^ i := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by omega) (by omega)
          exact lt_of_lt_of_le h1 h2
    rw [hor, Nat.testBit_lor, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hd, hlt'⟩ | rfl)
      · exact ⟨hd, by nlinarith⟩
      · exact ⟨dvd_mul_left p q, by nlinarith⟩
    · rintro ⟨⟨t, rfl⟩, hlt'⟩
      have ht : t < q + 1 := by
        by_contra h
        have : (q + 1) * p ≤ p * t := by nlinarith
        omega
      by_cases htq : t = q
      · right; subst htq; ring
      · left
        have htlt : t < q := by omega
        exact ⟨⟨t, rfl⟩, by nlinarith⟩

private def multMask (p m : ℕ) : ℕ :=
  if p = 0 then 0 else geomMask p ((m + p - 1) / p)

private lemma testBit_multMask {p m k : ℕ} (hp : 0 < p) (hk : k < m) :
    (multMask p m).testBit k = true ↔ p ∣ k := by
  unfold multMask
  have hne : p ≠ 0 := by omega
  simp only [hne, ↓reduceIte, testBit_geomMask p _ k hp]
  have hq : m ≤ (m + p - 1) / p * p := by
    have hmod := Nat.div_add_mod (m + p - 1) p
    have hlt := Nat.mod_lt (m + p - 1) hp
    have hcomm : (m + p - 1) / p * p = p * ((m + p - 1) / p) := Nat.mul_comm _ _
    omega
  exact ⟨fun h => h.1, fun hd => ⟨hd, lt_of_lt_of_le hk hq⟩⟩

private def orMults (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => multMask p m ||| orMults m ps

private lemma testBit_orMults {m k : ℕ} (hk : k < m) :
    ∀ ps : List ℕ, (∀ p ∈ ps, 0 < p) →
      ((orMults m ps).testBit k = true ↔ ∃ p ∈ ps, p ∣ k) := by
  intro ps
  induction ps with
  | nil => simp [orMults]
  | cons p ps ih =>
    intro hpos
    have hp : 0 < p := hpos p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    simp only [orMults, Nat.testBit_lor, Bool.or_eq_true, testBit_multMask hp hk, ih hps,
      List.mem_cons, exists_eq_or_imp]

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q := by
  intro l
  induction l with
  | nil =>
    simp only [List.prod_nil]
    intro h
    exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | cons x xs ih =>
    simp only [List.prod_cons]
    intro h
    rcases hp.dvd_mul.mp h with hpx | hpxs
    · exact ⟨x, List.mem_cons_self .., hpx⟩
    · obtain ⟨q, hq, hpq⟩ := ih hpxs
      exact ⟨q, List.mem_cons_of_mem x hq, hpq⟩

private def checkStep (n prev mask m : ℕ) (pfn pfp : List ℕ) (rad1 : ℕ) : Bool :=
  -- 1. Check m is admissible
  if mask.testBit m then false
  else if Nat.beq m 0 then false
  else if Nat.beq m n then false
  else if !(Nat.blt 1 (Nat.gcd m n)) then false
  else if !(Nat.beq (Nat.gcd m prev) 1) then false
  else if Nat.beq (strip m 10 (n + 1)) 1 then false
  -- 2. Validate witnesses pfn, pfp, rad1
  else if !(pfn.all fun p => decide (0 < p && p.Prime)) then false
  else if !(Nat.beq (strip pfn.prod 10 n) 1) then false
  else if !(pfp.all fun q => Nat.blt 1 q && Nat.beq (prev % q) 0) then false
  else if Nat.beq rad1 0 then false
  else if !(Nat.beq (strip rad1 10 (n + 1)) 1) then false
  -- 3. Bitmask minimality check for ALL k < m at once!
  else
    let low := (1 <<< m) - 1
    let nMask := orMults m pfn &&& low
    let pMask := orMults m pfp
    let rMask := multMask rad1 m
    let bad := mask ||| 1 ||| (1 <<< n) ||| pMask ||| rMask
    Nat.beq (nMask &&& bad) nMask

private lemma ite_false_eq_true {c e : Bool} (h : (if c = true then false else e) = true) :
    c = false ∧ e = true := by
  cases c <;> simp_all

private lemma not_eq_false_imp {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> simp_all

private lemma nat_beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  simp

private lemma nat_blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt]

private lemma checkStep_sound {n : ℕ} (hn0 : 0 < n) (hn : n + 1 ≤ 1024)
    (l : List ℕ) (m : ℕ) (pfn pfp : List ℕ) (rad1 : ℕ)
    (h : checkStep n (l.headD 0) (maskOf l) m pfn pfp rad1 = true) :
    next n l = m := by
  unfold checkStep at h
  obtain ⟨hbit, h⟩ := ite_false_eq_true h
  obtain ⟨hm0, h⟩ := ite_false_eq_true h
  obtain ⟨hmn, h⟩ := ite_false_eq_true h
  obtain ⟨hgn, h⟩ := ite_false_eq_true h
  obtain ⟨hgp, h⟩ := ite_false_eq_true h
  obtain ⟨hst, h⟩ := ite_false_eq_true h
  obtain ⟨hpfn_pr, h⟩ := ite_false_eq_true h
  obtain ⟨hpfn_st, h⟩ := ite_false_eq_true h
  obtain ⟨hpfp_ok, h⟩ := ite_false_eq_true h
  obtain ⟨hrad0, h⟩ := ite_false_eq_true h
  obtain ⟨hrad_st, h⟩ := ite_false_eq_true h
  -- Extract facts about m
  have hm_pos : 0 < m := by
    have : m ≠ 0 := by intro heq; rw [heq] at hm0; exact absurd hm0 (by decide)
    omega
  have hm_notmem : m ∉ l := fun hmem => by
    have := (testBit_maskOf l m).mpr hmem
    rw [hbit] at this
    exact Bool.false_ne_true this
  have hm_ne_n : m ≠ n := fun heq => by
    have := (nat_beq_iff m n).mpr heq
    rw [hmn] at this
    exact Bool.false_ne_true this
  have hm_gn : 1 < Nat.gcd m n :=
    (nat_blt_iff 1 (Nat.gcd m n)).mp (not_eq_false_imp hgn)
  have hm_gp : Nat.gcd m (l.headD 0) = 1 :=
    (nat_beq_iff _ _).mp (not_eq_false_imp hgp)
  have hm_npf : ¬ (n + 1).primeFactors ⊆ m.primeFactors := by
    rw [← strip10_iff (by omega) hn hm_pos]
    intro heq
    have := (nat_beq_iff (strip m 10 (n + 1)) 1).mpr heq
    rw [hst] at this
    exact Bool.false_ne_true this
  have hm_mem : m ∈ {x : ℕ | 0 < x ∧ x ∉ l ∧ x ≠ n ∧ 1 < Nat.gcd x n ∧
      Nat.gcd x (l.headD 0) = 1 ∧ ¬ (n + 1).primeFactors ⊆ x.primeFactors} :=
    ⟨hm_pos, hm_notmem, hm_ne_n, hm_gn, hm_gp, hm_npf⟩
  -- Extract witness facts
  have hpfn_all : ∀ p ∈ pfn, 0 < p ∧ p.Prime := by
    have ha : (pfn.all fun p => decide (0 < p && p.Prime)) = true := not_eq_false_imp hpfn_pr
    intro p hp
    have := of_decide_eq_true (List.all_eq_true.mp ha p hp)
    simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  have hpfn_prod_pos : 0 < pfn.prod := by
    apply List.prod_pos
    intro p hp
    exact (hpfn_all p hp).1
  have hpfn_cov : n.primeFactors ⊆ pfn.prod.primeFactors := by
    have hs : strip pfn.prod 10 n = 1 := (nat_beq_iff _ _).mp (not_eq_false_imp hpfn_st)
    exact strip_eq_one_imp pfn.prod hpfn_prod_pos 10 n hn0 hs
  have hpfp_all : ∀ q ∈ pfp, 1 < q ∧ q ∣ l.headD 0 := by
    have ha : (pfp.all fun q => Nat.blt 1 q && Nat.beq (l.headD 0 % q) 0) = true :=
      not_eq_false_imp hpfp_ok
    intro q hq
    have hq' := List.all_eq_true.mp ha q hq
    simp only [Bool.and_eq_true, nat_blt_iff, nat_beq_iff] at hq'
    exact ⟨hq'.1, Nat.dvd_of_mod_eq_zero hq'.2⟩
  have hrad_pos : 0 < rad1 := by
    have : rad1 ≠ 0 := by intro heq; rw [heq] at hrad0; exact absurd hrad0 (by decide)
    omega
  have hrad_cov : (n + 1).primeFactors ⊆ rad1.primeFactors := by
    have hs : strip rad1 10 (n + 1) = 1 := (nat_beq_iff _ _).mp (not_eq_false_imp hrad_st)
    exact strip_eq_one_imp rad1 hrad_pos 10 (n + 1) (by omega) hs
  -- Extract bitmask equation
  have hmask_eq :
      ((orMults m pfn &&& ((1 <<< m) - 1)) &&&
        (maskOf l ||| 1 ||| (1 <<< n) ||| orMults m pfp ||| multMask rad1 m)) =
      (orMults m pfn &&& ((1 <<< m) - 1)) := (nat_beq_iff _ _).mp h
  unfold next
  apply le_antisymm (Nat.sInf_le hm_mem)
  refine le_csInf ⟨m, hm_mem⟩ ?_
  intro k hk
  rcases hk with ⟨hk0, hk_notmem, hk_ne_n, hk_gn, hk_gp, hk_npf⟩
  by_contra hlt
  push Not at hlt
  -- Find a prime factor p of gcd(k, n); then p ∈ pfn so (orMults m pfn).testBit k = true
  have hpg : (Nat.gcd k n).minFac.Prime := Nat.minFac_prime (by omega)
  have hpd_g : (Nat.gcd k n).minFac ∣ Nat.gcd k n := Nat.minFac_dvd _
  have hpd_k : (Nat.gcd k n).minFac ∣ k := hpd_g.trans (Nat.gcd_dvd_left k n)
  have hpd_n : (Nat.gcd k n).minFac ∣ n := hpd_g.trans (Nat.gcd_dvd_right k n)
  have hpd_prod : (Nat.gcd k n).minFac ∣ pfn.prod :=
    (Nat.mem_primeFactors.mp (hpfn_cov (Nat.mem_primeFactors.mpr ⟨hpg, hpd_n, by omega⟩))).2.1
  obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_list_prod hpg pfn hpd_prod
  have hq_pr := (hpfn_all q hq_mem).2
  have hpeq : (Nat.gcd k n).minFac = q := (hq_pr.eq_one_or_self_of_dvd _ hpq).resolve_left hpg.ne_one
  have hqk : q ∣ k := hpeq ▸ hpd_k
  have hnMask_bit : (orMults m pfn &&& ((1 <<< m) - 1)).testBit k = true := by
    rw [Nat.testBit_land, Bool.and_eq_true]
    exact ⟨(testBit_orMults hlt pfn (fun p hp => (hpfn_all p hp).1)).mpr ⟨q, hq_mem, hqk⟩,
      testBit_mask_lt m k hlt⟩
  have hbad_bit :
      (maskOf l ||| 1 ||| (1 <<< n) ||| orMults m pfp ||| multMask rad1 m).testBit k = true := by
    have := congrArg (fun x => x.testBit k) hmask_eq
    rw [Nat.testBit_land, hnMask_bit, Bool.true_and] at this
    exact this
  simp only [Nat.testBit_lor, Bool.or_eq_true] at hbad_bit
  rcases hbad_bit with (((h1 | h2) | h3) | h4) | h5
  · exact hk_notmem ((testBit_maskOf l k).mp h1)
  · have hlt2 : 1 < 2 ^ k := by
      have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      omega
    have hf := Nat.testBit_lt_two_pow hlt2
    rw [hf] at h2
    exact Bool.false_ne_true h2
  · rw [testBit_one_shl, decide_eq_true_eq] at h3
    exact hk_ne_n h3.symm
  · obtain ⟨r, hr_mem, hrk⟩ :=
      (testBit_orMults hlt pfp (fun r hr => by have := (hpfp_all r hr).1; omega)).mp h4
    have hr := hpfp_all r hr_mem
    have hrd : r ∣ Nat.gcd k (l.headD 0) := Nat.dvd_gcd hrk hr.2
    rw [hk_gp] at hrd
    have := Nat.le_of_dvd (by omega) hrd
    omega
  · have hrad_k : rad1 ∣ k := (testBit_multMask hrad_pos hlt).mp h5
    apply hk_npf
    intro p hp
    have hpr := Nat.mem_primeFactors.mp (hrad_cov hp)
    exact Nat.mem_primeFactors.mpr ⟨hpr.1, hpr.2.1.trans hrad_k, by omega⟩

private def checkTable (n prev mask : ℕ) : List (ℕ × List ℕ × List ℕ × ℕ) → Bool
  | [] => true
  | (m, pfn, pfp, rad1) :: rest =>
    if checkStep n prev mask m pfn pfp rad1 then
      let mask' := mask ||| (1 <<< m)
      forceNat mask' fun mk => checkTable (n + 1) m mk rest
    else false

private lemma checkTable_sound :
    ∀ (tbl : List (ℕ × List ℕ × List ℕ × ℕ)) (k : ℕ), k + tbl.length + 2 ≤ 1024 →
      checkTable (k + 2) ((terms k).headD 0) (maskOf (terms k)) tbl = true →
      ∀ i < tbl.length, a (k + 2 + i) = (tbl.getD i (0, [], [], 0)).1 := by
  intro tbl
  induction tbl with
  | nil => intro k _ _ i hi; simp at hi
  | cons entry rest ih =>
    rcases entry with ⟨m, pfn, pfp, rad1⟩
    intro k hlen hchk
    simp only [checkTable, forceNat_eq] at hchk
    split at hchk
    · rename_i hstep
      have hnext : next (k + 2) (terms k) = m :=
        checkStep_sound (by omega) (by simp at hlen; omega) (terms k) m pfn pfp rad1 hstep
      have htk1 : terms (k + 1) = m :: terms k := by
        simp only [terms, hnext]
      have hhead1 : (terms (k + 1)).headD 0 = m := by simp [htk1]
      have hmask1 : maskOf (terms (k + 1)) = maskOf (terms k) ||| (1 <<< m) := by
        simp [htk1, maskOf]
      have hchk' : checkTable ((k + 1) + 2) ((terms (k + 1)).headD 0)
          (maskOf (terms (k + 1))) rest = true := by
        rw [hhead1, hmask1]
        exact hchk
      have hrest := ih (k + 1) (by simp at hlen; omega) hchk'
      intro i hi
      cases i with
      | zero =>
        simp only [add_zero, List.getD_cons_zero]
        change (terms (k + 1)).headD 0 = m
        exact hhead1
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        have heq : k + 2 + (j + 1) = (k + 1) + 2 + j := by omega
        rw [heq, List.getD_cons_succ]
        exact hrest j hi
    · contradiction

private def certTable : List (ℕ × List ℕ × List ℕ × ℕ) := [
  (4,[2],[],3), (9,[3],[2],2), (2,[2],[3],5), (15,[5],[2],6),
  (8,[2,3],[3,5],7), (21,[7],[2],2), (10,[2],[3,7],3), (3,[3],[2,5],10),
  (5,[2,5],[3],11), (22,[11],[5],6), (27,[2,3],[2,11],13), (26,[13],[3],14),
  (7,[2,7],[2,13],15), (25,[3,5],[7],2), (6,[2],[5],17), (85,[17],[2,3],6),
  (12,[2,3],[5,17],19), (95,[19],[2,3],10), (14,[2,5],[5,19],21), (33,[3,7],[2,7],22),
  (16,[2,11],[3,11],23), (69,[23],[2],6), (28,[2,3],[3,23],5), (45,[5],[2,7],26),
  (13,[2,13],[3,5],3), (18,[3],[13],14), (35,[2,7],[2,3],29), (58,[29],[5,7],30),
  (39,[2,3,5],[2,29],31), (155,[31],[3,13],2), (24,[2],[5,31],33), (11,[3,11],[2,3],34),
  (17,[2,17],[11],35), (20,[5,7],[17],6), (51,[2,3],[2,5],37), (74,[37],[3,17],38),
  (19,[2,19],[2,37],39), (36,[3,13],[19],10), (55,[2,5],[2,3],41), (82,[41],[5,11],42),
  (49,[2,3,7],[2,41],43), (86,[43],[7],22), (77,[2,11],[2,43],15), (30,[3,5],[7,11],46),
  (23,[2,23],[2,3,5],47), (94,[47],[23],6), (57,[2,3],[2,47],7), (56,[7],[3,19],10),
  (65,[2,5],[2,7],51), (34,[3,17],[5,13],26), (91,[2,13],[2,17],53), (106,[53],[7,13],6),
  (63,[2,3],[2,53],55), (40,[5,11],[3,7],14), (119,[2,7],[2,5],57), (38,[3,19],[7,17],58),
  (29,[2,29],[2,19],59), (118,[59],[29],30), (75,[2,3,5],[2,59],61), (122,[61],[3,5],62),
  (31,[2,31],[2,61],21), (81,[3,7],[31],2), (32,[2],[3],65), (105,[5,13],[2],66),
  (44,[2,3,11],[3,5,7],67), (201,[67],[2,11],34), (46,[2,17],[3,67],69), (87,[3,23],[2,23],70),
  (50,[2,5,7],[3,29],71), (213,[71],[2,5],6), (52,[2,3],[3,71],73), (219,[73],[2,13],74),
  (37,[2,37],[3,73],15), (42,[3,5],[37],38), (209,[2,19],[2,3,7],77), (70,[7,11],[11,19],78),
  (93,[2,3,13],[2,5,7],79), (158,[79],[3,31],10), (115,[2,5],[2,79],3), (48,[3],[5,23],82),
  (41,[2,41],[2,3],83), (166,[83],[41],42), (99,[2,3,7],[2,83],85), (68,[5,17],[3,11],86),
  (43,[2,43],[2,17],87), (54,[3,29],[43],22), (121,[2,11],[2,3],89), (178,[89],[11],30),
  (111,[2,3,5],[2,89],91), (98,[7,13],[3,37],46), (207,[2,23],[2,7],93), (62,[3,31],[3,23],94),
  (47,[2,47],[2,31],95), (76,[5,19],[47],6), (117,[2,3],[2,19],97), (194,[97],[3,13],14),
  (133,[2,7],[2,97],33), (66,[3,11],[7,19],10), (125,[2,5],[2,3,11],101), (202,[101],[5],102),
  (123,[2,3,17],[2,101],103), (206,[103],[3,41],26), (143,[2,13],[2,103],105), (60,[3,5,7],[11,13],106),
  (53,[2,53],[2,3,5],107), (214,[107],[53],6), (129,[2,3],[2,107],109), (218,[109],[3,43],110),
  (135,[2,5,11],[2,109],111), (148,[3,37],[3,5],14), (147,[2,7],[2,37],113), (226,[113],[3,7],114),
  (141,[2,3,19],[2,113],115), (80,[5,23],[3,47],58), (203,[2,29],[2,5],39), (72,[3,13],[7,29],118),
  (59,[2,59],[2,3],119), (84,[7,17],[59],30), (145,[2,3,5],[2,3,7],11), (88,[11],[5,29],122),
  (61,[2,61],[2,11],123), (78,[3,41],[61],62), (217,[2,31],[2,3,13],5), (90,[5],[7,31],42),
  (161,[2,3,7],[2,3,5],127), (381,[127],[7,23],2), (64,[2],[3,127],129), (153,[3,43],[2],130),
  (92,[2,5,13],[3,17],131), (393,[131],[2,23],66), (100,[2,3,11],[3,131],133), (171,[7,19],[2,5],134),
  (67,[2,67],[3,19],15), (96,[3,5],[67],34), (187,[2,17],[2,3],137), (274,[137],[11,17],138),
  (159,[2,3,23],[2,137],139), (278,[139],[3,53],70), (165,[2,5,7],[2,139],141), (188,[3,47],[3,5,11],142),
  (71,[2,71],[2,47],143), (104,[11,13],[71],6), (177,[2,3],[2,13],145), (110,[5,29],[3,59],146),
  (73,[2,73],[2,5,11],21), (102,[3,7],[73],74), (185,[2,37],[2,3,17],149), (298,[149],[5,37],30),
  (175,[2,3,5],[2,149],151), (302,[151],[5,7],38), (247,[2,19],[2,151],51), (108,[3,17],[13,19],154),
  (245,[2,7,11],[2,3],155), (124,[5,31],[5,7],78), (169,[2,3,13],[2,31],157), (314,[157],[13],158),
  (79,[2,79],[2,157],159), (114,[3,53],[79],10), (205,[2,5],[2,3,19],161), (112,[7,23],[5,41],6),
  (183,[2,3],[2,7],163), (326,[163],[3,61],82), (287,[2,41],[2,163],165), (120,[3,5,11],[7,41],166),
  (83,[2,83],[2,3,5],167), (334,[167],[83],42), (189,[2,3,7],[2,167],13), (130,[13],[3,7],170),
  (289,[2,5,17],[2,5,13],57), (126,[3,19],[17],86), (215,[2,43],[2,3,7],173), (346,[173],[5,43],174),
  (195,[2,3,29],[2,173],35), (196,[5,7],[3,5,13],22), (253,[2,11],[2,7],177), (144,[3,59],[11,23],178),
  (89,[2,89],[2,3],179), (358,[179],[89],30), (225,[2,3,5],[2,179],181), (362,[181],[3,5],182),
  (221,[2,7,13],[2,181],183), (132,[3,61],[13,17],46), (299,[2,23],[2,3,11],185), (140,[5,37],[13,23],186),
  (237,[2,3,31],[2,5,7],187), (136,[11,17],[3,79],94), (235,[2,47],[2,17],21), (138,[3,7],[5,47],190),
  (265,[2,5,19],[2,3,23],191), (382,[191],[5,53],6), (231,[2,3],[2,191],193), (386,[193],[3,7,11],194),
  (97,[2,97],[2,193],195), (150,[3,5,13],[97],14), (259,[2,7],[2,3,5],197), (394,[197],[7,37],66),
  (243,[2,3,11],[2,197],199), (398,[199],[3],10), (255,[2,5],[2,199],201), (134,[3,67],[3,5,17],202),
  (101,[2,101],[2,67],203), (116,[7,29],[101],102), (249,[2,3,17],[2,29],205), (160,[5,41],[3,83],206),
  (103,[2,103],[2,5],69), (162,[3,23],[103],26), (325,[2,13],[2,3],209), (152,[11,19],[5,13],210),
  (261,[2,3,5,7],[2,19],211), (422,[211],[3,29],106), (371,[2,53],[2,211],213), (142,[3,71],[7,53],214),
  (107,[2,107],[2,71],215), (170,[5,43],[107],6), (267,[2,3],[2,5,17],217), (154,[7,31],[3,89],218),
  (109,[2,109],[2,7,11],219), (146,[3,73],[109],110), (275,[2,5,11],[2,73],221), (156,[13,17],[5,11],222),
  (407,[2,3,37],[2,3,13],223), (446,[223],[11,37],14), (273,[2,7],[2,223],15), (190,[3,5],[3,7,13],226),
  (113,[2,113],[2,5,19],227), (454,[227],[113],114), (279,[2,3,19],[2,227],229), (458,[229],[3,31],230),
  (285,[2,5,23],[2,229],231), (176,[3,7,11],[3,5,19],58), (377,[2,29],[2,11],233), (466,[233],[13,29],78),
  (291,[2,3,13],[2,233],235), (200,[5,47],[3,97],118), (413,[2,59],[2,5],237), (174,[3,79],[7,59],238),
  (301,[2,7,17],[2,3,29],239), (478,[239],[7,43],30), (295,[2,3,5],[2,239],241), (482,[241],[5,59],22),
  (319,[2,11],[2,241],3), (168,[3],[11,29],122), (305,[2,61],[2,3,7],35), (182,[5,7],[5,61],246),
  (297,[2,3,41],[2,7,13],247), (208,[13,19],[3,11],62), (341,[2,31],[2,13],249), (192,[3,83],[11,31],10),
  (335,[2,5],[2,3],251), (502,[251],[5,67],42), (303,[2,3,7],[2,251],253), (184,[11,23],[3,101],254),
  (127,[2,127],[2,23],255), (309,[3,5,17],[127],2), (128,[2],[3,103],257), (771,[257],[2],258),
  (164,[2,3,43],[3,257],259), (315,[7,37],[2,41],130), (172,[2,5,13],[3,5,7],87), (321,[3,29],[2,43],262),
  (131,[2,131],[3,107],263), (526,[263],[131],66), (327,[2,3,11],[2,263],265), (212,[5,53],[3,109],266),
  (323,[2,7,19],[2,53],267), (180,[3,89],[17,19],134), (469,[2,67],[2,3,5],269), (538,[269],[7,67],30),
  (333,[2,3,5],[2,269],271), (542,[271],[3,37],34), (357,[2,17],[2,271],273), (260,[3,7,13],[3,7,17],274),
  (137,[2,137],[2,5,13],55), (198,[5,11],[137],138), (391,[2,3,23],[2,3,11],277), (554,[277],[17,23],278),
  (139,[2,139],[2,277],93), (186,[3,31],[139],70), (329,[2,5,7],[2,3,31],281), (562,[281],[7,47],282),
  (339,[2,3,47],[2,281],283), (566,[283],[3,113],142), (355,[2,71],[2,283],285), (204,[3,5,19],[5,71],286),
  (385,[2,11,13],[2,3,17],287), (328,[7,41],[5,7,11],6), (345,[2,3],[2,41],17), (238,[17],[3,5,23],290),
  (365,[2,5,29],[2,7,17],291), (216,[3,97],[5,73],146), (511,[2,73],[2,3],293), (586,[293],[7,73],42),
  (343,[2,3,7],[2,293],295), (220,[5,59],[7],74), (481,[2,37],[2,5,11],33), (210,[3,11],[13,37],298),
  (149,[2,149],[2,3,5,7],299), (230,[13,23],[149],30), (351,[2,3,5],[2,5,23],301), (224,[7,43],[3,13],302),
  (151,[2,151],[2,7],303), (222,[3,101],[151],38), (361,[2,19],[2,3,37],305), (240,[5,61],[19],102),
  (493,[2,3,17],[2,3,5],307), (614,[307],[17,29],154), (363,[2,7,11],[2,307],309), (412,[3,103],[3,11],310),
  (375,[2,5,31],[2,103],311), (622,[311],[3,5],78), (369,[2,3,13],[2,311],313), (626,[313],[3,41],314),
  (157,[2,157],[2,313],105), (228,[3,5,7],[157],158), (395,[2,79],[2,3,19],317), (634,[317],[5,79],318),
  (387,[2,3,53],[2,317],319), (232,[11,29],[3,43],10), (405,[2,5],[2,29],321), (428,[3,107],[3,5],322),
  (399,[2,7,23],[2,107],323), (272,[17,19],[3,7,19],6), (411,[2,3],[2,17],65), (250,[5,13],[3,137],326),
  (163,[2,163],[2,5],327), (234,[3,109],[163],82), (451,[2,41],[2,3,13],329), (252,[7,47],[11,41],330),
  (415,[2,3,5,11],[2,3,7],331), (662,[331],[5,83],166), (581,[2,83],[2,331],111), (246,[3,37],[7,83],334),
  (167,[2,167],[2,3,41],335), (268,[5,67],[167],42), (417,[2,3,7],[2,67],337), (674,[337],[3,139],26),
  (403,[2,13],[2,337],339), (258,[3,113],[13,31],170), (425,[2,5,17],[2,3,43],341), (242,[11,31],[5,17],114),
  (423,[2,3,19],[2,11],7), (266,[7],[3,47],86), (473,[2,43],[2,7,19],345), (270,[3,5,23],[11,43],346),
  (173,[2,173],[2,3,5],347), (694,[347],[173],174), (429,[2,3,29],[2,347],349), (698,[349],[3,11,13],70),
  (427,[2,5,7],[2,349],39), (276,[3,13],[7,61],22), (517,[2,11],[2,3,23],353), (706,[353],[11,47],354),
  (435,[2,3,59],[2,353],355), (284,[5,71],[3,5,29],178), (445,[2,89],[2,71],357), (264,[3,7,17],[5,89],358),
  (179,[2,179],[2,3,11],359), (718,[359],[179],30), (441,[2,3,5],[2,359],19), (304,[19],[3,7],362),
  (181,[2,181],[2,19],33), (282,[3,11],[181],182), (455,[2,7,13],[2,3,47],365), (292,[5,73],[5,7,13],366),
  (447,[2,3,61],[2,73],367), (734,[367],[3,149],46), (437,[2,23],[2,367],123), (288,[3,41],[19,23],370),
  (475,[2,5,37],[2,3],371), (294,[7,53],[5,19],186), (527,[2,3,31],[2,3,7],373), (746,[373],[17,31],374),
  (459,[2,11,17],[2,373],15), (280,[3,5],[3,17],94), (611,[2,47],[2,5,7],377), (290,[13,29],[13,47],42),
  (453,[2,3,7],[2,5,29],379), (758,[379],[3,151],190), (465,[2,5,19],[2,379],381), (254,[3,127],[3,5,31],382),
  (191,[2,191],[2,127],383), (766,[383],[191],6), (471,[2,3],[2,383],385), (286,[5,7,11],[3,157],386),
  (193,[2,193],[2,11,13],129), (300,[3,43],[193],194), (679,[2,97],[2,3,5],389), (778,[389],[7,97],390),
  (477,[2,3,5,13],[2,389],391), (340,[17,23],[3,53],14), (483,[2,7],[2,5,17],393), (262,[3,131],[3,7,23],394),
  (197,[2,197],[2,131],395), (310,[5,79],[197],66), (489,[2,3,11],[2,5,31],397), (794,[397],[3,163],398),
  (199,[2,199],[2,397],399), (306,[3,7,19],[199],10), (485,[2,5],[2,3,17],401), (802,[401],[5,97],402),
  (495,[2,3,67],[2,401],403), (248,[13,31],[3,5,11],202), (505,[2,101],[2,31],15), (312,[3,5],[5,101],406),
  (497,[2,7,29],[2,3,13],407), (296,[11,37],[7,71],102), (501,[2,3,17],[2,37],409), (818,[409],[3,167],410),
  (515,[2,5,41],[2,409],411), (318,[3,137],[5,103],206), (721,[2,103],[2,3,53],413), (236,[7,59],[7,103],138),
  (507,[2,3,23],[2,59],415), (320,[5,83],[3,13],26), (533,[2,13],[2,5],417), (324,[3,139],[13,41],418),
  (539,[2,11,19],[2,3],419), (838,[419],[7,11],210), (513,[2,3,5,7],[2,419],421), (842,[421],[3,19],422),
  (211,[2,211],[2,421],141), (330,[3,47],[211],106), (689,[2,53],[2,3,5,11],85), (350,[5,17],[13,53],426),
  (519,[2,3,71],[2,5,7],427), (244,[7,61],[3,173],214), (535,[2,107],[2,61],429), (308,[3,11,13],[5,107],430),
  (545,[2,5,43],[2,7,11],431), (862,[431],[5,109],6), (525,[2,3],[2,431],433), (866,[433],[3,5,7],434),
  (553,[2,7,31],[2,433],435), (342,[3,5,29],[7,79],218), (763,[2,109],[2,3,19],437), (368,[19,23],[7,109],438),
  (531,[2,3,73],[2,23],439), (878,[439],[3,59],110), (555,[2,5,11],[2,439],21), (322,[3,7],[3,5,37],442),
  (559,[2,13,17],[2,7,23],443), (886,[443],[13,43],222), (537,[2,3,37],[2,443],445), (356,[5,89],[3,179],446),
  (223,[2,223],[2,89],447), (348,[3,149],[223],14), (595,[2,7],[2,3,29],449), (898,[449],[5,7,17],30),
  (543,[2,3,5],[2,449],451), (352,[11,41],[3,181],226), (565,[2,113],[2,11],453), (336,[3,151],[5,113],454),
  (227,[2,227],[2,3,7],455), (338,[5,7,13],[227],114), (549,[2,3,19],[2,13],457), (914,[457],[3,61],458),
  (229,[2,229],[2,457],51), (354,[3,17],[229],230), (529,[2,5,23],[2,3,59],461), (922,[461],[23],462),
  (561,[2,3,7,11],[2,461],463), (926,[463],[3,11,17],58), (551,[2,29],[2,463],465), (360,[3,5,31],[19,29],466),
  (233,[2,233],[2,3,5],467), (934,[467],[233],78), (567,[2,3,13],[2,467],469), (536,[7,67],[3,7],470),
  (575,[2,5,47],[2,67],471), (366,[3,157],[5,23],118), (649,[2,59],[2,3,61],473), (344,[11,43],[11,59],474),
  (573,[2,3,79],[2,43],95), (370,[5,19],[3,191],238), (609,[2,7,17],[2,5,37],159), (424,[3,53],[3,7,29],478),
  (239,[2,239],[2,53],479), (958,[479],[239],30), (579,[2,3,5],[2,479],481), (364,[13,37],[3,193],482),
  (241,[2,241],[2,7,13],483), (372,[3,7,23],[241],22), (583,[2,11],[2,3,31],485), (380,[5,97],[11,53],6),
  (591,[2,3],[2,5,19],487), (974,[487],[3,197],122), (671,[2,61],[2,487],489), (378,[3,163],[11,61],70),
  (605,[2,5,7],[2,3,7],491), (982,[491],[5,11],246), (585,[2,3,41],[2,491],493), (374,[17,29],[3,5,13],494),
  (589,[2,13,19],[2,11,17],165), (384,[3,5,11],[19,31],62), (713,[2,31],[2,3],497), (392,[7,71],[23,31],498),
  (597,[2,3,83],[2,7],499), (998,[499],[3,199],10), (615,[2,5],[2,499],501), (668,[3,167],[3,5,41],502),
  (251,[2,251],[2,167],503), (1006,[503],[251],42), (603,[2,3,7],[2,503],505), (400,[5,101],[3,67],506),
  (621,[2,11,23],[2,5],39), (416,[3,13],[3,23],254), (635,[2,127],[2,13],509), (1018,[509],[5,127],510),
  (625,[2,3,5,17],[2,509],511), (623,[7,73],[5],2), (256,[2],[7,89],57), (627,[3,19],[2],514),
  (257,[2,257],[3,11,19],515), (390,[5,103],[257],258), (731,[2,3,43],[2,3,5,13],517), (376,[11,47],[17,43],518),
  (629,[2,7,37],[2,47],519), (396,[3,173],[17,37],130), (637,[2,5,13],[2,3,11],521), (1042,[521],[7,13],174),
  (633,[2,3,29],[2,521],523), (1046,[523],[3,211],262), (655,[2,131],[2,523],105), (402,[3,5,7],[5,131],526),
  (263,[2,263],[2,3,67],527), (408,[17,31],[263],66), (715,[2,3,11],[2,3,17],23), (414,[23],[5,11,13],530),
  (665,[2,5,53],[2,3,23],177), (426,[3,59],[5,7,19],266), (703,[2,7,19],[2,3,71],533), (410,[13,41],[19,37],534),
  (639,[2,3,89],[2,5,41],535), (430,[5,107],[3,71],134), (737,[2,67],[2,5,43],537), (420,[3,179],[11,67],538),
  (269,[2,269],[2,3,5,7],77), (406,[7,11],[269],30), (645,[2,3,5],[2,7,29],541), (1082,[541],[3,5,43],542),
  (271,[2,271],[2,541],543), (432,[3,181],[271],34), (697,[2,17],[2,3],545), (436,[5,109],[17,41],546),
  (651,[2,3,7,13],[2,109],547), (1094,[547],[3,7,31],274), (685,[2,137],[2,547],183), (438,[3,61],[5,137],110),
  (695,[2,5,11],[2,3,73],551), (418,[19,29],[5,139],138), (657,[2,3,23],[2,11,19],553), (316,[7,79],[3,73],554),
  (277,[2,277],[2,79],555), (440,[3,5,37],[277],278), (973,[2,139],[2,5,11],557), (1114,[557],[7,139],186),
  (663,[2,3,31],[2,557],559), (602,[13,43],[3,13,17],70), (675,[2,5,7],[2,7,43],561), (442,[3,11,17],[3,5],562),
  (281,[2,281],[2,13,17],563), (1126,[563],[281],282), (669,[2,3,47],[2,563],565), (452,[5,113],[3,223],566),
  (283,[2,283],[2,113],21), (434,[3,7],[283],142), (781,[2,71],[2,7,31],569), (1138,[569],[11,71],570),
  (681,[2,3,5,19],[2,569],571), (1142,[571],[3,227],286), (693,[2,11,13],[2,571],573), (764,[3,191],[3,7,11],574),
  (707,[2,7,41],[2,191],115), (460,[5,23],[7,101],6), (687,[2,3],[2,5,23],577), (1154,[577],[3,229],34),
  (765,[2,17],[2,577],579), (772,[3,193],[3,5,17],290), (667,[2,5,29],[2,193],581), (332,[7,83],[23,29],582),
  (699,[2,3,97],[2,83],583), (484,[11,53],[3,233],146), (949,[2,73],[2,11],195), (444,[3,5,13],[13,73],586)
]

set_option maxHeartbeats 2000000 in
private lemma certTable_ok : checkTable 2 1 2 certTable = true := by
  decide +kernel

private lemma certTable_no_dvd : ∀ q : Fin 301,
    q.val.Prime → 11 < q.val → ¬ q.val ∣ (certTable.getD (2 * q.val - 3) (0, [], [], 0)).1 := by
  decide +kernel

end OMA.P_oeis_a366908_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a366908_R2_H1_R1.H1 := by
  intro q hle hq h11
  have hlen : OMA.P_oeis_a366908_R2_H1_R1_H1.certTable.length = 584 := by decide +kernel
  have hq293 : q ≤ 293 := by
    have h : ∀ p : Fin 301, p.val.Prime → p.val ≤ 293 := by decide +kernel
    exact h ⟨q, by omega⟩ hq
  have hsound := OMA.P_oeis_a366908_R2_H1_R1_H1.checkTable_sound
    OMA.P_oeis_a366908_R2_H1_R1_H1.certTable 0 (by omega)
    (by
      have hm0 : OMA.P_oeis_a366908_R2_H1_R1_H1.maskOf (OMA.S_oeis_a366908.terms 0) = 2 := by
        decide
      have hh0 : (OMA.S_oeis_a366908.terms 0).headD 0 = 1 := rfl
      rw [hh0, hm0]
      exact OMA.P_oeis_a366908_R2_H1_R1_H1.certTable_ok)
  have hidx : 2 * q - 3 < OMA.P_oeis_a366908_R2_H1_R1_H1.certTable.length := by omega
  have ha := hsound (2 * q - 3) hidx
  have heq : 0 + 2 + (2 * q - 3) = 2 * q - 1 := by omega
  rw [heq] at ha
  rw [ha]
  exact OMA.P_oeis_a366908_R2_H1_R1_H1.certTable_no_dvd ⟨q, by omega⟩ hq h11
