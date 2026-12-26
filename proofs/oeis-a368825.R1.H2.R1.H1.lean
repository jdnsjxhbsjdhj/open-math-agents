import OMAReductions.R_oeis_a368825_R1_H2_R1

-- Step oeis-a368825.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a368825.R1.H2.R1
-- Credit: @seionwon

namespace OMA_oeis_a368825_R1_H2_R1_H1

open OMA.S_oeis_a368825

/- ## 1. Properties of `pf` and witness extraction from `a (n + 1) = m` -/

private lemma pf_eq (k : ℕ) :
    pf k = ∏ p ∈ k.primeFactors, if k.factorization p = 1 then p else 1 := by
  unfold pf
  rw [Finset.prod_filter]

private lemma not_dvd_of_coprime {a b p : ℕ} (h : a.Coprime b) (hp : p.Prime) (ha : p ∣ a) :
    ¬ p ∣ b := fun hb => by
  have hd := Nat.dvd_gcd ha hb
  rw [h] at hd
  exact hp.one_lt.ne' (Nat.dvd_one.mp hd)

private lemma pf_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    pf (a * b) = pf a * pf b := by
  rw [pf_eq, pf_eq, pf_eq, Nat.Coprime.primeFactors_mul h,
    Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpp, hpa, -⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime h hpp hpa), add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpp, hpb, -⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime h.symm hpp hpb), zero_add]

private lemma pf_of_squarefree {k : ℕ} (hk : Squarefree k) : pf k = k := by
  rw [pf_eq]
  have h1 : ∀ p ∈ k.primeFactors, (if k.factorization p = 1 then p else 1) = p := by
    intro p hp
    obtain ⟨hpp, hpk, hk0⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpp.factorization_pos_of_dvd hk0 hpk
    have hle := hk.natFactorization_le_one p
    rw [if_pos (by omega)]
  rw [Finset.prod_congr rfl h1, Nat.prod_primeFactors_of_squarefree hk]

private lemma pf_of_powerful {k : ℕ} (hpow : ∀ p, p.Prime → p ∣ k → p * p ∣ k) : pf k = 1 := by
  rw [pf_eq]
  refine Finset.prod_eq_one fun p hp => ?_
  obtain ⟨hpp, hpk, hk0⟩ := Nat.mem_primeFactors.mp hp
  have h2 : p ^ 2 ∣ k := by rw [sq]; exact hpow p hpp hpk
  have hle : 2 ≤ k.factorization p := (hpp.pow_dvd_iff_le_factorization hk0).mp h2
  rw [if_neg (by omega)]

private lemma a_one : a 1 = 1 := a.eq_2

private lemma a_succ {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = pf (a n + (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact a.eq_3 k

private lemma witness_of_a_succ {n m : ℕ} (hn : 1 ≤ n) (hm : a (n + 1) = m) :
    ∃ b : ℕ, a n + (n + 1) = m * b ∧ m.Coprime b ∧ ∀ p : ℕ, b.factorization p ≠ 1 := by
  set k := a n + (n + 1)
  have hk0 : k ≠ 0 := by omega
  have hm_eq : pf k = m := by rw [← a_succ hn, hm]
  set S := k.primeFactors.filter (fun p => k.factorization p = 1)
  have hmdvd : m ∣ k := by
    rw [← hm_eq, pf]
    have h1 : ∏ p ∈ S, p = ∏ p ∈ S, p ^ k.factorization p :=
      Finset.prod_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp hp).2, pow_one]
    rw [h1]
    have hsub : S ⊆ k.primeFactors := Finset.filter_subset _ _
    have hdvd := Finset.prod_dvd_prod_of_subset S k.primeFactors (fun p => p ^ k.factorization p) hsub
    have hprod : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hk0
    rwa [hprod] at hdvd
  set b := k / m
  have hkb : k = m * b := (Nat.mul_div_cancel' hmdvd).symm
  have hm0 : m ≠ 0 := fun h0 => by rw [h0, zero_mul] at hkb; exact hk0 hkb
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hkb; exact hk0 hkb
  have hmf : ∀ p : ℕ, m.factorization p = if p ∈ S then 1 else 0 := by
    intro p
    rw [← hm_eq, pf]
    have hne : ∀ q ∈ S, q ≠ 0 := fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    by_cases hpS : p ∈ S
    · rw [if_pos hpS, Finset.sum_eq_single p]
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1).factorization_self
      · intro q hq hqp
        have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        rw [hqp'.factorization, Finsupp.single_apply, if_neg hqp]
      · intro hp'; exact (hp' hpS).elim
    · rw [if_neg hpS]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hne' : q ≠ p := fun h => hpS (h ▸ hq)
      rw [hqp'.factorization, Finsupp.single_apply, if_neg hne']
  have hadd : ∀ p : ℕ, k.factorization p = m.factorization p + b.factorization p := fun p => by
    rw [hkb, Nat.factorization_mul hm0 hb0, Finsupp.add_apply]
  refine ⟨b, hkb, ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun p hp hpm hpb => ?_
    have hpos_m := hp.factorization_pos_of_dvd hm0 hpm
    have hpos_b := hp.factorization_pos_of_dvd hb0 hpb
    have hpS : p ∈ S := by
      by_contra hnot
      have := hmf p; rw [if_neg hnot] at this; omega
    have h1 := (Finset.mem_filter.mp hpS).2
    have h2 := hmf p; rw [if_pos hpS] at h2
    have h3 := hadd p
    omega
  · intro p
    have h3 := hadd p
    have h2 := hmf p
    by_cases hpS : p ∈ S
    · rw [if_pos hpS] at h2
      have h1 := (Finset.mem_filter.mp hpS).2
      omega
    · rw [if_neg hpS] at h2
      intro hb1
      have hk1 : k.factorization p = 1 := by omega
      have hp_supp : p ∈ k.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
      rw [Nat.support_factorization] at hp_supp
      exact hpS (Finset.mem_filter.mpr ⟨hp_supp, hk1⟩)

/- ## 2. Primorial `QAll` (product of all 191 primes `≤ 1153`) -/

private def hasDivUpto (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivUpto n f (d + 1)

private lemma hasDivUpto_false {n f d : ℕ} (h : hasDivUpto n f d = false)
    (hf : ∀ k, d ≤ k → k * k ≤ n → k < d + f) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction f generalizing d with
  | zero =>
    intro k hdk hsq
    have := hf k hdk hsq
    omega
  | succ f ih =>
    unfold hasDivUpto at h
    split at h
    · intro k hdk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · split at h
      · simp at h
      · rename_i hle hnd
        intro k hdk hsq
        by_cases hkd : k = d
        · subst hkd
          intro hdvd
          exact hnd (by simp [Nat.mod_eq_zero_of_dvd hdvd])
        · exact ih h (fun m hm hmsq => by have := hf m (by omega) hmsq; omega) k (by omega) hsq

private lemma prime_of_hasDivUpto_false {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 1153)
    (h : hasDivUpto n 35 2 = false) : n.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hn2, fun m hm2 hmn hdvd => ?_⟩
  have hno := hasDivUpto_false h (fun k hk hsq => by nlinarith)
  by_cases hsq : m * m ≤ n
  · exact hno m hm2 hsq hdvd
  · have hm0 : 0 < m := by omega
    have hq : n / m * (n / m) ≤ n := by
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
      have hlt : n / m < m := by nlinarith
      nlinarith
    have hq2 : 2 ≤ n / m := by
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hdvd
      by_contra hlt
      have : n / m ≤ 1 := by omega
      have : m * (n / m) ≤ m * 1 := Nat.mul_le_mul_left m this
      omega
    exact hno (n / m) hq2 hq (Nat.div_dvd_of_dvd hdvd)

private lemma hasDivUpto_true_not_prime {n f d : ℕ} (hd : 2 ≤ d) (h : hasDivUpto n f d = true) :
    ¬ n.Prime := by
  induction f generalizing d with
  | zero => simp [hasDivUpto] at h
  | succ f ih =>
    unfold hasDivUpto at h
    split at h
    · simp at h
    · rename_i hle
      split at h
      · rename_i hmod
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        have hlt : d < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
      · exact ih (by omega) h

private def allPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153]

private def QAll : ℕ := 100170827783160516020927195602424238112707840245321201229994351438692207686493522184814569042682353315165372535425978052770006659336962837513908655230015615187851590374165921682662817413811024967900208589177781798882097306526208167134590426258581098103446716578895678704470876663423671526120467228690264303701683905754282528133598356001098742582509404821835698126231016091198518108222584410545865663528510926918463760431563328701700414587369967698290059957060208183805480959513058109390

private lemma QAll_eq : QAll = allPrimes.prod := by decide +kernel

private lemma allPrimes_check :
    allPrimes.all (fun p => Nat.ble 2 p && Nat.ble p 1153 && !hasDivUpto p 35 2) = true := by
  decide +kernel

private lemma allPrimes_prime : ∀ p ∈ allPrimes, p.Prime := by
  intro p hp
  have hc := List.all_eq_true.mp allPrimes_check p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hc
  exact prime_of_hasDivUpto_false hc.1.1 hc.1.2 hc.2

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isSorted (b :: rest)

private lemma isSorted_pairwise : ∀ L : List ℕ, isSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSorted, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := isSorted_pairwise (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hx)

private lemma allPrimes_sorted : allPrimes.Pairwise (· < ·) :=
  isSorted_pairwise allPrimes (by decide +kernel)

private lemma list_prod_prime_dvd {L : List ℕ} (hL : ∀ q ∈ L, q.Prime) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at hd
    exact (hp.not_dvd_one hd).elim
  | cons q rest ih =>
    simp only [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hpq | hpr
    · have hq := hL q (List.mem_cons_self ..)
      rcases hq.eq_one_or_self_of_dvd p hpq with h1 | rfl
      · exact (hp.ne_one h1).elim
      · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem q (ih (fun x hx => hL x (List.mem_cons_of_mem q hx)) hpr)

private lemma list_prod_squarefree {L : List ℕ} (hL : ∀ q ∈ L, q.Prime)
    (hpair : L.Pairwise (· < ·)) : Squarefree L.prod := by
  induction L with
  | nil => simp
  | cons q rest ih =>
    simp only [List.prod_cons]
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
    have hq := hL q (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.Prime := fun x hx => hL x (List.mem_cons_of_mem q hx)
    have hnd : ¬ q ∣ rest.prod := fun hd => by
      have hmem := list_prod_prime_dvd hrest hq hd
      exact lt_irrefl q (hhead q hmem)
    exact Nat.squarefree_mul_iff.mpr ⟨hq.coprime_iff_not_dvd.mpr hnd, hq.squarefree, ih hrest htail⟩

private lemma QAll_sqfree : Squarefree QAll := by
  rw [QAll_eq]
  exact list_prod_squarefree allPrimes_prime allPrimes_sorted

private lemma allPrimes_cov_check :
    (List.range 1154).all (fun n => Nat.ble n 1 || allPrimes.elem n || hasDivUpto n 35 2) = true := by
  decide +kernel

private lemma QAll_cov {p : ℕ} (hp : p.Prime) (hhi : p ≤ 1153) : p ∣ QAll := by
  have hc := List.all_eq_true.mp allPrimes_cov_check p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Nat.ble_eq, List.elem_eq_mem, decide_eq_true_eq] at hc
  rcases hc with (hle | hmem) | hdiv
  · have := hp.two_le; omega
  · rw [QAll_eq]
    exact List.dvd_prod hmem
  · exact (hasDivUpto_true_not_prime (by omega) hdiv hp).elim

/- ## 3. Native-GMP `Nat.gcd` powerfree oracle `pfRad` and its 40-line proof -/

private def stripRad : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | f + 1, m, h =>
    match Nat.beq (Nat.gcd m h) 1 with
    | true => m
    | false =>
      let d := Nat.gcd m h
      stripRad f (Nat.div m d) d

private lemma stripRad_spec :
    ∀ f m h, 0 < m → m < 2 ^ f → 0 < h →
      let r := stripRad f m h
      ∃ u : ℕ, 0 < r ∧ m = u * r ∧ (∀ p, p.Prime → p ∣ u → p ∣ h) ∧ r.Coprime h
  | 0, m, _, hm, hmb, _ => by
    simp only [pow_zero] at hmb
    omega
  | f + 1, m, h, hm, hmb, hh => by
    unfold stripRad
    dsimp only
    set d := Nat.gcd m h
    by_cases hd1 : d = 1
    · have hbt : Nat.beq d 1 = true := by simp [hd1]
      rw [hbt]
      exact ⟨1, hm, (one_mul m).symm, fun p hp hp1 => (hp.not_dvd_one hp1).elim, hd1⟩
    · have hbf : Nat.beq d 1 = false := by
        cases hb : Nat.beq d 1
        · rfl
        · exact (hd1 (Nat.eq_of_beq_eq_true hb)).elim
      rw [hbf]
      change ∃ u : ℕ, 0 < stripRad f (m / d) d ∧ m = u * stripRad f (m / d) d ∧
        (∀ p, p.Prime → p ∣ u → p ∣ h) ∧ (stripRad f (m / d) d).Coprime h
      have hdm : d ∣ m := Nat.gcd_dvd_left m h
      have hdh : d ∣ h := Nat.gcd_dvd_right m h
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at hdm; exact hm.ne' (Nat.eq_zero_of_zero_dvd hdm))
      have hd2 : 2 ≤ d := by omega
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hm'0 : 0 < m / d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hm'b : m / d < 2 ^ f := by
        rw [pow_succ'] at hmb
        nlinarith
      obtain ⟨u, hr0, hmeq, hu_dvd, hr_cop⟩ := stripRad_spec f (m / d) d hm'0 hm'b hd0
      refine ⟨d * u, hr0, ?_, ?_, ?_⟩
      · rw [mul_assoc, ← hmeq, hmul]
      · intro p hp hpdu
        rcases hp.dvd_mul.mp hpdu with hpd | hpu
        · exact hpd.trans hdh
        · exact (hu_dvd p hp hpu).trans hdh
      · refine Nat.coprime_of_dvd fun p hp hpr hph => ?_
        have hpm : p ∣ m := hpr.trans ⟨d * u, by rw [mul_comm, mul_assoc, ← hmeq, hmul]⟩
        have hpd : p ∣ d := Nat.dvd_gcd hpm hph
        have h1 := Nat.dvd_gcd hpr hpd
        rw [hr_cop] at h1
        exact hp.not_dvd_one h1

private def pfRad (k : ℕ) : ℕ :=
  let g := Nat.gcd k QAll
  let h := Nat.gcd g (Nat.div k g)
  match Nat.beq h 1 with
  | true => k
  | false => stripRad 21 (Nat.div k (Nat.mul h h)) h

private lemma prime_dvd_div_of_sq_dvd {p g k : ℕ} (hp : p.Prime) (hgk : g ∣ k)
    (hpg : p ∣ g) (hnsq : ¬ p * p ∣ g) (hpsq : p * p ∣ k) : p ∣ k / g := by
  obtain ⟨g', rfl⟩ := hpg
  have hndg' : ¬ p ∣ g' := fun hd => hnsq (mul_dvd_mul_left p hd)
  have hmul : p * g' * (k / (p * g')) = k := Nat.mul_div_cancel' hgk
  rw [← hmul, mul_assoc] at hpsq
  have hd : p ∣ g' * (k / (p * g')) := (mul_dvd_mul_iff_left hp.ne_zero).mp hpsq
  exact (hp.dvd_mul.mp hd).resolve_left hndg'

private lemma pfRad_spec {k : ℕ} (hk : 0 < k) (hkb : k ≤ 1329408) : pf k = pfRad k := by
  unfold pfRad
  dsimp only
  set g := Nat.gcd k QAll
  set h := Nat.gcd g (k / g)
  change pf k = match Nat.beq h 1 with | true => k | false => stripRad 21 (k / (h * h)) h
  have hgk : g ∣ k := Nat.gcd_dvd_left k QAll
  have hgQ : g ∣ QAll := Nat.gcd_dvd_right k QAll
  have hg_sqfree : Squarefree g := QAll_sqfree.squarefree_of_dvd hgQ
  have hhg : h ∣ g := Nat.gcd_dvd_left g (k / g)
  have hhdiv : h ∣ k / g := Nat.gcd_dvd_right g (k / g)
  have hh_char : ∀ p : ℕ, p.Prime → (p ∣ h ↔ p * p ∣ k) := by
    intro p hp
    constructor
    · intro hph
      have hmul : g * (k / g) = k := Nat.mul_div_cancel' hgk
      rw [← hmul]
      exact mul_dvd_mul (hph.trans hhg) (hph.trans hhdiv)
    · intro hpsq
      have hp1153 : p ≤ 1153 := by
        have hle := Nat.le_of_dvd hk hpsq
        nlinarith
      have hpQ : p ∣ QAll := QAll_cov hp hp1153
      have hpg : p ∣ g := Nat.dvd_gcd ((dvd_mul_right p p).trans hpsq) hpQ
      have hnsq : ¬ p * p ∣ g := fun h2 => hp.not_isUnit (hg_sqfree p h2)
      exact Nat.dvd_gcd hpg (prime_dvd_div_of_sq_dvd hp hgk hpg hnsq hpsq)
  by_cases hh1 : h = 1
  · have hbt : Nat.beq h 1 = true := by simp [hh1]
    rw [hbt]
    dsimp only
    apply pf_of_squarefree
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpsq
    have hph := (hh_char p hp).mpr hpsq
    rw [hh1] at hph
    exact hp.not_dvd_one hph
  · have hbf : Nat.beq h 1 = false := by
      cases hb : Nat.beq h 1
      · rfl
      · exact (hh1 (Nat.eq_of_beq_eq_true hb)).elim
    rw [hbf]
    dsimp only
    have hh2k : h * h ∣ k := by
      have hmul : g * (k / g) = k := Nat.mul_div_cancel' hgk
      rw [← hmul]
      exact mul_dvd_mul hhg hhdiv
    have hkmul : h * h * (k / (h * h)) = k := Nat.mul_div_cancel' hh2k
    have hh0 : 0 < h := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_mul] at hkmul; omega)
    have hm0 : 0 < k / (h * h) := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hkmul; omega)
    have hmb : k / (h * h) < 2 ^ 21 := by
      have hle : k / (h * h) ≤ k := Nat.div_le_self k (h * h)
      omega
    obtain ⟨u, hr0, hmeq, hu_dvd, hr_cop⟩ := stripRad_spec 21 (k / (h * h)) h hm0 hmb hh0
    set r := stripRad 21 (k / (h * h)) h
    set U := h * h * u
    have hkeq : k = U * r := by
      calc k = h * h * (k / (h * h)) := hkmul.symm
        _ = h * h * (u * r) := by rw [hmeq]
        _ = U * r := by ring
    have hU0 : U ≠ 0 := fun h0 => by rw [h0, zero_mul] at hkeq; omega
    have hU_dvd : ∀ p, p.Prime → p ∣ U → p ∣ h := by
      intro p hp hpU
      rcases hp.dvd_mul.mp hpU with hph2 | hpu
      · rcases hp.dvd_mul.mp hph2 with h1 | h2 <;> assumption
      · exact hu_dvd p hp hpu
    have hcop : U.Coprime r := by
      refine Nat.coprime_of_dvd fun p hp hpU hpr => ?_
      have hph := hU_dvd p hp hpU
      have h1 := Nat.dvd_gcd hpr hph
      rw [hr_cop] at h1
      exact hp.not_dvd_one h1
    have hU_pow : ∀ p, p.Prime → p ∣ U → p * p ∣ U := by
      intro p hp hpU
      have hph := hU_dvd p hp hpU
      exact (mul_dvd_mul hph hph).trans (dvd_mul_right (h * h) u)
    have hr_sqfree : Squarefree r := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpr2
      have hpk2 : p * p ∣ k := hpr2.trans ⟨U, by rw [hkeq, mul_comm]⟩
      have hph := (hh_char p hp).mpr hpk2
      have hpr := (dvd_mul_right p p).trans hpr2
      have h1 := Nat.dvd_gcd hpr hph
      rw [hr_cop] at h1
      exact hp.not_dvd_one h1
    rw [hkeq, pf_mul hU0 hr0.ne' hcop, pf_of_powerful hU_pow, pf_of_squarefree hr_sqfree, one_mul]

/- ## 4. Strict binary-split walk `scanD` and 26 verified chunks (`n = 1..191616`) -/

private def scanD : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | 0, n, v, L =>
    let k := Nat.add v (Nat.add n 1)
    match Nat.ble k 1329408 with
    | false => none
    | true =>
      let v' := pfRad k
      match Nat.beq v' 0 with
      | true => none
      | false =>
        match L with
        | [] => some (v', [])
        | (m, n0) :: rest =>
          match Nat.beq n0 n with
          | true =>
            match Nat.beq v' m with
            | true => some (v', rest)
            | false => some (v', (m, n0) :: rest)
          | false => some (v', (m, n0) :: rest)
  | d + 1, n, v, L =>
    match scanD d n v L with
    | none => none
    | some (v1, L1) =>
      match Nat.beq v1 0 with
      | true => none
      | false =>
        match L1 with
        | [] => scanD d (Nat.add n (Nat.pow 2 d)) v1 []
        | x :: xs => scanD d (Nat.add n (Nat.pow 2 d)) v1 (x :: xs)

private lemma scanD_spec (d : ℕ) :
    ∀ n v L v' L', scanD d n v L = some (v', L') → 1 ≤ n → a n = v →
      a (n + 2 ^ d) = v' ∧ ∀ p ∈ L, p ∈ L' ∨ (1 ≤ p.2 ∧ a (p.2 + 1) = p.1) := by
  induction d with
  | zero =>
    intro n v L v' L' h hn hv
    simp only [scanD] at h
    set k := Nat.add v (Nat.add n 1)
    cases hle : Nat.ble k 1329408
    · rw [hle] at h; simp at h
    · rw [hle] at h
      have hkb : k ≤ 1329408 := Nat.ble_eq.mp hle
      set w := pfRad k
      cases hw0 : Nat.beq w 0
      · rw [hw0] at h
        have haw : a (n + 1) = w := by
          rw [a_succ hn, hv]
          exact pfRad_spec (by omega) hkb
        cases L with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simpa using haw, fun p hp => by simp at hp⟩
        | cons hd rest =>
          rcases hd with ⟨m, n0⟩
          dsimp only at h
          cases h1 : Nat.beq n0 n
          · rw [h1] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by simpa using haw, fun p hp => Or.inl hp⟩
          · rw [h1] at h
            cases h2 : Nat.beq w m
            · rw [h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨by simpa using haw, fun p hp => Or.inl hp⟩
            · rw [h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hn0 : n0 = n := Nat.eq_of_beq_eq_true h1
              have hwm : w = m := Nat.eq_of_beq_eq_true h2
              subst hn0; subst hwm
              refine ⟨by simpa using haw, fun p hp => ?_⟩
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hmem
              · exact Or.inr ⟨hn, haw⟩
              · exact Or.inl hmem
      · rw [hw0] at h; simp at h
  | succ d ih =>
    intro n v L v' L' h hn hv
    simp only [scanD] at h
    cases h1 : scanD d n v L with
    | none => rw [h1] at h; simp at h
    | some p1 =>
      rw [h1] at h
      rcases p1 with ⟨v1, L1⟩
      dsimp only at h
      cases hv1 : Nat.beq v1 0
      · rw [hv1] at h
        have hstep : scanD d (Nat.add n (Nat.pow 2 d)) v1 L1 = some (v', L') := by
          cases L1 <;> exact h
        obtain ⟨ha1, hL1⟩ := ih n v L v1 L1 h1 hn hv
        obtain ⟨ha2, hL2⟩ := ih (n + 2 ^ d) v1 L1 v' L' hstep (Nat.le_add_right_of_le hn) ha1
        refine ⟨?_, ?_⟩
        · have hpow : n + 2 ^ d + 2 ^ d = n + 2 ^ (d + 1) := by ring
          rwa [← hpow]
        · intro p hp
          rcases hL1 p hp with hmem | hok
          · exact hL2 p hmem
          · exact Or.inr hok
      · rw [hv1] at h; simp at h

private lemma chunkD {d n v v' : ℕ} {L : List (ℕ × ℕ)}
    (h : scanD d n v L = some (v', [])) (hn : 1 ≤ n) (hv : a n = v) :
    a (n + 2 ^ d) = v' ∧ ∀ p ∈ L, 1 ≤ p.2 ∧ a (p.2 + 1) = p.1 := by
  obtain ⟨h1, h2⟩ := scanD_spec d n v L v' [] h hn hv
  exact ⟨h1, fun p hp => (h2 p hp).resolve_left (by simp)⟩

private def L0 : List (ℕ × ℕ) := [(301, 61), (367, 92), (461, 93), (353, 117), (334, 140), (406, 143), (551, 144), (359, 147), (446, 174), (362, 180), (370, 184), (326, 186), (514, 187), (463, 191), (430, 194), (305, 198), (505, 199), (313, 206), (521, 207), (302, 218), (542, 228), (518, 232), (317, 239), (506, 243), (311, 246), (559, 247), (538, 252), (329, 259), (590, 260), (383, 263), (534, 266), (389, 269), (437, 271), (398, 274), (377, 278), (354, 280), (442, 282), (577, 285), (401, 291), (433, 298), (470, 302), (391, 304), (527, 309), (563, 315), (373, 317), (493, 319), (394, 322), (503, 335), (443, 337), (431, 343), (547, 350), (511, 371), (595, 373), (535, 379), (371, 389), (469, 395), (478, 398), (515, 409), (543, 423), (427, 425), (553, 433), (473, 437), (497, 439), (345, 441), (591, 448), (457, 455), (455, 477), (421, 484), (419, 490), (498, 494), (510, 507), (519, 513), (579, 516), (533, 527), (537, 535), (403, 537), (587, 547), (574, 550), (569, 565), (491, 589), (465, 618), (557, 637), (395, 640), (331, 658), (413, 660), (335, 669), (517, 689), (451, 716), (565, 742), (341, 753), (409, 765), (385, 768), (479, 948), (323, 968), (471, 1054), (397, 1090), (429, 1102), (309, 1108), (573, 1122), (583, 1154), (467, 1177), (314, 1179), (337, 1205), (349, 1240), (347, 1306), (561, 1401), (541, 1418), (439, 1478), (381, 1500), (382, 1582), (435, 1590), (499, 1644), (357, 1689), (453, 1796), (483, 1920), (319, 1983), (523, 2014), (482, 2022), (555, 2029), (562, 2102), (502, 2247), (303, 2298), (310, 2550), (411, 2566), (485, 2585), (393, 2770), (374, 2880), (407, 2881), (415, 3039), (487, 3044), (399, 3126), (422, 3211), (410, 3354), (481, 3806), (545, 3873), (599, 3922), (586, 4136), (571, 4434), (426, 4668), (418, 4840), (509, 4951), (530, 4971), (307, 5049), (593, 5055), (365, 5610), (355, 6094), (358, 6434), (458, 6538), (339, 6751), (379, 6929), (597, 7065), (366, 7075), (445, 7857)]
private def L1 : List (ℕ × ℕ) := [(494, 8703), (321, 8994), (447, 9139), (417, 9234), (554, 9442), (581, 9824), (449, 10739), (454, 11275), (501, 11638), (526, 12187), (489, 12510), (322, 12908), (346, 13823), (582, 14547), (327, 15728)]
private def L2 : List (ℕ × ℕ) := [(386, 18902), (589, 19393), (434, 21698)]
private def L3 : List (ℕ × ℕ) := [(402, 24600), (438, 25938), (566, 30066)]
private def L4 : List (ℕ × ℕ) := [(598, 33056), (462, 40030)]
private def L5 : List (ℕ × ℕ) := [(466, 41532), (318, 44530)]
private def L7 : List (ℕ × ℕ) := [(570, 64110)]
private def L8 : List (ℕ × ℕ) := [(546, 70119)]
private def L16 : List (ℕ × ℕ) := [(390, 131536)]
private def L19 : List (ℕ × ℕ) := [(330, 157332)]
private def L25 : List (ℕ × ℕ) := [(474, 191610)]

private lemma s0 : scanD 13 1 1 L0 = some (2561, []) := by decide +kernel
private lemma s1 : scanD 13 8193 2561 L1 = some (17034, []) := by decide +kernel
private lemma s2 : scanD 13 16385 17034 L2 = some (3189, []) := by decide +kernel
private lemma s3 : scanD 13 24577 3189 L3 = some (71174, []) := by decide +kernel
private lemma s4 : scanD 13 32769 71174 L4 = some (2245, []) := by decide +kernel
private lemma s5 : scanD 13 40961 2245 L5 = some (135242, []) := by decide +kernel
private lemma s6 : scanD 13 49153 135242 [] = some (299, []) := by decide +kernel
private lemma s7 : scanD 13 57345 299 L7 = some (367, []) := by decide +kernel
private lemma s8 : scanD 13 65537 367 L8 = some (175866, []) := by decide +kernel
private lemma s9 : scanD 13 73729 175866 [] = some (230974, []) := by decide +kernel
private lemma s10 : scanD 13 81921 230974 [] = some (45349, []) := by decide +kernel
private lemma s11 : scanD 13 90113 45349 [] = some (273414, []) := by decide +kernel
private lemma s12 : scanD 13 98305 273414 [] = some (74731, []) := by decide +kernel
private lemma s13 : scanD 13 106497 74731 [] = some (445303, []) := by decide +kernel
private lemma s14 : scanD 13 114689 445303 [] = some (568787, []) := by decide +kernel
private lemma s15 : scanD 13 122881 568787 [] = some (53273, []) := by decide +kernel
private lemma s16 : scanD 13 131073 53273 L16 = some (2567, []) := by decide +kernel
private lemma s17 : scanD 13 139265 2567 [] = some (475223, []) := by decide +kernel
private lemma s18 : scanD 13 147457 475223 [] = some (579442, []) := by decide +kernel
private lemma s19 : scanD 13 155649 579442 L19 = some (13085, []) := by decide +kernel
private lemma s20 : scanD 13 163841 13085 [] = some (86621, []) := by decide +kernel
private lemma s21 : scanD 13 172033 86621 [] = some (843827, []) := by decide +kernel
private lemma s22 : scanD 13 180225 843827 [] = some (24069, []) := by decide +kernel
private lemma s23 : scanD 11 188417 24069 [] = some (658851, []) := by decide +kernel
private lemma s24 : scanD 10 190465 658851 [] = some (390554, []) := by decide +kernel
private lemma s25 : scanD 7 191489 390554 L25 = some (431166, []) := by decide +kernel

private def Lall : List (ℕ × ℕ) := L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L7 ++ L8 ++ L16 ++ L19 ++ L25

private lemma all_ok : ∀ p ∈ Lall, 1 ≤ p.2 ∧ a (p.2 + 1) = p.1 := by
  obtain ⟨e0, h0⟩ := chunkD s0 le_rfl a_one
  obtain ⟨e1, h1⟩ := chunkD s1 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e0)
  obtain ⟨e2, h2⟩ := chunkD s2 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e1)
  obtain ⟨e3, h3⟩ := chunkD s3 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e2)
  obtain ⟨e4, h4⟩ := chunkD s4 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e3)
  obtain ⟨e5, h5⟩ := chunkD s5 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e4)
  obtain ⟨e6, h6⟩ := chunkD s6 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e5)
  obtain ⟨e7, h7⟩ := chunkD s7 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e6)
  obtain ⟨e8, h8⟩ := chunkD s8 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e7)
  obtain ⟨e9, h9⟩ := chunkD s9 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e8)
  obtain ⟨e10, h10⟩ := chunkD s10 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e9)
  obtain ⟨e11, h11⟩ := chunkD s11 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e10)
  obtain ⟨e12, h12⟩ := chunkD s12 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e11)
  obtain ⟨e13, h13⟩ := chunkD s13 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e12)
  obtain ⟨e14, h14⟩ := chunkD s14 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e13)
  obtain ⟨e15, h15⟩ := chunkD s15 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e14)
  obtain ⟨e16, h16⟩ := chunkD s16 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e15)
  obtain ⟨e17, h17⟩ := chunkD s17 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e16)
  obtain ⟨e18, h18⟩ := chunkD s18 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e17)
  obtain ⟨e19, h19⟩ := chunkD s19 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e18)
  obtain ⟨e20, h20⟩ := chunkD s20 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e19)
  obtain ⟨e21, h21⟩ := chunkD s21 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e20)
  obtain ⟨e22, h22⟩ := chunkD s22 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e21)
  obtain ⟨e23, h23⟩ := chunkD s23 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e22)
  obtain ⟨e24, h24⟩ := chunkD s24 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e23)
  obtain ⟨e25, h25⟩ := chunkD s25 (by omega) (by simpa only [Nat.reduceAdd, Nat.reducePow] using e24)
  intro p hp
  simp only [Lall, List.mem_append] at hp
  rcases hp with (((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp
  exacts [h0 p hp, h1 p hp, h2 p hp, h3 p hp, h4 p hp, h5 p hp, h7 p hp, h8 p hp, h16 p hp, h19 p hp, h25 p hp]

private def nsq (m : ℕ) : Bool := (List.range 25).any (fun d => Nat.ble 2 d && m % (d * d) == 0)

private def cov (m : ℕ) : Bool := Lall.any (fun p => p.1 == m)

private lemma table_check :
    (List.range 300).all (fun i => nsq (301 + i) || cov (301 + i)) = true := by
  decide +kernel

end OMA_oeis_a368825_R1_H2_R1_H1

open OMA_oeis_a368825_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a368825_R1_H2_R1.H1 := by
  intro m hlo hhi hsq
  have ht := List.all_eq_true.mp table_check (m - 301) (List.mem_range.mpr (by omega))
  have hm_eq : 301 + (m - 301) = m := by omega
  rw [hm_eq, Bool.or_eq_true] at ht
  rcases ht with hnsq | hcov
  · exfalso
    simp only [nsq, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hnsq
    obtain ⟨d, -, hd2, hdm⟩ := hnsq
    have hunit := hsq d (Nat.dvd_of_mod_eq_zero hdm)
    rw [Nat.isUnit_iff] at hunit
    omega
  · simp only [cov, List.any_eq_true, beq_iff_eq] at hcov
    obtain ⟨p, hp, rfl⟩ := hcov
    obtain ⟨hn, ha⟩ := all_ok p hp
    obtain ⟨b, heq, hcop, hfac⟩ := witness_of_a_succ hn ha
    exact ⟨p.2, b, hn, heq, hcop, hfac⟩
