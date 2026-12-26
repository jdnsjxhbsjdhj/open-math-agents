import OMAReductions.R_oeis_a305058_R1_H2_R1

/-!
Prove `OMA.R_oeis_a305058_R1_H2_R1.H1`:
for every `t ≤ 300` with `4 ∣ t` and `IsTerm t`, there exists `u` with `t < u`, `t ∣ u`,
and `IsTerm u`.

For any `0 < t ≤ 1800`, we prove `IsTerm t ↔ divCount t = phiCount (candPrimes t) t`, where:
- `divCount t` counts divisors of `t` by pairing `d` and `t / d` with `d ≤ 42`;
- `candPrimes t` collects all primes `p` with `p - 1 ∣ t` (without duplicates);
- `phiCount ps t` counts positive integers `m` with `m.totient = t` and all prime factors in `ps`.

A single kernel check then verifies that among `0 < t ≤ 300` with `4 ∣ t`, `IsTerm t` holds
only for `t ∈ {12, 80, 160}`, and that `IsTerm` holds for `u = 312, 160, 1760` respectively.
-/

namespace OMA_a305058_R1_H2_R1_H1

open OMA.S_oeis_a305058 (IsTerm)

private def isPrimeLe1801 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41].all fun q =>
    if q * q ≤ n then n % q != 0 else true

private lemma isPrimeLe1801_iff {n : ℕ} (hle : n ≤ 1801) :
    isPrimeLe1801 n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeLe1801 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with ⟨hge2, hdiv⟩
    by_contra hnp
    have hmin : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hlt43 : n.minFac < 43 := by nlinarith
    have hmem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ) := by
      have hge := hmin.two_le
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hd2 : n.minFac % 2 = 0
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmin).mp (Nat.dvd_of_mod_eq_zero hd2)).symm
      by_cases hd3 : n.minFac % 3 = 0
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hmin).mp (Nat.dvd_of_mod_eq_zero hd3)).symm)
      by_cases hd5 : n.minFac % 5 = 0
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hmin).mp (Nat.dvd_of_mod_eq_zero hd5)).symm))
      have hrem : ∀ k ∈ List.range 43,
          (2 ≤ k && k % 2 != 0 && k % 3 != 0 && k % 5 != 0) = true →
          k ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ) := by decide
      have hm := hrem n.minFac (List.mem_range.mpr hlt43) (by
        simp [hge, hd3, hd5]; omega)
      exact Or.inr (Or.inr (Or.inr (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm)))
    have hnd := hdiv n.minFac hmem
    simp only [hsq, ↓reduceIte, bne_iff_ne, ne_eq] at hnd
    exact hnd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    unfold isPrimeLe1801
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hp.two_le, fun q hq => ?_⟩
    split_ifs with hsq
    · simp only [bne_iff_ne, ne_eq]
      intro hmod
      have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hq2 : 2 ≤ q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        omega
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | heq
      · omega
      · nlinarith
    · rfl

private def divPairList (t : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let d := k + 1
    let rest := divPairList t k
    if t % d = 0 then
      if d * d < t then d :: (t / d) :: rest
      else if d * d = t then d :: rest
      else rest
    else rest

private lemma mem_divPairList_iff {t k x : ℕ} (ht : 0 < t) :
    x ∈ divPairList t k ↔ x ∣ t ∧ (x ≤ k ∨ (t / x ≤ k ∧ x * (t / x) = t ∧ t / x < x)) := by
  induction k with
  | zero =>
    simp only [divPairList, List.not_mem_nil, false_iff, not_and]
    intro hd
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hd ht
    have hqpos : 0 < t / x := Nat.div_pos (Nat.le_of_dvd ht hd) hxpos
    omega
  | succ k ih =>
    simp only [divPairList]
    split_ifs with hmod hlt heq
    · have hdvd : k + 1 ∣ t := Nat.dvd_of_mod_eq_zero hmod
      have hmul : (k + 1) * (t / (k + 1)) = t := Nat.mul_div_cancel' hdvd
      have hdpos : 0 < k + 1 := Nat.succ_pos k
      have hlt_q : k + 1 < t / (k + 1) := by nlinarith
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ⟨hx, hside⟩)
        · exact ⟨hdvd, Or.inl le_rfl⟩
        · refine ⟨Nat.div_dvd_of_dvd hdvd, Or.inr ⟨?_, ?_, ?_⟩⟩
          · rw [Nat.div_div_self hdvd ht.ne']
          · rw [Nat.div_div_self hdvd ht.ne', mul_comm, hmul]
          · rw [Nat.div_div_self hdvd ht.ne']; exact hlt_q
        · exact ⟨hx, hside.elim (fun h => Or.inl (by omega)) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨by omega, h2, h3⟩)⟩
      · rintro ⟨hx, hside⟩
        rcases hside with hle | ⟨hqle, hxm, hqltx⟩
        · by_cases hxk : x = k + 1
          · exact Or.inl hxk
          · exact Or.inr (Or.inr ⟨hx, Or.inl (by omega)⟩)
        · by_cases hqk : t / x = k + 1
          · right; left
            have h1 : (k + 1) * x = t := by rw [← hqk, mul_comm, hxm]
            rw [← hmul] at h1
            exact Nat.eq_of_mul_eq_mul_left hdpos h1
          · exact Or.inr (Or.inr ⟨hx, Or.inr ⟨by omega, hxm, hqltx⟩⟩)
    · have hdvd : k + 1 ∣ t := Nat.dvd_of_mod_eq_zero hmod
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hx, hside⟩)
        · exact ⟨hdvd, Or.inl le_rfl⟩
        · exact ⟨hx, hside.elim (fun h => Or.inl (by omega)) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨by omega, h2, h3⟩)⟩
      · rintro ⟨hx, hside⟩
        rcases hside with hle | ⟨hqle, hxm, hqltx⟩
        · by_cases hxk : x = k + 1
          · exact Or.inl hxk
          · exact Or.inr ⟨hx, Or.inl (by omega)⟩
        · by_cases hqk : t / x = k + 1
          · left
            rw [hqk] at hxm hqltx
            nlinarith
          · exact Or.inr ⟨hx, Or.inr ⟨by omega, hxm, hqltx⟩⟩
    · rw [ih]
      constructor
      · rintro ⟨hx, hside⟩
        exact ⟨hx, hside.elim (fun h => Or.inl (by omega)) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨by omega, h2, h3⟩)⟩
      · rintro ⟨hx, hside⟩
        have hgt : t < (k + 1) * (k + 1) := by omega
        rcases hside with hle | ⟨hqle, hxm, hqltx⟩
        · by_cases hxk : x = k + 1
          · subst hxk
            have hxm' : (k + 1) * (t / (k + 1)) = t := Nat.mul_div_cancel' hx
            have hqlt : t / (k + 1) < k + 1 := by nlinarith
            exact ⟨hx, Or.inr ⟨by omega, hxm', hqlt⟩⟩
          · exact ⟨hx, Or.inl (by omega)⟩
        · by_cases hqk : t / x = k + 1
          · rw [hqk] at hxm hqltx; nlinarith
          · exact ⟨hx, Or.inr ⟨by omega, hxm, hqltx⟩⟩
    · rw [ih]
      constructor
      · rintro ⟨hx, hside⟩
        exact ⟨hx, hside.elim (fun h => Or.inl (by omega)) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨by omega, h2, h3⟩)⟩
      · rintro ⟨hx, hside⟩
        rcases hside with hle | ⟨hqle, hxm, hqltx⟩
        · by_cases hxk : x = k + 1
          · subst hxk; exact absurd (Nat.mod_eq_zero_of_dvd hx) hmod
          · exact ⟨hx, Or.inl (by omega)⟩
        · by_cases hqk : t / x = k + 1
          · rw [hqk] at hxm
            have : k + 1 ∣ t := ⟨x, by linarith⟩
            exact absurd (Nat.mod_eq_zero_of_dvd this) hmod
          · exact ⟨hx, Or.inr ⟨by omega, hxm, hqltx⟩⟩

private lemma divPairList_nodup {t k : ℕ} (ht : 0 < t) : (divPairList t k).Nodup := by
  induction k with
  | zero => simp [divPairList]
  | succ k ih =>
    simp only [divPairList]
    split_ifs with hmod hlt heq
    · have hdvd : k + 1 ∣ t := Nat.dvd_of_mod_eq_zero hmod
      have hmul : (k + 1) * (t / (k + 1)) = t := Nat.mul_div_cancel' hdvd
      have hlt_q : k + 1 < t / (k + 1) := by nlinarith
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ih⟩⟩
      · intro hmem
        simp only [List.mem_cons, mem_divPairList_iff ht] at hmem
        rcases hmem with heq' | ⟨_, hside⟩
        · omega
        · rcases hside with hle | ⟨hqle, hxm, hqltx⟩
          · omega
          · rw [← hmul] at hxm
            have h1 : k + 1 < t / (k + 1) := hlt_q
            nlinarith
      · intro hmem
        rw [mem_divPairList_iff ht] at hmem
        rcases hmem with ⟨_, hside⟩
        rcases hside with hle | ⟨hqle, hxm, hqltx⟩
        · omega
        · have : t / (t / (k + 1)) = k + 1 := Nat.div_div_self hdvd ht.ne'
          omega
    · refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      rw [mem_divPairList_iff ht] at hmem
      rcases hmem with ⟨_, hside⟩
      rcases hside with hle | ⟨hqle, hxm, hqltx⟩
      · omega
      · nlinarith
    · exact ih
    · exact ih

private def divPairCount (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let d := k + 1
    divPairCount t k +
      if t % d = 0 then
        if d * d < t then 2 else if d * d = t then 1 else 0
      else 0

private lemma divPairList_length (t k : ℕ) : (divPairList t k).length = divPairCount t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [divPairList, divPairCount]
    split_ifs <;> simp [ih]

private lemma mem_divPairList_42_iff {t x : ℕ} (ht : 0 < t) (hle : t ≤ 1800) :
    x ∈ divPairList t 42 ↔ x ∈ t.divisors := by
  rw [mem_divPairList_iff ht, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, _⟩; exact ⟨hd, ht.ne'⟩
  · rintro ⟨hd, _⟩
    refine ⟨hd, ?_⟩
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hd ht
    have hmul : x * (t / x) = t := Nat.mul_div_cancel' hd
    by_cases hx42 : x ≤ 42
    · exact Or.inl hx42
    · right
      have hq42 : t / x ≤ 42 := by nlinarith
      exact ⟨hq42, hmul, by nlinarith⟩

private lemma divisors_card_eq {t : ℕ} (ht : 0 < t) (hle : t ≤ 1800) :
    t.divisors.card = divPairCount t 42 := by
  have heq : t.divisors = (divPairList t 42).toFinset := by
    ext x
    rw [List.mem_toFinset, mem_divPairList_42_iff ht hle]
  rw [heq, List.toFinset_card_of_nodup (divPairList_nodup ht), divPairList_length]

private def candPrimes (t : ℕ) : List ℕ :=
  ((divPairList t 42).map (· + 1)).filter isPrimeLe1801

private lemma candPrimes_nodup {t : ℕ} (ht : 0 < t) : (candPrimes t).Nodup := by
  apply List.Nodup.filter
  exact (divPairList_nodup ht).map (fun _ _ h => Nat.succ.inj h)

private lemma mem_candPrimes_iff {t p : ℕ} (ht : 0 < t) (hle : t ≤ 1800) :
    p ∈ candPrimes t ↔ p.Prime ∧ p - 1 ∣ t := by
  unfold candPrimes
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hpb⟩
    rw [mem_divPairList_42_iff ht hle, Nat.mem_divisors] at hd
    have hple : d + 1 ≤ 1801 := by
      have := Nat.le_of_dvd ht hd.1
      omega
    exact ⟨(isPrimeLe1801_iff hple).mp hpb, by simpa using hd.1⟩
  · rintro ⟨hp, hdvd⟩
    have hple : p ≤ 1801 := by
      have := Nat.le_of_dvd ht hdvd
      omega
    refine ⟨⟨p - 1, ?_, by have := hp.two_le; omega⟩, (isPrimeLe1801_iff hple).mpr hp⟩
    rw [mem_divPairList_42_iff ht hle, Nat.mem_divisors]
    exact ⟨hdvd, ht.ne'⟩

private def expandPowCount (p : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r => f r + if r % p = 0 then expandPowCount p f fuel (r / p) else 0

private def phiCount : List ℕ → ℕ → ℕ
  | [], rem => if rem == 1 then 1 else 0
  | p :: ps, rem =>
    phiCount ps rem +
      if rem % (p - 1) == 0 then
        expandPowCount p (phiCount ps) 12 (rem / (p - 1))
      else 0

private def expandPowList (p : ℕ) (f : ℕ → List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, pe, r =>
    (f r).map (pe * ·) ++
      if r % p = 0 then expandPowList p f fuel (pe * p) (r / p) else []

private def phiList : List ℕ → ℕ → List ℕ
  | [], rem => if rem == 1 then [1] else []
  | p :: ps, rem =>
    phiList ps rem ++
      if rem % (p - 1) == 0 then
        expandPowList p (phiList ps) 12 p (rem / (p - 1))
      else []

private lemma expandPowList_length (p : ℕ) (f : ℕ → List ℕ) (g : ℕ → ℕ)
    (hfg : ∀ r, (f r).length = g r) (fuel pe r : ℕ) :
    (expandPowList p f fuel pe r).length = expandPowCount p g fuel r := by
  induction fuel generalizing pe r with
  | zero => simp [expandPowList, expandPowCount]
  | succ fuel ih =>
    simp only [expandPowList, expandPowCount, List.length_append, List.length_map, hfg]
    split_ifs <;> simp [ih]

private lemma phiList_length (ps : List ℕ) (rem : ℕ) :
    (phiList ps rem).length = phiCount ps rem := by
  induction ps generalizing rem with
  | nil =>
    simp only [phiList, phiCount]
    split_ifs <;> rfl
  | cons p ps ih =>
    simp only [phiList, phiCount, List.length_append]
    congr 1
    · exact ih rem
    · split_ifs
      · exact expandPowList_length p (phiList ps) (phiCount ps) ih 12 p (rem / (p - 1))
      · rfl

private lemma expandPowList_zero_of {p : ℕ} {f : ℕ → List ℕ} (hf0 : f 0 = []) (fuel pe : ℕ) :
    expandPowList p f fuel pe 0 = [] := by
  induction fuel generalizing pe with
  | zero => rfl
  | succ fuel ih =>
    simp [expandPowList, hf0, ih]

private lemma phiList_zero (ps : List ℕ) : phiList ps 0 = [] := by
  induction ps with
  | nil => simp [phiList]
  | cons p ps ih =>
    simp [phiList, ih, expandPowList_zero_of ih]

private lemma expandPowList_spec {p : ℕ} (hp : p.Prime) {ps : List ℕ} (hpns : p ∉ ps)
    (hspec : ∀ r x, x ∈ phiList ps r → 0 < x ∧ x.totient = r ∧ ∀ q ∈ x.primeFactors, q ∈ ps)
    {fuel a r x : ℕ} (hx : x ∈ expandPowList p (phiList ps) fuel (p ^ (a + 1)) r) :
    0 < x ∧ x.totient = p ^ a * (p - 1) * r ∧
      p ^ (a + 1) ∣ x ∧ (∀ q ∈ x.primeFactors, q ∈ p :: ps) := by
  induction fuel generalizing a r with
  | zero => simp [expandPowList] at hx
  | succ fuel ih =>
    simp only [expandPowList, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩ | hrec
    · obtain ⟨hkpos, hktot, hkpf⟩ := hspec r k hk
      have hcop : Nat.Coprime (p ^ (a + 1)) k := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hd
        exact hpns (hkpf p (Nat.mem_primeFactors.mpr ⟨hp, hd, hkpos.ne'⟩))
      refine ⟨mul_pos (pow_pos hp.pos _) hkpos, ?_, dvd_mul_right _ _, ?_⟩
      · rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (Nat.succ_pos a), hktot]
        simp
      · intro q hq
        rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hkpos.ne', Finset.mem_union] at hq
        rcases hq with hqp | hqk
        · rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero a) hp, Finset.mem_singleton] at hqp
          simp [hqp]
        · exact List.mem_cons_of_mem p (hkpf q hqk)
    · split_ifs at hrec with hmod
      · have hd : p ∣ r := Nat.dvd_of_mod_eq_zero hmod
        have hmul : p * (r / p) = r := Nat.mul_div_cancel' hd
        obtain ⟨hxpos, hxtot, hxdvd, hxpf⟩ := ih (a := a + 1) (r := r / p) (by
          simpa [pow_succ] using hrec)
        refine ⟨hxpos, ?_, (pow_dvd_pow p (Nat.le_succ _)).trans hxdvd, hxpf⟩
        rw [hxtot, pow_succ]
        calc p ^ a * p * (p - 1) * (r / p)
            = p ^ a * (p - 1) * (p * (r / p)) := by ring
          _ = p ^ a * (p - 1) * r := by rw [hmul]
      · simp at hrec

private lemma phiList_spec {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    {rem x : ℕ} (hx : x ∈ phiList ps rem) :
    0 < x ∧ x.totient = rem ∧ ∀ q ∈ x.primeFactors, q ∈ ps := by
  induction ps generalizing rem x with
  | nil =>
    simp only [phiList] at hx
    split_ifs at hx with h1
    · simp only [beq_iff_eq] at h1
      subst h1
      simp only [List.mem_singleton] at hx
      subst hx
      simp
    · simp at hx
  | cons p ps ih =>
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hnd' : ps.Nodup := hnd.of_cons
    have hpns : p ∉ ps := (List.nodup_cons.mp hnd).1
    simp only [phiList, List.mem_append] at hx
    rcases hx with hskip | htake
    · obtain ⟨h1, h2, h3⟩ := ih hps' hnd' hskip
      exact ⟨h1, h2, fun q hq => List.mem_cons_of_mem p (h3 q hq)⟩
    · split_ifs at htake with hmod
      · simp only [beq_iff_eq] at hmod
        have hd : p - 1 ∣ rem := Nat.dvd_of_mod_eq_zero hmod
        have hmul : (p - 1) * (rem / (p - 1)) = rem := Nat.mul_div_cancel' hd
        have htake' : x ∈ expandPowList p (phiList ps) 12 (p ^ (0 + 1)) (rem / (p - 1)) := by
          simpa only [zero_add, pow_one] using htake
        obtain ⟨h1, h2, _, h3⟩ := expandPowList_spec hp hpns
          (fun r y hy => ih hps' hnd' hy) htake'
        refine ⟨h1, ?_, h3⟩
        rw [h2, pow_zero, one_mul, hmul]
      · simp at htake

private lemma expandPowList_nodup {p : ℕ} (hp : p.Prime) {ps : List ℕ} (hpns : p ∉ ps)
    (hspec : ∀ r x, x ∈ phiList ps r → 0 < x ∧ x.totient = r ∧ ∀ q ∈ x.primeFactors, q ∈ ps)
    (hnd_f : ∀ r, (phiList ps r).Nodup)
    {fuel a r : ℕ} : (expandPowList p (phiList ps) fuel (p ^ (a + 1)) r).Nodup := by
  induction fuel generalizing a r with
  | zero => simp [expandPowList]
  | succ fuel ih =>
    simp only [expandPowList]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact (hnd_f r).map (fun x y h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h)
    · split_ifs
      · simpa [pow_succ] using ih (a := a + 1) (r := r / p)
      · simp
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      obtain ⟨hkpos, _, hkpf⟩ := hspec r k hk
      split_ifs at hy with hmod
      · obtain ⟨_, _, hdvd, _⟩ := expandPowList_spec hp hpns hspec
          (a := a + 1) (r := r / p) (by simpa [pow_succ] using hy)
        have hpk : p ∣ k := by
          rw [show p ^ (a + 1 + 1) = p ^ (a + 1) * p by ring] at hdvd
          exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp hdvd
        exact hpns (hkpf p (Nat.mem_primeFactors.mpr ⟨hp, hpk, hkpos.ne'⟩))
      · simp at hy

private lemma phiList_nodup {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (rem : ℕ) : (phiList ps rem).Nodup := by
  induction ps generalizing rem with
  | nil =>
    simp only [phiList]
    split_ifs <;> simp
  | cons p ps ih =>
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hnd' : ps.Nodup := hnd.of_cons
    have hpns : p ∉ ps := (List.nodup_cons.mp hnd).1
    simp only [phiList]
    refine List.nodup_append.mpr ⟨ih hps' hnd' rem, ?_, ?_⟩
    · split_ifs
      · simpa only [zero_add, pow_one] using
          expandPowList_nodup hp hpns (fun r x hx => phiList_spec hps' hnd' hx) (ih hps' hnd')
            (fuel := 12) (a := 0) (r := rem / (p - 1))
      · simp
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨hxpos, _, hxpf⟩ := phiList_spec hps' hnd' hx
      split_ifs at hy with hmod
      · obtain ⟨_, _, hdvd, _⟩ := expandPowList_spec hp hpns
          (fun r y hy => phiList_spec hps' hnd' hy) (a := 0) (r := rem / (p - 1))
          (by simpa only [zero_add, pow_one] using hy)
        have hpx : p ∣ x := by simpa only [zero_add, pow_one] using hdvd
        exact hpns (hxpf p (Nat.mem_primeFactors.mpr ⟨hp, hpx, hxpos.ne'⟩))
      · simp at hy

private lemma mem_expandPowList_of_dvd {p : ℕ} (hp : 2 ≤ p) {f : ℕ → List ℕ}
    {fuel a r m : ℕ} (hfuel : r < 2 ^ fuel) (hr : 0 < r)
    (hm : ∃ e k, p ^ e ∣ r ∧ m = p ^ (a + 1 + e) * k ∧ k ∈ f (r / p ^ e)) :
    m ∈ expandPowList p f fuel (p ^ (a + 1)) r := by
  induction fuel generalizing a r with
  | zero => simp at hfuel; omega
  | succ fuel ih =>
    simp only [expandPowList, List.mem_append, List.mem_map]
    obtain ⟨e, k, hdvd, hmeq, hk⟩ := hm
    cases e with
    | zero =>
      left
      refine ⟨k, by simpa using hk, by simpa using hmeq.symm⟩
    | succ e =>
      right
      have hpr : p ∣ r := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hdvd
      have hmod : r % p = 0 := Nat.mod_eq_zero_of_dvd hpr
      simp only [hmod, ↓reduceIte]
      have hlt : r / p < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hdiv : r / p ≤ r / 2 := Nat.div_le_div_left hp (by norm_num)
        omega
      have hr' : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr hpr) (by omega)
      have hrec := ih (a := a + 1) (r := r / p) hlt hr' ⟨e, k, ?_, ?_, ?_⟩
      · simpa [pow_succ] using hrec
      · rw [pow_succ'] at hdvd
        exact (Nat.dvd_div_iff_mul_dvd hpr).mpr hdvd
      · rw [hmeq]; congr 2; omega
      · rwa [pow_succ', ← Nat.div_div_eq_div_mul] at hk

private lemma phiList_complete {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    {rem m : ℕ} (hm : 0 < m) (htot : m.totient = rem) (hrem : rem < 2 ^ 12)
    (hpf : ∀ q ∈ m.primeFactors, q ∈ ps) :
    m ∈ phiList ps rem := by
  induction ps generalizing rem m with
  | nil =>
    have hm1 : m = 1 := by
      by_contra hne
      have hgt : 1 < m := by omega
      obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hgt
      exact absurd (hpf q hq) (List.not_mem_nil)
    subst hm1
    simp at htot
    subst htot
    simp [phiList]
  | cons p ps ih =>
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    simp only [phiList, List.mem_append]
    by_cases hpd : p ∣ m
    · right
      set e := m.factorization p
      have he_pos : 1 ≤ e := hp.factorization_pos_of_dvd hm.ne' hpd
      set a := e - 1
      have he_eq : e = a + 1 := by omega
      set k := ordCompl[p] m
      have hmul : p ^ e * k = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hcop : Nat.Coprime (p ^ e) k := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp hm.ne'
      have hkpos : 0 < k := Nat.ordCompl_pos p hm.ne'
      have hktot_eq : p ^ a * (p - 1) * k.totient = rem := by
        rw [← htot, ← hmul, Nat.totient_mul hcop, Nat.totient_prime_pow hp he_pos, he_eq,
          Nat.add_sub_cancel]
      have hpm1 : 0 < p - 1 := by have := hp.two_le; omega
      have hpm1_dvd : p - 1 ∣ rem := ⟨p ^ a * k.totient, by linarith⟩
      have hmod : rem % (p - 1) = 0 := Nat.mod_eq_zero_of_dvd hpm1_dvd
      simp only [hmod, beq_self_eq_true, ↓reduceIte]
      have hrem_div : rem / (p - 1) = p ^ a * k.totient := by
        rw [← hktot_eq]
        have : p ^ a * (p - 1) * k.totient = (p - 1) * (p ^ a * k.totient) := by ring
        rw [this, Nat.mul_div_cancel_left _ hpm1]
      have hr_pos : 0 < rem / (p - 1) := by
        rw [hrem_div]
        exact mul_pos (pow_pos hp.pos _) (Nat.totient_pos.mpr hkpos)
      have hr_lt : rem / (p - 1) < 2 ^ 12 := lt_of_le_of_lt (Nat.div_le_self _ _) hrem
      have hktot_lt : k.totient < 2 ^ 12 := by
        have hle' : k.totient ≤ rem / (p - 1) :=
          Nat.le_of_dvd hr_pos ⟨p ^ a, by rw [hrem_div, mul_comm]⟩
        omega
      have hkpf : ∀ q ∈ k.primeFactors, q ∈ ps := by
        intro q hq
        have hqm : q ∈ m.primeFactors := by
          obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
          exact Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans (Nat.ordCompl_dvd m p), hm.ne'⟩
        have hmem := hpf q hqm
        rcases List.mem_cons.mp hmem with rfl | hqps
        · exact absurd (Nat.dvd_of_mem_primeFactors hq) (Nat.not_dvd_ordCompl hp hm.ne')
        · exact hqps
      have hkin : k ∈ phiList ps k.totient := ih hps' hkpos rfl hktot_lt hkpf
      have hmem_exp : m ∈ expandPowList p (phiList ps) 12 (p ^ (0 + 1)) (rem / (p - 1)) := by
        refine mem_expandPowList_of_dvd (a := 0) hp.two_le hr_lt hr_pos ⟨a, k, ?_, ?_, ?_⟩
        · rw [hrem_div]; exact dvd_mul_right _ _
        · rw [← hmul, he_eq]; ring
        · rw [hrem_div, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]; exact hkin
      simpa only [zero_add, pow_one] using hmem_exp
    · left
      apply ih hps' hm htot hrem
      intro q hq
      rcases List.mem_cons.mp (hpf q hq) with rfl | hqps
      · exact absurd (Nat.dvd_of_mem_primeFactors hq) hpd
      · exact hqps

private lemma isTerm_iff_count {t : ℕ} (ht : 0 < t) (hle : t ≤ 1800) :
    IsTerm t ↔ divPairCount t 42 = phiCount (candPrimes t) t := by
  unfold IsTerm
  have hset : {m : ℕ | 0 < m ∧ m.totient = t} = ((phiList (candPrimes t) t).toFinset : Set ℕ) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    have hps : ∀ p ∈ candPrimes t, p.Prime := fun p hp =>
      ((mem_candPrimes_iff ht hle).mp hp).1
    constructor
    · rintro ⟨hm, htot⟩
      refine phiList_complete hps hm htot (by omega) ?_
      intro q hq
      obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      rw [mem_candPrimes_iff ht hle]
      refine ⟨hqp, ?_⟩
      have := Nat.totient_dvd_of_dvd hqd
      rwa [Nat.totient_prime hqp, htot] at this
    · intro hmem
      obtain ⟨h1, h2, _⟩ := phiList_spec hps (candPrimes_nodup ht) hmem
      exact ⟨h1, h2⟩
  have hcard : Set.ncard {m : ℕ | 0 < m ∧ m.totient = t} = phiCount (candPrimes t) t := by
    have hps : ∀ p ∈ candPrimes t, p.Prime := fun p hp =>
      ((mem_candPrimes_iff ht hle).mp hp).1
    rw [hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (phiList_nodup hps (candPrimes_nodup ht) t),
      phiList_length]
  rw [divisors_card_eq ht hle, hcard]
  simp [ht]

private def isTermBool (t : ℕ) : Bool :=
  divPairCount t 42 == phiCount (candPrimes t) t

private lemma check_le_300 :
    (List.range 75).all (fun k =>
      let t := 4 * (k + 1)
      t == 12 || t == 80 || t == 160 || !(isTermBool t)) = true := by
  decide

private lemma check_u_312 : isTermBool 312 = true := by decide
private lemma check_u_160 : isTermBool 160 = true := by decide
private lemma check_u_1760 : isTermBool 1760 = true := by decide

end OMA_a305058_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a305058_R1_H2_R1.H1 := by
  intro t hle h4 ht
  have htpos : 0 < t := ht.1
  obtain ⟨m, hm⟩ := h4
  have hk_lt : m - 1 < 75 := by omega
  have hteq : t = 4 * ((m - 1) + 1) := by omega
  have hchk := List.all_eq_true.mp OMA_a305058_R1_H2_R1_H1.check_le_300 (m - 1)
    (List.mem_range.mpr hk_lt)
  dsimp only at hchk
  rw [← hteq] at hchk
  have htb : OMA_a305058_R1_H2_R1_H1.isTermBool t = true := by
    unfold OMA_a305058_R1_H2_R1_H1.isTermBool
    simp only [beq_iff_eq]
    exact (OMA_a305058_R1_H2_R1_H1.isTerm_iff_count htpos (by omega)).mp ht
  simp only [htb, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hchk
  rcases hchk with (rfl | rfl) | rfl
  · refine ⟨312, by omega, by omega, ?_⟩
    rw [OMA_a305058_R1_H2_R1_H1.isTerm_iff_count (by omega) (by omega)]
    exact beq_iff_eq.mp OMA_a305058_R1_H2_R1_H1.check_u_312
  · refine ⟨160, by omega, by omega, ?_⟩
    rw [OMA_a305058_R1_H2_R1_H1.isTerm_iff_count (by omega) (by omega)]
    exact beq_iff_eq.mp OMA_a305058_R1_H2_R1_H1.check_u_160
  · refine ⟨1760, by omega, by omega, ?_⟩
    rw [OMA_a305058_R1_H2_R1_H1.isTerm_iff_count (by omega) (by omega)]
    exact beq_iff_eq.mp OMA_a305058_R1_H2_R1_H1.check_u_1760
