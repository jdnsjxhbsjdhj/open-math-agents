import OMAReductions.R_oeis_a362466_R1_H1_R1

/-!
Finite certificate proof of OEIS A362466 R1.H1.R1.H1:
every even integer 2 * m with 1 <= m <= 301 is a signed sum of k <= 4
consecutive primes (2 <= k <= 4).

- For 232 values of m, the witnesses lie within the first 63 primes (2..307),
  certified by trial division and a complete odd-composite gap table.
- For the remaining 69 values of m, each witness is four consecutive odd primes
  (p, q, r, s) with signs (-1, -1, 1, 1) and p + q + 2 * m = r + s, where
  primality is certified by a memoized Pratt (Lucas) DAG using fuel-bounded
  modular exponentiation and every intervening odd integer is certified
  composite by an explicit proper divisor in chunks of at most 50.
-/

namespace OMA.A362466R1H1R1H1Proof

open OMA.S_oeis_a362466

private lemma beq_eq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma ne_of_beq_eq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  subst heq
  have htrue : Nat.beq a a = true := by simp
  rw [htrue] at h
  cases h

private def blt (a b : ℕ) : Bool := Nat.ble (a + 1) b

private lemma lt_of_blt {a b : ℕ} (h : blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private def HasWitness (m : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ 4 ∧ HasSignedPrimeSum (2 * m) k

private def IsNextPrime (p q : ℕ) : Prop :=
  p < q ∧ q.Prime ∧ ∀ x : ℕ, p < x → x < q → ¬ x.Prime

private lemma count_eq_of_none {P : ℕ → Prop} [DecidablePred P] :
    ∀ a b : ℕ, a ≤ b → (∀ x : ℕ, a ≤ x → x < b → ¬ P x) →
      Nat.count P b = Nat.count P a
  | a, 0, hab, _ => by
    have ha : a = 0 := by omega
    subst ha; rfl
  | a, b + 1, hab, hnone => by
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hle : a ≤ b := by omega
      have hnb : ¬ P b := hnone b hle (by omega)
      have ih := count_eq_of_none a b hle (fun x h1 h2 => hnone x h1 (by omega))
      simp [Nat.count_succ, hnb, ih]

private lemma count_succ_of_isNextPrime {p q : ℕ} (hp : p.Prime) (h : IsNextPrime p q) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have h1 : Nat.count Nat.Prime q = Nat.count Nat.Prime (p + 1) :=
    count_eq_of_none (p + 1) q h.1 (fun x h1 h2 => h.2.2 x (by omega) h2)
  rw [h1]
  simp [Nat.count_succ, hp]

private lemma nth_of_isNextPrime {p q : ℕ} (hp : p.Prime) (h : IsNextPrime p q) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  rw [← count_succ_of_isNextPrime hp h]
  exact Nat.nth_count h.2.1

private lemma witness4_mmpp {m p q r s : ℕ}
    (hp : p.Prime) (h1 : IsNextPrime p q) (h2 : IsNextPrime q r) (h3 : IsNextPrime r s)
    (hsum : p + q + 2 * m = r + s) : HasWitness m := by
  refine ⟨4, by omega, by omega, Nat.count Nat.Prime p,
    fun j => if j.val < 2 then -1 else 1, ?_, ?_⟩
  · intro j; dsimp only; split_ifs <;> simp
  · have hn0 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 0) = p := by
      simpa using Nat.nth_count hp
    have hn1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q :=
      nth_of_isNextPrime hp h1
    have hc1 : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 :=
      count_succ_of_isNextPrime hp h1
    have hn2 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 2) = r := by
      rw [show Nat.count Nat.Prime p + 2 = Nat.count Nat.Prime q + 1 by omega]
      exact nth_of_isNextPrime h1.2.1 h2
    have hc2 : Nat.count Nat.Prime r = Nat.count Nat.Prime q + 1 :=
      count_succ_of_isNextPrime h1.2.1 h2
    have hn3 : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 3) = s := by
      rw [show Nat.count Nat.Prime p + 3 = Nat.count Nat.Prime r + 1 by omega]
      exact nth_of_isNextPrime h2.2.1 h3
    rw [Fin.sum_univ_four]
    simp only [show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
      hn0, hn1, hn2, hn3]
    norm_num
    omega

private def checkOddChunk (cur : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    blt 1 d && (blt d cur && (Nat.beq (cur % d) 0 && checkOddChunk (cur + 2) ds))

private lemma checkOddChunk_sound :
    ∀ (ds : List ℕ) (cur : ℕ), checkOddChunk cur ds = true →
      ∀ j : ℕ, j < ds.length → ¬ (cur + 2 * j).Prime
  | [], _, _, j, hj => by simp at hj
  | d :: ds, cur, h, j, hj => by
    unfold checkOddChunk at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨h1d, hdcur, hmod, hrest⟩
    have h1d' : 1 < d := lt_of_blt h1d
    have hdcur' : d < cur := lt_of_blt hdcur
    have hmod' : cur % d = 0 := Nat.eq_of_beq_eq_true hmod
    cases j with
    | zero =>
      simp only [mul_zero, add_zero]
      intro hp
      have hdvd : d ∣ cur := Nat.dvd_of_mod_eq_zero hmod'
      rcases hp.eq_one_or_self_of_dvd d hdvd with heq | heq <;> omega
    | succ j' =>
      have hj' : j' < ds.length := by simpa using hj
      have hstep : cur + 2 * (j' + 1) = (cur + 2) + 2 * j' := by omega
      rw [hstep]
      exact checkOddChunk_sound ds (cur + 2) hrest j' hj'

private lemma odd_range_append {cur a b : ℕ}
    (ha : ∀ j : ℕ, j < a → ¬ (cur + 2 * j).Prime)
    (hb : ∀ j : ℕ, j < b → ¬ (cur + 2 * a + 2 * j).Prime) :
    ∀ j : ℕ, j < a + b → ¬ (cur + 2 * j).Prime := by
  intro j hj
  by_cases hja : j < a
  · exact ha j hja
  · have hsub : cur + 2 * j = cur + 2 * a + 2 * (j - a) := by omega
    rw [hsub]
    exact hb (j - a) (by omega)

private lemma isNextPrime_of_odd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hlt : p < q)
    (hodd : ∀ j : ℕ, j < (q - p) / 2 - 1 → ¬ (p + 2 + 2 * j).Prime) :
    IsNextPrime p q := by
  refine ⟨hlt, hq, ?_⟩
  intro x hpx hxq hxp
  have hp2 : 2 < p := by
    have := hp.two_le
    omega
  rcases hxp.eq_two_or_odd with hx2 | hxodd
  · omega
  · have hstep : x = p + 2 + 2 * ((x - (p + 2)) / 2) := by omega
    rw [hstep] at hxp
    exact hodd ((x - (p + 2)) / 2) (by omega) hxp

private lemma isNextPrime_twin {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpodd : p % 2 = 1) (heq : q = p + 2) : IsNextPrime p q := by
  refine isNextPrime_of_odd hp hq hpodd (by omega) (by omega) ?_
  intro j hj
  omega

private def checkNoDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.ble (n + 1) (d * d) then true
    else (!Nat.beq (n % d) 0) && checkNoDiv n (d + 1) fuel

private lemma checkNoDiv_sound {n : ℕ} :
    ∀ (fuel d : ℕ), n < (d + fuel) * (d + fuel) → checkNoDiv n d fuel = true →
      ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, d, hbound, _, k, hdk, hkk => by
    simp only [add_zero] at hbound
    have hle : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, d, hbound, hchk, k, hdk, hkk => by
    unfold checkNoDiv at hchk
    by_cases hstop : Nat.ble (n + 1) (d * d) = true
    · have hle1 : n + 1 ≤ d * d := Nat.le_of_ble_eq_true hstop
      have hle2 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hfalse : Nat.ble (n + 1) (d * d) = false := by
        cases hb : Nat.ble (n + 1) (d * d)
        · rfl
        · exact absurd hb hstop
      rw [hfalse] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      rcases hchk with ⟨hnd, hrest⟩
      by_cases hkeq : k = d
      · subst hkeq
        intro hdvd
        exact ne_of_beq_eq_false hnd (Nat.mod_eq_zero_of_dvd hdvd)
      · have hbound' : n < (d + 1 + fuel) * (d + 1 + fuel) := by
          rwa [show d + 1 + fuel = d + (fuel + 1) by omega]
        exact checkNoDiv_sound fuel (d + 1) hbound' hrest k (by omega) hkk

private lemma prime_of_td {n : ℕ} (h2 : 2 ≤ n) (hle : n ≤ 307)
    (hchk : checkNoDiv n 2 17 = true) : n.Prime := by
  by_contra hnp
  have hk_prime : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hk_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hk_sq : Nat.minFac n * Nat.minFac n ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [sq] using this
  exact checkNoDiv_sound 17 2 (by omega) hchk (Nat.minFac n) hk_prime.two_le hk_sq hk_dvd

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if Nat.beq e 0 then 1 % m
    else
      let r := powMod fuel ((b * b) % m) (e / 2) m
      if Nat.beq (e % 2) 1 then (b * r) % m else r

private lemma powMod_eq : ∀ (fuel b e m : ℕ), e < 2 ^ fuel →
    powMod fuel b e m = b ^ e % m
  | 0, b, e, m, h => by
    have he : e = 0 := by simpa using h
    subst he
    simp [powMod]
  | fuel + 1, b, e, m, h => by
    unfold powMod
    by_cases he : e = 0
    · subst he; simp
    · rw [beq_eq_false_of_ne he]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at h
        omega
      rw [powMod_eq fuel ((b * b) % m) (e / 2) m hhalf]
      have hsq : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · have h1 : Nat.beq (e % 2) 1 = true := by rw [hodd]; rfl
        rw [h1]
        simp only [↓reduceIte]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ',
          show 2 * (e / 2) + 1 = e by omega]
      · rw [beq_eq_false_of_ne hodd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show 2 * (e / 2) = e by omega]

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: fs => q ^ e * prodPow fs

private def allPrimes : List (ℕ × ℕ) → Prop
  | [] => True
  | (q, _) :: fs => q.Prime ∧ allPrimes fs

private lemma exists_mem_prime_dvd_of_prodPow :
    ∀ (fs : List (ℕ × ℕ)) (q : ℕ), allPrimes fs → q.Prime → q ∣ prodPow fs →
      ∃ qe ∈ fs, qe.1 = q
  | [], q, _, hq, hdvd =>
    absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | (r, e) :: fs, q, ⟨hr, hrest⟩, hq, hdvd => by
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqr : q ∣ r := hq.dvd_of_dvd_pow h1
      rcases hr.eq_one_or_self_of_dvd q hqr with hq1 | hqe
      · exact absurd hq1 hq.ne_one
      · exact ⟨(r, e), by simp, hqe.symm⟩
    · obtain ⟨qe, hqe_mem, hqe_eq⟩ := exists_mem_prime_dvd_of_prodPow fs q hrest hq h2
      exact ⟨qe, by simp [hqe_mem], hqe_eq⟩

private def checkFacs (p a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, _) :: fs =>
    !Nat.beq (powMod 32 a ((p - 1) / q) p) 1 && checkFacs p a fs

private lemma checkFacs_sound {p a : ℕ} (hpmax : p ≤ 4294967295) :
    ∀ (fs : List (ℕ × ℕ)), checkFacs p a fs = true →
      ∀ qe ∈ fs, a ^ ((p - 1) / qe.1) % p ≠ 1
  | [], _, _, hmem => by simp at hmem
  | (q, e) :: fs, h, qe, hmem => by
    unfold checkFacs at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hhead, hrest⟩
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hbound : (p - 1) / q < 2 ^ 32 := by
        have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
        omega
      rw [← powMod_eq 32 a ((p - 1) / q) p hbound]
      exact ne_of_beq_eq_false hhead
    · exact checkFacs_sound hpmax fs hrest qe htail

private def checkLucas (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.ble 2 p &&
  (Nat.ble p 4294967295 &&
  (Nat.beq (powMod 32 a (p - 1) p) 1 &&
  (Nat.beq (prodPow fs) (p - 1) &&
  checkFacs p a fs)))

private lemma prime_of_lucas {p a : ℕ} {fs : List (ℕ × ℕ)}
    (hchk : checkLucas p a fs = true) (hprimes : allPrimes fs) : p.Prime := by
  unfold checkLucas at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hp2b, hpmaxb, hpow1b, hprodb, hfacsb⟩
  have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true hp2b
  have hpmax : p ≤ 4294967295 := Nat.le_of_ble_eq_true hpmaxb
  have hpow1 : a ^ (p - 1) % p = 1 := by
    rw [← powMod_eq 32 a (p - 1) p (by omega)]
    exact Nat.eq_of_beq_eq_true hpow1b
  have hprod : prodPow fs = p - 1 := Nat.eq_of_beq_eq_true hprodb
  have hfacs := checkFacs_sound hpmax fs hfacsb
  haveI : NeZero p := ⟨by omega⟩
  have hp1 : 1 < p := by omega
  have hcast_eq : ∀ n : ℕ, (n : ZMod p) = 1 ↔ n % p = 1 := by
    intro n
    rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by norm_cast,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1]
  have h1 : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, hcast_eq]
    exact hpow1
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne (a : ZMod p) ((a : ZMod p) ^ (p - 2)) (by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact h1)
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact h1
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord : orderOf u = p - 1 := by
    have hle : orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      cases k with
      | zero => rw [mul_zero] at hk; omega
      | succ k' =>
        cases k' with
        | zero => exact absurd (by simpa using hk.symm) hne
        | succ _ => omega
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd : q ∣ p - 1 := by rw [hk]; exact dvd_mul_of_dvd_right hq_dvd_k _
    have hq_dvd_prod : q ∣ prodPow fs := by rwa [hprod]
    obtain ⟨⟨r, e⟩, hmem, hreq⟩ := exists_mem_prime_dvd_of_prodPow fs q hprimes hq_prime hq_dvd_prod
    dsimp only at hreq
    subst r
    have hne1 := hfacs (q, e) hmem
    obtain ⟨m, hm⟩ := hq_dvd_k
    have hdiv : (p - 1) / q = orderOf u * m := by
      rw [hk, hm, show orderOf u * (q * m) = q * (orderOf u * m) by ring,
        Nat.mul_div_cancel_left _ hq_prime.pos]
    have hup : u ^ ((p - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have hzp : (a : ZMod p) ^ ((p - 1) / q) = 1 := by
      have hval := congrArg Units.val hup
      rwa [Units.val_pow_eq_pow_val, Units.val_one] at hval
    rw [← Nat.cast_pow, hcast_eq] at hzp
    exact hne1 hzp
  have hdvd_tot : p - 1 ∣ p.totient := by
    rw [← hord, ← ZMod.card_units_eq_totient p]
    exact orderOf_dvd_card
  have htot_ge : p - 1 ≤ p.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  by_contra hnp
  have hd_prime : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hd_dvd : Nat.minFac p ∣ p := Nat.minFac_dvd p
  have hd_lt : Nat.minFac p < p :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) (fun heq => hnp (heq ▸ hd_prime))
  have hd_pos : 0 < Nat.minFac p := hd_prime.pos
  have hsub : (Finset.range p).filter p.Coprime ⊆
      ((Finset.range p).erase 0).erase (Nat.minFac p) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hx ⊢
    refine ⟨?_, ?_, hx.1⟩
    · intro hxd; subst hxd
      have hgcd : Nat.minFac p ∣ Nat.gcd p (Nat.minFac p) := Nat.dvd_gcd hd_dvd (dvd_refl _)
      rw [hx.2.gcd_eq_one] at hgcd
      exact hd_prime.ne_one (Nat.dvd_one.mp hgcd)
    · intro hx0; subst hx0
      have : p = 1 := by simpa using hx.2
      omega
  have hcard : p.totient ≤ (((Finset.range p).erase 0).erase (Nat.minFac p)).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hd_mem : Nat.minFac p ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hd_lt⟩
  rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem h0_mem,
    Finset.card_range] at hcard
  omega

private def nthList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthList xs n

private def IsPrimeChain : ℕ → List ℕ → Prop
  | _, [] => True
  | p, q :: qs => IsNextPrime p q ∧ IsPrimeChain q qs

private lemma nth_of_primeChain :
    ∀ (qs : List ℕ) (p : ℕ), p.Prime → IsPrimeChain p qs →
      ∀ j : ℕ, j < qs.length + 1 →
        Nat.nth Nat.Prime (Nat.count Nat.Prime p + j) = nthList (p :: qs) j
  | [], p, hp, _, j, hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa [nthList] using Nat.nth_count hp
  | q :: qs, p, hp, ⟨hnext, hrest⟩, j, hj => by
    cases j with
    | zero => simpa [nthList] using Nat.nth_count hp
    | succ j' =>
      have hc : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 :=
        count_succ_of_isNextPrime hp hnext
      have hj' : j' < qs.length + 1 := by simpa using hj
      have hidx : Nat.count Nat.Prime p + (j' + 1) = Nat.count Nat.Prime q + j' := by omega
      rw [hidx]
      exact nth_of_primeChain qs q hnext.2.1 hrest j' hj'

private def signOf (mask j : ℕ) : ℤ :=
  if Nat.beq ((mask / 2 ^ j) % 2) 1 then 1 else -1

private lemma signOf_eq (mask j : ℕ) : signOf mask j = 1 ∨ signOf mask j = -1 := by
  unfold signOf
  split_ifs <;> simp

private def evalSmall (ps : List ℕ) (k i mask : ℕ) : ℤ :=
  match k with
  | 2 =>
    signOf mask 0 * (nthList ps i : ℤ) +
    signOf mask 1 * (nthList ps (i + 1) : ℤ)
  | 3 =>
    signOf mask 0 * (nthList ps i : ℤ) +
    signOf mask 1 * (nthList ps (i + 1) : ℤ) +
    signOf mask 2 * (nthList ps (i + 2) : ℤ)
  | 4 =>
    signOf mask 0 * (nthList ps i : ℤ) +
    signOf mask 1 * (nthList ps (i + 1) : ℤ) +
    signOf mask 2 * (nthList ps (i + 2) : ℤ) +
    signOf mask 3 * (nthList ps (i + 3) : ℤ)
  | _ => 0

private def smallOk (ps : List ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 2 e.2.1 && (Nat.ble e.2.1 4 && (Nat.ble (e.2.2.1 + e.2.1) ps.length &&
    (evalSmall ps e.2.1 e.2.2.1 e.2.2.2 == ((2 * e.1 : ℕ) : ℤ))))

private lemma witness_of_smallOk {ps : List ℕ}
    (hnth : ∀ j : ℕ, j < ps.length → Nat.nth Nat.Prime j = nthList ps j)
    {e : ℕ × ℕ × ℕ × ℕ} (h : smallOk ps e = true) : HasWitness e.1 := by
  rcases e with ⟨m, k, i, mask⟩
  unfold smallOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hk2b, hk4b, hib, heval⟩
  have hk2 : 2 ≤ k := Nat.le_of_ble_eq_true hk2b
  have hk4 : k ≤ 4 := Nat.le_of_ble_eq_true hk4b
  have hi : i + k ≤ ps.length := Nat.le_of_ble_eq_true hib
  refine ⟨k, hk4, hk2, i, fun j => signOf mask j.val, fun j => signOf_eq mask j.val, ?_⟩
  interval_cases k
  · rw [Fin.sum_univ_two]
    simp only [show (0 : Fin 2).val = 0 from rfl, show (1 : Fin 2).val = 1 from rfl,
      hnth (i + 0) (by omega), hnth (i + 1) (by omega)]
    simpa [evalSmall] using heval
  · rw [Fin.sum_univ_three]
    simp only [show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl,
      hnth (i + 0) (by omega), hnth (i + 1) (by omega), hnth (i + 2) (by omega)]
    simpa [evalSmall, add_assoc] using heval
  · rw [Fin.sum_univ_four]
    simp only [show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
      hnth (i + 0) (by omega), hnth (i + 1) (by omega),
      hnth (i + 2) (by omega), hnth (i + 3) (by omega)]
    simpa [evalSmall, add_assoc] using heval

private def hasM (m : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | e :: es => Nat.beq e.1 m || hasM m es

private def checkSmallList (ps : List ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | e :: es => smallOk ps e && checkSmallList ps es

private lemma witness_of_hasM {ps : List ℕ}
    (hnth : ∀ j : ℕ, j < ps.length → Nat.nth Nat.Prime j = nthList ps j) :
    ∀ (es : List (ℕ × ℕ × ℕ × ℕ)) (m : ℕ),
      checkSmallList ps es = true → hasM m es = true → HasWitness m
  | [], _, _, hm => by simp [hasM] at hm
  | e :: es, m, hchk, hm => by
    unfold checkSmallList at hchk
    unfold hasM at hm
    simp only [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true] at hm
    rcases hm with heq | hrest
    · have : e.1 = m := Nat.eq_of_beq_eq_true heq
      rw [← this]
      exact witness_of_smallOk hnth hchk.1
    · exact witness_of_hasM hnth es m hchk.2 hrest

private def checkRangeCover (cov : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => cov lo && checkRangeCover cov (lo + 1) n

private lemma cover_of_checkRangeCover (cov : ℕ → Bool) :
    ∀ (n lo : ℕ), checkRangeCover cov lo n = true →
      ∀ m : ℕ, lo ≤ m → m < lo + n → cov m = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, lo, h, m, h1, h2 => by
    unfold checkRangeCover at h
    simp only [Bool.and_eq_true] at h
    by_cases hm : m = lo
    · subst hm; exact h.1
    · exact cover_of_checkRangeCover cov n (lo + 1) h.2 m (by omega) (by omega)

private def hasNat (m : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => Nat.beq x m || hasNat m xs

private lemma p_2 : Nat.Prime 2 := prime_of_td (by omega) (by omega) rfl
private lemma p_3 : Nat.Prime 3 := prime_of_td (by omega) (by omega) rfl
private lemma p_5 : Nat.Prime 5 := prime_of_td (by omega) (by omega) rfl
private lemma p_7 : Nat.Prime 7 := prime_of_td (by omega) (by omega) rfl
private lemma p_11 : Nat.Prime 11 := prime_of_td (by omega) (by omega) rfl
private lemma p_13 : Nat.Prime 13 := prime_of_td (by omega) (by omega) rfl
private lemma p_17 : Nat.Prime 17 := prime_of_td (by omega) (by omega) rfl
private lemma p_19 : Nat.Prime 19 := prime_of_td (by omega) (by omega) rfl
private lemma p_23 : Nat.Prime 23 := prime_of_td (by omega) (by omega) rfl
private lemma p_29 : Nat.Prime 29 := prime_of_td (by omega) (by omega) rfl
private lemma p_31 : Nat.Prime 31 := prime_of_td (by omega) (by omega) rfl
private lemma p_37 : Nat.Prime 37 := prime_of_td (by omega) (by omega) rfl
private lemma p_41 : Nat.Prime 41 := prime_of_td (by omega) (by omega) rfl
private lemma p_43 : Nat.Prime 43 := prime_of_td (by omega) (by omega) rfl
private lemma p_47 : Nat.Prime 47 := prime_of_td (by omega) (by omega) rfl
private lemma p_53 : Nat.Prime 53 := prime_of_td (by omega) (by omega) rfl
private lemma p_59 : Nat.Prime 59 := prime_of_td (by omega) (by omega) rfl
private lemma p_61 : Nat.Prime 61 := prime_of_td (by omega) (by omega) rfl
private lemma p_67 : Nat.Prime 67 := prime_of_td (by omega) (by omega) rfl
private lemma p_71 : Nat.Prime 71 := prime_of_td (by omega) (by omega) rfl
private lemma p_73 : Nat.Prime 73 := prime_of_td (by omega) (by omega) rfl
private lemma p_79 : Nat.Prime 79 := prime_of_td (by omega) (by omega) rfl
private lemma p_83 : Nat.Prime 83 := prime_of_td (by omega) (by omega) rfl
private lemma p_89 : Nat.Prime 89 := prime_of_td (by omega) (by omega) rfl
private lemma p_97 : Nat.Prime 97 := prime_of_td (by omega) (by omega) rfl
private lemma p_101 : Nat.Prime 101 := prime_of_td (by omega) (by omega) rfl
private lemma p_103 : Nat.Prime 103 := prime_of_td (by omega) (by omega) rfl
private lemma p_107 : Nat.Prime 107 := prime_of_td (by omega) (by omega) rfl
private lemma p_109 : Nat.Prime 109 := prime_of_td (by omega) (by omega) rfl
private lemma p_113 : Nat.Prime 113 := prime_of_td (by omega) (by omega) rfl
private lemma p_127 : Nat.Prime 127 := prime_of_td (by omega) (by omega) rfl
private lemma p_131 : Nat.Prime 131 := prime_of_td (by omega) (by omega) rfl
private lemma p_137 : Nat.Prime 137 := prime_of_td (by omega) (by omega) rfl
private lemma p_139 : Nat.Prime 139 := prime_of_td (by omega) (by omega) rfl
private lemma p_149 : Nat.Prime 149 := prime_of_td (by omega) (by omega) rfl
private lemma p_151 : Nat.Prime 151 := prime_of_td (by omega) (by omega) rfl
private lemma p_157 : Nat.Prime 157 := prime_of_td (by omega) (by omega) rfl
private lemma p_163 : Nat.Prime 163 := prime_of_td (by omega) (by omega) rfl
private lemma p_167 : Nat.Prime 167 := prime_of_td (by omega) (by omega) rfl
private lemma p_173 : Nat.Prime 173 := prime_of_td (by omega) (by omega) rfl
private lemma p_179 : Nat.Prime 179 := prime_of_td (by omega) (by omega) rfl
private lemma p_181 : Nat.Prime 181 := prime_of_td (by omega) (by omega) rfl
private lemma p_191 : Nat.Prime 191 := prime_of_td (by omega) (by omega) rfl
private lemma p_193 : Nat.Prime 193 := prime_of_td (by omega) (by omega) rfl
private lemma p_197 : Nat.Prime 197 := prime_of_td (by omega) (by omega) rfl
private lemma p_199 : Nat.Prime 199 := prime_of_td (by omega) (by omega) rfl
private lemma p_211 : Nat.Prime 211 := prime_of_td (by omega) (by omega) rfl
private lemma p_223 : Nat.Prime 223 := prime_of_td (by omega) (by omega) rfl
private lemma p_227 : Nat.Prime 227 := prime_of_td (by omega) (by omega) rfl
private lemma p_229 : Nat.Prime 229 := prime_of_td (by omega) (by omega) rfl
private lemma p_233 : Nat.Prime 233 := prime_of_td (by omega) (by omega) rfl
private lemma p_239 : Nat.Prime 239 := prime_of_td (by omega) (by omega) rfl
private lemma p_241 : Nat.Prime 241 := prime_of_td (by omega) (by omega) rfl
private lemma p_251 : Nat.Prime 251 := prime_of_td (by omega) (by omega) rfl
private lemma p_257 : Nat.Prime 257 := prime_of_td (by omega) (by omega) rfl
private lemma p_263 : Nat.Prime 263 := prime_of_td (by omega) (by omega) rfl
private lemma p_269 : Nat.Prime 269 := prime_of_td (by omega) (by omega) rfl
private lemma p_271 : Nat.Prime 271 := prime_of_td (by omega) (by omega) rfl
private lemma p_277 : Nat.Prime 277 := prime_of_td (by omega) (by omega) rfl
private lemma p_281 : Nat.Prime 281 := prime_of_td (by omega) (by omega) rfl
private lemma p_283 : Nat.Prime 283 := prime_of_td (by omega) (by omega) rfl
private lemma p_293 : Nat.Prime 293 := prime_of_td (by omega) (by omega) rfl
private lemma p_307 : Nat.Prime 307 := prime_of_td (by omega) (by omega) rfl

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

private lemma smallChain : IsPrimeChain 2 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] := by
  refine ⟨⟨by omega, p_3, fun x h1 h2 => by omega⟩, ?_⟩
  refine ⟨isNextPrime_twin p_3 p_5 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_twin p_5 p_7 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_7 p_11 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 9 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_11 p_13 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_13 p_17 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 15 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_17 p_19 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_19 p_23 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 21 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_23 p_29 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 25 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_29 p_31 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_31 p_37 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 33 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_37 p_41 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 39 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_41 p_43 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_43 p_47 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 45 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_47 p_53 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3] 49 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_53 p_59 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 55 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_59 p_61 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_61 p_67 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 63 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_67 p_71 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 69 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_71 p_73 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_73 p_79 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7] 75 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_79 p_83 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 81 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_83 p_89 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 85 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_89 p_97 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3,5] 91 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_97 p_101 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 99 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_101 p_103 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_103 p_107 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 105 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_107 p_109 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_109 p_113 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 111 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_113 p_127 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,7,11,3,5] 115 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_127 p_131 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 129 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_131 p_137 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3] 133 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_137 p_139 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_139 p_149 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,11,5,3] 141 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_149 p_151 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_151 p_157 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 153 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_157 p_163 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7] 159 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_163 p_167 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 165 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_167 p_173 (by omega) (by omega) (by omega) (checkOddChunk_sound [13,3] 169 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_173 p_179 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 175 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_179 p_181 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_181 p_191 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,11,3] 183 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_191 p_193 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_193 p_197 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 195 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_197 p_199 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_199 p_211 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,5,3,11] 201 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_211 p_223 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,7,3,13] 213 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_223 p_227 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 225 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_227 p_229 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_229 p_233 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 231 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_233 p_239 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 235 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_239 p_241 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_241 p_251 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,13,3] 243 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_251 p_257 (by omega) (by omega) (by omega) (checkOddChunk_sound [11,3] 253 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_257 p_263 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3] 259 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_263 p_269 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 265 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_269 p_271 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_271 p_277 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 273 rfl), ?_⟩
  refine ⟨isNextPrime_of_odd p_277 p_281 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 279 rfl), ?_⟩
  refine ⟨isNextPrime_twin p_281 p_283 (by omega) rfl, ?_⟩
  refine ⟨isNextPrime_of_odd p_283 p_293 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,17,3] 285 rfl), ?_⟩
  exact ⟨isNextPrime_of_odd p_293 p_307 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,13,7,3,5] 295 rfl), trivial⟩

private lemma nth_small : ∀ j : ℕ, j < smallPrimes.length → Nat.nth Nat.Prime j = nthList smallPrimes j := by
  have hc0 : Nat.count Nat.Prime 0 = 0 := by simp
  have hc1 : Nat.count Nat.Prime 1 = 0 := by simp [Nat.count_succ, hc0, Nat.not_prime_zero]
  have hc2 : Nat.count Nat.Prime 2 = 0 := by simp [Nat.count_succ, hc1, Nat.not_prime_zero, Nat.not_prime_one]
  intro j hj
  have h := nth_of_primeChain _ 2 p_2 smallChain j (by simpa [smallPrimes] using hj)
  simpa [hc2, smallPrimes] using h

private def sList0 : List (ℕ × ℕ × ℕ × ℕ) := [(1,2,1,2), (2,3,0,5), (3,3,0,6), (4,2,1,3), (5,3,0,7), (6,2,2,3), (7,4,2,11), (8,4,1,13), (9,2,3,3), (10,4,1,14), (11,4,2,13), (12,2,4,3), (13,4,1,15), (14,4,29,12), (15,2,5,3), (17,4,3,14), (18,4,2,15), (19,4,4,14), (20,4,7,7), (21,2,7,3), (22,4,7,11), (23,4,5,14), (24,4,3,15), (25,4,6,13), (26,2,8,3), (27,4,6,14), (28,4,7,13), (29,4,8,11), (30,4,4,15), (31,4,8,13), (32,4,7,14), (33,4,10,7), (34,2,10,3), (35,4,10,11), (36,4,5,15), (37,4,8,14), (38,4,9,13), (39,2,11,3), (40,4,9,14), (41,4,11,11), (42,2,12,3), (43,4,11,13), (44,4,6,15), (45,4,10,14), (47,4,11,14), (48,4,13,11), (49,4,12,13), (50,2,14,3), (51,4,7,15), (53,4,15,7)]
private lemma sOk0 : checkSmallList smallPrimes sList0 = true := rfl
private def sList1 : List (ℕ × ℕ × ℕ × ℕ) := [(54,4,13,13), (56,2,15,3), (57,4,14,13), (58,4,13,14), (59,4,15,11), (60,4,8,15), (61,4,15,13), (62,4,16,11), (63,4,14,14), (64,2,17,3), (65,4,17,11), (66,4,18,7), (67,4,15,14), (68,4,16,13), (69,4,9,15), (70,4,16,14), (72,2,19,3), (73,4,20,7), (74,4,18,13), (75,4,17,14), (76,4,10,15), (77,4,21,7), (78,4,18,14), (79,4,20,11), (80,4,19,13), (81,2,21,3), (82,4,19,14), (83,4,20,13), (84,4,11,15), (85,4,21,11), (86,2,22,3), (88,4,22,11), (89,4,20,14), (91,4,21,13), (92,4,12,15), (93,2,23,3), (94,4,23,11), (95,4,21,14), (96,4,22,13), (97,4,24,7), (98,4,23,13), (99,2,24,3), (101,4,13,15), (102,4,22,14), (103,4,24,13), (105,2,26,3), (106,4,23,14), (107,4,24,14), (108,2,27,3), (109,4,25,14)]
private lemma sOk1 : checkSmallList smallPrimes sList1 = true := rfl
private def sList2 : List (ℕ × ℕ × ℕ × ℕ) := [(110,4,14,15), (111,2,28,3), (113,4,26,14), (115,4,27,11), (117,4,29,7), (119,4,27,13), (120,4,15,15), (121,4,27,14), (123,4,29,11), (127,4,28,13), (128,4,30,7), (129,4,16,15), (130,4,30,11), (131,4,28,14), (134,2,31,3), (136,4,17,15), (137,4,32,7), (138,2,32,3), (139,4,31,11), (140,4,30,14), (141,4,29,14), (144,2,33,3), (145,4,18,15), (147,4,31,14), (149,4,32,13), (150,2,34,3), (151,4,32,14), (152,4,35,7), (153,4,19,15), (154,2,35,3), (156,4,35,11), (157,4,36,7), (159,4,33,14), (160,2,36,3), (161,4,34,14), (162,4,20,15), (163,4,36,11), (165,2,37,3), (167,4,36,13), (168,4,35,14), (169,4,38,7), (170,2,38,3), (171,4,38,11), (173,4,36,14), (174,4,21,15), (176,2,39,3), (177,4,38,13), (178,4,37,14), (179,4,40,7), (180,2,40,3)]
private lemma sOk2 : checkSmallList smallPrimes sList2 = true := rfl
private def sList3 : List (ℕ × ℕ × ℕ × ℕ) := [(181,4,39,11), (183,4,38,14), (184,4,41,7), (185,4,22,15), (186,2,41,3), (188,4,41,11), (189,4,39,14), (190,4,41,13), (191,4,40,13), (192,2,42,3), (193,4,40,14), (195,4,23,15), (197,4,42,13), (198,2,44,3), (199,4,42,14), (200,4,41,14), (201,4,43,11), (203,4,43,13), (204,4,24,15), (205,2,45,3), (207,4,43,14), (210,4,25,15), (216,4,26,15), (217,2,46,3), (218,4,44,14), (219,4,45,13), (222,4,46,13), (223,4,47,7), (225,2,47,3), (227,4,47,11), (228,4,27,15), (229,4,47,13), (230,4,49,7), (231,4,45,14), (232,4,49,11), (233,4,47,14), (234,4,46,14), (235,4,48,13), (236,2,50,3), (237,4,48,14), (238,4,49,13), (240,4,28,15), (241,4,50,11), (242,4,49,14), (243,4,50,13), (246,2,52,3), (249,4,50,14), (251,4,53,7), (253,4,51,13), (254,4,29,15)]
private lemma sOk3 : checkSmallList smallPrimes sList3 = true := rfl
private def sList4 : List (ℕ × ℕ × ℕ × ℕ) := [(255,4,51,14), (257,4,53,11), (259,4,54,7), (260,2,54,3), (261,4,54,11), (263,4,53,13), (265,4,52,14), (266,2,55,3), (267,4,30,15), (268,4,56,7), (269,4,53,14), (270,2,56,3), (271,4,55,13), (272,4,56,11), (273,4,54,14), (274,2,57,3), (275,4,57,11), (277,4,55,14), (278,4,31,15), (279,2,58,3), (280,4,56,14), (282,2,59,3), (284,4,58,11), (285,4,57,14), (286,4,58,13), (288,4,32,15), (289,4,59,11), (290,4,58,14), (298,4,33,15), (299,4,59,13), (300,2,61,3), (301,4,59,14)]
private lemma sOk4 : checkSmallList smallPrimes sList4 = true := rfl

private def isSmallM (m : ℕ) : Bool :=
  (hasM m sList0 || (hasM m sList1 || (hasM m sList2 || (hasM m sList3 || hasM m sList4))))

private lemma witness_of_isSmallM {m : ℕ} (h : isSmallM m = true) : HasWitness m := by
  unfold isSmallM at h
  simp only [Bool.or_eq_true] at h
  rcases h with h0 | h
  · exact witness_of_hasM nth_small sList0 m sOk0 h0
  rcases h with h1 | h
  · exact witness_of_hasM nth_small sList1 m sOk1 h1
  rcases h with h2 | h
  · exact witness_of_hasM nth_small sList2 m sOk2 h2
  rcases h with h3 | h
  · exact witness_of_hasM nth_small sList3 m sOk3 h3
  exact witness_of_hasM nth_small sList4 m sOk4 h

private lemma p_311 : Nat.Prime 311 := prime_of_lucas (p := 311) (a := 17) (fs := [(2,1),(5,1),(31,1)]) rfl ⟨p_2, p_5, p_31, trivial⟩
private lemma p_313 : Nat.Prime 313 := prime_of_lucas (p := 313) (a := 10) (fs := [(2,3),(3,1),(13,1)]) rfl ⟨p_2, p_3, p_13, trivial⟩
private lemma p_331 : Nat.Prime 331 := prime_of_lucas (p := 331) (a := 3) (fs := [(2,1),(3,1),(5,1),(11,1)]) rfl ⟨p_2, p_3, p_5, p_11, trivial⟩
private lemma p_337 : Nat.Prime 337 := prime_of_lucas (p := 337) (a := 10) (fs := [(2,4),(3,1),(7,1)]) rfl ⟨p_2, p_3, p_7, trivial⟩
private lemma p_347 : Nat.Prime 347 := prime_of_lucas (p := 347) (a := 2) (fs := [(2,1),(173,1)]) rfl ⟨p_2, p_173, trivial⟩
private lemma p_349 : Nat.Prime 349 := prime_of_lucas (p := 349) (a := 2) (fs := [(2,2),(3,1),(29,1)]) rfl ⟨p_2, p_3, p_29, trivial⟩
private lemma p_359 : Nat.Prime 359 := prime_of_lucas (p := 359) (a := 7) (fs := [(2,1),(179,1)]) rfl ⟨p_2, p_179, trivial⟩
private lemma p_367 : Nat.Prime 367 := prime_of_lucas (p := 367) (a := 6) (fs := [(2,1),(3,1),(61,1)]) rfl ⟨p_2, p_3, p_61, trivial⟩
private lemma p_379 : Nat.Prime 379 := prime_of_lucas (p := 379) (a := 2) (fs := [(2,1),(3,3),(7,1)]) rfl ⟨p_2, p_3, p_7, trivial⟩
private lemma p_383 : Nat.Prime 383 := prime_of_lucas (p := 383) (a := 5) (fs := [(2,1),(191,1)]) rfl ⟨p_2, p_191, trivial⟩
private lemma p_397 : Nat.Prime 397 := prime_of_lucas (p := 397) (a := 5) (fs := [(2,2),(3,2),(11,1)]) rfl ⟨p_2, p_3, p_11, trivial⟩
private lemma p_409 : Nat.Prime 409 := prime_of_lucas (p := 409) (a := 21) (fs := [(2,3),(3,1),(17,1)]) rfl ⟨p_2, p_3, p_17, trivial⟩
private lemma p_419 : Nat.Prime 419 := prime_of_lucas (p := 419) (a := 2) (fs := [(2,1),(11,1),(19,1)]) rfl ⟨p_2, p_11, p_19, trivial⟩
private lemma p_421 : Nat.Prime 421 := prime_of_lucas (p := 421) (a := 2) (fs := [(2,2),(3,1),(5,1),(7,1)]) rfl ⟨p_2, p_3, p_5, p_7, trivial⟩
private lemma p_431 : Nat.Prime 431 := prime_of_lucas (p := 431) (a := 7) (fs := [(2,1),(5,1),(43,1)]) rfl ⟨p_2, p_5, p_43, trivial⟩
private lemma p_433 : Nat.Prime 433 := prime_of_lucas (p := 433) (a := 5) (fs := [(2,4),(3,3)]) rfl ⟨p_2, p_3, trivial⟩
private lemma p_439 : Nat.Prime 439 := prime_of_lucas (p := 439) (a := 15) (fs := [(2,1),(3,1),(73,1)]) rfl ⟨p_2, p_3, p_73, trivial⟩
private lemma p_443 : Nat.Prime 443 := prime_of_lucas (p := 443) (a := 2) (fs := [(2,1),(13,1),(17,1)]) rfl ⟨p_2, p_13, p_17, trivial⟩
private lemma p_449 : Nat.Prime 449 := prime_of_lucas (p := 449) (a := 3) (fs := [(2,6),(7,1)]) rfl ⟨p_2, p_7, trivial⟩
private lemma p_457 : Nat.Prime 457 := prime_of_lucas (p := 457) (a := 13) (fs := [(2,3),(3,1),(19,1)]) rfl ⟨p_2, p_3, p_19, trivial⟩
private lemma p_461 : Nat.Prime 461 := prime_of_lucas (p := 461) (a := 2) (fs := [(2,2),(5,1),(23,1)]) rfl ⟨p_2, p_5, p_23, trivial⟩
private lemma p_463 : Nat.Prime 463 := prime_of_lucas (p := 463) (a := 3) (fs := [(2,1),(3,1),(7,1),(11,1)]) rfl ⟨p_2, p_3, p_7, p_11, trivial⟩
private lemma p_467 : Nat.Prime 467 := prime_of_lucas (p := 467) (a := 2) (fs := [(2,1),(233,1)]) rfl ⟨p_2, p_233, trivial⟩
private lemma p_487 : Nat.Prime 487 := prime_of_lucas (p := 487) (a := 3) (fs := [(2,1),(3,5)]) rfl ⟨p_2, p_3, trivial⟩
private lemma p_491 : Nat.Prime 491 := prime_of_lucas (p := 491) (a := 2) (fs := [(2,1),(5,1),(7,2)]) rfl ⟨p_2, p_5, p_7, trivial⟩
private lemma p_503 : Nat.Prime 503 := prime_of_lucas (p := 503) (a := 5) (fs := [(2,1),(251,1)]) rfl ⟨p_2, p_251, trivial⟩
private lemma p_509 : Nat.Prime 509 := prime_of_lucas (p := 509) (a := 2) (fs := [(2,2),(127,1)]) rfl ⟨p_2, p_127, trivial⟩
private lemma p_521 : Nat.Prime 521 := prime_of_lucas (p := 521) (a := 3) (fs := [(2,3),(5,1),(13,1)]) rfl ⟨p_2, p_5, p_13, trivial⟩
private lemma p_541 : Nat.Prime 541 := prime_of_lucas (p := 541) (a := 2) (fs := [(2,2),(3,3),(5,1)]) rfl ⟨p_2, p_3, p_5, trivial⟩
private lemma p_557 : Nat.Prime 557 := prime_of_lucas (p := 557) (a := 2) (fs := [(2,2),(139,1)]) rfl ⟨p_2, p_139, trivial⟩
private lemma p_563 : Nat.Prime 563 := prime_of_lucas (p := 563) (a := 2) (fs := [(2,1),(281,1)]) rfl ⟨p_2, p_281, trivial⟩
private lemma p_569 : Nat.Prime 569 := prime_of_lucas (p := 569) (a := 3) (fs := [(2,3),(71,1)]) rfl ⟨p_2, p_71, trivial⟩
private lemma p_577 : Nat.Prime 577 := prime_of_lucas (p := 577) (a := 5) (fs := [(2,6),(3,2)]) rfl ⟨p_2, p_3, trivial⟩
private lemma p_593 : Nat.Prime 593 := prime_of_lucas (p := 593) (a := 3) (fs := [(2,4),(37,1)]) rfl ⟨p_2, p_37, trivial⟩
private lemma p_607 : Nat.Prime 607 := prime_of_lucas (p := 607) (a := 3) (fs := [(2,1),(3,1),(101,1)]) rfl ⟨p_2, p_3, p_101, trivial⟩
private lemma p_617 : Nat.Prime 617 := prime_of_lucas (p := 617) (a := 3) (fs := [(2,3),(7,1),(11,1)]) rfl ⟨p_2, p_7, p_11, trivial⟩
private lemma p_619 : Nat.Prime 619 := prime_of_lucas (p := 619) (a := 2) (fs := [(2,1),(3,1),(103,1)]) rfl ⟨p_2, p_3, p_103, trivial⟩
private lemma p_643 : Nat.Prime 643 := prime_of_lucas (p := 643) (a := 11) (fs := [(2,1),(3,1),(107,1)]) rfl ⟨p_2, p_3, p_107, trivial⟩
private lemma p_653 : Nat.Prime 653 := prime_of_lucas (p := 653) (a := 2) (fs := [(2,2),(163,1)]) rfl ⟨p_2, p_163, trivial⟩
private lemma p_661 : Nat.Prime 661 := prime_of_lucas (p := 661) (a := 2) (fs := [(2,2),(3,1),(5,1),(11,1)]) rfl ⟨p_2, p_3, p_5, p_11, trivial⟩
private lemma p_673 : Nat.Prime 673 := prime_of_lucas (p := 673) (a := 5) (fs := [(2,5),(3,1),(7,1)]) rfl ⟨p_2, p_3, p_7, trivial⟩
private lemma p_677 : Nat.Prime 677 := prime_of_lucas (p := 677) (a := 2) (fs := [(2,2),(13,2)]) rfl ⟨p_2, p_13, trivial⟩
private lemma p_683 : Nat.Prime 683 := prime_of_lucas (p := 683) (a := 5) (fs := [(2,1),(11,1),(31,1)]) rfl ⟨p_2, p_11, p_31, trivial⟩
private lemma p_709 : Nat.Prime 709 := prime_of_lucas (p := 709) (a := 2) (fs := [(2,2),(3,1),(59,1)]) rfl ⟨p_2, p_3, p_59, trivial⟩
private lemma p_719 : Nat.Prime 719 := prime_of_lucas (p := 719) (a := 11) (fs := [(2,1),(359,1)]) rfl ⟨p_2, p_359, trivial⟩
private lemma p_739 : Nat.Prime 739 := prime_of_lucas (p := 739) (a := 3) (fs := [(2,1),(3,2),(41,1)]) rfl ⟨p_2, p_3, p_41, trivial⟩
private lemma p_751 : Nat.Prime 751 := prime_of_lucas (p := 751) (a := 3) (fs := [(2,1),(3,1),(5,3)]) rfl ⟨p_2, p_3, p_5, trivial⟩
private lemma p_757 : Nat.Prime 757 := prime_of_lucas (p := 757) (a := 2) (fs := [(2,2),(3,3),(7,1)]) rfl ⟨p_2, p_3, p_7, trivial⟩
private lemma p_787 : Nat.Prime 787 := prime_of_lucas (p := 787) (a := 2) (fs := [(2,1),(3,1),(131,1)]) rfl ⟨p_2, p_3, p_131, trivial⟩
private lemma p_839 : Nat.Prime 839 := prime_of_lucas (p := 839) (a := 11) (fs := [(2,1),(419,1)]) rfl ⟨p_2, p_419, trivial⟩
private lemma p_857 : Nat.Prime 857 := prime_of_lucas (p := 857) (a := 3) (fs := [(2,3),(107,1)]) rfl ⟨p_2, p_107, trivial⟩
private lemma p_863 : Nat.Prime 863 := prime_of_lucas (p := 863) (a := 5) (fs := [(2,1),(431,1)]) rfl ⟨p_2, p_431, trivial⟩
private lemma p_881 : Nat.Prime 881 := prime_of_lucas (p := 881) (a := 3) (fs := [(2,4),(5,1),(11,1)]) rfl ⟨p_2, p_5, p_11, trivial⟩
private lemma p_887 : Nat.Prime 887 := prime_of_lucas (p := 887) (a := 5) (fs := [(2,1),(443,1)]) rfl ⟨p_2, p_443, trivial⟩
private lemma p_907 : Nat.Prime 907 := prime_of_lucas (p := 907) (a := 2) (fs := [(2,1),(3,1),(151,1)]) rfl ⟨p_2, p_3, p_151, trivial⟩
private lemma p_919 : Nat.Prime 919 := prime_of_lucas (p := 919) (a := 7) (fs := [(2,1),(3,3),(17,1)]) rfl ⟨p_2, p_3, p_17, trivial⟩
private lemma p_941 : Nat.Prime 941 := prime_of_lucas (p := 941) (a := 2) (fs := [(2,2),(5,1),(47,1)]) rfl ⟨p_2, p_5, p_47, trivial⟩
private lemma p_947 : Nat.Prime 947 := prime_of_lucas (p := 947) (a := 2) (fs := [(2,1),(11,1),(43,1)]) rfl ⟨p_2, p_11, p_43, trivial⟩
private lemma p_953 : Nat.Prime 953 := prime_of_lucas (p := 953) (a := 3) (fs := [(2,3),(7,1),(17,1)]) rfl ⟨p_2, p_7, p_17, trivial⟩
private lemma p_997 : Nat.Prime 997 := prime_of_lucas (p := 997) (a := 7) (fs := [(2,2),(3,1),(83,1)]) rfl ⟨p_2, p_3, p_83, trivial⟩
private lemma p_1033 : Nat.Prime 1033 := prime_of_lucas (p := 1033) (a := 5) (fs := [(2,3),(3,1),(43,1)]) rfl ⟨p_2, p_3, p_43, trivial⟩
private lemma p_1051 : Nat.Prime 1051 := prime_of_lucas (p := 1051) (a := 7) (fs := [(2,1),(3,1),(5,2),(7,1)]) rfl ⟨p_2, p_3, p_5, p_7, trivial⟩
private lemma p_1063 : Nat.Prime 1063 := prime_of_lucas (p := 1063) (a := 3) (fs := [(2,1),(3,2),(59,1)]) rfl ⟨p_2, p_3, p_59, trivial⟩
private lemma p_1087 : Nat.Prime 1087 := prime_of_lucas (p := 1087) (a := 3) (fs := [(2,1),(3,1),(181,1)]) rfl ⟨p_2, p_3, p_181, trivial⟩
private lemma p_1103 : Nat.Prime 1103 := prime_of_lucas (p := 1103) (a := 5) (fs := [(2,1),(19,1),(29,1)]) rfl ⟨p_2, p_19, p_29, trivial⟩
private lemma p_1129 : Nat.Prime 1129 := prime_of_lucas (p := 1129) (a := 11) (fs := [(2,3),(3,1),(47,1)]) rfl ⟨p_2, p_3, p_47, trivial⟩
private lemma p_1181 : Nat.Prime 1181 := prime_of_lucas (p := 1181) (a := 7) (fs := [(2,2),(5,1),(59,1)]) rfl ⟨p_2, p_5, p_59, trivial⟩
private lemma p_1193 : Nat.Prime 1193 := prime_of_lucas (p := 1193) (a := 3) (fs := [(2,3),(149,1)]) rfl ⟨p_2, p_149, trivial⟩
private lemma p_1231 : Nat.Prime 1231 := prime_of_lucas (p := 1231) (a := 3) (fs := [(2,1),(3,1),(5,1),(41,1)]) rfl ⟨p_2, p_3, p_5, p_41, trivial⟩
private lemma p_1277 : Nat.Prime 1277 := prime_of_lucas (p := 1277) (a := 2) (fs := [(2,2),(11,1),(29,1)]) rfl ⟨p_2, p_11, p_29, trivial⟩
private lemma p_1291 : Nat.Prime 1291 := prime_of_lucas (p := 1291) (a := 2) (fs := [(2,1),(3,1),(5,1),(43,1)]) rfl ⟨p_2, p_3, p_5, p_43, trivial⟩
private lemma p_1361 : Nat.Prime 1361 := prime_of_lucas (p := 1361) (a := 3) (fs := [(2,4),(5,1),(17,1)]) rfl ⟨p_2, p_5, p_17, trivial⟩
private lemma p_1367 : Nat.Prime 1367 := prime_of_lucas (p := 1367) (a := 5) (fs := [(2,1),(683,1)]) rfl ⟨p_2, p_683, trivial⟩
private lemma p_1373 : Nat.Prime 1373 := prime_of_lucas (p := 1373) (a := 2) (fs := [(2,2),(7,3)]) rfl ⟨p_2, p_7, trivial⟩
private lemma p_1423 : Nat.Prime 1423 := prime_of_lucas (p := 1423) (a := 3) (fs := [(2,1),(3,2),(79,1)]) rfl ⟨p_2, p_3, p_79, trivial⟩
private lemma p_1439 : Nat.Prime 1439 := prime_of_lucas (p := 1439) (a := 7) (fs := [(2,1),(719,1)]) rfl ⟨p_2, p_719, trivial⟩
private lemma p_1451 : Nat.Prime 1451 := prime_of_lucas (p := 1451) (a := 2) (fs := [(2,1),(5,2),(29,1)]) rfl ⟨p_2, p_5, p_29, trivial⟩
private lemma p_1453 : Nat.Prime 1453 := prime_of_lucas (p := 1453) (a := 2) (fs := [(2,2),(3,1),(11,2)]) rfl ⟨p_2, p_3, p_11, trivial⟩
private lemma p_1459 : Nat.Prime 1459 := prime_of_lucas (p := 1459) (a := 3) (fs := [(2,1),(3,6)]) rfl ⟨p_2, p_3, trivial⟩
private lemma p_1471 : Nat.Prime 1471 := prime_of_lucas (p := 1471) (a := 6) (fs := [(2,1),(3,1),(5,1),(7,2)]) rfl ⟨p_2, p_3, p_5, p_7, trivial⟩
private lemma p_1481 : Nat.Prime 1481 := prime_of_lucas (p := 1481) (a := 3) (fs := [(2,3),(5,1),(37,1)]) rfl ⟨p_2, p_5, p_37, trivial⟩
private lemma p_1489 : Nat.Prime 1489 := prime_of_lucas (p := 1489) (a := 14) (fs := [(2,4),(3,1),(31,1)]) rfl ⟨p_2, p_3, p_31, trivial⟩
private lemma p_1549 : Nat.Prime 1549 := prime_of_lucas (p := 1549) (a := 2) (fs := [(2,2),(3,2),(43,1)]) rfl ⟨p_2, p_3, p_43, trivial⟩
private lemma p_1579 : Nat.Prime 1579 := prime_of_lucas (p := 1579) (a := 3) (fs := [(2,1),(3,1),(263,1)]) rfl ⟨p_2, p_3, p_263, trivial⟩
private lemma p_1601 : Nat.Prime 1601 := prime_of_lucas (p := 1601) (a := 3) (fs := [(2,6),(5,2)]) rfl ⟨p_2, p_5, trivial⟩
private lemma p_1613 : Nat.Prime 1613 := prime_of_lucas (p := 1613) (a := 3) (fs := [(2,2),(13,1),(31,1)]) rfl ⟨p_2, p_13, p_31, trivial⟩
private lemma p_1663 : Nat.Prime 1663 := prime_of_lucas (p := 1663) (a := 3) (fs := [(2,1),(3,1),(277,1)]) rfl ⟨p_2, p_3, p_277, trivial⟩
private lemma p_1667 : Nat.Prime 1667 := prime_of_lucas (p := 1667) (a := 2) (fs := [(2,1),(7,2),(17,1)]) rfl ⟨p_2, p_7, p_17, trivial⟩
private lemma p_1669 : Nat.Prime 1669 := prime_of_lucas (p := 1669) (a := 2) (fs := [(2,2),(3,1),(139,1)]) rfl ⟨p_2, p_3, p_139, trivial⟩
private lemma p_1693 : Nat.Prime 1693 := prime_of_lucas (p := 1693) (a := 2) (fs := [(2,2),(3,2),(47,1)]) rfl ⟨p_2, p_3, p_47, trivial⟩
private lemma p_1697 : Nat.Prime 1697 := prime_of_lucas (p := 1697) (a := 3) (fs := [(2,5),(53,1)]) rfl ⟨p_2, p_53, trivial⟩
private lemma p_1709 : Nat.Prime 1709 := prime_of_lucas (p := 1709) (a := 3) (fs := [(2,2),(7,1),(61,1)]) rfl ⟨p_2, p_7, p_61, trivial⟩
private lemma p_1723 : Nat.Prime 1723 := prime_of_lucas (p := 1723) (a := 3) (fs := [(2,1),(3,1),(7,1),(41,1)]) rfl ⟨p_2, p_3, p_7, p_41, trivial⟩
private lemma p_1741 : Nat.Prime 1741 := prime_of_lucas (p := 1741) (a := 2) (fs := [(2,2),(3,1),(5,1),(29,1)]) rfl ⟨p_2, p_3, p_5, p_29, trivial⟩
private lemma p_1747 : Nat.Prime 1747 := prime_of_lucas (p := 1747) (a := 2) (fs := [(2,1),(3,2),(97,1)]) rfl ⟨p_2, p_3, p_97, trivial⟩
private lemma p_1801 : Nat.Prime 1801 := prime_of_lucas (p := 1801) (a := 11) (fs := [(2,3),(3,2),(5,2)]) rfl ⟨p_2, p_3, p_5, trivial⟩
private lemma p_1811 : Nat.Prime 1811 := prime_of_lucas (p := 1811) (a := 6) (fs := [(2,1),(5,1),(181,1)]) rfl ⟨p_2, p_5, p_181, trivial⟩
private lemma p_1861 : Nat.Prime 1861 := prime_of_lucas (p := 1861) (a := 2) (fs := [(2,2),(3,1),(5,1),(31,1)]) rfl ⟨p_2, p_3, p_5, p_31, trivial⟩
private lemma p_1889 : Nat.Prime 1889 := prime_of_lucas (p := 1889) (a := 3) (fs := [(2,5),(59,1)]) rfl ⟨p_2, p_59, trivial⟩
private lemma p_1949 : Nat.Prime 1949 := prime_of_lucas (p := 1949) (a := 2) (fs := [(2,2),(487,1)]) rfl ⟨p_2, p_487, trivial⟩
private lemma p_1973 : Nat.Prime 1973 := prime_of_lucas (p := 1973) (a := 2) (fs := [(2,2),(17,1),(29,1)]) rfl ⟨p_2, p_17, p_29, trivial⟩
private lemma p_1987 : Nat.Prime 1987 := prime_of_lucas (p := 1987) (a := 2) (fs := [(2,1),(3,1),(331,1)]) rfl ⟨p_2, p_3, p_331, trivial⟩
private lemma p_2069 : Nat.Prime 2069 := prime_of_lucas (p := 2069) (a := 2) (fs := [(2,2),(11,1),(47,1)]) rfl ⟨p_2, p_11, p_47, trivial⟩
private lemma p_2083 : Nat.Prime 2083 := prime_of_lucas (p := 2083) (a := 2) (fs := [(2,1),(3,1),(347,1)]) rfl ⟨p_2, p_3, p_347, trivial⟩
private lemma p_2087 : Nat.Prime 2087 := prime_of_lucas (p := 2087) (a := 5) (fs := [(2,1),(7,1),(149,1)]) rfl ⟨p_2, p_7, p_149, trivial⟩
private lemma p_2111 : Nat.Prime 2111 := prime_of_lucas (p := 2111) (a := 7) (fs := [(2,1),(5,1),(211,1)]) rfl ⟨p_2, p_5, p_211, trivial⟩
private lemma p_2129 : Nat.Prime 2129 := prime_of_lucas (p := 2129) (a := 3) (fs := [(2,4),(7,1),(19,1)]) rfl ⟨p_2, p_7, p_19, trivial⟩
private lemma p_2221 : Nat.Prime 2221 := prime_of_lucas (p := 2221) (a := 2) (fs := [(2,2),(3,1),(5,1),(37,1)]) rfl ⟨p_2, p_3, p_5, p_37, trivial⟩
private lemma p_2251 : Nat.Prime 2251 := prime_of_lucas (p := 2251) (a := 7) (fs := [(2,1),(3,2),(5,3)]) rfl ⟨p_2, p_3, p_5, trivial⟩
private lemma p_2297 : Nat.Prime 2297 := prime_of_lucas (p := 2297) (a := 5) (fs := [(2,3),(7,1),(41,1)]) rfl ⟨p_2, p_7, p_41, trivial⟩
private lemma p_2309 : Nat.Prime 2309 := prime_of_lucas (p := 2309) (a := 2) (fs := [(2,2),(577,1)]) rfl ⟨p_2, p_577, trivial⟩
private lemma p_2351 : Nat.Prime 2351 := prime_of_lucas (p := 2351) (a := 13) (fs := [(2,1),(5,2),(47,1)]) rfl ⟨p_2, p_5, p_47, trivial⟩
private lemma p_2357 : Nat.Prime 2357 := prime_of_lucas (p := 2357) (a := 2) (fs := [(2,2),(19,1),(31,1)]) rfl ⟨p_2, p_19, p_31, trivial⟩
private lemma p_2399 : Nat.Prime 2399 := prime_of_lucas (p := 2399) (a := 11) (fs := [(2,1),(11,1),(109,1)]) rfl ⟨p_2, p_11, p_109, trivial⟩
private lemma p_2411 : Nat.Prime 2411 := prime_of_lucas (p := 2411) (a := 6) (fs := [(2,1),(5,1),(241,1)]) rfl ⟨p_2, p_5, p_241, trivial⟩
private lemma p_2467 : Nat.Prime 2467 := prime_of_lucas (p := 2467) (a := 2) (fs := [(2,1),(3,2),(137,1)]) rfl ⟨p_2, p_3, p_137, trivial⟩
private lemma p_2503 : Nat.Prime 2503 := prime_of_lucas (p := 2503) (a := 3) (fs := [(2,1),(3,2),(139,1)]) rfl ⟨p_2, p_3, p_139, trivial⟩
private lemma p_2521 : Nat.Prime 2521 := prime_of_lucas (p := 2521) (a := 17) (fs := [(2,3),(3,2),(5,1),(7,1)]) rfl ⟨p_2, p_3, p_5, p_7, trivial⟩
private lemma p_2543 : Nat.Prime 2543 := prime_of_lucas (p := 2543) (a := 5) (fs := [(2,1),(31,1),(41,1)]) rfl ⟨p_2, p_31, p_41, trivial⟩
private lemma p_2657 : Nat.Prime 2657 := prime_of_lucas (p := 2657) (a := 3) (fs := [(2,5),(83,1)]) rfl ⟨p_2, p_83, trivial⟩
private lemma p_2683 : Nat.Prime 2683 := prime_of_lucas (p := 2683) (a := 2) (fs := [(2,1),(3,2),(149,1)]) rfl ⟨p_2, p_3, p_149, trivial⟩
private lemma p_2711 : Nat.Prime 2711 := prime_of_lucas (p := 2711) (a := 7) (fs := [(2,1),(5,1),(271,1)]) rfl ⟨p_2, p_5, p_271, trivial⟩
private lemma p_2713 : Nat.Prime 2713 := prime_of_lucas (p := 2713) (a := 5) (fs := [(2,3),(3,1),(113,1)]) rfl ⟨p_2, p_3, p_113, trivial⟩
private lemma p_2741 : Nat.Prime 2741 := prime_of_lucas (p := 2741) (a := 2) (fs := [(2,2),(5,1),(137,1)]) rfl ⟨p_2, p_5, p_137, trivial⟩
private lemma p_2753 : Nat.Prime 2753 := prime_of_lucas (p := 2753) (a := 3) (fs := [(2,6),(43,1)]) rfl ⟨p_2, p_43, trivial⟩
private lemma p_2861 : Nat.Prime 2861 := prime_of_lucas (p := 2861) (a := 2) (fs := [(2,2),(5,1),(11,1),(13,1)]) rfl ⟨p_2, p_5, p_11, p_13, trivial⟩
private lemma p_2879 : Nat.Prime 2879 := prime_of_lucas (p := 2879) (a := 7) (fs := [(2,1),(1439,1)]) rfl ⟨p_2, p_1439, trivial⟩
private lemma p_2887 : Nat.Prime 2887 := prime_of_lucas (p := 2887) (a := 5) (fs := [(2,1),(3,1),(13,1),(37,1)]) rfl ⟨p_2, p_3, p_13, p_37, trivial⟩
private lemma p_2897 : Nat.Prime 2897 := prime_of_lucas (p := 2897) (a := 3) (fs := [(2,4),(181,1)]) rfl ⟨p_2, p_181, trivial⟩
private lemma p_2939 : Nat.Prime 2939 := prime_of_lucas (p := 2939) (a := 2) (fs := [(2,1),(13,1),(113,1)]) rfl ⟨p_2, p_13, p_113, trivial⟩
private lemma p_3019 : Nat.Prime 3019 := prime_of_lucas (p := 3019) (a := 2) (fs := [(2,1),(3,1),(503,1)]) rfl ⟨p_2, p_3, p_503, trivial⟩
private lemma p_3061 : Nat.Prime 3061 := prime_of_lucas (p := 3061) (a := 6) (fs := [(2,2),(3,2),(5,1),(17,1)]) rfl ⟨p_2, p_3, p_5, p_17, trivial⟩
private lemma p_3163 : Nat.Prime 3163 := prime_of_lucas (p := 3163) (a := 3) (fs := [(2,1),(3,1),(17,1),(31,1)]) rfl ⟨p_2, p_3, p_17, p_31, trivial⟩
private lemma p_3181 : Nat.Prime 3181 := prime_of_lucas (p := 3181) (a := 7) (fs := [(2,2),(3,1),(5,1),(53,1)]) rfl ⟨p_2, p_3, p_5, p_53, trivial⟩
private lemma p_3491 : Nat.Prime 3491 := prime_of_lucas (p := 3491) (a := 2) (fs := [(2,1),(5,1),(349,1)]) rfl ⟨p_2, p_5, p_349, trivial⟩
private lemma p_3511 : Nat.Prime 3511 := prime_of_lucas (p := 3511) (a := 7) (fs := [(2,1),(3,3),(5,1),(13,1)]) rfl ⟨p_2, p_3, p_5, p_13, trivial⟩
private lemma p_3539 : Nat.Prime 3539 := prime_of_lucas (p := 3539) (a := 2) (fs := [(2,1),(29,1),(61,1)]) rfl ⟨p_2, p_29, p_61, trivial⟩
private lemma p_3779 : Nat.Prime 3779 := prime_of_lucas (p := 3779) (a := 2) (fs := [(2,1),(1889,1)]) rfl ⟨p_2, p_1889, trivial⟩
private lemma p_3931 : Nat.Prime 3931 := prime_of_lucas (p := 3931) (a := 2) (fs := [(2,1),(3,1),(5,1),(131,1)]) rfl ⟨p_2, p_3, p_5, p_131, trivial⟩
private lemma p_3943 : Nat.Prime 3943 := prime_of_lucas (p := 3943) (a := 3) (fs := [(2,1),(3,3),(73,1)]) rfl ⟨p_2, p_3, p_73, trivial⟩
private lemma p_3989 : Nat.Prime 3989 := prime_of_lucas (p := 3989) (a := 2) (fs := [(2,2),(997,1)]) rfl ⟨p_2, p_997, trivial⟩
private lemma p_4129 : Nat.Prime 4129 := prime_of_lucas (p := 4129) (a := 13) (fs := [(2,5),(3,1),(43,1)]) rfl ⟨p_2, p_3, p_43, trivial⟩
private lemma p_4211 : Nat.Prime 4211 := prime_of_lucas (p := 4211) (a := 6) (fs := [(2,1),(5,1),(421,1)]) rfl ⟨p_2, p_5, p_421, trivial⟩
private lemma p_4243 : Nat.Prime 4243 := prime_of_lucas (p := 4243) (a := 2) (fs := [(2,1),(3,1),(7,1),(101,1)]) rfl ⟨p_2, p_3, p_7, p_101, trivial⟩
private lemma p_4421 : Nat.Prime 4421 := prime_of_lucas (p := 4421) (a := 3) (fs := [(2,2),(5,1),(13,1),(17,1)]) rfl ⟨p_2, p_5, p_13, p_17, trivial⟩
private lemma p_4447 : Nat.Prime 4447 := prime_of_lucas (p := 4447) (a := 3) (fs := [(2,1),(3,2),(13,1),(19,1)]) rfl ⟨p_2, p_3, p_13, p_19, trivial⟩
private lemma p_4481 : Nat.Prime 4481 := prime_of_lucas (p := 4481) (a := 3) (fs := [(2,7),(5,1),(7,1)]) rfl ⟨p_2, p_5, p_7, trivial⟩
private lemma p_4637 : Nat.Prime 4637 := prime_of_lucas (p := 4637) (a := 2) (fs := [(2,2),(19,1),(61,1)]) rfl ⟨p_2, p_19, p_61, trivial⟩
private lemma p_4721 : Nat.Prime 4721 := prime_of_lucas (p := 4721) (a := 6) (fs := [(2,4),(5,1),(59,1)]) rfl ⟨p_2, p_5, p_59, trivial⟩
private lemma p_4759 : Nat.Prime 4759 := prime_of_lucas (p := 4759) (a := 3) (fs := [(2,1),(3,1),(13,1),(61,1)]) rfl ⟨p_2, p_3, p_13, p_61, trivial⟩
private lemma p_4799 : Nat.Prime 4799 := prime_of_lucas (p := 4799) (a := 7) (fs := [(2,1),(2399,1)]) rfl ⟨p_2, p_2399, trivial⟩
private lemma p_4903 : Nat.Prime 4903 := prime_of_lucas (p := 4903) (a := 3) (fs := [(2,1),(3,1),(19,1),(43,1)]) rfl ⟨p_2, p_3, p_19, p_43, trivial⟩
private lemma p_5081 : Nat.Prime 5081 := prime_of_lucas (p := 5081) (a := 3) (fs := [(2,3),(5,1),(127,1)]) rfl ⟨p_2, p_5, p_127, trivial⟩
private lemma p_5087 : Nat.Prime 5087 := prime_of_lucas (p := 5087) (a := 5) (fs := [(2,1),(2543,1)]) rfl ⟨p_2, p_2543, trivial⟩
private lemma p_5167 : Nat.Prime 5167 := prime_of_lucas (p := 5167) (a := 6) (fs := [(2,1),(3,2),(7,1),(41,1)]) rfl ⟨p_2, p_3, p_7, p_41, trivial⟩
private lemma p_5333 : Nat.Prime 5333 := prime_of_lucas (p := 5333) (a := 2) (fs := [(2,2),(31,1),(43,1)]) rfl ⟨p_2, p_31, p_43, trivial⟩
private lemma p_5483 : Nat.Prime 5483 := prime_of_lucas (p := 5483) (a := 2) (fs := [(2,1),(2741,1)]) rfl ⟨p_2, p_2741, trivial⟩
private lemma p_5501 : Nat.Prime 5501 := prime_of_lucas (p := 5501) (a := 2) (fs := [(2,2),(5,3),(11,1)]) rfl ⟨p_2, p_5, p_11, trivial⟩
private lemma p_5573 : Nat.Prime 5573 := prime_of_lucas (p := 5573) (a := 2) (fs := [(2,2),(7,1),(199,1)]) rfl ⟨p_2, p_7, p_199, trivial⟩
private lemma p_5591 : Nat.Prime 5591 := prime_of_lucas (p := 5591) (a := 11) (fs := [(2,1),(5,1),(13,1),(43,1)]) rfl ⟨p_2, p_5, p_13, p_43, trivial⟩
private lemma p_5903 : Nat.Prime 5903 := prime_of_lucas (p := 5903) (a := 5) (fs := [(2,1),(13,1),(227,1)]) rfl ⟨p_2, p_13, p_227, trivial⟩
private lemma p_6037 : Nat.Prime 6037 := prime_of_lucas (p := 6037) (a := 5) (fs := [(2,2),(3,1),(503,1)]) rfl ⟨p_2, p_3, p_503, trivial⟩
private lemma p_6067 : Nat.Prime 6067 := prime_of_lucas (p := 6067) (a := 2) (fs := [(2,1),(3,2),(337,1)]) rfl ⟨p_2, p_3, p_337, trivial⟩
private lemma p_6101 : Nat.Prime 6101 := prime_of_lucas (p := 6101) (a := 2) (fs := [(2,2),(5,2),(61,1)]) rfl ⟨p_2, p_5, p_61, trivial⟩
private lemma p_6199 : Nat.Prime 6199 := prime_of_lucas (p := 6199) (a := 3) (fs := [(2,1),(3,1),(1033,1)]) rfl ⟨p_2, p_3, p_1033, trivial⟩
private lemma p_6211 : Nat.Prime 6211 := prime_of_lucas (p := 6211) (a := 2) (fs := [(2,1),(3,3),(5,1),(23,1)]) rfl ⟨p_2, p_3, p_5, p_23, trivial⟩
private lemma p_6263 : Nat.Prime 6263 := prime_of_lucas (p := 6263) (a := 5) (fs := [(2,1),(31,1),(101,1)]) rfl ⟨p_2, p_31, p_101, trivial⟩
private lemma p_6287 : Nat.Prime 6287 := prime_of_lucas (p := 6287) (a := 7) (fs := [(2,1),(7,1),(449,1)]) rfl ⟨p_2, p_7, p_449, trivial⟩
private lemma p_6301 : Nat.Prime 6301 := prime_of_lucas (p := 6301) (a := 10) (fs := [(2,2),(3,2),(5,2),(7,1)]) rfl ⟨p_2, p_3, p_5, p_7, trivial⟩
private lemma p_6329 : Nat.Prime 6329 := prime_of_lucas (p := 6329) (a := 3) (fs := [(2,3),(7,1),(113,1)]) rfl ⟨p_2, p_7, p_113, trivial⟩
private lemma p_6361 : Nat.Prime 6361 := prime_of_lucas (p := 6361) (a := 19) (fs := [(2,3),(3,1),(5,1),(53,1)]) rfl ⟨p_2, p_3, p_5, p_53, trivial⟩
private lemma p_6421 : Nat.Prime 6421 := prime_of_lucas (p := 6421) (a := 6) (fs := [(2,2),(3,1),(5,1),(107,1)]) rfl ⟨p_2, p_3, p_5, p_107, trivial⟩
private lemma p_6619 : Nat.Prime 6619 := prime_of_lucas (p := 6619) (a := 2) (fs := [(2,1),(3,1),(1103,1)]) rfl ⟨p_2, p_3, p_1103, trivial⟩
private lemma p_6983 : Nat.Prime 6983 := prime_of_lucas (p := 6983) (a := 5) (fs := [(2,1),(3491,1)]) rfl ⟨p_2, p_3491, trivial⟩
private lemma p_6997 : Nat.Prime 6997 := prime_of_lucas (p := 6997) (a := 5) (fs := [(2,2),(3,1),(11,1),(53,1)]) rfl ⟨p_2, p_3, p_11, p_53, trivial⟩
private lemma p_7079 : Nat.Prime 7079 := prime_of_lucas (p := 7079) (a := 7) (fs := [(2,1),(3539,1)]) rfl ⟨p_2, p_3539, trivial⟩
private lemma p_7411 : Nat.Prime 7411 := prime_of_lucas (p := 7411) (a := 2) (fs := [(2,1),(3,1),(5,1),(13,1),(19,1)]) rfl ⟨p_2, p_3, p_5, p_13, p_19, trivial⟩
private lemma p_7559 : Nat.Prime 7559 := prime_of_lucas (p := 7559) (a := 13) (fs := [(2,1),(3779,1)]) rfl ⟨p_2, p_3779, trivial⟩
private lemma p_7577 : Nat.Prime 7577 := prime_of_lucas (p := 7577) (a := 3) (fs := [(2,3),(947,1)]) rfl ⟨p_2, p_947, trivial⟩
private lemma p_7933 : Nat.Prime 7933 := prime_of_lucas (p := 7933) (a := 2) (fs := [(2,2),(3,1),(661,1)]) rfl ⟨p_2, p_3, p_661, trivial⟩
private lemma p_7937 : Nat.Prime 7937 := prime_of_lucas (p := 7937) (a := 3) (fs := [(2,8),(31,1)]) rfl ⟨p_2, p_31, trivial⟩
private lemma p_7949 : Nat.Prime 7949 := prime_of_lucas (p := 7949) (a := 2) (fs := [(2,2),(1987,1)]) rfl ⟨p_2, p_1987, trivial⟩
private lemma p_8423 : Nat.Prime 8423 := prime_of_lucas (p := 8423) (a := 5) (fs := [(2,1),(4211,1)]) rfl ⟨p_2, p_4211, trivial⟩
private lemma p_8461 : Nat.Prime 8461 := prime_of_lucas (p := 8461) (a := 6) (fs := [(2,2),(3,2),(5,1),(47,1)]) rfl ⟨p_2, p_3, p_5, p_47, trivial⟩
private lemma p_8707 : Nat.Prime 8707 := prime_of_lucas (p := 8707) (a := 5) (fs := [(2,1),(3,1),(1451,1)]) rfl ⟨p_2, p_3, p_1451, trivial⟩
private lemma p_8803 : Nat.Prime 8803 := prime_of_lucas (p := 8803) (a := 2) (fs := [(2,1),(3,3),(163,1)]) rfl ⟨p_2, p_3, p_163, trivial⟩
private lemma p_8849 : Nat.Prime 8849 := prime_of_lucas (p := 8849) (a := 3) (fs := [(2,4),(7,1),(79,1)]) rfl ⟨p_2, p_7, p_79, trivial⟩
private lemma p_8951 : Nat.Prime 8951 := prime_of_lucas (p := 8951) (a := 13) (fs := [(2,1),(5,2),(179,1)]) rfl ⟨p_2, p_5, p_179, trivial⟩
private lemma p_9011 : Nat.Prime 9011 := prime_of_lucas (p := 9011) (a := 2) (fs := [(2,1),(5,1),(17,1),(53,1)]) rfl ⟨p_2, p_5, p_17, p_53, trivial⟩
private lemma p_9043 : Nat.Prime 9043 := prime_of_lucas (p := 9043) (a := 3) (fs := [(2,1),(3,1),(11,1),(137,1)]) rfl ⟨p_2, p_3, p_11, p_137, trivial⟩
private lemma p_9103 : Nat.Prime 9103 := prime_of_lucas (p := 9103) (a := 6) (fs := [(2,1),(3,1),(37,1),(41,1)]) rfl ⟨p_2, p_3, p_37, p_41, trivial⟩
private lemma p_9341 : Nat.Prime 9341 := prime_of_lucas (p := 9341) (a := 2) (fs := [(2,2),(5,1),(467,1)]) rfl ⟨p_2, p_5, p_467, trivial⟩
private lemma p_9619 : Nat.Prime 9619 := prime_of_lucas (p := 9619) (a := 2) (fs := [(2,1),(3,1),(7,1),(229,1)]) rfl ⟨p_2, p_3, p_7, p_229, trivial⟩
private lemma p_9629 : Nat.Prime 9629 := prime_of_lucas (p := 9629) (a := 2) (fs := [(2,2),(29,1),(83,1)]) rfl ⟨p_2, p_29, p_83, trivial⟩
private lemma p_10133 : Nat.Prime 10133 := prime_of_lucas (p := 10133) (a := 2) (fs := [(2,2),(17,1),(149,1)]) rfl ⟨p_2, p_17, p_149, trivial⟩
private lemma p_10253 : Nat.Prime 10253 := prime_of_lucas (p := 10253) (a := 2) (fs := [(2,2),(11,1),(233,1)]) rfl ⟨p_2, p_11, p_233, trivial⟩
private lemma p_10853 : Nat.Prime 10853 := prime_of_lucas (p := 10853) (a := 2) (fs := [(2,2),(2713,1)]) rfl ⟨p_2, p_2713, trivial⟩
private lemma p_10859 : Nat.Prime 10859 := prime_of_lucas (p := 10859) (a := 2) (fs := [(2,1),(61,1),(89,1)]) rfl ⟨p_2, p_61, p_89, trivial⟩
private lemma p_10993 : Nat.Prime 10993 := prime_of_lucas (p := 10993) (a := 7) (fs := [(2,4),(3,1),(229,1)]) rfl ⟨p_2, p_3, p_229, trivial⟩
private lemma p_11161 : Nat.Prime 11161 := prime_of_lucas (p := 11161) (a := 7) (fs := [(2,3),(3,2),(5,1),(31,1)]) rfl ⟨p_2, p_3, p_5, p_31, trivial⟩
private lemma p_11353 : Nat.Prime 11353 := prime_of_lucas (p := 11353) (a := 7) (fs := [(2,3),(3,1),(11,1),(43,1)]) rfl ⟨p_2, p_3, p_11, p_43, trivial⟩
private lemma p_11807 : Nat.Prime 11807 := prime_of_lucas (p := 11807) (a := 5) (fs := [(2,1),(5903,1)]) rfl ⟨p_2, p_5903, trivial⟩
private lemma p_12113 : Nat.Prime 12113 := prime_of_lucas (p := 12113) (a := 3) (fs := [(2,4),(757,1)]) rfl ⟨p_2, p_757, trivial⟩
private lemma p_12689 : Nat.Prime 12689 := prime_of_lucas (p := 12689) (a := 3) (fs := [(2,4),(13,1),(61,1)]) rfl ⟨p_2, p_13, p_61, trivial⟩
private lemma p_13567 : Nat.Prime 13567 := prime_of_lucas (p := 13567) (a := 3) (fs := [(2,1),(3,1),(7,1),(17,1),(19,1)]) rfl ⟨p_2, p_3, p_7, p_17, p_19, trivial⟩
private lemma p_13619 : Nat.Prime 13619 := prime_of_lucas (p := 13619) (a := 2) (fs := [(2,1),(11,1),(619,1)]) rfl ⟨p_2, p_11, p_619, trivial⟩
private lemma p_13859 : Nat.Prime 13859 := prime_of_lucas (p := 13859) (a := 2) (fs := [(2,1),(13,2),(41,1)]) rfl ⟨p_2, p_13, p_41, trivial⟩
private lemma p_13913 : Nat.Prime 13913 := prime_of_lucas (p := 13913) (a := 3) (fs := [(2,3),(37,1),(47,1)]) rfl ⟨p_2, p_37, p_47, trivial⟩
private lemma p_13967 : Nat.Prime 13967 := prime_of_lucas (p := 13967) (a := 5) (fs := [(2,1),(6983,1)]) rfl ⟨p_2, p_6983, trivial⟩
private lemma p_14401 : Nat.Prime 14401 := prime_of_lucas (p := 14401) (a := 11) (fs := [(2,6),(3,2),(5,2)]) rfl ⟨p_2, p_3, p_5, trivial⟩
private lemma p_14851 : Nat.Prime 14851 := prime_of_lucas (p := 14851) (a := 2) (fs := [(2,1),(3,3),(5,2),(11,1)]) rfl ⟨p_2, p_3, p_5, p_11, trivial⟩
private lemma p_15467 : Nat.Prime 15467 := prime_of_lucas (p := 15467) (a := 5) (fs := [(2,1),(11,1),(19,1),(37,1)]) rfl ⟨p_2, p_11, p_19, p_37, trivial⟩
private lemma p_15739 : Nat.Prime 15739 := prime_of_lucas (p := 15739) (a := 2) (fs := [(2,1),(3,1),(43,1),(61,1)]) rfl ⟨p_2, p_3, p_43, p_61, trivial⟩
private lemma p_15877 : Nat.Prime 15877 := prime_of_lucas (p := 15877) (a := 5) (fs := [(2,2),(3,4),(7,2)]) rfl ⟨p_2, p_3, p_7, trivial⟩
private lemma p_16519 : Nat.Prime 16519 := prime_of_lucas (p := 16519) (a := 3) (fs := [(2,1),(3,1),(2753,1)]) rfl ⟨p_2, p_3, p_2753, trivial⟩
private lemma p_16553 : Nat.Prime 16553 := prime_of_lucas (p := 16553) (a := 3) (fs := [(2,3),(2069,1)]) rfl ⟨p_2, p_2069, trivial⟩
private lemma p_16661 : Nat.Prime 16661 := prime_of_lucas (p := 16661) (a := 10) (fs := [(2,2),(5,1),(7,2),(17,1)]) rfl ⟨p_2, p_5, p_7, p_17, trivial⟩
private lemma p_17383 : Nat.Prime 17383 := prime_of_lucas (p := 17383) (a := 5) (fs := [(2,1),(3,1),(2897,1)]) rfl ⟨p_2, p_3, p_2897, trivial⟩
private lemma p_17389 : Nat.Prime 17389 := prime_of_lucas (p := 17389) (a := 2) (fs := [(2,2),(3,3),(7,1),(23,1)]) rfl ⟨p_2, p_3, p_7, p_23, trivial⟩
private lemma p_17467 : Nat.Prime 17467 := prime_of_lucas (p := 17467) (a := 3) (fs := [(2,1),(3,1),(41,1),(71,1)]) rfl ⟨p_2, p_3, p_41, p_71, trivial⟩
private lemma p_17909 : Nat.Prime 17909 := prime_of_lucas (p := 17909) (a := 2) (fs := [(2,2),(11,2),(37,1)]) rfl ⟨p_2, p_11, p_37, trivial⟩
private lemma p_17987 : Nat.Prime 17987 := prime_of_lucas (p := 17987) (a := 5) (fs := [(2,1),(17,1),(23,2)]) rfl ⟨p_2, p_17, p_23, trivial⟩
private lemma p_19037 : Nat.Prime 19037 := prime_of_lucas (p := 19037) (a := 2) (fs := [(2,2),(4759,1)]) rfl ⟨p_2, p_4759, trivial⟩
private lemma p_19081 : Nat.Prime 19081 := prime_of_lucas (p := 19081) (a := 17) (fs := [(2,3),(3,2),(5,1),(53,1)]) rfl ⟨p_2, p_3, p_5, p_53, trivial⟩
private lemma p_19087 : Nat.Prime 19087 := prime_of_lucas (p := 19087) (a := 19) (fs := [(2,1),(3,1),(3181,1)]) rfl ⟨p_2, p_3, p_3181, trivial⟩
private lemma p_19121 : Nat.Prime 19121 := prime_of_lucas (p := 19121) (a := 6) (fs := [(2,4),(5,1),(239,1)]) rfl ⟨p_2, p_5, p_239, trivial⟩
private lemma p_19139 : Nat.Prime 19139 := prime_of_lucas (p := 19139) (a := 2) (fs := [(2,1),(7,1),(1367,1)]) rfl ⟨p_2, p_7, p_1367, trivial⟩
private lemma p_19259 : Nat.Prime 19259 := prime_of_lucas (p := 19259) (a := 2) (fs := [(2,1),(9629,1)]) rfl ⟨p_2, p_9629, trivial⟩
private lemma p_19333 : Nat.Prime 19333 := prime_of_lucas (p := 19333) (a := 2) (fs := [(2,2),(3,3),(179,1)]) rfl ⟨p_2, p_3, p_179, trivial⟩
private lemma p_20297 : Nat.Prime 20297 := prime_of_lucas (p := 20297) (a := 3) (fs := [(2,3),(43,1),(59,1)]) rfl ⟨p_2, p_43, p_59, trivial⟩
private lemma p_20341 : Nat.Prime 20341 := prime_of_lucas (p := 20341) (a := 2) (fs := [(2,2),(3,2),(5,1),(113,1)]) rfl ⟨p_2, p_3, p_5, p_113, trivial⟩
private lemma p_20509 : Nat.Prime 20509 := prime_of_lucas (p := 20509) (a := 2) (fs := [(2,2),(3,1),(1709,1)]) rfl ⟨p_2, p_3, p_1709, trivial⟩
private lemma p_20899 : Nat.Prime 20899 := prime_of_lucas (p := 20899) (a := 2) (fs := [(2,1),(3,5),(43,1)]) rfl ⟨p_2, p_3, p_43, trivial⟩
private lemma p_22963 : Nat.Prime 22963 := prime_of_lucas (p := 22963) (a := 3) (fs := [(2,1),(3,1),(43,1),(89,1)]) rfl ⟨p_2, p_3, p_43, p_89, trivial⟩
private lemma p_23671 : Nat.Prime 23671 := prime_of_lucas (p := 23671) (a := 3) (fs := [(2,1),(3,2),(5,1),(263,1)]) rfl ⟨p_2, p_3, p_5, p_263, trivial⟩
private lemma p_24229 : Nat.Prime 24229 := prime_of_lucas (p := 24229) (a := 2) (fs := [(2,2),(3,2),(673,1)]) rfl ⟨p_2, p_3, p_673, trivial⟩
private lemma p_25541 : Nat.Prime 25541 := prime_of_lucas (p := 25541) (a := 2) (fs := [(2,2),(5,1),(1277,1)]) rfl ⟨p_2, p_5, p_1277, trivial⟩
private lemma p_26371 : Nat.Prime 26371 := prime_of_lucas (p := 26371) (a := 3) (fs := [(2,1),(3,2),(5,1),(293,1)]) rfl ⟨p_2, p_3, p_5, p_293, trivial⟩
private lemma p_26981 : Nat.Prime 26981 := prime_of_lucas (p := 26981) (a := 3) (fs := [(2,2),(5,1),(19,1),(71,1)]) rfl ⟨p_2, p_5, p_19, p_71, trivial⟩
private lemma p_27329 : Nat.Prime 27329 := prime_of_lucas (p := 27329) (a := 3) (fs := [(2,6),(7,1),(61,1)]) rfl ⟨p_2, p_7, p_61, trivial⟩
private lemma p_27799 : Nat.Prime 27799 := prime_of_lucas (p := 27799) (a := 7) (fs := [(2,1),(3,1),(41,1),(113,1)]) rfl ⟨p_2, p_3, p_41, p_113, trivial⟩
private lemma p_27827 : Nat.Prime 27827 := prime_of_lucas (p := 27827) (a := 2) (fs := [(2,1),(13913,1)]) rfl ⟨p_2, p_13913, trivial⟩
private lemma p_28447 : Nat.Prime 28447 := prime_of_lucas (p := 28447) (a := 3) (fs := [(2,1),(3,1),(11,1),(431,1)]) rfl ⟨p_2, p_3, p_11, p_431, trivial⟩
private lemma p_28933 : Nat.Prime 28933 := prime_of_lucas (p := 28933) (a := 2) (fs := [(2,2),(3,1),(2411,1)]) rfl ⟨p_2, p_3, p_2411, trivial⟩
private lemma p_30727 : Nat.Prime 30727 := prime_of_lucas (p := 30727) (a := 3) (fs := [(2,1),(3,3),(569,1)]) rfl ⟨p_2, p_3, p_569, trivial⟩
private lemma p_31019 : Nat.Prime 31019 := prime_of_lucas (p := 31019) (a := 2) (fs := [(2,1),(13,1),(1193,1)]) rfl ⟨p_2, p_13, p_1193, trivial⟩
private lemma p_31123 : Nat.Prime 31123 := prime_of_lucas (p := 31123) (a := 3) (fs := [(2,1),(3,2),(7,1),(13,1),(19,1)]) rfl ⟨p_2, p_3, p_7, p_13, p_19, trivial⟩
private lemma p_32371 : Nat.Prime 32371 := prime_of_lucas (p := 32371) (a := 2) (fs := [(2,1),(3,1),(5,1),(13,1),(83,1)]) rfl ⟨p_2, p_3, p_5, p_13, p_83, trivial⟩
private lemma p_33107 : Nat.Prime 33107 := prime_of_lucas (p := 33107) (a := 2) (fs := [(2,1),(16553,1)]) rfl ⟨p_2, p_16553, trivial⟩
private lemma p_34607 : Nat.Prime 34607 := prime_of_lucas (p := 34607) (a := 10) (fs := [(2,1),(11,3),(13,1)]) rfl ⟨p_2, p_11, p_13, trivial⟩
private lemma p_35839 : Nat.Prime 35839 := prime_of_lucas (p := 35839) (a := 6) (fs := [(2,1),(3,2),(11,1),(181,1)]) rfl ⟨p_2, p_3, p_11, p_181, trivial⟩
private lemma p_36017 : Nat.Prime 36017 := prime_of_lucas (p := 36017) (a := 3) (fs := [(2,4),(2251,1)]) rfl ⟨p_2, p_2251, trivial⟩
private lemma p_37097 : Nat.Prime 37097 := prime_of_lucas (p := 37097) (a := 3) (fs := [(2,3),(4637,1)]) rfl ⟨p_2, p_4637, trivial⟩
private lemma p_37897 : Nat.Prime 37897 := prime_of_lucas (p := 37897) (a := 5) (fs := [(2,3),(3,1),(1579,1)]) rfl ⟨p_2, p_3, p_1579, trivial⟩
private lemma p_37907 : Nat.Prime 37907 := prime_of_lucas (p := 37907) (a := 2) (fs := [(2,1),(11,1),(1723,1)]) rfl ⟨p_2, p_11, p_1723, trivial⟩
private lemma p_37951 : Nat.Prime 37951 := prime_of_lucas (p := 37951) (a := 3) (fs := [(2,1),(3,1),(5,2),(11,1),(23,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_23, trivial⟩
private lemma p_37957 : Nat.Prime 37957 := prime_of_lucas (p := 37957) (a := 2) (fs := [(2,2),(3,1),(3163,1)]) rfl ⟨p_2, p_3, p_3163, trivial⟩
private lemma p_38713 : Nat.Prime 38713 := prime_of_lucas (p := 38713) (a := 5) (fs := [(2,3),(3,1),(1613,1)]) rfl ⟨p_2, p_3, p_1613, trivial⟩
private lemma p_41681 : Nat.Prime 41681 := prime_of_lucas (p := 41681) (a := 3) (fs := [(2,4),(5,1),(521,1)]) rfl ⟨p_2, p_5, p_521, trivial⟩
private lemma p_44729 : Nat.Prime 44729 := prime_of_lucas (p := 44729) (a := 3) (fs := [(2,3),(5591,1)]) rfl ⟨p_2, p_5591, trivial⟩
private lemma p_44879 : Nat.Prime 44879 := prime_of_lucas (p := 44879) (a := 7) (fs := [(2,1),(19,1),(1181,1)]) rfl ⟨p_2, p_19, p_1181, trivial⟩
private lemma p_47057 : Nat.Prime 47057 := prime_of_lucas (p := 47057) (a := 3) (fs := [(2,4),(17,1),(173,1)]) rfl ⟨p_2, p_17, p_173, trivial⟩
private lemma p_47791 : Nat.Prime 47791 := prime_of_lucas (p := 47791) (a := 7) (fs := [(2,1),(3,4),(5,1),(59,1)]) rfl ⟨p_2, p_3, p_5, p_59, trivial⟩
private lemma p_52103 : Nat.Prime 52103 := prime_of_lucas (p := 52103) (a := 5) (fs := [(2,1),(109,1),(239,1)]) rfl ⟨p_2, p_109, p_239, trivial⟩
private lemma p_52957 : Nat.Prime 52957 := prime_of_lucas (p := 52957) (a := 5) (fs := [(2,2),(3,2),(1471,1)]) rfl ⟨p_2, p_3, p_1471, trivial⟩
private lemma p_53089 : Nat.Prime 53089 := prime_of_lucas (p := 53089) (a := 31) (fs := [(2,5),(3,1),(7,1),(79,1)]) rfl ⟨p_2, p_3, p_7, p_79, trivial⟩
private lemma p_54193 : Nat.Prime 54193 := prime_of_lucas (p := 54193) (a := 10) (fs := [(2,4),(3,1),(1129,1)]) rfl ⟨p_2, p_3, p_1129, trivial⟩
private lemma p_54217 : Nat.Prime 54217 := prime_of_lucas (p := 54217) (a := 5) (fs := [(2,3),(3,3),(251,1)]) rfl ⟨p_2, p_3, p_251, trivial⟩
private lemma p_54251 : Nat.Prime 54251 := prime_of_lucas (p := 54251) (a := 2) (fs := [(2,1),(5,3),(7,1),(31,1)]) rfl ⟨p_2, p_5, p_7, p_31, trivial⟩
private lemma p_54269 : Nat.Prime 54269 := prime_of_lucas (p := 54269) (a := 2) (fs := [(2,2),(13567,1)]) rfl ⟨p_2, p_13567, trivial⟩
private lemma p_54413 : Nat.Prime 54413 := prime_of_lucas (p := 54413) (a := 2) (fs := [(2,2),(61,1),(223,1)]) rfl ⟨p_2, p_61, p_223, trivial⟩
private lemma p_55469 : Nat.Prime 55469 := prime_of_lucas (p := 55469) (a := 2) (fs := [(2,2),(7,2),(283,1)]) rfl ⟨p_2, p_7, p_283, trivial⟩
private lemma p_58111 : Nat.Prime 58111 := prime_of_lucas (p := 58111) (a := 12) (fs := [(2,1),(3,1),(5,1),(13,1),(149,1)]) rfl ⟨p_2, p_3, p_5, p_13, p_149, trivial⟩
private lemma p_60139 : Nat.Prime 60139 := prime_of_lucas (p := 60139) (a := 3) (fs := [(2,1),(3,2),(13,1),(257,1)]) rfl ⟨p_2, p_3, p_13, p_257, trivial⟩
private lemma p_61751 : Nat.Prime 61751 := prime_of_lucas (p := 61751) (a := 7) (fs := [(2,1),(5,3),(13,1),(19,1)]) rfl ⟨p_2, p_5, p_13, p_19, trivial⟩
private lemma p_62701 : Nat.Prime 62701 := prime_of_lucas (p := 62701) (a := 2) (fs := [(2,2),(3,1),(5,2),(11,1),(19,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_19, trivial⟩
private lemma p_66347 : Nat.Prime 66347 := prime_of_lucas (p := 66347) (a := 2) (fs := [(2,1),(7,2),(677,1)]) rfl ⟨p_2, p_7, p_677, trivial⟩
private lemma p_67121 : Nat.Prime 67121 := prime_of_lucas (p := 67121) (a := 6) (fs := [(2,4),(5,1),(839,1)]) rfl ⟨p_2, p_5, p_839, trivial⟩
private lemma p_67187 : Nat.Prime 67187 := prime_of_lucas (p := 67187) (a := 2) (fs := [(2,1),(7,1),(4799,1)]) rfl ⟨p_2, p_7, p_4799, trivial⟩
private lemma p_69463 : Nat.Prime 69463 := prime_of_lucas (p := 69463) (a := 6) (fs := [(2,1),(3,2),(17,1),(227,1)]) rfl ⟨p_2, p_3, p_17, p_227, trivial⟩
private lemma p_70589 : Nat.Prime 70589 := prime_of_lucas (p := 70589) (a := 2) (fs := [(2,2),(7,1),(2521,1)]) rfl ⟨p_2, p_7, p_2521, trivial⟩
private lemma p_70849 : Nat.Prime 70849 := prime_of_lucas (p := 70849) (a := 17) (fs := [(2,6),(3,3),(41,1)]) rfl ⟨p_2, p_3, p_41, trivial⟩
private lemma p_71161 : Nat.Prime 71161 := prime_of_lucas (p := 71161) (a := 11) (fs := [(2,3),(3,1),(5,1),(593,1)]) rfl ⟨p_2, p_3, p_5, p_593, trivial⟩
private lemma p_71879 : Nat.Prime 71879 := prime_of_lucas (p := 71879) (a := 11) (fs := [(2,1),(83,1),(433,1)]) rfl ⟨p_2, p_83, p_433, trivial⟩
private lemma p_74411 : Nat.Prime 74411 := prime_of_lucas (p := 74411) (a := 2) (fs := [(2,1),(5,1),(7,1),(1063,1)]) rfl ⟨p_2, p_5, p_7, p_1063, trivial⟩
private lemma p_75133 : Nat.Prime 75133 := prime_of_lucas (p := 75133) (a := 2) (fs := [(2,2),(3,2),(2087,1)]) rfl ⟨p_2, p_3, p_2087, trivial⟩
private lemma p_78707 : Nat.Prime 78707 := prime_of_lucas (p := 78707) (a := 2) (fs := [(2,1),(23,1),(29,1),(59,1)]) rfl ⟨p_2, p_23, p_29, p_59, trivial⟩
private lemma p_81331 : Nat.Prime 81331 := prime_of_lucas (p := 81331) (a := 12) (fs := [(2,1),(3,1),(5,1),(2711,1)]) rfl ⟨p_2, p_3, p_5, p_2711, trivial⟩
private lemma p_82037 : Nat.Prime 82037 := prime_of_lucas (p := 82037) (a := 2) (fs := [(2,2),(20509,1)]) rfl ⟨p_2, p_20509, trivial⟩
private lemma p_83597 : Nat.Prime 83597 := prime_of_lucas (p := 83597) (a := 2) (fs := [(2,2),(20899,1)]) rfl ⟨p_2, p_20899, trivial⟩
private lemma p_87641 : Nat.Prime 87641 := prime_of_lucas (p := 87641) (a := 3) (fs := [(2,3),(5,1),(7,1),(313,1)]) rfl ⟨p_2, p_5, p_7, p_313, trivial⟩
private lemma p_89459 : Nat.Prime 89459 := prime_of_lucas (p := 89459) (a := 2) (fs := [(2,1),(44729,1)]) rfl ⟨p_2, p_44729, trivial⟩
private lemma p_89567 : Nat.Prime 89567 := prime_of_lucas (p := 89567) (a := 5) (fs := [(2,1),(19,1),(2357,1)]) rfl ⟨p_2, p_19, p_2357, trivial⟩
private lemma p_89681 : Nat.Prime 89681 := prime_of_lucas (p := 89681) (a := 3) (fs := [(2,4),(5,1),(19,1),(59,1)]) rfl ⟨p_2, p_5, p_19, p_59, trivial⟩
private lemma p_89689 : Nat.Prime 89689 := prime_of_lucas (p := 89689) (a := 7) (fs := [(2,3),(3,1),(37,1),(101,1)]) rfl ⟨p_2, p_3, p_37, p_101, trivial⟩
private lemma p_89753 : Nat.Prime 89753 := prime_of_lucas (p := 89753) (a := 3) (fs := [(2,3),(13,1),(863,1)]) rfl ⟨p_2, p_13, p_863, trivial⟩
private lemma p_89759 : Nat.Prime 89759 := prime_of_lucas (p := 89759) (a := 13) (fs := [(2,1),(44879,1)]) rfl ⟨p_2, p_44879, trivial⟩
private lemma p_92593 : Nat.Prime 92593 := prime_of_lucas (p := 92593) (a := 5) (fs := [(2,4),(3,2),(643,1)]) rfl ⟨p_2, p_3, p_643, trivial⟩
private lemma p_106427 : Nat.Prime 106427 := prime_of_lucas (p := 106427) (a := 2) (fs := [(2,1),(127,1),(419,1)]) rfl ⟨p_2, p_127, p_419, trivial⟩
private lemma p_108827 : Nat.Prime 108827 := prime_of_lucas (p := 108827) (a := 2) (fs := [(2,1),(54413,1)]) rfl ⟨p_2, p_54413, trivial⟩
private lemma p_110777 : Nat.Prime 110777 := prime_of_lucas (p := 110777) (a := 3) (fs := [(2,3),(61,1),(227,1)]) rfl ⟨p_2, p_61, p_227, trivial⟩
private lemma p_113983 : Nat.Prime 113983 := prime_of_lucas (p := 113983) (a := 3) (fs := [(2,1),(3,1),(11,2),(157,1)]) rfl ⟨p_2, p_3, p_11, p_157, trivial⟩
private lemma p_115429 : Nat.Prime 115429 := prime_of_lucas (p := 115429) (a := 2) (fs := [(2,2),(3,1),(9619,1)]) rfl ⟨p_2, p_3, p_9619, trivial⟩
private lemma p_119131 : Nat.Prime 119131 := prime_of_lucas (p := 119131) (a := 2) (fs := [(2,1),(3,1),(5,1),(11,1),(19,2)]) rfl ⟨p_2, p_3, p_5, p_11, p_19, trivial⟩
private lemma p_123503 : Nat.Prime 123503 := prime_of_lucas (p := 123503) (a := 5) (fs := [(2,1),(61751,1)]) rfl ⟨p_2, p_61751, trivial⟩
private lemma p_124823 : Nat.Prime 124823 := prime_of_lucas (p := 124823) (a := 5) (fs := [(2,1),(139,1),(449,1)]) rfl ⟨p_2, p_139, p_449, trivial⟩
private lemma p_134243 : Nat.Prime 134243 := prime_of_lucas (p := 134243) (a := 2) (fs := [(2,1),(67121,1)]) rfl ⟨p_2, p_67121, trivial⟩
private lemma p_134353 : Nat.Prime 134353 := prime_of_lucas (p := 134353) (a := 10) (fs := [(2,4),(3,3),(311,1)]) rfl ⟨p_2, p_3, p_311, trivial⟩
private lemma p_135799 : Nat.Prime 135799 := prime_of_lucas (p := 135799) (a := 3) (fs := [(2,1),(3,1),(13,1),(1741,1)]) rfl ⟨p_2, p_3, p_13, p_1741, trivial⟩
private lemma p_139313 : Nat.Prime 139313 := prime_of_lucas (p := 139313) (a := 3) (fs := [(2,4),(8707,1)]) rfl ⟨p_2, p_8707, trivial⟩
private lemma p_141179 : Nat.Prime 141179 := prime_of_lucas (p := 141179) (a := 2) (fs := [(2,1),(70589,1)]) rfl ⟨p_2, p_70589, trivial⟩
private lemma p_141679 : Nat.Prime 141679 := prime_of_lucas (p := 141679) (a := 6) (fs := [(2,1),(3,2),(17,1),(463,1)]) rfl ⟨p_2, p_3, p_17, p_463, trivial⟩
private lemma p_143357 : Nat.Prime 143357 := prime_of_lucas (p := 143357) (a := 2) (fs := [(2,2),(35839,1)]) rfl ⟨p_2, p_35839, trivial⟩
private lemma p_145289 : Nat.Prime 145289 := prime_of_lucas (p := 145289) (a := 3) (fs := [(2,3),(11,1),(13,1),(127,1)]) rfl ⟨p_2, p_11, p_13, p_127, trivial⟩
private lemma p_145391 : Nat.Prime 145391 := prime_of_lucas (p := 145391) (a := 11) (fs := [(2,1),(5,1),(7,1),(31,1),(67,1)]) rfl ⟨p_2, p_5, p_7, p_31, p_67, trivial⟩
private lemma p_170761 : Nat.Prime 170761 := prime_of_lucas (p := 170761) (a := 14) (fs := [(2,3),(3,1),(5,1),(1423,1)]) rfl ⟨p_2, p_3, p_5, p_1423, trivial⟩
private lemma p_178417 : Nat.Prime 178417 := prime_of_lucas (p := 178417) (a := 10) (fs := [(2,4),(3,3),(7,1),(59,1)]) rfl ⟨p_2, p_3, p_7, p_59, trivial⟩
private lemma p_179021 : Nat.Prime 179021 := prime_of_lucas (p := 179021) (a := 2) (fs := [(2,2),(5,1),(8951,1)]) rfl ⟨p_2, p_5, p_8951, trivial⟩
private lemma p_185123 : Nat.Prime 185123 := prime_of_lucas (p := 185123) (a := 2) (fs := [(2,1),(7,2),(1889,1)]) rfl ⟨p_2, p_7, p_1889, trivial⟩
private lemma p_192377 : Nat.Prime 192377 := prime_of_lucas (p := 192377) (a := 3) (fs := [(2,3),(139,1),(173,1)]) rfl ⟨p_2, p_139, p_173, trivial⟩
private lemma p_199853 : Nat.Prime 199853 := prime_of_lucas (p := 199853) (a := 3) (fs := [(2,2),(17,1),(2939,1)]) rfl ⟨p_2, p_17, p_2939, trivial⟩
private lemma p_199933 : Nat.Prime 199933 := prime_of_lucas (p := 199933) (a := 2) (fs := [(2,2),(3,1),(16661,1)]) rfl ⟨p_2, p_3, p_16661, trivial⟩
private lemma p_231839 : Nat.Prime 231839 := prime_of_lucas (p := 231839) (a := 11) (fs := [(2,1),(19,1),(6101,1)]) rfl ⟨p_2, p_19, p_6101, trivial⟩
private lemma p_232391 : Nat.Prime 232391 := prime_of_lucas (p := 232391) (a := 11) (fs := [(2,1),(5,1),(17,1),(1367,1)]) rfl ⟨p_2, p_5, p_17, p_1367, trivial⟩
private lemma p_251561 : Nat.Prime 251561 := prime_of_lucas (p := 251561) (a := 6) (fs := [(2,3),(5,1),(19,1),(331,1)]) rfl ⟨p_2, p_5, p_19, p_331, trivial⟩
private lemma p_252589 : Nat.Prime 252589 := prime_of_lucas (p := 252589) (a := 2) (fs := [(2,2),(3,1),(7,1),(31,1),(97,1)]) rfl ⟨p_2, p_3, p_7, p_31, p_97, trivial⟩
private lemma p_260453 : Nat.Prime 260453 := prime_of_lucas (p := 260453) (a := 2) (fs := [(2,2),(19,1),(23,1),(149,1)]) rfl ⟨p_2, p_19, p_23, p_149, trivial⟩
private lemma p_264091 : Nat.Prime 264091 := prime_of_lucas (p := 264091) (a := 3) (fs := [(2,1),(3,1),(5,1),(8803,1)]) rfl ⟨p_2, p_3, p_5, p_8803, trivial⟩
private lemma p_268487 : Nat.Prime 268487 := prime_of_lucas (p := 268487) (a := 5) (fs := [(2,1),(134243,1)]) rfl ⟨p_2, p_134243, trivial⟩
private lemma p_274861 : Nat.Prime 274861 := prime_of_lucas (p := 274861) (a := 2) (fs := [(2,2),(3,3),(5,1),(509,1)]) rfl ⟨p_2, p_3, p_5, p_509, trivial⟩
private lemma p_275573 : Nat.Prime 275573 := prime_of_lucas (p := 275573) (a := 2) (fs := [(2,2),(11,1),(6263,1)]) rfl ⟨p_2, p_11, p_6263, trivial⟩
private lemma p_278651 : Nat.Prime 278651 := prime_of_lucas (p := 278651) (a := 2) (fs := [(2,1),(5,2),(5573,1)]) rfl ⟨p_2, p_5, p_5573, trivial⟩
private lemma p_281747 : Nat.Prime 281747 := prime_of_lucas (p := 281747) (a := 2) (fs := [(2,1),(179,1),(787,1)]) rfl ⟨p_2, p_179, p_787, trivial⟩
private lemma p_283289 : Nat.Prime 283289 := prime_of_lucas (p := 283289) (a := 3) (fs := [(2,3),(17,1),(2083,1)]) rfl ⟨p_2, p_17, p_2083, trivial⟩
private lemma p_283303 : Nat.Prime 283303 := prime_of_lucas (p := 283303) (a := 3) (fs := [(2,1),(3,2),(15739,1)]) rfl ⟨p_2, p_3, p_15739, trivial⟩
private lemma p_283369 : Nat.Prime 283369 := prime_of_lucas (p := 283369) (a := 19) (fs := [(2,3),(3,1),(11807,1)]) rfl ⟨p_2, p_3, p_11807, trivial⟩
private lemma p_283397 : Nat.Prime 283397 := prime_of_lucas (p := 283397) (a := 2) (fs := [(2,2),(70849,1)]) rfl ⟨p_2, p_70849, trivial⟩
private lemma p_288559 : Nat.Prime 288559 := prime_of_lucas (p := 288559) (a := 6) (fs := [(2,1),(3,2),(17,1),(23,1),(41,1)]) rfl ⟨p_2, p_3, p_17, p_23, p_41, trivial⟩
private lemma p_305971 : Nat.Prime 305971 := prime_of_lucas (p := 305971) (a := 2) (fs := [(2,1),(3,1),(5,1),(7,1),(31,1),(47,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_31, p_47, trivial⟩
private lemma p_312509 : Nat.Prime 312509 := prime_of_lucas (p := 312509) (a := 2) (fs := [(2,2),(7,1),(11161,1)]) rfl ⟨p_2, p_7, p_11161, trivial⟩
private lemma p_324871 : Nat.Prime 324871 := prime_of_lucas (p := 324871) (a := 3) (fs := [(2,1),(3,1),(5,1),(7,2),(13,1),(17,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_13, p_17, trivial⟩
private lemma p_330061 : Nat.Prime 330061 := prime_of_lucas (p := 330061) (a := 2) (fs := [(2,2),(3,1),(5,1),(5501,1)]) rfl ⟨p_2, p_3, p_5, p_5501, trivial⟩
private lemma p_330689 : Nat.Prime 330689 := prime_of_lucas (p := 330689) (a := 3) (fs := [(2,6),(5167,1)]) rfl ⟨p_2, p_5167, trivial⟩
private lemma p_354883 : Nat.Prime 354883 := prime_of_lucas (p := 354883) (a := 2) (fs := [(2,1),(3,1),(11,1),(19,1),(283,1)]) rfl ⟨p_2, p_3, p_11, p_19, p_283, trivial⟩
private lemma p_366997 : Nat.Prime 366997 := prime_of_lucas (p := 366997) (a := 14) (fs := [(2,2),(3,1),(7,1),(17,1),(257,1)]) rfl ⟨p_2, p_3, p_7, p_17, p_257, trivial⟩
private lemma p_367027 : Nat.Prime 367027 := prime_of_lucas (p := 367027) (a := 14) (fs := [(2,1),(3,1),(11,1),(67,1),(83,1)]) rfl ⟨p_2, p_3, p_11, p_67, p_83, trivial⟩
private lemma p_370247 : Nat.Prime 370247 := prime_of_lucas (p := 370247) (a := 5) (fs := [(2,1),(185123,1)]) rfl ⟨p_2, p_185123, trivial⟩
private lemma p_370261 : Nat.Prime 370261 := prime_of_lucas (p := 370261) (a := 6) (fs := [(2,2),(3,2),(5,1),(11,2),(17,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_17, trivial⟩
private lemma p_370373 : Nat.Prime 370373 := prime_of_lucas (p := 370373) (a := 2) (fs := [(2,2),(92593,1)]) rfl ⟨p_2, p_92593, trivial⟩
private lemma p_370387 : Nat.Prime 370387 := prime_of_lucas (p := 370387) (a := 5) (fs := [(2,1),(3,3),(19,3)]) rfl ⟨p_2, p_3, p_19, trivial⟩
private lemma p_389357 : Nat.Prime 389357 := prime_of_lucas (p := 389357) (a := 2) (fs := [(2,2),(11,1),(8849,1)]) rfl ⟨p_2, p_11, p_8849, trivial⟩
private lemma p_404119 : Nat.Prime 404119 := prime_of_lucas (p := 404119) (a := 3) (fs := [(2,1),(3,2),(11,1),(13,1),(157,1)]) rfl ⟨p_2, p_3, p_11, p_13, p_157, trivial⟩
private lemma p_415999 : Nat.Prime 415999 := prime_of_lucas (p := 415999) (a := 3) (fs := [(2,1),(3,2),(11,2),(191,1)]) rfl ⟨p_2, p_3, p_11, p_191, trivial⟩
private lemma p_427243 : Nat.Prime 427243 := prime_of_lucas (p := 427243) (a := 2) (fs := [(2,1),(3,1),(31,1),(2297,1)]) rfl ⟨p_2, p_3, p_31, p_2297, trivial⟩
private lemma p_427309 : Nat.Prime 427309 := prime_of_lucas (p := 427309) (a := 2) (fs := [(2,2),(3,1),(7,1),(5087,1)]) rfl ⟨p_2, p_3, p_7, p_5087, trivial⟩
private lemma p_434783 : Nat.Prime 434783 := prime_of_lucas (p := 434783) (a := 5) (fs := [(2,1),(149,1),(1459,1)]) rfl ⟨p_2, p_149, p_1459, trivial⟩
private lemma p_455933 : Nat.Prime 455933 := prime_of_lucas (p := 455933) (a := 2) (fs := [(2,2),(113983,1)]) rfl ⟨p_2, p_113983, trivial⟩
private lemma p_461707 : Nat.Prime 461707 := prime_of_lucas (p := 461707) (a := 2) (fs := [(2,1),(3,1),(7,1),(10993,1)]) rfl ⟨p_2, p_3, p_7, p_10993, trivial⟩
private lemma p_461717 : Nat.Prime 461717 := prime_of_lucas (p := 461717) (a := 2) (fs := [(2,2),(115429,1)]) rfl ⟨p_2, p_115429, trivial⟩
private lemma p_461801 : Nat.Prime 461801 := prime_of_lucas (p := 461801) (a := 3) (fs := [(2,3),(5,2),(2309,1)]) rfl ⟨p_2, p_5, p_2309, trivial⟩
private lemma p_461803 : Nat.Prime 461803 := prime_of_lucas (p := 461803) (a := 3) (fs := [(2,1),(3,1),(11,1),(6997,1)]) rfl ⟨p_2, p_3, p_11, p_6997, trivial⟩
private lemma p_501841 : Nat.Prime 501841 := prime_of_lucas (p := 501841) (a := 11) (fs := [(2,4),(3,2),(5,1),(17,1),(41,1)]) rfl ⟨p_2, p_3, p_5, p_17, p_41, trivial⟩
private lemma p_536191 : Nat.Prime 536191 := prime_of_lucas (p := 536191) (a := 13) (fs := [(2,1),(3,1),(5,1),(61,1),(293,1)]) rfl ⟨p_2, p_3, p_5, p_61, p_293, trivial⟩
private lemma p_537403 : Nat.Prime 537403 := prime_of_lucas (p := 537403) (a := 2) (fs := [(2,1),(3,1),(89567,1)]) rfl ⟨p_2, p_3, p_89567, trivial⟩
private lemma p_537413 : Nat.Prime 537413 := prime_of_lucas (p := 537413) (a := 2) (fs := [(2,2),(134353,1)]) rfl ⟨p_2, p_134353, trivial⟩
private lemma p_537497 : Nat.Prime 537497 := prime_of_lucas (p := 537497) (a := 3) (fs := [(2,3),(67187,1)]) rfl ⟨p_2, p_67187, trivial⟩
private lemma p_537527 : Nat.Prime 537527 := prime_of_lucas (p := 537527) (a := 5) (fs := [(2,1),(11,1),(53,1),(461,1)]) rfl ⟨p_2, p_11, p_53, p_461, trivial⟩
private lemma p_595927 : Nat.Prime 595927 := prime_of_lucas (p := 595927) (a := 5) (fs := [(2,1),(3,2),(33107,1)]) rfl ⟨p_2, p_3, p_33107, trivial⟩
private lemma p_653713 : Nat.Prime 653713 := prime_of_lucas (p := 653713) (a := 5) (fs := [(2,4),(3,1),(13619,1)]) rfl ⟨p_2, p_3, p_13619, trivial⟩
private lemma p_654539 : Nat.Prime 654539 := prime_of_lucas (p := 654539) (a := 2) (fs := [(2,1),(83,1),(3943,1)]) rfl ⟨p_2, p_83, p_3943, trivial⟩
private lemma p_656297 : Nat.Prime 656297 := prime_of_lucas (p := 656297) (a := 3) (fs := [(2,3),(82037,1)]) rfl ⟨p_2, p_82037, trivial⟩
private lemma p_799619 : Nat.Prime 799619 := prime_of_lucas (p := 799619) (a := 2) (fs := [(2,1),(23,1),(17383,1)]) rfl ⟨p_2, p_23, p_17383, trivial⟩
private lemma p_803629 : Nat.Prime 803629 := prime_of_lucas (p := 803629) (a := 2) (fs := [(2,2),(3,3),(7,1),(1063,1)]) rfl ⟨p_2, p_3, p_7, p_1063, trivial⟩
private lemma p_860117 : Nat.Prime 860117 := prime_of_lucas (p := 860117) (a := 2) (fs := [(2,2),(101,1),(2129,1)]) rfl ⟨p_2, p_101, p_2129, trivial⟩
private lemma p_860143 : Nat.Prime 860143 := prime_of_lucas (p := 860143) (a := 3) (fs := [(2,1),(3,1),(143357,1)]) rfl ⟨p_2, p_3, p_143357, trivial⟩
private lemma p_860239 : Nat.Prime 860239 := prime_of_lucas (p := 860239) (a := 3) (fs := [(2,1),(3,2),(47791,1)]) rfl ⟨p_2, p_3, p_47791, trivial⟩
private lemma p_860257 : Nat.Prime 860257 := prime_of_lucas (p := 860257) (a := 5) (fs := [(2,5),(3,2),(29,1),(103,1)]) rfl ⟨p_2, p_3, p_29, p_103, trivial⟩
private lemma p_863377 : Nat.Prime 863377 := prime_of_lucas (p := 863377) (a := 10) (fs := [(2,4),(3,1),(17987,1)]) rfl ⟨p_2, p_3, p_17987, trivial⟩
private lemma p_863393 : Nat.Prime 863393 := prime_of_lucas (p := 863393) (a := 3) (fs := [(2,5),(26981,1)]) rfl ⟨p_2, p_26981, trivial⟩
private lemma p_863479 : Nat.Prime 863479 := prime_of_lucas (p := 863479) (a := 6) (fs := [(2,1),(3,2),(7,2),(11,1),(89,1)]) rfl ⟨p_2, p_3, p_7, p_11, p_89, trivial⟩
private lemma p_863491 : Nat.Prime 863491 := prime_of_lucas (p := 863491) (a := 13) (fs := [(2,1),(3,1),(5,1),(107,1),(269,1)]) rfl ⟨p_2, p_3, p_5, p_107, p_269, trivial⟩
private lemma p_905551 : Nat.Prime 905551 := prime_of_lucas (p := 905551) (a := 3) (fs := [(2,1),(3,1),(5,2),(6037,1)]) rfl ⟨p_2, p_3, p_5, p_6037, trivial⟩
private lemma p_926161 : Nat.Prime 926161 := prime_of_lucas (p := 926161) (a := 14) (fs := [(2,4),(3,1),(5,1),(17,1),(227,1)]) rfl ⟨p_2, p_3, p_5, p_17, p_227, trivial⟩
private lemma p_932647 : Nat.Prime 932647 := prime_of_lucas (p := 932647) (a := 3) (fs := [(2,1),(3,1),(11,1),(13,1),(1087,1)]) rfl ⟨p_2, p_3, p_11, p_13, p_1087, trivial⟩
private lemma p_947327 : Nat.Prime 947327 := prime_of_lucas (p := 947327) (a := 5) (fs := [(2,1),(263,1),(1801,1)]) rfl ⟨p_2, p_263, p_1801, trivial⟩
private lemma p_949973 : Nat.Prime 949973 := prime_of_lucas (p := 949973) (a := 2) (fs := [(2,2),(53,1),(4481,1)]) rfl ⟨p_2, p_53, p_4481, trivial⟩
private lemma p_1061273 : Nat.Prime 1061273 := prime_of_lucas (p := 1061273) (a := 3) (fs := [(2,3),(53,1),(2503,1)]) rfl ⟨p_2, p_53, p_2503, trivial⟩
private lemma p_1081657 : Nat.Prime 1081657 := prime_of_lucas (p := 1081657) (a := 7) (fs := [(2,3),(3,2),(83,1),(181,1)]) rfl ⟨p_2, p_3, p_83, p_181, trivial⟩
private lemma p_1243523 : Nat.Prime 1243523 := prime_of_lucas (p := 1243523) (a := 2) (fs := [(2,1),(7,2),(12689,1)]) rfl ⟨p_2, p_7, p_12689, trivial⟩
private lemma p_1307441 : Nat.Prime 1307441 := prime_of_lucas (p := 1307441) (a := 3) (fs := [(2,4),(5,1),(59,1),(277,1)]) rfl ⟨p_2, p_5, p_59, p_277, trivial⟩
private lemma p_1467971 : Nat.Prime 1467971 := prime_of_lucas (p := 1467971) (a := 6) (fs := [(2,1),(5,1),(7,1),(67,1),(313,1)]) rfl ⟨p_2, p_5, p_7, p_67, p_313, trivial⟩
private lemma p_1467989 : Nat.Prime 1467989 := prime_of_lucas (p := 1467989) (a := 2) (fs := [(2,2),(366997,1)]) rfl ⟨p_2, p_366997, trivial⟩
private lemma p_1468079 : Nat.Prime 1468079 := prime_of_lucas (p := 1468079) (a := 7) (fs := [(2,1),(173,1),(4243,1)]) rfl ⟨p_2, p_173, p_4243, trivial⟩
private lemma p_1468109 : Nat.Prime 1468109 := prime_of_lucas (p := 1468109) (a := 2) (fs := [(2,2),(367027,1)]) rfl ⟨p_2, p_367027, trivial⟩
private lemma p_1489979 : Nat.Prime 1489979 := prime_of_lucas (p := 1489979) (a := 6) (fs := [(2,1),(7,1),(106427,1)]) rfl ⟨p_2, p_7, p_106427, trivial⟩
private lemma p_1562719 : Nat.Prime 1562719 := prime_of_lucas (p := 1562719) (a := 3) (fs := [(2,1),(3,1),(260453,1)]) rfl ⟨p_2, p_3, p_260453, trivial⟩
private lemma p_1562753 : Nat.Prime 1562753 := prime_of_lucas (p := 1562753) (a := 3) (fs := [(2,7),(29,1),(421,1)]) rfl ⟨p_2, p_29, p_421, trivial⟩
private lemma p_1562833 : Nat.Prime 1562833 := prime_of_lucas (p := 1562833) (a := 11) (fs := [(2,4),(3,2),(10853,1)]) rfl ⟨p_2, p_3, p_10853, trivial⟩
private lemma p_1562863 : Nat.Prime 1562863 := prime_of_lucas (p := 1562863) (a := 3) (fs := [(2,1),(3,1),(7,1),(127,1),(293,1)]) rfl ⟨p_2, p_3, p_7, p_127, p_293, trivial⟩
private lemma p_1663997 : Nat.Prime 1663997 := prime_of_lucas (p := 1663997) (a := 2) (fs := [(2,2),(415999,1)]) rfl ⟨p_2, p_415999, trivial⟩
private lemma p_1671757 : Nat.Prime 1671757 := prime_of_lucas (p := 1671757) (a := 2) (fs := [(2,2),(3,1),(139313,1)]) rfl ⟨p_2, p_3, p_139313, trivial⟩
private lemma p_1671781 : Nat.Prime 1671781 := prime_of_lucas (p := 1671781) (a := 2) (fs := [(2,2),(3,1),(5,1),(11,1),(17,1),(149,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_17, p_149, trivial⟩
private lemma p_1671907 : Nat.Prime 1671907 := prime_of_lucas (p := 1671907) (a := 2) (fs := [(2,1),(3,1),(278651,1)]) rfl ⟨p_2, p_3, p_278651, trivial⟩
private lemma p_1671941 : Nat.Prime 1671941 := prime_of_lucas (p := 1671941) (a := 2) (fs := [(2,2),(5,1),(83597,1)]) rfl ⟨p_2, p_5, p_83597, trivial⟩
private lemma p_1729043 : Nat.Prime 1729043 := prime_of_lucas (p := 1729043) (a := 2) (fs := [(2,1),(7,1),(123503,1)]) rfl ⟨p_2, p_7, p_123503, trivial⟩
private lemma p_1784023 : Nat.Prime 1784023 := prime_of_lucas (p := 1784023) (a := 3) (fs := [(2,1),(3,1),(29,1),(10253,1)]) rfl ⟨p_2, p_3, p_29, p_10253, trivial⟩
private lemma p_1784053 : Nat.Prime 1784053 := prime_of_lucas (p := 1784053) (a := 2) (fs := [(2,2),(3,3),(16519,1)]) rfl ⟨p_2, p_3, p_16519, trivial⟩
private lemma p_1784137 : Nat.Prime 1784137 := prime_of_lucas (p := 1784137) (a := 5) (fs := [(2,3),(3,1),(79,1),(941,1)]) rfl ⟨p_2, p_3, p_79, p_941, trivial⟩
private lemma p_1784171 : Nat.Prime 1784171 := prime_of_lucas (p := 1784171) (a := 2) (fs := [(2,1),(5,1),(178417,1)]) rfl ⟨p_2, p_5, p_178417, trivial⟩
private lemma p_1860253 : Nat.Prime 1860253 := prime_of_lucas (p := 1860253) (a := 2) (fs := [(2,2),(3,1),(19,1),(41,1),(199,1)]) rfl ⟨p_2, p_3, p_19, p_41, p_199, trivial⟩
private lemma p_1917089 : Nat.Prime 1917089 := prime_of_lucas (p := 1917089) (a := 3) (fs := [(2,5),(139,1),(431,1)]) rfl ⟨p_2, p_139, p_431, trivial⟩
private lemma p_1935133 : Nat.Prime 1935133 := prime_of_lucas (p := 1935133) (a := 2) (fs := [(2,2),(3,1),(131,1),(1231,1)]) rfl ⟨p_2, p_3, p_131, p_1231, trivial⟩
private lemma p_2034047 : Nat.Prime 2034047 := prime_of_lucas (p := 2034047) (a := 5) (fs := [(2,1),(7,1),(145289,1)]) rfl ⟨p_2, p_7, p_145289, trivial⟩
private lemma p_2198909 : Nat.Prime 2198909 := prime_of_lucas (p := 2198909) (a := 2) (fs := [(2,2),(19,1),(28933,1)]) rfl ⟨p_2, p_19, p_28933, trivial⟩
private lemma p_2198981 : Nat.Prime 2198981 := prime_of_lucas (p := 2198981) (a := 2) (fs := [(2,2),(5,1),(7,1),(113,1),(139,1)]) rfl ⟨p_2, p_5, p_7, p_113, p_139, trivial⟩
private lemma p_2199061 : Nat.Prime 2199061 := prime_of_lucas (p := 2199061) (a := 2) (fs := [(2,2),(3,2),(5,1),(19,1),(643,1)]) rfl ⟨p_2, p_3, p_5, p_19, p_643, trivial⟩
private lemma p_2199077 : Nat.Prime 2199077 := prime_of_lucas (p := 2199077) (a := 2) (fs := [(2,2),(11,1),(23,1),(41,1),(53,1)]) rfl ⟨p_2, p_11, p_23, p_41, p_53, trivial⟩
private lemma p_2540093 : Nat.Prime 2540093 := prime_of_lucas (p := 2540093) (a := 2) (fs := [(2,2),(239,1),(2657,1)]) rfl ⟨p_2, p_239, p_2657, trivial⟩
private lemma p_2614853 : Nat.Prime 2614853 := prime_of_lucas (p := 2614853) (a := 2) (fs := [(2,2),(653713,1)]) rfl ⟨p_2, p_653713, trivial⟩
private lemma p_2614883 : Nat.Prime 2614883 := prime_of_lucas (p := 2614883) (a := 2) (fs := [(2,1),(1307441,1)]) rfl ⟨p_2, p_1307441, trivial⟩
private lemma p_2614987 : Nat.Prime 2614987 := prime_of_lucas (p := 2614987) (a := 3) (fs := [(2,1),(3,2),(11,1),(47,1),(281,1)]) rfl ⟨p_2, p_3, p_11, p_47, p_281, trivial⟩
private lemma p_2614993 : Nat.Prime 2614993 := prime_of_lucas (p := 2614993) (a := 5) (fs := [(2,4),(3,1),(157,1),(347,1)]) rfl ⟨p_2, p_3, p_157, p_347, trivial⟩
private lemma p_2778521 : Nat.Prime 2778521 := prime_of_lucas (p := 2778521) (a := 3) (fs := [(2,3),(5,1),(69463,1)]) rfl ⟨p_2, p_5, p_69463, trivial⟩
private lemma p_2817487 : Nat.Prime 2817487 := prime_of_lucas (p := 2817487) (a := 3) (fs := [(2,1),(3,2),(7,1),(59,1),(379,1)]) rfl ⟨p_2, p_3, p_7, p_59, p_379, trivial⟩
private lemma p_3018733 : Nat.Prime 3018733 := prime_of_lucas (p := 3018733) (a := 5) (fs := [(2,2),(3,1),(251561,1)]) rfl ⟨p_2, p_3, p_251561, trivial⟩
private lemma p_3018803 : Nat.Prime 3018803 := prime_of_lucas (p := 3018803) (a := 2) (fs := [(2,1),(139,1),(10859,1)]) rfl ⟨p_2, p_139, p_10859, trivial⟩
private lemma p_3018881 : Nat.Prime 3018881 := prime_of_lucas (p := 3018881) (a := 3) (fs := [(2,7),(5,1),(53,1),(89,1)]) rfl ⟨p_2, p_5, p_53, p_89, trivial⟩
private lemma p_3018919 : Nat.Prime 3018919 := prime_of_lucas (p := 3018919) (a := 7) (fs := [(2,1),(3,1),(7,1),(71879,1)]) rfl ⟨p_2, p_3, p_7, p_71879, trivial⟩
private lemma p_3021173 : Nat.Prime 3021173 := prime_of_lucas (p := 3021173) (a := 2) (fs := [(2,2),(7,1),(11,1),(17,1),(577,1)]) rfl ⟨p_2, p_7, p_11, p_17, p_577, trivial⟩
private lemma p_3021241 : Nat.Prime 3021241 := prime_of_lucas (p := 3021241) (a := 7) (fs := [(2,3),(3,1),(5,1),(17,1),(1481,1)]) rfl ⟨p_2, p_3, p_5, p_17, p_1481, trivial⟩
private lemma p_3021313 : Nat.Prime 3021313 := prime_of_lucas (p := 3021313) (a := 10) (fs := [(2,9),(3,1),(7,1),(281,1)]) rfl ⟨p_2, p_3, p_7, p_281, trivial⟩
private lemma p_3021367 : Nat.Prime 3021367 := prime_of_lucas (p := 3021367) (a := 3) (fs := [(2,1),(3,1),(83,1),(6067,1)]) rfl ⟨p_2, p_3, p_83, p_6067, trivial⟩
private lemma p_3323249 : Nat.Prime 3323249 := prime_of_lucas (p := 3323249) (a := 3) (fs := [(2,4),(229,1),(907,1)]) rfl ⟨p_2, p_229, p_907, trivial⟩
private lemma p_3323311 : Nat.Prime 3323311 := prime_of_lucas (p := 3323311) (a := 3) (fs := [(2,1),(3,1),(5,1),(110777,1)]) rfl ⟨p_2, p_3, p_5, p_110777, trivial⟩
private lemma p_3323399 : Nat.Prime 3323399 := prime_of_lucas (p := 3323399) (a := 7) (fs := [(2,1),(13,1),(17,1),(73,1),(103,1)]) rfl ⟨p_2, p_13, p_17, p_73, p_103, trivial⟩
private lemma p_3323447 : Nat.Prime 3323447 := prime_of_lucas (p := 3323447) (a := 5) (fs := [(2,1),(7,1),(277,1),(857,1)]) rfl ⟨p_2, p_7, p_277, p_857, trivial⟩
private lemma p_3550727 : Nat.Prime 3550727 := prime_of_lucas (p := 3550727) (a := 5) (fs := [(2,1),(349,1),(5087,1)]) rfl ⟨p_2, p_349, p_5087, trivial⟩
private lemma p_3834653 : Nat.Prime 3834653 := prime_of_lucas (p := 3834653) (a := 2) (fs := [(2,2),(23,1),(41681,1)]) rfl ⟨p_2, p_23, p_41681, trivial⟩
private lemma p_3834703 : Nat.Prime 3834703 := prime_of_lucas (p := 3834703) (a := 3) (fs := [(2,1),(3,4),(23671,1)]) rfl ⟨p_2, p_3, p_23671, trivial⟩
private lemma p_3834797 : Nat.Prime 3834797 := prime_of_lucas (p := 3834797) (a := 2) (fs := [(2,2),(7,1),(151,1),(907,1)]) rfl ⟨p_2, p_7, p_151, p_907, trivial⟩
private lemma p_3834829 : Nat.Prime 3834829 := prime_of_lucas (p := 3834829) (a := 6) (fs := [(2,2),(3,2),(37,1),(2879,1)]) rfl ⟨p_2, p_3, p_37, p_2879, trivial⟩
private lemma p_4166873 : Nat.Prime 4166873 := prime_of_lucas (p := 4166873) (a := 3) (fs := [(2,3),(43,1),(12113,1)]) rfl ⟨p_2, p_43, p_12113, trivial⟩
private lemma p_4166893 : Nat.Prime 4166893 := prime_of_lucas (p := 4166893) (a := 2) (fs := [(2,2),(3,2),(283,1),(409,1)]) rfl ⟨p_2, p_3, p_283, p_409, trivial⟩
private lemma p_4166999 : Nat.Prime 4166999 := prime_of_lucas (p := 4166999) (a := 7) (fs := [(2,1),(11,2),(67,1),(257,1)]) rfl ⟨p_2, p_11, p_67, p_257, trivial⟩
private lemma p_4167017 : Nat.Prime 4167017 := prime_of_lucas (p := 4167017) (a := 3) (fs := [(2,3),(7,1),(74411,1)]) rfl ⟨p_2, p_7, p_74411, trivial⟩
private lemma p_4225457 : Nat.Prime 4225457 := prime_of_lucas (p := 4225457) (a := 3) (fs := [(2,4),(264091,1)]) rfl ⟨p_2, p_264091, trivial⟩
private lemma p_4652317 : Nat.Prime 4652317 := prime_of_lucas (p := 4652317) (a := 5) (fs := [(2,2),(3,4),(83,1),(173,1)]) rfl ⟨p_2, p_3, p_83, p_173, trivial⟩
private lemma p_4652353 : Nat.Prime 4652353 := prime_of_lucas (p := 4652353) (a := 5) (fs := [(2,6),(3,2),(41,1),(197,1)]) rfl ⟨p_2, p_3, p_41, p_197, trivial⟩
private lemma p_4652507 : Nat.Prime 4652507 := prime_of_lucas (p := 4652507) (a := 2) (fs := [(2,1),(1453,1),(1601,1)]) rfl ⟨p_2, p_1453, p_1601, trivial⟩
private lemma p_4652513 : Nat.Prime 4652513 := prime_of_lucas (p := 4652513) (a := 3) (fs := [(2,5),(145391,1)]) rfl ⟨p_2, p_145391, trivial⟩
private lemma p_4714999 : Nat.Prime 4714999 := prime_of_lucas (p := 4714999) (a := 3) (fs := [(2,1),(3,1),(197,1),(3989,1)]) rfl ⟨p_2, p_3, p_197, p_3989, trivial⟩
private lemma p_4969751 : Nat.Prime 4969751 := prime_of_lucas (p := 4969751) (a := 19) (fs := [(2,1),(5,3),(103,1),(193,1)]) rfl ⟨p_2, p_5, p_103, p_193, trivial⟩
private lemma p_5171951 : Nat.Prime 5171951 := prime_of_lucas (p := 5171951) (a := 11) (fs := [(2,1),(5,2),(7,2),(2111,1)]) rfl ⟨p_2, p_5, p_7, p_2111, trivial⟩
private lemma p_5556959 : Nat.Prime 5556959 := prime_of_lucas (p := 5556959) (a := 7) (fs := [(2,1),(11,1),(252589,1)]) rfl ⟨p_2, p_11, p_252589, trivial⟩
private lemma p_5557043 : Nat.Prime 5557043 := prime_of_lucas (p := 5557043) (a := 2) (fs := [(2,1),(2778521,1)]) rfl ⟨p_2, p_2778521, trivial⟩
private lemma p_5996657 : Nat.Prime 5996657 := prime_of_lucas (p := 5996657) (a := 3) (fs := [(2,4),(131,1),(2861,1)]) rfl ⟨p_2, p_131, p_2861, trivial⟩
private lemma p_6613619 : Nat.Prime 6613619 := prime_of_lucas (p := 6613619) (a := 2) (fs := [(2,1),(11,2),(27329,1)]) rfl ⟨p_2, p_11, p_27329, trivial⟩
private lemma p_6613631 : Nat.Prime 6613631 := prime_of_lucas (p := 6613631) (a := 13) (fs := [(2,1),(5,1),(103,1),(6421,1)]) rfl ⟨p_2, p_5, p_103, p_6421, trivial⟩
private lemma p_6613753 : Nat.Prime 6613753 := prime_of_lucas (p := 6613753) (a := 5) (fs := [(2,3),(3,1),(275573,1)]) rfl ⟨p_2, p_3, p_275573, trivial⟩
private lemma p_6613781 : Nat.Prime 6613781 := prime_of_lucas (p := 6613781) (a := 3) (fs := [(2,2),(5,1),(330689,1)]) rfl ⟨p_2, p_5, p_330689, trivial⟩
private lemma p_8715409 : Nat.Prime 8715409 := prime_of_lucas (p := 8715409) (a := 7) (fs := [(2,4),(3,1),(13,1),(13967,1)]) rfl ⟨p_2, p_3, p_13, p_13967, trivial⟩
private lemma p_9196919 : Nat.Prime 9196919 := prime_of_lucas (p := 9196919) (a := 7) (fs := [(2,1),(23,1),(199933,1)]) rfl ⟨p_2, p_23, p_199933, trivial⟩
private lemma p_10270441 : Nat.Prime 10270441 := prime_of_lucas (p := 10270441) (a := 7) (fs := [(2,3),(3,2),(5,1),(47,1),(607,1)]) rfl ⟨p_2, p_3, p_5, p_47, p_607, trivial⟩
private lemma p_10270451 : Nat.Prime 10270451 := prime_of_lucas (p := 10270451) (a := 2) (fs := [(2,1),(5,2),(19,2),(569,1)]) rfl ⟨p_2, p_5, p_19, p_569, trivial⟩
private lemma p_10270591 : Nat.Prime 10270591 := prime_of_lucas (p := 10270591) (a := 3) (fs := [(2,1),(3,1),(5,1),(11,1),(31123,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_31123, trivial⟩
private lemma p_10270597 : Nat.Prime 10270597 := prime_of_lucas (p := 10270597) (a := 2) (fs := [(2,2),(3,1),(7,2),(17467,1)]) rfl ⟨p_2, p_3, p_7, p_17467, trivial⟩
private lemma p_10343759 : Nat.Prime 10343759 := prime_of_lucas (p := 10343759) (a := 17) (fs := [(2,1),(89,1),(58111,1)]) rfl ⟨p_2, p_89, p_58111, trivial⟩
private lemma p_10343761 : Nat.Prime 10343761 := prime_of_lucas (p := 10343761) (a := 11) (fs := [(2,4),(3,1),(5,1),(7,1),(47,1),(131,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_47, p_131, trivial⟩
private lemma p_10343903 : Nat.Prime 10343903 := prime_of_lucas (p := 10343903) (a := 5) (fs := [(2,1),(5171951,1)]) rfl ⟨p_2, p_5171951, trivial⟩
private lemma p_10343909 : Nat.Prime 10343909 := prime_of_lucas (p := 10343909) (a := 2) (fs := [(2,2),(43,1),(60139,1)]) rfl ⟨p_2, p_43, p_60139, trivial⟩
private lemma p_11113919 : Nat.Prime 11113919 := prime_of_lucas (p := 11113919) (a := 11) (fs := [(2,1),(5556959,1)]) rfl ⟨p_2, p_5556959, trivial⟩
private lemma p_11113933 : Nat.Prime 11113933 := prime_of_lucas (p := 11113933) (a := 5) (fs := [(2,2),(3,1),(926161,1)]) rfl ⟨p_2, p_3, p_926161, trivial⟩
private lemma p_11114087 : Nat.Prime 11114087 := prime_of_lucas (p := 11114087) (a := 5) (fs := [(2,1),(5557043,1)]) rfl ⟨p_2, p_5557043, trivial⟩
private lemma p_11114093 : Nat.Prime 11114093 := prime_of_lucas (p := 11114093) (a := 2) (fs := [(2,2),(11,2),(22963,1)]) rfl ⟨p_2, p_11, p_22963, trivial⟩
private lemma p_11234141 : Nat.Prime 11234141 := prime_of_lucas (p := 11234141) (a := 2) (fs := [(2,2),(5,1),(331,1),(1697,1)]) rfl ⟨p_2, p_5, p_331, p_1697, trivial⟩
private lemma p_11269949 : Nat.Prime 11269949 := prime_of_lucas (p := 11269949) (a := 2) (fs := [(2,2),(2817487,1)]) rfl ⟨p_2, p_2817487, trivial⟩
private lemma p_14052823 : Nat.Prime 14052823 := prime_of_lucas (p := 14052823) (a := 3) (fs := [(2,1),(3,1),(7,1),(37,1),(9043,1)]) rfl ⟨p_2, p_3, p_7, p_37, p_9043, trivial⟩
private lemma p_15629657 : Nat.Prime 15629657 := prime_of_lucas (p := 15629657) (a := 5) (fs := [(2,3),(7,1),(71,1),(3931,1)]) rfl ⟨p_2, p_7, p_71, p_3931, trivial⟩
private lemma p_16333153 : Nat.Prime 16333153 := prime_of_lucas (p := 16333153) (a := 10) (fs := [(2,5),(3,1),(11,1),(15467,1)]) rfl ⟨p_2, p_3, p_11, p_15467, trivial⟩
private lemma p_17051687 : Nat.Prime 17051687 := prime_of_lucas (p := 17051687) (a := 5) (fs := [(2,1),(83,1),(139,1),(739,1)]) rfl ⟨p_2, p_83, p_139, p_739, trivial⟩
private lemma p_17051707 : Nat.Prime 17051707 := prime_of_lucas (p := 17051707) (a := 2) (fs := [(2,1),(3,2),(7,2),(19333,1)]) rfl ⟨p_2, p_3, p_7, p_19333, trivial⟩
private lemma p_17051887 : Nat.Prime 17051887 := prime_of_lucas (p := 17051887) (a := 5) (fs := [(2,1),(3,2),(947327,1)]) rfl ⟨p_2, p_3, p_947327, trivial⟩
private lemma p_17051899 : Nat.Prime 17051899 := prime_of_lucas (p := 17051899) (a := 7) (fs := [(2,1),(3,1),(179,1),(15877,1)]) rfl ⟨p_2, p_3, p_179, p_15877, trivial⟩
private lemma p_17290439 : Nat.Prime 17290439 := prime_of_lucas (p := 17290439) (a := 11) (fs := [(2,1),(11,1),(29,1),(41,1),(661,1)]) rfl ⟨p_2, p_11, p_29, p_41, p_661, trivial⟩
private lemma p_17760541 : Nat.Prime 17760541 := prime_of_lucas (p := 17760541) (a := 6) (fs := [(2,2),(3,1),(5,1),(7,3),(863,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_863, trivial⟩
private lemma p_18159697 : Nat.Prime 18159697 := prime_of_lucas (p := 18159697) (a := 5) (fs := [(2,4),(3,2),(23,1),(5483,1)]) rfl ⟨p_2, p_3, p_23, p_5483, trivial⟩
private lemma p_18393839 : Nat.Prime 18393839 := prime_of_lucas (p := 18393839) (a := 7) (fs := [(2,1),(9196919,1)]) rfl ⟨p_2, p_9196919, trivial⟩
private lemma p_22468093 : Nat.Prime 22468093 := prime_of_lucas (p := 22468093) (a := 2) (fs := [(2,2),(3,1),(71,1),(26371,1)]) rfl ⟨p_2, p_3, p_71, p_26371, trivial⟩
private lemma p_22468141 : Nat.Prime 22468141 := prime_of_lucas (p := 22468141) (a := 2) (fs := [(2,2),(3,2),(5,1),(124823,1)]) rfl ⟨p_2, p_3, p_5, p_124823, trivial⟩
private lemma p_22468267 : Nat.Prime 22468267 := prime_of_lucas (p := 22468267) (a := 5) (fs := [(2,1),(3,5),(83,1),(557,1)]) rfl ⟨p_2, p_3, p_83, p_557, trivial⟩
private lemma p_22468283 : Nat.Prime 22468283 := prime_of_lucas (p := 22468283) (a := 2) (fs := [(2,1),(11234141,1)]) rfl ⟨p_2, p_11234141, trivial⟩
private lemma p_22539707 : Nat.Prime 22539707 := prime_of_lucas (p := 22539707) (a := 2) (fs := [(2,1),(7,2),(127,1),(1811,1)]) rfl ⟨p_2, p_7, p_127, p_1811, trivial⟩
private lemma p_22539761 : Nat.Prime 22539761 := prime_of_lucas (p := 22539761) (a := 3) (fs := [(2,4),(5,1),(281747,1)]) rfl ⟨p_2, p_5, p_281747, trivial⟩
private lemma p_22539899 : Nat.Prime 22539899 := prime_of_lucas (p := 22539899) (a := 2) (fs := [(2,1),(11269949,1)]) rfl ⟨p_2, p_11269949, trivial⟩
private lemma p_22539901 : Nat.Prime 22539901 := prime_of_lucas (p := 22539901) (a := 2) (fs := [(2,2),(3,1),(5,2),(75133,1)]) rfl ⟨p_2, p_3, p_5, p_75133, trivial⟩
private lemma p_23053907 : Nat.Prime 23053907 := prime_of_lucas (p := 23053907) (a := 2) (fs := [(2,1),(2351,1),(4903,1)]) rfl ⟨p_2, p_2351, p_4903, trivial⟩
private lemma p_24969281 : Nat.Prime 24969281 := prime_of_lucas (p := 24969281) (a := 3) (fs := [(2,6),(5,1),(7,1),(71,1),(157,1)]) rfl ⟨p_2, p_5, p_7, p_71, p_157, trivial⟩
private lemma p_26097943 : Nat.Prime 26097943 := prime_of_lucas (p := 26097943) (a := 3) (fs := [(2,1),(3,1),(13,1),(53,1),(59,1),(107,1)]) rfl ⟨p_2, p_3, p_13, p_53, p_59, p_107, trivial⟩
private lemma p_33803657 : Nat.Prime 33803657 := prime_of_lucas (p := 33803657) (a := 3) (fs := [(2,3),(4225457,1)]) rfl ⟨p_2, p_4225457, trivial⟩
private lemma p_33803689 : Nat.Prime 33803689 := prime_of_lucas (p := 33803689) (a := 17) (fs := [(2,3),(3,1),(139,1),(10133,1)]) rfl ⟨p_2, p_3, p_139, p_10133, trivial⟩
private lemma p_33803849 : Nat.Prime 33803849 := prime_of_lucas (p := 33803849) (a := 3) (fs := [(2,3),(13,1),(43,1),(7559,1)]) rfl ⟨p_2, p_13, p_43, p_7559, trivial⟩
private lemma p_33803909 : Nat.Prime 33803909 := prime_of_lucas (p := 33803909) (a := 2) (fs := [(2,2),(29,1),(83,1),(3511,1)]) rfl ⟨p_2, p_29, p_83, p_3511, trivial⟩
private lemma p_37305691 : Nat.Prime 37305691 := prime_of_lucas (p := 37305691) (a := 2) (fs := [(2,1),(3,1),(5,1),(1243523,1)]) rfl ⟨p_2, p_3, p_5, p_1243523, trivial⟩
private lemma p_37305713 : Nat.Prime 37305713 := prime_of_lucas (p := 37305713) (a := 3) (fs := [(2,4),(157,1),(14851,1)]) rfl ⟨p_2, p_157, p_14851, trivial⟩
private lemma p_37305881 : Nat.Prime 37305881 := prime_of_lucas (p := 37305881) (a := 3) (fs := [(2,3),(5,1),(932647,1)]) rfl ⟨p_2, p_5, p_932647, trivial⟩
private lemma p_37305887 : Nat.Prime 37305887 := prime_of_lucas (p := 37305887) (a := 5) (fs := [(2,1),(919,1),(20297,1)]) rfl ⟨p_2, p_919, p_20297, trivial⟩
private lemma p_40698421 : Nat.Prime 40698421 := prime_of_lucas (p := 40698421) (a := 2) (fs := [(2,2),(3,1),(5,1),(7,2),(109,1),(127,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_109, p_127, trivial⟩
private lemma p_41252201 : Nat.Prime 41252201 := prime_of_lucas (p := 41252201) (a := 3) (fs := [(2,3),(5,2),(11,1),(17,1),(1103,1)]) rfl ⟨p_2, p_5, p_11, p_17, p_1103, trivial⟩
private lemma p_47973241 : Nat.Prime 47973241 := prime_of_lucas (p := 47973241) (a := 17) (fs := [(2,3),(3,2),(5,1),(7,1),(19037,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_19037, trivial⟩
private lemma p_47973257 : Nat.Prime 47973257 := prime_of_lucas (p := 47973257) (a := 3) (fs := [(2,3),(5996657,1)]) rfl ⟨p_2, p_5996657, trivial⟩
private lemma p_47973421 : Nat.Prime 47973421 := prime_of_lucas (p := 47973421) (a := 2) (fs := [(2,2),(3,2),(5,1),(11,1),(24229,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_24229, trivial⟩
private lemma p_47973451 : Nat.Prime 47973451 := prime_of_lucas (p := 47973451) (a := 10) (fs := [(2,1),(3,1),(5,2),(7,2),(61,1),(107,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_61, p_107, trivial⟩
private lemma p_49938563 : Nat.Prime 49938563 := prime_of_lucas (p := 49938563) (a := 2) (fs := [(2,1),(24969281,1)]) rfl ⟨p_2, p_24969281, trivial⟩
private lemma p_49938583 : Nat.Prime 49938583 := prime_of_lucas (p := 49938583) (a := 3) (fs := [(2,1),(3,1),(31,1),(268487,1)]) rfl ⟨p_2, p_3, p_31, p_268487, trivial⟩
private lemma p_49938739 : Nat.Prime 49938739 := prime_of_lucas (p := 49938739) (a := 3) (fs := [(2,1),(3,1),(41,1),(43,1),(4721,1)]) rfl ⟨p_2, p_3, p_41, p_43, p_4721, trivial⟩
private lemma p_49938751 : Nat.Prime 49938751 := prime_of_lucas (p := 49938751) (a := 3) (fs := [(2,1),(3,2),(5,4),(23,1),(193,1)]) rfl ⟨p_2, p_3, p_5, p_23, p_193, trivial⟩
private lemma p_52885223 : Nat.Prime 52885223 := prime_of_lucas (p := 52885223) (a := 5) (fs := [(2,1),(13,1),(2034047,1)]) rfl ⟨p_2, p_13, p_2034047, trivial⟩
private lemma p_57308743 : Nat.Prime 57308743 := prime_of_lucas (p := 57308743) (a := 5) (fs := [(2,1),(3,3),(1061273,1)]) rfl ⟨p_2, p_3, p_1061273, trivial⟩
private lemma p_59636971 : Nat.Prime 59636971 := prime_of_lucas (p := 59636971) (a := 23) (fs := [(2,1),(3,2),(5,1),(37,1),(17909,1)]) rfl ⟨p_2, p_3, p_5, p_37, p_17909, trivial⟩
private lemma p_59637013 : Nat.Prime 59637013 := prime_of_lucas (p := 59637013) (a := 2) (fs := [(2,2),(3,1),(4969751,1)]) rfl ⟨p_2, p_3, p_4969751, trivial⟩
private lemma p_59637191 : Nat.Prime 59637191 := prime_of_lucas (p := 59637191) (a := 22) (fs := [(2,1),(5,1),(17,1),(53,1),(6619,1)]) rfl ⟨p_2, p_5, p_17, p_53, p_6619, trivial⟩
private lemma p_59637197 : Nat.Prime 59637197 := prime_of_lucas (p := 59637197) (a := 2) (fs := [(2,2),(137,1),(108827,1)]) rfl ⟨p_2, p_137, p_108827, trivial⟩
private lemma p_59766367 : Nat.Prime 59766367 := prime_of_lucas (p := 59766367) (a := 5) (fs := [(2,1),(3,1),(11,1),(905551,1)]) rfl ⟨p_2, p_3, p_11, p_905551, trivial⟩
private lemma p_65332613 : Nat.Prime 65332613 := prime_of_lucas (p := 65332613) (a := 2) (fs := [(2,2),(16333153,1)]) rfl ⟨p_2, p_16333153, trivial⟩
private lemma p_74086009 : Nat.Prime 74086009 := prime_of_lucas (p := 74086009) (a := 11) (fs := [(2,3),(3,1),(491,1),(6287,1)]) rfl ⟨p_2, p_3, p_491, p_6287, trivial⟩
private lemma p_74086037 : Nat.Prime 74086037 := prime_of_lucas (p := 74086037) (a := 2) (fs := [(2,2),(23,1),(151,1),(5333,1)]) rfl ⟨p_2, p_23, p_151, p_5333, trivial⟩
private lemma p_74086211 : Nat.Prime 74086211 := prime_of_lucas (p := 74086211) (a := 2) (fs := [(2,1),(5,1),(11,1),(37,1),(109,1),(167,1)]) rfl ⟨p_2, p_5, p_11, p_37, p_109, p_167, trivial⟩
private lemma p_74086261 : Nat.Prime 74086261 := prime_of_lucas (p := 74086261) (a := 2) (fs := [(2,2),(3,1),(5,1),(409,1),(3019,1)]) rfl ⟨p_2, p_3, p_5, p_409, p_3019, trivial⟩
private lemma p_78293821 : Nat.Prime 78293821 := prime_of_lucas (p := 78293821) (a := 10) (fs := [(2,2),(3,1),(5,1),(11,1),(313,1),(379,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_313, p_379, trivial⟩
private lemma p_80517473 : Nat.Prime 80517473 := prime_of_lucas (p := 80517473) (a := 3) (fs := [(2,5),(7,1),(113,1),(3181,1)]) rfl ⟨p_2, p_7, p_113, p_3181, trivial⟩
private lemma p_80517539 : Nat.Prime 80517539 := prime_of_lucas (p := 80517539) (a := 2) (fs := [(2,1),(6329,1),(6361,1)]) rfl ⟨p_2, p_6329, p_6361, trivial⟩
private lemma p_80517691 : Nat.Prime 80517691 := prime_of_lucas (p := 80517691) (a := 3) (fs := [(2,1),(3,2),(5,1),(11,1),(81331,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_81331, trivial⟩
private lemma p_80517739 : Nat.Prime 80517739 := prime_of_lucas (p := 80517739) (a := 2) (fs := [(2,1),(3,1),(7,1),(1917089,1)]) rfl ⟨p_2, p_3, p_7, p_1917089, trivial⟩
private lemma p_81855131 : Nat.Prime 81855131 := prime_of_lucas (p := 81855131) (a := 2) (fs := [(2,1),(5,1),(7,1),(103,1),(11353,1)]) rfl ⟨p_2, p_5, p_7, p_103, p_11353, trivial⟩
private lemma p_89912729 : Nat.Prime 89912729 := prime_of_lucas (p := 89912729) (a := 3) (fs := [(2,3),(17,1),(229,1),(2887,1)]) rfl ⟨p_2, p_17, p_229, p_2887, trivial⟩
private lemma p_96733127 : Nat.Prime 96733127 := prime_of_lucas (p := 96733127) (a := 7) (fs := [(2,1),(7,1),(67,1),(281,1),(367,1)]) rfl ⟨p_2, p_7, p_67, p_281, p_367, trivial⟩
private lemma p_96733157 : Nat.Prime 96733157 := prime_of_lucas (p := 96733157) (a := 2) (fs := [(2,2),(13,1),(1860253,1)]) rfl ⟨p_2, p_13, p_1860253, trivial⟩
private lemma p_96733319 : Nat.Prime 96733319 := prime_of_lucas (p := 96733319) (a := 13) (fs := [(2,1),(11,1),(37,1),(151,1),(787,1)]) rfl ⟨p_2, p_11, p_37, p_151, p_787, trivial⟩
private lemma p_96733387 : Nat.Prime 96733387 := prime_of_lucas (p := 96733387) (a := 2) (fs := [(2,1),(3,3),(29,1),(223,1),(277,1)]) rfl ⟨p_2, p_3, p_29, p_223, p_277, trivial⟩
private lemma p_108957943 : Nat.Prime 108957943 := prime_of_lucas (p := 108957943) (a := 3) (fs := [(2,1),(3,2),(197,1),(30727,1)]) rfl ⟨p_2, p_3, p_197, p_30727, trivial⟩
private lemma p_108957967 : Nat.Prime 108957967 := prime_of_lucas (p := 108957967) (a := 3) (fs := [(2,1),(3,1),(13,1),(97,1),(14401,1)]) rfl ⟨p_2, p_3, p_13, p_97, p_14401, trivial⟩
private lemma p_108958169 : Nat.Prime 108958169 := prime_of_lucas (p := 108958169) (a := 6) (fs := [(2,3),(11,1),(17,1),(173,1),(421,1)]) rfl ⟨p_2, p_11, p_17, p_173, p_421, trivial⟩
private lemma p_108958183 : Nat.Prime 108958183 := prime_of_lucas (p := 108958183) (a := 3) (fs := [(2,1),(3,1),(18159697,1)]) rfl ⟨p_2, p_3, p_18159697, trivial⟩
private lemma p_112098787 : Nat.Prime 112098787 := prime_of_lucas (p := 112098787) (a := 2) (fs := [(2,1),(3,1),(2521,1),(7411,1)]) rfl ⟨p_2, p_3, p_2521, p_7411, trivial⟩
private lemma p_112098817 : Nat.Prime 112098817 := prime_of_lucas (p := 112098817) (a := 5) (fs := [(2,9),(3,5),(17,1),(53,1)]) rfl ⟨p_2, p_3, p_17, p_53, trivial⟩
private lemma p_112099021 : Nat.Prime 112099021 := prime_of_lucas (p := 112099021) (a := 6) (fs := [(2,2),(3,1),(5,1),(11,1),(17,1),(97,1),(103,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_17, p_97, p_103, trivial⟩
private lemma p_112099061 : Nat.Prime 112099061 := prime_of_lucas (p := 112099061) (a := 2) (fs := [(2,2),(5,1),(71,1),(89,1),(887,1)]) rfl ⟨p_2, p_5, p_71, p_89, p_887, trivial⟩
private lemma p_119532701 : Nat.Prime 119532701 := prime_of_lucas (p := 119532701) (a := 2) (fs := [(2,2),(5,2),(7,1),(170761,1)]) rfl ⟨p_2, p_5, p_7, p_170761, trivial⟩
private lemma p_125628583 : Nat.Prime 125628583 := prime_of_lucas (p := 125628583) (a := 5) (fs := [(2,1),(3,1),(59,1),(354883,1)]) rfl ⟨p_2, p_3, p_59, p_354883, trivial⟩
private lemma p_125628619 : Nat.Prime 125628619 := prime_of_lucas (p := 125628619) (a := 10) (fs := [(2,1),(3,1),(67,1),(312509,1)]) rfl ⟨p_2, p_3, p_67, p_312509, trivial⟩
private lemma p_125628803 : Nat.Prime 125628803 := prime_of_lucas (p := 125628803) (a := 2) (fs := [(2,1),(13,1),(31,1),(79,1),(1973,1)]) rfl ⟨p_2, p_13, p_31, p_79, p_1973, trivial⟩
private lemma p_125628847 : Nat.Prime 125628847 := prime_of_lucas (p := 125628847) (a := 6) (fs := [(2,1),(3,1),(7,2),(427309,1)]) rfl ⟨p_2, p_3, p_7, p_427309, trivial⟩
private lemma p_128507837 : Nat.Prime 128507837 := prime_of_lucas (p := 128507837) (a := 2) (fs := [(2,2),(167,1),(192377,1)]) rfl ⟨p_2, p_167, p_192377, trivial⟩
private lemma p_132315769 : Nat.Prime 132315769 := prime_of_lucas (p := 132315769) (a := 43) (fs := [(2,3),(3,4),(13,1),(113,1),(139,1)]) rfl ⟨p_2, p_3, p_13, p_113, p_139, trivial⟩
private lemma p_140528191 : Nat.Prime 140528191 := prime_of_lucas (p := 140528191) (a := 3) (fs := [(2,1),(3,1),(5,1),(11,2),(38713,1)]) rfl ⟨p_2, p_3, p_5, p_11, p_38713, trivial⟩
private lemma p_147056501 : Nat.Prime 147056501 := prime_of_lucas (p := 147056501) (a := 2) (fs := [(2,2),(5,3),(37,1),(7949,1)]) rfl ⟨p_2, p_5, p_37, p_7949, trivial⟩
private lemma p_147056531 : Nat.Prime 147056531 := prime_of_lucas (p := 147056531) (a := 2) (fs := [(2,1),(5,1),(277,1),(53089,1)]) rfl ⟨p_2, p_5, p_277, p_53089, trivial⟩
private lemma p_147056711 : Nat.Prime 147056711 := prime_of_lucas (p := 147056711) (a := 7) (fs := [(2,1),(5,1),(23,2),(27799,1)]) rfl ⟨p_2, p_5, p_23, p_27799, trivial⟩
private lemma p_147056737 : Nat.Prime 147056737 := prime_of_lucas (p := 147056737) (a := 5) (fs := [(2,5),(3,1),(193,1),(7937,1)]) rfl ⟨p_2, p_3, p_193, p_7937, trivial⟩
private lemma p_156587659 : Nat.Prime 156587659 := prime_of_lucas (p := 156587659) (a := 2) (fs := [(2,1),(3,1),(26097943,1)]) rfl ⟨p_2, p_3, p_26097943, trivial⟩
private lemma p_162551069 : Nat.Prime 162551069 := prime_of_lucas (p := 162551069) (a := 2) (fs := [(2,2),(227,1),(179021,1)]) rfl ⟨p_2, p_227, p_179021, trivial⟩
private lemma p_162551173 : Nat.Prime 162551173 := prime_of_lucas (p := 162551173) (a := 2) (fs := [(2,2),(3,1),(7,1),(1935133,1)]) rfl ⟨p_2, p_3, p_7, p_1935133, trivial⟩
private lemma p_162551329 : Nat.Prime 162551329 := prime_of_lucas (p := 162551329) (a := 7) (fs := [(2,5),(3,1),(383,1),(4421,1)]) rfl ⟨p_2, p_3, p_383, p_4421, trivial⟩
private lemma p_162551353 : Nat.Prime 162551353 := prime_of_lucas (p := 162551353) (a := 7) (fs := [(2,3),(3,1),(31,1),(43,1),(5081,1)]) rfl ⟨p_2, p_3, p_31, p_43, p_5081, trivial⟩
private lemma p_163709971 : Nat.Prime 163709971 := prime_of_lucas (p := 163709971) (a := 2) (fs := [(2,1),(3,1),(5,1),(61,1),(89459,1)]) rfl ⟨p_2, p_3, p_5, p_61, p_89459, trivial⟩
private lemma p_163710121 : Nat.Prime 163710121 := prime_of_lucas (p := 163710121) (a := 57) (fs := [(2,3),(3,1),(5,1),(7,1),(79,1),(2467,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_79, p_2467, trivial⟩
private lemma p_163710257 : Nat.Prime 163710257 := prime_of_lucas (p := 163710257) (a := 3) (fs := [(2,4),(31,1),(330061,1)]) rfl ⟨p_2, p_31, p_330061, trivial⟩
private lemma p_163710263 : Nat.Prime 163710263 := prime_of_lucas (p := 163710263) (a := 5) (fs := [(2,1),(81855131,1)]) rfl ⟨p_2, p_81855131, trivial⟩
private lemma p_164710619 : Nat.Prime 164710619 := prime_of_lucas (p := 164710619) (a := 2) (fs := [(2,1),(127,1),(617,1),(1051,1)]) rfl ⟨p_2, p_127, p_617, p_1051, trivial⟩
private lemma p_164710681 : Nat.Prime 164710681 := prime_of_lucas (p := 164710681) (a := 13) (fs := [(2,3),(3,1),(5,1),(37,1),(37097,1)]) rfl ⟨p_2, p_3, p_5, p_37, p_37097, trivial⟩
private lemma p_164710891 : Nat.Prime 164710891 := prime_of_lucas (p := 164710891) (a := 3) (fs := [(2,1),(3,2),(5,1),(59,1),(31019,1)]) rfl ⟨p_2, p_3, p_5, p_59, p_31019, trivial⟩
private lemma p_164710937 : Nat.Prime 164710937 := prime_of_lucas (p := 164710937) (a := 3) (fs := [(2,3),(13,1),(31,1),(47,1),(1087,1)]) rfl ⟨p_2, p_13, p_31, p_47, p_1087, trivial⟩
private lemma p_168123061 : Nat.Prime 168123061 := prime_of_lucas (p := 168123061) (a := 2) (fs := [(2,2),(3,3),(5,1),(7,1),(79,1),(563,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_79, p_563, trivial⟩
private lemma p_168123097 : Nat.Prime 168123097 := prime_of_lucas (p := 168123097) (a := 5) (fs := [(2,3),(3,2),(19,1),(59,1),(2083,1)]) rfl ⟨p_2, p_3, p_19, p_59, p_2083, trivial⟩
private lemma p_168123283 : Nat.Prime 168123283 := prime_of_lucas (p := 168123283) (a := 2) (fs := [(2,1),(3,1),(4447,1),(6301,1)]) rfl ⟨p_2, p_3, p_4447, p_6301, trivial⟩
private lemma p_168123299 : Nat.Prime 168123299 := prime_of_lucas (p := 168123299) (a := 2) (fs := [(2,1),(7,1),(181,1),(66347,1)]) rfl ⟨p_2, p_7, p_181, p_66347, trivial⟩
private lemma p_170434897 : Nat.Prime 170434897 := prime_of_lucas (p := 170434897) (a := 5) (fs := [(2,4),(3,1),(3550727,1)]) rfl ⟨p_2, p_3, p_3550727, trivial⟩
private lemma p_170434937 : Nat.Prime 170434937 := prime_of_lucas (p := 170434937) (a := 3) (fs := [(2,3),(7,2),(434783,1)]) rfl ⟨p_2, p_7, p_434783, trivial⟩
private lemma p_170435099 : Nat.Prime 170435099 := prime_of_lucas (p := 170435099) (a := 2) (fs := [(2,1),(17,1),(37,1),(61,1),(2221,1)]) rfl ⟨p_2, p_17, p_37, p_61, p_2221, trivial⟩
private lemma p_170435123 : Nat.Prime 170435123 := prime_of_lucas (p := 170435123) (a := 5) (fs := [(2,1),(11,1),(13,1),(595927,1)]) rfl ⟨p_2, p_11, p_13, p_595927, trivial⟩
private lemma p_171926143 : Nat.Prime 171926143 := prime_of_lucas (p := 171926143) (a := 3) (fs := [(2,1),(3,1),(457,1),(62701,1)]) rfl ⟨p_2, p_3, p_457, p_62701, trivial⟩
private lemma p_189695621 : Nat.Prime 189695621 := prime_of_lucas (p := 189695621) (a := 2) (fs := [(2,2),(5,1),(19,1),(59,1),(8461,1)]) rfl ⟨p_2, p_5, p_19, p_59, p_8461, trivial⟩
private lemma p_189695659 : Nat.Prime 189695659 := prime_of_lucas (p := 189695659) (a := 2) (fs := [(2,1),(3,1),(19,1),(1663997,1)]) rfl ⟨p_2, p_3, p_19, p_1663997, trivial⟩
private lemma p_189695893 : Nat.Prime 189695893 := prime_of_lucas (p := 189695893) (a := 2) (fs := [(2,2),(3,1),(37,1),(427243,1)]) rfl ⟨p_2, p_3, p_37, p_427243, trivial⟩
private lemma p_189695899 : Nat.Prime 189695899 := prime_of_lucas (p := 189695899) (a := 3) (fs := [(2,1),(3,3),(7,1),(501841,1)]) rfl ⟨p_2, p_3, p_7, p_501841, trivial⟩
private lemma p_195208219 : Nat.Prime 195208219 := prime_of_lucas (p := 195208219) (a := 2) (fs := [(2,1),(3,5),(43,1),(9341,1)]) rfl ⟨p_2, p_3, p_43, p_9341, trivial⟩
private lemma p_195208231 : Nat.Prime 195208231 := prime_of_lucas (p := 195208231) (a := 3) (fs := [(2,1),(3,1),(5,1),(7,1),(683,1),(1361,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_683, p_1361, trivial⟩
private lemma p_195208439 : Nat.Prime 195208439 := prime_of_lucas (p := 195208439) (a := 17) (fs := [(2,1),(421,1),(231839,1)]) rfl ⟨p_2, p_421, p_231839, trivial⟩
private lemma p_195208441 : Nat.Prime 195208441 := prime_of_lucas (p := 195208441) (a := 11) (fs := [(2,3),(3,1),(5,1),(7,1),(232391,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_232391, trivial⟩
private lemma p_239065157 : Nat.Prime 239065157 := prime_of_lucas (p := 239065157) (a := 2) (fs := [(2,2),(11,1),(157,1),(34607,1)]) rfl ⟨p_2, p_11, p_157, p_34607, trivial⟩
private lemma p_239065199 : Nat.Prime 239065199 := prime_of_lucas (p := 239065199) (a := 7) (fs := [(2,1),(307,1),(389357,1)]) rfl ⟨p_2, p_307, p_389357, trivial⟩
private lemma p_239065403 : Nat.Prime 239065403 := prime_of_lucas (p := 239065403) (a := 2) (fs := [(2,1),(119532701,1)]) rfl ⟨p_2, p_119532701, trivial⟩
private lemma p_239065469 : Nat.Prime 239065469 := prime_of_lucas (p := 239065469) (a := 2) (fs := [(2,2),(59766367,1)]) rfl ⟨p_2, p_59766367, trivial⟩
private lemma p_273469699 : Nat.Prime 273469699 := prime_of_lucas (p := 273469699) (a := 2) (fs := [(2,1),(3,2),(19,1),(799619,1)]) rfl ⟨p_2, p_3, p_19, p_799619, trivial⟩
private lemma p_273469741 : Nat.Prime 273469741 := prime_of_lucas (p := 273469741) (a := 6) (fs := [(2,2),(3,1),(5,1),(1489,1),(3061,1)]) rfl ⟨p_2, p_3, p_5, p_1489, p_3061, trivial⟩
private lemma p_273469943 : Nat.Prime 273469943 := prime_of_lucas (p := 273469943) (a := 5) (fs := [(2,1),(29,1),(4714999,1)]) rfl ⟨p_2, p_29, p_4714999, trivial⟩
private lemma p_273469949 : Nat.Prime 273469949 := prime_of_lucas (p := 273469949) (a := 2) (fs := [(2,2),(1291,1),(52957,1)]) rfl ⟨p_2, p_1291, p_52957, trivial⟩
private lemma p_367876519 : Nat.Prime 367876519 := prime_of_lucas (p := 367876519) (a := 3) (fs := [(2,1),(3,1),(19,1),(41,1),(78707,1)]) rfl ⟨p_2, p_3, p_19, p_41, p_78707, trivial⟩
private lemma p_367876529 : Nat.Prime 367876529 := prime_of_lucas (p := 367876529) (a := 3) (fs := [(2,4),(193,1),(119131,1)]) rfl ⟨p_2, p_193, p_119131, trivial⟩
private lemma p_367876771 : Nat.Prime 367876771 := prime_of_lucas (p := 367876771) (a := 3) (fs := [(2,1),(3,1),(5,1),(17,2),(151,1),(281,1)]) rfl ⟨p_2, p_3, p_5, p_17, p_151, p_281, trivial⟩
private lemma p_367876781 : Nat.Prime 367876781 := prime_of_lucas (p := 367876781) (a := 3) (fs := [(2,2),(5,1),(18393839,1)]) rfl ⟨p_2, p_5, p_18393839, trivial⟩
private lemma p_391995419 : Nat.Prime 391995419 := prime_of_lucas (p := 391995419) (a := 2) (fs := [(2,1),(17,1),(113,1),(257,1),(397,1)]) rfl ⟨p_2, p_17, p_113, p_257, p_397, trivial⟩
private lemma p_391995431 : Nat.Prime 391995431 := prime_of_lucas (p := 391995431) (a := 11) (fs := [(2,1),(5,1),(97,1),(404119,1)]) rfl ⟨p_2, p_5, p_97, p_404119, trivial⟩
private lemma p_391995671 : Nat.Prime 391995671 := prime_of_lucas (p := 391995671) (a := 11) (fs := [(2,1),(5,1),(11,1),(23,1),(41,1),(3779,1)]) rfl ⟨p_2, p_5, p_11, p_23, p_41, p_3779, trivial⟩
private lemma p_391995679 : Nat.Prime 391995679 := prime_of_lucas (p := 391995679) (a := 3) (fs := [(2,1),(3,1),(65332613,1)]) rfl ⟨p_2, p_3, p_65332613, trivial⟩
private lemma p_414970321 : Nat.Prime 414970321 := prime_of_lucas (p := 414970321) (a := 7) (fs := [(2,4),(3,1),(5,1),(1729043,1)]) rfl ⟨p_2, p_3, p_5, p_1729043, trivial⟩
private lemma p_414970327 : Nat.Prime 414970327 := prime_of_lucas (p := 414970327) (a := 3) (fs := [(2,1),(3,2),(23053907,1)]) rfl ⟨p_2, p_3, p_23053907, trivial⟩
private lemma p_414970537 : Nat.Prime 414970537 := prime_of_lucas (p := 414970537) (a := 13) (fs := [(2,3),(3,1),(17290439,1)]) rfl ⟨p_2, p_3, p_17290439, trivial⟩
private lemma p_414970601 : Nat.Prime 414970601 := prime_of_lucas (p := 414970601) (a := 6) (fs := [(2,3),(5,2),(11,1),(23,1),(59,1),(139,1)]) rfl ⟨p_2, p_5, p_11, p_23, p_59, p_139, trivial⟩
private lemma p_439676621 : Nat.Prime 439676621 := prime_of_lucas (p := 439676621) (a := 2) (fs := [(2,2),(5,1),(41,1),(536191,1)]) rfl ⟨p_2, p_5, p_41, p_536191, trivial⟩
private lemma p_476793041 : Nat.Prime 476793041 := prime_of_lucas (p := 476793041) (a := 3) (fs := [(2,4),(5,1),(293,1),(20341,1)]) rfl ⟨p_2, p_5, p_293, p_20341, trivial⟩
private lemma p_476793047 : Nat.Prime 476793047 := prime_of_lucas (p := 476793047) (a := 5) (fs := [(2,1),(6619,1),(36017,1)]) rfl ⟨p_2, p_6619, p_36017, trivial⟩
private lemma p_476793281 : Nat.Prime 476793281 := prime_of_lucas (p := 476793281) (a := 3) (fs := [(2,6),(5,1),(1489979,1)]) rfl ⟨p_2, p_5, p_1489979, trivial⟩
private lemma p_476793301 : Nat.Prime 476793301 := prime_of_lucas (p := 476793301) (a := 2) (fs := [(2,2),(3,1),(5,2),(53,1),(157,1),(191,1)]) rfl ⟨p_2, p_3, p_5, p_53, p_157, p_191, trivial⟩
private lemma p_551787449 : Nat.Prime 551787449 := prime_of_lucas (p := 551787449) (a := 3) (fs := [(2,3),(7577,1),(9103,1)]) rfl ⟨p_2, p_7577, p_9103, trivial⟩
private lemma p_551787541 : Nat.Prime 551787541 := prime_of_lucas (p := 551787541) (a := 6) (fs := [(2,2),(3,1),(5,1),(89,1),(191,1),(541,1)]) rfl ⟨p_2, p_3, p_5, p_89, p_191, p_541, trivial⟩
private lemma p_551787737 : Nat.Prime 551787737 := prime_of_lucas (p := 551787737) (a := 3) (fs := [(2,3),(787,1),(87641,1)]) rfl ⟨p_2, p_787, p_87641, trivial⟩
private lemma p_551787749 : Nat.Prime 551787749 := prime_of_lucas (p := 551787749) (a := 2) (fs := [(2,2),(7933,1),(17389,1)]) rfl ⟨p_2, p_7933, p_17389, trivial⟩
private lemma p_630045121 : Nat.Prime 630045121 := prime_of_lucas (p := 630045121) (a := 11) (fs := [(2,6),(3,1),(5,1),(656297,1)]) rfl ⟨p_2, p_3, p_5, p_656297, trivial⟩
private lemma p_630045137 : Nat.Prime 630045137 := prime_of_lucas (p := 630045137) (a := 5) (fs := [(2,4),(7,2),(803629,1)]) rfl ⟨p_2, p_7, p_803629, trivial⟩
private lemma p_630045389 : Nat.Prime 630045389 := prime_of_lucas (p := 630045389) (a := 2) (fs := [(2,2),(7,1),(881,1),(25541,1)]) rfl ⟨p_2, p_7, p_881, p_25541, trivial⟩
private lemma p_630045443 : Nat.Prime 630045443 := prime_of_lucas (p := 630045443) (a := 2) (fs := [(2,1),(13,1),(41,1),(751,1),(787,1)]) rfl ⟨p_2, p_13, p_41, p_751, p_787, trivial⟩
private lemma p_651174737 : Nat.Prime 651174737 := prime_of_lucas (p := 651174737) (a := 3) (fs := [(2,4),(40698421,1)]) rfl ⟨p_2, p_40698421, trivial⟩
private lemma p_651174767 : Nat.Prime 651174767 := prime_of_lucas (p := 651174767) (a := 5) (fs := [(2,1),(11,1),(17,1),(37,1),(47057,1)]) rfl ⟨p_2, p_11, p_17, p_37, p_47057, trivial⟩
private lemma p_651174991 : Nat.Prime 651174991 := prime_of_lucas (p := 651174991) (a := 3) (fs := [(2,1),(3,1),(5,1),(29,1),(337,1),(2221,1)]) rfl ⟨p_2, p_3, p_5, p_29, p_337, p_2221, trivial⟩
private lemma p_651175037 : Nat.Prime 651175037 := prime_of_lucas (p := 651175037) (a := 2) (fs := [(2,2),(47,1),(107,1),(32371,1)]) rfl ⟨p_2, p_47, p_107, p_32371, trivial⟩
private lemma p_687704573 : Nat.Prime 687704573 := prime_of_lucas (p := 687704573) (a := 2) (fs := [(2,2),(171926143,1)]) rfl ⟨p_2, p_171926143, trivial⟩
private lemma p_687704663 : Nat.Prime 687704663 := prime_of_lucas (p := 687704663) (a := 5) (fs := [(2,1),(6199,1),(55469,1)]) rfl ⟨p_2, p_6199, p_55469, trivial⟩
private lemma p_687704909 : Nat.Prime 687704909 := prime_of_lucas (p := 687704909) (a := 2) (fs := [(2,2),(11,1),(15629657,1)]) rfl ⟨p_2, p_11, p_15629657, trivial⟩
private lemma p_687704917 : Nat.Prime 687704917 := prime_of_lucas (p := 687704917) (a := 2) (fs := [(2,2),(3,1),(57308743,1)]) rfl ⟨p_2, p_3, p_57308743, trivial⟩
private lemma p_843169081 : Nat.Prime 843169081 := prime_of_lucas (p := 843169081) (a := 11) (fs := [(2,3),(3,1),(5,1),(13,1),(19,1),(28447,1)]) rfl ⟨p_2, p_3, p_5, p_13, p_19, p_28447, trivial⟩
private lemma p_843169147 : Nat.Prime 843169147 := prime_of_lucas (p := 843169147) (a := 3) (fs := [(2,1),(3,1),(140528191,1)]) rfl ⟨p_2, p_3, p_140528191, trivial⟩
private lemma p_843169381 : Nat.Prime 843169381 := prime_of_lucas (p := 843169381) (a := 10) (fs := [(2,2),(3,1),(5,1),(14052823,1)]) rfl ⟨p_2, p_3, p_5, p_14052823, trivial⟩
private lemma p_843169399 : Nat.Prime 843169399 := prime_of_lucas (p := 843169399) (a := 7) (fs := [(2,1),(3,1),(487,1),(288559,1)]) rfl ⟨p_2, p_3, p_487, p_288559, trivial⟩
private lemma p_879353201 : Nat.Prime 879353201 := prime_of_lucas (p := 879353201) (a := 3) (fs := [(2,4),(5,2),(11,1),(199853,1)]) rfl ⟨p_2, p_5, p_11, p_199853, trivial⟩
private lemma p_879353243 : Nat.Prime 879353243 := prime_of_lucas (p := 879353243) (a := 2) (fs := [(2,1),(439676621,1)]) rfl ⟨p_2, p_439676621, trivial⟩
private lemma p_879353381 : Nat.Prime 879353381 := prime_of_lucas (p := 879353381) (a := 2) (fs := [(2,2),(5,1),(6211,1),(7079,1)]) rfl ⟨p_2, p_5, p_6211, p_7079, trivial⟩
private lemma p_879353551 : Nat.Prime 879353551 := prime_of_lucas (p := 879353551) (a := 3) (fs := [(2,1),(3,3),(5,2),(47,1),(13859,1)]) rfl ⟨p_2, p_3, p_5, p_47, p_13859, trivial⟩
private lemma p_1282463243 : Nat.Prime 1282463243 := prime_of_lucas (p := 1282463243) (a := 2) (fs := [(2,1),(31,1),(397,1),(52103,1)]) rfl ⟨p_2, p_31, p_397, p_52103, trivial⟩
private lemma p_1282463269 : Nat.Prime 1282463269 := prime_of_lucas (p := 1282463269) (a := 6) (fs := [(2,2),(3,1),(61,1),(653,1),(2683,1)]) rfl ⟨p_2, p_3, p_61, p_653, p_2683, trivial⟩
private lemma p_1282463543 : Nat.Prime 1282463543 := prime_of_lucas (p := 1282463543) (a := 5) (fs := [(2,1),(9011,1),(71161,1)]) rfl ⟨p_2, p_9011, p_71161, trivial⟩
private lemma p_1282463551 : Nat.Prime 1282463551 := prime_of_lucas (p := 1282463551) (a := 3) (fs := [(2,1),(3,3),(5,2),(949973,1)]) rfl ⟨p_2, p_3, p_5, p_949973, trivial⟩
private lemma p_1438603811 : Nat.Prime 1438603811 := prime_of_lucas (p := 1438603811) (a := 2) (fs := [(2,1),(5,1),(7,1),(19,1),(1081657,1)]) rfl ⟨p_2, p_5, p_7, p_19, p_1081657, trivial⟩
private lemma p_1455473429 : Nat.Prime 1455473429 := prime_of_lucas (p := 1455473429) (a := 2) (fs := [(2,2),(17,1),(67,1),(101,1),(3163,1)]) rfl ⟨p_2, p_17, p_67, p_101, p_3163, trivial⟩
private lemma p_1485078961 : Nat.Prime 1485078961 := prime_of_lucas (p := 1485078961) (a := 13) (fs := [(2,4),(3,1),(5,1),(43,1),(151,1),(953,1)]) rfl ⟨p_2, p_3, p_5, p_43, p_151, p_953, trivial⟩
private lemma p_1485078967 : Nat.Prime 1485078967 := prime_of_lucas (p := 1485078967) (a := 3) (fs := [(2,1),(3,2),(7,2),(1087,1),(1549,1)]) rfl ⟨p_2, p_3, p_7, p_1087, p_1549, trivial⟩
private lemma p_1485079237 : Nat.Prime 1485079237 := prime_of_lucas (p := 1485079237) (a := 2) (fs := [(2,2),(3,2),(41252201,1)]) rfl ⟨p_2, p_3, p_41252201, trivial⟩
private lemma p_1485079279 : Nat.Prime 1485079279 := prime_of_lucas (p := 1485079279) (a := 13) (fs := [(2,1),(3,1),(1747,1),(141679,1)]) rfl ⟨p_2, p_3, p_1747, p_141679, trivial⟩
private lemma p_1692326833 : Nat.Prime 1692326833 := prime_of_lucas (p := 1692326833) (a := 5) (fs := [(2,4),(3,1),(7,1),(181,1),(27827,1)]) rfl ⟨p_2, p_3, p_7, p_181, p_27827, trivial⟩
private lemma p_1692326849 : Nat.Prime 1692326849 := prime_of_lucas (p := 1692326849) (a := 3) (fs := [(2,6),(1373,1),(19259,1)]) rfl ⟨p_2, p_1373, p_19259, trivial⟩
private lemma p_1692327137 : Nat.Prime 1692327137 := prime_of_lucas (p := 1692327137) (a := 3) (fs := [(2,5),(52885223,1)]) rfl ⟨p_2, p_52885223, trivial⟩
private lemma p_1692327139 : Nat.Prime 1692327139 := prime_of_lucas (p := 1692327139) (a := 3) (fs := [(2,1),(3,1),(31,1),(67,1),(135799,1)]) rfl ⟨p_2, p_3, p_31, p_67, p_135799, trivial⟩
private lemma p_2313140761 : Nat.Prime 2313140761 := prime_of_lucas (p := 2313140761) (a := 17) (fs := [(2,3),(3,3),(5,1),(7,1),(305971,1)]) rfl ⟨p_2, p_3, p_5, p_7, p_305971, trivial⟩
private lemma p_2313140827 : Nat.Prime 2313140827 := prime_of_lucas (p := 2313140827) (a := 3) (fs := [(2,1),(3,1),(19,1),(31,1),(654539,1)]) rfl ⟨p_2, p_3, p_19, p_31, p_654539, trivial⟩
private lemma p_2313141067 : Nat.Prime 2313141067 := prime_of_lucas (p := 2313141067) (a := 17) (fs := [(2,1),(3,2),(128507837,1)]) rfl ⟨p_2, p_3, p_128507837, trivial⟩
private lemma p_2313141107 : Nat.Prime 2313141107 := prime_of_lucas (p := 2313141107) (a := 2) (fs := [(2,1),(61,1),(2251,1),(8423,1)]) rfl ⟨p_2, p_61, p_2251, p_8423, trivial⟩
private lemma p_2764002149 : Nat.Prime 2764002149 := prime_of_lucas (p := 2764002149) (a := 2) (fs := [(2,2),(113,1),(1481,1),(4129,1)]) rfl ⟨p_2, p_113, p_1481, p_4129, trivial⟩
private lemma p_2764002217 : Nat.Prime 2764002217 := prime_of_lucas (p := 2764002217) (a := 5) (fs := [(2,3),(3,1),(419,1),(274861,1)]) rfl ⟨p_2, p_3, p_419, p_274861, trivial⟩
private lemma p_2764002463 : Nat.Prime 2764002463 := prime_of_lucas (p := 2764002463) (a := 3) (fs := [(2,1),(3,1),(13,1),(251,1),(141179,1)]) rfl ⟨p_2, p_3, p_13, p_251, p_141179, trivial⟩
private lemma p_2764002469 : Nat.Prime 2764002469 := prime_of_lucas (p := 2764002469) (a := 2) (fs := [(2,2),(3,1),(709,1),(324871,1)]) rfl ⟨p_2, p_3, p_709, p_324871, trivial⟩
private lemma p_2818577551 : Nat.Prime 2818577551 := prime_of_lucas (p := 2818577551) (a := 3) (fs := [(2,1),(3,1),(5,2),(23,1),(439,1),(1861,1)]) rfl ⟨p_2, p_3, p_5, p_23, p_439, p_1861, trivial⟩
private lemma p_2818577557 : Nat.Prime 2818577557 := prime_of_lucas (p := 2818577557) (a := 2) (fs := [(2,2),(3,2),(78293821,1)]) rfl ⟨p_2, p_3, p_78293821, trivial⟩
private lemma p_2818577807 : Nat.Prime 2818577807 := prime_of_lucas (p := 2818577807) (a := 5) (fs := [(2,1),(11,1),(281,1),(455933,1)]) rfl ⟨p_2, p_11, p_281, p_455933, trivial⟩
private lemma p_2818577863 : Nat.Prime 2818577863 := prime_of_lucas (p := 2818577863) (a := 3) (fs := [(2,1),(3,2),(156587659,1)]) rfl ⟨p_2, p_3, p_156587659, trivial⟩
private lemma p_2877207329 : Nat.Prime 2877207329 := prime_of_lucas (p := 2877207329) (a := 3) (fs := [(2,5),(89912729,1)]) rfl ⟨p_2, p_89912729, trivial⟩
private lemma p_2877207353 : Nat.Prime 2877207353 := prime_of_lucas (p := 2877207353) (a := 3) (fs := [(2,3),(127,1),(1453,1),(1949,1)]) rfl ⟨p_2, p_127, p_1453, p_1949, trivial⟩
private lemma p_2877207623 : Nat.Prime 2877207623 := prime_of_lucas (p := 2877207623) (a := 5) (fs := [(2,1),(1438603811,1)]) rfl ⟨p_2, p_1438603811, trivial⟩
private lemma p_2877207643 : Nat.Prime 2877207643 := prime_of_lucas (p := 2877207643) (a := 3) (fs := [(2,1),(3,4),(17760541,1)]) rfl ⟨p_2, p_3, p_17760541, trivial⟩
private lemma p_2910946579 : Nat.Prime 2910946579 := prime_of_lucas (p := 2910946579) (a := 2) (fs := [(2,1),(3,1),(191,1),(2540093,1)]) rfl ⟨p_2, p_3, p_191, p_2540093, trivial⟩
private lemma p_2910946607 : Nat.Prime 2910946607 := prime_of_lucas (p := 2910946607) (a := 5) (fs := [(2,1),(167,1),(8715409,1)]) rfl ⟨p_2, p_167, p_8715409, trivial⟩
private lemma p_2910946859 : Nat.Prime 2910946859 := prime_of_lucas (p := 2910946859) (a := 2) (fs := [(2,1),(1455473429,1)]) rfl ⟨p_2, p_1455473429, trivial⟩
private lemma p_2910946919 : Nat.Prime 2910946919 := prime_of_lucas (p := 2910946919) (a := 11) (fs := [(2,1),(11,1),(132315769,1)]) rfl ⟨p_2, p_11, p_132315769, trivial⟩

private lemma big_16 : HasWitness 16 :=
  witness4_mmpp (m := 16) (p := 1663) (q := 1667) (r := 1669) (s := 1693) p_1663
    (isNextPrime_of_odd p_1663 p_1667 (by omega) (by omega) (by omega) (checkOddChunk_sound [3] 1665 rfl))
    (isNextPrime_twin p_1667 p_1669 (by omega) rfl)
    (isNextPrime_of_odd p_1669 p_1693 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,5,3,23,41,3,5,7,3,19] 1671 rfl))
    rfl
private lemma big_46 : HasWitness 46 :=
  witness4_mmpp (m := 46) (p := 19081) (q := 19087) (r := 19121) (s := 19139) p_19081
    (isNextPrime_of_odd p_19081 p_19087 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 19083 rfl))
    (isNextPrime_of_odd p_19087 p_19121 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,17,61,3,13,71,3,7,5,3,97,29,3,5,7,3] 19089 rfl))
    (isNextPrime_of_odd p_19121 p_19139 (by omega) (by omega) (by omega) (checkOddChunk_sound [13,3,31,11,3,19,5,3] 19123 rfl))
    rfl
private lemma big_52 : HasWitness 52 :=
  witness4_mmpp (m := 52) (p := 37897) (q := 37907) (r := 37951) (s := 37957) p_37897
    (isNextPrime_of_odd p_37897 p_37907 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,151,29,3] 37899 rfl))
    (isNextPrime_of_odd p_37907 p_37951 (by omega) (by omega) (by omega) (checkOddChunk_sound [167,3,31,5,3,7,13,3,5,17,3,83,7,3,59,11,3,19,5,3,137] 37909 rfl))
    (isNextPrime_of_odd p_37951 p_37957 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 37953 rfl))
    rfl
private lemma big_55 : HasWitness 55 :=
  witness4_mmpp (m := 55) (p := 54193) (q := 54217) (r := 54251) (s := 54269) p_54193
    (isNextPrime_of_odd p_54193 p_54217 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,11,83,3,67,5,3,151,23,3,5] 54195 rfl))
    (isNextPrime_of_odd p_54217 p_54251 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,59,13,3,211,7,3,193,5,3,73,11,3,5,17,3] 54219 rfl))
    (isNextPrime_of_odd p_54251 p_54269 (by omega) (by omega) (by omega) (checkOddChunk_sound [227,3,7,29,3,11,5,3] 54253 rfl))
    rfl
private lemma big_71 : HasWitness 71 :=
  witness4_mmpp (m := 71) (p := 89681) (q := 89689) (r := 89753) (s := 89759) p_89681
    (isNextPrime_of_odd p_89681 p_89689 (by omega) (by omega) (by omega) (checkOddChunk_sound [11,3,13] 89683 rfl))
    (isNextPrime_of_odd p_89689 p_89753 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,257,5,3,19,271,3,5,109,3,283,13,3,73,7,3,23,5,3,53,61,3,5,19,3,43,17,3,7,11,3] 89691 rfl))
    (isNextPrime_of_odd p_89753 p_89759 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 89755 rfl))
    rfl
private lemma big_87 : HasWitness 87 :=
  witness4_mmpp (m := 87) (p := 283289) (q := 283303) (r := 283369) (s := 283397) p_283289
    (isNextPrime_of_odd p_283289 p_283303 (by omega) (by omega) (by omega) (checkOddChunk_sound [23,3,5,7,3,29] 283291 rfl))
    (isNextPrime_of_odd p_283303 p_283369 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,491,13,3,73,5,3,449,311,3,5,11,3,293,421,3,23,7,3,67,5,3,11,41,3,5,179,3,13,47,3,7] 283305 rfl))
    (isNextPrime_of_odd p_283369 p_283397 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,17,5,3,251,7,3,5,13,3,53,11,3] 283371 rfl))
    rfl
private lemma big_90 : HasWitness 90 :=
  witness4_mmpp (m := 90) (p := 461707) (q := 461717) (r := 461801) (s := 461803) p_461707
    (isNextPrime_of_odd p_461707 p_461717 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,397,7,3] 461709 rfl))
    (isNextPrime_of_odd p_461717 p_461801 (by omega) (by omega) (by omega) (checkOddChunk_sound [19,3,37,5,3,83,181,3,5,17,3,7,389,3,11,103,3,557,5,3,277,409,3,5,29,3,17,13,3,43,163,3,7,5,3,53,11,3,5,7,3] 461719 rfl))
    (isNextPrime_twin p_461801 p_461803 (by omega) rfl)
    rfl
private lemma big_100 : HasWitness 100 :=
  witness4_mmpp (m := 100) (p := 863377) (q := 863393) (r := 863479) (s := 863491) p_863377
    (isNextPrime_of_odd p_863377 p_863393 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,31,107,3,7,89,3] 863379 rfl))
    (isNextPrime_of_odd p_863393 p_863479 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,409,7,3,5,443,3,163,17,3,19,41,3,11,5,3,7,71,3,5,47,3,773,7,3,13,83,3,461,5,3,673,199,3,5,11,3,7,13,3,587] 863395 rfl))
    (isNextPrime_of_odd p_863479 p_863491 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,43,5,3,11] 863481 rfl))
    rfl
private lemma big_104 : HasWitness 104 :=
  witness4_mmpp (m := 104) (p := 537403) (q := 537413) (r := 537497) (s := 537527) p_537403
    (isNextPrime_of_odd p_537403 p_537413 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,13,151,3] 537405 rfl))
    (isNextPrime_of_odd p_537413 p_537497 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,653,17,3,5,11,3,59,13,3,79,7,3,149,5,3,11,137,3,5,29,3,107,229,3,7,41,3,53,5,3,109,7,3,5,23,3,19,11,3] 537415 rfl))
    (isNextPrime_of_odd p_537497 p_537527 (by omega) (by omega) (by omega) (checkOddChunk_sound [37,3,347,5,3,7,13,3,5,467,3,683,7,3] 537499 rfl))
    rfl
private lemma big_112 : HasWitness 112 :=
  witness4_mmpp (m := 112) (p := 1562719) (q := 1562753) (r := 1562833) (s := 1562863) p_1562719
    (isNextPrime_of_odd p_1562719 p_1562753 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,29,5,3,7,19,3,5,11,3,31,7,3,199,43,3] 1562721 rfl))
    (isNextPrime_of_odd p_1562753 p_1562833 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,11,907,3,5,97,3,7,101,3,139,547,3,487,5,3,409,599,3,5,41,3,197,11,3,19,313,3,7,5,3,103,13,3,5,7,3,751] 1562755 rfl))
    (isNextPrime_of_odd p_1562833 p_1562863 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,1051,29,3,37,5,3,179,59,3,5,73,3,17] 1562835 rfl))
    rfl
private lemma big_114 : HasWitness 114 :=
  witness4_mmpp (m := 114) (p := 1467971) (q := 1467989) (r := 1468079) (s := 1468109) p_1467971
    (isNextPrime_of_odd p_1467971 p_1467989 (by omega) (by omega) (by omega) (checkOddChunk_sound [13,3,7,59,3,11,5,3] 1467973 rfl))
    (isNextPrime_of_odd p_1467989 p_1468079 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3,5,19,3,17,1063,3,271,29,3,853,5,3,7,23,3,5,11,3,859,7,3,67,383,3,647,5,3,11,13,3,5,79,3,7,43,3,23,17,3,19,5,3] 1467991 rfl))
    (isNextPrime_of_odd p_1468079 p_1468109 (by omega) (by omega) (by omega) (checkOddChunk_sound [661,3,5,41,3,181,11,3,59,251,3,7,5,3] 1468081 rfl))
    rfl
private lemma big_116 : HasWitness 116 :=
  witness4_mmpp (m := 116) (p := 1784023) (q := 1784053) (r := 1784137) (s := 1784171) p_1784023
    (isNextPrime_of_odd p_1784023 p_1784053 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,13,3,41,5,3,661,7,3,5,73,3,29] 1784025 rfl))
    (isNextPrime_of_odd p_1784053 p_1784137 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,11,373,3,103,5,3,7,557,3,5,293,3,13,7,3,23,131,3,179,5,3,17,11,3,5,13,3,7,43,3,181,19,3,11,5,3,787,191,3,5] 1784055 rfl))
    (isNextPrime_of_odd p_1784137 p_1784171 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,503,31,3,563,173,3,7,5,3,13,1069,3,5,7,3] 1784139 rfl))
    rfl
private lemma big_118 : HasWitness 118 :=
  witness4_mmpp (m := 118) (p := 860117) (q := 860143) (r := 860239) (s := 860257) p_860117
    (isNextPrime_of_odd p_860117 p_860143 (by omega) (by omega) (by omega) (checkOddChunk_sound [13,3,11,5,3,43,23,3,5,53,3,281] 860119 rfl))
    (isNextPrime_of_odd p_860143 p_860239 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,47,17,3,7,5,3,73,59,3,5,7,3,13,107,3,23,257,3,17,5,3,11,787,3,5,13,3,193,157,3,419,7,3,37,5,3,31,41,3,5,29,3,79,11,3,7] 860145 rfl))
    (isNextPrime_of_odd p_860239 p_860257 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,53,5,3,13,7,3,5] 860241 rfl))
    rfl
private lemma big_122 : HasWitness 122 :=
  witness4_mmpp (m := 122) (p := 2614853) (q := 2614883) (r := 2614987) (s := 2614993) p_2614853
    (isNextPrime_of_odd p_2614853 p_2614883 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,13,53,3,5,151,3,7,43,3,431,271,3] 2614855 rfl))
    (isNextPrime_of_odd p_2614883 p_2614987 (by omega) (by omega) (by omega) (odd_range_append (cur := 2614885) (a := 50) (b := 1) (checkOddChunk_sound [5,3,17,131,3,5,1117,3,29,971,3,181,11,3,7,5,3,137,401,3,5,7,3,11,73,3,13,23,3,31,5,3,269,19,3,5,17,3,1187,13,3,53,7,3,107,5,3,79,191,3] 2614885 rfl) (checkOddChunk_sound [5] 2614985 rfl)))
    (isNextPrime_of_odd p_2614987 p_2614993 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,17] 2614989 rfl))
    rfl
private lemma big_124 : HasWitness 124 :=
  witness4_mmpp (m := 124) (p := 2198909) (q := 2198981) (r := 2199061) (s := 2199077) p_2198909
    (isNextPrime_of_odd p_2198909 p_2198981 (by omega) (by omega) (by omega) (checkOddChunk_sound [11,3,5,7,3,571,31,3,19,599,3,11,5,3,347,71,3,5,37,3,439,41,3,107,7,3,13,5,3,181,983,3,5,11,3] 2198911 rfl))
    (isNextPrime_of_odd p_2198981 p_2199061 (by omega) (by omega) (by omega) (checkOddChunk_sound [29,3,7,13,3,827,5,3,11,7,3,5,23,3,251,151,3,389,839,3,53,5,3,7,1201,3,5,701,3,13,7,3,31,349,3,23,5,3,601] 2198983 rfl))
    (isNextPrime_of_odd p_2199061 p_2199077 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,13,3,7,101,3] 2199063 rfl))
    rfl
private lemma big_125 : HasWitness 125 :=
  witness4_mmpp (m := 125) (p := 4166873) (q := 4166893) (r := 4166999) (s := 4167017) p_4166873
    (isNextPrime_of_odd p_4166873 p_4166893 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,47,1753,3,5,17,3,89] 4166875 rfl))
    (isNextPrime_of_odd p_4166893 p_4166999 (by omega) (by omega) (by omega) (odd_range_append (cur := 4166895) (a := 50) (b := 2) (checkOddChunk_sound [3,7,11,3,13,5,3,19,7,3,5,557,3,11,29,3,31,13,3,23,5,3,7,179,3,5,19,3,1607,7,3,101,331,3,1493,5,3,313,61,3,5,37,3,7,683,3,11,17,3,59] 4166895 rfl) (checkOddChunk_sound [5,3] 4166995 rfl)))
    (isNextPrime_of_odd p_4166999 p_4167017 (by omega) (by omega) (by omega) (checkOddChunk_sound [43,3,5,13,3,593,79,3] 4167001 rfl))
    rfl
private lemma big_126 : HasWitness 126 :=
  witness4_mmpp (m := 126) (p := 370247) (q := 370261) (r := 370373) (s := 370387) p_370247
    (isNextPrime_of_odd p_370247 p_370261 (by omega) (by omega) (by omega) (checkOddChunk_sound [11,3,13,5,3,37] 370249 rfl))
    (isNextPrime_of_odd p_370261 p_370373 (by omega) (by omega) (by omega) (odd_range_append (cur := 370263) (a := 50) (b := 5) (checkOddChunk_sound [3,5,479,3,11,43,3,17,7,3,379,5,3,349,19,3,5,353,3,29,367,3,7,67,3,47,5,3,547,7,3,5,107,3,13,37,3,11,199,3,59,5,3,7,179,3,5,13,3,383] 370263 rfl) (checkOddChunk_sound [7,3,19,23,3] 370363 rfl)))
    (isNextPrime_of_odd p_370373 p_370387 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,17,11,3,5] 370375 rfl))
    rfl
private lemma big_132 : HasWitness 132 :=
  witness4_mmpp (m := 132) (p := 3018733) (q := 3018803) (r := 3018881) (s := 3018919) p_3018733
    (isNextPrime_of_odd p_3018733 p_3018803 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,97,19,3,7,5,3,31,223,3,5,7,3,283,11,3,853,13,3,23,5,3,293,1583,3,5,661,3,89,37,3,1091,7,3] 3018735 rfl))
    (isNextPrime_of_odd p_3018803 p_3018881 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,17,31,3,5,821,3,13,601,3,7,11,3,1249,5,3,971,7,3,5,13,3,11,19,3,47,167,3,619,5,3,7,29,3,5,17,3] 3018805 rfl))
    (isNextPrime_of_odd p_3018881 p_3018919 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3,761,149,3,547,5,3,13,43,3,5,229,3,7,487,3,11] 3018883 rfl))
    rfl
private lemma big_133 : HasWitness 133 :=
  witness4_mmpp (m := 133) (p := 3021173) (q := 3021241) (r := 3021313) (s := 3021367) p_3021173
    (isNextPrime_of_odd p_3021173 p_3021241 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,7,1489,3,5,13,3,29,7,3,79,239,3,127,5,3,19,23,3,5,907,3,7,17,3,11,31,3,823,5,3,13] 3021175 rfl))
    (isNextPrime_of_odd p_3021241 p_3021313 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,19,3,73,131,3,17,97,3,7,5,3,61,11,3,5,7,3,113,83,3,251,587,3,11,5,3,103,47,3,5,29,3,233] 3021243 rfl))
    (isNextPrime_of_odd p_3021313 p_3021367 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,13,7,3,19,5,3,347,41,3,5,11,3,179,13,3,7,23,3,31,5,3,11,7,3,5] 3021315 rfl))
    rfl
private lemma big_135 : HasWitness 135 :=
  witness4_mmpp (m := 135) (p := 3834653) (q := 3834703) (r := 3834797) (s := 3834829) p_3834653
    (isNextPrime_of_odd p_3834653 p_3834703 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,1399,1117,3,5,101,3,739,17,3,7,761,3,47,5,3,41,7,3,5,43,3,13] 3834655 rfl))
    (isNextPrime_of_odd p_3834703 p_3834797 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,17,53,3,19,5,3,7,11,3,5,13,3,31,7,3,307,79,3,11,5,3,317,19,3,5,29,3,7,73,3,23,647,3,107,5,3,13,71,3,5,11,3,37,31,3] 3834705 rfl))
    (isNextPrime_of_odd p_3834797 p_3834829 (by omega) (by omega) (by omega) (checkOddChunk_sound [827,3,7,5,3,11,1571,3,5,7,3,167,59,3,19] 3834799 rfl))
    rfl
private lemma big_142 : HasWitness 142 :=
  witness4_mmpp (m := 142) (p := 6613619) (q := 6613631) (r := 6613753) (s := 6613781) p_6613619
    (isNextPrime_of_odd p_6613619 p_6613631 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3,5,23,3] 6613621 rfl))
    (isNextPrime_of_odd p_6613631 p_6613753 (by omega) (by omega) (by omega) (odd_range_append (cur := 6613633) (a := 50) (b := 10) (checkOddChunk_sound [13,3,67,37,3,79,5,3,7,11,3,5,613,3,263,7,3,881,41,3,11,5,3,89,61,3,5,1787,3,7,401,3,17,47,3,2087,5,3,1279,13,3,5,11,3,71,59,3,73,19,3] 6613633 rfl) (checkOddChunk_sound [7,5,3,11,1373,3,5,7,3,41] 6613733 rfl)))
    (isNextPrime_of_odd p_6613753 p_6613781 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,31,139,3,13,5,3,29,67,3,5,107,3] 6613755 rfl))
    rfl
private lemma big_143 : HasWitness 143 :=
  witness4_mmpp (m := 143) (p := 3323249) (q := 3323311) (r := 3323399) (s := 3323447) p_3323249
    (isNextPrime_of_odd p_3323249 p_3323311 (by omega) (by omega) (by omega) (checkOddChunk_sound [1721,3,5,7,3,509,359,3,67,283,3,271,5,3,17,13,3,5,11,3,383,23,3,71,7,3,37,5,3,11] 3323251 rfl))
    (isNextPrime_of_odd p_3323311 p_3323399 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,97,3,503,47,3,7,1823,3,13,5,3,23,7,3,5,17,3,139,11,3,1597,13,3,541,5,3,7,29,3,5,37,3,17,7,3,281,563,3,677,5,3] 3323313 rfl))
    (isNextPrime_of_odd p_3323399 p_3323447 (by omega) (by omega) (by omega) (checkOddChunk_sound [67,3,5,163,3,7,863,3,31,11,3,19,5,3,29,23,3,5,13,3,11,113,3] 3323401 rfl))
    rfl
private lemma big_146 : HasWitness 146 :=
  witness4_mmpp (m := 146) (p := 10343759) (q := 10343761) (r := 10343903) (s := 10343909) p_10343759
    (isNextPrime_twin p_10343759 p_10343761 (by omega) rfl)
    (isNextPrime_of_odd p_10343761 p_10343903 (by omega) (by omega) (by omega) (odd_range_append (cur := 10343763) (a := 50) (b := 20) (checkOddChunk_sound [3,5,7,3,19,11,3,71,43,3,739,5,3,97,1619,3,5,107,3,13,17,3,29,7,3,23,5,3,769,59,3,5,13,3,37,2963,3,7,11,3,173,5,3,41,7,3,5,269,3,11] 10343763 rfl) (checkOddChunk_sound [31,3,359,1019,3,179,5,3,7,73,3,5,607,3,131,7,3,491,389,3] 10343863 rfl)))
    (isNextPrime_of_odd p_10343903 p_10343909 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 10343905 rfl))
    rfl
private lemma big_148 : HasWitness 148 :=
  witness4_mmpp (m := 148) (p := 10270441) (q := 10270451) (r := 10270591) (s := 10270597) p_10270441
    (isNextPrime_of_odd p_10270441 p_10270451 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,11,3] 10270443 rfl))
    (isNextPrime_of_odd p_10270451 p_10270591 (by omega) (by omega) (by omega) (odd_range_append (cur := 10270453) (a := 50) (b := 19) (checkOddChunk_sound [1163,3,97,41,3,7,5,3,11,1213,3,5,7,3,13,179,3,47,23,3,1889,5,3,17,1019,3,5,13,3,89,11,3,31,7,3,557,5,3,293,131,3,5,1193,3,41,59,3,7,2339,3] 10270453 rfl) (checkOddChunk_sound [29,5,3,13,7,3,5,17,3,37,887,3,571,11,3,19,5,3,7] 10270553 rfl)))
    (isNextPrime_of_odd p_10270591 p_10270597 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 10270593 rfl))
    rfl
private lemma big_155 : HasWitness 155 :=
  witness4_mmpp (m := 155) (p := 1671757) (q := 1671781) (r := 1671907) (s := 1671941) p_1671757
    (isNextPrime_of_odd p_1671757 p_1671781 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,17,3,397,11,3,73,5,3,53] 1671759 rfl))
    (isNextPrime_of_odd p_1671781 p_1671907 (by omega) (by omega) (by omega) (odd_range_append (cur := 1671783) (a := 50) (b := 12) (checkOddChunk_sound [3,5,13,3,11,103,3,17,31,3,7,5,3,599,137,3,5,7,3,29,191,3,61,19,3,1289,5,3,13,1223,3,5,23,3,67,101,3,11,7,3,359,5,3,83,487,3,5,79,3,331] 1671783 rfl) (checkOddChunk_sound [43,3,7,521,3,23,5,3,17,7,3,5] 1671883 rfl)))
    (isNextPrime_of_odd p_1671907 p_1671941 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,251,1009,3,13,37,3,11,5,3,7,47,3,5,29,3] 1671909 rfl))
    rfl
private lemma big_158 : HasWitness 158 :=
  witness4_mmpp (m := 158) (p := 22468093) (q := 22468141) (r := 22468267) (s := 22468283) p_22468093
    (isNextPrime_of_odd p_22468093 p_22468141 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,353,139,3,7,5,3,2411,103,3,5,7,3,13,41,3,11,113,3,2063,5,3,37] 22468095 rfl))
    (isNextPrime_of_odd p_22468141 p_22468267 (by omega) (by omega) (by omega) (odd_range_append (cur := 22468143) (a := 50) (b := 12) (checkOddChunk_sound [3,5,13,3,239,79,3,101,7,3,71,5,3,17,11,3,5,593,3,107,83,3,7,241,3,11,5,3,13,7,3,5,97,3,31,37,3,23,283,3,1709,5,3,7,43,3,5,11,3,19] 22468143 rfl) (checkOddChunk_sound [7,3,1997,67,3,4261,5,3,11,1249,3,5] 22468243 rfl)))
    (isNextPrime_of_odd p_22468267 p_22468283 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,31,3,13,19,3] 22468269 rfl))
    rfl
private lemma big_164 : HasWitness 164 :=
  witness4_mmpp (m := 164) (p := 11113919) (q := 11113933) (r := 11114087) (s := 11114093) p_11113919
    (isNextPrime_of_odd p_11113919 p_11113933 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3,5,11,3,29] 11113921 rfl))
    (isNextPrime_of_odd p_11113933 p_11114087 (by omega) (by omega) (by omega) (odd_range_append (cur := 11113935) (a := 50) (b := 26) (checkOddChunk_sound [3,17,101,3,181,5,3,7,199,3,5,79,3,1171,7,3,109,97,3,13,5,3,421,271,3,5,331,3,7,11,3,1453,13,3,211,5,3,103,2693,3,5,61,3,617,37,3,31,251,3,7] 11113935 rfl) (checkOddChunk_sound [5,3,17,2027,3,5,7,3,13,89,3,229,11,3,347,5,3,19,277,3,5,13,3,11,23,3] 11114035 rfl)))
    (isNextPrime_of_odd p_11114087 p_11114093 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3] 11114089 rfl))
    rfl
private lemma big_166 : HasWitness 166 :=
  witness4_mmpp (m := 166) (p := 22539707) (q := 22539761) (r := 22539899) (s := 22539901) p_22539707
    (isNextPrime_of_odd p_22539707 p_22539761 (by omega) (by omega) (by omega) (checkOddChunk_sound [41,3,7,5,3,19,233,3,5,7,3,71,1123,3,11,17,3,47,5,3,181,13,3,5,19,3] 22539709 rfl))
    (isNextPrime_of_odd p_22539761 p_22539899 (by omega) (by omega) (by omega) (odd_range_append (cur := 22539763) (a := 50) (b := 18) (checkOddChunk_sound [751,3,277,7,3,17,5,3,269,11,3,5,53,3,41,23,3,7,103,3,11,5,3,401,7,3,5,1279,3,31,139,3,389,13,3,19,5,3,7,17,3,5,11,3,239,7,3,907,179,3] 22539763 rfl) (checkOddChunk_sound [1049,5,3,11,19,3,5,1259,3,7,31,3,2053,263,3,53,5,3] 22539863 rfl)))
    (isNextPrime_twin p_22539899 p_22539901 (by omega) rfl)
    rfl
private lemma big_172 : HasWitness 172 :=
  witness4_mmpp (m := 172) (p := 49938563) (q := 49938583) (r := 49938739) (s := 49938751) p_49938563
    (isNextPrime_of_odd p_49938563 p_49938583 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,151,17,3,5,13,3,7] 49938565 rfl))
    (isNextPrime_of_odd p_49938583 p_49938739 (by omega) (by omega) (by omega) (odd_range_append (cur := 49938585) (a := 50) (b := 27) (checkOddChunk_sound [3,2593,23,3,19,5,3,421,1993,3,5,97,3,3251,31,3,1433,673,3,7,5,3,13,19,3,5,7,3,37,73,3,11,3889,3,389,5,3,1319,6733,3,5,29,3,5113,17,3,109,7,3,5209] 49938585 rfl) (checkOddChunk_sound [5,3,1709,11,3,5,41,3,89,263,3,7,251,3,11,5,3,107,7,3,5,23,3,1097,13,3,31] 49938685 rfl)))
    (isNextPrime_of_odd p_49938739 p_49938751 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,101,5,3,7] 49938741 rfl))
    rfl
private lemma big_175 : HasWitness 175 :=
  witness4_mmpp (m := 175) (p := 4652317) (q := 4652353) (r := 4652507) (s := 4652513) p_4652317
    (isNextPrime_of_odd p_4652317 p_4652353 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,19,13,3,59,11,3,7,5,3,17,601,3,5,7,3,11] 4652319 rfl))
    (isNextPrime_of_odd p_4652353 p_4652507 (by omega) (by omega) (by omega) (odd_range_append (cur := 4652355) (a := 50) (b := 26) (checkOddChunk_sound [3,1237,19,3,73,5,3,1511,23,3,5,1097,3,157,29,3,31,7,3,41,5,3,83,13,3,5,17,3,97,67,3,7,823,3,1567,5,3,373,7,3,5,1583,3,17,397,3,109,31,3,13] 4652355 rfl) (checkOddChunk_sound [5,3,7,11,3,5,107,3,43,7,3,911,13,3,11,5,3,173,37,3,5,2029,3,7,691,3] 4652455 rfl)))
    (isNextPrime_of_odd p_4652507 p_4652513 (by omega) (by omega) (by omega) (checkOddChunk_sound [17,3] 4652509 rfl))
    rfl
private lemma big_182 : HasWitness 182 :=
  witness4_mmpp (m := 182) (p := 37305691) (q := 37305713) (r := 37305881) (s := 37305887) p_37305691
    (isNextPrime_of_odd p_37305691 p_37305713 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,11,3,17,229,3,113,7,3] 37305693 rfl))
    (isNextPrime_of_odd p_37305713 p_37305881 (by omega) (by omega) (by omega) (odd_range_append (cur := 37305715) (a := 50) (b := 33) (checkOddChunk_sound [5,3,11,19,3,5,269,3,37,47,3,7,499,3,71,5,3,13,7,3,5,1009,3,83,11,3,823,17,3,3259,5,3,7,439,3,5,131,3,1283,7,3,19,53,3,17,5,3,1949,43,3] 37305715 rfl) (checkOddChunk_sound [5,907,3,7,2251,3,13,11,3,983,5,3,23,281,3,5,73,3,11,13,3,2671,41,3,7,5,3,127,17,3,5,7,3] 37305815 rfl)))
    (isNextPrime_of_odd p_37305881 p_37305887 (by omega) (by omega) (by omega) (checkOddChunk_sound [4447,3] 37305883 rfl))
    rfl
private lemma big_187 : HasWitness 187 :=
  witness4_mmpp (m := 187) (p := 47973241) (q := 47973257) (r := 47973421) (s := 47973451) p_47973241
    (isNextPrime_of_odd p_47973241 p_47973257 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,7,3,43,83,3] 47973243 rfl))
    (isNextPrime_of_odd p_47973257 p_47973421 (by omega) (by omega) (by omega) (odd_range_append (cur := 47973259) (a := 50) (b := 31) (checkOddChunk_sound [3557,3,13,5,3,17,19,3,5,11,3,743,101,3,479,7,3,2081,5,3,11,1231,3,5,863,3,283,59,3,7,991,3,47,5,3,6827,7,3,5,17,3,13,11,3,19,37,3,277,5,3] 47973259 rfl) (checkOddChunk_sound [7,127,3,5,13,3,17,7,3,23,131,3,103,5,3,61,157,3,5,661,3,7,41,3,67,11,3,1543,5,3,13] 47973359 rfl)))
    (isNextPrime_of_odd p_47973421 p_47973451 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,53,3,11,3301,3,1123,17,3,7,5,3,4327] 47973423 rfl))
    rfl
private lemma big_194 : HasWitness 194 :=
  witness4_mmpp (m := 194) (p := 170434897) (q := 170434937) (r := 170435099) (s := 170435123) p_170434897
    (isNextPrime_of_odd p_170434897 p_170434937 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,269,3,109,41,3,11,5,3,163,19,3,5,13,3,31,2143,3] 170434899 rfl))
    (isNextPrime_of_odd p_170434937 p_170435099 (by omega) (by omega) (by omega) (odd_range_append (cur := 170434939) (a := 50) (b := 30) (checkOddChunk_sound [83,3,7,5,3,347,457,3,5,7,3,157,239,3,4153,1129,3,1831,5,3,11,3413,3,5,37,3,23,31,3,19,7,3,71,5,3,2531,59,3,5,541,3,1811,11,3,7,179,3,7243,5,3] 170434939 rfl) (checkOddChunk_sound [211,7,3,5,17,3,3391,277,3,13,29,3,12487,5,3,7,73,3,5,2719,3,17,7,3,509,11,3,6673,5,3] 170435039 rfl)))
    (isNextPrime_of_odd p_170435099 p_170435123 (by omega) (by omega) (by omega) (checkOddChunk_sound [43,3,5,353,3,7,47,3,29,8447,3] 170435101 rfl))
    rfl
private lemma big_196 : HasWitness 196 :=
  witness4_mmpp (m := 196) (p := 17051687) (q := 17051707) (r := 17051887) (s := 17051899) p_17051687
    (isNextPrime_of_odd p_17051687 p_17051707 (by omega) (by omega) (by omega) (checkOddChunk_sound [2437,3,43,5,3,7,67,3,5] 17051689 rfl))
    (isNextPrime_of_odd p_17051707 p_17051887 (by omega) (by omega) (by omega) (odd_range_append (cur := 17051709) (a := 50) (b := 39) (checkOddChunk_sound [3,3433,7,3,23,179,3,13,5,3,101,17,3,5,823,3,7,53,3,317,11,3,103,5,3,19,2741,3,5,31,3,11,571,3,41,43,3,7,5,3,653,349,3,5,7,3,13,2351,3,691] 17051709 rfl) (checkOddChunk_sound [23,3,113,5,3,311,613,3,5,13,3,2851,17,3,11,7,3,277,5,3,53,73,3,5,37,3,941,337,3,7,167,3,19,5,3,13,7,3,5] 17051809 rfl)))
    (isNextPrime_of_odd p_17051887 p_17051899 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,31,1093,3,2333] 17051889 rfl))
    rfl
private lemma big_202 : HasWitness 202 :=
  witness4_mmpp (m := 202) (p := 59636971) (q := 59637013) (r := 59637191) (s := 59637197) p_59636971
    (isNextPrime_of_odd p_59636971 p_59637013 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,139,3,6091,7,3,499,577,3,13,5,3,23,41,3,5,37,3,7] 59636973 rfl))
    (isNextPrime_of_odd p_59637013 p_59637191 (by omega) (by omega) (by omega) (odd_range_append (cur := 59637015) (a := 50) (b := 38) (checkOddChunk_sound [3,11,13,3,59,5,3,19,47,3,5,17,3,127,1531,3,2591,233,3,7,5,3,137,11,3,5,7,3,13,271,3,61,29,3,11,5,3,71,23,3,5,13,3,149,103,3,257,7,3,223] 59637015 rfl) (checkOddChunk_sound [5,3,797,401,3,5,11,3,73,367,3,7,17,3,19,5,3,11,7,3,5,5051,3,1433,7193,3,101,67,3,17,5,3,7,19,3,5,2789,3] 59637115 rfl)))
    (isNextPrime_of_odd p_59637191 p_59637197 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3] 59637193 rfl))
    rfl
private lemma big_206 : HasWitness 206 :=
  witness4_mmpp (m := 206) (p := 33803657) (q := 33803689) (r := 33803849) (s := 33803909) p_33803657
    (isNextPrime_of_odd p_33803657 p_33803689 (by omega) (by omega) (by omega) (checkOddChunk_sound [83,3,419,5,3,47,11,3,5,211,3,37,4259,3,313] 33803659 rfl))
    (isNextPrime_of_odd p_33803689 p_33803849 (by omega) (by omega) (by omega) (odd_range_append (cur := 33803691) (a := 50) (b := 29) (checkOddChunk_sound [3,7,5,3,61,17,3,5,7,3,67,89,3,19,43,3,3169,5,3,1303,13,3,5,11,3,181,3019,3,461,7,3,191,5,3,11,107,3,5,23,3,53,557,3,7,149,3,13,5,3,2617] 33803691 rfl) (checkOddChunk_sound [7,3,5,1559,3,1663,11,3,4133,13,3,23,5,3,7,29,3,5,139,3,19,7,3,17,3499,3,109,5,3] 33803791 rfl)))
    (isNextPrime_of_odd p_33803849 p_33803909 (by omega) (by omega) (by omega) (checkOddChunk_sound [653,3,5,31,3,7,79,3,2659,11,3,59,5,3,29,71,3,5,13,3,11,5081,3,1783,401,3,7,5,3] 33803851 rfl))
    rfl
private lemma big_208 : HasWitness 208 :=
  witness4_mmpp (m := 208) (p := 147056501) (q := 147056531) (r := 147056711) (s := 147056737) p_147056501
    (isNextPrime_of_odd p_147056501 p_147056531 (by omega) (by omega) (by omega) (checkOddChunk_sound [11,3,13,659,3,241,5,3,1291,5737,3,5,181,3] 147056503 rfl))
    (isNextPrime_of_odd p_147056531 p_147056711 (by omega) (by omega) (by omega) (odd_range_append (cur := 147056533) (a := 50) (b := 39) (checkOddChunk_sound [13,3,37,7,3,61,5,3,23,1597,3,5,673,3,19,421,3,7,11,3,281,5,3,17,7,3,5,109,3,11,29,3,1571,19,3,43,5,3,7,13,3,5,317,3,1637,7,3,41,1319,3] 147056533 rfl) (checkOddChunk_sound [251,5,3,769,23,3,5,17,3,7,31,3,11,439,3,13,5,3,5503,463,3,5,1453,3,17,79,3,23,13,3,7,5,3,821,11,3,5,7,3] 147056633 rfl)))
    (isNextPrime_of_odd p_147056711 p_147056737 (by omega) (by omega) (by omega) (checkOddChunk_sound [19,3,509,157,3,11,5,3,127,113,3,5] 147056713 rfl))
    rfl
private lemma big_209 : HasWitness 209 :=
  witness4_mmpp (m := 209) (p := 80517473) (q := 80517539) (r := 80517691) (s := 80517739) p_80517473
    (isNextPrime_of_odd p_80517473 p_80517539 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,7,11,3,5,173,3,17,7,3,19,61,3,11,5,3,31,79,3,5,3251,3,7,1789,3,1481,277,3,47,5,3] 80517475 rfl))
    (isNextPrime_of_odd p_80517539 p_80517691 (by omega) (by omega) (by omega) (odd_range_append (cur := 80517541) (a := 50) (b := 25) (checkOddChunk_sound [13,3,5,11,3,2311,83,3,139,17,3,7,5,3,11,31,3,5,7,3,227,6247,3,37,199,3,13,5,3,163,29,3,5,107,3,19,11,3,491,7,3,271,5,3,43,3407,3,5,2399,3] 80517541 rfl) (checkOddChunk_sound [23,197,3,7,19,3,53,5,3,29,7,3,5,1367,3,13,1559,3,89,11,3,317,5,3,7] 80517641 rfl)))
    (isNextPrime_of_odd p_80517691 p_80517739 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,13,3,11,7,3,383,131,3,59,5,3,67,47,3,5,41,3,7,23,3,7591] 80517693 rfl))
    rfl
private lemma big_211 : HasWitness 211 :=
  witness4_mmpp (m := 211) (p := 96733127) (q := 96733157) (r := 96733319) (s := 96733387) p_96733127
    (isNextPrime_of_odd p_96733127 p_96733157 (by omega) (by omega) (by omega) (checkOddChunk_sound [61,3,7,5,3,5059,251,3,5,7,3,131,11,3] 96733129 rfl))
    (isNextPrime_of_odd p_96733157 p_96733319 (by omega) (by omega) (by omega) (odd_range_append (cur := 96733159) (a := 50) (b := 30) (checkOddChunk_sound [1459,3,223,5,3,13,103,3,5,2543,3,7927,29,3,43,7,3,23,5,3,19,463,3,5,37,3,179,17,3,7,11,3,1613,5,3,3733,7,3,5,19,3,11,107,3,13,73,3,1301,5,3] 96733159 rfl) (checkOddChunk_sound [7,7253,3,5,6911,3,2861,7,3,733,769,3,3271,5,3,3637,2521,3,5,139,3,7,199,3,11,41,3,19,5,3] 96733259 rfl)))
    (isNextPrime_of_odd p_96733319 p_96733387 (by omega) (by omega) (by omega) (checkOddChunk_sound [53,3,5,67,3,23,149,3,193,1291,3,7,5,3,17,11,3,5,7,3,31,827,3,79,3823,3,11,5,3,47,4583,3,5] 96733321 rfl))
    rfl
private lemma big_212 : HasWitness 212 :=
  witness4_mmpp (m := 212) (p := 168123061) (q := 168123097) (r := 168123283) (s := 168123299) p_168123061
    (isNextPrime_of_odd p_168123061 p_168123097 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,7,3,7643,7349,3,19,37,3,41,5,3,47,2731,3,5] 168123063 rfl))
    (isNextPrime_of_odd p_168123097 p_168123283 (by omega) (by omega) (by omega) (odd_range_append (cur := 168123099) (a := 50) (b := 42) (checkOddChunk_sound [3,71,7673,3,149,7,3,997,5,3,1187,29,3,5,599,3,11,10039,3,7,79,3,281,5,3,17,7,3,5,3347,3,73,13,3,67,23,3,131,5,3,7,1423,3,5,431,3,19,7,3,11] 168123099 rfl) (checkOddChunk_sound [31,3,5507,5,3,509,277,3,5,17,3,7,83,3,37,19,3,4339,5,3,739,11,3,5,41,3,17,163,3,587,61,3,7,5,3,467,1279,3,5,7,3,643] 168123199 rfl)))
    (isNextPrime_of_odd p_168123283 p_168123299 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,101,1409,3,13,5,3] 168123285 rfl))
    rfl
private lemma big_213 : HasWitness 213 :=
  witness4_mmpp (m := 213) (p := 74086009) (q := 74086037) (r := 74086211) (s := 74086261) p_74086009
    (isNextPrime_of_odd p_74086009 p_74086037 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,23,5,3,7,73,3,5,139,3,499,7,3] 74086011 rfl))
    (isNextPrime_of_odd p_74086037 p_74086211 (by omega) (by omega) (by omega) (odd_range_append (cur := 74086039) (a := 50) (b := 36) (checkOddChunk_sound [29,3,167,5,3,83,13,3,5,41,3,7,31,3,11,349,3,19,5,3,439,7247,3,5,1201,3,1933,2803,3,29,37,3,7,5,3,211,11,3,5,7,3,67,59,3,1657,13,3,11,5,3] 74086039 rfl) (checkOddChunk_sound [41,677,3,5,47,3,23,17,3,71,7,3,541,5,3,991,607,3,5,11,3,13,3209,3,7,3547,3,1567,5,3,11,7,3,5,13,3] 74086139 rfl)))
    (isNextPrime_of_odd p_74086211 p_74086261 (by omega) (by omega) (by omega) (checkOddChunk_sound [29,3,227,821,3,577,5,3,7,1483,3,5,7879,3,47,7,3,37,31,3,619,5,3,13] 74086213 rfl))
    rfl
private lemma big_214 : HasWitness 214 :=
  witness4_mmpp (m := 214) (p := 163709971) (q := 163710121) (r := 163710257) (s := 163710263) p_163709971
    (isNextPrime_of_odd p_163709971 p_163710121 (by omega) (by omega) (by omega) (odd_range_append (cur := 163709973) (a := 50) (b := 24) (checkOddChunk_sound [3,5,31,3,239,17,3,7,547,3,113,5,3,179,7,3,5,41,3,67,1459,3,17,11,3,19,5,3,7,61,3,5,2927,3,11,7,3,211,809,3,13,5,3,3779,19,3,5,23,3,7] 163709973 rfl) (checkOddChunk_sound [43,3,3863,13,3,4231,5,3,37,829,3,5,5519,3,31,359,3,11,677,3,7,5,3,17] 163710073 rfl)))
    (isNextPrime_of_odd p_163710121 p_163710257 (by omega) (by omega) (by omega) (odd_range_append (cur := 163710123) (a := 50) (b := 17) (checkOddChunk_sound [3,5,7,3,13,29,3,19,857,3,7669,5,3,2357,11,3,5,13,3,2111,31,3,71,7,3,11,5,3,509,5683,3,5,17,3,29,101,3,7,79,3,1021,5,3,13,7,3,5,11,3,17] 163710123 rfl) (checkOddChunk_sound [1303,3,233,1907,3,3329,5,3,7,4909,3,5,7607,3,19,7,3] 163710223 rfl)))
    (isNextPrime_of_odd p_163710257 p_163710263 (by omega) (by omega) (by omega) (checkOddChunk_sound [47,3] 163710259 rfl))
    rfl
private lemma big_215 : HasWitness 215 :=
  witness4_mmpp (m := 215) (p := 195208219) (q := 195208231) (r := 195208439) (s := 195208441) p_195208219
    (isNextPrime_of_odd p_195208219 p_195208231 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,5,3,17] 195208221 rfl))
    (isNextPrime_of_odd p_195208231 p_195208439 (by omega) (by omega) (by omega) (odd_range_append (cur := 195208233) (a := 100) (b := 3) (odd_range_append (cur := 195208233) (a := 50) (b := 50) (checkOddChunk_sound [3,5,7,3,12527,331,3,13,47,3,3677,5,3,1913,19,3,5,787,3,31,13,3,11,7,3,317,5,3,79,23,3,5,17,3,499,191,3,7,29,3,241,5,3,67,7,3,5,149,3,17] 195208233 rfl) (checkOddChunk_sound [31,3,19,41,3,11,5,3,7,13,3,5,61,3,673,7,3,29,389,3,6967,5,3,3709,53,3,5,11,3,7,443,3,313,17,3,13,5,3,11,37,3,5,89,3,41,137,3,109,13,3] 195208333 rfl)) (checkOddChunk_sound [7,5,3] 195208433 rfl)))
    (isNextPrime_twin p_195208439 p_195208441 (by omega) rfl)
    rfl
private lemma big_220 : HasWitness 220 :=
  witness4_mmpp (m := 220) (p := 162551069) (q := 162551173) (r := 162551329) (s := 162551353) p_162551069
    (isNextPrime_of_odd p_162551069 p_162551173 (by omega) (by omega) (by omega) (odd_range_append (cur := 162551071) (a := 50) (b := 1) (checkOddChunk_sound [73,3,5,13,3,7,107,3,8369,3229,3,17,5,3,19,37,3,5,5519,3,79,89,3,101,29,3,7,5,3,13,1601,3,5,7,3,2011,23,3,11,829,3,61,5,3,53,17,3,5,223,3] 162551071 rfl) (checkOddChunk_sound [4157] 162551171 rfl)))
    (isNextPrime_of_odd p_162551173 p_162551329 (by omega) (by omega) (by omega) (odd_range_append (cur := 162551175) (a := 50) (b := 27) (checkOddChunk_sound [3,29,7,3,41,5,3,23,11,3,5,31,3,103,6131,3,7,1399,3,11,5,3,131,7,3,5,1229,3,433,13,3,127,47,3,5237,5,3,7,19,3,5,11,3,163,7,3,83,79,3,367] 162551175 rfl) (checkOddChunk_sound [5,3,11,23,3,5,167,3,7,29,3,17,229,3,311,5,3,43,13,3,5,9319,3,31,11,3,19] 162551275 rfl)))
    (isNextPrime_of_odd p_162551329 p_162551353 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,5,3,97,1187,3,5,7,3,29] 162551331 rfl))
    rfl
private lemma big_221 : HasWitness 221 :=
  witness4_mmpp (m := 221) (p := 108957943) (q := 108957967) (r := 108958169) (s := 108958183) p_108957943
    (isNextPrime_of_odd p_108957943 p_108957967 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,71,3,13,5,3,11,7,3,5] 108957945 rfl))
    (isNextPrime_of_odd p_108957967 p_108958169 (by omega) (by omega) (by omega) (odd_range_append (cur := 108957969) (a := 50) (b := 50) (checkOddChunk_sound [3,229,1877,3,257,13,3,53,5,3,7,2011,3,5,4259,3,43,7,3,37,409,3,67,5,3,3373,3769,3,5,19,3,7,41,3,1171,353,3,2039,5,3,17,191,3,5,13,3,23,97,3,509] 108957969 rfl) (checkOddChunk_sound [11,3,7,5,3,47,37,3,5,7,3,11,101,3,1663,2333,3,19,5,3,13,10099,3,5,17,3,73,857,3,151,7,3,29,5,3,61,19,3,5,67,3,17,23,3,7,523,3,1303,5,3] 108958069 rfl)))
    (isNextPrime_of_odd p_108958169 p_108958183 (by omega) (by omega) (by omega) (checkOddChunk_sound [7,3,5,2203,3,269] 108958171 rfl))
    rfl
private lemma big_224 : HasWitness 224 :=
  witness4_mmpp (m := 224) (p := 125628583) (q := 125628619) (r := 125628803) (s := 125628847) p_125628583
    (isNextPrime_of_odd p_125628583 p_125628619 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,17,3,107,5,3,23,7,3,5,13,3,223,11,3,139] 125628585 rfl))
    (isNextPrime_of_odd p_125628619 p_125628803 (by omega) (by omega) (by omega) (odd_range_append (cur := 125628621) (a := 50) (b := 41) (checkOddChunk_sound [3,17,5,3,7,5233,3,5,281,3,59,7,3,31,269,3,37,5,3,13,181,3,5,29,3,7,197,3,97,11,3,3761,5,3,7741,17,3,5,47,3,11,19,3,61,31,3,7,5,3,797] 125628621 rfl) (checkOddChunk_sound [241,3,5,7,3,157,331,3,13,499,3,827,5,3,71,89,3,5,43,3,311,13,3,11,7,3,4493,5,3,19,127,3,5,1481,3,47,17,3,7,1427,3] 125628721 rfl)))
    (isNextPrime_of_odd p_125628803 p_125628847 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,5647,7,3,5,19,3,7213,179,3,17,23,3,11,5,3,7,13,3,5] 125628805 rfl))
    rfl
private lemma big_226 : HasWitness 226 :=
  witness4_mmpp (m := 226) (p := 273469699) (q := 273469741) (r := 273469943) (s := 273469949) p_273469699
    (isNextPrime_of_odd p_273469699 p_273469741 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,13,5,3,1487,5101,3,5,19,3,7,43,3,577,13,3,557,5,3,29] 273469701 rfl))
    (isNextPrime_of_odd p_273469741 p_273469943 (by omega) (by omega) (by omega) (odd_range_append (cur := 273469743) (a := 50) (b := 50) (checkOddChunk_sound [3,5,23,3,2551,73,3,11,7027,3,7,5,3,17,53,3,5,7,3,13,9511,3,9067,191,3,19,5,3,373,11,3,5,13,3,83,67,3,31,7,3,11,5,3,47,19,3,5,17,3,103] 273469743 rfl) (checkOddChunk_sound [659,3,7,37,3,1697,5,3,13,7,3,5,11,3,17,15083,3,41,31,3,331,5,3,7,751,3,5,59,3,523,7,3,19,151,3,29,5,3,71,509,3,5,3803,3,7,11,3,13,17,3] 273469843 rfl)))
    (isNextPrime_of_odd p_273469943 p_273469949 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3] 273469945 rfl))
    rfl
private lemma big_239 : HasWitness 239 :=
  witness4_mmpp (m := 239) (p := 112098787) (q := 112098817) (r := 112099021) (s := 112099061) p_112098787
    (isNextPrime_of_odd p_112098787 p_112098817 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,89,3,41,17,3,19,5,3,149,11,3,5] 112098789 rfl))
    (isNextPrime_of_odd p_112098817 p_112099021 (by omega) (by omega) (by omega) (odd_range_append (cur := 112098819) (a := 100) (b := 1) (odd_range_append (cur := 112098819) (a := 50) (b := 50) (checkOddChunk_sound [3,31,9227,3,359,1109,3,7,5,3,67,19,3,5,7,3,907,277,3,13,251,3,37,5,3,53,107,3,5,11,3,521,13,3,83,7,3,43,5,3,11,17,3,5,61,3,181,139,3,7] 112098819 rfl) (checkOddChunk_sound [1493,3,97,5,3,179,7,3,5,37,3,23,11,3,991,29,3,2687,5,3,7,13,3,5,4057,3,89,7,3,2833,43,3,173,5,3,71,101,3,5,59,3,7,17,3,29,11,3,13,5,3] 112098919 rfl)) (checkOddChunk_sound [73] 112099019 rfl)))
    (isNextPrime_of_odd p_112099021 p_112099061 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,6451,3,11,23,3,17,13,3,7,5,3,281,113,3,5,7,3] 112099023 rfl))
    rfl
private lemma big_244 : HasWitness 244 :=
  witness4_mmpp (m := 244) (p := 879353201) (q := 879353243) (r := 879353381) (s := 879353551) p_879353201
    (isNextPrime_of_odd p_879353201 p_879353243 (by omega) (by omega) (by omega) (checkOddChunk_sound [17,3,127,7,3,463,5,3,2269,47,3,5,23,3,19,11,3,7,22193,3] 879353203 rfl))
    (isNextPrime_of_odd p_879353243 p_879353381 (by omega) (by omega) (by omega) (odd_range_append (cur := 879353245) (a := 50) (b := 18) (checkOddChunk_sound [5,3,109,7,3,5,619,3,211,53,3,13,19,3,23,5,3,7,41,3,5,59,3,173,7,3,643,11,3,1031,5,3,337,43,3,5,2393,3,7,20249,3,701,241,3,103,5,3,17,29,3] 879353245 rfl) (checkOddChunk_sound [5,31,3,131,431,3,20549,37,3,7,5,3,53,13,3,5,7,3] 879353345 rfl)))
    (isNextPrime_of_odd p_879353381 p_879353551 (by omega) (by omega) (by omega) (odd_range_append (cur := 879353383) (a := 50) (b := 34) (checkOddChunk_sound [19,3,11,71,3,10939,5,3,29,73,3,5,17,3,23,2039,3,233,7,3,13,5,3,13933,11,3,5,439,3,17,3191,3,7,13,3,11,5,3,19,7,3,5,109,3,31,15761,3,3821,449,3] 879353383 rfl) (checkOddChunk_sound [43,5,3,7,61,3,5,11,3,13,7,3,37,17,3,257,5,3,11,1307,3,5,13,3,7,31,3,271,103,3,17,5,3,23] 879353483 rfl)))
    rfl
private lemma big_245 : HasWitness 245 :=
  witness4_mmpp (m := 245) (p := 414970321) (q := 414970327) (r := 414970537) (s := 414970601) p_414970321
    (isNextPrime_of_odd p_414970321 p_414970327 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 414970323 rfl))
    (isNextPrime_of_odd p_414970327 p_414970537 (by omega) (by omega) (by omega) (odd_range_append (cur := 414970329) (a := 100) (b := 4) (odd_range_append (cur := 414970329) (a := 50) (b := 50) (checkOddChunk_sound [3,79,293,3,53,7,3,997,5,3,991,5081,3,5,17,3,13,71,3,7,11,3,61,5,3,47,7,3,5,13,3,11,19,3,137,653,3,131,5,3,7,1999,3,5,103,3,89,7,3,1019] 414970329 rfl) (checkOddChunk_sound [37,3,31,5,3,13,15809,3,5,257,3,7,163,3,11,17,3,67,5,3,19,41,3,5,419,3,3217,29,3,3643,79,3,7,5,3,151,11,3,5,7,3,43,149,3,13,101,3,11,5,3] 414970429 rfl)) (checkOddChunk_sound [9767,23,3,5] 414970529 rfl)))
    (isNextPrime_of_odd p_414970537 p_414970601 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,29,13,3,13649,7,3,41,5,3,97,17,3,5,11,3,1471,1979,3,7,4201,3,19,5,3,11,7,3,5,43,3] 414970539 rfl))
    rfl
private lemma big_247 : HasWitness 247 :=
  witness4_mmpp (m := 247) (p := 476793041) (q := 476793047) (r := 476793281) (s := 476793301) p_476793041
    (isNextPrime_of_odd p_476793041 p_476793047 (by omega) (by omega) (by omega) (checkOddChunk_sound [317,3] 476793043 rfl))
    (isNextPrime_of_odd p_476793047 p_476793281 (by omega) (by omega) (by omega) (odd_range_append (cur := 476793049) (a := 100) (b := 16) (odd_range_append (cur := 476793049) (a := 50) (b := 50) (checkOddChunk_sound [19,3,11,5,3,23,2593,3,5,17,3,439,43,3,103,7,3,13,5,3,29,3823,3,5,11,3,17,2803,3,7,13,3,31,5,3,11,7,3,5,457,3,3109,601,3,37,3301,3,157,5,3] 476793049 rfl) (checkOddChunk_sound [7,23,3,5,1019,3,13,7,3,311,17,3,2267,5,3,127,661,3,5,13,3,7,739,3,23,6863,3,17,5,3,3449,37,3,5,113,3,151,41,3,8419,11,3,7,5,3,13,1061,3,5,7] 476793149 rfl)) (checkOddChunk_sound [3,11,331,3,4561,233,3,29,5,3,7643,17,3,5,19,3] 476793249 rfl)))
    (isNextPrime_of_odd p_476793281 p_476793301 (by omega) (by omega) (by omega) (checkOddChunk_sound [103,3,821,7,3,7219,5,3,31] 476793283 rfl))
    rfl
private lemma big_248 : HasWitness 248 :=
  witness4_mmpp (m := 248) (p := 551787449) (q := 551787541) (r := 551787737) (s := 551787749) p_551787449
    (isNextPrime_of_odd p_551787449 p_551787541 (by omega) (by omega) (by omega) (checkOddChunk_sound [89,3,5,13,3,2221,1823,3,7,1523,3,47,5,3,17,7,3,5,751,3,769,19,3,349,3407,3,23,5,3,7,11,3,5,61,3,397,7,3,2749,59,3,11,5,3,109] 551787451 rfl))
    (isNextPrime_of_odd p_551787541 p_551787737 (by omega) (by omega) (by omega) (odd_range_append (cur := 551787543) (a := 50) (b := 47) (checkOddChunk_sound [3,5,17,3,7,29,3,12241,10771,3,571,5,3,19,233,3,5,11,3,17,103,3,13,131,3,7,5,3,11,277,3,5,7,3,29,13,3,281,3187,3,37,5,3,89,31,3,5,229,3,23] 551787543 rfl) (checkOddChunk_sound [11,3,59,7,3,43,5,3,613,47,3,5,359,3,16763,151,3,7,67,3,17,5,3,5717,7,3,5,37,3,97,2659,3,271,11,3,499,5,3,7,19,3,5,29,3,11,7,3] 551787643 rfl)))
    (isNextPrime_of_odd p_551787737 p_551787749 (by omega) (by omega) (by omega) (checkOddChunk_sound [43,3,13,5,3] 551787739 rfl))
    rfl
private lemma big_250 : HasWitness 250 :=
  witness4_mmpp (m := 250) (p := 391995419) (q := 391995431) (r := 391995671) (s := 391995679) p_391995419
    (isNextPrime_of_odd p_391995419 p_391995431 (by omega) (by omega) (by omega) (checkOddChunk_sound [223,3,5,37,3] 391995421 rfl))
    (isNextPrime_of_odd p_391995431 p_391995671 (by omega) (by omega) (by omega) (odd_range_append (cur := 391995433) (a := 100) (b := 19) (odd_range_append (cur := 391995433) (a := 50) (b := 50) (checkOddChunk_sound [3023,3,4993,11,3,7,5,3,2027,263,3,5,7,3,11,23,3,6689,17,3,53,5,3,19,821,3,5,13,3,1009,67,3,137,7,3,17,5,3,23,2719,3,5,19,3,383,29,3,7,4091,3] 391995433 rfl) (checkOddChunk_sound [127,5,3,13,7,3,5,41,3,79,487,3,47,157,3,2179,5,3,7,11,3,5,61,3,29,7,3,59,31,3,11,5,3,9839,23,3,5,149,3,7,971,3,13,73,3,131,5,3,41,19] 391995533 rfl)) (checkOddChunk_sound [3,5,11,3,14153,13,3,23,37,3,7,5,3,11,509,3,5,7,3] 391995633 rfl)))
    (isNextPrime_of_odd p_391995671 p_391995679 (by omega) (by omega) (by omega) (checkOddChunk_sound [17,3,107] 391995673 rfl))
    rfl
private lemma big_252 : HasWitness 252 :=
  witness4_mmpp (m := 252) (p := 367876519) (q := 367876529) (r := 367876771) (s := 367876781) p_367876519
    (isNextPrime_of_odd p_367876519 p_367876529 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,7,5,3] 367876521 rfl))
    (isNextPrime_of_odd p_367876529 p_367876771 (by omega) (by omega) (by omega) (odd_range_append (cur := 367876531) (a := 100) (b := 20) (odd_range_append (cur := 367876531) (a := 50) (b := 50) (checkOddChunk_sound [11,3,5,7,3,8863,61,3,2083,17,3,11,5,3,23,13,3,5,43,3,29,2467,3,4561,7,3,17,5,3,4057,157,3,5,11,3,211,9341,3,7,2477,3,13,5,3,11,7,3,5,2837,3] 367876531 rfl) (checkOddChunk_sound [71,223,3,1459,13,3,101,5,3,7,17,3,5,53,3,47,7,3,83,6037,3,2243,5,3,149,37,3,5,29,3,7,79,3,23,67,3,709,5,3,127,73,3,5,13,3,31,41,3,19,11] 367876631 rfl)) (checkOddChunk_sound [3,7,5,3,43,59,3,5,7,3,11,17,3,103,7687,3,53,5,3,13] 367876731 rfl)))
    (isNextPrime_of_odd p_367876771 p_367876781 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,557,3] 367876773 rfl))
    rfl
private lemma big_256 : HasWitness 256 :=
  witness4_mmpp (m := 256) (p := 189695621) (q := 189695659) (r := 189695893) (s := 189695899) p_189695621
    (isNextPrime_of_odd p_189695621 p_189695659 (by omega) (by omega) (by omega) (checkOddChunk_sound [13,3,11,5813,3,37,5,3,7,29,3,5,193,3,23,7,3,1187] 189695623 rfl))
    (isNextPrime_of_odd p_189695659 p_189695893 (by omega) (by omega) (by omega) (odd_range_append (cur := 189695661) (a := 100) (b := 16) (odd_range_append (cur := 189695661) (a := 50) (b := 50) (checkOddChunk_sound [3,139,5,3,79,11,3,5,19,3,7,73,3,383,4241,3,11,5,3,29,13,3,5,17,3,173,47,3,7481,2659,3,7,5,3,131,397,3,5,7,3,17,23,3,43,283,3,13,5,3,11] 189695661 rfl) (checkOddChunk_sound [523,3,5,1163,3,547,883,3,5717,7,3,181,5,3,23,19,3,5,59,3,167,11,3,7,17,3,6043,5,3,97,7,3,5,67,3,13,43,3,1759,5009,3,17,5,3,7,31,3,5,13,3] 189695761 rfl)) (checkOddChunk_sound [109,7,3,19,11,3,29,5,3,5309,23,3,5,503,3,7] 189695861 rfl)))
    (isNextPrime_of_odd p_189695893 p_189695899 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,2791] 189695895 rfl))
    rfl
private lemma big_258 : HasWitness 258 :=
  witness4_mmpp (m := 258) (p := 239065157) (q := 239065199) (r := 239065403) (s := 239065469) p_239065157
    (isNextPrime_of_odd p_239065157 p_239065199 (by omega) (by omega) (by omega) (checkOddChunk_sound [263,3,19,5,3,7,47,3,5,13,3,127,7,3,1031,11,3,14323,5,3] 239065159 rfl))
    (isNextPrime_of_odd p_239065199 p_239065403 (by omega) (by omega) (by omega) (odd_range_append (cur := 239065201) (a := 100) (b := 1) (odd_range_append (cur := 239065201) (a := 50) (b := 50) (checkOddChunk_sound [19,3,5,5479,3,7,197,3,13291,41,3,233,5,3,13,109,3,5,17,3,29,23,3,239,12491,3,7,5,3,653,2341,3,5,7,3,17,31,3,11,2609,3,61,5,3,23,73,3,5,79,3] 239065201 rfl) (checkOddChunk_sound [41,89,3,13,7,3,67,5,3,1303,11,3,5,97,3,313,13,3,7,17,3,11,5,3,349,7,3,5,29,3,1187,1123,3,353,103,3,17,5,3,7,23,3,5,11,3,19,7,3,31,37] 239065301 rfl)) (checkOddChunk_sound [3] 239065401 rfl)))
    (isNextPrime_of_odd p_239065403 p_239065469 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,11,13,3,5,163,3,7,43,3,23,19,3,193,5,3,293,17,3,5,67,3,743,11,3,53,31,3,7,5,3] 239065405 rfl))
    rfl
private lemma big_262 : HasWitness 262 :=
  witness4_mmpp (m := 262) (p := 651174737) (q := 651174767) (r := 651174991) (s := 651175037) p_651174737
    (isNextPrime_of_odd p_651174737 p_651174767 (by omega) (by omega) (by omega) (checkOddChunk_sound [4999,3,317,5,3,17,41,3,5,43,3,1423,761,3] 651174739 rfl))
    (isNextPrime_of_odd p_651174767 p_651174991 (by omega) (by omega) (by omega) (odd_range_append (cur := 651174769) (a := 100) (b := 11) (odd_range_append (cur := 651174769) (a := 50) (b := 50) (checkOddChunk_sound [7,3,24049,5,3,1783,23,3,5,29,3,2539,283,3,7,11,3,37,5,3,31,7,3,5,17,3,11,13,3,23,109,3,41,5,3,7,1439,3,5,127,3,17,7,3,1109,19,3,1579,5,3] 651174769 rfl) (checkOddChunk_sound [2099,31,3,5,37,3,7,397,3,11,2953,3,1249,5,3,967,13,3,5,53,3,919,23209,3,59,17,3,7,5,3,43,11,3,5,7,3,173,67,3,461,587,3,11,5,3,79,29,3,5,151] 651174869 rfl)) (checkOddChunk_sound [3,179,19,3,101,7,3,4493,5,3,47] 651174969 rfl)))
    (isNextPrime_of_odd p_651174991 p_651175037 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,11,3,619,443,3,7,71,3,53,5,3,11,7,3,5,1453,3,13,1747,3] 651174993 rfl))
    rfl
private lemma big_264 : HasWitness 264 :=
  witness4_mmpp (m := 264) (p := 164710619) (q := 164710681) (r := 164710891) (s := 164710937) p_164710619
    (isNextPrime_of_odd p_164710619 p_164710681 (by omega) (by omega) (by omega) (checkOddChunk_sound [1543,3,5,1453,3,2861,29,3,7,19,3,37,5,3,151,7,3,5,31,3,601,13,3,11,3463,3,859,5,3,7] 164710621 rfl))
    (isNextPrime_of_odd p_164710681 p_164710891 (by omega) (by omega) (by omega) (odd_range_append (cur := 164710683) (a := 100) (b := 4) (odd_range_append (cur := 164710683) (a := 50) (b := 50) (checkOddChunk_sound [3,5,4967,3,29,7,3,53,71,3,73,5,3,149,11,3,5,37,3,7,67,3,241,233,3,11,5,3,17,13,3,5,379,3,23,19,3,6841,5981,3,7,5,3,43,107,3,5,7,3,31] 164710683 rfl) (checkOddChunk_sound [1021,3,89,6311,3,13,5,3,11,4391,3,5,17,3,283,79,3,41,7,3,2851,5,3,19,59,3,5,347,3,17,11,3,7,73,3,137,5,3,353,7,3,5,19,3,13,509,3,4637,881,3] 164710783 rfl)) (checkOddChunk_sound [11447,5,3,7] 164710883 rfl)))
    (isNextPrime_of_odd p_164710891 p_164710937 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,13,3,101,7,3,199,11,3,239,5,3,61,4877,3,5,83,3,7,397,3] 164710893 rfl))
    rfl
private lemma big_276 : HasWitness 276 :=
  witness4_mmpp (m := 276) (p := 843169081) (q := 843169147) (r := 843169381) (s := 843169399) p_843169081
    (isNextPrime_of_odd p_843169081 p_843169147 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,16421,3,71,13,3,149,19,3,7,5,3,101,17,3,5,7,3,23,863,3,16057,11,3,79,5,3,167,41,3,5] 843169083 rfl))
    (isNextPrime_of_odd p_843169147 p_843169381 (by omega) (by omega) (by omega) (odd_range_append (cur := 843169149) (a := 100) (b := 16) (odd_range_append (cur := 843169149) (a := 50) (b := 50) (checkOddChunk_sound [3,11,2053,3,18269,7,3,2027,5,3,199,13,3,5,59,3,4337,16103,3,7,509,3,3677,5,3,73,7,3,5,521,3,2029,17,3,11,1931,3,13,5,3,7,1459,3,5,47,3,43,7,3,17] 843169149 rfl) (checkOddChunk_sound [13,3,18461,5,3,23,11,3,5,61,3,7,1061,3,17021,31,3,11,5,3,19,79,3,5,179,3,13,173,3,1879,107,3,7,5,3,2039,263,3,5,7,3,47,557,3,2239,67,3,503,5,3] 843169249 rfl)) (checkOddChunk_sound [11,23,3,5,37,3,83,6661,3,1021,7,3,1109,5,3,13] 843169349 rfl)))
    (isNextPrime_of_odd p_843169381 p_843169399 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,41,3,109,11,3,7] 843169383 rfl))
    rfl
private lemma big_281 : HasWitness 281 :=
  witness4_mmpp (m := 281) (p := 2818577551) (q := 2818577557) (r := 2818577807) (s := 2818577863) p_2818577551
    (isNextPrime_of_odd p_2818577551 p_2818577557 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 2818577553 rfl))
    (isNextPrime_of_odd p_2818577557 p_2818577807 (by omega) (by omega) (by omega) (odd_range_append (cur := 2818577559) (a := 100) (b := 24) (odd_range_append (cur := 2818577559) (a := 50) (b := 50) (checkOddChunk_sound [3,433,79,3,13,359,3,7,5,3,89,163,3,5,7,3,19,13,3,11,29,3,4421,5,3,101,17,3,5,829,3,32237,571,3,151,7,3,11777,5,3,47,11,3,5,3019,3,61,18959,3,7] 2818577559 rfl) (checkOddChunk_sound [1201,3,11,5,3,73,7,3,5,41,3,2203,53,3,49201,389,3,199,5,3,7,13499,3,5,11,3,23,7,3,43,19597,3,13,5,3,11,1433,3,5,167,3,7,19,3,17,13,3,31,5,3] 2818577659 rfl)) (checkOddChunk_sound [41,173,3,5,277,3,547,11,3,739,733,3,7,5,3,53,97,3,5,7,3,13,23,3] 2818577759 rfl)))
    (isNextPrime_of_odd p_2818577807 p_2818577863 (by omega) (by omega) (by omega) (checkOddChunk_sound [71,3,383,5,3,19,5987,3,5,13,3,29,313,3,283,7,3,107,5,3,17,20939,3,5,19,3,11] 2818577809 rfl))
    rfl
private lemma big_283 : HasWitness 283 :=
  witness4_mmpp (m := 283) (p := 2764002149) (q := 2764002217) (r := 2764002463) (s := 2764002469) p_2764002149
    (isNextPrime_of_odd p_2764002149 p_2764002217 (by omega) (by omega) (by omega) (checkOddChunk_sound [29,3,5,7,3,23,13,3,41,269,3,83,5,3,47,19,3,5,179,3,31,2789,3,11,7,3,43,5,3,29,251,3,5] 2764002151 rfl))
    (isNextPrime_of_odd p_2764002217 p_2764002463 (by omega) (by omega) (by omega) (odd_range_append (cur := 2764002219) (a := 100) (b := 22) (odd_range_append (cur := 2764002219) (a := 50) (b := 50) (checkOddChunk_sound [3,26993,7603,3,7,25667,3,39791,5,3,17,7,3,5,163,3,673,23,3,19,101,3,11,5,3,7,109,3,5,28813,3,569,7,3,3673,43,3,13,5,3,23,151,3,5,11,3,7,2341,3,20143] 2764002219 rfl) (checkOddChunk_sound [13,3,59,5,3,11,41,3,5,50909,3,17,233,3,3767,983,3,7,5,3,3671,257,3,5,7,3,13,11,3,31,37,3,29,5,3,67,23,3,5,13,3,15767,14657,3,5003,7,3,41,5,3] 2764002319 rfl)) (checkOddChunk_sound [283,10909,3,5,157,3,73,7949,3,7,11,3,17,5,3,13,7,3,5,5011,3,11] 2764002419 rfl)))
    (isNextPrime_of_odd p_2764002463 p_2764002469 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,79] 2764002465 rfl))
    rfl
private lemma big_287 : HasWitness 287 :=
  witness4_mmpp (m := 287) (p := 630045121) (q := 630045137) (r := 630045389) (s := 630045443) p_630045121
    (isNextPrime_of_odd p_630045121 p_630045137 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,9739,3,1031,21701,3] 630045123 rfl))
    (isNextPrime_of_odd p_630045137 p_630045389 (by omega) (by omega) (by omega) (odd_range_append (cur := 630045139) (a := 100) (b := 25) (odd_range_append (cur := 630045139) (a := 50) (b := 50) (checkOddChunk_sound [37,3,7,5,3,19,89,3,5,7,3,139,11,3,97,13,3,113,5,3,109,229,3,5,19,3,7951,10607,3,6581,7,3,197,5,3,31,17,3,5,13669,3,13,3889,3,7,11,3,23,5,3] 630045139 rfl) (checkOddChunk_sound [157,7,3,5,13,3,11,181,3,1567,311,3,19,5,3,7,29,3,5,409,3,83,7,3,37,17971,3,47,5,3,13,19,3,5,463,3,7,17,3,11,41,3,15901,5,3,29,43,3,5,439] 630045239 rfl)) (checkOddChunk_sound [3,383,199,3,17,127,3,7,5,3,359,11,3,5,7,3,23,101,3,13,24847,3,11,5,3] 630045339 rfl)))
    (isNextPrime_of_odd p_630045389 p_630045443 (by omega) (by omega) (by omega) (checkOddChunk_sound [251,3,5,53,3,41,13,3,73,7,3,173,5,3,853,67,3,5,11,3,379,3209,3,7,139,3] 630045391 rfl))
    rfl
private lemma big_291 : HasWitness 291 :=
  witness4_mmpp (m := 291) (p := 1282463243) (q := 1282463269) (r := 1282463543) (s := 1282463551) p_1282463243
    (isNextPrime_of_odd p_1282463243 p_1282463269 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,5437,421,3,5,3083,3,43,409,3,30097] 1282463245 rfl))
    (isNextPrime_of_odd p_1282463269 p_1282463543 (by omega) (by omega) (by omega) (odd_range_append (cur := 1282463271) (a := 100) (b := 36) (odd_range_append (cur := 1282463271) (a := 50) (b := 50) (checkOddChunk_sound [3,7,5,3,23,11,3,5,7,3,47,443,3,433,13,3,11,5,3,20333,19,3,5,29,3,20231,17,3,37,7,3,25759,5,3,23173,8929,3,5,11,3,13,59,3,7,173,3,401,5,3,11] 1282463271 rfl) (checkOddChunk_sound [7,3,5,13,3,30319,31601,3,19,89,3,25889,5,3,7,37,3,5,131,3,223,7,3,23,53,3,2207,5,3,13,439,3,5,34649,3,7,641,3,2351,157,3,13249,5,3,17,83,3,5,523,3] 1282463371 rfl)) (checkOddChunk_sound [59,353,3,41,11,3,7,5,3,73,29,3,5,7,3,11,2131,3,13,23,3,227,5,3,43,31,3,5,17,3,2729,13,3,14753,7,3] 1282463471 rfl)))
    (isNextPrime_of_odd p_1282463543 p_1282463551 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,29] 1282463545 rfl))
    rfl
private lemma big_292 : HasWitness 292 :=
  witness4_mmpp (m := 292) (p := 2877207329) (q := 2877207353) (r := 2877207623) (s := 2877207643) p_2877207329
    (isNextPrime_of_odd p_2877207329 p_2877207353 (by omega) (by omega) (by omega) (checkOddChunk_sound [67,3,5,71,3,28081,53,3,7,41,3] 2877207331 rfl))
    (isNextPrime_of_odd p_2877207353 p_2877207623 (by omega) (by omega) (by omega) (odd_range_append (cur := 2877207355) (a := 100) (b := 34) (odd_range_append (cur := 2877207355) (a := 50) (b := 50) (checkOddChunk_sound [5,3,13,7,3,5,83,3,31,19,3,11,23,3,191,5,3,7,521,3,5,89,3,13421,7,3,49033,38867,3,47,5,3,547,11,3,5,2969,3,7,31,3,13,22973,3,11,5,3,17,557,3] 2877207355 rfl) (checkOddChunk_sound [5,16567,3,173,13,3,13399,113,3,7,5,3,29,311,3,5,7,3,109,433,3,12569,1697,3,101,5,3,11,59,3,5,17,3,227,193,3,10937,7,3,83,5,3,2909,13,3,5,30427,3,17,11] 2877207455 rfl)) (checkOddChunk_sound [3,7,563,3,19,5,3,8819,7,3,5,3361,3,673,31873,3,277,1409,3,13,5,3,7,19,3,5,2213,3,2999,7,3,41761,11,3] 2877207555 rfl)))
    (isNextPrime_of_odd p_2877207623 p_2877207643 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,59,5099,3,5,107,3,7] 2877207625 rfl))
    rfl
private lemma big_293 : HasWitness 293 :=
  witness4_mmpp (m := 293) (p := 2313140761) (q := 2313140827) (r := 2313141067) (s := 2313141107) p_2313140761
    (isNextPrime_of_odd p_2313140761 p_2313140827 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5,7,3,491,2543,3,79,2927,3,5651,5,3,127,13,3,5,11,3,61,37,3,19,7,3,647,5,3,11,1693,3,5] 2313140763 rfl))
    (isNextPrime_of_odd p_2313140827 p_2313141067 (by omega) (by omega) (by omega) (odd_range_append (cur := 2313140829) (a := 100) (b := 19) (odd_range_append (cur := 2313140829) (a := 50) (b := 50) (checkOddChunk_sound [3,401,29,3,7,43,3,13,5,3,113,7,3,5,31,3,47,11,3,223,13,3,107,5,3,7,167,3,5,17,3,29,7,3,67,5227,3,22447,5,3,11969,41,3,5,18287,3,7,61,3,307] 2313140829 rfl) (checkOddChunk_sound [11,3,16657,5,3,349,27367,3,5,13,3,11,269,3,53,19,3,7,5,3,283,15559,3,5,7,3,23,11213,3,163,17,3,41,5,3,13,32503,3,5,29,3,43,1321,3,11,7,3,17,5,3] 2313140929 rfl)) (checkOddChunk_sound [2521,67,3,5,419,3,9311,31,3,7,47,3,911,5,3,2087,7,3,5] 2313141029 rfl)))
    (isNextPrime_of_odd p_2313141067 p_2313141107 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,1879,19,3,13,59,3,11,5,3,7,17,3,5,43,3,197,7,3] 2313141069 rfl))
    rfl
private lemma big_294 : HasWitness 294 :=
  witness4_mmpp (m := 294) (p := 1485078961) (q := 1485078967) (r := 1485079237) (s := 1485079279) p_1485078961
    (isNextPrime_of_odd p_1485078961 p_1485078967 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,5] 1485078963 rfl))
    (isNextPrime_of_odd p_1485078967 p_1485079237 (by omega) (by omega) (by omega) (odd_range_append (cur := 1485078969) (a := 100) (b := 34) (odd_range_append (cur := 1485078969) (a := 50) (b := 50) (checkOddChunk_sound [3,853,7,3,61,17,3,2131,5,3,1153,11,3,5,293,3,7,43,3,19,29,3,11,5,3,23,97,3,5,37,3,5531,14489,3,13,401,3,7,5,3,179,79,3,5,7,3,4409,13,3,29] 1485078969 rfl) (checkOddChunk_sound [47,3,1973,5,3,11,17,3,5,31,3,199,4357,3,71,7,3,32941,5,3,113,23,3,5,181,3,19,11,3,7,5197,3,53,5,3,3109,7,3,5,59,3,18257,7027,3,23,19,3,41,5,3] 1485079069 rfl)) (checkOddChunk_sound [7,157,3,5,4001,3,197,7,3,67,11,3,13,5,3,127,1979,3,5,263,3,7,12671,3,17,13,3,73,5,3,173,787,3,5] 1485079169 rfl)))
    (isNextPrime_of_odd p_1485079237 p_1485079279 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,29,83,3,1319,23,3,7,5,3,9661,43,3,5,7,3,13,19,3,11] 1485079239 rfl))
    rfl
private lemma big_295 : HasWitness 295 :=
  witness4_mmpp (m := 295) (p := 687704573) (q := 687704663) (r := 687704909) (s := 687704917) p_687704573
    (isNextPrime_of_odd p_687704573 p_687704663 (by omega) (by omega) (by omega) (checkOddChunk_sound [5,3,29,9733,3,5,17,3,7,541,3,4933,9463,3,41,5,3,251,11,3,5,16433,3,17,23,3,53,5011,3,7,5,3,19,13,3,5,7,3,31,109,3,101,311,3] 687704575 rfl))
    (isNextPrime_of_odd p_687704663 p_687704909 (by omega) (by omega) (by omega) (odd_range_append (cur := 687704665) (a := 100) (b := 22) (odd_range_append (cur := 687704665) (a := 50) (b := 50) (checkOddChunk_sound [5,3,23,23687,3,5,11,3,37,67,3,269,7,3,13,5,3,11,8263,3,5,2389,3,647,31,3,7,13,3,17,5,3,107,7,3,5,9421,3,193,11,3,1601,73,3,19,5,3,7,23,3] 687704665 rfl) (checkOddChunk_sound [5,41,3,13,7,3,10243,113,3,443,5,3,61,17,3,5,13,3,7,1747,3,23,11,3,953,5,3,3323,1429,3,5,241,3,11,21061,3,31,53,3,7,5,3,13,863,3,5,7,3,773,139] 687704765 rfl)) (checkOddChunk_sound [3,19,29,3,127,5,3,18041,149,3,5,151,3,43,17,3,11,7,3,37,5,3] 687704865 rfl)))
    (isNextPrime_of_odd p_687704909 p_687704917 (by omega) (by omega) (by omega) (checkOddChunk_sound [61,3,5] 687704911 rfl))
    rfl
private lemma big_296 : HasWitness 296 :=
  witness4_mmpp (m := 296) (p := 2910946579) (q := 2910946607) (r := 2910946859) (s := 2910946919) p_2910946579
    (isNextPrime_of_odd p_2910946579 p_2910946607 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,47809,5,3,233,7,3,5,13,3,17,36473,3] 2910946581 rfl))
    (isNextPrime_of_odd p_2910946607 p_2910946859 (by omega) (by omega) (by omega) (odd_range_append (cur := 2910946609) (a := 100) (b := 25) (odd_range_append (cur := 2910946609) (a := 50) (b := 50) (checkOddChunk_sound [38713,3,53,5,3,7,11,3,5,239,3,23,7,3,313,21841,3,11,5,3,13,10909,3,5,61,3,7,107,3,21467,17,3,8693,5,3,71,24499,3,5,11,3,7993,4337,3,109,19,3,7,5,3] 2910946609 rfl) (checkOddChunk_sound [11,4441,3,5,7,3,281,23,3,13,3229,3,79,5,3,47,41,3,5,163,3,12763,11,3,103,7,3,89,5,3,23,17,3,5,1741,3,6547,113,3,7,67,3,16747,5,3,181,7,3,5,127] 2910946709 rfl)) (checkOddChunk_sound [3,9829,19,3,97,11,3,41,5,3,7,13,3,5,3719,3,11,7,3,431,13781,3,433,5,3] 2910946809 rfl)))
    (isNextPrime_of_odd p_2910946859 p_2910946919 (by omega) (by omega) (by omega) (checkOddChunk_sound [23,3,5,83,3,7,17,3,43,5519,3,13,5,3,19,29,3,5,59,3,61,31,3,11,13,3,7,5,3] 2910946861 rfl))
    rfl
private lemma big_297 : HasWitness 297 :=
  witness4_mmpp (m := 297) (p := 1692326833) (q := 1692326849) (r := 1692327137) (s := 1692327139) p_1692326833
    (isNextPrime_of_odd p_1692326833 p_1692326849 (by omega) (by omega) (by omega) (checkOddChunk_sound [3,719,7,3,61,5,3] 1692326835 rfl))
    (isNextPrime_of_odd p_1692326849 p_1692327137 (by omega) (by omega) (by omega) (odd_range_append (cur := 1692326851) (a := 100) (b := 43) (odd_range_append (cur := 1692326851) (a := 50) (b := 50) (checkOddChunk_sound [461,3,5,13,3,79,17,3,7,193,3,107,5,3,1607,7,3,5,137,3,14321,97,3,17,1021,3,19,5,3,7,11,3,5,953,3,31,7,3,9859,29,3,11,5,3,1973,19,3,5,41,3] 1692326851 rfl) (checkOddChunk_sound [7,73,3,5897,23,3,43,5,3,1129,3301,3,5,11,3,347,31,3,13,709,3,7,5,3,11,173,3,5,7,3,12409,13,3,19,79,3,2843,5,3,41,59,3,5,131,3,191,11,3,53,7] 1692326951 rfl)) (checkOddChunk_sound [3,37,5,3,39119,523,3,5,17,3,67,47,3,7,89,3,3271,5,3,83,7,3,5,23,3,17,29,3,31,11,3,4969,5,3,7,197,3,5,37,3,11,7,3] 1692327051 rfl)))
    (isNextPrime_twin p_1692327137 p_1692327139 (by omega) rfl)
    rfl

private def bList0 : List ℕ := [16,46,52,55,71,87,90,100,104,112,114,116,118,122,124,125,126,132]
private lemma bOk0 {m : ℕ} (h : hasNat m bList0 = true) : HasWitness m := by
  unfold bList0 at h
  simp only [hasNat, Bool.or_eq_true, Bool.or_false, Bool.false_eq_true, or_false] at h
  rcases h with h_0 | h
  · rw [← Nat.eq_of_beq_eq_true h_0]; exact big_16
  rcases h with h_1 | h
  · rw [← Nat.eq_of_beq_eq_true h_1]; exact big_46
  rcases h with h_2 | h
  · rw [← Nat.eq_of_beq_eq_true h_2]; exact big_52
  rcases h with h_3 | h
  · rw [← Nat.eq_of_beq_eq_true h_3]; exact big_55
  rcases h with h_4 | h
  · rw [← Nat.eq_of_beq_eq_true h_4]; exact big_71
  rcases h with h_5 | h
  · rw [← Nat.eq_of_beq_eq_true h_5]; exact big_87
  rcases h with h_6 | h
  · rw [← Nat.eq_of_beq_eq_true h_6]; exact big_90
  rcases h with h_7 | h
  · rw [← Nat.eq_of_beq_eq_true h_7]; exact big_100
  rcases h with h_8 | h
  · rw [← Nat.eq_of_beq_eq_true h_8]; exact big_104
  rcases h with h_9 | h
  · rw [← Nat.eq_of_beq_eq_true h_9]; exact big_112
  rcases h with h_10 | h
  · rw [← Nat.eq_of_beq_eq_true h_10]; exact big_114
  rcases h with h_11 | h
  · rw [← Nat.eq_of_beq_eq_true h_11]; exact big_116
  rcases h with h_12 | h
  · rw [← Nat.eq_of_beq_eq_true h_12]; exact big_118
  rcases h with h_13 | h
  · rw [← Nat.eq_of_beq_eq_true h_13]; exact big_122
  rcases h with h_14 | h
  · rw [← Nat.eq_of_beq_eq_true h_14]; exact big_124
  rcases h with h_15 | h
  · rw [← Nat.eq_of_beq_eq_true h_15]; exact big_125
  rcases h with h_16 | h
  · rw [← Nat.eq_of_beq_eq_true h_16]; exact big_126
  rw [← Nat.eq_of_beq_eq_true h]; exact big_132
private def bList1 : List ℕ := [133,135,142,143,146,148,155,158,164,166,172,175,182,187,194,196,202,206]
private lemma bOk1 {m : ℕ} (h : hasNat m bList1 = true) : HasWitness m := by
  unfold bList1 at h
  simp only [hasNat, Bool.or_eq_true, Bool.or_false, Bool.false_eq_true, or_false] at h
  rcases h with h_0 | h
  · rw [← Nat.eq_of_beq_eq_true h_0]; exact big_133
  rcases h with h_1 | h
  · rw [← Nat.eq_of_beq_eq_true h_1]; exact big_135
  rcases h with h_2 | h
  · rw [← Nat.eq_of_beq_eq_true h_2]; exact big_142
  rcases h with h_3 | h
  · rw [← Nat.eq_of_beq_eq_true h_3]; exact big_143
  rcases h with h_4 | h
  · rw [← Nat.eq_of_beq_eq_true h_4]; exact big_146
  rcases h with h_5 | h
  · rw [← Nat.eq_of_beq_eq_true h_5]; exact big_148
  rcases h with h_6 | h
  · rw [← Nat.eq_of_beq_eq_true h_6]; exact big_155
  rcases h with h_7 | h
  · rw [← Nat.eq_of_beq_eq_true h_7]; exact big_158
  rcases h with h_8 | h
  · rw [← Nat.eq_of_beq_eq_true h_8]; exact big_164
  rcases h with h_9 | h
  · rw [← Nat.eq_of_beq_eq_true h_9]; exact big_166
  rcases h with h_10 | h
  · rw [← Nat.eq_of_beq_eq_true h_10]; exact big_172
  rcases h with h_11 | h
  · rw [← Nat.eq_of_beq_eq_true h_11]; exact big_175
  rcases h with h_12 | h
  · rw [← Nat.eq_of_beq_eq_true h_12]; exact big_182
  rcases h with h_13 | h
  · rw [← Nat.eq_of_beq_eq_true h_13]; exact big_187
  rcases h with h_14 | h
  · rw [← Nat.eq_of_beq_eq_true h_14]; exact big_194
  rcases h with h_15 | h
  · rw [← Nat.eq_of_beq_eq_true h_15]; exact big_196
  rcases h with h_16 | h
  · rw [← Nat.eq_of_beq_eq_true h_16]; exact big_202
  rw [← Nat.eq_of_beq_eq_true h]; exact big_206
private def bList2 : List ℕ := [208,209,211,212,213,214,215,220,221,224,226,239,244,245,247,248,250,252]
private lemma bOk2 {m : ℕ} (h : hasNat m bList2 = true) : HasWitness m := by
  unfold bList2 at h
  simp only [hasNat, Bool.or_eq_true, Bool.or_false, Bool.false_eq_true, or_false] at h
  rcases h with h_0 | h
  · rw [← Nat.eq_of_beq_eq_true h_0]; exact big_208
  rcases h with h_1 | h
  · rw [← Nat.eq_of_beq_eq_true h_1]; exact big_209
  rcases h with h_2 | h
  · rw [← Nat.eq_of_beq_eq_true h_2]; exact big_211
  rcases h with h_3 | h
  · rw [← Nat.eq_of_beq_eq_true h_3]; exact big_212
  rcases h with h_4 | h
  · rw [← Nat.eq_of_beq_eq_true h_4]; exact big_213
  rcases h with h_5 | h
  · rw [← Nat.eq_of_beq_eq_true h_5]; exact big_214
  rcases h with h_6 | h
  · rw [← Nat.eq_of_beq_eq_true h_6]; exact big_215
  rcases h with h_7 | h
  · rw [← Nat.eq_of_beq_eq_true h_7]; exact big_220
  rcases h with h_8 | h
  · rw [← Nat.eq_of_beq_eq_true h_8]; exact big_221
  rcases h with h_9 | h
  · rw [← Nat.eq_of_beq_eq_true h_9]; exact big_224
  rcases h with h_10 | h
  · rw [← Nat.eq_of_beq_eq_true h_10]; exact big_226
  rcases h with h_11 | h
  · rw [← Nat.eq_of_beq_eq_true h_11]; exact big_239
  rcases h with h_12 | h
  · rw [← Nat.eq_of_beq_eq_true h_12]; exact big_244
  rcases h with h_13 | h
  · rw [← Nat.eq_of_beq_eq_true h_13]; exact big_245
  rcases h with h_14 | h
  · rw [← Nat.eq_of_beq_eq_true h_14]; exact big_247
  rcases h with h_15 | h
  · rw [← Nat.eq_of_beq_eq_true h_15]; exact big_248
  rcases h with h_16 | h
  · rw [← Nat.eq_of_beq_eq_true h_16]; exact big_250
  rw [← Nat.eq_of_beq_eq_true h]; exact big_252
private def bList3 : List ℕ := [256,258,262,264,276,281,283,287,291,292,293,294,295,296,297]
private lemma bOk3 {m : ℕ} (h : hasNat m bList3 = true) : HasWitness m := by
  unfold bList3 at h
  simp only [hasNat, Bool.or_eq_true, Bool.or_false, Bool.false_eq_true, or_false] at h
  rcases h with h_0 | h
  · rw [← Nat.eq_of_beq_eq_true h_0]; exact big_256
  rcases h with h_1 | h
  · rw [← Nat.eq_of_beq_eq_true h_1]; exact big_258
  rcases h with h_2 | h
  · rw [← Nat.eq_of_beq_eq_true h_2]; exact big_262
  rcases h with h_3 | h
  · rw [← Nat.eq_of_beq_eq_true h_3]; exact big_264
  rcases h with h_4 | h
  · rw [← Nat.eq_of_beq_eq_true h_4]; exact big_276
  rcases h with h_5 | h
  · rw [← Nat.eq_of_beq_eq_true h_5]; exact big_281
  rcases h with h_6 | h
  · rw [← Nat.eq_of_beq_eq_true h_6]; exact big_283
  rcases h with h_7 | h
  · rw [← Nat.eq_of_beq_eq_true h_7]; exact big_287
  rcases h with h_8 | h
  · rw [← Nat.eq_of_beq_eq_true h_8]; exact big_291
  rcases h with h_9 | h
  · rw [← Nat.eq_of_beq_eq_true h_9]; exact big_292
  rcases h with h_10 | h
  · rw [← Nat.eq_of_beq_eq_true h_10]; exact big_293
  rcases h with h_11 | h
  · rw [← Nat.eq_of_beq_eq_true h_11]; exact big_294
  rcases h with h_12 | h
  · rw [← Nat.eq_of_beq_eq_true h_12]; exact big_295
  rcases h with h_13 | h
  · rw [← Nat.eq_of_beq_eq_true h_13]; exact big_296
  rw [← Nat.eq_of_beq_eq_true h]; exact big_297

private def isBigM (m : ℕ) : Bool :=
  (hasNat m bList0 || (hasNat m bList1 || (hasNat m bList2 || hasNat m bList3)))

private lemma witness_of_isBigM {m : ℕ} (h : isBigM m = true) : HasWitness m := by
  unfold isBigM at h
  simp only [Bool.or_eq_true] at h
  rcases h with h0 | h
  · exact bOk0 h0
  rcases h with h1 | h
  · exact bOk1 h1
  rcases h with h2 | h
  · exact bOk2 h2
  exact bOk3 h

private def isCovered (m : ℕ) : Bool := isSmallM m || isBigM m

private lemma cov_0 : checkRangeCover isCovered 1 50 = true := rfl
private lemma cov_1 : checkRangeCover isCovered 51 50 = true := rfl
private lemma cov_2 : checkRangeCover isCovered 101 50 = true := rfl
private lemma cov_3 : checkRangeCover isCovered 151 50 = true := rfl
private lemma cov_4 : checkRangeCover isCovered 201 50 = true := rfl
private lemma cov_5 : checkRangeCover isCovered 251 51 = true := rfl

private lemma isCovered_all {m : ℕ} (hlo : 1 ≤ m) (hhi : m ≤ 301) : isCovered m = true := by
  by_cases h1 : m ≤ 50
  · exact cover_of_checkRangeCover isCovered 50 1 cov_0 m hlo (by omega)
  · by_cases h2 : m ≤ 100
    · exact cover_of_checkRangeCover isCovered 50 51 cov_1 m (by omega) (by omega)
    · by_cases h3 : m ≤ 150
      · exact cover_of_checkRangeCover isCovered 50 101 cov_2 m (by omega) (by omega)
      · by_cases h4 : m ≤ 200
        · exact cover_of_checkRangeCover isCovered 50 151 cov_3 m (by omega) (by omega)
        · by_cases h5 : m ≤ 250
          · exact cover_of_checkRangeCover isCovered 50 201 cov_4 m (by omega) (by omega)
          · exact cover_of_checkRangeCover isCovered 51 251 cov_5 m (by omega) (by omega)

private lemma main_h1 : OMA.R_oeis_a362466_R1_H1_R1.H1 := by
  intro m hlo hhi
  have hcov : isCovered m = true := isCovered_all hlo hhi
  unfold isCovered at hcov
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with hs | hb
  · exact witness_of_isSmallM hs
  · exact witness_of_isBigM hb

end OMA.A362466R1H1R1H1Proof

theorem OMA.solution : OMA.R_oeis_a362466_R1_H1_R1.H1 :=
  OMA.A362466R1H1R1H1Proof.main_h1
