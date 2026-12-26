import OMAReductions.R_oeis_a246779_R1_H2_R1_H1_R1

namespace OMA.Proof_oeis_a246779_R1_H2_R1_H1_R1_H1

open OMA.S_oeis_a246779

private def S : ℕ := 1000000000

private lemma S_pos : 0 < S := by decide

private def mulUp (a b : ℕ) : ℕ := (a * b + S - 1) / S
private def mulDn (a b : ℕ) : ℕ := (a * b) / S

private def powUp : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => S
  | _ + 1, _, 0 => S
  | f + 1, x, k =>
    let h := powUp f x (k / 2)
    let sq := mulUp h h
    if k % 2 = 0 then sq else mulUp sq x

private def powDn : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => S
  | _ + 1, _, 0 => S
  | f + 1, x, k =>
    let h := powDn f x (k / 2)
    let sq := mulDn h h
    if k % 2 = 0 then sq else mulDn sq x

private def xDn (p d : ℕ) : ℕ := (S * (p + d)) / p
private def xUp (p d : ℕ) : ℕ := (S * (p + d) + p - 1) / p

private lemma mulDn_le (a b : ℕ) :
    (mulDn a b : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hnat : mulDn a b * S ≤ a * b := Nat.div_mul_le_self (a * b) S
  have hr : ((mulDn a b * S : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hr
  rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS)]
  nlinarith

private lemma mulUp_ge (a b : ℕ) :
    ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) ≤ (mulUp a b : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hnat : a * b ≤ mulUp a b * S := by
    unfold mulUp
    have h1 : a * b + S - 1 < ((a * b + S - 1) / S + 1) * S := by
      have := Nat.lt_div_mul_add S_pos (a := a * b + S - 1)
      linarith
    have hS1 : 1 ≤ S := S_pos
    have h2 : a * b + S - 1 ≤ (a * b + S - 1) / S * S + (S - 1) := by
      have hsub : ((a * b + S - 1) / S + 1) * S = (a * b + S - 1) / S * S + S := by ring
      omega
    omega
  have hr : ((a * b : ℕ) : ℝ) ≤ ((mulUp a b * S : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hr
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
  nlinarith

private lemma powDn_le : ∀ (f x k : ℕ) (r : ℝ),
    0 ≤ r → (x : ℝ) / (S : ℝ) ≤ r → k < 2 ^ f →
    (powDn f x k : ℝ) / (S : ℝ) ≤ r ^ k
  | 0, _, k, _, _, _, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hS : (S : ℝ) ≠ 0 := by exact_mod_cast S_pos.ne'
    simp [powDn, div_self hS]
  | _ + 1, _, 0, _, _, _, _ => by
    have hS : (S : ℝ) ≠ 0 := by exact_mod_cast S_pos.ne'
    simp [powDn, div_self hS]
  | f + 1, x, k + 1, r, hr, hx, hk => by
    have hkf : (k + 1) / 2 < 2 ^ f := by
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ]; ring
      omega
    have ih := powDn_le f x ((k + 1) / 2) r hr hx hkf
    have hnonneg : 0 ≤ (powDn f x ((k + 1) / 2) : ℝ) / (S : ℝ) := by positivity
    have hsq : (mulDn (powDn f x ((k + 1) / 2)) (powDn f x ((k + 1) / 2)) : ℝ) / (S : ℝ) ≤
        r ^ (2 * ((k + 1) / 2)) := by
      calc (mulDn (powDn f x ((k + 1) / 2)) (powDn f x ((k + 1) / 2)) : ℝ) / (S : ℝ)
          ≤ ((powDn f x ((k + 1) / 2) : ℝ) / (S : ℝ)) *
            ((powDn f x ((k + 1) / 2) : ℝ) / (S : ℝ)) := mulDn_le _ _
        _ ≤ r ^ ((k + 1) / 2) * r ^ ((k + 1) / 2) := mul_le_mul ih ih hnonneg (by positivity)
        _ = r ^ (2 * ((k + 1) / 2)) := by rw [← pow_add, two_mul]
    simp only [powDn]
    split_ifs with hev
    · have hkeq : 2 * ((k + 1) / 2) = k + 1 := by omega
      rwa [hkeq] at hsq
    · have hkeq : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
      calc (mulDn (mulDn (powDn f x ((k + 1) / 2)) (powDn f x ((k + 1) / 2))) x : ℝ) / (S : ℝ)
          ≤ ((mulDn (powDn f x ((k + 1) / 2)) (powDn f x ((k + 1) / 2)) : ℝ) / (S : ℝ)) *
            ((x : ℝ) / (S : ℝ)) := mulDn_le _ _
        _ ≤ r ^ (2 * ((k + 1) / 2)) * r := mul_le_mul hsq hx (by positivity) (by positivity)
        _ = r ^ (2 * ((k + 1) / 2) + 1) := by rw [pow_succ]
        _ = r ^ (k + 1) := by rw [hkeq]

private lemma powUp_ge : ∀ (f x k : ℕ) (r : ℝ),
    0 ≤ r → r ≤ (x : ℝ) / (S : ℝ) → k < 2 ^ f →
    r ^ k ≤ (powUp f x k : ℝ) / (S : ℝ)
  | 0, _, k, _, _, _, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hS : (S : ℝ) ≠ 0 := by exact_mod_cast S_pos.ne'
    simp [powUp, div_self hS]
  | _ + 1, _, 0, _, _, _, _ => by
    have hS : (S : ℝ) ≠ 0 := by exact_mod_cast S_pos.ne'
    simp [powUp, div_self hS]
  | f + 1, x, k + 1, r, hr, hx, hk => by
    have hkf : (k + 1) / 2 < 2 ^ f := by
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ]; ring
      omega
    have ih := powUp_ge f x ((k + 1) / 2) r hr hx hkf
    have hsq : r ^ (2 * ((k + 1) / 2)) ≤
        (mulUp (powUp f x ((k + 1) / 2)) (powUp f x ((k + 1) / 2)) : ℝ) / (S : ℝ) := by
      calc r ^ (2 * ((k + 1) / 2))
          = r ^ ((k + 1) / 2) * r ^ ((k + 1) / 2) := by rw [two_mul, pow_add]
        _ ≤ ((powUp f x ((k + 1) / 2) : ℝ) / (S : ℝ)) *
            ((powUp f x ((k + 1) / 2) : ℝ) / (S : ℝ)) := mul_le_mul ih ih (by positivity) (by positivity)
        _ ≤ (mulUp (powUp f x ((k + 1) / 2)) (powUp f x ((k + 1) / 2)) : ℝ) / (S : ℝ) := mulUp_ge _ _
    simp only [powUp]
    split_ifs with hev
    · have hkeq : 2 * ((k + 1) / 2) = k + 1 := by omega
      rwa [hkeq] at hsq
    · have hkeq : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
      calc r ^ (k + 1)
          = r ^ (2 * ((k + 1) / 2) + 1) := by rw [hkeq]
        _ = r ^ (2 * ((k + 1) / 2)) * r := by rw [pow_succ]
        _ ≤ ((mulUp (powUp f x ((k + 1) / 2)) (powUp f x ((k + 1) / 2)) : ℝ) / (S : ℝ)) *
            ((x : ℝ) / (S : ℝ)) := mul_le_mul hsq hx hr (by positivity)
        _ ≤ (mulUp (mulUp (powUp f x ((k + 1) / 2)) (powUp f x ((k + 1) / 2))) x : ℝ) / (S : ℝ) := mulUp_ge _ _

private lemma xDn_le {p d : ℕ} (hp : 0 < p) :
    (xDn p d : ℝ) / (S : ℝ) ≤ ((p + d : ℕ) : ℝ) / (p : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hnat : xDn p d * p ≤ S * (p + d) := Nat.div_mul_le_self (S * (p + d)) p
  have hr : ((xDn p d * p : ℕ) : ℝ) ≤ ((S * (p + d) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hr ⊢
  rw [div_le_div_iff₀ hS hpR]
  nlinarith

private lemma xUp_ge {p d : ℕ} (hp : 0 < p) :
    ((p + d : ℕ) : ℝ) / (p : ℝ) ≤ (xUp p d : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hnat : S * (p + d) ≤ xUp p d * p := by
    unfold xUp
    have h1 : S * (p + d) + p - 1 < ((S * (p + d) + p - 1) / p + 1) * p := by
      have := Nat.lt_div_mul_add hp (a := S * (p + d) + p - 1)
      linarith
    have h2 : S * (p + d) + p - 1 ≤ (S * (p + d) + p - 1) / p * p + (p - 1) := by
      have hsub : ((S * (p + d) + p - 1) / p + 1) * p = (S * (p + d) + p - 1) / p * p + p := by ring
      omega
    omega
  have hr : ((S * (p + d) : ℕ) : ℝ) ≤ ((xUp p d * p : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hr ⊢
  rw [div_le_div_iff₀ hpR hS]
  nlinarith

private lemma rpow_one_add_inv_pow {p k : ℕ} (hp : 0 < p) (hk : 0 < k) :
    ((p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))) ^ k = (p : ℝ) ^ (k + 1) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp0]
  have hexp : ((1 : ℝ) + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp [hk0]
  rw [hexp, Real.rpow_natCast]

private lemma excess_lt_of_checkDn {p k d : ℕ} (hp : 0 < p) (hk : 0 < k) (hkl : k < 1024)
    (h : Nat.blt (p * S) (powDn 10 (xDn p d) k) = true) :
    ⌊(p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))⌋ - (p : ℤ) < (d : ℤ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hnat : p * S < powDn 10 (xDn p d) k := by
    simpa [Nat.blt_eq] using h
  have hdiv : (p : ℝ) < (powDn 10 (xDn p d) k : ℝ) / (S : ℝ) := by
    rw [lt_div_iff₀ hS]
    exact_mod_cast hnat
  have hbound : (powDn 10 (xDn p d) k : ℝ) / (S : ℝ) ≤ (((p + d : ℕ) : ℝ) / (p : ℝ)) ^ k :=
    powDn_le 10 (xDn p d) k _ (by positivity) (xDn_le hp) (by simpa using hkl)
  have hlt_ratio : (p : ℝ) < (((p + d : ℕ) : ℝ) / (p : ℝ)) ^ k := lt_of_lt_of_le hdiv hbound
  rw [div_pow, lt_div_iff₀ (by positivity)] at hlt_ratio
  have hpow : (p : ℝ) ^ (k + 1) < ((p + d : ℕ) : ℝ) ^ k := by
    have heq : (p : ℝ) * (p : ℝ) ^ k = (p : ℝ) ^ (k + 1) := by rw [pow_succ']
    linarith
  have hlt_rpow : (p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)) < ((p + d : ℕ) : ℝ) := by
    by_contra hge
    push Not at hge
    have h1 := pow_le_pow_left₀ (by positivity) hge k
    rw [rpow_one_add_inv_pow hp hk] at h1
    linarith
  have hfl : ⌊(p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))⌋ < ((p + d : ℕ) : ℤ) :=
    Int.floor_lt.mpr (by exact_mod_cast hlt_rpow)
  push_cast at hfl
  omega

private lemma le_excess_of_checkUp {p k d : ℕ} (hp : 0 < p) (hk : 0 < k) (hkl : k < 1024)
    (h : Nat.ble (powUp 10 (xUp p d) k) (p * S) = true) :
    (d : ℤ) ≤ ⌊(p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))⌋ - (p : ℤ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hnat : powUp 10 (xUp p d) k ≤ p * S := by
    simpa [Nat.ble_eq] using h
  have hdiv : (powUp 10 (xUp p d) k : ℝ) / (S : ℝ) ≤ (p : ℝ) := by
    rw [div_le_iff₀ hS]
    exact_mod_cast hnat
  have hbound : (((p + d : ℕ) : ℝ) / (p : ℝ)) ^ k ≤ (powUp 10 (xUp p d) k : ℝ) / (S : ℝ) :=
    powUp_ge 10 (xUp p d) k _ (by positivity) (xUp_ge hp) (by simpa using hkl)
  have hle_ratio : (((p + d : ℕ) : ℝ) / (p : ℝ)) ^ k ≤ (p : ℝ) := le_trans hbound hdiv
  rw [div_pow, div_le_iff₀ (by positivity)] at hle_ratio
  have hpow : ((p + d : ℕ) : ℝ) ^ k ≤ (p : ℝ) ^ (k + 1) := by
    have heq : (p : ℝ) * (p : ℝ) ^ k = (p : ℝ) ^ (k + 1) := by rw [pow_succ']
    linarith
  have hle_rpow : ((p + d : ℕ) : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)) := by
    apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
    rw [rpow_one_add_inv_pow hp hk]
    exact hpow
  have hfl : ((p + d : ℕ) : ℤ) ≤ ⌊(p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))⌋ :=
    Int.le_floor.mpr (by exact_mod_cast hle_rpow)
  push_cast at hfl
  omega

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def noSmallDiv (n : ℕ) : Bool :=
  smallPrimes.all fun q => Nat.blt n (q + 1) || Nat.blt 0 (n % q)

private def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && noSmallDiv n

private lemma mem_smallPrimes_of_prime_le_44 {q : ℕ} (hq : q.Prime) (hle : q ≤ 44) :
    q ∈ smallPrimes := by
  interval_cases q
  all_goals first | decide | exact False.elim (by norm_num at hq)

private lemma smallPrimes_ge_two {q : ℕ} (hq : q ∈ smallPrimes) : 2 ≤ q := by
  have : ∀ x ∈ smallPrimes, 2 ≤ x := by decide
  exact this q hq

private lemma prime_iff_isPrimeB {n : ℕ} (hn : n ≤ 2000) : n.Prime ↔ isPrimeB n = true := by
  constructor
  · intro hp
    simp only [isPrimeB, noSmallDiv, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Nat.ble_eq, Nat.blt_eq]
    refine ⟨hp.two_le, fun q hq => ?_⟩
    by_cases hlt : q < n
    · right
      have hne : n % q ≠ 0 := by
        intro hmod
        have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hs
        · have := smallPrimes_ge_two hq; omega
        · omega
      omega
    · left; omega
  · intro hb
    simp only [isPrimeB, noSmallDiv, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Nat.ble_eq, Nat.blt_eq] at hb
    rcases hb with ⟨h2, hall⟩
    by_contra hnp
    have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hq_ne : n.minFac ≠ n := fun heq => hnp (heq ▸ hq_prime)
    have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hq_dvd) hq_ne
    have hq_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hq_le : n.minFac ≤ 44 := by nlinarith
    have hq_mem : n.minFac ∈ smallPrimes := mem_smallPrimes_of_prime_le_44 hq_prime hq_le
    rcases hall n.minFac hq_mem with h1 | h2'
    · omega
    · have hmod := Nat.mod_eq_zero_of_dvd hq_dvd; omega

private def checkComp : ℕ → ℕ → Bool
  | _, 0 => true
  | a, n + 1 => !isPrimeB a && checkComp (a + 1) n

private lemma count_eq_of_checkComp : ∀ (n cur : ℕ),
    cur + n ≤ 2000 → checkComp cur n = true →
    Nat.count Nat.Prime (cur + n) = Nat.count Nat.Prime cur
  | 0, _, _, _ => by simp
  | n + 1, cur, hle, h => by
    simp only [checkComp, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnp : ¬ cur.Prime := by
      rw [prime_iff_isPrimeB (by omega)]
      simp [h.1]
    have hstep : Nat.count Nat.Prime (cur + 1) = Nat.count Nat.Prime cur := by
      rw [Nat.count_succ, if_neg hnp]
      omega
    have ih := count_eq_of_checkComp n (cur + 1) (by omega) h.2
    have heq : cur + (n + 1) = (cur + 1) + n := by omega
    rw [heq, ih, hstep]

private def checkTable : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: rest, cur =>
    Nat.ble cur p && checkComp cur (p - cur) && isPrimeB p && checkTable rest (p + 1)

private def endCur : List ℕ → ℕ → ℕ
  | [], cur => cur
  | p :: rest, _ => endCur rest (p + 1)

private lemma count_endCur_of_checkTable : ∀ (ps : List ℕ) (cur : ℕ),
    (∀ p ∈ ps, p ≤ 2000) → checkTable ps cur = true →
    Nat.count Nat.Prime (endCur ps cur) = Nat.count Nat.Prime cur + ps.length
  | [], _, _, _ => by simp [endCur]
  | p :: rest, cur, hbound, h => by
    simp only [checkTable, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hcur, hcomp⟩, hpB⟩, hrest⟩
    have hp_le : p ≤ 2000 := hbound p (by simp)
    have hp_prime : p.Prime := (prime_iff_isPrimeB hp_le).mpr hpB
    have hcnt_p : Nat.count Nat.Prime p = Nat.count Nat.Prime cur := by
      have := count_eq_of_checkComp (p - cur) cur (by omega) hcomp
      have heq : cur + (p - cur) = p := by omega
      rwa [heq] at this
    have hcnt_p1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime cur + 1 := by
      rw [Nat.count_succ, if_pos hp_prime, hcnt_p]
    have hb' : ∀ q ∈ rest, q ≤ 2000 := fun q hq => hbound q (by simp [hq])
    have ih := count_endCur_of_checkTable rest (p + 1) hb' hrest
    simp only [endCur, List.length_cons]
    rw [ih, hcnt_p1]; omega

private lemma count_and_prime_of_checkTable : ∀ (ps : List ℕ) (cur : ℕ),
    (∀ p ∈ ps, p ≤ 2000) → checkTable ps cur = true →
    ∀ (i : ℕ) (hi : i < ps.length),
      Nat.count Nat.Prime (ps[i]) = Nat.count Nat.Prime cur + i ∧ (ps[i]).Prime
  | [], _, _, _, _, hi => by simp at hi
  | p :: rest, cur, hbound, h, i, hi => by
    simp only [checkTable, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hcur, hcomp⟩, hpB⟩, hrest⟩
    have hp_le : p ≤ 2000 := hbound p (by simp)
    have hp_prime : p.Prime := (prime_iff_isPrimeB hp_le).mpr hpB
    have hcnt_p : Nat.count Nat.Prime p = Nat.count Nat.Prime cur := by
      have := count_eq_of_checkComp (p - cur) cur (by omega) hcomp
      have heq : cur + (p - cur) = p := by omega
      rwa [heq] at this
    have hcnt_p1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime cur + 1 := by
      rw [Nat.count_succ, if_pos hp_prime, hcnt_p]
    cases i with
    | zero =>
      simpa using ⟨hcnt_p, hp_prime⟩
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hb' : ∀ q ∈ rest, q ≤ 2000 := fun q hq => hbound q (by simp [hq])
      have ⟨hcj, hpj⟩ := count_and_prime_of_checkTable rest (p + 1) hb' hrest j hj
      refine ⟨?_, ?_⟩
      · change Nat.count Nat.Prime rest[j] = Nat.count Nat.Prime cur + (j + 1)
        rw [hcj, hcnt_p1]; omega
      · simpa using hpj

private lemma prime_of_chunk {ps : List ℕ} {cur base i : ℕ}
    (hb : ∀ p ∈ ps, p ≤ 2000) (hchk : checkTable ps cur = true)
    (hcnt0 : Nat.count Nat.Prime cur = base) (hi : i < ps.length) :
    prime (base + i + 1) = ps.getD i 0 := by
  have ⟨hcnt, hpr⟩ := count_and_prime_of_checkTable ps cur hb hchk i hi
  rw [hcnt0] at hcnt
  have hnth := Nat.nth_count hpr
  rw [hcnt] at hnth
  unfold prime
  have hsub : base + i + 1 - 1 = base + i := by omega
  rw [hsub, hnth, List.getD_eq_getElem _ _ hi]

private def pt0 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
  103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233
]

private def pt1 : List ℕ := [
  239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557
]

private def pt2 : List ℕ := [
  563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
  641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
  821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883
]

private def pt3 : List ℕ := [
  887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983,
  991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063,
  1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249
]

private def pt4 : List ℕ := [
  1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
  1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
  1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
  1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613
]

private def pt5 : List ℕ := [
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721,
  1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823,
  1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
  1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999
]

private lemma pt0_len : pt0.length = 51 := by rfl
private lemma pt1_len : pt1.length = 51 := by rfl
private lemma pt2_len : pt2.length = 51 := by rfl
private lemma pt3_len : pt3.length = 51 := by rfl
private lemma pt4_len : pt4.length = 51 := by rfl
private lemma pt5_len : pt5.length = 48 := by rfl

private lemma pt0_bound : ∀ p ∈ pt0, p ≤ 2000 := by decide
private lemma pt1_bound : ∀ p ∈ pt1, p ≤ 2000 := by decide
private lemma pt2_bound : ∀ p ∈ pt2, p ≤ 2000 := by decide
private lemma pt3_bound : ∀ p ∈ pt3, p ≤ 2000 := by decide
private lemma pt4_bound : ∀ p ∈ pt4, p ≤ 2000 := by decide
private lemma pt5_bound : ∀ p ∈ pt5, p ≤ 2000 := by decide

private lemma pt0_chk : checkTable pt0 0 = true := by rfl
private lemma pt1_chk : checkTable pt1 234 = true := by rfl
private lemma pt2_chk : checkTable pt2 558 = true := by rfl
private lemma pt3_chk : checkTable pt3 884 = true := by rfl
private lemma pt4_chk : checkTable pt4 1250 = true := by rfl
private lemma pt5_chk : checkTable pt5 1614 = true := by rfl

private lemma pt0_end : endCur pt0 0 = 234 := by rfl
private lemma pt1_end : endCur pt1 234 = 558 := by rfl
private lemma pt2_end : endCur pt2 558 = 884 := by rfl
private lemma pt3_end : endCur pt3 884 = 1250 := by rfl
private lemma pt4_end : endCur pt4 1250 = 1614 := by rfl

private lemma cnt_c0 : Nat.count Nat.Prime 0 = 0 := by simp
private lemma cnt_c1 : Nat.count Nat.Prime 234 = 51 := by
  have h := count_endCur_of_checkTable pt0 0 pt0_bound pt0_chk
  rw [pt0_end, cnt_c0, pt0_len] at h; omega
private lemma cnt_c2 : Nat.count Nat.Prime 558 = 102 := by
  have h := count_endCur_of_checkTable pt1 234 pt1_bound pt1_chk
  rw [pt1_end, cnt_c1, pt1_len] at h; omega
private lemma cnt_c3 : Nat.count Nat.Prime 884 = 153 := by
  have h := count_endCur_of_checkTable pt2 558 pt2_bound pt2_chk
  rw [pt2_end, cnt_c2, pt2_len] at h; omega
private lemma cnt_c4 : Nat.count Nat.Prime 1250 = 204 := by
  have h := count_endCur_of_checkTable pt3 884 pt3_bound pt3_chk
  rw [pt3_end, cnt_c3, pt3_len] at h; omega
private lemma cnt_c5 : Nat.count Nat.Prime 1614 = 255 := by
  have h := count_endCur_of_checkTable pt4 1250 pt4_bound pt4_chk
  rw [pt4_end, cnt_c4, pt4_len] at h; omega

private def getP (idx : ℕ) : ℕ :=
  if idx < 51 then pt0.getD idx 0
  else if idx < 102 then pt1.getD (idx - 51) 0
  else if idx < 153 then pt2.getD (idx - 102) 0
  else if idx < 204 then pt3.getD (idx - 153) 0
  else if idx < 255 then pt4.getD (idx - 204) 0
  else pt5.getD (idx - 255) 0

private lemma prime_eq_getP {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 303) :
    prime k = getP (k - 1) := by
  unfold getP
  split_ifs with h1 h2 h3 h4 h5
  · have := prime_of_chunk pt0_bound pt0_chk cnt_c0 (i := k - 1) (by rw [pt0_len]; omega)
    have heq : 0 + (k - 1) + 1 = k := by omega
    rwa [heq] at this
  · have := prime_of_chunk pt1_bound pt1_chk cnt_c1 (i := k - 1 - 51) (by rw [pt1_len]; omega)
    have heq : 51 + (k - 1 - 51) + 1 = k := by omega
    rwa [heq] at this
  · have := prime_of_chunk pt2_bound pt2_chk cnt_c2 (i := k - 1 - 102) (by rw [pt2_len]; omega)
    have heq : 102 + (k - 1 - 102) + 1 = k := by omega
    rwa [heq] at this
  · have := prime_of_chunk pt3_bound pt3_chk cnt_c3 (i := k - 1 - 153) (by rw [pt3_len]; omega)
    have heq : 153 + (k - 1 - 153) + 1 = k := by omega
    rwa [heq] at this
  · have := prime_of_chunk pt4_bound pt4_chk cnt_c4 (i := k - 1 - 204) (by rw [pt4_len]; omega)
    have heq : 204 + (k - 1 - 204) + 1 = k := by omega
    rwa [heq] at this
  · have := prime_of_chunk pt5_bound pt5_chk cnt_c5 (i := k - 1 - 255) (by rw [pt5_len]; omega)
    have heq : 255 + (k - 1 - 255) + 1 = k := by omega
    rwa [heq] at this

private lemma getP_pos {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 303) : 0 < getP (k - 1) := by
  rw [← prime_eq_getP hk1 hk2]
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)).pos

private def witness (k : ℕ) : ℕ × ℕ :=
  match k with
  | 190 => (182, 42)
  | 201 => (190, 43)
  | 206 => (201, 44)
  | 209 | 212 | 215 | 225 => (206, 45)
  | 230 | 234 | 236 | 253 => (225, 46)
  | 256 | 262 | 265 => (253, 47)
  | 268 | 277 | 286 => (265, 48)
  | 288 | 294 => (286, 49)
  | 296 | 302 => (294, 50)
  | _ => (0, 0)

private def checkLateCase (k : ℕ) : Bool :=
  let pk := getP (k - 1)
  let pk1 := getP k
  if Nat.beq pk1 (pk + 2) then
    let jd := witness k
    let j := jd.1
    let d := jd.2
    let pj := getP (j - 1)
    let pj1 := getP j
    Nat.ble 2 j && Nat.blt j k && Nat.beq pj1 (pj + 2) &&
    Nat.ble (powUp 10 (xUp pj d) j) (pj * S) &&
    Nat.blt (pk * S) (powDn 10 (xDn pk (d + 2)) k)
  else true

private def checkEarlyCase (k : ℕ) : Bool :=
  let pk := getP (k - 1)
  let pk1 := getP k
  if Nat.beq pk1 (pk + 2) then
    Nat.blt (pk * S) (powDn 10 (xDn pk 43) k)
  else true

private def checkAllRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, n + 1 => f a && checkAllRange f (a + 1) n

private lemma checkAllRange_spec {f : ℕ → Bool} : ∀ (n a k : ℕ),
    checkAllRange f a n = true → a ≤ k → k < a + n → f k = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, a, k, h, h1, h2 => by
    simp only [checkAllRange, Bool.and_eq_true] at h
    by_cases heq : k = a
    · exact heq ▸ h.1
    · exact checkAllRange_spec n (a + 1) k h.2 (by omega) (by omega)

private lemma checkAllRange_add {f : ℕ → Bool} : ∀ (m n a : ℕ),
    checkAllRange f a m = true → checkAllRange f (a + m) n = true →
    checkAllRange f a (m + n) = true
  | 0, n, a, _, hn => by simpa using hn
  | m + 1, n, a, hm, hn => by
    simp only [checkAllRange, Bool.and_eq_true] at hm
    have hstep : a + (m + 1) = (a + 1) + m := by omega
    rw [hstep] at hn
    have hsum : m + 1 + n = (m + n) + 1 := by omega
    rw [hsum]
    simp only [checkAllRange, Bool.and_eq_true]
    exact ⟨hm.1, checkAllRange_add m n (a + 1) hm.2 hn⟩

private lemma e0 : checkAllRange checkEarlyCase 2 40 = true := by rfl
private lemma e1 : checkAllRange checkEarlyCase 42 40 = true := by rfl
private lemma e2 : checkAllRange checkEarlyCase 82 40 = true := by rfl
private lemma e3 : checkAllRange checkEarlyCase 122 40 = true := by rfl
private lemma e4 : checkAllRange checkEarlyCase 162 28 = true := by rfl

private lemma early_ok : checkAllRange checkEarlyCase 2 188 = true := by
  have h01 := checkAllRange_add 40 40 2 e0 e1
  have h02 := checkAllRange_add 80 40 2 h01 e2
  have h03 := checkAllRange_add 120 40 2 h02 e3
  exact checkAllRange_add 160 28 2 h03 e4

private lemma l0 : checkAllRange checkLateCase 190 40 = true := by rfl
private lemma l1 : checkAllRange checkLateCase 230 40 = true := by rfl
private lemma l2 : checkAllRange checkLateCase 270 33 = true := by rfl

private lemma late_ok : checkAllRange checkLateCase 190 113 = true := by
  have h01 := checkAllRange_add 40 40 190 l0 l1
  exact checkAllRange_add 80 33 190 h01 l2

theorem main_proof : OMA.R_oeis_a246779_R1_H2_R1_H1_R1.H1 := by
  intro k hk2 hk302 htwin hgt
  by_cases hle : k ≤ 189
  · have hchk := checkAllRange_spec 188 2 k early_ok hk2 (by omega)
    simp only [checkEarlyCase] at hchk
    have hp_eq := prime_eq_getP (by omega : 1 ≤ k) (by omega : k ≤ 303)
    have hp1_eq := prime_eq_getP (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ 303)
    have hpk1 : getP k = getP (k - 1) + 2 := by
      simpa [hp_eq, hp1_eq] using htwin
    have hbeq : Nat.beq (getP k) (getP (k - 1) + 2) = true := Nat.beq_eq.mpr hpk1
    simp only [hbeq, ↓reduceIte] at hchk
    have hlt := excess_lt_of_checkDn (getP_pos (k := k) (by omega) (by omega))
      (by omega) (by omega) hchk
    rw [← hp_eq] at hlt
    omega
  · have hchk := checkAllRange_spec 113 190 k late_ok (by omega) (by omega)
    simp only [checkLateCase] at hchk
    have hp_eq := prime_eq_getP (by omega : 1 ≤ k) (by omega : k ≤ 303)
    have hp1_eq := prime_eq_getP (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ 303)
    have hpk1 : getP k = getP (k - 1) + 2 := by
      simpa [hp_eq, hp1_eq] using htwin
    have hbeq : Nat.beq (getP k) (getP (k - 1) + 2) = true := Nat.beq_eq.mpr hpk1
    simp only [hbeq, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hj2, hjk⟩, hjt⟩, hup⟩, hdn⟩
    have hj_pos : 1 ≤ (witness k).1 := by omega
    have hj_le : (witness k).1 ≤ 303 := by omega
    have hj1_le : (witness k).1 + 1 ≤ 303 := by omega
    have hjp_eq := prime_eq_getP hj_pos hj_le
    have hjp1_eq := prime_eq_getP (by omega : 1 ≤ (witness k).1 + 1) hj1_le
    have hj_twin : prime ((witness k).1 + 1) = prime (witness k).1 + 2 := by
      rw [hjp_eq, hjp1_eq]
      exact hjt
    have hge_j := le_excess_of_checkUp (getP_pos hj_pos hj_le)
      (by omega) (by omega) (Nat.ble_eq.mpr hup)
    have hlt_k := excess_lt_of_checkDn (getP_pos (k := k) (by omega) (by omega))
      (by omega) (by omega) (Nat.blt_eq.mpr hdn)
    rw [← hjp_eq] at hge_j
    rw [← hp_eq] at hlt_k
    push_cast at hlt_k
    exact ⟨(witness k).1, hj2, hjk, hj_twin, by omega⟩

end OMA.Proof_oeis_a246779_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a246779_R1_H2_R1_H1_R1.H1 :=
  OMA.Proof_oeis_a246779_R1_H2_R1_H1_R1_H1.main_proof
