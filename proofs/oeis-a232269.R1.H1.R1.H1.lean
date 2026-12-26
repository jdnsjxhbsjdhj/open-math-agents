import OMAReductions.R_oeis_a232269_R1_H1_R1

/-!
# Proof of oeis-a232269.R1.H1.R1.H1

For every `n` with `1000 < n ≤ 2000`, we exhibit explicit positive integers
`x, y` with `x + y = 2 * n + 1` such that both `x ^ 3 + y ^ 2` and
`x ^ 2 + y ^ 2` are prime.

Primality is verified purely in the Lean 4 kernel via the
Brillhart-Lehmer-Selfridge (cubic Pocklington) criterion: if `p ≥ 2`,
`p - 1 = F * R` with `R = s * F + r` (`0 ≤ r < F`), every prime `q`
dividing `F` satisfies the Pocklington witness condition for a single
base `a`, and either `s = 0` or (`s < F + r` and `r ^ 2 - 4 * s` is
negative or strictly between consecutive squares `u ^ 2` and `(u + 1) ^ 2`),
then `p` is prime. Only 39 small primes `q ≤ 389` (proved prime once by
trial division) appear among the prime factors of `F`.
-/

namespace OMA.Proof_oeis_a232269_R1_H1_R1_H1

private def smallPrimes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 103, 109, 127, 131, 137, 139, 181, 193, 199, 229, 239, 307, 311, 389]

private def inList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else inList x ys

private theorem inList_mem {x : Nat} : ∀ {ys : List Nat}, inList x ys = true → x ∈ ys
  | [], h => by cases h
  | y :: ys, h => by
    unfold inList at h
    by_cases hxy : x = y
    · subst hxy
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [if_neg hxy] at h
      exact List.mem_cons.mpr (Or.inr (inList_mem h))

private def noDivFrom : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, n, d =>
    if n < d * d then true
    else if n % d = 0 then false
    else noDivFrom k n (d + 1)

private theorem noDivFrom_spec (n : Nat) :
    ∀ k d, noDivFrom k n d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro k
  induction k with
  | zero => intro d h; cases h
  | succ k ih =>
    intro d h m hdm hmn hdvd
    unfold noDivFrom at h
    by_cases h1 : n < d * d
    · have hdd : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h
        cases h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hmn hdvd

private def isPrimeTrial (n : Nat) : Bool :=
  if 2 ≤ n then noDivFrom 25 n 2 else false

private theorem isPrimeTrial_spec {n : Nat} (h : isPrimeTrial n = true) : Nat.Prime n := by
  unfold isPrimeTrial at h
  by_cases hn : 2 ≤ n
  · rw [if_pos hn] at h
    by_contra hnp
    have hne1 : n ≠ 1 := by omega
    have hmf_ge : 2 ≤ Nat.minFac n := (Nat.minFac_prime hne1).two_le
    have hmf_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
    have hmf_sq : Nat.minFac n * Nat.minFac n ≤ n := by
      have hs := Nat.minFac_sq_le_self (by omega) hnp
      rwa [sq] at hs
    exact noDivFrom_spec n 25 2 h (Nat.minFac n) hmf_ge hmf_sq hmf_dvd
  · rw [if_neg hn] at h
    cases h

private theorem smallPrimes_ok : smallPrimes.all isPrimeTrial = true := rfl

private theorem smallPrimes_prime {q : Nat} (hq : q ∈ smallPrimes) : Nat.Prime q :=
  isPrimeTrial_spec (List.all_eq_true.mp smallPrimes_ok q hq)

private def powModF : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | k + 1, b, e, m, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModF k ((b * b) % m) (e / 2) m acc'

private theorem powModF_spec (m : Nat) (hm : 0 < m) :
    ∀ k b e acc, acc < m → e < 2 ^ k →
      powModF k b e m acc = (acc * b ^ e) % m := by
  intro k
  induction k with
  | zero =>
    intro b e acc hacc he
    have he0 : e = 0 := by
      simp only [pow_zero] at he
      omega
    subst he0
    simp only [powModF, pow_zero, mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | succ k ih =>
    intro b e acc hacc he
    unfold powModF
    by_cases he0 : e = 0
    · subst he0
      simp only [ite_true, pow_zero, mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · rw [if_neg he0]
      dsimp only
      have he2 : e / 2 < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        omega
      have hacc_lt : (if e % 2 = 1 then (acc * b) % m else acc) < m := by
        split
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [ih ((b * b) % m) (e / 2) _ hacc_lt he2]
      have hpow_eq : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        have hdiv : e % 2 + 2 * (e / 2) = e := Nat.mod_add_div e 2
        calc
          b ^ e = b ^ (e % 2 + 2 * (e / 2)) := by rw [hdiv]
          _ = b ^ (e % 2) * b ^ (2 * (e / 2)) := pow_add b _ _
          _ = b ^ (e % 2) * (b ^ 2) ^ (e / 2) := by rw [pow_mul]
          _ = b ^ (e % 2) * (b * b) ^ (e / 2) := by rw [sq]
      by_cases hmod : e % 2 = 1
      · simp only [hmod, ite_true]
        rw [hpow_eq, hmod, pow_one]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, mul_assoc]
      · have hmod0 : e % 2 = 0 := by omega
        simp only [hmod, ite_false]
        rw [hpow_eq, hmod0, pow_zero, one_mul]
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private def gcdF : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, a, 0 => a
  | k + 1, a, b => gcdF k b (a % b)

private theorem gcdF_eq_one_spec :
    ∀ k a b, gcdF k a b = 1 → ∀ d, d ∣ a → d ∣ b → d = 1 := by
  intro k
  induction k with
  | zero => intro a b h; cases h
  | succ k ih =>
    intro a b h d hda hdb
    cases b with
    | zero =>
      simp only [gcdF] at h
      subst h
      exact Nat.eq_one_of_dvd_one hda
    | succ b =>
      simp only [gcdF] at h
      have hdm : d ∣ a % (b + 1) := by
        have hsum : (b + 1) * (a / (b + 1)) + a % (b + 1) = a := Nat.div_add_mod a (b + 1)
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hdb _)).mp (hsum.symm ▸ hda)
      exact ih (b + 1) (a % (b + 1)) h d hdb hdm

private theorem prime_pow_dvd_of_dvd_not_dvd_div
    {m d q : Nat} (hq : Nat.Prime q) (hd : d ∣ m) (hnd : ¬ d ∣ m / q) :
    ∀ c, q ^ c ∣ m → q ^ c ∣ d := by
  intro c hc
  cases c with
  | zero => simp
  | succ c =>
    rcases hd with ⟨k, hk⟩
    have hnqk : ¬ q ∣ k := by
      intro hqk
      rcases hqk with ⟨k', hk'⟩
      apply hnd
      have hm_eq : m = q * (d * k') := by
        rw [hk, hk']
        ring
      have hdiv : m / q = d * k' := by
        rw [hm_eq, Nat.mul_div_cancel_left _ hq.pos]
      exact ⟨k', hdiv⟩
    have hcop : Nat.Coprime (q ^ (c + 1)) k :=
      (hq.coprime_iff_not_dvd.mpr hnqk).pow_left (c + 1)
    rw [hk] at hc
    exact hcop.dvd_of_dvd_mul_right hc

private theorem pock_prime_dvd_sub_one
    {n m a q : Nat} (hm : m = n - 1) (hn : 2 ≤ n) (hq : Nat.Prime q)
    (ha_pow : a ^ m % n = 1)
    (ha_pos : 0 < a ^ (m / q) % n)
    (ha_gcd : ∀ d, d ∣ (a ^ (m / q) % n - 1) → d ∣ n → d = 1)
    {p : Nat} (hp : Nat.Prime p) (hpn : p ∣ n) :
    ∀ c, q ^ c ∣ m → q ^ c ∣ p - 1 := by
  have hmeq_n : a ^ m ≡ 1 [MOD n] := by
    change a ^ m % n = 1 % n
    rw [ha_pow, Nat.mod_eq_of_lt (by omega)]
  have hmeq_p : a ^ m ≡ 1 [MOD p] := hmeq_n.of_dvd hpn
  have hxm : (a : ZMod p) ^ m = 1 := by
    rw [← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmeq_p
  have hx_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have hzero : (0 : ZMod p) = (1 : ZMod p) := by
      have hm_ne : m ≠ 0 := by omega
      rw [← hxm, h0, zero_pow hm_ne]
    have h01 : 0 ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff 0 1 p).mp (by simpa using hzero)
    have hp1 : 0 = 1 := by
      change 0 % p = 1 % p at h01
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at h01
      exact h01
    omega
  have hxp : (a : ZMod p) ^ (p - 1) = 1 :=
    @ZMod.pow_card_sub_one_eq_one p ⟨hp⟩ (a : ZMod p) hx_ne
  have hd_m : orderOf (a : ZMod p) ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hxm
  have hd_p : orderOf (a : ZMod p) ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hxp
  have hnd : ¬ orderOf (a : ZMod p) ∣ m / q := by
    intro hdvd
    have hxq : (a : ZMod p) ^ (m / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hv_mod_n : a ^ (m / q) % n ≡ a ^ (m / q) [MOD n] := Nat.mod_modEq _ _
    have hv_mod_p : a ^ (m / q) % n ≡ a ^ (m / q) [MOD p] := hv_mod_n.of_dvd hpn
    have hv_cast : ((a ^ (m / q) % n : Nat) : ZMod p) = (1 : ZMod p) := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ p).mpr hv_mod_p, Nat.cast_pow, hxq]
    have hv1 : a ^ (m / q) % n ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hv_cast)
    have hp_dvd : p ∣ a ^ (m / q) % n - 1 :=
      (Nat.modEq_iff_dvd' ha_pos).mp hv1.symm
    have hp1 : p = 1 := ha_gcd p hp_dvd hpn
    have := hp.one_lt
    omega
  intro c hc
  exact dvd_trans (prime_pow_dvd_of_dvd_not_dvd_div hq hd_m hnd c hc) hd_p

private def stripPow : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, rem, _, f => (rem, f)
  | k + 1, rem, q, f =>
    if rem % q = 0 then stripPow k (rem / q) q (f * q)
    else (rem, f)

private theorem stripPow_spec (q d : Nat) (hq : 0 < q) :
    ∀ k rem f a,
      (∀ c, q ^ c ∣ rem → q ^ (a + c) ∣ d) →
      ∃ c', (stripPow k rem q f).2 = f * q ^ c' ∧
        q ^ (a + c') ∣ d ∧
        (stripPow k rem q f).1 * (stripPow k rem q f).2 = rem * f := by
  intro k
  induction k with
  | zero =>
    intro rem f a h
    refine ⟨0, by simp [stripPow], ?_, by simp [stripPow]⟩
    simpa using h 0 (one_dvd _)
  | succ k ih =>
    intro rem f a h
    unfold stripPow
    by_cases hm : rem % q = 0
    · rw [if_pos hm]
      have hqd : q * (rem / q) = rem := by
        have := Nat.div_add_mod rem q
        omega
      have hih : ∀ c, q ^ c ∣ rem / q → q ^ (a + 1 + c) ∣ d := by
        intro c hc
        have h1 : q * q ^ c ∣ q * (rem / q) := Nat.mul_dvd_mul_left q hc
        rw [hqd] at h1
        have h2 : q ^ (c + 1) ∣ rem := by
          rwa [pow_succ, mul_comm (q ^ c) q]
        have h3 := h (c + 1) h2
        have hidx : a + (c + 1) = a + 1 + c := by omega
        rwa [hidx] at h3
      rcases ih (rem / q) (f * q) (a + 1) hih with ⟨c', hf, hd, hprod⟩
      refine ⟨c' + 1, ?_, ?_, ?_⟩
      · rw [hf, pow_succ, mul_comm (q ^ c') q, mul_assoc]
      · have hidx : a + 1 + c' = a + (c' + 1) := by omega
        rwa [← hidx]
      · calc
          (stripPow k (rem / q) q (f * q)).1 * (stripPow k (rem / q) q (f * q)).2
              = rem / q * (f * q) := hprod
          _ = q * (rem / q) * f := by ring
          _ = rem * f := by rw [hqd]
    · rw [if_neg hm]
      refine ⟨0, by simp, ?_, rfl⟩
      simpa using h 0 (one_dvd _)

private def smoothPart : List Nat → Nat → Nat → Nat × Nat
  | [], rem, f => (f, rem)
  | q :: qs, rem, f =>
    if q < 2 then (0, 0)
    else if f % q = 0 then (0, 0)
    else
      let p := stripPow 40 rem q f
      smoothPart qs p.1 p.2

private theorem smoothPart_spec (m d : Nat) :
    ∀ qs rem f,
      rem * f = m →
      f ∣ d →
      (∀ q ∈ qs, Nat.Prime q ∧ ∀ c, q ^ c ∣ m → q ^ c ∣ d) →
      (smoothPart qs rem f).1 ≠ 0 →
      (smoothPart qs rem f).1 * (smoothPart qs rem f).2 = m ∧
        (smoothPart qs rem f).1 ∣ d := by
  intro qs
  induction qs with
  | nil =>
    intro rem f hprod hfd _ _
    dsimp only [smoothPart]
    exact ⟨by rw [mul_comm]; exact hprod, hfd⟩
  | cons q qs ih =>
    intro rem f hprod hfd hall hne
    unfold smoothPart at hne ⊢
    by_cases hq2 : q < 2
    · rw [if_pos hq2] at hne
      exact absurd rfl hne
    · rw [if_neg hq2] at hne ⊢
      by_cases hfq : f % q = 0
      · rw [if_pos hfq] at hne
        exact absurd rfl hne
      · rw [if_neg hfq] at hne ⊢
        dsimp only at hne ⊢
        rcases hall q (List.mem_cons.mpr (Or.inl rfl)) with ⟨hq_prime, hq_pow⟩
        have hrem_pow : ∀ c, q ^ c ∣ rem → q ^ (0 + c) ∣ d := by
          intro c hc
          rw [zero_add]
          exact hq_pow c (dvd_trans hc ⟨f, hprod.symm⟩)
        rcases stripPow_spec q d hq_prime.pos 40 rem f 0 hrem_pow with ⟨c', hf2, hqc, hprod2⟩
        rw [zero_add] at hqc
        have hndvd : ¬ q ∣ f := fun hd => hfq (Nat.mod_eq_zero_of_dvd hd)
        have hcop : Nat.Coprime (q ^ c') f :=
          (hq_prime.coprime_iff_not_dvd.mpr hndvd).pow_left c'
        have hf2_dvd : (stripPow 40 rem q f).2 ∣ d := by
          rw [hf2, mul_comm]
          exact hcop.mul_dvd_of_dvd_of_dvd hqc hfd
        have hprod' : (stripPow 40 rem q f).1 * (stripPow 40 rem q f).2 = m := by
          rw [hprod2, hprod]
        exact ih _ _ hprod' hf2_dvd
          (fun q' hq' => hall q' (List.mem_cons.mpr (Or.inr hq'))) hne

private theorem dvd_sub_one_of_prime_factors {F q : Nat}
    (h : ∀ r, Nat.Prime r → r ∣ q → F ∣ r - 1) (hq : 0 < q) :
    F ∣ q - 1 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases h1 : q = 1
    · subst h1; simp
    · have hr : Nat.Prime (Nat.minFac q) := Nat.minFac_prime h1
      have hrd : Nat.minFac q ∣ q := Nat.minFac_dvd q
      rcases hrd with ⟨q', hq'⟩
      have hq'_pos : 0 < q' := by
        rcases Nat.eq_zero_or_pos q' with rfl | hp
        · simp at hq'; omega
        · exact hp
      have hq'_lt : q' < q := by
        have := hr.two_le
        nlinarith
      have hF1 : F ∣ Nat.minFac q - 1 := h (Nat.minFac q) hr ⟨q', hq'⟩
      have hF2 : F ∣ q' - 1 :=
        ih q' hq'_lt
          (fun r hpr hrq' => h r hpr (dvd_trans hrq' ⟨Nat.minFac q, by rw [mul_comm]; exact hq'⟩))
          hq'_pos
      have hm1 : Nat.minFac q ≡ 1 [MOD F] :=
        ((Nat.modEq_iff_dvd' hr.one_le).mpr hF1).symm
      have hm2 : q' ≡ 1 [MOD F] :=
        ((Nat.modEq_iff_dvd' hq'_pos).mpr hF2).symm
      have hm : q ≡ 1 [MOD F] := by
        rw [hq']
        simpa using hm1.mul hm2
      exact (Nat.modEq_iff_dvd' hq).mp hm.symm

private theorem bls_prime_criterion {n F R u : Nat}
    (hn : 2 ≤ n) (hF : 0 < F) (hFR : F * R = n - 1)
    (hdvd : ∀ p, Nat.Prime p → p ∣ n → F ∣ p - 1)
    (hcond :
      let s := R / F
      let r := R % F
      s = 0 ∨ (s < F + r ∧ (r * r < 4 * s ∨ (u * u < r * r - 4 * s ∧ r * r - 4 * s < (u + 1) * (u + 1))))) :
    Nat.Prime n := by
  by_contra hnp
  have hrp : Nat.Prime (Nat.minFac n) := Nat.minFac_prime (by omega)
  have hrd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  rcases hrd with ⟨q, hq_eq⟩
  set p := Nat.minFac n with hp_def
  have hp2 : 2 ≤ p := hrp.two_le
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · simp at hq_eq; omega
    · simp at hq_eq; rw [hq_eq] at hnp; exact hnp hrp
  have hFp : F ∣ p - 1 := hdvd p hrp ⟨q, hq_eq⟩
  have hFq : F ∣ q - 1 :=
    dvd_sub_one_of_prime_factors
      (fun r hpr hrq => hdvd r hpr (dvd_trans hrq ⟨p, by rw [mul_comm]; exact hq_eq⟩)) (by omega)
  rcases hFp with ⟨A, hA_eq⟩
  rcases hFq with ⟨B, hB_eq⟩
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | hpos
    · simp at hA_eq; omega
    · exact hpos
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with rfl | hpos
    · simp at hB_eq; omega
    · exact hpos
  have hp_eq : p = A * F + 1 := by rw [mul_comm]; omega
  have hq_eq' : q = B * F + 1 := by rw [mul_comm]; omega
  have hR_eq : R = A * B * F + (A + B) := by
    have hmul : F * R = F * (A * B * F + (A + B)) := by
      have hn1 : n - 1 = p * q - 1 := by rw [hq_eq]
      rw [hFR, hn1, hp_eq, hq_eq']
      have hexp : (A * F + 1) * (B * F + 1) = F * (A * B * F + (A + B)) + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left hF hmul
  dsimp only at hcond
  set s := R / F
  set r0 := R % F
  have hsr : s * F + r0 = R := by
    have := Nat.div_add_mod R F
    rw [mul_comm] at this
    exact this
  rcases hcond with hs0 | ⟨hlt, hdisc⟩
  · rw [hs0, zero_mul, zero_add] at hsr
    have hr0_lt : r0 < F := Nat.mod_lt R hF
    rw [hsr, hR_eq] at hr0_lt
    have h1 : 1 ≤ A * B := Nat.mul_pos hA1 hB1
    have h2 : F ≤ A * B * F := Nat.le_mul_of_pos_left F h1
    omega
  · have hmod_eq : (A + B) % F = r0 := by
      have : R % F = (A + B) % F := by
        rw [hR_eq, mul_comm (A * B) F, Nat.mul_add_mod]
      exact this.symm
    set k := (A + B) / F
    have hk_eq : k * F + r0 = A + B := by
      have := Nat.div_add_mod (A + B) F
      rw [mul_comm, hmod_eq] at this
      exact this
    have hs_eq : s = A * B + k := by
      have hmul : s * F = (A * B + k) * F := by
        have h1 : s * F + r0 = (A * B + k) * F + r0 := by
          rw [hsr, hR_eq, ← hk_eq]
          ring
        omega
      exact Nat.eq_of_mul_eq_mul_right hF hmul
    by_cases hk0 : k = 0
    · rw [hk0, zero_mul, zero_add] at hk_eq
      rw [hk0, add_zero] at hs_eq
      have hle_ab : 4 * (A * B) ≤ (A + B) * (A + B) := by
        have hsq : (0 : Int) ≤ ((A : Int) - B) * ((A : Int) - B) := mul_self_nonneg _
        have hident :
            ((A : Int) + B) * ((A : Int) + B) - 4 * ((A : Int) * B) =
              ((A : Int) - B) * ((A : Int) - B) := by
          ring
        have hcast : ((4 * (A * B) : Nat) : Int) ≤ (((A + B) * (A + B) : Nat) : Int) := by
          push_cast; omega
        exact_mod_cast hcast
      have hle4 : 4 * s ≤ r0 * r0 := by
        rw [hs_eq, hk_eq]
        exact hle_ab
      rcases hdisc with hneg | ⟨hlo, hhi⟩
      · omega
      · set d := if B ≤ A then A - B else B - A
        have hdsq : d * d = r0 * r0 - 4 * s := by
          rw [hs_eq, hk_eq]
          by_cases hba : B ≤ A
          · simp only [d, hba, ite_true]
            zify [hle_ab, hba]
            ring
          · have hab : A ≤ B := by omega
            simp only [d, hba, ite_false]
            zify [hle_ab, hab]
            ring
        rw [← hdsq] at hlo hhi
        have hud : u < d := by
          by_contra hc
          have hle : d * d ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hdu : d < u + 1 := by
          by_contra hc
          have hle : (u + 1) * (u + 1) ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
          omega
        omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hF_le_kF : F ≤ k * F := Nat.le_mul_of_pos_left F hk1
      have hab_ge : F + r0 ≤ A + B := by omega
      have hprod_ge : A + B - 1 ≤ A * B := by
        rcases Nat.exists_eq_add_of_le' hA1 with ⟨a, rfl⟩
        rcases Nat.exists_eq_add_of_le' hB1 with ⟨b, rfl⟩
        have hexp : (a + 1) * (b + 1) = a * b + (a + b + 1) := by ring
        omega
      omega

private def checkQs (p a : Nat) : List Nat → Bool
  | [] => true
  | q :: qs =>
    if inList q smallPrimes then
      let v := powModF 40 a ((p - 1) / q) p 1
      if 0 < v then
        if gcdF 36 (v - 1) p = 1 then checkQs p a qs
        else false
      else false
    else false

private theorem checkQs_spec (p a : Nat) (hp : 2 ≤ p) (hbound : p < 1099511627776) :
    ∀ qs, checkQs p a qs = true →
      ∀ q ∈ qs, q ∈ smallPrimes ∧
        0 < a ^ ((p - 1) / q) % p ∧
        ∀ d, d ∣ (a ^ ((p - 1) / q) % p - 1) → d ∣ p → d = 1 := by
  intro qs
  induction qs with
  | nil => intro _ q hq; cases hq
  | cons q0 qs ih =>
    intro h q hq
    unfold checkQs at h
    by_cases hin : inList q0 smallPrimes = true
    · rw [if_pos hin] at h
      dsimp only at h
      have hdiv_lt : (p - 1) / q0 < 2 ^ 40 := by
        have hle : (p - 1) / q0 ≤ p - 1 := Nat.div_le_self _ _
        norm_num at hbound ⊢
        omega
      have hv_eq : powModF 40 a ((p - 1) / q0) p 1 = a ^ ((p - 1) / q0) % p := by
        rw [powModF_spec p (by omega) 40 a ((p - 1) / q0) 1 (by omega) hdiv_lt, one_mul]
      rw [hv_eq] at h
      by_cases hpos : 0 < a ^ ((p - 1) / q0) % p
      · rw [if_pos hpos] at h
        by_cases hgcd : gcdF 36 (a ^ ((p - 1) / q0) % p - 1) p = 1
        · rw [if_pos hgcd] at h
          rcases List.mem_cons.mp hq with rfl | hmem
          · exact ⟨inList_mem hin, hpos, gcdF_eq_one_spec 36 _ _ hgcd⟩
          · exact ih h q hmem
        · rw [if_neg hgcd] at h; cases h
      · rw [if_neg hpos] at h; cases h
    · rw [if_neg hin] at h; cases h

private def blsCond (F R u : Nat) : Bool :=
  let s := R / F
  let r := R % F
  if s = 0 then true
  else if s < F + r then
    if 4 * s ≤ r * r then
      let disc := r * r - 4 * s
      if u * u < disc then
        if disc < (u + 1) * (u + 1) then true else false
      else false
    else true
  else false

private theorem blsCond_spec {F R u : Nat} (h : blsCond F R u = true) :
    let s := R / F
    let r := R % F
    s = 0 ∨
      (s < F + r ∧
        (r * r < 4 * s ∨ (u * u < r * r - 4 * s ∧ r * r - 4 * s < (u + 1) * (u + 1)))) := by
  unfold blsCond at h
  dsimp only at h ⊢
  set s := R / F
  set r := R % F
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  · rw [if_neg hs0] at h
    by_cases hslt : s < F + r
    · rw [if_pos hslt] at h
      by_cases h4s : 4 * s ≤ r * r
      · rw [if_pos h4s] at h
        by_cases hlo : u * u < r * r - 4 * s
        · rw [if_pos hlo] at h
          by_cases hhi : r * r - 4 * s < (u + 1) * (u + 1)
          · exact Or.inr ⟨hslt, Or.inr ⟨hlo, hhi⟩⟩
          · rw [if_neg hhi] at h; cases h
        · rw [if_neg hlo] at h; cases h
      · exact Or.inr ⟨hslt, Or.inl (by omega)⟩
    · rw [if_neg hslt] at h; cases h

private def checkBLS (p a : Nat) (qs : List Nat) (u : Nat) : Bool :=
  if 2 ≤ p then
    if p < 1099511627776 then
      let fr := smoothPart qs (p - 1) 1
      if 0 < fr.1 then
        if blsCond fr.1 fr.2 u then
          if powModF 40 a (p - 1) p 1 = 1 then checkQs p a qs
          else false
        else false
      else false
    else false
  else false

private theorem checkBLS_spec {p a : Nat} {qs : List Nat} {u : Nat}
    (h : checkBLS p a qs u = true) : Nat.Prime p := by
  unfold checkBLS at h
  by_cases hp2 : 2 ≤ p
  · rw [if_pos hp2] at h
    by_cases hpb : p < 1099511627776
    · rw [if_pos hpb] at h
      dsimp only at h
      by_cases hFpos : 0 < (smoothPart qs (p - 1) 1).1
      · rw [if_pos hFpos] at h
        set F := (smoothPart qs (p - 1) 1).1
        set R := (smoothPart qs (p - 1) 1).2
        by_cases hok : blsCond F R u = true
        · rw [if_pos hok] at h
          have hpow_eq : powModF 40 a (p - 1) p 1 = a ^ (p - 1) % p := by
            have hlt : p - 1 < 2 ^ 40 := by norm_num; omega
            rw [powModF_spec p (by omega) 40 a (p - 1) 1 (by omega) hlt, one_mul]
          rw [hpow_eq] at h
          by_cases hap : a ^ (p - 1) % p = 1
          · rw [if_pos hap] at h
            have hqs := checkQs_spec p a hp2 hpb qs h
            have hfactor : ∀ p0, Nat.Prime p0 → p0 ∣ p → F ∣ p0 - 1 := by
              intro p0 hp0 hp0p
              have hall : ∀ q ∈ qs, Nat.Prime q ∧ ∀ c, q ^ c ∣ p - 1 → q ^ c ∣ p0 - 1 := by
                intro q hq
                rcases hqs q hq with ⟨hq_mem, hq_pos, hq_gcd⟩
                have hqp : Nat.Prime q := smallPrimes_prime hq_mem
                exact ⟨hqp, pock_prime_dvd_sub_one rfl hp2 hqp hap hq_pos hq_gcd hp0 hp0p⟩
              exact (smoothPart_spec (p - 1) (p0 - 1) qs (p - 1) 1 (mul_one _) (one_dvd _) hall (by omega)).2
            have hFR : F * R = p - 1 := by
              have hall : ∀ q ∈ qs, Nat.Prime q ∧ ∀ c, q ^ c ∣ p - 1 → q ^ c ∣ p - 1 := by
                intro q hq
                exact ⟨smallPrimes_prime (hqs q hq).1, fun _ hc => hc⟩
              exact (smoothPart_spec (p - 1) (p - 1) qs (p - 1) 1 (mul_one _) (one_dvd _) hall (by omega)).1
            exact bls_prime_criterion hp2 hFpos hFR hfactor (blsCond_spec hok)
          · rw [if_neg hap] at h; cases h
        · rw [if_neg hok] at h; cases h
      · rw [if_neg hFpos] at h; cases h
    · rw [if_neg hpb] at h; cases h
  · rw [if_neg hp2] at h; cases h

private abbrev Entry := Nat × Nat × List Nat × Nat × Nat × List Nat × Nat

private def checkEntry (n : Nat) : Entry → Bool
  | (x, a1, qs1, u1, a2, qs2, u2) =>
    if 0 < x then
      if x < 2 * n + 1 then
        let y := 2 * n + 1 - x
        let p1 := x * x * x + y * y
        if checkBLS p1 a1 qs1 u1 then
          if a2 = 0 then
            if x = 1 then true else false
          else checkBLS (x * x + y * y) a2 qs2 u2
        else false
      else false
    else false

private theorem checkEntry_spec {n : Nat} {e : Entry} (h : checkEntry n e = true) :
    ∃ x y : Nat, 0 < x ∧ 0 < y ∧ x + y = 2 * n + 1 ∧
      Nat.Prime (x ^ 3 + y ^ 2) ∧ Nat.Prime (x ^ 2 + y ^ 2) := by
  rcases e with ⟨x, a1, qs1, u1, a2, qs2, u2⟩
  dsimp only [checkEntry] at h
  by_cases hx0 : 0 < x
  · rw [if_pos hx0] at h
    by_cases hxlt : x < 2 * n + 1
    · rw [if_pos hxlt] at h
      set y := 2 * n + 1 - x
      by_cases hp1 : checkBLS (x * x * x + y * y) a1 qs1 u1 = true
      · rw [if_pos hp1] at h
        have hprime1 : Nat.Prime (x ^ 3 + y ^ 2) := by
          have heq : x ^ 3 + y ^ 2 = x * x * x + y * y := by ring
          rw [heq]
          exact checkBLS_spec hp1
        have hprime2 : Nat.Prime (x ^ 2 + y ^ 2) := by
          by_cases ha2 : a2 = 0
          · rw [if_pos ha2] at h
            by_cases hx1 : x = 1
            · subst hx1
              simpa using hprime1
            · rw [if_neg hx1] at h; cases h
          · rw [if_neg ha2] at h
            have heq : x ^ 2 + y ^ 2 = x * x + y * y := by ring
            rw [heq]
            exact checkBLS_spec h
        exact ⟨x, y, hx0, by omega, by omega, hprime1, hprime2⟩
      · rw [if_neg hp1] at h; cases h
    · rw [if_neg hxlt] at h; cases h
  · rw [if_neg hx0] at h; cases h

private def checkChunk : Nat → List Entry → Bool
  | _, [] => true
  | n, e :: es => if checkEntry n e then checkChunk (n + 1) es else false

private theorem checkChunk_spec :
    ∀ es n, checkChunk n es = true →
      ∀ k, n ≤ k → k < n + es.length →
        ∃ x y : Nat, 0 < x ∧ 0 < y ∧ x + y = 2 * k + 1 ∧
          Nat.Prime (x ^ 3 + y ^ 2) ∧ Nat.Prime (x ^ 2 + y ^ 2) := by
  intro es
  induction es with
  | nil => intro n _ k h1 h2; simp at h2; omega
  | cons e es ih =>
    intro n h k hlo hhi
    unfold checkChunk at h
    by_cases he : checkEntry n e = true
    · rw [if_pos he] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · exact checkEntry_spec he
      · exact ih (n + 1) h k hlt (by simp at hhi ⊢; omega)
    · rw [if_neg he] at h; cases h

private def c0 : List Entry :=
  [
    (143,5,[2,11,13],0,7,[2,3],116), (132,10,[2,3],0,7,[2,3],384), (1,2,[2,17],12,0,[],0), (422,3,[2,53],4664,2,[2,3],222),
    (28,13,[2,3],528,5,[2,3],93), (265,3,[2,37],74,3,[2,19],276), (121,2,[2,71],123,2,[2,37],59), (180,13,[2,3],65,7,[2,3],0),
    (820,3,[2,5],604,3,[2,5],0), (260,3,[2],448,7,[2,3],0), (415,13,[2,3,17,41],0,11,[2],16), (37,2,[2,7,59],770,3,[2,29],103),
    (71,5,[2,47],0,7,[2,3],0), (300,21,[2,3],600,17,[2,3],68), (268,3,[2,5],356,3,[2,19],94), (88,3,[2,31],72,3,[2,23],364),
    (1,2,[2,3],132,0,[],0), (886,3,[2,11],640,2,[2,13],416), (1055,14,[2,5,7,29],11652,7,[2],480), (88,13,[2,3],316,5,[2,3],352)
  ]

private theorem c0_ok : checkChunk 1001 c0 = true := rfl

private def c1 : List Entry :=
  [
    (538,3,[2,17],1284,2,[2,7],95), (17,3,[2,11],216,5,[2,3],14), (10,13,[2,3],0,2,[2,3],0), (1312,3,[2,37],2010,3,[2,41],0),
    (1,2,[2,5],0,0,[],0), (180,11,[2,3],173,13,[2,3],103), (1,2,[2,13],156,0,[],0), (970,3,[2,11,83],948,2,[2,37],131),
    (460,11,[2,3],34,7,[2,3],69), (208,3,[2,5,67],1958,5,[2,7,47],0), (163,2,[2,11],320,3,[2,13,73],0), (1,5,[2],0,0,[],0),
    (550,3,[2,11],234,2,[2,11,17],488), (60,17,[2,3,5],196,11,[2],872), (45,17,[2,3],642,14,[2,3],336), (340,3,[2,17],2114,3,[2,17],0),
    (1,3,[2,17],252,0,[],0), (105,17,[2,3],28,19,[2,3],0), (544,3,[2],796,3,[2],0), (1,3,[2],128,0,[],0)
  ]

private theorem c1_ok : checkChunk 1021 c1 = true := rfl

private def c2 : List Entry :=
  [
    (1078,13,[2,3],3346,2,[2,3,31],258), (772,3,[2,31],1314,3,[2,61],424), (1,2,[2,7],48,0,[],0), (109,2,[2,3],220,7,[2,3],58),
    (421,3,[2,5],628,2,[2,5,43],8), (60,7,[2,3],124,11,[2,3],65), (831,3,[2,3,7,89],688,5,[2],81), (1,3,[2],0,0,[],0),
    (660,7,[2],1062,7,[2,3],123), (60,7,[2,3,5],0,11,[2,3],0), (1630,3,[2,7,17,199],0,2,[2,19,29],0), (312,5,[2],28,5,[2,3],161),
    (1,2,[2,3],0,0,[],0), (274,3,[2],848,10,[2,5,29],0), (76,3,[2,5],98,3,[2,5],146), (193,7,[2,3],448,7,[2,3],96),
    (292,3,[2],934,3,[2,11],0), (1,3,[2,23],0,0,[],0), (40,7,[2,3],126,13,[2],252), (1,3,[2,5],1208,0,[],0)
  ]

private theorem c2_ok : checkChunk 1041 c2 = true := rfl

private def c3 : List Entry :=
  [
    (180,19,[2,3],0,7,[2,3],0), (601,5,[2,3],327,5,[2],99), (247,5,[2,19,67],2214,3,[2,19],274), (124,3,[2,7],222,3,[2,5],175),
    (180,7,[2],392,22,[2,3,5],798), (1540,3,[2,11,17],20,6,[2,11],159), (856,3,[2],741,3,[2,7],358), (1,5,[2,3],432,0,[],0),
    (244,3,[2,29],68,3,[2],492), (360,11,[2,3],430,11,[2,3],558), (138,5,[2,3,7],484,2,[2,3,11],102), (1567,2,[2,7,89],5092,2,[2,181],232),
    (220,3,[2,17],13,3,[2,53],0), (550,21,[2,3,5],250,2,[2,3],76), (223,13,[2,5],224,3,[2],113), (480,13,[2,3],660,11,[2,3],0),
    (871,6,[2,3,7],131,5,[2],116), (130,3,[2,11],508,3,[2,13],18), (80,3,[2,5],65,13,[2,3],0), (1648,7,[2,3],0,5,[2],116)
  ]

private theorem c3_ok : checkChunk 1061 c3 = true := rfl

private def c4 : List Entry :=
  [
    (208,3,[2,23,59],0,3,[2,7,23],424), (92,3,[2,11],150,5,[2,3],76), (837,11,[2,3],441,6,[2,3,19],114), (112,3,[2,7],0,3,[2,7],708),
    (20,3,[2,5],386,7,[2],154), (70,11,[2,3],23,2,[2,3,41],142), (16,3,[2,31],734,3,[2,11],218), (72,7,[2,3],1114,13,[2,3],0),
    (82,5,[2,3],508,2,[2,3],642), (76,6,[2,5],0,3,[2,5],1172), (98,3,[2,7],86,2,[2,3],162), (136,5,[2],312,7,[2,3],408),
    (820,3,[2,67],444,3,[2,11],178), (12,5,[2,3],166,5,[2,3],0), (1765,13,[2,3],1883,10,[2,3],130), (1168,3,[2],304,3,[2],216),
    (756,10,[2,3],2056,5,[2,3],56), (100,7,[2,3],198,7,[2,3],73), (400,3,[2,5],81,3,[2,5],90), (353,3,[2,5,11],532,5,[2],0)
  ]

private theorem c4_ok : checkChunk 1081 c4 = true := rfl

private def c5 : List Entry :=
  [
    (420,31,[2,3],0,13,[2,3],130), (772,3,[2,59],575,3,[2],87), (16,5,[2,7],167,3,[2,71],0), (534,7,[2,3],415,10,[2,3,5],68),
    (301,3,[2,5],918,10,[2,5,7],0), (180,11,[2,3],34,7,[2,3],123), (136,5,[2,3],0,5,[2],142), (472,3,[2,19],421,6,[2,17],22),
    (37,3,[2],602,2,[2,7,37],452), (100,13,[2,3,5],436,13,[2,3],101), (1765,3,[2,29],207,2,[2,61],206), (1,3,[2],119,0,[],0),
    (37,5,[2,3],124,2,[2,3],226), (580,6,[2,5],81,6,[2,5],38), (288,11,[2,3],3226,5,[2,3],384), (180,7,[2,3],66,17,[2,3],0),
    (196,3,[2,43],474,3,[2,23],548), (377,3,[2,13],278,11,[2,3],492), (15,6,[2,3,5],198,13,[2,3],540), (1153,3,[2,5,7],1928,3,[2],88)
  ]

private theorem c5_ok : checkChunk 1101 c5 = true := rfl

private def c6 : List Entry :=
  [
    (28,3,[2,11],0,3,[2],0), (156,7,[2,3,61],0,7,[2,3],0), (31,5,[2,7,23],208,3,[2],376), (100,3,[2,5],87,3,[2,5],139),
    (676,11,[2,3],514,11,[2],210), (553,3,[2,7,13],393,3,[2,7],154), (112,3,[2,7],394,3,[2,7],422), (112,5,[2,3],58,17,[2,3],18),
    (1972,3,[2,83],20948,3,[2,19],294), (1,3,[2,5],368,0,[],0), (1560,17,[2,3],3090,21,[2,3],474), (16,3,[2,13],0,5,[2,7,19],248),
    (1,2,[2,11],444,0,[],0), (2137,5,[2,3,41],2674,5,[2],242), (451,6,[2,5],1036,3,[2,5],178), (1248,5,[2],1392,7,[2],498),
    (303,3,[2,3,5],249,5,[2,3],136), (226,3,[2,7],488,2,[2,59],103), (104,3,[2],86,7,[2,3],116), (385,19,[2,3],544,23,[2,3],101)
  ]

private theorem c6_ok : checkChunk 1121 c6 = true := rfl

private def c7 : List Entry :=
  [
    (1348,3,[2,59,71],0,3,[2],11), (153,46,[2,3],31,5,[2],182), (1,2,[2,3],252,0,[],0), (64,3,[2,11],21,3,[2,5],82),
    (60,11,[2,3,5],11,11,[2,3],580), (1428,5,[2,3],0,19,[2,3],56), (1,2,[2,31],0,0,[],0), (161,3,[2,7],0,5,[2,3],526),
    (84,11,[2,3],354,22,[2,3],808), (340,3,[2,5,31],38,6,[2,5],114), (170,3,[2,31],610,2,[2,3,7],18), (1,5,[2],0,0,[],0),
    (1156,3,[2,31],1570,3,[2,59],930), (209,3,[2],466,13,[2,3,5],74), (168,17,[2,3],76,5,[2,3],0), (2113,5,[2,7],1454,3,[2,59],0),
    (1,2,[2,13],484,0,[],0), (12,7,[2,3],7,29,[2,3],202), (232,3,[2,29],105,3,[2,13],189), (1,3,[2],27,0,[],0)
  ]

private theorem c7_ok : checkChunk 1141 c7 = true := rfl

private def c8 : List Entry :=
  [
    (540,7,[2,3],832,7,[2,3],0), (343,2,[2,5,7,11],528,3,[2,7,229],0), (120,7,[2,3],0,7,[2],137), (504,17,[2,3,29],1318,13,[2],96),
    (1180,3,[2,5],520,3,[2,5],392), (188,3,[2,7],0,19,[2,3],79), (288,7,[2],2758,5,[2],76), (1,3,[2],208,0,[],0),
    (252,5,[2,3,7],35,5,[2],438), (136,7,[2,3],0,19,[2,3],129), (1795,2,[2,11,307],5352,3,[2,131],216), (712,3,[2,29],1030,3,[2],108),
    (1356,5,[2,3],2022,5,[2,3],0), (172,5,[2,7],432,3,[2,23],78), (560,3,[2,5],732,17,[2],186), (48,5,[2],352,7,[2],20),
    (1,2,[2,11],316,0,[],0), (1372,3,[2,13,37],4778,3,[2],134), (72,5,[2,3],160,5,[2,3],31), (1,6,[2,5],280,0,[],0)
  ]

private theorem c8_ok : checkChunk 1161 c8 = true := rfl

private def c9 : List Entry :=
  [
    (140,3,[2,19],480,11,[2,3,41],552), (196,5,[2,3,7],40,5,[2,3],124), (736,3,[2,7],0,3,[2,7],0), (224,6,[2,13],734,31,[2,3],8),
    (228,11,[2,3],450,5,[2,3],382), (1825,3,[2,29,37],10710,6,[2,7,17],2), (72,5,[2],0,5,[2,3],0), (840,37,[2,3],339,23,[2,3],38),
    (322,3,[2,7],2732,2,[2,7],163), (1,3,[2,5],160,0,[],0), (223,3,[2,3,7],222,13,[2,3],173), (721,3,[2,23,109],0,3,[2,11],190),
    (1191,3,[2,3,71],300,5,[2],109), (442,5,[2],988,6,[2,3],0), (76,6,[2,5],189,6,[2,5],0), (85,2,[2,47],0,3,[2,71],302),
    (1908,7,[2,3],1992,5,[2],40), (385,15,[2,11,13],1542,3,[2,11],79), (240,7,[2,3],658,7,[2,3],256), (366,7,[2,3,5],922,2,[2,3],234)
  ]

private theorem c9_ok : checkChunk 1181 c9 = true := rfl

private def c10 : List Entry :=
  [
    (70,3,[2,47],838,3,[2,61],121), (361,5,[2,7],132,3,[2,31],374), (561,2,[2,3,47],1458,7,[2,3],148), (742,5,[2,7],450,2,[2,7],129),
    (63,3,[2,3],92,5,[2,3],0), (145,13,[2,3],1284,17,[2,3,13],886), (1258,3,[2,5,17],0,3,[2,7,17],0), (880,3,[2],150,3,[2],220),
    (550,13,[2,3],1150,2,[2,3],16), (1,7,[2,5],240,0,[],0), (40,3,[2,7],98,3,[2,29],552), (1656,5,[2,3],849,5,[2,3],80),
    (100,3,[2,13],51,3,[2,47],598), (2322,7,[2,3],649,2,[2,3,7],0), (1,2,[2,3],0,0,[],0), (400,3,[2,19],187,3,[2,19],372),
    (598,3,[2,5],203,2,[2,97],306), (996,5,[2,3],72,5,[2,3],190), (184,3,[2,23],652,3,[2,5],150), (193,3,[2,5],568,3,[2,17],326)
  ]

private theorem c10_ok : checkChunk 1201 c10 = true := rfl

private def c11 : List Entry :=
  [
    (165,7,[2],476,2,[2,3,11],826), (721,3,[2,17],1706,3,[2,11],127), (127,5,[2,97],80,3,[2],0), (129,11,[2,3],18,11,[2],304),
    (700,3,[2,5],1032,3,[2,5],0), (145,3,[2,11],632,3,[2,7,13],760), (568,7,[2,3],0,11,[2,3],1066), (1072,3,[2,83],825,3,[2,47],318),
    (12,5,[2,3],58,5,[2,3],35), (1596,11,[2,3],1494,11,[2,3],130), (358,5,[2,11],672,2,[2,47],185), (1,3,[2],808,0,[],0),
    (36,5,[2,3],0,23,[2,3],672), (820,3,[2,5],606,3,[2,5],78), (136,6,[2,5],258,3,[2],444), (40,11,[2],74,13,[2,3],116),
    (46,3,[2,7],394,2,[2,13],618), (156,5,[2,3],0,7,[2,3],135), (240,11,[2,3],286,11,[2,3],148), (1153,3,[2,5,11],6778,3,[2],408)
  ]

private theorem c11_ok : checkChunk 1221 c11 = true := rfl

private def c12 : List Entry :=
  [
    (108,7,[2,3],420,7,[2,3],1542), (226,5,[2,3],82,2,[2,3,7],36), (232,3,[2,11],288,3,[2,11],166), (449,3,[2,31],52,11,[2,3],796),
    (316,7,[2,3],209,7,[2,3],133), (268,3,[2,29],92,3,[2,89],678), (201,2,[2,3,29],1140,6,[2,3,7],125), (1,5,[2],0,0,[],0),
    (52,3,[2,7],21,3,[2,11],63), (300,11,[2,3,5],136,7,[2],72), (55,3,[2,3],35,14,[2,3],53), (136,3,[2,7],110,3,[2,97],0),
    (442,5,[2,7],94,2,[2,7],0), (537,10,[2,3,11],282,5,[2],188), (400,3,[2,5],78,3,[2,5],172), (705,7,[2,3],766,11,[2],104),
    (268,19,[2,3],81,10,[2,3],173), (1,3,[2,17],0,0,[],0), (232,3,[2,17],472,3,[2,37],910), (333,2,[2,3],2640,5,[2,3],430)
  ]

private theorem c12_ok : checkChunk 1241 c12 = true := rfl

private def c13 : List Entry :=
  [
    (1300,3,[2,11,13],2208,3,[2,7],390), (348,7,[2,3],177,5,[2,3],16), (166,7,[2,3,47],0,5,[2,3,7],0), (1057,3,[2,37],1125,3,[2,23],0),
    (676,3,[2,5],6,3,[2,5],0), (658,5,[2,3,7],852,2,[2,3],198), (1,2,[2,7],13,0,[],0), (72,10,[2,3],252,7,[2,3],670),
    (352,7,[2,3],165,5,[2,3],30), (961,3,[2,5,31],1750,3,[2,5,7],506), (48,11,[2,3],370,7,[2,3],88), (177,7,[2,3,41],0,5,[2,3],282),
    (1156,3,[2,31],776,3,[2,13],125), (175,6,[2,5],229,2,[2,5],332), (325,7,[2],436,6,[2,3,5],222), (358,3,[2,97],1958,2,[2,13,73],0),
    (1116,10,[2,3],1034,5,[2,3],130), (721,10,[2,3],6328,5,[2,3],86), (214,3,[2,7],220,2,[2,5,37],92), (301,2,[2,5],255,3,[2,5],189)
  ]

private theorem c13_ok : checkChunk 1261 c13 = true := rfl

private def c14 : List Entry :=
  [
    (388,7,[2,3],178,7,[2,3],66), (163,21,[2,5,13],588,3,[2,29],0), (120,7,[2,3],0,7,[2,3],34), (904,11,[2,3],1590,17,[2,3],68),
    (958,13,[2,5,7],2716,2,[2,83],308), (785,3,[2,11],333,7,[2,3,17],592), (36,5,[2,3],28,5,[2,3],36), (1,3,[2],61,0,[],0),
    (1222,3,[2,17],1930,2,[2,31],104), (1041,11,[2,3],1030,13,[2,3],87), (568,3,[2,13],491,3,[2,97],0), (97,5,[2,7],122,3,[2],151),
    (7,3,[2,3],88,11,[2,3],105), (532,3,[2,7],766,3,[2,7],1310), (215,7,[2,5],1216,7,[2,3],214), (385,19,[2,3],642,17,[2],166),
    (1852,3,[2,11],1785,3,[2,13],728), (236,3,[2,59],0,5,[2,3],136), (40,11,[2],114,11,[2,3],128), (1,3,[2,5],0,0,[],0)
  ]

private theorem c14_ok : checkChunk 1281 c14 = true := rfl

private def c15 : List Entry :=
  [
    (478,3,[2,47],418,2,[2,79],160), (66,5,[2,3],0,2,[2,3,29],958), (496,3,[2,7],488,3,[2,17],0), (752,3,[2,37],536,5,[2],123),
    (135,6,[2,3,5],190,11,[2,3],306), (400,3,[2,59],115,3,[2,29],222), (296,3,[2,17],438,10,[2,3],256), (120,7,[2,3],0,7,[2,3],97),
    (340,6,[2,5,17],78,3,[2],64), (156,17,[2],163,14,[2,3,5],552), (858,5,[2,3],334,2,[2,3],222), (1,3,[2],0,0,[],0),
    (156,5,[2,3,7],238,5,[2],196), (1324,7,[2,3],1088,7,[2],302), (451,6,[2,5],938,3,[2,5],177), (478,3,[2,97],418,2,[2,67],224),
    (2028,7,[2],61738,5,[2,3,7],232), (1456,3,[2,17,103],10326,3,[2,19],0), (74,3,[2],145,2,[2,3,5],45), (385,13,[2,3],0,17,[2],1018)
  ]

private theorem c15_ok : checkChunk 1301 c15 = true := rfl

private def c16 : List Entry :=
  [
    (1843,2,[2,37,73],2924,6,[2,7,11],392), (116,3,[2],102,10,[2,3,47],0), (1,6,[2,3],0,0,[],0), (1624,3,[2,73],2494,3,[2,5],0),
    (123,7,[2,3,5],336,5,[2,3],60), (60,7,[2],632,37,[2,3,11],1078), (1498,3,[2,5,11],1436,2,[2,61],40), (417,10,[2,3],1398,23,[2,3],372),
    (1092,5,[2,3],0,10,[2,3],130), (676,3,[2,5],7106,11,[2,5],192), (840,11,[2,3,13],1672,13,[2],188), (1,5,[2,3],0,0,[],0),
    (1,2,[2,31],0,0,[],0), (49,3,[2,37],1160,3,[2,5],366), (253,7,[2,3,5],0,5,[2,3],0), (1780,3,[2,31,103],16464,3,[2,41],282),
    (12,5,[2,3,7],988,5,[2],24), (25,11,[2,3],0,7,[2,3],268), (1522,3,[2,13],3226,2,[2,13],674), (36,17,[2,3],203,13,[2,3],209)
  ]

private theorem c16_ok : checkChunk 1321 c16 = true := rfl

private def c17 : List Entry :=
  [
    (1428,5,[2,3,29],873,19,[2],402), (1,3,[2,11],1784,0,[],0), (165,7,[2],150,2,[2,3,89],640), (240,11,[2,3],279,14,[2,3],0),
    (340,6,[2,5],35,6,[2,5],106), (273,5,[2,3],562,19,[2,3],336), (2536,5,[2,3],4674,5,[2],131), (817,3,[2,7],762,3,[2,19],222),
    (594,7,[2,3],436,2,[2,3],184), (1,14,[2,3],0,0,[],0), (448,3,[2,7],1002,6,[2,7],234), (272,3,[2,7],196,5,[2],732),
    (60,29,[2,3],388,7,[2,3],147), (274,3,[2,23],249,2,[2,5,97],0), (76,6,[2,5],107,6,[2,5],948), (408,5,[2],940,19,[2,3],0),
    (1588,6,[2,5,11],4008,3,[2],630), (985,3,[2,7,19],861,3,[2],804), (379,2,[2,3],323,19,[2,3],92), (445,2,[2,5,73],5480,7,[2,5],88)
  ]

private theorem c17_ok : checkChunk 1341 c17 = true := rfl

private def c18 : List Entry :=
  [
    (708,11,[2,3],552,23,[2,3],190), (753,7,[2,3],128,5,[2,3],123), (496,3,[2,31],105,3,[2,31],114), (104,3,[2,13],1488,11,[2,3],30),
    (30,19,[2,3],232,2,[2,3,5],3), (520,3,[2,131],504,3,[2,193],258), (232,3,[2,23],171,3,[2,13],0), (1,5,[2],52,0,[],0),
    (652,3,[2,89],1186,3,[2,13],0), (76,3,[2,5],51,3,[2,5],0), (760,11,[2,3],852,7,[2,3],61), (337,3,[2,7,43],4334,3,[2,7],183),
    (300,11,[2,3],201,14,[2,3],244), (100,7,[2,3,5],0,7,[2],412), (376,3,[2,5],1398,17,[2,5],890), (65,3,[2,7],164,11,[2,3],0),
    (1,2,[2,3],0,0,[],0), (265,3,[2,53],8,3,[2,7],29), (184,3,[2,23],544,3,[2,5,23],0), (1,7,[2,3],552,0,[],0)
  ]

private theorem c18_ok : checkChunk 1361 c18 = true := rfl

private def c19 : List Entry :=
  [
    (238,3,[2],382,2,[2,67],147), (318,11,[2,3,5],113,2,[2,3],0), (37,5,[2,3],354,2,[2,3],864), (232,3,[2,89],472,3,[2,17],196),
    (261,7,[2,3],0,2,[2,3],214), (28,5,[2,3],646,11,[2,3],904), (88,3,[2],143,3,[2,31],1658), (641,3,[2,31],136,13,[2,3],173),
    (1950,7,[2],29696,2,[2,3,5],100), (1,3,[2,5],120,0,[],0), (260,3,[2,13,23],440,7,[2,3],189), (193,14,[2,3],528,5,[2,3],312),
    (286,3,[2,23],341,2,[2,41],94), (140,11,[2,5],0,19,[2,3],276), (280,11,[2,3],736,19,[2,3],276), (253,2,[2,11],324,3,[2,11],922),
    (1,2,[2,11],156,0,[],0), (361,5,[2,3,7],904,5,[2,3],106), (154,3,[2,7],518,10,[2,5,7],302), (561,13,[2,3],135,26,[2,3],81)
  ]

private theorem c19_ok : checkChunk 1381 c19 = true := rfl

private def c20 : List Entry :=
  [
    (228,5,[2,3],239,7,[2,3],348), (2116,3,[2,23,73],15162,3,[2,23],208), (485,3,[2,79],1756,2,[2,3],928), (280,13,[2,3],852,13,[2],356),
    (676,3,[2,5],736,3,[2,5],668), (70,3,[2,7],122,2,[2,7],190), (256,5,[2],250,5,[2],314), (496,3,[2,7],1288,3,[2,11],162),
    (100,3,[2],0,3,[2,5,37],0), (1956,13,[2,3],4522,13,[2,3],79), (103,5,[2,7,17],213,3,[2,17],33), (133,10,[2,5],198,3,[2,59],286),
    (262,5,[2,3],268,2,[2,3,47],544), (580,3,[2,5],16,3,[2,5],342), (376,3,[2,5],358,6,[2,5],220), (193,10,[2,3],388,13,[2,3],198),
    (1,2,[2,13],388,0,[],0), (660,23,[2,3],469,13,[2,3],0), (664,11,[2,3],1566,7,[2,3],49), (1138,6,[2,5,29],458,2,[2,43],136)
  ]

private theorem c20_ok : checkChunk 1401 c20 = true := rfl

private def c21 : List Entry :=
  [
    (308,10,[2,7,13],1184,23,[2],127), (352,10,[2,3],432,7,[2,3],185), (646,3,[2,83],286,2,[2,79],218), (2080,3,[2,5],545,3,[2],388),
    (1276,17,[2,3,5],1786,13,[2],344), (805,2,[2,11,23],460,3,[2,23],0), (8,3,[2,5],47,5,[2],470), (961,5,[2,3],0,5,[2,3],106),
    (580,12,[2,5,7],405,3,[2,5],320), (1538,3,[2,5],1274,2,[2,3],65), (1360,11,[2,3],301,13,[2,3],220), (1,3,[2],34,0,[],0),
    (1140,11,[2,3],1246,13,[2,3],67), (217,10,[2,3,7],460,5,[2],0), (370,6,[2,5],2226,2,[2,5,41],0), (368,3,[2,29],287,7,[2,3],150),
    (628,7,[2,3,5],360,5,[2,3],124), (970,3,[2,59],226,2,[2,139],448), (207,5,[2,3],378,5,[2,3],178), (160,13,[2,3],1470,7,[2,3],99)
  ]

private theorem c21_ok : checkChunk 1421 c21 = true := rfl

private def c22 : List Entry :=
  [
    (1450,3,[2,11,13],11792,2,[2,37],105), (1,3,[2,7],416,0,[],0), (712,5,[2,3],2040,11,[2,3],1302), (190,6,[2,5],157,3,[2,5,19],52),
    (40,3,[2,5],158,3,[2,5],39), (48,13,[2,3,7],150,7,[2,3],111), (16,3,[2,17],1634,3,[2,7],290), (1,3,[2],247,0,[],0),
    (180,11,[2],626,7,[2,3,5],232), (1,6,[2,5],0,0,[],0), (368,3,[2,53],202,11,[2,3],1174), (136,5,[2,3],219,10,[2,3],190),
    (316,3,[2,47],344,3,[2,11],164), (1052,3,[2,31],1294,5,[2,3],92), (610,7,[2,3],376,7,[2,3,5],288), (190,3,[2,7],50,3,[2,7,11],166),
    (92,3,[2,47],352,5,[2,3],73), (1,5,[2,3],0,0,[],0), (157,3,[2,7],324,2,[2,47],96), (145,3,[2,5],85,3,[2,5],58)
  ]

private theorem c22_ok : checkChunk 1441 c22 = true := rfl

private def c23 : List Entry :=
  [
    (685,7,[2,3,31],1168,6,[2,3],57), (1,3,[2,17],0,0,[],0), (1,2,[2,7],166,0,[],0), (1665,11,[2,3,5],1028,7,[2],342),
    (268,3,[2,5],249,3,[2],166), (450,7,[2,3],129,6,[2,3,7],106), (1,2,[2,3],0,0,[],0), (97,3,[2,37],478,3,[2],50),
    (357,10,[2,3],354,2,[2,3,7],670), (36,17,[2,3,5],73,11,[2],100), (658,3,[2,11],778,2,[2,29,79],0), (1,3,[2],0,0,[],0),
    (325,19,[2,3],106,2,[2,3,97],0), (460,3,[2,5,7],0,3,[2,5],180), (216,7,[2,3],194,11,[2,3],214), (328,5,[2,3],900,19,[2,3],158),
    (748,3,[2,5],405,3,[2,19],230), (17,3,[2,17],332,13,[2,3],136), (204,7,[2,3],133,23,[2,3,5],318), (1,3,[2],175,0,[],0)
  ]

private theorem c23_ok : checkChunk 1461 c23 = true := rfl

private def c24 : List Entry :=
  [
    (68,3,[2,7],61,7,[2,3,41],324), (1276,5,[2,3],799,10,[2,3],148), (106,3,[2,53],32,2,[2,23,41],0), (72,5,[2,3],195,5,[2,3],68),
    (100,13,[2,3],226,7,[2,3],141), (1468,3,[2,41],4974,3,[2,23],234), (32,3,[2],167,5,[2],38), (6,5,[2,3],330,2,[2,3,17],346),
    (55,11,[2,5,47],1358,3,[2,5],290), (260,3,[2,5],630,11,[2,3],580), (165,7,[2,3],257,6,[2,3,89],0), (2158,3,[2,5,11,17],13578,2,[2,47],0),
    (1125,14,[2,3],574,2,[2,3],0), (1044,13,[2,3],2040,13,[2],89), (2176,3,[2,5],3992,6,[2,5],348), (78,5,[2],114,2,[2,3,11],87),
    (532,5,[2],1376,5,[2,3,7],250), (595,7,[2,7],597,2,[2,7],74), (152,3,[2,13],650,5,[2],1920), (721,13,[2,3,5],0,29,[2,3],270)
  ]

private theorem c24_ok : checkChunk 1481 c24 = true := rfl

private def c25 : List Entry :=
  [
    (1180,3,[2,41],4078,3,[2,53],472), (226,3,[2,7],1310,2,[2,73],47), (406,5,[2,3],315,2,[2,3],0), (37,2,[2,53],136,3,[2,17],1508),
    (1060,6,[2,5],1090,3,[2,5],0), (25,33,[2,3,17],1186,7,[2],28), (2443,2,[2,5,11,29],2689,5,[2,11,13],926), (1,3,[2,13],0,0,[],0),
    (174,11,[2,3],78,2,[2,3],125), (595,11,[2,5,31],196,3,[2,5],478), (1098,10,[2,3],2380,2,[2,3,7],83), (46,5,[2],114,5,[2,3,13],0),
    (1,3,[2,17],984,0,[],0), (420,17,[2,3,5],11,11,[2,3],180), (1720,17,[2,3,5],1978,13,[2],430), (583,2,[2,7,37],443,2,[2,13,23],518),
    (552,5,[2,3],151,5,[2,3,23],594), (25,7,[2,3],166,7,[2,3],202), (49,2,[2,7],149,2,[2,5],1076), (256,15,[2,5],184,6,[2,5],121)
  ]

private theorem c25_ok : checkChunk 1501 c25 = true := rfl

private def c26 : List Entry :=
  [
    (450,11,[2,3],0,2,[2,3],316), (292,3,[2,31],496,5,[2,7,11],60), (195,2,[2,3,7],870,7,[2,3],298), (520,7,[2,3],20,11,[2],1206),
    (553,2,[2,5,7],570,2,[2,7],654), (1945,3,[2,11,13],5942,3,[2],115), (678,23,[2,3],441,2,[2,3,23],754), (1012,3,[2,11,41],3386,3,[2,11,67],0),
    (485,6,[2,5],486,2,[2,3],113), (81,7,[2],155,7,[2,3,5],102), (340,3,[2,7,127],0,3,[2,13,61],0), (2808,7,[2],7876,7,[2,3],127),
    (6,7,[2,3,31],0,2,[2,3],80), (1060,3,[2,5,47],1992,3,[2],186), (320,3,[2,5],0,11,[2,3],0), (1153,5,[2,3],896,11,[2],135),
    (1,2,[2,29],0,0,[],0), (377,5,[2,61],297,14,[2,3],844), (232,5,[2,3],1548,5,[2],0), (76,3,[2,5],468,3,[2,5],176)
  ]

private theorem c26_ok : checkChunk 1521 c26 = true := rfl

private def c27 : List Entry :=
  [
    (268,3,[2,67],2048,3,[2,67],1026), (436,5,[2,3,13],1222,5,[2,3],336), (1150,3,[2,137],249,2,[2,7,61],1262), (2305,3,[2,5],978,3,[2],113),
    (148,14,[2,3],504,5,[2,3,19],400), (1780,3,[2,71],2776,3,[2,13],0), (136,3,[2,17],45,3,[2,17],352), (376,7,[2,3],486,5,[2,3],63),
    (214,3,[2,19],17,2,[2,5,11],199), (473,6,[2,5,11],640,5,[2],818), (1120,13,[2,3],693,11,[2,3],65), (352,3,[2,23],2668,3,[2,7],532),
    (860,3,[2,71],895,17,[2,3],0), (465,7,[2],566,7,[2,3,5],18), (160,3,[2,5],0,3,[2,5],366), (353,3,[2,73],1066,7,[2],27),
    (522,10,[2,3],483,6,[2,3],208), (607,5,[2,7,11],222,2,[2,47],124), (412,3,[2,83],156,3,[2,53],298), (400,13,[2,3],121,7,[2,3],20)
  ]

private theorem c27_ok : checkChunk 1541 c27 = true := rfl

private def c28 : List Entry :=
  [
    (28,5,[2,7,11],400,3,[2,7],205), (156,5,[2,3],658,5,[2,3],760), (280,11,[2,3],342,11,[2],0), (1240,3,[2,5,23],1936,3,[2],232),
    (945,2,[2,3],786,2,[2,3],0), (568,7,[2,3],448,7,[2,3],282), (832,3,[2,73],0,3,[2],446), (1,3,[2],0,0,[],0),
    (244,13,[2,3],41,7,[2,3,5],202), (1,6,[2,5],248,0,[],0), (423,3,[2,3,7,13],381,13,[2,3,11],94), (648,7,[2,3,5],192,5,[2,3],97),
    (1135,11,[2,47,97],5794,3,[2,17],30), (49,3,[2,7],193,3,[2,5],26), (1378,14,[2,3],987,2,[2,3],0), (208,3,[2],163,3,[2],0),
    (148,3,[2,5],306,3,[2,41],0), (100,11,[2,3],207,11,[2,3,7],208), (1342,5,[2,7,71],372,2,[2,67],0), (1,3,[2,5],1440,0,[],0)
  ]

private theorem c28_ok : checkChunk 1561 c28 = true := rfl

private def c29 : List Entry :=
  [
    (430,19,[2,3],442,2,[2,3,19],49), (2632,3,[2,7,71],1501,3,[2,7,11],0), (252,11,[2,3],0,19,[2,3],250), (544,7,[2,3],576,11,[2,3],282),
    (820,3,[2,5],103,3,[2,5],298), (793,5,[2,7,13],444,3,[2],0), (847,3,[2,3,61],561,5,[2,3],190), (1126,3,[2,11,13],1732,3,[2,7],96),
    (1502,3,[2,71],2230,2,[2,3],89), (100,22,[2,3,5],172,14,[2,3],161), (2290,6,[2,11,67],4356,2,[2,23,97],0), (1,3,[2],175,0,[],0),
    (172,5,[2,3],420,14,[2,3],280), (862,3,[2,11,29],454,2,[2,71],97), (1858,3,[2,5],20220,2,[2,59],208), (408,5,[2,3,41],1740,7,[2],568),
    (46,3,[2,13],358,2,[2,47],112), (1,3,[2,17],0,0,[],0), (64,43,[2,3],694,13,[2,3],0), (1576,3,[2,5,13],4482,3,[2,5],0)
  ]

private theorem c29_ok : checkChunk 1581 c29 = true := rfl

private def c30 : List Entry :=
  [
    (1700,3,[2,11,53],0,7,[2,3],84), (1,11,[2,3],144,0,[],0), (1312,3,[2,73,83],0,3,[2,61],562), (65,3,[2],0,7,[2,3,5],700),
    (253,7,[2,3,5],166,2,[2,3],310), (898,3,[2,19],826,3,[2,7,17],100), (176,3,[2,13],180,5,[2,3],63), (1680,17,[2,3],2124,11,[2],22),
    (220,3,[2,5],1820,3,[2,5],102), (1,3,[2,5],320,0,[],0), (63,5,[2,3],162,11,[2,3],0), (1432,3,[2,43],22730,3,[2,29],980),
    (1741,3,[2,17],1497,2,[2,7],71), (60,7,[2,3],840,7,[2,3],358), (1576,3,[2,5],1716,6,[2,5],256), (993,5,[2,3],1260,13,[2,3],54),
    (252,10,[2,3,7],188,5,[2],189), (292,3,[2,19],0,3,[2,7,11],948), (584,3,[2,23],258,17,[2,3],654), (1,37,[2,3],0,0,[],0)
  ]

private theorem c30_ok : checkChunk 1601 c30 = true := rfl

private def c31 : List Entry :=
  [
    (718,3,[2,103],2190,2,[2,11,19],718), (116,3,[2,7],366,5,[2,3],316), (127,3,[2,3,11],103,7,[2],664), (112,3,[2,7],0,3,[2,7],0),
    (148,3,[2],94,3,[2,59],782), (273,10,[2,3],49,23,[2,3],424), (1216,3,[2,11,41],4406,3,[2,7],0), (56,3,[2],0,15,[2,3,11],628),
    (55,3,[2,3],0,7,[2,3],652), (301,2,[2,5],1912,3,[2,5],53), (175,7,[2,7],446,3,[2,7],1396), (46,5,[2,3],18,2,[2,3,23],96),
    (1,2,[2,23],808,0,[],0), (74,3,[2],248,17,[2,3,5],808), (1951,3,[2,3,5],197,7,[2],170), (1120,3,[2,11,53],1862,3,[2,37],476),
    (1956,15,[2,3,7],246,5,[2],236), (82,5,[2,3],1558,6,[2,3],586), (55,11,[2,5,7],70,3,[2,5],392), (1,3,[2],32,0,[],0)
  ]

private theorem c31_ok : checkChunk 1621 c31 = true := rfl

private def c32 : List Entry :=
  [
    (2668,5,[2,3,37],79,17,[2],96), (2332,3,[2,23,53],6636,3,[2,53],0), (1240,3,[2,31],9284,3,[2,31],902), (225,14,[2,3,5],86,7,[2],0),
    (1276,3,[2,5],4512,6,[2,5],220), (108,31,[2,3],238,22,[2,3],180), (288,7,[2,3],936,5,[2,3],1008), (697,3,[2,17],1412,3,[2,17],0),
    (800,6,[2,5],3648,11,[2,3],256), (25,19,[2,3,5],570,11,[2],195), (1000,3,[2],1398,3,[2,7],182), (1,3,[2,7],344,0,[],0),
    (580,11,[2,3,7],347,7,[2],153), (460,3,[2,5],3676,3,[2,5],15), (2888,3,[2,5],8766,5,[2,3],280), (1038,5,[2],520,2,[2,3,47],370),
    (868,6,[2,5,59],3830,3,[2,61],74), (81,5,[2],227,5,[2,3,17],600), (280,11,[2,3],0,13,[2,3],0), (646,3,[2,5],405,2,[2,5,79],52)
  ]

private theorem c32_ok : checkChunk 1641 c32 = true := rfl

private def c33 : List Entry :=
  [
    (93,5,[2,3,97],0,2,[2,3],149), (388,13,[2,3,5],225,5,[2,3],0), (202,3,[2,7],197,2,[2,79],61), (197,2,[2,59],86,10,[2,3,19],358),
    (136,23,[2,3],712,13,[2,3],28), (3328,3,[2,29,47],124,3,[2,389],446), (1032,5,[2],3390,5,[2,3],112), (232,7,[2,3],400,7,[2,3],286),
    (715,7,[2,5],427,3,[2,5],180), (1,3,[2,5],288,0,[],0), (820,13,[2,3,11],3034,7,[2,3],492), (16,3,[2],148,3,[2],7),
    (270,7,[2,3],460,6,[2,3],286), (60,26,[2,3,5],130,7,[2],142), (1,2,[2,5],1988,0,[],0), (850,3,[2,7,61],564,2,[2,11],400),
    (78,11,[2,3],49,2,[2,3],113), (721,3,[2,11],198,3,[2,53],326), (37,3,[2],148,2,[2,13],102), (1,13,[2],784,0,[],0)
  ]

private theorem c33_ok : checkChunk 1661 c33 = true := rfl

private def c34 : List Entry :=
  [
    (685,3,[2,7,13],0,2,[2,11],298), (268,3,[2,5,11],212,3,[2],112), (1032,5,[2,3,7],657,11,[2],440), (232,3,[2,17],1556,3,[2,19],840),
    (78,14,[2,3],0,5,[2,3,43],0), (25,7,[2,3,31],564,7,[2],706), (496,3,[2,47],3612,3,[2,13],136), (1120,3,[2,37],974,3,[2,29],344),
    (1255,6,[2,3,5],767,7,[2],222), (418,6,[2,5],906,2,[2,7,19],338), (328,3,[2,7],232,3,[2,47],260), (352,7,[2,3],574,5,[2,3],412),
    (340,3,[2,61],0,3,[2],438), (124,3,[2,7],274,3,[2,5],288), (708,7,[2,3,5],1362,5,[2,3],0), (1153,3,[2,31],2660,3,[2],216),
    (548,3,[2],688,5,[2,3,7],274), (97,5,[2,3],34,17,[2,3,13],618), (2920,3,[2,5,83],7798,6,[2,5],240), (118,3,[2],1968,2,[2,7,11],234)
  ]

private theorem c34_ok : checkChunk 1681 c34 = true := rfl

private def c35 : List Entry :=
  [
    (805,59,[2,3],188,6,[2,3,7],232), (436,3,[2,97],106,3,[2],300), (80,3,[2],90,7,[2],253), (1744,23,[2,3],1779,11,[2],90),
    (538,3,[2,5],0,2,[2,67],254), (1903,2,[2,37,41],2756,2,[2,47],181), (867,5,[2,3,13],390,5,[2,3],162), (427,5,[2,7,61],2562,2,[2,7],1160),
    (1895,19,[2,5,43],1390,13,[2],654), (1233,7,[2,3],0,5,[2,3],978), (808,3,[2,7,67],3672,3,[2,11],143), (361,3,[2,53],385,3,[2,97],1476),
    (295,11,[2,3,11],0,7,[2],384), (49,3,[2,7],1088,3,[2,5],166), (55,11,[2,5],500,6,[2,5],99), (408,5,[2,3],2134,13,[2,3],92),
    (868,6,[2,5,17],5450,3,[2,17],0), (36,5,[2,3],0,10,[2,3],1870), (117,5,[2,3],678,2,[2,3],80), (2776,3,[2,5,7],1878,3,[2,5],370)
  ]

private theorem c35_ok : checkChunk 1701 c35 = true := rfl

private def c36 : List Entry :=
  [
    (700,3,[2,7],3502,11,[2,7],406), (3228,11,[2,3,5],215,5,[2],181), (1495,7,[2,29,59],2278,3,[2,47],518), (184,3,[2,23],2792,3,[2,5],137),
    (1765,11,[2],7982,2,[2,3,5],232), (145,3,[2,7],318,3,[2,13],80), (216,5,[2,3],318,7,[2,3],354), (81,5,[2,3],396,31,[2,3],238),
    (247,5,[2,13],64,6,[2,13],0), (1610,3,[2,5],2820,2,[2,3],105), (520,7,[2,3],274,7,[2,3],45), (136,3,[2],990,3,[2,29],412),
    (1020,43,[2,3,7],1170,7,[2,3],238), (1474,13,[2],6394,6,[2,3,5],107), (1168,3,[2,5],2418,3,[2],189), (940,3,[2,29,37],3082,3,[2,11],764),
    (1,2,[2,3],312,0,[],0), (136,3,[2,83],10,3,[2,29],166), (424,3,[2,47],1238,3,[2,5],690), (1,11,[2,3],288,0,[],0)
  ]

private theorem c36_ok : checkChunk 1721 c36 = true := rfl

private def c37 : List Entry :=
  [
    (268,3,[2,67],934,3,[2,7,19],634), (73,6,[2,5,7],124,3,[2,31],828), (2976,10,[2,3],2867,5,[2],0), (187,5,[2,53,59],0,2,[2,7],138),
    (2628,7,[2,3],2279,7,[2,3],430), (568,10,[2,3],507,22,[2,3],678), (1072,3,[2,73],376,3,[2,11],106), (72,5,[2,3,11],0,11,[2],0),
    (172,7,[2,3],402,11,[2,3],202), (76,3,[2,5],602,6,[2,5],139), (138,5,[2,3],25,2,[2,3],0), (1,5,[2],84,0,[],0),
    (1087,5,[2,17,239],4382,6,[2,7],352), (837,2,[2,3],190,5,[2,3],144), (730,14,[2,3],10686,2,[2,3],0), (385,3,[2,7],6,3,[2,7],218),
    (476,3,[2],328,10,[2,3],820), (2020,37,[2,3,47],6708,7,[2],115), (724,3,[2,13,43],1640,3,[2,5],75), (1,3,[2],0,0,[],0)
  ]

private theorem c37_ok : checkChunk 1741 c37 = true := rfl

private def c38 : List Entry :=
  [
    (580,34,[2,3],97,13,[2,3,11],144), (226,3,[2,89],84,2,[2,7,23],234), (45,17,[2,3],58,2,[2,3],165), (82,5,[2,3],394,2,[2,3],0),
    (100,3,[2,5,17],1230,3,[2,5],488), (1348,3,[2,11],1536,3,[2,19],504), (253,13,[2,3,5],580,6,[2,3],68), (1,3,[2],199,0,[],0),
    (1332,5,[2],1244,5,[2,3,7],288), (25,7,[2,3],56,7,[2,3],322), (760,3,[2,11],235,3,[2,11],278), (568,6,[2,5,13],420,3,[2,73],0),
    (252,5,[2],236,19,[2,3],222), (2425,11,[2,5,7],395,3,[2,5],0), (96,11,[2],162,7,[2],67), (2400,7,[2,3],955,7,[2],39),
    (322,3,[2,7],107,2,[2,7],149), (977,3,[2],1904,11,[2,3,13],340), (232,5,[2],1654,5,[2,3],134), (760,3,[2,5],115,3,[2,5],128)
  ]

private theorem c38_ok : checkChunk 1761 c38 = true := rfl

private def c39 : List Entry :=
  [
    (1468,3,[2,89],1626,3,[2,7],506), (487,2,[2,3],1152,2,[2,3],270), (2860,3,[2,7],2700,6,[2,67],112), (232,3,[2,53],720,3,[2,37],548),
    (70,13,[2,3],562,2,[2,3,5],69), (1708,3,[2,19,73],2762,3,[2,11],216), (1258,6,[2,5],108,2,[2,79],192), (472,10,[2,3],0,11,[2,3],342),
    (190,3,[2,5],502,3,[2,5,43],496), (476,3,[2],89,11,[2,3,5],0), (1395,10,[2,3],433,7,[2,3],21), (1792,3,[2,7],896,3,[2],262),
    (37,3,[2,47],0,2,[2,17],498), (649,29,[2,3,37],0,17,[2,3],80), (2056,3,[2,5],1276,3,[2,5],91), (993,5,[2,3,7],13414,7,[2],280),
    (36,5,[2,3,29],780,13,[2,3],348), (652,3,[2,31],1224,3,[2,13],53), (522,5,[2],692,5,[2,3],300), (225,13,[2,3],454,13,[2,3],1440)
  ]

private theorem c39_ok : checkChunk 1781 c39 = true := rfl

private def c40 : List Entry :=
  [
    (868,3,[2,37],994,3,[2,47],420), (593,3,[2],3972,5,[2,3,7],276), (280,11,[2],502,11,[2,3],1266), (364,3,[2,11],684,3,[2,5,11],0),
    (308,6,[2,5,7],536,5,[2],233), (3268,7,[2,3,43],1872,7,[2],197), (928,3,[2,5],234,3,[2],75), (80,3,[2,83],2246,21,[2,3],2236),
    (1404,17,[2,3,83],5610,11,[2],240), (1276,3,[2,5,7],1946,6,[2,5],108), (233,2,[2,11],17,2,[2,3],214), (1,5,[2,3],336,0,[],0),
    (421,3,[2,7],670,2,[2,7,11],63), (17,3,[2,11],234,5,[2,3],994), (768,21,[2,3],1668,5,[2,3],268), (73,5,[2,7],0,3,[2,19],54),
    (2132,3,[2,17],263,7,[2,3],198), (412,5,[2,3],1074,7,[2,3],262), (112,5,[2,7],410,3,[2,7],0), (248,3,[2,5],220,5,[2,3],181)
  ]

private theorem c40_ok : checkChunk 1801 c40 = true := rfl

private def c41 : List Entry :=
  [
    (1765,7,[2,3],1030,2,[2,3,11],838), (466,3,[2,37],4556,2,[2,13],398), (416,3,[2,7],314,10,[2,3],165), (64,13,[2],518,17,[2],266),
    (1,2,[2,5],328,0,[],0), (28,3,[2,7],324,3,[2,7],540), (28,17,[2,3],246,10,[2,3],208), (1342,3,[2,23],6870,2,[2,7,19],158),
    (32,3,[2,31],100,5,[2,3,31],570), (1,11,[2,3,5],120,0,[],0), (103,5,[2,7,53],0,3,[2,31],276), (142,3,[2,31],1746,2,[2,7],828),
    (280,19,[2,3,7],292,13,[2,3],116), (220,7,[2,5],358,3,[2,5],0), (1728,11,[2,3],2266,7,[2,3],0), (145,7,[2,3],0,11,[2,3],87),
    (2473,2,[2,5,11,67],9102,2,[2,7,29],378), (690,14,[2,3],299,2,[2,3],306), (2592,5,[2,3,89],31116,5,[2,3],220), (196,3,[2,5,7],265,3,[2,5,7],110)
  ]

private theorem c41_ok : checkChunk 1821 c41 = true := rfl

private def c42 : List Entry :=
  [
    (188,3,[2,67],440,7,[2],235), (273,55,[2,3],238,10,[2,3],336), (1,2,[2,19],744,0,[],0), (190,3,[2,5],1550,2,[2,5,17],422),
    (268,11,[2],0,5,[2,3,17],574), (898,3,[2,13],332,2,[2,7,13],5), (298,3,[2],496,2,[2,53],151), (897,11,[2,3],861,11,[2],124),
    (124,3,[2,23],165,3,[2,5],0), (116,3,[2,5],239,21,[2,3,5],588), (1240,11,[2,3],959,11,[2],0), (358,3,[2,5,19],3308,2,[2,11,47],1342),
    (116,3,[2,7],406,10,[2,3],522), (892,5,[2,3],3654,5,[2,3],256), (1885,6,[2,5,29],1172,2,[2,5],0), (240,19,[2,3],0,7,[2,3],202),
    (96,10,[2,3],192,13,[2,3,29],12), (25,3,[2,37],221,3,[2],0), (95,13,[2,5],210,7,[2,3],45), (385,23,[2,3],0,13,[2,3],171)
  ]

private theorem c42_ok : checkChunk 1841 c42 = true := rfl

private def c43 : List Entry :=
  [
    (2698,5,[2,7,19,67],61642,3,[2,13,19],526), (196,3,[2,7],400,3,[2,7],126), (1936,5,[2,3],13650,5,[2],28), (730,6,[2,5],0,3,[2,5,47],0),
    (2220,22,[2,3,5],1152,13,[2],260), (3345,11,[2,3,7],930,7,[2,3],328), (496,3,[2,37],54,3,[2,23],103), (865,3,[2,31],57,3,[2],67),
    (100,13,[2,3,5],340,7,[2,3],221), (73,3,[2,5,23],326,6,[2,59],1464), (3488,3,[2,53],17058,7,[2],336), (288,11,[2,3],0,5,[2],156),
    (1615,7,[2,7,13,43],6654,3,[2,131],1316), (25,12,[2,5,7],116,3,[2],156), (501,7,[2,3,5],0,2,[2,3],432), (148,3,[2,7],262,3,[2,7],280),
    (132,10,[2,3,7],213,5,[2],69), (276,5,[2,3,37],900,5,[2],0), (1360,3,[2,5],1355,3,[2,5],1552), (36,11,[2,3],100,13,[2,3],28)
  ]

private theorem c43_ok : checkChunk 1861 c43 = true := rfl

private def c44 : List Entry :=
  [
    (595,2,[2,3,11],880,37,[2,3],148), (316,3,[2,17,31],0,3,[2,11],0), (856,3,[2,79],4386,3,[2,17],2054), (1464,7,[2],6846,13,[2,3],858),
    (976,3,[2,5,13],1786,6,[2,5],0), (250,3,[2,13,37],0,2,[2,7],134), (48,11,[2,3],652,5,[2,3],140), (1,3,[2],0,0,[],0),
    (220,3,[2,5,7],192,3,[2,5],24), (973,2,[2,3],760,5,[2,3],654), (160,3,[2,7],10,3,[2,47],192), (1,3,[2,11],0,0,[],0),
    (172,5,[2,3],784,17,[2,3],77), (49,3,[2,31],330,3,[2,5],0), (1008,11,[2,3,5],3786,10,[2,3],123), (2145,17,[2,3],957,17,[2,3],29),
    (52,3,[2],506,5,[2,13],181), (80,3,[2,29],33,11,[2,3],594), (1080,7,[2,3,5],2206,7,[2],153), (1,3,[2,5],0,0,[],0)
  ]

private theorem c44_ok : checkChunk 1881 c44 = true := rfl

private def c45 : List Entry :=
  [
    (1460,3,[2,17],3746,7,[2,3],262), (28,13,[2,3],34,10,[2,3,13],132), (1,2,[2,11],404,0,[],0), (112,3,[2,7],81,3,[2,7],141),
    (280,17,[2,3,5],208,19,[2,3],194), (1180,3,[2,73],524,3,[2,29],618), (792,5,[2,3],638,5,[2,3],70), (90,13,[2,3],528,2,[2,3],690),
    (820,6,[2,5],179,6,[2,5],82), (98,3,[2],118,15,[2,3,7],0), (208,5,[2,3],294,14,[2,3],298), (1537,3,[2,13],1022,3,[2],236),
    (2620,3,[2,37],10688,3,[2,13],32), (1369,7,[2,3,79],2788,11,[2],0), (376,13,[2,5],3770,3,[2,5],1148), (568,3,[2,19],1908,3,[2,71],0),
    (126,5,[2],106,2,[2,3,7],219), (3346,3,[2,7],1807,3,[2,7],134), (42,5,[2,3],203,5,[2,3],112), (126,11,[2],0,2,[2,3,5],155)
  ]

private theorem c45_ok : checkChunk 1901 c45 = true := rfl

private def c46 : List Entry :=
  [
    (508,3,[2,11,17],2652,3,[2,41],1712), (81,5,[2,3],262,5,[2,3,23],694), (232,7,[2,3],964,7,[2],25), (1345,3,[2,5],286,3,[2,5],286),
    (1,2,[2,5],928,0,[],0), (100,31,[2,3],358,7,[2,3],267), (511,5,[2,37,97],5790,3,[2],154), (1936,3,[2,23],2424,3,[2],0),
    (820,17,[2,3],489,19,[2,3],1164), (436,3,[2],234,3,[2,5,7],0), (238,3,[2,7],93,2,[2,7],14), (136,5,[2,3],279,5,[2,3],249),
    (1900,3,[2,53],1539,3,[2,61],830), (220,3,[2,5],576,3,[2,5],208), (1,2,[2,3],215,0,[],0), (385,3,[2,11],1298,3,[2],229),
    (508,6,[2,5,7],0,3,[2],58), (105,11,[2,3,7],0,13,[2,3],191), (40,3,[2],118,3,[2,5],300), (321,11,[2],265,21,[2,3,5],828)
  ]

private theorem c46_ok : checkChunk 1921 c46 = true := rfl

private def c47 : List Entry :=
  [
    (1255,3,[2,3,89],1433,7,[2,3],198), (2353,3,[2,5],1495,3,[2,19],91), (1630,3,[2,7],14442,2,[2,59],31), (574,13,[2,3],44,2,[2,3,5],227),
    (340,3,[2,5],222,6,[2,5],212), (658,3,[2,7],406,2,[2,7],130), (2872,5,[2,3],3226,5,[2,3],0), (457,3,[2,71],290,3,[2,11,53],0),
    (852,21,[2,3,29],1356,5,[2],94), (2578,13,[2,3],6888,2,[2,3,31],250), (928,3,[2,7,11],1342,3,[2,43],776), (18,7,[2,3],1942,6,[2,3],300),
    (172,5,[2,3],0,19,[2,3],154), (1252,3,[2,7],594,3,[2,29],30), (520,3,[2,5],223,3,[2,5],298), (1185,7,[2,3],2032,39,[2,3],766),
    (277,3,[2,47],742,3,[2,31],0), (210,23,[2,3],88,2,[2,3,11],360), (1290,7,[2,3],897,2,[2,3,5],220), (2128,3,[2,5],22618,3,[2],32)
  ]

private theorem c47_ok : checkChunk 1941 c47 = true := rfl

private def c48 : List Entry :=
  [
    (765,11,[2,3],201,2,[2,3],185), (1,5,[2,3],216,0,[],0), (871,5,[2,7,11,13],388,3,[2,13],77), (177,5,[2,3],1158,5,[2,3],12),
    (141,7,[2,3,5],165,2,[2,3],0), (388,6,[2,7,31],3082,3,[2],262), (1472,3,[2,17],0,10,[2,3],57), (2080,7,[2,3,23],21810,7,[2,3],988),
    (340,6,[2,5],520,7,[2,5],270), (1026,7,[2,3],11,2,[2,3],358), (28,5,[2,3],358,13,[2,3],109), (88,3,[2,5,7],450,3,[2,29],262),
    (2951,5,[2,23,61],10978,5,[2,3],136), (204,11,[2],482,11,[2,3,5],96), (2200,3,[2,5],1529,3,[2,5],1952), (345,7,[2,3,29],844,7,[2,3],168),
    (192,10,[2,3,7],306,10,[2,3],1470), (337,3,[2],1020,3,[2,29],182), (120,7,[2],0,7,[2,3,5],0), (321,7,[2],0,29,[2,3,5],468)
  ]

private theorem c48_ok : checkChunk 1961 c48 = true := rfl

private def c49 : List Entry :=
  [
    (190,3,[2,7],246,2,[2,7,53],712), (348,7,[2],343,5,[2,3,7],1002), (1152,10,[2,3],548,7,[2],148), (1537,3,[2,67],3106,3,[2],914),
    (245,6,[2,5],271,2,[2,3,5],275), (1105,11,[2,3],2254,14,[2,3,11],466), (2311,5,[2,29,71],4070,3,[2,23],324), (277,2,[2,73],239,3,[2,31],204),
    (2350,7,[2,3],22690,2,[2,3],286), (520,6,[2,5,37],978,3,[2,5,19],156), (150,31,[2,3],10,2,[2,3,13],83), (1,5,[2],37,0,[],0),
    (70,3,[2],83,2,[2,59],128), (44,3,[2,61],416,7,[2,3],820), (1048,22,[2,3],1062,7,[2,3],139), (3265,3,[2,311],38382,3,[2,53],0),
    (261,5,[2,3],125,5,[2,3,11],135), (351,3,[2,3],868,2,[2,3],1684), (1000,6,[2,5],495,6,[2,5],996), (65,3,[2,5],310,17,[2,3],28)
  ]

private theorem c49_ok : checkChunk 1981 c49 = true := rfl

end OMA.Proof_oeis_a232269_R1_H1_R1_H1

open OMA.Proof_oeis_a232269_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a232269_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h0 : n ≤ 1020
  · exact checkChunk_spec c0 1001 c0_ok n (by omega) (by change n < 1001 + 20; omega)
  by_cases h1 : n ≤ 1040
  · exact checkChunk_spec c1 1021 c1_ok n (by omega) (by change n < 1021 + 20; omega)
  by_cases h2 : n ≤ 1060
  · exact checkChunk_spec c2 1041 c2_ok n (by omega) (by change n < 1041 + 20; omega)
  by_cases h3 : n ≤ 1080
  · exact checkChunk_spec c3 1061 c3_ok n (by omega) (by change n < 1061 + 20; omega)
  by_cases h4 : n ≤ 1100
  · exact checkChunk_spec c4 1081 c4_ok n (by omega) (by change n < 1081 + 20; omega)
  by_cases h5 : n ≤ 1120
  · exact checkChunk_spec c5 1101 c5_ok n (by omega) (by change n < 1101 + 20; omega)
  by_cases h6 : n ≤ 1140
  · exact checkChunk_spec c6 1121 c6_ok n (by omega) (by change n < 1121 + 20; omega)
  by_cases h7 : n ≤ 1160
  · exact checkChunk_spec c7 1141 c7_ok n (by omega) (by change n < 1141 + 20; omega)
  by_cases h8 : n ≤ 1180
  · exact checkChunk_spec c8 1161 c8_ok n (by omega) (by change n < 1161 + 20; omega)
  by_cases h9 : n ≤ 1200
  · exact checkChunk_spec c9 1181 c9_ok n (by omega) (by change n < 1181 + 20; omega)
  by_cases h10 : n ≤ 1220
  · exact checkChunk_spec c10 1201 c10_ok n (by omega) (by change n < 1201 + 20; omega)
  by_cases h11 : n ≤ 1240
  · exact checkChunk_spec c11 1221 c11_ok n (by omega) (by change n < 1221 + 20; omega)
  by_cases h12 : n ≤ 1260
  · exact checkChunk_spec c12 1241 c12_ok n (by omega) (by change n < 1241 + 20; omega)
  by_cases h13 : n ≤ 1280
  · exact checkChunk_spec c13 1261 c13_ok n (by omega) (by change n < 1261 + 20; omega)
  by_cases h14 : n ≤ 1300
  · exact checkChunk_spec c14 1281 c14_ok n (by omega) (by change n < 1281 + 20; omega)
  by_cases h15 : n ≤ 1320
  · exact checkChunk_spec c15 1301 c15_ok n (by omega) (by change n < 1301 + 20; omega)
  by_cases h16 : n ≤ 1340
  · exact checkChunk_spec c16 1321 c16_ok n (by omega) (by change n < 1321 + 20; omega)
  by_cases h17 : n ≤ 1360
  · exact checkChunk_spec c17 1341 c17_ok n (by omega) (by change n < 1341 + 20; omega)
  by_cases h18 : n ≤ 1380
  · exact checkChunk_spec c18 1361 c18_ok n (by omega) (by change n < 1361 + 20; omega)
  by_cases h19 : n ≤ 1400
  · exact checkChunk_spec c19 1381 c19_ok n (by omega) (by change n < 1381 + 20; omega)
  by_cases h20 : n ≤ 1420
  · exact checkChunk_spec c20 1401 c20_ok n (by omega) (by change n < 1401 + 20; omega)
  by_cases h21 : n ≤ 1440
  · exact checkChunk_spec c21 1421 c21_ok n (by omega) (by change n < 1421 + 20; omega)
  by_cases h22 : n ≤ 1460
  · exact checkChunk_spec c22 1441 c22_ok n (by omega) (by change n < 1441 + 20; omega)
  by_cases h23 : n ≤ 1480
  · exact checkChunk_spec c23 1461 c23_ok n (by omega) (by change n < 1461 + 20; omega)
  by_cases h24 : n ≤ 1500
  · exact checkChunk_spec c24 1481 c24_ok n (by omega) (by change n < 1481 + 20; omega)
  by_cases h25 : n ≤ 1520
  · exact checkChunk_spec c25 1501 c25_ok n (by omega) (by change n < 1501 + 20; omega)
  by_cases h26 : n ≤ 1540
  · exact checkChunk_spec c26 1521 c26_ok n (by omega) (by change n < 1521 + 20; omega)
  by_cases h27 : n ≤ 1560
  · exact checkChunk_spec c27 1541 c27_ok n (by omega) (by change n < 1541 + 20; omega)
  by_cases h28 : n ≤ 1580
  · exact checkChunk_spec c28 1561 c28_ok n (by omega) (by change n < 1561 + 20; omega)
  by_cases h29 : n ≤ 1600
  · exact checkChunk_spec c29 1581 c29_ok n (by omega) (by change n < 1581 + 20; omega)
  by_cases h30 : n ≤ 1620
  · exact checkChunk_spec c30 1601 c30_ok n (by omega) (by change n < 1601 + 20; omega)
  by_cases h31 : n ≤ 1640
  · exact checkChunk_spec c31 1621 c31_ok n (by omega) (by change n < 1621 + 20; omega)
  by_cases h32 : n ≤ 1660
  · exact checkChunk_spec c32 1641 c32_ok n (by omega) (by change n < 1641 + 20; omega)
  by_cases h33 : n ≤ 1680
  · exact checkChunk_spec c33 1661 c33_ok n (by omega) (by change n < 1661 + 20; omega)
  by_cases h34 : n ≤ 1700
  · exact checkChunk_spec c34 1681 c34_ok n (by omega) (by change n < 1681 + 20; omega)
  by_cases h35 : n ≤ 1720
  · exact checkChunk_spec c35 1701 c35_ok n (by omega) (by change n < 1701 + 20; omega)
  by_cases h36 : n ≤ 1740
  · exact checkChunk_spec c36 1721 c36_ok n (by omega) (by change n < 1721 + 20; omega)
  by_cases h37 : n ≤ 1760
  · exact checkChunk_spec c37 1741 c37_ok n (by omega) (by change n < 1741 + 20; omega)
  by_cases h38 : n ≤ 1780
  · exact checkChunk_spec c38 1761 c38_ok n (by omega) (by change n < 1761 + 20; omega)
  by_cases h39 : n ≤ 1800
  · exact checkChunk_spec c39 1781 c39_ok n (by omega) (by change n < 1781 + 20; omega)
  by_cases h40 : n ≤ 1820
  · exact checkChunk_spec c40 1801 c40_ok n (by omega) (by change n < 1801 + 20; omega)
  by_cases h41 : n ≤ 1840
  · exact checkChunk_spec c41 1821 c41_ok n (by omega) (by change n < 1821 + 20; omega)
  by_cases h42 : n ≤ 1860
  · exact checkChunk_spec c42 1841 c42_ok n (by omega) (by change n < 1841 + 20; omega)
  by_cases h43 : n ≤ 1880
  · exact checkChunk_spec c43 1861 c43_ok n (by omega) (by change n < 1861 + 20; omega)
  by_cases h44 : n ≤ 1900
  · exact checkChunk_spec c44 1881 c44_ok n (by omega) (by change n < 1881 + 20; omega)
  by_cases h45 : n ≤ 1920
  · exact checkChunk_spec c45 1901 c45_ok n (by omega) (by change n < 1901 + 20; omega)
  by_cases h46 : n ≤ 1940
  · exact checkChunk_spec c46 1921 c46_ok n (by omega) (by change n < 1921 + 20; omega)
  by_cases h47 : n ≤ 1960
  · exact checkChunk_spec c47 1941 c47_ok n (by omega) (by change n < 1941 + 20; omega)
  by_cases h48 : n ≤ 1980
  · exact checkChunk_spec c48 1961 c48_ok n (by omega) (by change n < 1961 + 20; omega)
  exact checkChunk_spec c49 1981 c49_ok n (by omega) (by change n < 1981 + 20; omega)
