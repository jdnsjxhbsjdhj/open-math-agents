import OMAReductions.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-
Proof of arxiv-2604.17847.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1:
For prime q <= 300 with q % 4 = 1, odd d = rankOfApparition q dividing q + 1, and d > 99,
necessarily d = (q + 1) / 2 and q | F_d, which leaves only (q, d) in
{(233, 117), (257, 129), (277, 139), (293, 147)}.
- q = 233 has F_13 = 233, so rankOfApparition 233 <= 13 < 99.
- q = 293 has 587 | F_588 = F_(pisano 293), so 293 | 586 = phi(587) | phi(F_(pisano 293)).
- q = 257 and q = 277 fail the l = 3 witness hypothesis: any witness p == 1 (mod q) divides
  F_(3 * d), yet every prime factor of F_387 and F_417 (certified via Pocklington/Lucas)
  is not congruent to 1 modulo q.
-/

namespace OMA.Arxiv260417847_QLe300_Proof

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1
open OMA.R_arxiv_2604_17847_R1_H1_R1
open FibonacciRankGap

/- Fast binary modular exponentiation for Pocklington and Lucas certificates. -/

private def powMod (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let h := powMod a (e / 2) m
    let s := (h * h) % m
    if e % 2 = 1 then (s * (a % m)) % m else s

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    by_cases he : e = 0
    · simp [he]
    · simp only [he, ↓reduceIte]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      rw [ih (e / 2) hlt]
      have hsq : ((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [← Nat.mul_mod, ← pow_succ]
        congr 2
        omega
      · simp only [hodd, ↓reduceIte]
        congr 2
        omega

/- Pocklington primality criterion via a single prime factor r > sqrt(n) of n - 1. -/

private lemma prime_of_pocklington {n r a k : ℕ} (hr : r.Prime)
    (hn : n = k * r + 1) (hgt : n < r * r)
    (h1 : powMod a (n - 1) n = 1) (h2 : Nat.gcd (powMod a k n - 1) n = 1) : n.Prime := by
  have hn2 : 2 ≤ n := by
    have := hr.two_le
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_mul, zero_add] at hn
      subst hn
      simp [powMod] at h1
    · nlinarith
  by_contra hnot
  have hp_min := Nat.minFac_prime (by omega : n ≠ 1)
  have hpm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hpm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  let q := n.minFac
  have hq : q.Prime := hp_min
  have hqn : q ∣ n := hpm_dvd
  have hq_lt_r : q < r := by nlinarith
  have : Fact q.Prime := ⟨hq⟩
  have hpow1 : a ^ (n - 1) % n = 1 := by rw [← powMod_eq]; exact h1
  have hpow1_q : (a : ZMod q) ^ (n - 1) = 1 := by
    have hd : q ∣ a ^ (n - 1) - 1 := by
      have : n ∣ a ^ (n - 1) - 1 := by
        have hpos : 1 ≤ a ^ (n - 1) := by
          by_contra h0
          have hz : a ^ (n - 1) = 0 := by omega
          rw [hz, Nat.zero_mod] at hpow1
          exact zero_ne_one hpow1
        exact (Nat.modEq_iff_dvd' hpos).mp (by rw [Nat.ModEq, hpow1, Nat.mod_eq_of_lt (by omega)])
      exact hqn.trans this
    have hpos : 1 ≤ a ^ (n - 1) := by
      by_contra h0
      have hz : a ^ (n - 1) = 0 := by omega
      rw [hz, Nat.zero_mod] at hpow1
      exact zero_ne_one hpow1
    have hcast : ((a ^ (n - 1) - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have ha_ne0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hkr : 0 < n - 1 := by omega
    rw [h0, zero_pow (by omega)] at hpow1_q
    exact zero_ne_one hpow1_q
  have hpowk_ne1 : (a : ZMod q) ^ k ≠ 1 := by
    intro heq
    have hpos_mod : 1 ≤ a ^ k % n := by
      by_contra h0
      have hz : a ^ k % n = 0 := by omega
      have hqd : q ∣ a ^ k := hqn.trans (Nat.dvd_of_mod_eq_zero hz)
      have hcz : (a : ZMod q) ^ k = 0 := by
        rw [← Nat.cast_pow]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hqd
      rw [hcz] at heq
      exact zero_ne_one heq
    have hq_dvd_sub : q ∣ a ^ k % n - 1 := by
      have hcast : ((a ^ k % n - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hpos_mod, Nat.cast_one, sub_eq_zero]
        have hmod : ((a ^ k % n : ℕ) : ZMod q) = ((a ^ k : ℕ) : ZMod q) := by
          have := Nat.div_add_mod (a ^ k) n
          have h1' := congrArg (fun x : ℕ => (x : ZMod q)) this
          push_cast at h1'
          have hnq : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqn
          rw [hnq, zero_mul, zero_add] at h1'
          simpa only [Nat.cast_pow] using h1'
        rw [hmod, Nat.cast_pow]
        exact heq
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hg : q ∣ Nat.gcd (powMod a k n - 1) n := by
      rw [powMod_eq]
      exact Nat.dvd_gcd hq_dvd_sub hqn
    rw [h2] at hg
    exact hq.not_dvd_one hg
  have hord_dvd_kr : orderOf (a : ZMod q) ∣ k * r := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have : k * r = n - 1 := by omega
    rw [this]
    exact hpow1_q
  have hord_ndvd_k : ¬ orderOf (a : ZMod q) ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact hpowk_ne1
  have hr_dvd_ord : r ∣ orderOf (a : ZMod q) := by
    by_contra hndvd
    have hcop : Nat.Coprime (orderOf (a : ZMod q)) r := (hr.coprime_iff_not_dvd.mpr hndvd).symm
    exact hord_ndvd_k (hcop.dvd_of_dvd_mul_right hord_dvd_kr)
  have hord_dvd_q1 : orderOf (a : ZMod q) ∣ q - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one ha_ne0
  have hr_le : r ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) (hr_dvd_ord.trans hord_dvd_q1)
  omega

/- Lucas primality criterion using full prime factorization of n - 1. -/

private lemma prime_of_lucas {n a : ℕ} {ps : List ℕ} (hn : 2 ≤ n)
    (hprod : ps.prod = n - 1) (hps : ∀ p ∈ ps, p.Prime)
    (h1 : powMod a (n - 1) n = 1) (h2 : ∀ p ∈ ps, powMod a ((n - 1) / p) n ≠ 1) : n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have hpow1 : a ^ (n - 1) % n = 1 := by rw [← powMod_eq]; exact h1
  have hcop : Nat.Coprime a n := by
    have hg : Nat.gcd a n ∣ a ^ (n - 1) := dvd_trans (Nat.gcd_dvd_left a n) (dvd_pow_self a (by omega))
    have hgn : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have h1' : Nat.gcd a n ∣ a ^ (n - 1) % n := (Nat.dvd_mod_iff hgn).mpr hg
    rw [hpow1] at h1'
    exact Nat.eq_one_of_dvd_one h1'
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (n - 1) = 1 := by
    apply Units.ext
    change (a : ZMod n) ^ (n - 1) = 1
    rw [← Nat.cast_pow]
    have hpos : 1 ≤ a ^ (n - 1) := by
      by_contra h0
      have hz : a ^ (n - 1) = 0 := by omega
      rw [hz, Nat.zero_mod] at hpow1
      exact zero_ne_one hpow1
    have hd : n ∣ a ^ (n - 1) - 1 :=
      (Nat.modEq_iff_dvd' hpos).mp (by rw [Nat.ModEq, hpow1, Nat.mod_eq_of_lt (by omega)])
    have hcast : ((a ^ (n - 1) - 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hpos, Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have hord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
  have hord_eq : orderOf u = n - 1 := by
    by_contra hne
    obtain ⟨m, hm⟩ := hord_dvd
    have hm_ne1 : m ≠ 1 := by intro h; rw [h, mul_one] at hm; exact hne hm.symm
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_ne1
    have hp_dvd : p ∣ n - 1 := hpm.trans ⟨orderOf u, by rw [hm, mul_comm]⟩
    have hp_mem : p ∈ ps := prime_mem_of_dvd_product hp ps hps (hprod.symm ▸ hp_dvd)
    have hord_div : orderOf u ∣ (n - 1) / p := by
      obtain ⟨k, hk⟩ := hpm
      refine ⟨k, ?_⟩
      have hpe : n - 1 = p * (orderOf u * k) := by rw [hm, hk]; ring
      rw [hpe, Nat.mul_div_right _ hp.pos]
    have hpow_div : u ^ ((n - 1) / p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_div
    have hcast : ((a ^ ((n - 1) / p) : ℕ) : ZMod n) = (1 : ℕ) := by
      have := congrArg Units.val hpow_div
      simpa [u, Nat.cast_pow] using this
    have hmodeq : a ^ ((n - 1) / p) ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hmod1 : powMod a ((n - 1) / p) n = 1 := by
      rw [powMod_eq, hmodeq, Nat.mod_eq_of_lt (by omega)]
    exact h2 p hp_mem hmod1
  have hle_card : n - 1 ≤ Fintype.card (ZMod n)ˣ := by
    rw [← hord_eq]
    exact Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  have htot_le : n.totient ≤ n - 1 := by
    have : n.totient < n := Nat.totient_lt n (by omega)
    omega
  rw [ZMod.card_units_eq_totient] at hle_card
  have htot_eq : n.totient = n - 1 := le_antisymm htot_le hle_card
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq

/- Fast linear Fibonacci and Fibonacci mod m. -/

private def fibFastLoop : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => fibFastLoop k b (a + b)

private lemma fibFastLoop_eq (k : ℕ) :
    ∀ i a b, a = Nat.fib i → b = Nat.fib (i + 1) → fibFastLoop k a b = Nat.fib (i + k) := by
  induction k with
  | zero => intro i a b ha _; simpa [fibFastLoop] using ha
  | succ k ih =>
    intro i a b ha hb
    change fibFastLoop k b (a + b) = Nat.fib (i + (k + 1))
    rw [ih (i + 1) b (a + b) hb (by rw [ha, hb, Nat.fib_add_two, add_comm])]
    congr 1; omega

private def fibFast (n : ℕ) : ℕ := fibFastLoop n 0 1

private lemma fibFast_eq (n : ℕ) : fibFast n = Nat.fib n := by
  simpa [fibFast] using fibFastLoop_eq n 0 0 1 rfl rfl

private def fibModLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, _ => a
  | k + 1, m, a, b => fibModLoop k m b ((a + b) % m)

private lemma fibModLoop_eq (k m : ℕ) :
    ∀ i a b, a = Nat.fib i % m → b = Nat.fib (i + 1) % m →
      fibModLoop k m a b = Nat.fib (i + k) % m := by
  induction k with
  | zero => intro i a b ha _; simpa [fibModLoop] using ha
  | succ k ih =>
    intro i a b ha hb
    change fibModLoop k m b ((a + b) % m) = Nat.fib (i + (k + 1)) % m
    rw [ih (i + 1) b ((a + b) % m) hb (by
      rw [ha, hb, Nat.mod_add_mod, Nat.add_mod_mod, Nat.fib_add_two, add_comm])]
    congr 2; omega

private def fibMod (n m : ℕ) : ℕ := fibModLoop n m (0 % m) (1 % m)

private lemma fibMod_eq (n m : ℕ) : fibMod n m = Nat.fib n % m := by
  simpa [fibMod] using fibModLoop_eq n m 0 (0 % m) (1 % m) rfl rfl

/- Primality certificates for the factors of F_387 and F_417. -/

private lemma prime_28559 : Nat.Prime 28559 :=
  prime_of_lucas (a := 11) (ps := [2, 109, 131]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl) <;> decide)
    (by decide +kernel) (by decide +kernel)

private lemma prime_36973 : Nat.Prime 36973 :=
  prime_of_lucas (a := 2) (ps := [2, 2, 3, 3, 13, 79]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)
    (by decide +kernel) (by decide +kernel)

private lemma prime_37189 : Nat.Prime 37189 :=
  prime_of_lucas (a := 2) (ps := [2, 2, 3, 3, 1033]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private lemma prime_200033 : Nat.Prime 200033 :=
  prime_of_lucas (a := 3) (ps := [2, 2, 2, 2, 2, 7, 19, 47]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private lemma prime_301153 : Nat.Prime 301153 :=
  prime_of_lucas (a := 5) (ps := [2, 2, 2, 2, 2, 3, 3137]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private lemma prime_16404937 : Nat.Prime 16404937 :=
  prime_of_lucas (a := 5) (ps := [2, 2, 2, 3, 109, 6271]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private lemma prime_39639893 : Nat.Prime 39639893 :=
  prime_of_pocklington (r := 28559) (a := 2) (k := 1388)
    prime_28559 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma prime_77606923 : Nat.Prime 77606923 :=
  prime_of_lucas (a := 2) (ps := [2, 3, 23, 331, 1699]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private lemma prime_433494437 : Nat.Prime 433494437 :=
  prime_of_lucas (a := 2) (ps := [2, 2, 29, 89, 199, 211]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2114537501 : Nat.Prime 2114537501 :=
  prime_of_lucas (a := 2) (ps := [2, 2, 5, 5, 5, 5, 5, 139, 1217]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2219121277 : Nat.Prime 2219121277 :=
  prime_of_lucas (a := 5) (ps := [2, 2, 3, 191, 757, 1279]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
    (by decide +kernel) (by decide +kernel)

private lemma prime_14279673833 : Nat.Prime 14279673833 :=
  prime_of_pocklington (r := 77606923) (a := 2) (k := 184)
    prime_77606923 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma prime_687927595871 : Nat.Prime 687927595871 :=
  prime_of_lucas (a := 29) (ps := [2, 5, 31, 2219121277]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl); exact (by decide); exact (by decide); exact (by decide); exact prime_2219121277)
    (by decide +kernel) (by decide +kernel)

private lemma prime_139747773379284289059514896421 : Nat.Prime 139747773379284289059514896421 :=
  prime_of_lucas (a := 10) (ps := [2, 2, 3, 3, 5, 11, 29, 31, 83, 36973, 37189, 687927595871])
    (by decide) (by decide)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact prime_36973
      · exact prime_37189
      · exact prime_687927595871)
    (by decide +kernel) (by decide +kernel)

private lemma prime_38074001361639245985686714500108609 :
    Nat.Prime 38074001361639245985686714500108609 :=
  prime_of_pocklington (r := 139747773379284289059514896421) (a := 2) (k := 272448)
    prime_139747773379284289059514896421 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private lemma prime_24003961 : Nat.Prime 24003961 :=
  prime_of_pocklington (r := 200033) (a := 2) (k := 120)
    prime_200033 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma prime_42631034737 : Nat.Prime 42631034737 :=
  prime_of_pocklington (r := 24003961) (a := 2) (k := 1776)
    prime_24003961 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma prime_2046289667377 : Nat.Prime 2046289667377 :=
  prime_of_pocklington (r := 42631034737) (a := 2) (k := 48)
    prime_42631034737 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma prime_85526722937689093 : Nat.Prime 85526722937689093 :=
  prime_of_pocklington (r := 2046289667377) (a := 2) (k := 41796)
    prime_2046289667377 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma prime_7222858940831783 : Nat.Prime 7222858940831783 :=
  prime_of_lucas (a := 5) (ps := [2, 17, 43, 301153, 16404937]) (by decide) (by decide)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl | rfl)
      · decide
      · decide
      · decide
      · exact prime_301153
      · exact prime_16404937)
    (by decide +kernel) (by decide +kernel)

private lemma prime_448884076028721323854600817 : Nat.Prime 448884076028721323854600817 :=
  prime_of_pocklington (r := 7222858940831783) (a := 2) (k := 62147700752)
    prime_7222858940831783 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma prime_3390728462952935804459316517759829 :
    Nat.Prime 3390728462952935804459316517759829 :=
  prime_of_pocklington (r := 448884076028721323854600817) (a := 2) (k := 7553684)
    prime_448884076028721323854600817 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma prime_683947238399029925033711768294717540495219762245783337 :
    Nat.Prime 683947238399029925033711768294717540495219762245783337 :=
  prime_of_pocklington (r := 3390728462952935804459316517759829) (a := 2)
    (k := 201711002774722421384)
    prime_3390728462952935804459316517759829 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private lemma prime_116101 : Nat.Prime 116101 :=
  prime_of_lucas (a := 6) (ps := [2, 2, 3, 3, 3, 5, 5, 43]) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide)
    (by decide +kernel) (by decide +kernel)

private lemma no_q_le_300 (q d : ℕ) (hqle : q ≤ 300) (hq : q.Prime) (hq53 : 53 < q)
    (hq4 : q % 4 = 1) (hdodd : Odd d) (hd_eq : d = rankOfApparition q)
    (hpi : pisano q = 4 * d) (hdvd : d ∣ q + 1)
    (hnot_tot : ¬ q ∣ (Nat.fib (pisano q)).totient) (hd99 : 99 < d)
    (hall : ∀ l < q, l.Prime → l % 4 = 3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
        rankOfApparition p / (rankOfApparition p).gcd d = l ∧
        2 * q * ((rankOfApparition p).gcd d + 1) + 1 ≤ p) : False := by
  have hq1 : 2 * ((q + 1) / 2) = q + 1 := by omega
  have hd_half : d ∣ (q + 1) / 2 := by
    have hcop : Nat.Coprime d 2 := hdodd.coprime_two_right
    have hd2 : d ∣ 2 * ((q + 1) / 2) := by rwa [hq1]
    exact hcop.dvd_of_dvd_mul_left hd2
  obtain ⟨t, ht⟩ := hd_half
  have ht1 : t = 1 := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · omega
    · nlinarith
  have hd_val : q = 2 * d - 1 := by
    rw [ht1, mul_one] at ht
    omega
  have hd_range : d ∈ Finset.Icc 100 150 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hqd : q ∣ Nat.fib d := hd_eq.symm ▸ fib_at_rank q
  have hfib0 : fibMod d (2 * d - 1) = 0 := by
    rw [fibMod_eq, ← hd_val]
    exact Nat.mod_eq_zero_of_dvd hqd
  have hcand : ∀ x ∈ Finset.Icc 100 150,
      x % 2 = 1 → (2 * x - 1).Prime → (2 * x - 1) % 4 = 1 → fibMod x (2 * x - 1) = 0 →
      x = 117 ∨ x = 129 ∨ x = 139 ∨ x = 147 := by
    decide +kernel
  have hd_cases := hcand d hd_range (Nat.odd_iff.mp hdodd) (hd_val ▸ hq) (hd_val ▸ hq4) hfib0
  rcases hd_cases with rfl | rfl | rfl | rfl
  · -- d = 117, q = 233: F_13 = 233 so rankOfApparition 233 <= 13
    have hq233 : q = 233 := by omega
    subst hq233
    have hle13 : rankOfApparition 233 ≤ 13 :=
      Nat.sInf_le ⟨by decide, by decide⟩
    omega
  · -- d = 129, q = 257: l = 3 witness p == 1 (mod 257) divides F_387, impossible
    have hq257 : q = 257 := by omega
    subst hq257
    obtain ⟨p, hp, hpc, hpr, _⟩ := hall 3 (by decide) (by decide) (by decide)
    have hpb := (neighbor_witness_bound hq (by decide) hdodd hdvd (by decide) hp hpc hpr).2
    have hgdvd : (rankOfApparition p).gcd 129 * 3 ∣ 387 :=
      Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) 3
    have hp387 : p ∣ Nat.fib 387 := hpb.trans (Nat.fib_dvd _ _ hgdvd)
    let L387 : List ℕ :=
      [2, 17, 257, 773, 5417, 8513, 116101, 39639893, 433494437, 14279673833,
        38074001361639245985686714500108609]
    have hprod387 : L387.prod = Nat.fib 387 := by
      rw [← fibFast_eq]
      decide +kernel
    have hpr387 : ∀ r ∈ L387, r.Prime := by
      simp only [L387, List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact prime_116101
      · exact prime_39639893
      · exact prime_433494437
      · exact prime_14279673833
      · exact prime_38074001361639245985686714500108609
    have hmem : p ∈ L387 := prime_mem_of_dvd_product hp L387 hpr387 (hprod387.symm ▸ hp387)
    have hbad : ∀ r ∈ L387, ¬ r ≡ 1 [MOD 257] := by decide +kernel
    exact hbad p hmem hpc
  · -- d = 139, q = 277: l = 3 witness p == 1 (mod 277) divides F_417, impossible
    have hq277 : q = 277 := by omega
    subst hq277
    obtain ⟨p, hp, hpc, hpr, _⟩ := hall 3 (by decide) (by decide) (by decide)
    have hpb := (neighbor_witness_bound hq (by decide) hdodd hdvd (by decide) hp hpc hpr).2
    have hgdvd : (rankOfApparition p).gcd 139 * 3 ∣ 417 :=
      Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) 3
    have hp417 : p ∣ Nat.fib 417 := hpb.trans (Nat.fib_dvd _ _ hgdvd)
    let L417 : List ℕ :=
      [2, 277, 9173, 2114537501, 85526722937689093,
        683947238399029925033711768294717540495219762245783337]
    have hprod417 : L417.prod = Nat.fib 417 := by
      rw [← fibFast_eq]
      decide +kernel
    have hpr417 : ∀ r ∈ L417, r.Prime := by
      simp only [L417, List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
      · norm_num
      · norm_num
      · norm_num
      · exact prime_2114537501
      · exact prime_85526722937689093
      · exact prime_683947238399029925033711768294717540495219762245783337
    have hmem : p ∈ L417 := prime_mem_of_dvd_product hp L417 hpr417 (hprod417.symm ▸ hp417)
    have hbad : ∀ r ∈ L417, ¬ r ≡ 1 [MOD 277] := by decide +kernel
    exact hbad p hmem hpc
  · -- d = 147, q = 293: 587 | F_588 so 293 | 586 = phi(587) | phi(F_588)
    have hq293 : q = 293 := by omega
    subst hq293
    rw [hpi] at hnot_tot
    have h587_dvd : 587 ∣ Nat.fib 588 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [← fibMod_eq]
      decide +kernel
    have htot_dvd : Nat.totient 587 ∣ Nat.totient (Nat.fib 588) :=
      Nat.totient_dvd_of_dvd h587_dvd
    have htot587 : Nat.totient 587 = 586 := Nat.totient_prime (by norm_num)
    rw [htot587] at htot_dvd
    exact hnot_tot ((by decide : 293 ∣ 586).trans htot_dvd)

end OMA.Arxiv260417847_QLe300_Proof

theorem OMA.solution : OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q d hqle hq hq53 hq4 hdodd hd_eq hpi hdvd hnot_tot _ hd99 _ _ hall _
  exact False.elim (OMA.Arxiv260417847_QLe300_Proof.no_q_le_300
    q d hqle hq hq53 hq4 hdodd hd_eq hpi hdvd hnot_tot hd99 hall)
