import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Binary and repeated-prime restrictions for the exact level eleven case
By @pankajarm. This treats the H1 branch of @Max-Henning-Junghans #108240.
The kernel balance and successor facts come from the imported reductions.
The exponent-lift and seed arguments adapt #108240 and the level-twelve
sibling proof (Git blob b8ee3bbcbf2fa79dff1d6080eaf4ce6d61843087).
The two factors of 4^d+1 for odd d give a restriction for all divisors.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @pankajarm

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem checked_mod {q d : ℕ} (h : 1 + npowBinRecAuto d (23 : ZMod q) = 0) :
    q ∣ 1 + 23 ^ d := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  have hPow (k : ℕ) : (23 : ZMod q) ^ k = npowBinRecAuto k (23 : ZMod q) := by
    induction k with
    | zero => exact (pow_zero _).trans (npowBinRec_zero _).symm
    | succ k ih => simp only [pow_succ, npowBinRecAuto, npowBinRec_succ, ih]
  rw [hPow]
  exact h

private theorem exclude_odd_divisor {e b s : ℕ} (hb : 0 < b) (hk : e % (2 * b) = b)
    (hexclude : e % (2 * (b * s)) ≠ b * s) : ¬ s ∣ e / b := by
  rintro ⟨m, hm⟩
  have hbdiv : b ∣ e := by
    have h := Nat.div_add_mod e (2 * b)
    rw [hk] at h
    exact ⟨2 * (e / (2 * b)) + 1, by linear_combination -h⟩
  have he : e = b * (s * m) := by
    rw [← hm]
    exact (Nat.mul_div_cancel' hbdiv).symm
  have hmod : (s * m) % 2 = 1 := by
    rw [he, mul_comm 2 b, Nat.mul_mod_mul_left] at hk
    exact Nat.eq_of_mul_eq_mul_left hb (hk.trans (Nat.mul_one b).symm)
  have hmOdd : m % 2 = 1 := by
    rw [Nat.mul_mod] at hmod
    by_contra h
    have hmEven : m % 2 = 0 := by omega
    simp [hmEven] at hmod
  apply hexclude
  rw [he, ← mul_assoc, mul_comm 2 (b * s), Nat.mul_mod_mul_left, hmOdd, mul_one]

private theorem binary_seed_lift {a d r : ℕ} (h : a % (2 * d) = d)
    (hd : r ∣ 1 + 2 ^ d) : r ∣ 2 ^ a + 1 := by
  rw [add_comm]
  exact hd.trans (one_add_pow_dvd_of_odd_mul h)

/-- One of the two Aurifeuillean factors is 2 modulo 3 but prime to 5. -/
private lemma bad_factor (d : ℕ) (hd : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ q : ℕ, q ∣ 1 + 2^(2*d) ∧ q % 3 = 2 ∧ ¬ 5 ∣ q := by
  let x : ℕ := 2^(d/2)
  have hp : (2:ℕ)^(2*d) = 4*x^4 := by
    dsimp [x]
    rw [show 2*d = 2 + d/2 * 4 by omega, pow_add, pow_mul, show (2:ℕ)^2 = 4 by decide]
  have hf : 1 + 2^(2*d) = (2*x^2+1+2*x)*(2*x^2+1-2*x) := by
    rw [hp, Nat.mul_sub_left_distrib]
    apply Nat.eq_sub_of_add_eq
    ring
  have cycle (k t : ℕ) : (2:ℕ)^(4*k+t) % 15 = 2^t % 15 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
      show (2:ℕ)^4 % 15 = 1 by decide, one_pow]
    simp
  rw [hf]
  rcases hd with h | h
  · have hx : x % 15 = 4 := by
      dsimp [x]
      rw [show d/2 = 4*(d/8)+2 by omega, cycle]; decide
    have hs : x^2 % 15 = 1 := by rw [Nat.pow_mod, hx]
    refine ⟨2*x^2+1+2*x, dvd_mul_right _ _, ?_, ?_⟩ <;> omega
  · have hx : x % 15 = 8 := by
      dsimp [x]
      rw [show d/2 = 4*(d/8)+3 by omega, cycle]; decide
    have hs : x^2 % 15 = 4 := by rw [Nat.pow_mod, hx]
    have hpos : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by dsimp [x]; positivity)
    have hle : x ≤ x^2 := by simpa [sq] using Nat.mul_le_mul_left x hpos
    refine ⟨2*x^2+1-2*x, dvd_mul_left _ _, ?_, ?_⟩ <;> omega


private lemma not23 (a : ℕ) : ¬23 ∣ 2^a+1 := by
  intro h
  have he : (2 : ZMod 23)^a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff ..).mpr h
  have h11 : (2 : ZMod 23) ^ 11 = 1 := by decide
  have heq := congrArg (fun z : ZMod 23 => z^11) he
  change ((2 : ZMod 23)^a)^11 = (-1)^11 at heq
  rw [← pow_mul, mul_comm, pow_mul, h11, one_pow] at heq
  exact (by decide : (1 : ZMod 23) ≠ (-1)^11) heq

private lemma lift_two {a d : ℕ} (ha : a%4=2) (hd : d ∣ a/2) :
    1+2^(2*d) ∣ 2^a+1 := by
  obtain ⟨k, hk⟩ := hd
  have h : a = 2*d*k := by rw [mul_assoc, ← hk]; omega
  have odd : k%2=1 := by
    by_contra hn
    obtain ⟨b, hb⟩ : ∃ b, k = 2*b := ⟨k/2,by omega⟩
    have hh : 4 ∣ a := ⟨d*b, by rw [h,hb]; ring⟩
    omega
  apply binary_seed_lift (d := 2*d) _ (dvd_refl _)
  rw [h, mul_comm 2 (2*d), Nat.mul_mod_mul_left, odd, mul_one]

set_option maxHeartbeats 1800000 in
private theorem cuts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (ha : padicValNat 2 n % 4 = 2) (h13 : 13 ∣ n) (h103 : 103 ∣ n)
    (he : n.factorization 23 % 4096 = 2048) :
    let a := padicValNat 2 n
    let e := n.factorization 23
    (∀ d, d ∣ a/2 → d%8 = 1 ∨ d%8 = 3) ∧
    (∀ r, r.Prime → r ∣ a/2 → 127 ≤ r) ∧
    (∀ r ∈ ({7, 47, 59, 101, 107, 113, 139, 163, 173, 193, 197} : Finset ℕ), ¬ r ∣ e / 2048) := by
  intro a e
  have h23prime : Nat.Prime 23 := by decide
  obtain ⟨h23, hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h23mem : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h23prime, h23, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h23mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({23} : Finset ℕ))
  obtain ⟨child, seed2, unique, noShare, _, _, seed23, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) h23prime) balance
  have from_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using hz⟩
  have h13P : 13 ∈ P := from_dvd (by norm_num) (by decide) (by decide) h13
  have h103P : 103 ∈ P := from_dvd (by norm_num) (by decide) (by decide) h103
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by decide) (by decide)
    (binary_seed_lift (d := 2) ha (by decide))
  have from23 {q d : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 23)
      (hd : q ∣ 1 + 23 ^ d) (hm : e % (2 * d) = d) : q ∈ P :=
    seed23 q hq h2 (by simpa using hz) (hd.trans (one_add_pow_dvd_of_odd_mul hm))
  have only5 {r : ℕ} (hr : r ∈ P) (hh : 3 ∣ r + 1) : r = 5 :=
    unique 3 (by decide) (by decide) (by decide) r hr 5 h5P hh (by decide)
  have reject_direct {d q : ℕ} (hq2 : ¬ 2 ∣ q) (hq5 : ¬ 5 ∣ q) (hq3 : q % 3 = 2)
      (hd : q ∣ 1 + 23 ^ d) : e % (2 * d) ≠ d := by
    intro hm
    obtain ⟨p, hp, hpq, hp3⟩ := exists_prime_mod3 q hq3
    have hp2 : p ≠ 2 := by rintro rfl; exact hq2 hpq
    have hp5 : p ≠ 5 := by rintro rfl; exact hq5 hpq
    have hpd := hpq.trans hd
    have hp23 : p ≠ 23 := by
      intro h
      subst p
      by_cases hd0 : d = 0
      · subst d
        norm_num at hpd
      have hpow : 23 ∣ (23 : ℕ) ^ d := dvd_pow_self 23 hd0
      have hOne : 23 ∣ (1 : ℕ) := by
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hpd hpow
      norm_num at hOne
    exact hp5 (only5 (from23 hp hp2 hp23 hpd hm) (by omega))
  have reject_child {d q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 23)
      (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ 23) (hr5 : r ≠ 5)
      (hrq : r ∣ q + 1) (hr3 : 3 ∣ r + 1) (hd : q ∣ 1 + 23 ^ d) : e % (2 * d) ≠ d := by
    intro hm
    have hrP := child r hr hr2 (by simpa using hrz) q (from23 hq hq2 hqz hd hm) hrq
    exact hr5 (only5 hrP hr3)
  have reject_thirteen {d q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 23)
      (hq103 : q ≠ 103) (hq13 : 13 ∣ q + 1) (hd : q ∣ 1 + 23 ^ d) : e % (2 * d) ≠ d := by
    intro hm
    exact hq103 (unique 13 (by decide) (by decide) (by decide)
      q (from23 hq hq2 hqz hd hm) 103 h103P hq13 (by decide))

  have safe {d q : ℕ} (hd : d ∣ a/2) (hq : q ∣ 1+2^(2*d)) (h3 : q%3=2)
      (h5 : ¬ 5 ∣ q) : False := by
    obtain ⟨p,hp,hpq,hp3⟩ := exists_prime_mod3 q h3
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hdiv := hpq.trans (hq.trans (lift_two ha hd))
      have even : 2 ∣ 2^a := dvd_pow_self 2 (by change a%4=2 at ha; omega)
      change 2 ∣ 2^a+1 at hdiv
      have ho : 2 ∣ 1 := by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hdiv even
      exact (by decide : ¬ (2:ℕ) ∣ 1) ho
    have dvd := hpq.trans (hq.trans (lift_two ha hd))
    have hp23 : p ≠ 23 := by rintro rfl; exact not23 a dvd
    have eq := only5 (seed2 p hp hp2 (by simpa using hp23) dvd) (by omega)
    exact h5 (eq ▸ hpq)
  have allowed (d : ℕ) (hd : d ∣ a/2) : d%8 = 1 ∨ d%8 = 3 := by
    have odd : ¬2 ∣ d := by
      intro h
      have hh := h.trans hd
      change a%4=2 at ha
      omega
    by_contra hn
    obtain ⟨q,hq,h3,h5⟩ := bad_factor d (by omega)
    exact safe hd hq h3 h5
  have extra := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.additional_exponent_cuts hn hu ha h13 h103
  refine ⟨allowed, ?_, ?_⟩
  · intro r hr hd
    have hres := allowed r hd
    have hge := hr.two_le
    have not3 := extra.1
    have not11 := extra.2.1
    change ¬3 ∣ a at not3
    change ¬11 ∣ a at not11
    have hda : r ∣ a := hd.trans (Nat.div_dvd_of_dvd (show 2 ∣ a by change a%4=2 at ha; omega))
    by_contra! small
    have chk : ∀ x : Fin 127, x.val.Prime → (x.val % 8 = 1 ∨ x.val % 8 = 3) →
        x.val ∈ ({3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113} : Finset ℕ) := by decide +kernel
    have hl : r ∈ ({3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113} : Finset ℕ) := chk ⟨r,small⟩ hr hres
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not3 hda
    · exact not11 hda
    · exact safe (q := 137) hd (by decide +kernel) (by decide) (by decide)
    · have hq := seed2 229 (by norm_num) (by decide) (by decide)
        ((show 229 ∣ 1+2^(2*19) by decide +kernel).trans (lift_two ha hd))
      exact noShare 5 (by decide) (by decide) (by decide) (binary_seed_lift (d := 2) ha (by decide)) 229 hq (by decide)
    · exact safe (q := 10169) hd (by decide +kernel) (by decide) (by decide)
    · exact safe (q := 173) hd (by decide +kernel) (by decide) (by decide)
    · exact safe (q := 1181) hd (by decide +kernel) (by decide) (by decide)
    · exact safe (q := 269) hd (by decide +kernel) (by decide) (by decide)
    · exact safe (q := 293) hd (by decide +kernel) (by decide) (by decide)
    · have hq := seed2 997 (by norm_num) (by decide) (by decide)
        ((show 997 ∣ 1+2^(2*83) by decide +kernel).trans (lift_two ha hd))
      have hc := child 499 (by norm_num) (by decide) (by decide) 997 hq (by decide)
      exact noShare 5 (by decide) (by decide) (by decide) (binary_seed_lift (d := 2) ha (by decide)) 499 hc (by decide)
    · have hq := seed2 1069 (by norm_num) (by decide) (by decide)
        ((show 1069 ∣ 1+2^(2*89) by decide +kernel).trans (lift_two ha hd))
      exact noShare 5 (by decide) (by decide) (by decide) (binary_seed_lift (d := 2) ha (by decide)) 1069 hq (by decide)
    · exact safe (q := 389) hd (by decide +kernel) (by decide) (by decide)
    · exact safe (q := 857) hd (by decide +kernel) (by decide) (by decide)
    · have hq := seed2 58309 (by norm_num) (by decide) (by decide)
        ((show 58309 ∣ 1+2^(2*113) by decide +kernel).trans (lift_two ha hd))
      exact noShare 5 (by decide) (by decide) (by decide) (binary_seed_lift (d := 2) ha (by decide)) 58309 hq (by decide)
  · intro r hr
    apply exclude_odd_divisor (by decide) he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reject_child (d := 2048 * 7) (q := 86017) (r := 41)
        (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 7) (q := 86017) (by decide +kernel))
    · exact reject_thirteen (d := 2048 * 47) (q := 577537) (by norm_num) (by decide) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 47) (q := 577537) (by decide +kernel))
    · exact reject_direct (d := 2048 * 59) (q := 928473089) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 59) (q := 928473089) (by decide +kernel))
    · exact reject_direct (d := 2048 * 101) (q := 8273921) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 101) (q := 8273921) (by decide +kernel))
    · exact reject_direct (d := 2048 * 107) (q := 470265857) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 107) (q := 470265857) (by decide +kernel))
    · exact reject_direct (d := 2048 * 113) (q := 925697) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 113) (q := 925697) (by decide +kernel))
    · exact reject_direct (d := 2048 * 139) (q := 2277377) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 139) (q := 2277377) (by decide +kernel))
    · exact reject_direct (d := 2048 * 163) (q := 667649) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 163) (q := 667649) (by decide +kernel))
    · exact reject_direct (d := 2048 * 173) (q := 1417217) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 173) (q := 1417217) (by decide +kernel))
    · exact reject_direct (d := 2048 * 193) (q := 790529) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 193) (q := 790529) (by decide +kernel))
    · exact reject_direct (d := 2048 * 197) (q := 6455297) (by decide) (by decide) (by decide)
        (checked_mod (d := 2048 * 197) (q := 6455297) (by decide +kernel))
/-- Both factors exceed 5, and any common prime would divide a power of two. -/
private lemma split_seed {p : ℕ} (hp : 127 ≤ p) (ho : p%2=1) :
    ∃ u v : ℕ, 5 < u ∧ 5 < v ∧ 1+2^(2*p) = u*v ∧
      ∀ q : ℕ, q.Prime → q ∣ u → q ∣ v → q = 2 := by
  let x : ℕ := 2^(p/2)
  have hx : 4 ≤ x := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ p/2 by omega)
  have hsq : 4*x ≤ x^2 := by simpa [sq] using Nat.mul_le_mul_right x hx
  have he : (2:ℕ)^(2*p) = 4*x^4 := by
    dsimp [x]
    rw [show 2*p = 2 + p/2 * 4 by omega, pow_add, pow_mul, show (2:ℕ)^2 = 4 by decide]
  refine ⟨2*x^2+1+2*x, 2*x^2+1-2*x, by omega, by omega, ?_, ?_⟩
  · rw [he, Nat.mul_sub_left_distrib]
    apply Nat.eq_sub_of_add_eq
    ring
  · intro q hq hu hv
    have hd : q ∣ 2^(2+p/2) := by
      rw [pow_add, show (2:ℕ)^2 = 4 by decide]
      change q ∣ 4*x
      rw [show 4*x = 2*x^2+1+2*x-(2*x^2+1-2*x) by omega]
      exact Nat.dvd_sub hu hv
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)

private lemma seed_order {p q : ℕ} (hp : p.Prime) (ho : p%2=1)
    (hq : q.Prime) (h5 : q ≠ 5) (hd : q ∣ 1+2^(2*p)) :
    orderOf (-4 : ZMod q) = p ∧ p ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have e : (1:ZMod q)+4^p=0 := by
    rw [pow_mul, show (2:ℕ)^2 = 4 by decide] at hd
    simpa using (ZMod.natCast_eq_zero_iff ..).mpr hd
  have e' : (-4:ZMod q)^p = 1 := by
    have hh : Odd p := Nat.odd_iff.mpr ho
    rw [hh.neg_pow]
    linear_combination -e
  have nz : (-4:ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow hp.ne_zero] at e'
    exact zero_ne_one e'
  have ord : orderOf (-4:ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one e') with h|h
    · have he := orderOf_eq_one_iff.mp h
      have hz : (5:ZMod q) = 0 := by linear_combination -he
      have hh : q ∣ 5 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using hz)
      exact (h5 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hh)).elim
    · exact h
  refine ⟨ord, ?_⟩
  conv_lhs => rw [← ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

private lemma extract {u : ℕ} (h : 5 < u) (hn : ¬ 5 * 5 ∣ u) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 5 ∧ q ∣ u := by
  by_cases h5 : 5 ∣ u
  · obtain ⟨b,rfl⟩ := h5
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
    exact ⟨q,hq,by rintro rfl; exact hn (Nat.mul_dvd_mul_left _ hd),hd.mul_left _⟩
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
    exact ⟨q,hq,by rintro rfl; exact h5 hd,hd⟩

private lemma pairs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (ha : padicValNat 2 n % 4 = 2) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ padicValNat 2 n / 2) (hl : 127 ≤ p) :
    ∃ q r : ℕ, q ≠ r ∧ ∀ t ∈ ({q, r} : Finset ℕ), t.Prime ∧ t ∣ n ∧
      t ∣ 1+2^(2*p) ∧ orderOf (-4 : ZMod t) = p ∧ p ∣ t-1 ∧ t%3 = 1 := by
  let a := padicValNat 2 n
  let e := n.factorization 23
  have h23prime : Nat.Prime 23 := by decide
  obtain ⟨h23, hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h23mem : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h23prime, h23, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h23mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({23} : Finset ℕ))
  obtain ⟨child, seed2, unique, _, sqfree, _, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) h23prime) balance
  have h5P : 5 ∈ P := seed2 5 (by norm_num) (by decide) (by decide)
    (binary_seed_lift (d := 2) ha (by decide))

  have odd : p%2=1 := by
    have ht : ¬ 2 ∣ p := by
      intro hh
      have hh' := hh.trans hd
      omega
    omega
  obtain ⟨u,v,huv,hvv,hprod,hcop⟩ := split_seed hl odd
  have seed : u*v ∣ 2^a+1 := hprod ▸ lift_two ha hd
  have unsq : ¬ 5*5 ∣ u*v := fun h =>
    sqfree 5 (by decide) (by decide) (by decide) (h.trans seed)
  obtain ⟨q,hq,hq5,hqu⟩ := extract huv (fun h => unsq (h.mul_right _))
  obtain ⟨r,hr,hr5,hrv⟩ := extract hvv (fun h => unsq (h.mul_left _))
  have qual {t : ℕ} (ht : t.Prime) (h5 : t ≠ 5) (htd : t ∣ u*v) :
      t.Prime ∧ t ∣ n ∧ t ∣ 1+2^(2*p) ∧ orderOf (-4 : ZMod t) = p ∧ p ∣ t-1 ∧ t%3 = 1 := by
    have hd' : t ∣ 1+2^(2*p) := hprod.symm ▸ htd
    obtain ⟨hord,hm⟩ := seed_order hp odd ht h5 hd'
    have hg : p ≤ t-1 := Nat.le_of_dvd (by have := ht.two_le; omega) hm
    have hz : t ∉ ({23} : Finset ℕ) := by simp; omega
    have htP := seed2 t ht (by omega) hz (htd.trans seed)
    have htn : t ∣ n := (Nat.mem_primeFactors.mp
      (Finset.mem_erase.mp (Finset.mem_filter.mp htP).1).2).2.1
    refine ⟨ht,htn,hd',hord,hm,?_⟩
    have h3 : ¬3 ∣ t := fun h =>
      (show 3 ≠ t by omega) ((Nat.prime_dvd_prime_iff_eq (by decide) ht).mp h)
    have hh : ¬3 ∣ t+1 := fun h =>
      h5 (unique 3 (by decide) (by decide) (by decide) t htP 5 h5P h (by decide))
    omega
  have rq := qual hq hq5 (hqu.mul_right v)
  have rr := qual hr hr5 (hrv.mul_left u)
  refine ⟨q,r,?_,?_⟩
  · rintro rfl
    have hh := hcop q hq hqu hrv
    have ht := rq.2.2.2.2.2
    omega
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact rq
    · exact rr

/-- Bound the prime half-exponent under the two independent seed restrictions. -/
def H1 : Prop :=
  ∃ A : ℕ,∀ n : ℕ,Erdos1052.IsUnitaryPerfect n →
    (∀ p,p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),p ∣ n) → ¬ 16927 ∣ n →
    (∃ C ∈ ([{7,13,103,367,733,823,4231,8191,8461,16381,194671,1685503},
      {7,13,103,367,733,823,4231,8191,8461,16381,194671,3113647},
      {7,13,103,367,733,823,4231,8191,8461,16381,194671,4315903},
      {7,13,103,367,733,823,4231,8191,8461,16381,524287,775513},
      {7,13,103,367,733,823,4231,8191,8461,16921,131071,4826071},
      {7,13,103,367,733,823,4231,8191,8461,16921,131071,4845823},
      {7,13,103,367,733,823,4231,8191,8461,16921,131071,12058531},
      {7,13,103,367,733,823,4231,8191,8461,16921,135367,4315903},
      {7,13,103,367,733,823,4231,8191,8461,16921,194671,524287},
      {7,13,103,367,733,823,4231,8191,8461,16921,194671,775513},
      {7,13,103,367,733,823,4231,8191,8461,16921,194671,1048447},
      {7,13,103,367,733,823,4231,8191,8461,16921,262111,524221},
      {7,13,103,367,733,823,4231,8191,8461,16921,262111,524287}] : List (Finset ℕ)),
      ∀ p ∈ C,p ∣ n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    n.factorization 23 % 4096 = 2048 →
    (∀ s ∈ ({3,5,23,41,53,67} : Finset ℕ),¬ s ∣ n.factorization 23 / 2048) →
    (∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ r, r.Prime → r ∣ padicValNat 2 n / 2 → 127 ≤ r) →
    (∀ r ∈ ({7, 47, 59, 101, 107, 113, 139, 163, 173, 193, 197} : Finset ℕ),
      ¬ r ∣ n.factorization 23 / 2048) →
    (∀ p, p.Prime → p ∣ padicValNat 2 n / 2 →
      ∃ q r : ℕ, q ≠ r ∧ ∀ t ∈ ({q, r} : Finset ℕ), t.Prime ∧ t ∣ n ∧
        t ∣ 1+2^(2*p) ∧ orderOf (-4 : ZMod t) = p ∧ p ∣ t-1 ∧ t%3 = 1) →
    (padicValNat 2 n / 2).Prime → padicValNat 2 n ≤ A

/-- Bound the composite half-exponent with both factors at least 127. -/
def H2 : Prop :=
  ∃ A : ℕ,∀ n : ℕ,Erdos1052.IsUnitaryPerfect n →
    (∀ p,p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) → 2048 ∣ n.factorization 23 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),p ∣ n) → ¬ 16927 ∣ n →
    (∃ C ∈ ([{7,13,103,367,733,823,4231,8191,8461,16381,194671,1685503},
      {7,13,103,367,733,823,4231,8191,8461,16381,194671,3113647},
      {7,13,103,367,733,823,4231,8191,8461,16381,194671,4315903},
      {7,13,103,367,733,823,4231,8191,8461,16381,524287,775513},
      {7,13,103,367,733,823,4231,8191,8461,16921,131071,4826071},
      {7,13,103,367,733,823,4231,8191,8461,16921,131071,4845823},
      {7,13,103,367,733,823,4231,8191,8461,16921,131071,12058531},
      {7,13,103,367,733,823,4231,8191,8461,16921,135367,4315903},
      {7,13,103,367,733,823,4231,8191,8461,16921,194671,524287},
      {7,13,103,367,733,823,4231,8191,8461,16921,194671,775513},
      {7,13,103,367,733,823,4231,8191,8461,16921,194671,1048447},
      {7,13,103,367,733,823,4231,8191,8461,16921,262111,524221},
      {7,13,103,367,733,823,4231,8191,8461,16921,262111,524287}] : List (Finset ℕ)),
      ∀ p ∈ C,p ∣ n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    n.factorization 23 % 4096 = 2048 →
    (∀ s ∈ ({3,5,23,41,53,67} : Finset ℕ),¬ s ∣ n.factorization 23 / 2048) →
    (∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ r, r.Prime → r ∣ padicValNat 2 n / 2 → 127 ≤ r) →
    (∀ r ∈ ({7, 47, 59, 101, 107, 113, 139, 163, 173, 193, 197} : Finset ℕ),
      ¬ r ∣ n.factorization 23 / 2048) →
    (∀ p, p.Prime → p ∣ padicValNat 2 n / 2 →
      ∃ q r : ℕ, q ≠ r ∧ ∀ t ∈ ({q, r} : Finset ℕ), t.Prime ∧ t ∣ n ∧
        t ∣ 1+2^(2*p) ∧ orderOf (-4 : ZMod t) = p ∧ p ∣ t-1 ∧ t%3 = 1) →
    (∃ x y : ℕ, 127 ≤ x ∧ 127 ≤ y ∧ padicValNat 2 n / 2 = x*y) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 2 (max A B), ?_⟩
  intro n hn hu he h20 h28 ha hc h169 hlist h3 h11 hl ho
  obtain ⟨hd,hp,hx⟩ := cuts hn hu ha (hc 13 (by decide)) (hc 103 (by decide)) hl
  have hpair := fun p h h' => pairs hn hu ha p h h' (hp p h h')
  let r := padicValNat 2 n / 2
  by_cases small : r ≤ 1
  · dsimp [r] at small
    omega
  by_cases prime : r.Prime
  · have h := hA n hn hu he h20 h28 ha hc h169 hlist h3 h11 hl ho hd hp hx hpair prime
    omega
  have large (w : ℕ) (hw : w ∣ r) (h1 : 1 < w) : 127 ≤ w :=
    (hp w.minFac (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd _).trans hw)).trans
      (Nat.minFac_le (by omega))
  obtain ⟨x,y,hx',hy',heq⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ r by omega)).mp prime
  have xx : 1 < x := by
    by_contra! h
    have h' := Nat.mul_le_mul_right y h
    omega
  have yy : 1 < y := by
    by_contra! h
    have h' := Nat.mul_le_mul_left x h
    omega
  have h := hB n hn hu he h20 h28 ha hc h169 hlist h3 h11 hl ho hd hp hx hpair
    ⟨x,y,large x ⟨y,heq.symm⟩ xx,large y ⟨x,by rw [mul_comm, heq]⟩ yy,heq.symm⟩
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
