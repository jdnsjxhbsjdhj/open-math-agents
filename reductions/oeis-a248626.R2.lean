import OMAStatements.S_oeis_a248626
import Mathlib

-- Reduction oeis-a248626.R2
-- Credit: @Ethant35

/-!
Prime ranks, long progressions and a collision estimate for A248626

For an odd prime p write r for its one-based rank and d for the order
of two modulo p. Every positive r−jd with j positive is a valid input,
witnessed by m=jd. When r>d, the smallest such input is 1+f, where
f=(r−1) mod d. Call f the label.

Fix a window size B. We consider primes with d>B, d≥8, gcd(B,d)=1
and r>(B+1)d. Each such prime gives a whole cycle of valid inputs,
one in every residue class modulo B. The problem is to get the actual
small representatives 1,...,B.

The proof establishes three unconditional results.

* power_band gives X^s different periods in (X^s,X^(s+1)] for every
  sufficiently large X at each fixed positive integer s. All the
  primitive primes at any chosen period have rank larger than any
  prescribed constant times the period, with the threshold on X
  depending on that constant and s.
* full_cycle supplies a common prime for arbitrarily late complete
  cycles. No fixed congruence class is omitted.
* count_below gives, for every fixed positive modulus and residue,
  a lower bound of order (log Y)^(4s/(7(s+1))) on the number of
  valid inputs through Y. It uses the four-projection inequality of
  Katz and Tao. The exponent can approach 4/7 from below.

The reduction uses two further estimates. H1 asks only for one
unspecified label below B on arbitrarily late intervals containing
at least X distinct periods in (X,X²]. We prove this many periods exist
at every sufficiently large scale. Repeated applications give an
unbounded count of small labels with multiplicity. H2 controls ordered
collisions between distinct primes. If even one label were absent,
Cauchy–Schwarz would contradict this bound once the count exceeds B³.
These are sufficient estimates. We do not prove them here. They would
also give witnesses of unbounded period for each fixed input.
-/

namespace OMA.R_oeis_a248626_R2
open OMA.S_oeis_a248626 Finset

/-- One small label, with no prescribed value, in arbitrarily late
intervals with sufficiently many distinct periods. -/
def H1 : Prop :=
  ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ Y : ℕ, ∃ X ≥ Y,
    let P := (2^(X^2) : ℕ).primesLE.filter fun p =>
      let d := orderOf (2 : ZMod p)
      X < d ∧ d ≤ X^2 ∧ B < d ∧ 8 ≤ d ∧ B.Coprime d ∧ (B+1)*d < p.primeCounting
    X ≤ (P.image fun p => orderOf (2 : ZMod p)).card →
      ∃ p ∈ P, (p.primeCounting-1) % orderOf (2 : ZMod p) < B

/-- Collision estimate at arbitrarily large window sizes and cutoffs.
Two distinct primes are counted in both orders if their labels agree.
The factor (B+1)/B² is slightly above the balanced rate 1/B. -/
def H2 : Prop :=
  ∀ B₀ : ℕ, ∃ B ≥ B₀, ∀ Y : ℕ, ∃ X ≥ Y,
    let P := X.primesLE.filter fun p =>
      let d := orderOf (2 : ZMod p)
      B < d ∧ 8 ≤ d ∧ B.Coprime d ∧ (B+1)*d < p.primeCounting
    let f := fun p : ℕ => (p.primeCounting-1) % orderOf (2 : ZMod p)
    let H := P.filter fun p => f p < B
    B^2 * ((H ×ˢ H).filter (fun x => x.1 ≠ x.2 ∧ f x.1 = f x.2)).card ≤
      (B+1) * H.card^2

/- Primitive divisors. The largest prime factor is written inline. -/

-- Credit: @bennybuoy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos1052.erdos_1052.R1.H2.R5.H2.R1.H1.R2.H1.lean#L4-L346 (via LTS Wiki)
-- The cyclotomic proof of Bang's theorem is due to @sebastianbachmaier.
-- The supporting lemmas follow mo-383878 by @JamesSlash and Erdos1052 R5.H1 by @Hankyone.
open Polynomial

lemma maxPF_mem {n : ℕ} (h : 1 < n) : (n.primeFactors.sup id) ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (n.primeFactors.sup id).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : (n.primeFactors.sup id) ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ (n.primeFactors.sup id) :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma dvd_sub_one_of_orderOf {q d : ℕ} [Fact q.Prime] (h : orderOf (2 : ZMod q) = d)
    (hd : 0 < d) : d ∣ q - 1 := by
  have h1 : (2 : ZMod q) ^ d = 1 := by rw [← h]; exact pow_orderOf_eq_one 2
  rw [← h]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0
  rw [h0, zero_pow hd.ne'] at h1
  exact zero_ne_one h1

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have : Fact q.Prime := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (n.primeFactors.sup id) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0:ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow2 : ∀ r : ℕ, 11 ≤ r → (r : ℝ) * (Real.sqrt 2 + 1) < Real.sqrt 2 ^ r - 1 := by
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ht' : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
      rw [show 11 = 2 * 5 + 1 by rfl, pow_succ, pow_mul, ht2]; norm_num
    rw [this]; push_cast; nlinarith
  | succ r hr ih =>
    have h1 := mul_lt_mul_of_pos_left ih (by linarith : (0:ℝ) < Real.sqrt 2)
    push_cast
    rw [pow_succ]
    have : (11:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := h1
  omega

lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2:ℂ) (cyclotomic n ℂ)‖ = ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2:ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
    simpa using this
  have hodd : ¬ (2:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2:ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2
    have := dvd_sub h2 h
    norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    have : Fact q.Prime := Fact.mk hq
    have : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2:ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by
    rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : (n.primeFactors.sup id).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ (n.primeFactors.sup id) := by
    have := le_maxPF (by omega) hq0 hq0n
    have := hq0.two_le
    omega
  set r := (n.primeFactors.sup id) with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hnm; omega
    · exact h
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2:ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex] at LB
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2n] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r:ℝ) < ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    apply conclude _ _ _ _ _ (by positivity) LB
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        have hφ2 := totient_ge_two m hm3
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num)
        · rw [hr3']; norm_num
        · rw [hr3']
          calc ((3:ℕ):ℝ) ≤ (23/10) ^ 2 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hφ2
      · apply pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity)
        · have := grow3 r hr4
          have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        · exact le_self_pow₀ (by linarith) hφ
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) := by
        have h1 : 3 ≤ r ^ (s - 1) :=
          le_trans hr3 (Nat.le_self_pow (by omega) r)
        calc (14 / 5 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
      apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
      · exact grow _ hu r hr3
      · exact le_self_pow₀ (by linarith) hφ
  have : ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith

/- A multiplicative sieve. Work with products, so that the cost of the
Chinese remainder modulus can be controlled without a prime asymptotic. -/

/-- Prime sets avoiding all small primes with a prescribed Euler product ratio. -/
lemma prime_pool (R : ℕ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ R < q) ∧
      R * (∏ q ∈ S, (q-1)) ≤ ∏ q ∈ S, q := by
  have hlarge : ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ R < q) ∧
      (R:ℝ) ≤ ∑ q ∈ S, (1:ℝ)/q := by
    by_contra! h
    apply Nat.Primes.not_summable_one_div
    apply summable_of_sum_le (c:=(R:ℝ)+∑ q ∈ range (R+1), (1:ℝ)/q) (fun p => by positivity)
    intro u
    let U := u.image (fun p : Nat.Primes => (p:ℕ))
    have hu (q) (hq : q ∈ U) : q.Prime := by
      obtain ⟨p,_,rfl⟩ := mem_image.mp hq
      exact p.property
    rw [show (∑ p ∈ u, (1:ℝ) / (p:ℕ)) = ∑ q ∈ U, (1:ℝ)/q from
      (sum_image (s:=u) (g:=fun p : Nat.Primes => (p:ℕ)) (f:=fun q : ℕ => (1:ℝ)/q) (fun _ _ _ _ e => Subtype.ext e)).symm]
    rw [← sum_filter_add_sum_filter_not U (fun q => R < q)]
    refine add_le_add (h _ (fun q hq => ⟨hu q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩)).le ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact mem_range.mpr (by have := (mem_filter.mp hq).2; omega)
    · intros; positivity
  obtain ⟨S,hS,hr⟩ := hlarge
  have hprod (T : Finset ℕ) (ht : ∀ q ∈ T, q.Prime) :
      (∏ q ∈ T, ((q:ℝ)-1)) * (1+∑ q ∈ T, (1:ℝ)/q) ≤ ∏ q ∈ T, (q:ℝ) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
      have ht' (p) (hp : p ∈ T) := ht p (mem_insert_of_mem hp)
      have htwo : (2:ℝ) ≤ q := by exact_mod_cast (ht q (mem_insert_self _ _)).two_le
      have hqpos : (0:ℝ) < q := by linarith
      have hP : 0 ≤ ∏ p ∈ T, ((p:ℝ)-1) := prod_nonneg fun p hp =>
        sub_nonneg.mpr (by exact_mod_cast (ht' p hp).one_le)
      rw [prod_insert hq,prod_insert hq,sum_insert hq]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih ht') hqpos.le)
      have h := sum_nonneg (s:=T) (f:=fun p : ℕ => (1:ℝ)/p) (by intros; positivity)
      have haux : ((q:ℝ)-1)*(1+(1/(q:ℝ) + ∑ p ∈ T, (1:ℝ)/p)) ≤
          (q:ℝ)*(1+∑ p ∈ T, (1:ℝ)/p) := by
        have he : (q:ℝ)*(1/q) = 1 := by field_simp
        have hp : 0 ≤ (1:ℝ)/q := by positivity
        linarith
      rw [mul_right_comm,← mul_assoc, mul_right_comm (q:ℝ)]
      exact mul_le_mul_of_nonneg_right haux hP
  refine ⟨S,hS,?_⟩
  have h := hprod S (fun q hq => (hS q hq).1)
  have hm : (∏ q ∈ S, ((q:ℝ)-1)) * (R:ℝ) ≤ ∏ q ∈ S, (q:ℝ) := by
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : (R:ℝ) ≤ 1+∑ q ∈ S, (1:ℝ)/q)
      (prod_nonneg fun p hp => sub_nonneg.mpr (by exact_mod_cast (hS p hp).1.one_le))) h
  rw [mul_comm]
  have he : (∏ q ∈ S, ((q:ℝ)-1)) = ((∏ q ∈ S, (q-1) : ℕ):ℝ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (hS p hp).1.one_le,Nat.cast_one]
  rw [he, ← Nat.cast_prod] at hm
  exact_mod_cast hm

/-- At each modulus, remove a residue class of largest product. -/
lemma thin_once (T : Finset ℕ) (q : ℕ) (hq : 0 < q) (f : ℕ → Fin q)
    (hT : ∀ p ∈ T, 0 < p) :
    ∃ c : Fin q, (∏ p ∈ T with f p ≠ c, p)^q ≤ (∏ p ∈ T, p)^(q-1) := by
  let g (c : Fin q) := ∏ p ∈ T with f p = c, p
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨c,_,hmax⟩ := exists_max_image univ g univ_nonempty
  have hge : (∏ p ∈ T, p) ≤ g c ^ q := by
    rw [← prod_fiberwise T f (fun x => x)]
    simpa using prod_le_prod' hmax
  let v := ∏ p ∈ T with f p ≠ c, p
  have he : g c * v = ∏ p ∈ T, p := prod_filter_mul_prod_filter_not T (fun p => f p = c) _
  refine ⟨c,?_⟩
  have hp : 0 < ∏ p ∈ T, p := prod_pos hT
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← pow_succ',Nat.sub_add_cancel hq]
  change _ * v^q ≤ _
  calc
    _ ≤ (g c)^q * v^q := Nat.mul_le_mul_right _ hge
    _ = _ := by rw [← mul_pow,he]

lemma thin_many (S T : Finset ℕ) (hs : ∀ q ∈ S, 0 < q) (ht : ∀ p ∈ T, 0 < p)
    (f : ℕ → ℕ → ℕ) (hf : ∀ q ∈ S, ∀ p, f q p < q) :
    ∃ (U : Finset ℕ) (a : ℕ → ℕ), U ⊆ T ∧
      (∀ p ∈ T, p ∉ U → ∃ q ∈ S, f q p = a q) ∧
      (∏ p ∈ U, p)^(∏ q ∈ S, q) ≤ (∏ p ∈ T, p)^(∏ q ∈ S, (q-1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨T,fun _ => 0,Subset.rfl,by simp,by simp⟩
  | @insert q S hq ih =>
    obtain ⟨V,b,hV,hb,hg⟩ := ih (fun r h => hs _ (mem_insert_of_mem h))
      (fun r h => hf _ (mem_insert_of_mem h))
    let c := fun p => (⟨f q p,hf q (mem_insert_self _ _) p⟩ : Fin q)
    obtain ⟨r,hr⟩ := thin_once V q (hs q (mem_insert_self _ _)) c (fun p h => ht p (hV h))
    let U := V.filter (fun p => c p ≠ r)
    refine ⟨U, Function.update b q r.val, (filter_subset _ _).trans hV,?_,?_⟩
    · intro p hp hu
      by_cases hv : p ∈ V
      · have hc : c p = r := by
          by_contra h
          exact hu (mem_filter.mpr ⟨hv,h⟩)
        exact ⟨q,mem_insert_self _ _,by rw [Function.update_self]; exact congrArg Fin.val hc⟩
      obtain ⟨s,h₁,h₂⟩ := hb p hp hv
      refine ⟨s,mem_insert_of_mem h₁,?_⟩
      rw [Function.update_of_ne (show s ≠ q by rintro rfl; exact hq h₁),h₂]
    · rw [prod_insert hq,prod_insert hq,pow_mul,pow_mul]
      apply le_trans (Nat.pow_le_pow_left hr _)
      rw [← pow_mul, ← pow_mul, mul_comm (q-1), mul_comm (q-1), pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hg _

lemma inv_hit (q k : ℕ) (hq : q.Prime) (hk : ¬ q ∣ k) :
    q ∣ k * (-(k:ZMod q)⁻¹).val + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h : (k : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hk
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    ZMod.natCast_zmod_val,mul_neg,mul_inv_cancel₀ h,neg_add_cancel]

lemma shifted_inv_hit {q k b : ℕ} (hq : q.Prime) (hb : ¬ q ∣ b) (hkb : q ∣ k+b) :
    q ∣ k * (b:ZMod q)⁻¹.val + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h : (b : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hb
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add] at hkb
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    ZMod.natCast_zmod_val,eq_neg_of_add_eq_zero_left hkb,neg_mul,mul_inv_cancel₀ h,neg_add_cancel]

lemma large_survivors {b R y : ℕ} (S : Finset ℕ) (hby : b ≤ y)
    (hS : ∀ q ∈ S, q.Prime ∧ q ∣ b ∧ q ≤ y)
    (hr : R * (∏ q ∈ S, (q-1)) ≤ ∏ q ∈ S, q) :
    ∃ (U : Finset ℕ) (a : ℕ → ℕ),
      (∀ p ∈ U, p.Prime ∧ y < p ∧ p ≤ R*y) ∧ (∏ p ∈ U, p) ≤ 4^y ∧
      ∀ p : ℕ, p.Prime → y < p → p ≤ R*y → p ∉ U →
        ∃ q ∈ S, q ∣ (p-b)*a q + 1 := by
  let T := (R*y).primesLE.filter (y < ·)
  have ht (p) (hp : p ∈ T) : p.Prime ∧ y < p ∧ p ≤ R*y := by
    exact ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,(mem_filter.mp hp).2,
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩
  let f := fun q p : ℕ => (-((p-b:ℕ):ZMod q)⁻¹).val
  have hf (q) (hq : q ∈ S) (p) : f q p < q := by
    have : NeZero q := ⟨(hS q hq).1.ne_zero⟩
    exact ZMod.val_lt _
  obtain ⟨U,a,hU,ha,hpow⟩ := thin_many S T (fun q hq => (hS q hq).1.pos)
    (fun p hp => (ht p hp).1.pos) f hf
  refine ⟨U,a,fun p hp => ht p (hU hp),?_,?_⟩
  · have htprod : (∏ p ∈ T, p) ≤ 4^(R*y) := by
      apply le_trans _ (primorial_le_four_pow _)
      rw [primorial,← Nat.primesLE_eq_filter_range]
      apply prod_le_prod_of_subset_of_one_le (filter_subset _ _) (by intros; omega)
      exact fun q hq _ => (Nat.prime_of_mem_primesLE hq).one_le
    have hpS : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS q hq).1.pos
    apply le_of_pow_le_pow_left₀ hpS.ne' (by positivity : 0 ≤ (4:ℕ)^y)
    apply hpow.trans
    apply le_trans (Nat.pow_le_pow_left htprod _)
    rw [← pow_mul,← pow_mul,mul_comm R y,mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left y hr)
  · intro p hp hy hrp hu
    obtain ⟨q,hq,he⟩ := ha p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hrp,hp⟩,hy⟩) hu
    refine ⟨q,hq,?_⟩
    rw [← he]
    apply inv_hit q _ (hS q hq).1
    intro hd
    have hdiv := Nat.dvd_add hd (hS q hq).2.1
    rw [Nat.sub_add_cancel (by omega : b ≤ p)] at hdiv
    have hqp := (Nat.dvd_prime hp).mp hdiv
    have hqt := (hS q hq).1.two_le
    have hqy := (hS q hq).2.2
    omega

/-- A shifted integer not absorbed by the ordinary small primes is
either smooth over the fixed exceptions or a single large prime. -/
lemma classify_shift {v R y c : ℕ} (hv : 0 < v) (hbound : v ≤ R*y)
    (hRy : R ≤ y) (S : Finset ℕ) (hs : ∀ p ∈ S, R < p ∧ p < c) :
    v ∈ (R*y).smoothNumbersUpTo c ∨
    (∃ q ∈ y.primesLE, q ∉ S ∧ q ∣ v) ∨ (v.Prime ∧ y < v) := by
  by_cases h : v ∈ c.smoothNumbers
  · exact .inl (Nat.mem_smoothNumbersUpTo.mpr ⟨hbound,h⟩)
  right
  rw [Nat.mem_smoothNumbers'] at h
  push Not at h
  obtain ⟨p,hp,hd,hc⟩ := h
  by_cases hpy : p ≤ y
  · exact .inl ⟨p,Nat.mem_primesLE.mpr ⟨hpy,hp⟩,fun hm => (hs p hm).2.not_ge hc,hd⟩
  obtain ⟨a,ha⟩ := hd
  by_cases ha1 : a=1
  · rw [ha1,mul_one] at ha
    exact .inr ⟨ha.symm ▸ hp,by omega⟩
  have ha0 : 0 < a := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    rw [mul_zero] at ha
    omega
  have haR : a < R := by
    by_contra! hle
    have hlt := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hpy) ha0
    have h' := Nat.mul_le_mul_left y hle
    rw [mul_comm R y] at hbound
    omega
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd ha1
  have hq' := Nat.le_of_dvd ha0 hqa
  exact .inl ⟨q,Nat.mem_primesLE.mpr ⟨by omega,hq⟩,fun hm => by have := (hs q hm).1; omega,
    ha.symm ▸ dvd_mul_of_dvd_right hqa p⟩

lemma assign_aux (T U : Finset ℕ) (h : T.card ≤ U.card) (f : ℕ → ℕ → ℕ) :
    ∃ (P : Finset ℕ) (a : ℕ → ℕ), P ⊆ U ∧ P.card ≤ T.card ∧
      ∀ k ∈ T, ∃ q ∈ P, a q = f q k := by
  classical
  induction T using Finset.induction_on generalizing U with
  | empty => exact ⟨∅,fun _ => 0,empty_subset _,by simp,by simp⟩
  | @insert k T hk ih =>
    rw [card_insert_of_notMem hk] at h
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨P,a,hP,hcard,ha⟩ := ih (U.erase q) (by rw [card_erase_of_mem hq]; omega)
    refine ⟨insert q P, Function.update a q (f q k),
      insert_subset hq (hP.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hk]
      exact (card_insert_le _ _).trans (by omega)
    · intro i hi
      rcases mem_insert.mp hi with rfl|ht
      · exact ⟨q,mem_insert_self _ _,Function.update_self ..⟩
      obtain ⟨r,hr,hf⟩ := ha i ht
      exact ⟨r,mem_insert_of_mem hr,by rw [Function.update_of_ne (mem_erase.mp (hP hr)).1,hf]⟩

/- Bounds for the size of the sieve and auxiliary moduli. -/

/-- An integral form of the elementary prime-counting lower bound. -/
lemma rank_bound {x e : ℕ} (hx : 1 < x) (he : x < 2^e) :
    x ≤ e*(x.primeCounting + 1) := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have he' : (x:ℝ)+1 ≤ (2:ℝ)^e := by exact_mod_cast (show x+1 ≤ 2^e by omega)
  have h := (div_le_iff₀ (Real.log_pos hx')).mp (Chebyshev.pi_ge x)
  have hlog := Real.log_le_log (by positivity) he'
  rw [Real.log_pow] at hlog
  have hl : Real.log x ≤ e*Real.log 2 :=
    (Real.log_le_log (by positivity) (show (x:ℝ) ≤ (x:ℝ)+1 by linarith)).trans hlog
  have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
  have hfinal : (x:ℝ)*Real.log 2 ≤ (e*(x.primeCounting+1):ℝ)*Real.log 2 := by
    linarith
  exact_mod_cast (le_of_mul_le_mul_right hfinal (Real.log_pos (by norm_num : (1:ℝ)<2)))

/-- Powers of adjacent sufficiently large integers are within a factor
of two. We keep the construction entirely at integral scales. -/
lemma adjacent_scale {n k : ℕ} (hn : 64 ≤ n) (hk : 65^k ≤ 2*64^k) :
    (n+1)^k ≤ 2*n^k := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64^k by positivity)
  calc
    _ = (64*(n+1))^k := by rw [mul_pow]
    _ ≤ (65*n)^k := Nat.pow_le_pow_left (by omega) _
    _ = 65^k * n^k := mul_pow _ _ _
    _ ≤ 2*64^k*n^k := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

lemma exp_dominates {n : ℕ} (hn : 128 ≤ n) : n^16 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    exact lt_of_le_of_lt (adjacent_scale (n:=n) (k:=16) (by omega) (by decide))
      (by rw [mul_comm (2^n)]; exact Nat.mul_lt_mul_of_pos_left ih (by decide))

/-- Every sufficiently large X has a fourth-power scale y=u^4
with 8y ≤ log base two of X < 16y. -/
lemma choose_scale (B : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ u : ℕ, B ≤ u ∧ 4 ≤ u ∧ u^16 < 2^u ∧
      2^(8*u^4) ≤ X ∧ X < 2^(16*u^4) := by
  refine ⟨2^(8*(B+128)^4),?_⟩
  intro X hX
  have he : ∃ n : ℕ, X < 2^(8*(n+1)^4) := by
    refine ⟨X,lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) ?_)⟩
    have h : X+1 ≤ (X+1)^4 := Nat.le_self_pow (by decide) _
    omega
  let u := Nat.find he
  have hu : X < 2^(8*(u+1)^4) := Nat.find_spec he
  have hb : B+128 ≤ u := by
    by_contra! h
    have h' : (u+1)^4 ≤ (B+128)^4 := Nat.pow_le_pow_left (by omega) _
    exact hu.not_ge ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 h')).trans hX)
  have hl : 2^(8*u^4) ≤ X := by
    have hm := Nat.find_min he (show u-1 < u by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ u by omega)] at hm
    exact le_of_not_gt hm
  have hadj : (u+1)^4 ≤ 2*u^4 := adjacent_scale (by omega) (by decide)
  exact ⟨u,by omega,by omega,exp_dominates (by omega),hl,
    hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma small_smooth {R u c : ℕ} (hR : 1 ≤ R)
    (hc : 2^c.primesBelow.card * R ≤ u) :
    ((R*u^4).smoothNumbersUpTo c).card ≤ u^3 := by
  apply (Nat.smoothNumbersUpTo_card_le _ _).trans
  have hx : (R*u^4).sqrt ≤ R*u^2 := by
    apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    rw [sq]
    apply (Nat.sqrt_le _).trans
    calc
      _ = R * (u^2)^2 := by ring
      _ ≤ R^2 * (u^2)^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by rw [mul_pow]
  calc
    _ ≤ 2 ^ c.primesBelow.card * (R*u^2) := Nat.mul_le_mul_left _ hx
    _ = 2 ^ c.primesBelow.card * R * u^2 := by ring
    _ ≤ u*u^2 := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

lemma many_aux {u R : ℕ} (hu : 4 ≤ u) (hR : R ≤ u) (hpow : u^16 < 2^u) :
    u^3 ≤ ((u^16).primesLE \ (R*u^4).primesLE).card := by
  have hcount := rank_bound (show 1 < u^16 by exact Nat.one_lt_pow (by decide) (by omega)) hpow
  have h1 : R*u^4 ≤ u^5 := by
    calc
      _ ≤ u*u^4 := Nat.mul_le_mul_right _ hR
      _ = _ := by ring
  have h2 : (R*u^4).primesLE.card ≤ u^5+1 := by
    rw [Nat.primesLE_eq_filter_range]
    exact (card_filter_le _ _).trans (by rw [card_range]; omega)
  have h3 : 3*u^5 < (u^16).primeCounting := by
    have h4 : 4*u^6 ≤ u^16 := by
      calc
        _ ≤ u*u^6 := Nat.mul_le_mul_right _ hu
        _ = u^7 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    by_contra! he
    have hh := Nat.mul_le_mul_left u (show (u^16).primeCounting+1 ≤ 3*u^5+1 by omega)
    have hm : u < u^6 := by
      simpa using pow_lt_pow_right₀ (show 1<u by omega) (by decide : 1 < 6)
    nlinarith only [h4, hcount,hh,hm]
  have h5 : u^3 ≤ u^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hh := le_card_sdiff (R*u^4).primesLE (u^16).primesLE
  rw [Nat.primesLE_card_eq_primeCounting (u^16)] at hh
  omega

/-- Realize all residue choices at a single integer d, keeping d small. -/
lemma merge_classes (P : Finset ℕ) (a : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∃ d : ℕ, 8*(∏ p ∈ P, p) ≤ d ∧ d < 9*(∏ p ∈ P, p) ∧
      ∀ q ∈ P, q < d ∧ d ≡ a q [MOD q] := by
  have h0 : ∀ p ∈ P, id p ≠ 0 := fun p h => (hp p h).ne_zero
  have hco : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p h q h' he => (Nat.coprime_primes (hp p h) (hp q h')).mpr he
  let r := Nat.chineseRemainderOfFinset a id P h0 hco
  let M := ∏ p ∈ P, p
  have hr : r.val < M := Nat.chineseRemainderOfFinset_lt_prod a id h0 hco
  refine ⟨r.val + 8*M,by change 8*M ≤ _; omega,by change _ < 9*M; omega,?_⟩
  intro q hq
  have hd : q ∣ M := dvd_prod_of_mem (fun x => x) hq
  have hqM := Nat.le_of_dvd (by omega : 0 < M) hd
  refine ⟨by omega,?_⟩
  have he : 8*M ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 8)
  exact (he.add_left r.val).trans (by rw [add_zero]; exact r.property q hq)

set_option maxHeartbeats 1600000 in
/-- Cover k d + 1 for a long initial run of multipliers k. The shift
b is the product of a fixed exceptional set S. Small primes outside S
can cover k+b instead. For large prime values of k+b every modulus
in S is coprime to k, so a greedy sieve can discard most of their
product. The remaining smooth shifts use separate auxiliary primes. -/
lemma sieve_gap (R N : ℕ) (hR : 2 ≤ R) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ y a M : ℕ, R ≤ y ∧ N ≤ y ∧
      2^(8*y) ≤ X ∧ X < 2^(16*y) ∧ y ≤ M ∧ M ≤ 2^(5*y) ∧
      8*M ≤ a ∧ a < 9*M ∧
      ∀ j : ℕ, (∀ t : ℕ, 1 ≤ t → t ≤ R → t.Coprime (a+j*M)) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ (R-1)*y → ¬(k*(a+j*M)+1).Prime := by
  classical
  obtain ⟨S,hS,hr⟩ := prime_pool R
  let b := ∏ q ∈ S, q
  let c := b+1
  have hb : 0 < b := prod_pos fun p hp => (hS p hp).1.pos
  have hdS (q) (hq : q ∈ S) : q ∣ b := dvd_prod_of_mem (fun p => p) hq
  have hSc (q) (hq : q ∈ S) : q < c := Nat.lt_succ_of_le (Nat.le_of_dvd hb (hdS q hq))
  obtain ⟨X₀,hscale⟩ := choose_scale (R+N+b+2^c.primesBelow.card*R)
  refine ⟨X₀,?_⟩
  intro X hX
  obtain ⟨u,hsize,hu,hex,hlo,hhi⟩ := hscale X hX
  let y := u^4
  have hR' : R ≤ u := by omega
  have huy : u ≤ y := Nat.le_self_pow (by decide) _
  have hry : R ≤ y := by omega
  have hby : b ≤ y := by omega
  have hss (q) (hq : q ∈ S) : q.Prime ∧ q ∣ b ∧ q ≤ y :=
    ⟨(hS q hq).1,hdS q hq,(Nat.le_of_dvd hb (hdS q hq)).trans hby⟩
  obtain ⟨U,a,hU,hcost,hsieve⟩ := large_survivors S hby hss hr
  let T := (R*y).smoothNumbersUpTo c
  let V := (u^16).primesLE \ (R*y).primesLE
  have hT : T.card ≤ u^3 := small_smooth (by omega) (by omega)
  obtain ⟨P,f,hP,hcard,hf⟩ := assign_aux T V (hT.trans (many_aux hu hR' hex))
    (fun q v => (-((v-b:ℕ):ZMod q)⁻¹).val)
  have hP' (p) (hp : p ∈ P) : p.Prime ∧ R*y < p ∧ p ≤ u^16 := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hP hp)
    obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp h₁
    exact ⟨hpr,lt_of_not_ge (fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,hpr⟩)),hl⟩
  have hpCost : (∏ p ∈ P, p) ≤ 2^y := by
    calc
      _ ≤ (u^16)^P.card := prod_le_prod' (fun p hp => (hP' p hp).2.2) |>.trans_eq (by simp)
      _ ≤ (2^u)^(u^3) := le_trans (Nat.pow_le_pow_left hex.le _)
        (Nat.pow_le_pow_right (by positivity) (hcard.trans hT))
      _ = _ := by rw [← pow_mul,show u*u^3 = y by unfold y; ring]
  have hyR : y ≤ R*y := Nat.le_mul_of_pos_left y (by omega)
  let W := y.primesLE ∪ U ∪ P
  have hw (q) (hq : q ∈ W) : q.Prime := by
    rcases mem_union.mp hq with h|h
    · rcases mem_union.mp h with h|h
      · exact Nat.prime_of_mem_primesLE h
      · exact (hU q h).1
    · exact (hP' q h).1
  let M := ∏ p ∈ W, p
  have hsplit : M = primorial y * (∏ p ∈ U, p) * (∏ p ∈ P, p) := by
    have hdis : Disjoint y.primesLE U := disjoint_left.mpr fun p h h' =>
      (hU p h').2.1.not_ge (Nat.mem_primesLE.mp h).1
    have hdis' : Disjoint (y.primesLE ∪ U) P := by
      refine disjoint_left.mpr (fun p h h' => (hP' p h').2.1.not_ge ?_)
      exact (mem_union.mp h).elim (fun h => (Nat.mem_primesLE.mp h).1.trans hyR)
        (fun h => (hU p h).2.2)
    unfold M W
    rw [prod_union hdis',prod_union hdis,Nat.primesLE_eq_filter_range,primorial]
  have hMy : y ≤ M := by
    rw [hsplit]
    have hu0 : 0 < ∏ p ∈ U, p := prod_pos fun p hp => (hU p hp).1.pos
    have hp0 : 0 < ∏ p ∈ P, p := prod_pos fun p hp => (hP' p hp).1.pos
    exact le_trans le_primorial_self (le_trans (Nat.le_mul_of_pos_right _ hu0)
      (Nat.le_mul_of_pos_right _ hp0))
  have hM : M ≤ 2^(5*y) := by
    rw [hsplit]
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (primorial_le_four_pow y) hcost) hpCost)
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let g := fun q => if q ∈ P then f q else if q ∈ S then a q else (b:ZMod q)⁻¹.val
  obtain ⟨d₀,hd₁,hd₂,hmod₀⟩ := merge_classes W g hw
  refine ⟨y,d₀,M,hry,by omega,hlo,hhi,hMy,hM,hd₁,hd₂,?_⟩
  intro j
  let d := d₀+j*M
  have hmod (q) (hq : q ∈ W) : q < d ∧ d ≡ g q [MOD q] := by
    have hdq : q ∣ M := dvd_prod_of_mem (fun p => p) hq
    have hj : j*M ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdq _)
    exact ⟨lt_of_lt_of_le (hmod₀ q hq).1 (Nat.le_add_right _ _),
      (hj.add_left d₀).trans (by rw [add_zero]; exact (hmod₀ q hq).2)⟩
  have rough (t : ℕ) (ht : 1 ≤ t) (htR : t ≤ R) : t.Coprime d := by
    apply Nat.coprime_of_dvd
    intro q hq hqt hqd
    have hqR := (Nat.le_of_dvd ht hqt).trans htR
    have hqy := hqR.trans hry
    have hqP : q ∉ P := fun e => (hP' q e).2.1.not_ge (hqy.trans hyR)
    have hqS : q ∉ S := fun e => (hS q e).2.not_ge hqR
    have hqb : ¬ q ∣ b := by
      intro h
      apply hqS
      rw [← Nat.primeFactors_prod (fun q hq => (hS q hq).1)]
      exact Nat.mem_primeFactors.mpr ⟨hq,h,hb.ne'⟩
    have hqW : q ∈ W := mem_union_left _ (mem_union_left _ (Nat.mem_primesLE.mpr ⟨hqy,hq⟩))
    have he : b*d ≡ 1 [MOD q] := by
      apply ((hmod q hqW).2.mul_left b).trans
      simp only [g,if_neg hqP,if_neg hqS]
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
      exact ZMod.mul_val_inv (hq.coprime_iff_not_dvd.mpr hqb).symm
    exact hq.not_dvd_one ((he.dvd_iff dvd_rfl).mp (dvd_mul_of_dvd_right hqd b))
  refine ⟨rough,?_⟩
  intro k hk hky
  change ¬(k*d+1).Prime
  have hbound : k+b ≤ R*y := by
    rw [Nat.sub_mul,one_mul] at hky
    omega
  have ordinary (q) (hqw : q ∈ W) (hl : q ≤ R*y) (hn : q ∉ S) (hdiv : q ∣ k+b) :
      q ∣ k*g q+1 := by
    have hqP : q ∉ P := fun hp => (hP' q hp).2.1.not_ge hl
    have hqb : ¬ q ∣ b := by
      intro h
      apply hn
      rw [← Nat.primeFactors_prod (fun q hq => (hS q hq).1)]
      exact Nat.mem_primeFactors.mpr ⟨hw q hqw,h,hb.ne'⟩
    rw [show g q = (b:ZMod q)⁻¹.val by simp [g,hqP,hn]]
    exact shifted_inv_hit (hw q hqw) hqb hdiv
  have hit : ∃ q ∈ W, q ∣ k*g q+1 := by
    rcases classify_shift (by omega : 0 < k+b) hbound hry S
      (fun p hp => ⟨(hS p hp).2,hSc p hp⟩) with hv|⟨q,hq,hn,hdv⟩|⟨hp,hl⟩
    · obtain ⟨q,hq,hval⟩ := hf (k+b) hv
      refine ⟨q,mem_union_right _ hq,?_⟩
      rw [show g q = f q by simp [g,hq],hval,Nat.add_sub_cancel]
      apply inv_hit q k (hP' q hq).1
      intro he
      have := Nat.le_of_dvd hk he
      have := (hP' q hq).2.1
      omega
    · have hwq : q ∈ W := mem_union_left _ (mem_union_left _ hq)
      exact ⟨q,hwq,ordinary q hwq ((Nat.mem_primesLE.mp hq).1.trans hyR) hn hdv⟩
    · by_cases ht : k+b ∈ U
      · have he : k+b ∈ W := mem_union_left _ (mem_union_right _ ht)
        exact ⟨k+b,he,ordinary _ he hbound (fun e => hl.not_ge (hss _ e).2.2) dvd_rfl⟩
      obtain ⟨q,hq,hqdiv⟩ := hsieve _ hp hl hbound ht
      have hqP : q ∉ P := fun he => (hP' q he).2.1.not_ge ((hss _ hq).2.2.trans hyR)
      have hqW : q ∈ W := mem_union_left _ (mem_union_left _
        (Nat.mem_primesLE.mpr ⟨(hss _ hq).2.2,(hS _ hq).1⟩))
      refine ⟨q,hqW,?_⟩
      rw [Nat.add_sub_cancel] at hqdiv
      simpa only [g,if_neg hqP,if_pos hq] using hqdiv
  obtain ⟨q,hq,hqdiv⟩ := hit
  have hdiv : q ∣ k*d+1 :=
    (((hmod q hq).2.mul_left k).add_right 1).dvd_iff dvd_rfl |>.mpr hqdiv
  intro hp
  have hlt := (hmod q hq).1
  have hgt := (hw q hq).one_lt
  have := Nat.le_mul_of_pos_left d hk
  rcases (Nat.dvd_prime hp).mp hdiv with h|h <;> omega

/- From a prime of given order to progressions of valid offsets. -/

lemma nth_rank {p : ℕ} (hp : p.Prime) : nthPrime p.primeCounting = p := by
  unfold nthPrime Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ,if_pos hp,Nat.add_sub_cancel,Nat.nth_count hp]

lemma rank_hit {d p j n : ℕ} (hp : p.Prime) (hd : 0 < d) (hj : 0 < j)
    (ho : orderOf (2 : ZMod p) = d) (hn : n+j*d = p.primeCounting) :
    ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m+n) ∣ 2^m-1 := by
  refine ⟨j*d,Nat.mul_pos hj hd,?_⟩
  rw [add_comm,hn,nth_rank hp,← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ (2:ℕ)^(j*d)),
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm j d,pow_mul,← ho,pow_orderOf_eq_one,one_pow]

/-- At every sufficiently large scale X, there are X^s distinct steps in (X^s,X^(s+1)].
All the primitive primes for each such step have high enough rank for a
full progression, and each step avoids all small prime factors. -/
lemma power_band (L s : ℕ) (hs : 1 ≤ s) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ A M : ℕ, L < X ∧ 0 < M ∧
      ∀ j < X^s,
        let d := A + j*M
        X^s < d ∧ d ≤ X^(s+1) ∧ 8 ≤ d ∧ (∀ t : ℕ, 1 ≤ t → t ≤ L → t.Coprime d) ∧
        ∀ p : ℕ, p.Prime → orderOf (2 : ZMod p) = d → (L+1)*d < p.primeCounting := by
  let E := 16*s+10
  let R := E*(L+2)+1
  have hE : 1 ≤ E := by unfold E; omega
  have hLR : L+2 ≤ E*(L+2) := Nat.le_mul_of_pos_left _ hE
  obtain ⟨X₀,hbands⟩ := sieve_gap R 0 (by unfold R; omega)
  refine ⟨X₀,?_⟩
  intro X hX₀
  obtain ⟨y,a,M,hRy,_,hlo,hhi,hyM,hM,ha₁,ha₂,hgap'⟩ := hbands X hX₀
  have hR : 2 ≤ R := by unfold R; omega
  have hyX : y < X := lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hlo)
  have hpM : 0 < M := by omega
  let W := X^s
  have hXW : X ≤ W := Nat.le_self_pow (by omega) _
  refine ⟨a+W*M,M,by unfold R at hRy; omega,hpM,?_⟩
  intro j hj
  dsimp only
  rw [add_assoc,← add_mul]
  change j < W at hj
  let d := a+(W+j)*M
  have hXd : W < d := by
    have h := Nat.le_mul_of_pos_right (W+j) hpM
    unfold d
    omega
  have hd : 8 ≤ d := by unfold d; omega
  have hmult : d ≤ W*(2^2*2^(5*y)) := by
    have hX : 5 ≤ W := by
      unfold R at hRy
      have : 10 ≤ E*(L+2) :=
        (show 10 ≤ E by unfold E; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
      omega
    calc
      d ≤ 9*M + (W+j)*M := Nat.add_le_add_right ha₂.le _
      _ = (9+W+j)*M := by ring
      _ ≤ (W*2^2)*2^(5*y) := Nat.mul_le_mul (by omega) hM
      _ = _ := by ring
  have hd' : d < 2^((16*s+8)*y) := by
    have hW : W < 2^(16*y*s) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left hhi (by omega)
    apply lt_of_le_of_lt hmult
    calc
      _ < 2^(16*y*s)*(2^2*2^(5*y)) := Nat.mul_lt_mul_of_pos_right hW (by positivity)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hd2 : d ≤ X^(s+1) := by
    rw [pow_succ]
    apply hmult.trans
    apply Nat.mul_le_mul_left
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hlo
  obtain ⟨rough,hgap⟩ := hgap' (W+j)
  refine ⟨hXd,hd2,hd,fun t h ht => rough t h (by unfold R; omega),?_⟩
  let x := (R-1)*y*d
  have hx : 1 < x := by
    have h1 : 0 < (R-1)*y := Nat.mul_pos (by omega) (by omega)
    exact lt_of_lt_of_le (by omega : 1 < d) (Nat.le_mul_of_pos_left d h1)
  have hx2 : x < 2^(E*y) := by
    have hy2 : y < 2^y := Nat.lt_two_pow_self
    calc
      x < 2^y * 2^y * 2^((16*s+8)*y) :=
        Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul (by omega) hy2.le) hd' (by positivity)
      _ = _ := by rw [← pow_add,← pow_add]; unfold E; congr 1; ring
  have hr : (L+1)*d < x.primeCounting := by
    have h := rank_bound hx hx2
    change (R-1)*y*d ≤ _ at h
    rw [show R-1 = E*(L+2) by unfold R; omega] at h
    have hcancel : (L+2)*d ≤ x.primeCounting+1 := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < E) (by omega : 0 < y))
      nlinarith only [h]
    nlinarith only [hcancel,hd]
  intro p hp ho
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := dvd_sub_one_of_orderOf ho (by omega)
  change p-1 = d*k at hk
  have hp' := hp.two_le
  have hpk : p = k*d+1 := by rw [mul_comm k d]; omega
  have hk1 : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,zero_mul] at hpk
    omega
  have hgt : (R-1)*y < k := by
    by_contra! hh
    exact hgap k hk1 hh (hpk ▸ hp)
  have hxp : x ≤ p := (Nat.mul_le_mul_right d hgt.le).trans (by omega)
  exact hr.trans_le (Nat.monotone_primeCounting hxp)

lemma step_band (L : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ A M : ℕ, L < X ∧ 0 < M ∧
      ∀ j < X,
        let d := A + j*M
        X < d ∧ d ≤ X^2 ∧ 8 ≤ d ∧ (∀ t : ℕ, 1 ≤ t → t ≤ L → t.Coprime d) ∧
        ∀ p : ℕ, p.Prime → orderOf (2 : ZMod p) = d → (L+1)*d < p.primeCounting := by
  simpa only [pow_one] using power_band L 1 le_rfl

/-- Arbitrarily far out, a whole arithmetic progression of prescribed
length is certified by one common prime. Its step can also be prescribed
to exceed any prior bound. -/
lemma long_runs (L N : ℕ) :
    ∃ d p : ℕ, N < d ∧ 8 ≤ d ∧ p.Prime ∧ orderOf (2 : ZMod p) = d ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ L → t.Coprime d) ∧ (L+1)*d < p.primeCounting ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ L →
        N < p.primeCounting-j*d ∧
        ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m+(p.primeCounting-j*d)) ∣ 2^m-1 := by
  obtain ⟨X₀,hX₀⟩ := step_band L
  let X := X₀+N+1
  have hNX : N < X := by unfold X; omega
  obtain ⟨d,M,_,_,hband⟩ := hX₀ X (by unfold X; omega)
  have hh₀ := hband 0 (by omega)
  simp only [zero_mul,add_zero] at hh₀
  obtain ⟨hXd,_,hd8,rough,h⟩ := hh₀
  have hd := hNX.trans hXd
  obtain ⟨p,hp,ho⟩ := zsigmondy d (by omega)
  have hR := h p hp ho
  refine ⟨d,p,hd,hd8,hp,ho,rough,hR,?_⟩
  intro j hj hjL
  have h' := Nat.mul_le_mul_right d hjL
  rw [add_mul,one_mul] at hR
  exact ⟨by omega,rank_hit hp (by omega) hj ho (by omega)⟩

lemma solve_residue {B d : ℕ} (hB : 1 ≤ B) (hcop : B.Coprime d) (r z : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ B ∧ z+j*d ≡ r [MOD B] := by
  let f : Fin B → Fin B := fun i => ⟨(z+(i.val+1)*d)%B,Nat.mod_lt _ hB⟩
  have hi : Function.Injective f := by
    intro i j he
    have h : z+(i.val+1)*d ≡ z+(j.val+1)*d [MOD B] := congrArg Fin.val he
    have h' := (h.add_left_cancel' z).cancel_right_of_coprime hcop
    exact Fin.ext ((h'.add_right_cancel' 1).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi ⟨r%B,Nat.mod_lt _ hB⟩
  exact ⟨j.val+1,by omega,j.isLt,congrArg Fin.val hj⟩

/-- For each modulus one prime gives valid offsets in *every* residue
class, with the offsets and the step all beyond the specified cutoff. -/
lemma full_cycle (B N : ℕ) (hB : 1 ≤ B) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧
      (let d := orderOf (2 : ZMod p)
       B < d ∧ 8 ≤ d ∧ B.Coprime d ∧ (B+1)*d < p.primeCounting ∧
       ∀ r : ℕ, ∃ n : ℕ, N < n ∧ n ≡ r [MOD B] ∧
         ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m+n) ∣ 2^m-1) := by
  obtain ⟨d,p,hd,hd₈,hp,ho,hrough,hr,hh⟩ := long_runs B (N+B)
  have : Fact p.Prime := ⟨hp⟩
  have hpd := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega)
    (dvd_sub_one_of_orderOf ho (by omega))
  have hc := hrough B hB le_rfl
  refine ⟨p,by omega,hp,?_⟩
  dsimp only
  rw [ho]
  refine ⟨by omega,hd₈,hc,hr,?_⟩
  intro r
  obtain ⟨j,hj,hjb,he⟩ := solve_residue hB hc p.primeCounting r
  obtain ⟨hn,hit⟩ := hh j hj hjb
  refine ⟨p.primeCounting-j*d,by omega,?_,hit⟩
  apply Nat.ModEq.add_right_cancel' (j*d)
  rw [Nat.sub_add_cancel (by omega : j*d ≤ p.primeCounting)]
  exact he.symm

lemma prime_size {d p : ℕ} (hd : 1 ≤ d)
    (ho : orderOf (2 : ZMod p) = d) : p ≤ 2^d := by
  have he : p ∣ 2^d-1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ (2:ℕ)^d),
      ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      ← ho,pow_orderOf_eq_one]
  have hpow : 1 < (2:ℕ)^d := Nat.one_lt_pow (by omega) (by decide)
  exact (Nat.le_of_dvd (by omega) he).trans (Nat.sub_le _ _)

/- Counting offsets in a prescribed residue class. -/

lemma fibre_square {α β : Type} [DecidableEq β] (H : Finset α) (f : α → β)
    (U : Finset β) (h : ∀ i ∈ H, f i ∈ U) :
    H.card^2 ≤ U.card * ((H ×ˢ H).filter (fun x => f x.1 = f x.2)).card := by
  let v := fun r => (H.filter (fun i => f i=r)).card
  have hv : (∑ r ∈ U, v r) = H.card := (card_eq_sum_card_fiberwise h).symm
  let D := (H ×ˢ H).filter (fun x => f x.1 = f x.2)
  have hm (x : α × α) (hx : x ∈ D) : f x.1 ∈ U :=
    h x.1 (mem_product.mp (mem_filter.mp hx).1).1
  have he : (∑ r ∈ U, v r ^ 2) = D.card := by
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl fun r _ => ?_
    unfold v
    rw [sq,← card_product]
    congr 1
    ext ⟨i,j⟩
    simp only [D,mem_product,mem_filter]
    grind
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℕ)) v
  simpa only [one_mul,hv,one_pow,sum_const,smul_eq_mul,mul_one,he] using hc

/-- The four-projection argument of Katz and Tao, Bounds on arithmetic
projections and applications to the Kakeya conjecture (1999), Section 4.
Here a,b,c,e are the terms at 0,6,3,4 of progressions in U. -/
lemma four_projections {X : ℕ} (U : Finset ℕ) (a b c e : Fin X → ℕ)
    (hu : ∀ i, a i ∈ U ∧ b i ∈ U ∧ c i ∈ U ∧ e i ∈ U)
    (hc : ∀ i, a i+b i = 2*c i) (he : ∀ i, a i+2*b i = 3*e i)
    (hd : ∀ i j, b i + a j = b j + a i → i=j) : X^4 ≤ U.card^7 := by
  let I := (univ : Finset (Fin X))
  let V := (I ×ˢ I).filter (fun z => a z.1 = a z.2)
  have hV : X^2 ≤ U.card * V.card := by
    simpa only [I,card_univ,Fintype.card_fin] using
      fibre_square I a U (fun i _ => (hu i).1)
  let f := fun z : Fin X × Fin X => (e z.1,b z.2)
  let T := (V ×ˢ V).filter (fun z => f z.1 = f z.2)
  have hT : V.card^2 ≤ U.card^2 * T.card := by
    simpa only [card_product, sq] using fibre_square V f (U ×ˢ U)
      (fun z _ => mem_product.mpr ⟨(hu z.1).2.2.2,(hu z.2).2.1⟩)
  have hinj : T.card ≤ U.card^3 := by
    have hp : (U ×ˢ U ×ˢ U).card = U.card^3 := by rw [card_product,card_product]; ring
    apply le_trans _ hp.le
    apply card_le_card_of_injOn
      (fun z => (c z.1.1,c z.1.2,b z.2.1))
    · rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ _
      exact mem_product.mpr ⟨(hu i).2.2.1,mem_product.mpr ⟨(hu j).2.2.1,(hu k).2.1⟩⟩
    rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ hz ⟨⟨i',j'⟩,⟨k',l'⟩⟩ hz' heq
    change ((i,j),(k,l)) ∈ T at hz
    change ((i',j'),(k',l')) ∈ T at hz'
    simp only [T,V,I,mem_filter,mem_product,mem_univ,f,Prod.mk.injEq,true_and] at hz hz' heq
    have ci := hc i
    have ci' := hc i'
    have cj := hc j
    have cj' := hc j'
    have ei := he i
    have ei' := he i'
    have ek := he k
    have ek' := he k'
    have hl : l=l' := hd l l' (by omega)
    subst l'
    have hk : k=k' := hd k k' (by omega)
    have hj : j=j' := hd j j' (by omega)
    have hi : i=i' := hd i i' (by omega)
    rw [hi,hj,hk]
  calc
    X^4 = (X^2)^2 := by ring
    _ ≤ (U.card * V.card)^2 := Nat.pow_le_pow_left hV _
    _ = U.card^2 * V.card^2 := mul_pow _ _ _
    _ ≤ U.card^2 * (U.card^2 * U.card^3) :=
      Nat.mul_le_mul_left _ (hT.trans (Nat.mul_le_mul_left _ hinj))
    _ = _ := by ring

/-- Use seven consecutive terms within a fixed residue class. -/
lemma class_seven {B X Y d : ℕ} (hB : 1 ≤ B) (hd : X < d) (hmax : d ≤ Y)
    (h₈ : 8 ≤ d) (hc : B.Coprime d)
    (hp : ∀ p : ℕ, p.Prime → orderOf (2 : ZMod p) = d →
      (7*B+1)*d < p.primeCounting) (r : ℕ) :
    ∃ a : ℕ, ∀ t : ℕ, t ≤ 6 →
      let n := a+t*(B*d)
      X < n ∧ n ≤ 2^Y ∧ n ≡ r [MOD B] ∧
        ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m+n) ∣ 2^m-1 := by
  obtain ⟨p,hpr,ho⟩ := zsigmondy d (by omega)
  have hrank := hp p hpr ho
  have hsize := (prime_size (by omega) ho).trans (Nat.pow_le_pow_right (by decide) hmax)
  have hrp : p.primeCounting ≤ p+1 := by
    rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_range]
    exact (card_filter_le _ _).trans_eq (card_range _)
  obtain ⟨j,hj,hjb,he⟩ := solve_residue hB hc p.primeCounting r
  have h1 := Nat.mul_le_mul_right d hjb
  have h2 := Nat.le_mul_of_pos_left d hj
  rw [add_mul,one_mul,mul_assoc] at hrank
  let a := p.primeCounting - (j+6*B)*d
  have ha : a+j*d+6*(B*d) = p.primeCounting := by
    unfold a
    rw [add_mul,mul_assoc]
    omega
  have h₀ (t : ℕ) : t*(B*d) ≡ 0 [MOD B] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hbase : a ≡ r [MOD B] := by
    apply Nat.ModEq.add_right_cancel' (j*d)
    have hshift := (h₀ 6).add_left (a+j*d)
    rw [ha,add_zero] at hshift
    exact hshift.symm.trans he.symm
  refine ⟨a,?_⟩
  intro t ht
  dsimp only
  have hle := Nat.mul_le_mul_right (B*d) ht
  have hoff : a+t*(B*d) ≡ r [MOD B] :=
    ((h₀ t).add_left a).trans (by rw [add_zero]; exact hbase)
  refine ⟨by omega,by omega,hoff,rank_hit hpr (by omega) (by omega : 0<j+(6-t)*B) ho ?_⟩
  rw [add_mul,mul_assoc,Nat.sub_mul]
  omega

/-- Quantitative consequence independent of both hypotheses. For fixed
positive B and s and all sufficiently large X, each residue class has
at least X^(4s/7) valid inputs in (X^s,2^(X^(s+1))]. -/
lemma many_per_class (B s : ℕ) (hB : 1 ≤ B) (hs : 1 ≤ s) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ r : ℕ, ∃ U : Finset ℕ,
      (X^s)^4 ≤ U.card^7 ∧ ∀ n ∈ U, X^s < n ∧ n ≤ 2^(X^(s+1)) ∧ n ≡ r [MOD B] ∧
        ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m+n) ∣ 2^m-1 := by
  obtain ⟨X₀,hX₀⟩ := power_band (7*B) s hs
  refine ⟨X₀,?_⟩
  intro X hX r
  obtain ⟨A,M,_,hM,h⟩ := hX₀ X hX
  have hrun (i : Fin (X^s)) := class_seven hB (h i.val i.isLt).1 (h i.val i.isLt).2.1
    (h i.val i.isLt).2.2.1 ((h i.val i.isLt).2.2.2.1 B hB (by omega))
    (h i.val i.isLt).2.2.2.2 r
  choose a hhit using hrun
  let y := fun (i : Fin (X^s)) (t : ℕ) => a i+t*(B*(A+i.val*M))
  let U := (univ ×ˢ range 7).image (fun z : Fin (X^s) × ℕ => y z.1 z.2)
  have hmem (i : Fin (X^s)) (t : ℕ) (ht : t ≤ 6) : y i t ∈ U :=
    mem_image.mpr ⟨(i,t),mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le ht)⟩,rfl⟩
  refine ⟨U,?_,?_⟩
  · apply four_projections U (fun i => y i 0) (fun i => y i 6) (fun i => y i 3) (fun i => y i 4)
    · intro i
      exact ⟨hmem i _ (by decide),hmem i _ (by decide),hmem i _ (by decide),hmem i _ (by decide)⟩
    · intro i; unfold y; ring
    · intro i; unfold y; ring
    · intro i j he
      unfold y at he
      have hb : B*(A+i.val*M) = B*(A+j.val*M) := by omega
      have hm := Nat.eq_of_mul_eq_mul_left hB hb
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel hm))
  · intro n hn
    obtain ⟨⟨i,t⟩,ht,rfl⟩ := mem_image.mp hn
    exact hhit i t (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ht).2))

/-- In every fixed residue class, the count up to Y grows at least
as a constant times (log base two of Y)^(4s/(7(s+1))) for each s ≥ 1.
All inequalities here are integral. This holds without H1 or H2. -/
lemma count_below (B s : ℕ) (hB : 1 ≤ B) (hs : 1 ≤ s) :
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ r : ℕ, ∃ U : Finset ℕ,
      Y.log2^(4*s) ≤ 2^((s+1)*(4*s)) * U.card^(7*(s+1)) ∧
      ∀ n ∈ U, 1 ≤ n ∧ n ≤ Y ∧ n ≡ r [MOD B] ∧
        ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m+n) ∣ 2^m-1 := by
  obtain ⟨X₀,hX₀⟩ := many_per_class B s hB hs
  refine ⟨2^((X₀+1)^(s+1)),?_⟩
  intro Y hY r
  have hpos : Y ≠ 0 := (lt_of_lt_of_le (by positivity) hY).ne'
  have he : ∃ x : ℕ, Y < 2^((x+1)^(s+1)) :=
    ⟨Y,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_succ Y).trans (Nat.le_self_pow (by omega) _)))⟩
  let X := Nat.find he
  have hhi : Y < 2^((X+1)^(s+1)) := Nat.find_spec he
  have hx : X₀ < X := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) (s+1)
    exact hhi.not_ge ((Nat.pow_le_pow_right (by decide) h').trans hY)
  have hlo : 2^(X^(s+1)) ≤ Y := by
    have hm := Nat.find_min he (show X-1 < X by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ X by omega)] at hm
    exact le_of_not_gt hm
  obtain ⟨U,hU,hu⟩ := hX₀ X hx.le r
  refine ⟨U,?_,?_⟩
  · have hlog : Y.log2 ≤ (2*X)^(s+1) :=
      ((Nat.log2_lt hpos).mpr hhi).le.trans (Nat.pow_le_pow_left (by omega) _)
    calc
      _ ≤ ((2*X)^(s+1))^(4*s) := Nat.pow_le_pow_left hlog _
      _ = 2^((s+1)*(4*s)) * ((X^s)^4)^(s+1) := by
        rw [← pow_mul,mul_pow,← pow_mul,← pow_mul]
        congr 2
        ring
      _ ≤ 2^((s+1)*(4*s)) * (U.card^7)^(s+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU _)
      _ = _ := by rw [← pow_mul]
  · intro n hn
    obtain ⟨hn₁,hn₂,hn₃,hm⟩ := hu n hn
    exact ⟨by omega,hn₂.trans hlo,hn₃,hm⟩

/- Use the sieve on the square intervals appearing in H1. -/

lemma many_steps (B : ℕ) (hB : 1 ≤ B) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let P := (2^(X^2) : ℕ).primesLE.filter fun p =>
        let d := orderOf (2 : ZMod p)
        X < d ∧ d ≤ X^2 ∧ B < d ∧ 8 ≤ d ∧ B.Coprime d ∧ (B+1)*d < p.primeCounting
      X ≤ (P.image fun p => orderOf (2 : ZMod p)).card := by
  obtain ⟨X₀,hX₀⟩ := step_band B
  refine ⟨X₀,?_⟩
  intro X hX
  obtain ⟨A,M,hBX,hM,h⟩ := hX₀ X hX
  dsimp only
  apply le_trans (card_range X).symm.le
  apply card_le_card_of_injOn (fun j => A+j*M)
  · intro j hj
    obtain ⟨hd,hmax,h₈,hr,hp⟩ := h j (mem_range.mp hj)
    obtain ⟨p,hpr,ho⟩ := zsigmondy (A+j*M) (by omega)
    have hsz := (prime_size (by omega) ho).trans (Nat.pow_le_pow_right (by decide) hmax)
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hsz,hpr⟩,?_⟩,ho⟩
    rw [ho]
    exact ⟨hd,hmax,hBX.trans hd,h₈,hr B hB le_rfl,hp p hpr ho⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel he)

/-- Repeatedly use the coarse estimate on new intervals. Its one
small label in a rich interval gives a new prime each time. -/
lemma many_labels (h₁ : H1) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ M : ℕ, ∃ Y : ℕ, ∀ X ≥ Y,
      let P := X.primesLE.filter fun p =>
        let d := orderOf (2 : ZMod p)
        B < d ∧ 8 ≤ d ∧ B.Coprime d ∧ (B+1)*d < p.primeCounting
      M ≤ (P.filter fun p => (p.primeCounting-1) % orderOf (2 : ZMod p) < B).card := by
  obtain ⟨C,hC⟩ := h₁
  refine ⟨C+1,?_⟩
  intro B hB M
  obtain ⟨N,hN⟩ := many_steps B (by omega)
  let good := fun p : ℕ =>
    let d := orderOf (2 : ZMod p)
    B < d ∧ 8 ≤ d ∧ B.Coprime d ∧ (B+1)*d < p.primeCounting
  let small := fun p : ℕ => (p.primeCounting-1) % orderOf (2 : ZMod p) < B
  induction M with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨Y,hY⟩ := ih
    obtain ⟨Z,hYZ,hZ⟩ := hC B (by omega) (Y+N)
    obtain ⟨p,hp,hl⟩ := hZ (hN Z (by omega))
    obtain ⟨hp',hZp,_,hd,h₈,hcop,hr⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primesLE hp'
    have : Fact p.Prime := ⟨hpr⟩
    have hpd := Nat.le_of_dvd (show 0 < p-1 by have := hpr.two_le; omega)
      (dvd_sub_one_of_orderOf (d:=orderOf (2 : ZMod p)) rfl (by omega))
    have hy : Y < p := by omega
    refine ⟨p,fun X hX => ?_⟩
    have hin : insert p ((Y.primesLE.filter good).filter small) ⊆
        ((X.primesLE.filter good).filter small) := by
      apply insert_subset
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hX,hpr⟩,hd,h₈,hcop,hr⟩,hl⟩
      exact filter_subset_filter _ (filter_subset_filter _ (Nat.primesLE_mono (hy.le.trans hX)))
    have hnot : p ∉ (Y.primesLE.filter good).filter small := fun h =>
      hy.not_ge (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    have h := card_le_card hin
    rw [card_insert_of_notMem hnot] at h
    exact le_trans (Nat.succ_le_succ (hY Y le_rfl)) h

/- Convert collision control into coverage of every small label. -/

lemma hit_label {p d n : ℕ} (hp : p.Prime) (hd : 0 < d) (hn : 1 ≤ n)
    (ho : orderOf (2 : ZMod p) = d) (hgt : d < p.primeCounting)
    (hl : (p.primeCounting-1)%d = n-1) :
    ∃ m : ℕ, 1 ≤ m ∧ nthPrime (m+n) ∣ 2^m-1 := by
  have he := Nat.mod_add_div (p.primeCounting-1) d
  rw [hl,mul_comm] at he
  exact rank_hit hp hd (Nat.div_pos (by omega : d ≤ p.primeCounting-1) hd) ho (by omega)

/-- Count ordered collisions of distinct indices by splitting into
fibres. Cauchy–Schwarz gives a lower bound if a label is absent. -/
lemma collision_bound (H : Finset ℕ) (f : ℕ → ℕ) (U : Finset ℕ)
    (h : ∀ p ∈ H, f p ∈ U) :
    H.card^2 ≤ U.card *
      (((H ×ˢ H).filter (fun x => x.1 ≠ x.2 ∧ f x.1=f x.2)).card + H.card) := by
  let D := (H ×ˢ H).filter (fun x => f x.1=f x.2)
  have hfull : D.card = ((H ×ˢ H).filter (fun x => x.1 ≠ x.2 ∧ f x.1=f x.2)).card + H.card := by
    have hdiag : D.filter (fun x => ¬ x.1 ≠ x.2) = H.diag := by
      ext ⟨i,j⟩
      simp only [D,mem_filter,mem_product,mem_diag,not_not]
      grind
    have hoff : D.filter (fun x => x.1 ≠ x.2) =
        (H ×ˢ H).filter (fun x => x.1 ≠ x.2 ∧ f x.1=f x.2) := by
      ext x
      simp only [D,mem_filter]
      tauto
    have heq := card_filter_add_card_filter_not (s:=D) (fun x => x.1 ≠ x.2)
    rw [hdiag,hoff,diag_card] at heq
    exact heq.symm
  rw [← hfull]
  exact fibre_square H f U h

lemma force_buckets {B : ℕ} (hB : 2 ≤ B) (H : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ H, f p < B) (hbig : B^3 < H.card)
    (hcol : B^2 * ((H ×ˢ H).filter (fun x => x.1 ≠ x.2 ∧ f x.1=f x.2)).card ≤
      (B+1) * H.card^2) : ∀ z < B, ∃ p ∈ H, f p=z := by
  intro z hz
  by_contra! h
  let T := ((H ×ˢ H).filter (fun x => x.1 ≠ x.2 ∧ f x.1=f x.2)).card
  have hbound : H.card^2 ≤ (B-1)*(T + H.card) := by
    have hh := collision_bound H f ((range B).erase z)
      (fun p hp => mem_erase.mpr ⟨h p hp,mem_range.mpr (hf p hp)⟩)
    rwa [card_erase_of_mem (mem_range.mpr hz),card_range] at hh
  change B^2 * T ≤ _ at hcol
  let n := B-1
  have hbn : B=n+1 := by unfold n; omega
  have h₁ := Nat.mul_le_mul_left (B^2) hbound
  have h₂ := Nat.mul_le_mul_left (B-1) hcol
  have hs : H.card^2 ≤ (B-1) * B^2 * H.card := by
    rw [hbn,Nat.add_sub_cancel] at h₁ h₂ ⊢
    nlinarith only [h₁,h₂]
  have hlt : (B-1) * B^2 < H.card :=
    lt_of_le_of_lt ((Nat.mul_le_mul_right (B^2) (Nat.sub_le B 1)).trans (by rw [← pow_succ'])) hbig
  exact (Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < H.card)).not_ge (by rwa [← sq])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248626.main := by
  intro h₁ h₂ n hn
  obtain ⟨B₀,hB₀⟩ := many_labels h₁
  obtain ⟨B,hB,h₂⟩ := h₂ (B₀+n+2)
  obtain ⟨Y,hY⟩ := hB₀ B (by omega) (B^3+1)
  obtain ⟨X,hX,hcol⟩ := h₂ Y
  let P := X.primesLE.filter fun p =>
    let d := orderOf (2 : ZMod p)
    B < d ∧ 8 ≤ d ∧ B.Coprime d ∧ (B+1)*d < p.primeCounting
  let f := fun p : ℕ => (p.primeCounting-1) % orderOf (2 : ZMod p)
  let H := P.filter fun p => f p < B
  obtain ⟨p,hp,hl⟩ := force_buckets (B:=B) (by omega) H f
    (fun i hi => (mem_filter.mp hi).2) (hY X hX) hcol (n-1) (by omega)
  obtain ⟨hp',hd,h₈,_,hgt⟩ := mem_filter.mp (show p ∈ P from (mem_filter.mp hp).1)
  have hle := Nat.le_mul_of_pos_left (orderOf (2 : ZMod p)) (by omega : 0 < B+1)
  exact hit_label (Nat.prime_of_mem_primesLE hp') (by omega) hn rfl (hle.trans_lt hgt) hl

end OMA.R_oeis_a248626_R2
