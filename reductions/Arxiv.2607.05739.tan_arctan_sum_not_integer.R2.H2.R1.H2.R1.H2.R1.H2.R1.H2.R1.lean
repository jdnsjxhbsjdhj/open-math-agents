import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Super-exponential sandwich, split-factorial divisibility, mid-range prime dichotomy,
and squarefreeness above n for R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.

Beyond 2^1024 (k >= 453), any surviving integral tangent quotient satisfies five sharper invariants:
1. Split-factorial divisibility of A n: for every prime p = 1 mod 4, Hensel lifting of a root
   u^2 = -1 mod p^e and counting residue classes in [1, n] force p^(v_p(n!)) | A n, i.e.,
   n.factorial.factorization p <= (A n).natAbs.factorization p.
2. Squarefreeness of 1 + m^2 above n: for every prime p > n, (1 + m.natAbs^2).factorization p <= 1.
3. Exact dichotomy on mid-range split primes n < p <= 2*n: writing r in [1, p/2] for the
   smaller root of r^2 + 1 = 0 mod p, either p <= n + r (forcing p | A n and p nmid 1 + m^2)
   or n + r < p (forcing p nmid A n, v_p(1 + m^2) = 1, and p | m - r).
4. Super-exponential sandwich for both |m| and |A n|: an elementary Mertens-mod-4 bound via
   the alternating Leibniz series and Chebyshev psi proves
   n^(9*n/20) <= m.natAbs <= n^(3*n/5) and n^(9*n/20) <= (A n).natAbs <= n^(3*n/5).
5. Super-exponential angle-grid proximity: |angleSum n - k * pi / 2| <= 1 / n^(9*n/20).

This splits R2.H2.R1.H2.R1.H2.R1.H2.R1.H2 cleanly across the 1280-bit and 1536-bit boundaries:
- H1: finite exclusion of half-periods 453 <= k <= 565 (covering 2^1024 <= n < 2^1280).
- H2: finite exclusion of half-periods 566 <= k <= 678 (covering 2^1280 <= n < 2^1536 and k = 678).
- H3: sharpened tail above 2^1536 (k >= 679) carrying the super-exponential sandwich,
  super-exponential angle proximity, split-factorial divisibility, squarefreeness above n,
  mid-range split-prime dichotomy, and all prior invariants.
-/

namespace ArctanR2H2Tail1536

open Arxiv.«2607.05739» Finset Filter
open scoped Topology ArithmeticFunction

-- Section 1: Split-factorial divisibility of A n

private lemma exists_sq_neg_one_pow {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) (e : ℕ) :
    ∃ u : ℤ, (p : ℤ) ^ e ∣ 1 + u ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hodd : p ≠ 2 := by omega
  have hne3 : p % 4 ≠ 3 := by omega
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    cases e with
    | zero =>
      obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hne3
      refine ⟨(r.val : ℤ), ?_⟩
      rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sq, ← hr]
      ring
    | succ e =>
      obtain ⟨u, c, hc⟩ := ih
      have hpu : ¬ (p : ℤ) ∣ u := by
        intro hdu
        have h1 : (p : ℤ) ∣ 1 + u ^ 2 :=
          (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero e)).trans ⟨c, hc⟩
        have h2 : (p : ℤ) ∣ u ^ 2 := dvd_pow hdu (by decide : 2 ≠ 0)
        have h3 : (p : ℤ) ∣ 1 := by
          have := dvd_sub h1 h2
          simpa only [add_sub_cancel_right] using this
        have hnat : p ∣ 1 := by exact_mod_cast h3
        exact hp.not_dvd_one hnat
      have hp2 : ¬ (p : ℤ) ∣ 2 := by
        intro hd
        have hnat : p ∣ 2 := by exact_mod_cast hd
        have hle := Nat.le_of_dvd (by decide) hnat
        have := hp.two_le
        omega
      have h2u_ne : ((2 * u : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : (p : ℤ) ∣ 2 * u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
        · exact hp2 h
        · exact hpu h
      let tZ : ZMod p := -((c : ℤ) : ZMod p) * ((2 * u : ℤ) : ZMod p)⁻¹
      let t : ℤ := (tZ.val : ℤ)
      have hcong : (p : ℤ) ∣ c + 2 * u * t := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have ht : ((t : ℤ) : ZMod p) = tZ := by simp [t]
        push_cast
        rw [show (2 : ZMod p) * (u : ZMod p) * (t : ZMod p) =
          ((2 * u : ℤ) : ZMod p) * ((t : ℤ) : ZMod p) by push_cast; ring, ht]
        dsimp only [tZ]
        rw [neg_mul, mul_neg, mul_left_comm, mul_inv_cancel₀ h2u_ne, mul_one, add_neg_cancel]
      obtain ⟨k, hk⟩ := hcong
      refine ⟨u + t * (p : ℤ) ^ (e + 1), ?_⟩
      refine ⟨k + t ^ 2 * (p : ℤ) ^ e, ?_⟩
      have hpow1 : (p : ℤ) ^ (e + 1 + 1) = (p : ℤ) ^ (e + 1) * (p : ℤ) := pow_succ (p : ℤ) (e + 1)
      have hpow2 : ((p : ℤ) ^ (e + 1)) ^ 2 = (p : ℤ) ^ (e + 1 + 1) * (p : ℤ) ^ e := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      calc
        1 + (u + t * (p : ℤ) ^ (e + 1)) ^ 2
            = (1 + u ^ 2) + 2 * u * t * (p : ℤ) ^ (e + 1) + t ^ 2 * ((p : ℤ) ^ (e + 1)) ^ 2 := by ring
        _ = (p : ℤ) ^ (e + 1) * (c + 2 * u * t) + t ^ 2 * ((p : ℤ) ^ (e + 1 + 1) * (p : ℤ) ^ e) := by
            rw [hc, hpow2]; ring
        _ = (p : ℤ) ^ (e + 1) * ((p : ℤ) * k) + (p : ℤ) ^ (e + 1 + 1) * (t ^ 2 * (p : ℤ) ^ e) := by
            rw [hk]; ring
        _ = (p : ℤ) ^ (e + 1 + 1) * (k + t ^ 2 * (p : ℤ) ^ e) := by rw [hpow1]; ring

private lemma count_linear_dvd_ge {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    {u : ℤ} (hcop : ¬ (p : ℤ) ∣ u) :
    n / p ^ j ≤ ((Icc 1 n).filter (fun i : ℕ => (p : ℤ) ^ j ∣ 1 + u * (i : ℤ))).card := by
  let q := p ^ j
  have hq_pos : 0 < q := pow_pos hp.pos j
  let _ : NeZero q := ⟨hq_pos.ne'⟩
  have hu_cop : Nat.Coprime u.natAbs q := by
    have h1 : Nat.Coprime u.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr fun h => hcop (Int.natCast_dvd.mpr h)).symm
    exact h1.pow_right j
  have hu_unit : IsUnit (u : ZMod q) := by
    have hnat : IsUnit ((u.natAbs : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime u.natAbs q).mpr hu_cop
    rcases Int.natAbs_eq u with h | h
    · have hcast : (u : ZMod q) = ((u.natAbs : ℕ) : ZMod q) := by
        conv_lhs => rw [h]
        exact Int.cast_natCast u.natAbs
      rwa [hcast]
    · have hcast : (u : ZMod q) = -((u.natAbs : ℕ) : ZMod q) := by
        conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hcast]
      exact hnat.neg
  obtain ⟨uinv, huinv⟩ := hu_unit
  let r : ℕ := ((-((uinv⁻¹ : (ZMod q)ˣ) : ZMod q))).val
  have hr_lt : r < q := ZMod.val_lt _
  let r' : ℕ := if r = 0 then q else r
  have hr'_pos : 1 ≤ r' := by dsimp only [r']; split_ifs <;> omega
  have hr'_le : r' ≤ q := by dsimp only [r']; split_ifs <;> omega
  have hr'_cast : (r' : ZMod q) = -((uinv⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    dsimp only [r']
    split_ifs with h0
    · have hr0 : (-((uinv⁻¹ : (ZMod q)ˣ) : ZMod q)) = 0 := by
        have := congrArg (fun x : ℕ => (x : ZMod q)) h0
        simpa [r] using this
      simp [hr0]
    · simp [r]
  let f : ℕ → ℕ := fun t => t * q + r'
  let S := (Icc 1 n).filter (fun i : ℕ => (p : ℤ) ^ j ∣ 1 + u * (i : ℤ))
  have hmaps : Set.MapsTo f (range (n / q) : Set ℕ) (S : Set ℕ) := by
    intro t ht
    have ht_lt : t < n / q := mem_range.mp ht
    have hle : (t + 1) * q ≤ n :=
      (Nat.mul_le_mul_right q ht_lt).trans (Nat.div_mul_le_self n q)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; nlinarith⟩, ?_⟩
    have hcast : ((p ^ j : ℕ) : ℤ) = (p : ℤ) ^ j := by push_cast; rfl
    rw [← hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    change (1 : ZMod q) + (u : ZMod q) * ((t * q + r' : ℕ) : ZMod q) = 0
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, hr'_cast, ← huinv]
    simp
  have hinj : (range (n / q) : Set ℕ).InjOn f := by
    intro t₁ _ t₂ _ heq
    dsimp only [f] at heq
    have hmul : t₁ * q = t₂ * q := by omega
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
  calc
    n / q = (range (n / q)).card := (card_range _).symm
    _ ≤ S.card := card_le_card_of_injOn f hmaps hinj

private lemma pow_factorial_dvd_linear_prod {n p : ℕ} (hp : p.Prime)
    {u : ℤ} (hcop : ¬ (p : ℤ) ∣ u) :
    (p : ℤ) ^ (n.factorial.factorization p) ∣ ∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)) := by
  by_cases hzero : ∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)) = 0
  · rw [hzero]; exact dvd_zero _
  have hne : ∀ i ∈ Icc 1 n, (1 + u * (i : ℤ)).natAbs ≠ 0 := by
    intro i hi h0
    apply hzero
    exact prod_eq_zero hi (Int.natAbs_eq_zero.mp h0)
  have hprod_abs : (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ))).natAbs =
      ∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)).natAbs := by
    induction (Icc 1 n) using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [prod_insert ha, Int.natAbs_mul, ih]
  rw [← Int.natCast_pow, Int.natCast_dvd, hprod_abs]
  have hP_ne : (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)).natAbs) ≠ 0 :=
    (prod_pos fun i hi => Nat.pos_of_ne_zero (hne i hi)).ne'
  rw [hp.pow_dvd_iff_le_factorization hP_ne, Nat.factorization_prod_apply hne]
  let L := Nat.log p n + 1
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self _)]
  have h1 : ∑ j ∈ Ico 1 L, n / p ^ j ≤
      ∑ j ∈ Ico 1 L, ((Icc 1 n).filter (fun i : ℕ => (p : ℤ) ^ j ∣ 1 + u * (i : ℤ))).card := by
    apply sum_le_sum
    intro j hj
    exact count_linear_dvd_ge hp (mem_Ico.mp hj).1 hcop
  have h2 : ∑ j ∈ Ico 1 L, ((Icc 1 n).filter (fun i : ℕ => (p : ℤ) ^ j ∣ 1 + u * (i : ℤ))).card =
      ∑ i ∈ Icc 1 n, ((Ico 1 L).filter (fun j : ℕ => (p : ℤ) ^ j ∣ 1 + u * (i : ℤ))).card := by
    simp only [card_filter]
    rw [sum_comm]
  have h3 : ∑ i ∈ Icc 1 n, ((Ico 1 L).filter (fun j : ℕ => (p : ℤ) ^ j ∣ 1 + u * (i : ℤ))).card ≤
      ∑ i ∈ Icc 1 n, (1 + u * (i : ℤ)).natAbs.factorization p := by
    apply sum_le_sum
    intro i hi
    have hsub : (Ico 1 L).filter (fun j : ℕ => (p : ℤ) ^ j ∣ 1 + u * (i : ℤ)) ⊆
        Ico 1 ((1 + u * (i : ℤ)).natAbs.factorization p + 1) := by
      intro j hj
      obtain ⟨hj1, hjdvd⟩ := mem_filter.mp hj
      have hdvd_nat : p ^ j ∣ (1 + u * (i : ℤ)).natAbs := by
        rw [← Int.natCast_dvd, Int.natCast_pow]; exact hjdvd
      have hle := (hp.pow_dvd_iff_le_factorization (hne i hi)).mp hdvd_nat
      exact mem_Ico.mpr ⟨(mem_Ico.mp hj1).1, by omega⟩
    exact (card_le_card hsub).trans_eq (by simp)
  exact h1.trans (h2.trans_le h3)

/-- For every split prime p = 1 mod 4, the p-adic valuation of A n is at least that of n!. -/
theorem split_factorial_le_val_A {n p : ℕ} {m : ℤ} (hm : B n = A n * m)
    (hp : p.Prime) (hmod : p % 4 = 1) :
    n.factorial.factorization p ≤ (A n).natAbs.factorization p := by
  let e := n.factorial.factorization p
  by_cases he0 : e = 0
  · change e ≤ _; rw [he0]; exact Nat.zero_le _
  obtain ⟨u, hroot⟩ := exists_sq_neg_one_pow hp hmod e
  have hcop_clean : ¬ (p : ℤ) ∣ u := by
    intro hdu
    have h1 : (p : ℤ) ∣ 1 + u ^ 2 := (dvd_pow_self (p : ℤ) he0).trans hroot
    have h2 : (p : ℤ) ∣ u ^ 2 := dvd_pow hdu (by decide : 2 ≠ 0)
    have h3 : (p : ℤ) ∣ 1 := by
      have := dvd_sub h1 h2
      simpa only [add_sub_cancel_right] using this
    exact hp.not_dvd_one (by exact_mod_cast h3)
  have hcop_neg : ¬ (p : ℤ) ∣ -u := fun h => hcop_clean (dvd_neg.mp h)
  have hplus := pow_factorial_dvd_linear_prod (n := n) hp hcop_clean
  have hminus' := pow_factorial_dvd_linear_prod (n := n) hp hcop_neg
  have hminus : (p : ℤ) ^ e ∣ ∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)) := by
    have heq : (∏ i ∈ Icc 1 n, (1 + (-u) * (i : ℤ))) = ∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)) :=
      prod_congr rfl fun i _ => by ring
    exact heq ▸ hminus'
  have hA_dvd : (p : ℤ) ^ e ∣ A n :=
    (ArctanR2H2Tail1024.odd_prime_pow_dvd_A_iff hm hp (by omega) hroot).mpr ⟨hplus, hminus⟩
  have hA_ne : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have hnat : p ^ e ∣ (A n).natAbs := by
    rw [← Int.natCast_dvd, Int.natCast_pow]; exact hA_dvd
  exact (hp.pow_dvd_iff_le_factorization hA_ne).mp hnat

-- Section 2: Mid-range split-prime dichotomy and squarefreeness of 1 + m^2 above n

/-- Exact dichotomy for split primes in (n, 2*n]: either both roots lie in [1, n] (forcing p | A n
and p nmid 1 + m^2) or only the smaller root r lies in [1, n] (forcing p nmid A n,
v_p(1 + m^2) = 1, and p | m - r). -/
theorem mid_split_prime_dichotomy {n p r : ℕ} {m : ℤ} (hm : B n = A n * m)
    (hp : p.Prime) (hmod : p % 4 = 1) (hlo : n < p) (hhi : p ≤ 2 * n)
    (hr : r ∈ Icc 1 (p / 2)) (hr_dvd : p ∣ r ^ 2 + 1) :
    (p ≤ n + r → (p : ℤ) ∣ A n ∧ ¬ p ∣ 1 + m.natAbs ^ 2) ∧
    (n + r < p → ¬ (p : ℤ) ∣ A n ∧ (1 + m.natAbs ^ 2).factorization p = 1 ∧ (p : ℤ) ∣ m - (r : ℤ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hr1, hr_half⟩ := mem_Icc.mp hr
  have hr_le_n : r ≤ n := by omega
  have hr_lt_p : r < p := by omega
  have hr_mem : r ∈ Icc 1 n := mem_Icc.mpr ⟨hr1, hr_le_n⟩
  have homega : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    rw [ArctanGlobal.product_norm, hm, Int.natAbs_mul]; ring
  have hP_ne : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) ≠ 0 := (prod_pos fun _ _ => by positivity).ne'
  have hA_ne : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have hm_ne : 1 + m.natAbs ^ 2 ≠ 0 := by positivity
  have hval_eq : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p =
      2 * (A n).natAbs.factorization p + (1 + m.natAbs ^ 2).factorization p := by
    rw [homega, Nat.factorization_mul (pow_ne_zero 2 hA_ne) hm_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hno_sq (k : ℕ) (hk : k ∈ Icc 1 n) : (k ^ 2 + 1).factorization p ≤ 1 := by
    have hk_le := (mem_Icc.mp hk).2
    have hlt : k ^ 2 + 1 < p ^ 2 := by nlinarith
    by_contra hgt
    push Not at hgt
    have hd := (hp.pow_dvd_iff_le_factorization (by positivity : k ^ 2 + 1 ≠ 0)).mpr (by omega : 2 ≤ _)
    exact Nat.not_dvd_of_pos_of_lt (by positivity) hlt hd
  have hroot_iff (k : ℕ) (hk : k ∈ Icc 1 n) : p ∣ k ^ 2 + 1 ↔ k = r ∨ k = p - r := by
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
    constructor
    · intro hpk
      have h1 : (k : ZMod p) ^ 2 = -1 := by
        have h := (ZMod.natCast_eq_zero_iff (k ^ 2 + 1) p).mpr hpk
        push_cast at h; exact eq_neg_of_add_eq_zero_left h
      have h2 : (r : ZMod p) ^ 2 = -1 := by
        have h := (ZMod.natCast_eq_zero_iff (r ^ 2 + 1) p).mpr hr_dvd
        push_cast at h; exact eq_neg_of_add_eq_zero_left h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans h2.symm) with heq | hneg
      · left
        have := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by omega : k < p), ZMod.val_natCast_of_lt hr_lt_p] at this
      · right
        have hsum : ((k + r : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, hneg, neg_add_cancel]
        have hd : p ∣ k + r := (ZMod.natCast_eq_zero_iff _ _).mp hsum
        obtain ⟨t, ht⟩ := hd
        have ht1 : t = 1 := by nlinarith
        rw [ht1, mul_one] at ht
        omega
    · rintro (rfl | rfl)
      · exact hr_dvd
      · have hcast : ((p - r : ℕ) : ℤ) ^ 2 + 1 = (p : ℤ) * ((p : ℤ) - 2 * (r : ℤ)) + ((r : ℤ) ^ 2 + 1) := by
          rw [Nat.cast_sub hr_lt_p.le]; ring
        have hdZ : (p : ℤ) ∣ ((p - r : ℕ) : ℤ) ^ 2 + 1 := by
          rw [hcast]
          exact dvd_add (dvd_mul_right _ _) (by exact_mod_cast hr_dvd)
        exact_mod_cast hdZ
  have hval_sum : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p =
      ∑ k ∈ Icc 1 n, (k ^ 2 + 1).factorization p :=
    Nat.factorization_prod_apply (fun _ _ => by positivity)
  have hval_r : (r ^ 2 + 1).factorization p = 1 :=
    le_antisymm (hno_sq r hr_mem) ((hp.dvd_iff_one_le_factorization (by positivity)).mp hr_dvd)
  constructor
  · intro hle
    have hpr_mem : p - r ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, by omega⟩
    have hpr_ne : p - r ≠ r := by omega
    have hval_pr : ((p - r) ^ 2 + 1).factorization p = 1 :=
      le_antisymm (hno_sq (p - r) hpr_mem)
        ((hp.dvd_iff_one_le_factorization (by positivity)).mp ((hroot_iff (p - r) hpr_mem).mpr (Or.inr rfl)))
    have homega_val : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p = 2 := by
      rw [hval_sum, ← Finset.sum_subset (show ({r, p - r} : Finset ℕ) ⊆ Icc 1 n by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)]
      · rw [sum_pair hpr_ne.symm, hval_r, hval_pr]
      · intro k hk hnot
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        apply hnot
        simp only [mem_insert, mem_singleton]
        exact (hroot_iff k hk).mp hd
    have hrootZ : (p : ℤ) ^ 1 ∣ 1 + (r : ℤ) ^ 2 := by
      rw [pow_one, add_comm]; exact_mod_cast hr_dvd
    have hplus : (p : ℤ) ^ 1 ∣ ∏ i ∈ Icc 1 n, (1 + (r : ℤ) * (i : ℤ)) := by
      have hmem := Finset.dvd_prod_of_mem (fun i : ℕ => 1 + (r : ℤ) * (i : ℤ)) hr_mem
      have heq : 1 + (r : ℤ) ^ 2 = 1 + (r : ℤ) * (r : ℤ) := by ring
      exact (heq ▸ hrootZ).trans hmem
    have hminus : (p : ℤ) ^ 1 ∣ ∏ i ∈ Icc 1 n, (1 - (r : ℤ) * (i : ℤ)) := by
      have hmem := Finset.dvd_prod_of_mem (fun i : ℕ => 1 - (r : ℤ) * (i : ℤ)) hpr_mem
      have hdiv1 : (p : ℤ) ^ 1 ∣ 1 - (r : ℤ) * ((p - r : ℕ) : ℤ) := by
        rw [pow_one, Nat.cast_sub hr_lt_p.le]
        have heq : 1 - (r : ℤ) * ((p : ℤ) - (r : ℤ)) = (1 + (r : ℤ) ^ 2) - (p : ℤ) * (r : ℤ) := by ring
        rw [heq]
        exact dvd_sub (by simpa only [pow_one] using hrootZ) (dvd_mul_right _ _)
      exact hdiv1.trans hmem
    have hA_dvd : (p : ℤ) ∣ A n := by
      simpa only [pow_one] using
        (ArctanR2H2Tail1024.odd_prime_pow_dvd_A_iff hm hp (by omega) hrootZ).mpr ⟨hplus, hminus⟩
    have hA_val : 1 ≤ (A n).natAbs.factorization p :=
      (hp.dvd_iff_one_le_factorization hA_ne).mp (Int.natCast_dvd.mp hA_dvd)
    have hm_val : (1 + m.natAbs ^ 2).factorization p = 0 := by omega
    refine ⟨hA_dvd, fun hd => ?_⟩
    have := (hp.dvd_iff_one_le_factorization hm_ne).mp hd
    omega
  · intro hgt
    have homega_val : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p = 1 := by
      rw [hval_sum, Finset.sum_eq_single r]
      · exact hval_r
      · intro k hk hne
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        rcases (hroot_iff k hk).mp hd with rfl | rfl
        · exact hne rfl
        · have := (mem_Icc.mp hk).2; omega
      · intro h; exact (h hr_mem).elim
    have hA_val : (A n).natAbs.factorization p = 0 := by omega
    have hm_val : (1 + m.natAbs ^ 2).factorization p = 1 := by omega
    have hA_ndvd : ¬ (p : ℤ) ∣ A n := by
      intro hd
      have := (hp.dvd_iff_one_le_factorization hA_ne).mp (Int.natCast_dvd.mp hd)
      omega
    have hcongr := ArctanR2H2Tail1024.large_prime_quotient_congr hm hr_mem hp hgt hr_dvd
    exact ⟨hA_ndvd, hm_val, hcongr⟩

/-- For every prime p > n, 1 + m^2 is squarefree at p (its p-adic valuation is at most 1). -/
theorem one_add_sq_factorization_le_one {n p : ℕ} {m : ℤ} (hn : 2 ≤ n) (hm : B n = A n * m)
    (hp : p.Prime) (hlo : n < p) :
    (1 + m.natAbs ^ 2).factorization p ≤ 1 := by
  have homega : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    rw [ArctanGlobal.product_norm, hm, Int.natAbs_mul]; ring
  have hA_ne : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have hm_ne : 1 + m.natAbs ^ 2 ≠ 0 := by positivity
  have hval_le : (1 + m.natAbs ^ 2).factorization p ≤ (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p := by
    rw [homega, Nat.factorization_mul (pow_ne_zero 2 hA_ne) hm_ne, Finsupp.add_apply]
    omega
  by_cases hbig : 2 * n < p
  · exact hval_le.trans (ArctanGlobal.large_order_le_one n hp hbig)
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  by_cases h3 : p % 4 = 3
  · have h0 := ArctanGlobal.inert_order_zero n hp h3
    omega
  have h1 : p % 4 = 1 := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hz_ne0 : z.val ≠ 0 := by
    intro h0
    have hz0 : z = 0 := by simpa [h0] using (ZMod.natCast_zmod_val z).symm
    rw [hz0, mul_zero] at hz
    exact absurd hz.symm (by
      have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
      intro h; exact h10 (neg_eq_zero.mp h.symm))
  let r : ℕ := if z.val ≤ p / 2 then z.val else p - z.val
  have hr_mem : r ∈ Icc 1 (p / 2) := by
    dsimp only [r]
    have hlt := ZMod.val_lt z
    split_ifs <;> exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hr_dvd : p ∣ r ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hr_sq : (r : ZMod p) ^ 2 = -1 := by
      dsimp only [r]
      split_ifs
      · rw [ZMod.natCast_zmod_val, sq, ← hz]
      · rw [Nat.cast_sub (ZMod.val_lt z).le, ZMod.natCast_self, zero_sub, neg_sq,
          ZMod.natCast_zmod_val, sq, ← hz]
    rw [hr_sq]; ring
  have hdich := mid_split_prime_dichotomy hm hp h1 hlo (by omega) hr_mem hr_dvd
  by_cases hle : p ≤ n + r
  · have hndvd := (hdich.1 hle).2
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    exact Nat.zero_le 1
  · rw [(hdich.2 (by omega)).2.1]

-- Section 3: Elementary Mertens-mod-4 bound and super-exponential sandwich

private def chi4 (k : ℕ) : ℝ :=
  if k % 2 = 0 then 0 else if k % 4 = 1 then 1 else -1

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have h1 : (a * b) % 2 = ((a % 4) * (b % 4)) % 2 := by
    rw [Nat.mul_mod, show a % 2 = (a % 4) % 2 by omega, show b % 2 = (b % 4) % 2 by omega, ← Nat.mul_mod]
  have h2 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have ha2 : a % 2 = (a % 4) % 2 := by omega
  have hb2 : b % 2 = (b % 4) % 2 := by omega
  rw [h1, h2, ha2, hb2]
  generalize a % 4 = x at ha ⊢
  generalize b % 4 = y at hb ⊢
  interval_cases x <;> interval_cases y <;> norm_num

private lemma abs_chi4_le_one (k : ℕ) : |chi4 k| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma alt_sum_bounds {a : ℕ → ℝ} (hanti : Antitone a) (hnn : ∀ i, 0 ≤ a i) (m : ℕ) :
    0 ≤ ∑ i ∈ range m, (-1 : ℝ) ^ i * a i ∧
    ∑ i ∈ range m, (-1 : ℝ) ^ i * a i ≤ a 0 := by
  have step (k : ℕ) :
      0 ≤ ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * a i ∧
      ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * a i ≤ a 0 - a (2 * k) ∧
      a (2 * k + 1) ≤ ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * a i ∧
      ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * a i ≤ a 0 := by
    induction k with
    | zero =>
      simp only [mul_zero, range_zero, sum_empty, zero_add, range_one, sum_singleton, pow_zero,
        one_mul, le_refl, and_true, sub_self, true_and]
      exact hanti (by omega)
    | succ k ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have hdiff1 : 0 ≤ a (2 * k) - a (2 * k + 1) := sub_nonneg.mpr (hanti (by omega))
      have hdiff2 : 0 ≤ a (2 * k + 1) - a (2 * k + 2) := sub_nonneg.mpr (hanti (by omega))
      have hdiff3 : 0 ≤ a (2 * k + 2) - a (2 * k + 3) := sub_nonneg.mpr (hanti (by omega))
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      have h2k3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
      have h_even : ∑ i ∈ range (2 * k + 2), (-1 : ℝ) ^ i * a i =
          (∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * a i) + a (2 * k) - a (2 * k + 1) := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, sum_range_succ, sum_range_succ]
        have he : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
        have ho : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, he]; ring
        rw [he, ho]; ring
      have h_odd : ∑ i ∈ range (2 * k + 3), (-1 : ℝ) ^ i * a i =
          (∑ i ∈ range (2 * k + 2), (-1 : ℝ) ^ i * a i) + a (2 * k + 2) := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, sum_range_succ]
        have he : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
          rw [show 2 * k + 2 = 2 * (k + 1) by omega]; simp [pow_mul]
        rw [he, one_mul]
      have h_even_alt : ∑ i ∈ range (2 * k + 2), (-1 : ℝ) ^ i * a i =
          (∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * a i) - a (2 * k + 1) := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, sum_range_succ]
        have ho : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [ho]; ring
      rw [h2k2, h2k3]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith only [h_even, h0, hdiff1]
      · linarith only [h_even_alt, h3, hdiff2]
      · linarith only [h_odd, h_even, h0, hdiff1, hdiff3]
      · linarith only [h_odd, h_even_alt, h3, hdiff2]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmk : m = 2 * k := by omega
    rw [hmk]
    exact ⟨(step k).1, (step k).2.1.trans (sub_le_self _ (hnn _))⟩
  · rw [hk]
    exact ⟨(hnn _).trans (step k).2.2.1, (step k).2.2.2⟩

private lemma leibniz_tail_bound (M : ℕ) :
    |(∑ q ∈ Icc 1 M, chi4 q / (q : ℝ)) - Real.pi / 4| ≤ 1 / ((M : ℝ) + 1) := by
  let a : ℕ → ℝ := fun i => 1 / (2 * (i : ℝ) + 1)
  let S : ℕ → ℝ := fun j => ∑ i ∈ range j, (-1 : ℝ) ^ i * a i
  have hanti : Antitone a := by
    intro i j hij
    dsimp only [a]
    have hi : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    have hle : (2 * (i : ℝ) + 1) ≤ 2 * (j : ℝ) + 1 := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    exact one_div_le_one_div_of_le hi hle
  have hlim : Tendsto S atTop (𝓝 (Real.pi / 4)) := by
    have h := Real.tendsto_sum_pi_div_four
    have heq : S = fun k => ∑ i ∈ range k, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
      ext k; dsimp only [S, a]
      exact sum_congr rfl fun i _ => by ring
    rw [heq]; exact h
  have hsum_eq : ∑ q ∈ Icc 1 M, chi4 q / (q : ℝ) = S ((M + 1) / 2) := by
    induction M with
    | zero => simp [S]
    | succ M ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
      by_cases he : (M + 1) % 2 = 0
      · have hdiv : (M + 1 + 1) / 2 = (M + 1) / 2 := by omega
        rw [hdiv]; unfold chi4; rw [if_pos he]; simp
      · have hdiv : (M + 1 + 1) / 2 = (M + 1) / 2 + 1 := by omega
        rw [hdiv]
        dsimp only [S]
        rw [sum_range_succ]
        congr 1
        let idx := (M + 1) / 2
        have hM : M + 1 = 2 * idx + 1 := by omega
        have hcast : ((M + 1 : ℕ) : ℝ) = 2 * (idx : ℝ) + 1 := by exact_mod_cast hM
        have hchi : chi4 (M + 1) = (-1 : ℝ) ^ idx := by
          unfold chi4
          rw [if_neg he]
          by_cases h1 : (M + 1) % 4 = 1
          · rw [if_pos h1]
            have hev : Even idx := ⟨idx / 2, by omega⟩
            exact (Even.neg_one_pow hev).symm
          · rw [if_neg h1]
            have hod : Odd idx := ⟨idx / 2, by omega⟩
            exact (Odd.neg_one_pow hod).symm
        rw [hchi, hcast]
        dsimp only [a]; ring
  rw [hsum_eq]
  have hS_dist (j : ℕ) : |S j - Real.pi / 4| ≤ a j := by
    have htail (k : ℕ) :
        S (j + k) - S j = (-1 : ℝ) ^ j * ∑ i ∈ range k, (-1 : ℝ) ^ i * a (j + i) := by
      induction k with
      | zero => simp
      | succ k ih =>
        dsimp only [S] at ih ⊢
        rw [← add_assoc, sum_range_succ, sum_range_succ, mul_add]
        have h1 : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ k * a (j + k)) = (-1 : ℝ) ^ (j + k) * a (j + k) := by
          rw [pow_add]; ring
        linarith only [ih, h1]
    have habs (k : ℕ) : |S (j + k) - S j| ≤ a j := by
      rw [htail k, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hb := alt_sum_bounds (a := fun i => a (j + i))
        (fun x y hxy => hanti (by omega)) (fun i => by dsimp only [a]; positivity) k
      rw [abs_of_nonneg hb.1]
      simpa only [add_zero] using hb.2
    have hlim' : Tendsto (fun k => S (j + k)) atTop (𝓝 (Real.pi / 4)) := by
      simpa only [Function.comp_def, add_comm] using hlim.comp (tendsto_add_atTop_nat j)
    have hshift : Tendsto (fun k => |S (j + k) - S j|) atTop (𝓝 |Real.pi / 4 - S j|) :=
      (hlim'.sub tendsto_const_nhds).abs
    have hle := le_of_tendsto hshift (Eventually.of_forall habs)
    rwa [abs_sub_comm] at hle
  have ha_le : a ((M + 1) / 2) ≤ 1 / ((M : ℝ) + 1) := by
    dsimp only [a]
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hle : (M : ℝ) + 1 ≤ 2 * (((M + 1) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show M + 1 ≤ 2 * ((M + 1) / 2) + 1 by omega)
    exact one_div_le_one_div_of_le hpos hle
  exact (hS_dist ((M + 1) / 2)).trans ha_le

private lemma log_div_antitone : Antitone (fun i : ℕ => Real.log (2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 3)) := by
  have hanti_on : AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Ici (3 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (3 : ℝ))
    · intro x hx
      have hx0 : x ≠ 0 := by have : (3 : ℝ) ≤ x := hx; linarith
      exact ((Real.continuousAt_log hx0).div continuousAt_id hx0).continuousWithinAt
    · intro x hx
      have hx0 : x ≠ 0 := by
        have : (3 : ℝ) < x := Set.mem_Ioi.mp (by simpa only [interior_Ici] using hx)
        linarith
      exact ((Real.differentiableAt_log hx0).div differentiableAt_id hx0).differentiableWithinAt
    · intro x hx
      have hx3 : (3 : ℝ) < x := Set.mem_Ioi.mp (by simpa only [interior_Ici] using hx)
      have hx0 : x ≠ 0 := by linarith
      have hd : HasDerivAt (fun y : ℝ => Real.log y / y) ((1 - Real.log x) / x ^ 2) x := by
        have h := (Real.hasDerivAt_log hx0).div (hasDerivAt_id x) hx0
        exact h.congr_deriv (by
          simp only [id_eq]
          field_simp [hx0])
      rw [hd.deriv]
      have hlog : 1 ≤ Real.log x := by
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h1 : Real.log (Real.exp 1) ≤ Real.log x :=
          Real.log_le_log (Real.exp_pos 1) (le_of_lt (lt_trans he hx3))
        rwa [Real.log_exp] at h1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)
  intro i j hij
  apply hanti_on
  · change (3 : ℝ) ≤ 2 * (i : ℝ) + 3; linarith [Nat.cast_nonneg (α := ℝ) i]
  · change (3 : ℝ) ≤ 2 * (j : ℝ) + 3; linarith [Nat.cast_nonneg (α := ℝ) j]
  · have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith

private lemma abs_sum_chi4_log_div_le_one (n : ℕ) :
    |∑ k ∈ Icc 1 n, chi4 k * Real.log (k : ℝ) / (k : ℝ)| ≤ 1 := by
  let b : ℕ → ℝ := fun i => Real.log (2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 3)
  have heq : ∑ k ∈ Icc 1 n, chi4 k * Real.log (k : ℝ) / (k : ℝ) =
      -(∑ i ∈ range ((n - 1) / 2), (-1 : ℝ) ^ i * b i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      cases n with
      | zero => simp [chi4]
      | succ n =>
        by_cases he : (n + 2) % 2 = 0
        · have hdiv : (n + 1 + 1 - 1) / 2 = (n + 1 - 1) / 2 := by omega
          rw [hdiv]; unfold chi4; rw [if_pos he]; simp
        · have hdiv : (n + 1 + 1 - 1) / 2 = (n + 1 - 1) / 2 + 1 := by omega
          rw [hdiv, sum_range_succ, neg_add]
          congr 1
          let idx := (n + 1 - 1) / 2
          have hn2 : n + 2 = 2 * idx + 3 := by omega
          have hcast : ((n + 1 + 1 : ℕ) : ℝ) = 2 * (idx : ℝ) + 3 := by exact_mod_cast hn2
          have hchi : chi4 (n + 1 + 1) = -((-1 : ℝ) ^ idx) := by
            unfold chi4
            rw [if_neg (by omega)]
            by_cases h1 : (n + 1 + 1) % 4 = 1
            · rw [if_pos h1]
              have hod : Odd idx := ⟨idx / 2, by omega⟩
              rw [Odd.neg_one_pow hod]; norm_num
            · rw [if_neg h1]
              have hev : Even idx := ⟨idx / 2, by omega⟩
              rw [Even.neg_one_pow hev]
          rw [hchi, hcast]
          dsimp only [b]; ring
  rw [heq, abs_neg]
  have hb := alt_sum_bounds log_div_antitone (fun i =>
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]))
      (by linarith [Nat.cast_nonneg (α := ℝ) i])) ((n - 1) / 2)
  rw [abs_of_nonneg hb.1]
  have hb0 : b 0 ≤ 1 := by
    dsimp only [b]
    norm_num
    rw [div_le_one (by norm_num : (0 : ℝ) < 3)]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  exact hb.2.trans hb0

private lemma sum_chi4_log_div_eq (n : ℕ) :
    ∑ k ∈ Icc 1 n, chi4 k * Real.log (k : ℝ) / (k : ℝ) =
      ∑ d ∈ Icc 1 n, (Λ d * chi4 d / (d : ℝ)) * (∑ q ∈ Icc 1 (n / d), chi4 q / (q : ℝ)) := by
  have h1 : ∑ k ∈ Icc 1 n, chi4 k * Real.log (k : ℝ) / (k : ℝ) =
      ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d * chi4 k / (k : ℝ) := by
    apply sum_congr rfl
    intro k _
    rw [← ArithmeticFunction.vonMangoldt_sum, mul_sum, sum_div]
    apply sum_congr rfl
    intro d _; ring
  rw [h1]
  have h2 : ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d * chi4 k / (k : ℝ) =
      ∑ p ∈ (Icc 1 n).sigma (fun k => k.divisors), Λ p.2 * chi4 p.1 / (p.1 : ℝ) :=
    (Finset.sum_sigma (Icc 1 n) (fun k => k.divisors) (fun p => Λ p.2 * chi4 p.1 / (p.1 : ℝ))).symm
  have h3 : ∑ d ∈ Icc 1 n, (Λ d * chi4 d / (d : ℝ)) * (∑ q ∈ Icc 1 (n / d), chi4 q / (q : ℝ)) =
      ∑ p ∈ (Icc 1 n).sigma (fun d => Icc 1 (n / d)),
        (Λ p.1 * chi4 p.1 / (p.1 : ℝ)) * (chi4 p.2 / (p.2 : ℝ)) := by
    rw [Finset.sum_sigma]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
  rw [h2, h3]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hk1, hkn⟩, ⟨hdvd, hk0⟩⟩ := hp
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hd_le : p.2 ≤ n := (Nat.le_of_dvd (by omega) hdvd).trans hkn
    refine ⟨⟨hd_pos, hd_le⟩, ⟨?_, ?_⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
    · exact Nat.div_le_div_right hkn
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hd_eq, hq_eq⟩ := heq
    have hk_eq : p₁.1 = p₂.1 := by
      rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq_eq, hd_eq]
    cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at *; exact ⟨hk_eq, hd_eq⟩
  · intro r hr
    simp only [mem_sigma, mem_Icc] at hr
    obtain ⟨⟨hd1, hdn⟩, ⟨hq1, hqle⟩⟩ := hr
    have hmul_le : r.1 * r.2 ≤ n := (Nat.mul_le_mul_left r.1 hqle).trans (Nat.mul_div_le n r.1)
    have hmul_pos : 0 < r.1 * r.2 := Nat.mul_pos (by omega) (by omega)
    refine ⟨⟨r.1 * r.2, r.1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hmul_pos, hmul_le⟩, ⟨dvd_mul_right r.1 r.2, hmul_pos.ne'⟩⟩
    · simp [Nat.mul_div_cancel_left _ (by omega : 0 < r.1)]
  · intro p hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    obtain ⟨⟨hk1, _⟩, ⟨hdvd, _⟩⟩ := hp
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hdvd
    have hcast : (p.1 : ℝ) = (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    have hchi : chi4 p.1 = chi4 p.2 * chi4 (p.1 / p.2) := by
      have h := chi4_mul p.2 (p.1 / p.2)
      rwa [hmul] at h
    rw [hcast, hchi]
    ring

private lemma abs_sum_vonMangoldt_chi4_div_le (n : ℕ) (hn : 1 ≤ n) :
    |∑ d ∈ Icc 1 n, Λ d * chi4 d / (d : ℝ)| ≤ 10 := by
  let S := ∑ d ∈ Icc 1 n, Λ d * chi4 d / (d : ℝ)
  have hdiff : |(Real.pi / 4) * S - ∑ k ∈ Icc 1 n, chi4 k * Real.log (k : ℝ) / (k : ℝ)| ≤
      (∑ d ∈ Icc 1 n, Λ d) / (n : ℝ) := by
    rw [sum_chi4_log_div_eq n]
    have hrew : (Real.pi / 4) * S -
        ∑ d ∈ Icc 1 n, (Λ d * chi4 d / (d : ℝ)) * (∑ q ∈ Icc 1 (n / d), chi4 q / (q : ℝ)) =
        ∑ d ∈ Icc 1 n, (Λ d * chi4 d / (d : ℝ)) *
          ((Real.pi / 4) - ∑ q ∈ Icc 1 (n / d), chi4 q / (q : ℝ)) := by
      dsimp only [S]; rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro d _; ring
    rw [hrew, sum_div]
    calc
      |∑ d ∈ Icc 1 n, (Λ d * chi4 d / (d : ℝ)) *
          ((Real.pi / 4) - ∑ q ∈ Icc 1 (n / d), chi4 q / (q : ℝ))|
          ≤ ∑ d ∈ Icc 1 n, |(Λ d * chi4 d / (d : ℝ)) *
              ((Real.pi / 4) - ∑ q ∈ Icc 1 (n / d), chi4 q / (q : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 n, Λ d / (n : ℝ) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hd1, _⟩ := mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_pos hd_pos, abs_sub_comm]
        have hL := leibniz_tail_bound (n / d)
        have hstep : 1 / (((n / d : ℕ) : ℝ) + 1) ≤ (d : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos, one_mul]
          have hlt : n < (n / d + 1) * d := by
            have := Nat.div_add_mod n d
            have := Nat.mod_lt n (by omega : 0 < d)
            nlinarith
          have hltR : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
          linarith
        have h1 : Λ d * |chi4 d| / (d : ℝ) ≤ Λ d / (d : ℝ) := by
          gcongr
          calc Λ d * |chi4 d| ≤ Λ d * 1 :=
                mul_le_mul_of_nonneg_left (abs_chi4_le_one d) ArithmeticFunction.vonMangoldt_nonneg
            _ = Λ d := mul_one _
        calc
          (Λ d * |chi4 d| / (d : ℝ)) * |(∑ q ∈ Icc 1 (n / d), chi4 q / (q : ℝ)) - Real.pi / 4|
              ≤ (Λ d / (d : ℝ)) * ((d : ℝ) / (n : ℝ)) :=
                mul_le_mul h1 (hL.trans hstep) (abs_nonneg _)
                  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le)
          _ = Λ d / (n : ℝ) := by field_simp [hd_pos.ne']
  have hpsi : ∑ d ∈ Icc 1 n, Λ d ≤ (Real.log 4 + 4) * (n : ℝ) := by
    have heq : ∑ d ∈ Icc 1 n, Λ d = Chebyshev.psi (n : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      have hsplit : Icc 0 n = insert 0 (Icc 1 n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [heq]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hpsi_div : (∑ d ∈ Icc 1 n, Λ d) / (n : ℝ) ≤ Real.log 4 + 4 := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)]
    exact hpsi
  have hlog4 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow, Nat.cast_ofNat]
    have := Real.log_two_lt_d9
    linarith
  have hmain := abs_sum_chi4_log_div_le_one n
  have hpiS : |(Real.pi / 4) * S| ≤ 7 := by
    have htri := abs_sub_abs_le_abs_sub ((Real.pi / 4) * S)
      (∑ k ∈ Icc 1 n, chi4 k * Real.log (k : ℝ) / (k : ℝ))
    linarith only [htri, hdiff, hpsi_div, hlog4, hmain]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)] at hpiS
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith only [hpiS, hpi3, abs_nonneg S]

private lemma sum_log_ge (n : ℕ) : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ ∑ k ∈ Icc 1 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    cases n with
    | zero => simp
    | succ n =>
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h1 : Real.log ((((n + 1 + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ))) ≤
          1 / (((n + 1 : ℕ) : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (((n + 1 + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ)) by positivity)
        have heq : (((n + 1 + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ)) - 1 = 1 / (((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hn_pos.ne']; ring
        linarith only [h, heq]
      rw [Real.log_div (by positivity) hn_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have h3 : (((n + 1 : ℕ) : ℝ)) * (1 / (((n + 1 : ℕ) : ℝ))) = 1 := by field_simp [hn_pos.ne']
      rw [h3] at h2
      push_cast at h2 ih ⊢
      linarith only [ih, h2]

private lemma sum_vonMangoldt_div_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 1 ≤ ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
  have hfact : ∑ k ∈ Icc 1 n, Real.log (k : ℝ) = ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
    have h1 : ∑ k ∈ Icc 1 n, Real.log (k : ℝ) = ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d :=
      sum_congr rfl fun k _ => (ArithmeticFunction.vonMangoldt_sum).symm
    rw [h1, ← Finset.sum_sigma (Icc 1 n) (fun k => k.divisors) (fun p => Λ p.2)]
    have h2 : ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) =
        ∑ p ∈ (Icc 1 n).sigma (fun d => Icc 1 (n / d)), Λ p.1 := by
      rw [Finset.sum_sigma]
      apply sum_congr rfl
      intro d _
      simp [sum_const, nsmul_eq_mul, mul_comm]
    rw [h2]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hk1, hkn⟩, ⟨hdvd, _⟩⟩ := hp
      have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      exact ⟨⟨hd_pos, (Nat.le_of_dvd (by omega) hdvd).trans hkn⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos, Nat.div_le_div_right hkn⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hd_eq, hq_eq⟩ := heq
      have hk_eq : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq_eq, hd_eq]
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at *; exact ⟨hk_eq, hd_eq⟩
    · intro r hr
      simp only [mem_sigma, mem_Icc] at hr
      obtain ⟨⟨hd1, hdn⟩, ⟨hq1, hqle⟩⟩ := hr
      have hmul_le : r.1 * r.2 ≤ n := (Nat.mul_le_mul_left r.1 hqle).trans (Nat.mul_div_le n r.1)
      have hmul_pos : 0 < r.1 * r.2 := Nat.mul_pos (by omega) (by omega)
      refine ⟨⟨r.1 * r.2, r.1⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hmul_pos, hmul_le⟩, ⟨dvd_mul_right r.1 r.2, hmul_pos.ne'⟩⟩
      · simp [Nat.mul_div_cancel_left _ (by omega : 0 < r.1)]
    · intro _ _; rfl
  have hle : ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := (mem_Icc.mp hd).1; omega)
    have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self n d
    calc
      Λ d * ((n / d : ℕ) : ℝ) ≤ Λ d * ((n : ℝ) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = (n : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := sum_log_ge n
  have hcomb : (n : ℝ) * (Real.log (n : ℝ) - 1) ≤ (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
    linarith only [hlog, hfact, hle]
  exact le_of_mul_le_mul_left hcomb hn_pos

private lemma sum_vonMangoldt_even_div_le (n : ℕ) :
    ∑ d ∈ (Icc 1 n).filter (fun d => d % 2 = 0), Λ d / (d : ℝ) ≤ 2 := by
  have hsub : (Icc 1 n).filter (fun d => d % 2 = 0 ∧ Λ d ≠ 0) ⊆
      (Icc 1 (Nat.log 2 n)).image (fun j => 2 ^ j) := by
    intro d hd
    obtain ⟨hd_icc, hd_ev, hd_ne⟩ := mem_filter.mp hd
    have hpp : IsPrimePow d := by
      by_contra h
      exact hd_ne (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg h])
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
    have hp2 : p = 2 := by
      have h2dvd : 2 ∣ p ^ k := Nat.dvd_of_mod_eq_zero hd_ev
      have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2dvd
      exact (hp.eq_one_or_self_of_dvd 2 h2p).resolve_left (by decide) |>.symm
    subst hp2
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk_pos, Nat.le_log_of_pow_le (by decide) (mem_Icc.mp hd_icc).2⟩, rfl⟩
  have h1 : ∑ d ∈ (Icc 1 n).filter (fun d => d % 2 = 0), Λ d / (d : ℝ) =
      ∑ d ∈ (Icc 1 n).filter (fun d => d % 2 = 0 ∧ Λ d ≠ 0), Λ d / (d : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases he : d % 2 = 0 <;> by_cases h0 : Λ d = 0 <;> simp [he, h0]
  rw [h1]
  calc
    ∑ d ∈ (Icc 1 n).filter (fun d => d % 2 = 0 ∧ Λ d ≠ 0), Λ d / (d : ℝ)
        ≤ ∑ d ∈ (Icc 1 (Nat.log 2 n)).image (fun j => 2 ^ j), Λ d / (d : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ = ∑ j ∈ Icc 1 (Nat.log 2 n), Λ (2 ^ j) / ((2 ^ j : ℕ) : ℝ) := by
      rw [sum_image]
      intro a _ b _ hab
      exact Nat.pow_right_injective (by decide : 1 < 2) hab
    _ ≤ ∑ j ∈ Icc 1 (Nat.log 2 n), Real.log 2 * ((1 / 2 : ℝ) ^ j) := by
      apply sum_le_sum
      intro j hj
      have hj1 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hj1,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      push_cast; rw [one_div_pow, div_eq_mul_inv, one_div]
    _ ≤ Real.log 2 * 1 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
      have hgeom : ∀ m : ℕ, ∑ j ∈ Icc 1 m, (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, pow_succ]
          ring
      rw [hgeom]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Nat.log 2 n)]
    _ ≤ 2 := by
      have := Real.log_two_lt_d9
      linarith

private lemma log_div_mul_pred_le_sqrt_diff {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk1_pos : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr hk1_pos
  have hlog : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsk_pos
    have hsq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hk_pos.le]
    linarith only [h1, hsq]
  have hdiff : 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
      1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
    have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) := by positivity
    have hsq_diff : (Real.sqrt (k : ℝ) - Real.sqrt ((k : ℝ) - 1)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) = 1 := by
      have h1 := Real.sq_sqrt hk_pos.le
      have h2 := Real.sq_sqrt hk1_pos.le
      nlinarith only [h1, h2]
    field_simp [hsk_pos.ne', hsk1_pos.ne', hsum_pos.ne']
    linarith only [hsq_diff]
  have hden_le : Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
      (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) ≤ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hle : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have h1 : Real.sqrt ((k : ℝ) - 1) * (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1)) ≤ 2 * (k : ℝ) := by
      nlinarith only [hle, hsq, hsk_pos, hsk1_pos]
    nlinarith only [h1, hsk_pos]
  have hge_inv : 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) ≤
      1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) := by
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) hden_le
  have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) / 2)) := by
    apply div_le_div₀ (by positivity) hlog (by positivity)
    exact mul_le_mul_of_nonneg_left hk_half hk_pos.le
  have h2 : (2 * Real.sqrt (k : ℝ)) / ((k : ℝ) * ((k : ℝ) / 2)) =
      8 * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))) := by
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    field_simp [hk_pos.ne', hsk_pos.ne']
    nlinarith only [hsq]
  linarith only [h1, h2, hge_inv]

private lemma sum_vonMangoldt_nonprime_div_le (n : ℕ) :
    ∑ d ∈ (Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) ≤ 8 := by
  have h1 : ∑ d ∈ (Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) =
      ∑ d ∈ (Icc 1 n).filter (fun d => ¬ d.Prime ∧ Λ d ≠ 0), Λ d / (d : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hp : ¬ d.Prime <;> by_cases h0 : Λ d = 0 <;> simp [hp, h0]
  rw [h1]
  let pairs := ((Icc 2 n).filter Nat.Prime).sigma (fun p => Icc 2 (Nat.log p n))
  have hsub : (Icc 1 n).filter (fun d => ¬ d.Prime ∧ Λ d ≠ 0) ⊆
      pairs.image (fun x => x.1 ^ x.2) := by
    intro d hd
    obtain ⟨hd_icc, hd_np, hd_ne⟩ := mem_filter.mp hd
    have hpp : IsPrimePow d := by
      by_contra h; exact hd_ne (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg h])
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hd_np; exact hd_np hp
    have hp_le : p ≤ n := by
      have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      exact this.trans (mem_Icc.mp hd_icc).2
    refine mem_image.mpr ⟨⟨p, k⟩, ?_, rfl⟩
    simp only [pairs, mem_sigma, mem_filter, mem_Icc]
    exact ⟨⟨⟨hp.two_le, hp_le⟩, hp⟩, ⟨hk2, Nat.le_log_of_pow_le hp.one_lt (mem_Icc.mp hd_icc).2⟩⟩
  have hle1 : ∑ d ∈ (Icc 1 n).filter (fun d => ¬ d.Prime ∧ Λ d ≠ 0), Λ d / (d : ℝ) ≤
      ∑ x ∈ pairs, Λ (x.1 ^ x.2) / ((x.1 ^ x.2 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ d ∈ pairs.image (fun x => x.1 ^ x.2), Λ d / (d : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      _ ≤ ∑ x ∈ pairs, Λ (x.1 ^ x.2) / ((x.1 ^ x.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hle2 : ∑ x ∈ pairs, Λ (x.1 ^ x.2) / ((x.1 ^ x.2 : ℕ) : ℝ) ≤
      ∑ p ∈ (Icc 2 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.sum_sigma]
    apply sum_le_sum
    intro p hp_mem
    have hp : p.Prime := (mem_filter.mp hp_mem).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hgeom (M : ℕ) : ∑ j ∈ Icc 2 M, (1 / (p : ℝ)) ^ j ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hr : 0 ≤ (1 / (p : ℝ)) := by positivity
      have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have h_id : (1 - 1 / (p : ℝ)) * ∑ j ∈ Icc 2 M, (1 / (p : ℝ)) ^ j ≤ (1 / (p : ℝ)) ^ 2 := by
        induction M with
        | zero => simp
        | succ M ih =>
          by_cases hM : M < 1
          · have : M = 0 := by omega
            subst this; simp
          · by_cases hM1 : M = 1
            · subst hM1; simp only [Icc_self, sum_singleton]
              nlinarith [pow_nonneg hr 2, hr]
            · rw [sum_Icc_succ_top (by omega : 2 ≤ M + 1)]
              have htel (a b : ℕ) (hab : a ≤ b) :
                  (1 - 1 / (p : ℝ)) * ∑ j ∈ Icc a b, (1 / (p : ℝ)) ^ j =
                    (1 / (p : ℝ)) ^ a - (1 / (p : ℝ)) ^ (b + 1) := by
                induction b, hab using Nat.le_induction with
                | base => simp [pow_succ]; ring
                | succ b hab ih' =>
                  rw [sum_Icc_succ_top (by omega), mul_add, ih', pow_succ]; ring
              rw [← sum_Icc_succ_top (by omega : 2 ≤ M + 1), htel 2 (M + 1) (by omega)]
              linarith [pow_nonneg hr (M + 2)]
      have h1mr : 0 < 1 - 1 / (p : ℝ) := by linarith
      rw [← mul_le_mul_iff_right₀ h1mr]
      have heq : (1 - 1 / (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) = (1 / (p : ℝ)) ^ 2 := by
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [heq]; exact h_id
    calc
      ∑ j ∈ Icc 2 (Nat.log p n), Λ (p ^ j) / ((p ^ j : ℕ) : ℝ)
          = Real.log (p : ℝ) * ∑ j ∈ Icc 2 (Nat.log p n), (1 / (p : ℝ)) ^ j := by
            rw [mul_sum]
            apply sum_congr rfl
            intro j hj
            have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hj0,
              ArithmeticFunction.vonMangoldt_apply_prime hp]
            push_cast; rw [one_div_pow, div_eq_mul_inv, one_div]
      _ ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (hgeom _) (Real.log_nonneg (by linarith))
      _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
  have hle3 : ∑ p ∈ (Icc 2 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
    calc
      _ ≤ ∑ k ∈ Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k hk _ => by
            have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
            exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
      _ ≤ ∑ k ∈ Icc 2 n, 8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) :=
          sum_le_sum fun k hk => log_div_mul_pred_le_sqrt_diff (mem_Icc.mp hk).1
      _ ≤ 8 := by
        rw [← mul_sum]
        have htel : ∀ m : ℕ, ∑ k ∈ Icc 2 m, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) ≤ 1 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            by_cases hm : m < 1
            · have : m = 0 := by omega
              subst this; simp
            · have hbase : ∀ r : ℕ, 1 ≤ r →
                  ∑ k ∈ Icc 2 r, (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) =
                    1 - 1 / Real.sqrt (r : ℝ) := by
                intro r hr
                induction r, hr using Nat.le_induction with
                | base => simp
                | succ r hr ihr =>
                  rw [sum_Icc_succ_top (by omega : 2 ≤ r + 1), ihr]
                  have hcast : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
                  rw [hcast]; ring
              rw [hbase (m + 1) (by omega)]
              linarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) by positivity]
        linarith [htel n]
  exact hle1.trans (hle2.trans hle3)

private lemma mertens_mod4_lower (n r : ℕ) (hn : 1 ≤ n) (hr : r = 1 ∨ r = 3) :
    (1 / 2 : ℝ) * Real.log (n : ℝ) - 15 ≤
      ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = r), Real.log (p : ℝ) / (p : ℝ) := by
  have hall := sum_vonMangoldt_div_ge n hn
  have heven := sum_vonMangoldt_even_div_le n
  have hchi := abs_sum_vonMangoldt_chi4_div_le n hn
  have hnp := sum_vonMangoldt_nonprime_div_le n
  have hsplit_par : ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) =
      (∑ d ∈ (Icc 1 n).filter (fun d => d % 2 = 0), Λ d / (d : ℝ)) +
      (∑ d ∈ (Icc 1 n).filter (fun d => d % 2 = 1), Λ d / (d : ℝ)) := by
    have h := Finset.sum_filter_add_sum_filter_not (Icc 1 n) (fun d => d % 2 = 0) (fun d => Λ d / (d : ℝ))
    have hfilt : (Icc 1 n).filter (fun d => ¬ d % 2 = 0) = (Icc 1 n).filter (fun d => d % 2 = 1) := by
      ext d; simp only [mem_filter]
      by_cases h : d ∈ Icc 1 n
      · simp [h]
      · simp [h]
    rw [hfilt] at h; exact h.symm
  have hodd_ge : Real.log (n : ℝ) - 3 ≤ ∑ d ∈ (Icc 1 n).filter (fun d => d % 2 = 1), Λ d / (d : ℝ) := by
    linarith only [hall, heven, hsplit_par]
  have hsplit_4 : ∑ d ∈ (Icc 1 n).filter (fun d => d % 2 = 1), Λ d / (d : ℝ) =
      (∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 1), Λ d / (d : ℝ)) +
      (∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 3), Λ d / (d : ℝ)) := by
    rw [← sum_union]
    · congr 1; ext d; simp only [mem_filter, mem_union]
      by_cases h : d ∈ Icc 1 n
      · simp [h]; omega
      · simp [h]
    · exact Finset.disjoint_left.mpr fun d h1 h3 => by
        simp only [mem_filter] at h1 h3; omega
  have hchi_eq : ∑ d ∈ Icc 1 n, Λ d * chi4 d / (d : ℝ) =
      (∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 1), Λ d / (d : ℝ)) -
      (∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 3), Λ d / (d : ℝ)) := by
    have h0 : ∑ d ∈ Icc 1 n, Λ d * chi4 d / (d : ℝ) =
        ∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 1), Λ d * chi4 d / (d : ℝ) +
        ∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 3), Λ d * chi4 d / (d : ℝ) := by
      rw [← sum_union (Finset.disjoint_left.mpr fun d h1 h3 => by simp only [mem_filter] at h1 h3; omega)]
      symm
      apply sum_subset (fun d hd => by simp only [mem_union, mem_filter] at hd; rcases hd with h | h <;> exact h.1)
      intro d hd hnot
      have hev : d % 2 = 0 := by
        simp only [mem_union, mem_filter] at hnot
        push Not at hnot
        have := hnot.1 hd
        have := hnot.2 hd
        omega
      unfold chi4; rw [if_pos hev]; simp
    rw [h0]
    have hs1 : ∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 1), Λ d * chi4 d / (d : ℝ) =
        ∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 1), Λ d / (d : ℝ) := by
      apply sum_congr rfl; intro d hd
      have h4 := (mem_filter.mp hd).2
      unfold chi4; rw [if_neg (by omega), if_pos h4]; ring
    have hs3 : ∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 3), Λ d * chi4 d / (d : ℝ) =
        -(∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = 3), Λ d / (d : ℝ)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl; intro d hd
      have h4 := (mem_filter.mp hd).2
      unfold chi4; rw [if_neg (by omega), if_neg (by omega)]; ring
    rw [hs1, hs3]; ring
  have hmod_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) - 7 ≤
      ∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = r), Λ d / (d : ℝ) := by
    obtain ⟨hchi_lo, hchi_hi⟩ := abs_le.mp hchi
    rcases hr with rfl | rfl <;> linarith only [hodd_ge, hsplit_4, hchi_eq, hchi_lo, hchi_hi]
  have hdecomp : ∑ d ∈ (Icc 1 n).filter (fun d => d % 4 = r), Λ d / (d : ℝ) =
      (∑ d ∈ (Icc 1 n).filter (fun d => d.Prime ∧ d % 4 = r), Λ d / (d : ℝ)) +
      (∑ d ∈ (Icc 1 n).filter (fun d => ¬ d.Prime ∧ d % 4 = r), Λ d / (d : ℝ)) := by
    rw [← sum_union (Finset.disjoint_left.mpr fun d h1 h2 => by simp only [mem_filter] at h1 h2; exact h2.2.1 h1.2.1)]
    congr 1; ext d; simp only [mem_filter, mem_union]; tauto
  have hnp_le : ∑ d ∈ (Icc 1 n).filter (fun d => ¬ d.Prime ∧ d % 4 = r), Λ d / (d : ℝ) ≤ 8 := by
    calc
      _ ≤ ∑ d ∈ (Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun d hd => by
            simp only [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩)
            fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      _ ≤ 8 := hnp
  have hprime_eq : ∑ d ∈ (Icc 1 n).filter (fun d => d.Prime ∧ d % 4 = r), Λ d / (d : ℝ) =
      ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = r), Real.log (p : ℝ) / (p : ℝ) := by
    apply sum_congr rfl; intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1]
  linarith only [hmod_ge, hdecomp, hnp_le, hprime_eq]

private lemma factorial_mod4_part_log_lower (n r : ℕ) (hn : 1 ≤ n) (hr : r = 1 ∨ r = 3) :
    let P := ∏ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = r), p ^ (n.factorial.factorization p)
    (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ) - 17) ≤ Real.log (P : ℝ) := by
  let S := (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = r)
  let P := ∏ p ∈ S, p ^ (n.factorial.factorization p)
  change (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ) - 17) ≤ Real.log (P : ℝ)
  have hP_log : Real.log (P : ℝ) = ∑ p ∈ S, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    dsimp only [P]
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (mem_filter.mp hp).2.1.ne_zero
      positivity)]
    apply sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  rw [hP_log]
  have hge1 : ∑ p ∈ S, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ S, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    apply sum_le_sum
    intro p hp_mem
    have hp : p.Prime := (mem_filter.mp hp_mem).2.1
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp.one_le))
    have hfac : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
      have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa only [pow_one] using single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
    exact_mod_cast hfac
  have hge2 : (n : ℝ) * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) - ∑ p ∈ S, Real.log (p : ℝ) ≤
      ∑ p ∈ S, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp_mem
    have hp : p.Prime := (mem_filter.mp hp_mem).2.1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : n < (n / p + 1) * p := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hp.pos
        nlinarith
      have hltR : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hm := mul_le_mul_of_nonneg_right hdiv hlog_nn
    linarith only [hm, show (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
      ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) by ring]
  have hprim : ∑ p ∈ S, Real.log (p : ℝ) ≤ 2 * (n : ℝ) := by
    have hsub : S ⊆ (range (n + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp h1).2; omega), h2⟩
    have h1 : ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    have h2 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) = Real.log ((primorial n : ℕ) : ℝ) := by
      unfold primorial
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero)]
    have h3 : Real.log ((primorial n : ℕ) : ℝ) ≤ Real.log ((4 ^ n : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast primorial_pos n) (by exact_mod_cast primorial_le_four_pow n)
    have h4 : Real.log ((4 ^ n : ℕ) : ℝ) = (n : ℝ) * (2 * Real.log 2) := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h5 := Real.log_two_lt_d9
    nlinarith only [h1, h2, h3, h4, h5, Nat.cast_nonneg (α := ℝ) n]
  have hmert := mertens_mod4_lower n r hn hr
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left hmert hn_nn
  linarith only [hge1, hge2, hprim, hmul]

private lemma log_ge_709 {n : ℕ} (hn : 2 ^ 1024 ≤ n) : (709 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : (2 : ℝ) ^ 1024 ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : Real.log ((2 : ℝ) ^ 1024) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  have hlog2 := Real.log_two_gt_d9
  linarith only [h2, hlog2]

/-- Super-exponential lower bound on |A n| above 2^1024: n^(9*n/20) <= (A n).natAbs. -/
theorem superexp_lower_A {n : ℕ} {m : ℤ} (hn : 2 ^ 1024 ≤ n) (hm : B n = A n * m) :
    n ^ (9 * n / 20) ≤ (A n).natAbs := by
  let S := (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 1)
  let P := ∏ p ∈ S, p ^ (n.factorial.factorization p)
  have hP_pos : 0 < P := prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.1.pos _
  have hA_ne : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have hP_dvd : P ∣ (A n).natAbs := by
    apply (Nat.factorization_le_iff_dvd hP_pos.ne' hA_ne).mp
    intro p
    dsimp only [P]
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (mem_filter.mp hq).2.1.ne_zero)]
    by_cases hpS : p ∈ S
    · rw [Finset.sum_eq_single p]
      · have hp := (mem_filter.mp hpS).2.1
        rw [hp.factorization_pow, Finsupp.single_eq_same]
        exact split_factorial_le_val_A hm hp (mem_filter.mp hpS).2.2
      · intro q hq hne
        rw [(mem_filter.mp hq).2.1.factorization_pow]
        simp [hne]
      · intro h; exact (h hpS).elim
    · have h0 : ∑ q ∈ S, (q ^ n.factorial.factorization q).factorization p = 0 := by
        apply sum_eq_zero; intro q hq
        have hne : q ≠ p := fun he => hpS (he ▸ hq)
        rw [(mem_filter.mp hq).2.1.factorization_pow]
        simp [hne]
      rw [h0]; exact Nat.zero_le _
  have hP_le : P ≤ (A n).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hA_ne) hP_dvd
  have hlogP := factorial_mod4_part_log_lower n 1 (by omega) (Or.inl rfl)
  dsimp only at hlogP
  have hlogn := log_ge_709 hn
  have hpow_le : Real.log (((n ^ (9 * n / 20) : ℕ) : ℝ)) ≤ Real.log (P : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    have hdiv : ((9 * n / 20 : ℕ) : ℝ) ≤ (9 / 20 : ℝ) * (n : ℝ) := by
      have h := Nat.div_mul_le_self (9 * n) 20
      have hR : ((9 * n / 20 : ℕ) : ℝ) * 20 ≤ 9 * (n : ℝ) := by exact_mod_cast h
      linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hdiv hlog_nn
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith only [h1, hlogP, hlogn, hn_nn]
  have hle_R : ((n ^ (9 * n / 20) : ℕ) : ℝ) ≤ (P : ℝ) := by
    by_contra hlt
    push Not at hlt
    have := Real.log_lt_log (by exact_mod_cast hP_pos) hlt
    linarith
  exact (by exact_mod_cast hle_R : n ^ (9 * n / 20) ≤ P).trans hP_le

/-- Super-exponential lower bound on |m| above 2^1024: n^(9*n/20) <= m.natAbs. -/
theorem superexp_lower_m {n : ℕ} {m : ℤ} (hn : 2 ^ 1024 ≤ n) (hm : B n = A n * m) :
    n ^ (9 * n / 20) ≤ m.natAbs := by
  have hn64 : 2 ^ 64 ≤ n := (Nat.pow_le_pow_right (by decide) (by decide : 64 ≤ 1024)).trans hn
  let S := (Icc 1 n).filter (fun p => p.Prime ∧ p % 4 = 3)
  let I := ∏ p ∈ S, p ^ (n.factorial.factorization p)
  let E := ∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (n ^ 2 + 1))
  have hI_pos : 0 < I := prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.1.pos _
  have hI_fac (p : ℕ) : I.factorization p = if p ∈ S then n.factorial.factorization p else 0 := by
    dsimp only [I]
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (mem_filter.mp hq).2.1.ne_zero)]
    by_cases hp : p ∈ S
    · rw [if_pos hp, Finset.sum_eq_single p]
      · rw [(mem_filter.mp hp).2.1.factorization_pow, Finsupp.single_eq_same]
      · intro q hq hne
        rw [(mem_filter.mp hq).2.1.factorization_pow]
        simp [hne]
      · intro h; exact (h hp).elim
    · rw [if_neg hp]
      apply sum_eq_zero; intro q hq
      have hne : q ≠ p := fun he => hp (he ▸ hq)
      rw [(mem_filter.mp hq).2.1.factorization_pow]
      simp [hne]
  have hI_dvd : I ∣ n.factorial := by
    apply (Nat.factorization_le_iff_dvd hI_pos.ne' n.factorial_ne_zero).mp
    intro p; rw [hI_fac]; split_ifs <;> omega
  have hI_supp (p : ℕ) (hp : p.Prime) (hd : p ∣ I) : p % 4 = 3 := by
    have hpos := hp.factorization_pos_of_dvd hI_pos.ne' hd
    rw [hI_fac] at hpos
    by_cases hmem : p ∈ S
    · exact (mem_filter.mp hmem).2.2
    · rw [if_neg hmem] at hpos; omega
  obtain ⟨hE_pos, hE_pows, hE_upper⟩ := ArctanPrimeErrorLemmas.error_product n hn64
  change 0 < E at hE_pos
  change ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ^ (Nat.log p (n ^ 2 + 1)) ∣ E at hE_pows
  change E ≤ 2 ^ (49 * n / 8) at hE_upper
  have hsmall (p : ℕ) (hp : p.Prime) (hle : p ≤ 2 * n) :
      (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p ≤
        2 * n.factorial.factorization p + 2 * E.factorization p := by
    have he := (hp.pow_dvd_iff_le_factorization hE_pos.ne').mp (hE_pows p hp hle)
    exact (ArctanCert.Valuations.product_bound_all n hp).trans (by omega)
  have hagg := (ArctanGlobal.aggregate_bound (by omega) hI_pos hE_pos hI_dvd hI_supp hsmall hm).2
  have hlogI := factorial_mod4_part_log_lower n 3 (by omega) (Or.inr rfl)
  dsimp only at hlogI
  have hlogE : Real.log (E : ℝ) ≤ 5 * (n : ℝ) := by
    have h1 : Real.log (E : ℝ) ≤ Real.log ((2 ^ (49 * n / 8) : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hE_pos) (by exact_mod_cast hE_upper)
    rw [Nat.cast_pow, Real.log_pow] at h1
    have hdiv : ((49 * n / 8 : ℕ) : ℝ) ≤ (49 / 8 : ℝ) * (n : ℝ) := by
      have hR : ((49 * n / 8 : ℕ) : ℝ) * 8 ≤ 49 * (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self (49 * n) 8
      linarith
    have hlog2 := Real.log_two_lt_d9
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith only [h1, hdiv, hlog2, hn_nn]
  have hlogn := log_ge_709 hn
  have hEL_le_I : E * (2 * n ^ (9 * n / 20)) ≤ I := by
    by_contra hlt
    push Not at hlt
    have hltR : (I : ℝ) < (E : ℝ) * (2 * ((n ^ (9 * n / 20) : ℕ) : ℝ)) := by exact_mod_cast hlt
    have hlog_lt := Real.log_lt_log (by exact_mod_cast hI_pos) hltR
    have hpos_pow : (0 : ℝ) < ((n ^ (9 * n / 20) : ℕ) : ℝ) := by positivity
    rw [Real.log_mul (by exact_mod_cast hE_pos.ne') (by positivity),
      Real.log_mul (by norm_num) hpos_pow.ne', Nat.cast_pow, Real.log_pow] at hlog_lt
    have hdiv : ((9 * n / 20 : ℕ) : ℝ) ≤ (9 / 20 : ℝ) * (n : ℝ) := by
      have hR : ((9 * n / 20 : ℕ) : ℝ) * 20 ≤ 9 * (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self (9 * n) 20
      linarith
    have hlog2 := Real.log_two_lt_d9
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h1 := mul_le_mul_of_nonneg_right hdiv (by linarith : 0 ≤ Real.log (n : ℝ))
    nlinarith only [hlog_lt, hlogI, hlogE, h1, hlogn, hlog2, hn_ge1]
  have hsq : E ^ 2 * (2 * n ^ (9 * n / 20)) ^ 2 ≤ E ^ 2 * (1 + m.natAbs ^ 2) := by
    calc
      E ^ 2 * (2 * n ^ (9 * n / 20)) ^ 2 = (E * (2 * n ^ (9 * n / 20))) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ I ^ 2 := Nat.pow_le_pow_left hEL_le_I 2
      _ ≤ E ^ 2 * (1 + m.natAbs ^ 2) := hagg
  have h4 : (2 * n ^ (9 * n / 20)) ^ 2 ≤ 1 + m.natAbs ^ 2 :=
    Nat.le_of_mul_le_mul_left hsq (pow_pos hE_pos 2)
  have hpos_L : 1 ≤ n ^ (9 * n / 20) := Nat.one_le_pow _ _ (by omega)
  have hmsq : (n ^ (9 * n / 20)) ^ 2 ≤ m.natAbs ^ 2 := by nlinarith only [h4, hpos_L]
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hmsq

/-- Super-exponential upper bounds on both |A n| and |m| above 2^1024. -/
theorem superexp_upper_A_and_m {n : ℕ} {m : ℤ} (hn : 2 ^ 1024 ≤ n) (hm : B n = A n * m) :
    (A n).natAbs ≤ n ^ (3 * n / 5) ∧ m.natAbs ≤ n ^ (3 * n / 5) := by
  have homega : (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) = ∏ k ∈ Icc 1 n, (k ^ 2 + 1) := by
    rw [ArctanGlobal.product_norm, hm, Int.natAbs_mul]; ring
  have hprod_le : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) ≤ (2 * n ^ 2) ^ n := by
    calc
      ∏ k ∈ Icc 1 n, (k ^ 2 + 1) ≤ ∏ _k ∈ Icc 1 n, (2 * n ^ 2) := by
        apply prod_le_prod'
        intro k hk
        have hkn := (mem_Icc.mp hk).2
        have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
        have hsq : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hkn 2
        omega
      _ = (2 * n ^ 2) ^ n := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have h2n_le : (2 * n ^ 2) ^ n ≤ (n ^ (9 * n / 20) * n ^ (3 * n / 5)) ^ 2 := by
    have hexp : 2 * n + 1 ≤ 2 * (9 * n / 20 + 3 * n / 5) := by omega
    have h2le : 2 ^ n ≤ n ^ (2 * (9 * n / 20 + 3 * n / 5) - 2 * n) := by
      have h1 : 2 ^ n ≤ (2 ^ 1024) ^ (2 * (9 * n / 20 + 3 * n / 5) - 2 * n) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact h1.trans (Nat.pow_le_pow_left hn _)
    calc
      (2 * n ^ 2) ^ n = 2 ^ n * n ^ (2 * n) := by rw [mul_pow, ← pow_mul]
      _ ≤ n ^ (2 * (9 * n / 20 + 3 * n / 5) - 2 * n) * n ^ (2 * n) :=
          Nat.mul_le_mul_right _ h2le
      _ = n ^ (2 * (9 * n / 20 + 3 * n / 5)) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ = (n ^ (9 * n / 20) * n ^ (3 * n / 5)) ^ 2 := by
          rw [← pow_add, ← pow_mul, mul_comm 2]
  have hloA := superexp_lower_A hn hm
  have hlom := superexp_lower_m hn hm
  have hAm_le : (A n).natAbs * m.natAbs ≤ n ^ (9 * n / 20) * n ^ (3 * n / 5) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      ((A n).natAbs * m.natAbs) ^ 2 = (A n).natAbs ^ 2 * m.natAbs ^ 2 := mul_pow _ _ 2
      _ ≤ (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)
      _ ≤ (n ^ (9 * n / 20) * n ^ (3 * n / 5)) ^ 2 := (homega ▸ hprod_le).trans h2n_le
  have hpos_L : 0 < n ^ (9 * n / 20) := pow_pos (by omega) _
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hpos_L
    exact (Nat.mul_le_mul_left _ hlom).trans (by simpa only [mul_comm] using hAm_le)
  · apply Nat.le_of_mul_le_mul_left _ hpos_L
    exact (Nat.mul_le_mul_right _ hloA).trans hAm_le

private lemma arctan_abs_le (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have up : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := fun u hu => by
    simpa only [Real.tan_arctan] using
      Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two u)
  rcases le_or_gt 0 t with h | h
  · simpa [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using up t h
  · simpa [abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using
      up (-t) (neg_nonneg.mpr h.le)

/-- Super-exponential angle-grid proximity from |m| >= n^(9*n/20). -/
theorem angle_superexp_prox {n k : ℕ} {m : ℤ} (hn : 2 ^ 1024 ≤ n) (hm : B n = A n * m)
    (hang : angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ))) :
    |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / ((n : ℝ) ^ (9 * n / 20)) := by
  have hlo := superexp_lower_m hn hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpos : (0 : ℝ) < (n : ℝ) ^ (9 * n / 20) := pow_pos hn_pos _
  have hmR : (n : ℝ) ^ (9 * n / 20) ≤ |(m : ℝ)| := by
    have h1 : ((n ^ (9 * n / 20) : ℕ) : ℤ) ≤ |m| := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hlo
    have h2 : ((n ^ (9 * n / 20) : ℕ) : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h1
    simpa only [Nat.cast_pow] using h2
  rw [hang]
  have harctan : |Real.arctan (1 / (m : ℝ))| ≤ 1 / |(m : ℝ)| := by
    simpa only [abs_div, abs_one] using arctan_abs_le (1 / (m : ℝ))
  exact harctan.trans (one_div_le_one_div_of_le hpos hmR)

-- Section 4: 2^1280 and 2^1536 thresholds

private lemma phaseConst_lt_coarse :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    c < (0.62 : ℝ) := by
  obtain ⟨_, hhi⟩ := ArctanR2H2Phase.phaseConst_midpoint_bounds 1 le_rfl
  dsimp only at hhi ⊢
  have ha1 : angleSum 1 = Real.pi / 4 := by simp [angleSum, Real.arctan_one]
  have hlog_lo : (1 : ℝ) / 3 ≤ Real.log ((1 : ℝ) + 1 / 2) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    have hinv : Real.log ((2 : ℝ) / 3) = -Real.log ((1 : ℝ) + 1 / 2) := by
      rw [show ((1 : ℝ) + 1 / 2) = ((2 : ℝ) / 3)⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  linarith only [hhi, ha1, hlog_lo, hpi_hi]

/-- Beyond k = 566, the floor of exp(k * pi / 2 - c) exceeds 2^1280. -/
theorem n_ge_two_pow_1280 {k : ℕ} (hk : 566 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 1280 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (566 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d4
  have hc : c < (0.62 : ℝ) := phaseConst_lt_coarse
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 1280 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 1280 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 1280 = Real.exp (1280 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 1280 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 1280 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

/-- Beyond k = 679, the floor of exp(k * pi / 2 - c) exceeds 2^1536. -/
theorem n_ge_two_pow_1536 {k : ℕ} (hk : 679 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 1536 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (679 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d4
  have hc : c < (0.62 : ℝ) := phaseConst_lt_coarse
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 1536 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 1536 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 1536 = Real.exp (1536 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 1536 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 1536 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

end ArctanR2H2Tail1536

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Arxiv.«2607.05739» Finset

/-- Finite exclusion of all half-periods 453 <= k <= 565 (covering 2^1024 <= n < 2^1280). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 453 ≤ k → k ≤ 565 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 1024 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 →
    False

/-- Finite exclusion of all half-periods 566 <= k <= 678 (covering 2^1280 <= n < 2^1536 and k = 678). -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 566 ≤ k → k ≤ 678 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 1280 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 →
    False

/-- Sharpened tail above 2^1536 (k >= 679), carrying the super-exponential sandwich on both
|A n| and |m|, super-exponential angle-grid proximity, split-factorial divisibility of A n,
squarefreeness of 1 + m^2 above n, the mid-range split-prime dichotomy, and key prior invariants. -/
def H3 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 679 ≤ k →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 1536 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    (A n).natAbs.factorization 2 = (n + 1) / 4 →
    (∀ p : ℕ, p.Prime → p ∣ (A n).natAbs → p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n)) →
    (∀ p : ℕ, p.Prime → p % 4 = 1 → n.factorial.factorization p ≤ (A n).natAbs.factorization p) →
    n ^ (9 * n / 20) ≤ (A n).natAbs ∧ (A n).natAbs ≤ n ^ (3 * n / 5) →
    ∀ m : ℤ, n ^ (9 * n / 20) ≤ m.natAbs ∧ m.natAbs ≤ n ^ (3 * n / 5) →
      angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ)) →
      |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / ((n : ℝ) ^ (9 * n / 20)) →
      ((kernel n : ℤ) ∣ (1 + m ^ 2)) →
      (1 + m.natAbs ^ 2).factorization 2 = ((n + 1) / 2) % 2 →
      (∀ p : ℕ, p.Prime → n < p → (1 + m.natAbs ^ 2).factorization p ≤ 1) →
      (∀ p : ℕ, p.Prime → p % 4 = 1 → n < p → p ≤ 2 * n →
        ∀ r ∈ Icc 1 (p / 2), p ∣ r ^ 2 + 1 →
          (p ≤ n + r → (p : ℤ) ∣ A n ∧ ¬ p ∣ 1 + m.natAbs ^ 2) ∧
          (n + r < p → ¬ (p : ℤ) ∣ A n ∧ (1 + m.natAbs ^ 2).factorization p = 1 ∧ (p : ℤ) ∣ m - (r : ℤ))) →
      (∀ j ∈ Icc 1 n, ∀ p : ℕ, p.Prime → n + j < p → p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m - (j : ℤ)) →
      B n ≠ A n * m

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 k hk453
  dsimp only
  intro hn1024 hodd hseptic hinert hval2A hsmooth m _hmb hang_eq hker hval2m hlarge _hodd_iff _hpow2 _hinert_q _hcert hm
  by_cases hle1 : k ≤ 565
  · exact h1 k hk453 hle1 hn1024 hodd hseptic
  · by_cases hle2 : k ≤ 678
    · have hk566 : 566 ≤ k := by omega
      have hn1280 := ArctanR2H2Tail1536.n_ge_two_pow_1280 hk566
      exact h2 k hk566 hle2 hn1280 hodd hseptic
    · have hk679 : 679 ≤ k := by omega
      have hn1536 := ArctanR2H2Tail1536.n_ge_two_pow_1536 hk679
      have hloA := ArctanR2H2Tail1536.superexp_lower_A hn1024 hm
      have hlom := ArctanR2H2Tail1536.superexp_lower_m hn1024 hm
      obtain ⟨hhiA, hhim⟩ := ArctanR2H2Tail1536.superexp_upper_A_and_m hn1024 hm
      have hprox := ArctanR2H2Tail1536.angle_superexp_prox hn1024 hm hang_eq
      exact h3 k hk679 hn1536 hodd hseptic hinert hval2A hsmooth
        (fun _ hp hmod => ArctanR2H2Tail1536.split_factorial_le_val_A hm hp hmod)
        ⟨hloA, hhiA⟩ m ⟨hlom, hhim⟩ hang_eq hprox hker hval2m
        (fun _ hp hgt => ArctanR2H2Tail1536.one_add_sq_factorization_le_one (by omega) hm hp hgt)
        (fun _ hp hmod hlo hhi _ hr hrd => ArctanR2H2Tail1536.mid_split_prime_dichotomy hm hp hmod hlo hhi hr hrd)
        hlarge hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
