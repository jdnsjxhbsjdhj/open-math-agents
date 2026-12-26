import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Septic-precision phase pinning, 2n-smoothness of A n, large-prime quotient congruences,
exact 2-adic valuation of 1 + m^2, and exact odd prime-power divisibility criterion for
R2.H2.R1.H2.R1.H2.R1.H2.

Beyond 2^512 (k >= 227), any surviving integral tangent quotient satisfies five sharper invariants:
1. 2n-smoothness and split-prime restriction of A n: every prime factor p of (A n).natAbs
   satisfies p = 2 or (p % 4 = 1 and p <= 2 * n), because A n ^ 2 divides omega n while no
   prime p > 2 * n can divide omega n to the second power.
2. Large-prime quotient congruences: for every 1 <= j <= n and every prime p > n + j dividing
   j^2 + 1, the signed prime-power law at e = 0, d = 1, u = j yields p | m - j directly.
3. Exact 2-adic valuation of 1 + m^2: from m.natAbs % 2 = ((n + 1) / 2) % 2, the 2-adic
   valuation of 1 + m.natAbs^2 equals ((n + 1) / 2) % 2.
4. Exact odd prime-power divisibility criterion for A n: for every odd prime p, exponent e,
   and root u with p^e | 1 + u^2, p^e | A n iff p^e divides both signed products
   prod (1 + u * i) and prod (1 - u * i).
5. Septic-precision phase pinning: eighth-order rational telescoping on phaseDefect sharpens
   the exponential phase window from O(1 / n^5) to
   |t - (u + 5/(24*u) - 89/(1152*u^3) + 43265/(580608*u^5))| < 1 / n^7 where u = n + 1/2.

This splits R2.H2.R1.H2.R1.H2.R1.H2 cleanly at the unsigned 1024-bit boundary (k = 452 vs k = 453):
- H1: finite exclusion of half-periods 227 <= k <= 452 (covering 2^512 <= n < 2^1024).
- H2: sharpened tail above 2^1024 (k >= 453) carrying septic phase pinning, 2n-smoothness of A n,
  large-prime quotient congruences, exact 2-adic valuation of 1 + m^2, exact odd prime-power
  divisibility for A n, and all prior invariants.
-/

namespace ArctanR2H2Tail1024

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

-- Section 1: Exact 2-adic valuation of 1 + m^2

/-- The 2-adic valuation of 1 + m.natAbs^2 equals ((n + 1) / 2) % 2 for any integral quotient. -/
theorem val_two_one_add_sq {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    (1 + m.natAbs ^ 2).factorization 2 = ((n + 1) / 2) % 2 := by
  have hpar : m.natAbs % 2 = ((n + 1) / 2) % 2 := ArctanR2H2Phase.quotient_parity hm
  have hlt : m.natAbs % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [← hpar]
  interval_cases hmod : m.natAbs % 2
  · have hndvd : ¬ 2 ∣ 1 + m.natAbs ^ 2 := by
      have : (1 + m.natAbs ^ 2) % 2 = 1 := by
        rw [Nat.add_mod, Nat.pow_mod, hmod]
      omega
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, m.natAbs = 2 * q + 1 := ⟨m.natAbs / 2, by omega⟩
    have hfac : 1 + m.natAbs ^ 2 = 2 * (2 * q ^ 2 + 2 * q + 1) := by rw [hq]; ring
    have hodd_pos : 2 * q ^ 2 + 2 * q + 1 ≠ 0 := by omega
    have hndvd : ¬ 2 ∣ 2 * q ^ 2 + 2 * q + 1 := by omega
    rw [hfac, Nat.factorization_mul (by decide) hodd_pos, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.add_zero]

-- Section 2: 2n-smoothness and split-prime restriction of A n

/-- Every prime factor of (A n).natAbs is either 2 or a split prime p = 1 mod 4 with p <= 2 * n. -/
theorem A_smooth_split {n : ℕ} {m : ℤ} (hm : B n = A n * m)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ (A n).natAbs) :
    p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n) := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  right
  have homega : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    rw [ArctanGlobal.product_norm, hm, Int.natAbs_mul]; ring
  have hp2_dvd : p ^ 2 ∣ ∏ k ∈ Icc 1 n, (k ^ 2 + 1) := by
    rw [homega]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdvd 2) _
  have hp_dvd : p ∣ ∏ k ∈ Icc 1 n, (k ^ 2 + 1) :=
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_dvd
  have hmod1 : p % 4 = 1 := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    by_cases h3 : p % 4 = 3
    · exfalso
      have hpos : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) ≠ 0 :=
        (Finset.prod_pos fun _ _ => by positivity).ne'
      have h1 := (hp.dvd_iff_one_le_factorization hpos).mp hp_dvd
      have h0 := ArctanGlobal.inert_order_zero n hp h3
      omega
    · omega
  refine ⟨hmod1, ?_⟩
  by_contra hgt
  push Not at hgt
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty] at hp_dvd
    exact hp.not_dvd_one hp_dvd
  obtain ⟨k₁, hk₁, hpk₁⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_dvd
  have hnot_sq : ¬ p ^ 2 ∣ k₁ ^ 2 + 1 := by
    intro hsq
    have hk₁_le : k₁ ≤ n := (mem_Icc.mp hk₁).2
    have hlt1 : k₁ ^ 2 + 1 < (n + 1) ^ 2 := by nlinarith
    have hle2 : (n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hle3 : p ^ 2 ≤ k₁ ^ 2 + 1 := Nat.le_of_dvd (by positivity) hsq
    omega
  have hsplit : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) = (k₁ ^ 2 + 1) * ∏ k ∈ (Icc 1 n).erase k₁, (k ^ 2 + 1) :=
    (Finset.mul_prod_erase (Icc 1 n) (fun k => k ^ 2 + 1) hk₁).symm
  obtain ⟨q, hq⟩ := hpk₁
  have hp_ndvd_q : ¬ p ∣ q := by
    intro hq'
    apply hnot_sq
    rw [hq, sq]
    exact mul_dvd_mul_left p hq'
  have hp_dvd_rest : p ∣ ∏ k ∈ (Icc 1 n).erase k₁, (k ^ 2 + 1) := by
    rw [hsplit, hq, sq, mul_assoc] at hp2_dvd
    have h1 : p ∣ q * ∏ k ∈ (Icc 1 n).erase k₁, (k ^ 2 + 1) :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp hp2_dvd
    exact (hp.dvd_mul.mp h1).resolve_left hp_ndvd_q
  obtain ⟨k₂, hk₂_er, hpk₂⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_dvd_rest
  have hk₂_ne : k₂ ≠ k₁ := (mem_erase.mp hk₂_er).1
  have hk₂ : k₂ ∈ Icc 1 n := (mem_erase.mp hk₂_er).2
  have hdiff_dvd : (p : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) * ((k₁ : ℤ) + (k₂ : ℤ)) := by
    have h1 : (p : ℤ) ∣ (k₁ : ℤ) ^ 2 + 1 := by exact_mod_cast (show p ∣ k₁ ^ 2 + 1 from ⟨q, hq⟩)
    have h2 : (p : ℤ) ∣ (k₂ : ℤ) ^ 2 + 1 := by exact_mod_cast hpk₂
    have hsub := dvd_sub h1 h2
    have heq : ((k₁ : ℤ) ^ 2 + 1) - ((k₂ : ℤ) ^ 2 + 1) = ((k₁ : ℤ) - (k₂ : ℤ)) * ((k₁ : ℤ) + (k₂ : ℤ)) := by ring
    rwa [heq] at hsub
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ⟨hk1a, hk1b⟩ := mem_Icc.mp hk₁
  have ⟨hk2a, hk2b⟩ := mem_Icc.mp hk₂
  rcases hpZ.dvd_or_dvd hdiff_dvd with hsub | hadd
  · have hnat : p ∣ ((k₁ : ℤ) - (k₂ : ℤ)).natAbs := Int.natCast_dvd.mp hsub
    have hpos : 0 < ((k₁ : ℤ) - (k₂ : ℤ)).natAbs := by omega
    have hle := Nat.le_of_dvd hpos hnat
    omega
  · have hnat : p ∣ k₁ + k₂ := by exact_mod_cast hadd
    have hle := Nat.le_of_dvd (by omega) hnat
    omega

-- Section 3: Large-prime quotient congruences

/-- Every prime p > n + j dividing j^2 + 1 (for 1 <= j <= n) satisfies p | m - j. -/
theorem large_prime_quotient_congr {n : ℕ} {m : ℤ} (hm : B n = A n * m)
    {j : ℕ} (hj : j ∈ Icc 1 n) {p : ℕ} (hp : p.Prime) (hbig : n + j < p) (hdvd : p ∣ j ^ 2 + 1) :
    (p : ℤ) ∣ m - (j : ℤ) := by
  have hroot : (p : ℤ) ^ (0 + 1) ∣ 1 + (j : ℤ) ^ 2 := by
    rw [zero_add, pow_one]
    have h : (p : ℤ) ∣ (j : ℤ) ^ 2 + 1 := by exact_mod_cast hdvd
    simpa only [add_comm] using h
  have hplus : (p : ℤ) ^ (0 + 1) ∣ ∏ i ∈ Icc 1 n, (1 + (j : ℤ) * (i : ℤ)) := by
    have hmem : (1 + (j : ℤ) * (j : ℤ)) ∣ ∏ i ∈ Icc 1 n, (1 + (j : ℤ) * (i : ℤ)) :=
      Finset.dvd_prod_of_mem (fun i : ℕ => 1 + (j : ℤ) * (i : ℤ)) hj
    have heq : 1 + (j : ℤ) ^ 2 = 1 + (j : ℤ) * (j : ℤ) := by ring
    exact (heq ▸ hroot).trans hmem
  have hminus : ¬ (p : ℤ) ^ (0 + 1) ∣ ∏ i ∈ Icc 1 n, (1 - (j : ℤ) * (i : ℤ)) := by
    rw [zero_add, pow_one]
    intro hdiv
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨i, hi, hpi⟩ := (hpZ.dvd_finsetProd_iff _).mp hdiv
    have h1 : (p : ℤ) ∣ 1 + (j : ℤ) ^ 2 := by simpa only [zero_add, pow_one] using hroot
    have hsum : (p : ℤ) ∣ (j : ℤ) + (i : ℤ) := by
      have hcomb := dvd_add (dvd_mul_of_dvd_right hpi (j : ℤ)) (dvd_mul_of_dvd_right h1 (i : ℤ))
      have heq : (j : ℤ) * (1 - (j : ℤ) * (i : ℤ)) + (i : ℤ) * (1 + (j : ℤ) ^ 2) = (j : ℤ) + (i : ℤ) := by ring
      rwa [heq] at hcomb
    have hnat : p ∣ j + i := by exact_mod_cast hsum
    have ⟨hj1, _⟩ := mem_Icc.mp hj
    have ⟨hi1, hin⟩ := mem_Icc.mp hi
    have hle := Nat.le_of_dvd (by omega) hnat
    omega
  have hres := ArctanCert.signed_prime_power hp (by decide : 0 < 1) hroot hplus hminus hm
  simpa only [pow_one] using hres

-- Section 4: Exact odd prime-power divisibility criterion for A n

private lemma split_eval_mod (n q : ℕ) (u : ℤ) (hr : (q : ℤ) ∣ 1 + u ^ 2) :
    (q : ℤ) ∣ (∏ j ∈ Icc 1 n, (1 + u * (j : ℤ))) ↔ (q : ℤ) ∣ A n + u * B n := by
  have hzero : 1 + (u : ZMod q) ^ 2 = 0 := by
    simpa only [Int.cast_add, Int.cast_one, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hr
  let φ : GaussianInt →+* ZMod q := Zsqrtd.lift ⟨(u : ZMod q), by
    simp only [Int.cast_neg, Int.cast_one]
    linear_combination hzero⟩
  have eqn : ((A n + u * B n : ℤ) : ZMod q) = ((∏ j ∈ Icc 1 n, (1 + u * (j : ℤ)) : ℤ) : ZMod q) := by
    push_cast
    rw [mul_comm (u : ZMod q) (B n : ZMod q)]
    change φ (gaussProd n) = _
    rw [gaussProd, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    change ((1 : ℤ) : ZMod q) + ((j : ℤ) : ZMod q) * (u : ZMod q) = _
    simp [mul_comm]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ q, ← ZMod.intCast_zmod_eq_zero_iff_dvd _ q, eqn]

/-- Exact odd prime-power divisibility criterion for A n when B n = A n * m. -/
theorem odd_prime_pow_dvd_A_iff {n p e : ℕ} {u m : ℤ} (hm : B n = A n * m)
    (hp : p.Prime) (hodd : p ≠ 2) (hroot : (p : ℤ) ^ e ∣ 1 + u ^ 2) :
    (p : ℤ) ^ e ∣ A n ↔
      ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)))) ∧
      ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)))) := by
  have hroot_nat : ((p ^ e : ℕ) : ℤ) ∣ 1 + u ^ 2 := by simpa only [Nat.cast_pow] using hroot
  have hroot_neg : ((p ^ e : ℕ) : ℤ) ∣ 1 + (-u) ^ 2 := by simpa only [neg_sq] using hroot_nat
  have hsp1 := split_eval_mod n (p ^ e) u hroot_nat
  have hsp2 := split_eval_mod n (p ^ e) (-u) hroot_neg
  have hsub_prod : (∏ i ∈ Icc 1 n, (1 + (-u) * (i : ℤ))) = ∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hsub_prod] at hsp2
  simp only [Nat.cast_pow] at hsp1 hsp2
  constructor
  · intro hA
    have hB : (p : ℤ) ^ e ∣ B n := hm ▸ dvd_mul_of_dvd_left hA m
    exact ⟨hsp1.mpr (dvd_add hA (dvd_mul_of_dvd_right hB u)),
      hsp2.mpr (dvd_add hA (dvd_mul_of_dvd_right hB (-u)))⟩
  · rintro ⟨h1, h2⟩
    have ha1 : (p : ℤ) ^ e ∣ A n + u * B n := hsp1.mp h1
    have ha2 : (p : ℤ) ^ e ∣ A n + (-u) * B n := hsp2.mp h2
    have h2A : (p : ℤ) ^ e ∣ 2 * A n := by
      have hsum := dvd_add ha1 ha2
      have heq : (A n + u * B n) + (A n + (-u) * B n) = 2 * A n := by ring
      rwa [heq] at hsum
    have hcop_nat : Nat.Coprime (p ^ e) 2 :=
      ((hp.coprime_iff_not_dvd.mpr (by
        intro hd
        have := Nat.le_of_dvd (by decide) hd
        have := hp.two_le
        omega)).pow_left e)
    have hcop : IsCoprime ((p : ℤ) ^ e) 2 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcop_nat.isCoprime
    exact hcop.dvd_of_dvd_mul_left h2A

-- Section 5: 2^1024 threshold and septic-precision phase pinning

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

/-- Beyond k = 453, the floor of exp(k * pi / 2 - c) exceeds 2^1024. -/
theorem n_ge_two_pow_1024 {k : ℕ} (hk : 453 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 1024 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (453 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d4
  have hc : c < (0.62 : ℝ) := phaseConst_lt_coarse
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 1024 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 1024 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 1024 = Real.exp (1024 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 1024 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 1024 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

private lemma nonneg_on_half {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
    ⟨hx, hx1⟩ hx

private lemma midpoint_local_bound_k3 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let g := fun y : ℝ =>
      (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) -
      (19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4) +
      (755 : ℝ) / 8064 * ((2 * y / (2 - y)) ^ 6 - (2 * y / (2 + y)) ^ 6)
    0 ≤ g x - d x ∧ g x - d x ≤ 2 * x ^ 9 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let g : ℝ → ℝ := fun y =>
    (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) -
    (19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4) +
    (755 : ℝ) / 8064 * ((2 * y / (2 - y)) ^ 6 - (2 * y / (2 + y)) ^ 6)
  let v : ℝ → ℝ := fun y =>
    y ^ 8 * (2523 * y ^ 6 + 241244 * y ^ 4 + 2007824 * y ^ 2 + 3409728) /
      (21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2))
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) : HasDerivAt (fun z => g z - d z) (v y) y := by
    obtain ⟨h0, h1⟩ := hy
    have h1' : y ≤ 1 := by linarith
    have h2m : 2 - y ≠ 0 := by linarith
    have h2p : 2 + y ≠ 0 := by linarith
    have h1s : 1 + y ^ 2 ≠ 0 := by positivity
    have hqm : HasDerivAt (fun z : ℝ => 2 * z / (2 - z)) (4 / (2 - y) ^ 2) y := by
      have h := ((hasDerivAt_id y).const_mul (2 : ℝ)).div ((hasDerivAt_id y).const_sub (2 : ℝ)) h2m
      exact h.congr_deriv (by simp only [id_eq]; field_simp [h2m]; ring)
    have hqp : HasDerivAt (fun z : ℝ => 2 * z / (2 + z)) (4 / (2 + y) ^ 2) y := by
      have h := ((hasDerivAt_id y).const_mul (2 : ℝ)).div ((hasDerivAt_id y).const_add (2 : ℝ)) h2p
      exact h.congr_deriv (by simp only [id_eq]; field_simp [h2p]; ring)
    have h2 : HasDerivAt (fun z : ℝ => (2 * z / (2 - z)) ^ 2 - (2 * z / (2 + z)) ^ 2)
        (2 * (2 * y / (2 - y)) ^ 1 * (4 / (2 - y) ^ 2) - 2 * (2 * y / (2 + y)) ^ 1 * (4 / (2 + y) ^ 2)) y :=
      (hqm.pow 2).sub (hqp.pow 2)
    have h4d : HasDerivAt (fun z : ℝ => (2 * z / (2 - z)) ^ 4 - (2 * z / (2 + z)) ^ 4)
        (4 * (2 * y / (2 - y)) ^ 3 * (4 / (2 - y) ^ 2) - 4 * (2 * y / (2 + y)) ^ 3 * (4 / (2 + y) ^ 2)) y :=
      (hqm.pow 4).sub (hqp.pow 4)
    have h6d : HasDerivAt (fun z : ℝ => (2 * z / (2 - z)) ^ 6 - (2 * z / (2 + z)) ^ 6)
        (6 * (2 * y / (2 - y)) ^ 5 * (4 / (2 - y) ^ 2) - 6 * (2 * y / (2 + y)) ^ 5 * (4 / (2 + y) ^ 2)) y :=
      (hqm.pow 6).sub (hqp.pow 6)
    have hg : HasDerivAt g _ y :=
      ((h2.const_mul ((5 : ℝ) / 24)).sub (h4d.const_mul ((19 : ℝ) / 192))).add
        (h6d.const_mul ((755 : ℝ) / 8064))
    have hgd := hg.sub (ArctanR2H2Phase.phaseDefect_hasDerivAt h0 h1')
    exact hgd.congr_deriv (by
      dsimp only [v]
      have h4f : 4 - y ^ 2 = (2 - y) * (2 + y) := by ring
      rw [h4f]
      field_simp [h2m, h2p, h1s]
      ring)
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ v y ∧ v y ≤ 18 * y ^ 8 := by
    obtain ⟨h0, h1⟩ := hy
    have hs : y ^ 2 ≤ 1 / 4 := by nlinarith
    have h4 : (15 / 4 : ℝ) ≤ 4 - y ^ 2 := by linarith
    have hp7 : (10428 : ℝ) ≤ (4 - y ^ 2) ^ 7 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 4) h4 7
      have hc : (10428 : ℝ) ≤ (15 / 4 : ℝ) ^ 7 := by norm_num
      exact hc.trans h
    have hden : (218988 : ℝ) ≤ 21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2) := by
      have hnn : 0 ≤ (4 - y ^ 2) ^ 7 := by positivity
      nlinarith [sq_nonneg y]
    dsimp only [v]
    constructor
    · exact div_nonneg (by positivity) (by linarith only [hden])
    · rw [div_le_iff₀ (by linarith only [hden])]
      have h4le : y ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg y]
      have h6le : y ^ 6 ≤ 1 / 64 := by
        have : y ^ 6 = y ^ 2 * y ^ 4 := by ring
        rw [this]
        nlinarith [sq_nonneg y]
      have hnum : 2523 * y ^ 6 + 241244 * y ^ 4 + 2007824 * y ^ 2 + 3409728 ≤ 3926802 := by
        nlinarith only [hs, h4le, h6le]
      have hcoeff : 2523 * y ^ 6 + 241244 * y ^ 4 + 2007824 * y ^ 2 + 3409728 ≤
          18 * (21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2)) := by
        linarith only [hnum, hden]
      nlinarith only [mul_le_mul_of_nonneg_left hcoeff (pow_nonneg h0 8)]
  have hz : g 0 - d 0 = 0 := by norm_num [d, g]
  constructor
  · exact nonneg_on_half hz hd (fun y hy => (hb y hy).1) hx hx1
  · apply sub_nonneg.mp
    apply nonneg_on_half (f := fun y => 2 * y ^ 9 - (g y - d y))
      (g := fun y => 18 * y ^ 8 - v y) (by rw [hz]; norm_num) _ _ hx hx1
    · intro y hy
      have hpow : HasDerivAt (fun z : ℝ => 2 * z ^ 9) (18 * y ^ 8) y :=
        ((hasDerivAt_pow 9 y).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact hpow.sub (hd y hy)
    · exact fun y hy => sub_nonneg.mpr (hb y hy).2

private lemma phaseConst_eighth_order_bounds (n : ℕ) (hn : 2 ≤ n) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let T := fun t : ℝ =>
      5 / (24 * (t + 1 / 2) ^ 2) - 19 / (192 * (t + 1 / 2) ^ 4) + 755 / (8064 * (t + 1 / 2) ^ 6)
    T (n : ℝ) - 1 / (4 * (n : ℝ) ^ 8) ≤ angleSum n - Real.log ((n : ℝ) + 1 / 2) - c ∧
    angleSum n - Real.log ((n : ℝ) + 1 / 2) - c ≤ T (n : ℝ) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  let T : ℝ → ℝ := fun t =>
    5 / (24 * (t + 1 / 2) ^ 2) - 19 / (192 * (t + 1 / 2) ^ 4) + 755 / (8064 * (t + 1 / 2) ^ 6)
  have hsplit := ArctanR2H2Phase.phaseConst_eq_sub_tsum n
  dsimp only at hsplit
  have htail_eq : angleSum n - Real.log ((n : ℝ) + 1 / 2) - c =
      ∑' k : ℕ, d (1 / (((n + k : ℕ) : ℝ) + 1)) := by
    dsimp only [c]; linarith only [hsplit]
  change T (n : ℝ) - 1 / (4 * (n : ℝ) ^ 8) ≤ angleSum n - Real.log ((n : ℝ) + 1 / 2) - c ∧
    angleSum n - Real.log ((n : ℝ) + 1 / 2) - c ≤ T (n : ℝ)
  rw [htail_eq]
  have hsum : Summable (fun k : ℕ => d (1 / (((n + k : ℕ) : ℝ) + 1))) := by
    have h := (ArctanR2H2Phase.phaseDefect_summable).comp_injective (add_left_injective n)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hstep (k : ℕ) :
      0 ≤ (T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ))) - d (1 / (((n + k : ℕ) : ℝ) + 1)) ∧
      (T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ))) - d (1 / (((n + k : ℕ) : ℝ) + 1)) ≤
        2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) ^ 9 := by
    have hu : (0 : ℝ) < (n : ℝ) + (k : ℝ) + 1 := by positivity
    have hx0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + (k : ℝ) + 1) := by positivity
    have hx1 : 1 / ((n : ℝ) + (k : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hu (by norm_num)]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hloc := midpoint_local_bound_k3 hx0 hx1
    dsimp only at hloc
    have h1 : 2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1)) =
        1 / ((n : ℝ) + (k : ℝ) + 1 / 2) := by
      have h2m : 2 - 1 / ((n : ℝ) + (k : ℝ) + 1) ≠ 0 := by linarith
      rw [div_eq_div_iff h2m (by positivity)]; field_simp [hu.ne']; ring
    have h2 : 2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1)) =
        1 / ((n : ℝ) + (k : ℝ) + 1 + 1 / 2) := by
      have h2p : 2 + 1 / ((n : ℝ) + (k : ℝ) + 1) ≠ 0 := by positivity
      rw [div_eq_div_iff h2p (by positivity)]; field_simp [hu.ne']
    have hg_eq : (5 : ℝ) / 24 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 2 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 2) -
        (19 : ℝ) / 192 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 4 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 4) +
        (755 : ℝ) / 8064 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 6 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 6) =
        T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      rw [h1, h2]
      dsimp only [T]
      push_cast
      have hne1 : (n : ℝ) + (k : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hne2 : (n : ℝ) + (k : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
      field_simp [hne1, hne2]
      ring
    have harg : (((n + k : ℕ) : ℝ) + 1) = (n : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    rw [harg]
    rw [hg_eq] at hloc
    exact hloc
  have hfin (N : ℕ) :
      T (n : ℝ) - T ((n : ℝ) + N) - 1 / (4 * (n : ℝ) ^ 8) + 1 / (4 * ((n : ℝ) + N) ^ 8) ≤
        ∑ k ∈ range N, d (1 / (((n + k : ℕ) : ℝ) + 1)) ∧
      ∑ k ∈ range N, d (1 / (((n + k : ℕ) : ℝ) + 1)) ≤ T (n : ℝ) - T ((n : ℝ) + N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      obtain ⟨hs0, hs1⟩ := hstep N
      have hu : (0 : ℝ) < (n : ℝ) + (N : ℝ) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      have hpow9 : 2 * (1 / ((n : ℝ) + (N : ℝ) + 1)) ^ 9 ≤
          1 / (4 * ((n : ℝ) + (N : ℝ)) ^ 8) - 1 / (4 * ((n : ℝ) + (N : ℝ) + 1) ^ 8) := by
        apply sub_nonneg.mp
        field_simp
        ring_nf
        positivity
      have hcast : (n : ℝ) + ((N + 1 : ℕ) : ℝ) = (n : ℝ) + (N : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hs0 hs1 ⊢
      constructor <;> linarith only [ih.1, ih.2, hs0, hs1, hpow9]
  have hbase : Tendsto (fun N : ℕ => (n : ℝ) + (N : ℝ) + 1 / 2) atTop atTop :=
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hT0 : Tendsto (fun N : ℕ => T ((n : ℝ) + N)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => 5 / (24 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hbase).const_mul_atTop (by norm_num))
    have h4 : Tendsto (fun N : ℕ => 19 / (192 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hbase).const_mul_atTop (by norm_num))
    have h6 : Tendsto (fun N : ℕ => 755 / (8064 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 6)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp hbase).const_mul_atTop (by norm_num))
    simpa only [sub_zero, add_zero] using (h2.sub h4).add h6
  have herr0 : Tendsto (fun N : ℕ => 1 / (4 * ((n : ℝ) + (N : ℝ)) ^ 8)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (n : ℝ) + (N : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp h1).const_mul_atTop (by norm_num))
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hhi_lim : Tendsto (fun N : ℕ => T (n : ℝ) - T ((n : ℝ) + N)) atTop (𝓝 (T (n : ℝ))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hT0
  have hlo_lim : Tendsto (fun N : ℕ => T (n : ℝ) - T ((n : ℝ) + N) - 1 / (4 * (n : ℝ) ^ 8) +
      1 / (4 * ((n : ℝ) + (N : ℝ)) ^ 8)) atTop (𝓝 (T (n : ℝ) - 1 / (4 * (n : ℝ) ^ 8))) := by
    have h := (((tendsto_const_nhds (x := T (n : ℝ))).sub hT0).sub
      (tendsto_const_nhds (x := 1 / (4 * (n : ℝ) ^ 8)))).add herr0
    simpa only [sub_zero, add_zero] using h
  exact ⟨le_of_tendsto_of_tendsto hlo_lim htsum (Eventually.of_forall fun N => (hfin N).1),
    le_of_tendsto_of_tendsto htsum hhi_lim (Eventually.of_forall fun N => (hfin N).2)⟩

private lemma exp_ge_sixteen_pow8 {n : ℕ} (hn : 2 ^ 512 ≤ n) : 16 * n ^ 8 ≤ 2 ^ (n / 8) := by
  have aux (k : ℕ) (hk : 100 ≤ k) : 16 * (8 * (k + 1)) ^ 8 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      have h2 : (k + 2) ^ 8 ≤ 2 * (k + 1) ^ 8 := by
        have hk1 : 100 ≤ k := hk
        have hstep : 100 * (k + 2) ^ 2 ≤ 103 * (k + 1) ^ 2 := by nlinarith only [hk1]
        have h4 : (100 * (k + 2) ^ 2) ^ 4 ≤ (103 * (k + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left hstep 4
        have hc : 103 ^ 4 ≤ 2 * 100 ^ 4 := by decide
        have hpow_l : (100 * (k + 2) ^ 2) ^ 4 = 100 ^ 4 * (k + 2) ^ 8 := by ring
        have hpow_r : (103 * (k + 1) ^ 2) ^ 4 = 103 ^ 4 * (k + 1) ^ 8 := by ring
        rw [hpow_l, hpow_r] at h4
        have h5 : 100 ^ 4 * (k + 2) ^ 8 ≤ 100 ^ 4 * (2 * (k + 1) ^ 8) := by
          have := Nat.mul_le_mul_right ((k + 1) ^ 8) hc
          linarith only [h4, this]
        exact Nat.le_of_mul_le_mul_left h5 (by decide)
      have hmul : 16 * (8 * (k + 1 + 1)) ^ 8 = 16 * 8 ^ 8 * (k + 2) ^ 8 := by ring
      have hmul' : 16 * (8 * (k + 1)) ^ 8 = 16 * 8 ^ 8 * (k + 1) ^ 8 := by ring
      nlinarith only [ih, h2, hmul, hmul']
  have hle : n ≤ 8 * (n / 8 + 1) := by omega
  have h8 : n ^ 8 ≤ (8 * (n / 8 + 1)) ^ 8 := Nat.pow_le_pow_left hle 8
  exact (Nat.mul_le_mul_left 16 h8).trans (aux (n / 8) (by omega))

private lemma exp_quartic_bounds {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 ≤ Real.exp δ ∧
    Real.exp δ ≤ 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 := by
  have hquad : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
    intro x ⟨hx0, hx1⟩
    have h1m : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    have h1m_pos : (0 : ℝ) < 1 - x := by linarith
    rw [Real.exp_neg] at h1m
    have hinv : Real.exp x ≤ 1 / (1 - x) := by
      have h := (one_div_le_one_div (inv_pos.mpr (Real.exp_pos x)) h1m_pos).mpr h1m
      simpa only [one_div, inv_inv] using h
    have halg : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
      rw [div_le_iff₀ h1m_pos]
      have hmul : (1 + x + 2 * x ^ 2) * (1 - x) = 1 + x ^ 2 * (1 - 2 * x) := by ring
      rw [hmul]; nlinarith only [sq_nonneg x, hx1]
    exact hinv.trans halg
  have hlo2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => Real.exp z - (1 + z + z ^ 2 / 2))
      (g := fun z => Real.exp z - (1 + z)) (by norm_num) (fun z _ => ?_) (fun z _ => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2) (1 + z) z :=
        (((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp z).sub hpoly
    · linarith only [Real.add_one_le_exp z]
  have hhi3 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => 1 + z + z ^ 2 / 2 + z ^ 3 - Real.exp z)
      (g := fun z => 1 + z + 3 * z ^ 2 - Real.exp z) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3) (1 + z + 3 * z ^ 2) z :=
        ((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          (hasDerivAt_pow 3 z)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp z)
    · linarith only [hquad z hz, sq_nonneg z]
  constructor
  · apply sub_nonneg.mp
    refine nonneg_on_half (f := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))
      (g := fun x => Real.exp x - (1 + x + x ^ 2 / 2)) (by norm_num) (fun x _ => ?_) (fun x hx => ?_) h0 h1
    · have hpoly : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2 + z ^ 3 / 6) (1 + x + x ^ 2 / 2) x :=
        ((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp x).sub hpoly
    · linarith only [hlo2 x hx]
  · apply sub_nonneg.mp
    refine nonneg_on_half (f := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 - Real.exp x)
      (g := fun x => 1 + x + x ^ 2 / 2 + 4 * x ^ 3 - Real.exp x) (by norm_num) (fun x _ => ?_) (fun x hx => ?_) h0 h1
    · have hpoly : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4)
          (1 + x + x ^ 2 / 2 + 4 * x ^ 3) x :=
        (((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 6)).add (hasDerivAt_pow 4 x)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp x)
    · have h3 : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
      linarith only [hhi3 x hx, h3]

private lemma arctan_abs_le (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have up : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := fun u hu => by
    simpa only [Real.tan_arctan] using
      Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two u)
  rcases le_or_gt 0 t with h | h
  · simpa [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using up t h
  · simpa [abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using
      up (-t) (neg_nonneg.mpr h.le)

private lemma septic_poly_alg {u : ℝ} (hu_pos : 0 < u) :
    let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6)
    u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) =
      (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5)) +
      (4307 / (193536 * u ^ 7) - 230875 / (37158912 * u ^ 9) +
        4767709 / (2080899072 * u ^ 11) + 17124155 / (12485394432 * u ^ 13) -
        10830475 / (24970788864 * u ^ 15) + 430368875 / (3146319396864 * u ^ 17)) := by
  intro δ₀
  set v : ℝ := u⁻¹
  have hvu : u * v = 1 := mul_inv_cancel₀ hu_pos.ne'
  have hdivc (a b : ℝ) (m : ℕ) : a / (b * u ^ m) = (a / b) * v ^ m := by
    rw [div_mul_eq_div_div, div_eq_mul_inv, inv_pow]
  have hdiv1 (a b : ℝ) : a / (b * u) = (a / b) * v := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hδv : δ₀ = (5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6 := by
    dsimp only [δ₀]; rw [hdivc, hdivc, hdivc]
  rw [hδv, hdiv1, hdivc, hdivc, hdivc, hdivc, hdivc, hdivc, hdivc, hdivc]
  have hpoly : (1 : ℝ) + ((5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6) +
      ((5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6) ^ 2 / 2 +
      ((5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6) ^ 3 / 6 =
      1 + (5 / 24 : ℝ) * v ^ 2 - (89 / 1152 : ℝ) * v ^ 4 + (43265 / 580608 : ℝ) * v ^ 6 +
      ((4307 / 193536 : ℝ) * v ^ 8 - (230875 / 37158912 : ℝ) * v ^ 10 +
        (4767709 / 2080899072 : ℝ) * v ^ 12 + (17124155 / 12485394432 : ℝ) * v ^ 14 -
        (10830475 / 24970788864 : ℝ) * v ^ 16 + (430368875 / 3146319396864 : ℝ) * v ^ 18) := by
    ring
  rw [hpoly]
  linear_combination
    ((5 / 24 : ℝ) * v - (89 / 1152 : ℝ) * v ^ 3 + (43265 / 580608 : ℝ) * v ^ 5 +
      (4307 / 193536 : ℝ) * v ^ 7 - (230875 / 37158912 : ℝ) * v ^ 9 +
      (4767709 / 2080899072 : ℝ) * v ^ 11 + (17124155 / 12485394432 : ℝ) * v ^ 13 -
      (10830475 / 24970788864 : ℝ) * v ^ 15 + (430368875 / 3146319396864 : ℝ) * v ^ 17) * hvu

private lemma septic_R_bound {n u : ℝ} (hn_pos : 0 < n) (hu_ge : n ≤ u) (hu2_big : 1000 ≤ u ^ 2) :
    let R : ℝ :=
      4307 / (193536 * u ^ 7) - 230875 / (37158912 * u ^ 9) +
        4767709 / (2080899072 * u ^ 11) + 17124155 / (12485394432 * u ^ 13) -
        10830475 / (24970788864 * u ^ 15) + 430368875 / (3146319396864 * u ^ 17)
    0 ≤ R ∧ R ≤ 1 / (20 * n ^ 7) := by
  intro R
  have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu_ge
  have hu7 : n ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ hn_pos.le hu_ge 7
  have hu7p : (0 : ℝ) < u ^ 7 := by positivity
  have h9le : 230875 / (37158912 * u ^ 9) ≤ 4307 / (193536 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h9 : u ^ 9 = u ^ 7 * u ^ 2 := by ring
    nlinarith only [hu2_big, h9, hu7p]
  have h15le : 10830475 / (24970788864 * u ^ 15) ≤ 17124155 / (12485394432 * u ^ 13) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h15 : u ^ 15 = u ^ 13 * u ^ 2 := by ring
    nlinarith only [hu2_big, h15, pow_pos hu_pos 13]
  have h7le : 4307 / (193536 * u ^ 7) ≤ 1 / (40 * n ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hu7, pow_pos hn_pos 7]
  have h11le : 4767709 / (2080899072 * u ^ 11) ≤ 1 / (160 * n ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h11 : u ^ 11 = u ^ 7 * u ^ 2 * u ^ 2 := by ring
    have hu4 : (1000 : ℝ) ≤ u ^ 2 * u ^ 2 := by nlinarith only [hu2_big]
    nlinarith only [hu7, hu4, h11, pow_pos hn_pos 7]
  have h13le : 17124155 / (12485394432 * u ^ 13) ≤ 1 / (160 * n ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h13 : u ^ 13 = u ^ 7 * u ^ 2 * u ^ 2 * u ^ 2 := by ring
    have hu6 : (1000 : ℝ) ≤ u ^ 2 * u ^ 2 * u ^ 2 := by nlinarith only [hu2_big]
    nlinarith only [hu7, hu6, h13, pow_pos hn_pos 7]
  have h17le : 430368875 / (3146319396864 * u ^ 17) ≤ 1 / (160 * n ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h17 : u ^ 17 = u ^ 7 * (u ^ 2) ^ 5 := by ring
    have hu10 : (1000 : ℝ) ≤ (u ^ 2) ^ 5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hu2_big 5
      linarith only [h, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 5 by norm_num]
    nlinarith only [hu7, hu10, h17, pow_pos hn_pos 7]
  have hsum : 1 / (40 * n ^ 7) + 1 / (160 * n ^ 7) +
      1 / (160 * n ^ 7) + 1 / (160 * n ^ 7) ≤ 1 / (20 * n ^ 7) := by
    have hinv : (0 : ℝ) < 1 / n ^ 7 := by positivity
    have hl : 1 / (40 * n ^ 7) + 1 / (160 * n ^ 7) + 1 / (160 * n ^ 7) + 1 / (160 * n ^ 7) =
        (7 / 160 : ℝ) * (1 / n ^ 7) := by ring
    have hr : 1 / (20 * n ^ 7) = (1 / 20 : ℝ) * (1 / n ^ 7) := by ring
    rw [hl, hr]
    nlinarith only [hinv]
  constructor
  · dsimp only [R]
    have hp1 : (0 : ℝ) ≤ 4767709 / (2080899072 * u ^ 11) := by positivity
    have hp2 : (0 : ℝ) ≤ 430368875 / (3146319396864 * u ^ 17) := by positivity
    linarith only [h9le, h15le, hp1, hp2]
  · dsimp only [R]
    have hn1 : (0 : ℝ) ≤ 230875 / (37158912 * u ^ 9) := by positivity
    have hn2 : (0 : ℝ) ≤ 10830475 / (24970788864 * u ^ 15) := by positivity
    linarith only [h7le, h11le, h13le, h17le, hsum, hn1, hn2]

private lemma septic_exp_combine {n u t δ δ₀ : ℝ}
    (hn_pos : 0 < n) (hu_pos : 0 < u) (hu_ge : n ≤ u) (hu_lt : u < 2 * n)
    (hn2_big : 1000 ≤ n ^ 2) (hn4_big : 1000 ≤ n ^ 4) (hu2_big : 1000 ≤ u ^ 2)
    (hδ0_pos : 1 / (5 * u ^ 2) ≤ δ₀) (hδ0_le : δ₀ ≤ 5 / (24 * u ^ 2))
    (hδ_pos : 0 ≤ δ) (hδ_le_q : δ ≤ 1 / (4 * n ^ 2)) (hδ_le_half : δ ≤ 1 / 2)
    (hδ_lo : δ₀ - 5 / (16 * n ^ 8) ≤ δ) (hδ_hi : δ ≤ δ₀ + 1 / (16 * n ^ 8))
    (ht_eq : t = u * Real.exp δ)
    (halg : u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) =
      (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5)) +
      (4307 / (193536 * u ^ 7) - 230875 / (37158912 * u ^ 9) +
        4767709 / (2080899072 * u ^ 11) + 17124155 / (12485394432 * u ^ 13) -
        10830475 / (24970788864 * u ^ 15) + 430368875 / (3146319396864 * u ^ 17))) :
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5))| < 1 / n ^ 7 := by
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_quartic_bounds hδ_pos hδ_le_half
  have hδ0_nn : 0 ≤ δ₀ := le_trans (by positivity) hδ0_pos
  have hδ0_le_q : δ₀ ≤ 1 / (4 * n ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 1 / (4 * n ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : n ^ 2 ≤ u ^ 2 := by nlinarith only [hu_ge, hn_pos]
      nlinarith only [hsq]
    exact hδ0_le.trans h1
  have hδ_diff_abs : |δ - δ₀| ≤ 5 / (16 * n ^ 8) := by
    rw [abs_le]
    constructor
    · linarith only [hδ_lo]
    · have : 1 / (16 * n ^ 8) ≤ 5 / (16 * n ^ 8) := by
        have : (0 : ℝ) < n ^ 8 := by positivity
        field_simp; linarith
      linarith only [hδ_hi, this]
  have hsq_diff : |δ ^ 2 / 2 - δ₀ ^ 2 / 2| ≤ 1 / (16 * n ^ 8) := by
    have hfac : δ ^ 2 / 2 - δ₀ ^ 2 / 2 = (δ - δ₀) * ((δ + δ₀) / 2) := by ring
    rw [hfac, abs_mul]
    have hsum_nn : 0 ≤ (δ + δ₀) / 2 := by linarith only [hδ_pos, hδ0_nn]
    have hsum_le : |(δ + δ₀) / 2| ≤ 1 / (4 * n ^ 2) := by
      rw [abs_of_nonneg hsum_nn]; linarith only [hδ_le_q, hδ0_le_q]
    have hmul := mul_le_mul hδ_diff_abs hsum_le (abs_nonneg _) (by positivity)
    have hbound : 5 / (16 * n ^ 8) * (1 / (4 * n ^ 2)) ≤ 1 / (16 * n ^ 8) := by
      have h1 : 5 / (16 * n ^ 8) * (1 / (4 * n ^ 2)) = 5 / (64 * n ^ 10) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : n ^ 10 = n ^ 8 * n ^ 2 := by ring
      nlinarith only [hn2_big, h10, pow_pos hn_pos 8]
    exact hmul.trans hbound
  have hcube_diff : |δ ^ 3 / 6 - δ₀ ^ 3 / 6| ≤ 1 / (32 * n ^ 8) := by
    have hfac : δ ^ 3 / 6 - δ₀ ^ 3 / 6 = (δ - δ₀) * ((δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6) := by ring
    rw [hfac, abs_mul]
    have hq_nn : 0 ≤ (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 := by nlinarith only [hδ_pos, hδ0_nn]
    have hq_le : |(δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6| ≤ 1 / (16 * n ^ 4) := by
      rw [abs_of_nonneg hq_nn]
      have h1 : δ ^ 2 ≤ 1 / (16 * n ^ 4) := by
        have := pow_le_pow_left₀ hδ_pos hδ_le_q 2
        have heq : (1 / (4 * n ^ 2)) ^ 2 = 1 / (16 * n ^ 4) := by ring
        linarith only [this, heq]
      have h2 : δ₀ ^ 2 ≤ 1 / (16 * n ^ 4) := by
        have := pow_le_pow_left₀ hδ0_nn hδ0_le_q 2
        have heq : (1 / (4 * n ^ 2)) ^ 2 = 1 / (16 * n ^ 4) := by ring
        linarith only [this, heq]
      have h3 : δ * δ₀ ≤ 1 / (16 * n ^ 4) := by
        have := mul_le_mul hδ_le_q hδ0_le_q hδ0_nn (by positivity)
        have heq : 1 / (4 * n ^ 2) * (1 / (4 * n ^ 2)) = 1 / (16 * n ^ 4) := by ring
        linarith only [this, heq]
      have h16_nn : (0 : ℝ) ≤ 1 / (16 * n ^ 4) := by positivity
      linarith only [h1, h2, h3, h16_nn]
    have hmul := mul_le_mul hδ_diff_abs hq_le (abs_nonneg _) (by positivity)
    have hbound : 5 / (16 * n ^ 8) * (1 / (16 * n ^ 4)) ≤ 1 / (32 * n ^ 8) := by
      have h1 : 5 / (16 * n ^ 8) * (1 / (16 * n ^ 4)) = 5 / (256 * n ^ 12) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have h12 : n ^ 12 = n ^ 8 * n ^ 4 := by ring
      nlinarith only [hn4_big, h12, pow_pos hn_pos 8]
    exact hmul.trans hbound
  have hδ_pow4 : δ ^ 4 ≤ 1 / (256 * n ^ 8) := by
    have h := pow_le_pow_left₀ hδ_pos hδ_le_q 4
    have heq : (1 / (4 * n ^ 2)) ^ 4 = 1 / (256 * n ^ 8) := by ring
    linarith only [h, heq]
  have hR_bound := septic_R_bound hn_pos hu_ge hu2_big
  dsimp only at hR_bound
  obtain ⟨hsq_lo, hsq_hi⟩ := abs_le.mp hsq_diff
  obtain ⟨hcu_lo, hcu_hi⟩ := abs_le.mp hcube_diff
  have hu_mul_lo : -(13 / (16 * n ^ 7)) <
      u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) := by
    have hcomb : -(13 / (32 * n ^ 8)) ≤
        (δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6) := by
      have : 5 / (16 * n ^ 8) + 1 / (16 * n ^ 8) + 1 / (32 * n ^ 8) =
          13 / (32 * n ^ 8) := by ring
      linarith only [hδ_lo, hsq_lo, hcu_lo, this]
    have h1 := mul_le_mul_of_nonneg_left hcomb hu_pos.le
    have h2 : u * (13 / (32 * n ^ 8)) < 13 / (16 * n ^ 7) := by
      have hmul := mul_lt_mul_of_pos_right hu_lt (show (0 : ℝ) < 13 / (32 * n ^ 8) by positivity)
      have heq : 2 * n * (13 / (32 * n ^ 8)) = 13 / (16 * n ^ 7) := by
        field_simp [hn_pos.ne']; ring
      linarith only [hmul, heq]
    linarith only [h1, h2]
  have hu_mul_hi : u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6) + δ ^ 4) <
      1 / (2 * n ^ 7) := by
    have hcomb : (δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6) + δ ^ 4 ≤
        1 / (4 * n ^ 8) := by
      have : 1 / (16 * n ^ 8) + 1 / (16 * n ^ 8) + 1 / (32 * n ^ 8) +
          1 / (256 * n ^ 8) ≤ 1 / (4 * n ^ 8) := by
        have : (0 : ℝ) < n ^ 8 := by positivity
        field_simp; linarith
      linarith only [hδ_hi, hsq_hi, hcu_hi, hδ_pow4, this]
    have h1 := mul_le_mul_of_nonneg_left hcomb hu_pos.le
    have h2 : u * (1 / (4 * n ^ 8)) < 1 / (2 * n ^ 7) := by
      have hmul := mul_lt_mul_of_pos_right hu_lt (show (0 : ℝ) < 1 / (4 * n ^ 8) by positivity)
      have heq : 2 * n * (1 / (4 * n ^ 8)) = 1 / (2 * n ^ 7) := by
        field_simp [hn_pos.ne']; ring
      linarith only [hmul, heq]
    linarith only [h1, h2]
  have hlower : u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) - 1 / n ^ 7 < t := by
    have h1 : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6) ≤ t := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_lo hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) +
        u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) := by ring
    have hsum : 13 / (16 * n ^ 7) < 1 / n ^ 7 := by
      have : (0 : ℝ) < n ^ 7 := by positivity
      field_simp; linarith
    linarith only [h1, hsplit, halg, hu_mul_lo, hR_bound.1, hsum]
  have hupper : t < u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) + 1 / n ^ 7 := by
    have h1 : t ≤ u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4) := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_hi hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) +
        u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6) + δ ^ 4) := by ring
    have hsum : 1 / (2 * n ^ 7) + 1 / (20 * n ^ 7) < 1 / n ^ 7 := by
      have : (0 : ℝ) < n ^ 7 := by positivity
      field_simp; linarith
    linarith only [h1, hsplit, halg, hu_mul_hi, hR_bound.2, hsum]
  rw [abs_lt]
  constructor <;> linarith only [hlower, hupper]

/-- Septic-precision phase pinning above 2^512:
|t - (u + 5/(24*u) - 89/(1152*u^3) + 43265/(580608*u^5))| < 1 / n^7 where u = n + 1/2. -/
theorem phase_septic_pin {k : ℕ} {m : ℤ} :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 512 ≤ n →
    2 ^ (n / 8) ≤ m.natAbs →
    angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 := by
  intro d c t n hn512 hmb hang_eq
  set u : ℝ := (n : ℝ) + 1 / 2
  have hn_1000_nat : 1000 ≤ n :=
    ((by decide : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 10 ≤ 512))).trans hn512
  have hn_1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1000_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_1000]
  have hu_pos : (0 : ℝ) < u := by dsimp only [u]; positivity
  have hu_ge : (n : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_lt : u < 2 * (n : ℝ) := by dsimp only [u]; linarith only [hn_1000]
  have hm8 : 16 * n ^ 8 ≤ m.natAbs := (exp_ge_sixteen_pow8 hn512).trans hmb
  have hmR : 16 * (n : ℝ) ^ 8 ≤ |(m : ℝ)| := by
    have h1 : (16 * (n : ℤ) ^ 8) ≤ |m| := by rw [← Int.natCast_natAbs]; exact_mod_cast hm8
    exact_mod_cast h1
  have hangle : |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| := by
    rw [hang_eq]
    simpa only [abs_div, abs_one] using arctan_abs_le (1 / (m : ℝ))
  have hdist : |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / (16 * (n : ℝ) ^ 8) :=
    hangle.trans (one_div_le_one_div_of_le (by positivity) hmR)
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
  obtain ⟨hT_lo, hT_hi⟩ := phaseConst_eighth_order_bounds n (by omega)
  dsimp only at hT_lo hT_hi
  let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6)
  let δ : ℝ := (k : ℝ) * (Real.pi / 2) - c - Real.log u
  have hδ_lo : δ₀ - 5 / (16 * (n : ℝ) ^ 8) ≤ δ := by
    dsimp only [δ, δ₀, u]
    have hcomb : 1 / (4 * (n : ℝ) ^ 8) + 1 / (16 * (n : ℝ) ^ 8) = 5 / (16 * (n : ℝ) ^ 8) := by ring
    linarith only [hT_lo, hd_hi, hcomb]
  have hδ_hi : δ ≤ δ₀ + 1 / (16 * (n : ℝ) ^ 8) := by
    dsimp only [δ, δ₀, u]
    linarith only [hT_hi, hd_lo]
  have hu2_big : (1000 : ℝ) ≤ u ^ 2 := by nlinarith only [hn_1000, hu_ge]
  have hn2_big : (1000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_1000]
  have hn4_big : (1000 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    nlinarith only [hn2_big, h4]
  have hn6_big : (1000 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have h6 : (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
    nlinarith only [hn2_big, hn4_big, h6]
  have hδ0_pos : 1 / (5 * u ^ 2) ≤ δ₀ := by
    dsimp only [δ₀]
    have h6nn : (0 : ℝ) ≤ 755 / (8064 * u ^ 6) := by positivity
    have h1 : 1 / (5 * u ^ 2) ≤ 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have he : (1 / (5 * u ^ 2) + 19 / (192 * u ^ 4)) * (24 * u ^ 2) = 24 / 5 + 19 / (8 * u ^ 2) := by
        field_simp [hu_pos.ne']; ring
      rw [he]
      have h2 : 19 / (8 * u ^ 2) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hu2_big]
      linarith only [h2]
    linarith only [h1, h6nn]
  have hδ0_le : δ₀ ≤ 5 / (24 * u ^ 2) := by
    dsimp only [δ₀]
    have hsub : 755 / (8064 * u ^ 6) ≤ 19 / (192 * u ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : u ^ 6 = u ^ 4 * u ^ 2 := by ring
      nlinarith only [hu2_big, h6, pow_pos hu_pos 4]
    linarith only [hsub]
  have hδ_pos : 0 ≤ δ := by
    have h1 : 5 / (16 * (n : ℝ) ^ 8) ≤ 1 / (5 * u ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hu2 : u ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hu_lt, hu_pos]
      have h8 : (n : ℝ) ^ 8 = (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by ring
      nlinarith only [hu2, hn6_big, h8, sq_nonneg (n : ℝ)]
    linarith only [hδ_lo, hδ0_pos, h1]
  have hδ_le_q : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : 1 / (16 * (n : ℝ) ^ 8) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : (n : ℝ) ^ 8 = (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by ring
      nlinarith only [hn6_big, h8, sq_nonneg (n : ℝ)]
    have hsum : 5 / (24 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 2) = 1 / (4 * (n : ℝ) ^ 2) := by ring
    linarith only [hδ_hi, hδ0_le, h1, h2, hsum]
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hn2_big]
    linarith only [hδ_le_q, h1]
  have ht_eq : t = u * Real.exp δ := by
    dsimp only [t, δ]
    rw [Real.exp_sub ((k : ℝ) * (Real.pi / 2) - c), Real.exp_log hu_pos,
      mul_div_cancel₀ _ hu_pos.ne']
  exact septic_exp_combine hn_pos hu_pos hu_ge hu_lt hn2_big hn4_big hu2_big
    hδ0_pos hδ0_le hδ_pos hδ_le_q hδ_le_half hδ_lo hδ_hi ht_eq (septic_poly_alg hu_pos)

end ArctanR2H2Tail1024

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Arxiv.«2607.05739» Finset

/-- Finite exclusion of all half-periods 227 <= k <= 452 (covering all unsigned 1024-bit
integers 2^512 <= n < 2^1024). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 227 ≤ k → k ≤ 452 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 512 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 →
    False

/-- Sharpened tail above 2^1024 (k >= 453), carrying septic-precision phase pinning,
2n-smoothness and split-prime restriction of A n, large-prime quotient congruences,
exact 2-adic valuation of 1 + m^2, exact odd prime-power divisibility criterion for A n,
and all prior invariants. -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 453 ≤ k →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 1024 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    (A n).natAbs.factorization 2 = (n + 1) / 4 →
    (∀ p : ℕ, p.Prime → p ∣ (A n).natAbs → p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n)) →
    ∀ m : ℤ, 2 ^ (n / 8) ≤ m.natAbs →
      angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ)) →
      ((kernel n : ℤ) ∣ (1 + m ^ 2)) →
      (1 + m.natAbs ^ 2).factorization 2 = ((n + 1) / 2) % 2 →
      (∀ j ∈ Icc 1 n, ∀ p : ℕ, p.Prime → n + j < p → p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m - (j : ℤ)) →
      (∀ (p e : ℕ) (u : ℤ), p.Prime → p ≠ 2 → (p : ℤ) ^ e ∣ 1 + u ^ 2 →
        ((p : ℤ) ^ e ∣ A n ↔
          ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)))) ∧
          ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)))))) →
      (∀ r : ℕ, 1 ≤ r →
        let q := 2 ^ r
        let rem := n % (2 * q)
        let s := (rem + 1) / 4
        (((A rem / (2 : ℤ) ^ s : ℤ) : ZMod q) * (m : ZMod q) =
          ((B rem / (2 : ℤ) ^ s : ℤ) : ZMod q))) →
      (∀ q : ℕ, 0 < q → (∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) →
        (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q)) →
      (∀ (p e d : ℕ) (u : ℤ), p.Prime → 0 < d → (p : ℤ) ^ (e + d) ∣ 1 + u ^ 2 →
        (p : ℤ) ^ (e + d) ∣ (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ))) →
        (¬ (p : ℤ) ^ (e + 1) ∣ (∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)))) → (p : ℤ) ^ d ∣ m - u) →
      B n ≠ A n * m

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk227
  dsimp only
  intro hn512 hodd hquintic hinert hval2A m hmb hang_eq hker hpow2 hinert_q hcert hm
  by_cases hle : k ≤ 452
  · exact h1 k hk227 hle hn512 hodd hquintic
  · have hk453 : 453 ≤ k := by omega
    have hn1024 : 2 ^ 1024 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
        ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
          (1 / ((r : ℝ) + 1))))⌋₊ := ArctanR2H2Tail1024.n_ge_two_pow_1024 hk453
    have hseptic := ArctanR2H2Tail1024.phase_septic_pin hn512 hmb hang_eq
    have hval2m := ArctanR2H2Tail1024.val_two_one_add_sq hm
    exact h2 k hk453 hn1024 hodd hseptic hinert hval2A
      (fun _ hp hd => ArctanR2H2Tail1024.A_smooth_split hm hp hd)
      m hmb hang_eq hker hval2m
      (fun _ hj _ hp hbig hd => ArctanR2H2Tail1024.large_prime_quotient_congr hm hj hp hbig hd)
      (fun _ _ _ hp hodd hroot => ArctanR2H2Tail1024.odd_prime_pow_dvd_A_iff hm hp hodd hroot)
      hpow2 hinert_q hcert hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1
