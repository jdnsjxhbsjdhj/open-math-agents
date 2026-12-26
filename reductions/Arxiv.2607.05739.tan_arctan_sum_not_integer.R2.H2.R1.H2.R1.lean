import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Cubic-precision phase pinning, 2-adic mod-4 law, and all-inert-modulus congruences for R2.H2.R1.H2.

Beyond 2^128 (k >= 57), any surviving integral tangent quotient satisfies three sharper invariants:
1. All-inert-modulus congruences: for every positive integer q whose prime divisors are all 3 mod 4
   (including all inert prime powers p^e and their products), the pairing k <-> q - k forces B q = 0 mod q
   and A q to be a unit mod q, hence (A (n % q) : ZMod q) * m = B (n % q) in ZMod q.
2. 2-adic mod-4 law: every 4-step block multiplies gaussProd by 2 * W where W = -1 mod 4 in Z[i],
   forcing (m : ZMod 4) = ((n + 1) / 2) % 2 (ruling out m = 2, 3 mod 4 completely).
3. Cubic-precision phase pinning: matching k uniquely to the half-period from angle_near_grid_odd
   gives |angleSum n - k * pi / 2| <= 1 / |m| and |t - (n + 1/2 + 5/(24*(n + 1/2)))| < 1 / n^3.

This splits R2.H2.R1.H2 cleanly at the unsigned 256-bit boundary (k = 113 vs k = 114):
- H1: finite exclusion of half-periods 57 <= k <= 113 (covering 2^128 <= n < 2^256).
- H2: sharpened tail above 2^256 (k >= 114) carrying cubic phase pinning, exact angle-grid proximity,
  the 2-adic mod-4 law, all-inert-modulus quotient congruences, and all signed prime-power tests.
-/

namespace ArctanR2H2Tail256

open Arxiv.«2607.05739» Finset
open scoped QuadraticAlgebra

-- Section 1: All-inert-modulus quotient congruences

private lemma coord_succ (n : ℕ) :
    A (n + 1) = A n - B n * ((n : ℤ) + 1) ∧ B (n + 1) = A n * ((n : ℤ) + 1) + B n := by
  have h : gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) :=
    Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) _
  constructor <;> simp [A, B, h, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private lemma coord_mod_succ (q n : ℕ) :
    (A (n + 1) : ZMod q) = (A n : ZMod q) - (B n : ZMod q) * ((n : ZMod q) + 1) ∧
    (B (n + 1) : ZMod q) = (A n : ZMod q) * ((n : ZMod q) + 1) + (B n : ZMod q) := by
  obtain ⟨ha, hb⟩ := coord_succ n
  simp [ha, hb]

private lemma shift_mod {q : ℕ} (hb : (B q : ZMod q) = 0) (n : ℕ) :
    (A (q + n) : ZMod q) = (A q : ZMod q) * (A n : ZMod q) ∧
    (B (q + n) : ZMod q) = (A q : ZMod q) * (B n : ZMod q) := by
  induction n with
  | zero =>
    have hA : A 0 = 1 := by decide
    have hB : B 0 = 0 := by decide
    simp [hb, hA, hB]
  | succ n ih =>
    obtain ⟨aa, bb⟩ := coord_mod_succ q (q + n)
    obtain ⟨a, b⟩ := coord_mod_succ q n
    rw [Nat.add_succ, aa, bb, a, b, ih.1, ih.2]
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
    constructor <;> ring

private lemma coordinates_mod {q : ℕ} (hb : (B q : ZMod q) = 0) (n : ℕ) :
    (A n : ZMod q) = (A q : ZMod q) ^ (n / q) * (A (n % q) : ZMod q) ∧
    (B n : ZMod q) = (A q : ZMod q) ^ (n / q) * (B (n % q) : ZMod q) := by
  have blocks (r k : ℕ) :
      (A (q * k + r) : ZMod q) = (A q : ZMod q) ^ k * (A r : ZMod q) ∧
      (B (q * k + r) : ZMod q) = (A q : ZMod q) ^ k * (B r : ZMod q) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := shift_mod hb (q * k + r)
      rw [show q * (k + 1) + r = q + (q * k + r) by ring, h.1, h.2, ih.1, ih.2, pow_succ]
      constructor <;> ring
  simpa only [Nat.div_add_mod] using blocks (n % q) (n / q)

private lemma odd_block_mod {q : ℕ} (hodd : q % 2 = 1) :
    (A q : ZMod q) = ((∏ k ∈ Icc 1 (q / 2), (k ^ 2 + 1) : ℕ) : ZMod q) ∧
    (B q : ZMod q) = 0 := by
  let h := q / 2
  have hq : q = 2 * h + 1 := by omega
  let φ : GaussianInt →+* QuadraticAlgebra (ZMod q) (-1) 0 := {
    toFun := fun z => ⟨(z.re : ZMod q), (z.im : ZMod q)⟩
    map_zero' := by ext <;> simp
    map_one' := by ext <;> simp
    map_add' := by intro z w; ext <;> simp
    map_mul' := by intro z w; ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] }
  let f : ℕ → QuadraticAlgebra (ZMod q) (-1) 0 := fun k => ⟨1, (k : ZMod q)⟩
  have hφ (k : ℕ) : φ (⟨1, (k : ℤ)⟩ : GaussianInt) = f k := by
    ext <;> simp [φ, f]
  have htop : φ (gaussProd q) = (∏ k ∈ Icc 1 (2 * h), f k) * f q := by
    rw [gaussProd, map_prod]
    have hsplit : Icc 1 q = insert q (Icc 1 (2 * h)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, prod_insert (by simp only [mem_Icc]; omega), mul_comm]
    congr 1
    · exact prod_congr rfl fun k _ => hφ k
    · exact hφ q
  have hfq : f q = 1 := by
    ext <;> simp [f]
  have h2h : (∏ k ∈ Icc 1 (2 * h), f k) =
      (∏ k ∈ Icc 1 h, f k) * (∏ k ∈ Icc (h + 1) (2 * h), f k) := by
    have hunion : Icc 1 (2 * h) = Icc 1 h ∪ Icc (h + 1) (2 * h) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 h) (Icc (h + 1) (2 * h)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_Icc] at hx1 hx2; omega
    rw [hunion, prod_union hdisj]
  have hrev : (∏ k ∈ Icc (h + 1) (2 * h), f k) = ∏ k ∈ Icc 1 h, f (q - k) := by
    refine Finset.prod_bij (fun k _ => q - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
    · intro k hk
      refine ⟨q - k, ?_, ?_⟩
      · simp only [mem_Icc] at hk ⊢; omega
      · simp only [mem_Icc] at hk; omega
    · intro k hk
      have hle : k ≤ q := by simp only [mem_Icc] at hk; omega
      congr 1
      omega
  have hpair (k : ℕ) (hk : k ∈ Icc 1 h) :
      f k * f (q - k) = ⟨((k ^ 2 + 1 : ℕ) : ZMod q), 0⟩ := by
    have hle : k ≤ q := by simp only [mem_Icc] at hk; omega
    have hsub : ((q - k : ℕ) : ZMod q) = -(k : ZMod q) := by
      rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    ext
    · simp only [f, QuadraticAlgebra.re_mul, hsub]
      push_cast
      ring
    · simp only [f, QuadraticAlgebra.im_mul, hsub]
      ring
  have hprod_re : ∀ s : Finset ℕ,
      (∏ k ∈ s, (⟨((k ^ 2 + 1 : ℕ) : ZMod q), 0⟩ : QuadraticAlgebra (ZMod q) (-1) 0)) =
        ⟨((∏ k ∈ s, (k ^ 2 + 1) : ℕ) : ZMod q), 0⟩ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => ext <;> simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, ih]
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  have hblock : φ (gaussProd q) = ⟨((∏ k ∈ Icc 1 h, (k ^ 2 + 1) : ℕ) : ZMod q), 0⟩ := by
    rw [htop, hfq, mul_one, h2h, hrev, ← prod_mul_distrib]
    calc
      (∏ k ∈ Icc 1 h, f k * f (q - k))
          = ∏ k ∈ Icc 1 h, (⟨((k ^ 2 + 1 : ℕ) : ZMod q), 0⟩ : QuadraticAlgebra (ZMod q) (-1) 0) :=
        prod_congr rfl fun k hk => hpair k hk
      _ = _ := hprod_re (Icc 1 h)
  exact ⟨congrArg QuadraticAlgebra.re hblock, congrArg QuadraticAlgebra.im hblock⟩

private lemma inert_unit_A {q : ℕ} (hq : 0 < q)
    (hinert : ∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) :
    IsUnit (A q : ZMod q) ∧ (B q : ZMod q) = 0 := by
  have hodd : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have h3 := hinert 2 Nat.prime_two h2
    omega
  obtain ⟨hAq, hBq⟩ := odd_block_mod hodd
  refine ⟨?_, hBq⟩
  rw [hAq]
  let P : ℕ := ∏ k ∈ Icc 1 (q / 2), (k ^ 2 + 1)
  have hcop : Nat.Coprime P q := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpP : p ∣ P := hpdvd.trans (Nat.gcd_dvd_left P q)
    have hpq : p ∣ q := hpdvd.trans (Nat.gcd_dvd_right P q)
    have hmod : p % 4 = 3 := hinert p hp hpq
    have hpos : 0 < P := Finset.prod_pos fun _ _ => by positivity
    have hval := (hp.dvd_iff_one_le_factorization hpos.ne').mp hpP
    have hzero : P.factorization p = 0 := ArctanGlobal.inert_order_zero (q / 2) hp hmod
    omega
  have : NeZero q := ⟨hq.ne'⟩
  exact (ZMod.isUnit_iff_coprime P q).mpr hcop

/-- For every modulus q whose prime divisors are all 3 mod 4, any integral tangent quotient
satisfies (A (n % q) : ZMod q) * m = B (n % q) in ZMod q. -/
theorem inert_mod_quotient {n q : ℕ} {m : ℤ} (hq : 0 < q)
    (hinert : ∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) (hm : B n = A n * m) :
    (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q) := by
  obtain ⟨hu, hBq⟩ := inert_unit_A hq hinert
  obtain ⟨hAn, hBn⟩ := coordinates_mod hBq n
  have hpow : IsUnit ((A q : ZMod q) ^ (n / q)) := hu.pow (n / q)
  have heq : (B n : ZMod q) = (A n : ZMod q) * (m : ZMod q) := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod q)) hm
  rw [hBn, hAn, mul_assoc] at heq
  exact (hpow.mul_right_inj.mp heq).symm

-- Section 2: 2-adic mod-4 quotient congruence

private lemma four_step_block (t : ℕ) :
    let u : ℤ := 32 * (t : ℤ) ^ 4 + 80 * (t : ℤ) ^ 3 + 58 * (t : ℤ) ^ 2 + 10 * (t : ℤ) - 1
    let v : ℤ := -(32 * (t : ℤ) ^ 3 + 60 * (t : ℤ) ^ 2 + 33 * (t : ℤ) + 5)
    gaussProd (4 * t + 4) = gaussProd (4 * t) * (2 : GaussianInt) * ⟨-1 + 4 * u, 4 * v⟩ := by
  have h4 : gaussProd (4 * t + 4) =
      gaussProd (4 * t) * (⟨1, ((4 * t + 1 : ℕ) : ℤ)⟩ : GaussianInt) *
        (⟨1, ((4 * t + 2 : ℕ) : ℤ)⟩ : GaussianInt) *
        (⟨1, ((4 * t + 3 : ℕ) : ℤ)⟩ : GaussianInt) *
        (⟨1, ((4 * t + 4 : ℕ) : ℤ)⟩ : GaussianInt) := by
    have s1 : gaussProd (4 * t + 1) = gaussProd (4 * t) * ⟨1, ((4 * t + 1 : ℕ) : ℤ)⟩ :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 * t + 1) _
    have s2 : gaussProd (4 * t + 2) = gaussProd (4 * t + 1) * ⟨1, ((4 * t + 2 : ℕ) : ℤ)⟩ :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 * t + 2) _
    have s3 : gaussProd (4 * t + 3) = gaussProd (4 * t + 2) * ⟨1, ((4 * t + 3 : ℕ) : ℤ)⟩ :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 * t + 3) _
    have s4 : gaussProd (4 * t + 4) = gaussProd (4 * t + 3) * ⟨1, ((4 * t + 4 : ℕ) : ℤ)⟩ :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 * t + 4) _
    rw [s4, s3, s2, s1]
  rw [h4]
  simp only [mul_assoc]
  congr 1
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private lemma gaussProd_four_mul (q : ℕ) :
    ∃ W : GaussianInt, gaussProd (4 * q) = (2 : GaussianInt) ^ q * W ∧
      (W.re : ZMod 4) = ((-1 : ℤ) ^ q : ZMod 4) ∧ (W.im : ZMod 4) = 0 := by
  induction q with
  | zero =>
    refine ⟨1, by decide, by decide, by decide⟩
  | succ q ih =>
    obtain ⟨W, hW, hre, him⟩ := ih
    let u : ℤ := 32 * (q : ℤ) ^ 4 + 80 * (q : ℤ) ^ 3 + 58 * (q : ℤ) ^ 2 + 10 * (q : ℤ) - 1
    let v : ℤ := -(32 * (q : ℤ) ^ 3 + 60 * (q : ℤ) ^ 2 + 33 * (q : ℤ) + 5)
    let U : GaussianInt := ⟨-1 + 4 * u, 4 * v⟩
    have hstep := four_step_block q
    change gaussProd (4 * q + 4) = gaussProd (4 * q) * (2 : GaussianInt) * U at hstep
    refine ⟨W * U, ?_, ?_, ?_⟩
    · rw [show 4 * (q + 1) = 4 * q + 4 by ring, hstep, hW, pow_succ]
      ring
    · simp only [Zsqrtd.re_mul, U, Int.cast_mul, Int.cast_add, Int.cast_neg,
        Int.cast_one, Int.cast_ofNat]
      have h4 : (4 : ZMod 4) = 0 := by decide
      rw [hre, him, h4]
      rw [pow_succ]
      ring
    · simp only [Zsqrtd.im_mul, U, Int.cast_add, Int.cast_mul, Int.cast_neg,
        Int.cast_one, Int.cast_ofNat]
      have h4 : (4 : ZMod 4) = 0 := by decide
      rw [hre, him, h4]
      ring

private lemma gaussProd_shift_four_mul (q r : ℕ) :
    ∃ W : GaussianInt, gaussProd (4 * q + r) = (2 : GaussianInt) ^ q * W ∧
      (W.re : ZMod 4) = ((-1 : ℤ) ^ q : ZMod 4) * (A r : ZMod 4) ∧
      (W.im : ZMod 4) = ((-1 : ℤ) ^ q : ZMod 4) * (B r : ZMod 4) := by
  induction r with
  | zero =>
    obtain ⟨W, hW, hre, him⟩ := gaussProd_four_mul q
    have hA0 : A 0 = 1 := by decide
    have hB0 : B 0 = 0 := by decide
    refine ⟨W, by simpa using hW, by simp [hre, hA0], by simp [him, hB0]⟩
  | succ r ih =>
    obtain ⟨W, hW, hre, him⟩ := ih
    let z : GaussianInt := ⟨1, ((4 * q + r + 1 : ℕ) : ℤ)⟩
    have hstep : gaussProd (4 * q + (r + 1)) = gaussProd (4 * q + r) * z := by
      rw [show 4 * q + (r + 1) = (4 * q + r) + 1 by omega]
      exact Finset.prod_Icc_succ_top (by omega : 1 ≤ (4 * q + r) + 1) _
    have h4 : (4 : ZMod 4) = 0 := by decide
    have hz_im : (((4 * q + r + 1 : ℕ) : ℤ) : ZMod 4) = ((r : ZMod 4) + 1) := by
      push_cast
      rw [h4]
      ring
    obtain ⟨hAs, hBs⟩ := coord_mod_succ 4 r
    refine ⟨W * z, ?_, ?_, ?_⟩
    · rw [hstep, hW, mul_assoc]
    · simp only [Zsqrtd.re_mul, z, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
      have h4z : (4 : ZMod 4) = 0 := by decide
      rw [hre, him, hAs]
      push_cast
      rw [h4z]
      ring
    · simp only [Zsqrtd.im_mul, z, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast]
      have h4z : (4 : ZMod 4) = 0 := by decide
      rw [hre, him, hBs]
      push_cast
      rw [h4z]
      ring

private lemma pow_two_mul_re_im (q : ℕ) (W : GaussianInt) :
    ((2 : GaussianInt) ^ q * W).re = 2 ^ q * W.re ∧
    ((2 : GaussianInt) ^ q * W).im = 2 ^ q * W.im := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, mul_comm ((2 : GaussianInt) ^ q), mul_assoc]
    have h2 : ∀ z : GaussianInt, ((2 : GaussianInt) * z).re = 2 * z.re ∧
        ((2 : GaussianInt) * z).im = 2 * z.im := by
      intro z
      constructor <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    obtain ⟨hr, hi⟩ := h2 ((2 : GaussianInt) ^ q * W)
    rw [hr, hi, ih.1, ih.2, pow_succ]
    constructor <;> ring

/-- Every integral tangent quotient satisfies the 2-adic mod-4 congruence
m = ((n + 1) / 2) % 2 (mod 4), excluding m = 2, 3 (mod 4) completely. -/
theorem quotient_mod_four {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    (m : ZMod 4) = ((((n + 1) / 2) % 2 : ℕ) : ZMod 4) := by
  let q := n / 4
  let r := n % 4
  have hnr : 4 * q + r = n := Nat.div_add_mod n 4
  have hrlt : r < 4 := Nat.mod_lt n (by decide)
  have hu : IsUnit (((-1 : ℤ) ^ q : ZMod 4)) := by
    have h1 : IsUnit (-1 : ZMod 4) := isUnit_one.neg
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using h1.pow q
  by_cases hr3 : r = 3
  · obtain ⟨W, hW, hre, him⟩ := gaussProd_four_mul q
    -- For r = 3, multiply by (4q+1), (4q+2), (4q+3) = 2 * V where V = -5 mod 4
    let v_re : ℤ := -(24 * (q : ℤ) ^ 2 + 24 * (q : ℤ) + 5)
    let v_im : ℤ := -(32 * (q : ℤ) ^ 3 + 48 * (q : ℤ) ^ 2 + 16 * (q : ℤ))
    let V : GaussianInt := ⟨v_re, v_im⟩
    have h3 : gaussProd (4 * q + 3) = gaussProd (4 * q) * (2 : GaussianInt) * V := by
      have s1 : gaussProd (4 * q + 1) = gaussProd (4 * q) * ⟨1, ((4 * q + 1 : ℕ) : ℤ)⟩ :=
        Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 * q + 1) _
      have s2 : gaussProd (4 * q + 2) = gaussProd (4 * q + 1) * ⟨1, ((4 * q + 2 : ℕ) : ℤ)⟩ :=
        Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 * q + 2) _
      have s3 : gaussProd (4 * q + 3) = gaussProd (4 * q + 2) * ⟨1, ((4 * q + 3 : ℕ) : ℤ)⟩ :=
        Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 * q + 3) _
      rw [s3, s2, s1]
      simp only [mul_assoc]
      congr 1
      ext <;> simp [V, v_re, v_im, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    have hgn : gaussProd n = (2 : GaussianInt) ^ (q + 1) * (W * V) := by
      rw [← hnr, hr3, h3, hW, pow_succ]
      ring
    obtain ⟨hAn, hBn⟩ := pow_two_mul_re_im (q + 1) (W * V)
    rw [← hgn] at hAn hBn
    change A n = 2 ^ (q + 1) * (W * V).re at hAn
    change B n = 2 ^ (q + 1) * (W * V).im at hBn
    have hcancel : (W * V).im = (W * V).re * m := by
      have h2ne : (2 : ℤ) ^ (q + 1) ≠ 0 := by positivity
      have he : (2 : ℤ) ^ (q + 1) * (W * V).im = (2 : ℤ) ^ (q + 1) * ((W * V).re * m) := by
        rw [← hBn, hm, hAn, mul_assoc]
      exact mul_left_cancel₀ h2ne he
    have hmod : ((W * V).im : ZMod 4) = ((W * V).re : ZMod 4) * (m : ZMod 4) := by
      simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod 4)) hcancel
    have hVre : (V.re : ZMod 4) = 3 := by
      simp only [V, v_re]
      push_cast
      rw [show (24 : ZMod 4) = 0 by decide]
      simp only [zero_mul, zero_add]
      decide
    have hVim : (V.im : ZMod 4) = 0 := by
      simp only [V, v_im]
      push_cast
      rw [show (32 : ZMod 4) = 0 by decide, show (48 : ZMod 4) = 0 by decide,
        show (16 : ZMod 4) = 0 by decide]
      ring
    have hWVre : ((W * V).re : ZMod 4) = ((-1 : ℤ) ^ q : ZMod 4) * 3 := by
      simp only [Zsqrtd.re_mul, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_neg,
        Int.cast_one]
      rw [hre, him, hVre, hVim]
      ring
    have hWVim : ((W * V).im : ZMod 4) = 0 := by
      simp only [Zsqrtd.im_mul, Int.cast_add, Int.cast_mul]
      rw [hre, him, hVre, hVim]
      ring
    rw [hWVre, hWVim] at hmod
    have hu3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
    have hm0 : (m : ZMod 4) = 0 := by
      have hprod := hu.mul hu3
      have hzero : (((-1 : ℤ) ^ q : ZMod 4) * 3) * (m : ZMod 4) =
          (((-1 : ℤ) ^ q : ZMod 4) * 3) * 0 := by
        rw [mul_zero, ← hmod]
      exact hprod.mul_right_inj.mp hzero
    have hrhs : ((n + 1) / 2) % 2 = 0 := by omega
    rw [hm0, hrhs, Nat.cast_zero]
  · obtain ⟨W, hW, hre, him⟩ := gaussProd_shift_four_mul q r
    rw [hnr] at hW
    obtain ⟨hAn, hBn⟩ := pow_two_mul_re_im q W
    rw [← hW] at hAn hBn
    change A n = 2 ^ q * W.re at hAn
    change B n = 2 ^ q * W.im at hBn
    have hcancel : W.im = W.re * m := by
      have h2ne : (2 : ℤ) ^ q ≠ 0 := by positivity
      have he : (2 : ℤ) ^ q * W.im = (2 : ℤ) ^ q * (W.re * m) := by
        rw [← hBn, hm, hAn, mul_assoc]
      exact mul_left_cancel₀ h2ne he
    have hmod : (W.im : ZMod 4) = (W.re : ZMod 4) * (m : ZMod 4) := by
      simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod 4)) hcancel
    rw [hre, him, mul_assoc] at hmod
    have hrm : (B r : ZMod 4) = (A r : ZMod 4) * (m : ZMod 4) := hu.mul_right_inj.mp hmod
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr0 | hr1 | hr2
    · rw [hr0] at hrm
      have hA0 : (A 0 : ZMod 4) = 1 := by decide
      have hB0 : (B 0 : ZMod 4) = 0 := by decide
      rw [hA0, hB0, one_mul] at hrm
      have hrhs : ((n + 1) / 2) % 2 = 0 := by omega
      rw [← hrm, hrhs, Nat.cast_zero]
    · rw [hr1] at hrm
      have hA1 : (A 1 : ZMod 4) = 1 := by decide
      have hB1 : (B 1 : ZMod 4) = 1 := by decide
      rw [hA1, hB1, one_mul] at hrm
      have hrhs : ((n + 1) / 2) % 2 = 1 := by omega
      rw [← hrm, hrhs, Nat.cast_one]
    · rw [hr2] at hrm
      have hA2 : (A 2 : ZMod 4) = 3 := by decide
      have hB2 : (B 2 : ZMod 4) = 3 := by decide
      rw [hA2, hB2] at hrm
      have hu3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
      have hm1 : (m : ZMod 4) = 1 := hu3.mul_right_inj.mp (by simpa [mul_one] using hrm.symm)
      have hrhs : ((n + 1) / 2) % 2 = 1 := by omega
      rw [hm1, hrhs, Nat.cast_one]

-- Section 3: Cubic-precision phase pinning and 2^256 threshold

private lemma exp_ge_four_pow4 {n : ℕ} (hn : 2 ^ 128 ≤ n) : 4 * n ^ 4 ≤ 2 ^ (n / 8) := by
  have aux (k : ℕ) (hk : 64 ≤ k) : 4 * (8 * (k + 1)) ^ 4 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      have h2 : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
        have h1 : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith only [hk]
        have h1' : (k + 2) ^ 4 = ((k + 2) ^ 2) ^ 2 := by ring
        have h1'' : (k + 1) ^ 4 = ((k + 1) ^ 2) ^ 2 := by ring
        have h3 : (k + 2) ^ 2 * (k + 2) ^ 2 ≤ (k + 1) ^ 2 * (k + 1) ^ 2 * 2 := by
          have hk1 : 64 ≤ k := hk
          nlinarith only [hk1, sq_nonneg k, sq_nonneg (k ^ 2)]
        nlinarith only [h1', h1'', h3]
      have hmul : 4 * (8 * (k + 1 + 1)) ^ 4 = 4 * 4096 * (k + 2) ^ 4 := by ring
      have hmul' : 4 * (8 * (k + 1)) ^ 4 = 4 * 4096 * (k + 1) ^ 4 := by ring
      nlinarith only [ih, h2, hmul, hmul']
  have hle : n ≤ 8 * (n / 8 + 1) := by omega
  have h4 : n ^ 4 ≤ (8 * (n / 8 + 1)) ^ 4 := Nat.pow_le_pow_left hle 4
  exact (Nat.mul_le_mul_left 4 h4).trans (aux (n / 8) (by omega))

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

/-- Beyond k = 114, the floor of exp(k * pi / 2 - c) exceeds 2^256. -/
theorem n_ge_two_pow_256 {k : ℕ} (hk : 114 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 256 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (114 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d4
  have hc : c < (0.62 : ℝ) := phaseConst_lt_coarse
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 256 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 256 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 256 = Real.exp (256 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 256 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 256 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

/-- Matching the half-period k uniquely yields both |angleSum n - k * pi / 2| <= 1 / |m|
and cubic-precision phase pinning |t - (n + 1/2 + 5/(24*(n + 1/2)))| < 1 / n^3. -/
theorem phase_cubic_pin {k : ℕ} {m : ℤ} :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 128 ≤ n →
    (n : ℝ) + 1 / 2 + 1 / (6 * (n : ℝ)) < t →
    t < (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) →
    2 ^ (n / 8) ≤ m.natAbs →
    B n = A n * m →
    |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| ∧
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)))| < 1 / (n : ℝ) ^ 3 := by
  intro d c t n hn128 htlo hthi hmb hm
  have hm4 : 4 * n ^ 4 ≤ m.natAbs := (exp_ge_four_pow4 hn128).trans hmb
  have hm0 : m ≠ 0 := by
    intro h; subst h; simp only [Int.natAbs_zero] at hm4
    have : 0 < n := by omega
    have : 0 < 4 * n ^ 4 := by positivity
    omega
  obtain ⟨k', _, hgrid⟩ := ArctanR2H2Phase.angle_near_grid_odd hm hm0
  have hn_big : (2 ^ 128 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn128
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hhalf_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hmR : 4 * (n : ℝ) ^ 4 ≤ |(m : ℝ)| := by
    have h1 : (4 * (n : ℤ) ^ 4) ≤ |m| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hm4
    exact_mod_cast h1
  have hrecip : 1 / |(m : ℝ)| ≤ 1 / (4 * (n : ℝ) ^ 4) :=
    one_div_le_one_div_of_le (by positivity) hmR
  have hdist' : |angleSum n - (k' : ℝ) * (Real.pi / 2)| ≤ 1 / (4 * (n : ℝ) ^ 4) :=
    hgrid.trans hrecip
  obtain ⟨hmid_lo, hmid_hi⟩ := ArctanR2H2Phase.phaseConst_midpoint_bounds n (by omega)
  dsimp only at hmid_lo hmid_hi
  change angleSum n - Real.log ((n : ℝ) + 1 / 2) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) ≤ c at hmid_lo
  change c ≤ angleSum n - Real.log ((n : ℝ) + 1 / 2) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) +
    1 / (4 * (n : ℝ) ^ 4) at hmid_hi
  -- Prove k' = k from |log t - log(n + 1/2)| < 1/(2 n^2) and |angleSum n - log(n + 1/2) - c| < 1/(4 n^2)
  have hlogt : Real.log t = (k : ℝ) * (Real.pi / 2) - c := Real.log_exp _
  have hlog_lo : Real.log ((n : ℝ) + 1 / 2) < Real.log t :=
    Real.log_lt_log hhalf_pos (by linarith only [htlo, show (0 : ℝ) < 1 / (6 * (n : ℝ)) by positivity])
  have hlog_hi : Real.log t < Real.log ((n : ℝ) + 1 / 2) + 1 / (3 * (n : ℝ) ^ 2) := by
    have ht_div : t / ((n : ℝ) + 1 / 2) < 1 + 1 / (3 * (n : ℝ) ^ 2) := by
      rw [div_lt_iff₀ hhalf_pos]
      have h1 : ((n : ℝ) + 1 / 2) * (1 + 1 / (3 * (n : ℝ) ^ 2)) =
          (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) + 1 / (6 * (n : ℝ) ^ 2) := by
        field_simp; ring
      linarith only [hthi, h1, show (0 : ℝ) < 1 / (6 * (n : ℝ) ^ 2) by positivity]
    have hdiv_pos : (0 : ℝ) < t / ((n : ℝ) + 1 / 2) := div_pos (Real.exp_pos _) hhalf_pos
    have hld := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (Real.exp_pos _).ne' hhalf_pos.ne'] at hld
    linarith only [hld, ht_div]
  have hsmall_n2 : 1 / (n : ℝ) ^ 2 < (1 : ℝ) / 100 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hn_big]
  have hsmall_3n2 : 1 / (3 * (n : ℝ) ^ 2) < (1 : ℝ) / 100 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hn_big]
  have hsmall_n4 : 1 / (4 * (n : ℝ) ^ 4) < (1 : ℝ) / 100 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_big]
    have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    nlinarith only [hsq, h4]
  have h5_le : 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hn_big]
  have hkk'_eq : k' = (k : ℤ) := by
    obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist'
    have hpi := Real.pi_gt_three
    have hdiff_lo : -(1 : ℝ) < ((k' : ℝ) - (k : ℝ)) * (Real.pi / 2) := by
      rw [sub_mul]
      have h5nn : (0 : ℝ) ≤ 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) := by positivity
      linarith only [hd_hi, hmid_hi, hlogt, hlog_hi, hsmall_3n2, hsmall_n4, h5nn]
    have hdiff_hi : ((k' : ℝ) - (k : ℝ)) * (Real.pi / 2) < 1 := by
      rw [sub_mul]
      linarith only [hd_lo, hmid_lo, hlogt, hlog_lo, h5_le, hsmall_n2, hsmall_n4]
    have hk_lt : (k' : ℝ) - (k : ℝ) < 1 := by nlinarith only [hdiff_hi, hpi]
    have hk_gt : -(1 : ℝ) < (k' : ℝ) - (k : ℝ) := by nlinarith only [hdiff_lo, hpi]
    have h1 : k' - (k : ℤ) < 1 := by exact_mod_cast hk_lt
    have h2 : (-1 : ℤ) < k' - (k : ℤ) := by exact_mod_cast hk_gt
    omega
  subst hkk'_eq
  refine ⟨by simpa only [Int.cast_natCast] using hgrid, ?_⟩
  -- Now prove |t - (n + 1/2 + 5/(24*(n + 1/2)))| < 1 / n^3
  let δ₀ : ℝ := 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)
  let δ : ℝ := (k : ℝ) * (Real.pi / 2) - c - Real.log ((n : ℝ) + 1 / 2)
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp (by simpa only [Int.cast_natCast] using hdist')
  have hδ_lo : δ₀ - 1 / (2 * (n : ℝ) ^ 4) ≤ δ := by
    dsimp only [δ, δ₀]
    have hcomb : 1 / (4 * (n : ℝ) ^ 4) + 1 / (4 * (n : ℝ) ^ 4) = 1 / (2 * (n : ℝ) ^ 4) := by ring
    linarith only [hmid_hi, hd_hi, hcomb]
  have hδ_hi : δ ≤ δ₀ + 1 / (4 * (n : ℝ) ^ 4) := by
    dsimp only [δ, δ₀]
    linarith only [hmid_lo, hd_lo]
  have ht_eq : t = ((n : ℝ) + 1 / 2) * Real.exp δ := by
    dsimp only [t, δ]
    rw [Real.exp_sub ((k : ℝ) * (Real.pi / 2) - c), Real.exp_log hhalf_pos,
      mul_div_cancel₀ _ hhalf_pos.ne']
  have hδ0_mul : ((n : ℝ) + 1 / 2) * δ₀ = 5 / (24 * ((n : ℝ) + 1 / 2)) := by
    dsimp only [δ₀]; field_simp [hhalf_pos.ne']
  have hhalf_lt : (n : ℝ) + 1 / 2 < 2 * (n : ℝ) := by linarith only [hn_big]
  have hlow_err : ((n : ℝ) + 1 / 2) * (1 / (2 * (n : ℝ) ^ 4)) < 1 / (n : ℝ) ^ 3 := by
    have hmul := mul_lt_mul_of_pos_right hhalf_lt (show (0 : ℝ) < 1 / (2 * (n : ℝ) ^ 4) by positivity)
    have heq : 2 * (n : ℝ) * (1 / (2 * (n : ℝ) ^ 4)) = 1 / (n : ℝ) ^ 3 := by
      field_simp [hn_pos.ne']
    linarith only [hmul, heq]
  have hlower : (n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) - 1 / (n : ℝ) ^ 3 < t := by
    have hexp := Real.add_one_le_exp δ
    have h1 : ((n : ℝ) + 1 / 2) * (1 + δ) ≤ t := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left (by linarith only [hexp]) hhalf_pos.le
    have h2 : ((n : ℝ) + 1 / 2) * (1 + (δ₀ - 1 / (2 * (n : ℝ) ^ 4))) ≤ ((n : ℝ) + 1 / 2) * (1 + δ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ_lo]) hhalf_pos.le
    have h3 : ((n : ℝ) + 1 / 2) * (1 + (δ₀ - 1 / (2 * (n : ℝ) ^ 4))) =
        (n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) - ((n : ℝ) + 1 / 2) * (1 / (2 * (n : ℝ) ^ 4)) := by
      linarith only [hδ0_mul, mul_add ((n : ℝ) + 1 / 2) 1 (δ₀ - 1 / (2 * (n : ℝ) ^ 4)),
        mul_sub ((n : ℝ) + 1 / 2) δ₀ (1 / (2 * (n : ℝ) ^ 4))]
    linarith only [h1, h2, h3, hlow_err]
  have hδ_pos : 0 ≤ δ := by
    have h54 : 1 / (2 * (n : ℝ) ^ 4) ≤ δ₀ := by
      dsimp only [δ₀]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_big]
      have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      nlinarith only [hn_big, hsq, h4]
    linarith only [hδ_lo, h54]
  have hδ_le_quarter : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h5 : δ₀ ≤ 5 / (24 * (n : ℝ) ^ 2) := by
      dsimp only [δ₀]
      gcongr
      linarith
    have h4 : 1 / (4 * (n : ℝ) ^ 4) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (6 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_big]
      have h4eq : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      nlinarith only [hsq, h4eq]
    have hsum : 5 / (24 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 2) = 1 / (4 * (n : ℝ) ^ 2) := by ring
    linarith only [hδ_hi, h5, h4, hsum]
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hn_big]
    linarith only [hδ_le_quarter, h1]
  have hexp_hi : Real.exp δ ≤ 1 + δ + 2 * δ ^ 2 := by
    have h1m : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    have h1m_pos : (0 : ℝ) < 1 - δ := by linarith only [hδ_le_half]
    rw [Real.exp_neg] at h1m
    have hinv : Real.exp δ ≤ 1 / (1 - δ) := by
      have h := (one_div_le_one_div (inv_pos.mpr (Real.exp_pos δ)) h1m_pos).mpr h1m
      simpa only [one_div, inv_inv] using h
    have halg : 1 / (1 - δ) ≤ 1 + δ + 2 * δ ^ 2 := by
      rw [div_le_iff₀ h1m_pos]
      have hmul : (1 + δ + 2 * δ ^ 2) * (1 - δ) = 1 + δ ^ 2 * (1 - 2 * δ) := by ring
      rw [hmul]
      nlinarith only [sq_nonneg δ, hδ_le_half]
    exact hinv.trans halg
  have hδ_sq : δ ^ 2 ≤ 1 / (16 * (n : ℝ) ^ 4) := by
    have h := pow_le_pow_left₀ hδ_pos hδ_le_quarter 2
    have heq : (1 / (4 * (n : ℝ) ^ 2)) ^ 2 = 1 / (16 * (n : ℝ) ^ 4) := by ring
    linarith only [h, heq]
  have hhi_err : ((n : ℝ) + 1 / 2) * (3 / (8 * (n : ℝ) ^ 4)) < 1 / (n : ℝ) ^ 3 := by
    have hmul := mul_lt_mul_of_pos_right hhalf_lt (show (0 : ℝ) < 3 / (8 * (n : ℝ) ^ 4) by positivity)
    have heq : 2 * (n : ℝ) * (3 / (8 * (n : ℝ) ^ 4)) = 3 / (4 * (n : ℝ) ^ 3) := by
      field_simp [hn_pos.ne']; ring
    have h34 : 3 / (4 * (n : ℝ) ^ 3) < 1 / (n : ℝ) ^ 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
      linarith
    linarith only [hmul, heq, h34]
  have hupper : t < (n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) + 1 / (n : ℝ) ^ 3 := by
    have h1 : t ≤ ((n : ℝ) + 1 / 2) * (1 + δ + 2 * δ ^ 2) := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_hi hhalf_pos.le
    have h2 : 1 + δ + 2 * δ ^ 2 ≤ 1 + δ₀ + 3 / (8 * (n : ℝ) ^ 4) := by
      have hcomb : 1 / (4 * (n : ℝ) ^ 4) + 2 * (1 / (16 * (n : ℝ) ^ 4)) = 3 / (8 * (n : ℝ) ^ 4) := by ring
      linarith only [hδ_hi, hδ_sq, hcomb]
    have h3 : ((n : ℝ) + 1 / 2) * (1 + δ + 2 * δ ^ 2) ≤
        ((n : ℝ) + 1 / 2) * (1 + δ₀ + 3 / (8 * (n : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_left h2 hhalf_pos.le
    have h4 : ((n : ℝ) + 1 / 2) * (1 + δ₀ + 3 / (8 * (n : ℝ) ^ 4)) =
        (n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) + ((n : ℝ) + 1 / 2) * (3 / (8 * (n : ℝ) ^ 4)) := by
      have ha : ((n : ℝ) + 1 / 2) * (1 + δ₀ + 3 / (8 * (n : ℝ) ^ 4)) =
          ((n : ℝ) + 1 / 2) + ((n : ℝ) + 1 / 2) * δ₀ + ((n : ℝ) + 1 / 2) * (3 / (8 * (n : ℝ) ^ 4)) := by ring
      linarith only [ha, hδ0_mul]
    linarith only [h1, h3, h4, hhi_err]
  rw [abs_lt]
  constructor <;> linarith only [hlower, hupper]

end ArctanR2H2Tail256

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1

open Arxiv.«2607.05739» Finset

/-- Finite exclusion of all half-periods 57 <= k <= 113 (covering all unsigned 256-bit
integers 2^128 <= n < 2^256). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 57 ≤ k → k ≤ 113 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 128 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    (n : ℝ) + 1 / 2 + 1 / (6 * (n : ℝ)) < t →
    t < (n : ℝ) + 1 / 2 + 1 / (3 * (n : ℝ)) →
    False

/-- Sharpened tail above 2^256 (k >= 114), carrying cubic-precision phase pinning, exact
angle-grid proximity, the 2-adic mod-4 law, all-inert-modulus quotient congruences,
and all signed prime-power tests. -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 114 ≤ k →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 256 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)))| < 1 / (n : ℝ) ^ 3 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    ∀ m : ℤ, 2 ^ (n / 8) ≤ m.natAbs →
      |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| →
      (m : ZMod 4) = ((((n + 1) / 2) % 2 : ℕ) : ZMod 4) →
      (∀ q : ℕ, 0 < q → (∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) →
        (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q)) →
      (∀ (p e d : ℕ) (u : ℤ), p.Prime → 0 < d → (p : ℤ) ^ (e + d) ∣ 1 + u ^ 2 →
        (p : ℤ) ^ (e + d) ∣ (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ))) →
        (¬ (p : ℤ) ^ (e + 1) ∣ (∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)))) → (p : ℤ) ^ d ∣ m - u) →
      B n ≠ A n * m

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1.H2 := by
  intro h1 h2 k hk57
  dsimp only
  intro hn128 hodd htlo hthi hinert m hmb _hpar hcert hm
  by_cases hle : k ≤ 113
  · exact h1 k hk57 hle hn128 hodd htlo hthi
  · have hk114 : 114 ≤ k := by omega
    have hn256 : 2 ^ 256 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
        ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
          (1 / ((r : ℝ) + 1))))⌋₊ := ArctanR2H2Tail256.n_ge_two_pow_256 hk114
    obtain ⟨hangle, hcubic⟩ := ArctanR2H2Tail256.phase_cubic_pin hn128 htlo hthi hmb hm
    have hmod4 := ArctanR2H2Tail256.quotient_mod_four hm
    have hinert_q : ∀ q : ℕ, 0 < q → (∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) →
        (A (⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
          ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
            (1 / ((r : ℝ) + 1))))⌋₊ % q) : ZMod q) * (m : ZMod q) =
        (B (⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
          ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
            (1 / ((r : ℝ) + 1))))⌋₊ % q) : ZMod q) :=
      fun q hq hi => ArctanR2H2Tail256.inert_mod_quotient hq hi hm
    exact h2 k hk114 hn256 hodd hcubic hinert m hmb hangle hmod4 hinert_q hcert hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1
