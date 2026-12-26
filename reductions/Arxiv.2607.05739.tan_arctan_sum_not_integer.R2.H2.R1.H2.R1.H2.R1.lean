import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Quintic-precision phase pinning, exact arctan angle law, all-2-power congruences,
and kernel divisibility for R2.H2.R1.H2.R1.H2.

Beyond 2^256 (k >= 114), any surviving integral tangent quotient satisfies four sharper invariants:
1. All-2-power quotient congruence law: factoring out (1 + i) from every odd factor of gaussProd n
   yields gaussProd n = 2 ^ ((n + 1) / 4) * redZ n with (redZ n).re always odd. For every r >= 1,
   pairing k <-> 2^(r+1) - k forces (redZ (2^(r+1))).im = 0 mod 2^r and (redZ (2^(r+1))).re odd,
   hence (A (n % 2^(r+1)) / 2^((n % 2^(r+1) + 1) / 4)) * m = B (n % 2^(r+1)) / 2^((n % 2^(r+1) + 1) / 4)
   in ZMod (2^r). This generalizes the mod-4 law to every power of 2 and gives v_2(A n) = (n + 1) / 4.
2. Exact arctan angle equation: angleSum n - k * (pi / 2) = arctan (1 / m), pinning the exact sign
   and magnitude of the phase defect.
3. Quintic-precision phase pinning: sixth-order rational telescoping on phaseDefect sharpens the
   exponential phase window from O(1 / n^3) to |t - (n + 1/2 + 5/(24*(n+1/2)) - 89/(1152*(n+1/2)^3))| < 1 / n^5.
4. Kernel divisibility: the squarefree kernel of omega n divides 1 + m^2.

This splits R2.H2.R1.H2.R1.H2 cleanly at the unsigned 512-bit boundary (k = 226 vs k = 227):
- H1: finite exclusion of half-periods 114 <= k <= 226 (covering 2^256 <= n < 2^512).
- H2: sharpened tail above 2^512 (k >= 227) carrying quintic phase pinning, exact arctan angle
  equation, all-2-power quotient congruences, exact 2-adic valuation of A n, kernel divisibility,
  all-inert-modulus quotient congruences, and all signed prime-power tests.
-/

namespace ArctanR2H2Tail512

open Arxiv.«2607.05739» Finset Filter
open scoped Topology QuadraticAlgebra

-- Section 1: Exact 2-adic reduction and all-2-power quotient congruences

private def oddReducedFactor (k : ℕ) : GaussianInt :=
  if k % 2 = 0 then ⟨1, (k : ℤ)⟩
  else ⟨1 + ((k / 2 : ℕ) : ℤ), ((k / 2 : ℕ) : ℤ)⟩

private def tildeZ (n : ℕ) : GaussianInt :=
  ∏ k ∈ Icc 1 n, oddReducedFactor k

private def redZ (n : ℕ) : GaussianInt :=
  (⟨0, 1⟩ : GaussianInt) ^ ((n + 1) / 4) *
    (⟨1, 1⟩ : GaussianInt) ^ (((n + 1) / 2) % 2) * tildeZ n

private lemma one_add_i_mul_odd (k : ℕ) (hk : k % 2 = 1) :
    (⟨1, 1⟩ : GaussianInt) * oddReducedFactor k = ⟨1, (k : ℤ)⟩ := by
  unfold oddReducedFactor
  have hne : ¬ (k % 2 = 0) := by omega
  rw [if_neg hne]
  ext
  · simp [Zsqrtd.re_mul]
  · simp [Zsqrtd.im_mul]
    have hdiv : 2 * (k / 2) + 1 = k := by omega
    omega

private lemma gaussProd_eq_pow_one_add_i (n : ℕ) :
    gaussProd n = (⟨1, 1⟩ : GaussianInt) ^ ((n + 1) / 2) * tildeZ n := by
  induction n with
  | zero =>
    simp [gaussProd, tildeZ]
  | succ n ih =>
    have hg : gaussProd (n + 1) = gaussProd n * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) _
    have ht : tildeZ (n + 1) = tildeZ n * oddReducedFactor (n + 1) :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) _
    rw [hg, ht, ih]
    by_cases he : (n + 1) % 2 = 0
    · have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      rw [hdiv]
      unfold oddReducedFactor
      rw [if_pos he]
      ring
    · have ho : (n + 1) % 2 = 1 := by omega
      have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [hdiv, pow_succ, ← one_add_i_mul_odd (n + 1) ho]
      ring

private lemma one_add_i_sq : (⟨1, 1⟩ : GaussianInt) ^ 2 = (2 : GaussianInt) * ⟨0, 1⟩ := by
  ext <;> decide

private lemma gaussProd_eq_two_pow_mul_redZ (n : ℕ) :
    gaussProd n = (2 : GaussianInt) ^ ((n + 1) / 4) * redZ n := by
  rw [gaussProd_eq_pow_one_add_i]
  unfold redZ
  have hdecomp : (n + 1) / 2 = 2 * ((n + 1) / 4) + ((n + 1) / 2) % 2 := by omega
  conv_lhs => rw [hdecomp, pow_add, pow_mul, one_add_i_sq, mul_pow]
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

private lemma A_B_eq_two_pow_mul_redZ (n : ℕ) :
    A n = (2 : ℤ) ^ ((n + 1) / 4) * (redZ n).re ∧
    B n = (2 : ℤ) ^ ((n + 1) / 4) * (redZ n).im := by
  have h := pow_two_mul_re_im ((n + 1) / 4) (redZ n)
  rw [← gaussProd_eq_two_pow_mul_redZ n] at h
  exact h

private lemma A_B_div_eq_redZ (n : ℕ) :
    A n / (2 : ℤ) ^ ((n + 1) / 4) = (redZ n).re ∧
    B n / (2 : ℤ) ^ ((n + 1) / 4) = (redZ n).im := by
  obtain ⟨hA, hB⟩ := A_B_eq_two_pow_mul_redZ n
  have hne : (2 : ℤ) ^ ((n + 1) / 4) ≠ 0 := by positivity
  exact ⟨by rw [hA, Int.mul_ediv_cancel_left _ hne], by rw [hB, Int.mul_ediv_cancel_left _ hne]⟩

private def modHom (M : ℕ) : GaussianInt →+* QuadraticAlgebra (ZMod M) (-1) 0 where
  toFun := fun z => ⟨(z.re : ZMod M), (z.im : ZMod M)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intro z w; ext <;> simp
  map_mul' := by intro z w; ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

private lemma oddReducedFactor_shift_mod (M k : ℕ) :
    modHom M (oddReducedFactor (2 * M + k)) = modHom M (oddReducedFactor k) := by
  unfold oddReducedFactor
  have hpar : (2 * M + k) % 2 = k % 2 := by omega
  by_cases he : k % 2 = 0
  · rw [if_pos (by omega), if_pos he]
    ext
    · simp [modHom]
    · simp [modHom, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
  · rw [if_neg (by omega), if_neg he]
    have hdiv : (2 * M + k) / 2 = M + k / 2 := by omega
    rw [hdiv]
    ext <;> simp [modHom, Nat.cast_add, ZMod.natCast_self]

private lemma tildeZ_shift_mod (M n : ℕ) :
    modHom M (tildeZ (2 * M + n)) = modHom M (tildeZ (2 * M)) * modHom M (tildeZ n) := by
  induction n with
  | zero =>
    simp [tildeZ]
  | succ n ih =>
    have hs1 : tildeZ (2 * M + (n + 1)) = tildeZ (2 * M + n) * oddReducedFactor (2 * M + (n + 1)) := by
      rw [show 2 * M + (n + 1) = (2 * M + n) + 1 by omega]
      exact Finset.prod_Icc_succ_top (by omega : 1 ≤ (2 * M + n) + 1) _
    have hs2 : tildeZ (n + 1) = tildeZ n * oddReducedFactor (n + 1) :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) _
    rw [hs1, hs2, map_mul, map_mul, ih, oddReducedFactor_shift_mod, mul_assoc]

private lemma redZ_shift_mod {M : ℕ} (hM : 2 ∣ M) (n : ℕ) :
    modHom M (redZ (2 * M + n)) = modHom M (redZ (2 * M)) * modHom M (redZ n) := by
  obtain ⟨h, rfl⟩ := hM
  unfold redZ
  have hq : (2 * (2 * h) + n + 1) / 4 = h + (n + 1) / 4 := by omega
  have hq0 : (2 * (2 * h) + 1) / 4 = h := by omega
  have hp : ((2 * (2 * h) + n + 1) / 2) % 2 = ((n + 1) / 2) % 2 := by omega
  have hp0 : ((2 * (2 * h) + 1) / 2) % 2 = 0 := by omega
  rw [hq, hq0, hp, hp0, pow_zero, mul_one, pow_add]
  simp only [map_mul, tildeZ_shift_mod]
  ring

private lemma redZ_blocks_mod {M : ℕ} (hM : 2 ∣ M) (n : ℕ) :
    modHom M (redZ n) = modHom M (redZ (2 * M)) ^ (n / (2 * M)) * modHom M (redZ (n % (2 * M))) := by
  have aux (r k : ℕ) :
      modHom M (redZ (2 * M * k + r)) = modHom M (redZ (2 * M)) ^ k * modHom M (redZ r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * M * (k + 1) + r = 2 * M + (2 * M * k + r) by ring,
        redZ_shift_mod hM, ih, pow_succ]
      ring
  simpa only [Nat.div_add_mod] using aux (n % (2 * M)) (n / (2 * M))

private lemma odd_pair_identity (M t : ℕ) (ht : t < M / 2) :
    (⟨0, 1⟩ : GaussianInt) * (oddReducedFactor (2 * t + 1) * oddReducedFactor (2 * M - (2 * t + 1))) =
      ⟨(2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) + 1) - (M : ℤ) * (2 * (t : ℤ) + 1), (M : ℤ)⟩ := by
  have hlt : 2 * t + 1 < 2 * M := by omega
  have hpar1 : (2 * t + 1) % 2 = 1 := by omega
  have hpar2 : (2 * M - (2 * t + 1)) % 2 = 1 := by omega
  have hd1 : (2 * t + 1) / 2 = t := by omega
  have hd2 : (2 * M - (2 * t + 1)) / 2 = M - 1 - t := by omega
  have hle1 : 1 ≤ M := by omega
  have hle2 : t ≤ M - 1 := by omega
  unfold oddReducedFactor
  rw [if_neg (by omega), if_neg (by omega), hd1, hd2]
  have hcast : ((M - 1 - t : ℕ) : ℤ) = (M : ℤ) - 1 - (t : ℤ) := by omega
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, hcast] <;> ring

private lemma even_pair_identity (M t : ℕ) (ht : 1 ≤ t) (ht2 : 2 * t < M) :
    oddReducedFactor (2 * t) * oddReducedFactor (2 * M - 2 * t) =
      ⟨1 + 4 * (t : ℤ) ^ 2 - 4 * (M : ℤ) * (t : ℤ), 2 * (M : ℤ)⟩ := by
  have hpar1 : (2 * t) % 2 = 0 := by omega
  have hpar2 : (2 * M - 2 * t) % 2 = 0 := by omega
  have hle : 2 * t ≤ 2 * M := by omega
  unfold oddReducedFactor
  rw [if_pos hpar1, if_pos hpar2]
  have hcast : ((2 * M - 2 * t : ℕ) : ℤ) = 2 * (M : ℤ) - 2 * (t : ℤ) := by omega
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, hcast] <;> ring

private lemma real_prod_mod {M : ℕ} {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∏ x ∈ s, (⟨(f x : ZMod M), 0⟩ : QuadraticAlgebra (ZMod M) (-1) 0)) =
      ⟨((∏ x ∈ s, f x : ℤ) : ZMod M), 0⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih]
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private lemma redZ_period_mod {r : ℕ} (hr : 1 ≤ r) :
    let M := 2 ^ r
    IsUnit ((redZ (2 * M)).re : ZMod M) ∧ ((redZ (2 * M)).im : ZMod M) = 0 := by
  let M := 2 ^ r
  have hM2 : 2 ∣ M := ⟨2 ^ (r - 1), by
    dsimp only [M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]⟩
  obtain ⟨h, hM_eq⟩ := hM2
  have hh_pos : 0 < h := by
    have hMp : 0 < M := by dsimp only [M]; positivity
    omega
  have hM_half : M / 2 = h := by omega
  -- Split Icc 1 (2*M) into {2*M}, {M}, Icc 1 (M-1), and Icc (M+1) (2*M-1)
  have hsplit1 : Icc 1 (2 * M) = insert (2 * M) (insert M (Icc 1 (M - 1) ∪ Icc (M + 1) (2 * M - 1))) := by
    ext x; simp only [mem_Icc, mem_insert, mem_union]; omega
  have h2M_not : 2 * M ∉ insert M (Icc 1 (M - 1) ∪ Icc (M + 1) (2 * M - 1)) := by
    simp only [mem_insert, mem_union, mem_Icc]; omega
  have hM_not : M ∉ Icc 1 (M - 1) ∪ Icc (M + 1) (2 * M - 1) := by
    simp only [mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 (M - 1)) (Icc (M + 1) (2 * M - 1)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by simp only [mem_Icc] at hx1 hx2; omega
  have hrev : (∏ k ∈ Icc (M + 1) (2 * M - 1), oddReducedFactor k) =
      ∏ k ∈ Icc 1 (M - 1), oddReducedFactor (2 * M - k) := by
    refine Finset.prod_bij (fun k _ => 2 * M - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
    · intro k hk
      refine ⟨2 * M - k, ?_, ?_⟩
      · simp only [mem_Icc] at hk ⊢; omega
      · simp only [mem_Icc] at hk; omega
    · intro k hk
      simp only [mem_Icc] at hk
      congr 1; omega
  have htilde : tildeZ (2 * M) =
      oddReducedFactor (2 * M) * oddReducedFactor M *
        ∏ k ∈ Icc 1 (M - 1), (oddReducedFactor k * oddReducedFactor (2 * M - k)) := by
    unfold tildeZ
    rw [hsplit1, prod_insert h2M_not, prod_insert hM_not, prod_union hdisj, hrev,
      ← prod_mul_distrib, mul_assoc]
  -- Split Icc 1 (M - 1) into odd elements (image of range h under 2*t+1) and even elements (image of Icc 1 (h-1) under 2*t)
  let odds : Finset ℕ := (range h).image (fun t => 2 * t + 1)
  let evens : Finset ℕ := (Icc 1 (h - 1)).image (fun t => 2 * t)
  have hsplit2 : Icc 1 (M - 1) = odds ∪ evens := by
    ext x
    simp only [odds, evens, mem_Icc, mem_union, mem_image, mem_range]
    constructor
    · intro hx
      by_cases hp : x % 2 = 1
      · left; exact ⟨x / 2, by omega, by omega⟩
      · right; exact ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩) <;> omega
  have hdisj2 : Disjoint odds evens := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [odds, evens, mem_image] at hx1 hx2
    rcases hx1 with ⟨t1, _, rfl⟩
    rcases hx2 with ⟨t2, _, h2⟩
    omega
  have hprod_odds : (∏ k ∈ odds, (oddReducedFactor k * oddReducedFactor (2 * M - k))) =
      ∏ t ∈ range h, (oddReducedFactor (2 * t + 1) * oddReducedFactor (2 * M - (2 * t + 1))) := by
    dsimp only [odds]
    rw [Finset.prod_image (fun a _ b _ hab => by omega)]
  have hprod_evens : (∏ k ∈ evens, (oddReducedFactor k * oddReducedFactor (2 * M - k))) =
      ∏ t ∈ Icc 1 (h - 1), (oddReducedFactor (2 * t) * oddReducedFactor (2 * M - 2 * t)) := by
    dsimp only [evens]
    rw [Finset.prod_image (fun a _ b _ hab => by omega)]
  have hq0 : (2 * M + 1) / 4 = h := by omega
  have hp0 : ((2 * M + 1) / 2) % 2 = 0 := by omega
  have hred : redZ (2 * M) =
      oddReducedFactor (2 * M) * oddReducedFactor M *
        (∏ t ∈ range h, ((⟨0, 1⟩ : GaussianInt) * (oddReducedFactor (2 * t + 1) * oddReducedFactor (2 * M - (2 * t + 1))))) *
        (∏ t ∈ Icc 1 (h - 1), (oddReducedFactor (2 * t) * oddReducedFactor (2 * M - 2 * t))) := by
    unfold redZ
    rw [hq0, hp0, pow_zero, mul_one, htilde, hsplit2, prod_union hdisj2, hprod_odds, hprod_evens]
    conv_rhs => rw [prod_mul_distrib, prod_const, card_range]
    ring
  have hmod_2M : modHom M (oddReducedFactor (2 * M)) = 1 := by
    unfold oddReducedFactor
    rw [if_pos (by omega)]
    ext <;> simp [modHom, Nat.cast_mul, ZMod.natCast_self]
  have hmod_M : modHom M (oddReducedFactor M) = 1 := by
    unfold oddReducedFactor
    rw [if_pos (by omega)]
    ext <;> simp [modHom, ZMod.natCast_self]
  have hmod_odds : modHom M (∏ t ∈ range h, ((⟨0, 1⟩ : GaussianInt) *
      (oddReducedFactor (2 * t + 1) * oddReducedFactor (2 * M - (2 * t + 1))))) =
      ⟨((∏ t ∈ range h, (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) + 1) : ℤ) : ZMod M), 0⟩ := by
    rw [map_prod, ← real_prod_mod]
    refine prod_congr rfl fun t ht => ?_
    have ht' : t < M / 2 := by rw [hM_half]; exact mem_range.mp ht
    rw [odd_pair_identity M t ht']
    ext <;> simp [modHom, ZMod.natCast_self]
  have hmod_evens : modHom M (∏ t ∈ Icc 1 (h - 1), (oddReducedFactor (2 * t) * oddReducedFactor (2 * M - 2 * t))) =
      ⟨((∏ t ∈ Icc 1 (h - 1), (1 + 4 * (t : ℤ) ^ 2) : ℤ) : ZMod M), 0⟩ := by
    rw [map_prod, ← real_prod_mod]
    refine prod_congr rfl fun t ht => ?_
    have ⟨ht1, ht2⟩ := mem_Icc.mp ht
    rw [even_pair_identity M t ht1 (by omega)]
    ext <;> simp [modHom, ZMod.natCast_self]
  let P1 : ℤ := ∏ t ∈ range h, (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) + 1)
  let P2 : ℤ := ∏ t ∈ Icc 1 (h - 1), (1 + 4 * (t : ℤ) ^ 2)
  have hmod_red : modHom M (redZ (2 * M)) = ⟨((P1 * P2 : ℤ) : ZMod M), 0⟩ := by
    rw [hred, map_mul, map_mul, map_mul, hmod_2M, hmod_M, hmod_odds, hmod_evens]
    ext <;> simp [P1, P2, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  have hre : ((redZ (2 * M)).re : ZMod M) = ((P1 * P2 : ℤ) : ZMod M) :=
    congrArg QuadraticAlgebra.re hmod_red
  have him : ((redZ (2 * M)).im : ZMod M) = 0 :=
    congrArg QuadraticAlgebra.im hmod_red
  refine ⟨?_, him⟩
  rw [hre]
  have hP1_odd : P1 % 2 = 1 := by
    dsimp only [P1]
    have hprod : ∀ s : Finset ℕ, (∏ t ∈ s, (2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) + 1)) % 2 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => decide
      | insert a s ha ih =>
        rw [prod_insert ha, Int.mul_emod, ih]
        have : (2 * (a : ℤ) ^ 2 + 2 * (a : ℤ) + 1) % 2 = 1 := by omega
        rw [this]; decide
    exact hprod (range h)
  have hP2_odd : P2 % 2 = 1 := by
    dsimp only [P2]
    have hprod : ∀ s : Finset ℕ, (∏ t ∈ s, (1 + 4 * (t : ℤ) ^ 2)) % 2 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => decide
      | insert a s ha ih =>
        rw [prod_insert ha, Int.mul_emod, ih]
        have : (1 + 4 * (a : ℤ) ^ 2) % 2 = 1 := by omega
        rw [this]; decide
    exact hprod (Icc 1 (h - 1))
  have hprod_odd : (P1 * P2) % 2 = 1 := by
    rw [Int.mul_emod, hP1_odd, hP2_odd]; decide
  have hcop : Nat.Coprime (P1 * P2).natAbs M := by
    dsimp only [M]
    apply Nat.Coprime.pow_right
    have h2 : ¬ 2 ∣ (P1 * P2).natAbs := by omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have : NeZero M := ⟨by dsimp only [M]; positivity⟩
  have hu_nat : IsUnit (((P1 * P2).natAbs : ℕ) : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq (P1 * P2) with hpos | hneg
  · rw [hpos]; simpa using hu_nat
  · rw [hneg]; simpa using hu_nat.neg

/-- The 2-reduced real coordinate of gaussProd n is always odd. -/
theorem redZ_re_odd (n : ℕ) : (redZ n).re % 2 = 1 := by
  have h2 : (2 : ℕ) ∣ 2 := dvd_refl 2
  have hbl := redZ_blocks_mod h2 n
  have h4 : modHom 2 (redZ 4) = 1 := by decide
  have hpow : modHom 2 (redZ (2 * 2)) ^ (n / (2 * 2)) = 1 := by
    change modHom 2 (redZ 4) ^ (n / 4) = 1
    rw [h4, one_pow]
  rw [hpow, one_mul] at hbl
  have hre : ((redZ n).re : ZMod 2) = ((redZ (n % 4)).re : ZMod 2) :=
    congrArg QuadraticAlgebra.re hbl
  have hrem_lt : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hrem_one : ((redZ (n % 4)).re : ZMod 2) = 1 := by
    interval_cases (n % 4) <;> decide
  rw [hrem_one] at hre
  have hne0 : ((redZ n).re : ZMod 2) ≠ 0 := by rw [hre]; decide
  have hndvd : ¬ (2 : ℤ) ∣ (redZ n).re := by
    intro hd
    exact hne0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (redZ n).re 2).mpr hd)
  omega

/-- The 2-adic valuation of A n equals (n + 1) / 4 for every natural number n. -/
theorem val_two_A (n : ℕ) : (A n).natAbs.factorization 2 = (n + 1) / 4 := by
  have hA := (A_B_eq_two_pow_mul_redZ n).1
  have hodd := redZ_re_odd n
  have hne : (redZ n).re.natAbs ≠ 0 := by omega
  have hndvd : ¬ 2 ∣ (redZ n).re.natAbs := by omega
  have habs : (A n).natAbs = 2 ^ ((n + 1) / 4) * (redZ n).re.natAbs := by
    rw [hA, Int.natAbs_mul]
    simp [Int.natAbs_pow]
  rw [habs, Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self,
    mul_one, Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.add_zero]

/-- All-2-power quotient congruence law: for every r >= 1, setting q = 2^r, rem = n % (2 * q),
and s = (rem + 1) / 4, any integral tangent quotient satisfies
(A rem / 2^s) * m = B rem / 2^s in ZMod q. -/
theorem pow_two_mod_quotient {n : ℕ} {m : ℤ} (hm : B n = A n * m)
    {r : ℕ} (hr : 1 ≤ r) :
    let q := 2 ^ r
    let rem := n % (2 * q)
    let s := (rem + 1) / 4
    (((A rem / (2 : ℤ) ^ s : ℤ) : ZMod q) * (m : ZMod q) =
      ((B rem / (2 : ℤ) ^ s : ℤ) : ZMod q)) := by
  let q := 2 ^ r
  let rem := n % (2 * q)
  have hq2 : 2 ∣ q := ⟨2 ^ (r - 1), by
    dsimp only [q]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]⟩
  obtain ⟨hA, hB⟩ := A_B_eq_two_pow_mul_redZ n
  have hcancel : (redZ n).im = (redZ n).re * m := by
    have h2ne : (2 : ℤ) ^ ((n + 1) / 4) ≠ 0 := by positivity
    have he : (2 : ℤ) ^ ((n + 1) / 4) * (redZ n).im = (2 : ℤ) ^ ((n + 1) / 4) * ((redZ n).re * m) := by
      rw [← hB, hm, hA, mul_assoc]
    exact mul_left_cancel₀ h2ne he
  have hmod_n : ((redZ n).im : ZMod q) = ((redZ n).re : ZMod q) * (m : ZMod q) := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod q)) hcancel
  obtain ⟨hu, hQim⟩ := redZ_period_mod hr
  change IsUnit ((redZ (2 * q)).re : ZMod q) at hu
  change ((redZ (2 * q)).im : ZMod q) = 0 at hQim
  have hQ_eq : modHom q (redZ (2 * q)) = ⟨((redZ (2 * q)).re : ZMod q), 0⟩ := by
    ext
    · rfl
    · exact hQim
  have hQ_pow : ∀ k : ℕ, modHom q (redZ (2 * q)) ^ k = ⟨((redZ (2 * q)).re : ZMod q) ^ k, 0⟩ := by
    intro k
    induction k with
    | zero => ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih, hQ_eq]
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pow_succ]
  have hbl := redZ_blocks_mod hq2 n
  rw [hQ_pow] at hbl
  have hre_bl : ((redZ n).re : ZMod q) =
      ((redZ (2 * q)).re : ZMod q) ^ (n / (2 * q)) * ((redZ rem).re : ZMod q) := by
    have h := congrArg QuadraticAlgebra.re hbl
    simpa [modHom, rem, QuadraticAlgebra.re_mul] using h
  have him_bl : ((redZ n).im : ZMod q) =
      ((redZ (2 * q)).re : ZMod q) ^ (n / (2 * q)) * ((redZ rem).im : ZMod q) := by
    have h := congrArg QuadraticAlgebra.im hbl
    simpa [modHom, rem, QuadraticAlgebra.im_mul] using h
  rw [him_bl, hre_bl, mul_assoc] at hmod_n
  have hred_eq : ((redZ rem).re : ZMod q) * (m : ZMod q) = ((redZ rem).im : ZMod q) :=
    ((hu.pow (n / (2 * q))).mul_right_inj.mp hmod_n).symm
  obtain ⟨hAr, hBr⟩ := A_B_div_eq_redZ rem
  dsimp only [q, rem] at hred_eq ⊢
  rw [hAr, hBr]
  exact hred_eq

-- Section 2: Kernel divisibility

/-- The squarefree kernel of omega n divides 1 + m^2 for any integral tangent quotient. -/
theorem kernel_dvd_one_add_sq {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    ((kernel n : ℤ) ∣ (1 + m ^ 2)) := by
  have homega : omega n = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    unfold omega
    rw [hm, Int.natAbs_mul]
    ring
  have hA0 : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have hnat : kernel n ∣ 1 + m.natAbs ^ 2 := by
    unfold kernel
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
    · intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hp_odd := (Finset.mem_filter.mp hp).2
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hval := congrArg (fun x : ℕ => x.factorization p) homega
      rw [Nat.factorization_mul (pow_ne_zero 2 hA0) (by positivity),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
      have hpos : 1 ≤ (1 + m.natAbs ^ 2).factorization p := by
        obtain ⟨k, hk⟩ := hp_odd
        omega
      exact (hprime.dvd_iff_one_le_factorization (by positivity)).mpr hpos
  have hcast : ((kernel n : ℤ) ∣ ((1 + m.natAbs ^ 2 : ℕ) : ℤ)) := Int.ofNat_dvd.mpr hnat
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hcast

-- Section 3: Exact arctan angle equation, quintic phase pinning, and 2^512 threshold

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

/-- Beyond k = 227, the floor of exp(k * pi / 2 - c) exceeds 2^512. -/
theorem n_ge_two_pow_512 {k : ℕ} (hk : 227 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 512 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (227 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d4
  have hc : c < (0.62 : ℝ) := phaseConst_lt_coarse
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 512 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 512 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 512 = Real.exp (512 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 512 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 512 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

private lemma complementary_angles (n : ℕ) :
    (∑ j ∈ Icc 1 n, Real.arctan j) + angleSum n = (n : ℝ) * (Real.pi / 2) := by
  unfold angleSum
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j ∈ Icc 1 n, Real.pi / 2 := by
      apply sum_congr rfl
      intro j hj
      have hp : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      rw [one_div, Real.arctan_inv_of_pos hp]
      ring
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

private lemma arctan_abs_le (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have up : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := fun u hu => by
    simpa only [Real.tan_arctan] using
      Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two u)
  rcases le_or_gt 0 t with h | h
  · simpa [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using up t h
  · simpa [abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using
      up (-t) (neg_nonneg.mpr h.le)

/-- Exact arctan phase equation: the displacement of angleSum n from the matched half-period
equals arctan(1 / m) exactly. -/
theorem angle_eq_arctan_inv {k n : ℕ} {m : ℤ}
    (hmb : 2 ^ (n / 8) ≤ m.natAbs) (hn : 2 ^ 256 ≤ n)
    (hangle : |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)|)
    (hm : B n = A n * m) :
    angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ)) := by
  have hm_ge4 : 4 ≤ m.natAbs := by
    have h1 : 4 ≤ 2 ^ (n / 8) := by
      have : 2 ≤ n / 8 := by omega
      exact (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) this)
    omega
  have hm0 : m ≠ 0 := by intro h; subst h; simp at hm_ge4
  let θ := ∑ j ∈ Icc 1 n, Real.arctan j
  let ε := Real.arctan (1 / (m : ℝ))
  obtain ⟨c, _hc, hcos, hsin⟩ := ArctanTrigBridge.scaled_coordinates n
  have hε : Real.sin ε = (1 / (m : ℝ)) * Real.cos ε := by
    apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
    exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
  have zm : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hzero : Real.cos (θ + ε) = 0 := by
    rw [Real.cos_add, hε]
    dsimp only [θ]
    rw [hcos, hsin, hm, Int.cast_mul]
    field_simp
    ring
  obtain ⟨r, hr⟩ := Real.cos_eq_zero_iff.mp hzero
  let k' : ℤ := (n : ℤ) - (2 * r + 1)
  have hs := complementary_angles n
  change θ + angleSum n = _ at hs
  have he : angleSum n - (k' : ℝ) * (Real.pi / 2) = ε := by
    dsimp only [k']
    push_cast
    linarith only [hs, hr]
  have hdist' : |angleSum n - (k' : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| := by
    rw [he]
    simpa only [ε, abs_div, abs_one] using arctan_abs_le (1 / (m : ℝ))
  have hmR : (4 : ℝ) ≤ |(m : ℝ)| := by
    have h1 : (4 : ℤ) ≤ |m| := by rw [← Int.natCast_natAbs]; exact_mod_cast hm_ge4
    exact_mod_cast h1
  have hrecip : 1 / |(m : ℝ)| ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hmR
  have hpi := Real.pi_gt_three
  have hdiff : |((k : ℝ) - (k' : ℝ)) * (Real.pi / 2)| ≤ 1 / 2 := by
    have h1 : ((k : ℝ) - (k' : ℝ)) * (Real.pi / 2) =
        (angleSum n - (k' : ℝ) * (Real.pi / 2)) - (angleSum n - (k : ℝ) * (Real.pi / 2)) := by ring
    rw [h1]
    have htri := abs_sub (angleSum n - (k' : ℝ) * (Real.pi / 2)) (angleSum n - (k : ℝ) * (Real.pi / 2))
    linarith only [htri, hdist', hangle, hrecip]
  have hkk' : k' = (k : ℤ) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
    have hlt : (k : ℝ) - (k' : ℝ) < 1 := by nlinarith only [hhi, hpi]
    have hgt : -(1 : ℝ) < (k : ℝ) - (k' : ℝ) := by nlinarith only [hlo, hpi]
    have h1 : (k : ℤ) - k' < 1 := by exact_mod_cast hlt
    have h2 : (-1 : ℤ) < (k : ℤ) - k' := by exact_mod_cast hgt
    omega
  rw [hkk'] at he
  simpa only [Int.cast_natCast] using he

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

private lemma midpoint_local_bound_k2 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let g := fun y : ℝ =>
      (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) -
      (19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4)
    0 ≤ d x - g x ∧ d x - g x ≤ x ^ 7 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let g : ℝ → ℝ := fun y =>
    (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) -
    (19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4)
  let v : ℝ → ℝ := fun y =>
    y ^ 6 * (71 * y ^ 4 + 2776 * y ^ 2 + 12080) / (3 * (4 - y ^ 2) ^ 5 * (1 + y ^ 2))
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) : HasDerivAt (fun z => d z - g z) (v y) y := by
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
    have hg : HasDerivAt g _ y := (h2.const_mul ((5 : ℝ) / 24)).sub (h4d.const_mul ((19 : ℝ) / 192))
    have hdg := (ArctanR2H2Phase.phaseDefect_hasDerivAt h0 h1').sub hg
    exact hdg.congr_deriv (by
      dsimp only [v]
      have h4f : 4 - y ^ 2 = (2 - y) * (2 + y) := by ring
      rw [h4f]
      field_simp [h2m, h2p, h1s]
      ring)
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ v y ∧ v y ≤ 7 * y ^ 6 := by
    obtain ⟨h0, h1⟩ := hy
    have hs : y ^ 2 ≤ 1 / 4 := by nlinarith
    have h4 : (15 / 4 : ℝ) ≤ 4 - y ^ 2 := by linarith
    have hp5 : (741 : ℝ) ≤ (4 - y ^ 2) ^ 5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 4) h4 5
      have hc : (741 : ℝ) ≤ (15 / 4 : ℝ) ^ 5 := by norm_num
      exact hc.trans h
    have hden : (2223 : ℝ) ≤ 3 * (4 - y ^ 2) ^ 5 * (1 + y ^ 2) := by
      have hnn : 0 ≤ (4 - y ^ 2) ^ 5 := by positivity
      nlinarith [sq_nonneg y]
    dsimp only [v]
    constructor
    · exact div_nonneg (by positivity) (by linarith only [hden])
    · rw [div_le_iff₀ (by linarith only [hden])]
      have hnum : 71 * y ^ 4 + 2776 * y ^ 2 + 12080 ≤ 13000 := by
        have h4le : y ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg y]
        nlinarith only [hs, h4le]
      have hcoeff : 71 * y ^ 4 + 2776 * y ^ 2 + 12080 ≤ 7 * (3 * (4 - y ^ 2) ^ 5 * (1 + y ^ 2)) := by
        linarith only [hnum, hden]
      nlinarith only [mul_le_mul_of_nonneg_left hcoeff (pow_nonneg h0 6)]
  have hz : d 0 - g 0 = 0 := by norm_num [d, g]
  constructor
  · exact nonneg_on_half hz hd (fun y hy => (hb y hy).1) hx hx1
  · apply sub_nonneg.mp
    apply nonneg_on_half (f := fun y => y ^ 7 - (d y - g y))
      (g := fun y => 7 * y ^ 6 - v y) (by rw [hz]; norm_num) _ _ hx hx1
    · intro y hy
      exact (hasDerivAt_pow 7 y).sub (hd y hy)
    · exact fun y hy => sub_nonneg.mpr (hb y hy).2

private lemma phaseConst_sixth_order_bounds (n : ℕ) (hn : 2 ≤ n) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let T := fun t : ℝ => 5 / (24 * (t + 1 / 2) ^ 2) - 19 / (192 * (t + 1 / 2) ^ 4)
    T (n : ℝ) ≤ angleSum n - Real.log ((n : ℝ) + 1 / 2) - c ∧
    angleSum n - Real.log ((n : ℝ) + 1 / 2) - c ≤ T (n : ℝ) + 1 / (6 * (n : ℝ) ^ 6) := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  let T : ℝ → ℝ := fun t => 5 / (24 * (t + 1 / 2) ^ 2) - 19 / (192 * (t + 1 / 2) ^ 4)
  have hsplit := ArctanR2H2Phase.phaseConst_eq_sub_tsum n
  dsimp only at hsplit
  have htail_eq : angleSum n - Real.log ((n : ℝ) + 1 / 2) - c =
      ∑' k : ℕ, d (1 / (((n + k : ℕ) : ℝ) + 1)) := by
    dsimp only [c]; linarith only [hsplit]
  change T (n : ℝ) ≤ angleSum n - Real.log ((n : ℝ) + 1 / 2) - c ∧
    angleSum n - Real.log ((n : ℝ) + 1 / 2) - c ≤ T (n : ℝ) + 1 / (6 * (n : ℝ) ^ 6)
  rw [htail_eq]
  have hsum : Summable (fun k : ℕ => d (1 / (((n + k : ℕ) : ℝ) + 1))) := by
    have h := (ArctanR2H2Phase.phaseDefect_summable).comp_injective (add_left_injective n)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hstep (k : ℕ) :
      0 ≤ d (1 / (((n + k : ℕ) : ℝ) + 1)) - (T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ))) ∧
      d (1 / (((n + k : ℕ) : ℝ) + 1)) - (T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ))) ≤
        (1 / ((n : ℝ) + (k : ℝ) + 1)) ^ 7 := by
    have hu : (0 : ℝ) < (n : ℝ) + (k : ℝ) + 1 := by positivity
    have hx0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + (k : ℝ) + 1) := by positivity
    have hx1 : 1 / ((n : ℝ) + (k : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hu (by norm_num)]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hloc := midpoint_local_bound_k2 hx0 hx1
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
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 4) =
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
      T (n : ℝ) - T ((n : ℝ) + N) ≤ ∑ k ∈ range N, d (1 / (((n + k : ℕ) : ℝ) + 1)) ∧
      ∑ k ∈ range N, d (1 / (((n + k : ℕ) : ℝ) + 1)) ≤
        T (n : ℝ) - T ((n : ℝ) + N) + 1 / (6 * (n : ℝ) ^ 6) - 1 / (6 * ((n : ℝ) + N) ^ 6) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      obtain ⟨hs0, hs1⟩ := hstep N
      have hu : (0 : ℝ) < (n : ℝ) + (N : ℝ) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      have hpow7 : (1 / ((n : ℝ) + (N : ℝ) + 1)) ^ 7 ≤
          1 / (6 * ((n : ℝ) + (N : ℝ)) ^ 6) - 1 / (6 * ((n : ℝ) + (N : ℝ) + 1) ^ 6) := by
        apply sub_nonneg.mp
        field_simp
        ring_nf
        positivity
      have hcast : (n : ℝ) + ((N + 1 : ℕ) : ℝ) = (n : ℝ) + (N : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hs0 hs1 ⊢
      constructor <;> linarith only [ih.1, ih.2, hs0, hs1, hpow7]
  have hbase : Tendsto (fun N : ℕ => (n : ℝ) + (N : ℝ) + 1 / 2) atTop atTop :=
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have hT0 : Tendsto (fun N : ℕ => T ((n : ℝ) + N)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => 5 / (24 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hbase).const_mul_atTop (by norm_num))
    have h4 : Tendsto (fun N : ℕ => 19 / (192 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hbase).const_mul_atTop (by norm_num))
    simpa only [sub_zero] using h2.sub h4
  have herr0 : Tendsto (fun N : ℕ => 1 / (6 * ((n : ℝ) + (N : ℝ)) ^ 6)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (n : ℝ) + (N : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp h1).const_mul_atTop (by norm_num))
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hlo_lim : Tendsto (fun N : ℕ => T (n : ℝ) - T ((n : ℝ) + N)) atTop (𝓝 (T (n : ℝ))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hT0
  have hhi_lim : Tendsto (fun N : ℕ => T (n : ℝ) - T ((n : ℝ) + N) + 1 / (6 * (n : ℝ) ^ 6) -
      1 / (6 * ((n : ℝ) + (N : ℝ)) ^ 6)) atTop (𝓝 (T (n : ℝ) + 1 / (6 * (n : ℝ) ^ 6))) := by
    have h := (((tendsto_const_nhds (x := T (n : ℝ))).sub hT0).add
      (tendsto_const_nhds (x := 1 / (6 * (n : ℝ) ^ 6)))).sub herr0
    simpa only [sub_zero, add_zero] using h
  exact ⟨le_of_tendsto_of_tendsto hlo_lim htsum (Eventually.of_forall fun N => (hfin N).1),
    le_of_tendsto_of_tendsto htsum hhi_lim (Eventually.of_forall fun N => (hfin N).2)⟩

private lemma exp_ge_sixteen_pow6 {n : ℕ} (hn : 2 ^ 256 ≤ n) : 16 * n ^ 6 ≤ 2 ^ (n / 8) := by
  have aux (k : ℕ) (hk : 64 ≤ k) : 16 * (8 * (k + 1)) ^ 6 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      have h2 : (k + 2) ^ 6 ≤ 2 * (k + 1) ^ 6 := by
        have hk1 : 64 ≤ k := hk
        have hstep : 100 * (k + 2) ^ 2 ≤ 104 * (k + 1) ^ 2 := by nlinarith only [hk1]
        have h3 : (100 * (k + 2) ^ 2) ^ 3 ≤ (104 * (k + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hstep 3
        have hc : 104 ^ 3 ≤ 2 * 100 ^ 3 := by decide
        have hpow_l : (100 * (k + 2) ^ 2) ^ 3 = 100 ^ 3 * (k + 2) ^ 6 := by ring
        have hpow_r : (104 * (k + 1) ^ 2) ^ 3 = 104 ^ 3 * (k + 1) ^ 6 := by ring
        rw [hpow_l, hpow_r] at h3
        have h4 : 100 ^ 3 * (k + 2) ^ 6 ≤ 100 ^ 3 * (2 * (k + 1) ^ 6) := by
          have := Nat.mul_le_mul_right ((k + 1) ^ 6) hc
          linarith only [h3, this]
        exact Nat.le_of_mul_le_mul_left h4 (by decide)
      have hmul : 16 * (8 * (k + 1 + 1)) ^ 6 = 16 * 8 ^ 6 * (k + 2) ^ 6 := by ring
      have hmul' : 16 * (8 * (k + 1)) ^ 6 = 16 * 8 ^ 6 * (k + 1) ^ 6 := by ring
      nlinarith only [ih, h2, hmul, hmul']
  have hle : n ≤ 8 * (n / 8 + 1) := by omega
  have h6 : n ^ 6 ≤ (8 * (n / 8 + 1)) ^ 6 := Nat.pow_le_pow_left hle 6
  exact (Nat.mul_le_mul_left 16 h6).trans (aux (n / 8) (by omega))

private lemma exp_cubic_bounds {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 + δ + δ ^ 2 / 2 ≤ Real.exp δ ∧ Real.exp δ ≤ 1 + δ + δ ^ 2 / 2 + δ ^ 3 := by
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
  constructor
  · apply sub_nonneg.mp
    refine nonneg_on_half (f := fun x => Real.exp x - (1 + x + x ^ 2 / 2))
      (g := fun x => Real.exp x - (1 + x)) (by norm_num) (fun x _ => ?_) (fun x _ => ?_) h0 h1
    · have hpoly : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2) (1 + x) x := by
        have h := (((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2))
        exact h.congr_deriv (by ring)
      exact (Real.hasDerivAt_exp x).sub hpoly
    · linarith only [Real.add_one_le_exp x]
  · apply sub_nonneg.mp
    refine nonneg_on_half (f := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 - Real.exp x)
      (g := fun x => 1 + x + 3 * x ^ 2 - Real.exp x) (by norm_num) (fun x _ => ?_) (fun x hx => ?_) h0 h1
    · have hpoly : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2 + z ^ 3) (1 + x + 3 * x ^ 2) x := by
        have h := ((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
          (hasDerivAt_pow 3 x))
        exact h.congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp x)
    · linarith only [hquad x hx, sq_nonneg x]

/-- Quintic-precision phase pinning above 2^256:
|t - (n + 1/2 + 5/(24*(n + 1/2)) - 89/(1152*(n + 1/2)^3))| < 1 / n^5. -/
theorem phase_quintic_pin {k : ℕ} {m : ℤ} :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 256 ≤ n →
    2 ^ (n / 8) ≤ m.natAbs →
    |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 := by
  intro d c t n hn256 hmb hangle
  set u : ℝ := (n : ℝ) + 1 / 2
  have hn_big : (2 ^ 256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu_pos : (0 : ℝ) < u := by dsimp only [u]; positivity
  have hu_ge : (n : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_lt : u < 2 * (n : ℝ) := by dsimp only [u]; linarith only [hn_big]
  have hm6 : 16 * n ^ 6 ≤ m.natAbs := (exp_ge_sixteen_pow6 hn256).trans hmb
  have hmR : 16 * (n : ℝ) ^ 6 ≤ |(m : ℝ)| := by
    have h1 : (16 * (n : ℤ) ^ 6) ≤ |m| := by rw [← Int.natCast_natAbs]; exact_mod_cast hm6
    exact_mod_cast h1
  have hdist : |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / (16 * (n : ℝ) ^ 6) :=
    hangle.trans (one_div_le_one_div_of_le (by positivity) hmR)
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
  obtain ⟨hT_lo, hT_hi⟩ := phaseConst_sixth_order_bounds n (by omega)
  dsimp only at hT_lo hT_hi
  let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4)
  let δ : ℝ := (k : ℝ) * (Real.pi / 2) - c - Real.log u
  have hδ_lo : δ₀ - 1 / (16 * (n : ℝ) ^ 6) ≤ δ := by
    dsimp only [δ, δ₀, u]
    linarith only [hT_lo, hd_hi]
  have hδ_hi : δ ≤ δ₀ + 1 / (4 * (n : ℝ) ^ 6) := by
    dsimp only [δ, δ₀, u]
    have hcomb : 1 / (6 * (n : ℝ) ^ 6) + 1 / (16 * (n : ℝ) ^ 6) ≤ 1 / (4 * (n : ℝ) ^ 6) := by
      have : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
      field_simp; linarith
    linarith only [hT_hi, hd_lo, hcomb]
  have hu2_big : (1000 : ℝ) ≤ u ^ 2 := by nlinarith only [hn_big, hu_ge]
  have hn2_big : (1000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_big]
  have hn4_big : (1000 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    nlinarith only [hn2_big, h4]
  have hδ0_pos : 1 / (5 * u ^ 2) ≤ δ₀ := by
    dsimp only [δ₀]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have h1 : (1 / (5 * u ^ 2) + 19 / (192 * u ^ 4)) * (24 * u ^ 2) = 24 / 5 + 19 / (8 * u ^ 2) := by
      field_simp [hu_pos.ne']; ring
    rw [h1]
    have h2 : 19 / (8 * u ^ 2) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hu2_big]
    linarith only [h2]
  have hδ0_le : δ₀ ≤ 5 / (24 * u ^ 2) := by
    dsimp only [δ₀]
    have : (0 : ℝ) ≤ 19 / (192 * u ^ 4) := by positivity
    linarith
  have hδ_pos : 0 ≤ δ := by
    have h1 : 1 / (16 * (n : ℝ) ^ 6) ≤ 1 / (5 * u ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hu2 : u ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hu_lt, hu_pos]
      have h6 : (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
      nlinarith only [hu2, hn4_big, h6, sq_nonneg (n : ℝ)]
    linarith only [hδ_lo, hδ0_pos, h1]
  have hδ_le_q : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : 1 / (4 * (n : ℝ) ^ 6) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
      nlinarith only [hn4_big, h6, sq_nonneg (n : ℝ)]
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
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_cubic_bounds hδ_pos hδ_le_half
  have halg : u * (1 + δ₀ + δ₀ ^ 2 / 2) =
      u + 5 / (24 * u) - 89 / (1152 * u ^ 3) - 95 / (4608 * u ^ 5) + 361 / (73728 * u ^ 7) := by
    dsimp only [δ₀]
    field_simp [hu_pos.ne']
    ring
  have hδ0_nn : 0 ≤ δ₀ := le_trans (by positivity) hδ0_pos
  have hδ0_le_q : δ₀ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (n : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith only [hu_ge, hn_pos]
      nlinarith only [hsq]
    exact hδ0_le.trans h1
  have hδ_diff_abs : |δ - δ₀| ≤ 1 / (4 * (n : ℝ) ^ 6) := by
    rw [abs_le]
    constructor
    · have : 1 / (16 * (n : ℝ) ^ 6) ≤ 1 / (4 * (n : ℝ) ^ 6) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
        linarith
      linarith only [hδ_lo, this]
    · linarith only [hδ_hi]
  have hsq_diff : |δ ^ 2 / 2 - δ₀ ^ 2 / 2| ≤ 1 / (16 * (n : ℝ) ^ 6) := by
    have hfac : δ ^ 2 / 2 - δ₀ ^ 2 / 2 = (δ - δ₀) * ((δ + δ₀) / 2) := by ring
    rw [hfac, abs_mul]
    have hsum_nn : 0 ≤ (δ + δ₀) / 2 := by linarith only [hδ_pos, hδ0_nn]
    have hsum_le : |(δ + δ₀) / 2| ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      rw [abs_of_nonneg hsum_nn]; linarith only [hδ_le_q, hδ0_le_q]
    have hmul := mul_le_mul hδ_diff_abs hsum_le (abs_nonneg _) (by positivity)
    have hbound : 1 / (4 * (n : ℝ) ^ 6) * (1 / (4 * (n : ℝ) ^ 2)) ≤ 1 / (16 * (n : ℝ) ^ 6) := by
      have h1 : 1 / (4 * (n : ℝ) ^ 6) * (1 / (4 * (n : ℝ) ^ 2)) = 1 / (16 * (n : ℝ) ^ 8) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : (n : ℝ) ^ 8 = (n : ℝ) ^ 6 * (n : ℝ) ^ 2 := by ring
      nlinarith only [hn2_big, h8, pow_pos hn_pos 6]
    exact hmul.trans hbound
  have hδ_cube : δ ^ 3 ≤ 1 / (64 * (n : ℝ) ^ 6) := by
    have h := pow_le_pow_left₀ hδ_pos hδ_le_q 3
    have heq : (1 / (4 * (n : ℝ) ^ 2)) ^ 3 = 1 / (64 * (n : ℝ) ^ 6) := by ring
    linarith only [h, heq]
  have htail5 : 95 / (4608 * u ^ 5) ≤ 1 / (40 * (n : ℝ) ^ 5) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp5 : (n : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hn_pos.le hu_ge 5
    have hn5 : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    nlinarith only [hp5, hn5]
  have htail7 : 361 / (73728 * u ^ 7) ≤ 1 / (40 * (n : ℝ) ^ 5) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp5 : (n : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hn_pos.le hu_ge 5
    have h7 : u ^ 7 = u ^ 5 * u ^ 2 := by ring
    nlinarith only [hp5, hu2_big, h7, pow_pos hn_pos 5]
  obtain ⟨hsq_lo, hsq_hi⟩ := abs_le.mp hsq_diff
  have hu_mul_lo : -(1 / (4 * (n : ℝ) ^ 5)) < u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2)) := by
    have hcomb : -(1 / (8 * (n : ℝ) ^ 6)) ≤ (δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) := by
      have : 1 / (16 * (n : ℝ) ^ 6) + 1 / (16 * (n : ℝ) ^ 6) = 1 / (8 * (n : ℝ) ^ 6) := by ring
      linarith only [hδ_lo, hsq_lo, this]
    have h1 := mul_le_mul_of_nonneg_left hcomb hu_pos.le
    have h2 : u * (1 / (8 * (n : ℝ) ^ 6)) < 1 / (4 * (n : ℝ) ^ 5) := by
      have hmul := mul_lt_mul_of_pos_right hu_lt (show (0 : ℝ) < 1 / (8 * (n : ℝ) ^ 6) by positivity)
      have heq : 2 * (n : ℝ) * (1 / (8 * (n : ℝ) ^ 6)) = 1 / (4 * (n : ℝ) ^ 5) := by
        field_simp [hn_pos.ne']; ring
      linarith only [hmul, heq]
    linarith only [h1, h2]
  have hu_mul_hi : u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + δ ^ 3) < 3 / (4 * (n : ℝ) ^ 5) := by
    have hcomb : (δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + δ ^ 3 ≤ 21 / (64 * (n : ℝ) ^ 6) := by
      have : 1 / (4 * (n : ℝ) ^ 6) + 1 / (16 * (n : ℝ) ^ 6) + 1 / (64 * (n : ℝ) ^ 6) =
          21 / (64 * (n : ℝ) ^ 6) := by ring
      linarith only [hδ_hi, hsq_hi, hδ_cube, this]
    have h1 := mul_le_mul_of_nonneg_left hcomb hu_pos.le
    have h2 : u * (21 / (64 * (n : ℝ) ^ 6)) < 3 / (4 * (n : ℝ) ^ 5) := by
      have hmul := mul_lt_mul_of_pos_right hu_lt (show (0 : ℝ) < 21 / (64 * (n : ℝ) ^ 6) by positivity)
      have heq : 2 * (n : ℝ) * (21 / (64 * (n : ℝ) ^ 6)) = 21 / (32 * (n : ℝ) ^ 5) := by
        field_simp [hn_pos.ne']; ring
      have hlt : 21 / (32 * (n : ℝ) ^ 5) < 3 / (4 * (n : ℝ) ^ 5) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
        linarith
      linarith only [hmul, heq, hlt]
    linarith only [h1, h2]
  have hlower : u + 5 / (24 * u) - 89 / (1152 * u ^ 3) - 1 / (n : ℝ) ^ 5 < t := by
    have h1 : u * (1 + δ + δ ^ 2 / 2) ≤ t := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_lo hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2) + u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2)) := by ring
    have h361_pos : (0 : ℝ) ≤ 361 / (73728 * u ^ 7) := by positivity
    have hsum : 1 / (4 * (n : ℝ) ^ 5) + 1 / (40 * (n : ℝ) ^ 5) < 1 / (n : ℝ) ^ 5 := by
      have : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
      field_simp; linarith
    linarith only [h1, hsplit, halg, hu_mul_lo, htail5, h361_pos, hsum]
  have hupper : t < u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 1 / (n : ℝ) ^ 5 := by
    have h1 : t ≤ u * (1 + δ + δ ^ 2 / 2 + δ ^ 3) := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_hi hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2) + u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + δ ^ 3) := by ring
    have h95_pos : (0 : ℝ) ≤ 95 / (4608 * u ^ 5) := by positivity
    have hsum : 3 / (4 * (n : ℝ) ^ 5) + 1 / (40 * (n : ℝ) ^ 5) < 1 / (n : ℝ) ^ 5 := by
      have : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
      field_simp; linarith
    linarith only [h1, hsplit, halg, hu_mul_hi, htail7, h95_pos, hsum]
  rw [abs_lt]
  constructor <;> linarith only [hlower, hupper]

end ArctanR2H2Tail512

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1

open Arxiv.«2607.05739» Finset

/-- Finite exclusion of all half-periods 114 <= k <= 226 (covering all unsigned 512-bit
integers 2^256 <= n < 2^512). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 114 ≤ k → k ≤ 226 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 256 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)))| < 1 / (n : ℝ) ^ 3 →
    False

/-- Sharpened tail above 2^512 (k >= 227), carrying quintic-precision phase pinning, the exact
arctan angle equation, all-2-power quotient congruences, exact 2-adic valuation of A n,
kernel divisibility, all-inert-modulus quotient congruences, and all signed prime-power tests. -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 227 ≤ k →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 512 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    (A n).natAbs.factorization 2 = (n + 1) / 4 →
    ∀ m : ℤ, 2 ^ (n / 8) ≤ m.natAbs →
      angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ)) →
      ((kernel n : ℤ) ∣ (1 + m ^ 2)) →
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

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk114
  dsimp only
  intro hn256 hodd hcubic hinert m hmb hangle _hmod4 hinert_q hcert hm
  by_cases hle : k ≤ 226
  · exact h1 k hk114 hle hn256 hodd hcubic
  · have hk227 : 227 ≤ k := by omega
    have hn512 : 2 ^ 512 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
        ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
          (1 / ((r : ℝ) + 1))))⌋₊ := ArctanR2H2Tail512.n_ge_two_pow_512 hk227
    have hquintic := ArctanR2H2Tail512.phase_quintic_pin hn256 hmb hangle
    have hang_eq := ArctanR2H2Tail512.angle_eq_arctan_inv hmb hn256 hangle hm
    have hker := ArctanR2H2Tail512.kernel_dvd_one_add_sq hm
    have hpow2 : ∀ r : ℕ, 1 ≤ r →
        let q := 2 ^ r
        let rem := ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
          ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
            (1 / ((r : ℝ) + 1))))⌋₊ % (2 * q)
        let s := (rem + 1) / 4
        (((A rem / (2 : ℤ) ^ s : ℤ) : ZMod q) * (m : ZMod q) =
          ((B rem / (2 : ℤ) ^ s : ℤ) : ZMod q)) :=
      fun r hr => ArctanR2H2Tail512.pow_two_mod_quotient hm hr
    exact h2 k hk227 hn512 hodd hquintic hinert (ArctanR2H2Tail512.val_two_A _) m hmb hang_eq hker hpow2 hinert_q hcert hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1
