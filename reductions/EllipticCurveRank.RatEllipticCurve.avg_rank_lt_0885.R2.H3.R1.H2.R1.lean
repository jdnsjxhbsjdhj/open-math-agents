import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.PID
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2

Decomposes the negligibility of the special locus (A = 0 or B = 0, i.e., j in {0, 1728})
at scale H^(5/6) into four independent pillars:
1. H1: Pointwise polynomial bound on |E(Q)/5E(Q)| on the j = 1728 family E : y^2 = x^3 + A*x
   (E.B = 0), giving O(H^(7/12)) = o(H^(5/6)) over O(H^(1/3)) curves.
2. H2: Mordell-Weil finite generation and 3-isogeny descent bound on the j = 0 family
   E : y^2 = x^3 + B (E.A = 0) in terms of the 3-torsion of the class groups of Q(sqrt(B))
   and Q(sqrt(-3*B)).
3. H3: Davenport-Heilbronn L^1 average bound on 3-torsion of quadratic class groups
   sum_{|d| <= X, d squarefree} |Cl(Q(sqrt(d)))[3]| <= C * X.
4. H4: Ellenberg-Venkatesh L^infty pointwise bound on 3-torsion of quadratic class groups
   |Cl(Q(sqrt(d)))[3]| <= C * |d|^(67/200) (exponent 1/3 + 1/600).

Unconditionally proved inside this file:
- Partition of the special locus into disjoint j = 1728 (B = 0) and j = 0 (A = 0) strata.
- O(H^(7/12)) bound for the B = 0 stratum from H1.
- Trivial 5-torsion E(Q)[5] = {0} on the A = 0 family (via the 5-division polynomial) and
  exact identity |E(Q)/5E(Q)| = 5^rank(E).
- Squarefree decomposition n = sqfreePart(n) * m^2 and prime-factor divisor bound
  K^omega(n) <= C * n^delta for every delta > 0.
- Telescoping Abel summation lifting the L^1 bound H3 on squarefree d to
  sum_{1 <= |n| <= X} quadCl3(sqfreePart(n)) <= 2 * C * X.
- Holder interpolation via 5^15 <= 3^22 combining H2, H3, H4 to bound the A = 0 stratum by
  O(H^(14873/18000)) = o(H^(5/6)).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine Filter Finset
open scoped BigOperators Classical

private noncomputable def quadCl3 (d : ℤ) : ℕ :=
  if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
    letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
    Nat.card {c : ClassGroup (NumberField.RingOfIntegers
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // c ^ 3 = 1}
  else 1

private def sqfreePart (n : ℤ) : ℤ :=
  Int.sign n *
    (∏ p ∈ n.natAbs.primeFactors.filter (fun p => Odd (n.natAbs.factorization p)), (p : ℤ))

private lemma no_rat_root_psi5 (u : ℚ) :
    5 * u ^ 4 + 380 * u ^ 3 - 240 * u ^ 2 - 1600 * u - 256 ≠ 0 := by
  intro hu
  set p : ℤ := u.num
  set q : ℤ := (u.den : ℤ)
  have hq_nat : u.den ≠ 0 := u.den_ne_zero
  have hq_rat : (q : ℚ) ≠ 0 := by
    dsimp only [q]
    exact_mod_cast hq_nat
  have hu_eq : u = (p : ℚ) / (q : ℚ) := by
    simpa [p, q] using u.num_div_den.symm
  rw [hu_eq] at hu
  have hmul :
      ((5 * p ^ 4 + 380 * p ^ 3 * q - 240 * p ^ 2 * q ^ 2 - 1600 * p * q ^ 3 -
        256 * q ^ 4 : ℤ) : ℚ) = 0 := by
    push_cast
    have h0 : (5 * ((p : ℚ) / (q : ℚ)) ^ 4 + 380 * ((p : ℚ) / (q : ℚ)) ^ 3 -
        240 * ((p : ℚ) / (q : ℚ)) ^ 2 - 1600 * ((p : ℚ) / (q : ℚ)) - 256) * (q : ℚ) ^ 4 = 0 := by
      rw [hu, zero_mul]
    field_simp [hq_rat] at h0
    linarith
  have hint :
      5 * p ^ 4 + 380 * p ^ 3 * q - 240 * p ^ 2 * q ^ 2 - 1600 * p * q ^ 3 - 256 * q ^ 4 = 0 :=
    Int.cast_eq_zero.mp hmul
  have h5_prime : Nat.Prime 5 := by decide
  have h5q4_int : (5 : ℤ) ∣ 256 * q ^ 4 :=
    ⟨p ^ 4 + 76 * p ^ 3 * q - 48 * p ^ 2 * q ^ 2 - 320 * p * q ^ 3, by linarith⟩
  have h5q4_nat : 5 ∣ 256 * u.den ^ 4 := by
    have : ((5 : ℕ) : ℤ) ∣ ((256 * u.den ^ 4 : ℕ) : ℤ) := by
      push_cast
      exact h5q4_int
    exact Int.ofNat_dvd.mp this
  have h5_den : 5 ∣ u.den := by
    rcases h5_prime.dvd_mul.mp h5q4_nat with h256 | hpow
    · omega
    · exact h5_prime.dvd_of_dvd_pow hpow
  rcases h5_den with ⟨k, hk⟩
  have hq_eq : q = 5 * (k : ℤ) := by
    dsimp only [q]
    exact_mod_cast hk
  have h5p4_int : (5 : ℤ) ∣ p ^ 4 := by
    refine ⟨-76 * p ^ 3 * (k : ℤ) + 240 * p ^ 2 * (k : ℤ) ^ 2 +
      8000 * p * (k : ℤ) ^ 3 + 6400 * (k : ℤ) ^ 4, ?_⟩
    rw [hq_eq] at hint
    linarith
  have h5p4_nat : 5 ∣ u.num.natAbs ^ 4 := by
    have hd := Int.natAbs_dvd_natAbs.mpr h5p4_int
    change 5 ∣ (p ^ 4).natAbs at hd
    simpa only [p, Int.natAbs_pow] using hd
  have h5_num : 5 ∣ u.num.natAbs := h5_prime.dvd_of_dvd_pow h5p4_nat
  have h5_gcd : 5 ∣ Nat.gcd u.num.natAbs u.den := Nat.dvd_gcd h5_num ⟨k, hk⟩
  have hcop : Nat.gcd u.num.natAbs u.den = 1 := u.reduced.gcd_eq_one
  rw [hcop] at h5_gcd
  omega

private lemma five_torsion_eq_zero (E : RatEllipticCurve) (hA : E.A = 0) :
    ∀ P : E.toWeierstrass.Point, (5 : ℤ) • P = 0 → P = 0 := by
  set W := E.toWeierstrass
  set B : ℚ := (E.B : ℚ)
  have hB_int_ne : E.B ≠ 0 := by
    intro hB0
    have hΔ := E.Δ_ne_zero
    rw [hA, hB0] at hΔ
    exact hΔ (by norm_num)
  have hB_ne : B ≠ 0 := Int.cast_ne_zero.mpr hB_int_ne
  have ha1 : W.a₁ = 0 := rfl
  have ha2 : W.a₂ = 0 := rfl
  have ha3 : W.a₃ = 0 := rfl
  have ha4 : W.a₄ = 0 := by simp [W, toWeierstrass, hA]
  have ha6 : W.a₆ = B := rfl
  intro P h5
  cases P with
  | zero => rfl
  | some x y hns =>
    exfalso
    set P : W.Point := Point.some x y hns
    have hP_ne : P ≠ 0 := Point.some_ne_zero hns
    have heq : y ^ 2 = x ^ 3 + B := by
      have h1 := hns.1
      rw [equation_iff] at h1
      simp only [ha1, ha2, ha3, ha4, ha6] at h1
      linarith
    have heq2 : y ^ 4 = (x ^ 3 + B) ^ 2 := by
      linear_combination (y ^ 2 + x ^ 3 + B) * heq
    have hnegY : ∀ u v : ℚ, W.negY u v = -v := by
      intro u v
      simp [negY, ha1, ha3]
    have hy_ne : y ≠ 0 := by
      intro hy0
      have h2P0 : P + P = 0 := Point.add_self_of_Y_eq (by rw [hnegY, hy0]; ring)
      have h5_eq : (5 : ℤ) • P = (P + P) + (P + P) + P := by
        have : (5 : ℤ) = 2 + 2 + 1 := by norm_num
        rw [this, add_zsmul, add_zsmul, two_zsmul, one_zsmul]
      rw [h5_eq, h2P0, add_zero, zero_add] at h5
      exact hP_ne h5
    have hy_ne_neg : y ≠ W.negY x y := by
      rw [hnegY]
      intro h
      exact hy_ne (by linarith)
    set ℓ₂ : ℚ := W.slope x x y y
    set x₂ : ℚ := W.addX x x ℓ₂
    set y₂ : ℚ := W.addY x x y ℓ₂
    have h2P : P + P = Point.some x₂ y₂ (nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2) :=
      Point.add_self_of_Y_ne hy_ne_neg
    have hℓ₂ : ℓ₂ = 3 * x ^ 2 / (2 * y) := by
      dsimp only [ℓ₂]
      rw [slope_of_Y_ne rfl hy_ne_neg, hnegY, ha1, ha2, ha4]
      ring
    have hx₂ : x₂ = x * (x ^ 3 - 8 * B) / (4 * y ^ 2) := by
      have hdef : x₂ = ℓ₂ ^ 2 - 2 * x := by
        dsimp only [x₂, addX]
        rw [ha1, ha2]
        ring
      rw [hdef, hℓ₂]
      have h4y2 : (4 * y ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy_ne)
      apply (mul_left_inj' h4y2).mp
      have hlhs : ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) * (4 * y ^ 2) = 9 * x ^ 4 - 8 * x * y ^ 2 := by
        field_simp [hy_ne]
        ring
      rw [hlhs, div_mul_cancel₀ _ h4y2]
      linear_combination -8 * x * heq
    have hy₂ : y₂ = (x ^ 6 + 20 * B * x ^ 3 - 8 * B ^ 2) / (8 * y ^ 3) := by
      have hdef : y₂ = -(ℓ₂ * (x₂ - x) + y) := by
        dsimp only [y₂, addY, negAddY]
        rw [hnegY]
      rw [hdef, hℓ₂, hx₂]
      have h8y3 : (8 * y ^ 3 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy_ne)
      apply (mul_left_inj' h8y3).mp
      have hlhs :
          -(3 * x ^ 2 / (2 * y) * (x * (x ^ 3 - 8 * B) / (4 * y ^ 2) - x) + y) * (8 * y ^ 3) =
            -3 * x ^ 6 + 24 * B * x ^ 3 + 12 * x ^ 3 * y ^ 2 - 8 * y ^ 4 := by
        field_simp [hy_ne]
        ring
      rw [hlhs, div_mul_cancel₀ _ h8y3]
      linear_combination -8 * heq2 + 12 * x ^ 3 * heq
    have hx_ne_x₂ : x ≠ x₂ := by
      intro hxx
      have hor := Point.X_eq_iff (h₁ := hns)
        (h₂ := nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2) |>.mp hxx
      rcases hor with hEq | hNeg
      · have hP2 : P = P + P := by
          rw [h2P]
          exact hEq
        have hP0 : P = 0 := by
          have : P + 0 = P + P := by rw [add_zero]; exact hP2
          exact (add_left_cancel this).symm
        exact hP_ne hP0
      · have h3P0 : (3 : ℤ) • P = 0 := by
          have hPneg : P = -(P + P) := by
            rw [h2P]
            exact hNeg
          have h3eq : (3 : ℤ) • P = P + (P + P) := by
            have : (3 : ℤ) = 1 + 2 := by norm_num
            rw [this, add_zsmul, one_zsmul, two_zsmul]
          rw [h3eq]
          nth_rw 1 [hPneg]
          rw [neg_add_cancel]
        have hP0 : P = 0 := by
          have hlin : P = (2 : ℤ) • ((3 : ℤ) • P) - (5 : ℤ) • P := by
            rw [← mul_zsmul]
            have : (2 : ℤ) * 3 = 1 + 5 := by norm_num
            rw [this, add_zsmul, one_zsmul, add_sub_cancel_right]
          rw [hlin, h3P0, h5, zsmul_zero, sub_zero]
        exact hP_ne hP0
    have hxy₃ : ¬ (x = x₂ ∧ y = W.negY x₂ y₂) := fun h => hx_ne_x₂ h.1
    set ℓ₃ : ℚ := W.slope x x₂ y y₂
    set x₃ : ℚ := W.addX x x₂ ℓ₃
    have h3P : P + (P + P) =
        Point.some x₃ (W.addY x x₂ y ℓ₃)
          (nonsingular_add hns (nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2) hxy₃) := by
      rw [h2P]
      exact Point.add_some hxy₃
    have h3eq_neg2 : P + (P + P) = -(P + P) := by
      refine eq_neg_of_add_eq_zero_left ?_
      have h5_eq : (5 : ℤ) • P = (P + (P + P)) + (P + P) := by
        have : (5 : ℤ) = (1 + 2) + 2 := by norm_num
        rw [this, add_zsmul, add_zsmul, one_zsmul, two_zsmul]
      rw [← h5_eq]
      exact h5
    have hx₃_eq_x₂ : x₃ = x₂ := by
      rw [h3P, h2P, Point.neg_some] at h3eq_neg2
      exact (Point.some.inj h3eq_neg2).1
    have hx_sub_x₂ : x - x₂ = 3 * x * (x ^ 3 + 4 * B) / (4 * y ^ 2) := by
      rw [hx₂]
      field_simp [hy_ne]
      linear_combination 4 * x * heq
    have hx_sub_ne : x - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne_x₂
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h0 : x - x₂ = 0 := by rw [hx_sub_x₂, hx0]; ring
      exact hx_sub_ne h0
    have hx4B_ne : x ^ 3 + 4 * B ≠ 0 := by
      intro h4
      have h0 : x - x₂ = 0 := by rw [hx_sub_x₂, h4]; ring
      exact hx_sub_ne h0
    have hy_sub_y₂ : y - y₂ = (7 * x ^ 6 - 4 * B * x ^ 3 + 16 * B ^ 2) / (8 * y ^ 3) := by
      rw [hy₂]
      field_simp [hy_ne]
      linear_combination 8 * heq2
    have hℓ₃ : ℓ₃ = (7 * x ^ 6 - 4 * B * x ^ 3 + 16 * B ^ 2) / (6 * x * y * (x ^ 3 + 4 * B)) := by
      dsimp only [ℓ₃]
      rw [slope_of_X_ne hx_ne_x₂, hy_sub_y₂, hx_sub_x₂]
      field_simp [hy_ne, hx_ne, hx4B_ne]
      ring
    have hpsi5 :
        5 * x ^ 12 + 380 * B * x ^ 9 - 240 * B ^ 2 * x ^ 6 - 1600 * B ^ 3 * x ^ 3 -
          256 * B ^ 4 = 0 := by
      have hdiff : x₃ - x₂ = 0 := sub_eq_zero.mpr hx₃_eq_x₂
      dsimp only [x₃, addX] at hdiff
      rw [ha1, ha2, hℓ₃, hx₂] at hdiff
      have hdiff' :
          4 * (7 * x ^ 6 - 4 * B * x ^ 3 + 16 * B ^ 2) ^ 2 -
            144 * x ^ 3 * y ^ 2 * (x ^ 3 + 4 * B) ^ 2 -
            72 * x ^ 3 * (x ^ 3 + 4 * B) ^ 2 * (x ^ 3 - 8 * B) = 0 := by
        have h0 := hdiff
        field_simp [hy_ne, hx_ne, hx4B_ne] at h0
        linarith
      linear_combination (-(1 / 4 : ℚ)) * hdiff' - 36 * x ^ 3 * (x ^ 3 + 4 * B) ^ 2 * heq
    set u : ℚ := x ^ 3 / B
    have hu : 5 * u ^ 4 + 380 * u ^ 3 - 240 * u ^ 2 - 1600 * u - 256 = 0 := by
      dsimp only [u]
      field_simp [hB_ne]
      linarith
    exact no_rat_root_psi5 u hu

private lemma finite_torsion_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (Submodule.torsion ℤ G) := by
  classical
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  have hfg : T.FG := IsNoetherian.noetherian T
  have : Module.Finite ℤ T := Module.Finite.iff_fg.mpr hfg
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ T)
  have hkill : ∀ x : T, ∃ m : ℕ, 0 < m ∧ (m : ℤ) • x = 0 := by
    intro x
    obtain ⟨a, ha⟩ := x.2
    have ha_ne : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
    refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr ha_ne, ?_⟩
    apply Subtype.ext
    change ((a : ℤ).natAbs : ℤ) • x.1 = 0
    have ha' : (a : ℤ) • x.1 = 0 := ha
    rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
    · rw [← hpos]
      exact ha'
    · have hneg' : ((a : ℤ).natAbs : ℤ) = -(a : ℤ) := by linarith
      rw [hneg', neg_smul, ha', neg_zero]
  choose m hm_pos hm_kill using hkill
  let M : ℕ := ∏ x ∈ s, m x
  have hM_pos : 0 < M := Finset.prod_pos fun x _ => hm_pos x
  have hM_kill : ∀ x ∈ s, (M : ℤ) • x = 0 := by
    intro x hx
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem m hx
    have hdZ : (M : ℤ) = (d : ℤ) * (m x : ℤ) := by
      have : M = d * m x := by dsimp only [M]; rw [hd, mul_comm]
      exact_mod_cast this
    rw [hdZ, mul_smul, hm_kill x, smul_zero]
  let f : (s → Fin M) → T := fun c => ∑ x : s, (c x : ℤ) • x.1
  refine Finite.of_surjective f ?_
  intro y
  have hy : y ∈ Submodule.span ℤ (s : Set T) := by rw [hs]; trivial
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hy
  let c : s → Fin M := fun x => ⟨(g x.1 % (M : ℤ)).toNat, by
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have h1 : 0 ≤ g x.1 % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
    have h2 : g x.1 % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_z
    omega⟩
  refine ⟨c, ?_⟩
  dsimp only [f]
  have hterm : ∀ x : s, (c x : ℤ) • x.1 = g x.1 • x.1 := by
    intro x
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hrem : (c x : ℤ) = g x.1 % (M : ℤ) := by
      change (((g x.1 % (M : ℤ)).toNat : ℕ) : ℤ) = g x.1 % (M : ℤ)
      have h1 : 0 ≤ g x.1 % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
      omega
    have hdiv : g x.1 = (M : ℤ) * (g x.1 / (M : ℤ)) + g x.1 % (M : ℤ) :=
      (Int.mul_ediv_add_emod (g x.1) (M : ℤ)).symm
    calc (c x : ℤ) • x.1
        = (g x.1 % (M : ℤ)) • x.1 := by rw [hrem]
      _ = ((M : ℤ) * (g x.1 / (M : ℤ)) + g x.1 % (M : ℤ)) • x.1 := by
          rw [add_smul, mul_smul, smul_comm, hM_kill x.1 x.2, smul_zero, zero_add]
      _ = g x.1 • x.1 := by rw [← hdiv]
  calc ∑ x : s, (c x : ℤ) • x.1
      = ∑ x : s, g x.1 • x.1 := Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ x ∈ s, g x • x := Finset.sum_coe_sort s (fun x => g x • x)
    _ = y := hg

private lemma card_quot_five_eq_five_pow_finrank (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    (htors : ∀ g : G, (5 : ℤ) • g = 0 → g = 0) :
    Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) =
      5 ^ Module.finrank ℤ G := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  have hT_fin : Finite T := finite_torsion_of_finite G
  let F := G ⧸ T
  have : Module.Finite ℤ F := inferInstance
  have : Module.IsTorsionFree ℤ F := Submodule.QuotientTorsion.instIsTorsionFree
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ F
  have hr : r = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin r) ℤ F := Module.finBasis ℤ F
  let φ : G →ₗ[ℤ] (Fin r → ZMod 5) :=
    { toFun := fun g i => (b.equivFun (T.mkQ g) i : ZMod 5)
      map_add' := fun g₁ g₂ => by
        ext i
        simp only [map_add, Pi.add_apply, Int.cast_add]
      map_smul' := fun c g => by
        ext i
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul,
          RingHom.id_apply] }
  have h5z : (5 : ZMod 5) = 0 := by decide
  have hker : N ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change (φ ((5 : ℤ) • g)) i = 0
    rw [φ.map_smul]
    simp [zsmul_eq_mul, h5z]
  let ψ : (G ⧸ N) →ₗ[ℤ] (Fin r → ZMod 5) := N.liftQ φ hker
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨g, hg⟩ := T.mkQ_surjective (b.equivFun.symm (fun i => ((v i).val : ℤ)))
    refine ⟨N.mkQ g, ?_⟩
    change φ g = v
    ext i
    change (b.equivFun (T.mkQ g) i : ZMod 5) = v i
    rw [hg, b.equivFun.apply_symm_apply]
    exact ZMod.natCast_zmod_val (v i)
  have h5T_surj : Function.Surjective (fun t : T => (5 : ℤ) • t) := by
    rw [← Finite.injective_iff_surjective]
    intro t₁ t₂ hEq
    have hsub : (5 : ℤ) • (t₁.1 - t₂.1) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact congrArg Subtype.val hEq
    exact Subtype.ext (sub_eq_zero.mp (htors _ hsub))
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := N.mkQ_surjective x
    rw [LinearMap.mem_ker] at hx
    have hφg : φ g = 0 := hx
    have hdvd : ∀ i : Fin r, (5 : ℤ) ∣ b.equivFun (T.mkQ g) i := by
      intro i
      have hi : (b.equivFun (T.mkQ g) i : ZMod 5) = 0 := congrFun hφg i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hi
    choose c hc using hdvd
    let y : F := b.equivFun.symm c
    have hTg : T.mkQ g = (5 : ℤ) • y := by
      apply b.equivFun.injective
      ext i
      rw [map_smul, Pi.smul_apply, b.equivFun.apply_symm_apply, smul_eq_mul]
      exact hc i
    obtain ⟨g', hg'⟩ := T.mkQ_surjective y
    have hsubT : g - (5 : ℤ) • g' ∈ T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change T.mkQ (g - (5 : ℤ) • g') = 0
      rw [map_sub, map_smul, hg', hTg, sub_self]
    obtain ⟨t', ht'⟩ := h5T_surj ⟨g - (5 : ℤ) • g', hsubT⟩
    have ht'_val : (5 : ℤ) • t'.1 = g - (5 : ℤ) • g' := congrArg Subtype.val ht'
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨g' + t'.1, ?_⟩
    change (5 : ℤ) • (g' + t'.1) = g
    rw [smul_add, ht'_val, add_sub_cancel]
  have hcard := Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)
  rw [Nat.card_eq_fintype_card (α := Fin r → ZMod 5), Fintype.card_fun, ZMod.card,
    Fintype.card_fin, hr] at hcard
  exact hcard

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases Nat.eq_zero_or_pos E.A.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos E.B.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

private lemma finsum_split_special (H : ℕ) (f : RatEllipticCurve → ℝ) :
    (∑ᶠ E : {E ∈ heightLE H | E.A = 0 ∨ E.B = 0}, f E.1) =
      (∑ᶠ E : {E ∈ heightLE H | E.B = 0}, f E.1) +
      (∑ᶠ E : {E ∈ heightLE H | E.A = 0}, f E.1) := by
  classical
  have hfin : (heightLE H).Finite := heightLE_finite H
  have hspec : {E ∈ heightLE H | E.A = 0 ∨ E.B = 0}.Finite := hfin.subset fun _ h => h.1
  have hB0 : {E ∈ heightLE H | E.B = 0}.Finite := hfin.subset fun _ h => h.1
  have hA0 : {E ∈ heightLE H | E.A = 0}.Finite := hfin.subset fun _ h => h.1
  rw [finsum_set_coe_eq_finsum_mem, finsum_set_coe_eq_finsum_mem, finsum_set_coe_eq_finsum_mem,
    finsum_mem_eq_finite_toFinset_sum f hspec,
    finsum_mem_eq_finite_toFinset_sum f hB0,
    finsum_mem_eq_finite_toFinset_sum f hA0]
  have hdisj : Disjoint hB0.toFinset hA0.toFinset := by
    rw [Finset.disjoint_left]
    intro E hEB hEA
    rw [Set.Finite.mem_toFinset] at hEB hEA
    have hΔ := E.Δ_ne_zero
    rw [hEA.2, hEB.2] at hΔ
    exact hΔ (by norm_num)
  have hunion : hspec.toFinset = hB0.toFinset ∪ hA0.toFinset := by
    ext E
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union]
    tauto
  rw [hunion, Finset.sum_union hdisj]

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := hs_prime p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (ha_prime.coprime_iff_not_dvd).mpr (fun hd => hne ((hp_prime.dvd_iff_eq ha_prime.ne_one).mp hd).symm)
    rw [Finset.prod_insert ha]
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih hs_prime⟩

private lemma sqfreePart_exists_sq {n : ℤ} (hn : n ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ n = sqfreePart n * (m : ℤ) ^ 2 := by
  set S : Finset ℕ := n.natAbs.primeFactors
  set m : ℕ := ∏ p ∈ S, p ^ (n.natAbs.factorization p / 2)
  have hm_pos : 0 < m := by
    refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨m, hm_pos, ?_⟩
  set P : ℕ := ∏ p ∈ S.filter (fun p => Odd (n.natAbs.factorization p)), p
  have hP_eq : P = ∏ p ∈ S, p ^ (if Odd (n.natAbs.factorization p) then 1 else 0) := by
    dsimp only [P]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hm2_eq : m ^ 2 = ∏ p ∈ S, p ^ (2 * (n.natAbs.factorization p / 2)) := by
    dsimp only [m]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hPm2 : P * m ^ 2 = n.natAbs := by
    rw [hP_eq, hm2_eq, ← Finset.prod_mul_distrib]
    have hcomb :
        (∏ p ∈ S, p ^ (if Odd (n.natAbs.factorization p) then 1 else 0) *
          p ^ (2 * (n.natAbs.factorization p / 2))) =
        ∏ p ∈ S, p ^ (n.natAbs.factorization p) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_add]
      congr 1
      by_cases hodd : Odd (n.natAbs.factorization p)
      · rw [if_pos hodd]
        rcases hodd with ⟨k, hk⟩
        omega
      · rw [if_neg hodd]
        have heven : Even (n.natAbs.factorization p) := Nat.not_odd_iff_even.mp hodd
        rcases heven with ⟨k, hk⟩
        omega
    rw [hcomb]
    exact (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hn)).symm
  have hP_cast : (∏ p ∈ S.filter (fun p => Odd (n.natAbs.factorization p)), (p : ℤ)) = (P : ℤ) := by
    dsimp only [P]
    push_cast
    rfl
  dsimp only [sqfreePart]
  rw [hP_cast, mul_assoc]
  have hmul : (P : ℤ) * (m : ℤ) ^ 2 = (n.natAbs : ℤ) := by exact_mod_cast hPm2
  rw [hmul, Int.sign_mul_natAbs]

private lemma sqfreePart_squarefree {n : ℤ} (hn : n ≠ 0) : Squarefree (sqfreePart n) := by
  set S : Finset ℕ := n.natAbs.primeFactors.filter (fun p => Odd (n.natAbs.factorization p))
  set P : ℕ := ∏ p ∈ S, p
  have hP_sq : Squarefree P :=
    squarefree_prod_primes S fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hP_cast : (∏ p ∈ S, (p : ℤ)) = (P : ℤ) := by
    dsimp only [P]
    push_cast
    rfl
  have hsign_abs : (Int.sign n).natAbs = 1 := by
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt]; rfl
    · exact absurd rfl hn
    · rw [Int.sign_eq_one_of_pos hgt]; rfl
  intro x hx
  have hx' : x * x ∣ Int.sign n * (P : ℤ) := by
    simpa only [sqfreePart, S, hP_cast] using hx
  have hnat : x.natAbs * x.natAbs ∣ P := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hx'
    rw [Int.natAbs_mul, Int.natAbs_mul, hsign_abs, one_mul, Int.natAbs_natCast] at h1
    exact h1
  have hunit_nat : IsUnit x.natAbs := hP_sq x.natAbs hnat
  have hx1 : x.natAbs = 1 := Nat.isUnit_iff.mp hunit_nat
  exact Int.isUnit_iff_natAbs_eq.mpr hx1

private lemma sqfreePart_natAbs_le {n : ℤ} (hn : n ≠ 0) : (sqfreePart n).natAbs ≤ n.natAbs := by
  obtain ⟨m, hm, heq⟩ := sqfreePart_exists_sq hn
  have habs : n.natAbs = (sqfreePart n).natAbs * m ^ 2 := by
    have := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  calc (sqfreePart n).natAbs
      = (sqfreePart n).natAbs * 1 := (mul_one _).symm
    _ ≤ (sqfreePart n).natAbs * m ^ 2 := Nat.mul_le_mul_left _ hm2
    _ = n.natAbs := habs.symm

private lemma sqfreePart_ne_zero {n : ℤ} (hn : n ≠ 0) : sqfreePart n ≠ 0 := by
  obtain ⟨m, _, heq⟩ := sqfreePart_exists_sq hn
  intro h0
  rw [h0, zero_mul] at heq
  exact hn heq

private lemma pow_primeFactors_le_rpow (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → K ^ n.primeFactors.card ≤ C * (n : ℝ) ^ δ := by
  classical
  set P : ℕ := Nat.ceil (K ^ (1 / δ))
  set C : ℝ := (max K 1) ^ (P + 1)
  have hC : 0 < C := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right K 1)) _
  refine ⟨C, hC, fun n hn => ?_⟩
  set S₁ : Finset ℕ := n.primeFactors.filter (fun p => p ≤ P)
  set S₂ : Finset ℕ := n.primeFactors.filter (fun p => ¬ p ≤ P)
  have hcard : n.primeFactors.card = S₁.card + S₂.card := by
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S₁ ∪ S₂ = n.primeFactors := by
      ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hS₁_sub : S₁ ⊆ Finset.range (P + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have := (Finset.mem_filter.mp hp).2
    omega
  have hS₁_card : S₁.card ≤ P + 1 := (Finset.card_le_card hS₁_sub).trans (by simp)
  have hS₁_le : K ^ S₁.card ≤ C := by
    calc K ^ S₁.card
        ≤ (max K 1) ^ S₁.card := pow_le_pow_left₀ hK.le (le_max_left K 1) _
      _ ≤ (max K 1) ^ (P + 1) := pow_le_pow_right₀ (le_max_right K 1) hS₁_card
  have hS₂_le : K ^ S₂.card ≤ (n : ℝ) ^ δ := by
    have hpt : ∀ p ∈ S₂, K ≤ (p : ℝ) ^ δ := by
      intro p hp
      have hp_gt : P < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hKP : K ^ (1 / δ) ≤ (P : ℝ) := Nat.le_ceil _
      have hPp : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
      have hKp : K ^ (1 / δ) ≤ (p : ℝ) := hKP.trans hPp
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hKp hδ.le
      rw [← Real.rpow_mul hK.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hr
      exact hr
    have hprod_le : K ^ S₂.card ≤ ∏ p ∈ S₂, (p : ℝ) ^ δ := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hK.le) hpt
    have hprod_rpow : (∏ p ∈ S₂, (p : ℝ) ^ δ) = (∏ p ∈ S₂, (p : ℝ)) ^ δ :=
      Real.finsetProd_rpow S₂ (fun p : ℕ => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) δ
    have hprod_dvd : (∏ p ∈ S₂, p) ∣ n := by
      have hsub : S₂ ⊆ n.primeFactors := Finset.filter_subset _ _
      exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
    have hprod_le_n : (∏ p ∈ S₂, (p : ℝ)) ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
    rw [hprod_rpow] at hprod_le
    exact hprod_le.trans (Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p)
      hprod_le_n hδ.le)
  rw [hcard, pow_add]
  exact mul_le_mul hS₁_le hS₂_le (by positivity) hC.le

private lemma abel_sqrt_identity (a : ℕ → ℝ) :
    ∀ X : ℕ, 1 ≤ X →
      (∑ k ∈ Finset.Icc 1 X, a k / Real.sqrt (k : ℝ)) =
        (∑ k ∈ Finset.Icc 1 X, a k) / Real.sqrt (X : ℝ) +
        ∑ k ∈ Finset.Icc 1 (X - 1),
          (∑ j ∈ Finset.Icc 1 k, a j) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
  intro X hX
  induction X with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 1 ∉ Finset.Icc 1 m := by simp
      have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      have hsub : m + 1 - 1 = m := by omega
      have htail :
          (∑ k ∈ Finset.Icc 1 m,
            (∑ j ∈ Finset.Icc 1 k, a j) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ))) =
          (∑ j ∈ Finset.Icc 1 m, a j) * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) +
          ∑ k ∈ Finset.Icc 1 (m - 1),
            (∑ j ∈ Finset.Icc 1 k, a j) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
        nth_rw 1 [hIcc2]
        rw [Finset.sum_insert hnot2]
      rw [hsub, hIcc1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih hm, htail]
      ring

private lemma abel_sqrt_sum (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (X : ℕ) (hX : 1 ≤ X)
    (hS : ∀ m : ℕ, 1 ≤ m → m ≤ X → (∑ k ∈ Finset.Icc 1 m, a k) ≤ C * (m : ℝ)) :
    (∑ k ∈ Finset.Icc 1 X, a k / Real.sqrt (k : ℝ)) ≤ 2 * C * Real.sqrt (X : ℝ) := by
  rw [abel_sqrt_identity a X hX]
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsqX : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
  have hmain : (∑ k ∈ Finset.Icc 1 X, a k) / Real.sqrt (X : ℝ) ≤ C * Real.sqrt (X : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (hS X hX le_rfl) hsqX.le
    have h2 : C * (X : ℝ) / Real.sqrt (X : ℝ) = C * Real.sqrt (X : ℝ) := by
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
      field_simp [hsqX.ne']
      nlinarith
    linarith
  have htail_le :
      (∑ k ∈ Finset.Icc 1 (X - 1),
        (∑ j ∈ Finset.Icc 1 k, a j) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ))) ≤
      ∑ k ∈ Finset.Icc 1 (X - 1), C * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkX : k ≤ X := by have := (Finset.mem_Icc.mp hk).2; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ k))
    have hdiff_nn : 0 ≤ 1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le hsk hsk_le
      linarith
    have hstep1 :
        (∑ j ∈ Finset.Icc 1 k, a j) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          (C * (k : ℝ)) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (hS k hk1 hkX) hdiff_nn
    have hstep2 :
        (k : ℝ) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
      have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      have hiden :
          (k : ℝ) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
            (Real.sqrt (k : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        field_simp [hsk.ne', hsk1.ne']
        nlinarith [hsqk]
      rw [hiden]
      have hrat : Real.sqrt (k : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hsk1).mpr hsk_le
      have hsub_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by linarith
      nlinarith
    have hstep3 :
        C * ((k : ℝ) * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ))) ≤
          C * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hstep2 hC
    linarith
  have htele :
      (∑ k ∈ Finset.Icc 1 (X - 1), (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ))) =
        Real.sqrt (X : ℝ) - 1 := by
    have hgen : ∀ m : ℕ,
        (∑ k ∈ Finset.Icc 1 m, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ))) =
          Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
        rw [hIcc, Finset.sum_insert hnot, ihr]
        ring
    have hXeq : X - 1 + 1 = X := by omega
    rw [hgen (X - 1), hXeq]
  have htail_bound :
      (∑ k ∈ Finset.Icc 1 (X - 1), C * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ))) ≤
        C * Real.sqrt (X : ℝ) := by
    rw [← Finset.mul_sum, htele]
    nlinarith
  linarith

private lemma sum_sqfreePart_le (f : ℤ → ℝ) (hf_nn : ∀ d, 0 ≤ f d) (C : ℝ) (hC : 0 ≤ C)
    (hL1 : ∀ Y : ℕ, 1 ≤ Y →
      (∑ᶠ d : {d : ℤ | d.natAbs ≤ Y ∧ Squarefree d}, f d.1) ≤ C * (Y : ℝ))
    (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun n => n ≠ 0), f (sqfreePart n)) ≤
      2 * C * (X : ℝ) := by
  classical
  set Nset : Finset ℤ := (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun n => n ≠ 0)
  set Dset : Finset ℤ := (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun d => Squarefree d)
  have hmaps : ∀ n ∈ Nset, sqfreePart n ∈ Dset := by
    intro n hn
    obtain ⟨hIcc, hne⟩ := Finset.mem_filter.mp hn
    have hle : n.natAbs ≤ X := by
      have := Finset.mem_Icc.mp hIcc
      omega
    have hsq_le : (sqfreePart n).natAbs ≤ X := (sqfreePart_natAbs_le hne).trans hle
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, sqfreePart_squarefree hne⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := sqfreePart) hmaps (f := fun n => f (sqfreePart n))]
  have hfiber_sum : ∀ d ∈ Dset,
      (∑ n ∈ Nset.filter (fun n => sqfreePart n = d), f (sqfreePart n)) ≤
        (Real.sqrt (X : ℝ) / Real.sqrt (d.natAbs : ℝ)) * f d := by
    intro d hd
    have hd_sq : Squarefree d := (Finset.mem_filter.mp hd).2
    have hd_ne : d ≠ 0 := hd_sq.ne_zero
    have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd_ne
    have hconst :
        (∑ n ∈ Nset.filter (fun n => sqfreePart n = d), f (sqfreePart n)) =
          ((Nset.filter (fun n => sqfreePart n = d)).card : ℝ) * f d := by
      calc (∑ n ∈ Nset.filter (fun n => sqfreePart n = d), f (sqfreePart n))
          = ∑ _n ∈ Nset.filter (fun n => sqfreePart n = d), f d :=
            Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
        _ = ((Nset.filter (fun n => sqfreePart n = d)).card : ℝ) * f d := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard_le : (Nset.filter (fun n => sqfreePart n = d)).card ≤ Nat.sqrt (X / d.natAbs) := by
      set F := Nset.filter (fun n => sqfreePart n = d)
      have hex : ∀ n ∈ F, ∃ m ∈ Finset.Icc 1 (Nat.sqrt (X / d.natAbs)), n = d * (m : ℤ) ^ 2 := by
        intro n hn
        obtain ⟨hnN, hnd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnIcc, hnne⟩ := Finset.mem_filter.mp hnN
        obtain ⟨m, hm_pos, hnm⟩ := sqfreePart_exists_sq hnne
        rw [hnd] at hnm
        have hn_le : n.natAbs ≤ X := by
          have := Finset.mem_Icc.mp hnIcc
          omega
        have hdm2 : d.natAbs * m ^ 2 ≤ X := by
          have habs : n.natAbs = d.natAbs * m ^ 2 := by
            have := congrArg Int.natAbs hnm
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          omega
        have hm2_le : m ^ 2 ≤ X / d.natAbs := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
        have hm_le : m ≤ Nat.sqrt (X / d.natAbs) := Nat.le_sqrt.mpr (by simpa [sq] using hm2_le)
        exact ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hnm⟩
      have hsub : F ⊆ (Finset.Icc 1 (Nat.sqrt (X / d.natAbs))).image (fun m : ℕ => d * (m : ℤ) ^ 2) := by
        intro n hn
        obtain ⟨m, hm, rfl⟩ := hex n hn
        exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
      calc F.card
          ≤ ((Finset.Icc 1 (Nat.sqrt (X / d.natAbs))).image (fun m : ℕ => d * (m : ℤ) ^ 2)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (Nat.sqrt (X / d.natAbs))).card := Finset.card_image_le
        _ = Nat.sqrt (X / d.natAbs) := by simp
    have hcard_real :
        ((Nset.filter (fun n => sqfreePart n = d)).card : ℝ) ≤
          Real.sqrt (X : ℝ) / Real.sqrt (d.natAbs : ℝ) := by
      have h1 : ((Nset.filter (fun n => sqfreePart n = d)).card : ℝ) ≤
          (Nat.sqrt (X / d.natAbs) : ℝ) := by exact_mod_cast hcard_le
      have h2 : (Nat.sqrt (X / d.natAbs) : ℝ) ^ 2 ≤ (X : ℝ) / (d.natAbs : ℝ) := by
        have hnat : Nat.sqrt (X / d.natAbs) * Nat.sqrt (X / d.natAbs) ≤ X / d.natAbs :=
          Nat.sqrt_le (X / d.natAbs)
        have hmul : (Nat.sqrt (X / d.natAbs) ^ 2) * d.natAbs ≤ X := by
          have := Nat.mul_le_mul_right d.natAbs hnat
          calc Nat.sqrt (X / d.natAbs) ^ 2 * d.natAbs
              = Nat.sqrt (X / d.natAbs) * Nat.sqrt (X / d.natAbs) * d.natAbs := by ring
            _ ≤ (X / d.natAbs) * d.natAbs := this
            _ ≤ X := Nat.div_mul_le_self X d.natAbs
        have hdR : (0 : ℝ) < (d.natAbs : ℝ) := by exact_mod_cast hd_pos
        rw [le_div_iff₀ hdR]
        exact_mod_cast hmul
      have h3 : (Nat.sqrt (X / d.natAbs) : ℝ) ≤ Real.sqrt ((X : ℝ) / (d.natAbs : ℝ)) := by
        have := Real.sqrt_le_sqrt h2
        simpa [Real.sqrt_sq (Nat.cast_nonneg _)] using this
      rw [Real.sqrt_div (Nat.cast_nonneg X)] at h3
      exact h1.trans h3
    exact mul_le_mul_of_nonneg_right hcard_real (hf_nn d)
  have hstep1 :
      (∑ d ∈ Dset, ∑ n ∈ Nset.filter (fun n => sqfreePart n = d), f (sqfreePart n)) ≤
        Real.sqrt (X : ℝ) * (∑ d ∈ Dset, f d / Real.sqrt (d.natAbs : ℝ)) := by
    calc (∑ d ∈ Dset, ∑ n ∈ Nset.filter (fun n => sqfreePart n = d), f (sqfreePart n))
        ≤ ∑ d ∈ Dset, (Real.sqrt (X : ℝ) / Real.sqrt (d.natAbs : ℝ)) * f d :=
          Finset.sum_le_sum hfiber_sum
      _ = ∑ d ∈ Dset, Real.sqrt (X : ℝ) * (f d / Real.sqrt (d.natAbs : ℝ)) :=
          Finset.sum_congr rfl fun d _ => by ring
      _ = Real.sqrt (X : ℝ) * (∑ d ∈ Dset, f d / Real.sqrt (d.natAbs : ℝ)) := by
          rw [Finset.mul_sum]
  let a : ℕ → ℝ := fun k => ∑ d ∈ Dset.filter (fun d => d.natAbs = k), f d
  have hmaps_k : ∀ d ∈ Dset, d.natAbs ∈ Finset.Icc 1 X := by
    intro d hd
    obtain ⟨hIcc, hsq⟩ := Finset.mem_filter.mp hd
    have hne : d ≠ 0 := hsq.ne_zero
    have hpos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hne
    have hle : d.natAbs ≤ X := by have := Finset.mem_Icc.mp hIcc; omega
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  have hgroup :
      (∑ d ∈ Dset, f d / Real.sqrt (d.natAbs : ℝ)) =
        ∑ k ∈ Finset.Icc 1 X, a k / Real.sqrt (k : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs) hmaps_k (f := fun d => f d / Real.sqrt (d.natAbs : ℝ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2]
  have hS_bound : ∀ m : ℕ, 1 ≤ m → m ≤ X → (∑ k ∈ Finset.Icc 1 m, a k) ≤ C * (m : ℝ) := by
    intro m hm1 hmX
    set S_m : Set ℤ := {d : ℤ | d.natAbs ≤ m ∧ Squarefree d}
    have hSm_fin : S_m.Finite := by
      refine (Set.finite_Icc (-(m : ℤ)) (m : ℤ)).subset fun d hd => ?_
      have := hd.1
      exact ⟨by omega, by omega⟩
    have hsum_eq : (∑ k ∈ Finset.Icc 1 m, a k) = ∑ d ∈ hSm_fin.toFinset, f d := by
      have hmaps_m : ∀ d ∈ hSm_fin.toFinset, d.natAbs ∈ Finset.Icc 1 m := by
        intro d hd
        rw [Set.Finite.mem_toFinset] at hd
        exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hd.2.ne_zero, hd.1⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs) hmaps_m (f := f)]
      refine Finset.sum_congr rfl fun k hk => ?_
      dsimp only [a]
      have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
      congr 1
      ext d
      simp only [Dset, S_m, Finset.mem_filter, Finset.mem_Icc, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hsq⟩, rfl⟩
        exact ⟨⟨hk_le, hsq⟩, rfl⟩
      · rintro ⟨⟨_, hsq⟩, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, hsq⟩, rfl⟩
    rw [hsum_eq, ← finsum_mem_eq_finite_toFinset_sum f hSm_fin, ← finsum_set_coe_eq_finsum_mem]
    exact hL1 m hm1
  have habel := abel_sqrt_sum a C hC X hX hS_bound
  rw [hgroup] at hstep1
  have hmul := mul_le_mul_of_nonneg_left habel (Real.sqrt_nonneg (X : ℝ))
  have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hrhs : Real.sqrt (X : ℝ) * (2 * C * Real.sqrt (X : ℝ)) = 2 * C * (X : ℝ) := by
    nlinarith [hsqX]
  linarith

private lemma five_pow_le_three_pow_rpow (r : ℕ) :
    ((5 : ℝ) ^ r) ≤ ((3 : ℝ) ^ r) ^ (22 / 15 : ℝ) := by
  have hbase : (5 : ℝ) ≤ (3 : ℝ) ^ (22 / 15 : ℝ) := by
    have h15 : ((5 : ℝ) ^ (15 : ℕ)) ≤ ((3 : ℝ) ^ (22 : ℕ)) := by norm_num
    have hpow := Real.rpow_le_rpow (by positivity) h15 (by norm_num : (0 : ℝ) ≤ 1 / 15)
    rw [← Real.rpow_natCast (5 : ℝ) 15, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3 : ℝ) 22, ← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
    exact hpow
  calc ((5 : ℝ) ^ r)
      ≤ ((3 : ℝ) ^ (22 / 15 : ℝ)) ^ r := pow_le_pow_left₀ (by norm_num) hbase r
    _ = ((3 : ℝ) ^ r) ^ (22 / 15 : ℝ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (22 / 15 : ℝ)) r,
          ← Real.rpow_natCast (3 : ℝ) r,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]

private lemma prod_rpow_le_add_rpow {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (u * v) ^ r ≤ u ^ (2 * r) + v ^ (2 * r) := by
  rcases le_total u v with h | h
  · have h1 : u * v ≤ v ^ 2 := by nlinarith
    have h2 : (u * v) ^ r ≤ (v ^ (2 : ℕ)) ^ r := Real.rpow_le_rpow (mul_nonneg hu hv) h1 hr
    rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv] at h2
    have hnn : 0 ≤ u ^ (2 * r) := Real.rpow_nonneg hu _
    norm_num at h2
    linarith
  · have h1 : u * v ≤ u ^ 2 := by nlinarith
    have h2 : (u * v) ^ r ≤ (u ^ (2 : ℕ)) ^ r := Real.rpow_le_rpow (mul_nonneg hu hv) h1 hr
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu] at h2
    have hnn : 0 ≤ v ^ (2 * r) := Real.rpow_nonneg hv _
    norm_num at h2
    linarith

private lemma eventually_rpow_le_mul_rpow {α β C ε : ℝ} (hαβ : α < β) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, C * (H : ℝ) ^ α ≤ ε * (H : ℝ) ^ β := by
  have hdiff : 0 < β - α := by linarith
  have hbase : 0 ≤ C / ε := div_nonneg hC hε.le
  let N : ℕ := max 1 (Nat.ceil ((C / ε) ^ (1 / (β - α))))
  filter_upwards [eventually_ge_atTop N] with H hH
  have hH1 : 1 ≤ H := le_trans (le_max_left _ _) hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hHN : (C / ε) ^ (1 / (β - α)) ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hH))
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hHN hdiff.le
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hdiff.ne', Real.rpow_one] at hpow
  have hmul : C ≤ ε * (H : ℝ) ^ (β - α) := by linarith [(div_le_iff₀ hε).mp hpow]
  have hsplit : (H : ℝ) ^ β = (H : ℝ) ^ (β - α) * (H : ℝ) ^ α := by
    rw [← Real.rpow_add hHpos]
    congr 1
    ring
  rw [hsplit]
  have hHα_nn : 0 ≤ (H : ℝ) ^ α := Real.rpow_nonneg hHpos.le _
  nlinarith

/-- Pointwise polynomial bound on |E(Q)/5E(Q)| on the j = 1728 CM family E : y^2 = x^3 + A*x
(E.B = 0). -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ E : RatEllipticCurve, E.B = 0 →
    (Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) : ℝ) ≤
      C * ((E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) + 1)

/-- Mordell-Weil finite generation and 3-isogeny descent bound on the j = 0 CM family
E : y^2 = x^3 + B (E.A = 0) in terms of 3-torsion of the class groups of Q(sqrt(B)) and
Q(sqrt(-3*B)). -/
def H2 : Prop :=
  ∃ (C : ℝ) (c : ℕ), ∀ E : RatEllipticCurve, E.A = 0 →
    Module.Finite ℤ E.toWeierstrass.Point ∧
    ∀ (d₁ d₂ : ℤ) (m₁ m₂ : ℕ),
      Squarefree d₁ → Squarefree d₂ →
      E.B = d₁ * (m₁ : ℤ) ^ 2 → -3 * E.B = d₂ * (m₂ : ℤ) ^ 2 →
      ((3 : ℝ) ^ E.rank) ≤
        C * ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) *
          ((if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)) then
              letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ))) := ⟨h⟩
              Nat.card {x : ClassGroup (NumberField.RingOfIntegers
                (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₁ : ℚ)))) // x ^ 3 = 1}
            else 1 : ℕ) : ℝ) *
          ((if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)) then
              letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ))) := ⟨h⟩
              Nat.card {x : ClassGroup (NumberField.RingOfIntegers
                (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d₂ : ℚ)))) // x ^ 3 = 1}
            else 1 : ℕ) : ℝ)

/-- Davenport-Heilbronn L^1 average bound on 3-torsion of quadratic class groups. -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (∑ᶠ d : {d : ℤ | d.natAbs ≤ X ∧ Squarefree d},
      ((if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d.1 : ℚ)) then
          letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d.1 : ℚ))) := ⟨h⟩
          Nat.card {x : ClassGroup (NumberField.RingOfIntegers
            (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d.1 : ℚ)))) // x ^ 3 = 1}
        else 1 : ℕ) : ℝ)) ≤ C * (X : ℝ)

/-- Ellenberg-Venkatesh L^infty pointwise bound on 3-torsion of quadratic class groups
with exponent 67/200 = 1/3 + 1/600. -/
def H4 : Prop :=
  ∃ C : ℝ, ∀ d : ℤ, Squarefree d →
    ((if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
        letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
        Nat.card {x : ClassGroup (NumberField.RingOfIntegers
          (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
      else 1 : ℕ) : ℝ) ≤ C * (d.natAbs : ℝ) ^ (67 / 200 : ℝ)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1.H2 := by
  classical
  rintro ⟨C₁, hC₁⟩ ⟨C₂, c, hC₂⟩ ⟨C₃, hC₃⟩ ⟨C₄, hC₄⟩ ε hε
  let qNontriv : RatEllipticCurve → ℝ := fun E =>
    ((Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) - 1 : ℕ) : ℝ)
  set C₁' : ℝ := max C₁ 0
  have hC₁'_nn : 0 ≤ C₁' := le_max_right C₁ 0
  set C₂' : ℝ := max C₂ 0
  have hC₂'_nn : 0 ≤ C₂' := le_max_right C₂ 0
  set C₃' : ℝ := max C₃ 0
  have hC₃'_nn : 0 ≤ C₃' := le_max_right C₃ 0
  set C₄' : ℝ := max C₄ 0
  have hC₄'_nn : 0 ≤ C₄' := le_max_right C₄ 0
  obtain ⟨Cdiv, hCdiv_pos, hCdiv⟩ :=
    pow_primeFactors_le_rpow ((3 : ℝ) ^ c) (1 / 300 : ℝ) (by positivity) (by norm_num)
  -- Bound on the B = 0 (j = 1728) stratum: O(H^(7/12))
  have hB0_bound : ∀ᶠ H : ℕ in atTop,
      (∑ᶠ E : {E ∈ heightLE H | E.B = 0}, qNontriv E.1) ≤ (ε / 2) * (H : ℝ) ^ (5 / 6 : ℝ) := by
    filter_upwards [eventually_rpow_le_mul_rpow (α := (7 / 12 : ℝ)) (β := (5 / 6 : ℝ))
      (by norm_num) (show 0 ≤ 4 * C₁' by linarith) (by linarith : 0 < ε / 2),
      eventually_ge_atTop 1] with H hH_asym hH1
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hB0_fin : {E ∈ heightLE H | E.B = 0}.Finite :=
      (heightLE_finite H).subset fun _ h => h.1
    rw [finsum_set_coe_eq_finsum_mem, finsum_mem_eq_finite_toFinset_sum qNontriv hB0_fin]
    have hpt : ∀ E ∈ hB0_fin.toFinset, qNontriv E ≤ 2 * C₁' * (H : ℝ) ^ (1 / 4 : ℝ) := by
      intro E hE
      rw [Set.Finite.mem_toFinset] at hE
      have hsub1 : qNontriv E ≤
          (Nat.card (E.toWeierstrass.Point ⧸
            LinearMap.range ((5 : ℤ) • LinearMap.id :
              E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) : ℝ) := by
        dsimp only [qNontriv]
        exact_mod_cast Nat.sub_le _ 1
      have h1 := hC₁ E hE.2
      have hnh : (E.naiveHeight : ℝ) ≤ (H : ℝ) := by exact_mod_cast hE.1
      have hnh4 : (E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) ≤ (H : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hnh (by norm_num)
      have hH4 : (1 : ℝ) ≤ (H : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hH1) (by norm_num)
      have hC1_le : C₁ ≤ C₁' := le_max_left C₁ 0
      have hbr_nn : 0 ≤ (E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) + 1 := by positivity
      calc qNontriv E
          ≤ C₁ * ((E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) + 1) := hsub1.trans h1
        _ ≤ C₁' * ((E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) + 1) := mul_le_mul_of_nonneg_right hC1_le hbr_nn
        _ ≤ C₁' * (2 * (H : ℝ) ^ (1 / 4 : ℝ)) := by nlinarith
        _ = 2 * C₁' * (H : ℝ) ^ (1 / 4 : ℝ) := by ring
    set M : ℕ := Nat.floor ((H : ℝ) ^ (1 / 3 : ℝ))
    have hcard_B0 : (hB0_fin.toFinset.card : ℝ) ≤ 2 * (H : ℝ) ^ (1 / 3 : ℝ) := by
      have hinj : Set.InjOn (fun E : RatEllipticCurve => E.A) (hB0_fin.toFinset : Set RatEllipticCurve) := by
        intro E₁ hE₁ E₂ hE₂ hAeq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hE₁ hE₂
        cases E₁
        cases E₂
        dsimp at hAeq hE₁ hE₂
        subst hAeq
        have hBeq : _ = _ := hE₁.2.trans hE₂.2.symm
        subst hBeq
        rfl
      have hmaps : ∀ E ∈ hB0_fin.toFinset,
          E.A ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun a => a ≠ 0) := by
        intro E hE
        rw [Set.Finite.mem_toFinset] at hE
        have hAne : E.A ≠ 0 := by
          intro hA0
          have hΔ := E.Δ_ne_zero
          rw [hA0, hE.2] at hΔ
          exact hΔ (by norm_num)
        have hA3 : E.A.natAbs ^ 3 ≤ H := by
          have : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE.1
          omega
        have hA_le_real : (E.A.natAbs : ℝ) ≤ (H : ℝ) ^ (1 / 3 : ℝ) := by
          have hcast : ((E.A.natAbs : ℝ) ^ (3 : ℕ)) ≤ (H : ℝ) := by exact_mod_cast hA3
          have hr := Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
          exact hr
        have hA_le_M : E.A.natAbs ≤ M := Nat.le_floor hA_le_real
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hAne⟩
      have hcard_nat : hB0_fin.toFinset.card ≤
          ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun a => a ≠ 0)).card := by
        have hsub : hB0_fin.toFinset.image (fun E : RatEllipticCurve => E.A) ⊆
            (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun a => a ≠ 0) := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨E, hE, rfl⟩
          exact hmaps E hE
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      have hfilt_card : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun a => a ≠ 0)).card ≤ 2 * M := by
        have hsub : (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun a => a ≠ 0) ⊆
            Finset.Icc (-(M : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (M : ℤ) := by
          intro a ha
          obtain ⟨hIcc, hne⟩ := Finset.mem_filter.mp ha
          have := Finset.mem_Icc.mp hIcc
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
          omega
        calc ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun a => a ≠ 0)).card
            ≤ (Finset.Icc (-(M : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (M : ℤ)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Icc (-(M : ℤ)) (-1)).card + (Finset.Icc (1 : ℤ) (M : ℤ)).card :=
              Finset.card_union_le _ _
          _ ≤ 2 * M := by
              simp only [Int.card_Icc]
              omega
      have hM_le : (M : ℝ) ≤ (H : ℝ) ^ (1 / 3 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hHpos.le _)
      have hnat_le : hB0_fin.toFinset.card ≤ 2 * M := hcard_nat.trans hfilt_card
      have hR : (hB0_fin.toFinset.card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hnat_le
      linarith
    have hsum_le :
        (∑ E ∈ hB0_fin.toFinset, qNontriv E) ≤
          (hB0_fin.toFinset.card : ℝ) * (2 * C₁' * (H : ℝ) ^ (1 / 4 : ℝ)) := by
      calc (∑ E ∈ hB0_fin.toFinset, qNontriv E)
          ≤ ∑ _E ∈ hB0_fin.toFinset, (2 * C₁' * (H : ℝ) ^ (1 / 4 : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (hB0_fin.toFinset.card : ℝ) * (2 * C₁' * (H : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_comb : (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ) = (H : ℝ) ^ (7 / 12 : ℝ) := by
      rw [← Real.rpow_add hHpos]
      congr 1
      norm_num
    have hfin_bound : (∑ E ∈ hB0_fin.toFinset, qNontriv E) ≤ 4 * C₁' * (H : ℝ) ^ (7 / 12 : ℝ) := by
      have hfac_nn : 0 ≤ 2 * C₁' * (H : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hcard_B0 hfac_nn
      calc (∑ E ∈ hB0_fin.toFinset, qNontriv E)
          ≤ (2 * (H : ℝ) ^ (1 / 3 : ℝ)) * (2 * C₁' * (H : ℝ) ^ (1 / 4 : ℝ)) := hsum_le.trans h1
        _ = 4 * C₁' * ((H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 4 * C₁' * (H : ℝ) ^ (7 / 12 : ℝ) := by rw [hpow_comb]
    exact hfin_bound.trans hH_asym
  -- Bound on the A = 0 (j = 0) stratum: O(H^(14873/18000))
  set K_const : ℝ :=
    (C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) *
      C₄' ^ (29 / 15 : ℝ) * (3 : ℝ) ^ (1943 / 3000 : ℝ) * (8 * C₃')
  have hK_nn : 0 ≤ K_const := by positivity
  have hA0_bound : ∀ᶠ H : ℕ in atTop,
      (∑ᶠ E : {E ∈ heightLE H | E.A = 0}, qNontriv E.1) ≤ (ε / 2) * (H : ℝ) ^ (5 / 6 : ℝ) := by
    filter_upwards [eventually_rpow_le_mul_rpow (α := (14873 / 18000 : ℝ)) (β := (5 / 6 : ℝ))
      (by norm_num) hK_nn (by linarith : 0 < ε / 2),
      eventually_ge_atTop 27] with H hH_asym hH27
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    set X : ℕ := Nat.sqrt H
    have hX1 : 1 ≤ X := by
      have : 1 ≤ Nat.sqrt H := Nat.le_sqrt.mpr (by omega)
      exact this
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX_le_H : (X : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) := by
      have hX2 : X * X ≤ H := Nat.sqrt_le H
      have hX2R : ((X : ℝ) ^ (2 : ℕ)) ≤ (H : ℝ) := by
        have : X ^ 2 ≤ H := by simpa [sq] using hX2
        exact_mod_cast this
      have hr := Real.rpow_le_rpow (by positivity) hX2R (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hr
      norm_num at hr
      exact hr
    have hA0_fin : {E ∈ heightLE H | E.A = 0}.Finite :=
      (heightLE_finite H).subset fun _ h => h.1
    rw [finsum_set_coe_eq_finsum_mem, finsum_mem_eq_finite_toFinset_sum qNontriv hA0_fin]
    have hpt : ∀ E ∈ hA0_fin.toFinset,
        qNontriv E ≤
          ((C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) *
            C₄' ^ (29 / 15 : ℝ) * (3 : ℝ) ^ (1943 / 3000 : ℝ) *
            (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ)) *
          ((quadCl3 (sqfreePart E.B) : ℝ) + (quadCl3 (sqfreePart (-3 * E.B)) : ℝ)) := by
      intro E hE
      rw [Set.Finite.mem_toFinset] at hE
      have hBne : E.B ≠ 0 := by
        intro hB0
        have hΔ := E.Δ_ne_zero
        rw [hE.2, hB0] at hΔ
        exact hΔ (by norm_num)
      have hB_le_X : E.B.natAbs ≤ X := by
        have h27 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE.1
        have hsq : E.B.natAbs * E.B.natAbs ≤ H := by nlinarith
        exact Nat.le_sqrt.mpr hsq
      obtain ⟨hMW, hdesc_all⟩ := hC₂ E hE.2
      obtain ⟨m₁, _, hm₁⟩ := sqfreePart_exists_sq hBne
      have h3B_ne0 : (-3 * E.B : ℤ) ≠ 0 := by omega
      obtain ⟨m₂, _, hm₂⟩ := sqfreePart_exists_sq h3B_ne0
      have hdesc :
          ((3 : ℝ) ^ E.rank) ≤
            C₂ * ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) *
              (quadCl3 (sqfreePart E.B) : ℝ) * (quadCl3 (sqfreePart (-3 * E.B)) : ℝ) :=
        hdesc_all (sqfreePart E.B) (sqfreePart (-3 * E.B)) m₁ m₂
          (sqfreePart_squarefree hBne) (sqfreePart_squarefree h3B_ne0) hm₁ hm₂
      have : Module.Finite ℤ E.toWeierstrass.Point := hMW
      have hq5 :
          Nat.card (E.toWeierstrass.Point ⧸
            LinearMap.range ((5 : ℤ) • LinearMap.id :
              E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) = 5 ^ E.rank :=
        card_quot_five_eq_five_pow_finrank E.toWeierstrass.Point (five_torsion_eq_zero E hE.2)
      have hq_le_5 : qNontriv E ≤ (5 : ℝ) ^ E.rank := by
        dsimp only [qNontriv]
        rw [hq5]
        exact_mod_cast Nat.sub_le (5 ^ E.rank) 1
      set u : ℝ := (quadCl3 (sqfreePart E.B) : ℝ)
      set v : ℝ := (quadCl3 (sqfreePart (-3 * E.B)) : ℝ)
      have hu_nn : 0 ≤ u := Nat.cast_nonneg _
      have hv_nn : 0 ≤ v := Nat.cast_nonneg _
      have h6B_pos : 1 ≤ 6 * E.B.natAbs := by
        have := Int.natAbs_pos.mpr hBne
        omega
      have hdiv_B :
          ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) ≤
            Cdiv * ((6 * X : ℕ) : ℝ) ^ (1 / 300 : ℝ) := by
        have h1 : ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) =
            ((3 : ℝ) ^ c) ^ (6 * E.B.natAbs).primeFactors.card := by rw [pow_mul]
        rw [h1]
        have h2 := hCdiv (6 * E.B.natAbs) h6B_pos
        have h3 : ((6 * E.B.natAbs : ℕ) : ℝ) ≤ ((6 * X : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left 6 hB_le_X)
        have h4 := Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num : (0 : ℝ) ≤ 1 / 300)
        exact h2.trans (mul_le_mul_of_nonneg_left h4 hCdiv_pos.le)
      have h3_le : (3 : ℝ) ^ E.rank ≤
          (C₂' * Cdiv * ((6 * X : ℕ) : ℝ) ^ (1 / 300 : ℝ)) * (u * v) := by
        have hC2_le : C₂ ≤ C₂' := le_max_left C₂ 0
        have hstep1 :
            C₂ * ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) * u * v ≤
              C₂' * ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) * u * v := by
          have : 0 ≤ ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) * u * v := by positivity
          nlinarith
        have hstep2 :
            C₂' * ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) * u * v ≤
              C₂' * (Cdiv * ((6 * X : ℕ) : ℝ) ^ (1 / 300 : ℝ)) * u * v := by
          have : 0 ≤ C₂' * (u * v) := by positivity
          nlinarith [hdiv_B]
        calc (3 : ℝ) ^ E.rank
            ≤ C₂ * ((3 : ℝ) ^ (c * (6 * E.B.natAbs).primeFactors.card)) * u * v := hdesc
          _ ≤ C₂' * (Cdiv * ((6 * X : ℕ) : ℝ) ^ (1 / 300 : ℝ)) * u * v := hstep1.trans hstep2
          _ = (C₂' * Cdiv * ((6 * X : ℕ) : ℝ) ^ (1 / 300 : ℝ)) * (u * v) := by ring
      have h5_le_rpow : (5 : ℝ) ^ E.rank ≤
          ((C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) * (X : ℝ) ^ (11 / 2250 : ℝ)) *
            (u ^ (44 / 15 : ℝ) + v ^ (44 / 15 : ℝ)) := by
        have h1 := five_pow_le_three_pow_rpow E.rank
        have h2 := Real.rpow_le_rpow (by positivity) h3_le (by norm_num : (0 : ℝ) ≤ 22 / 15)
        rw [Real.mul_rpow (by positivity) (by positivity)] at h2
        have hpre :
            (C₂' * Cdiv * ((6 * X : ℕ) : ℝ) ^ (1 / 300 : ℝ)) ^ (22 / 15 : ℝ) =
              (C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) * (X : ℝ) ^ (11 / 2250 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          have hexp : (1 / 300 : ℝ) * (22 / 15 : ℝ) = 11 / 2250 := by norm_num
          rw [hexp, Nat.cast_mul, Real.mul_rpow (by positivity) (Nat.cast_nonneg X)]
          norm_num
          ring
        rw [hpre] at h2
        have huv : (u * v) ^ (22 / 15 : ℝ) ≤ u ^ (44 / 15 : ℝ) + v ^ (44 / 15 : ℝ) := by
          simpa [show (2 : ℝ) * (22 / 15 : ℝ) = 44 / 15 by norm_num] using
            prod_rpow_le_add_rpow hu_nn hv_nn (by norm_num : (0 : ℝ) ≤ 22 / 15)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left huv (by positivity)))
      have hu_linf : u ≤ C₄' * (3 : ℝ) ^ (67 / 200 : ℝ) * (X : ℝ) ^ (67 / 200 : ℝ) := by
        have hd1_sq : Squarefree (sqfreePart E.B) := sqfreePart_squarefree hBne
        have hd1_le : ((sqfreePart E.B).natAbs : ℝ) ≤ (3 : ℝ) * (X : ℝ) := by
          have : (sqfreePart E.B).natAbs ≤ 3 * X := by
            have := (sqfreePart_natAbs_le hBne).trans hB_le_X
            omega
          exact_mod_cast this
        have h1 := hC₄ (sqfreePart E.B) hd1_sq
        have h2 : C₄ * ((sqfreePart E.B).natAbs : ℝ) ^ (67 / 200 : ℝ) ≤
            C₄' * ((3 : ℝ) * (X : ℝ)) ^ (67 / 200 : ℝ) := by
          have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) hd1_le (by norm_num : (0 : ℝ) ≤ 67 / 200)
          have hC4_le : C₄ ≤ C₄' := le_max_left C₄ 0
          calc C₄ * ((sqfreePart E.B).natAbs : ℝ) ^ (67 / 200 : ℝ)
              ≤ C₄' * ((sqfreePart E.B).natAbs : ℝ) ^ (67 / 200 : ℝ) :=
                mul_le_mul_of_nonneg_right hC4_le (by positivity)
            _ ≤ C₄' * ((3 : ℝ) * (X : ℝ)) ^ (67 / 200 : ℝ) :=
                mul_le_mul_of_nonneg_left hr hC₄'_nn
        rw [Real.mul_rpow (by norm_num) hXpos.le] at h2
        calc u ≤ C₄' * ((3 : ℝ) ^ (67 / 200 : ℝ) * (X : ℝ) ^ (67 / 200 : ℝ)) := h1.trans h2
          _ = C₄' * (3 : ℝ) ^ (67 / 200 : ℝ) * (X : ℝ) ^ (67 / 200 : ℝ) := by ring
      have hv_linf : v ≤ C₄' * (3 : ℝ) ^ (67 / 200 : ℝ) * (X : ℝ) ^ (67 / 200 : ℝ) := by
        have h3B_ne : (-3 * E.B : ℤ) ≠ 0 := by omega
        have hd2_sq : Squarefree (sqfreePart (-3 * E.B)) := sqfreePart_squarefree h3B_ne
        have hd2_le : ((sqfreePart (-3 * E.B)).natAbs : ℝ) ≤ (3 : ℝ) * (X : ℝ) := by
          have h3abs : (-3 * E.B).natAbs = 3 * E.B.natAbs := by
            rw [Int.natAbs_mul]; norm_num
          have : (sqfreePart (-3 * E.B)).natAbs ≤ 3 * X := by
            have := sqfreePart_natAbs_le h3B_ne
            omega
          exact_mod_cast this
        have h1 := hC₄ (sqfreePart (-3 * E.B)) hd2_sq
        have h2 : C₄ * ((sqfreePart (-3 * E.B)).natAbs : ℝ) ^ (67 / 200 : ℝ) ≤
            C₄' * ((3 : ℝ) * (X : ℝ)) ^ (67 / 200 : ℝ) := by
          have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) hd2_le (by norm_num : (0 : ℝ) ≤ 67 / 200)
          have hC4_le : C₄ ≤ C₄' := le_max_left C₄ 0
          calc C₄ * ((sqfreePart (-3 * E.B)).natAbs : ℝ) ^ (67 / 200 : ℝ)
              ≤ C₄' * ((sqfreePart (-3 * E.B)).natAbs : ℝ) ^ (67 / 200 : ℝ) :=
                mul_le_mul_of_nonneg_right hC4_le (by positivity)
            _ ≤ C₄' * ((3 : ℝ) * (X : ℝ)) ^ (67 / 200 : ℝ) :=
                mul_le_mul_of_nonneg_left hr hC₄'_nn
        rw [Real.mul_rpow (by norm_num) hXpos.le] at h2
        calc v ≤ C₄' * ((3 : ℝ) ^ (67 / 200 : ℝ) * (X : ℝ) ^ (67 / 200 : ℝ)) := h1.trans h2
          _ = C₄' * (3 : ℝ) ^ (67 / 200 : ℝ) * (X : ℝ) ^ (67 / 200 : ℝ) := by ring
      have hpow_split : ∀ w : ℝ, 0 ≤ w →
          w ≤ C₄' * (3 : ℝ) ^ (67 / 200 : ℝ) * (X : ℝ) ^ (67 / 200 : ℝ) →
          w ^ (44 / 15 : ℝ) ≤
            (C₄' ^ (29 / 15 : ℝ) * (3 : ℝ) ^ (1943 / 3000 : ℝ) * (X : ℝ) ^ (1943 / 3000 : ℝ)) * w := by
        intro w hw_nn hw_le
        rcases eq_or_lt_of_le hw_nn with rfl | hw_pos
        · simp [Real.zero_rpow (by norm_num : (44 / 15 : ℝ) ≠ 0)]
        · have hsp : w ^ (44 / 15 : ℝ) = w ^ (29 / 15 : ℝ) * w := by
            calc w ^ (44 / 15 : ℝ)
                = w ^ ((29 / 15 : ℝ) + 1) := by congr 1; norm_num
              _ = w ^ (29 / 15 : ℝ) * w ^ (1 : ℝ) := Real.rpow_add hw_pos _ _
              _ = w ^ (29 / 15 : ℝ) * w := by rw [Real.rpow_one]
          rw [hsp]
          have hr := Real.rpow_le_rpow hw_nn hw_le (by norm_num : (0 : ℝ) ≤ 29 / 15)
          have hrhs :
              (C₄' * (3 : ℝ) ^ (67 / 200 : ℝ) * (X : ℝ) ^ (67 / 200 : ℝ)) ^ (29 / 15 : ℝ) =
                C₄' ^ (29 / 15 : ℝ) * (3 : ℝ) ^ (1943 / 3000 : ℝ) * (X : ℝ) ^ (1943 / 3000 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hC₄'_nn (by positivity),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hXpos.le]
            have hexp : (67 / 200 : ℝ) * (29 / 15 : ℝ) = 1943 / 3000 := by norm_num
            rw [hexp]
          rw [hrhs] at hr
          exact mul_le_mul_of_nonneg_right hr hw_nn
      have hu44 := hpow_split u hu_nn hu_linf
      have hv44 := hpow_split v hv_nn hv_linf
      have hX_add :
          (X : ℝ) ^ (11 / 2250 : ℝ) * (X : ℝ) ^ (1943 / 3000 : ℝ) =
            (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ) :=
        (Real.rpow_add hXpos _ _).symm
      calc qNontriv E
          ≤ (5 : ℝ) ^ E.rank := hq_le_5
        _ ≤ ((C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) * (X : ℝ) ^ (11 / 2250 : ℝ)) *
              (u ^ (44 / 15 : ℝ) + v ^ (44 / 15 : ℝ)) := h5_le_rpow
        _ ≤ ((C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) * (X : ℝ) ^ (11 / 2250 : ℝ)) *
              ((C₄' ^ (29 / 15 : ℝ) * (3 : ℝ) ^ (1943 / 3000 : ℝ) * (X : ℝ) ^ (1943 / 3000 : ℝ)) *
                (u + v)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [hu44, hv44]
        _ = ((C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) *
              C₄' ^ (29 / 15 : ℝ) * (3 : ℝ) ^ (1943 / 3000 : ℝ) *
              ((X : ℝ) ^ (11 / 2250 : ℝ) * (X : ℝ) ^ (1943 / 3000 : ℝ))) * (u + v) := by ring
        _ = ((C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) *
              C₄' ^ (29 / 15 : ℝ) * (3 : ℝ) ^ (1943 / 3000 : ℝ) *
              (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ)) * (u + v) := by rw [hX_add]
    have hL1' : ∀ Y : ℕ, 1 ≤ Y →
        (∑ᶠ d : {d : ℤ | d.natAbs ≤ Y ∧ Squarefree d}, (quadCl3 d.1 : ℝ)) ≤ C₃' * (Y : ℝ) := by
      intro Y hY
      exact (hC₃ Y hY).trans (mul_le_mul_of_nonneg_right (le_max_left C₃ 0) (Nat.cast_nonneg Y))
    have hsum_u :
        (∑ E ∈ hA0_fin.toFinset, (quadCl3 (sqfreePart E.B) : ℝ)) ≤ 2 * C₃' * (X : ℝ) := by
      have hinj : Set.InjOn (fun E : RatEllipticCurve => E.B) (hA0_fin.toFinset : Set RatEllipticCurve) := by
        intro E₁ hE₁ E₂ hE₂ hBeq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hE₁ hE₂
        cases E₁
        cases E₂
        dsimp at hBeq hE₁ hE₂
        subst hBeq
        have hAeq : _ = _ := hE₁.2.trans hE₂.2.symm
        subst hAeq
        rfl
      have hsub : hA0_fin.toFinset.image (fun E : RatEllipticCurve => E.B) ⊆
          (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun n => n ≠ 0) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨E, hE, rfl⟩
        rw [Set.Finite.mem_toFinset] at hE
        have hBne : E.B ≠ 0 := by
          intro hB0
          have hΔ := E.Δ_ne_zero
          rw [hE.2, hB0] at hΔ
          exact hΔ (by norm_num)
        have hB_le : E.B.natAbs ≤ X := by
          have h27 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE.1
          exact Nat.le_sqrt.mpr (by nlinarith)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hBne⟩
      calc (∑ E ∈ hA0_fin.toFinset, (quadCl3 (sqfreePart E.B) : ℝ))
          = ∑ b ∈ hA0_fin.toFinset.image (fun E : RatEllipticCurve => E.B),
              (quadCl3 (sqfreePart b) : ℝ) :=
            (Finset.sum_image (f := fun b => (quadCl3 (sqfreePart b) : ℝ)) hinj).symm
        _ ≤ ∑ n ∈ (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun n => n ≠ 0),
              (quadCl3 (sqfreePart n) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        _ ≤ 2 * C₃' * (X : ℝ) :=
            sum_sqfreePart_le (fun d => (quadCl3 d : ℝ)) (fun _ => Nat.cast_nonneg _)
              C₃' hC₃'_nn hL1' X hX1
    have hsum_v :
        (∑ E ∈ hA0_fin.toFinset, (quadCl3 (sqfreePart (-3 * E.B)) : ℝ)) ≤ 6 * C₃' * (X : ℝ) := by
      have hinj : Set.InjOn (fun E : RatEllipticCurve => -3 * E.B)
          (hA0_fin.toFinset : Set RatEllipticCurve) := by
        intro E₁ hE₁ E₂ hE₂ hEq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hE₁ hE₂
        have hBeq : E₁.B = E₂.B := by dsimp at hEq; omega
        cases E₁
        cases E₂
        dsimp at hBeq hE₁ hE₂
        subst hBeq
        have hAeq : _ = _ := hE₁.2.trans hE₂.2.symm
        subst hAeq
        rfl
      have hsub : hA0_fin.toFinset.image (fun E : RatEllipticCurve => -3 * E.B) ⊆
          (Finset.Icc (-((3 * X : ℕ) : ℤ)) ((3 * X : ℕ) : ℤ)).filter (fun n => n ≠ 0) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨E, hE, rfl⟩
        rw [Set.Finite.mem_toFinset] at hE
        have hBne : E.B ≠ 0 := by
          intro hB0
          have hΔ := E.Δ_ne_zero
          rw [hE.2, hB0] at hΔ
          exact hΔ (by norm_num)
        have hB_le : E.B.natAbs ≤ X := by
          have h27 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE.1
          exact Nat.le_sqrt.mpr (by nlinarith)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have h3X_bound :=
        sum_sqfreePart_le (fun d => (quadCl3 d : ℝ)) (fun _ => Nat.cast_nonneg _)
          C₃' hC₃'_nn hL1' (3 * X) (by omega)
      calc (∑ E ∈ hA0_fin.toFinset, (quadCl3 (sqfreePart (-3 * E.B)) : ℝ))
          = ∑ b ∈ hA0_fin.toFinset.image (fun E : RatEllipticCurve => -3 * E.B),
              (quadCl3 (sqfreePart b) : ℝ) :=
            (Finset.sum_image (f := fun b => (quadCl3 (sqfreePart b) : ℝ)) hinj).symm
        _ ≤ ∑ n ∈ (Finset.Icc (-((3 * X : ℕ) : ℤ)) ((3 * X : ℕ) : ℤ)).filter (fun n => n ≠ 0),
              (quadCl3 (sqfreePart n) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
        _ ≤ 2 * C₃' * ((3 * X : ℕ) : ℝ) := h3X_bound
        _ = 6 * C₃' * (X : ℝ) := by push_cast; ring
    have hsum_uv :
        (∑ E ∈ hA0_fin.toFinset,
          ((quadCl3 (sqfreePart E.B) : ℝ) + (quadCl3 (sqfreePart (-3 * E.B)) : ℝ))) ≤
          8 * C₃' * (X : ℝ) := by
      rw [Finset.sum_add_distrib]
      linarith [hsum_u, hsum_v]
    set pref : ℝ :=
      (C₂' * Cdiv) ^ (22 / 15 : ℝ) * (6 : ℝ) ^ (11 / 2250 : ℝ) *
        C₄' ^ (29 / 15 : ℝ) * (3 : ℝ) ^ (1943 / 3000 : ℝ)
    have hpref_nn : 0 ≤ pref := by positivity
    have hX_pow :
        (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ) * (X : ℝ) ≤ (H : ℝ) ^ (14873 / 18000 : ℝ) := by
      have h1 : (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ) * (X : ℝ) =
          (X : ℝ) ^ (14873 / 9000 : ℝ) := by
        calc (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ) * (X : ℝ)
            = (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ) * (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ ((11 / 2250 + 1943 / 3000 : ℝ) + 1) := (Real.rpow_add hXpos _ _).symm
          _ = (X : ℝ) ^ (14873 / 9000 : ℝ) := by congr 1; norm_num
      rw [h1]
      have h2 := Real.rpow_le_rpow hXpos.le hX_le_H (by norm_num : (0 : ℝ) ≤ 14873 / 9000)
      rw [← Real.rpow_mul hHpos.le] at h2
      norm_num at h2
      exact h2
    have htot : (∑ E ∈ hA0_fin.toFinset, qNontriv E) ≤ K_const * (H : ℝ) ^ (14873 / 18000 : ℝ) := by
      calc (∑ E ∈ hA0_fin.toFinset, qNontriv E)
          ≤ ∑ E ∈ hA0_fin.toFinset,
              (pref * (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ)) *
                ((quadCl3 (sqfreePart E.B) : ℝ) + (quadCl3 (sqfreePart (-3 * E.B)) : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (pref * (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ)) *
              (∑ E ∈ hA0_fin.toFinset,
                ((quadCl3 (sqfreePart E.B) : ℝ) + (quadCl3 (sqfreePart (-3 * E.B)) : ℝ))) := by
            rw [Finset.mul_sum]
        _ ≤ (pref * (X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ)) * (8 * C₃' * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_uv (by positivity)
        _ = K_const * ((X : ℝ) ^ (11 / 2250 + 1943 / 3000 : ℝ) * (X : ℝ)) := by
            dsimp only [K_const, pref]; ring
        _ ≤ K_const * (H : ℝ) ^ (14873 / 18000 : ℝ) :=
            mul_le_mul_of_nonneg_left hX_pow hK_nn
    exact htot.trans hH_asym
  filter_upwards [hB0_bound, hA0_bound] with H hB0 hA0
  change (∑ᶠ E : {E ∈ heightLE H | E.A = 0 ∨ E.B = 0}, qNontriv E.1) ≤ ε * (H : ℝ) ^ (5 / 6 : ℝ)
  rw [finsum_split_special H qNontriv]
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1
