import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-!
Reduction R1 of EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R2.H3

Constructs the cohomological 5-Selmer group Sel_5(E) inside H^1(G_Q, E[5]) and decomposes
Bhargava-Shankar Theorem 1 (asymptotic average of |E(Q)/5E(Q)| * |Sha(E)[5]| is at most 6)
into three independent components:
1. H1: Kummer 5-Selmer exact sequence bound |E(Q)/5E(Q)| * |Sha(E)[5]| <= |Sel_5(E)|.
2. H2: Congruence-class Bhargava-Shankar nontrivial 5-Selmer bound on the positive-discriminant
   locus (4*A^3 + 27*B^2 < 0, real volume fraction 1/5).
3. H3: Congruence-class Bhargava-Shankar nontrivial 5-Selmer bound on the negative-discriminant
   locus (0 < 4*A^3 + 27*B^2, real volume fraction 4/5).

Unconditionally proved inside this file:
- Exact PPVW 5.1.1 height-counting asymptotic card_heightLE_tendsto
  ((heightLE H).ncard : R) / H^(5/6) -> 2^(4/3) * 3^(-3/2) / Re(zeta(10))
  (adapted from the merged proof by @steveDOTdigital).
- Construction of the discrete Galois representation on E(Qbar)[5], the equivariant inclusion
  into E.toWeierstrass.galoisRepresentation, and the cohomological 5-Selmer subgroup Sel_5(E)
  as the preimage of E.toWeierstrass.tateShafarevich.
- Convergence of the finite Euler product prod_{p < Y} (1 - p^(-10)) to ((riemannZeta 10).re)^(-1).
- Exact Chinese Remainder Theorem residue count and density
  |R(S)| / (QA S * QB S) = prod_{p in S} (1 - p^(-10)) for S = Nat.primesBelow Y.
- Exact 2-way discriminant-sign stratification and fiberwise congruence-class decomposition.
-/

-- Credit: @bigdegenenergy
-- Credit: @steveDOTdigital

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2_H3_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open CategoryTheory ContinuousCohomology Filter Finset
open scoped BigOperators Topology Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

/- ### Part 1: Unconditional PPVW 5.1.1 height-counting asymptotic -/

private def Good (a b : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ a ∧ p ^ 6 ∣ b)
private def commonRoot (a b : ℕ) := (Nat.floorRoot 4 a).gcd (Nat.floorRoot 6 b)

private lemma root_dvd (a b d : ℕ) : d ∣ commonRoot a b ↔ d ^ 4 ∣ a ∧ d ^ 6 ∣ b := by
  simp [commonRoot, Nat.dvd_gcd_iff, Nat.pow_dvd_iff_dvd_floorRoot]

private lemma good_iff (a b : ℕ) : Good a b ↔ commonRoot a b = 1 := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨p, prime, div⟩ := Nat.exists_prime_and_dvd ne
    exact h p prime ((root_dvd a b p).mp div)
  · intro eq p prime hp
    have h := (root_dvd a b p).mpr hp
    rw [eq] at h
    exact prime.not_dvd_one h

private noncomputable def posCount (A B : ℕ) := by
  classical
  exact (((Ioc 0 A) ×ˢ (Ioc 0 B)).filter (fun z : ℕ × ℕ => Good z.1 z.2)).card

private lemma weight (A a b : ℕ) (ha : 0 < a) (ub : a ≤ A) :
    (if Good a b then 1 else 0 : ℝ) =
      ∑ d ∈ Ioc 0 A, if d ^ 4 ∣ a ∧ d ^ 6 ∣ b then (μ d : ℝ) else 0 := by
  classical
  let g := commonRoot a b
  have gn : g ≠ 0 :=
    Nat.gcd_ne_zero_left (Nat.floorRoot_ne_zero.mpr ⟨(by decide : 4 ≠ 0), ha.ne'⟩)
  have divisors : (Ioc 0 A).filter (fun d => d ^ 4 ∣ a ∧ d ^ 6 ∣ b) = g.divisors := by
    ext d
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors, ← root_dvd]
    constructor
    · exact fun h => ⟨h.2, gn⟩
    · rintro ⟨dvd, _⟩
      have h := ((root_dvd a b d).mp dvd).1
      have le : d ^ 4 ≤ a := Nat.le_of_dvd ha h
      have pos : d ≠ 0 := fun z => gn (by simpa [z] using dvd)
      have de := Nat.le_self_pow (a := d) (by decide : 4 ≠ 0)
      exact ⟨⟨Nat.pos_of_ne_zero pos, by omega⟩, dvd⟩
  rw [← sum_filter, divisors]
  have mi : ∑ d ∈ g.divisors, μ d = (if g = 1 then 1 else 0 : ℤ) := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [good_iff]
  by_cases one : g = 1
  · have e : commonRoot a b = 1 := one
    simp only [if_pos one] at mi
    simp only [if_pos e]
    exact_mod_cast mi.symm
  · have e : commonRoot a b ≠ 1 := one
    simp only [if_neg one] at mi
    simp only [if_neg e]
    exact_mod_cast mi.symm

private lemma exact_box (A B : ℕ) : (posCount A B : ℝ) =
    ∑ d ∈ Ioc 0 A, (μ d : ℝ) * (A / d ^ 4 : ℕ) * (B / d ^ 6 : ℕ) := by
  classical
  let P := (Ioc 0 A) ×ˢ (Ioc 0 B)
  have muls (d : ℕ) :
      (P.filter (fun z => d ^ 4 ∣ z.1 ∧ d ^ 6 ∣ z.2)).card = (A / d ^ 4) * (B / d ^ 6) := by
    have eq : P.filter (fun z => d ^ 4 ∣ z.1 ∧ d ^ 6 ∣ z.2) =
        ((Ioc 0 A).filter (fun x => d ^ 4 ∣ x)) ×ˢ ((Ioc 0 B).filter (fun y => d ^ 6 ∣ y)) := by
      ext ⟨x, y⟩
      simp only [P, mem_filter, mem_product]
      tauto
    rw [eq, card_product, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  calc
    _ = ∑ z ∈ P, (if Good z.1 z.2 then 1 else 0 : ℝ) := by simp [posCount, P]
    _ = ∑ z ∈ P, ∑ d ∈ Ioc 0 A, (if d ^ 4 ∣ z.1 ∧ d ^ 6 ∣ z.2 then (μ d : ℝ) else 0) := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨hz1, _⟩ := mem_product.mp hz
      exact weight A z.1 z.2 (mem_Ioc.mp hz1).1 (mem_Ioc.mp hz1).2
    _ = ∑ d ∈ Ioc 0 A, ∑ z ∈ P, (if d ^ 4 ∣ z.1 ∧ d ^ 6 ∣ z.2 then (μ d : ℝ) else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, muls]
      push_cast
      ring

private lemma mobius_series : (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 10) = 1 / (riemannZeta 10).re := by
  let s := ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 10
  have castS : (s : ℂ) = LSeries (fun n : ℕ => (μ n : ℂ)) 10 := by
    rw [show (s : ℂ) = _ from Complex.ofReal_tsum (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 10)]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n; simp [LSeries.term]
    · rw [LSeries.term, if_neg hn]
      push_cast
      rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have eq := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 10) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), ← castS] at eq
  have re := congrArg Complex.re eq
  simp [Complex.mul_re] at re
  change s = _
  apply (eq_div_iff (show (riemannZeta 10).re ≠ 0 by
    intro z; rw [z, zero_mul] at re; norm_num at re)).mpr
  simpa [mul_comm] using re

private noncomputable def ratio (k d A : ℕ) : ℝ := ((A / d ^ k : ℕ) : ℝ) / (A : ℝ)

private lemma ratio_le (k d A : ℕ) : ratio k d A ≤ 1 / (d : ℝ) ^ k := by
  by_cases ha : A = 0
  · simp [ratio, ha]
  by_cases hd : d ^ k = 0
  · have hz : (d : ℝ) ^ k = 0 := by exact_mod_cast hd
    simp [ratio, hd, hz]
  have hA : 0 < (A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hD : 0 < (d : ℝ) ^ k := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [ratio, div_le_div_iff₀ hA hD, one_mul]
  exact_mod_cast Nat.div_mul_le_self A (d ^ k)

private lemma ratio_lim (k d : ℕ) : Tendsto (ratio k d) atTop (𝓝 (1 / (d : ℝ) ^ k)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ)
    (a := 1 / (d : ℝ) ^ k) (by positivity)).comp tendsto_natCast_atTop_atTop
  apply h.congr
  intro a
  simp only [Function.comp_apply, ratio]
  rw [one_div_mul_eq_div, ← Nat.cast_pow, Nat.floor_div_natCast, Nat.floor_natCast]

private lemma pos_density (A B : ℕ → ℕ) (ga : Tendsto A atTop atTop) (gb : Tendsto B atTop atTop) :
    Tendsto (fun H => (posCount (A H) (B H) : ℝ) / ((A H : ℝ) * (B H : ℝ)))
      atTop (𝓝 (1 / (riemannZeta 10).re)) := by
  classical
  let f (H d : ℕ) := (μ d : ℝ) * ratio 4 d (A H) * ratio 6 d (B H)
  have aux (d : ℕ) : (1 / (d : ℝ) ^ 4) * (1 / (d : ℝ) ^ 6) = 1 / (d : ℝ) ^ 10 := by
    rw [div_mul_div_comm, ← pow_add]; norm_num
  have lim (d : ℕ) : Tendsto (fun H => f H d) atTop (𝓝 ((μ d : ℝ) / (d : ℝ) ^ 10)) := by
    have h := ((tendsto_const_nhds (x := (μ d : ℝ))).mul ((ratio_lim 4 d).comp ga)).mul
      ((ratio_lim 6 d).comp gb)
    rw [mul_assoc, aux] at h
    simpa only [f, Function.comp_apply, div_eq_mul_inv, one_mul] using h
  have major (H d : ℕ) : ‖f H d‖ ≤ 1 / (d : ℝ) ^ 10 := by
    have mu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have p (k A : ℕ) : 0 ≤ ratio k d A := by unfold ratio; positivity
    rw [← aux, show ‖f H d‖ = |(μ d : ℝ)| * ratio 4 d (A H) * ratio 6 d (B H) by
      simp [f, Real.norm_eq_abs, abs_of_nonneg (p _ _)]]
    calc
      _ ≤ (1 * (1 / (d : ℝ) ^ 4)) * (1 / (d : ℝ) ^ 6) :=
        mul_le_mul (mul_le_mul mu (ratio_le ..) (p ..) zero_le_one) (ratio_le ..) (p ..) (by positivity)
      _ = _ := by rw [one_mul]
  have conv := tendsto_tsum_of_dominated_convergence
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 10)) lim
    (Eventually.of_forall major)
  rw [mobius_series] at conv
  apply conv.congr
  intro H
  have tail (d : ℕ) (hd : d ∉ Ioc 0 (A H)) : f H d = 0 := by
    by_cases zero : d = 0
    · simp [f, zero]
    have gt : A H < d := by simpa [mem_Ioc, Nat.pos_of_ne_zero zero] using hd
    have div : A H / d ^ 4 = 0 := Nat.div_eq_of_lt (gt.trans_le (Nat.le_self_pow (by decide) d))
    simp [f, ratio, div]
  rw [tsum_eq_sum tail, exact_box, Finset.sum_div]
  apply sum_congr rfl
  intro d _
  dsimp [f, ratio]
  ring

private noncomputable def positive (A B : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 A) ×ˢ (Ioc 0 B)).filter (fun z => Good z.1 z.2)

private noncomputable def signedBox (A B : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(A : ℤ)) A) ×ˢ (Icc (-(B : ℤ)) B)).filter (fun z => Good z.1.natAbs z.2.natAbs)

private def pm (s : Bool) (n : ℕ) : ℤ := if s then n else -(n : ℤ)

private lemma abs_pm (s : Bool) (n : ℕ) : (pm s n).natAbs = n := by
  cases s <;> simp [pm]

private lemma pm_inj {i j : Bool} {n m : ℕ} (hn : 0 < n) (e : pm i n = pm j m) :
    i = j ∧ n = m := by
  have h := congrArg Int.natAbs e
  simp only [abs_pm] at h
  subst m
  cases i <;> cases j <;> simp_all [pm]

private lemma pm_rep (x : ℤ) : ∃ i, pm i x.natAbs = x := by
  rcases Int.natAbs_eq x with h | h
  · exact ⟨true, by simpa [pm] using h.symm⟩
  · exact ⟨false, by simpa [pm] using h.symm⟩

private lemma signed_bounds (A B : ℕ) : 4 * posCount A B ≤ (signedBox A B).card ∧
    (signedBox A B).card ≤ 4 * posCount A B + (2 * A + 1) + (2 * B + 1) := by
  classical
  let U := signedBox A B
  let K := U.filter fun z => z.1 ≠ 0 ∧ z.2 ≠ 0
  let S := positive A B
  let D := (univ : Finset (Bool × Bool)) ×ˢ S
  let f (z : (Bool × Bool) × (ℕ × ℕ)) := (pm z.1.1 z.2.1, pm z.1.2 z.2.2)
  have posInfo {z : ℕ × ℕ} :
      z ∈ S ↔ (0 < z.1 ∧ z.1 ≤ A) ∧ (0 < z.2 ∧ z.2 ≤ B) ∧ Good z.1 z.2 := by
    simp [S, positive, and_assoc]
  have signedInfo {z : ℤ × ℤ} :
      z ∈ U ↔ z.1.natAbs ≤ A ∧ z.2.natAbs ≤ B ∧ Good z.1.natAbs z.2.natAbs := by
    simp only [U, signedBox, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨ax, bx⟩, ⟨ay, by'⟩⟩, g⟩
      exact ⟨by omega, by omega, g⟩
    · rintro ⟨a, b, g⟩
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, g⟩
  have bij : D.card = K.card := by
    apply card_bij (fun z _ => f z)
    · intro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hz
      obtain ⟨⟨ap, au⟩, ⟨bp, bu⟩, good⟩ := posInfo.mp (mem_product.mp hz).2
      change 0 < a at ap
      change 0 < b at bp
      apply mem_filter.mpr
      refine ⟨signedInfo.mpr ?_, ?_⟩
      · simpa only [f, abs_pm] using And.intro au (And.intro bu good)
      · dsimp [f]
        constructor <;> intro e <;> have hh := congrArg Int.natAbs e <;>
          simp [abs_pm] at hh <;> omega
    · intro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hz ⟨⟨i', j'⟩, ⟨a', b'⟩⟩ _ eq
      obtain ⟨⟨ap, _⟩, ⟨bp, _⟩, _⟩ := posInfo.mp (mem_product.mp hz).2
      obtain ⟨rfl, rfl⟩ := pm_inj ap (congrArg Prod.fst eq)
      obtain ⟨rfl, rfl⟩ := pm_inj bp (congrArg Prod.snd eq)
      rfl
    · intro ⟨x, y⟩ h
      obtain ⟨su, xn, yn⟩ := mem_filter.mp h
      obtain ⟨xu, yu, good⟩ := signedInfo.mp su
      obtain ⟨i, hi⟩ := pm_rep x
      obtain ⟨j, hj⟩ := pm_rep y
      refine ⟨((i, j), x.natAbs, y.natAbs), mem_product.mpr ⟨mem_univ _, posInfo.mpr ?_⟩,
        Prod.ext hi hj⟩
      exact ⟨⟨Int.natAbs_pos.mpr xn, xu⟩, ⟨Int.natAbs_pos.mpr yn, yu⟩, good⟩
  have kc : K.card = 4 * posCount A B := by
    rw [← bij, show D.card = _ from card_product _ _]
    have bo : (univ : Finset (Bool × Bool)).card = 4 := by decide
    rw [bo]
    rfl
  refine ⟨kc ▸ card_le_card (filter_subset _ _), ?_⟩
  let Xaxis := (Icc (-(A : ℤ)) A) ×ˢ ({0} : Finset ℤ)
  let Yaxis := ({0} : Finset ℤ) ×ˢ (Icc (-(B : ℤ)) B)
  have sx : Xaxis.card = 2 * A + 1 := by simp [Xaxis, Int.card_Icc]; omega
  have sy : Yaxis.card = 2 * B + 1 := by simp [Yaxis, Int.card_Icc]; omega
  have sub : U ⊆ K ∪ Xaxis ∪ Yaxis := by
    intro z hz
    obtain ⟨a, b⟩ := mem_product.mp (mem_filter.mp hz).1
    by_cases y : z.2 = 0
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨a, mem_singleton.mpr y⟩))
    by_cases x : z.1 = 0
    · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr x, b⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz, x, y⟩))
  have le := card_le_card sub
  have p := card_union_le K Xaxis
  have q := card_union_le (K ∪ Xaxis) Yaxis
  change U.card ≤ _
  omega

private lemma signed_density (A B : ℕ → ℕ) (ga : Tendsto A atTop atTop) (gb : Tendsto B atTop atTop) :
    Tendsto (fun H => ((signedBox (A H) (B H)).card : ℝ) / ((A H : ℝ) * (B H : ℝ)))
      atTop (𝓝 (4 * (1 / (riemannZeta 10).re))) := by
  have pos := (pos_density A B ga gb).const_mul 4
  have ai : Tendsto (fun H => (A H : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ga)
  have bi : Tendsto (fun H => (B H : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp gb)
  have top := ((pos.add (ai.const_mul 2)).add (bi.const_mul 2)).add ((ai.mul bi).const_mul 2)
  simp only [mul_zero, add_zero] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' pos top
  · filter_upwards with H
    have lo := (signed_bounds (A H) (B H)).1
    have realLo : 4 * (posCount (A H) (B H) : ℝ) ≤ (signedBox (A H) (B H)).card := by
      exact_mod_cast lo
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right realLo (by positivity)
  · filter_upwards [ga.eventually (eventually_ge_atTop 1),
      gb.eventually (eventually_ge_atTop 1)] with H ha hb
    have high := (signed_bounds (A H) (B H)).2
    have up : ((signedBox (A H) (B H)).card : ℝ) ≤
        4 * (posCount (A H) (B H) : ℝ) + (2 * (A H : ℝ) + 1) + (2 * (B H : ℝ) + 1) := by
      exact_mod_cast high
    have a : 0 < (A H : ℝ) := by exact_mod_cast ha
    have b : 0 < (B H : ℝ) := by exact_mod_cast hb
    change _ / ((A H : ℝ) * (B H : ℝ)) ≤
      4 * ((posCount (A H) (B H) : ℝ) / ((A H : ℝ) * (B H : ℝ))) +
        2 * (A H : ℝ)⁻¹ + 2 * (B H : ℝ)⁻¹ + 2 * ((A H : ℝ)⁻¹ * (B H : ℝ)⁻¹)
    apply (div_le_iff₀ (mul_pos a b)).mpr
    refine up.trans_eq ?_
    field_simp [a.ne', b.ne']
    ring

private noncomputable def cscale (k c : ℕ) : ℝ := (c : ℝ) ^ (-(1 / (k : ℝ)))
private noncomputable def width (k c H : ℕ) : ℕ :=
  ⌊cscale k c * (H : ℝ) ^ (1 / (k : ℝ))⌋₊

private lemma width_iff (k c H n : ℕ) (hk : 0 < k) (hc : 0 < c) :
    n ≤ width k c H ↔ c * n ^ k ≤ H := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have cp : 0 < (c : ℝ) := by exact_mod_cast hc
  have sc : 0 < cscale k c := Real.rpow_pos_of_pos cp _
  let w := cscale k c * (H : ℝ) ^ (1 / (k : ℝ))
  have wn : 0 ≤ w := by dsimp [w]; positivity
  have val : w ^ k = (H : ℝ) / c := by
    rw [show w = _ from rfl, mul_pow, cscale, ← Real.rpow_mul_natCast cp.le,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg H), neg_mul, one_div_mul_cancel kp.ne',
      Real.rpow_neg_one, Real.rpow_one]
    ring
  change n ≤ ⌊w⌋₊ ↔ _
  rw [Nat.le_floor_iff wn, ← Real.rpow_le_rpow_iff (Nat.cast_nonneg n) wn kp,
    Real.rpow_natCast, Real.rpow_natCast, val, le_div_iff₀ cp]
  exact_mod_cast (by rw [Nat.mul_comm c] : n ^ k * c ≤ H ↔ c * n ^ k ≤ H)

private lemma width_limits (k c : ℕ) (hk : 0 < k) (hc : 0 < c) :
    Tendsto (width k c) atTop atTop ∧
    Tendsto (fun H : ℕ => (width k c H : ℝ) / (H : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 (cscale k c)) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have cp : 0 < (c : ℝ) := by exact_mod_cast hc
  have sc : 0 < cscale k c := Real.rpow_pos_of_pos cp _
  have power : Tendsto (fun H : ℕ => (H : ℝ) ^ (1 / (k : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  exact ⟨tendsto_nat_floor_atTop.comp ((tendsto_const_mul_atTop_of_pos sc).mpr power),
    (tendsto_nat_floor_mul_div_atTop sc.le).comp power⟩

private lemma coeffCount (H : ℕ) :
    {z : ℤ × ℤ | max (4 * z.1.natAbs ^ 3) (27 * z.2.natAbs ^ 2) ≤ H ∧
      ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ z.1 ∧ (p ^ 6 : ℤ) ∣ z.2)}.ncard =
      (signedBox (width 3 4 H) (width 2 27 H)).card := by
  classical
  have coord (x : ℤ) (n : ℕ) : (-(n : ℤ) ≤ x ∧ x ≤ n) ↔ x.natAbs ≤ n := by omega
  have red (a b : ℤ) : Good a.natAbs b.natAbs ↔
      (∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ a ∧ (p ^ 6 : ℤ) ∣ b)) := by
    simp only [Good, ← Nat.cast_pow, Int.natCast_dvd]
  have eq : {z : ℤ × ℤ | max (4 * z.1.natAbs ^ 3) (27 * z.2.natAbs ^ 2) ≤ H ∧
      ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ z.1 ∧ (p ^ 6 : ℤ) ∣ z.2)} =
      (↑(signedBox (width 3 4 H) (width 2 27 H)) : Set (ℤ × ℤ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, signedBox, mem_filter, mem_product, mem_Icc,
      coord, width_iff 3 4 H _ (by decide) (by decide),
      width_iff 2 27 H _ (by decide) (by decide), max_le_iff, red]
  rw [eq, Set.ncard_coe_finset]

private lemma scale_value :
    4 * (1 / (riemannZeta 10).re) * (cscale 3 4 * cscale 2 27) =
      2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re := by
  have s : cscale 3 4 = (2 : ℝ) ^ (-2 / 3 : ℝ) := by
    calc
      _ = ((2 : ℝ) ^ (2 : ℕ)) ^ (-(1 / 3 : ℝ)) := by norm_num [cscale]
      _ = (2 : ℝ) ^ (((2 : ℕ) : ℝ) * (-(1 / 3 : ℝ))) := (Real.rpow_natCast_mul (by norm_num) 2 _).symm
      _ = _ := by norm_num
  have t : cscale 2 27 = (3 : ℝ) ^ (-3 / 2 : ℝ) := by
    calc
      _ = ((3 : ℝ) ^ (3 : ℕ)) ^ (-(1 / 2 : ℝ)) := by norm_num [cscale]
      _ = (3 : ℝ) ^ (((3 : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := (Real.rpow_natCast_mul (by norm_num) 3 _).symm
      _ = _ := by norm_num
  have u : (4 : ℝ) * 2 ^ (-2 / 3 : ℝ) = 2 ^ (4 / 3 : ℝ) := by
    calc
      _ = (2 : ℝ) ^ (2 : ℝ) * 2 ^ (-2 / 3 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ (2 + -2 / 3 : ℝ) := (Real.rpow_add (by norm_num) _ _).symm
      _ = _ := by norm_num
  rw [s, t, ← u]
  ring

private lemma coefficient_density : Tendsto (fun H : ℕ =>
    (({z : ℤ × ℤ | max (4 * z.1.natAbs ^ 3) (27 * z.2.natAbs ^ 2) ≤ H ∧
      ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ z.1 ∧ (p ^ 6 : ℤ) ∣ z.2)}.ncard : ℝ) /
      (H : ℝ) ^ (5 / 6 : ℝ)))
    atTop (𝓝 (2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re)) := by
  obtain ⟨ga, sa⟩ := width_limits 3 4 (by decide) (by decide)
  obtain ⟨gb, sb⟩ := width_limits 2 27 (by decide) (by decide)
  have prod := (signed_density _ _ ga gb).mul (sa.mul sb)
  rw [scale_value] at prod
  apply prod.congr'
  filter_upwards [eventually_ge_atTop 1, ga.eventually (eventually_ge_atTop 1),
    gb.eventually (eventually_ge_atTop 1)] with H hH hA hB
  have h : 0 < (H : ℝ) := by exact_mod_cast hH
  have a : 0 < (width 3 4 H : ℝ) := by exact_mod_cast hA
  have b : 0 < (width 2 27 H : ℝ) := by exact_mod_cast hB
  have pH : (H : ℝ) ^ (5 / 6 : ℝ) = (H : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add h]
    norm_num
  rw [coeffCount, pH]
  change (_ / ((width 3 4 H : ℝ) * (width 2 27 H : ℝ))) *
    (((width 3 4 H : ℝ) / (H : ℝ) ^ (1 / (3 : ℝ))) *
      ((width 2 27 H : ℝ) / (H : ℝ) ^ (1 / (2 : ℝ)))) = _
  field_simp [a.ne', b.ne', (Real.rpow_pos_of_pos h (1 / 3)).ne',
    (Real.rpow_pos_of_pos h (1 / 2)).ne']

private lemma singular_negligible : Tendsto (fun H : ℕ =>
    (({z : ℤ × ℤ | (max (4 * z.1.natAbs ^ 3) (27 * z.2.natAbs ^ 2) ≤ H ∧
      ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ z.1 ∧ (p ^ 6 : ℤ) ∣ z.2)) ∧
      4 * z.1 ^ 3 + 27 * z.2 ^ 2 = 0}.ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ)))
    atTop (𝓝 0) := by
  classical
  let S (H : ℕ) := {z : ℤ × ℤ | (max (4 * z.1.natAbs ^ 3) (27 * z.2.natAbs ^ 2) ≤ H ∧
      ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ z.1 ∧ (p ^ 6 : ℤ) ∣ z.2)) ∧
      4 * z.1 ^ 3 + 27 * z.2 ^ 2 = 0}
  have count (H : ℕ) : (S H).ncard ≤ 2 * H.sqrt + 1 := by
    let J := Finset.Icc (-(H.sqrt : ℤ)) (H.sqrt : ℤ)
    have bound : (S H).ncard ≤ (J : Set ℤ).ncard := by
      apply Set.ncard_le_ncard_of_injOn Prod.snd
      · rintro ⟨a, b⟩ hh
        have h := (max_le_iff.mp hh.1.1).2
        change 27 * b.natAbs ^ 2 ≤ H at h
        have hs : b.natAbs ≤ H.sqrt := Nat.le_sqrt'.mpr (by omega)
        change b ∈ Finset.Icc _ _
        rw [Finset.mem_Icc]; omega
      · rintro ⟨a, b⟩ hab ⟨c, e⟩ hce eq
        change b = e at eq; subst e
        have h₁ : 4 * a ^ 3 + 27 * b ^ 2 = 0 := hab.2
        have h₂ : 4 * c ^ 3 + 27 * b ^ 2 = 0 := hce.2
        have h₃ : a ^ 3 = c ^ 3 := by linarith
        obtain rfl := (show Odd 3 by decide).pow_injective h₃
        rfl
    rw [Set.ncard_coe_finset, Int.card_Icc] at bound
    omega
  change Tendsto (fun H : ℕ => ((S H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ)) atTop (𝓝 0)
  have hlim : Tendsto (fun H : ℕ => (3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul (3 : ℝ))
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with H hH
  have hx : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hx' : (0 : ℝ) < H := by linarith
  have hs := Real.nat_sqrt_le_real_sqrt (a := H)
  have hsq : (1 : ℝ) ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hx
  have hcc : ((S H).ncard : ℝ) ≤ 2 * (H.sqrt : ℝ) + 1 := by exact_mod_cast count H
  calc
    _ ≤ 3 * Real.sqrt H / (H : ℝ) ^ (5 / 6 : ℝ) := by gcongr; linarith
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hx']
      norm_num

private lemma card_heightLE_tendsto :
    Tendsto (fun H : ℕ => ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ))
      atTop (𝓝 (2 ^ (4 / 3 : ℝ) * 3 ^ (-3 / 2 : ℝ) / (riemannZeta 10).re)) := by
  classical
  let R (H : ℕ) := {z : ℤ × ℤ | max (4 * z.1.natAbs ^ 3) (27 * z.2.natAbs ^ 2) ≤ H ∧
      ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ z.1 ∧ (p ^ 6 : ℤ) ∣ z.2)}
  let T (H : ℕ) := {z : ℤ × ℤ | z ∈ R H ∧ 4 * z.1 ^ 3 + 27 * z.2 ^ 2 = 0}
  have hfin (H : ℕ) : (R H).Finite := by
    apply ((Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)).subset
    rintro ⟨a, b⟩ h
    obtain ⟨hh, _⟩ := h
    obtain ⟨ha, hb⟩ := max_le_iff.mp hh
    change 4 * a.natAbs ^ 3 ≤ H at ha
    change 27 * b.natAbs ^ 2 ≤ H at hb
    have ha' : a.natAbs ≤ H := by
      have := Nat.le_self_pow (by decide : 3 ≠ 0) a.natAbs; omega
    have hb' : b.natAbs ≤ H := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) b.natAbs; omega
    change (-(H : ℤ) ≤ a ∧ a ≤ H) ∧ (-(H : ℤ) ≤ b ∧ b ≤ H)
    omega
  have hcard (H : ℕ) : (heightLE H).ncard = (R H \ T H).ncard := by
    refine Set.ncard_congr'
      { toFun := fun E => ?_, invFun := fun z => ?_, left_inv := ?_, right_inv := ?_ }
    · refine ⟨(E.val.A, E.val.B), ⟨E.property, E.val.reduced⟩, ?_⟩
      exact fun h => E.val.Δ_ne_zero h.2
    · obtain ⟨⟨a, b⟩, hz⟩ := z
      exact ⟨⟨a, b, hz.1.2, fun e => hz.2 ⟨hz.1, e⟩⟩, hz.1.1⟩
    · rintro ⟨⟨a, b, hr, hn⟩, hh⟩; rfl
    · rintro ⟨⟨a, b⟩, h⟩; rfl
  have hl := (show Tendsto (fun H : ℕ => ((R H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ)) _ _ from
    coefficient_density).sub
    (show Tendsto (fun H : ℕ => ((T H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ)) _ _ from
      singular_negligible)
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards with H
  rw [hcard, ← sub_div]
  have h := Set.ncard_sdiff_add_ncard_of_subset (show T H ⊆ R H from fun _ h => h.1) (hfin H)
  have eqr : (((R H \ T H).ncard : ℕ) : ℝ) + (T H).ncard = (R H).ncard := by exact_mod_cast h
  congr 1
  linarith

/- ### Part 2: Cohomological 5-Selmer group, Euler product, and CRT congruence stratification -/

private noncomputable def sel5GroupCard (E : RatEllipticCurve) : ℕ :=
  (fun (k : Type) [CommRing k] [TopologicalSpace k]
      (G : TopRep k (Field.absoluteGaloisGroup ℚ))
      (S : AddSubgroup (continuousCohomology 1 G)) =>
    (fun (E5 : Submodule k G)
        (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
      let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
        toFun σ := {
          toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
          map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
          map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
          cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
        map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
        map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
      let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
        ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
          toFun P := P.1
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          cont := continuous_subtype_val
          isIntertwining' _ := by ext P; rfl }
      Nat.card (S.comap
        (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
      (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
      (fun σ P => by
        have hP : (5 : k) • P.1 = 0 := P.2
        change (5 : k) • G.ρ σ P.1 = 0
        rw [← map_smul, hP, map_zero]))
    ℤ E.toWeierstrass.galoisRepresentation E.toWeierstrass.tateShafarevich

private lemma riemannZeta_ten_re_pos : 0 < (riemannZeta 10).re := by
  let s : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (10 : ℕ)
  have h10 : riemannZeta (10 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    simpa using zeta_nat_eq_tsum_of_gt_one (k := 10) (by decide)
  have hcast : (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    rw [show (s : ℂ) = ∑' n : ℕ, ((1 / (n : ℝ) ^ (10 : ℕ) : ℝ) : ℂ) from
      Complex.ofReal_tsum (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ))]
    congr 1
    ext n
    push_cast
    rfl
  have hre : (riemannZeta 10).re = s := by
    rw [h10, ← hcast, Complex.ofReal_re]
  rw [hre]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h1 : (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) ≤ s :=
    hsum.le_tsum 1 (fun n _ => by positivity)
  linarith [show (0 : ℝ) < (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) by norm_num]

private lemma vol_const_pos :
    0 < (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) := by
  positivity

private lemma euler_prod_tendsto_inv_zeta_ten :
    Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))
      atTop (𝓝 ((riemannZeta 10).re)⁻¹) := by
  have hz : Tendsto (fun Y : ℕ => ∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹)
      atTop (𝓝 (riemannZeta (10 : ℂ))) :=
    riemannZeta_eulerProduct (by norm_num)
  have hre : Tendsto (fun Y : ℕ =>
      (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹).re)
      atTop (𝓝 (riemannZeta (10 : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hz
  have hcast : ∀ Y : ℕ,
      (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹).re =
        (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))⁻¹ := by
    intro Y
    have hprod : (∏ p ∈ Nat.primesBelow Y, (1 - (p : ℂ) ^ (-(10 : ℂ)))⁻¹) =
        (((∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      congr 1
      rw [Complex.cpow_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_natCast,
        show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [hprod, Complex.ofReal_re]
  have hinv := hre.inv₀ riemannZeta_ten_re_pos.ne'
  refine hinv.congr fun Y => ?_
  rw [hcast Y, inv_inv]

private def QA (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 4
private def QB (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 6

private lemma QA_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < QA S :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 4

private lemma QB_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < QB S :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 6

private lemma castHom_eq_zero_iff_dvd {k d : ℕ} [NeZero k] (hd : d ∣ k) (x : ZMod k) :
    ZMod.castHom hd (ZMod d) x = 0 ↔ d ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private lemma dvd_int_iff_dvd_zmod_val {k d : ℕ} [NeZero k] (hd : d ∣ k) (A : ℤ) :
    (d : ℤ) ∣ A ↔ d ∣ (A : ZMod k).val := by
  rw [← castHom_eq_zero_iff_dvd hd (A : ZMod k), map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma chineseRemainder_fst_val_dvd {m n : ℕ} [NeZero (m * n)] (h : m.Coprime n)
    (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).1 = 0 ↔ m ∣ x.val := by
  have h1 : (ZMod.chineseRemainder h x).1 = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [h1, ZMod.natCast_eq_zero_iff]

private lemma chineseRemainder_snd_val_dvd {m n d : ℕ} [NeZero (m * n)] [NeZero n]
    (h : m.Coprime n) (hd : d ∣ n) (x : ZMod (m * n)) :
    d ∣ (ZMod.chineseRemainder h x).2.val ↔ d ∣ x.val := by
  have h2 : (ZMod.chineseRemainder h x).2 = (x.val : ZMod n) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    rfl
  rw [← castHom_eq_zero_iff_dvd hd (ZMod.chineseRemainder h x).2, h2, map_natCast,
    ZMod.natCast_eq_zero_iff]

private lemma card_filter_zmod_congr {a₁ a₂ b₁ b₂ : ℕ}
    [NeZero a₁] [NeZero a₂] [NeZero b₁] [NeZero b₂]
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    (Finset.univ.filter fun x : ZMod a₁ × ZMod b₁ => P x.1.val x.2.val).card =
    (Finset.univ.filter fun x : ZMod a₂ × ZMod b₂ => P x.1.val x.2.val).card := by
  subst ha hb
  refine congrArg Finset.card ?_
  ext x
  simp

private lemma card_crt_step {m₁ n₁ m₂ n₂ : ℕ}
    [NeZero m₁] [NeZero n₁] [NeZero m₂] [NeZero n₂]
    (hcop₁ : m₁.Coprime n₁) (hcop₂ : m₂.Coprime n₂)
    (S' : Finset ℕ) (hS'A : ∀ q ∈ S', q ^ 4 ∣ n₁) (hS'B : ∀ q ∈ S', q ^ 6 ∣ n₂) :
    (Finset.univ.filter fun x : ZMod (m₁ * n₁) × ZMod (m₂ * n₂) =>
      ¬ (m₁ ∣ x.1.val ∧ m₂ ∣ x.2.val) ∧
      ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card =
    (m₁ * m₂ - 1) *
      (Finset.univ.filter fun y : ZMod n₁ × ZMod n₂ =>
        ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)).card := by
  classical
  let e₁ := ZMod.chineseRemainder hcop₁
  let e₂ := ZMod.chineseRemainder hcop₂
  let L : Finset (ZMod (m₁ * n₁) × ZMod (m₂ * n₂)) :=
    Finset.univ.filter fun x =>
      ¬ (m₁ ∣ x.1.val ∧ m₂ ∣ x.2.val) ∧
      ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)
  let R₁ : Finset (ZMod m₁ × ZMod m₂) := Finset.univ.erase (0, 0)
  let R₂ : Finset (ZMod n₁ × ZMod n₂) :=
    Finset.univ.filter fun y => ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)
  have hbij : L.card = (R₁ ×ˢ R₂).card := by
    refine Finset.card_bij
      (fun x _ => (((e₁ x.1).1, (e₂ x.2).1), ((e₁ x.1).2, (e₂ x.2).2))) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨_, hnotm, hnotS'⟩
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        have h1 : (e₁ x.1).1 = 0 := congrArg Prod.fst h0
        have h2 : (e₂ x.2).1 = 0 := congrArg Prod.snd h0
        exact hnotm ⟨(chineseRemainder_fst_val_dvd hcop₁ x.1).mp h1,
          (chineseRemainder_fst_val_dvd hcop₂ x.2).mp h2⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun q hq hdiv => hnotS' q hq ?_⟩
        exact ⟨(chineseRemainder_snd_val_dvd hcop₁ (hS'A q hq) x.1).mp hdiv.1,
          (chineseRemainder_snd_val_dvd hcop₂ (hS'B q hq) x.2).mp hdiv.2⟩
    · intro x₁ _ x₂ _ hEq
      have hf : ((e₁ x₁.1).1, (e₂ x₁.2).1) = ((e₁ x₂.1).1, (e₂ x₂.2).1) := congrArg Prod.fst hEq
      have hs : ((e₁ x₁.1).2, (e₂ x₁.2).2) = ((e₁ x₂.1).2, (e₂ x₂.2).2) := congrArg Prod.snd hEq
      rcases Prod.mk.inj hf with ⟨hf1, hf2⟩
      rcases Prod.mk.inj hs with ⟨hs1, hs2⟩
      exact Prod.ext (e₁.injective (Prod.ext hf1 hs1)) (e₂.injective (Prod.ext hf2 hs2))
    · intro z hz
      rw [Finset.mem_product] at hz
      rcases hz with ⟨hz1, hz2⟩
      rw [Finset.mem_erase] at hz1
      rw [Finset.mem_filter] at hz2
      let x : ZMod (m₁ * n₁) × ZMod (m₂ * n₂) :=
        (e₁.symm (z.1.1, z.2.1), e₂.symm (z.1.2, z.2.2))
      have hx1 : e₁ x.1 = (z.1.1, z.2.1) := e₁.apply_symm_apply _
      have hx2 : e₂ x.2 = (z.1.2, z.2.2) := e₂.apply_symm_apply _
      refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro hdiv
          have h1 : (e₁ x.1).1 = 0 := (chineseRemainder_fst_val_dvd hcop₁ x.1).mpr hdiv.1
          have h2 : (e₂ x.2).1 = 0 := (chineseRemainder_fst_val_dvd hcop₂ x.2).mpr hdiv.2
          rw [hx1] at h1
          rw [hx2] at h2
          exact hz1.1 (Prod.ext h1 h2)
        · intro q hq hdiv
          have h1 : q ^ 4 ∣ (e₁ x.1).2.val :=
            (chineseRemainder_snd_val_dvd hcop₁ (hS'A q hq) x.1).mpr hdiv.1
          have h2 : q ^ 6 ∣ (e₂ x.2).2.val :=
            (chineseRemainder_snd_val_dvd hcop₂ (hS'B q hq) x.2).mpr hdiv.2
          rw [hx1] at h1
          rw [hx2] at h2
          exact hz2.2 q hq ⟨h1, h2⟩
      · rw [hx1, hx2]
  have hR1 : R₁.card = m₁ * m₂ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, ZMod.card]
  simpa only [L, R₂, Finset.card_product, hR1] using hbij

private lemma card_validResidues_aux (S : Finset ℕ) :
    ∀ (_ : ∀ p ∈ S, p.Prime) [NeZero (QA S)] [NeZero (QB S)],
      (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
        ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card =
      ∏ p ∈ S, (p ^ 10 - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _
    have hQA : QA ∅ = 1 := by simp [QA]
    have hQB : QB ∅ = 1 := by simp [QB]
    have hcongr := card_filter_zmod_congr hQA hQB (fun _ _ => True)
    have hfilt : (Finset.univ.filter fun x : ZMod (QA ∅) × ZMod (QB ∅) =>
        ∀ p ∈ (∅ : Finset ℕ), ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card =
      (Finset.univ.filter fun _ : ZMod (QA ∅) × ZMod (QB ∅) => True).card := by
      refine congrArg Finset.card ?_
      ext x
      simp
    rw [hfilt, hcongr]
    simp
  | @insert p S' hp ih =>
    intro hS _ _
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S')
    have hS'_prime : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hQA_eq : QA (insert p S') = p ^ 4 * QA S' := Finset.prod_insert hp
    have hQB_eq : QB (insert p S') = p ^ 6 * QB S' := Finset.prod_insert hp
    have : NeZero (p ^ 4) := ⟨(pow_pos hp_prime.pos 4).ne'⟩
    have : NeZero (p ^ 6) := ⟨(pow_pos hp_prime.pos 6).ne'⟩
    have : NeZero (QA S') := ⟨(QA_pos S' hS'_prime).ne'⟩
    have : NeZero (QB S') := ⟨(QB_pos S' hS'_prime).ne'⟩
    have hcopA : (p ^ 4).Coprime (QA S') := by
      unfold QA
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((hp_prime.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp_prime (hS'_prime q hq)).mp hd)).pow_left 4).pow_right 4
    have hcopB : (p ^ 6).Coprime (QB S') := by
      unfold QB
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((hp_prime.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp_prime (hS'_prime q hq)).mp hd)).pow_left 6).pow_right 6
    have hS'A : ∀ q ∈ S', q ^ 4 ∣ QA S' := fun q hq => Finset.dvd_prod_of_mem _ hq
    have hS'B : ∀ q ∈ S', q ^ 6 ∣ QB S' := fun q hq => Finset.dvd_prod_of_mem _ hq
    have hcongr := card_filter_zmod_congr hQA_eq hQB_eq
      (fun a b => ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ a ∧ q ^ 6 ∣ b))
    have hfilt_eq :
        (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
          ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card =
        (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
          ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val) ∧
          ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := by
      refine congrArg Finset.card ?_
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp]
    have hstep := card_crt_step hcopA hcopB S' hS'A hS'B
    have hih := ih hS'_prime
    calc (Finset.univ.filter fun x : ZMod (QA (insert p S')) × ZMod (QB (insert p S')) =>
            ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card
        = (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
            ∀ q ∈ insert p S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := by
          convert hcongr
      _ = (Finset.univ.filter fun x : ZMod (p ^ 4 * QA S') × ZMod (p ^ 6 * QB S') =>
            ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val) ∧
            ∀ q ∈ S', ¬ (q ^ 4 ∣ x.1.val ∧ q ^ 6 ∣ x.2.val)).card := hfilt_eq
      _ = (p ^ 4 * p ^ 6 - 1) *
            (Finset.univ.filter fun y : ZMod (QA S') × ZMod (QB S') =>
              ∀ q ∈ S', ¬ (q ^ 4 ∣ y.1.val ∧ q ^ 6 ∣ y.2.val)).card := by
          convert hstep
      _ = (p ^ 4 * p ^ 6 - 1) * ∏ q ∈ S', (q ^ 10 - 1) := by
          rw [hih]
      _ = ∏ q ∈ insert p S', (q ^ 10 - 1) := by
          rw [Finset.prod_insert hp, show p ^ 4 * p ^ 6 = p ^ 10 by ring]

private lemma card_validResidues (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
      ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card =
    ∏ p ∈ S, (p ^ 10 - 1) :=
  card_validResidues_aux S hS

private lemma validResidues_density (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    (((Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
        ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card : ℝ) /
      ((QA S : ℝ) * (QB S : ℝ))) =
    ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := by
  rw [card_validResidues S hS]
  have hden : ((QA S : ℝ) * (QB S : ℝ)) = ∏ p ∈ S, (p : ℝ) ^ (10 : ℕ) := by
    unfold QA QB
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    ring
  rw [hden]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := hS p hp
  have hp_pos_base : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (10 : ℕ) := by positivity
  have h1le : 1 ≤ p ^ 10 := one_le_pow₀ hp_prime.one_lt.le
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, sub_div, div_self hp_pos.ne', one_div]

private lemma card_validResidues_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)] :
    0 < (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
      ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)).card := by
  rw [card_validResidues S hS]
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : 2 ≤ p := (hS p hp).two_le
  have hpow : 2 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp2 10
  omega

private lemma finsum_partition_disc_sign (H : ℕ) (f : RatEllipticCurve → ℝ) :
    (∑ᶠ E : heightLE H, f E.1) =
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, f E.1) +
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, f E.1) := by
  classical
  have hfin : (heightLE H).Finite :=
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2.heightLE_finite H
  have hpos : ({E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}).Finite :=
    hfin.subset fun _ h => h.1
  have hneg : ({E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}).Finite :=
    hfin.subset fun _ h => h.1
  rw [finsum_set_coe_eq_finsum_mem (f := f),
    finsum_set_coe_eq_finsum_mem (f := f),
    finsum_set_coe_eq_finsum_mem (f := f),
    finsum_mem_eq_finite_toFinset_sum f hfin,
    finsum_mem_eq_finite_toFinset_sum f hpos,
    finsum_mem_eq_finite_toFinset_sum f hneg]
  let U := hfin.toFinset
  let U_pos := U.filter fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0
  let U_neg := U.filter fun E => ¬ (4 * E.A ^ 3 + 27 * E.B ^ 2 < 0)
  have hpos_eq : hpos.toFinset = U_pos := by
    ext E
    simp [U_pos, U]
  have hneg_eq : hneg.toFinset = U_neg := by
    ext E
    simp only [U_neg, U, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter]
    constructor
    · rintro ⟨hH, hgt⟩
      exact ⟨hH, by omega⟩
    · rintro ⟨hH, hnotlt⟩
      have hΔ := E.Δ_ne_zero
      exact ⟨hH, by omega⟩
  rw [hpos_eq, hneg_eq]
  exact (Finset.sum_filter_add_sum_filter_not U (fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) f).symm

private lemma finsum_fiberwise_validResidues
    (H : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    [NeZero (QA S)] [NeZero (QB S)]
    (P : RatEllipticCurve → Prop) (f : RatEllipticCurve → ℝ) :
    (∑ᶠ E : {E ∈ heightLE H | P E}, f E.1) =
      ∑ x ∈ (Finset.univ.filter fun x : ZMod (QA S) × ZMod (QB S) =>
          ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)),
        ∑ᶠ E : {E ∈ heightLE H | P E ∧ (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
          f E.1 := by
  classical
  have hfin : ({E ∈ heightLE H | P E}).Finite :=
    (OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2.heightLE_finite H).subset
      fun _ h => h.1
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  let g : RatEllipticCurve → ZMod (QA S) × ZMod (QB S) :=
    fun E => ((E.A : ZMod (QA S)), (E.B : ZMod (QB S)))
  have hmaps : ∀ E ∈ hfin.toFinset, g E ∈ R := by
    intro E _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p hp hdiv => ?_⟩
    have hdA : p ^ 4 ∣ QA S := Finset.dvd_prod_of_mem _ hp
    have hdB : p ^ 6 ∣ QB S := Finset.dvd_prod_of_mem _ hp
    have hA : (p ^ 4 : ℤ) ∣ E.A := (dvd_int_iff_dvd_zmod_val hdA E.A).mpr hdiv.1
    have hB : (p ^ 6 : ℤ) ∣ E.B := (dvd_int_iff_dvd_zmod_val hdB E.B).mpr hdiv.2
    exact E.reduced p (hS p hp) ⟨hA, hB⟩
  rw [finsum_set_coe_eq_finsum_mem (f := f), finsum_mem_eq_finite_toFinset_sum f hfin,
    ← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfinx : ({E ∈ heightLE H | P E ∧ (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}).Finite :=
    (OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2.heightLE_finite H).subset
      fun _ h => h.1
  rw [finsum_set_coe_eq_finsum_mem (f := f), finsum_mem_eq_finite_toFinset_sum f hfinx]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext E
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, g, Prod.ext_iff]
  tauto

/- ### Part 3: The three reduction hypotheses and main theorem -/

/-- Kummer 5-Selmer exact sequence cardinality bound: for every rational elliptic curve E,
|E(Q)/5E(Q)| * |Sha(E)[5]| is bounded by the cardinality of the cohomological 5-Selmer group
Sel_5(E) inside H^1(G_Q, E[5]) (equal to it via 0 -> E(Q)/5E(Q) -> Sel_5(E) -> Sha(E)[5] -> 0). -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
    Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0} ≤
      ((fun (k : Type) [CommRing k] [TopologicalSpace k]
        (G : TopRep k (Field.absoluteGaloisGroup ℚ))
        (S : AddSubgroup (continuousCohomology 1 G)) =>
      (fun (E5 : Submodule k G)
        (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
      let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
        toFun σ := {
          toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
          map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
          map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
          cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
        map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
        map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
      let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
        ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
          toFun P := P.1
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          cont := continuous_subtype_val
          isIntertwining' _ := by ext P; rfl }
      Nat.card (S.comap
        (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
      (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
      (fun σ P => by
        have hP : (5 : k) • P.1 = 0 := P.2
        change (5 : k) • G.ρ σ P.1 = 0
        rw [← map_smul, hP, map_zero]))
      ℤ E.toWeierstrass.galoisRepresentation E.toWeierstrass.tateShafarevich)

/-- Bhargava-Shankar Theorem 1 on congruence classes in the positive-discriminant locus
(4*A^3 + 27*B^2 < 0, real volume fraction 1/5): for all moduli Q_A, Q_B > 0 and residue classes
(a, b) in ZMod Q_A x ZMod Q_B, the normalized sum of nontrivial 5-Selmer elements is
asymptotically at most 2^(4/3) * 3^(-3/2) / (Q_A * Q_B). -/
def H2 : Prop :=
  ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B), ∀ ε : ℝ, 0 < ε →
  ∀ᶠ H : ℕ in atTop,
  (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
    (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
  ((((fun (k : Type) [CommRing k] [TopologicalSpace k]
    (G : TopRep k (Field.absoluteGaloisGroup ℚ))
    (S : AddSubgroup (continuousCohomology 1 G)) =>
  (fun (E5 : Submodule k G)
    (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
  let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
    toFun σ := {
      toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
      map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
      map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
      cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
    map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
    map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
  let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
    ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
      toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
      cont := continuous_subtype_val, isIntertwining' _ := by ext P; rfl }
  Nat.card (S.comap
    (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
  (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
  (fun σ P => by
    have hP : (5 : k) • P.1 = 0 := P.2; change (5 : k) • G.ρ σ P.1 = 0
    rw [← map_smul, hP, map_zero]))
  ℤ E.1.toWeierstrass.galoisRepresentation E.1.toWeierstrass.tateShafarevich) - 1 : ℕ) : ℝ)) /
  (H : ℝ) ^ (5 / 6 : ℝ) ≤ (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ) / ((Q_A : ℝ) * (Q_B : ℝ)) + ε

/-- Bhargava-Shankar Theorem 1 on congruence classes in the negative-discriminant locus
(0 < 4*A^3 + 27*B^2, real volume fraction 4/5): for all moduli Q_A, Q_B > 0 and residue classes
(a, b) in ZMod Q_A x ZMod Q_B, the normalized sum of nontrivial 5-Selmer elements is
asymptotically at most 4 * 2^(4/3) * 3^(-3/2) / (Q_A * Q_B). -/
def H3 : Prop :=
  ∀ (Q_A Q_B : ℕ), 0 < Q_A → 0 < Q_B → ∀ (a : ZMod Q_A) (b : ZMod Q_B), ∀ ε : ℝ, 0 < ε →
  ∀ᶠ H : ℕ in atTop,
  (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧
    (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b},
  ((((fun (k : Type) [CommRing k] [TopologicalSpace k]
    (G : TopRep k (Field.absoluteGaloisGroup ℚ))
    (S : AddSubgroup (continuousCohomology 1 G)) =>
  (fun (E5 : Submodule k G)
    (hinv : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : E5), G.ρ σ P.1 ∈ E5) =>
  let r : TopRep k (Field.absoluteGaloisGroup ℚ) := TopRep.of (X := E5) (.ofMonoidHom {
    toFun σ := {
      toFun P := ⟨G.ρ σ P.1, hinv σ P⟩
      map_add' P Q := Subtype.ext (map_add (G.ρ σ) P.1 Q.1)
      map_smul' c P := Subtype.ext (map_smul (G.ρ σ) c P.1)
      cont := ((G.ρ σ).continuous.comp continuous_subtype_val).subtype_mk _ }
    map_one' := by ext P; simp [ContinuousLinearMap.mk_apply]
    map_mul' σ τ := by ext P; simp [ContinuousLinearMap.mk_apply] })
  let ι : TopRep.res (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
    ConcreteCategory.ofHom (C := TopRep k (Field.absoluteGaloisGroup ℚ)) {
      toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
      cont := continuous_subtype_val, isIntertwining' _ := by ext P; rfl }
  Nat.card (S.comap
    (ContinuousCohomology.map (X := r) (ContinuousMonoidHom.id _) ι 1).hom.toAddMonoidHom))
  (LinearMap.ker ((5 : k) • (LinearMap.id : G →ₗ[k] G)))
  (fun σ P => by
    have hP : (5 : k) • P.1 = 0 := P.2; change (5 : k) • G.ρ σ P.1 = 0
    rw [← map_smul, hP, map_zero]))
  ℤ E.1.toWeierstrass.galoisRepresentation E.1.toWeierstrass.tateShafarevich) - 1 : ℕ) : ℝ)) /
  (H : ℝ) ^ (5 / 6 : ℝ) ≤ 4 * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) / ((Q_A : ℝ) * (Q_B : ℝ)) + ε

theorem main :
    H1 → H2 → H3 →
      OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2.H3 := by
  classical
  intro hkummer hpos hneg ε hε
  set V : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)
  set z : ℝ := (riemannZeta 10).re
  set c₀ : ℝ := V / z
  have hV : 0 < V := vol_const_pos
  have hz : 0 < z := riemannZeta_ten_re_pos
  have hc₀ : 0 < c₀ := div_pos hV hz
  let δ : ℝ := min (1 / 2) (ε / (7 + ε))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (7 + ε) := min_le_right _ _
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hδ_ratio : (5 + δ) / (1 - δ) ≤ 5 + ε := by
    rw [div_le_iff₀ h1mδ_pos]
    have h7 : δ * (7 + ε) ≤ ε := (le_div_iff₀ (by linarith : (0 : ℝ) < 7 + ε)).mp hδ_le_eps
    nlinarith
  have hYev : ∀ᶠ Y : ℕ in atTop,
      (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹)) < (1 + δ / 10) * z⁻¹ :=
    euler_prod_tendsto_inv_zeta_ten.eventually
      (Iio_mem_nhds (by nlinarith [inv_pos.mpr hz]))
  obtain ⟨Y, hY⟩ := hYev.exists
  let S : Finset ℕ := Nat.primesBelow Y
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hQA_pos : 0 < QA S := QA_pos S hS
  have hQB_pos : 0 < QB S := QB_pos S hS
  have : NeZero (QA S) := ⟨hQA_pos.ne'⟩
  have : NeZero (QB S) := ⟨hQB_pos.ne'⟩
  let R : Finset (ZMod (QA S) × ZMod (QB S)) :=
    Finset.univ.filter fun x => ∀ p ∈ S, ¬ (p ^ 4 ∣ x.1.val ∧ p ^ 6 ∣ x.2.val)
  have hR_pos_nat : 0 < R.card := card_validResidues_pos S hS
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_pos_nat
  have hdens : (R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ)) =
      ∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹) := validResidues_density S hS
  let η : ℝ := (δ * c₀) / (4 * (R.card : ℝ))
  have hη : 0 < η := div_pos (mul_pos hδ_pos hc₀) (by positivity)
  have hcount_lb : ∀ᶠ H : ℕ in atTop,
      (1 - δ) * c₀ < ((heightLE H).ncard : ℝ) / (H : ℝ) ^ (5 / 6 : ℝ) := by
    have hlt : (1 - δ) * c₀ < c₀ := by nlinarith
    exact card_heightLE_tendsto.eventually (Ioi_mem_nhds hlt)
  have hpos_all : ∀ᶠ H : ℕ in atTop, ∀ x ∈ R,
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
          (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
        ((sel5GroupCard E.1 - 1 : ℕ) : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        V / ((QA S : ℝ) * (QB S : ℝ)) + η :=
    (R.finite_toSet.eventually_all).mpr fun x _ =>
      hpos (QA S) (QB S) hQA_pos hQB_pos x.1 x.2 η hη
  have hneg_all : ∀ᶠ H : ℕ in atTop, ∀ x ∈ R,
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧
          (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2},
        ((sel5GroupCard E.1 - 1 : ℕ) : ℝ)) / (H : ℝ) ^ (5 / 6 : ℝ) ≤
        4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η :=
    (R.finite_toSet.eventually_all).mpr fun x _ =>
      hneg (QA S) (QB S) hQA_pos hQB_pos x.1 x.2 η hη
  filter_upwards [hcount_lb, hpos_all, hneg_all, eventually_ge_atTop 1] with
    H hHcnt hHpos hHneg hH1
  have hHposR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (H : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hHposR _
  set D : ℝ := (H : ℝ) ^ (5 / 6 : ℝ)
  have hfin : (heightLE H).Finite :=
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2.heightLE_finite H
  have hcnt_lb : (1 - δ) * c₀ * D ≤ ((heightLE H).ncard : ℝ) :=
    le_of_lt ((lt_div_iff₀ hD_pos).mp hHcnt)
  have hcnt_pos : (0 : ℝ) < ((heightLE H).ncard : ℝ) :=
    lt_of_lt_of_le (mul_pos (mul_pos h1mδ_pos hc₀) hD_pos) hcnt_lb
  let sel5Card : RatEllipticCurve → ℕ := fun E =>
    Nat.card (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id :
        E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)) *
    Nat.card {x : E.toWeierstrass.tateShafarevich // (5 : ℕ) • x = 0}
  let gNontriv : RatEllipticCurve → ℝ := fun E => ((sel5GroupCard E - 1 : ℕ) : ℝ)
  have hsplit_triv :
      (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) ≤
        ((heightLE H).ncard : ℝ) + ∑ᶠ E : heightLE H, gNontriv E.1 := by
    rw [finsum_set_coe_eq_finsum_mem (f := fun E => (sel5Card E : ℝ)),
      finsum_set_coe_eq_finsum_mem (f := gNontriv),
      finsum_mem_eq_finite_toFinset_sum (fun E => (sel5Card E : ℝ)) hfin,
      finsum_mem_eq_finite_toFinset_sum gNontriv hfin,
      Set.ncard_eq_toFinset_card (heightLE H) hfin]
    have hpt : ∀ E : RatEllipticCurve, (sel5Card E : ℝ) ≤ 1 + gNontriv E := by
      intro E
      have hle : sel5Card E ≤ sel5GroupCard E := hkummer E
      have hnat : sel5Card E ≤ 1 + (sel5GroupCard E - 1) := by omega
      dsimp only [gNontriv]
      exact_mod_cast hnat
    have hsum := Finset.sum_le_sum (s := hfin.toFinset) fun E _ => hpt E
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hpart := finsum_partition_disc_sign H gNontriv
  have hpos_fib :
      (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, gNontriv E.1) / D ≤
        (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) + η) := by
    have hfib := finsum_fiberwise_validResidues H S hS
      (fun E => 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) gNontriv
    rw [hfib, Finset.sum_div]
    calc ∑ x ∈ R,
          (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
            (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}, gNontriv E.1) / D
        ≤ ∑ _x ∈ R, (V / ((QA S : ℝ) * (QB S : ℝ)) + η) :=
          Finset.sum_le_sum fun x hx => hHpos x hx
      _ = (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) + η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hneg_fib :
      (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, gNontriv E.1) / D ≤
        (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η) := by
    have hfib := finsum_fiberwise_validResidues H S hS
      (fun E => 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2) gNontriv
    rw [hfib, Finset.sum_div]
    calc ∑ x ∈ R,
          (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2 ∧
            (E.A : ZMod (QA S)) = x.1 ∧ (E.B : ZMod (QB S)) = x.2}, gNontriv E.1) / D
        ≤ ∑ _x ∈ R, (4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η) :=
          Finset.sum_le_sum fun x hx => hHneg x hx
      _ = (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hRη : (R.card : ℝ) * η = (δ / 4) * c₀ := by
    dsimp only [η]
    field_simp [hR_pos.ne']
  have h5VP : 5 * (V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ)))) ≤ (5 + δ / 2) * c₀ := by
    rw [hdens]
    have h1 : 5 * (V * (∏ p ∈ S, (1 - ((p : ℝ) ^ (10 : ℕ))⁻¹))) ≤
        5 * (V * ((1 + δ / 10) * z⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY.le hV.le) (by norm_num)
    have h2 : 5 * (V * ((1 + δ / 10) * z⁻¹)) = (5 + δ / 2) * c₀ := by
      dsimp only [c₀]
      rw [div_eq_mul_inv]
      ring
    linarith
  have hnontriv_div :
      (∑ᶠ E : heightLE H, gNontriv E.1) / D ≤ (5 + δ) * c₀ := by
    have hsum_div :
        (∑ᶠ E : heightLE H, gNontriv E.1) / D =
          (∑ᶠ E : {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}, gNontriv E.1) / D +
          (∑ᶠ E : {E ∈ heightLE H | 0 < 4 * E.A ^ 3 + 27 * E.B ^ 2}, gNontriv E.1) / D := by
      rw [hpart, add_div]
    have halg :
        (R.card : ℝ) * (V / ((QA S : ℝ) * (QB S : ℝ)) + η) +
          (R.card : ℝ) * (4 * V / ((QA S : ℝ) * (QB S : ℝ)) + η) =
        5 * (V * ((R.card : ℝ) / ((QA S : ℝ) * (QB S : ℝ)))) + 2 * ((R.card : ℝ) * η) := by
      ring
    linarith [hsum_div, hpos_fib, hneg_fib, halg, hRη, h5VP]
  have hnontriv_mul :
      (∑ᶠ E : heightLE H, gNontriv E.1) ≤ (5 + δ) * c₀ * D :=
    (div_le_iff₀ hD_pos).mp hnontriv_div
  have hquot_nontriv :
      (∑ᶠ E : heightLE H, gNontriv E.1) / ((heightLE H).ncard : ℝ) ≤ 5 + ε := by
    rw [div_le_iff₀ hcnt_pos]
    have h5d : (5 + δ) * c₀ * D ≤ (5 + ε) * ((1 - δ) * c₀ * D) := by
      have hmul : (5 + δ) ≤ (5 + ε) * (1 - δ) := (div_le_iff₀ h1mδ_pos).mp hδ_ratio
      have hcD : 0 ≤ c₀ * D := mul_nonneg hc₀.le hD_pos.le
      nlinarith
    have h5e : (5 + ε) * ((1 - δ) * c₀ * D) ≤ (5 + ε) * ((heightLE H).ncard : ℝ) :=
      mul_le_mul_of_nonneg_left hcnt_lb (by linarith)
    linarith
  change (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) / ((heightLE H).ncard : ℝ) ≤ 6 + ε
  calc (∑ᶠ E : heightLE H, (sel5Card E.1 : ℝ)) / ((heightLE H).ncard : ℝ)
      ≤ (((heightLE H).ncard : ℝ) + ∑ᶠ E : heightLE H, gNontriv E.1) /
          ((heightLE H).ncard : ℝ) :=
        div_le_div_of_nonneg_right hsplit_triv hcnt_pos.le
    _ = 1 + (∑ᶠ E : heightLE H, gNontriv E.1) / ((heightLE H).ncard : ℝ) := by
        rw [add_div, div_self hcnt_pos.ne']
    _ ≤ 1 + (5 + ε) := by linarith
    _ = 6 + ε := by ring

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R2_H3_R1
