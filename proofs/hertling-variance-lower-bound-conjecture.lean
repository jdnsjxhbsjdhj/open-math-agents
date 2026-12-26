import OMAStatements.S_hertling_variance_lower_bound_conjecture

/-!
基于 Jaime Nistal 与 OpenAI Codex 的 DouaiSharpVariance（Apache-2.0）。
https://github.com/n1stal/conjecture-lab/tree/8f5a97af8f0d45deba66533918b7a94e7db08cb1/PalomarPackages/DouaiSharpVariance
此处合并并改写了下列各模块，保留光滑扇细分、格点计数与二阶展开。
由凸性直接证明墙上的修正项非负，并将所得界转写到 OMA 的极体及幂级数定义。
数学依据为 Batyrev 和 Schaller 的 stringy Libgober–Wood 恒等式。

证明路线
* 用光滑扇细分把格点生成函数表示为各锥的有理函数之和。
  另用格点的有限分解构造分子多项式，并证明次数不超过维数。
* 在 1 处比较前 3 个系数。秩二扇的恒等式将二阶中心矩化为
  d V / 12 + G / 6，其中 V 是总权，G 是支撑函数跨墙弯折量的加权和。
* 在 Hertling.fan_bound 中逐项证明 V > 0 和 G ≥ 0，得到所需下界。
* 在 Hertling.presentation 中用分离定理恢复半空间描述，通过
  Hertling.count_eq 和 Hertling.coeff_eq 对齐题设的格点数和形式幂级数。

几何转换部分改写自同一来源的 ProfileCover、RidgeSpace、RidgeGluing、
ActualDilation、ActualPolytope、PolarActual 和 ConventionalReflexive。
本文件末尾附原许可。
-/


-- DouaiFanAlgebra.lean
section
open scoped BigOperators
open Finset
namespace Douai

/-! Coefficient computation for the rational generating-function bridge.
The finite incidence assumptions are explicit, not proofs of geometric realization. -/

abbrev Q := ℚ

theorem weighted_incidence_reindex
    {T R I : Type*} [Fintype T] [Fintype R] [DecidableEq R]
    (slots : T → Finset I) (rid : T → I → R)
    (wT : T → Q) (wR : R → Q) (b : I → Q)
    (c : T → I → Q) (g : R → Q)
    (hweight : ∀ t i, i ∈ slots t → wT t * b i = wR (rid t i))
    (hfiber : ∀ r, (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i)
                    = g r) :
    (∑ t, wT t * ∑ i ∈ slots t, c t i * b i) =
      ∑ r, wR r * (g r) := by
  classical
  calc
    (∑ t, wT t * ∑ i ∈ slots t, c t i * b i)
        = ∑ t, ∑ i ∈ slots t, wR (rid t i) * c t i := by
          apply sum_congr rfl
          intro t _
          rw [mul_sum]
          apply sum_congr rfl
          intro i hi
          rw [← hweight t i hi]
          ring
    _ = ∑ t, ∑ i ∈ slots t, ∑ r : R,
          if rid t i = r then wR r * c t i else 0 := by
          apply sum_congr rfl
          intro t _
          apply sum_congr rfl
          intro i _
          simp
    _ = ∑ r : R, ∑ t, ∑ i ∈ slots t,
          if rid t i = r then wR r * c t i else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          rw [sum_comm]
    _ = ∑ r : R, wR r * (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i) := by
          apply sum_congr rfl
          intro r _
          rw [mul_sum]
          apply sum_congr rfl
          intro t _
          rw [mul_sum, sum_filter]
    _ = ∑ r, wR r * (g r) := by
          simp_rw [hfiber]

theorem weighted_wall_correction
    {T R I : Type*} [Fintype T] [Fintype R] [DecidableEq R]
    (slots : T → Finset I) (rid : T → I → R)
    (wT : T → Q) (wR : R → Q) (b : I → Q)
    (c : T → I → Q) (m : R → Q)
    (hweight : ∀ t i, i ∈ slots t → wT t * b i = wR (rid t i))
    (hfiber : ∀ r, (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i)
                    = 3 * m r - 12) :
    (∑ t, wT t * ∑ i ∈ slots t, c t i * b i) =
      ∑ r, wR r * (3 * m r - 12) := by
  classical
  calc
    (∑ t, wT t * ∑ i ∈ slots t, c t i * b i)
        = ∑ t, ∑ i ∈ slots t, wR (rid t i) * c t i := by
          apply sum_congr rfl
          intro t _
          rw [mul_sum]
          apply sum_congr rfl
          intro i hi
          rw [← hweight t i hi]
          ring
    _ = ∑ t, ∑ i ∈ slots t, ∑ r : R,
          if rid t i = r then wR r * c t i else 0 := by
          apply sum_congr rfl
          intro t _
          apply sum_congr rfl
          intro i _
          simp
    _ = ∑ r : R, ∑ t, ∑ i ∈ slots t,
          if rid t i = r then wR r * c t i else 0 := by
          rw [sum_comm]
          apply sum_congr rfl
          intro t _
          rw [sum_comm]
    _ = ∑ r : R, wR r * (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i) := by
          apply sum_congr rfl
          intro r _
          rw [mul_sum]
          apply sum_congr rfl
          intro t _
          rw [mul_sum, sum_filter]
    _ = ∑ r, wR r * (3 * m r - 12) := by
          simp_rw [hfiber]

theorem weighted_fan_cancel {T R I : Type*} [Fintype T] [Fintype R] [DecidableEq R]
    (slots : T → Finset I) (rid : T → I → R)
    (wT : T → Q) (wR : R → Q) (b : I → Q)
    (c : T → I → Q) (m : R → Q)
    (B : T → Q)
    (hweight : ∀ t i, i ∈ slots t → wT t * b i = wR (rid t i))
    (hfiber : ∀ r, (∑ t, ∑ i ∈ (slots t).filter (fun i => rid t i = r), c t i)
                    = 3 * m r - 12) :
    (1/12 : Q) * (∑ t, B t * wT t) + ∑ r, (1 - m r / 4) * wR r =
      (1/12 : Q) * ∑ t, (B t - ∑ i ∈ slots t, c t i * b i) * wT t := by
  classical
  have h := weighted_wall_correction slots rid wT wR b c m hweight hfiber
  have h' : (∑ t, (∑ i ∈ slots t, c t i * b i) * wT t) =
      ∑ r, wR r * (3 * m r - 12) := by
    simpa only [mul_comm (∑ i ∈ slots _, c _ i * b i)] using h
  rw [show (∑ t, (B t - ∑ i ∈ slots t, c t i * b i) * wT t) =
        (∑ t, B t * wT t) - ∑ t, (∑ i ∈ slots t, c t i * b i) * wT t by simp_rw [sub_mul, sum_sub_distrib]]
  rw [h']
  have hr : (∑ r, (1 - m r / 4) * wR r) =
      -(1/12 : Q) * ∑ r, wR r * (3 * m r - 12) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    ring
  rw [hr]
  ring

open Polynomial

private theorem pow_coeff_zero (b : ℕ) :
    (((1 : Q[X]) - X)^b).coeff 0 = 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X_zero, ih, sub_zero]

private theorem pow_coeff_one (b : ℕ) :
    (((1 : Q[X]) - X)^b).coeff 1 = -(b : Q) := by
  induction b with
  | zero => simp only [pow_zero, Polynomial.coeff_one, Nat.cast_zero, neg_zero, one_ne_zero, ite_false]
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, show (1:ℕ)=0+1 by rfl, coeff_mul_X, ih, pow_coeff_zero]
    push_cast
    ring

private theorem pow_coeff_two (b : ℕ) :
    (((1 : Q[X]) - X)^b).coeff 2 = (b : Q) * ((b : Q)-1) / 2 := by
  induction b with
  | zero => norm_num [Polynomial.coeff_one]
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, show (2:ℕ)=1+1 by rfl, coeff_mul_X, ih, pow_coeff_one]
    push_cast
    ring

private theorem pow_coeff_three (b : ℕ) :
    (((1 : Q[X]) - X)^b).coeff 3 =
      -(b : Q) * ((b : Q)-1) * ((b : Q)-2) / 6 := by
  induction b with
  | zero => norm_num [Polynomial.coeff_one]
  | succ b ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, show (3:ℕ)=2+1 by rfl, coeff_mul_X, ih, pow_coeff_two]
    push_cast
    ring

/-- Quadratic jet of the normalized geometric-series factor. This proves the
    actual polynomial congruence N=(1-X)^b and D=1-N, after clearing the
    vanishing denominator X. -/
noncomputable def normalizedJet (b : ℕ) : Q[X] :=
    C ((b : Q)⁻¹) + 
      C (-((b : Q)+1) / (2*(b : Q))) * X +
      C (((b : Q)^2-1)/(12*(b : Q))) * X^2

theorem normalized_factor_jet (b : ℕ) (hb : b ≠ 0) :
    ∀ k < 4, ((1-((1 : Q[X])-X)^b) * normalizedJet b -
        X * ((1 : Q[X])-X)^b).coeff k = 0 := by
  intro k hk
  have hbq : (b : Q) ≠ 0 := by exact_mod_cast hb
  have hd0 : (1-((1 : Q[X])-X)^b).coeff 0 = 0 := by
    rw [coeff_sub, Polynomial.coeff_one, pow_coeff_zero]
    norm_num
  have hd1 : (1-((1 : Q[X])-X)^b).coeff 1 = (b : Q) := by
    rw [coeff_sub, Polynomial.coeff_one, pow_coeff_one]
    norm_num
  have hd2 : (1-((1 : Q[X])-X)^b).coeff 2 = -(b : Q)*((b : Q)-1)/2 := by
    rw [coeff_sub, Polynomial.coeff_one, pow_coeff_two]
    norm_num
    ring
  have hd3 : (1-((1 : Q[X])-X)^b).coeff 3 =
      (b : Q)*((b : Q)-1)*((b : Q)-2)/6 := by
    rw [coeff_sub, Polynomial.coeff_one, pow_coeff_three]
    norm_num
    ring
  have hj0 : (normalizedJet b).coeff 0 = (b : Q)⁻¹ := by
    simp [normalizedJet, coeff_X_pow]
  have hj1 : (normalizedJet b).coeff 1 = -((b : Q)+1)/(2*(b : Q)) := by
    simp [normalizedJet, coeff_X_pow]
  have hj2 : (normalizedJet b).coeff 2 = (((b : Q)^2-1)/(12*(b : Q))) := by
    simp [normalizedJet, coeff_X_pow]
  have h1 : Finset.HasAntidiagonal.antidiagonal 1 = {(0,1),(1,0)} := by decide
  have h2 : Finset.HasAntidiagonal.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  have h3 : Finset.HasAntidiagonal.antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} := by decide
  rcases k with _ | _ | _ | _ | k
  · rw [coeff_sub, coeff_mul, coeff_X_mul_zero, Nat.antidiagonal_zero, sum_singleton]
    change (1-((1 : Q[X])-X)^b).coeff 0 * (normalizedJet b).coeff 0 - 0 = 0
    rw [hd0]
    ring
  · rw [coeff_sub, coeff_mul, coeff_X_mul, h1,
      sum_insert (by decide : (0,1) ∉ ({(1,0)} : Finset (ℕ × ℕ))), sum_singleton]
    rw [hd0, hd1, hj0, pow_coeff_zero]
    field_simp
    ring
  · rw [coeff_sub, coeff_mul, coeff_X_mul, h2,
      sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ × ℕ))),
      sum_insert (by decide : (1,1) ∉ ({(2,0)} : Finset (ℕ × ℕ))), sum_singleton]
    rw [hd0, hd1, hd2, hj0, hj1, pow_coeff_one]
    field_simp
    ring
  · rw [coeff_sub, coeff_mul, coeff_X_mul, h3,
      sum_insert (by decide : (0,3) ∉ ({(1,2),(2,1),(3,0)} : Finset (ℕ × ℕ))),
      sum_insert (by decide : (1,2) ∉ ({(2,1),(3,0)} : Finset (ℕ × ℕ))),
      sum_insert (by decide : (2,1) ∉ ({(3,0)} : Finset (ℕ × ℕ))), sum_singleton]
    rw [hd0, hd1, hd2, hd3, hj0, hj1, hj2, pow_coeff_two]
    field_simp
    ring
  · omega

/-- Conversion of the constant, linear and quadratic coefficients at t=1
to the centered second moment. -/
theorem centered_moment {I : Type*} [Fintype I]
    (h : I → Q) (k : I → Q) (n V G : Q)
    (hV : ∑ i, h i = V)
    (h1 : ∑ i, h i * k i = n*V/2)
    (h2 : ∑ i, h i * (k i*(k i-1)/2) = (3*n^2-5*n)*V/24+G/12) :
    ∑ i, h i * (k i-n/2)^2 = n*V/12+G/6 := by
  classical
  have hx : (∑ i, h i * (k i-n/2)^2) =
      2 * (∑ i, h i * (k i*(k i-1)/2)) +
      (1-n) * (∑ i, h i*k i) + n^2/4 * (∑ i, h i) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [hx, hV, h1, h2]
  ring

private theorem mul_coeff_zero (p q : Q[X]) :
    (p*q).coeff 0 = p.coeff 0*q.coeff 0 := by
  rw [coeff_mul, Nat.antidiagonal_zero, sum_singleton]

private theorem mul_coeff_one (p q : Q[X]) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := by
  rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal 1 = {(0,1),(1,0)} by decide,
      sum_insert (by decide : (0,1) ∉ ({(1,0)} : Finset (ℕ×ℕ))), sum_singleton]

private theorem mul_coeff_two (p q : Q[X]) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2+p.coeff 1*q.coeff 1+p.coeff 2*q.coeff 0 := by
  rw [coeff_mul, show Finset.HasAntidiagonal.antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide,
      sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ×ℕ))),
      sum_insert (by decide : (1,1) ∉ ({(2,0)} : Finset (ℕ×ℕ))), sum_singleton]
  ring

/-- Generic finite product of weighted normalized quadratic jets. -/
theorem finite_product_jet {I : Type*} [DecidableEq I]
    (s : Finset I) (p : I → Q[X]) (w a d : I → Q)
    (h0 : ∀ i, (p i).coeff 0 = w i)
    (h1 : ∀ i, (p i).coeff 1 = w i * a i)
    (h2 : ∀ i, (p i).coeff 2 = w i * d i) :
    let W := ∏ i ∈ s, w i
    let A := ∑ i ∈ s, a i
    let D := ∑ i ∈ s, d i
    let A2 := ∑ i ∈ s, (a i)^2
    (∏ i ∈ s, p i).coeff 0 = W ∧
    (∏ i ∈ s, p i).coeff 1 = W*A ∧
    (∏ i ∈ s, p i).coeff 2 = W*(D+(A^2-A2)/2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.coeff_one]
  | insert i s hi ih =>
    dsimp at ih ⊢
    rcases ih with ⟨ih0,ih1,ih2⟩
    simp only [prod_insert hi, sum_insert hi]
    rw [mul_coeff_zero, mul_coeff_one, mul_coeff_two, h0, h1, h2, ih0, ih1, ih2]
    constructor
    · rfl
    constructor <;> ring

/-- The top-, wall-, and ridge-stratum quadratic jet coefficients after expansion. -/
theorem fan_coeffs_from_incidence
    {S T R : Type*} [Fintype S] [Fintype T] [Fintype R]
    (n : Q) (wS : S → Q) (wT : T → Q) (wR : R → Q)
    (AS BS : S → Q) (AT B : T → Q) (m : R → Q)
    (hlinear : ∑ s, wS s * AS s = 2 * ∑ t, wT t)
    (hdiagonal : ∑ s, wS s * BS s = ∑ t, wT t * B t)
    (hpair : ∑ s, wS s * ((AS s)^2-BS s) = 2 * ∑ r, wR r * m r)
    (hwall : ∑ t, wT t * AT t = ∑ r, wR r * m r) :
    ((∑ s, wS s * (-(AS s+n)/2)) + ∑ t, wT t =
      -n/2 * ∑ s, wS s) ∧
    ((∑ s, wS s * ((BS s-n)/12+((AS s+n)^2-(BS s+2*AS s+n))/8)) -
      (∑ t, wT t * (AT t+n-1)/2) + ∑ r, wR r =
      (3*n^2-5*n)/24 * (∑ s, wS s) +
      1/12 * (∑ t, B t * wT t) + ∑ r, (1-m r/4) * wR r) := by
  classical
  have hlin : (∑ s, wS s * (-(AS s+n)/2)) =
      -1/2*(∑ s, wS s*AS s) - n/2*(∑ s,wS s) := by
    rw [mul_sum, mul_sum, ←sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  constructor
  · rw [hlin,hlinear]
    ring
  · have ht : (∑ s, wS s * ((BS s-n)/12+((AS s+n)^2-(BS s+2*AS s+n))/8)) =
        1/12*(∑ s,wS s*BS s) + 1/8*(∑ s,wS s*((AS s)^2-BS s)) +
        (n-1)/4*(∑ s,wS s*AS s) + (3*n^2-5*n)/24*(∑ s,wS s) := by
      rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    have hw : (∑ t,wT t*(AT t+n-1)/2) =
        1/2*(∑ t,wT t*AT t)+(n-1)/2*(∑ t,wT t) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    have hr : (∑ r,(1-m r/4)*wR r) =
        (∑ r,wR r)-1/4*(∑ r,wR r*m r) := by
      rw [mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun r _ => by ring
    have hcomm : (∑ t, B t*wT t) = ∑ t,wT t*B t := sum_congr rfl fun t _ => mul_comm _ _
    rw [ht,hw,hr,hcomm,hlinear,hdiagonal,hpair,hwall]
    ring

noncomputable def coneJet {I : Type*} (s : Finset I) (b : I → ℕ) : Q[X] :=
    ∏ i ∈ s, normalizedJet (b i)

noncomputable def coneWeight {I : Type*} (s : Finset I) (b : I → ℕ) : Q :=
    ∏ i ∈ s, ((b i : ℕ) : Q)⁻¹

theorem cone_jet_coeffs {I : Type*} [DecidableEq I] (s : Finset I) (b : I → ℕ)
    (hb : ∀ i, b i ≠ 0) :
    let W := coneWeight s b
    let n : Q := s.card
    let A := ∑ i ∈ s, (b i : Q)
    let B := ∑ i ∈ s, (b i : Q)^2
    (coneJet s b).coeff 0 = W ∧
    (coneJet s b).coeff 1 = W * (-(A+n)/2) ∧
    (coneJet s b).coeff 2 = W*((B-n)/12+((A+n)^2-(B+2*A+n))/8) := by
  classical
  let w (i : I) := (b i : Q)⁻¹
  let a (i : I) := -((b i : Q)+1)/2
  let d (i : I) := ((b i : Q)^2-1)/12
  have h0 (i : I) : (normalizedJet (b i)).coeff 0 = w i := by
    simp [normalizedJet, w, coeff_X_pow]
  have h1 (i : I) : (normalizedJet (b i)).coeff 1 = w i*a i := by
    have hi : (b i : Q) ≠ 0 := by exact_mod_cast hb i
    simp [normalizedJet, w, a, coeff_X_pow]
    field_simp
  have h2 (i : I) : (normalizedJet (b i)).coeff 2 = w i*d i := by
    have hi : (b i : Q) ≠ 0 := by exact_mod_cast hb i
    simp [normalizedJet, w, d, coeff_X_pow]
    field_simp
  have hprod := finite_product_jet s (fun i => normalizedJet (b i)) w a d h0 h1 h2
  dsimp at hprod ⊢
  obtain ⟨hp0,hp1,hp2⟩ := hprod
  unfold coneJet coneWeight
  change (∏ i ∈ s, normalizedJet (b i)).coeff 0 = (∏ i ∈ s,w i) ∧ _
  rw [hp0,hp1,hp2]
  have ha : (∑ i ∈ s, a i) = -((∑ i ∈ s,(b i : Q))+(s.card : Q))/2 := by
    simp only [a, div_eq_mul_inv, ←sum_mul, sum_neg_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hd : (∑ i ∈ s,d i) = ((∑ i ∈ s,(b i : Q)^2)-(s.card : Q))/12 := by
    simp only [d, div_eq_mul_inv, ←sum_mul, sum_sub_distrib, sum_const,nsmul_eq_mul,mul_one]
  have ha2 : (∑ i ∈ s,(a i)^2) =
      ((∑ i ∈ s,(b i : Q)^2)+2*(∑ i ∈ s,(b i : Q))+(s.card : Q))/4 := by
    calc
      _ = ∑ i ∈ s, ((b i : Q)^2+2*(b i : Q)+1)/4 := by
        exact sum_congr rfl (fun i _ => by dsimp [a]; ring)
      _ = _ := by
        simp only [div_eq_mul_inv, ←sum_mul,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
  rw [ha,hd,ha2]
  constructor
  · rfl
  constructor <;> ring

/-- Weighted incidence identities derived from abstract single-ray deletion
    maps and their codimension-one fibers. Geometric fan realizability of
    these maps remains outside this module. -/
theorem fan_incidence_equalities
    {S T R I : Type*} [Fintype S] [Fintype T] [Fintype R] [DecidableEq R]
    [DecidableEq T] [DecidableEq I]
    (top : S → Finset I) (wall : T → Finset I)
    (delS : S → I → T) (delT : T → I → R)
    (wS : S → Q) (wT : T → Q) (wR : R → Q)
    (b : I → Q) (B : T → Q) (m : R → Q)
    (hSweight : ∀ s i, i ∈ top s → wS s*b i=wT (delS s i))
    (hTweight : ∀ t i, i ∈ wall t → wT t*b i=wR (delT t i))
    (hdel : ∀ s i, i ∈ top s → wall (delS s i) = (top s).erase i)
    (hSfiber : ∀ t, (∑ s, ∑ _i ∈ (top s).filter (fun i => delS s i=t), (1:Q))=2)
    (hSfiberB : ∀ t, (∑ s, ∑ i ∈ (top s).filter (fun i => delS s i=t), b i)=B t)
    (hTfiber : ∀ r, (∑ t, ∑ _i ∈ (wall t).filter (fun i => delT t i=r),(1:Q))=m r) :
    (∑ s, wS s*(∑ i ∈ top s,b i)) = 2*∑ t,wT t ∧
    (∑ s, wS s*(∑ i ∈ top s,(b i)^2)) = ∑ t,wT t*B t ∧
    (∑ s, wS s*((∑ i ∈ top s,b i)^2-∑ i ∈ top s,(b i)^2)) = 2*∑ r,wR r*m r ∧
    (∑ t, wT t*(∑ i ∈ wall t,b i)) = ∑ r,wR r*m r := by
  classical
  have hlin := weighted_incidence_reindex top delS wS wT b (fun _ _ => 1) (fun _ => 2) hSweight hSfiber
  simp only [one_mul] at hlin
  rw [show (∑ t,wT t*(2:Q)) = 2*(∑ t,wT t) by rw [←sum_mul]; ring] at hlin
  have hdiag := weighted_incidence_reindex top delS wS wT b (fun _ i => b i) B hSweight hSfiberB
  simp only [←pow_two] at hdiag
  have hwall := weighted_incidence_reindex wall delT wT wR b (fun _ _ => 1) m hTweight hTfiber
  simp only [one_mul] at hwall
  have hfiber (t : T) : 
      (∑ s, ∑ _i ∈ (top s).filter (fun i => delS s i=t), (∑ j ∈ wall t,b j)) =
      2*(∑ j ∈ wall t,b j) := by
    have h := hSfiber t
    rw [←h]
    rw [sum_mul]
    apply sum_congr rfl
    intro s _
    rw [sum_mul]
    simp
  have hfiber' (t : T) :
      (∑ s, ∑ i ∈ (top s).filter (fun i => delS s i=t), (∑ j ∈ wall (delS s i),b j)) =
       2*(∑ j ∈ wall t,b j) := by
    rw [←hfiber t]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  have hpair := weighted_incidence_reindex top delS wS wT b
        (fun s i => ∑ j ∈ wall (delS s i),b j)
        (fun t => 2*(∑ j ∈ wall t,b j)) hSweight hfiber'
  have hpairL (s : S) :
      (∑ i ∈ top s, (∑ j ∈ wall (delS s i),b j)*b i) =
      (∑ i ∈ top s,b i)^2-∑ i ∈ top s,(b i)^2 := by
    rw [pow_two, sum_mul, ←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hdel s i hi]
    have he : (∑ j ∈ (top s).erase i,b j) = (∑ j ∈ top s,b j)-b i := by
      have h := sum_erase_add (top s) (fun j => b j) hi
      linarith
    rw [he]
    ring
  simp_rw [hpairL] at hpair
  have hpairR : (∑ t,wT t*(2*(∑ j ∈ wall t,b j))) = 2*(∑ t,wT t*(∑ j ∈ wall t,b j)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun t _ => by ring)
  rw [hpairR,hwall] at hpair
  exact ⟨hlin,hdiag,hpair,hwall⟩

noncomputable def fanJet {S T R I : Type*} [Fintype S] [Fintype T] [Fintype R]
    (top : S → Finset I) (wall : T → Finset I) (ridge : R → Finset I) (b : I → ℕ) : Q[X] :=
    (∑ s, coneJet (top s) b) + X*(∑ t, coneJet (wall t) b) + X^2*(∑ r, coneJet (ridge r) b)

/-- Main finite proof for the first three coefficients of a fan jet. Incidence
    assumptions refer to ray deletion maps and rank-two correction coefficients,
    not to the final ridge identity. This is not a geometric realization theorem. -/
theorem finite_fan_jet
    {S T R I : Type*} [Fintype S] [Fintype T] [Fintype R]
    [DecidableEq R] [DecidableEq T] [DecidableEq I]
    (n : ℕ) (top : S → Finset I) (wall : T → Finset I) (ridge : R → Finset I)
    (delS : S → I → T) (delT : T → I → R) (b : I → ℕ)
    (B : T → Q) (m : R → Q) (c : T → I → Q)
    (hb : ∀ i, b i ≠ 0)
    (hcardS : ∀ s, (top s).card=n)
    (hcardT : ∀ t, (wall t).card+1=n)
    (hdelS : ∀ s i, i ∈ top s → wall (delS s i)=(top s).erase i)
    (hdelT : ∀ t i, i ∈ wall t → ridge (delT t i)=(wall t).erase i)
    (hSfiber : ∀ t, (∑ s, ∑ _i ∈ (top s).filter (fun i => delS s i=t),(1:Q))=2)
    (hSfiberB : ∀ t, (∑ s, ∑ i ∈ (top s).filter (fun i => delS s i=t),(b i:Q))=B t)
    (hTfiber : ∀ r, (∑ t, ∑ _i ∈ (wall t).filter (fun i => delT t i=r),(1:Q))=m r)
    (hcfiber : ∀ r, (∑ t, ∑ i ∈ (wall t).filter (fun i => delT t i=r),c t i)=3*m r-12) :
    let V := ∑ s, coneWeight (top s) b
    let G := ∑ t, (B t-∑ i ∈ wall t,c t i*(b i:Q))*coneWeight (wall t) b
    let H := fanJet top wall ridge b
    H.coeff 0 = V ∧ H.coeff 1 = -(n:Q)*V/2 ∧
      H.coeff 2 = (3*(n:Q)^2-5*(n:Q))*V/24+G/12 := by
  classical
  let wS : S → Q := fun s => coneWeight (top s) b
  let wT : T → Q := fun t => coneWeight (wall t) b
  let wR : R → Q := fun r => coneWeight (ridge r) b
  let AS : S → Q := fun s => ∑ i ∈ top s,(b i:Q)
  let BS : S → Q := fun s => ∑ i ∈ top s,(b i:Q)^2
  let AT : T → Q := fun t => ∑ i ∈ wall t,(b i:Q)
  have hsw (s : S) (i : I) (hi : i ∈ top s) : wS s*(b i:Q)=wT (delS s i) := by
    dsimp [wS,wT,coneWeight]
    rw [hdelS s i hi]
    have h := prod_erase_mul (top s) (fun j => (b j:Q)⁻¹) hi
    have hbi : (b i:Q) ≠ 0 := by exact_mod_cast hb i
    rw [←h]
    field_simp
  have htw (t : T) (i : I) (hi : i ∈ wall t) : wT t*(b i:Q)=wR (delT t i) := by
    dsimp [wT,wR,coneWeight]
    rw [hdelT t i hi]
    have h := prod_erase_mul (wall t) (fun j => (b j:Q)⁻¹) hi
    have hbi : (b i:Q) ≠ 0 := by exact_mod_cast hb i
    rw [←h]
    field_simp
  obtain ⟨hl,hd,hp,hw⟩ := fan_incidence_equalities top wall delS delT wS wT wR
      (fun i => (b i:Q)) B m hsw htw hdelS hSfiber hSfiberB hTfiber
  have hf := fan_coeffs_from_incidence (n:Q) wS wT wR AS BS AT B m hl hd hp hw
  have hc := weighted_fan_cancel wall delT wT wR (fun i => (b i:Q)) c m B htw hcfiber
  have hs0 (s : S) : (coneJet (top s) b).coeff 0 = wS s := (cone_jet_coeffs _ _ hb).1
  have hs1 (s : S) : (coneJet (top s) b).coeff 1 = wS s*(-(AS s+(n:Q))/2) := by
    have h := (cone_jet_coeffs (top s) b hb).2.1
    dsimp [wS,AS]
    rw [←hcardS s]
    exact h
  have hs2 (s : S) : (coneJet (top s) b).coeff 2 =
      wS s*((BS s-(n:Q))/12+((AS s+(n:Q))^2-(BS s+2*AS s+(n:Q)))/8) := by
    have h := (cone_jet_coeffs (top s) b hb).2.2
    dsimp [wS,AS,BS]
    rw [←hcardS s]
    exact h
  have ht0 (t : T) : (coneJet (wall t) b).coeff 0 = wT t := (cone_jet_coeffs _ _ hb).1
  have ht1 (t : T) : (coneJet (wall t) b).coeff 1 = -(wT t*(AT t+(n:Q)-1)/2) := by
    have h := (cone_jet_coeffs (wall t) b hb).2.1
    have hcard : ((wall t).card:Q) = (n:Q)-1 := by
      have hcast : ((wall t).card:Q)+1=(n:Q) := by exact_mod_cast hcardT t
      linarith
    dsimp [wT,AT]
    rw [h,hcard]
    ring
  have hr0 (r : R) : (coneJet (ridge r) b).coeff 0 = wR r := (cone_jet_coeffs _ _ hb).1
  dsimp
  unfold fanJet
  constructor
  · rw [coeff_add,coeff_add,coeff_X_mul_zero,coeff_X_pow_mul']
    norm_num
    exact sum_congr rfl (fun s _ => hs0 s)
  constructor
  · rw [coeff_add,coeff_add,coeff_X_mul,coeff_X_pow_mul']
    norm_num
    simp_rw [hs1,ht0]
    have h := hf.1
    change _ = -((n:Q) * (∑ s,wS s))/2
    rw [h]
    ring
  · rw [coeff_add,coeff_add,coeff_X_mul,coeff_X_pow_mul']
    norm_num
    simp_rw [hs2,ht1,hr0,sum_neg_distrib]
    have h := hf.2
    change _ = (3*(n:Q)^2-5*(n:Q))*(∑ s,wS s)/24 +
      (∑ t,(B t-∑ i ∈ wall t,c t i*(b i:Q))*wT t)/12
    rw [←sub_eq_add_neg,h]
    -- Group the two rank-two correction terms.
    rw [add_assoc,hc]
    ring

end Douai
end

-- Parallelepiped.lean
section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev ZMat (D : Type*) := Matrix D D ℤ
abbrev ZVec (D : Type*) := D→ℤ
abbrev RVec (D : Type*) := D→ℝ

def castMat (A : ZMat D) : Matrix D D ℝ := A.map fun x=> (x:ℝ)
def castVec (x:ZVec D) : RVec D := fun i=>x i

omit [DecidableEq D] in
theorem cast_mulVec (A:ZMat D) (x:ZVec D) :
    castVec (A *ᵥ x)=castMat A *ᵥ castVec x := by
  ext i
  simp [castMat,castVec,Matrix.mulVec,dotProduct]

theorem cast_det_eq (A:ZMat D) : (castMat A).det=(A.det:ℝ) := (Int.cast_det A).symm

theorem cast_det_unit (A:ZMat D) (h:A.det≠0) : IsUnit (castMat A).det := by
  rw [cast_det_eq]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast h)

theorem mulVec_injective (A:ZMat D) (h:A.det≠0) :
    Function.Injective (fun x:RVec D=>castMat A *ᵥ x) := by
  intro x y he
  have hh := congrArg (fun z=> (castMat A)⁻¹ *ᵥ z) he
  rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ (cast_det_unit A h),one_mulVec,one_mulVec] at hh
  exact hh

/-- A nonsingular integral matrix of index >1 has a nonzero lattice
point in its half-open fundamental parallelepiped. Construct it by
taking a nonintegral inverse-matrix column and subtracting floors. -/
theorem lattice_point_in_box (A:ZMat D) (h:A.det≠0) (hindex:1< A.det.natAbs) :
    ∃ w:ZVec D,∃ α:RVec D,(∀ i,0≤α i ∧ α i<1) ∧
      (∃ j,0<α j) ∧ castMat A *ᵥ α=castVec w ∧ w≠0 := by
  classical
  let B : Matrix D D ℝ := (castMat A)⁻¹
  have hunit := cast_det_unit A h
  have hmul : castMat A*B=1 := mul_nonsing_inv _ hunit
  have hn : ∃ i j : D,0< Int.fract (B i j) := by
    by_contra! hbad
    let C : ZMat D := fun i j=>⌊B i j⌋
    have hc : castMat C=B := by
      ext i j
      have hz : Int.fract (B i j)=0 :=
        le_antisymm (hbad i j) (Int.fract_nonneg _)
      have he := Int.self_sub_floor (B i j)
      rw [hz] at he
      change (⌊B i j⌋:ℝ)=B i j
      linarith
    have hd : (A.det:ℝ)*(C.det:ℝ)=1 := by
      rw [← cast_det_eq A,← cast_det_eq C,hc,← Matrix.det_mul,hmul,Matrix.det_one]
    have hdi : A.det*C.det=1 := by exact_mod_cast hd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdi with hh|hh <;>
      rw [hh.1] at hindex <;> norm_num at hindex
  obtain ⟨i,j,hij⟩ := hn
  let γ : RVec D := fun p=>B p j
  let f : ZVec D := fun p=>⌊γ p⌋
  let α : RVec D := fun p=>Int.fract (γ p)
  let e : ZVec D := fun p=>if p=j then 1 else 0
  let w : ZVec D := e-A*ᵥ f
  have hγ : castMat A *ᵥ γ=castVec e := by
    ext p
    have hh := congrArg (fun M:Matrix D D ℝ=>M p j) hmul
    change (∑ q,castMat A p q * B q j)=(1:Matrix D D ℝ) p j at hh
    simp only [Matrix.one_apply] at hh
    simp only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply,γ,castVec,e]
    split<;>simp_all
  have hα : α=γ-castVec f := by
    ext p
    exact (Int.self_sub_floor (γ p)).symm
  have hrep : castMat A *ᵥ α=castVec w := by
    rw [hα,Matrix.mulVec_sub,hγ,← cast_mulVec]
    ext p
    simp [w,castVec]
  have hαnz : α≠0 := by
    intro hz
    have hh := congrFun hz i
    change Int.fract (B i j)=0 at hh
    linarith
  have hw : w≠0 := by
    intro hz
    rw [hz] at hrep
    have hzero : castMat A *ᵥ (0:RVec D)=castVec (0:ZVec D) := by ext p; simp [castVec]
    exact hαnz (mulVec_injective A h (hrep.trans hzero.symm))
  exact ⟨w,α,fun p=>⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨i,hij⟩,hrep,hw⟩

omit [Fintype D] in
theorem cast_updateCol (A:ZMat D) (j:D) (w:ZVec D) :
    castMat (A.updateCol j w)=(castMat A).updateCol j (castVec w) := by
  ext i k
  by_cases h:k=j <;> simp [castMat,castVec,h]

/-- Exact determinant factor when replacing one ray by a given linear
combination. -/
theorem det_replace (A:ZMat D) (j:D) (w:ZVec D) (α:RVec D)
    (hrep:castMat A *ᵥ α=castVec w) :
    ((A.updateCol j w).det:ℝ)=α j*(A.det:ℝ) := by
  rw [← cast_det_eq,cast_updateCol,← hrep,← cast_det_eq]
  have he : castMat A *ᵥ α=(fun k=>∑ i,α i • castMat A k i) := by
    ext k
    unfold Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro i _
    simp [mul_comm]
  rw [he,Matrix.det_updateCol_sum]
  rfl

theorem det_replace_smaller (A:ZMat D) (j:D) (w:ZVec D) (α:RVec D)
    (hdet:A.det≠0) (hrep:castMat A *ᵥ α=castVec w)
    (hα:0<α j) (hα1:α j<1) :
    0<(A.updateCol j w).det.natAbs ∧ (A.updateCol j w).det.natAbs< A.det.natAbs := by
  have he := det_replace A j w α hrep
  have hA : (A.det:ℝ)≠0 := by exact_mod_cast hdet
  have hd : abs ((A.updateCol j w).det:ℝ)=α j*abs (A.det:ℝ) := by
    rw [he,abs_mul,abs_of_pos hα]
  have hpos : 0< abs ((A.updateCol j w).det:ℝ) := by rw [hd];exact mul_pos hα (abs_pos.mpr hA)
  have hlt : abs ((A.updateCol j w).det:ℝ)< abs (A.det:ℝ) := by
    rw [hd]
    nlinarith [mul_pos (sub_pos.mpr hα1) (abs_pos.mpr hA)]
  have hpI : (0:ℤ) < |(A.updateCol j w).det| := by exact_mod_cast hpos
  have hlI : |(A.updateCol j w).det| < |A.det| := by exact_mod_cast hlt
  rw [Int.abs_eq_natAbs] at hpI
  rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at hlI
  exact ⟨by exact_mod_cast hpI,by exact_mod_cast hlI⟩

end DouaiStellar
end

-- Measures.lean
section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

def column (A:ZMat D) (j:D) : ZVec D := fun i=>A i j

noncomputable def rays (A:ZMat D) : Finset (ZVec D) := by
  classical exact univ.image (column A)

noncomputable def measure (A:ZMat D) (c:RVec D) (v:ZVec D) : ℝ := by
  classical exact ∑ j,if column A j=v then c j else 0

theorem column_injective (A:ZMat D) (h:A.det≠0) : Function.Injective (column A) := by
  intro i j he
  let e (r:D) : RVec D := fun p=>if p=r then 1 else 0
  have hr (r:D) : castMat A *ᵥ e r=castVec (column A r) := by
    ext p
    unfold Matrix.mulVec dotProduct e castVec castMat column
    have hh : ∀ q:D,(A p q:ℝ)*(if q=r then 1 else 0)=if q=r then (A p r:ℝ) else 0 := by
      intro q;by_cases hq:q=r<;>simp [hq]
    simp [hh]
  have hh : e i=e j := mulVec_injective A h (by change castMat A *ᵥ e i=castMat A *ᵥ e j;rw [hr,hr,he])
  by_contra hne
  have hv := congrFun hh i
  simp [e,hne] at hv

theorem measure_column (A:ZMat D) (h:A.det≠0) (c:RVec D) (j:D) :
    measure A c (column A j)=c j := by
  classical
  unfold measure
  have he : ∀ i:D,(if column A i=column A j then c i else 0)=if i=j then c j else 0 := by
    intro i
    by_cases hi:i=j
    · subst i;simp
    · have hne:column A i≠ column A j := fun e=>hi (column_injective A h e)
      simp [hi,hne]
  simp [he]

omit [DecidableEq D] in
theorem measure_outside (A:ZMat D) (c:RVec D) {v:ZVec D} (hv:v∉ rays A) :
    measure A c v=0 := by
  classical
  unfold measure
  apply sum_eq_zero
  intro i _
  have he : column A i≠ v := fun he=>hv (by unfold rays;exact mem_image.mpr ⟨i,mem_univ _,he⟩)
  simp [he]

omit [DecidableEq D] in
theorem measure_nonneg (A:ZMat D) (c:RVec D) (hc:∀ j,0≤ c j) (v:ZVec D) :
    0≤ measure A c v := by
  classical
  unfold measure
  apply sum_nonneg
  intro i _
  split<;>simp [hc]

omit [DecidableEq D] in
theorem measure_positive_ray (A:ZMat D) (c:RVec D) (v:ZVec D)
    (h:0< measure A c v) : v∈ rays A := by
  by_contra he
  rw [measure_outside A c he] at h
  exact (lt_irrefl _ h).elim

omit [DecidableEq D] in
theorem measure_add_smul (A:ZMat D) (c d:RVec D) (t:ℝ) (v:ZVec D) :
    measure A (fun i=>c i+t*d i) v=measure A c v+t*measure A d v := by
  classical
  unfold measure
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split<;>simp

/-- Coefficient measures of nonsingular matrices exactly encode their
linear combinations, independent of column order. -/
theorem rep_measure (A:ZMat D) (hA:A.det≠0) (c:RVec D) (i:D) :
    (castMat A *ᵥ c) i=∑ v∈ rays A,measure A c v*(v i:ℝ) := by
  classical
  unfold rays
  rw [sum_image (fun _ _ _ _ he=>column_injective A hA he)]
  simp only [measure_column A hA]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro j _
  change (A i j:ℝ)*c j=c j*(A i j:ℝ)
  ring

theorem rep_eq_of_measure_eq (A B:ZMat D) (hA:A.det≠0) (hB:B.det≠0)
    (c d:RVec D) (he:∀ v,measure A c v=measure B d v) :
    castMat A *ᵥ c=castMat B *ᵥ d := by
  classical
  ext i
  rw [rep_measure A hA,rep_measure B hB]
  have h1 : ∑ v∈ rays A,measure A c v*(v i:ℝ)=
      ∑ v∈ rays A∪rays B,measure A c v*(v i:ℝ) := by
    apply sum_subset subset_union_left
    intro v _ hv
    rw [measure_outside A c hv,zero_mul]
  have h2 : ∑ v∈ rays B,measure B d v*(v i:ℝ)=
      ∑ v∈ rays A∪rays B,measure B d v*(v i:ℝ) := by
    apply sum_subset subset_union_right
    intro v _ hv
    rw [measure_outside B d hv,zero_mul]
  rw [h1,h2]
  exact sum_congr rfl (fun v _=>by rw [he v])

theorem measure_basis (A:ZMat D) (hA:A.det≠0) (j:D) :
    measure A (fun i=>if i=j then 1 else 0) (column A j)=1 := by
  simp [measure_column A hA]

/-- A simplicial complete fan encoded by actual nonsingular integral
column matrices. Coherence says that nonnegative representations of a
point have identical positive ray coefficients (equivalent to the
common-face intersection property for independent columns). -/
structure MatrixFan (D:Type*) [Fintype D] [DecidableEq D] where
  cones : Finset (ZMat D)
  nonsingular : ∀ A∈ cones,A.det≠0
  complete : ∀ x:RVec D,∃ A∈ cones,∃ c:RVec D,(∀ j,0≤ c j) ∧ castMat A *ᵥ c=x
  coherent : ∀ A∈ cones,∀ B∈ cones,∀ c d:RVec D,(∀ j,0≤ c j)→(∀ j,0≤ d j)→
    castMat A *ᵥ c=castMat B *ᵥ d → ∀ v,measure A c v=measure B d v

theorem basis_rep (A:ZMat D) (j:D) :
    castMat A *ᵥ (fun i=>if i=j then (1:ℝ) else 0)=castVec (column A j) := by
  ext p
  unfold Matrix.mulVec dotProduct castVec castMat column
  have hh : ∀ q:D,(A p q:ℝ)*(if q=j then 1 else 0)=if q=j then (A p j:ℝ) else 0 := by
    intro q;by_cases hq:q=j<;>simp [hq]
  simp [hh]

/-- A half-open fundamental box witness of an existing cone cannot
already be a generator of ANY cone of the complete fan. -/
theorem box_ray_new (F:MatrixFan D) (A:ZMat D) (hA:A∈ F.cones)
    (w:ZVec D) (α:RVec D) (hn:∀ j,0≤α j ∧ α j<1)
    (hrep:castMat A *ᵥ α=castVec w) :
    ∀ B∈ F.cones,w∉ rays B := by
  classical
  intro B hB hw
  obtain ⟨j,_,he⟩ := mem_image.mp (show w∈ univ.image (column B) from hw)
  have hco := F.coherent A hA B hB α (fun i=>if i=j then 1 else 0)
    (fun i=>(hn i).1) (by intro i;split<;>norm_num)
    (by rw [hrep,basis_rep,he]) w
  rw [← he,measure_basis B (F.nonsingular B hB)] at hco
  by_cases hwa:w∈ rays A
  · obtain ⟨p,_,hp⟩ := mem_image.mp (show w∈ univ.image (column A) from hwa)
    rw [he,←hp,measure_column A (F.nonsingular A hA)] at hco
    exact (not_le_of_gt (hn p).2) (le_of_eq hco.symm)
  · have hh := measure_outside A α hwa
    rw [←he] at hh
    rw [hh] at hco
    norm_num at hco

end DouaiStellar
end

-- Carrier.lean
section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

noncomputable def carrier (A:ZMat D) (α:RVec D) : Finset (ZVec D) := by
  classical
  exact (rays A).filter fun v=>0< measure A α v

omit [DecidableEq D] in
theorem mem_carrier (A:ZMat D) (α:RVec D) (v:ZVec D) :
    v∈ carrier A α ↔ 0< measure A α v := by
  classical
  unfold carrier
  exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨measure_positive_ray A α v h,h⟩⟩

theorem measure_box_bounds (A:ZMat D) (hA:A.det≠0) (α:RVec D)
    (hα:∀ j,0≤α j ∧ α j<1) (v:ZVec D) :
    0≤ measure A α v ∧ measure A α v<1 := by
  classical
  by_cases hv:v∈ rays A
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (show v∈ univ.image (column A) from hv)
    rw [measure_column A hA]
    exact hα j
  · rw [measure_outside A α hv]
    norm_num

noncomputable def transfer (A:ZMat D) (α:RVec D) (B:ZMat D) : RVec D :=
  fun j=>measure A α (column B j)

theorem measure_transfer (A B:ZMat D) (hB:B.det≠0) (α:RVec D)
    (hα:∀ j,0≤α j) (hsub:carrier A α⊆ rays B) (v:ZVec D) :
    measure B (transfer A α B) v=measure A α v := by
  classical
  by_cases hv:v∈ rays B
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (show v∈ univ.image (column B) from hv)
    rw [measure_column B hB]
    rfl
  · rw [measure_outside B _ hv]
    symm
    apply le_antisymm _ (measure_nonneg A α hα v)
    by_contra! h
    exact hv (hsub ((mem_carrier A α v).mpr h))

theorem transfer_rep (A B:ZMat D) (hA:A.det≠0) (hB:B.det≠0)
    (α:RVec D) (hα:∀ j,0≤α j) (hsub:carrier A α⊆ rays B) :
    castMat B *ᵥ transfer A α B=castMat A *ᵥ α :=
  rep_eq_of_measure_eq B A hB hA _ _ (measure_transfer A B hB α hα hsub)

theorem transfer_positive (A B:ZMat D) (hA:A.det≠0) (α:RVec D)
    (hpos:∃ j,0<α j) (hsub:carrier A α⊆ rays B) :
    ∃ j,0< transfer A α B j := by
  classical
  obtain ⟨i,hi⟩ := hpos
  have hcarrier : column A i∈ carrier A α := (mem_carrier A α _).mpr (by rw [measure_column A hA];exact hi)
  obtain ⟨j,_,hj⟩ := mem_image.mp (show column A i∈ univ.image (column B) from hsub hcarrier)
  exact ⟨j,by unfold transfer;rw [hj,measure_column A hA];exact hi⟩

/-- The original coordinate vector, expanded through a stellar
replacement. -/
def residual (j:D) (d:RVec D) : RVec D := fun i=>if i=j then 0 else d i

def expand (j:D) (α d:RVec D) : RVec D :=
  fun i=>residual j d i+d j*α i

omit [Fintype D] in
theorem expand_nonneg (j:D) (α d:RVec D)
    (hα:∀ i,0≤α i) (hd:∀ i,0≤ d i) : ∀ i,0≤ expand j α d i := by
  intro i
  unfold expand residual
  have h := mul_nonneg (hd j) (hα i)
  split<;>linarith [hd i]

theorem replace_expansion (A:ZMat D) (w:ZVec D) (j:D) (α d:RVec D)
    (hrep:castMat A *ᵥ α=castVec w) :
    castMat (A.updateCol j w) *ᵥ d=castMat A *ᵥ expand j α d := by
  classical
  rw [cast_updateCol]
  have hex : expand j α d = residual j d + d j • α := rfl
  rw [hex,Matrix.mulVec_add,Matrix.mulVec_smul,hrep]
  ext p
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [←sum_erase_add univ (fun i=>(castMat A).updateCol j (castVec w) p i*d i) (mem_univ j)]
  rw [←sum_erase_add univ (fun i=>castMat A p i*residual j d i) (mem_univ j)]
  have he : ∀ i∈ univ.erase j,(castMat A).updateCol j (castVec w) p i*d i=
      castMat A p i*residual j d i := by
    intro i hi
    have hne := (mem_erase.mp hi).1
    simp [hne,residual]
  rw [sum_congr rfl he]
  simp [residual,mul_comm]

/-- Coverage of a cone by its stellar sub-cones: choose the minimum
coefficient ratio over the positive carrier. -/
theorem covers_replace (A:ZMat D) (w:ZVec D) (α c:RVec D)
    (hrep:castMat A *ᵥ α=castVec w)
    (hα:∀ i,0≤α i) (hc:∀ i,0≤ c i) (hpos:∃ j,0<α j) :
    ∃ j:D,0<α j ∧ ∃ d:RVec D,(∀ i,0≤ d i) ∧
      castMat (A.updateCol j w) *ᵥ d=castMat A *ᵥ c := by
  classical
  let T := univ.filter fun j:D=>0<α j
  have hT : T.Nonempty := by
    obtain ⟨j,hj⟩ := hpos
    exact ⟨j,by simp [T,hj]⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image T (fun i=>c i/α i) hT
  have hjp : 0<α j := (mem_filter.mp hj).2
  let t : ℝ := c j/α j
  have ht : 0≤ t := div_nonneg (hc j) hjp.le
  let d : RVec D := fun i=>if i=j then t else c i-t*α i
  have hdn : ∀ i,0≤ d i := by
    intro i
    unfold d
    by_cases he:i=j
    · simp [he,ht]
    · rw [if_neg he]
      by_cases hpi:0<α i
      · have hi : i∈ T := by simp [T,hpi]
        have hh := (le_div_iff₀ hpi).mp (hmin i hi)
        change t*α i≤ c i at hh
        linarith
      · have hz:α i=0 := le_antisymm (le_of_not_gt hpi) (hα i)
        simp [hz,hc]
  have hce : expand j α d=c := by
    ext i
    unfold expand residual d
    by_cases hi:i=j
    · subst i
      simp [t,div_mul_cancel₀ _ (ne_of_gt hjp)]
    · simp [hi]
  exact ⟨j,hjp,d,hdn,by rw [replace_expansion A w j α d hrep,hce]⟩

end DouaiStellar
end

-- Expand.lean
section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem measure_replacement (A:ZMat D) (w:ZVec D) (j:D) (d:RVec D) (v:ZVec D) :
    measure (A.updateCol j w) d v=measure A (residual j d) v+(if w=v then d j else 0) := by
  classical
  unfold measure
  rw [←sum_erase_add univ (fun i=>if column (A.updateCol j w) i=v then d i else 0) (mem_univ j)]
  rw [←sum_erase_add univ (fun i=>if column A i=v then residual j d i else 0) (mem_univ j)]
  have he : ∀ i∈ univ.erase j,
      (if column (A.updateCol j w) i=v then d i else 0)=
      if column A i=v then residual j d i else 0 := by
    intro i hi
    have hne := (mem_erase.mp hi).1
    have hcol:column (A.updateCol j w) i=column A i := by ext p;simp [column,hne]
    simp [hcol,residual,hne]
  rw [sum_congr rfl he]
  have hj:column (A.updateCol j w) j=w := by ext p;simp [column]
  rw [hj]
  simp [residual]

/-- How an old nonsingular cone is replaced: keep unaffected cones,
and subdivide each containing the carrier by replacing one positive
carrier column. -/
inductive LocalRefinement (A:ZMat D) (α:RVec D) (w:ZVec D) (B:ZMat D) : ZMat D→ Prop
  | keep : (¬carrier A α⊆ rays B)→ LocalRefinement A α w B B
  | replace (j:D) : carrier A α⊆ rays B→0< transfer A α B j→
      LocalRefinement A α w B (B.updateCol j w)

/-- Expansion certificate used to prove the refined fan's exact common
face coefficient compatibility. The "missing carrier" point forces
the coefficient of the new ray to be the unique minimum ratio. -/
structure Expanded (A:ZMat D) (α:RVec D) (w:ZVec D)
    (B M:ZMat D) (d:RVec D) where
  c : RVec D
  t : ℝ
  nonneg : ∀ i,0≤ c i
  rep : castMat B *ᵥ c=castMat M *ᵥ d
  coeff_new : measure M d w=t
  formula : ∀ v,measure B c v=(if v=w then 0 else measure M d v)+t*measure A α v
  missing : ∃ v,0< measure A α v ∧ measure B c v=t*measure A α v

theorem LocalRefinement.expand {A B M:ZMat D} {α:RVec D} {w:ZVec D}
    (h:LocalRefinement A α w B M)
    (hA:A.det≠0) (hB:B.det≠0)
    (hα:∀ j,0≤α j) (hw: w∉ rays B)
    (hrep:castMat A *ᵥ α=castVec w)
    (d:RVec D) (hd:∀ j,0≤ d j) :
    Nonempty (Expanded A α w B M d) := by
  classical
  cases h with
  | keep hn =>
    have hc : ∃ v∈ carrier A α,v∉ rays B := by
      by_contra! hbad
      exact hn hbad
    obtain ⟨v,hv,hnot⟩ := hc
    refine ⟨⟨d,0,hd,rfl,measure_outside B d hw,?_,⟨v,(mem_carrier A α v).mp hv,?_⟩⟩⟩
    · intro x
      by_cases he:x=w
      · subst x;simp [measure_outside B d hw]
      · simp [he]
    · simp [measure_outside B d hnot]
  | replace j hsub hj =>
    let β := transfer A α B
    let c := DouaiStellar.expand j β d
    have hβ : ∀ i,0≤β i := fun i=>measure_nonneg A α hα _
    have hβrep : castMat B *ᵥ β=castVec w :=
      (transfer_rep A B hA hB α hα hsub).trans hrep
    have htransfer := measure_transfer A B hB α hα hsub
    have hcformula : ∀ v,measure B c v=measure B (residual j d) v+d j*measure A α v := by
      intro v
      unfold c DouaiStellar.expand
      rw [measure_add_smul,htransfer]
    refine ⟨⟨c,d j,expand_nonneg j β d hβ hd,
      (replace_expansion B w j β d hβrep).symm,?_,?_,?_⟩⟩
    · rw [measure_replacement,measure_outside B _ hw]
      simp
    · intro v
      rw [hcformula,measure_replacement]
      by_cases he:v=w
      · subst v
        rw [measure_outside B _ hw]
        simp
      · have he':w≠ v := Ne.symm he
        simp [he,he']
    · refine ⟨column B j,hj,?_⟩
      rw [hcformula,measure_column B hB]
      simp [residual]

omit [DecidableEq D] in
/-- If two expansion certificates recover the same coefficient
measure in the old fan, the coefficient of the inserted ray is equal,
and then their new coefficient measures are equal as well. -/
theorem Expanded.coherent {A B C M N:ZMat D} {α:RVec D} {w:ZVec D}
    {d e:RVec D} (X:Expanded A α w B M d) (Y:Expanded A α w C N e)
    (hd:∀ i,0≤ d i) (he:∀ i,0≤ e i)
    (hold:∀ v,measure B X.c v=measure C Y.c v) :
    ∀ v,measure M d v=measure N e v := by
  classical
  obtain ⟨v,hvp,hv⟩ := X.missing
  obtain ⟨z,hzp,hz⟩ := Y.missing
  have ht1 : Y.t≤ X.t := by
    have hh := hold v
    rw [hv,Y.formula v] at hh
    have hnn : 0≤(if v=w then 0 else measure N e v) := by split<;>simp [measure_nonneg N e he]
    by_contra! hgt
    have hp := mul_pos (sub_pos.mpr hgt) hvp
    nlinarith
  have ht2 : X.t≤ Y.t := by
    have hh := hold z
    rw [hz,X.formula z] at hh
    have hnn : 0≤(if z=w then 0 else measure M d z) := by split<;>simp [measure_nonneg M d hd]
    by_contra! hgt
    have hp := mul_pos (sub_pos.mpr hgt) hzp
    nlinarith
  have ht : X.t=Y.t := le_antisymm ht2 ht1
  intro v'
  by_cases hw:v'=w
  · subst v'
    rw [X.coeff_new,Y.coeff_new,ht]
  · have hh := hold v'
    rw [X.formula v',Y.formula v',ht] at hh
    simp [hw] at hh
    exact hh

end DouaiStellar
end

-- StellarStep.lean
section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

noncomputable def localCones (A:ZMat D) (α:RVec D) (w:ZVec D) (B:ZMat D) :
    Finset (ZMat D) := by
  classical
  exact if carrier A α⊆ rays B then
    (univ.filter (fun j:D=>0< transfer A α B j)).image (fun j=>B.updateCol j w)
  else {B}

theorem local_mem (A:ZMat D) (α:RVec D) (w:ZVec D) (B M:ZMat D) :
    M∈ localCones A α w B ↔ LocalRefinement A α w B M := by
  classical
  unfold localCones
  by_cases h:carrier A α⊆ rays B
  · rw [if_pos h]
    constructor
    · intro hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      exact .replace j h (mem_filter.mp hj).2
    · intro hr
      cases hr with
      | keep hn => exact (hn h).elim
      | replace j hsub hj => exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  · rw [if_neg h]
    constructor
    · intro hm
      simp only [mem_singleton] at hm
      subst M
      exact .keep h
    · intro hr
      cases hr with
      | keep _ => simp
      | replace _ hsub _ => exact (h hsub).elim

noncomputable def refinedCones (F:MatrixFan D) (A:ZMat D) (α:RVec D) (w:ZVec D) :
    Finset (ZMat D) := by
  classical
  exact F.cones.biUnion (localCones A α w)

theorem refined_mem (F:MatrixFan D) (A:ZMat D) (α:RVec D) (w:ZVec D) (M:ZMat D) :
    M∈ refinedCones F A α w ↔ ∃ B∈ F.cones,LocalRefinement A α w B M := by
  classical
  unfold refinedCones
  constructor
  · intro hm
    obtain ⟨B,hB,hM⟩ := mem_biUnion.mp hm
    exact ⟨B,hB,(local_mem A α w B M).mp hM⟩
  · rintro ⟨B,hB,hM⟩
    exact mem_biUnion.mpr ⟨B,hB,(local_mem A α w B M).mpr hM⟩

theorem LocalRefinement.det_bound {A B M:ZMat D} {α:RVec D} {w:ZVec D}
    (h:LocalRefinement A α w B M)
    (hA:A.det≠0) (hB:B.det≠0)
    (hα:∀ j,0≤α j ∧ α j<1)
    (hrep:castMat A *ᵥ α=castVec w) :
    M.det≠0 ∧ M.det.natAbs≤ B.det.natAbs ∧
      (M.det.natAbs=B.det.natAbs → M=B ∧ ¬carrier A α⊆ rays B) := by
  cases h with
  | keep hn => exact ⟨hB,le_rfl,fun _=>⟨rfl,hn⟩⟩
  | replace j hsub hj =>
    have hβrep := (transfer_rep A B hA hB α (fun j=>(hα j).1) hsub).trans hrep
    have hb1 := (measure_box_bounds A hA α hα (column B j)).2
    have hd := det_replace_smaller B j w (transfer A α B) hB hβrep hj hb1
    refine ⟨?_,hd.2.le,fun he=>(ne_of_lt hd.2 he).elim⟩
    intro hz
    rw [hz] at hd
    norm_num at hd

/-- A single stellar operation is an actual complete simplicial fan.
No coverage or common-face invariant is assumed for its outputs. -/
noncomputable def stellarStep (F:MatrixFan D) (A:ZMat D) (hA:A∈ F.cones)
    (w:ZVec D) (α:RVec D) (hα:∀ j,0≤α j ∧ α j<1)
    (hpos:∃ j,0<α j) (hrep:castMat A *ᵥ α=castVec w) : MatrixFan D where
  cones := refinedCones F A α w
  nonsingular := by
    intro M hM
    obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hM
    exact (hm.det_bound (F.nonsingular A hA) (F.nonsingular B hB) hα hrep).1
  complete := by
    intro x
    obtain ⟨B,hB,c,hc,hce⟩ := F.complete x
    by_cases hs:carrier A α⊆ rays B
    · have hβrep := (transfer_rep A B (F.nonsingular A hA) (F.nonsingular B hB)
          α (fun j=>(hα j).1) hs).trans hrep
      have hβpos := transfer_positive A B (F.nonsingular A hA) α hpos hs
      obtain ⟨j,hj,d,hd,he⟩ := covers_replace B w (transfer A α B) c hβrep
        (fun j=>measure_nonneg A α (fun i=>(hα i).1) _) hc hβpos
      exact ⟨B.updateCol j w,(refined_mem F A α w _).mpr ⟨B,hB,.replace j hs hj⟩,
        d,hd,he.trans hce⟩
    · exact ⟨B,(refined_mem F A α w _).mpr ⟨B,hB,.keep hs⟩,c,hc,hce⟩
  coherent := by
    intro M hM N hN d e hd he hde
    obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hM
    obtain ⟨C,hC,hn⟩ := (refined_mem F A α w N).mp hN
    have hw := box_ray_new F A hA w α hα hrep
    obtain ⟨X⟩ := hm.expand (F.nonsingular A hA) (F.nonsingular B hB)
      (fun j=>(hα j).1) (hw B hB) hrep d hd
    obtain ⟨Y⟩ := hn.expand (F.nonsingular A hA) (F.nonsingular C hC)
      (fun j=>(hα j).1) (hw C hC) hrep e he
    have heq := X.rep.trans (hde.trans Y.rep.symm)
    exact X.coherent Y hd he (F.coherent B hB C hC X.c Y.c X.nonneg Y.nonneg heq)

/-- A refinement means every new maximal closed cone is contained in an
original maximal closed cone, with explicit nonnegative coordinates. -/
def Refines (G F:MatrixFan D) : Prop :=
  ∀ M∈ G.cones,∃ B∈ F.cones,∀ d:RVec D,(∀ j,0≤ d j)→
    ∃ c:RVec D,(∀ j,0≤ c j) ∧ castMat B *ᵥ c=castMat M *ᵥ d

theorem Refines.refl (F:MatrixFan D) : Refines F F := by
  intro M hM
  refine ⟨M,hM,?_⟩
  intro d hd
  exact ⟨d,hd,rfl⟩

theorem Refines.trans {F G H:MatrixFan D} (h1:Refines F G) (h2:Refines G H) :
    Refines F H := by
  intro M hM
  obtain ⟨B,hB,hc⟩ := h1 M hM
  obtain ⟨C,hC,hf⟩ := h2 B hB
  refine ⟨C,hC,?_⟩
  intro d hd
  obtain ⟨c,hcn,hce⟩ := hc d hd
  obtain ⟨e,hen,hee⟩ := hf c hcn
  exact ⟨e,hen,hee.trans hce⟩

theorem stellar_refines (F:MatrixFan D) (A:ZMat D) (hA:A∈ F.cones)
    (w:ZVec D) (α:RVec D) (hα:∀ j,0≤α j ∧ α j<1)
    (hpos:∃ j,0<α j) (hrep:castMat A *ᵥ α=castVec w) :
    Refines (stellarStep F A hA w α hα hpos hrep) F := by
  intro M hM
  obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hM
  have hw := box_ray_new F A hA w α hα hrep
  refine ⟨B,hB,?_⟩
  intro d hd
  obtain ⟨X⟩ := hm.expand (F.nonsingular A hA) (F.nonsingular B hB)
    (fun j=>(hα j).1) (hw B hB) hrep d hd
  exact ⟨X.c,X.nonneg,X.rep⟩

end DouaiStellar
end

-- SmoothRefinement.lean
section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

def maxIndex (F:MatrixFan D) : Nat := F.cones.sup (fun A=>A.det.natAbs)

def maxCount (F:MatrixFan D) : Nat := (F.cones.filter (fun A=>A.det.natAbs=maxIndex F)).card

theorem index_le_max (F:MatrixFan D) {A:ZMat D} (hA:A∈ F.cones) :
    A.det.natAbs≤ maxIndex F := Finset.le_sup (f:=fun B=>B.det.natAbs) hA

theorem exists_max_index (F:MatrixFan D) :
    ∃ A∈ F.cones,A.det.natAbs=maxIndex F := by
  have hne : F.cones.Nonempty := by
    obtain ⟨A,hA,_,_,_⟩ := F.complete (0:RVec D)
    exact ⟨A,hA⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image F.cones (fun B=>B.det.natAbs) hne
  exact ⟨A,hA,le_antisymm (index_le_max F hA) (Finset.sup_le hmax)⟩

/-- The lexicographic progress measure (largest index, number of cones
attaining that index) strictly decreases when an index-maximal
nonunimodular cone is subdivided. -/
theorem stellar_measure (F:MatrixFan D) (A:ZMat D) (hA:A∈ F.cones)
    (hmax:A.det.natAbs=maxIndex F)
    (w:ZVec D) (α:RVec D) (hα:∀ j,0≤α j ∧ α j<1)
    (hpos:∃ j,0<α j) (hrep:castMat A *ᵥ α=castVec w) :
    let G:=stellarStep F A hA w α hα hpos hrep
    maxIndex G< maxIndex F ∨ (maxIndex G=maxIndex F ∧ maxCount G< maxCount F) := by
  classical
  let G := stellarStep F A hA w α hα hpos hrep
  have hle : maxIndex G≤ maxIndex F := by
    apply Finset.sup_le
    intro M hM
    obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hM
    exact le_trans (hm.det_bound (F.nonsingular A hA) (F.nonsingular B hB) hα hrep).2.1
      (index_le_max F hB)
  rcases eq_or_lt_of_le hle with he|hlt
  · right
    refine ⟨he,?_⟩
    have hsub : G.cones.filter (fun M=>M.det.natAbs=maxIndex G)⊆
        (F.cones.filter (fun B=>B.det.natAbs=maxIndex F)).erase A := by
      intro M hM
      have hmdata := mem_filter.mp hM
      obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hmdata.1
      have hdet := hm.det_bound (F.nonsingular A hA) (F.nonsingular B hB) hα hrep
      have hMmax : M.det.natAbs=maxIndex F := hmdata.2.trans he
      have hBmax : B.det.natAbs=maxIndex F := by
        have hbound := index_le_max F hB
        omega
      have heq := hdet.2.2 (hMmax.trans hBmax.symm)
      have hMB : M=B := heq.1
      have hne : B≠ A := by
        intro hba
        have hcarrier : carrier A α⊆ rays B := by rw [hba];exact filter_subset _ _
        exact heq.2 hcarrier
      rw [hMB]
      exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hB,hBmax⟩⟩
    have hcard := card_le_card hsub
    have hf:A∈ F.cones.filter (fun B=>B.det.natAbs=maxIndex F) := mem_filter.mpr ⟨hA,hmax⟩
    rw [card_erase_of_mem hf] at hcard
    have hpos' := card_pos.mpr ⟨A,hf⟩
    change maxCount G< maxCount F
    unfold maxCount
    omega
  · exact Or.inl hlt

/-- Every finite complete simplicial lattice fan admits a finite
complete unimodular refinement by repeated determinant-decreasing
stellar subdivisions. This is a constructive mathematical existence
proof; no termination assumption is needed. -/
theorem exists_smooth_refinement (F:MatrixFan D) :
    ∃ G:MatrixFan D,(∀ M∈ G.cones,M.det.natAbs=1) ∧ Refines G F := by
  by_cases hs:∀ M∈ F.cones,M.det.natAbs=1
  · exact ⟨F,hs,Refines.refl F⟩
  · obtain ⟨A,hA,hmax⟩ := exists_max_index F
    have hdet := F.nonsingular A hA
    have hindex : 1< A.det.natAbs := by
      by_contra! hbad
      apply hs
      intro M hM
      have hle := index_le_max F hM
      have hp := Int.natAbs_pos.mpr (F.nonsingular M hM)
      omega
    obtain ⟨w,α,hα,hpos,hrep,hw⟩ := lattice_point_in_box A hdet hindex
    let G := stellarStep F A hA w α hα hpos hrep
    obtain ⟨H,hH,hHG⟩ := exists_smooth_refinement G
    exact ⟨H,hH,hHG.trans (stellar_refines F A hA w α hα hpos hrep)⟩
termination_by (maxIndex F,maxCount F)
decreasing_by
  have hh := stellar_measure F A hA hmax w α hα hpos hrep
  change maxIndex G< maxIndex F ∨ (maxIndex G=maxIndex F ∧ maxCount G< maxCount F) at hh
  rcases hh with hh|⟨heq,hh⟩
  · exact Prod.Lex.left _ _ hh
  · rw [heq]
    exact Prod.Lex.right _ hh

end DouaiStellar
end

-- FanChain.lean
section
namespace DouaiRankTwo

abbrev Ray := ℤ × ℤ

def det (u v : Ray) : ℤ := u.1*v.2-u.2*v.1

def Nonnegative (u : Ray) : Prop := 0 ≤ u.1 ∧ 0 ≤ u.2

def east : Ray := (1,0)
def north : Ray := (0,1)
def middle : Ray := (1,1)

/-- Finite ordered unimodular chain in the nonnegative quadrant.
The list contains all intermediate rays, not the endpoints. -/
inductive Chain : Ray → List Ray → Ray → Prop
  | nil (u v : Ray) : Nonnegative u → Nonnegative v → det u v=1 → Chain u [] v
  | cons (u w v : Ray) (ws : List Ray) :
      Nonnegative u → det u w=1 → Chain w ws v → Chain u (w::ws) v

theorem Chain.first_nonneg {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    Nonnegative u := by cases h <;> assumption

theorem Chain.last_nonneg {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    Nonnegative v := by induction h <;> assumption

theorem adjacent_diagonal {u v : Ray} (hv : Nonnegative v) (hd : det u v=1)
    (he : v.1=v.2) : v=middle := by
  have hm : (u.1-u.2)*v.1=1 := by unfold det at hd; rw [← he] at hd; linarith [show (u.1-u.2)*v.1=u.1*v.1-u.2*v.1 by ring]
  obtain h|h := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm
  · exact Prod.ext h.2 (he.symm.trans h.2)
  · have hv0 := hv.1
    omega

/-- If adjacent primitive rays strictly straddle diagonal slope, the only
possible unit-determinant cone is the entire quadrant. -/
theorem strict_crossing {u v : Ray} (hu : Nonnegative u) (hv : Nonnegative v)
    (hd : det u v=1) (hl : u.2< u.1) (hr : v.1< v.2) :
    u=east ∧ v=north := by
  rcases hu with ⟨hux,huy⟩
  rcases hv with ⟨hvx,hvy⟩
  have ha : 1 ≤ u.1-u.2 := by omega
  have hb : 1 ≤ v.2-v.1 := by omega
  have hpos : 1 ≤ v.2 := by omega
  unfold det at hd
  have he : (u.1-u.2)*v.2+u.2*(v.2-v.1)=1 := by nlinarith
  have h1 := mul_nonneg (sub_nonneg.mpr ha) hvy
  have h2 := mul_nonneg huy (sub_nonneg.mpr hb)
  have hv2 : v.2=1 := by nlinarith
  have hu2 : u.2=0 := by
    rw [hv2] at he
    nlinarith [mul_nonneg huy (sub_nonneg.mpr hb)]
  have hv1 : v.1=0 := by omega
  have hu1 : u.1=1 := by rw [hu2,hv2,hv1] at hd; simpa using hd
  exact ⟨Prod.ext hu1 hu2,Prod.ext hv1 hv2⟩

theorem cannot_north {v : Ray} {xs : List Ray} (h : Chain north xs v) : False := by
  generalize he : north = u at h
  cases h with
  | nil u v hu hv hd =>
    have h1 := hv.1
    rw [← he] at hd
    simp [det,north] at hd
    omega
  | cons u w v ws hu hd ht =>
    have h1 := ht.first_nonneg.1
    rw [← he] at hd
    simp [det,north] at hd
    omega

theorem chain_avoids_diagonal {u v : Ray} {xs : List Ray}
    (h : Chain u xs v) (hl : u.2< u.1) (hr : v.1< v.2)
    (hmid : middle ∉ xs) :
    xs=[] ∧ u=east ∧ v=north := by
  induction h with
  | nil u v hu hv hd =>
    exact ⟨rfl,strict_crossing hu hv hd hl hr⟩
  | cons u w v ws hu hd ht ih =>
    have hwm : w≠ middle := fun he => hmid (by simp [he])
    have htail : middle ∉ ws := fun hm => hmid (by simp [hm])
    have hwn := ht.first_nonneg
    rcases lt_trichotomy w.2 w.1 with hw | he | hw
    · obtain ⟨_,hwe,_⟩ := ih hw hr htail
      have h1 := hu.2
      simp [hwe,det,east] at hd
      omega
    · exact (hwm (adjacent_diagonal hwn hd he.symm)).elim
    · obtain ⟨_,hwn'⟩ := strict_crossing hu hwn hd hl hw
      rw [hwn'] at ht
      exact (cannot_north ht).elim

/-- Every nontrivial smooth refinement of a unimodular cone in rank two
contains the primitive mediant ray (1,1) in its standard coordinates. -/
theorem contains_mediant {xs : List Ray} (h : Chain east xs north) (hne : xs≠[]) :
    middle ∈ xs := by
  by_contra hc
  exact hne (chain_avoids_diagonal h (by decide) (by decide) hc).1

theorem Chain.split {u v a : Ray} {l r : List Ray}
    (h : Chain u (l++a::r) v) : Chain u l a ∧ Chain a r v := by
  induction l generalizing u with
  | nil =>
    cases h with
    | cons _ _ _ _ hu hd ht =>
      exact ⟨Chain.nil _ _ hu ht.first_nonneg hd, ht⟩
  | cons w l ih =>
    cases h with
    | cons _ _ _ _ hu hd ht =>
      obtain ⟨hl,hr⟩ := ih ht
      exact ⟨Chain.cons _ _ _ _ hu hd hl,hr⟩

theorem Chain.members_nonneg {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    ∀ a ∈ xs, Nonnegative a := by
  induction h with
  | nil u v hu hv hd => simp
  | cons u w v ws hu hd ht ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he|hm
    · subst a; exact ht.first_nonneg
    · exact ih _ hm

theorem adj_right {u v : Ray} (hu : Nonnegative u) (hv : Nonnegative v)
    (hd : det u v=1) (h : u.1≤ u.2) : v.1< v.2 := by
  by_contra! hn
  unfold det at hd
  have h1 := mul_le_mul_of_nonneg_right h hv.2
  have h2 := mul_le_mul_of_nonneg_left hn hu.2
  linarith

theorem adj_left {u v : Ray} (hu : Nonnegative u) (hv : Nonnegative v)
    (hd : det u v=1) (h : v.2≤ v.1) : u.2< u.1 := by
  by_contra! hn
  exact not_lt_of_ge h (adj_right hu hv hd hn)

theorem Chain.left_of_end {u v : Ray} {xs : List Ray} (h : Chain u xs v)
    (hv : v.2≤ v.1) : u.2< u.1 ∧ ∀ a∈ xs, a.2< a.1 := by
  induction h with
  | nil u v hu hv' hd =>
    exact ⟨adj_left hu hv' hd hv,by simp⟩
  | cons u w v ws hu hd ht ih =>
    obtain ⟨hw,hws⟩ := ih hv
    refine ⟨adj_left hu ht.first_nonneg hd hw.le,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with he|hm
    · subst a; exact hw
    · exact hws _ hm

theorem Chain.right_of_start {u v : Ray} {xs : List Ray} (h : Chain u xs v)
    (hu : u.1≤ u.2) : v.1< v.2 ∧ ∀ a∈ xs, a.1< a.2 := by
  induction h with
  | nil u v hu' hv hd =>
    exact ⟨adj_right hu' hv hd hu,by simp⟩
  | cons u w v ws hu' hd ht ih =>
    have hw := adj_right hu' ht.first_nonneg hd hu
    obtain ⟨hv,hws⟩ := ih hw.le
    refine ⟨hv,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with he|hm
    · subst a; exact hw
    · exact hws _ hm

theorem Chain.map {u v : Ray} {xs : List Ray} (h : Chain u xs v)
    (f : Ray → Ray)
    (hn0 : Nonnegative (f u)) (hn1 : Nonnegative (f v))
    (hnm : ∀ a ∈ xs, Nonnegative (f a))
    (hd : ∀ a b, det (f a) (f b)=det a b) :
    Chain (f u) (xs.map f) (f v) := by
  induction h with
  | nil u v hu hv he =>
    exact Chain.nil _ _ hn0 hn1 ((hd u v).trans he)
  | cons u w v ws hu he ht ih =>
    exact Chain.cons _ _ _ _ hn0 ((hd u w).trans he)
      (ih (hnm _ (by simp)) hn1 (fun a ha => hnm _ (by simp [ha])))

def unleft (a : Ray) : Ray := (a.1-a.2,a.2)
def left (a : Ray) : Ray := (a.1+a.2,a.2)
def unright (a : Ray) : Ray := (a.1,a.2-a.1)
def right (a : Ray) : Ray := (a.1,a.1+a.2)

theorem unleft_det (u v : Ray) : det (unleft u) (unleft v)=det u v := by
  unfold det unleft; ring

theorem unright_det (u v : Ray) : det (unright u) (unright v)=det u v := by
  unfold det unright; ring

theorem left_unleft (u : Ray) : left (unleft u)=u := by
  apply Prod.ext <;> simp [left,unleft]

theorem right_unright (u : Ray) : right (unright u)=u := by
  apply Prod.ext <;> simp [right,unright]

theorem Chain.unleft {xs : List Ray} (h : Chain east xs middle) :
    Chain east (xs.map unleft) north := by
  have he : middle.2≤ middle.1 := by decide
  have hm := h.left_of_end he
  exact h.map DouaiRankTwo.unleft (by norm_num [Nonnegative,DouaiRankTwo.unleft,DouaiRankTwo.unright,east,middle,north]) (by norm_num [Nonnegative,DouaiRankTwo.unleft,DouaiRankTwo.unright,east,middle,north])
    (fun a ha => ⟨by
      change 0 ≤ a.1-a.2
      exact sub_nonneg.mpr (hm.2 a ha).le,
      (h.members_nonneg a ha).2⟩) unleft_det

theorem Chain.unright {xs : List Ray} (h : Chain middle xs north) :
    Chain east (xs.map unright) north := by
  have he : middle.1≤ middle.2 := by decide
  have hm := h.right_of_start he
  exact h.map DouaiRankTwo.unright (by norm_num [Nonnegative,DouaiRankTwo.unleft,DouaiRankTwo.unright,east,middle,north]) (by norm_num [Nonnegative,DouaiRankTwo.unleft,DouaiRankTwo.unright,east,middle,north])
    (fun a ha => ⟨(h.members_nonneg a ha).1,by
      change 0 ≤ a.2-a.1
      exact sub_nonneg.mpr (hm.2 a ha).le⟩) unright_det

/-- Recursive mediant subdivision tree for the standard cone. At each
node insert the mediant, then refine each child cone independently. -/
inductive MediantTree : Type
  | leaf : MediantTree
  | branch : MediantTree → MediantTree → MediantTree

def MediantTree.rays : MediantTree → List Ray
  | .leaf => []
  | .branch l r => l.rays.map left ++ middle :: r.rays.map right

theorem Chain.generated (xs : List Ray) (h : Chain east xs north) :
    ∃ t : MediantTree, t.rays=xs := by
  by_cases hn : xs=[]
  · exact ⟨MediantTree.leaf,hn.symm⟩
  · obtain ⟨l,r,hr⟩ := List.append_of_mem (contains_mediant h hn)
    subst xs
    obtain ⟨hl,hr'⟩ := Chain.split h
    obtain ⟨tl,htl⟩ := Chain.generated (l.map DouaiRankTwo.unleft) hl.unleft
    obtain ⟨tr,htr⟩ := Chain.generated (r.map DouaiRankTwo.unright) hr'.unright
    refine ⟨MediantTree.branch tl tr,?_⟩
    simp [MediantTree.rays,htl,htr,List.map_map,Function.comp_def,left_unleft,right_unright]
termination_by xs.length
decreasing_by
  all_goals
    simp
    have hlen := congrArg List.length hr
    simp at hlen
    omega

end DouaiRankTwo
end

-- Curvature.lean
section
namespace DouaiRankTwo

/-- Sum of internal cyclic-relation coefficients for a segment; adjacent
determinants are one, hence c=det(previous,next). -/
def curvature (u : Ray) (xs : List Ray) (v : Ray) : ℤ :=
  match xs with
  | [] => 0
  | w::ws => det u (ws.headD v) + curvature w ws v

theorem curvature_split (u v a : Ray) (l r : List Ray) :
    curvature u (l++a::r) v =
      curvature u l a + det (l.getLastD u) (r.headD v) + curvature a r v := by
  induction l generalizing u with
  | nil => simp [curvature,List.getLastD]
  | cons w ws ih =>
    cases ws with
    | nil =>
      simp [curvature]
      ring
    | cons w' ws =>
      change det u w' + curvature w ((w'::ws)++a::r) v =
        (det u w' + curvature w (w'::ws) a) + det ((w::w'::ws).getLastD u) (r.headD v) + curvature a r v
      rw [ih w]
      have hh : (w::w'::ws).getLastD u=(w'::ws).getLastD w := by rfl
      rw [hh]
      ring

theorem curvature_map (f : Ray → Ray) (hd : ∀ a b, det (f a) (f b)=det a b)
    (u v : Ray) (xs : List Ray) :
    curvature (f u) (xs.map f) (f v) = curvature u xs v := by
  induction xs generalizing u with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,curvature]
    have h : (ws.map f).headD (f v) = f (ws.headD v) := by cases ws <;> rfl
    rw [h,hd,ih]

theorem Chain.join {u v a : Ray} {l r : List Ray}
    (hl : Chain u l a) (hr : Chain a r v) : Chain u (l++a::r) v := by
  induction hl with
  | nil u a hu ha hd => exact Chain.cons _ _ _ _ hu hd hr
  | cons u w a ws hu hd ht ih => exact Chain.cons _ _ _ _ hu hd (ih hr)

theorem left_det (u v : Ray) : det (left u) (left v)=det u v := by
  unfold det left; ring

theorem right_det (u v : Ray) : det (right u) (right v)=det u v := by
  unfold det right; ring

theorem left_nn {a : Ray} (h : Nonnegative a) : Nonnegative (left a) :=
  ⟨add_nonneg h.1 h.2,h.2⟩

theorem right_nn {a : Ray} (h : Nonnegative a) : Nonnegative (right a) :=
  ⟨h.1,add_nonneg h.1 h.2⟩

theorem MediantTree.valid (t : MediantTree) : Chain east t.rays north := by
  induction t with
  | leaf => exact Chain.nil _ _ (by norm_num [Nonnegative,east]) (by norm_num [Nonnegative,north]) (by decide)
  | branch l r il ir =>
    have hl : Chain east (l.rays.map left) middle := il.map left
      (left_nn il.first_nonneg) (left_nn il.last_nonneg)
      (fun a ha => left_nn (il.members_nonneg a ha)) left_det
    have hr : Chain middle (r.rays.map right) north := ir.map right
      (right_nn ir.first_nonneg) (right_nn ir.last_nonneg)
      (fun a ha => right_nn (ir.members_nonneg a ha)) right_det
    exact hl.join hr

theorem Chain.first_det {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    det u (xs.headD v)=1 := by
  cases h <;> assumption

theorem Chain.last_det {u v : Ray} {xs : List Ray} (h : Chain u xs v) :
    det (xs.getLastD u) v=1 := by
  induction h with
  | nil u v hu hv hd => exact hd
  | cons u w v ws hu hd ht ih =>
    have hlast : (w::ws).getLastD u=ws.getLastD w := by cases ws <;> rfl
    rw [hlast]
    exact ih

theorem Chain.first_y {xs : List Ray} (h : Chain east xs north) :
    (xs.headD north).2=1 := by
  simpa [det,east] using h.first_det

theorem Chain.last_x {xs : List Ray} (h : Chain east xs north) :
    (xs.getLastD east).1=1 := by
  simpa [det,north] using h.last_det

/-- Endpoint shifts in coefficients when this chain subdivides a
determinant-one cone: how much c increases at its initial and final ray. -/
def firstShift (xs : List Ray) : ℤ := (xs.headD north).1
def lastShift (xs : List Ray) : ℤ := (xs.getLastD east).2

private theorem head_mapD (f : Ray→ Ray) (v : Ray) (xs : List Ray) :
    (xs.map f).headD (f v)=f (xs.headD v) := by cases xs <;> rfl

private theorem last_mapD (f : Ray→ Ray) (v : Ray) (xs : List Ray) :
    (xs.map f).getLastD (f v)=f (xs.getLastD v) := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    cases ws <;> simp_all

private theorem head_join (u v : Ray) (l r : List Ray) :
    (l++u::r).headD v=l.headD u := by cases l <;> rfl

private theorem last_join (u v : Ray) (l r : List Ray) :
    (l++u::r).getLastD v=r.getLastD u := by
  induction l with
  | nil => cases r <;> rfl
  | cons w ws ih => simp only [List.cons_append]; cases ws <;> cases r <;> simp_all

theorem MediantTree.curvature_identity (t : MediantTree) :
    firstShift t.rays + lastShift t.rays + curvature east t.rays north =
      3*(t.rays.length : ℤ) := by
  induction t with
  | leaf => norm_num [MediantTree.rays,firstShift,lastShift,curvature,east,north]
  | branch l r il ir =>
    simp only [MediantTree.rays,List.length_append,List.length_map,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [curvature_split]
    have hcl : curvature east (l.rays.map left) middle = curvature east l.rays north :=
      curvature_map left left_det east north _
    have hcr : curvature middle (r.rays.map right) north = curvature east r.rays north :=
      curvature_map right right_det east north _
    have hlx := l.valid.last_x
    have hly := l.valid.first_y
    have hrx := r.valid.last_x
    have hry := r.valid.first_y
    have hfs : firstShift (l.rays.map left ++ middle::r.rays.map right) = firstShift l.rays+1 := by
      unfold firstShift
      rw [head_join]
      change ((l.rays.map left).headD (left north)).1=_
      rw [head_mapD]
      change (l.rays.headD north).1+(l.rays.headD north).2=(l.rays.headD north).1+1
      rw [hly]
    have hls : lastShift (l.rays.map left ++ middle::r.rays.map right) = lastShift r.rays+1 := by
      unfold lastShift
      rw [last_join]
      change ((r.rays.map right).getLastD (right east)).2=_
      rw [last_mapD]
      change (r.rays.getLastD east).1+(r.rays.getLastD east).2=(r.rays.getLastD east).2+1
      rw [hrx,add_comm]
    have hd : det ((l.rays.map left).getLastD east) ((r.rays.map right).headD north)
        = lastShift l.rays+firstShift r.rays+1 := by
      change det ((l.rays.map left).getLastD (left east)) ((r.rays.map right).headD (right north)) = _
      rw [last_mapD,head_mapD]
      simp only [det,left,right,hlx,hry,firstShift,lastShift]
      ring
    rw [hfs,hls,hcl,hcr,hd]
    linarith

/-- Inserting an arbitrary smooth refinement into a smooth cone increases
the total complete-fan relation sum by three per inserted ray, including
the corrections to its two original endpoint coefficients. -/
theorem Chain.curvature_identity {xs : List Ray} (h : Chain east xs north) :
    firstShift xs + lastShift xs + curvature east xs north = 3*(xs.length : ℤ) := by
  obtain ⟨t,ht⟩ := h.generated xs
  rw [← ht]
  exact t.curvature_identity

end DouaiRankTwo
end

-- Resolve.lean
section
namespace DouaiRankTwo

/-- Primitive integral ray, represented by extendability to a determinant-one basis. -/
def Primitive (u : Ray) : Prop := ∃ z : Ray, det u z=1

theorem primitive_iff_gcd (u : Ray) : Primitive u ↔ Int.gcd u.1 u.2=1 := by
  constructor
  · rintro ⟨z,hz⟩
    have h1 : (Int.gcd u.1 u.2 : ℤ) ∣ u.1 := Int.gcd_dvd_left _ _
    have h2 : (Int.gcd u.1 u.2 : ℤ) ∣ u.2 := Int.gcd_dvd_right _ _
    have hh := dvd_sub (dvd_mul_of_dvd_left h1 z.2) (dvd_mul_of_dvd_left h2 z.1)
    change (Int.gcd u.1 u.2 : ℤ) ∣ det u z at hh
    rw [hz] at hh
    obtain ⟨k,hk⟩ := hh
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hk.symm with he|he <;> omega
  · intro h
    refine ⟨(-Int.gcdB u.1 u.2,Int.gcdA u.1 u.2),?_⟩
    have he := Int.gcd_eq_gcd_ab u.1 u.2
    rw [h] at he
    unfold det
    push_cast at he
    linarith

def negRay (u : Ray) : Ray := (-u.1,-u.2)
def addRay (u v : Ray) : Ray := (u.1+v.1,u.2+v.2)
def scaleRay (k : ℤ) (u : Ray) : Ray := (k*u.1,k*u.2)

theorem det_antisymm (u v : Ray) : det u v = -det v u := by unfold det; ring
theorem det_add_right (u v w : Ray) : det u (addRay v w) = det u v+det u w := by
  unfold det addRay; ring
theorem det_add_left (u v w : Ray) : det (addRay u v) w = det u w+det v w := by
  unfold det addRay; ring
theorem det_scale_left (u v : Ray) (k : ℤ) : det (scaleRay k u) v=k*det u v := by
  unfold det scaleRay; ring
theorem det_scale_right (u v : Ray) (k : ℤ) : det u (scaleRay k v)=k*det u v := by
  unfold det scaleRay; ring
theorem det_self (u : Ray) : det u u=0 := by unfold det; ring

theorem primitive_left {u v : Ray} (hd : det u v=1) : Primitive u := ⟨v,hd⟩
theorem primitive_right {u v : Ray} (hd : det u v=1) : Primitive v := by
  refine ⟨negRay u,?_⟩
  unfold det negRay at *
  linarith [show v.1*(-u.2)-v.2*(-u.1)=u.1*v.2-u.2*v.1 by ring]

/-- A rank-two basis's determinant coordinates reconstruct any integral vector. -/
theorem basis_coordinates {u v : Ray} (hd : det u v=1) (w : Ray) :
    addRay (scaleRay (det w v) u) (scaleRay (det u w) v)=w := by
  apply Prod.ext
  · change det w v*u.1+det u w*v.1=w.1
    rw [show det w v*u.1+det u w*v.1=w.1*det u v by unfold det; ring,hd,mul_one]
  · change det w v*u.2+det u w*v.2=w.2
    rw [show det w v*u.2+det u w*v.2=w.2*det u v by unfold det; ring,hd,mul_one]

/-- For a genuine nonunimodular cone choose a primitive internal ray by
reducing the second determinant modulo the cone determinant. The first
determinant is one; both new cone determinants are strictly smaller. -/
theorem split_singular {u v : Ray} (hu : Primitive u) (hv : Primitive v)
    (hD : 1< det u v) :
    ∃ w : Ray, Primitive w ∧ det u w=1 ∧ 0< det w v ∧ det w v< det u v := by
  obtain ⟨x,hx⟩ := hu
  let D := det u v
  let b := det x v
  let k := -(b / D)
  let w := addRay x (scaleRay k u)
  have h1 : det u w=1 := by
    simp [w,det_add_right,det_scale_right,det_self,hx]
  have hmod : det w v = b % D := by
    rw [show det w v = b+k*D by simp [w,det_add_left,det_scale_left,b,D]]
    dsimp [k]
    have hl := Int.emod_add_mul_ediv b D
    nlinarith
  have hDp : 0< D := by dsimp [D]; omega
  have hr0 : 0≤ det w v := by rw [hmod]; exact Int.emod_nonneg _ (ne_of_gt hDp)
  have hrD : det w v< D := by rw [hmod]; exact Int.emod_lt_of_pos _ hDp
  have hp : 0< det w v := by
    by_contra! hn
    have hz : det v w=0 := by rw [det_antisymm]; omega
    obtain ⟨z,hzv⟩ := hv
    have he := basis_coordinates hzv w
    rw [hz] at he
    have hw : scaleRay (det w z) v=w := by
      simpa [scaleRay,addRay] using he
    have hprod : det w z*D=1 := by rw [← det_scale_right,hw,h1]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with hh|hh <;> omega
  exact ⟨w,primitive_right h1,h1,hp,hrD⟩

/-- Smooth path from initial to final ray with no coordinate restrictions. -/
inductive SmoothPath : Ray → List Ray → Ray → Prop
  | nil (u v : Ray) : det u v=1 → SmoothPath u [] v
  | cons (u w v : Ray) (xs : List Ray) :
      det u w=1 → SmoothPath w xs v → SmoothPath u (w::xs) v

theorem det_plucker (u w z v : Ray) :
    det u z*det w v=det u w*det z v+det u v*det w z := by
  unfold det
  ring

/-- Any positively oriented two-ray cone with primitive integral endpoints
has a finite smooth subdivision; every inserted ray is strictly in the
original cone, verified by both boundary determinants. -/
theorem resolve_cone (u v : Ray) (hu : Primitive u) (hv : Primitive v)
    (hD : 0< det u v) : ∃ xs : List Ray, SmoothPath u xs v ∧
      ∀ z∈ xs, 0< det u z ∧ 0< det z v := by
  by_cases h₁ : det u v=1
  · exact ⟨[],SmoothPath.nil _ _ h₁,by simp⟩
  · obtain ⟨w,hw,hdw,hwd,hsmall⟩ := split_singular hu hv (by omega)
    obtain ⟨xs,hs,hmem⟩ := resolve_cone w v hw hv hwd
    refine ⟨w::xs,SmoothPath.cons _ _ _ _ hdw hs,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with he|he
    · subst z; omega
    · obtain ⟨hl,hr⟩ := hmem z he
      have hpos : 0 < det u z * det w v := by
        rw [det_plucker]
        have hp1 := mul_pos (show 0< det u w by omega) hr
        have hp2 := mul_pos hD hl
        omega
      exact ⟨pos_of_mul_pos_left hpos hwd.le,hr⟩
termination_by (det u v).toNat
decreasing_by omega

end DouaiRankTwo
end

-- Basis.lean
section
namespace DouaiRankTwo

def coordinates (u v z : Ray) : Ray := (det z v,det u z)

theorem coordinates_det (u v z w : Ray) :
    det (coordinates u v z) (coordinates u v w) = det u v*det z w := by
  simp [det,coordinates]; ring

theorem coordinates_east {u v : Ray} (h : det u v=1) : coordinates u v u=east := by
  simp [coordinates,det_self,h,east]

theorem coordinates_north {u v : Ray} (h : det u v=1) : coordinates u v v=north := by
  simp [coordinates,det_self,h,north]

/-- Every raw smooth path within a determinant-one cone maps to a standard
quadrant chain. -/
theorem SmoothPath.to_chain {u v : Ray} {xs : List Ray} (h : SmoothPath u xs v)
    (f : Ray→ Ray) (h0 : Nonnegative (f u)) (h1 : Nonnegative (f v))
    (hm : ∀ x∈ xs, Nonnegative (f x)) (hd : ∀ a b, det (f a) (f b)=det a b) :
    Chain (f u) (xs.map f) (f v) := by
  induction h with
  | nil u v he => exact Chain.nil _ _ h0 h1 ((hd u v).trans he)
  | cons u w v ws he ht ih =>
    exact Chain.cons _ _ _ _ h0 ((hd u w).trans he)
      (ih (hm _ (by simp)) h1 (fun a ha => hm a (by simp [ha])))

/-- Coordinate-invariant local relation formula for refinements of any
determinant-one cone. The corrections at initial and terminal rays are
det(next,v) and det(u,prev) respectively. -/
theorem smooth_cone_curvature {u v : Ray} {xs : List Ray}
    (hd : det u v=1) (h : SmoothPath u xs v)
    (hm : ∀ x∈ xs, 0< det u x ∧ 0< det x v) :
    det (xs.headD v) v + det u (xs.getLastD u) + curvature u xs v =
      3*(xs.length : ℤ) := by
  let f := coordinates u v
  have hd' : ∀ a b, det (f a) (f b)=det a b := by
    intro a b; rw [coordinates_det,hd,one_mul]
  have h0 : f u=east := coordinates_east hd
  have h1 : f v=north := coordinates_north hd
  have hh := h.to_chain f
    (by rw [h0]; norm_num [Nonnegative,east])
    (by rw [h1]; norm_num [Nonnegative,north])
    (fun x hx => ⟨(hm x hx).2.le,(hm x hx).1.le⟩) hd'
  rw [h0,h1] at hh
  have he := hh.curvature_identity
  have hfirst : firstShift (xs.map f)=det (xs.headD v) v := by
    have e : (xs.map f).headD (f v)=f (xs.headD v) := by cases xs <;> rfl
    simpa only [h1,firstShift,coordinates,f] using congrArg Prod.fst e
  have hlast : lastShift (xs.map f)=det u (xs.getLastD u) := by
    have helper : ∀ ys : List Ray, (ys.map f).getLastD (f u)=f (ys.getLastD u) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons w ws ih => cases ws <;> simp_all
    have e := helper xs
    simpa only [h0,lastShift,coordinates,f] using congrArg Prod.snd e
  have hc := curvature_map f hd' u v xs
  rw [h0,h1] at hc
  rw [hfirst,hlast,hc,List.length_map] at he
  exact he

/-- Endpoint insertion effect on relation coefficient. -/
theorem initial_correction {a u v w : Ray}
    (hau : det a u=1) (huv : det u v=1) (huw : det u w=1) :
    det a w = det a v+det w v := by
  have h := det_plucker a u w v
  rw [huv,hau,huw,one_mul,mul_one] at h
  omega

theorem terminal_correction {u v b w : Ray}
    (huv : det u v=1) (hvb : det v b=1) (hwv : det w v=1) :
    det w b = det u b + det u w := by
  have h := det_plucker u w v b
  rw [huv,hvb,hwv,one_mul,mul_one] at h
  omega

end DouaiRankTwo
end

-- Cycle.lean
section
namespace DouaiRankTwo

/-- The c-coefficient sum over cyclically ordered rays, where each adjacent
determinant is one. c at a ray is the determinant of its two neighbors. -/
def cycleCurvature : List Ray → ℤ
  | [] => 0
  | a::xs => det (xs.getLastD a) (xs.headD a)+curvature a xs a

def defect (xs : List Ray) : ℤ := cycleCurvature xs-3*(xs.length:ℤ)

theorem SmoothPath.first_det {u v : Ray} {xs : List Ray} (h : SmoothPath u xs v) :
    det u (xs.headD v)=1 := by cases h <;> assumption

theorem SmoothPath.last_det {u v : Ray} {xs : List Ray} (h : SmoothPath u xs v) :
    det (xs.getLastD u) v=1 := by
  induction h with
  | nil u v h => exact h
  | cons u w v ws _ ht ih =>
    have he : (w::ws).getLastD u=ws.getLastD w := by cases ws <;> rfl
    rw [he]; exact ih

private theorem head_join_cycle (a b : Ray) (l r : List Ray) :
    (l++a::r).headD b = l.headD a := by cases l <;> rfl

private theorem last_join_cycle (a b : Ray) (l r : List Ray) :
    (l++a::r).getLastD b = r.getLastD a := by
  induction l with
  | nil => cases r <;> rfl
  | cons w ws ih => simp only [List.cons_append]; cases ws <;> cases r <;> simp_all

/-- Subdividing the first edge of a smooth cyclic path by any legitimate
smooth chain preserves the defect. No induction over individual inserted
rays is needed: the interval identity already accounts for all. -/
theorem refine_first_edge (u v : Ray) (rs xs : List Ray)
    (huv : det u v=1) (hrest : SmoothPath v rs u)
    (hnew : SmoothPath u xs v)
    (hm : ∀ x∈ xs, 0< det u x ∧ 0< det x v) :
    defect (u::(xs++v::rs))=defect (u::v::rs) := by
  have hprev := hrest.last_det
  have hnext := hrest.first_det
  have hnew₁ := hnew.first_det
  have hnew₂ := hnew.last_det
  have hc := smooth_cone_curvature huv hnew hm
  have hi := initial_correction hprev huv hnew₁
  have ht := terminal_correction huv hnext hnew₂
  simp only [defect,cycleCurvature,curvature_split,last_join_cycle,head_join_cycle, List.length_cons,
    List.length_append,Nat.cast_add,Nat.cast_one]
  have he : (v::rs).getLastD u=rs.getLastD v := by cases rs <;> rfl
  rw [he]
  simp only [List.headD_cons,curvature]
  linarith

theorem rotate_cycle (u : Ray) (xs : List Ray) :
    defect (u::xs)=defect (xs++[u]) := by
  cases xs with
  | nil => rfl
  | cons v rs =>
    have hc := curvature_split v v u rs []
    simp only [List.headD_nil,curvature,add_zero] at hc
    have he : (v::rs).getLastD u=rs.getLastD v := by cases rs <;> rfl
    have hh : (rs++[u]).headD v=rs.headD u := by cases rs <;> rfl
    have hm : (rs++[u]).getLastD v=u := by
      simp
    simp only [defect,List.cons_append,List.length_append,List.length_cons,List.length_nil,
      Nat.cast_add,Nat.cast_one,cycleCurvature,List.headD_cons,curvature,he,hh,hm]
    rw [hc]
    ring

/-- The relation is generated by rotations and by actual smooth cone
refinements, in either direction. The next theorem certifies that every
cycle connected to the square fan by these moves has the required sum.
The geometric proof that every complete smooth fan is in this class
is a separate remaining obligation. -/
inductive RefinementClass : List Ray → List Ray → Prop
  | refl (l : List Ray) : RefinementClass l l
  | trans {l m n : List Ray} : RefinementClass l m → RefinementClass m n → RefinementClass l n
  | symm {l m : List Ray} : RefinementClass l m → RefinementClass m l
  | rotate (u : Ray) (xs : List Ray) : RefinementClass (u::xs) (xs++[u])
  | refine (u v : Ray) (rs xs : List Ray) :
      det u v=1 → SmoothPath v rs u → SmoothPath u xs v →
      (∀ x∈ xs, 0< det u x ∧ 0< det x v) →
      RefinementClass (u::v::rs) (u::(xs++v::rs))

theorem RefinementClass.defect_eq {l m : List Ray} (h : RefinementClass l m) :
    defect l=defect m := by
  induction h with
  | refl => rfl
  | trans _ _ h1 h2 => exact h1.trans h2
  | symm _ h1 => exact h1.symm
  | rotate u xs => exact rotate_cycle u xs
  | refine u v rs xs huv hrs hxs hm => exact (refine_first_edge u v rs xs huv hrs hxs hm).symm

def squareFan : List Ray := [east,north,(-1,0),(0,-1)]

theorem square_defect : defect squareFan = -12 := by decide

theorem rank_two_identity_of_refinement {xs : List Ray} (h : RefinementClass xs squareFan) :
    cycleCurvature xs = 3*(xs.length : ℤ)-12 := by
  have he := h.defect_eq
  rw [square_defect] at he
  unfold defect at he
  linarith

end DouaiRankTwo
end

-- Common.lean
section
namespace DouaiRankTwo
open RefinementClass

theorem SmoothPath.join {u v a : Ray} {l r : List Ray}
    (hl : SmoothPath u l a) (hr : SmoothPath a r v) : SmoothPath u (l++a::r) v := by
  induction hl with
  | nil u a hd => exact SmoothPath.cons _ _ _ _ hd hr
  | cons u w a ws hd ht ih => exact SmoothPath.cons _ _ _ _ hd (ih hr)

theorem RefinementClass.rotate_prefix (l r : List Ray) : RefinementClass (l++r) (r++l) := by
  induction l generalizing r with
  | nil => simpa using RefinementClass.refl r
  | cons a l ih =>
    refine (RefinementClass.rotate a (l++r)).trans ?_
    simpa only [List.append_assoc,List.singleton_append] using ih (r++[a])

theorem RefinementClass.refine_at (l r xs : List Ray) (u v : Ray)
    (hd : det u v=1) (hrest : SmoothPath v (r++l) u)
    (hnew : SmoothPath u xs v)
    (hm : ∀ x∈ xs, 0< det u x ∧ 0< det x v) :
    RefinementClass (l++u::v::r) (l++u::xs++v::r) := by
  have h1 := RefinementClass.rotate_prefix l (u::v::r)
  have h2 := RefinementClass.refine u v (r++l) xs hd hrest hnew hm
  have h3 := (RefinementClass.rotate_prefix l (u::xs++v::r)).symm
  exact h1.trans (h2.trans (by simpa only [List.append_assoc,List.cons_append] using h3))

/-- Simultaneous refinements of an open chain, one legitimate fine chain
for each coarse edge. This inductive relation records exact list equality,
not an assumption that the curvature invariant holds. -/
inductive RefinedPath : Ray → List Ray → List Ray → Ray → Prop
  | nil (u v : Ray) (xs : List Ray) :
      det u v=1 → SmoothPath u xs v →
      (∀ x∈ xs, 0< det u x ∧ 0< det x v) →
      RefinedPath u [] xs v
  | cons (u w v : Ray) (l r xs : List Ray) :
      det u w=1 → SmoothPath u xs w →
      (∀ x∈ xs, 0< det u x ∧ 0< det x w) →
      RefinedPath w l r v →
      RefinedPath u (w::l) (xs++w::r) v

theorem RefinedPath.coarse_path {u v : Ray} {l r : List Ray} (h : RefinedPath u l r v) :
    SmoothPath u l v := by
  induction h with
  | nil u v xs hd _ _ => exact SmoothPath.nil _ _ hd
  | cons u w v l r xs hd _ _ _ ih => exact SmoothPath.cons _ _ _ _ hd ih

theorem RefinedPath.fine_path {u v : Ray} {l r : List Ray} (h : RefinedPath u l r v) :
    SmoothPath u r v := by
  induction h with
  | nil u v xs hd hs hm => exact hs
  | cons u w v l r xs hd hs hm ht ih => exact hs.join ih

private theorem RefinedPath.refine_open {u v : Ray} {l r : List Ray}
    (h : RefinedPath u l r v) (tail : List Ray)
    (hrest : SmoothPath v tail u) :
    RefinementClass (u::l++v::tail) (u::r++v::tail) := by
  induction h generalizing tail with
  | nil u v xs hd hs hm =>
    exact RefinementClass.refine u v tail xs hd hrest hs hm
  | cons u w v l r xs hd hs hm ht ih =>
    have hcw : SmoothPath w (l++v::tail) u := ht.coarse_path.join hrest
    have ha := RefinementClass.refine u w (l++v::tail) xs hd hcw hs hm
    have hrest' : SmoothPath v (tail++u::xs) w := hrest.join hs
    have hb := ih (tail++u::xs) hrest'
    have hrl := RefinementClass.rotate_prefix (u::xs) (w::l++v::tail)
    have hrr := (RefinementClass.rotate_prefix (u::xs) (w::r++v::tail)).symm
    have he : RefinementClass (u::xs++w::l++v::tail) (u::xs++w::r++v::tail) := by
      have hrla : RefinementClass (u::xs++w::l++v::tail) (w::l++v::(tail++u::xs)) := by
        simpa only [List.cons_append,List.append_assoc] using hrl
      have hrra : RefinementClass (w::r++v::(tail++u::xs)) (u::xs++w::r++v::tail) := by
        simpa only [List.cons_append,List.append_assoc] using hrr
      exact hrla.trans (hb.trans hrra)
    exact ha.trans (by simpa only [List.append_assoc,List.cons_append] using he)

/-- Cyclic refinement of an anchored complete sequence. The final edge
closing the fan is refined as well, but separately to avoid duplicating
the anchor. -/
theorem refine_closed {u v : Ray} {l r ls : List Ray}
    (hp : RefinedPath u l r v)
    (hvu : det v u=1)
    (hf : SmoothPath v ls u)
    (hm : ∀ x∈ ls, 0< det v x ∧ 0< det x u) :
    RefinementClass (u::l++[v]) (u::r++v::ls) := by
  have h1 := hp.refine_open [] (SmoothPath.nil v u hvu)
  have h2 := RefinementClass.rotate_prefix (u::r) [v]
  have h3 := RefinementClass.refine v u r ls hvu hp.fine_path hf hm
  have h4 := (RefinementClass.rotate_prefix (u::r) (v::ls)).symm
  exact h1.trans (by
    simpa only [List.append_nil,List.cons_append,List.append_assoc,List.singleton_append] using
      h2.trans (h3.trans (by simpa only [List.append_assoc,List.cons_append] using h4)))

/-- If an actual smooth cycle and the square fan have a common smooth
edge-by-edge refinement, their relation sums differ only by the ray
counts. This is the algebraic endpoint of the common refinement argument. -/
theorem rank_two_identity_of_common {xs common : List Ray}
    (h : RefinementClass xs common) (h' : RefinementClass squareFan common) :
    cycleCurvature xs = 3*(xs.length : ℤ)-12 :=
  rank_two_identity_of_refinement (h.trans h'.symm)

end DouaiRankTwo
end

-- Angle.lean
section
namespace DouaiRankTwo

def rotateQ (q : Fin 4) (a b : ℤ) : Ray :=
  match q.val with
  | 0 => (a,b)
  | 1 => (-b,a)
  | 2 => (-a,-b)
  | _ => (b,-a)

/-- Every nonzero integral ray has a unique half-open quadrant and positive
first/nonnegative second local coordinate. -/
structure Phase where
  q : Fin 4
  a : ℤ
  b : ℤ
  apos : 0< a
  bnonneg : 0≤ b

def Phase.ray (p : Phase) : Ray := rotateQ p.q p.a p.b

noncomputable def Phase.frac (p : Phase) : ℝ := (p.b:ℝ)/((p.a:ℝ)+(p.b:ℝ))

noncomputable def Phase.key (p : Phase) : ℝ := p.q.val+p.frac

theorem Phase.frac_bounds (p : Phase) : 0≤ p.frac ∧ p.frac<1 := by
  have ha : (0:ℝ)< p.a := by exact_mod_cast p.apos
  have hb : (0:ℝ)≤ p.b := by exact_mod_cast p.bnonneg
  have hden : 0<(p.a:ℝ)+(p.b:ℝ) := by linarith
  exact ⟨div_nonneg hb hden.le,(div_lt_iff₀ hden).2 (by linarith)⟩

theorem Phase.key_bounds (p : Phase) : 0≤ p.key ∧ p.key<4 := by
  have hq : (p.q.val:ℝ)≤3 := by exact_mod_cast (show p.q.val≤3 by omega)
  have hz : (0:ℝ)≤ p.q.val := Nat.cast_nonneg _
  have h := p.frac_bounds
  unfold Phase.key
  constructor <;> linarith

/-- Positive oriented angle less than a half-turn, in perimeter coordinates
of the rational diamond, with wrap-around at 4. -/
def Arc (s t : ℝ) : Prop := (s< t ∧ t< s+2) ∨ t+2< s

theorem phase_det_sign (p r : Phase) :
    0< det p.ray r.ray ↔ Arc p.key r.key := by
  rcases p with ⟨i,a,b,ha,hb⟩
  rcases r with ⟨j,c,d,hc,hd⟩
  let s : ℝ := (b:ℝ)/((a:ℝ)+(b:ℝ))
  let t : ℝ := (d:ℝ)/((c:ℝ)+(d:ℝ))
  have har : (0:ℝ)< a := by exact_mod_cast ha
  have hbr : (0:ℝ)≤ b := by exact_mod_cast hb
  have hcr : (0:ℝ)< c := by exact_mod_cast hc
  have hdr : (0:ℝ)≤ d := by exact_mod_cast hd
  have hden1 : 0<(a:ℝ)+(b:ℝ) := by linarith
  have hden2 : 0<(c:ℝ)+(d:ℝ) := by linarith
  have hs0 : 0≤ s := div_nonneg hbr hden1.le
  have hs1 : s<1 := (div_lt_iff₀ hden1).2 (by linarith)
  have ht0 : 0≤ t := div_nonneg hdr hden2.le
  have ht1 : t<1 := (div_lt_iff₀ hden2).2 (by linarith)
  have hst : 0< a*d-b*c ↔ s< t := by
    change (0:ℤ)< a*d-b*c ↔ (b:ℝ)/((a:ℝ)+(b:ℝ)) < (d:ℝ)/((c:ℝ)+(d:ℝ))
    rw [div_lt_div_iff₀ hden1 hden2]
    constructor
    · intro h
      have h' : (0:ℝ)<(a:ℝ)*d-(b:ℝ)*c := by exact_mod_cast h
      linarith
    · intro h
      have h' : (0:ℝ)<(a:ℝ)*d-(b:ℝ)*c := by linarith
      exact_mod_cast h'
  have hts : 0< b*c-a*d ↔ t< s := by
    change (0:ℤ)< b*c-a*d ↔ (d:ℝ)/((c:ℝ)+(d:ℝ)) < (b:ℝ)/((a:ℝ)+(b:ℝ))
    rw [div_lt_div_iff₀ hden2 hden1]
    constructor
    · intro h
      have h' : (0:ℝ)<(b:ℝ)*c-(a:ℝ)*d := by exact_mod_cast h
      linarith
    · intro h
      have h' : (0:ℝ)<(b:ℝ)*c-(a:ℝ)*d := by linarith
      exact_mod_cast h'
  have hp : 0< a*c+b*d := add_pos_of_pos_of_nonneg (mul_pos ha hc) (mul_nonneg hb hd)
  fin_cases i <;> fin_cases j <;>
    norm_num [Phase.ray,Phase.key,Phase.frac,rotateQ,det,Arc] <;>
    change _ ↔ (_ ∨ _) <;>
    rw [show ((b:ℝ)/((a:ℝ)+(b:ℝ)))=s by rfl,show ((d:ℝ)/((c:ℝ)+(d:ℝ)))=t by rfl]
  all_goals
    constructor <;> intro h <;>
    first
    | have hh := hst.mp (by linarith : 0< a*d-b*c)
      left; constructor <;> linarith
    | have hh := hts.mp (by linarith : 0< b*c-a*d)
      right; linarith
    | have hh := hts.mp (by linarith : 0< b*c-a*d)
      left; constructor <;> linarith
    | left; constructor <;> linarith
    | right; linarith
    | have hh : s< t := by rcases h with h|h <;> linarith
      have hh' := hst.mpr hh
      linarith
    | have hh : t< s := by rcases h with h|h <;> linarith
      have hh' := hts.mpr hh
      linarith
    | linarith
    | rcases h with h|h <;> exfalso <;> linarith

end DouaiRankTwo
end

-- Phase.lean
section
namespace DouaiRankTwo

def phaseOf (u : Ray) (hu : u≠(0,0)) : Phase := by
  by_cases h0 : 0< u.1 ∧ 0≤ u.2
  · exact ⟨0,u.1,u.2,h0.1,h0.2⟩
  by_cases h1 : u.1≤0 ∧ 0< u.2
  · exact ⟨1,u.2,-u.1,h1.2,by omega⟩
  by_cases h2 : u.1<0 ∧ u.2≤0
  · exact ⟨2,-u.1,-u.2,by omega,by omega⟩
  have hn : ¬(u.1=0 ∧ u.2=0) := fun h=>hu (Prod.ext h.1 h.2)
  have hh : 0≤ u.1 ∧ u.2<0 := by omega
  exact ⟨3,-u.2,u.1,by omega,hh.1⟩

theorem phaseOf_ray (u : Ray) (hu : u≠(0,0)) :
    (phaseOf u hu).ray=u := by
  unfold phaseOf
  split <;> try split <;> try split
  all_goals apply Prod.ext <;> norm_num [Phase.ray,rotateQ]

noncomputable def angleKey (u : Ray) : ℝ :=
  if h:u=(0,0) then 0 else (phaseOf u h).key

theorem primitive_ne_zero {u : Ray} (hu : Primitive u) : u≠(0,0) := by
  obtain ⟨v,hv⟩ := hu
  intro h
  simp [h,det] at hv

theorem angle_bounds {u : Ray} (hu : u≠(0,0)) :
    0≤ angleKey u ∧ angleKey u<4 := by
  rw [angleKey,dif_neg hu]
  exact (phaseOf u hu).key_bounds

theorem angle_det {u v : Ray} (hu : u≠(0,0)) (hv : v≠(0,0)) :
    0< det u v ↔ Arc (angleKey u) (angleKey v) := by
  rw [angleKey,dif_neg hu,angleKey,dif_neg hv,← phase_det_sign,phaseOf_ray,phaseOf_ray]

private theorem phase_key_q_eq {p r : Phase} (hk : p.key=r.key) : p.q=r.q := by
  have hp := p.frac_bounds
  have hr := r.frac_bounds
  unfold Phase.key at hk
  apply Fin.ext
  by_contra he
  rcases lt_or_gt_of_ne he with h|h
  · have h' : (p.q.val:ℝ)+1≤ r.q.val := by exact_mod_cast (show p.q.val+1≤ r.q.val by omega)
    linarith
  · have h' : (r.q.val:ℝ)+1≤ p.q.val := by exact_mod_cast (show r.q.val+1≤ p.q.val by omega)
    linarith

private theorem phase_positive_multiple {p r : Phase} (hq : p.q=r.q)
    (h : det p.ray r.ray=0) (hp : Primitive p.ray) (hr : Primitive r.ray) : p.ray=r.ray := by
  obtain ⟨z,hz⟩ := hp
  have hcoord := basis_coordinates hz r.ray
  rw [h] at hcoord
  have he : scaleRay (det r.ray z) p.ray=r.ray := by
    simpa [scaleRay,addRay] using hcoord
  obtain ⟨w,hw⟩ := hr
  have hh : det r.ray z * det p.ray w=1 := by rw [← det_scale_left,he,hw]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hh with hk|hk
  · rw [hk.1] at he
    simpa [scaleRay] using he
  · rw [hk.1] at he
    rcases p with ⟨i,a,b,ha,hb⟩
    rcases r with ⟨j,c,d,hc,hd⟩
    change i=j at hq
    subst j
    fin_cases i <;>
      have h1 := congrArg Prod.fst he <;> have h2 := congrArg Prod.snd he <;>
      norm_num [scaleRay,Phase.ray,rotateQ] at h1 h2 <;> omega

theorem angleKey_injective {u v : Ray} (hu : Primitive u) (hv : Primitive v)
    (h : angleKey u=angleKey v) : u=v := by
  have hu0 := primitive_ne_zero hu
  have hv0 := primitive_ne_zero hv
  let p := phaseOf u hu0
  let r := phaseOf v hv0
  have hpk : p.key=r.key := by simpa [angleKey,hu0,hv0,p,r] using h
  have hn : ¬0< det u v := by
    rw [angle_det hu0 hv0,h]
    simp [Arc]
  have hn' : ¬0< det v u := by
    rw [angle_det hv0 hu0,← h]
    simp [Arc]
  have hd : det u v=0 := by
    rw [det_antisymm v u] at hn'
    omega
  have hpr : p.ray=u := phaseOf_ray u hu0
  have hrr : r.ray=v := phaseOf_ray v hv0
  exact (hpr.symm.trans (phase_positive_multiple (phase_key_q_eq hpk) (by rw [hpr,hrr,hd])
      (by rw [hpr];exact hu) (by rw [hrr];exact hv))).trans hrr

/-- Unwrapped forward key gap. 4 rather than 0 at coincidence ensures
an actual sector always has strictly positive width. -/
noncomputable def gap (s t : ℝ) : ℝ := if s< t then t-s else t+4-s

theorem arc_iff_gap {s t : ℝ} (_hs0 : 0≤ s) (hs4 : s<4) (ht0 : 0≤ t) (_ht4 : t<4) :
    Arc s t ↔ 0< gap s t ∧ gap s t<2 := by
  unfold Arc gap
  by_cases h : s< t
  · rw [if_pos h]
    constructor
    · rintro (⟨h1,h2⟩|h2) <;> constructor <;> linarith
    · rintro ⟨h1,h2⟩; left; constructor <;> linarith
  · rw [if_neg h]
    constructor
    · rintro (⟨h1,h2⟩|h2) <;> constructor <;> linarith
    · rintro ⟨h1,h2⟩; right; linarith

end DouaiRankTwo
end

-- Sectors.lean
section
namespace DouaiRankTwo

/-- A useful lifted-interval formulation independent of the wrap position.
The lifted values are the representatives in [base,base+4]. -/
def IsLift (u : Ray) (v : ℝ) : Prop := v=angleKey u ∨ v=angleKey u+4

theorem arc_of_lift_gap {u v : Ray} {s t : ℝ}
    (hu : Primitive u) (hv : Primitive v)
    (hs : IsLift u s) (ht : IsLift v t)
    (hst : s< t) (hspan : t-s<2) : 0< det u v := by
  rw [angle_det (primitive_ne_zero hu) (primitive_ne_zero hv)]
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hv' := angle_bounds (primitive_ne_zero hv)
  unfold Arc
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    first | left; constructor <;> linarith | right; linarith

theorem lift_gap_of_arc {u v : Ray} {s t : ℝ}
    (hu : Primitive u) (hv : Primitive v)
    (hs : IsLift u s) (ht : IsLift v t)
    (hst : s< t) (hspan : t-s≤4) (hdet : 0< det u v) :
    t-s<2 := by
  have h := (angle_det (primitive_ne_zero hu) (primitive_ne_zero hv)).mp hdet
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hv' := angle_bounds (primitive_ne_zero hv)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;> rcases h with h|h <;> linarith

/-- Any internal primitive ray of a genuine positively oriented wedge
lies in its corresponding unwrapped lifted angle interval. -/
theorem exists_inner_lift {u v w : Ray} {s t : ℝ}
    (hu : Primitive u) (hv : Primitive v) (hw : Primitive w)
    (hs : IsLift u s) (ht : IsLift v t)
    (hst : s< t) (hspan : t-s<2)
    (huw : 0< det u w) (hwv : 0< det w v) :
    ∃ z : ℝ, IsLift w z ∧ s< z ∧ z< t := by
  have ha := (angle_det (primitive_ne_zero hu) (primitive_ne_zero hw)).mp huw
  have hb := (angle_det (primitive_ne_zero hw) (primitive_ne_zero hv)).mp hwv
  have hv' := angle_bounds (primitive_ne_zero hv)
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hw' := angle_bounds (primitive_ne_zero hw)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    first
    | exact ⟨angleKey w,Or.inl rfl,by linarith,by linarith⟩
    | exact ⟨angleKey w+4,Or.inr rfl,by linarith,by linarith⟩

theorem isLift_injective {u v : Ray} {s : ℝ}
    (hu : Primitive u) (hv : Primitive v)
    (hs : IsLift u s) (ht : IsLift v s) : u=v := by
  apply angleKey_injective hu hv
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hv' := angle_bounds (primitive_ne_zero hv)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;> linarith

/-- For intervals shorter than a half-turn, a positive determinant
fixes the order among lifted keys. -/
theorem lift_order_of_det {u v : Ray} {s t : ℝ}
    (hu : Primitive u) (hv : Primitive v)
    (hs : IsLift u s) (ht : IsLift v t)
    (hlo : -2< t-s) (hhi : t-s<2)
    (hdet : 0< det u v) : s< t := by
  have h := (angle_det (primitive_ne_zero hu) (primitive_ne_zero hv)).mp hdet
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hv' := angle_bounds (primitive_ne_zero hv)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    rcases h with h|h <;> linarith

end DouaiRankTwo
end

-- LiftPath.lean
section
namespace DouaiRankTwo

structure LiftedRay where
  ray : Ray
  theta : ℝ
  primitive : Primitive ray
  isLift : IsLift ray theta

/-- A positively oriented, strictly ordered smooth path in an unwrapped
angular interval. The repeated end ray of a complete fan is lifted one
full turn above its start. -/
inductive OrderedPath : LiftedRay → List LiftedRay → LiftedRay → Prop
  | nil (u v : LiftedRay) :
      det u.ray v.ray=1 → u.theta< v.theta → OrderedPath u [] v
  | cons (u w v : LiftedRay) (ws : List LiftedRay) :
      det u.ray w.ray=1 → u.theta< w.theta → OrderedPath w ws v →
      OrderedPath u (w::ws) v

theorem OrderedPath.end_order {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) : u.theta< v.theta := by
  induction h with
  | nil _ _ _ ht => exact ht
  | cons _ _ _ _ _ ht _ ih => linarith

theorem OrderedPath.inside {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) : ∀ x∈ xs, u.theta< x.theta ∧ x.theta< v.theta := by
  induction h with
  | nil _ _ _ _ => simp
  | cons u w v ws _ hd hp ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      exact ⟨hd,hp.end_order⟩
    · have hh := ih x hx
      exact ⟨by linarith,hh.2⟩

theorem OrderedPath.smooth {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) : SmoothPath u.ray (xs.map LiftedRay.ray) v.ray := by
  induction h with
  | nil _ _ hd _ => exact SmoothPath.nil _ _ hd
  | cons _ _ _ _ hd _ _ ih => exact SmoothPath.cons _ _ _ _ hd ih

theorem OrderedPath.join {u v a : LiftedRay} {l r : List LiftedRay}
    (hl : OrderedPath u l a) (hr : OrderedPath a r v) :
    OrderedPath u (l++a::r) v := by
  induction hl with
  | nil _ _ hd ht => exact OrderedPath.cons _ _ _ _ hd ht hr
  | cons _ _ _ _ hd ht _ ih => exact OrderedPath.cons _ _ _ _ hd ht (ih hr)

theorem OrderedPath.split {u v a : LiftedRay} {l r : List LiftedRay}
    (h : OrderedPath u (l++a::r) v) : OrderedPath u l a ∧ OrderedPath a r v := by
  induction l generalizing u with
  | nil =>
    cases h with
    | cons _ _ _ _ hd ht hr => exact ⟨OrderedPath.nil _ _ hd ht,hr⟩
  | cons w l ih =>
    cases h with
    | cons _ _ _ _ hd ht hs =>
      obtain ⟨hl,hr⟩ := ih hs
      exact ⟨OrderedPath.cons _ _ _ _ hd ht hl,hr⟩

theorem OrderedPath.inner_dets {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) (hspan : v.theta-u.theta<2) :
    ∀ z ∈ xs.map LiftedRay.ray, 0< det u.ray z ∧ 0< det z v.ray := by
  intro z hz
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
  subst z
  have hwi := h.inside w hw
  exact ⟨arc_of_lift_gap u.primitive w.primitive u.isLift w.isLift hwi.1 (by linarith),
    arc_of_lift_gap w.primitive v.primitive w.isLift v.isLift hwi.2 (by linarith)⟩

theorem SmoothPath.members_primitive {u v : Ray} {xs : List Ray} (h : SmoothPath u xs v) :
    ∀ x∈ xs, Primitive x := by
  induction h with
  | nil u v hd => simp
  | cons u w v ws hd ht ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x; exact primitive_right hd
    · exact ih _ hx

private theorem lift_raw {u0 v0 : Ray} {xs : List Ray} (h : SmoothPath u0 xs v0)
    (a b : ℝ) (hwidth : b-a<2)
    (u v : LiftedRay) (hu : u.ray=u0) (hv : v.ray=v0)
    (huB : a≤ u.theta ∧ u.theta≤ b) (hvB : a≤ v.theta ∧ v.theta≤ b)
    (hm : ∀ z∈ xs, ∃ w : LiftedRay, w.ray=z ∧ a≤ w.theta ∧ w.theta≤ b) :
    ∃ ys : List LiftedRay, ys.map LiftedRay.ray=xs ∧ OrderedPath u ys v := by
  induction h generalizing u v with
  | nil u0 v0 hd =>
    have he : det u.ray v.ray=1 := by simpa only [hu,hv] using hd
    have hor := lift_order_of_det u.primitive v.primitive u.isLift v.isLift
      (by linarith [huB.2,hvB.1]) (by linarith [huB.1,hvB.2]) (show 0< det u.ray v.ray by rw [he]; decide)
    exact ⟨[],rfl,OrderedPath.nil _ _ he hor⟩
  | cons u0 w0 v0 ws hd ht ih =>
    obtain ⟨w,hw,hwa,hwb⟩ := hm w0 (by simp)
    have he : det u.ray w.ray=1 := by simpa only [hu,hw] using hd
    have hor := lift_order_of_det u.primitive w.primitive u.isLift w.isLift
      (by linarith [huB.2,hwa]) (by linarith [huB.1,hwb]) (show 0< det u.ray w.ray by rw [he]; decide)
    obtain ⟨ys,hys,hyp⟩ := ih w v hw hv ⟨hwa,hwb⟩ hvB (fun z hz => hm z (by simp [hz]))
    exact ⟨w::ys,by simp [hw,hys],OrderedPath.cons _ _ _ _ he hor hyp⟩

/-- Resolve any acute open angular interval with primitive lattice
endpoint rays, preserving the strict order of lifted angles. -/
theorem resolve_lifted (u v : LiftedRay) (hord : u.theta< v.theta)
    (hspan : v.theta-u.theta<2) :
    ∃ xs : List LiftedRay, OrderedPath u xs v := by
  have hd := arc_of_lift_gap u.primitive v.primitive u.isLift v.isLift hord hspan
  obtain ⟨rs,hr,hinside⟩ := resolve_cone u.ray v.ray u.primitive v.primitive hd
  obtain ⟨ys,_,hys⟩ := lift_raw hr u.theta v.theta hspan u v rfl rfl
    ⟨le_rfl,hord.le⟩ ⟨hord.le,le_rfl⟩ (by
      intro z hz
      have hp := hr.members_primitive z hz
      obtain ⟨t,ht,hlo,hhi⟩ := exists_inner_lift u.primitive v.primitive hp u.isLift v.isLift
        hord hspan (hinside z hz).1 (hinside z hz).2
      exact ⟨⟨z,t,hp,ht⟩,rfl,hlo.le,hhi.le⟩)
  exact ⟨ys,hys⟩

theorem LiftedRay.eq_of_theta {u v : LiftedRay} (h : u.theta=v.theta) : u=v := by
  have hr := isLift_injective u.primitive v.primitive u.isLift (h.symm ▸ v.isLift)
  cases u; cases v
  congr

end DouaiRankTwo
end

-- OrderedRefine.lean
section
namespace DouaiRankTwo

theorem OrderedPath.self_refinement {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) :
    RefinedPath u.ray (xs.map LiftedRay.ray) (xs.map LiftedRay.ray) v.ray := by
  induction h with
  | nil u v hd _ => exact RefinedPath.nil _ _ [] hd (SmoothPath.nil _ _ hd) (by simp)
  | cons u w v ws hd _ _ ih =>
    exact RefinedPath.cons _ _ _ _ _ [] hd (SmoothPath.nil _ _ hd) (by simp) ih

/-- Every primitive ray inside a unit cone may be inserted with a
smooth ordered subdivision; no existing ray is dropped. -/
theorem insert_edge (u v z : LiftedRay) (hd : det u.ray v.ray=1)
    (huz : u.theta< z.theta) (hzv : z.theta< v.theta) (hwidth : v.theta-u.theta≤4) :
    ∃ xs : List LiftedRay, OrderedPath u xs v ∧ z∈ xs ∧
      (∀ a∈ xs.map LiftedRay.ray, 0< det u.ray a ∧ 0< det a v.ray) := by
  have hspan := lift_gap_of_arc u.primitive v.primitive u.isLift v.isLift
    (lt_trans huz hzv) hwidth (show 0< det u.ray v.ray by rw [hd]; decide)
  obtain ⟨l,hl⟩ := resolve_lifted u z huz (by linarith)
  obtain ⟨r,hr⟩ := resolve_lifted z v hzv (by linarith)
  have hh := hl.join hr
  exact ⟨l++z::r,hh,by simp,hh.inner_dets hspan⟩

theorem OrderedPath.insert_ray {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) (z : LiftedRay)
    (huz : u.theta< z.theta) (hzv : z.theta< v.theta) (hspan : v.theta-u.theta≤4) :
    ∃ ys : List LiftedRay, OrderedPath u ys v ∧ z∈ ys ∧ (∀ x∈ xs,x∈ ys) ∧
      RefinedPath u.ray (xs.map LiftedRay.ray) (ys.map LiftedRay.ray) v.ray := by
  induction h with
  | nil u v hd ht =>
    obtain ⟨ys,hy,hyz,hdet⟩ := insert_edge u v z hd huz hzv hspan
    exact ⟨ys,hy,hyz,by simp,RefinedPath.nil _ _ _ hd hy.smooth hdet⟩
  | cons u w v ws hd ht hp ih =>
    rcases lt_trichotomy z.theta w.theta with hlt|heq|hgt
    · obtain ⟨l,hl,hlz,hdet⟩ := insert_edge u w z hd huz hlt (by linarith [hp.end_order])
      refine ⟨l++w::ws,hl.join hp,by simp [hlz],?_,?_⟩
      · intro a ha; simp [ha]
      · simpa using RefinedPath.cons _ _ _ _ _ _ hd hl.smooth hdet hp.self_refinement
    · have he := LiftedRay.eq_of_theta heq
      subst z
      have hpath := OrderedPath.cons _ _ _ _ hd ht hp
      exact ⟨w::ws,hpath,by simp,fun _ ha => ha,hpath.self_refinement⟩
    · obtain ⟨ys,hy,hyz,hm,hr⟩ := ih hgt hzv (by linarith)
      refine ⟨w::ys,OrderedPath.cons _ _ _ _ hd ht hy,by simp [hyz],?_,?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with h|h
        · simp [h]
        · simp [hm a h]
      · exact RefinedPath.cons _ _ _ _ _ [] hd (SmoothPath.nil _ _ hd) (by simp) hr

/-- Given ordered smooth coarse and fine paths with the same endpoints
and all coarse internal rays present in the fine path, the fine path
is a genuine cone-by-cone subdivision of the coarse path. -/
theorem OrderedPath.refinement_of_subset {u v : LiftedRay} {l r : List LiftedRay}
    (hc : OrderedPath u l v) (hf : OrderedPath u r v)
    (hs : ∀ a∈ l, a∈ r) (hspan : v.theta-u.theta≤4) :
    RefinedPath u.ray (l.map LiftedRay.ray) (r.map LiftedRay.ray) v.ray := by
  induction hc generalizing r with
  | nil u v hd ht =>
    have hs' := lift_gap_of_arc u.primitive v.primitive u.isLift v.isLift ht hspan (by rw [hd];decide)
    exact RefinedPath.nil _ _ _ hd hf.smooth (hf.inner_dets hs')
  | cons u w v ws hd ht hp ih =>
    obtain ⟨a,b,hr⟩ := List.append_of_mem (hs w (by simp))
    subst r
    obtain ⟨ha,hb⟩ := hf.split
    have he := lift_gap_of_arc u.primitive w.primitive u.isLift w.isLift ht
      (by linarith [hp.end_order]) (by rw [hd];decide)
    have hsub : ∀ z∈ ws,z∈ b := by
      intro z hz
      have hh := hs z (by simp [hz])
      simp only [List.mem_append,List.mem_cons] at hh
      rcases hh with hh|hh|hh
      · have hz' := (ha.inside z hh).2
        have hz'' := (hp.inside z hz).1
        linarith
      · subst z; exact (lt_irrefl _ (hp.inside w hz).1).elim
      · exact hh
    have htail := ih hb hsub (by linarith)
    simpa using RefinedPath.cons _ _ _ _ _ _ hd ha.smooth (ha.inner_dets he) htail

theorem RefinedPath.split_last {u v w : Ray} {l ys : List Ray}
    (h : RefinedPath u (l++[w]) ys v) :
    ∃ r ls : List Ray, ys=r++w::ls ∧ RefinedPath u l r w ∧
      det w v=1 ∧ SmoothPath w ls v ∧ (∀ x∈ ls, 0< det w x ∧ 0< det x v) := by
  induction l generalizing u ys with
  | nil =>
    cases h with
    | cons _ _ _ _ _ xs hd hs hm ht =>
      cases ht with
      | nil _ _ ls hd' hs' hm' =>
        exact ⟨xs,_,rfl,RefinedPath.nil _ _ _ hd hs hm,hd',hs',hm'⟩
  | cons x l ih =>
    cases h with
    | cons _ _ _ _ _ xs hd hs hm ht =>
      obtain ⟨r,ls,hr,hp,hd',hs',hm'⟩ := ih ht
      refine ⟨xs++x::r, ls, ?_, RefinedPath.cons _ _ _ _ _ _ hd hs hm hp,hd',hs',hm'⟩
      simp [hr,List.append_assoc]

/-- A smooth refinement of a closed ordered path gives the cyclic
refinement class relation, with the repeated endpoint counted only once. -/
theorem RefinedPath.closed_class {u : Ray} {l r : List Ray} (h : RefinedPath u l r u) :
    RefinementClass (u::l) (u::r) := by
  cases l using List.reverseRecOn with
  | nil =>
    cases h with
    | nil _ _ _ hd _ _ => simp [det_self] at hd
  | append_singleton l w =>
    obtain ⟨rs,ls,hr,hp,hd,hs,hm⟩ := h.split_last
    subst r
    exact refine_closed hp hd hs hm

end DouaiRankTwo
end

-- Axes.lean
section
namespace DouaiRankTwo

def axisRay (k : Nat) : Ray :=
  match k%4 with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,0)
  | _ => (0,-1)

theorem axis_key_0 : angleKey (1,0)=0 := by
  norm_num [angleKey,phaseOf,Phase.key,Phase.frac]
theorem axis_key_1 : angleKey (0,1)=1 := by
  norm_num [angleKey,phaseOf,Phase.key,Phase.frac]
theorem axis_key_2 : angleKey (-1,0)=2 := by
  norm_num [angleKey,phaseOf,Phase.key,Phase.frac]
theorem axis_key_3 : angleKey (0,-1)=3 := by
  norm_num [angleKey,phaseOf,Phase.key,Phase.frac]

theorem axis_key (k : Nat) : angleKey (axisRay k) = (k%4:Nat) := by
  have hk := Nat.mod_lt k (by decide : 0<4)
  generalize hm : k%4=n at *
  interval_cases n <;> simp [axisRay,hm,axis_key_0,axis_key_1,axis_key_2,axis_key_3]

theorem axis_period (k : Nat) : axisRay (k+4)=axisRay k := by
  simp [axisRay]

theorem axis_det (k : Nat) : det (axisRay k) (axisRay (k+1))=1 := by
  have hk := Nat.mod_lt k (by decide : 0<4)
  rw [axisRay,axisRay,Nat.add_mod]
  generalize hm : k%4=n at *
  interval_cases n <;> norm_num [det]

theorem axis_primitive (k : Nat) : Primitive (axisRay k) :=
  ⟨axisRay (k+1),axis_det k⟩

noncomputable def axisAt (k : Nat) (hk : k<8) : LiftedRay :=
  ⟨axisRay k,k,axis_primitive k,by
    rw [IsLift,axis_key]
    by_cases h:k<4
    · left; rw [Nat.mod_eq_of_lt h]
    · right
      have he : k=(k%4)+4 := by omega
      exact_mod_cast he⟩

theorem axisAt_theta (k : Nat) (hk : k<8) : (axisAt k hk).theta=k := rfl
theorem axisAt_ray (k : Nat) (hk : k<8) : (axisAt k hk).ray=axisRay k := rfl

theorem axis_path (k : Nat) (hk : k+1<8) :
    OrderedPath (axisAt k (by omega)) [] (axisAt (k+1) hk) := by
  refine OrderedPath.nil _ _ (axis_det k) ?_
  simp [axisAt_theta]

theorem theta_eq_key {u : LiftedRay} (h : u.theta<4) : u.theta=angleKey u.ray := by
  have he := angle_bounds (primitive_ne_zero u.primitive)
  rcases u.isLift with hh|hh
  · exact hh
  · linarith

noncomputable def shift4 (u : LiftedRay) : LiftedRay :=
  if h:u.theta<4 then ⟨u.ray,u.theta+4,u.primitive,Or.inr (by rw [theta_eq_key h])⟩ else u

theorem shift4_theta {u : LiftedRay} (h : u.theta<4) :
    (shift4 u).theta=u.theta+4 := by rw [shift4,dif_pos h]

theorem shift4_ray (u : LiftedRay) : (shift4 u).ray=u.ray := by unfold shift4; split <;> rfl

theorem OrderedPath.shift4 {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) (hv : v.theta<4) :
    OrderedPath (DouaiRankTwo.shift4 u) (xs.map DouaiRankTwo.shift4) (DouaiRankTwo.shift4 v) := by
  induction h with
  | nil u v hd ht =>
    refine OrderedPath.nil _ _ (by simpa [shift4_ray] using hd) ?_
    rw [shift4_theta (by linarith),shift4_theta hv]
    linarith
  | cons u w v ws hd ht hp ih =>
    refine OrderedPath.cons _ _ _ _ (by simpa [shift4_ray] using hd) ?_ (ih hv)
    have hh := hp.end_order
    rw [shift4_theta (by linarith),shift4_theta (by linarith)]
    linarith

theorem shift_axis (q : Nat) (hq : q<4) :
    shift4 (axisAt q (by omega))=axisAt (q+4) (by omega) := by
  apply LiftedRay.eq_of_theta
  rw [shift4_theta (by rw [axisAt_theta];exact_mod_cast hq),axisAt_theta,axisAt_theta]
  push_cast
  rfl

theorem square_rotation (q : Nat) (hq : q<4) :
    RefinementClass squareFan [axisRay q,axisRay (q+1),axisRay (q+2),axisRay (q+3)] := by
  interval_cases q
  · exact RefinementClass.refl _
  · exact RefinementClass.rotate east [north,(-1,0),(0,-1)]
  · exact RefinementClass.rotate_prefix [east,north] [(-1,0),(0,-1)]
  · exact RefinementClass.rotate_prefix [east,north,(-1,0)] [(0,-1)]

theorem square_cycle_path (q : Nat) (hq : q<4) :
    OrderedPath (axisAt q (by omega))
      [axisAt (q+1) (by omega),axisAt (q+2) (by omega),axisAt (q+3) (by omega)]
      (axisAt (q+4) (by omega)) := by
  exact (axis_path q (by omega)).join ((axis_path (q+1) (by omega)).join
    ((axis_path (q+2) (by omega)).join (axis_path (q+3) (by omega))))

end DouaiRankTwo
end

-- Complete.lean
section
namespace DouaiRankTwo

/-- The quarter-axis square fan can be refined and rotated so that any
chosen primitive ray is its start. Lifted theta runs one full turn from
the chosen ray. -/
theorem square_with_anchor (a : LiftedRay) (ha : a.theta<4) :
    ∃ ys : List LiftedRay, OrderedPath a ys (shift4 a) ∧
      RefinementClass squareFan (a.ray::ys.map LiftedRay.ray) := by
  let p := phaseOf a.ray (primitive_ne_zero a.primitive)
  let q := p.q.val
  have hq : q<4 := p.q.isLt
  have hkey : a.theta=p.key := by
    rw [theta_eq_key ha,angleKey,dif_neg (primitive_ne_zero a.primitive)]
  have hfrac := p.frac_bounds
  have hlow : (q:ℝ)≤ a.theta := by unfold Phase.key at hkey; linarith
  have hhigh : a.theta<(q:ℝ)+1 := by unfold Phase.key at hkey; linarith
  let lo := axisAt q (by omega)
  let hi := axisAt (q+1) (by omega)
  let mid := axisAt (q+2) (by omega)
  let tail := axisAt (q+3) (by omega)
  let last := axisAt (q+4) (by omega)
  have hlo : lo.theta=(q:ℝ) := rfl
  have hhi : hi.theta=(q:ℝ)+1 := by simp [hi,axisAt_theta]
  have hlast : last.ray=lo.ray := axis_period q
  have hlo4 : shift4 lo=last := shift_axis q hq
  have hbase : OrderedPath lo [hi,mid,tail] last := square_cycle_path q hq
  have hbaseClass : RefinementClass squareFan [lo.ray,hi.ray,mid.ray,tail.ray] :=
    square_rotation q hq
  by_cases he : a.theta=lo.theta
  · have hea := LiftedRay.eq_of_theta he
    rw [hea,hlo4]
    exact ⟨[hi,mid,tail],hbase,hbaseClass⟩
  · have hla : lo.theta< a.theta := by rw [hlo] at he ⊢; exact lt_of_le_of_ne hlow (Ne.symm he)
    have hah : a.theta< hi.theta := by rw [hhi];exact hhigh
    obtain ⟨l,hl⟩ := resolve_lifted lo a hla (by linarith [hlo,hhigh])
    obtain ⟨r,hr⟩ := resolve_lifted a hi hah (by linarith [hlo,hhi])
    have hfront : OrderedPath lo (l++a::r) hi := hl.join hr
    have htail : OrderedPath hi [mid,tail] last := (axis_path (q+1) (by omega)).join
      ((axis_path (q+2) (by omega)).join (axis_path (q+3) (by omega)))
    have hrest : SmoothPath hi.ray [mid.ray,tail.ray] lo.ray := by
      rw [← hlast]
      exact htail.smooth
    have class1 := RefinementClass.refine lo.ray hi.ray [mid.ray,tail.ray]
      ((l++a::r).map LiftedRay.ray) (axis_det q) hrest hfront.smooth
      (hfront.inner_dets (by linarith [hlo,hhi]))
    have class2 : RefinementClass squareFan
      ((lo.ray::l.map LiftedRay.ray)++(a.ray::r.map LiftedRay.ray++[hi.ray,mid.ray,tail.ray])) := by
      exact hbaseClass.trans (by simpa [List.append_assoc] using class1)
    have class3 := class2.trans (RefinementClass.rotate_prefix
      (lo.ray::l.map LiftedRay.ray) (a.ray::r.map LiftedRay.ray++[hi.ray,mid.ray,tail.ray]))
    have hback := hl.shift4 ha
    rw [hlo4] at hback
    have hlong := (hr.join htail).join hback
    refine ⟨(r++hi::[mid,tail])++last::l.map shift4,hlong,?_⟩
    simpa [List.map_map,Function.comp_def,shift4_ray,hlast,List.append_assoc] using class3

/-- Insert a finite list of target primitive lifted rays, preserving
the actual refinement relation and all original rays. -/
theorem OrderedPath.insert_all {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) (targets : List LiftedRay)
    (hsp : v.theta-u.theta≤4)
    (ht : ∀ z∈ targets,u.theta< z.theta ∧ z.theta< v.theta) :
    ∃ ys : List LiftedRay, OrderedPath u ys v ∧
      (∀ z∈ targets,z∈ ys) ∧ (∀ z∈ xs,z∈ ys) ∧
      (u.ray=v.ray → RefinementClass (u.ray::xs.map LiftedRay.ray) (u.ray::ys.map LiftedRay.ray)) := by
  induction targets generalizing xs with
  | nil =>
    exact ⟨xs,h,by simp,fun _ hz=>hz,fun _=>RefinementClass.refl _⟩
  | cons z zs ih =>
    have hins := ht z (by simp)
    obtain ⟨rr,hrr,hmem,hold,href⟩ := h.insert_ray z hins.1 hins.2 hsp
    obtain ⟨ys,hy,hnew,hprev,hcl⟩ := ih hrr (fun t hh=>ht t (by simp [hh]))
    refine ⟨ys,hy,?_,fun t hh=>hprev _ (hold _ hh),?_⟩
    · intro t hh
      rcases List.mem_cons.mp hh with hh|hh
      · subst t; exact hprev _ hmem
      · exact hnew _ hh
    · intro he
      rw [← he] at href
      exact href.closed_class.trans (hcl he)

/-- Full common-refinement connectivity, for the exact finite ordered
rank-two fan representation: an ordered smooth ray path going once
around the circle and closing at the start ray lifted by four. -/
theorem complete_ordered_fan_identity (u : LiftedRay) (hlo : u.theta<4)
    (xs : List LiftedRay) (h : OrderedPath u xs (shift4 u)) :
    cycleCurvature (u.ray::xs.map LiftedRay.ray) =
      3*((xs.length+1):ℤ)-12 := by
  obtain ⟨ys,hy,hclass⟩ := square_with_anchor u hlo
  have hspan : (shift4 u).theta-u.theta≤4 := by rw [shift4_theta hlo]; linarith
  obtain ⟨zs,hz,hmem,_,hc⟩ := h.insert_all ys hspan hy.inside
  have href := hy.refinement_of_subset hz hmem hspan
  rw [shift4_ray] at href
  have hcomm := hclass.trans href.closed_class
  have htarget := hc (shift4_ray u).symm
  have hre := rank_two_identity_of_common htarget hcomm
  simpa using hre

end DouaiRankTwo
end

-- SortedFan.lean
section
namespace DouaiRankTwo

abbrev PrimitiveRay := {u : Ray // Primitive u}

noncomputable def normalLift (u : PrimitiveRay) : LiftedRay :=
  ⟨u.val,angleKey u.val,u.property,Or.inl rfl⟩

/-- Open chains with strict increasing ordinary keys. Their lifted
representation is obtained without any choices of angles. -/
theorem ordered_of_smooth {u v : PrimitiveRay} {xs : List PrimitiveRay}
    (h : SmoothPath u.val (xs.map Subtype.val) v.val)
    (hkeys : (u::xs++[v]).Pairwise (fun a b : PrimitiveRay=>angleKey a.val< angleKey b.val)) :
    OrderedPath (normalLift u) (xs.map normalLift) (normalLift v) := by
  induction xs generalizing u with
  | nil =>
    cases h with
    | nil _ _ hd =>
      exact OrderedPath.nil (normalLift u) (normalLift v) hd ((List.pairwise_cons.mp hkeys).1 v (by simp))
  | cons w ws ih =>
    cases h with
    | cons _ _ _ _ hd hs =>
      have h' := List.pairwise_cons.mp hkeys
      exact OrderedPath.cons _ _ _ _ hd (h'.1 _ (by simp)) (ih hs h'.2)

/-- A cyclic sequence of primitive lattice rays in strictly increasing
angle, with the last adjacent pair closing at the first ray, determines
an ordered one-winding path. -/
theorem ordered_cycle {u : PrimitiveRay} {xs : List PrimitiveRay}
    (h : SmoothPath u.val (xs.map Subtype.val) u.val)
    (hkeys : (u::xs).Pairwise (fun a b : PrimitiveRay=>angleKey a.val< angleKey b.val)) :
    OrderedPath (normalLift u) (xs.map normalLift) (shift4 (normalLift u)) := by
  have hu4 := (angle_bounds (primitive_ne_zero u.property)).2
  have hu0 := (angle_bounds (primitive_ne_zero u.property)).1
  have endpoint : ∀ v : PrimitiveRay, (normalLift v).theta < (shift4 (normalLift u)).theta := by
    intro v
    have hv4 := (angle_bounds (primitive_ne_zero v.property)).2
    rw [shift4_theta hu4]
    change angleKey v.val < angleKey u.val+4
    linarith
  have gen : ∀ (v:PrimitiveRay) (l:List PrimitiveRay),
      SmoothPath v.val (l.map Subtype.val) u.val →
      (v::l).Pairwise (fun a b : PrimitiveRay=>angleKey a.val< angleKey b.val) →
      OrderedPath (normalLift v) (l.map normalLift) (shift4 (normalLift u)) := by
    intro v l
    induction l generalizing v with
    | nil =>
      intro hs hk
      cases hs with
      | nil _ _ hd =>
        exact OrderedPath.nil _ _ (by simpa [shift4_ray,normalLift] using hd) (endpoint v)
    | cons w ws ih =>
      intro hs hk
      cases hs with
      | cons _ _ _ _ hd ht =>
        have hh := List.pairwise_cons.mp hk
        exact OrderedPath.cons _ _ _ _ hd (hh.1 w (by simp)) (ih w ht hh.2)
  exact gen u xs h hkeys

theorem rank_two_sorted_identity (u : PrimitiveRay) (xs : List PrimitiveRay)
    (h : SmoothPath u.val (xs.map Subtype.val) u.val)
    (hkeys : (u::xs).Pairwise (fun a b : PrimitiveRay=>angleKey a.val< angleKey b.val)) :
    cycleCurvature (u.val::xs.map Subtype.val)=3*((xs.length+1):ℤ)-12 := by
  have hh := ordered_cycle h hkeys
  have hi := complete_ordered_fan_identity (normalLift u)
    (angle_bounds (primitive_ne_zero u.property)).2 (xs.map normalLift) hh
  simpa [List.map_map,Function.comp_def,normalLift] using hi

end DouaiRankTwo
end

-- Circular.lean
section
namespace DouaiRankTwo

/-- Strict open positively oriented circular interval, allowing
wrap-around at 4. Unlike Arc, the interval may be longer than a half-turn. -/
def CircularBetween (s t z : ℝ) : Prop :=
  (s< t ∧ s< z ∧ z< t) ∨ (t< s ∧ (s< z ∨ z< t))

noncomputable def prevKey (theta k : ℝ) : ℝ := if k< theta then k else k-4
noncomputable def nextKey (theta k : ℝ) : ℝ := if theta< k then k else k+4

theorem circular_endpoints {s t theta : ℝ}
    (h : CircularBetween s t theta) : theta≠ s ∧ theta≠ t := by
  rcases h with ⟨h1,h2,h3⟩|⟨h1,h2|h2⟩ <;> constructor <;> intro he <;> linarith

/-- For a ray not in the interior of a sector containing theta, its
unwrapped predecessor key is at most the sector's first endpoint. -/
theorem pred_bound {s t theta k : ℝ}
    (hs : 0≤ s ∧ s<4) (ht : 0≤ t ∧ t<4) (hk : 0≤ k ∧ k<4)
    (hb : CircularBetween s t theta) (hn : ¬ CircularBetween s t k)
    (_hneq : k≠ theta) :
    prevKey theta k ≤ prevKey theta s := by
  have hn' : ¬(s< t ∧ s< k ∧ k< t) ∧ ¬(t< s ∧ (s< k ∨ k< t)) := not_or.mp hn
  have hnot := hn'.1
  have hnot' := hn'.2
  push Not at hnot hnot'
  rcases hb with ⟨hst,hstheta,hthetat⟩|⟨hts,hstheta|htheta⟩ <;>
    unfold prevKey <;> split
  all_goals try split
  all_goals
    by_contra! hbad
    first
      | linarith
      | have h1 := hnot (by linarith) (by linarith); linarith
      | have h1 := (hnot' (by linarith)).1; have h2 := (hnot' (by linarith)).2; linarith

/-- The corresponding successor bound. -/
theorem succ_bound {s t theta k : ℝ}
    (hs : 0≤ s ∧ s<4) (ht : 0≤ t ∧ t<4) (hk : 0≤ k ∧ k<4)
    (hb : CircularBetween s t theta) (hn : ¬ CircularBetween s t k)
    (_hneq : k≠ theta) :
    nextKey theta t ≤ nextKey theta k := by
  have hn' : ¬(s< t ∧ s< k ∧ k< t) ∧ ¬(t< s ∧ (s< k ∨ k< t)) := not_or.mp hn
  have hnot := hn'.1
  have hnot' := hn'.2
  push Not at hnot hnot'
  rcases hb with ⟨hst,hstheta,hthetat⟩|⟨hts,hstheta|htheta⟩ <;>
    unfold nextKey <;> split
  all_goals split
  all_goals
    by_contra! hbad
    first
      | linarith
      | have h1 := hnot (by linarith) (by linarith); linarith
      | have h1 := (hnot' (by linarith)).1; have h2 := (hnot' (by linarith)).2; linarith

theorem prev_injective {theta s t : ℝ}
    (hs : 0≤ s ∧ s<4) (ht : 0≤ t ∧ t<4)
    (he : prevKey theta s=prevKey theta t) : s=t := by
  unfold prevKey at he
  split at he <;> split at he <;> linarith

theorem next_injective {theta s t : ℝ}
    (hs : 0≤ s ∧ s<4) (ht : 0≤ t ∧ t<4)
    (he : nextKey theta s=nextKey theta t) : s=t := by
  unfold nextKey at he
  split at he <;> split at he <;> linarith

end DouaiRankTwo
end

-- FanData.lean
section
namespace DouaiRankTwo
open Finset

/-- Exact finite directional representation of a complete smooth
two-dimensional fan. The finite set of one-dimensional cones is given
by primitive lattice generators. The maximal two-dimensional cones are
oriented pairs of such rays. Their determinants are one; no other ray
lies in an open maximal cone; and the circle of directions is covered
by rays and open sectors. No curvature relation is assumed. -/
structure CompleteSmoothFan where
  rays : Finset PrimitiveRay
  cones : Finset (PrimitiveRay × PrimitiveRay)
  three : 3≤ rays.card
  cone_endpoints : ∀ k∈ cones,k.1∈ rays ∧ k.2∈ rays
  cone_smooth : ∀ k∈ cones,det k.1.val k.2.val=1
  cone_no_ray : ∀ k∈ cones,∀ a∈ rays,
    ¬CircularBetween (angleKey k.1.val) (angleKey k.2.val) (angleKey a.val)
  complete : ∀ t : ℝ,0≤ t → t<4 →
    (∃ a∈ rays,angleKey a.val=t) ∨
      ∃ k∈ cones,CircularBetween (angleKey k.1.val) (angleKey k.2.val) t

theorem CompleteSmoothFan.adjacent_cone (F : CompleteSmoothFan)
    {u v : PrimitiveRay} (hu : u∈ F.rays) (hv : v∈ F.rays) (hne : u≠ v)
    (hno : ∀ a∈ F.rays,¬CircularBetween (angleKey u.val) (angleKey v.val) (angleKey a.val)) :
    (u,v)∈ F.cones := by
  let s := angleKey u.val
  let t := angleKey v.val
  have hs := angle_bounds (primitive_ne_zero u.property)
  have ht := angle_bounds (primitive_ne_zero v.property)
  have hne' : s≠ t := fun he=>hne (Subtype.ext (angleKey_injective u.property v.property he))
  have hex : ∃ z:ℝ,0≤ z ∧ z<4 ∧ CircularBetween s t z := by
    rcases lt_or_gt_of_ne hne' with h|h
    · exact ⟨(s+t)/2,by linarith [hs.1,ht.1], by linarith [hs.2,ht.2],Or.inl ⟨h,by linarith,by linarith⟩⟩
    · exact ⟨(s+4)/2,by linarith [hs.1],by linarith [hs.2],Or.inr ⟨h,Or.inl (by linarith [hs.2])⟩⟩
  obtain ⟨z,hz0,hz4,hz⟩ := hex
  have hkeyne : ∀ a∈ F.rays,angleKey a.val≠ z := by
    intro a ha he
    exact hno a ha (he.symm ▸ hz)
  rcases F.complete z hz0 hz4 with hbad|hgood
  · obtain ⟨a,ha,h⟩ := hbad
    exact (hkeyne a ha h).elim
  · obtain ⟨k,hk,hsec⟩ := hgood
    have hends := F.cone_endpoints k hk
    have ha := angle_bounds (primitive_ne_zero k.1.property)
    have hb := angle_bounds (primitive_ne_zero k.2.property)
    have hpu := pred_bound hs ht ha hz (hno k.1 hends.1) (hkeyne k.1 hends.1)
    have hpa := pred_bound ha hb hs hsec (F.cone_no_ray k hk u hu) (hkeyne u hu)
    have hp := prev_injective ha hs (le_antisymm hpu hpa)
    have hsv := succ_bound hs ht hb hz (hno k.2 hends.2) (hkeyne k.2 hends.2)
    have hsb := succ_bound ha hb ht hsec (F.cone_no_ray k hk v hv) (hkeyne v hv)
    have hq := next_injective ht hb (le_antisymm hsv hsb)
    have h1 : k.1.val=u.val := angleKey_injective k.1.property u.property hp
    have h2 : k.2.val=v.val := angleKey_injective k.2.property v.property hq.symm
    have hpair : k=(u,v) := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    simpa only [hpair] using hk

theorem CompleteSmoothFan.adjacent_det (F : CompleteSmoothFan)
    {u v : PrimitiveRay} (hu : u∈ F.rays) (hv : v∈ F.rays) (hne : u≠ v)
    (hno : ∀ a∈ F.rays,¬CircularBetween (angleKey u.val) (angleKey v.val) (angleKey a.val)) :
    det u.val v.val=1 :=
  F.cone_smooth (u,v) (F.adjacent_cone hu hv hne hno)

abbrev AngleLE (a b : PrimitiveRay) : Prop := angleKey a.val≤ angleKey b.val

instance : IsTrans PrimitiveRay AngleLE := ⟨fun _ _ _ hab hbc=>le_trans hab hbc⟩
instance : Std.Antisymm AngleLE := ⟨fun a b hab hba=>
  Subtype.ext (angleKey_injective a.property b.property (le_antisymm hab hba))⟩
instance : Std.Total AngleLE := ⟨fun a b=>le_total (angleKey a.val) (angleKey b.val)⟩

/-- List of fan rays in strictly increasing angles. -/
noncomputable def CompleteSmoothFan.sorted (F : CompleteSmoothFan) : List PrimitiveRay := by
  classical
  exact F.rays.sort AngleLE

theorem CompleteSmoothFan.mem_sorted (F : CompleteSmoothFan) (a : PrimitiveRay) :
    a∈ F.sorted ↔ a∈ F.rays := by
  classical
  unfold CompleteSmoothFan.sorted
  exact Finset.mem_sort AngleLE

theorem CompleteSmoothFan.length_sorted (F : CompleteSmoothFan) :
    F.sorted.length=F.rays.card := by
  classical
  unfold CompleteSmoothFan.sorted
  exact Finset.length_sort (s:=F.rays) AngleLE

theorem CompleteSmoothFan.sorted_keys (F : CompleteSmoothFan) :
    F.sorted.Pairwise (fun a b:PrimitiveRay=>angleKey a.val< angleKey b.val) := by
  classical
  have h1 : F.sorted.Pairwise (fun a b:PrimitiveRay=>angleKey a.val≤ angleKey b.val) := by
    unfold CompleteSmoothFan.sorted
    exact Finset.pairwise_sort _ AngleLE
  have h2 : F.sorted.Nodup := by
    unfold CompleteSmoothFan.sorted
    exact Finset.sort_nodup _ AngleLE
  exact (h1.and (List.nodup_iff_pairwise_ne.mp h2)).imp (by
    intro a b h
    exact lt_of_le_of_ne h.1 (fun he=>h.2 (Subtype.ext (angleKey_injective a.property b.property he))))

theorem ordered_nonwrap_adj {l : List PrimitiveRay} {i : Nat} {hi : i+1< l.length}
    (h : l.Pairwise (fun a b:PrimitiveRay=>angleKey a.val< angleKey b.val)) :
    ∀ z∈ l,¬CircularBetween (angleKey (l[i]'(by omega)).val)
      (angleKey (l[i+1]'hi).val) (angleKey z.val) := by
  intro z hz
  obtain ⟨j,hj,hje⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hlt := List.pairwise_iff_getElem.mp h i (i+1) (by omega) hi (by omega)
  have hb : angleKey (l[j]'hj).val≤ angleKey (l[i]'(by omega)).val ∨
      angleKey (l[i+1]'hi).val≤ angleKey (l[j]'hj).val := by
    rcases lt_trichotomy j i with hj'|hj'|hj'
    · left; exact (List.pairwise_iff_getElem.mp h j i hj (by omega) hj').le
    · subst j; exact Or.inl le_rfl
    · rcases eq_or_lt_of_le (show i+1≤ j by omega) with he|he
      · subst j; exact Or.inr le_rfl
      · right; exact (List.pairwise_iff_getElem.mp h (i+1) j hi hj he).le
  intro hc
  rcases hc with hc|hc <;> rcases hb with hb|hb <;> linarith

theorem ordered_close_adj {l : List PrimitiveRay} (hn : 2≤ l.length)
    (h : l.Pairwise (fun a b:PrimitiveRay=>angleKey a.val< angleKey b.val)) :
    ∀ z∈ l,¬CircularBetween (angleKey (l[l.length-1]'(by omega)).val)
      (angleKey (l[0]'(by omega)).val) (angleKey z.val) := by
  intro z hz
  obtain ⟨j,hj,hje⟩ := List.mem_iff_getElem.mp hz
  subst z
  have hlt := List.pairwise_iff_getElem.mp h 0 (l.length-1) (by omega) (by omega) (by omega)
  have hlo : angleKey (l[0]'(by omega)).val≤ angleKey (l[j]'hj).val := by
    by_cases h0 : j=0
    · subst j; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp h 0 j (by omega) hj (by omega)).le
  have hhi : angleKey (l[j]'hj).val≤ angleKey (l[l.length-1]'(by omega)).val := by
    by_cases he:j=l.length-1
    · subst j; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp h j (l.length-1) hj (by omega) (by omega)).le
  intro hc
  rcases hc with hc|⟨hc,hc'|hc'⟩ <;> linarith

private theorem chain_with_close (u v : PrimitiveRay) (xs : List PrimitiveRay)
    (h : (v::xs).IsChain (fun a b:PrimitiveRay=>det a.val b.val=1))
    (hclose : det ((v::xs).getLastD v).val u.val=1) :
    SmoothPath v.val (xs.map Subtype.val) u.val := by
  induction xs generalizing v with
  | nil => exact SmoothPath.nil _ _ hclose
  | cons w ws ih =>
    have hh := List.isChain_cons_cons.mp h
    have he : (v::w::ws).getLastD v=(w::ws).getLastD w := by rfl
    rw [he] at hclose
    exact SmoothPath.cons _ _ _ _ hh.1 (ih w hh.2 hclose)

/-- Converts the finite sector-and-ray definition to a sorted one-winding
cyclic smooth ray list, deriving all adjacency determinants from coverage. -/
theorem CompleteSmoothFan.to_sorted_cycle (F : CompleteSmoothFan) :
    ∃ u : PrimitiveRay, ∃ xs : List PrimitiveRay,
      F.sorted=u::xs ∧ (u::xs).length=F.rays.card ∧
      SmoothPath u.val (xs.map Subtype.val) u.val ∧
      (u::xs).Pairwise (fun a b:PrimitiveRay=>angleKey a.val< angleKey b.val) := by
  have hlen := F.length_sorted
  have hmin : 2≤ F.sorted.length := by rw [hlen]; have := F.three; omega
  have hkey := F.sorted_keys
  have hchain : F.sorted.IsChain (fun a b:PrimitiveRay=>det a.val b.val=1) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    apply F.adjacent_det
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · exact (F.mem_sorted _).mp (List.getElem_mem hi)
    · have hh := List.pairwise_iff_getElem.mp hkey i (i+1) (by omega) hi (by omega)
      exact fun he=>by rw [he] at hh; linarith
    · intro z hz
      exact ordered_nonwrap_adj (hi:=hi) hkey z ((F.mem_sorted _).mpr hz)
  have hclose : det (F.sorted[F.sorted.length-1]'(by omega)).val (F.sorted[0]'(by omega)).val=1 := by
    apply F.adjacent_det
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · have hh := List.pairwise_iff_getElem.mp hkey 0 (F.sorted.length-1) (by omega) (by omega) (by omega)
      exact fun he=>by rw [he] at hh; linarith
    · intro z hz
      exact ordered_close_adj hmin hkey z ((F.mem_sorted _).mpr hz)
  obtain ⟨u,xs,he⟩ := List.exists_cons_of_ne_nil (show F.sorted≠[] by intro hh;rw [hh] at hmin;simp at hmin)
  have lastD_index (v : PrimitiveRay) (l : List PrimitiveRay) :
      (v::l).getLastD v=(v::l)[(v::l).length-1]'(by simp) := by
    induction l generalizing v with
    | nil => rfl
    | cons w ws ih =>
      change (w::ws).getLastD w=(w::ws)[(w::ws).length-1]'(by simp)
      exact ih w
  have hlast := lastD_index u xs
  -- Rewrite the sorted list once for all certificates.
  rw [he] at hlen hkey hchain
  have hc : det ((u::xs).getLastD u).val u.val=1 := by
    have hh : det ((u::xs)[(u::xs).length-1]'(by simp)).val u.val=1 := by
      simpa [he] using hclose
    simpa only [hlast] using hh
  exact ⟨u,xs,he,hlen,chain_with_close u u xs hchain hc,hkey⟩

/-- The rank-two relation sum for every complete smooth finite fan,
given by primitive lattice rays and covering oriented unit sectors. -/
theorem complete_smooth_fan_identity (F : CompleteSmoothFan) :
    cycleCurvature (F.sorted.map Subtype.val)=3*(F.rays.card:ℤ)-12 := by
  obtain ⟨u,xs,he,hlen,hs,hk⟩ := F.to_sorted_cycle
  rw [he,List.map_cons,rank_two_sorted_identity u xs hs hk]
  simp at hlen
  exact congrArg (fun n:Nat=>(3*(n:ℤ)-12)) hlen

end DouaiRankTwo
end

-- RealPhase.lean
section
namespace DouaiRankTwo

theorem circular_arcs {s t z : ℝ}
    (hs : 0≤ s ∧ s<4) (ht : 0≤ t ∧ t<4) (hz : 0≤ z ∧ z<4)
    (h : Arc s t) : CircularBetween s t z ↔ Arc s z ∧ Arc z t := by
  unfold Arc CircularBetween at *
  constructor
  · intro h'
    rcases h with h|h <;> rcases h' with h'|⟨h'₁,h'₂|h'₂⟩ <;>
      constructor <;> first | left; constructor <;> linarith | right; linarith
  · rintro ⟨ha,hb⟩
    rcases h with h|h <;> rcases ha with ha|ha <;> rcases hb with hb|hb <;>
      first
      | left; exact ⟨by linarith,by linarith,by linarith⟩
      | right; exact ⟨by linarith,Or.inl (by linarith)⟩
      | right; exact ⟨by linarith,Or.inr (by linarith)⟩

abbrev RRay := ℝ × ℝ

def castRay (u : Ray) : RRay := (u.1,u.2)
def detR (u v : RRay) : ℝ := u.1*v.2-u.2*v.1
def addR (u v : RRay) : RRay := (u.1+v.1,u.2+v.2)
def scaleR (a : ℝ) (u : RRay) : RRay := (a*u.1,a*u.2)

theorem cast_det (u v : Ray) : detR (castRay u) (castRay v)=(det u v:ℝ) := by
  simp [det,detR,castRay]

def rotateQR (q : Fin 4) (a b : ℝ) : RRay :=
  match q.val with
  | 0 => (a,b)
  | 1 => (-b,a)
  | 2 => (-a,-b)
  | _ => (b,-a)

structure RealPhase where
  q : Fin 4
  a : ℝ
  b : ℝ
  apos : 0< a
  bnonneg : 0≤ b

def RealPhase.ray (p : RealPhase) : RRay := rotateQR p.q p.a p.b

noncomputable def RealPhase.frac (p : RealPhase) : ℝ := p.b/(p.a+p.b)
noncomputable def RealPhase.key (p : RealPhase) : ℝ := p.q.val+p.frac

theorem RealPhase.frac_bounds (p : RealPhase) : 0≤ p.frac ∧ p.frac<1 := by
  have hden : 0< p.a+p.b := by linarith [p.apos,p.bnonneg]
  exact ⟨div_nonneg p.bnonneg hden.le,(div_lt_iff₀ hden).2 (by linarith [p.apos])⟩

theorem RealPhase.key_bounds (p : RealPhase) : 0≤ p.key ∧ p.key<4 := by
  have hq : (p.q.val:ℝ)≤3 := by exact_mod_cast (show p.q.val≤3 by omega)
  have hz : (0:ℝ)≤ p.q.val := Nat.cast_nonneg _
  have h := p.frac_bounds
  unfold RealPhase.key
  constructor <;> linarith

theorem RealPhase.ne_zero (p : RealPhase) : p.ray≠(0,0) := by
  rcases p with ⟨q,a,b,ha,hb⟩
  intro h
  fin_cases q <;>
    have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;>
    norm_num [RealPhase.ray,rotateQR] at h1 h2 <;> linarith

theorem real_phase_det_sign (p r : RealPhase) :
    0< detR p.ray r.ray ↔ Arc p.key r.key := by
  rcases p with ⟨i,a,b,ha,hb⟩
  rcases r with ⟨j,c,d,hc,hd⟩
  let s : ℝ := b/(a+b)
  let t : ℝ := d/(c+d)
  have hden1 : 0< a+b := by linarith
  have hden2 : 0< c+d := by linarith
  have hs0 : 0≤ s := div_nonneg hb hden1.le
  have hs1 : s<1 := (div_lt_iff₀ hden1).2 (by linarith)
  have ht0 : 0≤ t := div_nonneg hd hden2.le
  have ht1 : t<1 := (div_lt_iff₀ hden2).2 (by linarith)
  have hst : 0< a*d-b*c ↔ s< t := by
    change 0< a*d-b*c ↔ b/(a+b)< d/(c+d)
    rw [div_lt_div_iff₀ hden1 hden2]
    constructor <;> intro h <;> linarith
  have hts : 0< b*c-a*d ↔ t< s := by
    change 0< b*c-a*d ↔ d/(c+d)< b/(a+b)
    rw [div_lt_div_iff₀ hden2 hden1]
    constructor <;> intro h <;> linarith
  have hp : 0< a*c+b*d := add_pos_of_pos_of_nonneg (mul_pos ha hc) (mul_nonneg hb hd)
  fin_cases i <;> fin_cases j <;>
    norm_num [RealPhase.ray,RealPhase.key,RealPhase.frac,rotateQR,detR,Arc] <;>
    change _ ↔ (_ ∨ _) <;> rw [show b/(a+b)=s by rfl,show d/(c+d)=t by rfl]
  all_goals
    constructor <;> intro h <;>
    first
    | have hh := hst.mp (by linarith : 0< a*d-b*c)
      left; constructor <;> linarith
    | have hh := hts.mp (by linarith : 0< b*c-a*d)
      right; linarith
    | have hh := hts.mp (by linarith : 0< b*c-a*d)
      left; constructor <;> linarith
    | left; constructor <;> linarith
    | right; linarith
    | have hh : s< t := by rcases h with h|h <;> linarith
      have hh' := hst.mpr hh
      linarith
    | have hh : t< s := by rcases h with h|h <;> linarith
      have hh' := hts.mpr hh
      linarith
    | linarith
    | rcases h with h|h <;> exfalso <;> linarith

def Phase.toReal (p : Phase) : RealPhase := ⟨p.q,p.a,p.b,
  by exact_mod_cast p.apos,by exact_mod_cast p.bnonneg⟩

theorem Phase.real_ray (p : Phase) : p.toReal.ray=castRay p.ray := by
  rcases p with ⟨q,a,b,ha,hb⟩
  fin_cases q <;> simp [Phase.toReal,RealPhase.ray,Phase.ray,rotateQR,rotateQ,castRay]

theorem Phase.real_key (p : Phase) : p.toReal.key=p.key := rfl

theorem RealPhase.key_of_positive_multiple (p r : RealPhase) (h : ℝ) (hh : 0< h)
    (he : r.ray=scaleR h p.ray) : r.key=p.key := by
  rcases p with ⟨i,a,b,ha,hb⟩
  rcases r with ⟨j,c,d,hc,hd⟩
  have hpa := mul_pos hh ha
  have hpb := mul_nonneg hh.le hb
  fin_cases i <;> fin_cases j <;>
    have h1 := congrArg Prod.fst he <;> have h2 := congrArg Prod.snd he <;>
    norm_num [RealPhase.ray,rotateQR,scaleR,RealPhase.key,RealPhase.frac] at h1 h2 ⊢
  all_goals
    first
    | exfalso; linarith
    | have hca : c=h*a := by linarith
      have hdb : d=h*b := by linarith
      have hf : d/(c+d)=b/(a+b) := by
        apply (div_eq_div_iff (by linarith : c+d≠0) (by linarith : a+b≠0)).2
        rw [hca,hdb]
        ring
      rw [hf]

theorem phase_at_theta (t : ℝ) (h0 : 0≤ t) (h4 : t<4) :
    ∃ p : RealPhase,p.key=t := by
  by_cases h1 : t<1
  · let p : RealPhase := ⟨0,1-t,t,by linarith,h0⟩
    exact ⟨p,by simp [p,RealPhase.key,RealPhase.frac]⟩
  by_cases h2 : t<2
  · let p : RealPhase := ⟨1,2-t,t-1,by linarith,by linarith⟩
    refine ⟨p,?_⟩
    have he : 2-t+(t-1)=1 := by ring
    simp [p,RealPhase.key,RealPhase.frac,he]
  by_cases h3 : t<3
  · let p : RealPhase := ⟨2,3-t,t-2,by linarith,by linarith⟩
    refine ⟨p,?_⟩
    have he : 3-t+(t-2)=1 := by ring
    norm_num [p,RealPhase.key,RealPhase.frac,he]
  · let p : RealPhase := ⟨3,4-t,t-3,by linarith,by linarith⟩
    refine ⟨p,?_⟩
    have he : 4-t+(t-3)=1 := by ring
    norm_num [p,RealPhase.key,RealPhase.frac,he]

end DouaiRankTwo
end

-- Geometry2.lean
section
namespace DouaiRankTwo
open Finset

/-- Coordinate representation of an actual rank-two complete smooth fan.
Each cone is a pair of primitive lattice vectors with determinant one.
Its closed cone consists of nonnegative real combinations of the pair.
The fan face-intersection property implies no ray is a strictly
positive combination in an open maximal cone, and completeness says
all nonzero real vectors are in one of the closed cones. -/
structure GeometricFan2 where
  rays : Finset PrimitiveRay
  cones : Finset (PrimitiveRay × PrimitiveRay)
  three : 3≤ rays.card
  cone_endpoints : ∀ k∈ cones,k.1∈ rays ∧ k.2∈ rays
  cone_smooth : ∀ k∈ cones,det k.1.val k.2.val=1
  cone_no_ray : ∀ k∈ cones,∀ z∈ rays,¬∃ a b : ℝ,0< a ∧ 0< b ∧
    castRay z.val=addR (scaleR a (castRay k.1.val)) (scaleR b (castRay k.2.val))
  complete : ∀ x : RRay,x≠(0,0) → ∃ k∈ cones,∃ a b : ℝ,0≤ a ∧ 0≤ b ∧
    x=addR (scaleR a (castRay k.1.val)) (scaleR b (castRay k.2.val))

theorem cast_add_scale (u v : Ray) (a b : ℤ) :
    castRay (addRay (scaleRay a u) (scaleRay b v))=
      addR (scaleR (a:ℝ) (castRay u)) (scaleR (b:ℝ) (castRay v)) := by
  apply Prod.ext <;> simp [castRay,addRay,scaleRay,addR,scaleR]

theorem detR_combo_left (u v : RRay) (a b : ℝ) :
    detR u (addR (scaleR a u) (scaleR b v))=b*detR u v := by
  simp [detR,addR,scaleR]
  ring

theorem detR_combo_right (u v : RRay) (a b : ℝ) :
    detR (addR (scaleR a u) (scaleR b v)) v=a*detR u v := by
  simp [detR,addR,scaleR]
  ring

def intPhase (u : PrimitiveRay) : RealPhase :=
  (phaseOf u.val (primitive_ne_zero u.property)).toReal

theorem intPhase_ray (u : PrimitiveRay) : (intPhase u).ray=castRay u.val := by
  rw [intPhase,Phase.real_ray,phaseOf_ray]

theorem intPhase_key (u : PrimitiveRay) : (intPhase u).key=angleKey u.val := by
  rw [intPhase,Phase.real_key,angleKey,dif_neg (primitive_ne_zero u.property)]

/-- A geometric fan's actual cone coverage and exclusion of rays inside
maximal cones imply the exact angular sector encoding, without adding
any assumption about the curvature sum or about winding. -/
noncomputable def GeometricFan2.toAngular (F : GeometricFan2) : CompleteSmoothFan where
  rays := F.rays
  cones := F.cones
  three := F.three
  cone_endpoints := F.cone_endpoints
  cone_smooth := F.cone_smooth
  cone_no_ray := by
    intro k hk z hz hin
    let u := k.1
    let v := k.2
    have hdet := F.cone_smooth k hk
    change det u.val v.val=1 at hdet
    have hpos : 0< det u.val v.val := by rw [hdet];decide
    have ha := (angle_det (primitive_ne_zero u.property) (primitive_ne_zero v.property)).mp hpos
    have hab := (circular_arcs (angle_bounds (primitive_ne_zero u.property))
      (angle_bounds (primitive_ne_zero v.property)) (angle_bounds (primitive_ne_zero z.property)) ha).mp hin
    have huz := (angle_det (primitive_ne_zero u.property) (primitive_ne_zero z.property)).mpr hab.1
    have hzv := (angle_det (primitive_ne_zero z.property) (primitive_ne_zero v.property)).mpr hab.2
    have hcoord := congrArg castRay (basis_coordinates hdet z.val)
    rw [cast_add_scale] at hcoord
    exact F.cone_no_ray k hk z hz ⟨det z.val v.val,det u.val z.val,
      by exact_mod_cast hzv,by exact_mod_cast huz,hcoord.symm⟩
  complete := by
    intro t ht0 ht4
    obtain ⟨p,hp⟩ := phase_at_theta t ht0 ht4
    obtain ⟨k,hk,a,b,ha,hb,he⟩ := F.complete p.ray p.ne_zero
    let u := k.1
    let v := k.2
    let pu := intPhase u
    let pv := intPhase v
    have hur := intPhase_ray u
    have hvr := intPhase_ray v
    have huk := intPhase_key u
    have hvk := intPhase_key v
    have hd : detR pu.ray pv.ray=1 := by
      change detR (intPhase u).ray (intPhase v).ray=1
      rw [hur,hvr,cast_det]
      exact_mod_cast F.cone_smooth k hk
    have hcombo : p.ray=addR (scaleR a pu.ray) (scaleR b pv.ray) := by
      change p.ray=addR (scaleR a (intPhase u).ray) (scaleR b (intPhase v).ray)
      rw [hur,hvr]
      exact he
    by_cases hzeroa : a=0
    · have hposb : 0< b := by
        by_contra! hbad
        have hb0 : b=0 := by linarith
        apply p.ne_zero
        rw [hcombo,hzeroa,hb0]
        simp [addR,scaleR]
      have hscale : p.ray=scaleR b pv.ray := by
        rw [hcombo,hzeroa]
        simp [addR,scaleR]
      have hh := pv.key_of_positive_multiple p b hposb hscale
      left
      exact ⟨v,(F.cone_endpoints k hk).2,by rw [← hvk,← hh,hp]⟩
    · by_cases hzerob : b=0
      · have hposa : 0< a := lt_of_le_of_ne ha (Ne.symm hzeroa)
        have hscale : p.ray=scaleR a pu.ray := by
          rw [hcombo,hzerob]
          simp [addR,scaleR]
        have hh := pu.key_of_positive_multiple p a hposa hscale
        left
        exact ⟨u,(F.cone_endpoints k hk).1,by rw [← huk,← hh,hp]⟩
      · have hposa : 0< a := lt_of_le_of_ne ha (Ne.symm hzeroa)
        have hposb : 0< b := lt_of_le_of_ne hb (Ne.symm hzerob)
        have h1 : 0< detR pu.ray p.ray := by
          rw [hcombo,detR_combo_left,hd,mul_one]
          exact hposb
        have h2 : 0< detR p.ray pv.ray := by
          rw [hcombo,detR_combo_right,hd,mul_one]
          exact hposa
        have h0 : Arc pu.key pv.key := (real_phase_det_sign pu pv).mp (by rw [hd];norm_num)
        have hx := (circular_arcs pu.key_bounds pv.key_bounds p.key_bounds h0).mpr
           ⟨(real_phase_det_sign pu p).mp h1,(real_phase_det_sign p pv).mp h2⟩
        right
        refine ⟨k,hk,?_⟩
        change CircularBetween (angleKey u.val) (angleKey v.val) t
        rw [← huk,← hvk,← hp]
        exact hx

/-- Complete rank-two smooth fan identity, from actual cone coverage
in ℝ² and the geometric fan ray-exclusion property. -/
theorem geometric_rank_two_identity (F : GeometricFan2) :
    cycleCurvature (F.toAngular.sorted.map Subtype.val)=3*(F.rays.card:ℤ)-12 :=
  complete_smooth_fan_identity F.toAngular

end DouaiRankTwo
end

-- Coefficients.lean
section
namespace DouaiRankTwo
open Finset

/-- The coefficient in the actual smooth wall relation is exactly the
determinant of the neighboring rays. -/
theorem relation_coeff {u v w : Ray} {c : ℤ}
    (hd : det u v=1) (hr : addRay u w=scaleRay c v) :
    c=det u w := by
  have he := congrArg (det u) hr
  rw [det_add_right,det_self,zero_add,det_scale_right,hd,mul_one] at he
  exact he.symm

theorem actual_wall_relation {u v w : Ray} (h1 : det u v=1) (h2 : det v w=1) :
    addRay u w=scaleRay (det u w) v := by
  have h := basis_coordinates h1 w
  have hh : det w v= -1 := by rw [det_antisymm w v,h2]
  rw [hh] at h
  apply Prod.ext
  · have h' := congrArg Prod.fst h
    simp [addRay,scaleRay] at h' ⊢
    linarith
  · have h' := congrArg Prod.snd h
    simp [addRay,scaleRay] at h' ⊢
    linarith

abbrev ConeAdj (F : CompleteSmoothFan) (a b : PrimitiveRay) : Prop := (a,b)∈ F.cones

theorem CompleteSmoothFan.sorted_cones (F : CompleteSmoothFan) :
    F.sorted.IsChain (ConeAdj F) := by
  have hkey := F.sorted_keys
  apply List.isChain_iff_getElem.mpr
  intro i hi
  apply F.adjacent_cone
  · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
  · exact (F.mem_sorted _).mp (List.getElem_mem hi)
  · have hh := List.pairwise_iff_getElem.mp hkey i (i+1) (by omega) hi (by omega)
    exact fun he=>by rw [he] at hh; linarith
  · intro z hz
    exact ordered_nonwrap_adj (hi:=hi) hkey z ((F.mem_sorted _).mpr hz)

private theorem lastD_index (v : PrimitiveRay) (l : List PrimitiveRay) :
    (v::l).getLastD v=(v::l)[(v::l).length-1]'(by simp) := by
  induction l generalizing v with
  | nil => rfl
  | cons w ws ih =>
    change (w::ws).getLastD w=(w::ws)[(w::ws).length-1]'(by simp)
    exact ih w

theorem CompleteSmoothFan.closing_cone (F : CompleteSmoothFan) {u : PrimitiveRay} {xs : List PrimitiveRay}
    (he : F.sorted=u::xs) : ConeAdj F ((u::xs).getLastD u) u := by
  have hlen := F.length_sorted
  have hmin : 2≤ F.sorted.length := by rw [hlen];have := F.three;omega
  have hkey := F.sorted_keys
  have hclose : ConeAdj F (F.sorted[F.sorted.length-1]'(by omega)) (F.sorted[0]'(by omega)) := by
    apply F.adjacent_cone
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · exact (F.mem_sorted _).mp (List.getElem_mem (by omega))
    · have hh := List.pairwise_iff_getElem.mp hkey 0 (F.sorted.length-1) (by omega) (by omega) (by omega)
      exact fun he=>by rw [he] at hh; linarith
    · intro z hz
      exact ordered_close_adj hmin hkey z ((F.mem_sorted _).mpr hz)
  rw [lastD_index]
  simpa [he] using hclose

private theorem chain_append_close {R : PrimitiveRay→ PrimitiveRay→ Prop}
    (u v : PrimitiveRay) (xs : List PrimitiveRay)
    (h : (u::xs).IsChain R) (hl : R ((u::xs).getLastD u) v) :
    (u::xs++[v]).IsChain R := by
  induction xs generalizing u with
  | nil => exact List.isChain_cons_cons.mpr ⟨hl,by simp⟩
  | cons w ws ih =>
    have hh := List.isChain_cons_cons.mp h
    have he : (u::w::ws).getLastD u=(w::ws).getLastD w := rfl
    rw [he] at hl
    exact List.isChain_cons_cons.mpr ⟨hh.1,ih w hh.2 hl⟩

private theorem sum_curvature {R : PrimitiveRay→ PrimitiveRay→ Prop} (cf : PrimitiveRay→ℤ)
    (hcf : ∀ a b c,R a b → R b c → cf b=det a.val c.val)
    (u v : PrimitiveRay) (xs : List PrimitiveRay)
    (h : (u::xs++[v]).IsChain R) :
    curvature u.val (xs.map Subtype.val) v.val=(xs.map cf).sum := by
  induction xs generalizing u with
  | nil => rfl
  | cons w ws ih =>
    have hh := List.isChain_cons_cons.mp h
    have hn : R w (ws.headD v) := by
      cases ws with
      | nil => exact (List.isChain_cons_cons.mp hh.2).1
      | cons a as => exact (List.isChain_cons_cons.mp hh.2).1
    have hmap : (ws.map Subtype.val).headD v.val=(ws.headD v).val := by cases ws <;> rfl
    simp only [List.map_cons,curvature,List.sum_cons]
    rw [hmap,← hcf u w _ hh.1 hn,ih w hh.2]

private theorem cycle_sum {R : PrimitiveRay→ PrimitiveRay→ Prop} (cf : PrimitiveRay→ℤ)
    (hcf : ∀ a b c,R a b → R b c → cf b=det a.val c.val)
    (u : PrimitiveRay) (xs : List PrimitiveRay) (hne : xs≠[])
    (h : (u::xs).IsChain R) (hl : R ((u::xs).getLastD u) u) :
    cycleCurvature (u.val::xs.map Subtype.val)=((u::xs).map cf).sum := by
  have hh := chain_append_close u u xs h hl
  have hc := sum_curvature cf hcf u u xs hh
  have hfirst : R u (xs.headD u) := by
    cases xs with
    | nil => exact (hne rfl).elim
    | cons w ws => exact (List.isChain_cons_cons.mp h).1
  have hlast : ((u::xs).getLastD u)=(xs.getLastD u) := by cases xs <;> rfl
  rw [hlast] at hl
  have hco := hcf _ u _ hl hfirst
  have hhead : (xs.map Subtype.val).headD u.val=(xs.headD u).val := by cases xs <;> rfl
  have htail : (xs.map Subtype.val).getLastD u.val=(xs.getLastD u).val := by
    have helper (ys : List PrimitiveRay) :
      (ys.map Subtype.val).getLastD u.val=(ys.getLastD u).val := by
      induction ys with
      | nil => rfl
      | cons w ws ih =>
        cases ws <;> simp_all
    exact helper xs
  simp only [cycleCurvature,hhead,htail,hc,← hco,List.map_cons,List.sum_cons]

private theorem list_sum_toFinset {A : Type*} [DecidableEq A] (f : A→ℤ) (l : List A)
    (h : l.Nodup) : (l.map f).sum=∑ a∈ l.toFinset,f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := List.nodup_cons.mp h
    simp [List.toFinset_cons,Finset.sum_insert,hh.1,ih hh.2]

/-- The rank-two identity literally for prescribed integral coefficients
in the smooth fan wall relations, summed over the finite set of primitive
rays. This matches the quotient-star coefficient sum needed in the
weighted Ehrhart ridge calculation. -/
theorem complete_fan_wall_sum (F : GeometricFan2) (cf : PrimitiveRay→ℤ)
    (hcf : ∀ u v w : PrimitiveRay,(u,v)∈ F.cones → (v,w)∈ F.cones →
      addRay u.val w.val=scaleRay (cf v) v.val) :
    (∑ v∈ F.rays,cf v)=3*(F.rays.card:ℤ)-12 := by
  classical
  let G := F.toAngular
  obtain ⟨u,xs,he,hlen,_,hk⟩ := G.to_sorted_cycle
  have hchain := G.sorted_cones
  have hclose := G.closing_cone he
  rw [he] at hchain
  have hne : xs≠[] := by
    intro hzero
    rw [hzero] at hlen
    have hthree := G.three
    simp at hlen
    omega
  have hcc : ∀ a b c,ConeAdj G a b→ ConeAdj G b c→ cf b=det a.val c.val := by
    intro a b c h1 h2
    exact relation_coeff (G.cone_smooth _ h1) (hcf a b c h1 h2)
  have hsum := cycle_sum cf hcc u xs hne hchain hclose
  have hnd : (u::xs).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hk.imp (fun h he=>by rw [he] at h;linarith))
  have hfin : (u::xs).toFinset=F.rays := by
    ext v
    rw [List.mem_toFinset,← he]
    exact G.mem_sorted v
  have hval := geometric_rank_two_identity F
  change cycleCurvature (G.sorted.map Subtype.val)=_ at hval
  rw [he,List.map_cons,hsum,list_sum_toFinset cf _ hnd,hfin] at hval
  exact hval

end DouaiRankTwo
end

-- FanCore.lean
section
namespace DouaiStar
open DouaiRankTwo Finset

abbrev Coord (k : Nat) := Fin k ⊕ Bool
abbrev ZVec (k : Nat) := Coord k → ℤ
abbrev RVec (k : Nat) := Coord k → ℝ

def castV {k : Nat} (u : ZVec k) : RVec k := fun j=>u j

def dotZ {k : Nat} (u v : ZVec k) : ℤ := ∑ j,u j*v j

def dotR {k : Nat} (u : ZVec k) (v : RVec k) : ℝ := ∑ j,(u j:ℝ)*v j

def combo {I : Type*} {k : Nat} (rays : I→ ZVec k) (σ : Finset I) (a : I→ℝ) :
    RVec k := fun j=>∑ r∈σ,a r*(rays r j:ℝ)

def projZ {k : Nat} (u : ZVec k) : Ray := (u (.inr false),u (.inr true))
def projR {k : Nat} (v : RVec k) : RRay := (v (.inr false),v (.inr true))

def basisVec {k : Nat} (i : Fin k) : ZVec k := fun j=>if j=.inl i then 1 else 0

/-- A finite complete smooth simplicial fan in explicit integral basis
coordinates. Dual coordinate functions are the integer inverse basis
rows. The intersection condition is exactly that the overlap of two
closed cones is their common face: a ray with a positive coefficient
in one cone must belong to the other. -/
structure Fan (I : Type*) (k : Nat) [DecidableEq I] where
  ray : I→ ZVec k
  maxCones : Finset (Finset I)
  dual : Finset I→ I→ ZVec k
  card : ∀ σ∈ maxCones,σ.card=k+2
  dual_pair : ∀ σ∈ maxCones,∀ a∈σ,∀ b∈σ,
    dotZ (dual σ a) (ray b) = if a=b then 1 else 0
  reconstruct : ∀ σ∈ maxCones,∀ x : RVec k,
    combo ray σ (fun a=>dotR (dual σ a) x)=x
  complete : ∀ x : RVec k,∃ σ∈ maxCones,∃ c : I→ℝ,
    (∀ a∈σ,0≤ c a) ∧ combo ray σ c=x
  intersection : ∀ σ∈ maxCones,∀ τ∈ maxCones,∀ c d : I→ℝ,
    (∀ a∈σ,0≤ c a) → (∀ b∈τ,0≤ d b) →
    combo ray σ c=combo ray τ d → ∀ a∈σ,0< c a → a∈τ

/-- Chosen codimension-two face, in coordinates adapted to one
unimodular cone containing it. Its k generators are the first k
standard basis vectors. -/
structure Face (I : Type*) (k : Nat) [DecidableEq I] (F : Fan I k) where
  rho : Finset I
  base : Fin k→ I
  base_inj : Function.Injective base
  base_range : univ.image base=rho
  base_ray : ∀ i,F.ray (base i)=basisVec i
  containing : ∃ σ∈ F.maxCones,rho⊆σ

variable {I : Type*} [DecidableEq I] {k : Nat}

theorem dot_cast (u v : ZVec k) : dotR u (castV v)=(dotZ u v:ℝ) := by
  simp [dotR,dotZ,castV]

omit [DecidableEq I] in
theorem dot_combo (ray : I→ ZVec k) (σ : Finset I) (a : I→ℝ) (u : ZVec k) :
    dotR u (combo ray σ a)=∑ r∈σ,a r*dotR u (castV (ray r)) := by
  unfold dotR combo castV
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  ring

theorem dot_add_smul (u : ZVec k) (x y : RVec k) (c : ℝ) :
    dotR u (fun j=>x j+c*y j)=dotR u x+c*dotR u y := by
  unfold dotR
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem Fan.coeff_combo (F : Fan I k) {σ : Finset I} (hσ : σ∈ F.maxCones)
    {a : I} (ha : a∈σ) (c : I→ℝ) :
    dotR (F.dual σ a) (combo F.ray σ c)=c a := by
  rw [dot_combo]
  have h : ∀ b∈σ,c b*dotR (F.dual σ a) (castV (F.ray b))=
      if b=a then c a else 0 := by
    intro b hb
    rw [dot_cast,F.dual_pair σ hσ a ha b hb]
    by_cases he:b=a
    · subst b; simp
    · have hn:a≠ b := Ne.symm he
      simp [he,hn]
  rw [sum_congr rfl h]
  simp [ha]

theorem Face.base_mem {F : Fan I k} (R : Face I k F) (i : Fin k) : R.base i∈ R.rho := by
  rw [← R.base_range]
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem Face.mem_base {F : Fan I k} (R : Face I k F) {r : I} (hr : r∈ R.rho) :
    ∃ i,R.base i=r := by
  rw [← R.base_range] at hr
  obtain ⟨i,_,hi⟩ := mem_image.mp hr
  exact ⟨i,hi⟩

theorem Face.rho_card {F : Fan I k} (R : Face I k F) : R.rho.card=k := by
  rw [← R.base_range,card_image_of_injective _ R.base_inj,card_univ,Fintype.card_fin]

theorem Face.proj_base_zero {F : Fan I k} (R : Face I k F) {r : I} (hr : r∈ R.rho) :
    projZ (F.ray r)=(0,0) := by
  obtain ⟨i,rfl⟩ := R.mem_base hr
  simp [R.base_ray,projZ,basisVec]

theorem Face.dual_extra_annihilates {F : Fan I k} (R : Face I k F)
    {σ : Finset I} (hσ : σ∈ F.maxCones) (hrho : R.rho⊆σ)
    {a : I} (ha : a∈σ) (hna : a∉ R.rho) (i : Fin k) :
    F.dual σ a (.inl i)=0 := by
  have hb := R.base_mem i
  have hne : a≠ R.base i := fun e=>hna (e.symm ▸ hb)
  have he := F.dual_pair σ hσ a ha (R.base i) (hrho hb)
  rw [R.base_ray] at he
  have hd : dotZ (F.dual σ a) (basisVec i)=F.dual σ a (.inl i) := by
    unfold dotZ basisVec
    have hf : ∀ j : Coord k,F.dual σ a j*(if j=.inl i then 1 else 0)=
        if j=.inl i then F.dual σ a (.inl i) else 0 := by
      intro j;by_cases hj:j=.inl i<;>simp [hj]
    simp [hf]
  simpa [hd,hne] using he

theorem dotZ_proj_of_annihilates (u v : ZVec k) (h : ∀ i,u (.inl i)=0) :
    dotZ u v=u (.inr false)*(projZ v).1+u (.inr true)*(projZ v).2 := by
  unfold dotZ projZ
  rw [Fintype.sum_sum_type]
  simp [h,add_comm]

theorem Face.extra_pair {F : Fan I k} (R : Face I k F) {σ : Finset I}
    (hσ : σ∈ F.maxCones) (hrho : R.rho⊆σ) :
    ∃ a b, a≠ b ∧ a∉ R.rho ∧ b∉ R.rho ∧ σ=R.rho∪{a,b} := by
  have hc : (σ\R.rho).card=2 := by
    rw [card_sdiff_of_subset hrho,F.card σ hσ,R.rho_card]
    omega
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
  have hau : a∈σ\R.rho := by rw [he];simp
  have hbu : b∈σ\R.rho := by rw [he];simp
  refine ⟨a,b,hab,(mem_sdiff.mp hau).2,(mem_sdiff.mp hbu).2,?_⟩
  rw [← he]
  ext x
  simp only [mem_union,mem_sdiff]
  constructor
  · intro hx; by_cases he:x∈ R.rho
    · exact Or.inl he
    · exact Or.inr ⟨hx,he⟩
  · rintro (hx|⟨hx,_⟩)
    · exact hrho hx
    · exact hx

/-- For any containing cone, the two extra rays project to an integral
unimodular basis of the quotient. This is proved from duality, not
assumed as separate quotient-fan smoothness. -/
theorem Face.proj_det_unit {F : Fan I k} (R : Face I k F) {σ : Finset I}
    (hσ : σ∈ F.maxCones) (hrho : R.rho⊆σ)
    {a b : I} (hab : a≠ b) (ha : a∈σ) (hb : b∈σ)
    (hna : a∉ R.rho) (hnb : b∉ R.rho) :
    det (projZ (F.ray a)) (projZ (F.ray b))=1 ∨
    det (projZ (F.ray a)) (projZ (F.ray b))= -1 := by
  let A := projZ (F.ray a)
  let B := projZ (F.ray b)
  let C := projZ (F.dual σ a)
  let D := projZ (F.dual σ b)
  have ha0 := R.dual_extra_annihilates hσ hrho ha hna
  have hb0 := R.dual_extra_annihilates hσ hrho hb hnb
  have hAA : C.1*A.1+C.2*A.2=1 := by
    have hh := dotZ_proj_of_annihilates (F.dual σ a) (F.ray a) ha0
    rw [F.dual_pair σ hσ a ha a ha] at hh
    simpa [A,B,C,D,projZ] using hh.symm
  have hAB : C.1*B.1+C.2*B.2=0 := by
    have hh := dotZ_proj_of_annihilates (F.dual σ a) (F.ray b) ha0
    rw [F.dual_pair σ hσ a ha b hb] at hh
    simpa [A,B,C,D,projZ,hab] using hh.symm
  have hBA : D.1*A.1+D.2*A.2=0 := by
    have hh := dotZ_proj_of_annihilates (F.dual σ b) (F.ray a) hb0
    rw [F.dual_pair σ hσ b hb a ha] at hh
    simpa [A,B,C,D,projZ,hab.symm] using hh.symm
  have hBB : D.1*B.1+D.2*B.2=1 := by
    have hh := dotZ_proj_of_annihilates (F.dual σ b) (F.ray b) hb0
    rw [F.dual_pair σ hσ b hb b hb] at hh
    simpa [A,B,C,D,projZ] using hh.symm
  have he : det A B*det C D = (C.1*A.1+C.2*A.2)*(D.1*B.1+D.2*B.2)-
      (C.1*B.1+C.2*B.2)*(D.1*A.1+D.2*A.2) := by unfold det;ring
  rw [hAA,hAB,hBA,hBB] at he
  norm_num at he
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp he with h|h
  · exact Or.inl h.1
  · exact Or.inr h.1

end DouaiStar
end

-- StarBase.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

theorem finite_small {A : Type*} [DecidableEq A] (s : Finset A) (P : A→ℝ→ Prop)
    (h : ∀ a∈ s,∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0< t→ t<δ→ P a t) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0< t→ t<δ→∀ a∈ s,P a t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a s ha ih =>
    obtain ⟨d,hd,hdp⟩ := h a (mem_insert_self _ _)
    obtain ⟨e,he,hep⟩ := ih (fun b hb=>h b (mem_insert_of_mem hb))
    refine ⟨min d e,lt_min hd he,?_⟩
    intro t ht0 ht a' ha'
    rcases mem_insert.mp ha' with hEq|hMem
    · subst a'; exact hdp t ht0 (lt_of_lt_of_le ht (min_le_left _ _))
    · exact hep t ht0 (lt_of_lt_of_le ht (min_le_right _ _)) _ hMem

theorem small_neg (a b : ℝ) (ha : a<0) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0< t→ t<δ→ a+t*b<0 := by
  by_cases hb : b≤0
  · exact ⟨1,by norm_num,fun t ht0 _=> by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0.le hb]⟩
  · have hbp : 0< b := lt_of_not_ge hb
    refine ⟨(-a)/b,div_pos (by linarith) hbp,?_⟩
    intro t ht0 ht
    have hh := (lt_div_iff₀ hbp).mp ht
    linarith

theorem small_pos (a b : ℝ) (ha : 0< a) :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0< t→ t<δ→0< a+t*b := by
  obtain ⟨δ,hδ,hp⟩ := small_neg (-a) (-b) (by linarith)
  exact ⟨δ,hδ,fun t ht0 ht=>by have hh := hp t ht0 ht;linarith⟩

def Face.starCones {F : Fan I k} (R : Face I k F) : Finset (Finset I) :=
  F.maxCones.filter (fun σ=>R.rho⊆σ)

def Face.starRays {F : Fan I k} (R : Face I k F) : Finset I :=
  (R.starCones.biUnion id)\R.rho

theorem Face.starCone_mem {F : Fan I k} (R : Face I k F) {σ : Finset I} :
    σ∈ R.starCones ↔ σ∈ F.maxCones ∧ R.rho⊆σ := by simp [Face.starCones]

theorem Face.starRay_mem {F : Fan I k} (R : Face I k F) {a : I} :
    a∈ R.starRays ↔ a∉ R.rho ∧ ∃ σ∈ R.starCones,a∈σ := by
  simp [Face.starRays,and_comm]

theorem Face.extras_mem {F : Fan I k} (R : Face I k F) {σ : Finset I}
    (hσ : σ∈ R.starCones) {a : I} (ha : a∈σ) (hna : a∉ R.rho) : a∈ R.starRays :=
  R.starRay_mem.mpr ⟨hna,σ,hσ,ha⟩

theorem Face.starRay_primitive {F : Fan I k} (R : Face I k F) {a : I} (ha : a∈ R.starRays) :
    Primitive (projZ (F.ray a)) := by
  obtain ⟨hna,σ,hσ,haσ⟩ := R.starRay_mem.mp ha
  have hstar := R.starCone_mem.mp hσ
  obtain ⟨b,c,hbc,hnb,hnc,hσeq⟩ := R.extra_pair hstar.1 hstar.2
  have hcase : a=b∨ a=c := by
    rw [hσeq] at haσ
    simpa [hna] using haσ
  have hbσ : b∈σ := by rw [hσeq];simp
  have hcσ : c∈σ := by rw [hσeq];simp
  have hd := R.proj_det_unit hstar.1 hstar.2 hbc hbσ hcσ hnb hnc
  rcases hd with hd|hd
  · rcases hcase with rfl|rfl
    · exact primitive_left hd
    · exact primitive_right hd
  · have hd' : det (projZ (F.ray c)) (projZ (F.ray b))=1 := by rw [det_antisymm,hd];decide
    rcases hcase with rfl|rfl
    · exact primitive_right hd'
    · exact primitive_left hd'

def Face.point {F : Fan I k} (R : Face I k F) : RVec k :=
  combo F.ray R.rho (fun _=>1)

theorem Face.point_as_combo {F : Fan I k} (R : Face I k F) {σ:Finset I}
    (hσ : R.rho⊆σ) :
    combo F.ray σ (fun r=>if r∈ R.rho then 1 else 0)=R.point := by
  unfold Face.point
  ext j
  unfold combo
  have he : ∀ r∈σ,(if r∈ R.rho then (1:ℝ) else 0)*(F.ray r j:ℝ)=
    if r∈ R.rho then (1:ℝ)*(F.ray r j:ℝ) else 0 := by
    intro r _
    by_cases hm:r∈ R.rho<;>simp [hm]
  rw [sum_congr rfl he,← sum_filter]
  have hf : σ.filter (fun r=>r∈ R.rho)=R.rho := by ext r; simp only [mem_filter]; exact ⟨And.right,fun h=>⟨hσ h,h⟩⟩
  rw [hf]

theorem Face.point_coeff {F : Fan I k} (R : Face I k F) {σ:Finset I}
    (hσ : σ∈ F.maxCones) (hrho : R.rho⊆σ) {r:I} (hr : r∈σ) :
    dotR (F.dual σ r) R.point=if r∈ R.rho then 1 else 0 := by
  rw [← R.point_as_combo hrho,F.coeff_combo hσ hr]

theorem Face.point_proj_zero {F : Fan I k} (R : Face I k F) : projR R.point=(0,0) := by
  apply Prod.ext <;> unfold projR Face.point combo
  · change (∑ r∈ R.rho,(1:ℝ)*(F.ray r (.inr false):ℝ))=0
    apply sum_eq_zero
    intro r hr
    have h := congrArg Prod.fst (R.proj_base_zero hr)
    change F.ray r (.inr false)=0 at h
    simp [h]
  · change (∑ r∈ R.rho,(1:ℝ)*(F.ray r (.inr true):ℝ))=0
    apply sum_eq_zero
    intro r hr
    have h := congrArg Prod.snd (R.proj_base_zero hr)
    change F.ray r (.inr true)=0 at h
    simp [h]

/-- The relative-interior point of the chosen face belongs only to
maximal cones containing that face. A non-containing maximal cone
has a strictly negative dual coordinate there. -/
theorem Face.negative_outside {F : Fan I k} (R : Face I k F) {σ:Finset I}
    (hσ : σ∈ F.maxCones) (hbad : ¬R.rho⊆σ) :
    ∃ r∈σ,dotR (F.dual σ r) R.point<0 := by
  by_contra! hn
  obtain ⟨τ,hτ,hρτ⟩ := R.containing
  have hEq : combo F.ray τ (fun r=>if r∈ R.rho then 1 else 0)=
      combo F.ray σ (fun r=>dotR (F.dual σ r) R.point) := by
    rw [R.point_as_combo hρτ,F.reconstruct σ hσ]
  have hnn : ∀ r∈τ,0≤(if r∈ R.rho then (1:ℝ) else 0) := by intro r _;split<;>norm_num
  apply hbad
  intro r hr
  exact F.intersection τ hτ σ hσ _ _ hnn hn hEq r (hρτ hr) (by simp [hr])

/-- For any real direction, move a sufficiently small distance from a
relative-interior point of ρ. Completeness picks a cone in the star.
This finite perturbation avoids assuming quotient-star completeness. -/
theorem Face.star_covers_perturbation {F : Fan I k} (R : Face I k F) (x : RVec k) :
    ∃ t:ℝ,0< t ∧ ∃ σ∈ R.starCones, ∃ c : I→ℝ, (∀ a∈σ,0≤ c a) ∧
      combo F.ray σ c=(fun j=>R.point j+t*x j) := by
  classical
  let bad := F.maxCones.filter (fun σ=>¬R.rho⊆σ)
  have hlocal : ∀ σ∈ bad,∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0< t→ t<δ→
      ∃ r∈σ,dotR (F.dual σ r) (fun j=>R.point j+t*x j)<0 := by
    intro σ hσ
    have hh := mem_filter.mp hσ
    obtain ⟨r,hr,hneg⟩ := R.negative_outside hh.1 hh.2
    obtain ⟨δ,hδ,hp⟩ := small_neg _ (dotR (F.dual σ r) x) hneg
    refine ⟨δ,hδ,fun t ht0 ht=>⟨r,hr,?_⟩⟩
    rw [dot_add_smul]
    exact hp t ht0 ht
  obtain ⟨δ,hδ,hbad⟩ := finite_small bad _ hlocal
  let t : ℝ := δ/2
  have ht0 : 0< t := by dsimp [t];linarith
  have htδ : t<δ := by dsimp [t];linarith
  obtain ⟨σ,hσ,c,hcn,hce⟩ := F.complete (fun j=>R.point j+t*x j)
  have hrho : R.rho⊆σ := by
    by_contra hnot
    have hb : σ∈ bad := mem_filter.mpr ⟨hσ,hnot⟩
    obtain ⟨r,hr,hn⟩ := hbad t ht0 htδ σ hb
    rw [← hce,F.coeff_combo hσ hr] at hn
    exact not_lt_of_ge (hcn r hr) hn
  exact ⟨t,ht0,σ,R.starCone_mem.mpr ⟨hσ,hrho⟩,c,hcn,hce⟩

end DouaiStar
end

-- StarProj.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

def lift2 {k : Nat} (x : RRay) : RVec k :=
  Sum.elim (fun _=>0) (fun b=>if b then x.2 else x.1)

theorem proj_lift2 {k : Nat} (x : RRay) : projR (lift2 (k:=k) x)=x := by
  apply Prod.ext <;> simp [projR,lift2]

theorem proj_castV (z : ZVec k) : projR (castV z)=castRay (projZ z) := rfl

theorem proj_perturb (p x : RVec k) (t:ℝ) :
    projR (fun j=>p j+t*x j)=addR (projR p) (scaleR t (projR x)) := rfl

theorem Face.proj_combo_pair {F : Fan I k} (R : Face I k F)
    {σ : Finset I} {a b : I} (hna:a∉ R.rho) (hnb:b∉ R.rho) (hab:a≠ b)
    (he:σ=R.rho∪{a,b}) (c:I→ℝ) :
    projR (combo F.ray σ c)=addR (scaleR (c a) (castRay (projZ (F.ray a))))
      (scaleR (c b) (castRay (projZ (F.ray b)))) := by
  have hdis : Disjoint R.rho ({a,b}:Finset I) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hy with he|he
    · subst x; exact hna hx
    · simp only [mem_singleton] at he; subst x; exact hnb hx
  have hz (j:Bool) : (∑ r∈ R.rho,c r*(F.ray r (.inr j):ℝ))=0 := by
    apply sum_eq_zero
    intro r hr
    have h := R.proj_base_zero hr
    cases j
    · have hh := congrArg Prod.fst h
      change F.ray r (.inr false)=0 at hh
      simp [hh]
    · have hh := congrArg Prod.snd h
      change F.ray r (.inr true)=0 at hh
      simp [hh]
  subst σ
  apply Prod.ext <;> simp only [projR,combo,addR,scaleR,castRay,projZ]
  · rw [sum_union hdis,hz false,sum_pair hab]
    ring
  · rw [sum_union hdis,hz true,sum_pair hab]
    ring

/-- Projection of the star covers the actual real quotient plane, as
proved by the finite perturbation argument and normalization by t. -/
theorem Face.projected_cover {F : Fan I k} (R : Face I k F) (x : RRay) :
    ∃ σ∈ R.starCones,∃ a b : I,a≠ b ∧ a∉ R.rho ∧ b∉ R.rho ∧
      σ=R.rho∪{a,b} ∧ ∃ α β : ℝ,0≤α ∧ 0≤β ∧
        x=addR (scaleR α (castRay (projZ (F.ray a))))
          (scaleR β (castRay (projZ (F.ray b)))) := by
  obtain ⟨t,ht,σ,hσ,c,hcn,hce⟩ := R.star_covers_perturbation (lift2 x)
  have hs := R.starCone_mem.mp hσ
  obtain ⟨a,b,hab,hna,hnb,he⟩ := R.extra_pair hs.1 hs.2
  have ha : a∈σ := by rw [he];simp
  have hb : b∈σ := by rw [he];simp
  have hproj := congrArg projR hce
  rw [R.proj_combo_pair hna hnb hab he,proj_perturb,R.point_proj_zero,proj_lift2] at hproj
  refine ⟨σ,hσ,a,b,hab,hna,hnb,he,c a/t,c b/t,
    div_nonneg (hcn a ha) ht.le,div_nonneg (hcn b hb) ht.le,?_⟩
  apply Prod.ext
  · have hh := congrArg Prod.fst hproj
    simp [addR,scaleR] at hh ⊢
    field_simp [ne_of_gt ht]
    linarith
  · have hh := congrArg Prod.snd hproj
    simp [addR,scaleR] at hh ⊢
    field_simp [ne_of_gt ht]
    linarith

theorem dotR_proj_of_annihilates (u : ZVec k) (v : RVec k)
    (h : ∀ i,u (.inl i)=0) :
    dotR u v=(u (.inr false):ℝ)*(projR v).1+(u (.inr true):ℝ)*(projR v).2 := by
  unfold dotR projR
  rw [Fintype.sum_sum_type]
  simp [h,add_comm]

/-- A quotient vector lying in a projected cone has nonnegative dual
coordinates at its two extra rays. This also applies to any extra
row, whether the original point was in that cone or not. -/
theorem Face.extra_dot_nonneg {F : Fan I k} (R : Face I k F)
    {σ : Finset I} (hσ : σ∈ F.maxCones) (hrho : R.rho⊆σ)
    {a b r z : I} (ha:a∈σ) (hb:b∈σ) (hr:r∈σ) (hnr:r∉ R.rho)
    (α β : ℝ) (hα : 0≤α) (hβ : 0≤β)
    (hq : castRay (projZ (F.ray z))=
      addR (scaleR α (castRay (projZ (F.ray a)))) (scaleR β (castRay (projZ (F.ray b))))) :
    0≤ dotR (F.dual σ r) (castV (F.ray z)) := by
  have h0 := R.dual_extra_annihilates hσ hrho hr hnr
  have hlin : dotR (F.dual σ r) (castV (F.ray z))=
      α*dotR (F.dual σ r) (castV (F.ray a))+
      β*dotR (F.dual σ r) (castV (F.ray b)) := by
    rw [dotR_proj_of_annihilates _ _ h0,dotR_proj_of_annihilates _ _ h0,
      dotR_proj_of_annihilates _ _ h0]
    simp only [proj_castV]
    rw [hq]
    unfold addR scaleR
    ring
  have hda : dotR (F.dual σ r) (castV (F.ray a))=(if r=a then 1 else 0) := by
    rw [dot_cast,F.dual_pair σ hσ r hr a ha]
    split<;>norm_num
  have hdb : dotR (F.dual σ r) (castV (F.ray b))=(if r=b then 1 else 0) := by
    rw [dot_cast,F.dual_pair σ hσ r hr b hb]
    split<;>norm_num
  rw [hlin,hda,hdb]
  split<;>split<;>simp [hα,hβ,add_nonneg]

/-- Key intersection lemma: if a surviving star ray projects into the
closed projected cone σ, that original ray itself is a generator of σ.
Use p+εz with p interior to ρ to lift the intersection. -/
theorem Face.projected_ray_mem {F : Fan I k} (R : Face I k F)
    {σ : Finset I} (hσ : σ∈ R.starCones) {a b z : I}
    (ha:a∈σ) (hb:b∈σ) (hz:z∈ R.starRays)
    (α β : ℝ) (hα : 0≤α) (hβ : 0≤β)
    (hq : castRay (projZ (F.ray z))=
      addR (scaleR α (castRay (projZ (F.ray a)))) (scaleR β (castRay (projZ (F.ray b))))) :
    z∈σ := by
  classical
  have hs := R.starCone_mem.mp hσ
  obtain ⟨hnz,τ,hτ,hzτ⟩ := R.starRay_mem.mp hz
  have ht := R.starCone_mem.mp hτ
  have hlocal : ∀ r∈ R.rho,∃ δ:ℝ,0<δ ∧ ∀ e:ℝ,0< e→ e<δ→
      0<1+e*dotR (F.dual σ r) (castV (F.ray z)) := by
    intro r hr
    exact small_pos 1 _ (by norm_num)
  obtain ⟨δ,hδ,hsmall⟩ := finite_small R.rho _ hlocal
  let e : ℝ := δ/2
  have he0 : 0< e := by dsimp [e];linarith
  have heδ : e<δ := by dsimp [e];linarith
  let x : RVec k := fun j=>R.point j+e*castV (F.ray z) j
  let c : I→ℝ := fun r=>dotR (F.dual τ r) x
  let d : I→ℝ := fun r=>dotR (F.dual σ r) x
  have hcn : ∀ r∈τ,0≤ c r := by
    intro r hr
    have hp : c r=(if r∈ R.rho then 1 else 0)+e*(if r=z then 1 else 0) := by
      unfold c x
      rw [dot_add_smul,R.point_coeff ht.1 ht.2 hr,dot_cast,F.dual_pair τ ht.1 r hr z hzτ]
      split<;>split<;>simp
    rw [hp]
    split<;>split<;>simp<;>linarith
  have hcz : 0< c z := by
    unfold c x
    rw [dot_add_smul,R.point_coeff ht.1 ht.2 hzτ,dot_cast,F.dual_pair τ ht.1 z hzτ z hzτ]
    simp [hnz,he0]
  have hdn : ∀ r∈σ,0≤ d r := by
    intro r hr
    unfold d x
    rw [dot_add_smul,R.point_coeff hs.1 hs.2 hr]
    by_cases hmem:r∈ R.rho
    · rw [if_pos hmem]
      exact (hsmall e he0 heδ r hmem).le
    · rw [if_neg hmem,zero_add]
      exact mul_nonneg he0.le (R.extra_dot_nonneg hs.1 hs.2 ha hb hr hmem α β hα hβ hq)
  have heq : combo F.ray τ c=combo F.ray σ d := by
    unfold c d
    rw [F.reconstruct τ ht.1,F.reconstruct σ hs.1]
  exact F.intersection τ ht.1 σ hs.1 c d hcn hdn heq z hzτ hcz

end DouaiStar
end

-- Quotient.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

theorem Face.starProj_injective {F : Fan I k} (R : Face I k F)
    {a b : I} (ha:a∈ R.starRays) (hb:b∈ R.starRays)
    (he:projZ (F.ray a)=projZ (F.ray b)) : a=b := by
  obtain ⟨hnb,σ,hσ,hbσ⟩ := R.starRay_mem.mp hb
  have haσ := R.projected_ray_mem hσ hbσ hbσ ha 1 0 (by norm_num) (by norm_num)
    (by simp [he,addR,scaleR])
  have hna := (R.starRay_mem.mp ha).1
  by_contra hne
  have hs := R.starCone_mem.mp hσ
  have hd := R.proj_det_unit hs.1 hs.2 hne haσ hbσ hna hnb
  rw [he,det_self] at hd
  norm_num at hd

theorem Face.projected_no_inner {F : Fan I k} (R : Face I k F)
    {σ:Finset I} (hσ:σ∈ R.starCones) {a b z:I}
    (hab:a≠ b) (hna:a∉ R.rho) (hnb:b∉ R.rho) (hσeq:σ=R.rho∪{a,b})
    (hz:z∈ R.starRays) (α β:ℝ) (hα:0<α) (hβ:0<β)
    (hq : castRay (projZ (F.ray z))=
      addR (scaleR α (castRay (projZ (F.ray a)))) (scaleR β (castRay (projZ (F.ray b))))) :
    False := by
  have haσ : a∈σ := by rw [hσeq];simp
  have hbσ : b∈σ := by rw [hσeq];simp
  have hzσ := R.projected_ray_mem hσ haσ hbσ hz α β hα.le hβ.le hq
  rw [hσeq] at hzσ
  have hnz := (R.starRay_mem.mp hz).1
  have hcase : z=a∨ z=b := by simpa [hnz] using hzσ
  have hs := R.starCone_mem.mp hσ
  have hd := R.proj_det_unit hs.1 hs.2 hab haσ hbσ hna hnb
  let A := castRay (projZ (F.ray a))
  let B := castRay (projZ (F.ray b))
  have hdet : detR A B=1∨ detR A B= -1 := by
    change detR (castRay (projZ (F.ray a))) (castRay (projZ (F.ray b)))=1∨
      detR (castRay (projZ (F.ray a))) (castRay (projZ (F.ray b)))= -1 
    simp only [cast_det]
    rcases hd with h|h<;>simp [h]
  have hsame : ∀ u:RRay,detR u u=0 := by intro u;unfold detR;ring
  rcases hcase with rfl|rfl
  · have hh := congrArg (detR A) hq
    change detR A A=detR A (addR (scaleR α A) (scaleR β B)) at hh
    rw [hsame,detR_combo_left] at hh
    rcases hdet with h|h <;> rw [h] at hh <;> linarith
  · have hh := congrArg (fun x=>detR x B) hq
    change detR B B=detR (addR (scaleR α A) (scaleR β B)) B at hh
    rw [hsame,detR_combo_right] at hh
    rcases hdet with h|h <;> rw [h] at hh <;> linarith

def Face.toQRay {F : Fan I k} (R : Face I k F) (a : {i // i∈ R.starRays}) : PrimitiveRay :=
  ⟨projZ (F.ray a.val),R.starRay_primitive a.property⟩

theorem Face.toQRay_injective {F : Fan I k} (R : Face I k F) :
    Function.Injective R.toQRay := by
  intro a b h
  exact Subtype.ext (R.starProj_injective a.property b.property (congrArg Subtype.val h))

noncomputable def Face.qRays {F : Fan I k} (R : Face I k F) : Finset PrimitiveRay :=
  R.starRays.attach.image R.toQRay

noncomputable def Face.qPairs {F : Fan I k} (R : Face I k F) :
    Finset ({i // i∈ R.starRays}×{i // i∈ R.starRays}) := by
  classical
  exact (R.starRays.attach.product R.starRays.attach).filter fun p=>
    (∃ σ∈ R.starCones,σ=R.rho∪{p.1.val,p.2.val}) ∧
    det (projZ (F.ray p.1.val)) (projZ (F.ray p.2.val))=1

noncomputable def Face.qCones {F : Fan I k} (R : Face I k F) : Finset (PrimitiveRay×PrimitiveRay) :=
  R.qPairs.image fun p=>(R.toQRay p.1,R.toQRay p.2)

theorem Face.mem_qRays {F : Fan I k} (R : Face I k F) (a : {i // i∈ R.starRays}) :
    R.toQRay a∈ R.qRays := by simp [Face.qRays]

theorem Face.qRay_count {F : Fan I k} (R : Face I k F) : R.qRays.card=R.starRays.card := by
  classical
  rw [Face.qRays,card_image_of_injective _ R.toQRay_injective,card_attach]

theorem Face.qCone_mem {F : Fan I k} (R : Face I k F) (a b : {i // i∈ R.starRays})
    (hσ : ∃ σ∈ R.starCones,σ=R.rho∪{a.val,b.val})
    (hd : det (projZ (F.ray a.val)) (projZ (F.ray b.val))=1) :
    (R.toQRay a,R.toQRay b)∈ R.qCones := by
  apply mem_image.mpr
  refine ⟨(a,b),?_,rfl⟩
  apply mem_filter.mpr
  exact ⟨by simp, hσ, hd⟩

theorem Face.qCone_data {F : Fan I k} (R : Face I k F) {p : PrimitiveRay×PrimitiveRay}
    (hp : p∈ R.qCones) :
    ∃ a b : {i // i∈ R.starRays},p=(R.toQRay a,R.toQRay b) ∧
      (∃ σ∈ R.starCones,σ=R.rho∪{a.val,b.val}) ∧
      det (projZ (F.ray a.val)) (projZ (F.ray b.val))=1 := by
  obtain ⟨q,hq,h⟩ := mem_image.mp hp
  have hh := mem_filter.mp (show q∈ R.qPairs from hq)
  exact ⟨q.1,q.2,h.symm,hh.2.1,hh.2.2⟩

theorem Face.qCone_endpoints {F : Fan I k} (R : Face I k F) {p : PrimitiveRay×PrimitiveRay}
    (hp : p∈ R.qCones) : p.1∈ R.qRays ∧ p.2∈ R.qRays := by
  obtain ⟨a,b,rfl,hσ,hd⟩ := R.qCone_data hp
  exact ⟨R.mem_qRays a,R.mem_qRays b⟩

theorem Face.qCone_smooth {F : Fan I k} (R : Face I k F) {p : PrimitiveRay×PrimitiveRay}
    (hp : p∈ R.qCones) : det p.1.val p.2.val=1 := by
  obtain ⟨a,b,rfl,hσ,hd⟩ := R.qCone_data hp
  exact hd

theorem Face.qCone_no_ray {F : Fan I k} (R : Face I k F) {p : PrimitiveRay×PrimitiveRay}
    (hp:p∈ R.qCones) {z:PrimitiveRay} (hz:z∈ R.qRays) :
    ¬∃ α β:ℝ,0<α ∧ 0<β ∧
      castRay z.val=addR (scaleR α (castRay p.1.val)) (scaleR β (castRay p.2.val)) := by
  obtain ⟨a,b,rfl,hσ,hd⟩ := R.qCone_data hp
  obtain ⟨zi,hzi,rfl⟩ := mem_image.mp hz
  obtain ⟨σ,hσ,hσeq⟩ := hσ
  have hna := (R.starRay_mem.mp a.property).1
  have hnb := (R.starRay_mem.mp b.property).1
  have hab : a.val≠ b.val := by intro h;rw [h,det_self] at hd;norm_num at hd
  rintro ⟨α,β,hα,hβ,hq⟩
  exact R.projected_no_inner hσ hab hna hnb hσeq zi.property α β hα hβ hq

theorem Face.qCone_cover {F : Fan I k} (R : Face I k F) (x : RRay) :
    ∃ p∈ R.qCones,∃ α β:ℝ,0≤α ∧ 0≤β ∧
      x=addR (scaleR α (castRay p.1.val)) (scaleR β (castRay p.2.val)) := by
  obtain ⟨σ,hσ,a,b,hab,hna,hnb,hσeq,α,β,hα,hβ,hx⟩ := R.projected_cover x
  have haσ : a∈σ := by rw [hσeq];simp
  have hbσ : b∈σ := by rw [hσeq];simp
  let a' : {i // i∈ R.starRays} := ⟨a,R.extras_mem hσ haσ hna⟩
  let b' : {i // i∈ R.starRays} := ⟨b,R.extras_mem hσ hbσ hnb⟩
  have hs := R.starCone_mem.mp hσ
  rcases R.proj_det_unit hs.1 hs.2 hab haσ hbσ hna hnb with hd|hd
  · exact ⟨(R.toQRay a',R.toQRay b'),R.qCone_mem a' b' ⟨σ,hσ,hσeq⟩ hd,α,β,hα,hβ,hx⟩
  · have hdet : det (projZ (F.ray b)) (projZ (F.ray a))=1 := by rw [det_antisymm,hd];decide
    have hσeq' : σ=R.rho∪{b,a} := by rw [hσeq,Finset.pair_comm]
    refine ⟨(R.toQRay b',R.toQRay a'),R.qCone_mem b' a' ⟨σ,hσ,hσeq'⟩ hdet,β,α,hβ,hα,?_⟩
    simpa [Face.toQRay,a',b',addR,add_comm] using hx

end DouaiStar
end

-- QuotFan.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- A complete real fan with positively oriented unit cones has at least
three rays; this follows from coverage alone. -/
theorem complete_rays_three (rays : Finset PrimitiveRay) (cones : Finset (PrimitiveRay×PrimitiveRay))
    (hend : ∀ p∈ cones,p.1∈ rays ∧ p.2∈ rays)
    (hd : ∀ p∈ cones,det p.1.val p.2.val=1)
    (hc : ∀ x:RRay,x≠(0,0)→∃ p∈ cones,∃ a b:ℝ,0≤ a ∧ 0≤ b ∧
      x=addR (scaleR a (castRay p.1.val)) (scaleR b (castRay p.2.val))) :
    3≤ rays.card := by
  classical
  obtain ⟨p,hp,_,_,_,_,_⟩ := hc (1,0) (by norm_num)
  let u := p.1
  let v := p.2
  have huv : det u.val v.val=1 := hd p hp
  have hne : u≠ v := by intro he;rw [he,det_self] at huv;norm_num at huv
  have he : ({u,v}:Finset PrimitiveRay)⊆ rays := by
    intro a ha
    obtain h|h := mem_insert.mp ha
    · subst a; exact (hend p hp).1
    · simp only [mem_singleton] at h;subst a;exact (hend p hp).2
  by_contra! hcard
  have hcards : rays={u,v} := by
    symm
    apply eq_of_subset_of_card_le he
    rw [card_pair hne]
    omega
  let x : RRay := scaleR (-1) (castRay u.val)
  have hdx : detR x (castRay v.val)= -1 := by
    change detR (scaleR (-1) (castRay u.val)) (castRay v.val)= -1
    unfold scaleR detR
    have hh : detR (castRay u.val) (castRay v.val)=1 := by rw [cast_det,huv];norm_num
    unfold detR at hh
    simp
    linarith
  have hx : x≠(0,0) := by
    intro he
    rw [he] at hdx
    simp [detR] at hdx
  obtain ⟨q,hq,a,b,ha,hb,hqeq⟩ := hc x hx
  have hqa := (hend q hq).1
  have hqb := (hend q hq).2
  rw [hcards] at hqa hqb
  have ha' : q.1=u∨ q.1=v := by simpa using hqa
  have hb' : q.2=u∨ q.2=v := by simpa using hqb
  have hdetq := hd q hq
  have hpair : q=(u,v) := by
    rcases ha' with ha'|ha'<;>rcases hb' with hb'|hb'
    · rw [ha',hb',det_self] at hdetq;norm_num at hdetq
    · exact Prod.ext ha' hb'
    · rw [ha',hb',det_antisymm v.val u.val,huv] at hdetq;norm_num at hdetq
    · rw [ha',hb',det_self] at hdetq;norm_num at hdetq
  rw [hpair] at hqeq
  have hrel := congrArg (fun y=>detR y (castRay v.val)) hqeq
  change detR x (castRay v.val)=detR (addR (scaleR a (castRay u.val))
      (scaleR b (castRay v.val))) (castRay v.val) at hrel
  rw [hdx,detR_combo_right,cast_det,huv] at hrel
  norm_num at hrel
  linarith

/-- The star of a codimension-two face is a complete geometric smooth
rank-two fan in the quotient coordinates. All properties are derived
from the original finite complete smooth fan data. -/
noncomputable def Face.quotientFan {F : Fan I k} (R : Face I k F) : GeometricFan2 where
  rays := R.qRays
  cones := R.qCones
  three := complete_rays_three R.qRays R.qCones
    (fun _ h=>R.qCone_endpoints h) (fun _ h=>R.qCone_smooth h) (fun x _=>R.qCone_cover x)
  cone_endpoints := fun _ h=>R.qCone_endpoints h
  cone_smooth := fun _ h=>R.qCone_smooth h
  cone_no_ray := fun _ h _ hz=>R.qCone_no_ray h hz
  complete := fun x _=>R.qCone_cover x

end DouaiStar
end

-- StarWall.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- Integral wall relation in original lattice coordinates. For a fixed
codim-2 face, b denotes the extra ray of the wall ρ∪{b}; a,c are the extra
rays of the neighboring maximal cones. -/
def Face.WallRelations {F : Fan I k} (R : Face I k F) (cf : I→ I→ℤ) : Prop :=
  ∀ a b c : {i // i∈ R.starRays},
      (R.toQRay a,R.toQRay b)∈ R.qCones →
      (R.toQRay b,R.toQRay c)∈ R.qCones →
      ∀ j:Coord k, F.ray a.val j+F.ray c.val j =
        ∑ r∈ insert b.val R.rho, cf b.val r*F.ray r j

theorem Face.wall_projection {F : Fan I k} (R : Face I k F) (cf : I→ I→ℤ)
    (hcf : R.WallRelations cf)
    (a b c : {i // i∈ R.starRays})
    (h1 : (R.toQRay a,R.toQRay b)∈ R.qCones)
    (h2 : (R.toQRay b,R.toQRay c)∈ R.qCones) :
    addRay (R.toQRay a).val (R.toQRay c).val =
      scaleRay (cf b.val b.val) (R.toQRay b).val := by
  have hn := (R.starRay_mem.mp b.property).1
  have hzero (j:Bool) :
      (∑ r∈ R.rho, cf b.val r*F.ray r (.inr j))=0 := by
    apply sum_eq_zero
    intro r hr
    have hz := R.proj_base_zero hr
    cases j
    · have hh := congrArg Prod.fst hz
      change F.ray r (.inr false)=0 at hh
      simp [hh]
    · have hh := congrArg Prod.snd hz
      change F.ray r (.inr true)=0 at hh
      simp [hh]
  apply Prod.ext
  · have hh := hcf a b c h1 h2 (.inr false)
    rw [sum_insert hn,hzero false,add_zero] at hh
    exact hh
  · have hh := hcf a b c h1 h2 (.inr true)
    rw [sum_insert hn,hzero true,add_zero] at hh
    exact hh

noncomputable def Face.qCoeff {F : Fan I k} (R : Face I k F) (cf : I→ I→ℤ)
    (r : PrimitiveRay) : ℤ := by
  classical
  exact if h : ∃ i:{i // i∈ R.starRays},R.toQRay i=r then
    let i := Classical.choose h
    cf i.val i.val else 0

theorem Face.qCoeff_ray {F : Fan I k} (R : Face I k F) (cf : I→ I→ℤ)
    (a : {i // i∈ R.starRays}) : R.qCoeff cf (R.toQRay a)=cf a.val a.val := by
  classical
  let h : ∃ i:{i // i∈ R.starRays},R.toQRay i=R.toQRay a := ⟨a,rfl⟩
  unfold Face.qCoeff
  rw [dif_pos h]
  have he := R.toQRay_injective (Classical.choose_spec h)
  simp [he]

theorem Face.q_wall_relations {F : Fan I k} (R : Face I k F) (cf : I→ I→ℤ)
    (hcf : R.WallRelations cf) :
    ∀ u v w : PrimitiveRay,(u,v)∈ R.qCones → (v,w)∈ R.qCones →
      addRay u.val w.val=scaleRay (R.qCoeff cf v) v.val := by
  intro u v w h1 h2
  obtain ⟨a,b,hab,_,_⟩ := R.qCone_data h1
  obtain ⟨c,d,hcd,_,_⟩ := R.qCone_data h2
  have hu : u=R.toQRay a := congrArg Prod.fst hab
  have hv : v=R.toQRay b := congrArg Prod.snd hab
  have hvc : v=R.toQRay c := congrArg Prod.fst hcd
  have hw : w=R.toQRay d := congrArg Prod.snd hcd
  have hbc : b=c := R.toQRay_injective (hv.symm.trans hvc)
  subst c
  rw [hu,hv] at h1
  rw [hv,hw] at h2
  rw [hu,hv,hw,R.qCoeff_ray]
  exact R.wall_projection cf hcf a b d h1 h2

/-- The quotient-star identity with coefficients taken from the original
all-dimensional smooth fan's integral wall relations. -/
theorem Face.wall_sum {F : Fan I k} (R : Face I k F) (cf : I→ I→ℤ)
    (hcf : R.WallRelations cf) :
    (∑ b∈ R.starRays, cf b b)=3*(R.starRays.card:ℤ)-12 := by
  classical
  have h := complete_fan_wall_sum R.quotientFan (R.qCoeff cf) (R.q_wall_relations cf hcf)
  change (∑ v∈ R.qRays,R.qCoeff cf v)=3*(R.qRays.card:ℤ)-12 at h
  rw [R.qRay_count] at h
  unfold Face.qRays at h
  rw [sum_image (fun a _ b _ he=>R.toQRay_injective he)] at h
  simp only [R.qCoeff_ray] at h
  rw [sum_attach R.starRays (fun b=>cf b b)] at h
  exact h

end DouaiStar
end

-- Rebase.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- Labelled unimodular coordinate frame obtained from a maximal cone. -/
structure Frame (F : Fan I k) where
  sigma : Finset I
  present : sigma∈ F.maxCones
  label : Coord k→ I
  label_inj : Function.Injective label
  image_eq : univ.image label=sigma

theorem Frame.label_mem {F : Fan I k} (B : Frame F) (j : Coord k) : B.label j∈ B.sigma := by
  rw [← B.image_eq]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem Frame.sum_label {F : Fan I k} (B : Frame F) (f : I→ℝ) :
    (∑ j,f (B.label j))=∑ r∈ B.sigma,f r := by
  rw [← B.image_eq,sum_image (fun _ _ _ _ he=>B.label_inj he)]

def Frame.forwardZ {F : Fan I k} (B : Frame F) (z : ZVec k) : ZVec k :=
  fun j=>dotZ (F.dual B.sigma (B.label j)) z

def Frame.forwardR {F : Fan I k} (B : Frame F) (x : RVec k) : RVec k :=
  fun j=>dotR (F.dual B.sigma (B.label j)) x

def Frame.backR {F : Fan I k} (B : Frame F) (x : RVec k) : RVec k :=
  fun j=>∑ p,x p*(F.ray (B.label p) j:ℝ)

theorem Frame.forward_cast {F : Fan I k} (B : Frame F) (z : ZVec k) :
    castV (B.forwardZ z)=B.forwardR (castV z) := by
  ext j
  exact (dot_cast _ _).symm

theorem Frame.back_forward {F : Fan I k} (B : Frame F) (x : RVec k) :
    B.backR (B.forwardR x)=x := by
  ext j
  unfold Frame.backR Frame.forwardR
  calc
    _ = ∑ r∈ B.sigma,dotR (F.dual B.sigma r) x*(F.ray r j:ℝ) :=
      B.sum_label (fun r=>dotR (F.dual B.sigma r) x*(F.ray r j:ℝ))
    _ = x j := congrFun (F.reconstruct B.sigma B.present x) j

theorem Frame.forward_back {F : Fan I k} (B : Frame F) (x : RVec k) :
    B.forwardR (B.backR x)=x := by
  classical
  ext j
  unfold Frame.forwardR Frame.backR
  have hlin : dotR (F.dual B.sigma (B.label j)) (fun j'=>∑ p,
      x p*(F.ray (B.label p) j':ℝ))=
      ∑ p,x p*dotR (F.dual B.sigma (B.label j)) (castV (F.ray (B.label p))) := by
    unfold dotR castV
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro i _
    ring
  rw [hlin]
  have he : ∀ p:Coord k,x p*dotR (F.dual B.sigma (B.label j)) (castV (F.ray (B.label p)))=
      if p=j then x j else 0 := by
    intro p
    rw [dot_cast,F.dual_pair B.sigma B.present (B.label j) (B.label_mem j) (B.label p) (B.label_mem p)]
    by_cases hp:p=j
    · subst p; simp
    · have hn : B.label j≠ B.label p := fun h=>hp (B.label_inj h.symm)
      simp [hp,hn]
  rw [sum_congr rfl (fun p _=>he p)]
  simp

theorem Frame.forward_injective {F : Fan I k} (B : Frame F) : Function.Injective B.forwardR := by
  intro x y he
  have h := congrArg B.backR he
  simpa only [B.back_forward] using h

def Frame.newRay {F : Fan I k} (B : Frame F) (r : I) : ZVec k := B.forwardZ (F.ray r)
def Frame.newDual {F : Fan I k} (B : Frame F) (σ:Finset I) (r:I) : ZVec k :=
  fun j=>dotZ (F.dual σ r) (F.ray (B.label j))

theorem Frame.combo_forward {F : Fan I k} (B : Frame F) (σ:Finset I) (c:I→ℝ) :
    combo B.newRay σ c=B.forwardR (combo F.ray σ c) := by
  ext j
  unfold Frame.forwardR
  rw [dot_combo]
  unfold combo Frame.newRay Frame.forwardZ
  apply sum_congr rfl
  intro r _
  rw [dot_cast]

theorem Frame.dual_eval {F : Fan I k} (B : Frame F) (σ:Finset I) (r:I) (x:RVec k) :
    dotR (B.newDual σ r) x=dotR (F.dual σ r) (B.backR x) := by
  unfold dotR Frame.newDual Frame.backR
  simp only [dotZ,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro p _
  ring

/-- Change lattice coordinates by an actual maximal cone's integral
basis. All finite fan properties are preserved. -/
noncomputable def Frame.rebase {F : Fan I k} (B : Frame F) : Fan I k where
  ray := B.newRay
  maxCones := F.maxCones
  dual := B.newDual
  card := F.card
  dual_pair := by
    intro σ hσ a ha b hb
    have he := B.dual_eval σ a (castV (B.newRay b))
    rw [dot_cast] at he
    have hc : castV (B.newRay b)=B.forwardR (castV (F.ray b)) := B.forward_cast _
    rw [hc,B.back_forward,dot_cast,F.dual_pair σ hσ a ha b hb] at he
    split at he <;> simp_all
  reconstruct := by
    intro σ hσ x
    have he := B.combo_forward σ (fun a=>dotR (B.newDual σ a) x)
    simp only [B.dual_eval] at he
    rw [F.reconstruct σ hσ,B.forward_back] at he
    simpa only [B.dual_eval] using he
  complete := by
    intro x
    obtain ⟨σ,hσ,c,hc,he⟩ := F.complete (B.backR x)
    refine ⟨σ,hσ,c,hc,?_⟩
    rw [B.combo_forward,he,B.forward_back]
  intersection := by
    intro σ hσ τ hτ c d hc hd he a ha hap
    rw [B.combo_forward,B.combo_forward] at he
    exact F.intersection σ hσ τ hτ c d hc hd (B.forward_injective he) a ha hap

/-- The new lattice coordinates send a frame generator to its unit vector. -/
theorem Frame.label_newRay {F : Fan I k} (B : Frame F) (i:Coord k) :
    B.newRay (B.label i)=fun j=>if j=i then 1 else 0 := by
  ext j
  unfold Frame.newRay Frame.forwardZ
  rw [F.dual_pair B.sigma B.present (B.label j) (B.label_mem j) (B.label i) (B.label_mem i)]
  by_cases h:j=i
  · simp [h]
  · have hn:B.label j≠ B.label i:=fun he=>h (B.label_inj he)
    simp [h,hn]

end DouaiStar
end

-- Adapted.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- Every k-ray face of a maximal (k+2)-cone admits an integral basis
frame placing those k rays first. -/
theorem exists_adapted_frame (F : Fan I k) (rho : Finset I) (hcard : rho.card=k)
    (hcont : ∃ σ∈ F.maxCones,rho⊆σ) :
    ∃ B : Frame F, univ.image (fun i:Fin k=>B.label (.inl i))=rho ∧ rho⊆ B.sigma := by
  classical
  obtain ⟨σ,hσ,hρ⟩ := hcont
  let e : Fin k ≃ ↥rho := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hcard])).symm
  have hc : (σ\rho).card=2 := by rw [card_sdiff_of_subset hρ,F.card σ hσ,hcard];omega
  let f : Bool ≃ ↥(σ\rho) := Fintype.equivOfCardEq (by rw [Fintype.card_bool,Fintype.card_coe,hc])
  let lab : Coord k→ I := Sum.elim (fun i=>(e i).val) (fun b=>(f b).val)
  have hinj : Function.Injective lab := by
    intro a b hab
    rcases a with a|a<;>rcases b with b|b
    · exact congrArg Sum.inl (e.injective (Subtype.ext hab))
    · have ha := (e a).property
      have hb := (mem_sdiff.mp (f b).property).2
      change (e a).val=(f b).val at hab
      rw [hab] at ha
      exact (hb ha).elim
    · have ha := (mem_sdiff.mp (f a).property).2
      have hb := (e b).property
      change (f a).val=(e b).val at hab
      rw [←hab] at hb
      exact (ha hb).elim
    · exact congrArg Sum.inr (f.injective (Subtype.ext hab))
  have him : univ.image lab=σ := by
    ext r
    constructor
    · intro hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      rcases j with i|b
      · exact hρ (e i).property
      · exact (mem_sdiff.mp (f b).property).1
    · intro hr
      by_cases hh:r∈ rho
      · obtain ⟨i,hi⟩ := e.surjective ⟨r,hh⟩
        exact mem_image.mpr ⟨.inl i,mem_univ _,congrArg Subtype.val hi⟩
      · obtain ⟨b,hb⟩ := f.surjective ⟨r,mem_sdiff.mpr ⟨hr,hh⟩⟩
        exact mem_image.mpr ⟨.inr b,mem_univ _,congrArg Subtype.val hb⟩
  refine ⟨⟨σ,hσ,lab,hinj,him⟩,?_,hρ⟩
  ext r
  constructor
  · intro hr
    obtain ⟨i,_,hi⟩ := mem_image.mp hr
    change (e i).val=r at hi
    rw [←hi]
    exact (e i).property
  · intro hr
    obtain ⟨i,hi⟩ := e.surjective ⟨r,hr⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

noncomputable def Frame.adaptedFace {F : Fan I k} (B : Frame F) (rho : Finset I)
    (himg : univ.image (fun i:Fin k=>B.label (.inl i))=rho) (hρ : rho⊆ B.sigma) :
    Face I k B.rebase where
  rho := rho
  base := fun i=>B.label (.inl i)
  base_inj := fun _ _ he=>Sum.inl.inj (B.label_inj he)
  base_range := himg
  base_ray := fun i=>B.label_newRay (.inl i)
  containing := ⟨B.sigma,B.present,hρ⟩

/-- Integer coordinate change carries any genuine wall-relation sum to
the same integral coefficients in the new basis. -/
theorem Frame.relation_forward {F : Fan I k} (B : Frame F)
    (a c : I) (wall : Finset I) (cf : I→ℤ)
    (he : ∀ j:Coord k,F.ray a j+F.ray c j=∑ r∈ wall,cf r*F.ray r j) :
    ∀ j:Coord k,B.newRay a j+B.newRay c j=∑ r∈ wall,cf r*B.newRay r j := by
  intro j
  unfold Frame.newRay Frame.forwardZ dotZ
  rw [← sum_add_distrib]
  calc
    _ = ∑ i,F.dual B.sigma (B.label j) i*(F.ray a i+F.ray c i) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ i,F.dual B.sigma (B.label j) i*(∑ r∈ wall,cf r*F.ray r i) := by simp_rw [he]
    _ = ∑ r∈ wall,cf r*∑ i,F.dual B.sigma (B.label j) i*F.ray r i := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro i _
      ring

theorem Face.qCone_of_indices {F : Fan I k} (R : Face I k F)
    (a b : {i // i∈ R.starRays})
    (h : (R.toQRay a,R.toQRay b)∈ R.qCones) :
    R.rho∪{a.val,b.val}∈ R.starCones ∧
      det (projZ (F.ray a.val)) (projZ (F.ray b.val))=1 := by
  obtain ⟨a',b',he,hσ,hd⟩ := R.qCone_data h
  have ha : a=a' := R.toQRay_injective (congrArg Prod.fst he)
  have hb : b=b' := R.toQRay_injective (congrArg Prod.snd he)
  subst a';subst b'
  obtain ⟨σ,hσ,hσeq⟩ := hσ
  exact ⟨hσeq ▸ hσ,hd⟩

/-- Original all-dimensional star rays, before choosing any basis. -/
def originalStarRays (F : Fan I k) (rho : Finset I) : Finset I :=
  ((F.maxCones.filter (fun σ=>rho⊆σ)).biUnion id)\rho

/-- Integral relation for adjacent maximal cones sharing the wall
ρ∪{b}. The labels a,b,c are pairwise distinct and outside ρ. -/
def OriginalWallRelations (F : Fan I k) (rho : Finset I) (cf : I→ I→ℤ) : Prop :=
  ∀ a b c:I,a∉ rho → b∉ rho → c∉ rho →
    a≠ b → b≠ c → a≠ c →
    rho∪{a,b}∈ F.maxCones → rho∪{b,c}∈ F.maxCones →
    ∀ j:Coord k,F.ray a j+F.ray c j=∑ r∈ insert b rho,cf b r*F.ray r j

/-- Full codimension-two quotient-star identity for any complete
smooth finite lattice fan and any k-ray face in dimension k+2,
without an adapted-coordinate assumption. Coefficients come from
the actual integral wall relations of the original fan. -/
theorem quotient_star_wall_sum (F : Fan I k) (rho : Finset I) (hcard : rho.card=k)
    (hcont : ∃ σ∈ F.maxCones,rho⊆σ) (cf : I→ I→ℤ)
    (hcf : OriginalWallRelations F rho cf) :
    (∑ b∈ originalStarRays F rho,cf b b)=3*((originalStarRays F rho).card:ℤ)-12 := by
  obtain ⟨B,himg,hρ⟩ := exists_adapted_frame F rho hcard hcont
  let R := B.adaptedFace rho himg hρ
  have hR : R.WallRelations cf := by
    intro a b c h1 h2
    have ha := (R.starRay_mem.mp a.property).1
    have hb := (R.starRay_mem.mp b.property).1
    have hc := (R.starRay_mem.mp c.property).1
    have hq1 := R.qCone_of_indices a b h1
    have hq2 := R.qCone_of_indices b c h2
    have hab : a.val≠ b.val := by
      intro he
      rw [he,det_self] at hq1
      norm_num at hq1
    have hbc : b.val≠ c.val := by
      intro he
      rw [he,det_self] at hq2
      norm_num at hq2
    have hac : a.val≠ c.val := by
      intro he
      have hh := hq1.2
      rw [he,det_antisymm,hq2.2] at hh
      norm_num at hh
    have hσ := (R.starCone_mem.mp hq1.1).1
    have hτ := (R.starCone_mem.mp hq2.1).1
    exact B.relation_forward a.val c.val (insert b.val rho) (cf b.val)
      (hcf a.val b.val c.val ha hb hc hab hbc hac hσ hτ)
  exact R.wall_sum cf hR

end DouaiStar
end

-- WallCore.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- A point in relative interior of the cone spanned by a set of rays. -/
def facePoint (F : Fan I k) (w : Finset I) : RVec k :=
  combo F.ray w (fun _=>1)

theorem facePoint_as_combo (F : Fan I k) (w σ : Finset I) (h:w⊆σ) :
    combo F.ray σ (fun r=>if r∈ w then 1 else 0)=facePoint F w := by
  unfold facePoint
  ext j
  unfold combo
  have he : ∀ r∈σ,(if r∈ w then (1:ℝ) else 0)*(F.ray r j:ℝ)=
    if r∈ w then (1:ℝ)*(F.ray r j:ℝ) else 0 := by
    intro r _
    by_cases hm:r∈ w<;>simp [hm]
  rw [sum_congr rfl he,← sum_filter]
  have hf : σ.filter (fun r=>r∈ w)=w := by ext r; simp only [mem_filter]; exact ⟨And.right,fun hh=>⟨h hh,hh⟩⟩
  rw [hf]

theorem facePoint_coeff (F : Fan I k) {w σ:Finset I}
    (hσ:σ∈ F.maxCones) (hw:w⊆σ) {r:I} (hr:r∈σ) :
    dotR (F.dual σ r) (facePoint F w)=if r∈ w then 1 else 0 := by
  rw [← facePoint_as_combo F w σ hw,F.coeff_combo hσ hr]

theorem facePoint_outside (F : Fan I k) {w σ τ:Finset I}
    (hσ:σ∈ F.maxCones) (hτ:τ∈ F.maxCones) (hw:w⊆σ) (hbad:¬w⊆τ) :
    ∃ r∈τ,dotR (F.dual τ r) (facePoint F w)<0 := by
  by_contra! hn
  have hEq : combo F.ray σ (fun r=>if r∈ w then 1 else 0)=
      combo F.ray τ (fun r=>dotR (F.dual τ r) (facePoint F w)) := by
    rw [facePoint_as_combo F w σ hw,F.reconstruct τ hτ]
  have hnn : ∀ r∈σ,0≤(if r∈ w then (1:ℝ) else 0) := by intro r _;split<;>norm_num
  apply hbad
  intro r hr
  exact F.intersection σ hσ τ hτ _ _ hnn hn hEq r (hw hr) (by simp [hr])

/-- Arbitrary face-star completeness by finite perturbation. -/
theorem star_perturbation (F : Fan I k) {w σ0:Finset I}
    (hσ0:σ0∈ F.maxCones) (hw:w⊆σ0) (x:RVec k) :
    ∃ t:ℝ,0< t ∧ ∃ σ∈ F.maxCones,w⊆σ ∧ ∃ c:I→ℝ,
      (∀ r∈σ,0≤ c r) ∧ combo F.ray σ c=(fun j=>facePoint F w j+t*x j) := by
  classical
  let bad := F.maxCones.filter (fun σ=>¬w⊆σ)
  have hlocal : ∀ σ∈ bad,∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0< t→ t<δ→
      ∃ r∈σ,dotR (F.dual σ r) (fun j=>facePoint F w j+t*x j)<0 := by
    intro σ hσ
    have hh := mem_filter.mp hσ
    obtain ⟨r,hr,hneg⟩ := facePoint_outside F hσ0 hh.1 hw hh.2
    obtain ⟨δ,hδ,hp⟩ := small_neg _ (dotR (F.dual σ r) x) hneg
    refine ⟨δ,hδ,fun t ht0 ht=>⟨r,hr,?_⟩⟩
    rw [dot_add_smul]
    exact hp t ht0 ht
  obtain ⟨δ,hδ,hbad⟩ := finite_small bad _ hlocal
  let t : ℝ := δ/2
  have ht0 : 0< t := by dsimp [t];linarith
  have htδ : t<δ := by dsimp [t];linarith
  obtain ⟨σ,hσ,c,hcn,hce⟩ := F.complete (fun j=>facePoint F w j+t*x j)
  have hwσ : w⊆σ := by
    by_contra hnot
    have hb : σ∈ bad := mem_filter.mpr ⟨hσ,hnot⟩
    obtain ⟨r,hr,hn⟩ := hbad t ht0 htδ σ hb
    rw [← hce,F.coeff_combo hσ hr] at hn
    exact not_lt_of_ge (hcn r hr) hn
  exact ⟨t,ht0,σ,hσ,hwσ,c,hcn,hce⟩

/-- A codimension-one wall has exactly one extra ray in every
maximal cone containing it. -/
theorem wall_one_extra (F : Fan I k) {w σ:Finset I}
    (hσ:σ∈ F.maxCones) (hw:w⊆σ) (hc:w.card=k+1) :
    ∃ a,a∉ w ∧ σ=insert a w := by
  have he : (σ\w).card=1 := by rw [card_sdiff_of_subset hw,F.card σ hσ,hc];omega
  obtain ⟨a,ha⟩ := card_eq_one.mp he
  have hmem : a∈σ\w := by rw [ha];simp
  refine ⟨a,(mem_sdiff.mp hmem).2,?_⟩
  have hh : σ = w∪(σ\w) := by
    ext x; simp only [mem_union,mem_sdiff]
    constructor
    · intro hx;by_cases hz:x∈ w
      · exact Or.inl hz
      · exact Or.inr ⟨hx,hz⟩
    · rintro (hx|hx)
      · exact hw hx
      · exact hx.1
  rw [hh,ha]
  ext x;simp

/-- For every maximal cone on a wall, completeness supplies a second
maximal cone on the opposite side. -/
theorem other_wall_cone (F : Fan I k) (w:Finset I) (hc:w.card=k+1)
    (a:I) (ha:a∉ w) (hσ:insert a w∈ F.maxCones) :
    ∃ c:I,c∉ w ∧ c≠ a ∧ insert c w∈ F.maxCones := by
  let x : RVec k := fun j=> -(F.ray a j:ℝ)
  obtain ⟨t,ht,τ,hτ,hw,c,hcn,hce⟩ := star_perturbation F hσ (subset_insert _ _) x
  obtain ⟨b,hb,he⟩ := wall_one_extra F hτ hw hc
  refine ⟨b,hb,?_,he ▸ hτ⟩
  intro hab
  subst b
  subst τ
  have hneg : dotR (F.dual (insert a w) a) (fun j=>facePoint F w j+t*x j)<0 := by
    rw [dot_add_smul,facePoint_coeff F hσ (subset_insert _ _) (mem_insert_self _ _)]
    have hd : dotR (F.dual (insert a w) a) x = -1 := by
      have hh := dot_cast (F.dual (insert a w) a) (F.ray a)
      rw [F.dual_pair (insert a w) hσ a (mem_insert_self _ _) a (mem_insert_self _ _)] at hh
      norm_num at hh
      unfold x dotR
      simp only [mul_neg,sum_neg_distrib]
      exact congrArg Neg.neg hh
    rw [hd]
    simp [ha,ht]
  rw [← hce,F.coeff_combo hσ (mem_insert_self _ _)] at hneg
  exact not_lt_of_ge (hcn a (mem_insert_self _ _)) hneg

end DouaiStar
end

-- WallRelation.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- The dual row of the outer ray of a cone vanishes on the wall.
Reconstructing in another cone gives the reciprocal normal relation. -/
theorem outer_dual_ratio (F : Fan I k) (w:Finset I) (a c:I)
    (ha:a∉ w) (hc:c∉ w)
    (hσ:insert a w∈ F.maxCones) (hτ:insert c w∈ F.maxCones)
    (x:RVec k) :
    dotR (F.dual (insert a w) a) x=
      dotR (F.dual (insert a w) a) (castV (F.ray c))*
      dotR (F.dual (insert c w) c) x := by
  have hsum : ∑ r∈ w,dotR (F.dual (insert c w) r) x*
      dotR (F.dual (insert a w) a) (castV (F.ray r))=0 := by
    apply sum_eq_zero
    intro r hr
    have hne : a≠ r := fun he=>ha (he.symm ▸ hr)
    have hdual := F.dual_pair (insert a w) hσ a (mem_insert_self _ _) r (mem_insert_of_mem hr)
    rw [dot_cast,hdual,if_neg hne]
    simp
  calc
    _ = dotR (F.dual (insert a w) a)
        (combo F.ray (insert c w) (fun r=>dotR (F.dual (insert c w) r) x)) := by
      rw [F.reconstruct _ hτ]
    _ = _ := by
      rw [dot_combo,sum_insert hc,hsum,add_zero]
      ring

theorem outer_dual_unit (F : Fan I k) (w:Finset I) (a c:I)
    (ha:a∉ w) (hc:c∉ w)
    (hσ:insert a w∈ F.maxCones) (hτ:insert c w∈ F.maxCones) :
    dotZ (F.dual (insert a w) a) (F.ray c)=1 ∨
    dotZ (F.dual (insert a w) a) (F.ray c)= -1 := by
  have h := outer_dual_ratio F w a c ha hc hσ hτ (castV (F.ray a))
  simp only [dot_cast] at h
  rw [F.dual_pair (insert a w) hσ a (mem_insert_self _ _) a (mem_insert_self _ _)] at h
  simp only [ite_true,Int.cast_one] at h
  have he : dotZ (F.dual (insert a w) a) (F.ray c)*
      dotZ (F.dual (insert c w) c) (F.ray a)=1 := by exact_mod_cast h.symm
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp he with h|h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Distinct maximal cones sharing a wall lie on opposite sides.
The unit normal of one evaluates to −1 on the other's outer ray. -/
theorem wall_opposite (F : Fan I k) (w:Finset I) (a c:I)
    (ha:a∉ w) (hc:c∉ w) (hne:a≠ c)
    (hσ:insert a w∈ F.maxCones) (hτ:insert c w∈ F.maxCones) :
    dotZ (F.dual (insert a w) a) (F.ray c)= -1 := by
  rcases outer_dual_unit F w a c ha hc hσ hτ with hplus|hminus
  · exfalso
    have hlocal : ∀ r∈ w,∃ δ:ℝ,0<δ ∧ ∀ e:ℝ,0< e→ e<δ→
        0<1+e*dotR (F.dual (insert a w) r) (castV (F.ray c)) := by
      intro r _
      exact small_pos 1 _ (by norm_num)
    obtain ⟨δ,hδ,hsmall⟩ := finite_small w _ hlocal
    let e : ℝ := δ/2
    have he0 : 0< e := by dsimp [e];linarith
    have heδ : e<δ := by dsimp [e];linarith
    let x : RVec k := fun j=>facePoint F w j+e*castV (F.ray c) j
    let z : I→ℝ := fun r=>dotR (F.dual (insert c w) r) x
    let y : I→ℝ := fun r=>dotR (F.dual (insert a w) r) x
    have hzn : ∀ r∈ insert c w,0≤ z r := by
      intro r hr
      have hp : z r=(if r∈ w then 1 else 0)+e*(if r=c then 1 else 0) := by
        unfold z x
        rw [dot_add_smul,facePoint_coeff F hτ (subset_insert _ _) hr,dot_cast,
          F.dual_pair (insert c w) hτ r hr c (mem_insert_self _ _)]
        split<;>split<;>simp
      rw [hp]
      split<;>split<;>simp<;>linarith
    have hzc : 0< z c := by
      unfold z x
      rw [dot_add_smul,facePoint_coeff F hτ (subset_insert _ _) (mem_insert_self _ _),dot_cast,
        F.dual_pair (insert c w) hτ c (mem_insert_self _ _) c (mem_insert_self _ _)]
      simp [hc,he0]
    have hyn : ∀ r∈ insert a w,0≤ y r := by
      intro r hr
      unfold y x
      rw [dot_add_smul,facePoint_coeff F hσ (subset_insert _ _) hr]
      by_cases hm:r∈ w
      · rw [if_pos hm]
        exact (hsmall e he0 heδ r hm).le
      · have hr' : r=a := by
          rcases mem_insert.mp hr with he|he
          · exact he
          · exact (hm he).elim
        subst r
        rw [if_neg ha,dot_cast,hplus]
        simp [he0.le]
    have heq : combo F.ray (insert c w) z=combo F.ray (insert a w) y := by
      unfold z y
      rw [F.reconstruct _ hτ,F.reconstruct _ hσ]
    have hc_mem := F.intersection (insert c w) hτ (insert a w) hσ z y hzn hyn heq c
      (mem_insert_self _ _) hzc
    simp [hc,hne.symm] at hc_mem
  · exact hminus

/-- At most two maximal cones can contain one codimension-one wall. -/
theorem wall_other_unique (F : Fan I k) (w:Finset I) (a c d:I)
    (ha:a∉ w) (hc:c∉ w) (hd:d∉ w) (hac:a≠ c) (had:a≠ d)
    (hσ:insert a w∈ F.maxCones) (hτ:insert c w∈ F.maxCones)
    (hη:insert d w∈ F.maxCones) :
    c=d := by
  by_contra hcd
  have h1 := wall_opposite F w a c ha hc hac hσ hτ
  have h2 := wall_opposite F w a d ha hd had hσ hη
  have h3 := wall_opposite F w c d hc hd hcd hτ hη
  have h := outer_dual_ratio F w a c ha hc hσ hτ (castV (F.ray d))
  simp only [dot_cast] at h
  rw [h1,h2,h3] at h
  norm_num at h

theorem reconstructZ (F : Fan I k) (σ:Finset I) (hσ:σ∈ F.maxCones)
    (x:ZVec k) (j:Coord k) : ∑ r∈σ,dotZ (F.dual σ r) x*F.ray r j=x j := by
  have hh := congrFun (F.reconstruct σ hσ (castV x)) j
  change (∑ r∈σ,dotR (F.dual σ r) (castV x)*(F.ray r j:ℝ))=(x j:ℝ) at hh
  simp only [dot_cast] at hh
  exact_mod_cast hh

/-- Integral coefficients in the true relation across a wall exist
because each outer coordinate is a unit and the neighboring side is
negative. -/
theorem actual_integral_wall_relation (F : Fan I k) (w:Finset I) (a c:I)
    (ha:a∉ w) (hc:c∉ w) (hne:a≠ c)
    (hσ:insert a w∈ F.maxCones) (hτ:insert c w∈ F.maxCones) :
    ∃ cf:I→ℤ,∀ j:Coord k,F.ray a j+F.ray c j=∑ r∈ w,cf r*F.ray r j := by
  let cf : I→ℤ := fun r=>dotZ (F.dual (insert a w) r) (F.ray a)+
    dotZ (F.dual (insert a w) r) (F.ray c)
  refine ⟨cf,?_⟩
  have hzero : cf a=0 := by
    unfold cf
    rw [F.dual_pair (insert a w) hσ a (mem_insert_self _ _) a (mem_insert_self _ _),
      wall_opposite F w a c ha hc hne hσ hτ]
    norm_num
  intro j
  have h1 := reconstructZ F (insert a w) hσ (F.ray a) j
  have h2 := reconstructZ F (insert a w) hσ (F.ray c) j
  have hs : (∑ r∈ insert a w,cf r*F.ray r j)=F.ray a j+F.ray c j := by
    simp only [cf,add_mul,sum_add_distrib,h1,h2]
  rw [sum_insert ha,hzero,zero_mul,zero_add] at hs
  exact hs.symm

end DouaiStar
end

-- CanonicalWall.lean
section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

structure WallNeighbors (F : Fan I k) (w:Finset I) where
  left : I
  right : I
  left_out : left∉ w
  right_out : right∉ w
  distinct : left≠ right
  left_present : insert left w∈ F.maxCones
  right_present : insert right w∈ F.maxCones

theorem WallNeighbors.exists_of_containing (F : Fan I k) (w:Finset I)
    (hcard:w.card=k+1) (hcont:∃ σ∈ F.maxCones,w⊆σ) :
    Nonempty (WallNeighbors F w) := by
  obtain ⟨σ,hσ,hw⟩ := hcont
  obtain ⟨a,ha,hσeq⟩ := wall_one_extra F hσ hw hcard
  rw [hσeq] at hσ
  obtain ⟨c,hc,hne,hτ⟩ := other_wall_cone F w hcard a ha hσ
  exact ⟨⟨a,c,ha,hc,hne.symm,hσ,hτ⟩⟩

theorem WallNeighbors.same_pair {F : Fan I k} {w:Finset I}
    (N N' : WallNeighbors F w) :
    (N.left=N'.left ∧ N.right=N'.right) ∨
    (N.left=N'.right ∧ N.right=N'.left) := by
  by_cases he:N.left=N'.left
  · left
    refine ⟨he,?_⟩
    apply wall_other_unique F w N.left N.right N'.right N.left_out N.right_out N'.right_out
      N.distinct (by rw [he];exact N'.distinct) N.left_present N.right_present N'.right_present
  · right
    have hr : N.right=N'.left :=
      wall_other_unique F w N.left N.right N'.left N.left_out N.right_out N'.left_out
        N.distinct he N.left_present N.right_present N'.left_present
    refine ⟨?_,hr⟩
    apply wall_other_unique F w N.right N.left N'.right N.right_out N.left_out N'.right_out
      N.distinct.symm (by rw [hr];exact N'.distinct) N.right_present N.left_present N'.right_present

theorem WallNeighbors.relation_exists {F : Fan I k} {w:Finset I} (N : WallNeighbors F w) :
    ∃ cf:I→ℤ,∀ j:Coord k,F.ray N.left j+F.ray N.right j=∑ r∈ w,cf r*F.ray r j :=
  actual_integral_wall_relation F w N.left N.right N.left_out N.right_out N.distinct
    N.left_present N.right_present

noncomputable def wallCoefficient (F : Fan I k) (w:Finset I) : I→ℤ := by
  classical
  exact if h:Nonempty (WallNeighbors F w) then
    Classical.choose (WallNeighbors.relation_exists (Classical.choice h)) else fun _=>0

theorem wallCoefficient_spec {F : Fan I k} {w:Finset I} (N:WallNeighbors F w) :
    ∀ j:Coord k,F.ray N.left j+F.ray N.right j=
      ∑ r∈ w,wallCoefficient F w r*F.ray r j := by
  classical
  let h : Nonempty (WallNeighbors F w) := ⟨N⟩
  let M := Classical.choice h
  have hm : ∀ j:Coord k,F.ray M.left j+F.ray M.right j=
      ∑ r∈ w,wallCoefficient F w r*F.ray r j := by
    intro j
    unfold wallCoefficient
    rw [dif_pos h]
    exact Classical.choose_spec M.relation_exists j
  intro j
  rcases M.same_pair N with ⟨h1,h2⟩|⟨h1,h2⟩
  · simpa [h1,h2] using hm j
  · simpa [h1,h2,add_comm] using hm j

/-- Coefficients on the wall are uniquely determined by its lattice
vectors; any two integral linear combinations giving the same
vector agree coefficient by coefficient. -/
theorem wall_coeff_unique {F : Fan I k} {w:Finset I}
    (N : WallNeighbors F w) (cf df:I→ℤ)
    (he : ∀ j:Coord k,(∑ r∈ w,cf r*F.ray r j) =
      ∑ r∈ w,df r*F.ray r j)
    (r:I) (hr:r∈ w) : cf r=df r := by
  let c : I→ℝ := fun a=>if a=N.left then 0 else (cf a:ℝ)
  let d : I→ℝ := fun a=>if a=N.left then 0 else (df a:ℝ)
  have hcc : combo F.ray (insert N.left w) c=combo F.ray (insert N.left w) d := by
    ext j
    unfold combo
    rw [sum_insert N.left_out,sum_insert N.left_out]
    simp only [c,d,ite_true,zero_mul,zero_add]
    have hc : ∀ a∈ w,(if a=N.left then (0:ℝ) else (cf a:ℝ))*(F.ray a j:ℝ)=(cf a:ℝ)*(F.ray a j:ℝ) := by
      intro a ha
      have hne:a≠ N.left := fun hh=>N.left_out (hh ▸ ha)
      simp [hne]
    have hd : ∀ a∈ w,(if a=N.left then (0:ℝ) else (df a:ℝ))*(F.ray a j:ℝ)=(df a:ℝ)*(F.ray a j:ℝ) := by
      intro a ha
      have hne:a≠ N.left := fun hh=>N.left_out (hh ▸ ha)
      simp [hne]
    rw [sum_congr rfl hc,sum_congr rfl hd]
    exact_mod_cast he j
  have hh := congrArg (dotR (F.dual (insert N.left w) r)) hcc
  rw [F.coeff_combo N.left_present (mem_insert_of_mem hr),
    F.coeff_combo N.left_present (mem_insert_of_mem hr)] at hh
  have hne:r≠ N.left := fun he=>N.left_out (he ▸ hr)
  unfold c d at hh
  simp [hne] at hh
  exact_mod_cast hh

/-- Actual canonical wall coefficients satisfy all original
codimension-two star wall relations, without an existence assumption. -/
theorem canonical_wall_relations (F : Fan I k) (rho : Finset I) :
    OriginalWallRelations F rho (fun b r=>wallCoefficient F (insert b rho) r) := by
  intro a b c ha hb hc hab hbc hac hσ hτ
  have h1 : insert a (insert b rho)=rho∪{a,b} := by
    ext x;simp
  have h2 : insert c (insert b rho)=rho∪{b,c} := by
    ext x;simp [or_left_comm]
  have hao : a∉ insert b rho := by simp [hab,ha]
  have hco : c∉ insert b rho := by simp [hbc.symm,hc]
  let N : WallNeighbors F (insert b rho) :=
    ⟨a,c,hao,hco,hac,h1.symm ▸ hσ,h2.symm ▸ hτ⟩
  exact wallCoefficient_spec N

/-- Unconditional star wall-sum identity for the canonical integral
coefficients of every complete finite smooth fan in dimension k+2. -/
theorem canonical_quotient_star_sum (F : Fan I k) (rho : Finset I)
    (hcard:rho.card=k) (hcont:∃ σ∈ F.maxCones,rho⊆σ) :
    (∑ b∈ originalStarRays F rho,wallCoefficient F (insert b rho) b) =
    3*((originalStarRays F rho).card:ℤ)-12 :=
  quotient_star_wall_sum F rho hcard hcont _ (canonical_wall_relations F rho)

end DouaiStar
end

-- SmoothBridge.lean
section
namespace DouaiStellar
open Matrix Finset

abbrev Dim (k:Nat) := DouaiStar.Coord k

theorem castMat_mul {D:Type*} [Fintype D] (A B:ZMat D) :
    castMat (A*B)=castMat A*castMat B := by
  ext i j
  simp [castMat,Matrix.mul_apply]

theorem castMat_one {D:Type*} [DecidableEq D] :
    castMat (1:ZMat D)=1 := by
  ext i j
  by_cases h:i=j <;> simp [castMat,Matrix.one_apply,h]

noncomputable def coneSets {k:Nat} (F:MatrixFan (Dim k)) : Finset (Finset (ZVec (Dim k))) :=
  F.cones.image rays

noncomputable def representative {k:Nat} (F:MatrixFan (Dim k)) (σ:Finset (ZVec (Dim k))) :
    ZMat (Dim k) := by
  classical
  exact if h:∃ A∈ F.cones,rays A=σ then Classical.choose h else 1

theorem representative_spec {k:Nat} (F:MatrixFan (Dim k)) {σ:Finset (ZVec (Dim k))}
    (hσ:σ∈ coneSets F) : representative F σ∈ F.cones ∧ rays (representative F σ)=σ := by
  classical
  have h : ∃ A∈ F.cones,rays A=σ := mem_image.mp hσ
  unfold representative
  rw [dif_pos h]
  exact Classical.choose_spec h

noncomputable def colIndex {k:Nat} (A:ZMat (Dim k)) (r:ZVec (Dim k)) : Dim k := by
  classical
  exact if h:∃ j,column A j=r then Classical.choose h else .inr false

theorem colIndex_spec {k:Nat} (A:ZMat (Dim k)) {r:ZVec (Dim k)} (hr:r∈ rays A) :
    column A (colIndex A r)=r := by
  classical
  obtain ⟨j,_,he⟩ := mem_image.mp (show r∈ univ.image (column A) from hr)
  let h : ∃ j,column A j=r := ⟨j,he⟩
  unfold colIndex
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem col_mem_rays {k:Nat} (A:ZMat (Dim k)) (j:Dim k) : column A j∈ rays A := by
  classical exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem colIndex_column {k:Nat} (A:ZMat (Dim k)) (hA:A.det≠0) (j:Dim k) :
    colIndex A (column A j)=j :=
  column_injective A hA (colIndex_spec A (col_mem_rays A j))

/-- Translate ray-labelled coefficients into the matrix's column
coordinates. -/
theorem combo_matrix {k:Nat} (A:ZMat (Dim k)) (hA:A.det≠0)
    (c:ZVec (Dim k)→ℝ) :
    DouaiStar.combo id (rays A) c=castMat A *ᵥ (fun j=>c (column A j)) := by
  classical
  ext i
  unfold DouaiStar.combo
  rw [rays,sum_image (fun a _ b _ he=>column_injective A hA he)]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro j _
  change c (column A j)*(A i j:ℝ)=(A i j:ℝ)*c (column A j)
  ring

noncomputable def dualRow {k:Nat} (F:MatrixFan (Dim k)) (σ:Finset (ZVec (Dim k)))
    (r:ZVec (Dim k)) : ZVec (Dim k) :=
  fun j=>(representative F σ)⁻¹ (colIndex (representative F σ) r) j

/-- Deduplicate the smooth matrix fan's column bases to obtain exactly
the ray-set fan model used in the quotient-star formalization. Actual
integer inverse rows, completeness and face intersection all proved. -/
noncomputable def smoothMatrixFanToFan {k:Nat} (F:MatrixFan (Dim k))
    (hs:∀ A∈ F.cones,A.det.natAbs=1) : DouaiStar.Fan (ZVec (Dim k)) k where
  ray := id
  maxCones := coneSets F
  dual := dualRow F
  card := by
    intro σ hσ
    let A := representative F σ
    have hA := representative_spec F hσ
    rw [←hA.2,rays,card_image_of_injective _ (column_injective A (F.nonsingular A hA.1)),card_univ]
    simp [Dim,DouaiStar.Coord,Fintype.card_sum]
  dual_pair := by
    intro σ hσ a ha b hb
    let A := representative F σ
    have hA := representative_spec F hσ
    have hu : IsUnit A.det := Int.isUnit_iff_natAbs_eq.mpr (hs A hA.1)
    let i := colIndex A a
    let j := colIndex A b
    have ha' : a∈ rays A := hA.2.symm ▸ ha
    have hb' : b∈ rays A := hA.2.symm ▸ hb
    have hai := colIndex_spec A ha'
    have hbj := colIndex_spec A hb'
    have hprod := congrArg (fun M:ZMat (Dim k)=>M i j) (nonsing_inv_mul A hu)
    change (∑ p,A⁻¹ i p*A p j)=(1:ZMat (Dim k)) i j at hprod
    have he : i=j ↔ a=b := by
      constructor
      · intro h
        exact hai.symm.trans ((congrArg (column A) h).trans hbj)
      · intro h
        exact congrArg (colIndex A) h
    unfold DouaiStar.dotZ dualRow
    change (∑ p,A⁻¹ i p*b p)=_
    have hh : (∑ p,A⁻¹ i p*b p)=∑ p,A⁻¹ i p*A p j := by
      rw [←hbj]
      rfl
    rw [hh,hprod,Matrix.one_apply]
    simp [he]
  reconstruct := by
    intro σ hσ x
    let A := representative F σ
    have hA := representative_spec F hσ
    have hn := F.nonsingular A hA.1
    have hu : IsUnit A.det := Int.isUnit_iff_natAbs_eq.mpr (hs A hA.1)
    rw [←hA.2,combo_matrix A hn]
    have hre : (fun j=>DouaiStar.dotR (dualRow F σ (column A j)) x)=
        castMat A⁻¹ *ᵥ x := by
      ext j
      unfold DouaiStar.dotR dualRow
      change (∑ p,(A⁻¹ (colIndex A (column A j)) p:ℝ)*x p)=_
      rw [colIndex_column A hn]
      rfl
    -- The rewrite of σ also occurs inside dualRow; keep its original argument.
    have hs' : dualRow F (rays A)=dualRow F σ := by rw [hA.2]
    rw [hs',hre,mulVec_mulVec,←castMat_mul,mul_nonsing_inv A hu,castMat_one,one_mulVec]
  complete := by
    intro x
    obtain ⟨A,hA,c,hcn,hce⟩ := F.complete x
    let d : ZVec (Dim k)→ℝ := measure A c
    refine ⟨rays A,mem_image.mpr ⟨A,hA,rfl⟩,d,
      fun r _=>measure_nonneg A c hcn r,?_⟩
    rw [combo_matrix A (F.nonsingular A hA)]
    have he : (fun j=>d (column A j))=c := by
      ext j
      exact measure_column A (F.nonsingular A hA) c j
    rw [he,hce]
  intersection := by
    intro σ hσ τ hτ c d hc hd he r hr hp
    let A := representative F σ
    let B := representative F τ
    have hA := representative_spec F hσ
    have hB := representative_spec F hτ
    have hnA := F.nonsingular A hA.1
    have hnB := F.nonsingular B hB.1
    let a : RVec (Dim k) := fun j=>c (column A j)
    let b : RVec (Dim k) := fun j=>d (column B j)
    have han : ∀ j,0≤ a j := fun j=>hc _ (hA.2 ▸ col_mem_rays A j)
    have hbn : ∀ j,0≤ b j := fun j=>hd _ (hB.2 ▸ col_mem_rays B j)
    have heq : castMat A *ᵥ a=castMat B *ᵥ b := by
      rw [←combo_matrix A hnA,←combo_matrix B hnB,hA.2,hB.2]
      exact he
    have hh := F.coherent A hA.1 B hB.1 a b han hbn heq r
    have hrA : r∈ rays A := hA.2.symm ▸ hr
    obtain ⟨j,_,hj⟩ := mem_image.mp (show r∈ univ.image (column A) from hrA)
    have hpos : 0< measure A a r := by
      rw [←hj,measure_column A hnA]
      change 0< c (column A j)
      rw [hj]
      exact hp
    rw [hh] at hpos
    exact hB.2 ▸ measure_positive_ray B b r hpos

/-- Existence of a genuine complete smooth ray-set fan refining any
complete simplicial integral matrix fan, in every dimension ≥2. -/
theorem smooth_refinement_to_star_fan {k:Nat} (F:MatrixFan (Dim k)) :
    ∃ G:MatrixFan (Dim k),∃ hs:∀ A∈ G.cones,A.det.natAbs=1,
      Refines G F ∧
      (smoothMatrixFanToFan G hs).maxCones=coneSets G := by
  obtain ⟨G,hs,href⟩ := exists_smooth_refinement F
  exact ⟨G,hs,href,rfl⟩

end DouaiStellar
end

-- ActiveFaces.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*}

abbrev LV (D:Type*) := D→ℤ
abbrev RV (D:Type*) := D→ℝ

def rep (s:Finset (LV D)) (c:LV D→ℝ) : RV D :=
  fun i=>∑ v∈ s,c v*(v i:ℝ)

def Feasible (s:Finset (LV D)) (x:RV D) (c:LV D→ℝ) : Prop :=
  (∀ v∈ s,0≤ c v) ∧ rep s c=x

def InCone (s:Finset (LV D)) (x:RV D) : Prop := ∃ c,Feasible s x c

def scalar [Fintype D] (l x:RV D) : ℝ := ∑ i,l i*x i

/-- Complete finite fan of pointed rational cones, encoded by finite
lattice generating ray sets. We do not assume cones simplicial. The
actual common-face property is expressed as positive support exclusion. -/
structure GeneralFan (D:Type*) [Fintype D] [DecidableEq D] where
  cones : Finset (Finset (LV D))
  pointed : ∀ s∈ cones,∃ l:RV D,∀ v∈ s,0< scalar l (castVec v)
  complete : ∀ x:RV D,∃ s∈ cones,InCone s x
  intersection : ∀ s∈ cones,∀ t∈ cones,∀ x:RV D,∀ c d:LV D→ℝ,
    Feasible s x c→ Feasible t x d→∀ v∈ s,0< c v→ v∈ t

theorem rep_linear (s:Finset (LV D)) (c d:LV D→ℝ) (a b:ℝ) :
    rep s (fun v=>a*c v+b*d v) = a • rep s c+b • rep s d := by
  ext i
  unfold rep
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  ring

theorem rep_restrict (s t:Finset (LV D)) (h:t⊆ s) (c:LV D→ℝ)
    (hz:∀ v∈ s,v∉ t→ c v=0) :
    rep t c=rep s c := by
  ext i
  unfold rep
  apply sum_subset h
  intro v hv hnot
  rw [hz v hv hnot,zero_mul]

theorem rep_extend [DecidableEq (LV D)] (s t:Finset (LV D)) (h:t⊆ s) (c:LV D→ℝ) :
    rep s (fun v=>if v∈ t then c v else 0)=rep t c := by
  classical
  have hzero : ∀ v∈ s,v∉ t→(if v∈ t then c v else 0)=0 := by intro v _ hv;simp [hv]
  rw [← rep_restrict s t h _ hzero]
  ext i
  unfold rep
  exact sum_congr rfl (fun v hv=>by simp [hv])

theorem rep_congr (s:Finset (LV D)) (c d:LV D→ℝ)
    (h:∀ v∈ s,c v=d v) : rep s c=rep s d := by
  ext i
  unfold rep
  exact sum_congr rfl (fun v hv=>by rw [h v hv])

theorem scalar_rep [Fintype D] (s:Finset (LV D)) (c:LV D→ℝ) (l:RV D) :
    scalar l (rep s c)=∑ v∈ s,c v*scalar l (castVec v) := by
  unfold scalar rep castVec
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro i _
  ring

noncomputable def active (s:Finset (LV D)) (x:RV D) : Finset (LV D) := by
  classical
  exact s.filter fun v=>∃ c,Feasible s x c ∧ 0< c v

theorem active_mem {s:Finset (LV D)} {x:RV D} {v:LV D} :
    v∈ active s x ↔ v∈ s ∧ ∃ c,Feasible s x c ∧ 0< c v := by
  classical
  exact mem_filter

theorem active_subset (s:Finset (LV D)) (x:RV D) : active s x⊆ s := by
  classical exact filter_subset _ _

theorem inactive_zero {s:Finset (LV D)} {x:RV D} {c:LV D→ℝ} {v:LV D}
    (h:Feasible s x c) (hv:v∈ s) (hn:v∉ active s x) : c v=0 := by
  by_contra hne
  have hp := lt_of_le_of_ne (h.1 v hv) (Ne.symm hne)
  exact hn (active_mem.mpr ⟨hv,c,h,hp⟩)

/-- A point has one feasible coefficient vector strictly positive at
all its active rays simultaneously, by averaging finitely many
witnesses. -/
theorem active_positive_rep (s:Finset (LV D)) (x:RV D) (hx:InCone s x) :
    ∃ c,Feasible s x c ∧ ∀ v∈ active s x,0< c v := by
  classical
  have gen : ∀ t:Finset (LV D),t⊆ active s x→∃ c,Feasible s x c ∧ ∀ v∈ t,0< c v := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨c,hc⟩ := hx
      exact ⟨c,hc,by simp⟩
    | insert v t hv ih =>
      intro hsub
      obtain ⟨c,hc,hcp⟩ := ih (fun w hw=>hsub (mem_insert_of_mem hw))
      obtain ⟨hvs,d,hd,hdp⟩ := active_mem.mp (hsub (mem_insert_self _ _))
      let e : LV D→ℝ := fun w=>(1/2)*c w+(1/2)*d w
      have hen : ∀ w∈ s,0≤ e w := by
        intro w hw
        unfold e
        nlinarith [hc.1 w hw,hd.1 w hw]
      have herep : rep s e=x := by
        unfold e
        rw [rep_linear,hc.2,hd.2]
        ext i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      refine ⟨e,⟨hen,herep⟩,?_⟩
      intro w hw
      rcases mem_insert.mp hw with h|h
      · subst w
        unfold e
        nlinarith [hc.1 v hvs,hdp]
      · have hws := (active_mem.mp (hsub (mem_insert_of_mem h))).1
        unfold e
        nlinarith [hcp w h,hd.1 w hws]
  exact gen (active s x) (fun _ h=>h)

theorem active_restriction (s:Finset (LV D)) (x:RV D) (hx:InCone s x) :
    ∃ c,Feasible (active s x) x c ∧ ∀ v∈ active s x,0< c v := by
  obtain ⟨c,hc,hcp⟩ := active_positive_rep s x hx
  refine ⟨c,⟨fun v hv=>hc.1 v (active_subset s x hv),?_⟩,hcp⟩
  rw [rep_restrict s (active s x) (active_subset s x) c (fun v hv hn=>inactive_zero hc hv hn),hc.2]

/-- Active-support sets are independent of which original fan cone
contains the point. -/
theorem GeneralFan.active_eq [Fintype D] [DecidableEq D] (F:GeneralFan D)
    {s t:Finset (LV D)} (hs:s∈ F.cones) (ht:t∈ F.cones)
    {x:RV D} (hx:InCone s x) (hy:InCone t x) :
    active s x=active t x := by
  classical
  have one : ∀ (a b:Finset (LV D)),a∈ F.cones→ b∈ F.cones→
        InCone a x→ InCone b x→ active a x⊆ active b x := by
    intro a b ha hb hxa hxb
    obtain ⟨c,hc,hcp⟩ := active_positive_rep a x hxa
    obtain ⟨d,hd⟩ := hxb
    have hs' : active a x⊆ b := by
      intro v hv
      exact F.intersection a ha b hb x c d hc hd v (active_subset a x hv) (hcp v hv)
    let e : LV D→ℝ := fun w=>if w∈ active a x then c w else 0
    have he : Feasible b x e := by
      constructor
      · intro w hw
        unfold e
        split
        · exact hc.1 w (active_subset a x ‹_›)
        · norm_num
      · unfold e
        rw [rep_extend b (active a x) hs',
          rep_restrict a (active a x) (active_subset a x) c (fun v hv hn=>inactive_zero hc hv hn),hc.2]
    intro v hv
    exact active_mem.mpr ⟨hs' hv,e,he,by simp [e,hv,hcp v hv]⟩
  exact Subset.antisymm (one s t hs ht hx hy) (one t s ht hs hy hx)

/-- A face is characterized by support closure under nonnegative
representations in its ambient cone. -/
def IsFaceOf (t s:Finset (LV D)) : Prop :=
  t⊆ s ∧ ∀ y:RV D,InCone t y→∀ c,Feasible s y c→∀ v∈ s,0< c v→ v∈ t

/-- Every active-support set is an actual face: positive support
outside it would let us subtract a small amount from the all-positive
representation of x and manufacture an outside active ray. -/
theorem active_is_face (s:Finset (LV D)) (x:RV D) (hx:InCone s x) :
    IsFaceOf (active s x) s := by
  classical
  let t := active s x
  have hts : t⊆ s := active_subset s x
  refine ⟨hts,?_⟩
  intro y hy d hd v hv hvp
  obtain ⟨c,hc,hcp⟩ := active_restriction s x hx
  obtain ⟨e,he⟩ := hy
  have hlocal : ∀ w∈ t,∃ δ:ℝ,0<δ ∧ ∀ q:ℝ,0< q→ q<δ→0< c w+q*(-e w) := by
    intro w hw
    exact DouaiStar.small_pos _ _ (hcp w hw)
  obtain ⟨δ,hδ,hsmall⟩ := DouaiStar.finite_small t _ hlocal
  let q : ℝ := δ/2
  have hq : 0< q := by dsimp [q];linarith
  have hqδ : q<δ := by dsimp [q];linarith
  let f0 : LV D→ℝ := fun w=>if w∈ t then c w-q*e w else 0
  let f : LV D→ℝ := fun w=>f0 w+q*d w
  have hf : Feasible s x f := by
    constructor
    · intro w hw
      unfold f f0
      have hdw := mul_nonneg hq.le (hd.1 w hw)
      split
      · have hh := hsmall q hq hqδ w ‹_›
        linarith
      · linarith
    · have hr0 : rep s f0=x-q • y := by
        unfold f0
        rw [rep_extend s t hts]
        have hh : (fun w=>c w-q*e w)=(fun w=>1*c w+(-q)*e w) := by ext w;ring
        rw [hh,rep_linear,hc.2,he.2]
        ext i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
        ring
      have hff : f=(fun w=>1*f0 w+q*d w) := by ext w;unfold f;ring
      rw [hff,rep_linear,hr0,hd.2]
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      ring
  by_contra hn
  have hp : 0< f v := by unfold f f0;rw [if_neg hn,zero_add];exact mul_pos hq hvp
  exact hn (active_mem.mpr ⟨hv,f,hf,hp⟩)

end DouaiBarycentric
end

-- MaxPeel.lean
section
namespace DouaiBarycentric
open DouaiStellar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

def localRep (s:Finset (LV D)) (c:↥s→ℝ) : RV D :=
  fun i=>∑ v:↥s,c v*(v.val i:ℝ)

omit [Fintype D] [DecidableEq D] in
theorem localRep_eq (s:Finset (LV D)) (c:LV D→ℝ) :
    localRep s (fun v=>c v.val)=rep s c := by
  ext i
  unfold localRep rep
  exact sum_attach s (fun v=>c v*(v i:ℝ))

noncomputable def extendLocal (s:Finset (LV D)) (c:↥s→ℝ) : LV D→ℝ := by
  classical
  exact fun v=>if h:v∈ s then c ⟨v,h⟩ else 0

omit [DecidableEq D] in
theorem extendLocal_mem (s:Finset (LV D)) (c:↥s→ℝ) (v:↥s) :
    extendLocal s c v.val=c v := by
  unfold extendLocal
  rw [dif_pos v.property]

omit [DecidableEq D] in
theorem extendLocal_rep (s:Finset (LV D)) (c:↥s→ℝ) :
    rep s (extendLocal s c)=localRep s c := by
  rw [←localRep_eq]
  congr
  funext v
  exact extendLocal_mem s c v

omit [DecidableEq D] in
theorem scalar_localRep (s:Finset (LV D)) (c:↥s→ℝ) (l:RV D) :
    scalar l (localRep s c)=∑ v:↥s,c v*scalar l (castVec v.val) := by
  unfold scalar localRep castVec
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype D] [DecidableEq D] in
theorem continuous_localRep (s:Finset (LV D)) : Continuous (localRep s) := by
  apply continuous_pi
  intro i
  unfold localRep
  exact continuous_finsetSum _ (fun v _=>(continuous_apply v).mul continuous_const)

def CommonFeasible (s:Finset (LV D)) (x:RV D) : Set ((↥s→ℝ)×ℝ) :=
  {p | localRep s p.1=x ∧ 0≤ p.2 ∧ ∀ v, p.2≤ p.1 v}

omit [Fintype D] [DecidableEq D] in
theorem common_closed (s:Finset (LV D)) (x:RV D) :
    IsClosed (CommonFeasible s x) := by
  have h1 : IsClosed {p:(↥s→ℝ)×ℝ|localRep s p.1=x} :=
    isClosed_eq ((continuous_localRep s).comp continuous_fst) continuous_const
  have h2 : IsClosed {p:(↥s→ℝ)×ℝ|(0:ℝ)≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have h3 : IsClosed (⋂ v:↥s,{p:(↥s→ℝ)×ℝ|p.2≤ p.1 v}) :=
    isClosed_iInter (fun v=>isClosed_le continuous_snd ((continuous_apply v).comp continuous_fst))
  have he : CommonFeasible s x = {p |localRep s p.1=x} ∩
      ({p|(0:ℝ)≤ p.2} ∩ ⋂ v:↥s,{p|p.2≤ p.1 v}) := by
    ext p
    simp [CommonFeasible]
  rw [he]
  exact h1.inter (h2.inter h3)

omit [DecidableEq D] in
/-- Feasible coefficient vectors are bounded in a pointed cone by
a positive linear functional, so their feasible common amounts
form a compact problem, with no assumed attainment. -/
theorem common_compact (s:Finset (LV D)) (x:RV D) (hs:s.Nonempty)
    (l:RV D) (hl:∀ v∈ s,0< scalar l (castVec v)) :
    IsCompact (CommonFeasible s x) := by
  classical
  let U : ℝ := 1+∑ v:↥s,|scalar l x / scalar l (castVec v.val)|
  let B : Set ((↥s→ℝ)×ℝ) := (Set.univ.pi fun _:↥s=>Set.Icc (0:ℝ) U) ×ˢ Set.Icc 0 U
  have hB : IsCompact B := (isCompact_univ_pi (fun _:↥s=>isCompact_Icc)).prod isCompact_Icc
  apply hB.of_isClosed_subset (common_closed s x)
  intro p hp
  change localRep s p.1=x ∧ 0≤ p.2 ∧ ∀ v,p.2≤ p.1 v at hp
  have hnon : ∀ v:↥s,0≤ p.1 v := fun v=>le_trans hp.2.1 (hp.2.2 v)
  have hlp : ∀ v:↥s,0< scalar l (castVec v.val) := fun v=>hl v.val v.property
  have hup : ∀ v:↥s,p.1 v≤ U := by
    intro v
    have ht : p.1 v*scalar l (castVec v.val)≤ scalar l x := by
      rw [←hp.1,scalar_localRep]
      exact single_le_sum (fun r _=>mul_nonneg (hnon r) (hlp r).le) (mem_univ v)
    have hdiv := (le_div_iff₀ (hlp v)).mpr ht
    have hsum : |scalar l x / scalar l (castVec v.val)|≤
        ∑ r:↥s,|scalar l x / scalar l (castVec r.val)| :=
      single_le_sum (f := fun r : ↥s => |scalar l x / scalar l (castVec r.val)|) (fun _ _=>abs_nonneg _) (mem_univ v)
    have hh := le_abs_self (scalar l x / scalar l (castVec v.val))
    unfold U
    linarith
  have hU : p.2≤ U := by
    obtain ⟨v,hv⟩ := hs
    exact le_trans (hp.2.2 ⟨v,hv⟩) (hup ⟨v,hv⟩)
  change p.1∈ Set.univ.pi (fun _:↥s=>Set.Icc (0:ℝ) U) ∧ p.2∈ Set.Icc 0 U
  exact ⟨Set.mem_pi.mpr (fun v _=>⟨hnon v,hup v⟩),⟨hp.2.1,hU⟩⟩

omit [DecidableEq D] in
/-- The maximum uniform coefficient of a cone-point with every ray
active exists and is strictly positive. -/
theorem maximum_common (s:Finset (LV D)) (x:RV D) (hs:s.Nonempty)
    (l:RV D) (hl:∀ v∈ s,0< scalar l (castVec v))
    (hcpos:∃ c,Feasible s x c ∧ ∀ v∈ s,0< c v) :
    ∃ (c:LV D→ℝ) (t:ℝ),Feasible s x c ∧ 0< t ∧ (∀ v∈ s,t≤ c v) ∧
      ∀ d:LV D→ℝ,Feasible s x d→∀ q:ℝ,0≤ q→(∀ v∈ s,q≤ d v)→ q≤ t := by
  classical
  obtain ⟨c0,hc0,hp0⟩ := hcpos
  obtain ⟨v0,hv0,hmin⟩ := exists_min_image s c0 hs
  let p0 : (↥s→ℝ)×ℝ := (fun v=>c0 v.val,c0 v0)
  have hp : p0∈ CommonFeasible s x := by
    change localRep s (fun v=>c0 v.val)=x ∧ 0≤ c0 v0 ∧ ∀ v:↥s,c0 v0≤ c0 v.val
    exact ⟨(localRep_eq s c0).trans hc0.2,(hp0 v0 hv0).le,fun v=>hmin v.val v.property⟩
  obtain ⟨p,hpmax,hmax⟩ := (common_compact s x hs l hl).exists_isMaxOn
    ⟨p0,hp⟩ continuous_snd.continuousOn
  change localRep s p.1=x ∧ 0≤ p.2 ∧ ∀ v,p.2≤ p.1 v at hpmax
  let c := extendLocal s p.1
  have htpos : 0< p.2 := lt_of_lt_of_le (hp0 v0 hv0) (hmax hp)
  refine ⟨c,p.2,⟨?_,?_⟩,htpos,?_,?_⟩
  · intro v hv
    have he := extendLocal_mem s p.1 ⟨v,hv⟩
    dsimp [c]
    rw [he]
    exact le_trans hpmax.2.1 (hpmax.2.2 ⟨v,hv⟩)
  · exact (extendLocal_rep s p.1).trans hpmax.1
  · intro v hv
    have he := extendLocal_mem s p.1 ⟨v,hv⟩
    dsimp [c]
    rw [he]
    exact hpmax.2.2 ⟨v,hv⟩
  · intro d hd q hq hqv
    let z : (↥s→ℝ)×ℝ := (fun v=>d v.val,q)
    have hz : z∈ CommonFeasible s x :=
      ⟨(localRep_eq s d).trans hd.2,hq,fun v=>hqv _ v.property⟩
    exact hmax hz

end DouaiBarycentric
end

-- Peel.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

def bary (s:Finset (LV D)) : LV D :=
  fun i=>∑ v∈ s,v i

omit [Fintype D] [DecidableEq D] in
theorem bary_rep (s:Finset (LV D)) :
    rep s (fun _=>1)=castVec (bary s) := by
  ext i
  simp [rep,castVec,bary]

omit [Fintype D] [DecidableEq D] in
theorem inCone_mono {s t:Finset (LV D)} (hst:s⊆ t) {x:RV D}
    (hx:InCone s x) : InCone t x := by
  classical
  obtain ⟨c,hc⟩ := hx
  refine ⟨fun v=>if v∈ s then c v else 0,⟨?_,?_⟩⟩
  · intro v hv
    dsimp
    split
    · exact hc.1 v ‹_›
    · norm_num
  · rw [rep_extend t s hst,hc.2]

omit [Fintype D] [DecidableEq D] in
theorem active_nonempty {s:Finset (LV D)} {x:RV D} (hx:InCone s x)
    (hn:x≠0) : (active s x).Nonempty := by
  by_contra h
  have he := not_nonempty_iff_eq_empty.mp h
  obtain ⟨c,hc,hcp⟩ := active_restriction s x hx
  apply hn
  rw [he] at hc
  rw [←hc.2]
  ext i
  simp [rep]

omit [Fintype D] [DecidableEq D] in
theorem active_subset_of_face {s t:Finset (LV D)} {y:RV D}
    (hf:IsFaceOf t s) (hy:InCone t y) : active s y⊆ t := by
  intro v hv
  obtain ⟨hvs,c,hc,hpos⟩ := active_mem.mp hv
  exact hf.2 y hy c hc v hvs hpos

omit [Fintype D] [DecidableEq D] in
theorem active_of_positive_face {s t:Finset (LV D)} {x:RV D}
    (hf:IsFaceOf t s)
    (hcpos:∃ c,Feasible t x c ∧ ∀ v∈ t,0< c v) : active s x=t := by
  classical
  obtain ⟨c,hc,hcp⟩ := hcpos
  apply Subset.antisymm (active_subset_of_face hf ⟨c,hc⟩)
  intro v hv
  let d : LV D→ℝ := fun w=>if w∈ t then c w else 0
  have hd:Feasible s x d := by
    constructor
    · intro w hw
      dsimp [d]
      split
      · exact hc.1 w ‹_›
      · norm_num
    · dsimp [d]
      rw [rep_extend s t hf.1,hc.2]
  exact active_mem.mpr ⟨hf.1 hv,d,hd,by simp [d,hv,hcp v hv]⟩

omit [Fintype D] [DecidableEq D] in
theorem active_bary_face {s t:Finset (LV D)} (hf:IsFaceOf t s) :
    active s (castVec (bary t))=t := by
  apply active_of_positive_face hf
  exact ⟨fun _=>1,⟨fun _ _=>zero_le_one,bary_rep t⟩,fun _ _=>zero_lt_one⟩

/-- A nonzero point can be peeled by a strictly positive multiple
of its active-face baryray, leaving a point on a proper subface. -/
theorem maximal_peel (F:GeneralFan D) {s:Finset (LV D)} (hs:s∈ F.cones)
    {x:RV D} (hx:InCone s x) (hn:x≠0) :
    ∃ (t:ℝ) (y:RV D),0< t ∧ x=t • castVec (bary (active s x))+y ∧
      InCone (active s x) y ∧ active s y ⊂ active s x := by
  classical
  let a := active s x
  have ha : a.Nonempty := active_nonempty hx hn
  obtain ⟨l,hl⟩ := F.pointed s hs
  obtain ⟨c,t,hc,ht,hct,hmax⟩ := maximum_common a x ha l
    (fun v hv=>hl v (active_subset s x hv)) (active_restriction s x hx)
  let y:RV D := x-t • castVec (bary a)
  let e:LV D→ℝ := fun v=>c v-t
  have he:Feasible a y e := by
    constructor
    · intro v hv
      dsimp [e]
      linarith [hct v hv]
    · have heq:e=(fun v=>1*c v+(-t)*1) := by ext v; dsimp [e];ring
      rw [heq,rep_linear,hc.2,bary_rep]
      ext i
      simp [y,sub_eq_add_neg]
  have hsub : active s y⊆ a := active_subset_of_face (active_is_face s x hx) ⟨e,he⟩
  have hneq : active s y≠ a := by
    intro hh
    have hys := inCone_mono (active_subset s x) ⟨e,he⟩
    obtain ⟨d,hd,hdp⟩ := active_restriction s y hys
    rw [hh] at hd hdp
    obtain ⟨v,hv,hmin⟩ := exists_min_image a d ha
    have hpos := hdp v hv
    let g:LV D→ℝ := fun w=>d w+t
    have hg:Feasible a x g := by
      constructor
      · intro w hw
        dsimp [g]
        linarith [hd.1 w hw]
      · have hgq:g=(fun w=>1*d w+t*1) := by ext w;dsimp [g];ring
        rw [hgq,rep_linear,hd.2,bary_rep]
        ext i
        simp [y]
    have hle := hmax g hg (t+d v) (by linarith)
      (fun w hw=>by dsimp [g];linarith [hmin w hw])
    linarith
  refine ⟨t,y,ht,?_,⟨e,he⟩,Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩⟩
  ext i
  simp [y,a]

end DouaiBarycentric
end

-- Flag.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} 

/-- Descending flags of nonempty faces with strictly positive barycentric
weights. The recursive representation encodes strict face inclusion. -/
inductive FlagRep (s:Finset (LV D)) : RV D→ List (Finset (LV D)×ℝ)→ Prop
| nil : FlagRep s 0 []
| cons {f:Finset (LV D)} {t:ℝ} {y:RV D} {l:List (Finset (LV D)×ℝ)}
    (hf:IsFaceOf f s) (hne:f.Nonempty) (ht:0< t)
    (rest:FlagRep s y l) (nest:∀ p∈ l,p.1⊂f) :
    FlagRep s (t • castVec (bary f)+y) ((f,t)::l)

theorem bary_add_pos {f:Finset (LV D)} {t:ℝ} (ht:0< t)
    {y:RV D} (hy:InCone f y) :
    ∃ c,Feasible f (t • castVec (bary f)+y) c ∧ ∀ v∈ f,0< c v := by
  obtain ⟨d,hd⟩ := hy
  let c : LV D→ℝ := fun v=>t*1+1*d v
  have hp : ∀ v∈ f,0< c v := by intro v hv;dsimp [c];linarith [hd.1 v hv]
  refine ⟨c,⟨fun v hv=>(hp v hv).le,?_⟩,hp⟩
  dsimp [c]
  rw [rep_linear,bary_rep,hd.2,one_smul]

theorem FlagRep.inCone_super {s:Finset (LV D)} {x:RV D} {l:List (Finset (LV D)×ℝ)}
    (h:FlagRep s x l) (f:Finset (LV D)) (hsub:∀ p∈ l,p.1⊆ f) : InCone f x := by
  induction h generalizing f with
  | nil =>
    refine ⟨fun _=>0,⟨fun _ _=>le_rfl,?_⟩⟩
    ext i
    simp [rep]
  | @cons g t y l hg hne ht hrest hnest ih =>
    have hy : InCone g y := ih g (fun p hp=>(hnest p hp).1)
    obtain ⟨c,hc,_⟩ := bary_add_pos ht hy
    exact inCone_mono (hsub (g,t) (by simp)) ⟨c,hc⟩

theorem FlagRep.inCone {s:Finset (LV D)} {x:RV D} {l:List (Finset (LV D)×ℝ)}
    (h:FlagRep s x l) : InCone s x := by
  cases h with
  | nil =>
    exact FlagRep.inCone_super (s:=s) FlagRep.nil s (by simp)
  | @cons f t y l hf hne ht hrest hnest =>
    exact (FlagRep.cons hf hne ht hrest hnest).inCone_super s (by
      intro p hp
      rcases List.mem_cons.mp hp with he|he
      · subst p;exact hf.1
      · exact Subset.trans (hnest p he).1 hf.1)

theorem FlagRep.active_cons {s f:Finset (LV D)} {x:RV D}
    {t:ℝ} {l:List (Finset (LV D)×ℝ)}
    (h:FlagRep s x ((f,t)::l)) : active s x=f := by
  cases h with
  | cons hf hne ht hrest hnest =>
    have hy := hrest.inCone_super f (fun p hp=>(hnest p hp).1)
    exact active_of_positive_face hf (bary_add_pos ht hy)

variable [Fintype D]

theorem FlagRep.active_nil {s:Finset (LV D)}
    (l:RV D) (hl:∀ v∈ s,0< scalar l (castVec v)) :
    active s 0=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hvs,c,hc,hp⟩ := active_mem.mp hv
  have he : scalar l (rep s c)=scalar l (0:RV D) := congrArg (scalar l) hc.2
  have hzero : scalar l (0:RV D)=0 := by simp [scalar]
  rw [hzero,scalar_rep] at he
  have hle : c v * scalar l (castVec v) ≤ ∑ w∈ s,c w * scalar l (castVec w) :=
    single_le_sum (fun w hw=>mul_nonneg (hc.1 w hw) (hl w hw).le) hvs
  rw [he] at hle
  exact (not_le_of_gt (mul_pos hp (hl v hvs))) hle

theorem FlagRep.active_bound {s f:Finset (LV D)} {y:RV D}
    {l:List (Finset (LV D)×ℝ)}
    (h:FlagRep s y l) (hne:f.Nonempty)
    (ll:RV D) (hl:∀ v∈ s,0< scalar ll (castVec v))
    (hnest:∀ p∈ l,p.1⊂f) : active s y⊂f := by
  cases h with
  | nil =>
    rw [FlagRep.active_nil ll hl]
    exact empty_ssubset.mpr hne
  | @cons g t z l hg hgn ht hrest hng =>
    rw [FlagRep.active_cons (FlagRep.cons hg hgn ht hrest hng)]
    exact hnest (g,t) (by simp)
  
variable [DecidableEq D]

theorem GeneralFan.flag_exists (F:GeneralFan D) {s:Finset (LV D)} (hs:s∈ F.cones)
    (x:RV D) (hx:InCone s x) :
    ∃ l,FlagRep s x l ∧ ∀ p∈ l,p.1⊆ active s x := by
  classical
  by_cases hn:x=0
  · subst x
    exact ⟨[],FlagRep.nil,by simp⟩
  obtain ⟨t,y,ht,heq,hy,hsub⟩ := maximal_peel F hs hx hn
  have hys : InCone s y := inCone_mono (active_subset s x) hy
  obtain ⟨l,hl,hbound⟩ := GeneralFan.flag_exists F hs y hys
  have hnest : ∀ p∈ l,p.1⊂active s x := fun p hp=>Finset.ssubset_of_subset_of_ssubset (hbound p hp) hsub
  refine ⟨(active s x,t)::l,?_,?_⟩
  · have h := FlagRep.cons (active_is_face s x hx) (active_nonempty hx hn) ht hl hnest
    exact Eq.mp (congrArg (fun u=>FlagRep s u ((active s x,t)::l)) heq.symm) h
  · intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p;exact Subset.refl _
    · exact (hnest p h).1
termination_by (active s x).card
decreasing_by exact card_lt_card hsub

end DouaiBarycentric
end

-- Unique.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Two positive descending flags in any original fan cones representing
the same geometric point coincide including every coefficient. -/
theorem GeneralFan.flag_unique (F:GeneralFan D) {s z:Finset (LV D)}
    (hs:s∈ F.cones) (hz:z∈ F.cones) {x:RV D}
    {l m:List (Finset (LV D)×ℝ)} {x':RV D}
    (h:FlagRep s x l) (g:FlagRep z x' m) (heq:x=x') : l=m := by
  classical
  obtain ⟨ls,hls⟩ := F.pointed s hs
  obtain ⟨lz,hlz⟩ := F.pointed z hz
  induction h generalizing m x' with
  | nil =>
    cases g with
    | nil => rfl
    | @cons f t y l hf hn ht hrest hnest =>
      have hact := FlagRep.active_cons (FlagRep.cons hf hn ht hrest hnest)
      have hz0 := FlagRep.active_nil lz hlz
      rw [←hact,←heq] at hn
      rw [hz0] at hn
      exact (Finset.not_nonempty_empty hn).elim
  | @cons f a y l hf hfn ha hrest hnest ih =>
    cases g with
    | nil =>
      have hact := FlagRep.active_cons (FlagRep.cons hf hfn ha hrest hnest)
      have hs0 := FlagRep.active_nil ls hls
      rw [←hact,heq] at hfn
      rw [hs0] at hfn
      exact (Finset.not_nonempty_empty hfn).elim
    | @cons f' b y' m hf' hf'n hb hrest' hnest' =>
      have h1 := FlagRep.cons hf hfn ha hrest hnest
      have h2 := FlagRep.cons hf' hf'n hb hrest' hnest'
      have hsame := F.active_eq hs hz h1.inCone (heq.symm ▸ h2.inCone)
      have hfg : f=f' := (h1.active_cons.symm.trans hsame).trans ((congrArg (active z) heq).trans h2.active_cons)
      subst f'
      have hyf := hrest.inCone_super f (fun p hp=>(hnest p hp).1)
      have hyf' := hrest'.inCone_super f (fun p hp=>(hnest' p hp).1)
      have hbound := hrest.active_bound hfn ls hls hnest
      have hbound' := hrest'.active_bound hf'n lz hlz hnest'
      have hab : a=b := by
        apply le_antisymm
        · by_contra! hba
          have hy' : y'=(a-b) • castVec (bary f)+y := by
            ext i
            have hh := congrFun ‹a • castVec (bary f)+y=b • castVec (bary f)+y'› i
            simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
            nlinarith
          have he := active_of_positive_face hf' (bary_add_pos (sub_pos.mpr hba) hyf)
          rw [←hy'] at he
          rw [he] at hbound'
          exact (ssubset_irrefl _ hbound')
        · by_contra! hab
          have hy : y=(b-a) • castVec (bary f)+y' := by
            ext i
            have hh := congrFun ‹a • castVec (bary f)+y=b • castVec (bary f)+y'› i
            simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
            nlinarith
          have he := active_of_positive_face hf (bary_add_pos (sub_pos.mpr hab) hyf')
          rw [←hy] at he
          rw [he] at hbound
          exact (ssubset_irrefl _ hbound)
      subst b
      have hyy : y=y' := add_left_cancel ‹a • castVec (bary f)+y=a • castVec (bary f)+y'›
      exact congrArg (List.cons (f,a)) (ih hrest' hyy)

end DouaiBarycentric
end

-- FlagValue.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*}

def flagValue (l:List (Finset (LV D)×ℝ)) : RV D :=
  (l.map fun p=>p.2 • castVec (bary p.1)).sum

theorem flagValue_cons (f:Finset (LV D)) (t:ℝ) (l:List (Finset (LV D)×ℝ)) :
    flagValue ((f,t)::l)=t • castVec (bary f)+flagValue l := by
  simp [flagValue]

theorem FlagRep.of_list {s:Finset (LV D)} (l:List (Finset (LV D)×ℝ))
    (hface:∀ p∈ l,IsFaceOf p.1 s ∧ p.1.Nonempty ∧ 0< p.2)
    (hnest:l.Pairwise (fun p q=>q.1⊂p.1)) : FlagRep s (flagValue l) l := by
  induction l with
  | nil => exact FlagRep.nil
  | cons p l ih =>
    obtain ⟨f,t⟩ := p
    obtain ⟨hf,hn,ht⟩ := hface (f,t) (by simp)
    have htail := List.pairwise_cons.mp hnest
    rw [flagValue_cons]
    exact FlagRep.cons hf hn ht (ih (fun p hp=>hface p (by simp [hp])) htail.2) htail.1

/-- Removing zero-weight entries does not alter the represented vector. -/
noncomputable def positiveFlag (l:List (Finset (LV D)×ℝ)) :
    List (Finset (LV D)×ℝ) :=
  l.filter fun p=>0< p.2

theorem positiveFlag_value (l:List (Finset (LV D)×ℝ))
    (hn:∀ p∈ l,0≤ p.2) : flagValue (positiveFlag l)=flagValue l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨f,t⟩ := p
    have ht := hn (f,t) (by simp)
    have hit := ih (fun p hp=>hn p (by simp [hp]))
    by_cases hpos:0< t
    · rw [show positiveFlag ((f,t)::l)=(f,t)::positiveFlag l by simp [positiveFlag,hpos]]
      rw [flagValue_cons,flagValue_cons,hit]
    · have he:t=0 := by linarith
      rw [show positiveFlag ((f,t)::l)=positiveFlag l by simp [positiveFlag,hpos]]
      rw [hit,flagValue_cons,he,zero_smul,zero_add]

theorem positiveFlag_valid {s:Finset (LV D)} (l:List (Finset (LV D)×ℝ))
    (hface:∀ p∈ l,IsFaceOf p.1 s ∧ p.1.Nonempty)
    (hnest:l.Pairwise (fun p q=>q.1⊂p.1)) :
    FlagRep s (flagValue (positiveFlag l)) (positiveFlag l) := by
  apply FlagRep.of_list
  · intro p hp
    have hh := List.mem_filter.mp hp
    exact ⟨(hface p hh.1).1,(hface p hh.1).2,of_decide_eq_true hh.2⟩
  · exact hnest.sublist (List.filter_sublist)

variable [Fintype D] [DecidableEq D]

/-- A geometric baryray determines its entire original face. -/
theorem GeneralFan.bary_inj (F:GeneralFan D) {s z f g:Finset (LV D)}
    (hs:s∈ F.cones) (hz:z∈ F.cones)
    (hf:IsFaceOf f s) (hg:IsFaceOf g z)
    (he:bary f=bary g) : f=g := by
  have hx:InCone f (castVec (bary f)) := ⟨fun _=>1,fun _ _=>zero_le_one,bary_rep f⟩
  have hy:InCone g (castVec (bary g)) := ⟨fun _=>1,fun _ _=>zero_le_one,bary_rep g⟩
  have hh := F.active_eq hs hz (inCone_mono hf.1 hx) (inCone_mono hg.1 (he.symm ▸ hy))
  rw [active_bary_face hf,he,active_bary_face hg] at hh
  exact hh

/-- The positive parts of any nonnegative descending flag expressions
of the same point agree, even when zero weights are included. -/
theorem GeneralFan.positiveFlag_unique (F:GeneralFan D)
    {s z:Finset (LV D)} (hs:s∈ F.cones) (hz:z∈ F.cones)
    (l m:List (Finset (LV D)×ℝ))
    (hl:∀ p∈ l,IsFaceOf p.1 s ∧ p.1.Nonempty ∧ 0≤ p.2)
    (hm:∀ p∈ m,IsFaceOf p.1 z ∧ p.1.Nonempty ∧ 0≤ p.2)
    (hln:l.Pairwise (fun p q=>q.1⊂p.1)) (hmn:m.Pairwise (fun p q=>q.1⊂p.1))
    (he:flagValue l=flagValue m) :
    positiveFlag l=positiveFlag m := by
  apply F.flag_unique hs hz (positiveFlag_valid l (fun p hp=>⟨(hl p hp).1,(hl p hp).2.1⟩) hln)
    (positiveFlag_valid m (fun p hp=>⟨(hm p hp).1,(hm p hp).2.1⟩) hmn)
  rwa [positiveFlag_value l (fun p hp=>(hl p hp).2.2),positiveFlag_value m (fun p hp=>(hm p hp).2.2)]

end DouaiBarycentric
end

-- Chains.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*}

-- Ambient cone is a single finite ray set.
def FaceChain (T:Finset (Finset (LV D))) (s:Finset (LV D)) : Prop :=
  (∀ f∈ T,IsFaceOf f s ∧ f.Nonempty) ∧
  (∀ f∈ T,∀ g∈ T,f⊆ g ∨ g⊆ f)

noncomputable def sortedFaces (T:Finset (Finset (LV D))) : List (Finset (LV D)) :=
  T.toList.mergeSort (fun f g=>decide (g.card≤ f.card))

theorem mem_sortedFaces (T:Finset (Finset (LV D))) (f:Finset (LV D)) :
    f∈ sortedFaces T ↔ f∈ T :=
  (List.mergeSort_perm T.toList _).mem_iff.trans mem_toList

theorem sortedFaces_nodup (T:Finset (Finset (LV D))) : (sortedFaces T).Nodup :=
  (List.mergeSort_perm T.toList _).nodup_iff.mpr T.nodup_toList

theorem sortedFaces_pairwise {T:Finset (Finset (LV D))} {s:Finset (LV D)}
    (h:FaceChain T s) : (sortedFaces T).Pairwise (fun f g=>g⊂f) := by
  have hs : (sortedFaces T).Pairwise (fun f g=>g.card≤ f.card) := by
    apply List.Pairwise.imp (fun h=>of_decide_eq_true h)
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    · intro a b
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact le_total _ _
  have hd : (sortedFaces T).Pairwise (·≠·) := sortedFaces_nodup T
  have hboth := hs.imp₂ (fun a b hle hne=>And.intro hle hne) hd
  apply hboth.imp_of_mem
  intro a b ha hb hle
  have ha' := (mem_sortedFaces T a).mp ha
  have hb' := (mem_sortedFaces T b).mp hb
  rcases h.2 a ha' b hb' with hab|hba
  · have eq := eq_of_subset_of_card_le hab hle.1
    exact (hle.2 eq).elim
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨hba,Ne.symm hle.2⟩

noncomputable def chainFlag (T:Finset (Finset (LV D))) (c:Finset (LV D)→ℝ) :
    List (Finset (LV D)×ℝ) :=
  (sortedFaces T).map (fun f=>(f,c f))

theorem chainFlag_value (T:Finset (Finset (LV D))) (c:Finset (LV D)→ℝ) :
    flagValue (chainFlag T c)=∑ f∈ T,c f • castVec (bary f) := by
  classical
  unfold flagValue chainFlag
  rw [List.map_map]
  change ((sortedFaces T).map (fun f=>c f • castVec (bary f))).sum=_
  have hs : (sortedFaces T).toFinset=T := by ext f;simp [mem_sortedFaces]
  rw [←List.sum_toFinset (fun f=>c f • castVec (bary f)) (sortedFaces_nodup T),hs]

theorem chainFlag_face {T:Finset (Finset (LV D))} {s:Finset (LV D)}
    (h:FaceChain T s) (c:Finset (LV D)→ℝ) (hc:∀ f∈ T,0≤ c f) :
    ∀ p∈ chainFlag T c,IsFaceOf p.1 s ∧ p.1.Nonempty ∧ 0≤ p.2 := by
  intro p hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  have hmem := (mem_sortedFaces T f).mp hf
  exact ⟨(h.1 f hmem).1,(h.1 f hmem).2,hc f hmem⟩

theorem chainFlag_nested {T:Finset (Finset (LV D))} {s:Finset (LV D)}
    (h:FaceChain T s) (c:Finset (LV D)→ℝ) :
    (chainFlag T c).Pairwise (fun p q=>q.1⊂p.1) := by
  unfold chainFlag
  exact List.pairwise_map.mpr (sortedFaces_pairwise h)

theorem mem_positive_chainFlag_iff {T:Finset (Finset (LV D))}
    {c:Finset (LV D)→ℝ} {f:Finset (LV D)} {t:ℝ} :
    (f,t)∈ positiveFlag (chainFlag T c) ↔ f∈ T ∧ t=c f ∧ 0< t := by
  unfold positiveFlag chainFlag
  simp only [List.mem_filter,List.mem_map,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨g,hg,hgf,hgt⟩,ht⟩
    subst g
    exact ⟨(mem_sortedFaces T f).mp hg,hgt.symm,ht⟩
  · rintro ⟨hf,rfl,ht⟩
    exact ⟨⟨f,(mem_sortedFaces T f).mpr hf,rfl,rfl⟩,ht⟩

variable [Fintype D] [DecidableEq D]

/-- Exact coefficient equality for all nonnegative expressions in two
arbitrary face chains of the original fan. -/
theorem GeneralFan.chain_coeff_eq (F:GeneralFan D)
    {T U:Finset (Finset (LV D))} {s z:Finset (LV D)}
    (hs:s∈ F.cones) (hz:z∈ F.cones)
    (hT:FaceChain T s) (hU:FaceChain U z)
    (c d:Finset (LV D)→ℝ) (hc:∀ f∈ T,0≤ c f) (hd:∀ f∈ U,0≤ d f)
    (he:∑ f∈ T,c f • castVec (bary f)=∑ f∈ U,d f • castVec (bary f)) :
    ∀ f,(if f∈ T then c f else 0)=(if f∈ U then d f else 0) := by
  classical
  have eq := F.positiveFlag_unique hs hz (chainFlag T c) (chainFlag U d)
    (chainFlag_face hT c hc) (chainFlag_face hU d hd)
    (chainFlag_nested hT c) (chainFlag_nested hU d)
    (by rw [chainFlag_value,chainFlag_value,he])
  intro f
  have forward : ∀ f∈ T,0< c f→ f∈ U ∧ d f=c f := by
    intro f hf hp
    have hm : (f,c f)∈ positiveFlag (chainFlag T c) :=
      mem_positive_chainFlag_iff.mpr ⟨hf,rfl,hp⟩
    rw [eq] at hm
    obtain ⟨hU,hd,_⟩ := mem_positive_chainFlag_iff.mp hm
    exact ⟨hU,hd.symm⟩
  have backward : ∀ f∈ U,0< d f→ f∈ T ∧ c f=d f := by
    intro f hf hp
    have hm : (f,d f)∈ positiveFlag (chainFlag U d) :=
      mem_positive_chainFlag_iff.mpr ⟨hf,rfl,hp⟩
    rw [←eq] at hm
    obtain ⟨hT,hc,_⟩ := mem_positive_chainFlag_iff.mp hm
    exact ⟨hT,hc.symm⟩
  by_cases hfc:f∈ T ∧ 0< c f
  · obtain ⟨hfu,hdf⟩ := forward f hfc.1 hfc.2
    simp [hfc.1,hfu,hdf]
  · by_cases hfd:f∈ U ∧ 0< d f
    · obtain ⟨hft,hcf⟩ := backward f hfd.1 hfd.2
      exact (hfc ⟨hft,hcf.symm ▸ hfd.2⟩).elim
    · have h1 : (if f∈ T then c f else 0)=0 := by
        split
        · have h := hc f ‹_›
          by_contra hn
          exact hfc ⟨‹_›,lt_of_le_of_ne h (Ne.symm hn)⟩
        · rfl
      have h2 : (if f∈ U then d f else 0)=0 := by
        split
        · have h := hd f ‹_›
          by_contra hn
          exact hfd ⟨‹_›,lt_of_le_of_ne h (Ne.symm hn)⟩
        · rfl
      rw [h1,h2]

end DouaiBarycentric
end

-- Independent.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

theorem GeneralFan.chain_independent (F:GeneralFan D)
    {T:Finset (Finset (LV D))} {s:Finset (LV D)}
    (hs:s∈ F.cones) (hT:FaceChain T s) :
    LinearIndependent ℝ (fun f:↥T=>castVec (bary f.val)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg f
  let c:Finset (LV D)→ℝ := fun h=>if hh:h∈ T then max 0 (g ⟨h,hh⟩) else 0
  let d:Finset (LV D)→ℝ := fun h=>if hh:h∈ T then max 0 (-g ⟨h,hh⟩) else 0
  have hc:∀ h∈ T,0≤ c h := by intro h hh;simp [c,hh]
  have hd:∀ h∈ T,0≤ d h := by intro h hh;simp [d,hh]
  have he:∑ h∈ T,c h • castVec (bary h)=∑ h∈ T,d h • castVec (bary h) := by
    have hsum : ∑ h∈ T,c h • castVec (bary h)-∑ h∈ T,d h • castVec (bary h)=0 := by
      rw [←sum_sub_distrib]
      calc
        _ = ∑ h:↥T,g h • castVec (bary h.val) := by
          rw [←sum_attach]
          apply sum_congr rfl
          intro w _
          rw [←sub_smul]
          congr 1
          simp only [c,d,dif_pos w.property]
          rcases le_total 0 (g w) with hh|hh
          · rw [max_eq_right hh,max_eq_left (by linarith : -g w≤0)];ring
          · rw [max_eq_left hh,max_eq_right (by linarith : 0≤ -g w)];ring
        _=0 := hg
    exact sub_eq_zero.mp hsum
  have hh := F.chain_coeff_eq hs hs hT hT c d hc hd he f.val
  simp [f.property,c,d] at hh
  rcases le_total 0 (g f) with hp|hp
  · rw [max_eq_right hp,max_eq_left (by linarith : -g f≤0)] at hh
    exact hh
  · rw [max_eq_left hp,max_eq_right (by linarith : 0≤ -g f)] at hh
    linarith

omit [Fintype D] [DecidableEq D] in
theorem FlagRep.faceChain {s:Finset (LV D)} {x:RV D}
    {l:List (Finset (LV D)×ℝ)} (h:FlagRep s x l) :
    ∀ (T:Finset (Finset (LV D))), (∀ f,f∈ T↔∃ t,(f,t)∈ l)→ FaceChain T s := by
  induction h with
  | nil =>
    intro T hT
    constructor
    · intro f hf
      obtain ⟨t,ht⟩ := (hT f).mp hf
      cases ht
    · intro f hf
      obtain ⟨t,ht⟩ := (hT f).mp hf
      cases ht
  | @cons f t y l hf hne ht hrest hnest ih =>
    intro T hT
    classical
    let U := (l.map Prod.fst).toFinset
    have hU:∀ g,g∈ U↔∃ a,(g,a)∈ l := by
      intro g
      simp [U,List.mem_map]
    have hc := ih U hU
    have hTe:T=insert f U := by
      ext g
      rw [hT,mem_insert,hU]
      constructor
      · rintro ⟨a,ha⟩
        rcases List.mem_cons.mp ha with he|he
        · exact Or.inl (congrArg Prod.fst he)
        · exact Or.inr ⟨a,he⟩
      · rintro (rfl|⟨a,ha⟩)
        · exact ⟨t,by simp⟩
        · exact ⟨a,by simp [ha]⟩
    rw [hTe]
    constructor
    · intro g hg
      rcases mem_insert.mp hg with rfl|hg
      · exact ⟨hf,hne⟩
      · exact hc.1 g hg
    · intro g hg j hj
      rcases mem_insert.mp hg with rfl|hg
      · rcases mem_insert.mp hj with rfl|hj
        · exact Or.inl (Subset.refl _)
        · obtain ⟨a,ha⟩ := (hU j).mp hj
          exact Or.inr (hnest (j,a) ha).1
      · rcases mem_insert.mp hj with he|hj
        · rw [he]
          obtain ⟨a,ha⟩ := (hU g).mp hg
          exact Or.inl (hnest (g,a) ha).1
        · exact hc.2 g hg j hj

end DouaiBarycentric
end

-- ChainCover.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*}

theorem FlagRep.faces_coeff {s:Finset (LV D)} {x:RV D}
    {l:List (Finset (LV D)×ℝ)} (h:FlagRep s x l) :
    ∃ (T:Finset (Finset (LV D))) (c:Finset (LV D)→ℝ),
      (∀ f,f∈ T↔∃ t,(f,t)∈ l) ∧ (∀ f∈ T,0≤ c f) ∧
      ∑ f∈ T,c f • castVec (bary f)=x := by
  classical
  induction h with
  | nil =>
    exact ⟨∅,fun _=>0,by simp,by simp,by simp⟩
  | @cons f t y l hf hne ht hrest hnest ih =>
    obtain ⟨T,c,hT,hc,he⟩ := ih
    have hfn:f∉ T := by
      intro hm
      obtain ⟨a,ha⟩ := (hT f).mp hm
      exact (ssubset_irrefl _ (hnest (f,a) ha))
    let d:Finset (LV D)→ℝ := fun g=>if g=f then t else c g
    refine ⟨insert f T,d,?_,?_,?_⟩
    · intro g
      rw [mem_insert,hT]
      constructor
      · rintro (rfl|⟨a,ha⟩)
        · exact ⟨t,by simp⟩
        · exact ⟨a,by simp [ha]⟩
      · rintro ⟨a,ha⟩
        rcases List.mem_cons.mp ha with ha|ha
        · exact Or.inl (congrArg Prod.fst ha)
        · exact Or.inr ⟨a,ha⟩
    · intro g hg
      by_cases he:g=f
      · simp [d,he,ht.le]
      · simp [d,he,hc g ((mem_insert.mp hg).resolve_left he)]
    · rw [sum_insert hfn]
      have heq:∑ g∈ T,d g • castVec (bary g)=y := by
        rw [←he]
        apply sum_congr rfl
        intro g hg
        have hn:g≠ f := fun h=>hfn (h ▸ hg)
        simp [d,hn]
      rw [heq]
      simp [d]

variable [Fintype D] [DecidableEq D]

noncomputable def GeneralFan.allFaces (F:GeneralFan D) : Finset (Finset (LV D)) := by
  classical
  exact F.cones.biUnion (fun s=>s.powerset)

noncomputable def GeneralFan.allChains (F:GeneralFan D) : Finset (Finset (Finset (LV D))) := by
  classical
  exact F.allFaces.powerset.filter (fun T=>∃ s∈ F.cones,FaceChain T s)

theorem GeneralFan.mem_chains (F:GeneralFan D) {T:Finset (Finset (LV D))} :
    T∈ F.allChains ↔ ∃ s∈ F.cones,FaceChain T s := by
  classical
  unfold allChains allFaces
  rw [mem_filter,mem_powerset]
  constructor
  · exact And.right
  · rintro ⟨s,hs,hT⟩
    refine ⟨?_,s,hs,hT⟩
    intro f hf
    exact mem_biUnion.mpr ⟨s,hs,mem_powerset.mpr (hT.1 f hf).1.1⟩

noncomputable def chainCone (T:Finset (Finset (LV D))) : Set (RV D) :=
  {x| ∃ c:Finset (LV D)→ℝ,(∀ f∈ T,0≤ c f) ∧ ∑ f∈ T,c f • castVec (bary f)=x}

theorem GeneralFan.chain_cover (F:GeneralFan D) (x:RV D) :
    ∃ T∈ F.allChains,x∈ chainCone T := by
  obtain ⟨s,hs,hxs⟩ := F.complete x
  obtain ⟨l,hl,_⟩ := F.flag_exists hs x hxs
  obtain ⟨T,c,hT,hc,he⟩ := hl.faces_coeff
  exact ⟨T,(F.mem_chains).mpr ⟨s,hs,hl.faceChain T hT⟩,c,hc,he⟩

theorem GeneralFan.chain_independent_of_mem (F:GeneralFan D)
    {T:Finset (Finset (LV D))} (hT:T∈ F.allChains) :
    LinearIndependent ℝ (fun f:↥T=>castVec (bary f.val)) := by
  obtain ⟨s,hs,h⟩:=F.mem_chains.mp hT
  exact F.chain_independent hs h

end DouaiBarycentric
end

-- FullCover.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def chainMap (T:Finset (Finset (LV D))) : (↥T→ℝ)→ₗ[ℝ] RV D where
  toFun c := ∑ f:↥T,c f • castVec (bary f.val)
  map_add' c d := by simp [add_smul,sum_add_distrib]
  map_smul' a c := by
    change (∑ f:↥T,(a*c f) • castVec (bary f.val))=a • ∑ f:↥T,c f • castVec (bary f.val)
    rw [smul_sum]
    exact sum_congr rfl (fun f _=> (smul_smul a (c f) _).symm)

omit [Fintype D] [DecidableEq D] in
theorem chainMap_eq (T:Finset (Finset (LV D))) (c:Finset (LV D)→ℝ) :
    chainMap T (fun f=>c f.val)=∑ f∈ T,c f • castVec (bary f) := by
  change (∑ f:↥T,c f.val • castVec (bary f.val))=_
  exact sum_attach T (fun f=>c f • castVec (bary f))

omit [Fintype D] [DecidableEq D] in
theorem chainCone_image (T:Finset (Finset (LV D))) :
    chainCone T=chainMap T '' {c:↥T→ℝ|∀ f,0≤ c f} := by
  classical
  ext x
  constructor
  · rintro ⟨c,hc,he⟩
    exact ⟨fun f=>c f.val,fun f=>hc f.val f.property,(chainMap_eq T c).trans he⟩
  · rintro ⟨c,hc,he⟩
    let d:Finset (LV D)→ℝ := fun f=>if h:f∈ T then c ⟨f,h⟩ else 0
    have hd:∀ f∈ T,0≤ d f := by intro f hf;simpa [d,hf] using hc ⟨f,hf⟩
    refine ⟨d,hd,?_⟩
    rw [←chainMap_eq]
    have hdq:(fun f:↥T=>d f.val)=c := by funext f;simp [d,f.property]
    rw [hdq,he]

theorem GeneralFan.chainMap_injective (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (hT:T∈ F.allChains) : Function.Injective (chainMap T) := by
  intro c d he
  funext f
  exact Fintype.linearIndependent_iffₛ.mp (F.chain_independent_of_mem hT) c d he f

theorem GeneralFan.chainCone_closed (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (hT:T∈ F.allChains) : IsClosed (chainCone T) := by
  rw [chainCone_image]
  have hEmb:=LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (F.chainMap_injective hT))
  apply hEmb.isClosedMap
  have he:{c:↥T→ℝ|∀ f,0≤ c f}=⋂ f:↥T,{c:↥T→ℝ|0≤ c f} := by ext c;simp
  rw [he]
  exact isClosed_iInter (fun f=>isClosed_le continuous_const (continuous_apply f))

theorem GeneralFan.chain_card_le (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (hT:T∈ F.allChains) : T.card≤ Fintype.card D := by
  have hh := (F.chain_independent_of_mem hT).fintype_card_le_finrank
  simpa [Module.finrank_pi] using hh

theorem GeneralFan.small_chain_nowhere (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (_hT:T∈ F.allChains) (hcard:T.card< Fintype.card D) :
    IsNowhereDense (chainCone T) := by
  let V := (chainMap T).range
  have hclosed:IsClosed (V:Set (RV D)) := V.closed_of_finiteDimensional
  have hproper:V≠⊤ := by
    intro he
    have hh:=LinearMap.finrank_range_le (chainMap T)
    change Module.finrank ℝ V≤ Module.finrank ℝ (↥T→ℝ) at hh
    rw [he] at hh
    have htop : Module.finrank ℝ (↥(⊤:Submodule ℝ (RV D)))=Fintype.card D := by
      rw [←Module.finrank_pi ℝ (ι:=D)]
      exact LinearEquiv.finrank_eq Submodule.topEquiv
    rw [htop,Module.finrank_pi] at hh
    simp at hh
    omega
  have hnow:IsNowhereDense (V:Set (RV D)) := by
    apply hclosed.isNowhereDense_iff.mpr
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hn
    exact hproper (V.eq_top_of_nonempty_interior' hn)
  apply hnow.mono
  rw [chainCone_image]
  rintro x ⟨c,hc,rfl⟩
  exact ⟨c,rfl⟩

noncomputable def GeneralFan.fullChains (F:GeneralFan D) :
    Finset (Finset (Finset (LV D))) :=
  F.allChains.filter (fun T=>T.card=Fintype.card D)

/-- The full-dimensional parts alone cover every point, since a
nonempty open complement cannot lie in a finite union of proper
linear subspaces. -/
theorem GeneralFan.full_chain_cover (F:GeneralFan D) (x:RV D) :
    ∃ T∈ F.fullChains,x∈ chainCone T := by
  classical
  let B : Set (RV D) := ⋃ T∈ F.fullChains,chainCone T
  let S := F.allChains.filter (fun T=>T.card< Fintype.card D)
  let A : Set (RV D) := ⋃ T∈ S,chainCone T
  have hB:IsClosed B := by
    unfold B
    exact isClosed_biUnion_finset (fun T hT=>F.chainCone_closed (mem_filter.mp hT).1)
  have hA : IsMeagre A := by
    exact isMeagre_biUnion (f := chainCone) S.finite_toSet.countable
      (fun T hT => (F.small_chain_nowhere (mem_filter.mp hT).1 (mem_filter.mp hT).2).isMeagre)
  have hsub:Bᶜ⊆ A := by
    intro y hy
    obtain ⟨T,hT,hyt⟩ := F.chain_cover y
    have hn:T.card≠ Fintype.card D := by
      intro he
      apply hy
      simp only [B,Set.mem_iUnion]
      exact ⟨T,mem_filter.mpr ⟨hT,he⟩,hyt⟩
    have hcard := lt_of_le_of_ne (F.chain_card_le hT) hn
    simp only [A,Set.mem_iUnion]
    exact ⟨T,mem_filter.mpr ⟨hT,hcard⟩,hyt⟩
  have hcnow:=hA.mono hsub
  have hempty : Bᶜ = ∅ := by
    exact Set.not_nonempty_iff_eq_empty.mp fun hn =>
      not_isMeagre_of_isOpen hB.isOpen_compl hn hcnow
  have hx:x∈ B := by
    by_contra hn
    have hh:x∈ Bᶜ := hn
    rw [hempty] at hh
    exact hh
  simpa [B,Set.mem_iUnion] using hx

end DouaiBarycentric
end

-- BaryMatrix.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def fullEquiv (T:Finset (Finset (LV D))) (h:T.card=Fintype.card D) : D≃↥T :=
  Fintype.equivOfCardEq (by simp [h])

noncomputable def chainMatrix (T:Finset (Finset (LV D))) (h:T.card=Fintype.card D) : ZMat D :=
  fun i j=>bary (fullEquiv T h j).val i

omit [DecidableEq D] in
theorem chainMatrix_col (T:Finset (Finset (LV D))) (h:T.card=Fintype.card D) (j:D) :
    column (chainMatrix T h) j=bary (fullEquiv T h j).val := rfl

omit [DecidableEq D] in
theorem chainMatrix_rep (T:Finset (Finset (LV D))) (h:T.card=Fintype.card D) (c:RV D) :
    castMat (chainMatrix T h) *ᵥ c=chainMap T (fun f=>c ((fullEquiv T h).symm f)) := by
  ext i
  change (∑ j:D,(bary (fullEquiv T h j).val i:ℝ)*c j)=
    (∑ f:↥T,c ((fullEquiv T h).symm f) • castVec (bary f.val)) i
  rw [Finset.sum_apply]
  apply Fintype.sum_equiv (fullEquiv T h)
  intro j
  simp [castVec,mul_comm]

theorem GeneralFan.chainMatrix_det (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (hT:T∈ F.allChains) (h:T.card=Fintype.card D) :
    (chainMatrix T h).det≠0 := by
  have hi:LinearIndependent ℝ (castMat (chainMatrix T h)).col := by
    change LinearIndependent ℝ (fun j:D=>castVec (bary (fullEquiv T h j).val))
    exact (F.chain_independent_of_mem hT).comp _ (fullEquiv T h).injective
  classical
  let A:=castMat (chainMatrix T h)
  have hinj : Function.Injective A.mulVecLin := Matrix.mulVec_injective_iff.mpr hi
  have hsur := LinearMap.surjective_of_injective hinj
  choose w hw using (fun j:D=>hsur (fun i:D=>if i=j then 1 else 0))
  let B : Matrix D D ℝ := fun i j=>w j i
  have hm:A*B=1 := by
    ext i j
    have he:=congrFun (hw j) i
    exact he
  have hn:A.det≠0 := by
    intro he
    have hg:=congrArg Matrix.det hm
    rw [Matrix.det_mul,he,zero_mul,Matrix.det_one] at hg
    norm_num at hg
  change (castMat (chainMatrix T h)).det≠0 at hn
  rw [cast_det_eq] at hn
  exact_mod_cast hn

noncomputable def fullMatrix (F:GeneralFan D) (T:↥F.fullChains) : ZMat D :=
  chainMatrix T.val (mem_filter.mp T.property).2

noncomputable def GeneralFan.baryMatrices (F:GeneralFan D) : Finset (ZMat D) := by
  classical
  exact F.fullChains.attach.image (fullMatrix F)

theorem GeneralFan.bary_matrix_det (F:GeneralFan D) {A:ZMat D} (hA:A∈ F.baryMatrices) :
    A.det≠0 := by
  classical
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
  exact F.chainMatrix_det (mem_filter.mp T.property).1 _

theorem GeneralFan.bary_matrix_cover (F:GeneralFan D) (x:RV D) :
    ∃ A∈ F.baryMatrices,∃ c:RV D,(∀ j,0≤ c j) ∧ castMat A *ᵥ c=x := by
  classical
  obtain ⟨T,hT,hx⟩ := F.full_chain_cover x
  obtain ⟨c,hc,hrep⟩ := hx
  have hcard := (mem_filter.mp hT).2
  let A := fullMatrix F ⟨T,hT⟩
  let d:RV D := fun j=>c (fullEquiv T hcard j).val
  have hA:A∈ F.baryMatrices := mem_image.mpr ⟨⟨T,hT⟩,mem_attach _ _,rfl⟩
  refine ⟨A,hA,d,fun j=>hc _ (fullEquiv T hcard j).property,?_⟩
  change castMat (chainMatrix T hcard) *ᵥ d=x
  rw [chainMatrix_rep]
  have he:(fun f:↥T=>d ((fullEquiv T hcard).symm f))=(fun f:↥T=>c f.val) := by
    funext f;simp [d]
  rw [he,chainMap_eq,hrep]

/-- The coefficient of a baryray in a matrix equals the coefficient
of the originating face in its chain. -/
theorem GeneralFan.bary_matrix_coherent (F:GeneralFan D)
    {A B:ZMat D} (hA:A∈ F.baryMatrices) (hB:B∈ F.baryMatrices)
    (c d:RV D) (hc:∀ j,0≤ c j) (hd:∀ j,0≤ d j)
    (he:castMat A *ᵥ c=castMat B *ᵥ d) :
    ∀ v,measure A c v=measure B d v := by
  classical
  obtain ⟨T,_,rfl⟩ := mem_image.mp hA
  obtain ⟨U,_,rfl⟩ := mem_image.mp hB
  have hT := (mem_filter.mp T.property).1
  have hU := (mem_filter.mp U.property).1
  have hct := (mem_filter.mp T.property).2
  have hcu := (mem_filter.mp U.property).2
  obtain ⟨s,hs,hST⟩ := F.mem_chains.mp hT
  obtain ⟨z,hz,hUZ⟩ := F.mem_chains.mp hU
  let e:Finset (LV D)→ℝ := fun f=>if h:f∈ T.val then c ((fullEquiv T.val hct).symm ⟨f,h⟩) else 0
  let g:Finset (LV D)→ℝ := fun f=>if h:f∈ U.val then d ((fullEquiv U.val hcu).symm ⟨f,h⟩) else 0
  have hes:∀ f∈ T.val,0≤ e f := by intro f hf;simp [e,hf,hc]
  have hgs:∀ f∈ U.val,0≤ g f := by intro f hf;simp [g,hf,hd]
  have heq : ∑ f∈ T.val,e f • castVec (bary f)=∑ f∈ U.val,g f • castVec (bary f) := by
    change castMat (chainMatrix T.val hct) *ᵥ c=castMat (chainMatrix U.val hcu) *ᵥ d at he
    rw [chainMatrix_rep,chainMatrix_rep] at he
    rw [←chainMap_eq,←chainMap_eq]
    have h1:(fun f:↥T.val=>e f.val)=(fun f:↥T.val=>c ((fullEquiv T.val hct).symm f)) := by funext f;simp [e,f.property]
    have h2:(fun f:↥U.val=>g f.val)=(fun f:↥U.val=>d ((fullEquiv U.val hcu).symm f)) := by funext f;simp [g,f.property]
    rw [h1,h2,he]
  have hco:=F.chain_coeff_eq hs hz hST hUZ e g hes hgs heq
  intro v
  -- expression as finite sum over union of faces
  have hM : ∀ (R:↥F.fullChains) (k:RV D) (j:Finset (LV D)→ℝ),
      (∀ f:↥R.val,j f.val=k ((fullEquiv R.val (mem_filter.mp R.property).2).symm f)) →
      measure (fullMatrix F R) k v=∑ f∈ R.val,if bary f=v then j f else 0 := by
    intro R k j hj
    unfold DouaiStellar.measure
    rw [←sum_attach R.val (fun f=>if bary f=v then j f else 0)]
    apply Fintype.sum_equiv (fullEquiv R.val (mem_filter.mp R.property).2)
    intro i
    rw [hj]
    simp [fullMatrix,chainMatrix_col]
    split <;> simp_all
  rw [hM T c e (fun f=>by simp [e,f.property]), hM U d g (fun f=>by simp [g,f.property])]
  have hsum (R:Finset (Finset (LV D))) (k:Finset (LV D)→ℝ) (hr:R⊆ T.val∪U.val):
      ∑ f∈ R,(if bary f=v then k f else 0)=
      ∑ f∈ T.val∪U.val,(if bary f=v then if f∈ R then k f else 0 else 0) := by
    rw [←sum_subset hr (fun f _ hf=>by simp [hf])]
    exact sum_congr rfl (fun f hf=>by simp [hf])
  rw [hsum T.val e subset_union_left,hsum U.val g subset_union_right]
  apply sum_congr rfl
  intro f _
  rw [hco f]

/-- A finite complete rational pointed fan admits an actual simplicial
integral matrix fan by barycentric subdivision. No simpliciality or
closed-cone coverage is assumed. -/
noncomputable def GeneralFan.barycentric (F:GeneralFan D) : MatrixFan D where
  cones := F.baryMatrices
  nonsingular := fun _ h=>F.bary_matrix_det h
  complete := F.bary_matrix_cover
  coherent := fun _ hA _ hB c d hc hd he=>F.bary_matrix_coherent hA hB c d hc hd he

end DouaiBarycentric
end

-- GeneralRefinement.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Genuine refinement of the original nonsimplicial fan: every new
closed cone is contained in one of the old closed cones. -/
def RefinesGeneral (G:MatrixFan D) (F:GeneralFan D) : Prop :=
  ∀ A∈ G.cones,∃ s∈ F.cones,∀ c:RV D,(∀ j,0≤ c j)→ InCone s (castMat A *ᵥ c)

theorem GeneralFan.barycentric_refines (F:GeneralFan D) :
    RefinesGeneral F.barycentric F := by
  classical
  intro A hA
  change A∈ F.baryMatrices at hA
  obtain ⟨T,_,rfl⟩ := mem_image.mp hA
  have hT := (mem_filter.mp T.property).1
  have ht := (mem_filter.mp T.property).2
  obtain ⟨s,hs,hchain⟩ := F.mem_chains.mp hT
  refine ⟨s,hs,?_⟩
  intro c hc
  let e:Finset (LV D)→ℝ := fun f=>if h:f∈ T.val then c ((fullEquiv T.val ht).symm ⟨f,h⟩) else 0
  have hnon:∀ f∈ T.val,0≤ e f := by intro f hf; simp [e,hf,hc]
  have hrep:castMat (fullMatrix F T) *ᵥ c=flagValue (chainFlag T.val e) := by
    rw [chainFlag_value,←chainMap_eq]
    change castMat (chainMatrix T.val ht) *ᵥ c=_
    rw [chainMatrix_rep]
    congr 1
    funext f
    simp [e,f.property]
  rw [hrep,←positiveFlag_value (chainFlag T.val e) (fun p hp=>(chainFlag_face hchain e hnon p hp).2.2)]
  exact (positiveFlag_valid (chainFlag T.val e)
    (fun p hp=>⟨(chainFlag_face hchain e hnon p hp).1,(chainFlag_face hchain e hnon p hp).2.1⟩)
    (chainFlag_nested hchain e)).inCone

theorem RefinesGeneral.trans {G H:MatrixFan D} {F:GeneralFan D}
    (h:DouaiStellar.Refines G H) (g:RefinesGeneral H F) : RefinesGeneral G F := by
  intro A hA
  obtain ⟨B,hB,hAB⟩ := h A hA
  obtain ⟨s,hs,hsB⟩ := g B hB
  refine ⟨s,hs,?_⟩
  intro c hc
  obtain ⟨d,hd,he⟩ := hAB c hc
  rw [←he]
  exact hsB d hd

/-- Every finite complete pointed rational fan in arbitrary dimension
has a genuine complete unimodular refinement, containing each new
cone in one original cone. -/
theorem GeneralFan.exists_smooth_refinement (F:GeneralFan D) :
    ∃ G:MatrixFan D,(∀ A∈ G.cones,A.det.natAbs=1) ∧ RefinesGeneral G F := by
  obtain ⟨G,hG,hr⟩ := DouaiStellar.exists_smooth_refinement F.barycentric
  exact ⟨G,hG,RefinesGeneral.trans hr F.barycentric_refines⟩

/-- In dimensions at least two the output is also available in the exact
smooth ray-set fan interface used by the quotient-star theorem. -/
theorem GeneralFan.exists_smooth_star_fan {k:ℕ} (F:GeneralFan (Dim k)) :
    ∃ G:MatrixFan (Dim k),∃ hs:∀ A∈ G.cones,A.det.natAbs=1,
      RefinesGeneral G F ∧ (smoothMatrixFanToFan G hs).maxCones=coneSets G := by
  obtain ⟨G,hG,hr⟩ := F.exists_smooth_refinement
  exact ⟨G,hG,hr,rfl⟩

end DouaiBarycentric
end

-- ReflexiveFan.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- A complete finite integral H/V description of a lattice polytope
containing the origin in its interior, with facets at lattice distance
one. The H/V field states that the two genuine descriptions coincide,
using convex coefficients. -/
structure ReflexiveHV (D:Type*) [Fintype D] [DecidableEq D] where
  vertices:Finset (LV D)
  normals:Finset (LV D)
  normals_nonempty:normals.Nonempty
  vertex_bound:∀ u∈ normals,∀ v∈ vertices,scalar (castVec u) (castVec v)≤1
  hv:∀ x:RV D,(∀ u∈ normals,scalar (castVec u) x≤1)→
    ∃ c:LV D→ℝ,Feasible vertices x c ∧ ∑ v∈ vertices,c v=1

noncomputable def facet (P:ReflexiveHV D) (u:LV D) : Finset (LV D) :=
  P.vertices.filter fun v=>scalar (castVec u) (castVec v)=1

theorem mem_facet {P:ReflexiveHV D} {u v:LV D} :
    v∈ facet P u ↔ v∈ P.vertices ∧ scalar (castVec u) (castVec v)=1 := by
  classical
  exact mem_filter

omit [DecidableEq D] in
theorem scalar_smul (l x:RV D) (t:ℝ) : scalar l (t • x)=t*scalar l x := by
  unfold scalar
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- Boundedness in each coordinate follows from the finite V-description. -/
theorem ReflexiveHV.coordinate_bound (P:ReflexiveHV D) {x:RV D}
    (hx:∀ u∈ P.normals,scalar (castVec u) x≤1) (i:D) :
    |x i|≤∑ v∈ P.vertices, |(v i:ℝ)| := by
  obtain ⟨c,hc,hsum⟩ := P.hv x hx
  have hle:∀ v∈ P.vertices,c v≤1 := by
    intro v hv
    rw [←hsum]
    exact single_le_sum (fun w hw=>hc.1 w hw) hv
  rw [←hc.2]
  change |∑ v∈ P.vertices,c v*(v i:ℝ)|≤_
  calc
    _ ≤ ∑ v∈ P.vertices,|c v*(v i:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      rw [abs_mul,abs_of_nonneg (hc.1 v hv)]
      simpa using mul_le_mul_of_nonneg_right (hle v hv) (abs_nonneg (v i:ℝ))

/-- Every nonzero direction has positive pairing with some normal,
derived solely from the bounded V-description. -/
theorem ReflexiveHV.positive_normal (P:ReflexiveHV D) {x:RV D} (hn:x≠0) :
    ∃ u∈ P.normals,0< scalar (castVec u) x := by
  classical
  by_contra! hb
  have hxi : ∃ i:D,x i≠0 := by
    by_contra! h
    apply hn
    funext i
    exact h i
  obtain ⟨i,hi⟩ := hxi
  let B : ℝ := ∑ v∈ P.vertices,|(v i:ℝ)|
  have hBn:0≤ B := sum_nonneg fun _ _=>abs_nonneg _
  let t:ℝ := (B+1)/|x i|
  have ht:0< t := div_pos (by linarith) (abs_pos.mpr hi)
  have hx:∀ u∈ P.normals,scalar (castVec u) (t • x)≤1 := by
    intro u hu
    rw [scalar_smul]
    have hh:=mul_nonpos_of_nonneg_of_nonpos ht.le (hb u hu)
    linarith
  have hh := P.coordinate_bound hx i
  change |t*x i|≤ B at hh
  rw [abs_mul,abs_of_nonneg ht.le] at hh
  have he : t*|x i|=B+1 := by
    unfold t
    field_simp
  rw [he] at hh
  linarith

/-- The face-at-equality support criterion for a convex combination. -/
theorem ReflexiveHV.equality_support (P:ReflexiveHV D) {u:LV D}
    (hu:u∈ P.normals) {x:RV D} {c:LV D→ℝ} (hc:Feasible P.vertices x c)
    (hsum:∑ v∈ P.vertices,c v=scalar (castVec u) x) :
    ∀ v∈ P.vertices,0< c v→ v∈ facet P u := by
  intro v hv hpos
  have hsum' : ∑ w∈ P.vertices,c w*(1-scalar (castVec u) (castVec w))=0 := by
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,hsum,←scalar_rep,hc.2,sub_self]
  have hn:∀ w∈ P.vertices,0≤ c w*(1-scalar (castVec u) (castVec w)) :=
    fun w hw=>mul_nonneg (hc.1 w hw) (sub_nonneg.mpr (P.vertex_bound u hu w hw))
  have hh := single_le_sum hn hv
  rw [hsum'] at hh
  have he:=le_antisymm hh (hn v hv)
  have hs : scalar (castVec u) (castVec v)=1 := by
    rcases mul_eq_zero.mp he with h|h
    · exact (ne_of_gt hpos h).elim
    · linarith
  exact mem_facet.mpr ⟨hv,hs⟩

/-- The cone over a facet supports exactly its vertices on that facet. -/
theorem ReflexiveHV.facet_scalar (P:ReflexiveHV D) (u:LV D) {x:RV D}
    {c:LV D→ℝ} (hc:Feasible (facet P u) x c) :
    scalar (castVec u) x=∑ v∈ facet P u,c v := by
  rw [←hc.2,scalar_rep]
  exact sum_congr rfl (fun v hv=>by rw [(mem_facet.mp hv).2,mul_one])

theorem ReflexiveHV.other_scalar_le (P:ReflexiveHV D) {u z:LV D}
    (hz:z∈ P.normals) {x:RV D} {c:LV D→ℝ} (hc:Feasible (facet P u) x c) :
    scalar (castVec z) x≤ scalar (castVec u) x := by
  rw [P.facet_scalar u hc,←hc.2,scalar_rep]
  apply sum_le_sum
  intro v hv
  simpa using mul_le_mul_of_nonneg_left (P.vertex_bound z hz v (mem_facet.mp hv).1) (hc.1 v hv)

/-- The H/V description implies support exclusion for the common face of two radial cones. -/
theorem ReflexiveHV.cone_intersection (P:ReflexiveHV D) {u z:LV D}
    (hu:u∈ P.normals) (hz:z∈ P.normals) {x:RV D} {c d:LV D→ℝ}
    (hc:Feasible (facet P u) x c) (hd:Feasible (facet P z) x d) :
    ∀ v∈ facet P u,0< c v→ v∈ facet P z := by
  classical
  have hEq:=le_antisymm (P.other_scalar_le hu hd) (P.other_scalar_le hz hc)
  have hsub:facet P u⊆ P.vertices := filter_subset _ _
  let e:LV D→ℝ:=fun w=>if w∈ facet P u then c w else 0
  have he:Feasible P.vertices x e := by
    constructor
    · intro w hw
      dsimp [e]
      split
      · exact hc.1 w ‹_›
      · norm_num
    · dsimp [e]
      rw [rep_extend _ _ hsub,hc.2]
  have hs:∑ w∈ P.vertices,e w=scalar (castVec z) x := by
    dsimp [e]
    rw [←sum_filter]
    have hfilter:P.vertices.filter (fun w=>w∈ facet P u)=facet P u := by
      ext w
      exact mem_filter.trans ⟨And.right,fun hw=>⟨hsub hw,hw⟩⟩
    rw [hfilter,←P.facet_scalar u hc,hEq]
  intro v hv hpos
  exact P.equality_support hz he hs v (hsub hv) (by simp [e,hv,hpos])

theorem ReflexiveHV.facet_cover (P:ReflexiveHV D) (x:RV D) :
    ∃ u∈ P.normals,InCone (facet P u) x := by
  classical
  by_cases hzero:x=0
  · obtain ⟨u,hu⟩ := P.normals_nonempty
    refine ⟨u,hu,fun _=>0,⟨fun _ _=>le_rfl,?_⟩⟩
    rw [hzero]
    ext i
    simp [rep]
  obtain ⟨u,hu,hmax⟩ := exists_max_image P.normals (fun w=>scalar (castVec w) x) P.normals_nonempty
  obtain ⟨z,hz,hp⟩ := P.positive_normal hzero
  let M:=scalar (castVec u) x
  have hM:0< M := lt_of_lt_of_le hp (hmax z hz)
  let y:RV D := M⁻¹ • x
  have hy:∀ z∈ P.normals,scalar (castVec z) y≤1 := by
    intro z hz
    rw [show y=M⁻¹ • x from rfl,scalar_smul,←div_eq_inv_mul]
    exact (div_le_iff₀ hM).mpr (by simpa using hmax z hz)
  have hye:scalar (castVec u) y=1 := by
    rw [show y=M⁻¹ • x from rfl,scalar_smul,←div_eq_inv_mul]
    exact div_self (ne_of_gt hM)
  obtain ⟨c,hc,hsum⟩ := P.hv y hy
  have hsup := P.equality_support hu hc (hsum.trans hye.symm)
  have hsub:facet P u⊆ P.vertices:=filter_subset _ _
  have hrestrict:rep (facet P u) c=y := by
    rw [rep_restrict P.vertices (facet P u) hsub c (fun v hv hn=>by
      by_contra hh
      have hp := lt_of_le_of_ne (hc.1 v hv) (Ne.symm hh)
      exact hn (hsup v hv hp)),hc.2]
  let d:LV D→ℝ := fun v=>M*c v
  refine ⟨u,hu,d,⟨fun v hv=>mul_nonneg hM.le (hc.1 v (hsub hv)),?_⟩⟩
  have heq:rep (facet P u) d=M • rep (facet P u) c := by
    ext i
    simp only [rep,d,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [heq,hrestrict]
  ext i
  simp [y,ne_of_gt hM]

/-- Finite radial cones over the facets form a genuine complete
nonsimplicial rational fan. -/
noncomputable def ReflexiveHV.radialFan (P:ReflexiveHV D) : GeneralFan D where
  cones:=P.normals.image (facet P)
  pointed:=by
    intro s hs
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hs
    exact ⟨castVec u,fun v hv=>by rw [(mem_facet.mp hv).2];norm_num⟩
  complete:=by
    intro x
    obtain ⟨u,hu,hx⟩:=P.facet_cover x
    exact ⟨facet P u,mem_image.mpr ⟨u,hu,rfl⟩,hx⟩
  intersection:=by
    intro s hs t ht x c d hc hd
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hs
    obtain ⟨z,hz,rfl⟩:=mem_image.mp ht
    exact P.cone_intersection hu hz hc hd

theorem ReflexiveHV.exists_smooth_radial_refinement (P:ReflexiveHV D) :
    ∃ G:MatrixFan D,(∀ A∈ G.cones,A.det.natAbs=1) ∧ RefinesGeneral G P.radialFan :=
  P.radialFan.exists_smooth_refinement

end DouaiBarycentric
end

-- Height.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

def dotI (u x:LV D) : ℤ := ∑ i,u i*x i

omit [DecidableEq D] in
theorem cast_dotI (u x:LV D) :
    (dotI u x:ℝ)=scalar (castVec u) (castVec x) := by
  simp [dotI,scalar,castVec]

noncomputable def ReflexiveHV.heightZ (P:ReflexiveHV D) (x:LV D) : ℤ :=
  (P.normals.image (fun u=>dotI u x)).max' (P.normals_nonempty.image _)

theorem ReflexiveHV.heightZ_le (P:ReflexiveHV D) (x:LV D) {k:ℤ} :
    P.heightZ x≤ k ↔ ∀ u∈ P.normals,dotI u x≤ k := by
  classical
  unfold heightZ
  rw [Finset.max'_le_iff]
  constructor
  · intro h u hu
    exact h _ (mem_image.mpr ⟨u,hu,rfl⟩)
  · intro h z hz
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hz
    exact h u hu

theorem ReflexiveHV.dot_le_height (P:ReflexiveHV D) (x:LV D) {u:LV D}
    (hu:u∈ P.normals) : dotI u x≤ P.heightZ x :=
  (P.heightZ_le x).mp le_rfl u hu

theorem ReflexiveHV.heightZ_zero (P:ReflexiveHV D) : P.heightZ 0=0 := by
  classical
  apply le_antisymm
  · exact (P.heightZ_le 0).mpr (by intro u hu;simp [dotI])
  · obtain ⟨u,hu⟩:=P.normals_nonempty
    simpa [dotI] using P.dot_le_height 0 hu

theorem ReflexiveHV.heightZ_pos (P:ReflexiveHV D) {x:LV D} (hx:x≠0) :
    0< P.heightZ x := by
  have hcast:castVec x≠0 := by
    intro h
    apply hx
    ext i
    have he:=congrFun h i
    change (x i:ℝ)=0 at he
    change x i=0
    exact_mod_cast he
  obtain ⟨u,hu,hp⟩:=P.positive_normal hcast
  rw [←cast_dotI] at hp
  exact lt_of_lt_of_le (by exact_mod_cast hp) (P.dot_le_height x hu)

theorem ReflexiveHV.heightZ_nonneg (P:ReflexiveHV D) (x:LV D) : 0≤ P.heightZ x := by
  by_cases hx:x=0
  · simpa [hx] using le_of_eq P.heightZ_zero.symm
  · exact (P.heightZ_pos hx).le

noncomputable def ReflexiveHV.height (P:ReflexiveHV D) (x:LV D) : ℕ :=
  (P.heightZ x).toNat

theorem ReflexiveHV.int_height (P:ReflexiveHV D) (x:LV D) :
    (P.height x:ℤ)=P.heightZ x := Int.toNat_of_nonneg (P.heightZ_nonneg x)

/-- For lattice points, k-dilate of the reflexive polytope is precisely
height at most k in its finite integral H-description. -/
theorem ReflexiveHV.height_le_iff (P:ReflexiveHV D) (x:LV D) (k:ℕ) :
    P.height x≤ k ↔ ∀ u∈ P.normals,dotI u x≤(k:ℤ) := by
  rw [←P.heightZ_le,←P.int_height]
  exact_mod_cast (Iff.rfl : P.height x≤ k ↔ P.height x≤ k)

theorem ReflexiveHV.heightZ_eq_normal (P:ReflexiveHV D) {u:LV D}
    (hu:u∈ P.normals) {x:LV D} (hx:InCone (facet P u) (castVec x)) :
    P.heightZ x=dotI u x := by
  obtain ⟨c,hc⟩:=hx
  apply le_antisymm
  · apply (P.heightZ_le x).mpr
    intro z hz
    have he:=P.other_scalar_le hz hc
    rw [←cast_dotI,←cast_dotI] at he
    exact_mod_cast he
  · exact P.dot_le_height x hu

theorem ReflexiveHV.refined_cone_normal (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) {A:ZMat D} (hA:A∈ G.cones) :
    ∃ u∈ P.normals,∀ c:RV D,(∀ j,0≤ c j)→ InCone (facet P u) (castMat A *ᵥ c) := by
  obtain ⟨s,hs,h⟩:=hG A hA
  change s∈ P.normals.image (facet P) at hs
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hs
  exact ⟨u,hu,h⟩

theorem ReflexiveHV.height_linear_matrix (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) {A:ZMat D} (hA:A∈ G.cones)
    (c:D→ℕ) : P.height (A *ᵥ fun j=>(c j:ℤ))=∑ j,c j*P.height (column A j) := by
  classical
  obtain ⟨u,hu,h⟩:=P.refined_cone_normal G hG hA
  have hray:∀ j:D,P.heightZ (column A j)=dotI u (column A j) := by
    intro j
    apply P.heightZ_eq_normal hu
    rw [←basis_rep A j]
    exact h _ (by intro i;split<;>norm_num)
  have hcombo:P.heightZ (A *ᵥ fun j=>(c j:ℤ))=dotI u (A *ᵥ fun j=>(c j:ℤ)) := by
    apply P.heightZ_eq_normal hu
    rw [cast_mulVec]
    exact h _ (fun _=>Int.cast_nonneg (Int.natCast_nonneg _))
  apply Int.ofNat_inj.mp
  push_cast
  rw [P.int_height,hcombo]
  simp_rw [P.int_height,hray]
  unfold dotI Matrix.mulVec dotProduct column
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

end DouaiBarycentric
end

-- LatticeParam.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def allRays (G:MatrixFan D) : Finset (LV D) :=
  G.cones.biUnion rays

theorem ray_mem {G:MatrixFan D} {A:ZMat D} (hA:A∈ G.cones) (j:D) :
    column A j∈ allRays G := by
  classical
  exact mem_biUnion.mpr ⟨A,hA,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

noncomputable def weightSupport (G:MatrixFan D) (c:↥(allRays G)→ℕ) : Finset (LV D) :=
  ((allRays G).attach.filter fun r=>0< c r).image Subtype.val

theorem weightSupport_mem (G:MatrixFan D) (c:↥(allRays G)→ℕ) {r:LV D} :
    r∈ weightSupport G c ↔ ∃ h:r∈ allRays G,0< c ⟨r,h⟩ := by
  classical
  unfold weightSupport
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩:=mem_image.mp h
    exact ⟨q.property,(mem_filter.mp hq).2⟩
  · rintro ⟨h,hpos⟩
    exact mem_image.mpr ⟨⟨r,h⟩,mem_filter.mpr ⟨mem_attach _ _,hpos⟩,rfl⟩

def Admissible (G:MatrixFan D) (c:↥(allRays G)→ℕ) : Prop :=
  ∃ A∈ G.cones,weightSupport G c⊆ rays A

noncomputable def latticeRep (G:MatrixFan D) (c:↥(allRays G)→ℕ) : LV D :=
  fun i=>∑ r:↥(allRays G),(c r:ℤ)*r.val i

theorem latticeRep_matrix (G:MatrixFan D) {A:ZMat D} (hA:A∈ G.cones)
    (c:↥(allRays G)→ℕ) (hsub:weightSupport G c⊆ rays A) :
    latticeRep G c=A *ᵥ fun j=>(c ⟨column A j,ray_mem hA j⟩:ℤ) := by
  classical
  ext i
  change (∑ r:↥(allRays G),(c r:ℤ)*r.val i)=∑ j:D,A i j*(c ⟨column A j,ray_mem hA j⟩:ℤ)
  let e:D→↥(allRays G):=fun j=>⟨column A j,ray_mem hA j⟩
  have hei:Function.Injective e:=fun _ _ h=>column_injective A (G.nonsingular A hA) (congrArg Subtype.val h)
  have hsum:∑ r∈(univ.image e), (c r:ℤ)*r.val i=∑ j:D,(c (e j):ℤ)*(e j).val i := by
    exact sum_image (fun a _ b _ he=>hei he)
  have hz:∑ r∈(univ.image e), (c r:ℤ)*r.val i=∑ r:↥(allRays G),(c r:ℤ)*r.val i := by
    apply sum_subset (subset_univ _)
    intro r _ hr
    have heq:c r=0 := by
      by_contra hh
      have hm := hsub ((weightSupport_mem G c).mpr ⟨r.property,Nat.pos_of_ne_zero hh⟩)
      obtain ⟨j,_,hj⟩:=mem_image.mp hm
      apply hr
      exact mem_image.mpr ⟨j,mem_univ _,Subtype.ext hj⟩
    simp [heq]
  rw [←hz,hsum]
  apply sum_congr rfl
  intro j _
  change (c (e j):ℤ)*A i j=A i j*(c ⟨column A j,ray_mem hA j⟩:ℤ)
  exact mul_comm _ _

/-- Real coordinates of an integral point in a unimodular cone are
nonnegative integers. -/
theorem integral_coords (A:ZMat D) (h:A.det.natAbs=1)
    (x:LV D) (c:RV D) (hc:∀ j,0≤ c j) (he:castMat A *ᵥ c=castVec x) :
    ∃ d:D→ℕ,∀ j,(d j:ℝ)=c j := by
  have hunit:IsUnit A.det := Int.isUnit_iff_natAbs_eq.mpr h
  let d0:LV D:=A⁻¹ *ᵥ x
  have hd:castVec d0=c := by
    rw [show d0=A⁻¹ *ᵥ x from rfl,cast_mulVec,←he,mulVec_mulVec,←castMat_mul,nonsing_inv_mul _ hunit,castMat_one,one_mulVec]
  let d:D→ℕ:=fun j=>(d0 j).toNat
  refine ⟨d,?_⟩
  intro j
  have hdn:0≤ d0 j := by
    have heq:=congrFun hd j
    change (d0 j:ℝ)=c j at heq
    have hnn:=hc j
    rw [←heq] at hnn
    exact_mod_cast hnn
  have hcast:((d j:ℕ):ℤ)=d0 j := by exact Int.toNat_of_nonneg hdn
  have hey := congrFun hd j
  change (d0 j:ℝ)=c j at hey
  rw [←hcast] at hey
  simpa using hey

theorem allRayWeight_inj (G:MatrixFan D)
    {c d:↥(allRays G)→ℕ} (hc:Admissible G c) (hd:Admissible G d)
    (he:latticeRep G c=latticeRep G d) : c=d := by
  classical
  obtain ⟨A,hA,hs⟩:=hc
  obtain ⟨B,hB,ht⟩:=hd
  let a:RV D:=fun j=>c ⟨column A j,ray_mem hA j⟩
  let b:RV D:=fun j=>d ⟨column B j,ray_mem hB j⟩
  have heq:castMat A *ᵥ a=castMat B *ᵥ b := by
    rw [latticeRep_matrix G hA c hs,latticeRep_matrix G hB d ht] at he
    have hh:=congrArg castVec he
    rw [cast_mulVec,cast_mulVec] at hh
    convert hh using 1 <;> congr 1
  have hco:=G.coherent A hA B hB a b (fun _=>Nat.cast_nonneg _) (fun _=>Nat.cast_nonneg _) heq
  funext r
  have hmeasure:∀ (M:ZMat D) (hM:M∈ G.cones) (w:↥(allRays G)→ℕ),
      weightSupport G w⊆ rays M →
      measure M (fun j=>(w ⟨column M j,ray_mem hM j⟩:ℝ)) r.val=(w r:ℝ) := by
    intro M hM w hsub
    by_cases hr:r.val∈ rays M
    · obtain ⟨j,_,hj⟩:=mem_image.mp hr
      calc
        _ = measure M (fun j=>(w ⟨column M j,ray_mem hM j⟩:ℝ)) (column M j) := by rw [hj]
        _ = (w ⟨column M j,ray_mem hM j⟩:ℝ) := measure_column M (G.nonsingular M hM) _ j
        _ = (w r:ℝ) := congrArg (fun z:↥(allRays G)=>(w z:ℝ)) (Subtype.ext hj)
    · rw [measure_outside _ _ hr]
      have hz:w r=0 := by
        by_contra hh
        exact hr (hsub ((weightSupport_mem G w).mpr ⟨r.property,Nat.pos_of_ne_zero hh⟩))
      simp [hz]
  have hh:=hco r.val
  change measure A (fun j=>(c ⟨column A j,ray_mem hA j⟩:ℝ)) r.val=
    measure B (fun j=>(d ⟨column B j,ray_mem hB j⟩:ℝ)) r.val at hh
  rw [hmeasure A hA c hs,hmeasure B hB d ht] at hh
  exact_mod_cast hh

end DouaiBarycentric
end

-- LatticeEquiv.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Every lattice point has a unique admissible assignment of natural
ray weights in a complete unimodular fan. -/
theorem allRayWeight_surj (G:MatrixFan D) (hG:∀ A∈ G.cones,A.det.natAbs=1)
    (x:LV D) : ∃ c:↥(allRays G)→ℕ,Admissible G c ∧ latticeRep G c=x := by
  classical
  obtain ⟨A,hA,a,ha,he⟩:=G.complete (castVec x)
  obtain ⟨d,hd⟩:=integral_coords A (hG A hA) x a ha he
  let c:↥(allRays G)→ℕ:=fun r=>∑ j:D,if column A j=r.val then d j else 0
  have hsub:weightSupport G c⊆ rays A := by
    intro r hr
    obtain ⟨hm,hp⟩:=(weightSupport_mem G c).mp hr
    by_contra hn
    have hz:c ⟨r,hm⟩=0 := by
      unfold c
      apply sum_eq_zero
      intro j _
      have hne:column A j≠ r:=fun h=>hn (mem_image.mpr ⟨j,mem_univ _,h⟩)
      simp [hne]
    omega
  have hcd:∀ j:D,c ⟨column A j,ray_mem hA j⟩=d j := by
    intro j
    unfold c
    have hh:∀ i:D,(if column A i=column A j then d i else 0)=(if i=j then d j else 0) := by
      intro i
      by_cases hi:i=j
      · subst i;simp
      · have hne:column A i≠ column A j:=fun e=>hi (column_injective A (G.nonsingular A hA) e)
        simp [hi,hne]
    simp [hh]
  refine ⟨c,⟨A,hA,hsub⟩,?_⟩
  rw [latticeRep_matrix G hA c hsub]
  simp_rw [hcd]
  have hcast:castVec (A *ᵥ fun j=>(d j:ℤ))=castVec x := by
    rw [cast_mulVec]
    have hh:castVec (fun j=>(d j:ℤ))=a := by
      funext j
      change ((d j:ℤ):ℝ)=a j
      exact_mod_cast hd j
    rw [hh,he]
  ext i
  have hh:=congrFun hcast i
  change ((A *ᵥ fun j=>(d j:ℤ)) i:ℝ)=(x i:ℝ) at hh
  exact_mod_cast hh

noncomputable def latticeEquiv (G:MatrixFan D)
    (hG:∀ A∈ G.cones,A.det.natAbs=1) :
    {c:↥(allRays G)→ℕ//Admissible G c} ≃ LV D :=
  Equiv.ofBijective (fun c=>latticeRep G c.val) ⟨
    fun a b h=>Subtype.ext (allRayWeight_inj G a.property b.property h),
    fun x=>by
      obtain ⟨c,hc,he⟩:=allRayWeight_surj G hG x
      exact ⟨⟨c,hc⟩,he⟩⟩

theorem ReflexiveHV.height_latticeRep (P:ReflexiveHV D)
    (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    {c:↥(allRays G)→ℕ} (hc:Admissible G c):
    P.height (latticeRep G c)=∑ r:↥(allRays G),c r*P.height r.val := by
  classical
  obtain ⟨A,hA,hsub⟩:=hc
  rw [latticeRep_matrix G hA c hsub,P.height_linear_matrix G hG hA]
  let e:D→↥(allRays G):=fun j=>⟨column A j,ray_mem hA j⟩
  have hei:Function.Injective e:=fun _ _ h=>column_injective A (G.nonsingular A hA) (congrArg Subtype.val h)
  have hsum:∑ r∈(univ.image e),c r*P.height r.val=∑ j:D,c (e j)*P.height (e j).val :=
    sum_image (fun a _ b _ he=>hei he)
  have hz:∑ r∈(univ.image e),c r*P.height r.val=∑ r:↥(allRays G),c r*P.height r.val := by
    apply sum_subset (subset_univ _)
    intro r _ hr
    have heq:c r=0 := by
      by_contra hh
      have hm := hsub ((weightSupport_mem G c).mpr ⟨r.property,Nat.pos_of_ne_zero hh⟩)
      obtain ⟨j,_,hj⟩:=mem_image.mp hm
      apply hr
      exact mem_image.mpr ⟨j,mem_univ _,Subtype.ext hj⟩
    simp [heq]
  rw [←hz,hsum]

theorem column_nonzero (A:ZMat D) (hn:A.det≠0) (j:D) : column A j≠0 := by
  classical
  intro he
  have hh:=basis_rep A j
  rw [he] at hh
  have hzero:castMat A *ᵥ (0:RV D)=castVec (0:LV D) := by ext i;simp [castVec]
  have hi:=mulVec_injective A hn (hh.trans hzero.symm)
  have hji:=congrFun hi j
  norm_num at hji

theorem ReflexiveHV.ray_height_pos (P:ReflexiveHV D) (G:MatrixFan D)
    (r:↥(allRays G)) : 0< P.height r.val := by
  classical
  obtain ⟨A,hA,hr⟩:=mem_biUnion.mp r.property
  obtain ⟨j,_,hj⟩:=mem_image.mp hr
  have hh:=P.heightZ_pos (column_nonzero A (G.nonsingular A hA) j)
  rw [hj,←P.int_height] at hh
  exact_mod_cast hh

end DouaiBarycentric
end

-- Count.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def weightedHeight (P:ReflexiveHV D) (G:MatrixFan D) (c:↥(allRays G)→ℕ) : ℕ :=
  ∑ r:↥(allRays G),c r*P.height r.val

theorem weight_le_height (P:ReflexiveHV D) (G:MatrixFan D)
    (c:↥(allRays G)→ℕ) (r:↥(allRays G)) :
    c r≤ weightedHeight P G c := by
  have hpos:=P.ray_height_pos G r
  have hh:c r*P.height r.val≤ weightedHeight P G c :=
    single_le_sum (f:=fun r=>c r*P.height r.val) (fun _ _=>Nat.zero_le _) (mem_univ _)
  calc
    c r=c r*1 := by simp
    _≤ c r*P.height r.val := Nat.mul_le_mul_left _ hpos
    _≤ weightedHeight P G c := hh

def FinWeights (G:MatrixFan D) (k:ℕ) := ↥(allRays G)→ Fin (k+1)

noncomputable instance (G:MatrixFan D) (k:ℕ) : Fintype (FinWeights G k) := Pi.instFintype

noncomputable def ReflexiveHV.heightCount (P:ReflexiveHV D) (k:ℕ) : ℕ :=
  Nat.card {x:LV D//P.height x=k}

noncomputable def ReflexiveHV.dilateCount (P:ReflexiveHV D) (k:ℕ) : ℕ :=
  Nat.card {x:LV D//P.height x≤ k}

theorem ReflexiveHV.heightCount_eq_bounded (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈ G.cones,A.det.natAbs=1)
    (k:ℕ) : P.heightCount k=
      Nat.card {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))=k} := by
  classical
  let E:=latticeEquiv G hu
  let S := {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))=k}
  let T := {x:LV D//P.height x=k}
  let f:S→ T:=fun c=>⟨latticeRep G (fun r=>(c.val r:ℕ)),by
    rw [P.height_latticeRep G hG c.property.1];exact c.property.2⟩
  have hf:Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext r
      apply Fin.ext
      have hh := allRayWeight_inj G a.property.1 b.property.1 (congrArg Subtype.val h)
      exact congrFun hh r
    · intro x
      obtain ⟨c,hc,he⟩:=allRayWeight_surj G hu x.val
      have hsum:weightedHeight P G c=k := by
        unfold weightedHeight
        rw [←P.height_latticeRep G hG hc,he,x.property]
      let d:FinWeights G k:=fun r=>⟨c r,by have h:=weight_le_height P G c r;rw [hsum] at h;omega⟩
      have hd:(fun r=>(d r:ℕ))=c:=rfl
      have hs:d∈{d:FinWeights G k|Admissible G (fun r=>(d r:ℕ)) ∧
          weightedHeight P G (fun r=>(d r:ℕ))=k} := by
        change Admissible G (fun r=>(d r:ℕ)) ∧ weightedHeight P G (fun r=>(d r:ℕ))=k
        rw [hd]
        exact ⟨hc,hsum⟩
      exact ⟨⟨d,hs⟩,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

theorem ReflexiveHV.heightCount_eq_bounded_of_le (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈ G.cones,A.det.natAbs=1)
    (k j:ℕ) (hj:j≤ k) : P.heightCount j=
      Nat.card {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))=j} := by
  classical
  let S := {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))=j}
  let T := {x:LV D//P.height x=j}
  let f:S→ T:=fun c=>⟨latticeRep G (fun r=>(c.val r:ℕ)),by
    rw [P.height_latticeRep G hG c.property.1];exact c.property.2⟩
  have hf:Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext r
      apply Fin.ext
      have hh := allRayWeight_inj G a.property.1 b.property.1 (congrArg Subtype.val h)
      exact congrFun hh r
    · intro x
      obtain ⟨c,hc,he⟩:=allRayWeight_surj G hu x.val
      have hsum:weightedHeight P G c=j := by
        unfold weightedHeight
        rw [←P.height_latticeRep G hG hc,he,x.property]
      let d:FinWeights G k:=fun r=>⟨c r,by have h:=weight_le_height P G c r;rw [hsum] at h;omega⟩
      have hd:(fun r=>(d r:ℕ))=c:=rfl
      have hs:d∈{d:FinWeights G k|Admissible G (fun r=>(d r:ℕ)) ∧
          weightedHeight P G (fun r=>(d r:ℕ))=j} := by
        change Admissible G (fun r=>(d r:ℕ)) ∧ weightedHeight P G (fun r=>(d r:ℕ))=j
        rw [hd]
        exact ⟨hc,hsum⟩
      exact ⟨⟨d,hs⟩,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

theorem ReflexiveHV.dilateCount_eq_bounded (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈ G.cones,A.det.natAbs=1)
    (k:ℕ) : P.dilateCount k=
      Nat.card {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))≤ k} := by
  classical
  let S := {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))≤ k}
  let T := {x:LV D//P.height x≤ k}
  let f:S→ T:=fun c=>⟨latticeRep G (fun r=>(c.val r:ℕ)),by
    rw [P.height_latticeRep G hG c.property.1];exact c.property.2⟩
  have hf:Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext r
      apply Fin.ext
      have hh := allRayWeight_inj G a.property.1 b.property.1 (congrArg Subtype.val h)
      exact congrFun hh r
    · intro x
      obtain ⟨c,hc,he⟩:=allRayWeight_surj G hu x.val
      have hsum:weightedHeight P G c≤ k := by
        unfold weightedHeight
        rw [←P.height_latticeRep G hG hc,he]
        exact x.property
      let d:FinWeights G k:=fun r=>⟨c r,by have h:=weight_le_height P G c r;omega⟩
      have hd:(fun r=>(d r:ℕ))=c:=rfl
      have hs:d∈{d:FinWeights G k|Admissible G (fun r=>(d r:ℕ)) ∧
          weightedHeight P G (fun r=>(d r:ℕ))≤ k} := by
        change Admissible G (fun r=>(d r:ℕ)) ∧ weightedHeight P G (fun r=>(d r:ℕ))≤ k
        rw [hd]
        exact ⟨hc,hsum⟩
      exact ⟨⟨d,hs⟩,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

end DouaiBarycentric
end

-- FanPolynomial.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial
variable {D:Type*} [Fintype D] [DecidableEq D]
open Classical

noncomputable def smoothFaces (G:MatrixFan D) : Finset (Finset (LV D)) :=
  G.cones.biUnion (fun A=>(rays A).powerset)

theorem mem_smoothFaces (G:MatrixFan D) (f:Finset (LV D)) :
    f∈ smoothFaces G↔∃ A∈ G.cones,f⊆ rays A := by
  classical
  simp [smoothFaces]

theorem mem_smoothFaces_sub (G:MatrixFan D) {f:Finset (LV D)} (hf:f∈ smoothFaces G) :
    f⊆ allRays G := by
  classical
  obtain ⟨A,hA,hs⟩:=(mem_smoothFaces G f).mp hf
  exact fun r hr=>mem_biUnion.mpr ⟨A,hA,hs hr⟩

noncomputable def rayFactor (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (r:↥(allRays G)) : ℤ[X] :=
  ∑ j : Fin (k+1),if (0<(j:ℕ) ↔ r.val∈ f) then X^(j.val*P.height r.val) else 0

noncomputable def fanPolynomial (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ) : ℤ[X] :=
  ∑ f∈ smoothFaces G,∏ r:↥(allRays G),rayFactor P G k f r

theorem weightSupport_all (G:MatrixFan D) (c:↥(allRays G)→ℕ)
    (f:Finset (LV D)) (hf:f⊆ allRays G) :
    weightSupport G c=f ↔ ∀ r:↥(allRays G),(0< c r↔ r.val∈ f) := by
  constructor
  · intro he r
    rw [←he,weightSupport_mem]
    exact ⟨fun hp=>⟨r.property,hp⟩,fun h=>by obtain ⟨hr,hp⟩:=h; exact hp⟩
  · intro h
    classical
    ext r
    rw [weightSupport_mem]
    constructor
    · rintro ⟨hr,hp⟩
      exact (h ⟨r,hr⟩).mp hp
    · intro hr
      exact ⟨hf hr,(h ⟨r,hf hr⟩).mpr hr⟩

/-- Finite expansion of a product of truncated geometric factors
is exactly the enumeration of bounded coefficient vectors with
a prescribed positive support. -/
theorem fan_face_expand (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (hf:f⊆ allRays G) :
    (∏ r:↥(allRays G),rayFactor P G k f r)=
      ∑ c:FinWeights G k,if weightSupport G (fun r=>(c r:ℕ))=f then
        X^(weightedHeight P G (fun r=>(c r:ℕ))) else 0 := by
  classical
  unfold rayFactor
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro c _
  by_cases h:weightSupport G (fun r=>(c r:ℕ))=f
  · rw [if_pos h]
    have hn:∀ r:↥(allRays G),0<(c r:ℕ)↔ r.val∈ f :=
      (weightSupport_all G _ f hf).mp h
    simp_rw [if_pos (hn _)]
    rw [prod_pow_eq_pow_sum]
    rfl
  · rw [if_neg h]
    have h' : ¬∀ r:↥(allRays G),0<(c r:ℕ)↔ r.val∈ f :=
      fun hn=>h ((weightSupport_all G _ f hf).mpr hn)
    push Not at h'
    obtain ⟨r,hr⟩:=h'
    apply prod_eq_zero (mem_univ r)
    apply if_neg
    intro hh
    rcases hr with ⟨hp,hn⟩|⟨hn,hp⟩
    · exact hn (hh.mp hp)
    · exact (not_lt_of_ge hn) (hh.mpr hp)

theorem fanPolynomial_expand (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ) :
    fanPolynomial P G k=
      ∑ c:FinWeights G k,if Admissible G (fun r=>(c r:ℕ)) then
        X^(weightedHeight P G (fun r=>(c r:ℕ))) else 0 := by
  classical
  unfold fanPolynomial
  have h : (∑ f∈ smoothFaces G,∏ r:↥(allRays G),rayFactor P G k f r)=
      ∑ f∈ smoothFaces G,∑ c:FinWeights G k,if weightSupport G (fun r=>(c r:ℕ))=f then
        X^(weightedHeight P G (fun r=>(c r:ℕ))) else 0 := by
    exact sum_congr rfl (fun f hf=>fan_face_expand P G k f (mem_smoothFaces_sub G hf))
  rw [h,sum_comm]
  apply sum_congr rfl
  intro c _
  let f:=weightSupport G (fun r=>(c r:ℕ))
  have hmem:f∈ smoothFaces G↔ Admissible G (fun r=>(c r:ℕ)) :=
    mem_smoothFaces G f
  rw [←hmem]
  by_cases hf:f∈ smoothFaces G
  · rw [if_pos hf]
    change (∑ g∈ smoothFaces G,if f=g then X^_ else 0)=_
    rw [sum_eq_single f]
    · simp
    · intro g _ hg; simp [Ne.symm hg]
    · exact fun h=>(h hf).elim
  · rw [if_neg hf]
    apply sum_eq_zero
    intro g hg
    have hne:f≠ g:=fun he=>hf (he.symm ▸ hg)
    simp [f] at hne
    simp [hne]

/-- Exact height shell coefficient of the finite product formula, at
every degree k, equals the number of genuine lattice points. -/
theorem ReflexiveHV.heightCount_fanPolynomial (P:ReflexiveHV D)
    (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈ G.cones,A.det.natAbs=1) (k:ℕ) :
    (P.heightCount k:ℤ)=(fanPolynomial P G k).coeff k := by
  classical
  rw [P.heightCount_eq_bounded G hG hu k,fanPolynomial_expand]
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply]
  have h : ∀ c:FinWeights G k,
      (if Admissible G (fun r=>(c r:ℕ)) then X^(weightedHeight P G (fun r=>(c r:ℕ))) else (0:ℤ[X])).coeff k
        = if Admissible G (fun r=>(c r:ℕ)) ∧ weightedHeight P G (fun r=>(c r:ℕ))=k then (1:ℤ) else 0 := by
    intro c
    by_cases hc:Admissible G (fun r=>(c r:ℕ)) <;> simp [hc,Polynomial.coeff_X_pow,eq_comm]
  simp_rw [h]
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem ReflexiveHV.heightCount_fanPolynomial_of_le (P:ReflexiveHV D)
    (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈ G.cones,A.det.natAbs=1) (k j:ℕ) (hj:j≤ k) :
    (P.heightCount j:ℤ)=(fanPolynomial P G k).coeff j := by
  classical
  rw [P.heightCount_eq_bounded_of_le G hG hu k j hj,fanPolynomial_expand]
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply]
  have h : ∀ c:FinWeights G k,
      (if Admissible G (fun r=>(c r:ℕ)) then X^(weightedHeight P G (fun r=>(c r:ℕ))) else (0:ℤ[X])).coeff j
        = if Admissible G (fun r=>(c r:ℕ)) ∧ weightedHeight P G (fun r=>(c r:ℕ))=j then (1:ℤ) else 0 := by
    intro c
    by_cases hc:Admissible G (fun r=>(c r:ℕ)) <;> simp [hc,Polynomial.coeff_X_pow,eq_comm]
  simp_rw [h]
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

end DouaiBarycentric
end

-- RationalGen.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def rayDen (P:ReflexiveHV D) (G:MatrixFan D) (r:↥(allRays G)) : ℤ[X] :=
  1-X^(P.height r.val)

noncomputable def fanDen (P:ReflexiveHV D) (G:MatrixFan D) : ℤ[X] :=
  ∏ r:↥(allRays G),rayDen P G r

noncomputable def rayNum (P:ReflexiveHV D) (G:MatrixFan D)
    (f:Finset (LV D)) (r:↥(allRays G)) : ℤ[X] :=
  if r.val∈ f then X^(P.height r.val) else rayDen P G r

noncomputable def fanNum (P:ReflexiveHV D) (G:MatrixFan D) : ℤ[X] :=
  ∑ f∈ smoothFaces G,∏ r:↥(allRays G),rayNum P G f r

theorem rayFactor_of_notmem (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (r:↥(allRays G)) (hr:r.val∉ f) :
    rayFactor P G k f r=1 := by
  unfold rayFactor
  rw [sum_eq_single (0:Fin (k+1))]
  · simp [hr]
  · intro j _ hj
    have hp:0<(j:ℕ) := Nat.pos_of_ne_zero (fun h=>hj (Fin.ext h))
    simp [hp,hr]
  · simp

theorem rayFactor_of_mem (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (r:↥(allRays G)) (hr:r.val∈ f) :
    rayFactor P G k f r=
      X^(P.height r.val) * ∑ j∈ range k,(X^(P.height r.val):ℤ[X])^j := by
  unfold rayFactor
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,lt_self_iff_false,hr,iff_true,ite_false,zero_add]
  have h:∀ j:Fin k,0<(j.succ:ℕ) := fun j=>Nat.succ_pos _
  simp_rw [if_pos (h _)]
  rw [←Fin.sum_univ_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro j _
  change (X:ℤ[X])^((j.val+1)*P.height r.val)=X^(P.height r.val)*(X^(P.height r.val))^j.val
  rw [Nat.add_mul,Nat.one_mul,pow_add,←pow_mul]
  ring

theorem rayFactor_cancel (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (r:↥(allRays G)) :
    rayDen P G r * rayFactor P G k f r =
      rayNum P G f r - if r.val∈ f then X^((k+1)*P.height r.val) else 0 := by
  by_cases hr:r.val∈ f
  · rw [rayFactor_of_mem P G k f r hr]
    simp only [rayNum,hr,ite_true,rayDen]
    have he := geom_sum_mul_neg (X^(P.height r.val):ℤ[X]) k
    calc
      _=X^(P.height r.val)*((∑ j∈ range k,(X^(P.height r.val):ℤ[X])^j)*(1-X^(P.height r.val))) := by ring
      _=X^(P.height r.val)*(1-(X^(P.height r.val):ℤ[X])^k) := by rw [he]
      _= _ := by
        rw [mul_sub,mul_one,←pow_mul,←pow_add]
        congr 2
        ring
  · rw [rayFactor_of_notmem P G k f r hr]
    simp [rayNum,hr]

theorem poly_congr_prod {ι:Type*} (s:Finset ι) (a b:ι→ℤ[X]) (d:ℤ[X])
    (h:∀ i∈ s,d∣a i-b i) : d∣(∏ i∈ s,a i)-(∏ i∈ s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih (fun j hj=>h j (mem_insert_of_mem hj))
    have he : a i*(∏ j∈ s,a j)-b i*(∏ j∈ s,b j)
      =(a i-b i)*(∏ j∈ s,a j)+b i*((∏ j∈ s,a j)-(∏ j∈ s,b j)) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)

theorem poly_congr_sum {ι:Type*} (s:Finset ι) (a b:ι→ℤ[X]) (d:ℤ[X])
    (h:∀ i∈ s,d∣a i-b i) : d∣(∑ i∈ s,a i)-(∑ i∈ s,b i) := by
  classical
  rw [←sum_sub_distrib]
  exact Finset.dvd_sum h

/-- Clearing all common geometric denominators is exact modulo
X^(k+1) for the truncation at degree k. -/
theorem fan_clear_truncation (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ) :
    (X:ℤ[X])^(k+1)∣fanDen P G*fanPolynomial P G k-fanNum P G := by
  classical
  unfold fanDen fanPolynomial fanNum
  rw [mul_sum]
  apply poly_congr_sum
  intro f _
  rw [←prod_mul_distrib]
  apply poly_congr_prod
  intro r _
  rw [rayFactor_cancel]
  by_cases hr:r.val∈ f
  · simp only [hr,ite_true]
    have hp:=P.ray_height_pos G r
    have hle:k+1≤(k+1)*P.height r.val := Nat.le_mul_of_pos_right _ hp
    obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hle
    refine ⟨-X^j,?_⟩
    rw [hj,pow_add]
    ring
  · simp [hr]

theorem coeff_eq_of_Xpow_dvd_sub {a b:ℤ[X]} (k j:ℕ)
    (h:j≤ k) (hd:(X:ℤ[X])^(k+1)∣a-b) :
    a.coeff j=b.coeff j := by
  obtain ⟨c,hc⟩:=hd
  have hh:=congrArg (fun p:ℤ[X]=>p.coeff j) hc
  rw [coeff_sub,coeff_X_pow_mul',if_neg (by omega : ¬k+1≤ j)] at hh
  exact sub_eq_zero.mp hh

theorem fanNum_coeff (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ) :
    (fanNum P G).coeff k=(fanDen P G*fanPolynomial P G k).coeff k :=
  (coeff_eq_of_Xpow_dvd_sub k k le_rfl (fan_clear_truncation P G k)).symm

end DouaiBarycentric
end

-- EhrhartPoly.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Ordinary finite lattice point count in kP, expressed as a
coefficient of the shell enumerator times the degree-k geometric sum. -/
theorem ReflexiveHV.dilateCount_poly (P:ReflexiveHV D)
    (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈ G.cones,A.det.natAbs=1) (k:ℕ) :
    (P.dilateCount k:ℤ)=((∑ j∈ range (k+1),(X:ℤ[X])^j)*fanPolynomial P G k).coeff k := by
  classical
  rw [P.dilateCount_eq_bounded G hG hu k,fanPolynomial_expand,mul_sum]
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply]
  have h:∀ c:FinWeights G k,
    ((∑ j∈ range (k+1),(X:ℤ[X])^j) *
      (if Admissible G (fun r=>(c r:ℕ)) then X^(weightedHeight P G (fun r=>(c r:ℕ))) else 0)).coeff k
      = if Admissible G (fun r=>(c r:ℕ)) ∧ weightedHeight P G (fun r=>(c r:ℕ))≤ k then (1:ℤ) else 0 := by
    intro c
    by_cases hc:Admissible G (fun r=>(c r:ℕ))
    · let m:=weightedHeight P G (fun r=>(c r:ℕ))
      rw [if_pos hc]
      change ((∑ j∈ range (k+1),(X:ℤ[X])^j)*X^m).coeff k=if Admissible G (fun r=>(c r:ℕ)) ∧ m≤ k then 1 else 0
      simp only [hc,true_and]
      rw [sum_mul,←Polynomial.lcoeff_apply,map_sum]
      simp only [Polynomial.lcoeff_apply,←pow_add,coeff_X_pow]
      change (∑ j∈ range (k+1),if k=j+m then (1:ℤ) else 0)=if m≤ k then 1 else 0
      by_cases hm:m≤ k
      · rw [if_pos hm,sum_eq_single (k-m)]
        · simp [Nat.sub_add_cancel hm]
        · intro j _ hj
          apply if_neg
          omega
        · intro hn
          have hh:k-m∈ range (k+1):=mem_range.mpr (by omega)
          exact (hn hh).elim
      · rw [if_neg hm]
        apply sum_eq_zero
        intro j hj
        apply if_neg
        omega
    · simp [hc]
  simp_rw [h]
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Ordinary finite generating polynomial of actual lattice counts,
truncated after k. -/
noncomputable def dilatePoly (P:ReflexiveHV D) (k:ℕ) : ℤ[X] :=
  ∑ j∈ range (k+1),C (P.dilateCount j:ℤ)*X^j

noncomputable def shellPoly (P:ReflexiveHV D) (k:ℕ) : ℤ[X] :=
  ∑ j∈ range (k+1),C (P.heightCount j:ℤ)*X^j

theorem dilatePoly_coeff (P:ReflexiveHV D) (k j:ℕ) (hj:j≤ k) :
    (dilatePoly P k).coeff j=(P.dilateCount j:ℤ) := by
  unfold dilatePoly
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply,coeff_C_mul,coeff_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem shellPoly_coeff (P:ReflexiveHV D) (k j:ℕ) (hj:j≤ k) :
    (shellPoly P k).coeff j=(P.heightCount j:ℤ) := by
  unfold shellPoly
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply,coeff_C_mul,coeff_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem same_coeff_mul_left (a b c:ℤ[X]) (k:ℕ)
    (h:∀ j≤ k,a.coeff j=b.coeff j) :
    (c*a).coeff k=(c*b).coeff k := by
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have hs:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h ij.2 (by omega)]

theorem same_coeff_mul_right (a b c:ℤ[X]) (k:ℕ)
    (h:∀ j≤ k,a.coeff j=b.coeff j) :
    (a*c).coeff k=(b*c).coeff k := by
  rw [mul_comm a c,mul_comm b c]
  exact same_coeff_mul_left a b c k h

/-- Truncations at different cutoffs agree in all overlapping
coefficients, proved from genuine lattice height shells. -/
theorem fanPolynomial_agree (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈ G.cones,A.det.natAbs=1)
    (k m:ℕ) : ∀ j≤ min k m,(fanPolynomial P G k).coeff j=(fanPolynomial P G m).coeff j := by
  intro j hj
  rw [←P.heightCount_fanPolynomial_of_le G hG hu k j (by omega),
      ←P.heightCount_fanPolynomial_of_le G hG hu m j (by omega)]

theorem geomPoly_coeff (k j:ℕ) (hj:j≤ k) :
    (∑ i∈ range (k+1),(X:ℤ[X])^i).coeff j=1 := by
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply,coeff_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem dilatePoly_agree_fan (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈ G.cones,A.det.natAbs=1)
    (k:ℕ) : ∀ j≤ k,(dilatePoly P k).coeff j=
      ((∑ i∈ range (k+1),(X:ℤ[X])^i)*fanPolynomial P G k).coeff j := by
  intro j hj
  rw [dilatePoly_coeff P k j hj,P.dilateCount_poly G hG hu j]
  calc
    _ = ((∑ i∈ range (k+1),(X:ℤ[X])^i)*fanPolynomial P G j).coeff j :=
      same_coeff_mul_right _ _ _ j (fun i hi=>by
        rw [geomPoly_coeff j i hi,geomPoly_coeff k i (by omega)])
    _ = _ := same_coeff_mul_left _ _ _ j
      (fun i hi=>fanPolynomial_agree P G hG hu j k i (by omega))

/-- Multiplying the ordinary Ehrhart count truncation by 1−X gives
the height enumerator to every available degree. -/
theorem one_sub_mul_dilatePoly (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈ G.cones,A.det.natAbs=1)
    (k:ℕ) : ∀ j≤ k,((1-X)*dilatePoly P k).coeff j=(fanPolynomial P G k).coeff j := by
  intro j hj
  have he:=same_coeff_mul_left (dilatePoly P k)
    ((∑ i∈ range (k+1),(X:ℤ[X])^i)*fanPolynomial P G k) (1-X) j
    (fun i hi=>dilatePoly_agree_fan P G hG hu k i (by omega))
  rw [he,←mul_assoc]
  have hg:=geom_sum_mul_neg (X:ℤ[X]) (k+1)
  rw [mul_comm] at hg
  rw [hg,sub_mul,one_mul,Polynomial.coeff_sub,coeff_X_pow_mul',if_neg (by omega : ¬k+1≤ j),sub_zero]

end DouaiBarycentric
end

-- EhrhartFormula.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Exact defining generating-series property of the Ehrhart
numerator of a d-dimensional lattice polytope: its coefficients are
those of (1−X)^(d+1) times the full ordinary lattice count series.
This predicate uses actual lattice counts only and no fan relation. -/
def IsEhrhartNumerator (P:ReflexiveHV D) (H:ℤ[X]) : Prop :=
  ∀ k:ℕ,H.coeff k=((1-X)^(Fintype.card D+1)*dilatePoly P k).coeff k

theorem ehrhartNumerator_unique (P:ReflexiveHV D) {H K:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (hK:IsEhrhartNumerator P K) : H=K := by
  ext k
  rw [hH k,hK k]

theorem ehrhartNumerator_truncation (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (k:ℕ) :
    ∀ j≤ k,H.coeff j=((1-X)^(Fintype.card D+1)*dilatePoly P k).coeff j := by
  intro j hj
  rw [hH j]
  apply same_coeff_mul_left
  intro i hi
  rw [dilatePoly_coeff P j i hi,dilatePoly_coeff P k i (by omega)]

theorem ehrhartNumerator_fan_truncation (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈ G.cones,A.det.natAbs=1) (k:ℕ) :
    ∀ j≤ k,H.coeff j=((1-X)^(Fintype.card D)*fanPolynomial P G k).coeff j := by
  intro j hj
  rw [ehrhartNumerator_truncation P hH k j hj,pow_succ,mul_assoc]
  apply same_coeff_mul_left
  intro i hi
  exact one_sub_mul_dilatePoly P G hG hu k i (by omega)

/-- Exact Ehrhart rational formula, with all denominators cleared:
the input numerator is characterized solely by actual lattice
point enumeration. -/
theorem ehrhartNumerator_fan_formula (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈ G.cones,A.det.natAbs=1) :
    fanDen P G * H=(1-X)^(Fintype.card D)*fanNum P G := by
  ext k
  calc
    _=(fanDen P G*((1-X)^(Fintype.card D)*fanPolynomial P G k)).coeff k :=
      same_coeff_mul_left _ _ _ k (ehrhartNumerator_fan_truncation P hH G hG hu k)
    _=((1-X)^(Fintype.card D)*(fanDen P G*fanPolynomial P G k)).coeff k := by ring_nf
    _ = _ := same_coeff_mul_left _ _ _ k
      (fun j hj=>coeff_eq_of_Xpow_dvd_sub k j hj (fan_clear_truncation P G k))

/-- Every finite integral reflexive H/V polytope has such a
unimodular fan for the rational identity, which was constructed and
proved rather than presumed. -/
theorem ehrhartNumerator_exists_fan_formula (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) :
    ∃ G:MatrixFan D,(∀ A∈ G.cones,A.det.natAbs=1) ∧ RefinesGeneral G P.radialFan ∧
      fanDen P G * H=(1-X)^(Fintype.card D)*fanNum P G := by
  obtain ⟨G,hu,hG⟩:=P.exists_smooth_radial_refinement
  exact ⟨G,hu,hG,ehrhartNumerator_fan_formula P hH G hG hu⟩

end DouaiBarycentric
end

-- FanJetBridge.lean
section
namespace Douai
open Finset Polynomial
open scoped BigOperators

def JetEq (p q : ℚ[X]) : Prop := ∀ k : ℕ, k<3 → p.coeff k=q.coeff k

theorem jet_refl (p:ℚ[X]) : JetEq p p := fun _ _=>rfl
theorem jet_symm {p q:ℚ[X]} (h:JetEq p q) : JetEq q p := fun k hk=>(h k hk).symm
theorem jet_trans {p q r:ℚ[X]} (h:JetEq p q) (h':JetEq q r) : JetEq p r :=
  fun k hk=>(h k hk).trans (h' k hk)

theorem jet_add {p q r s:ℚ[X]} (h:JetEq p q) (h':JetEq r s) : JetEq (p+r) (q+s) := by
  intro k hk
  rw [coeff_add,coeff_add,h k hk,h' k hk]

theorem jet_mul {p q r s:ℚ[X]} (h:JetEq p q) (h':JetEq r s) : JetEq (p*r) (q*s) := by
  intro k hk
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have has := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h ij.1 (by omega), h' ij.2 (by omega)]

theorem jet_sum {I:Type*} (s:Finset I) (f g:I→ℚ[X])
    (h:∀ i∈ s,JetEq (f i) (g i)) : JetEq (∑ i∈ s,f i) (∑ i∈ s,g i) := by
  intro k hk
  rw [finsetSum_coeff,finsetSum_coeff]
  exact sum_congr rfl (fun i hi=>h i hi k hk)

theorem jet_prod {I:Type*} (s:Finset I) (f g:I→ℚ[X])
    (h:∀ i∈ s,JetEq (f i) (g i)) : JetEq (∏ i∈ s,f i) (∏ i∈ s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [JetEq]
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact jet_mul (h i (mem_insert_self _ _)) (ih fun j hj=>h j (mem_insert_of_mem hj))

theorem jet_cancel_left {p q r:ℚ[X]} (hp:p.coeff 0≠0) (h:JetEq (p*q) (p*r)) : JetEq q r := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have heq := h k hk
    rw [coeff_mul,coeff_mul] at heq
    let s := Finset.HasAntidiagonal.antidiagonal k
    have hmem:(0,k)∈ s := by simp [s]
    rw [←sum_erase_add s _ hmem,←sum_erase_add s _ hmem] at heq
    have hsum :
      (∑ ij∈ s.erase (0,k),p.coeff ij.1*q.coeff ij.2) =
      (∑ ij∈ s.erase (0,k),p.coeff ij.1*r.coeff ij.2) := by
      apply sum_congr rfl
      intro ij hij
      have hparts := mem_erase.mp hij
      have htot:=Finset.HasAntidiagonal.mem_antidiagonal.mp hparts.2
      have hlt:ij.2< k := by
        by_contra hn
        have he:ij=(0,k) := Prod.ext (by omega) (by omega)
        exact hparts.1 he
      rw [ih ij.2 hlt (by omega)]
    rw [hsum] at heq
    have hmul : p.coeff 0*q.coeff k=p.coeff 0*r.coeff k := by linarith
    exact mul_left_cancel₀ hp hmul

noncomputable def normalDen (b:ℕ) : ℚ[X] := ∑ j∈ range b,((1:ℚ[X])-X)^j

theorem X_mul_normalDen (b:ℕ) : X*normalDen b=1-((1:ℚ[X])-X)^b := by
  have he:=geom_sum_mul_neg ((1:ℚ[X])-X) b
  rw [show (1:ℚ[X])-(1-X)=X by ring,mul_comm] at he
  exact he

theorem normalDen_coeff_zero (b:ℕ) : (normalDen b).coeff 0=(b:ℚ) := by
  rw [coeff_zero_eq_eval_zero]
  change Polynomial.evalRingHom (0:ℚ) (normalDen b) = _
  unfold normalDen
  rw [map_sum]
  simp

theorem factor_jet (b:ℕ) (hb:b≠0) :
    JetEq (normalDen b*normalizedJet b) (((1:ℚ[X])-X)^b) := by
  intro k hk
  have h:=normalized_factor_jet b hb (k+1) (by omega)
  rw [←X_mul_normalDen,mul_assoc,←mul_sub,coeff_X_mul,coeff_sub] at h
  exact sub_eq_zero.mp h

theorem prod_normalDen_nonzero {I:Type*} (s:Finset I) (b:I→ℕ) (hb:∀ i∈ s,b i≠0) :
    (∏ i∈ s,normalDen (b i)).coeff 0≠0 := by
  rw [coeff_zero_eq_eval_zero,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [←coeff_zero_eq_eval_zero,normalDen_coeff_zero]
  exact_mod_cast hb i hi

theorem face_factor {I:Type*} [DecidableEq I] (s f:Finset I) (hsub:f⊆ s)
    (b:I→ℕ) :
    (∏ i∈ s,if i∈ f then ((1:ℚ[X])-X)^(b i) else 1-((1:ℚ[X])-X)^(b i)) =
      X^(s.card-f.card) * ((∏ i∈ f,((1:ℚ[X])-X)^(b i))*
      (∏ i∈ s\f,normalDen (b i))) := by
  rw [Finset.prod_ite]
  have hf:s.filter (·∈ f)=f := by ext i; simp only [mem_filter]; exact ⟨fun h=>h.2,fun h=>⟨hsub h,h⟩⟩
  have hf':s.filter (·∉ f)=s\f := by ext i; simp
  rw [hf,hf']
  simp_rw [←X_mul_normalDen]
  rw [prod_mul_distrib,prod_const,card_sdiff_of_subset hsub]
  ring

theorem face_jet {I:Type*} [DecidableEq I] (s f:Finset I) (hsub:f⊆ s)
    (b:I→ℕ) (hb:∀ i∈ s,b i≠0) :
    JetEq ((∏ i∈ s,normalDen (b i))*coneJet f b)
      ((∏ i∈ f,((1:ℚ[X])-X)^(b i))*(∏ i∈ s\f,normalDen (b i))) := by
  unfold coneJet
  have hden := prod_sdiff (f:=fun i=>normalDen (b i)) hsub
  rw [←hden]
  have he :
      ((∏ i∈ s\f,normalDen (b i))*(∏ i∈ f,normalDen (b i)))*(∏ i∈ f,normalizedJet (b i)) =
      (∏ i∈ f,(normalDen (b i)*normalizedJet (b i)))*(∏ i∈ s\f,normalDen (b i)) := by
    rw [prod_mul_distrib]
    ring
  rw [he]
  apply jet_mul _ (jet_refl _)
  exact jet_prod _ _ _ (fun i hi=>factor_jet _ (hb i (hsub hi)))

noncomputable def allFaceJet {I:Type*} (faces:Finset (Finset I)) (d:ℕ) (b:I→ℕ) : ℚ[X] :=
  ∑ f∈ faces, X^(d-f.card)*coneJet f b

/-- The exact cleared polynomial identity implies equality through quadratic
order of the numerator evaluated at (1-X) and the actual stratum jet sum. -/
theorem cleared_formula_jet {I:Type*} [DecidableEq I] (s:Finset I) (faces:Finset (Finset I))
    (d:ℕ) (b:I→ℕ) (hb:∀ i∈ s,b i≠0) (hf:∀ f∈ faces,f⊆ s ∧ f.card≤ d)
    (H:ℚ[X]) (hEq:(∏ i∈ s,(1-(X:ℚ[X])^(b i)))*H=(1-X)^d*
      (∑ f∈ faces,∏ i∈ s,if i∈ f then X^(b i) else 1-X^(b i))) :
    JetEq (H.comp (1-X)) (allFaceJet faces d b) := by
  classical
  let φ:=Polynomial.compRingHom ((1:ℚ[X])-X)
  have he:=congrArg φ hEq
  simp only [map_mul,map_prod,map_sub,map_one,map_pow,map_sum] at he
  have hX:φ X=1-X:=X_comp
  rw [hX,show (1:ℚ[X])-(1-X)=X by ring] at he
  have hmap : ∀ f:Finset I, ∀ i:I,
      φ (if i∈ f then (X:ℚ[X])^(b i) else 1-X^(b i)) =
        if i∈ f then ((1:ℚ[X])-X)^(b i) else 1-((1:ℚ[X])-X)^(b i) := by
    intro f i
    split <;> simp [hX,map_pow,map_sub]
  simp_rw [hmap] at he
  have hden :
      (∏ i∈ s,(1-((1:ℚ[X])-X)^(b i))) =
      X^s.card * (∏ i∈ s,normalDen (b i)) := by
    simp_rw [←X_mul_normalDen]
    rw [prod_mul_distrib,prod_const]
  rw [hden,mul_assoc,mul_sum] at he
  have hnum :
      (∑ f∈ faces,(X:ℚ[X])^d * ∏ i∈ s,if i∈ f then ((1:ℚ[X])-X)^(b i) else 1-((1:ℚ[X])-X)^(b i)) =
      X^s.card * (∑ f∈ faces, X^(d-f.card)*
        ((∏ i∈ f,((1:ℚ[X])-X)^(b i))*(∏ i∈ s\f,normalDen (b i)))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro f hfm
    obtain ⟨hsub,hcard⟩ := hf f hfm
    have hc:f.card≤ s.card:=card_le_card hsub
    rw [face_factor s f hsub b]
    simp only [←mul_assoc,←pow_add]
    have hexp : d+(s.card-f.card)=s.card+(d-f.card) := by omega
    rw [hexp]
  rw [hnum] at he
  have hx:(X:ℚ[X])^s.card≠0:=pow_ne_zero _ X_ne_zero
  have he' := mul_left_cancel₀ hx he
  apply jet_cancel_left (prod_normalDen_nonzero s b hb)
  change JetEq ((∏ i∈ s,normalDen (b i))*φ H) _
  rw [he',allFaceJet,mul_sum]
  apply jet_sum _ _ _
  intro f hfm
  have hsub := (hf f hfm).1
  have hh := jet_mul (jet_refl (X^(d-f.card))) (face_jet s f hsub b hb)
  -- Rearrange factors so the common denominator sits beside the cone jet.
  rw [mul_left_comm (∏ i∈ s,normalDen (b i))]
  exact jet_symm hh

end Douai
end

-- ActualEhrhartJet.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial
open scoped BigOperators
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- The cleared identity in the rational coefficient ring, indexed by actual ray
vectors rather than the subtype of all rays. -/
theorem ehrhart_rational_formula (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈ G.cones,A.det.natAbs=1) (b:LV D→ℕ)
    (hb:∀ i∈ allRays G,b i=P.height i) :
    (∏ i∈ allRays G,(1-(X:ℚ[X])^(b i)))*H.map (Int.castRingHom ℚ) =
      (1-X)^(Fintype.card D)*
        (∑ f∈ smoothFaces G,∏ i∈ allRays G,if i∈ f then X^(b i) else 1-X^(b i)) := by
  classical
  let φ:=Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hX:φ X=X := Polynomial.map_X _
  have he:=congrArg φ (ehrhartNumerator_fan_formula P hH G hG hu)
  have hden:(φ (fanDen P G))=(∏ i∈ allRays G,(1-(X:ℚ[X])^(b i))) := by
    rw [fanDen,map_prod]
    have hr : ∀ r:↥(allRays G),φ (rayDen P G r) = (1-(X:ℚ[X])^(b r.val)) := by
      intro r
      unfold rayDen
      rw [map_sub,map_pow,map_one]
      rw [hb _ r.property,hX]
    simp_rw [hr]
    rw [Finset.univ_eq_attach]
    exact prod_attach (allRays G) (fun i=>(1-(X:ℚ[X])^(b i)))
  have hnum:(φ (fanNum P G))=(∑ f∈ smoothFaces G,∏ i∈ allRays G,
      if i∈ f then (X:ℚ[X])^(b i) else 1-X^(b i)) := by
    rw [fanNum,map_sum]
    apply sum_congr rfl
    intro f hf
    rw [map_prod]
    have hr : ∀ r:↥(allRays G),φ (rayNum P G f r) =
        if r.val∈ f then (X:ℚ[X])^(b r.val) else 1-X^(b r.val) := by
      intro r
      unfold rayNum rayDen
      by_cases h:r.val∈ f
      · rw [if_pos h,if_pos h,map_pow,hb _ r.property,hX]
      · rw [if_neg h,if_neg h,map_sub,map_pow,map_one,hb _ r.property,hX]
    simp_rw [hr]
    rw [Finset.univ_eq_attach]
    exact prod_attach (allRays G) (fun i=>if i∈ f then (X:ℚ[X])^(b i) else 1-X^(b i))
  simp only [map_mul,map_pow,map_sub,map_one] at he
  rw [hden,hnum,hX] at he
  exact he

/-- Actual Ehrhart numerator coefficients at 1 are equal to the full
face-stratified quadratic jet sum, derived from lattice-point counts. -/
theorem ehrhartNumerator_allFaceJet (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈ G.cones,A.det.natAbs=1) (b:LV D→ℕ)
    (hb:∀ i∈ allRays G,b i=P.height i) :
    Douai.JetEq ((H.map (Int.castRingHom ℚ)).comp (1-X))
      (Douai.allFaceJet (smoothFaces G) (Fintype.card D) b) := by
  classical
  apply Douai.cleared_formula_jet (allRays G) (smoothFaces G) (Fintype.card D) b
  · intro i hi
    rw [hb i hi]
    exact Nat.ne_of_gt (P.ray_height_pos G ⟨i,hi⟩)
  · intro f hf
    refine ⟨mem_smoothFaces_sub G hf,?_⟩
    obtain ⟨A,hA,hs⟩ := (mem_smoothFaces G f).mp hf
    exact (card_le_card hs).trans (by unfold rays; exact card_image_le.trans (by simp))
  · exact ehrhart_rational_formula P hH G hG hu b hb

end DouaiBarycentric
end

-- Bend.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical

variable {k:Nat}
abbrev L (k:Nat) := LV (Dim k)

def NormalProfile (P:ReflexiveHV (Dim k)) (σ:Finset (L k)) (u:L k) : Prop :=
  u∈ P.normals ∧ ∀ r∈σ,P.heightZ r=dotI u r

theorem ReflexiveHV.normalProfile_exists (P:ReflexiveHV (Dim k))
    (G:MatrixFan (Dim k)) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈ G.cones,A.det.natAbs=1)
    {σ:Finset (L k)} (hσ:σ∈(smoothMatrixFanToFan G hu).maxCones) :
    ∃ u,NormalProfile P σ u := by
  change σ∈ coneSets G at hσ
  obtain ⟨A,hA,rfl⟩:=mem_image.mp hσ
  obtain ⟨u,hu,h⟩:=P.refined_cone_normal G hG hA
  refine ⟨u,hu,?_⟩
  intro r hr
  obtain ⟨j,_,rfl⟩:=mem_image.mp hr
  apply P.heightZ_eq_normal hu
  rw [←basis_rep A j]
  exact h _ (by intro i;split<;>norm_num)

noncomputable def bend (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (w:Finset (L k)) (N:WallNeighbors F w) : ℤ :=
  P.heightZ N.left+P.heightZ N.right-∑ r∈ w,wallCoefficient F w r*P.heightZ r

theorem dotI_sub_left {D:Type*} [Fintype D] (u v x:LV D) :
    dotI (u-v) x=dotI u x-dotI v x := by
  unfold dotI
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [sub_mul]

/-- Geometric bending across a smooth wall: the difference of two
actual support normals evaluated on the opposite primitive ray. -/
theorem bend_eq_dot (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    bend P F w N=dotI (u-z) N.left := by
  have hrel : dotI z N.left + dotI z N.right =
      ∑ r∈ w,wallCoefficient F w r*dotI z r := by
    unfold dotI
    rw [←sum_add_distrib]
    simp_rw [←mul_add]
    have he : ∀ i:Dim k,N.left i+N.right i=∑ r∈ w,wallCoefficient F w r*r i := by
      intro i
      simpa [hray] using wallCoefficient_spec N i
    simp_rw [he,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro i _
    ring
  unfold bend
  rw [hu.2 N.left (mem_insert_self _ _),hz.2 N.right (mem_insert_self _ _)]
  have hs:∑ r∈ w,wallCoefficient F w r*P.heightZ r=
      ∑ r∈ w,wallCoefficient F w r*dotI z r := by
    exact sum_congr rfl (fun r hr=>by rw [hz.2 r (mem_insert_of_mem hr)])
  rw [hs,←hrel,dotI_sub_left]
  ring

theorem bend_nonneg (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    {u z:L k} (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    0≤ bend P F w N := by
  rw [bend_eq_dot P F hray N hu hz,dotI_sub_left]
  have hle:=P.dot_le_height N.left hz.1
  rw [hu.2 N.left (mem_insert_self _ _)] at hle
  exact sub_nonneg.mpr hle

/-- The normal difference is the bend times the primitive integer
dual vector of the outer ray; the proof uses actual unimodular basis
reconstruction and does not assume primitive quotient directions. -/
theorem normal_difference_dual (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    ∀ i:Dim k,u i-z i=bend P F w N * F.dual (insert N.left w) N.left i := by
  intro i
  let e:L k:=fun j=>if j=i then 1 else 0
  have hrec : ∀ j:Dim k,∑ r∈ insert N.left w,dotZ (F.dual (insert N.left w) r) e*r j=e j := by
    intro j
    simpa [hray] using reconstructZ F _ N.left_present e j
  have he:dotI (u-z) e=u i-z i := by simp [dotI,e,mul_ite]
  rw [←he]
  unfold dotI
  conv_lhs => arg 2; ext j; rw [←hrec j]
  simp_rw [mul_sum]
  rw [sum_comm]
  have hs:∑ r∈ insert N.left w,∑ j:Dim k, (u-z) j*(dotZ (F.dual (insert N.left w) r) e*r j)=
      ∑ r∈ insert N.left w,dotZ (F.dual (insert N.left w) r) e*dotI (u-z) r := by
    apply sum_congr rfl
    intro r _
    unfold dotI
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hs,sum_insert N.left_out]
  have hz0:∑ r∈ w,dotZ (F.dual (insert N.left w) r) e*dotI (u-z) r=0 := by
    apply sum_eq_zero
    intro r hr
    rw [dotI_sub_left,←hu.2 r (mem_insert_of_mem hr),←hz.2 r (mem_insert_of_mem hr),sub_self,mul_zero]
  rw [hz0,add_zero,←bend_eq_dot P F hray N hu hz]
  have hdual:dotZ (F.dual (insert N.left w) N.left) e=F.dual (insert N.left w) N.left i := by
    simp [dotZ,e,mul_ite]
  rw [hdual,mul_comm]

theorem bend_zero_iff (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) :
    bend P F w N=0 ↔ u=z := by
  constructor
  · intro hb
    funext i
    have h:=normal_difference_dual P F hray N hu hz i
    rw [hb,zero_mul] at h
    exact sub_eq_zero.mp h
  · intro he
    rw [bend_eq_dot P F hray N hu hz,he,sub_self]
    simp [dotI]

end DouaiBarycentric
end

-- RidgePrimitive.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical Polynomial
variable {k:Nat}
theorem heightZ_mem_pos (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {σ:Finset (L k)} (hσ:σ∈ F.maxCones)
    {r:L k} (hr:r∈σ) : 0< P.heightZ r := by
  apply P.heightZ_pos
  intro h
  have hh:=F.dual_pair σ hσ r hr r hr
  rw [hray,h] at hh
  simp [dotZ] at hh

end DouaiBarycentric
end

-- WallPair.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical Polynomial
variable {k:Nat}
noncomputable def walls (F:Fan (L k) k) : Finset (Finset (L k)) :=
  (F.maxCones.biUnion (fun s=>s.powerset)).filter (fun w=>w.card=k+1)

theorem mem_walls (F:Fan (L k) k) (w:Finset (L k)) :
    w∈ walls F↔ w.card=k+1∧∃ s∈ F.maxCones,w⊆ s := by
  unfold walls
  simp [and_comm]

noncomputable def wallNeighbor (F:Fan (L k) k) (w:↥(walls F)) : WallNeighbors F w.val :=
  Classical.choice (WallNeighbors.exists_of_containing F w.val
    ((mem_walls F w.val).mp w.property).1 ((mem_walls F w.val).mp w.property).2)

end DouaiBarycentric
end

-- FanDelete.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

noncomputable def ridges (F:Fan (L k) k) : Finset (Finset (L k)) :=
  (F.maxCones.biUnion (fun s=>s.powerset)).filter (fun w=>w.card=k)

theorem mem_ridges (F:Fan (L k) k) (r:Finset (L k)) :
    r∈ ridges F↔ r.card=k∧∃ s∈ F.maxCones,r⊆ s := by
  unfold ridges
  simp [and_comm]

theorem erase_mem_walls (F:Fan (L k) k) (s:↥F.maxCones) {i:L k} (hi:i∈ s.val) :
    s.val.erase i∈ walls F := by
  apply (mem_walls F _).mpr
  refine ⟨?_,s.val,s.property,erase_subset _ _⟩
  rw [card_erase_of_mem hi,F.card _ s.property]
  omega

theorem erase_mem_ridges (F:Fan (L k) k) (t:↥(walls F)) {i:L k} (hi:i∈ t.val) :
    t.val.erase i∈ ridges F := by
  obtain ⟨hc,s,hs,hsub⟩:=(mem_walls F t.val).mp t.property
  apply (mem_ridges F _).mpr
  refine ⟨?_,s,hs,Finset.Subset.trans (erase_subset _ _) hsub⟩
  rw [card_erase_of_mem hi,hc]
  omega

theorem walls_nonempty (F:Fan (L k) k) : (walls F).Nonempty := by
  obtain ⟨s,hs,c,hc,he⟩:=F.complete (0:RV (Dim k))
  have hnon:s.Nonempty:=card_pos.mp (by rw [F.card s hs];omega)
  obtain ⟨i,hi⟩:=hnon
  exact ⟨s.erase i,erase_mem_walls F ⟨s,hs⟩ hi⟩

theorem ridges_nonempty (F:Fan (L k) k) : (ridges F).Nonempty := by
  obtain ⟨w,hw⟩:=walls_nonempty F
  have hnon:w.Nonempty:=card_pos.mp (by rw [((mem_walls F w).mp hw).1];omega)
  obtain ⟨i,hi⟩:=hnon
  exact ⟨w.erase i,erase_mem_ridges F ⟨w,hw⟩ hi⟩

noncomputable def delTop (F:Fan (L k) k) (s:↥F.maxCones) (i:L k) : ↥(walls F) :=
  if hi:i∈ s.val then ⟨s.val.erase i,erase_mem_walls F s hi⟩
  else ⟨(walls_nonempty F).choose,(walls_nonempty F).choose_spec⟩

noncomputable def delWall (F:Fan (L k) k) (t:↥(walls F)) (i:L k) : ↥(ridges F) :=
  if hi:i∈ t.val then ⟨t.val.erase i,erase_mem_ridges F t hi⟩
  else ⟨(ridges_nonempty F).choose,(ridges_nonempty F).choose_spec⟩

theorem delTop_spec (F:Fan (L k) k) (s:↥F.maxCones) {i:L k} (hi:i∈ s.val) :
    (delTop F s i).val=s.val.erase i := by unfold delTop;rw [dif_pos hi]

theorem delWall_spec (F:Fan (L k) k) (s:↥(walls F)) {i:L k} (hi:i∈ s.val) :
    (delWall F s i).val=s.val.erase i := by unfold delWall;rw [dif_pos hi]

theorem delTop_eq_iff (F:Fan (L k) k) (s:↥F.maxCones) (t:↥(walls F)) {i:L k}
    (hi:i∈ s.val) : delTop F s i=t↔ s.val=insert i t.val∧ i∉ t.val := by
  rw [Subtype.ext_iff,delTop_spec F s hi]
  constructor
  · intro h
    have ht:i∉ t.val := by rw [←h];exact notMem_erase _ _
    exact ⟨by rw [←h,insert_erase hi],ht⟩
  · rintro ⟨he,hnot⟩
    rw [he,erase_insert hnot]

theorem delWall_eq_iff (F:Fan (L k) k) (s:↥(walls F)) (t:↥(ridges F)) {i:L k}
    (hi:i∈ s.val) : delWall F s i=t↔ s.val=insert i t.val∧ i∉ t.val := by
  rw [Subtype.ext_iff,delWall_spec F s hi]
  constructor
  · intro h
    have ht:i∉ t.val := by rw [←h];exact notMem_erase _ _
    exact ⟨by rw [←h,insert_erase hi],ht⟩
  · rintro ⟨he,hnot⟩
    rw [he,erase_insert hnot]

end DouaiBarycentric
end

-- TopFiber.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

theorem top_extra_two (F:Fan (L k) k) (t:↥(walls F)) {i:L k}
    (hi:i∉ t.val) (hp:insert i t.val∈ F.maxCones) :
    i=(wallNeighbor F t).left∨ i=(wallNeighbor F t).right := by
  let N:=wallNeighbor F t
  by_cases h:i=N.left
  · exact Or.inl h
  · right
    exact (wall_other_unique F t.val N.left N.right i N.left_out N.right_out hi
      N.distinct (Ne.symm h) N.left_present N.right_present hp).symm

theorem top_fiber_filter (F:Fan (L k) k) (t:↥(walls F)) (s:↥F.maxCones) :
    s.val.filter (fun i=>delTop F s i=t)=
      if s.val=insert (wallNeighbor F t).left t.val then {(wallNeighbor F t).left}
      else if s.val=insert (wallNeighbor F t).right t.val then {(wallNeighbor F t).right}
      else ∅ := by
  let N:=wallNeighbor F t
  have hdistinct:insert N.left t.val≠ insert N.right t.val := by
    intro he
    have hh:N.left∈ insert N.right t.val:=he ▸ mem_insert_self _ _
    rcases mem_insert.mp hh with h|h
    · exact N.distinct h
    · exact N.left_out h
  by_cases hleft:s.val=insert N.left t.val
  · rw [if_pos hleft]
    ext i
    constructor
    · intro hi
      obtain ⟨hmem,he⟩:=mem_filter.mp hi
      obtain ⟨hs,hn⟩:=(delTop_eq_iff F s t hmem).mp he
      rw [hleft] at hmem
      rcases mem_insert.mp hmem with e|e
      · exact mem_singleton.mpr e
      · exact (hn e).elim
    · intro hi
      have he:=mem_singleton.mp hi
      subst i
      have hmem:N.left∈ s.val:=hleft.symm ▸ mem_insert_self _ _
      exact mem_filter.mpr ⟨hmem,(delTop_eq_iff F s t hmem).mpr ⟨hleft,N.left_out⟩⟩
  · rw [if_neg hleft]
    by_cases hright:s.val=insert N.right t.val
    · rw [if_pos hright]
      ext i
      constructor
      · intro hi
        obtain ⟨hmem,he⟩:=mem_filter.mp hi
        obtain ⟨hs,hn⟩:=(delTop_eq_iff F s t hmem).mp he
        rw [hright] at hmem
        rcases mem_insert.mp hmem with e|e
        · exact mem_singleton.mpr e
        · exact (hn e).elim
      · intro hi
        have he:=mem_singleton.mp hi
        subst i
        have hmem:N.right∈ s.val:=hright.symm ▸ mem_insert_self _ _
        exact mem_filter.mpr ⟨hmem,(delTop_eq_iff F s t hmem).mpr ⟨hright,N.right_out⟩⟩
    · rw [if_neg hright]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hmem,he⟩:=mem_filter.mp hi
      obtain ⟨hs,hn⟩:=(delTop_eq_iff F s t hmem).mp he
      have hpres:insert i t.val∈ F.maxCones:=hs ▸ s.property
      rcases top_extra_two F t hn hpres with e|e
      · exact hleft (hs.trans (congrArg (fun a=>insert a t.val) e))
      · exact hright (hs.trans (congrArg (fun a=>insert a t.val) e))

/-- Exactly two slots in the top-face deletion fiber, and their
arbitrary weights are the two exterior ray weights. -/
theorem top_fiber_sum (F:Fan (L k) k) (t:↥(walls F)) {M:Type*} [AddCommMonoid M] (f:L k→ M) :
    (∑ s:↥F.maxCones,∑ i∈ s.val.filter (fun i=>delTop F s i=t),f i)=
      f (wallNeighbor F t).left+f (wallNeighbor F t).right := by
  let N:=wallNeighbor F t
  let sL:↥F.maxCones:=⟨insert N.left t.val,N.left_present⟩
  let sR:↥F.maxCones:=⟨insert N.right t.val,N.right_present⟩
  have hne:sL≠ sR := by
    intro he
    have hh:N.left∈ sR.val:=congrArg Subtype.val he ▸ (mem_insert_self _ _)
    rcases mem_insert.mp hh with h|h
    · exact N.distinct h
    · exact N.left_out h
  have he:∀ s:↥F.maxCones,∑ i∈ s.val.filter (fun i=>delTop F s i=t),f i=
      (if s=sL then f N.left else 0)+(if s=sR then f N.right else 0) := by
    intro s
    rw [top_fiber_filter F t s]
    change (∑ i∈(if s.val=sL.val then {N.left} else if s.val=sR.val then {N.right} else ∅),f i)=_
    have hc:(s.val=sL.val ↔ s=sL):=Subtype.ext_iff.symm
    have hd:(s.val=sR.val ↔ s=sR):=Subtype.ext_iff.symm
    simp only [hc,hd]
    by_cases h:s=sL
    · simp [h,hne]
    · by_cases hh:s=sR
      · simp [hh,Ne.symm hne]
      · simp [h,hh]
  simp_rw [he]
  rw [sum_add_distrib]
  simp [N]

end DouaiBarycentric
end

-- WallFiber.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

theorem starRay_wall_iff (F:Fan (L k) k) (rho:↥(ridges F)) (i:L k) :
    i∈ originalStarRays F rho.val↔ i∉ rho.val∧ insert i rho.val∈ walls F := by
  unfold originalStarRays
  constructor
  · intro h
    obtain ⟨hmem,hn⟩:=mem_sdiff.mp h
    obtain ⟨s,hs,hi⟩:=mem_biUnion.mp hmem
    obtain ⟨hs,hsub⟩:=mem_filter.mp hs
    have hc:=((mem_ridges F rho.val).mp rho.property).1
    refine ⟨hn,(mem_walls F _).mpr ⟨?_,s,hs,?_⟩⟩
    · rw [card_insert_of_notMem hn,hc]
    · intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact hi
      · exact hsub hr
  · rintro ⟨hn,hw⟩
    obtain ⟨hc,s,hs,hsub⟩:=(mem_walls F _).mp hw
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,fun r hr=>hsub (mem_insert_of_mem hr)⟩,
      hsub (mem_insert_self _ _)⟩,hn⟩

/-- The entire wall deletion fiber over codimension-two face is
canonically indexed by rays of its genuine quotient star. -/
theorem wall_fiber_sum (F:Fan (L k) k) (rho:↥(ridges F)) {M:Type*}
    [AddCommMonoid M] (f:Finset (L k)→ L k→ M) :
    (∑ t:↥(walls F),∑ i∈ t.val.filter (fun i=>delWall F t i=rho),f t.val i)=
      ∑ i∈ originalStarRays F rho.val,f (insert i rho.val) i := by
  let A:=F.maxCones.biUnion id
  have hsub:∀ t:↥(walls F),t.val⊆ A := by
    intro t i hi
    obtain ⟨_,s,hs,hst⟩:=(mem_walls F t.val).mp t.property
    exact mem_biUnion.mpr ⟨s,hs,hst hi⟩
  have hray:originalStarRays F rho.val⊆ A := by
    intro i hi
    obtain ⟨hn,hw⟩:=(starRay_wall_iff F rho i).mp hi
    exact hsub ⟨insert i rho.val,hw⟩ (mem_insert_self _ _)
  have he:∀ t:↥(walls F),∑ i∈ t.val.filter (fun i=>delWall F t i=rho),f t.val i=
      ∑ i∈ A,if i∈ t.val∧ delWall F t i=rho then f t.val i else 0 := by
    intro t
    rw [sum_filter]
    rw [←sum_subset (hsub t) (fun i _ hi=>by simp [hi])]
    apply sum_congr rfl
    intro i hi
    simp [hi]
  simp_rw [he]
  rw [sum_comm]
  have hsum:∀ i:L k,(∑ t:↥(walls F),if i∈ t.val∧ delWall F t i=rho then f t.val i else 0)=
      if i∈ originalStarRays F rho.val then f (insert i rho.val) i else 0 := by
    intro i
    by_cases h:i∈ originalStarRays F rho.val
    · rw [if_pos h]
      obtain ⟨hnot,hw⟩:=(starRay_wall_iff F rho i).mp h
      let t:↥(walls F):=⟨insert i rho.val,hw⟩
      have hi:i∈ t.val:=mem_insert_self _ _
      have ht:delWall F t i=rho:=(delWall_eq_iff F t rho hi).mpr ⟨rfl,hnot⟩
      rw [sum_eq_single t]
      · simp [hi,ht,t]
      · intro s _ hs
        apply if_neg
        rintro ⟨hsi,hdel⟩
        apply hs
        apply Subtype.ext
        exact ((delWall_eq_iff F s rho hsi).mp hdel).1
      · simp
    · rw [if_neg h]
      apply sum_eq_zero
      intro t _
      apply if_neg
      rintro ⟨hi,he⟩
      obtain ⟨hEq,hnot⟩:=(delWall_eq_iff F t rho hi).mp he
      exact h ((starRay_wall_iff F rho i).mpr ⟨hnot,hEq ▸ t.property⟩)
  simp_rw [hsum]
  symm
  rw [←sum_subset hray (fun i _ hi=>by simp [hi])]
  apply sum_congr rfl
  intro i hi
  simp [hi]

theorem wall_fiber_count (F:Fan (L k) k) (rho:↥(ridges F)) :
    (∑ t:↥(walls F),∑ _i∈ t.val.filter (fun i=>delWall F t i=rho),(1:ℚ))=
      ((originalStarRays F rho.val).card:ℚ) := by
  rw [wall_fiber_sum F rho (fun _ _=>(1:ℚ))]
  simp

theorem wall_fiber_coeff (F:Fan (L k) k) (rho:↥(ridges F)) :
    (∑ t:↥(walls F),∑ i∈ t.val.filter (fun i=>delWall F t i=rho),(wallCoefficient F t.val i:ℚ))=
      3*((originalStarRays F rho.val).card:ℚ)-12 := by
  rw [wall_fiber_sum F rho (fun t i=>(wallCoefficient F t i:ℚ))]
  obtain ⟨hc,hcont⟩:=(mem_ridges F rho.val).mp rho.property
  exact_mod_cast canonical_quotient_star_sum F rho.val hc hcont

end DouaiBarycentric
end

-- ActualFanJet.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical Polynomial
variable {k:Nat}

noncomputable def heightSafe (P:ReflexiveHV (Dim k)) (r:L k) : ℕ :=
  max 1 (P.height r)

theorem heightSafe_pos (P:ReflexiveHV (Dim k)) (r:L k) : heightSafe P r≠0 := by
  unfold heightSafe
  omega

theorem heightSafe_on_ray (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {s:Finset (L k)} (hs:s∈ F.maxCones)
    {r:L k} (hr:r∈ s) : heightSafe P r=P.height r := by
  have hp:=heightZ_mem_pos P F hray hs hr
  rw [←P.int_height] at hp
  have hh:0< P.height r:=by exact_mod_cast hp
  unfold heightSafe
  exact max_eq_right hh

noncomputable def wallOuterHeight (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (t:↥(walls F)) : ℚ :=
  (heightSafe P (wallNeighbor F t).left:ℚ)+(heightSafe P (wallNeighbor F t).right:ℚ)

noncomputable def starSize (F:Fan (L k) k) (r:↥(ridges F)) : ℚ :=
  ((originalStarRays F r.val).card:ℚ)

noncomputable def actualFanJet (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) : ℚ[X] :=
  Douai.fanJet (fun s:↥F.maxCones=>s.val) (fun t:↥(walls F)=>t.val)
    (fun r:↥(ridges F)=>r.val) (heightSafe P)

noncomputable def actualFanV (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) : ℚ :=
  ∑ s:↥F.maxCones,Douai.coneWeight s.val (heightSafe P)

noncomputable def actualFanG (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) : ℚ :=
  ∑ t:↥(walls F),(wallOuterHeight P F t-
    ∑ i∈ t.val,(wallCoefficient F t.val i:ℚ)*(heightSafe P i:ℚ))*
    Douai.coneWeight t.val (heightSafe P)

/-- Exact first three coefficients of the actual smooth fan jet.
All deletion fibers and rank-two correction identities come from
the original geometric fan. -/
theorem actualFanJet_coeffs (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) :
    (actualFanJet P F).coeff 0=actualFanV P F ∧
    (actualFanJet P F).coeff 1=-(k+2:ℚ)*actualFanV P F/2 ∧
    (actualFanJet P F).coeff 2=(3*(k+2:ℚ)^2-5*(k+2:ℚ))*actualFanV P F/24+actualFanG P F/12 := by
  have h:=Douai.finite_fan_jet (k+2)
    (fun s:↥F.maxCones=>s.val) (fun t:↥(walls F)=>t.val) (fun r:↥(ridges F)=>r.val)
    (delTop F) (delWall F) (heightSafe P) (wallOuterHeight P F) (starSize F)
    (fun t i=>(wallCoefficient F t.val i:ℚ))
    (heightSafe_pos P)
    (fun s=>F.card _ s.property)
    (fun t=>by rw [((mem_walls F t.val).mp t.property).1])
    (fun s i hi=>delTop_spec F s hi)
    (fun t i hi=>delWall_spec F t hi)
    (fun t=>by rw [top_fiber_sum F t (fun _=>(1:ℚ))];norm_num)
    (fun t=>top_fiber_sum F t (fun i=>(heightSafe P i:ℚ)))
    (wall_fiber_count F)
    (wall_fiber_coeff F)
  dsimp [actualFanJet,actualFanV,actualFanG]
  simpa only [Nat.cast_add,Nat.cast_ofNat,Finset.univ_eq_attach] using h

end DouaiBarycentric
end

-- FaceJetSplit.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial
open scoped BigOperators
variable {k : ℕ}

noncomputable def facesOfFan (F:Fan (L k) k) : Finset (Finset (L k)) :=
  F.maxCones.biUnion fun s=>s.powerset

theorem mem_facesOfFan (F:Fan (L k) k) (s:Finset (L k)) :
    s∈ facesOfFan F↔∃ t∈ F.maxCones,s⊆ t := by
  classical
  simp [facesOfFan]

theorem facesOfFan_top (F:Fan (L k) k) :
    (facesOfFan F).filter (fun s=>s.card=k+2)=F.maxCones := by
  classical
  ext s
  simp only [mem_filter,mem_facesOfFan]
  constructor
  · rintro ⟨⟨t,ht,hsub⟩,hc⟩
    have he:s=t:=eq_of_subset_of_card_le hsub (by rw [F.card _ ht,hc])
    exact he.symm ▸ ht
  · intro hs
    exact ⟨⟨s,hs,subset_rfl⟩,F.card s hs⟩

theorem facesOfFan_card_le (F:Fan (L k) k) {s:Finset (L k)} (hs:s∈ facesOfFan F) :
    s.card≤ k+2 := by
  obtain ⟨t,ht,hsub⟩ := (mem_facesOfFan F s).mp hs
  exact (card_le_card hsub).trans (le_of_eq (F.card t ht))

/-- Terms with face codimension at least three have zero quadratic jet;
the surviving three strata are exactly the top cones, walls and ridges. -/
theorem allFaceJet_split (F:Fan (L k) k) (b:L k→ℕ) :
    Douai.JetEq (Douai.allFaceJet (facesOfFan F) (k+2) b)
      (Douai.fanJet (fun s:↥F.maxCones=>s.val)
        (fun t:↥(walls F)=>t.val) (fun r:↥(ridges F)=>r.val) b) := by
  classical
  unfold Douai.allFaceJet Douai.fanJet
  have ht : (∑ s:↥F.maxCones,Douai.coneJet s.val b)=
      ∑ s∈ F.maxCones,Douai.coneJet s b := by
    rw [Finset.univ_eq_attach]
    exact sum_attach F.maxCones (fun s=>Douai.coneJet s b)
  have hw : (∑ s:↥(walls F),Douai.coneJet s.val b)=
      ∑ s∈ walls F,Douai.coneJet s b := by
    rw [Finset.univ_eq_attach]
    exact sum_attach (walls F) (fun s=>Douai.coneJet s b)
  have hr : (∑ s:↥(ridges F),Douai.coneJet s.val b)=
      ∑ s∈ ridges F,Douai.coneJet s b := by
    rw [Finset.univ_eq_attach]
    exact sum_attach (ridges F) (fun s=>Douai.coneJet s b)
  rw [ht,hw,hr,←facesOfFan_top,show walls F=(facesOfFan F).filter (fun s=>s.card=k+1) by rfl,
    show ridges F=(facesOfFan F).filter (fun s=>s.card=k) by rfl]
  rw [mul_sum,mul_sum,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
  apply Douai.jet_sum
  intro s hs
  have hsc := facesOfFan_card_le F hs
  intro j hj
  by_cases htop:s.card=k+2
  · simp [htop]
  · by_cases hwall:s.card=k+1
    · simp [hwall,show k+2-(k+1)=1 by omega]
    · by_cases hridge:s.card=k
      · simp [hridge,show k+2-k=2 by omega]
      · simp [htop,hwall,hridge,coeff_X_pow_mul',show ¬k+2-s.card≤ j by omega]

theorem smoothFaces_eq_facesOfFan (G:MatrixFan (Dim k))
    (hu:∀ A∈ G.cones,A.det.natAbs=1) :
    smoothFaces G=facesOfFan (smoothMatrixFanToFan G hu) := by
  classical
  ext f
  rw [mem_smoothFaces,mem_facesOfFan]
  constructor
  · rintro ⟨A,hA,hf⟩
    exact ⟨rays A,mem_image.mpr ⟨A,hA,rfl⟩,hf⟩
  · rintro ⟨t,ht,hf⟩
    obtain ⟨A,hA,rfl⟩ := mem_image.mp (show t∈ coneSets G from ht)
    exact ⟨A,hA,hf⟩

theorem heightSafe_allRays (P:ReflexiveHV (Dim k)) (G:MatrixFan (Dim k)) :
    ∀ i∈ allRays G,heightSafe P i=P.height i := by
  intro i hi
  unfold heightSafe
  exact max_eq_right (P.ray_height_pos G ⟨i,hi⟩)

theorem ehrhartNumerator_actualFanJet (P:ReflexiveHV (Dim k)) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan (Dim k))
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈ G.cones,A.det.natAbs=1) :
    Douai.JetEq ((H.map (Int.castRingHom ℚ)).comp (1-X))
      (actualFanJet P (smoothMatrixFanToFan G hu)) := by
  classical
  have h:=ehrhartNumerator_allFaceJet P hH G hG hu (heightSafe P) (heightSafe_allRays P G)
  have hc:Fintype.card (Dim k)=k+2 := by simp [Dim,DouaiStar.Coord,Fintype.card_sum]
  rw [smoothFaces_eq_facesOfFan G hu,hc] at h
  exact Douai.jet_trans h (allFaceJet_split _ _)

end DouaiBarycentric
end

-- ActualFanVolume.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical Polynomial
variable {k:Nat}
theorem heightSafe_int (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {s:Finset (L k)} (hs:s∈ F.maxCones)
    {r:L k} (hr:r∈ s) :
    ((heightSafe P r:ℕ):ℤ)=P.heightZ r := by
  rw [heightSafe_on_ray P F hray hs hr,P.int_height]

theorem wallOuterHeight_bend (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) (t:↥(walls F)) :
    wallOuterHeight P F t-∑ i∈ t.val,(wallCoefficient F t.val i:ℚ)*(heightSafe P i:ℚ)
      =(bend P F t.val (wallNeighbor F t):ℚ) := by
  let N:=wallNeighbor F t
  have hleft:=heightSafe_int P F hray N.left_present (mem_insert_self _ _)
  have hright:=heightSafe_int P F hray N.right_present (mem_insert_self _ _)
  have hwall:∀ i∈ t.val,((heightSafe P i:ℕ):ℤ)=P.heightZ i :=
    fun i hi=>heightSafe_int P F hray N.left_present (mem_insert_of_mem hi)
  unfold wallOuterHeight bend
  change (heightSafe P N.left:ℚ)+(heightSafe P N.right:ℚ)-_=
    ((P.heightZ N.left+P.heightZ N.right-∑ i∈ t.val,wallCoefficient F t.val i*P.heightZ i:ℤ):ℚ)
  push_cast
  have he:∑ i∈ t.val,(wallCoefficient F t.val i:ℚ)*(heightSafe P i:ℚ)=
      ∑ i∈ t.val,(wallCoefficient F t.val i:ℚ)*(P.heightZ i:ℚ) := by
    apply sum_congr rfl
    intro i hi
    have hq:(heightSafe P i:ℚ)=(P.heightZ i:ℚ):=by exact_mod_cast hwall i hi
    rw [hq]
  have hl:(heightSafe P N.left:ℚ)=(P.heightZ N.left:ℚ):=by exact_mod_cast hleft
  have hr:(heightSafe P N.right:ℚ)=(P.heightZ N.right:ℚ):=by exact_mod_cast hright
  rw [he,hl,hr]

end DouaiBarycentric
end

-- EhrhartMoment.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical Polynomial
variable {k:Nat}

theorem subX_coeff0 (i:ℕ) : (((1:ℚ[X])-X)^i).coeff 0=1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,mul_sub,mul_one,coeff_sub,coeff_mul_X_zero,ih,sub_zero]

theorem subX_coeff1 (i:ℕ) : (((1:ℚ[X])-X)^i).coeff 1=-(i:ℚ) := by
  induction i with
  | zero => norm_num [Polynomial.coeff_one]
  | succ i ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub,show (1:ℕ)=0+1 from rfl,coeff_mul_X,ih,subX_coeff0]
    push_cast
    ring

theorem subX_coeff2 (i:ℕ) :
    (((1:ℚ[X])-X)^i).coeff 2=(i:ℚ)*((i:ℚ)-1)/2 := by
  induction i with
  | zero => norm_num [Polynomial.coeff_one]
  | succ i ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub,show (2:ℕ)=1+1 from rfl,coeff_mul_X,ih,subX_coeff1]
    push_cast
    ring

noncomputable def Hjet (H:ℤ[X]) : ℚ[X] :=
  (H.map (Int.castRingHom ℚ)).comp (1-X)

theorem Hjet_expand (H:ℤ[X]) :
    Hjet H=∑ i∈ H.support,C ((H.coeff i:ℤ):ℚ)*(1-X)^i := by
  unfold Hjet
  let f:=Polynomial.compRingHom ((1:ℚ[X])-X)
  change f (H.map (Int.castRingHom ℚ))=_
  have he:H.map (Int.castRingHom ℚ)=(∑ i∈ H.support,C (H.coeff i)*X^i).map (Int.castRingHom ℚ) :=
    congrArg (Polynomial.map (Int.castRingHom ℚ)) H.as_sum_support_C_mul_X_pow
  rw [he,Polynomial.map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow]
  change (C ((H.coeff i:ℤ):ℚ)).comp (1-X)*((X:ℚ[X]).comp (1-X))^i=_
  rw [Polynomial.C_comp,Polynomial.X_comp]

theorem Hjet_coeffs (H:ℤ[X]) :
    (Hjet H).coeff 0=∑ i∈ H.support,(H.coeff i:ℚ) ∧
    (Hjet H).coeff 1=-(∑ i∈ H.support,(H.coeff i:ℚ)*(i:ℚ)) ∧
    (Hjet H).coeff 2=∑ i∈ H.support,(H.coeff i:ℚ)*((i:ℚ)*((i:ℚ)-1)/2) := by
  rw [Hjet_expand]
  constructor
  · rw [←Polynomial.lcoeff_apply,map_sum]
    simp [Polynomial.lcoeff_apply,subX_coeff0]
  constructor
  · rw [←Polynomial.lcoeff_apply,map_sum]
    simp only [Polynomial.lcoeff_apply,coeff_C_mul,subX_coeff1,mul_neg,sum_neg_distrib]
  · rw [←Polynomial.lcoeff_apply,map_sum]
    simp only [Polynomial.lcoeff_apply,coeff_C_mul,subX_coeff2]

noncomputable def centeredSecondMoment (H:ℤ[X]) (n:ℕ):ℚ :=
  ∑ i∈ H.support,(H.coeff i:ℚ)*((i:ℚ)-(n:ℚ)/2)^2

theorem centeredSecondMoment_of_jet (H:ℤ[X]) (n:ℕ) (V G:ℚ)
    (h0:(Hjet H).coeff 0=V)
    (h1:(Hjet H).coeff 1=-(n:ℚ)*V/2)
    (h2:(Hjet H).coeff 2=(3*(n:ℚ)^2-5*(n:ℚ))*V/24+G/12) :
    centeredSecondMoment H n=(n:ℚ)*V/12+G/6 := by
  obtain ⟨h0',h1',h2'⟩:=Hjet_coeffs H
  rw [h0'] at h0
  rw [h1'] at h1
  rw [h2'] at h2
  have hh:(∑ i∈ H.support,(H.coeff i:ℚ)*(i:ℚ))=(n:ℚ)*V/2 := by linarith
  have hV:(∑ i:↥H.support,(H.coeff i.val:ℚ))=V := (sum_attach H.support _).trans h0
  have hfirst:(∑ i:↥H.support,(H.coeff i.val:ℚ)*(i.val:ℚ))=(n:ℚ)*V/2 :=
    (sum_attach H.support _).trans hh
  have hsecond:(∑ i:↥H.support,(H.coeff i.val:ℚ)*((i.val:ℚ)*((i.val:ℚ)-1)/2))=
      (3*(n:ℚ)^2-5*(n:ℚ))*V/24+G/12 := (sum_attach H.support _).trans h2
  have he:=Douai.centered_moment (fun i:↥H.support=>(H.coeff i.val:ℚ)) (fun i=>(i.val:ℚ)) (n:ℚ) V G hV hfirst hsecond
  unfold centeredSecondMoment
  rw [←sum_attach H.support (fun i=>(H.coeff i:ℚ)*((i:ℚ)-(n:ℚ)/2)^2)]
  exact he

end DouaiBarycentric
end

-- CanonicalCells.lean
section
namespace DouaiCanonical
open Finset
abbrev Exp (m:ℕ) := Fin m→ℕ

/-- A finite graded presentation by residual objects and degree-one generators.
Translation equality is the only algebraic property used in this module. -/
structure Presentation (A:Type*) (m r:ℕ) where
  eval : Fin r→ Exp m→ A
  grade : A→ℕ
  residualGrade : Fin r→ℕ
  grade_eval : ∀ b e,grade (eval b e)=residualGrade b+∑ i,e i
  translation : ∀ b c e f, eval b e=eval c f → ∀ g,eval b (e+g)=eval c (f+g)

variable {A:Type*} {m r:ℕ}

noncomputable def key (b:Fin r) (e:Exp m) : Lex (Fin r×Lex (Exp m)) :=
  toLex (b,toLex e)

theorem key_lt_iff (b c:Fin r) (e f:Exp m) :
    key b e < key c f ↔ b< c ∨ b=c ∧ Pi.Lex (· < ·) (· < ·) e f := by
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  rfl

theorem key_injective {b c:Fin r} {e f:Exp m} (h:key b e=key c f) : b=c ∧ e=f := by
  unfold key at h
  have hh:=toLex.injective h
  exact ⟨congrArg Prod.fst hh,toLex.injective (congrArg Prod.snd hh)⟩

theorem key_lt_add {b c:Fin r} {e f:Exp m} (h:key b e< key c f) (g:Exp m) :
    key b (e+g)< key c (f+g) := by
  rw [key_lt_iff] at h ⊢
  rcases h with h|⟨hbc,i,he,hi⟩
  · exact Or.inl h
  · refine Or.inr ⟨hbc,i,?_,?_⟩
    · intro j hj
      have hj':e j=f j:=he j hj
      change e j+g j=f j+g j
      rw [hj']
    · exact Nat.add_lt_add_right hi _

def Bad (P:Presentation A m r) (b:Fin r) (e:Exp m) : Prop :=
  ∃ c f,P.eval c f=P.eval b e ∧ key c f< key b e
def Good (P:Presentation A m r) (b:Fin r) (e:Exp m) : Prop := ¬Bad P b e

theorem bad_upward (P:Presentation A m r) (b:Fin r) {e f:Exp m}
    (hef:e≤ f) (he:Bad P b e) : Bad P b f := by
  obtain ⟨c,g,hg,hkey⟩ := he
  let d:=f-e
  have hd:e+d=f := by
    ext i
    exact Nat.add_sub_of_le (hef i)
  refine ⟨c,g+d,?_,?_⟩
  · rw [←hd]
    exact P.translation c b g e hg d
  · rw [←hd]
    exact key_lt_add hkey d

theorem good_unique (P:Presentation A m r) {b c:Fin r} {e f:Exp m}
    (he:Good P b e) (hf:Good P c f) (hh:P.eval b e=P.eval c f) : b=c∧ e=f := by
  rcases lt_trichotomy (key b e) (key c f) with h|h|h
  · exact (hf ⟨b,e,hh,h⟩).elim
  · exact key_injective h
  · exact (he ⟨c,f,hh.symm,h⟩).elim

theorem eval_fiber_finite (P:Presentation A m r) (x:A) :
    {p:Fin r×Exp m | P.eval p.1 p.2=x}.Finite := by
  classical
  let q:=P.grade x
  let g:Fin r×(Fin m→ Fin (q+1))→ Fin r×Exp m := fun p=>(p.1,fun i=>(p.2 i:ℕ))
  apply (Set.finite_range g).subset
  rintro ⟨b,e⟩ he
  have h:q=P.residualGrade b+∑ i,e i := by
    rw [←P.grade_eval,he]
  have hle (i:Fin m):e i≤ q := by
    have hh:e i≤∑ j,e j:=single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)
    omega
  exact ⟨(b,fun i=>⟨e i,by have hh:=hle i;omega⟩),rfl⟩

theorem exists_good (P:Presentation A m r) (x:A)
    (hx:∃ b e,P.eval b e=x) : ∃ b e,Good P b e ∧ P.eval b e=x := by
  classical
  let S:Set (Fin r×Exp m):={p|P.eval p.1 p.2=x}
  have hs:S.Nonempty := by obtain ⟨b,e,he⟩:=hx;exact ⟨(b,e),he⟩
  obtain ⟨⟨b,e⟩,hmin⟩ := (eval_fiber_finite P x).exists_minimalFor
    (fun p:Fin r×Exp m=>key p.1 p.2) S hs
  have he:P.eval b e=x:=hmin.1
  refine ⟨b,e,?_,he⟩
  rintro ⟨c,f,hf,hkey⟩
  exact hmin.not_lt (show (c,f)∈ S from hf.trans he) hkey

def MinimalBad (P:Presentation A m r) (b:Fin r) : Set (Exp m) :=
  {e| Bad P b e ∧ ∀ f≤ e,Bad P b f→ e≤ f}

theorem minimalBad_finite (P:Presentation A m r) (b:Fin r) : (MinimalBad P b).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro e he f hf hne hef
  have hfe:=hf.2 e hef he.1
  exact hne (le_antisymm hef hfe)

theorem exists_minimalBad_le (P:Presentation A m r) (b:Fin r) (e:Exp m)
    (he:Bad P b e) : ∃ f∈ MinimalBad P b,f≤ e := by
  let S:Set (Exp m):={f|Bad P b f ∧ f≤ e}
  have hS:S.Nonempty:=⟨e,he,le_rfl⟩
  obtain ⟨f,hf,hmin⟩:= (wellFounded_lt (α:=Exp m)).has_min S hS
  refine ⟨f,⟨hf.1,?_⟩,hf.2⟩
  intro g hgf hg
  by_contra hng
  exact hmin g ⟨hg,hgf.trans hf.2⟩ (lt_of_le_not_ge hgf hng)

noncomputable def cap (P:Presentation A m r) (b:Fin r) (i:Fin m) : ℕ :=
  (minimalBad_finite P b).toFinset.sup (fun e=>e i)

def clamp (M e:Exp m) : Exp m := fun i=>min (M i) (e i)

theorem clamp_le (M e:Exp m) : clamp M e≤ e := fun _=>min_le_right _ _
theorem clamp_le_cap (M e:Exp m) : clamp M e≤ M := fun _=>min_le_left _ _

theorem clamp_bad_iff (P:Presentation A m r) (b:Fin r) (e:Exp m) :
    Bad P b (clamp (cap P b) e) ↔ Bad P b e := by
  constructor
  · exact bad_upward P b (clamp_le _ _)
  · intro he
    obtain ⟨f,hf,hfe⟩ := exists_minimalBad_le P b e he
    apply bad_upward P b _ hf.1
    intro i
    exact le_min (le_sup (f:=fun e:Exp m=>e i) (by simpa using hf)) (hfe i)

theorem clamp_good_iff (P:Presentation A m r) (b:Fin r) (e:Exp m) :
    Good P b (clamp (cap P b) e) ↔ Good P b e := not_congr (clamp_bad_iff P b e)

/-- Canonical cells: a clamped exponent vector is good and lies below
the finite cap. Coordinates reaching the cap are the free variables. -/
def Cell (P:Presentation A m r) (b:Fin r) (e:Exp m) : Prop :=
  e≤ cap P b ∧ Good P b e

noncomputable def free (P:Presentation A m r) (b:Fin r) (e:Exp m) : Finset (Fin m) :=
  univ.filter fun i=>e i=cap P b i

def extend (e:Exp m) (free:Finset (Fin m)) (g:↥free→ℕ) : Exp m :=
  fun i=>e i+if hi:i∈ free then g ⟨i,hi⟩ else 0

theorem clamp_extend (P:Presentation A m r) (b:Fin r) (e:Exp m) (hc:Cell P b e)
    (g:↥(free P b e)→ℕ) :
    clamp (cap P b) (extend e (free P b e) g)=e := by
  classical
  ext i
  unfold clamp extend
  by_cases hi:i∈ free P b e
  · have he:(e i)=cap P b i := (mem_filter.mp hi).2
    rw [dif_pos hi,he,min_eq_left (by omega)]
  · rw [dif_neg hi,add_zero,min_eq_right (hc.1 i)]

theorem extend_good (P:Presentation A m r) (b:Fin r) (e:Exp m) (hc:Cell P b e)
    (g:↥(free P b e)→ℕ) : Good P b (extend e (free P b e) g) := by
  rw [←clamp_good_iff P b]
  rw [clamp_extend P b e hc]
  exact hc.2

theorem extend_inj (e:Exp m) (F:Finset (Fin m)) : Function.Injective (extend e F) := by
  intro g h he
  funext i
  have hh:=congrFun he i.val
  simp only [extend,dif_pos i.property] at hh
  exact Nat.add_left_cancel hh

end DouaiCanonical
end

-- LatticePresentation.lean
section
namespace DouaiCanonical
open Finset
open DouaiBarycentric
variable {D:Type*} [Fintype D] [DecidableEq D]
variable {m r:ℕ}

/-- Standard graded lattice presentation by degree-one vertex vectors. -/
def latticePresentation (v:Fin m→ LV D) (res:Fin r→ LV D×ℕ) :
    Presentation (LV D×ℕ) m r where
  eval b e := ((res b).1 + ∑ i,(e i:ℤ) • v i, (res b).2 + ∑ i,e i)
  grade := Prod.snd
  residualGrade b := (res b).2
  grade_eval _ _ := rfl
  translation b c e f h g := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change ((res b).1+∑ i,(e i:ℤ) • v i)=((res c).1+∑ i,(f i:ℤ) • v i) at h1
    change ((res b).2+∑ i,e i)=((res c).2+∑ i,f i) at h2
    apply Prod.ext
    · change (res b).1+∑ i,((e i+g i:ℕ):ℤ) • v i=(res c).1+∑ i,((f i+g i:ℕ):ℤ) • v i
      simp only [Nat.cast_add,add_smul,sum_add_distrib]
      rw [←add_assoc,←add_assoc,h1]
    · change (res b).2+∑ i,(e i+g i)=(res c).2+∑ i,(f i+g i)
      simp only [sum_add_distrib]
      rw [←add_assoc,←add_assoc,h2]

theorem sum_extend_smul {M:Type*} [AddCommMonoid M] (v:Fin m→ M) (e:Exp m)
    (F:Finset (Fin m)) (g:↥F→ℕ) :
    (∑ i,extend e F g i • v i)=(∑ i,e i • v i)+∑ j:↥F,g j • v j.val := by
  classical
  simp only [extend,add_nsmul,sum_add_distrib]
  congr 1
  rw [Finset.univ_eq_attach]
  rw [sum_attach_eq_sum_dite]
  apply sum_congr rfl
  intro i _
  by_cases hi:i∈ F <;> simp [hi]

theorem sum_extend (e:Exp m) (F:Finset (Fin m)) (g:↥F→ℕ) :
    (∑ i,extend e F g i)=(∑ i,e i)+∑ j:↥F,g j := by
  simpa using (sum_extend_smul (fun _=>(1:ℕ)) e F g)

omit [Fintype D] [DecidableEq D] in theorem sum_extend_cast_smul (v:Fin m→ LV D) (e:Exp m)
    (F:Finset (Fin m)) (g:↥F→ℕ) :
    (∑ i,(extend e F g i:ℤ) • v i) =
      (∑ i,(e i:ℤ) • v i)+∑ j:↥F,(g j:ℤ) • v j.val := by
  simpa using (sum_extend_smul v e F g)

noncomputable def genAug (v:Fin m→ LV D) (i:Fin m) : (D⊕Unit)→ℤ :=
  Sum.elim (v i) (fun _=>1)

omit [DecidableEq D] in theorem cell_free_card_le (v:Fin m→ LV D) (res:Fin r→ LV D×ℕ)
    (b:Fin r) (e:Exp m) (hc:Cell (latticePresentation v res) b e) :
    (free (latticePresentation v res) b e).card≤ Fintype.card D+1 := by
  classical
  let P:=latticePresentation v res
  let F:=free P b e
  have hli : LinearIndependent ℤ (fun i:↥F=>genAug v i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro z hz i
    let p:↥F→ℕ:=fun j=>(z j).toNat
    let n:↥F→ℕ:=fun j=>(-z j).toNat
    have hcoeff (j:↥F) : ((p j:ℕ):ℤ)-(n j:ℤ)=z j := Int.toNat_sub_toNat_neg _
    have heq :
        (∑ j:↥F,(p j:ℤ) • genAug v j.val)=(∑ j:↥F,(n j:ℤ) • genAug v j.val) := by
      apply sub_eq_zero.mp
      rw [←sum_sub_distrib]
      simpa only [←sub_smul,hcoeff] using hz
    have hv :
        (∑ j:↥F,(p j:ℤ) • v j.val)=(∑ j:↥F,(n j:ℤ) • v j.val) := by
      ext d
      have hh:=congrFun heq (Sum.inl d)
      simpa only [Fintype.sum_apply,genAug,Sum.elim_inl,Pi.smul_apply] using hh
    have hn : (∑ j:↥F,p j)=∑ j:↥F,n j := by
      have hh:=congrFun heq (Sum.inr ())
      have h' : (∑ j:↥F,(p j:ℤ))=∑ j:↥F,(n j:ℤ) := by
        simpa only [Fintype.sum_apply,genAug,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,mul_one] using hh
      exact_mod_cast h'
    have hEval:P.eval b (extend e F p)=P.eval b (extend e F n) := by
      apply Prod.ext
      · change (res b).1+∑ i,(extend e F p i:ℤ) • v i =
          (res b).1+∑ i,(extend e F n i:ℤ) • v i
        rw [sum_extend_cast_smul,sum_extend_cast_smul,hv]
      · change (res b).2+∑ i,extend e F p i =
          (res b).2+∑ i,extend e F n i
        rw [sum_extend,sum_extend,hn]
    have he := (good_unique P
      (extend_good P b e hc p) (extend_good P b e hc n) hEval).2
    have hpn:=congrFun (extend_inj e F he) i
    rw [←hcoeff i,hpn,sub_self]
  have hc':Fintype.card ↥F≤ Module.finrank ℤ ((D⊕Unit)→ℤ):=hli.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_sum,Fintype.card_unit,Fintype.card_coe] at hc'
  exact hc'

end DouaiCanonical
end

-- ReflexivePresentation.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiCanonical Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Remove a vertex whenever the dilation parameter exceeds the number of
vertices; the remainder is still a lattice point in the preceding dilation. -/
theorem ReflexiveHV.subtract_vertex (P:ReflexiveHV D) (x:LV D) (n:ℕ)
    (hx:P.height x≤ n) (hn:P.vertices.card< n) :
    ∃ v∈ P.vertices,P.height (x-v)≤ n-1 := by
  classical
  have hnpos:0<(n:ℝ):=by exact_mod_cast (by omega:0< n)
  let y:RV D:=(n:ℝ)⁻¹ • castVec x
  have hy:∀ u∈ P.normals,scalar (castVec u) y≤1 := by
    intro u hu
    rw [show y=(n:ℝ)⁻¹ • castVec x from rfl,scalar_smul,←div_eq_inv_mul,←cast_dotI]
    apply (div_le_iff₀ hnpos).mpr
    simpa using (show (dotI u x:ℝ)≤(n:ℝ) by
      exact_mod_cast (P.height_le_iff x n).mp hx u hu)
  obtain ⟨c,hc,hcs⟩:=P.hv y hy
  have hsum : (∑ w∈ P.vertices,(n:ℝ)*c w)=(n:ℝ) := by
    rw [←mul_sum,hcs,mul_one]
  have hlarge : ∃ v∈ P.vertices,1≤(n:ℝ)*c v := by
    by_contra! hh
    have hb:(∑ w∈ P.vertices,(n:ℝ)*c w)≤∑ w∈ P.vertices,(1:ℝ):=
      sum_le_sum fun w hw=>(hh w hw).le
    rw [hsum,sum_const,nsmul_eq_mul,mul_one] at hb
    have hc':(P.vertices.card:ℝ)< n:=by exact_mod_cast hn
    linarith
  obtain ⟨v,hv,hvlarge⟩:=hlarge
  let d:LV D→ℝ:=fun w=>(n:ℝ)*c w-(if w=v then 1 else 0)
  have hdn:∀ w∈ P.vertices,0≤ d w := by
    intro w hw
    dsimp [d]
    split
    · rename_i hwv
      rw [hwv]
      linarith
    · simpa using mul_nonneg hnpos.le (hc.1 w hw)
  have hds:(∑ w∈ P.vertices,d w)=(n:ℝ)-1 := by
    simp only [d,sum_sub_distrib]
    rw [hsum,sum_ite_eq',if_pos hv]
  have hrep:rep P.vertices d=castVec (x-v) := by
    ext i
    unfold rep
    simp only [d,sub_mul,sum_sub_distrib]
    have h1:(∑ w∈ P.vertices,(n:ℝ)*c w*(w i:ℝ))=(n:ℝ)*(∑ w∈ P.vertices,c w*(w i:ℝ)):=by
      rw [mul_sum]
      exact sum_congr rfl fun _ _=>by ring
    have h2:(∑ w∈ P.vertices,(if w=v then (1:ℝ) else 0)*(w i:ℝ))=(v i:ℝ):=by
      simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',hv,ite_true]
    rw [h1,h2]
    have hh:=congrFun hc.2 i
    change (∑ w∈ P.vertices,c w*(w i:ℝ))=(n:ℝ)⁻¹*(x i:ℝ) at hh
    rw [hh,←mul_assoc,mul_inv_cancel₀ (ne_of_gt hnpos),one_mul]
    simp [castVec]
  refine ⟨v,hv,(P.height_le_iff _ _).mpr ?_⟩
  intro u hu
  have hdot:(dotI u (x-v):ℝ)≤(n:ℝ)-1 := by
    rw [cast_dotI,←hrep,scalar_rep]
    calc
      _≤∑ w∈ P.vertices,d w:=sum_le_sum fun w hw=>by
        simpa using mul_le_mul_of_nonneg_left (P.vertex_bound u hu w hw) (hdn w hw)
      _=(n:ℝ)-1:=hds
  have he:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub (by omega)] ; norm_num
  rw [←he] at hdot
  exact_mod_cast hdot

/-- All residual lattice points of bounded grade form a finite type. -/
def Residual (P:ReflexiveHV D) := {p:LV D×ℕ // P.height p.1≤ p.2 ∧ p.2≤ P.vertices.card}

theorem residual_finite (P:ReflexiveHV D) :
    {p:LV D×ℕ | P.height p.1≤ p.2 ∧ p.2≤ P.vertices.card}.Finite := by
  classical
  obtain ⟨G,hu,hG⟩:=P.exists_smooth_radial_refinement
  let m:=P.vertices.card
  let f:FinWeights G m × Fin (m+1)→ LV D×ℕ :=
    fun p=>(latticeRep G (fun r=>(p.1 r:ℕ)),p.2)
  apply (Set.finite_range f).subset
  rintro ⟨x,n⟩ hn
  obtain ⟨c,hc,he⟩:=allRayWeight_surj G hu x
  have hsum:weightedHeight P G c≤ m := by
    unfold weightedHeight
    rw [←P.height_latticeRep G hG hc,he]
    exact hn.1.trans hn.2
  let d:FinWeights G m:=fun r=>⟨c r,by have h:=weight_le_height P G c r;omega⟩
  exact ⟨(d,⟨n,by have hh:=hn.2;change n≤ m at hh;omega⟩),Prod.ext he rfl⟩

noncomputable instance residualFintype (P:ReflexiveHV D) : Fintype (Residual P) :=
  (residual_finite P).fintype

noncomputable def vertexEnum (P:ReflexiveHV D) : Fin P.vertices.card ≃ ↥P.vertices :=
  ((Fintype.equivFin ↥P.vertices).trans (finCongr (Fintype.card_coe P.vertices))).symm

noncomputable def residualEnum (P:ReflexiveHV D) :
    Fin (Fintype.card (Residual P)) ≃ Residual P := (Fintype.equivFin (Residual P)).symm

noncomputable def actualPresentation (P:ReflexiveHV D) :
    Presentation (LV D×ℕ) P.vertices.card (Fintype.card (Residual P)) :=
  latticePresentation (fun i=>(vertexEnum P i).val) (fun b=>(residualEnum P b).val)

omit [DecidableEq D] in theorem dotI_add_right (u x y:LV D) :
    dotI u (x+y)=dotI u x+dotI u y := by
  simp [dotI,Pi.add_apply,mul_add,sum_add_distrib]

omit [DecidableEq D] in theorem dotI_zsmul_right (u x:LV D) (a:ℤ) :
    dotI u (a • x)=a*dotI u x := by
  simp only [dotI,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun _ _=>by ring)

omit [DecidableEq D] in theorem dotI_sum_right {I:Type*} (s:Finset I) (u:LV D) (x:I→ LV D) :
    dotI u (∑ i∈ s,x i)=∑ i∈ s,dotI u (x i) := by
  simp only [dotI,Finset.sum_apply,mul_sum]
  exact sum_comm

theorem actualPresentation_valid (P:ReflexiveHV D) (b:Fin (Fintype.card (Residual P)))
    (e:Exp P.vertices.card) :
    let x:= (actualPresentation P).eval b e
    P.height x.1≤ x.2 := by
  apply (P.height_le_iff _ _).mpr
  intro u hu
  let res:Residual P:=residualEnum P b
  let v:Fin P.vertices.card→ LV D:=fun i=>(vertexEnum P i).val
  change dotI u (res.val.1+∑ i,(e i:ℤ) • v i)≤((res.val.2+∑ i,e i:ℕ):ℤ)
  have hres : dotI u res.val.1≤(res.val.2:ℤ):=
    (P.height_le_iff _ _).mp res.property.1 u hu
  have hv(i:Fin P.vertices.card):dotI u (v i)≤(1:ℤ):=by
    have hh:=P.vertex_bound u hu (v i) (vertexEnum P i).property
    rw [←cast_dotI] at hh
    exact_mod_cast hh
  rw [dotI_add_right,dotI_sum_right]
  simp_rw [dotI_zsmul_right,Nat.cast_add,Nat.cast_sum]
  apply add_le_add hres
  exact sum_le_sum fun i _=>by simpa using mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg _)

theorem actualPresentation_surj (P:ReflexiveHV D) (x:LV D) (n:ℕ)
    (hx:P.height x≤ n) :
    ∃ b e,(actualPresentation P).eval b e=(x,n) := by
  classical
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hsmall:n≤ P.vertices.card
    · let b:= (residualEnum P).symm ⟨(x,n),hx,hsmall⟩
      refine ⟨b,0,?_⟩
      have hb:(residualEnum P b).val=(x,n):=congrArg Subtype.val ((residualEnum P).apply_symm_apply _)
      simp [actualPresentation,latticePresentation,hb]
    · obtain ⟨w,hw,hrem⟩:=P.subtract_vertex x n hx (by omega)
      obtain ⟨b,e,he⟩:=ih (n-1) (by omega) (x-w) hrem
      let j:Fin P.vertices.card:=(vertexEnum P).symm ⟨w,hw⟩
      have hj:(vertexEnum P j).val=w:=congrArg Subtype.val ((vertexEnum P).apply_symm_apply _)
      let f:Exp P.vertices.card:=fun i=>if i=j then 1 else 0
      refine ⟨b,e+f,?_⟩
      have h1:=congrArg Prod.fst he
      have h2:=congrArg Prod.snd he
      change ((residualEnum P b).val.1+∑ i,(e i:ℤ) • (vertexEnum P i).val)=x-w at h1
      change ((residualEnum P b).val.2+∑ i,e i)=n-1 at h2
      apply Prod.ext
      · change ((residualEnum P b).val.1+∑ i,((e i+f i:ℕ):ℤ) • (vertexEnum P i).val)=x
        simp only [Nat.cast_add,add_smul,sum_add_distrib,←add_assoc,h1]
        have hf:(∑ i,(f i:ℤ) • (vertexEnum P i).val)=w:=by
          simp only [f]
          rw [sum_eq_single j]
          · simp [hj]
          · intro i _ hne
            simp [hne]
          · simp
        rw [hf,sub_add_cancel]
      · change ((residualEnum P b).val.2+∑ i,(e i+f i))=n
        rw [sum_add_distrib,←add_assoc,h2]
        have hf:(∑ i,f i)=1:=by simp [f]
        rw [hf]
        omega

end DouaiBarycentric
end

-- CellEnumeration.lean
section
namespace DouaiCanonical
open Finset
variable {A:Type*} {m r:ℕ}

def CellType (P:Presentation A m r) := {p:Fin r×Exp m // Cell P p.1 p.2}

theorem cell_finite (P:Presentation A m r) : {p:Fin r×Exp m|Cell P p.1 p.2}.Finite := by
  classical
  let M:=∑ b:Fin r,∑ i:Fin m,cap P b i
  let f:Fin r×(Fin m→ Fin (M+1))→ Fin r×Exp m :=
    fun p=>(p.1,fun i=>(p.2 i:ℕ))
  apply (Set.finite_range f).subset
  rintro ⟨b,e⟩ he
  have hb:(∑ i:Fin m,cap P b i)≤ M:=
    single_le_sum (f:=fun b:Fin r=>∑ i:Fin m,cap P b i) (fun _ _=>Nat.zero_le _) (mem_univ b)
  have hbe(i:Fin m):e i≤ M :=
    (he.1 i).trans ((single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)).trans hb)
  exact ⟨(b,fun i=>⟨e i,by have h:=hbe i;omega⟩),rfl⟩

noncomputable instance cellFintype (P:Presentation A m r) : Fintype (CellType P) :=
  (cell_finite P).fintype

noncomputable def CellFree (P:Presentation A m r) (c:CellType P) : Finset (Fin m) :=
  free P c.val.1 c.val.2

noncomputable def cellGrade (P:Presentation A m r) (c:CellType P) : ℕ :=
  P.residualGrade c.val.1+∑ i,c.val.2 i

abbrev Assignment (P:Presentation A m r) (N:ℕ) :=
  Σ c:CellType P, ↥(CellFree P c)→ Fin (N+1)

noncomputable def assignEval (P:Presentation A m r) {N:ℕ} (a:Assignment P N) : A :=
  P.eval a.1.val.1 (extend a.1.val.2 (CellFree P a.1) (fun i=>(a.2 i:ℕ)))

theorem assign_grade (P:Presentation A m r) {N:ℕ} (a:Assignment P N) :
    P.grade (assignEval P a)=cellGrade P a.1+∑ i,(a.2 i:ℕ) := by
  unfold assignEval cellGrade
  rw [P.grade_eval,sum_extend,add_assoc]

theorem assign_injective (P:Presentation A m r) (N:ℕ) :
    Function.Injective (assignEval P (N:=N)) := by
  classical
  rintro ⟨⟨⟨b,e⟩,hc⟩,g⟩ ⟨⟨⟨b',e'⟩,hc'⟩,g'⟩ h
  have hg:=extend_good P b e hc (fun i=>(g i:ℕ))
  have hg':=extend_good P b' e' hc' (fun i=>(g' i:ℕ))
  have hval : P.eval b (extend e (free P b e) (fun i=>(g i:ℕ))) =
      P.eval b' (extend e' (free P b' e') (fun i=>(g' i:ℕ))) := h
  obtain ⟨hb,hex⟩:=good_unique P hg hg' hval
  subst b'
  have he:e=e' := by
    have hcl:=congrArg (clamp (cap P b)) hex
    rw [clamp_extend P b e hc,clamp_extend P b e' hc'] at hcl
    exact hcl
  subst e'
  have hgg : (fun i=>(g i:ℕ))=(fun i=>(g' i:ℕ)) := extend_inj e (free P b e) hex
  have hh:g=g' := by
    funext i
    apply Fin.ext
    exact congrFun hgg i
  subst g'
  rfl

theorem assign_surjective_of_le (P:Presentation A m r) (N:ℕ) (x:A)
    (hx:∃ b e,P.eval b e=x) (hgrade:P.grade x≤ N) :
    ∃ a:Assignment P N,assignEval P a=x := by
  classical
  obtain ⟨b,e,hgood,he⟩:=exists_good P x hx
  let f:=clamp (cap P b) e
  have hf:Cell P b f := ⟨clamp_le_cap _ _,(clamp_good_iff P b e).mpr hgood⟩
  let c:CellType P:=⟨(b,f),hf⟩
  have hbound(i:Fin m):e i≤ N := by
    have hh:e i≤∑ j,e j:=single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)
    rw [←he,P.grade_eval] at hgrade
    omega
  let g:↥(CellFree P c)→ Fin (N+1) :=fun i=>⟨e i.val-f i.val,by
    have h:=hbound i.val;omega⟩
  have hext:extend f (free P b f) (fun i=>(g i:ℕ))=e := by
    ext i
    unfold extend
    by_cases hi:i∈ free P b f
    · rw [dif_pos hi]
      have hh:f i≤ e i:=clamp_le _ _ i
      change f i+(e i-f i)=e i
      omega
    · rw [dif_neg hi,add_zero]
      have hh:f i≠ cap P b i:=by
        intro h
        exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      dsimp [f,clamp] at hh ⊢
      by_cases he:cap P b i≤ e i
      · rw [min_eq_left he] at hh
        exact (hh rfl).elim
      · exact min_eq_right (by omega)
  refine ⟨⟨c,g⟩,?_⟩
  change P.eval b (extend f (free P b f) (fun i=>(g i:ℕ)))=x
  rw [hext,he]

end DouaiCanonical
end

-- EhrhartExistence.lean
section
namespace DouaiCanonical
open Finset Polynomial
variable {A:Type*} {m r:ℕ}

noncomputable def geom (N:ℕ) : ℤ[X] := ∑ i∈ range (N+1),X^i

theorem geom_pow_assign (F:Finset (Fin m)) (N:ℕ) :
    (geom N)^F.card = ∑ g:↥F→ Fin (N+1),(X:ℤ[X])^(∑ i,(g i:ℕ)) := by
  classical
  calc
    _ = ∏ i:↥F,∑ j:Fin (N+1),(X:ℤ[X])^(j:ℕ) := by
      rw [prod_const,card_univ,Fintype.card_coe,Fin.sum_univ_eq_sum_range]
      rfl
    _ = _ := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun g _=> (prod_pow_eq_pow_sum univ (fun i=>(g i:ℕ)) X)

noncomputable def cellTrunc (P:Presentation A m r) (N:ℕ) : ℤ[X] :=
  ∑ c:CellType P,X^(cellGrade P c)*(geom N)^(CellFree P c).card

theorem cellTrunc_expand (P:Presentation A m r) (N:ℕ) :
    cellTrunc P N = ∑ a:Assignment P N,(X:ℤ[X])^(P.grade (assignEval P a)) := by
  classical
  unfold cellTrunc
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  rw [geom_pow_assign,mul_sum]
  apply sum_congr rfl
  intro g _
  rw [←pow_add]
  congr 1
  exact (assign_grade P ⟨c,g⟩).symm

theorem cellTrunc_coeff (P:Presentation A m r) (N j:ℕ) :
    (cellTrunc P N).coeff j =
      (Nat.card {a:Assignment P N // P.grade (assignEval P a)=j}:ℤ) := by
  classical
  rw [cellTrunc_expand,finsetSum_coeff]
  simp_rw [coeff_X_pow,eq_comm (a:=j)]
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

noncomputable def cellNumerator (P:Presentation A m r) (d:ℕ) : ℤ[X] :=
  ∑ c:CellType P,X^(cellGrade P c)*(1-X)^(d-(CellFree P c).card)

theorem cellNumerator_clear (P:Presentation A m r) (d N:ℕ)
    (hd:∀ c:CellType P,(CellFree P c).card≤ d) :
    (X:ℤ[X])^(N+1) ∣ (1-X)^d*cellTrunc P N-cellNumerator P d := by
  classical
  unfold cellTrunc cellNumerator
  rw [mul_sum]
  apply DouaiBarycentric.poly_congr_sum
  intro c _
  let u:ℕ:=(CellFree P c).card
  let v:ℕ:=cellGrade P c
  have hdu:u≤ d:=hd c
  have hgeom:(1-X:ℤ[X])*geom N=1-X^(N+1):=by
    unfold geom
    rw [mul_comm,geom_sum_mul_neg]
  have hfact :
      (1-X:ℤ[X])^d*(X^v*(geom N)^u) - X^v*(1-X)^(d-u) =
      (X^v*(1-X)^(d-u))*((1-X^(N+1))^u-1) := by
    conv_lhs =>
      lhs
      rw [←Nat.sub_add_cancel hdu,pow_add]
    rw [show ((1-X:ℤ[X])^(d-u)*(1-X)^u)*(X^v*(geom N)^u)
        = (X^v*(1-X)^(d-u))*((1-X)^u*(geom N)^u) by ring,
      ←mul_pow,hgeom]
    ring
  rw [hfact]
  have hh := sub_dvd_pow_sub_pow (1-(X:ℤ[X])^(N+1)) 1 u
  rw [show (1-(X:ℤ[X])^(N+1))-1=-(X^(N+1)) by ring,one_pow] at hh
  obtain ⟨p,hp⟩:=hh
  refine ⟨ -(X^v*(1-X)^(d-u)*p),?_⟩
  rw [hp]
  ring

end DouaiCanonical

namespace DouaiBarycentric
open DouaiCanonical Finset Polynomial
open DouaiStellar DouaiStar
variable {D:Type*} [Fintype D] [DecidableEq D]

theorem canonical_count (P:ReflexiveHV D) (N j:ℕ) (hj:j≤ N) :
    (cellTrunc (actualPresentation P) N).coeff j=(P.dilateCount j:ℤ) := by
  classical
  let C:=actualPresentation P
  rw [cellTrunc_coeff]
  let S:Type _ := {a:Assignment C N//C.grade (assignEval C a)=j}
  let T:Type _ := {x:LV D//P.height x≤ j}
  let f:S→ T := fun a=>⟨(assignEval C a.val).1,by
    have hh:=actualPresentation_valid P a.val.1.val.1
      (extend a.val.1.val.2 (CellFree C a.val.1) (fun i=>(a.val.2 i:ℕ)))
    change P.height (assignEval C a.val).1≤(assignEval C a.val).2 at hh
    have he:(assignEval C a.val).2=j:=a.property
    exact hh.trans_eq he⟩
  have hf:Function.Bijective f:=by
    constructor
    · intro a b h
      apply Subtype.ext
      apply assign_injective C N
      apply Prod.ext
      · exact congrArg Subtype.val h
      · exact a.property.trans b.property.symm
    · intro x
      have hx:∃ b e,C.eval b e=(x.val,j):=
        actualPresentation_surj P x.val j x.property
      have hh:C.grade (x.val,j)≤ N:=hj
      obtain ⟨a,ha⟩:=assign_surjective_of_le C N (x.val,j) hx hh
      have hgrade:C.grade (assignEval C a)=j:=congrArg C.grade ha
      exact ⟨⟨a,hgrade⟩,Subtype.ext (congrArg Prod.fst ha)⟩
  have hcard:Nat.card S=Nat.card T:=Nat.card_congr (Equiv.ofBijective f hf)
  exact_mod_cast hcard

/-- Actual existence of the Ehrhart numerator in ℤ[X] follows from the
finite degree-one canonical cells, each of whose free generators is an
integer-linearly independent subset of augmented lattice vertices. -/
theorem ReflexiveHV.exists_ehrhartNumerator (P:ReflexiveHV D) :
    ∃ H:ℤ[X], IsEhrhartNumerator P H := by
  classical
  let C:=actualPresentation P
  let d:=Fintype.card D+1
  refine ⟨cellNumerator C d,?_⟩
  intro k
  have hfree:∀ c:CellType C,(CellFree C c).card≤ d := by
    intro c
    exact cell_free_card_le (fun i=>(vertexEnum P i).val)
      (fun b=>(residualEnum P b).val) c.val.1 c.val.2 c.property
  have hcoeff:(cellNumerator C d).coeff k =
      ((1-X)^d*cellTrunc C k).coeff k:=
    (coeff_eq_of_Xpow_dvd_sub k k le_rfl (cellNumerator_clear C d k hfree)).symm
  rw [hcoeff]
  apply same_coeff_mul_left
  intro j hj
  rw [canonical_count P k j hj,dilatePoly_coeff P k j hj]

end DouaiBarycentric
end

-- WeightedVarianceIdentity.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical Polynomial
variable {k:Nat}
noncomputable def hMass (H:ℤ[X]) : ℚ :=
  ∑ i∈ H.support,(H.coeff i:ℚ)

end DouaiBarycentric
end

-- EhrhartDegree.lean
section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

theorem rayDen_coeff_top (P:ReflexiveHV D) (G:MatrixFan D) (r:↥(allRays G)) :
    (rayDen P G r).coeff (P.height r.val) = -1 := by
  have hp:=P.ray_height_pos G r
  unfold rayDen
  simp [coeff_one,hp.ne']

theorem rayDen_degree (P:ReflexiveHV D) (G:MatrixFan D) (r:↥(allRays G)) :
    (rayDen P G r).natDegree = P.height r.val := by
  apply le_antisymm
  · unfold rayDen
    exact (natDegree_sub_le _ _).trans (by simp)
  · apply le_natDegree_of_ne_zero
    rw [rayDen_coeff_top]
    norm_num

theorem rayDen_nonzero (P:ReflexiveHV D) (G:MatrixFan D) (r:↥(allRays G)) :
    rayDen P G r≠0 := by
  intro h
  have hh:=rayDen_coeff_top P G r
  rw [h,coeff_zero] at hh
  norm_num at hh

theorem fanDen_degree (P:ReflexiveHV D) (G:MatrixFan D) :
    (fanDen P G).natDegree = ∑ r:↥(allRays G),P.height r.val := by
  unfold fanDen
  rw [natDegree_prod _ _ (fun r _=>rayDen_nonzero P G r)]
  simp_rw [rayDen_degree]

theorem fanDen_nonzero (P:ReflexiveHV D) (G:MatrixFan D) :
    fanDen P G≠0 := by
  unfold fanDen
  exact Finset.prod_ne_zero_iff.mpr (fun r _=>rayDen_nonzero P G r)

theorem fanNum_degree (P:ReflexiveHV D) (G:MatrixFan D) :
    (fanNum P G).natDegree ≤ (fanDen P G).natDegree := by
  unfold fanNum
  rw [fanDen_degree]
  apply natDegree_sum_le_of_forall_le
  intro f _
  refine (natDegree_prod_le _ _).trans ?_
  apply sum_le_sum
  intro r _
  unfold rayNum
  split <;> simp [rayDen_degree]

/-- The count-defined polynomial is genuinely the degree-at-most-d
Ehrhart h-star vector, not a longer artificial coefficient sequence. -/
theorem ehrhartNumerator_degree (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) : H.natDegree≤ Fintype.card D := by
  obtain ⟨G,hu,hG,heq⟩:=ehrhartNumerator_exists_fan_formula P hH
  by_cases he:H=0
  · simp [he]
  have hh:=congrArg Polynomial.natDegree heq
  rw [natDegree_mul (fanDen_nonzero P G) he] at hh
  have hs:(1-X:ℤ[X]).natDegree=1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp
  have ht:((1-X:ℤ[X])^(Fintype.card D)).natDegree=Fintype.card D := by
    rw [natDegree_pow,hs,mul_one]
  have hm:=natDegree_mul_le (p:=((1-X:ℤ[X])^(Fintype.card D))) (q:=fanNum P G)
  rw [←hh,ht] at hm
  have hn:=fanNum_degree P G
  omega

theorem ehrhartNumerator_support (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) : H.support⊆ range (Fintype.card D+1) := by
  intro i hi
  rw [mem_range]
  have hd:=ehrhartNumerator_degree P hH
  have hh:=le_natDegree_of_mem_supp i hi
  omega

theorem ehrhartNumerator_firstMoment {k:ℕ} (P:ReflexiveHV (Dim k))
    {H:ℤ[X]} (hH:IsEhrhartNumerator P H) :
    (∑ i∈ H.support,(H.coeff i:ℚ)*(i:ℚ))=(k+2:ℚ)*hMass H/2 := by
  obtain ⟨G,hunit,hG⟩:=P.exists_smooth_radial_refinement
  let F:=smoothMatrixFanToFan G hunit
  have hjet:=ehrhartNumerator_actualFanJet P hH G hG hunit
  have hcoef:=actualFanJet_coeffs P F
  have h0:(Hjet H).coeff 0=actualFanV P F := (hjet 0 (by omega)).trans hcoef.1
  have h1:(Hjet H).coeff 1=-(k+2:ℚ)*actualFanV P F/2 :=
    (hjet 1 (by omega)).trans hcoef.2.1
  have hm:hMass H=actualFanV P F := (Hjet_coeffs H).1.symm.trans h0
  rw [(Hjet_coeffs H).2.1,←hm] at h1
  linarith

theorem hMass_eq_range (P:ReflexiveHV D) {H:ℤ[X]} (hH:IsEhrhartNumerator P H) :
    hMass H=∑ i∈ range (Fintype.card D+1),(H.coeff i:ℚ) := by
  unfold hMass
  apply sum_subset (ehrhartNumerator_support P hH)
  intro i _ h
  rw [notMem_support_iff.mp h]
  norm_num

theorem centeredMoment_eq_range (P:ReflexiveHV D) {H:ℤ[X]} (hH:IsEhrhartNumerator P H) :
    centeredSecondMoment H (Fintype.card D)=
    ∑ i∈ range (Fintype.card D+1),(H.coeff i:ℚ)*((i:ℚ)-(Fintype.card D:ℚ)/2)^2 := by
  unfold centeredSecondMoment
  apply sum_subset (ehrhartNumerator_support P hH)
  intro i _ h
  rw [notMem_support_iff.mp h]
  simp

end DouaiBarycentric
end

-- DouaiAllDimensions.lean
section
open Set Finset Filter DouaiStellar DouaiStar DouaiBarycentric Polynomial
open scoped Topology
namespace DouaiSharp
noncomputable def ehrhartStar {D:Type*} [Fintype D] [DecidableEq D] (P:ReflexiveHV D):ℤ[X]:=
  Classical.choose P.exists_ehrhartNumerator
theorem ehrhartStar_spec {D:Type*} [Fintype D] [DecidableEq D] (P:ReflexiveHV D):
    IsEhrhartNumerator P (ehrhartStar P):=Classical.choose_spec P.exists_ehrhartNumerator
noncomputable def varianceExcess {D:Type*} [Fintype D] [DecidableEq D] (P:ReflexiveHV D):ℝ:=
  (centeredSecondMoment (ehrhartStar P) (Fintype.card D):ℝ)/(hMass (ehrhartStar P):ℝ)-(Fintype.card D:ℝ)/12
noncomputable def coordTrans {D E:Type*} (e:D≃E) {R:Type*} (x:D→ R):E→ R:=fun j=>x (e.symm j)
theorem coordTrans_injective {D E R:Type*} (e:D≃E):Function.Injective (@coordTrans D E e R):=by
  intro x y he;ext i;have h:=congrFun he (e i);simpa [coordTrans] using h
theorem coordTrans_scalar {D E:Type*} [Fintype D] [Fintype E] (e:D≃E) (u x:RV D):
    scalar (coordTrans e u) (coordTrans e x)=scalar u x:=by
  exact e.symm.sum_comp (fun i=>u i*x i)
theorem coordTrans_dot {D E:Type*} [Fintype D] [Fintype E] (e:D≃E) (u x:LV D):
    dotI (coordTrans e u) (coordTrans e x)=dotI u x:=e.symm.sum_comp (fun i=>u i*x i)
noncomputable def transportPoly {D E:Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e:D≃E) (P:ReflexiveHV D):ReflexiveHV E where
  vertices:=P.vertices.image (coordTrans e)
  normals:=P.normals.image (coordTrans e)
  normals_nonempty:=P.normals_nonempty.image _
  vertex_bound:=by
    rintro u hu v hv
    obtain ⟨a,ma,rfl⟩:=mem_image.mp hu
    obtain ⟨b,mb,rfl⟩:=mem_image.mp hv
    change scalar (coordTrans e (castVec a)) (coordTrans e (castVec b))≤1;rw [coordTrans_scalar];exact P.vertex_bound _ ma _ mb
  hv:=by
    intro x hx
    let x':=coordTrans e.symm x
    have ex:coordTrans e x'=x:=by ext i;simp [x',coordTrans]
    have hb:∀u∈ P.normals,scalar (castVec u) x'≤1:=by
      intro u hu;rw [←coordTrans_scalar e,ex];exact hx _ (mem_image.mpr ⟨u,hu,rfl⟩)
    obtain ⟨c,hc,one⟩:=P.hv x' hb
    let b:=fun v:LV E=>c (coordTrans e.symm v)
    have red:∀v:LV D,b (coordTrans e v)=c v:=by intro v;unfold b;congr 1;ext;simp [coordTrans]
    refine ⟨b,⟨?_,?_⟩,?_⟩
    · intro v hv;obtain ⟨w,hw,rfl⟩:=mem_image.mp hv;rw [red];exact hc.1 w hw
    · ext j;change (∑v∈ P.vertices.image (coordTrans e),b v*(v j:ℝ))=x j
      rw [sum_image (fun _ _ _ _ eq=>coordTrans_injective e eq)];simp only [red,coordTrans]
      have h:=congrFun hc.2 (e.symm j);change (∑v∈ P.vertices,c v*(v (e.symm j):ℝ))=x (e (e.symm j)) at h;simpa using h
    · rw [sum_image (fun _ _ _ _ eq=>coordTrans_injective e eq)];simp only [red,one]
theorem transport_count {D E:Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e:D≃E) (P:ReflexiveHV D) (k:ℕ):(transportPoly e P).dilateCount k=P.dilateCount k:=by
  classical
  have H:∀x:LV D,P.height x≤ k ↔ (transportPoly e P).height (coordTrans e x)≤ k:=by
    intro x;rw [P.height_le_iff,(transportPoly e P).height_le_iff];constructor
    · intro hc v hv;obtain ⟨w,hw,rfl⟩:=mem_image.mp hv;rw [coordTrans_dot];exact hc w hw
    · intro hc v hv;rw [←coordTrans_dot e];exact hc _ (mem_image.mpr ⟨v,hv,rfl⟩)
  let f:{x:LV D//P.height x≤ k}→{x:LV E//(transportPoly e P).height x≤ k}:=fun x=>⟨coordTrans e x.1,(H x.1).mp x.2⟩
  have inj:Function.Injective f:=fun x y eq=>Subtype.ext (coordTrans_injective e (congrArg Subtype.val eq))
  have sur:Function.Surjective f:=by
    rintro ⟨v,hv⟩;let w:=coordTrans e.symm v
    have ew:coordTrans e w=v:=by ext;simp [coordTrans,w]
    exact ⟨⟨w,(H w).mpr (ew ▸ hv)⟩,Subtype.ext ew⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm
theorem transport_star {D E:Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e:D≃E) (P:ReflexiveHV D):ehrhartStar (transportPoly e P)=ehrhartStar P:=by
  apply ehrhartNumerator_unique (transportPoly e P) (ehrhartStar_spec _)
  intro k;rw [ehrhartStar_spec P k,Fintype.card_congr e];unfold dilatePoly
  simp_rw [transport_count e P]
theorem transport_excess {D E:Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (e:D≃E) (P:ReflexiveHV D):varianceExcess (transportPoly e P)=varianceExcess P:=by
  unfold varianceExcess;rw [transport_star,Fintype.card_congr e]
end DouaiSharp
end


-- 将原证明中对格点和极体的论证直接用于 Fin k 坐标。
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical Polynomial
open scoped Pointwise
variable {k : ℕ}
theorem scalar_add {D:Type*} [Fintype D] (a x y:RV D) :
    scalar a (x+y)=scalar a x+scalar a y := by
  unfold scalar
  simp [mul_add,sum_add_distrib]

def scalarMap {D:Type*} [Fintype D] (u:RV D) : RV D→ₗ[ℝ] ℝ where
  toFun x:=scalar u x
  map_add' x y:=scalar_add u x y
  map_smul' a x:=scalar_smul u x a

def polyBody (P:ReflexiveHV (Fin k)) : Set (RV (Fin k)) :=
  {x|∀ v∈ P.normals,scalar (castVec v) x≤1}
theorem height_zero_iff (P:ReflexiveHV (Fin k)) (x:LV (Fin k)) : P.height x=0↔ x=0 := by
  constructor
  · intro h
    by_contra hn
    have hp:=P.heightZ_pos hn
    rw [←P.int_height,h] at hp
    norm_num at hp
  · intro h
    subst x
    unfold ReflexiveHV.height
    rw [P.heightZ_zero]
    norm_num

theorem origin_mem_polyBody (P:ReflexiveHV (Fin k)) : (0:RV (Fin k))∈ polyBody P := by
  intro u _
  simp [scalar]

/-- The ordinary k-dilate lattice point count is exactly the
height-defined count, including the k=0 convention. -/
theorem height_le_iff_actual_dilate (P:ReflexiveHV (Fin k)) (x:LV (Fin k)) (m:ℕ) :
    P.height x≤ m↔ castVec x∈(m:ℝ) • polyBody P := by
  by_cases hm:m=0
  · subst m
    rw [Nat.le_zero, height_zero_iff]
    constructor
    · intro h
      subst x
      exact ⟨0,origin_mem_polyBody P,by ext i;simp [castVec]⟩
    · rintro ⟨y,hy,h⟩
      have he:castVec x=0 := by rw [←h];norm_num
      ext i
      have hh:=congrFun he i
      change (x i:ℝ)=0 at hh
      change x i=0
      exact_mod_cast hh
  · have hp:0<(m:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [P.height_le_iff]
    constructor
    · intro h
      let y:RV (Fin k):=(m:ℝ)⁻¹ • castVec x
      refine ⟨y,?_,?_⟩
      · intro u hu
        unfold y
        rw [scalar_smul,←cast_dotI,←div_eq_inv_mul]
        exact (div_le_iff₀ hp).mpr (by simpa using (show (dotI u x:ℝ)≤(m:ℝ) from by exact_mod_cast h u hu))
      · simp [y,smul_smul,mul_inv_cancel₀ hp.ne']
    · rintro ⟨y,hy,h⟩ u hu
      have hu' := hy u hu
      have hh:scalar (castVec u) (castVec x)≤(m:ℝ) := by
        rw [←h,scalar_smul]
        simpa using mul_le_mul_of_nonneg_left hu' hp.le
      rw [←cast_dotI] at hh
      exact_mod_cast hh

theorem dilateCount_actual (P:ReflexiveHV (Fin k)) (m:ℕ) :
    P.dilateCount m=Nat.card {x:LV (Fin k)//castVec x∈(m:ℝ) • polyBody P} := by
  unfold ReflexiveHV.dilateCount
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x=>height_le_iff_actual_dilate P x m))

theorem castVec_inj : Function.Injective (castVec (D:=Fin k)) := by
  intro x y h
  ext i
  have he:=congrFun h i
  change (x i:ℝ)=(y i:ℝ) at he
  exact_mod_cast he

/-- The finite H/V specification denotes exactly the conventional
real convex hull of its finite integer vertices. -/
theorem polyBody_convexHull (P:ReflexiveHV (Fin k)) :
    polyBody P=convexHull ℝ ((P.vertices.image castVec:Set (RV (Fin k)))) := by
  ext x
  rw [Finset.mem_convexHull']
  constructor
  · intro hx
    obtain ⟨c,hc,hs⟩:=P.hv x hx
    let d:RV (Fin k)→ℝ:=fun y=>if h:∃ v:LV (Fin k),castVec v=y then c (Classical.choose h) else 0
    have hd:∀ v:LV (Fin k),d (castVec v)=c v := by
      intro v
      unfold d
      have h:∃ w:LV (Fin k),castVec w=castVec v:=⟨v,rfl⟩
      rw [dif_pos h]
      exact congrArg c (castVec_inj (Classical.choose_spec h))
    refine ⟨d,?_,?_,?_⟩
    · intro y hy
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
      rw [hd]
      exact hc.1 v hv
    · rw [sum_image (fun _ _ _ _ he=>castVec_inj he)]
      simp_rw [hd]
      exact hs
    · rw [sum_image (fun _ _ _ _ he=>castVec_inj he)]
      simp_rw [hd]
      ext i
      rw [Finset.sum_apply]
      exact congrFun hc.2 i
  · rintro ⟨d,hd,hsum,he⟩ u hu
    let c:LV (Fin k)→ℝ:=fun v=>d (castVec v)
    have hcn:∀ v∈ P.vertices,0≤ c v := fun v hv=>hd _ (mem_image.mpr ⟨v,hv,rfl⟩)
    have hcs:∑ v∈ P.vertices,c v=1 := by
      rw [sum_image (fun _ _ _ _ he=>castVec_inj he)] at hsum
      exact hsum
    have hc:rep P.vertices c=x := by
      rw [sum_image (fun _ _ _ _ he=>castVec_inj he)] at he
      ext i
      have hh:=congrFun he i
      rw [Finset.sum_apply] at hh
      exact hh
    rw [←hc,scalar_rep,←hcs]
    apply sum_le_sum
    intro v hv
    simpa using mul_le_mul_of_nonneg_left (P.vertex_bound u hu v hv) (hcn v hv)

theorem scalar_comm (x y:RV (Fin k)) : scalar x y=scalar y x := by
  unfold scalar
  exact sum_congr rfl (fun i _=>mul_comm _ _)

theorem scalar_left_add (x y z:RV (Fin k)) : scalar (x+y) z=scalar x z+scalar y z := by
  unfold scalar
  simp [add_mul,sum_add_distrib]

theorem scalar_left_smul (a:ℝ) (x y:RV (Fin k)) : scalar (a • x) y=a*scalar x y := by
  rw [scalar_comm,scalar_smul,scalar_comm y x]

/-- Conversely, every conventional reflexive polytope specified by its
finite primal and polar integral hulls admits the H/V data used in the
variance theorem. No half-space representation is presumed. -/
noncomputable def conventionalReflexive (V A:Finset (LV (Fin k)))
    (h0:(0:RV (Fin k))∈ interior (convexHull ℝ (V.image castVec:Set (RV (Fin k)))))
    (hpolar:{y:RV (Fin k)|∀ x∈ convexHull ℝ (V.image castVec:Set (RV (Fin k))),scalar y x≤1}=
        convexHull ℝ (A.image castVec:Set (RV (Fin k)))) : ReflexiveHV (Fin k) where
  vertices:=V
  normals:=A
  normals_nonempty:=by
    by_contra! hn
    have hz:(0:RV (Fin k))∈{y:RV (Fin k)|∀ x∈ convexHull ℝ (V.image castVec:Set (RV (Fin k))),scalar y x≤1}:=by
      intro x _
      simp [scalar]
    rw [hpolar,hn] at hz
    simp at hz
  vertex_bound:=by
    intro u hu v hv
    have hh:castVec u∈ convexHull ℝ (A.image castVec:Set (RV (Fin k))) :=
      subset_convexHull ℝ _ (mem_image.mpr ⟨u,hu,rfl⟩)
    rw [←hpolar] at hh
    exact hh (castVec v) (subset_convexHull ℝ _ (mem_image.mpr ⟨v,hv,rfl⟩))
  hv:=by
    intro x hx
    let K:=convexHull ℝ (V.image castVec:Set (RV (Fin k)))
    have hc:IsCompact K:=(V.image castVec).finite_toSet.isCompact_convexHull ℝ
    have hmem:x∈ K := by
      by_contra hn
      obtain ⟨f,t,hf,ht⟩:=geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc.isClosed hn
      have htpos:0< t:=by simpa using hf 0 (interior_subset h0)
      let y:RV (Fin k):=fun i=>f (Pi.single i 1)
      have he:∀ z:RV (Fin k),f z=scalar y z := by
        have hh:f.toLinearMap=scalarMap y := by
          apply (Pi.basisFun ℝ (Fin k)).ext
          intro i
          rw [Pi.basisFun_apply]
          change f (Pi.single i 1)=∑ j,y j*(Pi.single i (1:ℝ):RV (Fin k)) j
          rw [Finset.sum_eq_single i]
          · simp [y]
          · intro j _ hji
            rw [Pi.single_eq_of_ne hji]
            simp
          · simp
        intro z
        exact congrArg (fun g:RV (Fin k)→ₗ[ℝ] ℝ=>g z) hh
      have hy:t⁻¹ • y∈{y:RV (Fin k)|∀ x∈ K,scalar y x≤1}:=by
        intro z hz
        rw [scalar_left_smul,←div_eq_inv_mul,←he]
        exact (div_le_iff₀ htpos).mpr (by simpa using (hf z hz).le)
      have hy':t⁻¹ • y∈ convexHull ℝ (A.image castVec:Set (RV (Fin k))) := by
        rw [←hpolar]
        exact hy
      obtain ⟨d,hd,hs,hr⟩:=Finset.mem_convexHull'.mp hy'
      have hrep:scalar (t⁻¹ • y) x≤1 := by
        rw [←hr]
        have he':scalar (∑ a∈ A.image castVec,d a • a) x=
              ∑ a∈ A.image castVec,d a*scalar a x := by
          rw [scalar_comm]
          change scalarMap x _=_
          rw [map_sum]
          apply sum_congr rfl
          intro a _
          change scalar x (d a • a)=_
          rw [scalar_smul,scalar_comm x a]
        rw [he',←hs]
        apply sum_le_sum
        intro a ha
        obtain ⟨u,hu,rfl⟩:=mem_image.mp ha
        simpa using mul_le_mul_of_nonneg_left (hx u hu) (hd _ ha)
      rw [scalar_left_smul,←div_eq_inv_mul,←he] at hrep
      have hh:f x≤ t := by simpa using (div_le_iff₀ htpos).mp hrep
      exact (not_lt_of_ge hh) ht
    obtain ⟨d,hd,hs,hr⟩:=Finset.mem_convexHull'.mp hmem
    let c:LV (Fin k)→ℝ:=fun v=>d (castVec v)
    have hcn:∀ v∈ V,0≤ c v := fun v hv=>hd _ (mem_image.mpr ⟨v,hv,rfl⟩)
    have hcs:∑ v∈ V,c v=1 := by
      rw [sum_image (fun _ _ _ _ he=>castVec_inj he)] at hs
      exact hs
    have he:rep V c=x := by
      rw [sum_image (fun _ _ _ _ he=>castVec_inj he)] at hr
      ext i
      have hh:=congrFun hr i
      rw [Finset.sum_apply] at hh
      exact hh
    exact ⟨c,⟨hcn,he⟩,hcs⟩


end DouaiBarycentric

namespace Hertling
open DouaiBarycentric DouaiStellar DouaiStar DouaiSharp Finset Polynomial
open OMA.S_hertling_variance_lower_bound_conjecture
open scoped Pointwise

/-- 每个锥的权都是严格正的。 -/
theorem weight_pos {k : ℕ} (P : ReflexiveHV (Dim k)) (s : Finset (L k)) :
    0 < Douai.coneWeight s (heightSafe P) := by
  apply Finset.prod_pos
  intro r _
  exact inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (heightSafe_pos P r))

/-- 支撑函数的凸性保证所有墙的贡献非负。 -/
theorem fan_bound {k : ℕ} (P : ReflexiveHV (Dim k)) :
    0 ≤ varianceExcess P := by
  let H := ehrhartStar P
  obtain ⟨G,hu,hG⟩ := P.exists_smooth_radial_refinement
  let F := smoothMatrixFanToFan G hu
  have jet := ehrhartNumerator_actualFanJet P (ehrhartStar_spec P) G hG hu
  have coef := actualFanJet_coeffs P F
  have h0 : (Hjet H).coeff 0 = actualFanV P F := (jet 0 (by omega)).trans coef.1
  have h1 : (Hjet H).coeff 1 = -(k+2:ℚ)*actualFanV P F/2 :=
    (jet 1 (by omega)).trans coef.2.1
  have h2 : (Hjet H).coeff 2 = (3*(k+2:ℚ)^2-5*(k+2:ℚ))*actualFanV P F/24+actualFanG P F/12 :=
    (jet 2 (by omega)).trans coef.2.2
  have hm : hMass H = actualFanV P F := (Hjet_coeffs H).1.symm.trans h0
  have pos : 0 < actualFanV P F := by
    obtain ⟨s,hs,_⟩ := F.complete (0:RV (Dim k))
    exact Finset.sum_pos (fun i _ => weight_pos P i.val) ⟨⟨s,hs⟩,mem_univ _⟩
  have prof : ∀ s ∈ F.maxCones, ∃ z, NormalProfile P s z :=
    fun _ hs => P.normalProfile_exists G hG hu hs
  have nonneg : 0 ≤ actualFanG P F := by
    unfold actualFanG
    apply sum_nonneg
    intro t _
    let N := wallNeighbor F t
    obtain ⟨u,hu'⟩ := prof _ N.left_present
    obtain ⟨v,hv'⟩ := prof _ N.right_present
    rw [wallOuterHeight_bend P F (fun _ => rfl) t]
    have hb : 0 ≤ (bend P F t.val N : ℚ) := by
      exact_mod_cast bend_nonneg P F (fun _ => rfl) N hu' hv'
    exact mul_nonneg hb (weight_pos P t.val).le
  have mom := centeredSecondMoment_of_jet H (k+2) (actualFanV P F) (actualFanG P F)
    h0 (by simpa using h1) (by simpa using h2)
  have card : Fintype.card (Dim k) = k+2 := by simp [Dim,Coord,Fintype.card_sum]
  unfold varianceExcess
  rw [card, show ehrhartStar P = H from rfl, hm, mom, sub_nonneg, le_div_iff₀ (by exact_mod_cast pos)]
  push_cast
  have hn : 0 ≤ (actualFanG P F : ℝ) := by exact_mod_cast nonneg
  linarith

variable {d : ℕ}

/-- 将负号约定的极体换成高度至多一的支撑不等式。 -/
theorem presentation {P : Set (Fin d → ℝ)} (hp : IsReflexive P) :
    ∃ Q : ReflexiveHV (Fin d), polyBody Q = P := by
  classical
  obtain ⟨⟨V,hV⟩,ho,⟨A,hA⟩⟩ := hp
  have hv : P = convexHull ℝ (V.image castVec : Set (RV (Fin d))) := by
    rw [Finset.coe_image]
    exact hV
  have ha : {y : RV (Fin d) | ∀ x ∈ P, scalar y x ≤ 1} =
      convexHull ℝ ((A.image (fun z => -z)).image castVec : Set (RV (Fin d))) := by
    have he : ((A.image (fun z => -z)).image castVec : Set (RV (Fin d))) =
        -(latticePoint '' (A : Set (Fin d → ℤ))) := by
      ext y
      rw [Set.mem_neg, Finset.mem_coe]
      constructor
      · intro h
        obtain ⟨v,hv',rfl⟩ := mem_image.mp h
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hv'
        exact ⟨z,hz,by ext i; simp [castVec,latticePoint]⟩
      · rintro ⟨z,hz,he⟩
        refine mem_image.mpr ⟨-z,mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
        have hy : y = -latticePoint z := by rw [he,neg_neg]
        rw [hy]
        ext i
        simp [castVec,latticePoint]
    rw [he,convexHull_neg,← hA]
    ext y
    rw [Set.mem_neg]
    simp only [polar, Set.mem_ofPred_eq, scalar, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_le_neg_iff]
  rw [hv] at ho ha
  exact ⟨conventionalReflexive V (A.image (fun z => -z)) ho ha,
    (polyBody_convexHull _).trans hv.symm⟩

theorem count_eq (Q : ReflexiveHV (Fin d)) (m : ℕ) :
    ehrhartCount (polyBody Q) m = Q.dilateCount m := by
  unfold ehrhartCount
  split
  · subst m
    have hs : {x : LV (Fin d) | Q.height x ≤ 0} = {0} := by
      ext x
      simp [height_zero_iff]
    change 1 = Nat.card {x : LV (Fin d) | Q.height x ≤ 0}
    rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]
  · rw [dilateCount_actual, ← Nat.card_coe_set_eq]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    exact ⟨fun ⟨v,hv,h⟩ => ⟨v,hv,h.symm⟩,fun ⟨v,hv,h⟩ => ⟨v,hv,h.symm⟩⟩

theorem coeff_eq (Q : ReflexiveHV (Fin d)) (n : ℕ) :
    hStar (polyBody Q) n = (ehrhartStar Q).coeff n := by
  rw [ehrhartStar_spec Q n, Fintype.card_fin]
  unfold hStar
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
  apply sum_congr rfl
  intro p hp
  have hn := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [PowerSeries.coeff_mk, count_eq, dilatePoly_coeff Q n p.2 (by omega)]
  have h := Polynomial.coeff_coe ((1-X:ℤ[X])^(d+1)) p.1
  rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X] at h
  rw [h]

theorem variance_eq (Q : ReflexiveHV (Fin d)) :
    variance (polyBody Q) - (d : ℝ)/12 = varianceExcess Q := by
  unfold variance varianceExcess
  rw [centeredMoment_eq_range Q (ehrhartStar_spec Q), hMass_eq_range Q (ehrhartStar_spec Q),
    Fintype.card_fin]
  simp_rw [coeff_eq]
  push_cast
  rfl

end Hertling

open DouaiBarycentric DouaiSharp DouaiStar DouaiStellar in
theorem OMA.solution : type_of% @OMA.S_hertling_variance_lower_bound_conjecture.main := by
  intro d hd P hp
  obtain ⟨Q,rfl⟩ := Hertling.presentation hp
  let k := d - 2
  have card : d = k+2 := by dsimp [k]; omega
  let e : Fin d ≃ Dim k := Fintype.equivOfCardEq (by simpa [Dim,Coord,Fintype.card_sum] using card)
  rw [← sub_nonneg, Hertling.variance_eq, ← transport_excess e Q]
  exact Hertling.fan_bound _

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
