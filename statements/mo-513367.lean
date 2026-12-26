import Mathlib

namespace OMA.S_mo_513367

open Polynomial UniqueFactorizationMonoid

noncomputable section

/-- 射影直线的有限闭点由首一不可约多项式表示。 -/
abbrev FinitePoint (K : Type) [Field K] := {p : K[X] // Irreducible p ∧ p.Monic}

/-- `none` 是无穷远点。 -/
abbrev Point (K : Type) [Field K] := Option (FinitePoint K)

abbrev Divisor (K : Type) [Field K] := FreeAbelianGroup (Point K)

variable {K : Type} [Field K]

def pointDegree : Point K → ℕ
  | none => 1
  | some p => p.val.natDegree

def divisorDegree : Divisor K →+ ℤ :=
  FreeAbelianGroup.lift fun v => (pointDegree v : ℤ)

open Classical in
/-- 保留重数，把多项式的首一不可约因子看成有限闭点。 -/
def finiteFactors (p : K[X]) : Multiset (FinitePoint K) :=
  (normalizedFactors p).pmap (fun q (h : Irreducible q ∧ q.Monic) => ⟨q, h⟩) fun q h =>
    ⟨irreducible_of_normalized_factor q h,
     (normalize_eq_self_iff_monic (ne_zero_of_mem_normalizedFactors h)).mp
       (normalize_normalized_factor q h)⟩

def finiteZeros (p : K[X]) : Divisor K :=
  ((finiteFactors p).map fun q => FreeAbelianGroup.of (some q)).sum

/-- 非零有理函数在无穷远点的阶等于分母次数减去分子次数。 -/
def principalDivisor (f : RatFunc K) : Divisor K :=
  finiteZeros f.num - finiteZeros f.denom - f.intDegree • FreeAbelianGroup.of none

/-- 有限域上射影直线的无分歧 GL₁ 情形，取加上闭点为 Hecke 平移。
归一化且在主除子平移下不变的同时特征函数及其全部特征值，
恰由无穷远点的非零 Frobenius 参数按次数取幂给出。 -/
theorem main :
    ∀ (K : Type) [Field K] [Finite K] (a : Point K → ℂ) (F : Divisor K → ℂ),
      (F 0 = 1 ∧
       (∀ (D : Divisor K) (f : RatFunc K), f ≠ 0 → F (D + principalDivisor f) = F D) ∧
       (∀ (D : Divisor K) (v : Point K), F (D + FreeAbelianGroup.of v) = F D * a v)) ↔
      (a none ≠ 0 ∧
       (∀ v : Point K, a v = a none ^ pointDegree v) ∧
       (∀ D : Divisor K, F D = a none ^ divisorDegree D)) := by sorry

end

end OMA.S_mo_513367
