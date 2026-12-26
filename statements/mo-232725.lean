import Mathlib

namespace OMA.S_mo_232725

open Polynomial UniqueFactorizationMonoid FreeAbelianGroup

/-- 射影直线的有限闭点由首一不可约多项式标记。 -/
abbrev AffinePoint (K : Type) [Field K] := {p : K[X] // p.Monic ∧ Irreducible p}

/-- 闭点上的自由交换群，none 表示无穷远点。 -/
abbrev ZeroCycle (K : Type) [Field K] := FreeAbelianGroup (Option (AffinePoint K))

noncomputable def cycleDegree {K : Type} [Field K] : ZeroCycle K →+ ℤ :=
  FreeAbelianGroup.lift fun x => match x with
    | none => 1
    | some a => (a.val.natDegree : ℤ)

open Classical in
/-- 按不可约因子的重数列出所有有限零点。 -/
noncomputable def finiteZeros {K : Type} [Field K] (p : K[X]) : Multiset (AffinePoint K) :=
  (normalizedFactors p).attach.map fun a =>
    ⟨a.val, (normalize_eq_self_iff_monic (ne_zero_of_mem_normalizedFactors a.property)).mp
      (normalize_normalized_factor _ a.property), irreducible_of_normalized_factor _ a.property⟩

/-- 非零多项式的主除子，包括无穷远点处的极点。 -/
noncomputable def polyDiv {K : Type} [Field K] (p : K[X]) : ZeroCycle K :=
  ((finiteZeros p).map fun a => of (some a)).sum - (p.natDegree : ℤ) • of none

/-- F 的系数属于 K[T]。以外层次数齐次化后，特化降次的部分计入无穷远点。 -/
noncomputable def fiberCycle {K : Type} [Field K] (F : K[X][X]) (t : K) : ZeroCycle K :=
  let p := F.map (evalRingHom t)
  ((finiteZeros p).map fun a => of (some a)).sum +
    ((F.natDegree : ℤ) - p.natDegree) • of none

/-- 在射影直线上，主除子恰为次数零的循环，也恰为一个本原线性族的端点差。
本原性排除了整个纤维上恒为零的情形，端点差给出 Suslin 边界的多项式模型。 -/
theorem main :
    ∀ (K : Type) [Field K] (z : ZeroCycle K),
      ((∃ p q : K[X], p ≠ 0 ∧ q ≠ 0 ∧ z = polyDiv p - polyDiv q) ↔ cycleDegree z = 0) ∧
      (cycleDegree z = 0 ↔ ∃ F : K[X][X], F.IsPrimitive ∧
        (∀ i : ℕ, (F.coeff i).natDegree ≤ 1) ∧ z = fiberCycle F 1 - fiberCycle F 0) := by sorry

end OMA.S_mo_232725
