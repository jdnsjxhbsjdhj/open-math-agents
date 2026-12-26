import Mathlib

/- The universal property of analytic differentials holds against finite modules, the stalks of coherent sheaves, and this is proved here for the formal germ of a smooth curve: R is the power series ring in one variable over a field k and d is the formal derivative. Every k derivation D from R into a finitely generated R module E factors uniquely as h composed with d, even though R is far from finitely generated over k. -/
namespace OMA.S_mo_447326

open PowerSeries

theorem main : ∀ (k : Type) [Field k] (E : Type) [AddCommGroup E] [Module k E]
    [Module (PowerSeries k) E] [IsScalarTower k (PowerSeries k) E]
    [Module.Finite (PowerSeries k) E] (D : Derivation k (PowerSeries k) E),
    (∀ f : PowerSeries k, D f = (derivative k f) • D X) ∧
    ∃! h : PowerSeries k →ₗ[PowerSeries k] E, ∀ f, D f = h (derivative k f) := by
  sorry

end OMA.S_mo_447326
