import Mathlib

/-!
# MathOverflow 490678

What is the Hochschild cohomology algebra
`HH*(F, F) = Ext*_{F ⊗_k F}(F, F)`
of the purely transcendental field extension `F = k(x₀, x₁, …)` of countably
infinite transcendence degree over a (perfect) field `k`?

For every degree `n : ℕ`, the Koszul complex on the regular sequence
`xᵢ ⊗ 1 - 1 ⊗ xᵢ` (`i ∈ ℕ`) is a free resolution of `F` over `F ⊗[k] F`
whose differential vanishes after applying `Hom_{F ⊗[k] F}(-, F)`.
Consequently, `Extⁿ_{F ⊗[k] F}(F, F)` is additively isomorphic to the
product `({s : Finset ℕ // s.card = n} → F)`, i.e. the dual of the `n`-th
exterior power of the Kähler differentials `Ω¹_{F/k}`.
-/

open scoped TensorProduct
open CategoryTheory

namespace OMA.S_mo_490678

/-- The rational function field `k(x₀, x₁, …)` in countably many variables over `k`. -/
abbrev FuncField (k : Type) [Field k] : Type :=
  FractionRing (MvPolynomial ℕ k)

/-- `FuncField k` viewed as a module over its enveloping algebra `F ⊗[k] F`
via the multiplication map. -/
noncomputable def diagModule (k : Type) [Field k] :
    ModuleCat.{0} (FuncField k ⊗[k] FuncField k) :=
  letI : Module (FuncField k ⊗[k] FuncField k) (FuncField k) :=
    Module.compHom (FuncField k)
      (Algebra.TensorProduct.lmul' k (S := FuncField k)).toRingHom
  ModuleCat.of (FuncField k ⊗[k] FuncField k) (FuncField k)

/-- The `n`-th Hochschild cohomology group `Extⁿ_{F ⊗[k] F}(F, F)` of
`F = k(x₀, x₁, …)` over a perfect field `k` is additively isomorphic to
`({s : Finset ℕ // s.card = n} → F)`. -/
theorem main :
    ∀ (k : Type) [Field k] [PerfectField k] (n : ℕ),
      Nonempty (CategoryTheory.Abelian.Ext (diagModule k) (diagModule k) n ≃+
        ({s : Finset ℕ // s.card = n} → FuncField k)) := by
  sorry

end OMA.S_mo_490678
