import Mathlib

/-!
# Determinant obstruction to gluing local representations on a punctured elliptic curve

Source: https://mathoverflow.net/questions/179692
Credit: @Kay0k1

On a punctured elliptic curve E \ {p_1, ..., p_n}, the tame fundamental group has generators
a, b, c_1, ..., c_n satisfying the genus-1 surface relation [a, b] * c_1 * ... * c_n = 1.
We prove a universal invariant obstruction in the reduced Grothendieck group of local
representations of the tame inertia group Z (over any field k):
1. For any global representation rho : Gamma ->* GL_d(k) of arbitrary rank d, the product of
   local monodromy determinants satisfies prod_i det(rho(c_i)) = 1.
2. In the reduced free abelian group K0_red of virtual finite-dimensional local Z-representations
   modulo the trivial 1-dimensional representation, evaluating the determinant at the generator 1
   defines a surjective additive group homomorphism Psi : K0_red ->+ Additive k^x that vanishes
   identically on the sum of local restrictions of every global representation rho.
3. Consequently, the cokernel of the global-to-local sum map surjects onto k^x (and is therefore
   nontrivial whenever k has more than 2 elements).

Scope: exact genus-1 determinant obstruction and nontrivial quotient of the cokernel in the tame
model. Does not classify the full cokernel or formalize wild ramification over an algebraically
closed field of characteristic p.
-/

namespace OMA.S_mo_179692

theorem main :
    ∀ (k : Type) [Field k]
      (Γ : Type) [Group Γ] (a b : Γ) (n : ℕ) (c : Fin n → Γ),
      (a * b * a⁻¹ * b⁻¹) * (List.ofFn c).prod = 1 →
      -- (1) Product-of-determinants obstruction for arbitrary rank d
      (∀ (d : ℕ) (ρ : Γ →* Matrix.GeneralLinearGroup (Fin d) k),
        (List.ofFn (fun i => Matrix.det (ρ (c i)).1)).prod = 1) ∧
      -- (2) Surjective homomorphism on the reduced Grothendieck group of local Z-representations
      --     vanishing on the sum of local restrictions of every global representation
      (let RepLoc := Σ d : ℕ, (Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin d) k)
       let triv : RepLoc := ⟨1, 1⟩
       let K0 := FreeAbelianGroup RepLoc
       let K0_red := K0 ⧸ AddSubgroup.zmultiples (FreeAbelianGroup.of triv)
       ∃ (Ψ : K0_red →+ Additive kˣ),
         Function.Surjective Ψ ∧
         (∀ (d : ℕ) (ρ : Γ →* Matrix.GeneralLinearGroup (Fin d) k),
           let locRep : Fin n → RepLoc := fun i =>
             ⟨d, { toFun := fun m => ρ (c i) ^ (Multiplicative.toAdd m)
                   map_one' := by simp
                   map_mul' := fun x y => by simp [zpow_add] }⟩
           Ψ (QuotientAddGroup.mk (∑ i : Fin n, FreeAbelianGroup.of (locRep i))) = 0)) := by
  sorry

end OMA.S_mo_179692
