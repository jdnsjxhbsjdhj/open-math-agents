import Mathlib

namespace OMA.S_mo_155214

open scoped TensorProduct

universe u

/- The coordinate ring k[t]/(t^p) of the finite local group scheme alpha_p
over a field k of prime characteristic p. -/
abbrev alphaP (k : Type u) [Field k] (p : ℕ) : Type u :=
  Polynomial k ⧸ Ideal.span ({Polynomial.X ^ p} : Set (Polynomial k))

/- The generator t = X mod (X^p) in alpha_p. -/
noncomputable def alphaPGen (k : Type u) [Field k] (p : ℕ) : alphaP k p :=
  Ideal.Quotient.mk _ Polynomial.X

/- The counit epsilon : k[t]/(t^p) -> k sending t to 0. -/
noncomputable def alphaPCounit (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] :
    alphaP k p →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span ({Polynomial.X ^ p} : Set (Polynomial k)))
    (Polynomial.aeval (0 : k))
    (fun q hq => by
      rw [Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      simp [zero_pow (Fact.out : p.Prime).ne_zero])

/- Over a field k of prime characteristic p, alpha_p = Spec k[t]/(t^p) is a nontrivial
finite connected commutative Hopf algebra whose every reduced subalgebra (in particular
every finite etale quotient group scheme) is trivial. -/
theorem main :
    ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      ∃ (Δ : alphaP k p →ₐ[k] alphaP k p ⊗[k] alphaP k p)
        (S : alphaP k p →ₐ[k] alphaP k p),
        Δ (alphaPGen k p) =
          alphaPGen k p ⊗ₜ[k] 1 + 1 ⊗ₜ[k] alphaPGen k p ∧
        S (alphaPGen k p) = -alphaPGen k p ∧
        (Algebra.TensorProduct.assoc k k k (alphaP k p) (alphaP k p) (alphaP k p)).toAlgHom.comp
            ((Algebra.TensorProduct.map Δ (AlgHom.id k (alphaP k p))).comp Δ) =
          (Algebra.TensorProduct.map (AlgHom.id k (alphaP k p)) Δ).comp Δ ∧
        (Algebra.TensorProduct.lid k (alphaP k p)).toAlgHom.comp
            ((Algebra.TensorProduct.map (alphaPCounit k p) (AlgHom.id k (alphaP k p))).comp Δ) =
          AlgHom.id k (alphaP k p) ∧
        (Algebra.TensorProduct.rid k k (alphaP k p)).toAlgHom.comp
            ((Algebra.TensorProduct.map (AlgHom.id k (alphaP k p)) (alphaPCounit k p)).comp Δ) =
          AlgHom.id k (alphaP k p) ∧
        (Algebra.TensorProduct.lmul' k (S := alphaP k p)).comp
            ((Algebra.TensorProduct.map S (AlgHom.id k (alphaP k p))).comp Δ) =
          (Algebra.ofId k (alphaP k p)).comp (alphaPCounit k p) ∧
        (Algebra.TensorProduct.lmul' k (S := alphaP k p)).comp
            ((Algebra.TensorProduct.map (AlgHom.id k (alphaP k p)) S).comp Δ) =
          (Algebra.ofId k (alphaP k p)).comp (alphaPCounit k p) ∧
        alphaPGen k p ≠ 0 ∧
        Module.finrank k (alphaP k p) = p ∧
        (∀ x : alphaP k p, alphaPCounit k p x = 0 → x ^ p = 0) ∧
        (∀ e : alphaP k p, e * e = e → e = 0 ∨ e = 1) ∧
        (∀ R : Subalgebra k (alphaP k p), IsReduced R → R = ⊥) := by
  sorry

end OMA.S_mo_155214
