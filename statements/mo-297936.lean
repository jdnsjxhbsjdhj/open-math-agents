import Mathlib

/-!
# Crystalline and de Rham torsion over a ramified base: the divisibility obstruction

Source: https://mathoverflow.net/questions/297936

The post asks for a smooth proper scheme X over the ring of integers O of a finite extension K of Q_p, with
ramification index e and with W = W(k), such that the torsion of H_cris(X_k / W) tensor O over W differs from
the torsion of H_dR(X / O). It observes that an O-module of the form M tensor O over W has no direct summand
of length not divisible by e, and it computes a hypothetical example in which de Rham cohomology would be
O / (ϖ ^ p) while e = p ^ 2.

`main` proves this obstruction for an arbitrary ring W, a W-algebra O that is a domain, an element p of W and
a non zero non unit ϖ of O with p = u * ϖ ^ e, u a unit (for the rings of the post ϖ is a uniformizer).
1. O tensor W / p ^ a is isomorphic to O / ϖ ^ (e * a).
2. O tensor a finite direct sum of the W / p ^ (a i) is the direct sum of the O / ϖ ^ (e * a i).
3. If the cyclic module O / ϖ ^ m is isomorphic to such a base change, then e divides m.
4. If e = q ^ 2 with q > 1 (in the post q = p), then O / ϖ ^ q is not such a base change.
-/

namespace OMA.S_mo_297936

open scoped TensorProduct

theorem main :
    ∀ (W O : Type) [CommRing W] [CommRing O] [IsDomain O] [Algebra W O] (p : W) (ϖ u : O) (e : ℕ),
      IsUnit u → algebraMap W O p = u * ϖ ^ e → ϖ ≠ 0 → ¬ IsUnit ϖ →
      -- 1. base change of a cyclic module
      (∀ a : ℕ, Nonempty ((O ⊗[W] (W ⧸ Ideal.span {p ^ a})) ≃ₗ[O] (O ⧸ Ideal.span {ϖ ^ (e * a)}))) ∧
      -- 2. base change of a finite direct sum of cyclic modules
      (∀ (ι : Type) [Fintype ι] (a : ι → ℕ),
        Nonempty ((O ⊗[W] (∀ i, W ⧸ Ideal.span {p ^ a i})) ≃ₗ[O]
          (∀ i, O ⧸ Ideal.span {ϖ ^ (e * a i)}))) ∧
      -- 3. the obstruction
      (∀ (ι : Type) [Fintype ι] (a : ι → ℕ) (m : ℕ),
        Nonempty ((O ⧸ Ideal.span {ϖ ^ m}) ≃ₗ[O] (O ⊗[W] (∀ i, W ⧸ Ideal.span {p ^ a i}))) → e ∣ m) ∧
      -- 4. the numbers of the example in the post
      (∀ q : ℕ, 1 < q → e = q ^ 2 → ∀ (ι : Type) [Fintype ι] (a : ι → ℕ),
        IsEmpty ((O ⧸ Ideal.span {ϖ ^ q}) ≃ₗ[O] (O ⊗[W] (∀ i, W ⧸ Ideal.span {p ^ a i})))) := by
  sorry

end OMA.S_mo_297936
