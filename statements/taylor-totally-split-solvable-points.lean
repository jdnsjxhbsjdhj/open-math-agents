import Mathlib

/-!
# Taylor's question: is the field of totally S-split solvable numbers PSC?

Source: https://www.numdam.org/item/AFST_2004_6_13_1_73_0/
(Richard Taylor, Galois representations, Ann. Fac. Sci. Toulouse Math. (6) 13 (2004), 73-119;
see also Lior Bary-Soroker and Arno Fehm, Open problems in the theory of ample fields,
https://arxiv.org/abs/1106.1310)
Credit: @TurtlesMaster1

Let `S` be a finite set of places of `ℚ` (finite primes together with optionally the archimedean
place `∞`, where `ℚ_∞ = ℝ`). Let `ℚ_{tot, S} ⊆ ℚ̄` be the maximal Galois extension of `ℚ` in
which every place of `S` splits completely, and let `ℚ_solv ⊆ ℚ̄` be the union of all finite
Galois extensions of `ℚ` with solvable Galois group. Taylor (2004) asks whether every smooth,
geometrically integral `ℚ`-variety `V` with `V(ℚ_v) ≠ ∅` for every `v ∈ S` has a point over
`ℚ_{tot, S} ∩ ℚ_solv` — equivalently, a point over some finite Galois extension `L / ℚ` with
solvable Galois group in which every place of `S` splits completely (called the PSC property of
`ℚ_{tot, S} ∩ ℚ_solv` for `ℚ`-varieties in Bary-Soroker and Fehm, 2011).

Affine reduction: any smooth, geometrically integral `ℚ`-variety `V` contains a nonempty affine
open subscheme `U = Spec A`, where `A` is a smooth `ℚ`-algebra (`Algebra.Smooth ℚ A`, i.e.
formally smooth and of finite presentation over `ℚ`) such that `ℚ̄ ⊗_ℚ A` is an integral domain
(forcing `U` to be nonempty, reduced, and geometrically irreducible). For each place `v ∈ S`, the
implicit function theorem over the local field `ℚ_v` implies that any smooth `ℚ_v`-point of `V`
has a Zariski-dense `v`-adic (or real) neighborhood in `V`, so `V(ℚ_v) ≠ ∅` implies `U(ℚ_v) ≠ ∅`.
Conversely, any `L`-point of `U` is an `L`-point of `V`. Thus the statement for all smooth
geometrically integral affine `ℚ`-varieties `Spec A` is equivalent to the full question.

Splitting characterization: for a finite Galois extension `L / ℚ`, a finite prime `p` (resp. `∞`)
splits completely in `L` if and only if `L` admits a `ℚ`-algebra embedding into `ℚ_p` (resp. `ℝ`),
since normality forces all conjugates of a primitive element to lie in `ℚ_p` (resp. `ℝ`).
-/

namespace OMA.S_taylor_totally_split_solvable_points

open scoped TensorProduct

/-- Taylor's question on totally `S`-split solvable points: for every finite set `S` of finite
primes and optional archimedean place `includeReal`, and every smooth geometrically integral
affine `ℚ`-variety `Spec A` with `ℚ_p`-points for all `p ∈ S` (and an `ℝ`-point when
`includeReal = true`), there exists a finite Galois extension `L / ℚ` with solvable Galois group
in which every place of `S` (and `∞` when `includeReal = true`) splits completely such that
`Spec A` has an `L`-point. -/
theorem main :
    ∀ (S : Finset ℕ) (includeReal : Bool),
      (∀ p ∈ S, Nat.Prime p) →
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A],
        IsDomain (AlgebraicClosure ℚ ⊗[ℚ] A) →
        (∀ p ∈ S, ∀ [Fact p.Prime], Nonempty (A →ₐ[ℚ] ℚ_[p])) →
        (includeReal = true → Nonempty (A →ₐ[ℚ] ℝ)) →
        ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)),
          FiniteDimensional ℚ L ∧
          IsGalois ℚ L ∧
          IsSolvable (L ≃ₐ[ℚ] L) ∧
          (∀ p ∈ S, ∀ [Fact p.Prime], Nonempty (L →ₐ[ℚ] ℚ_[p])) ∧
          (includeReal = true → Nonempty (L →ₐ[ℚ] ℝ)) ∧
          Nonempty (A →ₐ[ℚ] L) := by
  sorry

end OMA.S_taylor_totally_split_solvable_points
