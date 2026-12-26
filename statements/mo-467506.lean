import Mathlib

/-!
# Finite Generation of `K₀` under Localization, Transfer, and Rank-Determinant Splitting (MO 467506)

Source: https://mathoverflow.net/questions/467506
Where the claim lives: question body (discussing Bloch's 1981 proof that `K₀(A)` is finitely
generated for regular `ℤ`-algebras of Krull dimension 2 via localization exact sequences,
finite base change `X_{k'} → X`, and Corollary 4.4 / Remark 4.5).

Formalized here (universe-polymorphic in `u`):
1. (Finite generation in localization exact sequences) Given abelian groups `A, B, C : Type u`
   and homomorphisms `f : A →+ B`, `g : B →+ C` with `g.ker = f.range`:
   - If `AddGroup.FG A` and `AddGroup.FG C`, then `AddGroup.FG B`.
   - If `AddGroup.FG B` and `Function.Surjective g`, then `AddGroup.FG C`.
   - If `AddGroup.FG B` and `Function.Injective f`, then `AddGroup.FG A`.
   (Consequently, in a localization sequence `K₀(Z) → K₀(X) → K₀(U) → 0`, finite generation of
   `K₀(Z)` and `K₀(U)` implies finite generation of `K₀(X)`, and finite generation of `K₀(X)`
   implies finite generation of `K₀(U)`.)
2. (Finite base-change / transfer descent, algebraic core of Remark 4.5) Given `f : A →+ B`
   (pullback) and `g : B →+ A` (pushforward/norm) with `∀ x, g (f x) = d • x` for some `d : ℕ`:
   - If `AddGroup.FG B` and the `d`-torsion subgroup `(d • AddMonoidHom.id A).ker` is finitely
     generated, then `AddGroup.FG A`.
   - In particular, if `d ≠ 0`, `AddGroup.FG B`, and `A` is `d`-torsion-free
     (`∀ x : A, d • x = 0 → x = 0`), then `f` is injective and `AddGroup.FG A`.
   - Sharpness witness: without finite generation of `d`-torsion, `A = ℕ → ZMod 2`, `B = PUnit`,
     `d = 2` satisfies `g (f x) = 2 • x` and `AddGroup.FG B`, yet `¬ AddGroup.FG A`.
3. (Rank-determinant splitting of `K₀` of a Dedekind domain / curve) Given a split sequence
   `incl : Pic →+ K`, `rank : K →+ ℤ`, `det : K →+ Pic`, `sec : ℤ →+ K` satisfying
   `rank ∘ sec = id`, `det ∘ sec = 0`, `rank ∘ incl = 0`, `det ∘ incl = id`, and
   `rank.ker = incl.range`, there is an additive equivalence `K ≃+ ℤ × Pic`, so
   `AddGroup.FG K ↔ AddGroup.FG Pic` (in particular, `Finite Pic → AddGroup.FG K`).
4. (Concrete arithmetic base `Spec ℤ`) For any finite free `ℤ`-modules `P, Q : Type u`
   (equivalently, finite projective `ℤ`-modules), `Nonempty (P ≃ₗ[ℤ] Q) ↔ finrank ℤ P = finrank ℤ Q`,
   and `Module.finrank ℤ` is additive on short exact sequences of finite free `ℤ`-modules.

What is not stated: Bloch's full geometric theorem for regular 2-dimensional `ℤ`-algebras
(Annals of Mathematics 114, 1981, Corollaries 4.4 and 4.6), the Picard group decomposition of
curves over number fields, or whether Remark 4.5 requires geometric connectedness of the
generic fiber.

Credit: @yhay81
-/

namespace OMA.S_mo_467506

universe u

theorem main : (∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C), g.ker = f.range → (AddGroup.FG A → AddGroup.FG C → AddGroup.FG B) ∧ (AddGroup.FG B → Function.Surjective g → AddGroup.FG C) ∧ (AddGroup.FG B → Function.Injective f → AddGroup.FG A)) ∧ (∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (g : B →+ A) (d : ℕ), (∀ x : A, g (f x) = d • x) → (AddGroup.FG B → (∃ S : Finset A, ∀ x : A, d • x = 0 ↔ x ∈ AddSubgroup.closure (S : Set A)) → AddGroup.FG A) ∧ (AddGroup.FG B → (∀ x : A, d • x = 0 → x = 0) → Function.Injective f ∧ AddGroup.FG A)) ∧ ¬ AddGroup.FG (ℕ → ZMod 2) ∧ (∀ (K Pic : Type u) [AddCommGroup K] [AddCommGroup Pic] (incl : Pic →+ K) (rank : K →+ ℤ) (det : K →+ Pic) (sec : ℤ →+ K), (∀ n, rank (sec n) = n) → (∀ n, det (sec n) = 0) → (∀ p, rank (incl p) = 0) → (∀ p, det (incl p) = p) → rank.ker = incl.range → Nonempty (K ≃+ ℤ × Pic) ∧ (AddGroup.FG K ↔ AddGroup.FG Pic) ∧ (Finite Pic → AddGroup.FG K)) ∧ (∀ (P Q : Type u) [AddCommGroup P] [AddCommGroup Q] [Module.Finite ℤ P] [Module.Free ℤ P] [Module.Finite ℤ Q] [Module.Free ℤ Q], (Nonempty (P ≃ₗ[ℤ] Q) ↔ Module.finrank ℤ P = Module.finrank ℤ Q) ∧ (∀ (M : Type u) [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M] (i : P →ₗ[ℤ] M) (p : M →ₗ[ℤ] Q), Function.Injective i → Function.Surjective p → LinearMap.ker p = LinearMap.range i → Module.finrank ℤ M = Module.finrank ℤ P + Module.finrank ℤ Q)) := by sorry

end OMA.S_mo_467506
