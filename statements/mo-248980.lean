import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Partial Converse to Novikov's Conjecture from Davis's Theorem (MathOverflow 248980)

Source: https://mathoverflow.net/questions/248980/partial-converse-to-novikovs-conjecture

Given a closed, oriented, smooth manifold `M` of dimension `n ≥ 5`, a classifying map
`f : M → Bπ` inducing an isomorphism on `π₁`, and Davis's Theorem (Theorem 6.5 of
J. Davis, "Manifold aspects of the Novikov conjecture", Surveys on Surgery Theory,
vol. 1, pp. 195–224), we formalize in genuine Mathlib `ℚ`-linear algebra:

1. **Equivalence of Novikov Version 1 and Version 2** (via cup–cap adjunction,
   naturality of the Kronecker pairing, and universal coefficients over `ℚ`):
   for every `x ∈ H^{4*}(M; ℚ)`,
   - `f_*(x ∩ [M]) = f_*(L_M ∩ [M])` in `H_{n-4*}(Bπ; ℚ)` (Version 1),
   - `∀ α ∈ H^*(Bπ; ℚ), ⟨f^*(α) ∪ x, [M]⟩ = ⟨f^*(α) ∪ L_M, [M]⟩` (Version 2),
   - `x - L_M ∈ ker(assembly)`, where `assembly(L) = f_*(L ∩ [M])`.
   Moreover, by the projection formula `f_*(h^*(L_N) ∩ [M]) = f_*(h_*⁻¹(L_N ∩ [N]))`,
   for every orientation-preserving homotopy equivalence `h : M → N`, Version 1 on
   `h^*(L_N)` agrees with `f_*(h_*⁻¹(L_N ∩ [N])) = f_*(L_M ∩ [M])`.

2. **Exact Partial Converse (Scaling Realization)**:
   for every candidate class `L' ∈ H^{4*}(M; ℚ)` sharing the degree-0 part of `L_M`
   (i.e. `L' - L_M ∈ posDeg`) and satisfying either Version 1 or Version 2 of the
   Novikov condition, there exists a nonzero integer `R` such that for every integer
   multiple `r = k * R`, there is an orientation-preserving homotopy equivalence
   `h : M → N` with `h^*(L_N) = L_M + r • (L' - L_M)`.

3. **Unconditional Kernel-in-Span Inclusion**:
   `posDeg ⊓ ker(assembly) ≤ span_ℚ { h^*(L_N) - L_M | h ∈ HTEquiv }`,
   and for any nonzero `L ∈ posDeg ⊓ ker(assembly)`, the realized multiples
   `(k * R : ℚ) • L` (`k ∈ ℤ`) are pairwise distinct.

4. **Exact Rational Span Characterization (IFF Converse)**:
   assuming Novikov's conjecture holds on `M` (i.e. every `h ∈ HTEquiv` satisfies
   Version 1), the `ℚ`-linear span of realized `L`-class differences equals the
   exact kernel of the higher-signature / assembly map inside `posDeg`:
   `span_ℚ { h^*(L_N) - L_M | h ∈ HTEquiv } = posDeg ⊓ ker(assembly)`.
-/

namespace OMA.S_mo_248980

/-- Algebraic-topology setup for a closed, oriented, smooth `n`-manifold `M` (`n ≥ 5`)
with a map `f : M → Bπ` inducing an isomorphism on `π₁`, together with Davis's Theorem 6.5. -/
structure NovikovSetup
    (H_coh_M H_hom_M H_coh_B H_hom_B : Type)
    [AddCommGroup H_coh_M] [Module ℚ H_coh_M]
    [AddCommGroup H_hom_M] [Module ℚ H_hom_M]
    [AddCommGroup H_coh_B] [Module ℚ H_coh_B]
    [AddCommGroup H_hom_B] [Module ℚ H_hom_B] where
  /-- Dimension of `M` (must satisfy `dimM ≥ 5` for Davis's theorem). -/
  dimM : ℕ
  hdim : dimM ≥ 5
  /-- Fundamental class `[M] ∈ H_n(M; ℚ)`. -/
  fundClassM : H_hom_M
  /-- Total Hirzebruch `L`-class `L_M ∈ H^{4*}(M; ℚ)`. -/
  L_M : H_coh_M
  /-- Submodule of positive-degree classes `⨁_{i ≥ 1} H^{4i}(M; ℚ)`. -/
  posDeg : Submodule ℚ H_coh_M
  /-- Cup product on `H^*(M; ℚ)`. -/
  cupM : H_coh_M →ₗ[ℚ] H_coh_M →ₗ[ℚ] H_coh_M
  /-- Cap product `H^*(M; ℚ) × H_*(M; ℚ) → H_*(M; ℚ)`. -/
  capM : H_coh_M →ₗ[ℚ] H_hom_M →ₗ[ℚ] H_hom_M
  /-- Kronecker pairing `⟨-, -⟩` on `M`. -/
  evalM : H_coh_M →ₗ[ℚ] H_hom_M →ₗ[ℚ] ℚ
  /-- Kronecker pairing `⟨-, -⟩` on `Bπ`. -/
  evalB : H_coh_B →ₗ[ℚ] H_hom_B →ₗ[ℚ] ℚ
  /-- Induced pullback `f^* : H^*(Bπ; ℚ) → H^*(M; ℚ)`. -/
  f_pull : H_coh_B →ₗ[ℚ] H_coh_M
  /-- Induced pushforward `f_* : H_*(M; ℚ) → H_*(Bπ; ℚ)`. -/
  f_push : H_hom_M →ₗ[ℚ] H_hom_B
  /-- Naturality of the Kronecker pairing: `⟨α, f_* x⟩ = ⟨f^* α, x⟩`. -/
  adj_f : ∀ (α : H_coh_B) (x : H_hom_M), evalB α (f_push x) = evalM (f_pull α) x
  /-- Cup–cap adjunction: `⟨a ∪ b, x⟩ = ⟨a, b ∩ x⟩`. -/
  cup_cap_adj : ∀ (a b : H_coh_M) (x : H_hom_M), evalM (cupM a b) x = evalM a (capM b x)
  /-- Universal coefficient theorem over `ℚ`: `H^*(Bπ; ℚ)` separates points of `H_*(Bπ; ℚ)`. -/
  evalB_nondeg : ∀ (y : H_hom_B), (∀ α : H_coh_B, evalB α y = 0) → y = 0
  /-- Type of orientation-preserving homotopy equivalences `h : M → N` to closed smooth manifolds. -/
  HTEquiv : Type
  /-- Pulled-back total Hirzebruch `L`-class `h^*(L_N) ∈ H^{4*}(M; ℚ)`. -/
  pullLN : HTEquiv → H_coh_M
  /-- Pushed class `h_*⁻¹(L_N ∩ [N]) ∈ H_*(M; ℚ)`. -/
  pushHom : HTEquiv → H_hom_M
  /-- Projection formula: `f_*(h^*(L_N) ∩ [M]) = f_*(h_*⁻¹(L_N ∩ [N]))`. -/
  proj_formula : ∀ h : HTEquiv, f_push (capM (pullLN h) fundClassM) = f_push (pushHom h)
  /-- Preservation of degree-0 part `L_0 = 1`: `h^*(L_N) - L_M` lies in positive degrees. -/
  pullLN_sub_pos : ∀ h : HTEquiv, pullLN h - L_M ∈ posDeg
  /-- Davis's Theorem 6.5 (given as a hypothesis in the problem statement). -/
  davis : ∀ L ∈ posDeg, f_push (capM L fundClassM) = 0 →
    ∃ R : ℤ, R ≠ 0 ∧ ∀ k : ℤ, ∃ h : HTEquiv, pullLN h - L_M = ((k * R : ℤ) : ℚ) • L

/-- The higher-signature / assembly map `L ↦ f_*(L ∩ [M])`. -/
def assembly {H_coh_M H_hom_M H_coh_B H_hom_B : Type}
    [AddCommGroup H_coh_M] [Module ℚ H_coh_M]
    [AddCommGroup H_hom_M] [Module ℚ H_hom_M]
    [AddCommGroup H_coh_B] [Module ℚ H_coh_B]
    [AddCommGroup H_hom_B] [Module ℚ H_hom_B]
    (S : NovikovSetup H_coh_M H_hom_M H_coh_B H_hom_B) : H_coh_M →ₗ[ℚ] H_hom_B :=
  S.f_push.comp
    ({ toFun := fun L => S.capM L S.fundClassM
       map_add' := fun a b => by simp [map_add]
       map_smul' := fun r a => by simp [map_smul] } : H_coh_M →ₗ[ℚ] H_hom_M)

/-- Novikov condition, Version 1: `f_*(x ∩ [M]) = f_*(L_M ∩ [M])` in `H_*(Bπ; ℚ)`. -/
def novikovV1 {H_coh_M H_hom_M H_coh_B H_hom_B : Type}
    [AddCommGroup H_coh_M] [Module ℚ H_coh_M]
    [AddCommGroup H_hom_M] [Module ℚ H_hom_M]
    [AddCommGroup H_coh_B] [Module ℚ H_coh_B]
    [AddCommGroup H_hom_B] [Module ℚ H_hom_B]
    (S : NovikovSetup H_coh_M H_hom_M H_coh_B H_hom_B) (x : H_coh_M) : Prop :=
  S.f_push (S.capM x S.fundClassM) = S.f_push (S.capM S.L_M S.fundClassM)

/-- Novikov condition, Version 2: equality of all higher signatures
`⟨f^*(α) ∪ x, [M]⟩ = ⟨f^*(α) ∪ L_M, [M]⟩`. -/
def novikovV2 {H_coh_M H_hom_M H_coh_B H_hom_B : Type}
    [AddCommGroup H_coh_M] [Module ℚ H_coh_M]
    [AddCommGroup H_hom_M] [Module ℚ H_hom_M]
    [AddCommGroup H_coh_B] [Module ℚ H_coh_B]
    [AddCommGroup H_hom_B] [Module ℚ H_hom_B]
    (S : NovikovSetup H_coh_M H_hom_M H_coh_B H_hom_B) (x : H_coh_M) : Prop :=
  ∀ α : H_coh_B,
    S.evalM (S.cupM (S.f_pull α) x) S.fundClassM =
    S.evalM (S.cupM (S.f_pull α) S.L_M) S.fundClassM

/-- Set of realized `L`-class differences `{ h^*(L_N) - L_M | h ∈ HTEquiv }`. -/
def realizedDiffs {H_coh_M H_hom_M H_coh_B H_hom_B : Type}
    [AddCommGroup H_coh_M] [Module ℚ H_coh_M]
    [AddCommGroup H_hom_M] [Module ℚ H_hom_M]
    [AddCommGroup H_coh_B] [Module ℚ H_coh_B]
    [AddCommGroup H_hom_B] [Module ℚ H_hom_B]
    (S : NovikovSetup H_coh_M H_hom_M H_coh_B H_hom_B) : Set H_coh_M :=
  { d | ∃ h : S.HTEquiv, d = S.pullLN h - S.L_M }

/-- Main theorem establishing the exact partial converse to the Novikov conjecture
from Davis's Theorem 6.5. -/
theorem main :
    ∀ (H_coh_M H_hom_M H_coh_B H_hom_B : Type)
      [AddCommGroup H_coh_M] [Module ℚ H_coh_M]
      [AddCommGroup H_hom_M] [Module ℚ H_hom_M]
      [AddCommGroup H_coh_B] [Module ℚ H_coh_B]
      [AddCommGroup H_hom_B] [Module ℚ H_hom_B]
      (S : NovikovSetup H_coh_M H_hom_M H_coh_B H_hom_B),
    -- (1a) Equivalence of Novikov Version 1, Version 2, and kernel of assembly
    (∀ x : H_coh_M,
      (novikovV1 S x ↔ novikovV2 S x) ∧
      (novikovV1 S x ↔ x - S.L_M ∈ LinearMap.ker (assembly S))) ∧
    -- (1b) Projection-formula compatibility with `f_*(h_*⁻¹(L_N ∩ [N])) = f_*(L_M ∩ [M])`
    (∀ h : S.HTEquiv,
      S.f_push (S.pushHom h) = S.f_push (S.capM S.L_M S.fundClassM) ↔
      novikovV1 S (S.pullLN h)) ∧
    -- (2) Exact partial converse (scaling realization for any candidate class `L'`)
    (∀ L' : H_coh_M, L' - S.L_M ∈ S.posDeg →
      (novikovV1 S L' ∨ novikovV2 S L') →
      ∃ R : ℤ, R ≠ 0 ∧ ∀ k : ℤ, ∃ h : S.HTEquiv,
        S.pullLN h = S.L_M + ((k * R : ℤ) : ℚ) • (L' - S.L_M)) ∧
    -- (3) Unconditional kernel-in-span inclusion and distinctness of multiples
    (S.posDeg ⊓ LinearMap.ker (assembly S) ≤ Submodule.span ℚ (realizedDiffs S) ∧
     ∀ L ∈ S.posDeg, L ≠ 0 → assembly S L = 0 →
       ∃ R : ℤ, R ≠ 0 ∧
         Function.Injective (fun k : ℤ => ((k * R : ℤ) : ℚ) • L) ∧
         ∀ k : ℤ, ((k * R : ℤ) : ℚ) • L ∈ realizedDiffs S) ∧
    -- (4) Exact IFF rational span characterization assuming Novikov's conjecture on `M`
    ((∀ h : S.HTEquiv, novikovV1 S (S.pullLN h)) →
      Submodule.span ℚ (realizedDiffs S) = S.posDeg ⊓ LinearMap.ker (assembly S)) := by
  sorry

end OMA.S_mo_248980
