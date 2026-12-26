import Mathlib

/-!
# Modern dictionary for "old" homological terms

Source: https://mathoverflow.net/questions/258652
Credit: @SirMacke

Setting: `(A, m, k)` a (Noetherian) local ring, `X = Spec A`, `j : Spec k → X` the closed point,
`𝓜` the coherent sheaf of a finitely generated `A`-module `M`. The question asks whether

1. `j^! 𝓜 ∈ D⁺(k)` has nonzero cohomology precisely in degrees `[depth M, id M]`;
2. `L j^* 𝓜 ∈ D⁻(k)` has nonzero cohomology precisely in degrees `[-pd M, -width M]`.

Translation (standard identifications, for the affine closed immersion `j`):
`H^i(j^! 𝓜) = Ext^i_A(k, M)` and `H^{-i}(L j^* 𝓜) = Tor_i^A(k, M)`. So the two claims say
* `Ext^i_A(k, M) ≠ 0 ↔ depth M ≤ i ≤ id M`, and
* `Tor_i^A(k, M) ≠ 0 ↔ width M ≤ i ≤ pd M`,
for every degree `i` (cohomology lives in nonnegative `i` resp. nonpositive `-i` only).
"Precisely in the interval" is read as: the set of degrees with nonzero cohomology equals the
interval (with `id M` or `pd M` possibly `∞`).

Conventions:
* `depth M` = supremum of the lengths of `M`-regular sequences in `m` (Mathlib's
  `RingTheory.Sequence.IsRegular`), valued in `ℕ∞`;
* `id M`, `pd M` = Mathlib's `injectiveDimension`, `projectiveDimension` in `ModuleCat A`;
* `width M` = `inf {i | Tor_i^A(k, M) ≠ 0}` (Yassemi's width; for finitely generated
  `M ≠ 0` it equals `0`, as does Ooishi's coregular-sequence width).
We take `M ≠ 0` (for `M = 0` both complexes vanish and the degree-intervals are empty by
the usual conventions `depth 0 = ∞`, `id 0 = pd 0 = -∞`).
"Coherent sheaf on `Spec A`" requires `A` Noetherian (as is standard in the local-ring
homological algebra the question refers to) and `M` finitely generated.
-/

namespace OMA.S_mo_258652

open CategoryTheory

universe u

/-- The depth of `M`: the supremum of the lengths of `M`-regular sequences in the maximal ideal. -/
noncomputable def depth (A : Type u) [CommRing A] [IsLocalRing A] (M : Type u) [AddCommGroup M]
    [Module A M] : ℕ∞ :=
  ⨆ (rs : List A) (_ : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal A)
    (_ : RingTheory.Sequence.IsRegular M rs), (rs.length : ℕ∞)

/-- `Tor_i^A(k, M)`, as an object of `ModuleCat A`. -/
noncomputable def torRes (A : Type u) [CommRing A] [IsLocalRing A] (M : ModuleCat.{u} A)
    (i : ℕ) : ModuleCat.{u} A :=
  ((Tor (ModuleCat.{u} A) i).obj (ModuleCat.of A (IsLocalRing.ResidueField A))).obj M

/-- Yassemi's width: the least `i` with `Tor_i^A(k, M) ≠ 0` (`⊤` if there is none). -/
noncomputable def width (A : Type u) [CommRing A] [IsLocalRing A] (M : ModuleCat.{u} A) : ℕ∞ :=
  ⨅ (i : ℕ) (_ : ¬ Limits.IsZero (torRes A M i)), (i : ℕ∞)

theorem main :
    ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M],
      -- `j^! 𝓜` has nonzero cohomology exactly in degrees `[depth M, id M]`
      (∀ i : ℕ,
        Nontrivial (Abelian.Ext (ModuleCat.of A (IsLocalRing.ResidueField A)) M i) ↔
          (depth A M ≤ i ∧ ((i : ℕ∞) : WithBot ℕ∞) ≤ injectiveDimension M)) ∧
      -- `L j^* 𝓜` has nonzero cohomology exactly in degrees `[-pd M, -width M]`
      (∀ i : ℕ,
        ¬ Limits.IsZero (torRes A M i) ↔
          (width A M ≤ i ∧ ((i : ℕ∞) : WithBot ℕ∞) ≤ projectiveDimension M)) := by
  sorry

end OMA.S_mo_258652
