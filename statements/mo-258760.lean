import Mathlib

/-!
# When two homeomorphic hypersurfaces have homeomorphic tangent cones?

Source: https://mathoverflow.net/questions/258760
Credit: @SirMacke

Problem B' of the source (homeomorphic hypersurface germs have homeomorphic projectivized tangent
cones) is recalled there as already answered negatively (Fernández de Bobadilla, 2005), and
question 1) ("minimal impositions") is open-ended. We formalize the precise question 2):

Let `f, g : (ℂⁿ, 0) → (ℂ, 0)` be germs of complex analytic functions with isolated singularities
such that `C(V(f), 0)` is a hyperplane, and suppose there is a homeomorphism of germs of pairs
`φ : (ℂⁿ, V(f), 0) → (ℂⁿ, V(g), 0)`. Is it true that
  a) `ℙC(V(f), 0)` and `ℙC(V(g), 0)` have the same homotopy type, or
  b) `C(V(f), 0) ∖ {0}` and `C(V(g), 0) ∖ {0}` have the same homotopy type?

The question asks whether (a) holds or (at least, as a weaker question) (b) holds; we state the
disjunction of the two universal statements.

Conventions.
* `ℂⁿ` is `Fin n → ℂ` (product topology, the usual one).
* As in the P.S. of the source, writing `f = f_m + f_{m+1} + ⋯` with `f_k` homogeneous of degree
  `k` and `f_m ≢ 0`, the tangent cone is `C(V(f), 0) = V(f_m)`. Here `f_k(v) = p k (fun _ => v)`
  for the power series `p` of `f` at `0` (these homogeneous terms are determined by `f`).
* "isolated singularity": `0` is an isolated critical point of `f` (`df ≠ 0` on a punctured
  neighbourhood of `0`).
* A homeomorphism of germs of pairs: open neighbourhoods `U, U'` of `0` and a homeomorphism
  `φ : U ≃ₜ U'` with `φ 0 = 0` and `φ (U ∩ V(f)) = U' ∩ V(g)`.
* `ℙC` is the quotient of `C ∖ {0}` by `v ∼ c • v` (`c ∈ ℂ, c ≠ 0`), with the quotient topology;
  "same homotopy type" is `Nonempty (X ≃ₕ Y)` (`ContinuousMap.HomotopyEquiv`).
-/

namespace OMA.S_mo_258760

open Topology

/-- `C` is the tangent cone `V(f_m)` of `V(f)` at `0`, where `f_m` is the lowest-degree nonzero
homogeneous term of the power series of `f` at `0`. -/
def IsTangentCone {n : ℕ} (f : (Fin n → ℂ) → ℂ) (C : Set (Fin n → ℂ)) : Prop :=
  ∃ p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ, HasFPowerSeriesAt f p 0 ∧
    ∃ m : ℕ, (∀ k < m, ∀ v, p k (fun _ => v) = 0) ∧ (∃ w, p m (fun _ => w) ≠ 0) ∧
      C = {v | p m (fun _ => v) = 0}

/-- `f : (ℂⁿ, 0) → (ℂ, 0)` is an analytic germ with an isolated singularity at `0`. -/
def IsIsolatedSingularityGerm {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ ∀ᶠ x in 𝓝[≠] (0 : Fin n → ℂ), fderiv ℂ f x ≠ 0

/-- A homeomorphism of germs of pairs `(ℂⁿ, V(f), 0) → (ℂⁿ, V(g), 0)`. -/
def GermPairHomeomorphic {n : ℕ} (f g : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (U U' : Set (Fin n → ℂ)) (hU : IsOpen U) (hU' : IsOpen U') (h0 : (0 : Fin n → ℂ) ∈ U)
    (h0' : (0 : Fin n → ℂ) ∈ U') (φ : U ≃ₜ U'),
    φ ⟨0, h0⟩ = ⟨0, h0'⟩ ∧ ∀ x : U, f x = 0 ↔ g (φ x) = 0

/-- The relation `v ∼ c • v` (`c ≠ 0`) on `C ∖ {0}`. -/
def projSetoid {n : ℕ} (C : Set (Fin n → ℂ)) : Setoid ↥(C \ {0}) where
  r x y := ∃ c : ℂ, c ≠ 0 ∧ (y : Fin n → ℂ) = c • (x : Fin n → ℂ)
  iseqv := by
    refine ⟨fun x => ⟨1, one_ne_zero, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨c, hc, h⟩
      exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    · rintro x y z ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      exact ⟨d * c, mul_ne_zero hd hc, by rw [h', h, smul_smul]⟩

/-- The projectivized cone `ℙC = (C ∖ {0}) / ℂˣ`, with the quotient topology. -/
abbrev ProjCone {n : ℕ} (C : Set (Fin n → ℂ)) : Type := Quotient (projSetoid C)

/-- The hypotheses of question 2) of the source. -/
def Hyp {n : ℕ} (f g : (Fin n → ℂ) → ℂ) (Cf Cg : Set (Fin n → ℂ)) : Prop :=
  IsIsolatedSingularityGerm f ∧ IsIsolatedSingularityGerm g ∧
    IsTangentCone f Cf ∧ IsTangentCone g Cg ∧
    (∃ ℓ : (Fin n → ℂ) →L[ℂ] ℂ, ℓ ≠ 0 ∧ Cf = {v | ℓ v = 0}) ∧
    GermPairHomeomorphic f g

theorem main :
    (∀ (n : ℕ) (f g : (Fin n → ℂ) → ℂ) (Cf Cg : Set (Fin n → ℂ)),
      Hyp f g Cf Cg → Nonempty (ContinuousMap.HomotopyEquiv (ProjCone Cf) (ProjCone Cg))) ∨
    (∀ (n : ℕ) (f g : (Fin n → ℂ) → ℂ) (Cf Cg : Set (Fin n → ℂ)),
      Hyp f g Cf Cg → Nonempty (ContinuousMap.HomotopyEquiv ↥(Cf \ {0}) ↥(Cg \ {0}))) := by
  sorry

end OMA.S_mo_258760
