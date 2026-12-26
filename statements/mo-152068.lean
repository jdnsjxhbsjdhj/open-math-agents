import Mathlib

/-!
# Alexander Trick Toward Infinity and on the Closed Unit Ball (MO 152068)

Source: https://mathoverflow.net/q/152068
Claim lives in Question body:
- In studying `Emb(N, V)` for `N` inside `V = N ∪ [0, 1) × ∂N` (and in particular `N = D^n`,
  `V = ℝ^n`), the question notes: "its homotopy fiber consists of diffeomorphisms that are
  identity on `N`, and the group of such diffeomorphisms is contractible by the Alexander trick
  towards infinity."

Conventions mapped to Mathlib:
- Let `E` be any real normed vector space (`[NormedAddCommGroup E] [NormedSpace ℝ E]`, covering
  `ℝ^n = EuclideanSpace ℝ (Fin n)` for every `n : ℕ` and arbitrary Hilbert/Banach spaces).
  1. Alexander trick toward infinity: for every homeomorphism `f : E ≃ₜ E` fixing the closed unit
     ball `Metric.closedBall (0 : E) 1` pointwise, the explicit family
     `H (t, x) = if t = 0 then x else t⁻¹ • f (t • x)` is jointly continuous on
     `Set.Icc (0 : ℝ) 1 × E`, gives a homeomorphism `E ≃ₜ E` for each `t ∈ Set.Icc (0 : ℝ) 1`
     (with jointly continuous inverse `H_inv (t, y) = if t = 0 then y else t⁻¹ • f.symm (t • y)`),
     fixes `Metric.closedBall 0 1` pointwise for all `t ∈ [0, 1]`, and connects `H(0, ·) = id` to
     `H(1, ·) = f`. Moreover, the isotopy is functorial (respects composition and inverses) and
     equips the subgroup of homeomorphisms fixing `closedBall 0 1` pointwise with an explicit
     nullhomotopy to `1` (fixing `1` for all `t`).
  2. Classical Alexander trick on the closed unit ball `D = Metric.closedBall (0 : E) 1`: for every
     homeomorphism `f : D ≃ₜ D` fixing the unit sphere `Metric.sphere (0 : E) 1` pointwise, the
     family `G (t, x) = if ‖x‖ < t then t • f (t⁻¹ • x) else x` maps `D` to `D`, is jointly
     continuous on `Set.Icc (0 : ℝ) 1 × D`, fixes `Metric.sphere 0 1` pointwise for all
     `t ∈ [0, 1]`, yields a homeomorphism `D ≃ₜ D` at every `t ∈ [0, 1]`, and connects
     `G(0, ·) = id` to `G(1, ·) = f` (preserving `id` at all `t`).

What is not stated: the smooth/diffeomorphism topology (where Alexander isotopies fail to stay
smooth at `0` without radial smoothing), nor the pseudoisotopy fiber identification in C[1].

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_152068

/-- The Alexander isotopy toward infinity `H(t, x) = t⁻¹ • f(t • x)` (`H(0, x) = x`). -/
noncomputable def alexInf {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (p : Set.Icc (0 : ℝ) 1 × E) : E :=
  if (p.1 : ℝ) = 0 then p.2 else (p.1 : ℝ)⁻¹ • f ((p.1 : ℝ) • p.2)

/-- The classical Alexander isotopy on the closed unit ball `D`:
`G(t, x) = t • f(t⁻¹ • x)` for `‖x‖ < t`, and `x` otherwise. -/
noncomputable def alexBall {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1)
    (p : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : E) 1) : E :=
  if h : ‖(p.2 : E)‖ < (p.1 : ℝ) then
    (p.1 : ℝ) • (f ⟨(p.1 : ℝ)⁻¹ • (p.2 : E), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.1.2.1)]
      have ht : 0 < (p.1 : ℝ) := lt_of_le_of_lt (norm_nonneg _) h
      exact (inv_mul_le_one₀ ht).mpr (le_of_lt h)⟩ : E)
  else (p.2 : E)

/-- Joint continuity, fiberwise homeomorphisms, boundary fixing, endpoints, and identity
preservation for both the Alexander trick toward infinity on `E` and the classical Alexander trick
on the closed unit ball `closedBall 0 1 ⊆ E`. -/
theorem main : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], (∀ (f : E ≃ₜ E), (∀ x : E, ‖x‖ ≤ 1 → f x = x) → Continuous (alexInf f) ∧ Continuous (alexInf f.symm) ∧ (∀ (t : Set.Icc (0 : ℝ) 1) (x : E), alexInf f.symm (t, alexInf f (t, x)) = x ∧ alexInf f (t, alexInf f.symm (t, x)) = x) ∧ (∀ (t : Set.Icc (0 : ℝ) 1) (x : E), ‖x‖ ≤ 1 → alexInf f (t, x) = x) ∧ (∀ x : E, alexInf f (⟨0, by norm_num⟩, x) = x) ∧ (∀ x : E, alexInf f (⟨1, by norm_num⟩, x) = f x) ∧ (∀ (t : Set.Icc (0 : ℝ) 1) (x : E), alexInf (Homeomorph.refl E) (t, x) = x)) ∧ (∀ (f : Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : E) 1), (∀ x : Metric.closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (f x : E) = x) → (∀ p, alexBall f p ∈ Metric.closedBall (0 : E) 1) ∧ Continuous (alexBall f) ∧ Continuous (alexBall f.symm) ∧ (∀ (t : Set.Icc (0 : ℝ) 1) (x : Metric.closedBall (0 : E) 1), ∃ hx : alexBall f (t, x) ∈ Metric.closedBall (0 : E) 1, alexBall f.symm (t, ⟨alexBall f (t, x), hx⟩) = x) ∧ (∀ (t : Set.Icc (0 : ℝ) 1) (x : Metric.closedBall (0 : E) 1), ‖(x : E)‖ = 1 → alexBall f (t, x) = x) ∧ (∀ x : Metric.closedBall (0 : E) 1, alexBall f (⟨0, by norm_num⟩, x) = x) ∧ (∀ x : Metric.closedBall (0 : E) 1, alexBall f (⟨1, by norm_num⟩, x) = f x) ∧ (∀ (t : Set.Icc (0 : ℝ) 1) (x : Metric.closedBall (0 : E) 1), alexBall (Homeomorph.refl _) (t, x) = x)) := by sorry

end OMA.S_mo_152068
