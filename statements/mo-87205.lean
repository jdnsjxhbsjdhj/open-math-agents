import Mathlib

/-!
# Symmetries vs. Codimension Bounds for Smooth Isometric Embeddings

Source: https://mathoverflow.net/questions/87205

We establish two complementary results directly addressing how symmetry affects the minimal
Euclidean dimension for smooth isometric embeddings of compact Riemannian manifolds:
1. **Improved upper bound for maximally abelian-symmetric flat tori**: For every dimension
   `m ≥ 1` and every `T^m`-invariant diagonal flat metric `g = ∑ r_j^2 dθ_j^2` (`r_j > 0`) on
   the compact `m`-torus `𝕋^m = (ℝ / 2πℤ)^m`, the explicit map `flatTorusEmbed m r : 𝕋^m → ℝ^{2m}`
   is a `C^∞` isometric embedding into `ℝ^{2m}`, strictly improving the compact Nash bound
   `m * (3 * m + 11) / 2` for every `m ≥ 1`.
2. **Sharp codimension obstruction for `𝕋^2`**: No `C^3` `2π`-biperiodic map `f : ℝ^2 → ℝ^3`
   can be a Riemannian isometric immersion of the flat `2`-torus `𝕋^2` into `ℝ^3`. Thus the
   minimal smooth isometric embedding dimension of the flat `2`-torus is strictly greater than `3`
   and equals `4`.
-/

namespace OMA.S_mo_87205

/-- Standard Euclidean inner product on `ℝ^d = Fin d → ℝ`. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- The explicit `T^m`-equivariant smooth isometric embedding of the flat `m`-torus
`(ℝ / 2πℤ)^m` with radii `r : Fin m → ℝ` into `ℝ^{2m}`. -/
noncomputable def flatTorusEmbed (m : ℕ) (r : Fin m → ℝ) (θ : Fin m → ℝ) : Fin (2 * m) → ℝ :=
  fun k =>
    if k.1 % 2 = 0 then
      r ⟨k.1 / 2, by omega⟩ * Real.cos (θ ⟨k.1 / 2, by omega⟩)
    else
      r ⟨k.1 / 2, by omega⟩ * Real.sin (θ ⟨k.1 / 2, by omega⟩)

/-- Upper bound (`n = 2m < m(3m+11)/2`) for smooth isometric embeddings of `T^m`-symmetric flat
tori into `ℝ^{2m}`, paired with the sharp non-immersion obstruction `𝕋^2 ⊄_{iso, C^3} ℝ^3`. -/
theorem main :
    (∀ (m : ℕ), 1 ≤ m →
      2 * m < m * (3 * m + 11) / 2 ∧
      ∀ r : Fin m → ℝ, (∀ j, 0 < r j) →
        ContDiff ℝ ⊤ (flatTorusEmbed m r) ∧
        (∀ θ φ : Fin m → ℝ,
          flatTorusEmbed m r θ = flatTorusEmbed m r φ ↔
            ∀ j : Fin m, ∃ k : ℤ, θ j - φ j = 2 * Real.pi * k) ∧
        (∀ θ v w : Fin m → ℝ,
          dot (fderiv ℝ (flatTorusEmbed m r) θ v) (fderiv ℝ (flatTorusEmbed m r) θ w) =
            ∑ j : Fin m, (r j) ^ 2 * v j * w j)) ∧
    (∀ f : (Fin 2 → ℝ) → (Fin 3 → ℝ),
      ContDiff ℝ 3 f →
      (∀ x : Fin 2 → ℝ, ∀ k : Fin 2 → ℤ,
        f (fun i => x i + 2 * Real.pi * k i) = f x) →
      ¬ (∀ x v w : Fin 2 → ℝ,
          dot (fderiv ℝ f x v) (fderiv ℝ f x w) = dot v w)) := by
  sorry

end OMA.S_mo_87205
