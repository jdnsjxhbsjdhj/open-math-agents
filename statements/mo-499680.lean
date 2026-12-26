import Mathlib

/-!
# Regularity of pseudo-Anosov flows near singular orbits

Source: https://mathoverflow.net/questions/499680

Let `f : Σ → Σ` be a pseudo-Anosov homeomorphism of a closed surface `Σ`, and let `V` be the vector
field on the mapping torus `M_f` generating the suspension flow (with respect to the smooth
structure on `M_f` smoothly extending the regular flat product structure and modeled on `k`-prong
singularities along the singular orbits). Is `V` in the Sobolev space `W^{2, p}(TM_f)` for some
`p ≥ 1`?
-/

namespace OMA.S_mo_499680

open MeasureTheory Filter Topology

/-- Embedding of flat `ℝ²` coordinates `(u₀, u₁)` into `ℂ` as `u₀ + i u₁`. -/
noncomputable def flatToComplex (u : Fin 2 → ℝ) : ℂ :=
  (u 0 : ℂ) + (u 1 : ℂ) * Complex.I

/-- A two-component real coordinate vector `(a, b) : Fin 2 → ℝ`. -/
def vec2 (a b : ℝ) : Fin 2 → ℝ
  | 0 => a
  | 1 => b

/-- A three-component real coordinate vector `(a, b, c) : Fin 3 → ℝ`. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

/-- The local `k`-prong pseudo-Anosov deformation at logarithmic stretch `s ∈ ℝ` in the standard
branched-cover chart `z ∈ ℂ` (satisfying `ζ² = z^k`), lifting the flat stretch
`ζ ↦ cosh(s) ζ + sinh(s) conj(ζ) = e^s Re(ζ) + i e^{-s} Im(ζ)`. -/
noncomputable def prongModel (k : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0
  else
    z * Complex.exp
      (((2 : ℝ) / (k : ℝ) : ℂ) *
        Complex.log
          ((Real.cosh s : ℂ) + (Real.sinh s : ℂ) * (starRingEnd ℂ z / (‖z‖ : ℂ)) ^ k))

/-- A pseudo-Anosov structure on a homeomorphism `f : S ≃ₜ S` of a closed surface `Σ`: stretch
factor `lam > 1`, a finite `f`-invariant singular set `sing` with prong counts `prongs q ≥ 3`,
half-translation charts on `Σ \ sing` in which `f` expands the horizontal foliation by `lam` and
contracts the vertical foliation by `lam⁻¹`, and compatible `k`-prong charts at `sing`. -/
structure IsPseudoAnosov {S : Type} [TopologicalSpace S] (f : S ≃ₜ S) where
  lam : ℝ
  one_lt_lam : 1 < lam
  sing : Set S
  sing_finite : sing.Finite
  sing_inv : ∀ x : S, x ∈ sing ↔ f x ∈ sing
  prongs : S → ℕ
  prongs_ge : ∀ q ∈ sing, 3 ≤ prongs q
  prongs_map : ∀ q ∈ sing, prongs (f q) = prongs q
  regCharts : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))
  reg_disjoint : ∀ φ ∈ regCharts, Disjoint φ.source sing
  reg_cover : ∀ x : S, x ∉ sing → ∃ φ ∈ regCharts, x ∈ φ.source
  reg_trans :
    ∀ φ₁ ∈ regCharts, ∀ φ₂ ∈ regCharts, ∀ x ∈ φ₁.source ∩ φ₂.source,
      ∃ ε₀ ε₁ c₀ c₁ : ℝ, (ε₀ = 1 ∨ ε₀ = -1) ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧
        ∀ᶠ y in 𝓝 x, φ₂ y = vec2 (ε₀ * φ₁ y 0 + c₀) (ε₁ * φ₁ y 1 + c₁)
  reg_map :
    ∀ x : S, x ∉ sing → ∀ φ₁ ∈ regCharts, x ∈ φ₁.source → ∀ φ₂ ∈ regCharts, f x ∈ φ₂.source →
      ∃ ε₀ ε₁ a₀ a₁ : ℝ, (ε₀ = 1 ∨ ε₀ = -1) ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧
        ∀ᶠ y in 𝓝 x, φ₂ (f y) = vec2 (ε₀ * lam * φ₁ y 0 + a₀) (ε₁ * lam⁻¹ * φ₁ y 1 + a₁)
  singChart : S → OpenPartialHomeomorph S ℂ
  singRad : S → ℝ
  sing_mem : ∀ q ∈ sing, q ∈ (singChart q).source
  sing_zero : ∀ q ∈ sing, singChart q q = 0
  sing_target : ∀ q ∈ sing, 0 < singRad q ∧ (singChart q).target = Metric.ball 0 (singRad q)
  sing_isol : ∀ q ∈ sing, (singChart q).source ∩ sing = {q}
  sing_compat :
    ∀ q ∈ sing, ∀ φ ∈ regCharts, ∀ x ∈ (singChart q).source ∩ φ.source,
      ∃ c : ℂ,
        (∀ᶠ y in 𝓝 x, (flatToComplex (φ y) - c) ^ 2 = (singChart q y) ^ prongs q) ∨
        (∀ᶠ y in 𝓝 x, (starRingEnd ℂ (flatToComplex (φ y) - c)) ^ 2 = (singChart q y) ^ prongs q)
  sing_map :
    ∀ q ∈ sing, ∃ j : ℕ, j < prongs q ∧
      ((∀ᶠ y in 𝓝 q,
          singChart (f q) (f y) =
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (prongs q : ℂ)) *
              prongModel (prongs q) (Real.log lam) (singChart q y)) ∨
       (∀ᶠ y in 𝓝 q,
          singChart (f q) (f y) =
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (prongs q : ℂ)) *
              prongModel (prongs q) (Real.log lam) (starRingEnd ℂ (singChart q y))))

/-- The deck equivalence relation `(x, s + 1) ~ (f x, s)` defining the mapping torus `M_f`. -/
def mappingTorusSetoid {S : Type} [TopologicalSpace S] (f : S ≃ₜ S) : Setoid (S × ℝ) where
  r p q := ∃ n : ℤ, q.1 = ((f.toEquiv : Equiv.Perm S) ^ n) p.1 ∧ q.2 = p.2 - (n : ℝ)
  iseqv :=
    { refl := fun p =>
        ⟨0, rfl, ((congrArg (fun u : ℝ => p.2 - u) Int.cast_zero).trans (sub_zero p.2)).symm⟩
      symm := fun {p _} ⟨n, h1, h2⟩ =>
        ⟨-n,
          ((congrArg (⇑((f.toEquiv : Equiv.Perm S) ^ (-n))) h1).trans
            ((Equiv.Perm.mul_apply ((f.toEquiv : Equiv.Perm S) ^ (-n))
              ((f.toEquiv : Equiv.Perm S) ^ n) p.1).symm.trans
              (congrFun (congrArg DFunLike.coe
                ((congrArg (· * ((f.toEquiv : Equiv.Perm S) ^ n))
                  (zpow_neg (f.toEquiv : Equiv.Perm S) n)).trans
                  (inv_mul_cancel ((f.toEquiv : Equiv.Perm S) ^ n)))) p.1))).symm,
          ((congrArg (fun t : ℝ => t - ((-n : ℤ) : ℝ)) h2).trans
            ((congrArg (fun u : ℝ => p.2 - (n : ℝ) - u) (Int.cast_neg n)).trans
              ((sub_neg_eq_add (p.2 - (n : ℝ)) (n : ℝ)).trans
                (sub_add_cancel p.2 (n : ℝ))))).symm⟩
      trans := fun ⟨n, hn1, hn2⟩ ⟨m, hm1, hm2⟩ =>
        ⟨m + n,
          hm1.trans ((congrArg (⇑((f.toEquiv : Equiv.Perm S) ^ m)) hn1).trans
            ((Equiv.Perm.mul_apply ((f.toEquiv : Equiv.Perm S) ^ m)
              ((f.toEquiv : Equiv.Perm S) ^ n) _).symm.trans
              (congrFun (congrArg DFunLike.coe (zpow_add (f.toEquiv : Equiv.Perm S) m n).symm) _))),
          hm2.trans ((congrArg (fun t : ℝ => t - (m : ℝ)) hn2).trans
            ((sub_sub _ (n : ℝ) (m : ℝ)).trans
              (congrArg (fun u : ℝ => _ - u)
                ((add_comm (n : ℝ) (m : ℝ)).trans (Int.cast_add m n).symm))))⟩ }

/-- The mapping torus `M_f = (Σ × ℝ) / ((x, s + 1) ~ (f x, s))` with its quotient topology. -/
abbrev MappingTorus {S : Type} [TopologicalSpace S] (f : S ≃ₜ S) : Type :=
  Quotient (mappingTorusSetoid f)

/-- The unit-speed suspension flow `Φ_r([x, s]) = [x, s + r]` on the mapping torus `M_f`. -/
def suspensionFlow {S : Type} [TopologicalSpace S] (f : S ≃ₜ S) (r : ℝ) :
    MappingTorus f → MappingTorus f :=
  Quotient.lift (fun p : S × ℝ => Quotient.mk (mappingTorusSetoid f) (p.1, p.2 + r))
    (fun _ _ h =>
      Exists.elim h fun n hn =>
        Quotient.sound
          ⟨n, hn.1, (congrArg (fun t : ℝ => t + r) hn.2).trans (sub_add_eq_add_sub _ _ r)⟩)

/-- A `C^∞` atlas of `3`-dimensional charts covering `M`. -/
def IsSmoothAtlas3 {M : Type} [TopologicalSpace M]
    (atlas : Set (OpenPartialHomeomorph M (Fin 3 → ℝ))) : Prop :=
  (∀ m : M, ∃ e ∈ atlas, m ∈ e.source) ∧
  (∀ e₁ ∈ atlas, ∀ e₂ ∈ atlas,
    ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' e₂.source))

/-- The smooth atlas on `M_f` is `C^∞`-compatible with the regular flat product coordinates
`(x, s) ↦ (φ(x)₀, φ(x)₁, s)` on `(Σ \ sing) × ℝ`. -/
def CompatibleWithRegularLocus {S : Type} [TopologicalSpace S] {f : S ≃ₜ S}
    (hf : IsPseudoAnosov f)
    (atlas : Set (OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ))) : Prop :=
  ∀ φ ∈ hf.regCharts, ∀ e ∈ atlas, ∀ (x : S) (s : ℝ),
    x ∈ φ.source → Quotient.mk (mappingTorusSetoid f) (x, s) ∈ e.source →
      ContDiffAt ℝ (⊤ : ℕ∞)
        (fun v : Fin 3 → ℝ =>
          e (Quotient.mk (mappingTorusSetoid f) (φ.symm (vec2 (v 0) (v 1)), v 2)))
        (vec3 (φ x 0) (φ x 1) s) ∧
      ∃ L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
        HasFDerivAt
          (fun v : Fin 3 → ℝ =>
            e (Quotient.mk (mappingTorusSetoid f) (φ.symm (vec2 (v 0) (v 1)), v 2)))
          (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
          (vec3 (φ x 0) (φ x 1) s)

/-- A tangent vector field on `(M, atlas)`, represented in each chart `e ∈ atlas` and transforming
by the Jacobian `D(e₂ ∘ e₁⁻¹)` across chart overlaps. -/
def IsTangentVectorField {M : Type} [TopologicalSpace M]
    (atlas : Set (OpenPartialHomeomorph M (Fin 3 → ℝ)))
    (V : OpenPartialHomeomorph M (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∀ e₁ ∈ atlas, ∀ e₂ ∈ atlas, ∀ m ∈ e₁.source ∩ e₂.source,
    V e₂ (e₂ m) = fderiv ℝ (e₂ ∘ e₁.symm) (e₁ m) (V e₁ (e₁ m))

/-- The tangent vector field `V` infinitesimally generates the flow `Φ` in every chart of `atlas`.
-/
def GeneratesFlow {M : Type} [TopologicalSpace M]
    (atlas : Set (OpenPartialHomeomorph M (Fin 3 → ℝ))) (Φ : ℝ → M → M)
    (V : OpenPartialHomeomorph M (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∀ e ∈ atlas, ∀ m ∈ e.source,
    HasDerivAt (fun r : ℝ => e (Φ r m)) (V e (e m)) 0

/-- The `i`-th coordinate partial derivative `∂_i ψ` on `ℝ³`. -/
noncomputable def coordPartial (i : Fin 3) (ψ : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ ψ v (Pi.single i 1)

/-- Membership of `u : ℝ³ → ℝ` in the Sobolev space `W^{2, p}(U)` on an open domain `U ⊆ ℝ³`:
`u` and its weak first and second partial derivatives belong to `L^p(U)`. -/
def InSobolevW2p (U : Set (Fin 3 → ℝ)) (p : ℝ) (u : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ (g : Fin 3 → (Fin 3 → ℝ) → ℝ) (h : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ),
    MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
    (∀ i : Fin 3, MemLp (g i) (ENNReal.ofReal p) (volume.restrict U)) ∧
    (∀ i j : Fin 3, MemLp (h i j) (ENNReal.ofReal p) (volume.restrict U)) ∧
    (∀ (i : Fin 3) (ψ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        (∫ v in U, u v * coordPartial i ψ v) = -(∫ v in U, g i v * ψ v)) ∧
    (∀ (i j : Fin 3) (ψ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        (∫ v in U, g i v * coordPartial j ψ v) = -(∫ v in U, h i j v * ψ v) ∧
        (∫ v in U, u v * coordPartial i (coordPartial j ψ) v) = ∫ v in U, h i j v * ψ v)

/-- Membership of a tangent vector field `V` in the Sobolev space `W^{2, p}(TM)`: in every chart
`e ∈ atlas` and on every precompact open subset `U ⋐ e.target`, each component of `V` lies in
`W^{2, p}(U)`. -/
def VectorFieldInW2p {M : Type} [TopologicalSpace M]
    (atlas : Set (OpenPartialHomeomorph M (Fin 3 → ℝ)))
    (V : OpenPartialHomeomorph M (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : ℝ) : Prop :=
  ∀ e ∈ atlas, ∀ U : Set (Fin 3 → ℝ),
    IsOpen U → IsCompact (closure U) → closure U ⊆ e.target →
      ∀ a : Fin 3, InSobolevW2p U p (fun v => V e v a)

theorem main :
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S] [Nonempty S]
      (f : S ≃ₜ S) (hf : IsPseudoAnosov f),
      ∃ (atlas : Set (OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ)))
        (V : OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
        IsSmoothAtlas3 atlas ∧
        CompatibleWithRegularLocus hf atlas ∧
        IsTangentVectorField atlas V ∧
        GeneratesFlow atlas (suspensionFlow f) V ∧
        ∃ p : ℝ, 1 ≤ p ∧ VectorFieldInW2p atlas V p := by
  sorry

end OMA.S_mo_499680
