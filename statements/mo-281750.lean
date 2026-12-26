import Mathlib

/-!
# Extensions of Fried's Theorem: Surface bundles over Circles and Flows on 3-Manifolds

Source: https://mathoverflow.net/questions/281750

We formalize the four foundational structures connecting Thurston's fibered-face polytope,
Fried's suspension-flow cross-section theory on mapping tori with boundary/punctures,
pseudo-Anosov monodromy stretch factors, and Mosher's branched surface carrying theorem:
1. Polyhedral Thurston norm `x(α) = max_{v ∈ V} ⟨v, α⟩` for a nonempty symmetric finite
   set `V ⊂ ℤᵈ` of dual vertices: non-negativity, symmetry, positive homogeneity, triangle
   inequality, convexity and strict linearity on open face cones, and exact realization of
   the Whitehead-link Thurston norm `x(a, b) = |a| + |b|`.
2. Fried suspension flow on the mapping torus `M_φ = (S × ℝ) / ((x, t) ~ (φ^k x, t - k))`
   for any surface/space `S` (possibly with boundary or punctures) and monodromy bijection
   `φ`: flow group law and exact first-return and `k`-th return maps `Φ_k([x, 0]) = [φ^k x, 0]`.
3. Hyperbolic (pseudo-Anosov) monodromy `A ∈ SL₂(ℤ)` (`tr(A) > 2`) on the punctured torus
   `T² \ {0}`: induced bijection preserving the puncture, stretch factor `λ > 1` with
   `λ + λ⁻¹ = tr(A)`, and explicit unstable/stable eigenvectors with eigenvalues `λ` and `λ⁻¹`.
4. Mosher's branched surface carrying theorem for the Whitehead-link fibered face
   `σ = {a > 0, b > 0, a + b = 1}`: a 4-sector, 2-switch branched surface whose strictly
   positive switch-consistent integer weight vectors carry every integral class in the open
   fibered cone `int(cone(σ))` with exact Thurston-norm-minimizing Euler characteristic
   `-χ(S_w) = x([S_w])`.
-/

namespace OMA.S_mo_281750

/-- Pairing `⟨v, α⟩ = ∑ i, v i * α i` between an integral dual vector and a real cohomology class. -/
def intRealDot {d : ℕ} (v : Fin d → ℤ) (α : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (v i : ℝ) * α i

/-- Polyhedral Thurston seminorm `x_V(α) = max_{v ∈ V} ⟨v, α⟩` determined by a nonempty
finite set `V ⊂ ℤᵈ` of dual polytope vertices. -/
noncomputable def thurstonNorm {d : ℕ} (V : Finset (Fin d → ℤ)) (hV : V.Nonempty)
    (α : Fin d → ℝ) : ℝ :=
  V.sup' hV (fun v => intRealDot v α)

/-- Symmetry of the dual vertex set: `v ∈ V → -v ∈ V`. -/
def isSymmetricVerts {d : ℕ} (V : Finset (Fin d → ℤ)) : Prop :=
  ∀ v ∈ V, (-v) ∈ V

/-- Open cone over the top-dimensional face dual to `v₀ ∈ V`. -/
def faceCone {d : ℕ} (V : Finset (Fin d → ℤ)) (v₀ : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {α | ∀ v ∈ V, v ≠ v₀ → intRealDot v α < intRealDot v₀ α}

/-- Dual vertex set `{ (±1, ±1) }` of the Whitehead-link Thurston norm polytope. -/
def whiteheadDualVerts : Finset (Fin 2 → ℤ) :=
  {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}

/-- Equivalence relation `(x, t) ~ (φ^k x, t - k)` defining the mapping torus of `φ`. -/
def mappingTorusSetoid {S : Type*} (φ : Equiv.Perm S) : Setoid (S × ℝ) where
  r p q := ∃ k : ℤ, (φ ^ k) p.1 = q.1 ∧ p.2 - (k : ℝ) = q.2
  iseqv :=
    { refl := fun p => ⟨0, by simp, by simp⟩
      symm := fun {p q} ⟨k, h1, h2⟩ => ⟨-k, by
        rw [← h1, ← Equiv.Perm.mul_apply, ← zpow_add]; simp, by push_cast; linarith⟩
      trans := fun {p q r} ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ => ⟨k₁ + k₂, by
        rw [add_comm, zpow_add, Equiv.Perm.mul_apply, h1, h3], by push_cast; linarith⟩ }

/-- The mapping torus `M_φ = (S × ℝ) / ~_φ`. -/
def MappingTorus {S : Type*} (φ : Equiv.Perm S) : Type _ :=
  Quotient (mappingTorusSetoid φ)

/-- Canonical inclusion of the fiber cross-section `S → M_φ`, `x ↦ [(x, 0)]`. -/
def sectionPt {S : Type*} (φ : Equiv.Perm S) (x : S) : MappingTorus φ :=
  Quotient.mk (mappingTorusSetoid φ) (x, 0)

/-- The Fried suspension flow `Φ_s([(x, t)]) = [(x, t + s)]` on `M_φ`. -/
def suspFlow {S : Type*} (φ : Equiv.Perm S) (s : ℝ) : MappingTorus φ → MappingTorus φ :=
  Quotient.lift (fun p => Quotient.mk (mappingTorusSetoid φ) (p.1, p.2 + s)) (by
    intro p q ⟨k, h1, h2⟩
    apply Quotient.sound
    exact ⟨k, h1, by linarith⟩)

/-- Real 2-torus `T² = ℝ² / ℤ²`. -/
def torusSetoid : Setoid (ℝ × ℝ) where
  r p q := ∃ m n : ℤ, p.1 - q.1 = (m : ℝ) ∧ p.2 - q.2 = (n : ℝ)
  iseqv :=
    { refl := fun _ => ⟨0, 0, by simp, by simp⟩
      symm := fun ⟨m, n, h1, h2⟩ => ⟨-m, -n, by push_cast; linarith, by push_cast; linarith⟩
      trans := fun ⟨m₁, n₁, h1, h2⟩ ⟨m₂, n₂, h3, h4⟩ =>
        ⟨m₁ + m₂, n₁ + n₂, by push_cast; linarith, by push_cast; linarith⟩ }

/-- The 2-torus `T² = (ℝ × ℝ) / ℤ²`. -/
def Torus2 : Type := Quotient torusSetoid

/-- The puncture (origin) `0 ∈ T²`. -/
def torusOrigin : Torus2 := Quotient.mk torusSetoid (0, 0)

/-- The punctured 2-torus `T² \ {0}`. -/
def PuncturedTorus : Type := {p : Torus2 // p ≠ torusOrigin}

/-- Linear action of an integer `2 × 2` matrix `(a, b; c, d)` on `ℝ × ℝ`. -/
def matAct (a b c d : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((a : ℝ) * p.1 + (b : ℝ) * p.2, (c : ℝ) * p.1 + (d : ℝ) * p.2)

/-- Stretch factor (pseudo-Anosov dilatation) `λ = ((a + d) + √((a + d)² - 4)) / 2`
for a hyperbolic matrix in `SL₂(ℤ)`. -/
noncomputable def stretchFactor (a d : ℤ) : ℝ :=
  (((a + d : ℤ) : ℝ) + Real.sqrt ((((a + d : ℤ) : ℝ) ^ 2) - 4)) / 2

/-- Switch equations for the 4-sector, 2-switch Mosher branched surface of the
Whitehead-link fibered face: `w₀ + w₁ = w₂` and `w₂ = w₀ + w₃`. -/
def switchConsistent (w : Fin 4 → ℕ) : Prop :=
  w 0 + w 1 = w 2 ∧ w 2 = w 0 + w 3

/-- Homology class `[S_w] = (w₀, w₁) ∈ ℤ²` carried by weight vector `w`. -/
def carriedClass (w : Fin 4 → ℕ) : Fin 2 → ℤ :=
  ![(w 0 : ℤ), (w 1 : ℤ)]

/-- Real homology class carried by weight vector `w`. -/
def carriedClassReal (w : Fin 4 → ℕ) : Fin 2 → ℝ :=
  fun i => (carriedClass w i : ℝ)

/-- Euler characteristic `χ(S_w) = -w₂` of the carried surface (trunk sector `e₂`
has `χ = -1`, remaining annulus sectors have `χ = 0`). -/
def carriedEulerChar (w : Fin 4 → ℕ) : ℤ :=
  -(w 2 : ℤ)

/-- Thurston norm polytope and fibered-face cones, Fried suspension flow return maps,
hyperbolic punctured-torus monodromy stretch factors, and Mosher's branched surface
carrying the entire open fibered face cone. -/
theorem main :
    (∀ (d : ℕ) (V : Finset (Fin d → ℤ)) (hV : V.Nonempty),
      isSymmetricVerts V →
      (∀ α, 0 ≤ thurstonNorm V hV α) ∧
      (∀ α, thurstonNorm V hV (-α) = thurstonNorm V hV α) ∧
      (∀ (c : ℝ) α, 0 ≤ c → thurstonNorm V hV (c • α) = c * thurstonNorm V hV α) ∧
      (∀ α β, thurstonNorm V hV (α + β) ≤ thurstonNorm V hV α + thurstonNorm V hV β) ∧
      (∀ v₀ ∈ V, Convex ℝ (faceCone V v₀) ∧
        ∀ α ∈ faceCone V v₀, thurstonNorm V hV α = intRealDot v₀ α)) ∧
    ((∀ α : Fin 2 → ℝ,
        thurstonNorm whiteheadDualVerts (by simp [whiteheadDualVerts]) α = |α 0| + |α 1|) ∧
      (∀ α : Fin 2 → ℝ,
        α ∈ faceCone whiteheadDualVerts ![1, 1] ↔ 0 < α 0 ∧ 0 < α 1)) ∧
    (∀ (S : Type) (φ : Equiv.Perm S),
      (∀ p : MappingTorus φ, suspFlow φ 0 p = p) ∧
      (∀ s₁ s₂ : ℝ, ∀ p : MappingTorus φ, suspFlow φ s₁ (suspFlow φ s₂ p) = suspFlow φ (s₁ + s₂) p) ∧
      (∀ (k : ℤ) (x : S), suspFlow φ (k : ℝ) (sectionPt φ x) = sectionPt φ ((φ ^ k) x))) ∧
    (∀ (a b c d : ℤ), a * d - b * c = 1 → 2 < a + d →
      (∃ ψ : Equiv.Perm PuncturedTorus,
        ∀ p : ℝ × ℝ, (hq : Quotient.mk torusSetoid p ≠ torusOrigin) →
          (ψ ⟨Quotient.mk torusSetoid p, hq⟩).1 = Quotient.mk torusSetoid (matAct a b c d p)) ∧
      1 < stretchFactor a d ∧
      stretchFactor a d + (stretchFactor a d)⁻¹ = ((a + d : ℤ) : ℝ) ∧
      (∃ v_u : ℝ × ℝ, v_u ≠ (0, 0) ∧
        matAct a b c d v_u = (stretchFactor a d * v_u.1, stretchFactor a d * v_u.2)) ∧
      (∃ v_s : ℝ × ℝ, v_s ≠ (0, 0) ∧
        matAct a b c d v_s = ((stretchFactor a d)⁻¹ * v_s.1, (stretchFactor a d)⁻¹ * v_s.2))) ∧
    ((∀ w : Fin 4 → ℕ, switchConsistent w →
        (-(carriedEulerChar w : ℝ) =
          thurstonNorm whiteheadDualVerts (by simp [whiteheadDualVerts]) (carriedClassReal w)) ∧
        ((∀ i : Fin 4, 0 < w i) ↔
          carriedClassReal w ∈ faceCone whiteheadDualVerts ![1, 1])) ∧
      (∀ α : Fin 2 → ℤ,
        (fun i => (α i : ℝ)) ∈ faceCone whiteheadDualVerts ![1, 1] →
        ∃ w : Fin 4 → ℕ, switchConsistent w ∧ (∀ i : Fin 4, 0 < w i) ∧
          carriedClass w = α ∧
          -(carriedEulerChar w : ℝ) =
            thurstonNorm whiteheadDualVerts (by simp [whiteheadDualVerts]) (fun i => (α i : ℝ)))) := by
  sorry

end OMA.S_mo_281750
