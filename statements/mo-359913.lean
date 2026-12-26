import Mathlib

/-!
# The state of art of the singular Levi problem -- and hyperkähler quotients

Source: https://mathoverflow.net/questions/359913

We formalize the hyperkähler and singular-plurisubharmonicity structures central to the
singular Levi problem and the Hitchin–Karlhede–Lindström–Roček (HKLR) construction:
1. On the flat hyperkähler space `ℍⁿ ≅ ℂⁿ × ℂⁿ`, the quaternionic complex structures
   `I, J, K`, metric `g`, Kähler forms `ω_I, ω_J, ω_K`, and `I`-holomorphic symplectic form
   `Ω_I = ω_J + i ω_K` satisfy the quaternionic algebra, `U(1)`-rotation laws
   `λ* ω_I = ω_I`, `λ* Ω_I = λ Ω_I`, and moment-map identity `dμ = ι_φ ω_I`.
2. HKLR strict `J`-plurisubharmonicity: for `ρ = -μ(z, w) = (1/2) ‖w‖²`, the `J`-Levi form
   is strictly positive definite and equals `(1/4) g(v, v)` everywhere, whereas the `I`-Levi
   form `(1/2) ‖v_2‖²` is degenerate on `ℂⁿ × {0}`.
3. Fornæss–Narasimhan holomorphic-curve Laplacian formula: for any holomorphic curve
   `γ : ℂ → ℂᴺ`, the real Laplacian of the standard exhaustion `ρ_N(z) = ∑ ‖z_k‖²` along `γ`
   satisfies `(1/4) Δ(ρ_N ∘ γ)(z₀) = ∑ ‖γ_k'(z₀)‖² ≥ 0`.
4. Compact sublevel exhaustion on every closed complex analytic subset `X ⊆ ℂᴺ`, in
   particular the singular `A₁` hyperkähler quotient `{z ∈ ℂ³ | z₀ z₁ = z₂²}` (whose
   defining equation has vanishing gradient at the singular origin `0`).
5. Sharpness of the Fornæss–Narasimhan criterion versus the naive nonsingular-locus
   condition: on the reduced singular space `X = {(z, w) ∈ ℂ² | z w = 0}`, a function
   agreeing with `‖z‖² + ‖w‖²` on the entire nonsingular locus can violate the
   sub-mean-value / maximum principle along a holomorphic disk through the singularity.
-/

namespace OMA.S_mo_359913

/-- Flat hyperkähler space `ℍⁿ ≅ ℂⁿ × ℂⁿ`. -/
abbrev HKSpace (n : ℕ) : Type := (Fin n → ℂ) × (Fin n → ℂ)

/-- Complex structure `I(z, w) = (i z, i w)` on `ℍⁿ`. -/
def hkI {n : ℕ} (x : HKSpace n) : HKSpace n :=
  (fun k => Complex.I * x.1 k, fun k => Complex.I * x.2 k)

/-- Complex structure `J(z, w) = (-w̄, z̄)` on `ℍⁿ`. -/
def hkJ {n : ℕ} (x : HKSpace n) : HKSpace n :=
  (fun k => -(star (x.2 k)), fun k => star (x.1 k))

/-- Complex structure `K = I ∘ J` on `ℍⁿ`, given by `K(z, w) = (-i w̄, i z̄)`. -/
def hkK {n : ℕ} (x : HKSpace n) : HKSpace n :=
  hkI (hkJ x)

/-- Flat Euclidean inner product `g(u, v) = ∑_k (Re(u₁_k v̄₁_k) + Re(u₂_k v̄₂_k))` on `ℍⁿ`. -/
def hkMetric {n : ℕ} (u v : HKSpace n) : ℝ :=
  ∑ k : Fin n, ((u.1 k * star (v.1 k)).re + (u.2 k * star (v.2 k)).re)

/-- Kähler 2-form `ω_I(u, v) = g(I u, v)`. -/
def omegaI {n : ℕ} (u v : HKSpace n) : ℝ := hkMetric (hkI u) v

/-- Kähler 2-form `ω_J(u, v) = g(J u, v)`. -/
def omegaJ {n : ℕ} (u v : HKSpace n) : ℝ := hkMetric (hkJ u) v

/-- Kähler 2-form `ω_K(u, v) = g(K u, v)`. -/
def omegaK {n : ℕ} (u v : HKSpace n) : ℝ := hkMetric (hkK u) v

/-- `I`-holomorphic symplectic 2-form `Ω_I = ω_J + i ω_K`. -/
def OmegaI {n : ℕ} (u v : HKSpace n) : ℂ :=
  (omegaJ u v : ℂ) + Complex.I * (omegaK u v : ℂ)

/-- HKLR-compatible `U(1)`-action `λ · (z, w) = (z, λ w)` rotating `Ω_I`. -/
def u1Act {n : ℕ} (lam : ℂ) (x : HKSpace n) : HKSpace n :=
  (x.1, fun k => lam * x.2 k)

/-- Infinitesimal generator `φ(z, w) = (0, i w)` of the `U(1)`-action. -/
def u1Vec {n : ℕ} (x : HKSpace n) : HKSpace n :=
  (fun _ => 0, fun k => Complex.I * x.2 k)

/-- Moment map `μ(z, w) = -(1/2) ∑_k ‖w_k‖²` for the `U(1)`-action. -/
noncomputable def hklrMoment {n : ℕ} (x : HKSpace n) : ℝ :=
  -(1 / 2 : ℝ) * ∑ k : Fin n, ‖x.2 k‖ ^ 2

/-- Second directional derivative `d²/dt²|_{t=0} f(x + t • v)`. -/
noncomputable def secondDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x v : E) : ℝ :=
  deriv (deriv (fun t : ℝ => f (x + t • v))) 0

/-- Real Levi form `(1/4) (D²f(x)(v, v) + D²f(x)(J v, J v))` with respect to an almost
complex structure `J`. -/
noncomputable def leviForm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : E → E) (f : E → ℝ) (x v : E) : ℝ :=
  (1 / 4 : ℝ) * (secondDirDeriv f x v + secondDirDeriv f x (J v))

/-- Standard Hermitian quadratic exhaustion `ρ_N(z) = ∑_k ‖z_k‖²` on `ℂᴺ`. -/
noncomputable def stdExhaustion (N : ℕ) (z : Fin N → ℂ) : ℝ :=
  ∑ k : Fin N, ‖z k‖ ^ 2

/-- Real Laplacian `∂_x² u + ∂_y² u` of a real-valued function on `ℂ`. -/
noncomputable def realLaplacian (u : ℂ → ℝ) (z₀ : ℂ) : ℝ :=
  deriv (deriv (fun t : ℝ => u (z₀ + (t : ℂ)))) 0 +
  deriv (deriv (fun t : ℝ => u (z₀ + (t : ℂ) * Complex.I))) 0

/-- The singular `A₁` hyperkähler quotient cone `{z ∈ ℂ³ | z₀ z₁ = z₂²}`. -/
def a1Cone : Set (Fin 3 → ℂ) :=
  {z | z 0 * z 1 = (z 2) ^ 2}

/-- Reduced singular complex space `X_axes = {(z, w) ∈ ℂ² | z w = 0}`. -/
def axesSpace : Set (ℂ × ℂ) :=
  {p | p.1 * p.2 = 0}

/-- Function agreeing with `‖z‖² + ‖w‖²` on the entire nonsingular locus of `axesSpace`
while jumping to `1` at the singular origin `(0, 0)`. -/
noncomputable def naiveBadFn (p : ℂ × ℂ) : ℝ :=
  if p = (0, 0) then 1 else ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

/-- Hyperkähler HKLR strict `J`-plurisubharmonicity, holomorphic-curve Laplacian positivity,
compact sublevel exhaustion on closed singular spaces (`A₁` cone), and failure of the
naive nonsingular-locus condition at singularities. -/
theorem main :
    (∀ (n : ℕ) (x u v : HKSpace n) (lam : ℂ),
      hkI (hkI x) = -x ∧
      hkJ (hkJ x) = -x ∧
      hkK (hkK x) = -x ∧
      hkI (hkJ x) = hkK x ∧
      hkJ (hkI x) = -hkK x ∧
      (‖lam‖ = 1 → omegaI (u1Act lam u) (u1Act lam v) = omegaI u v) ∧
      (‖lam‖ = 1 → OmegaI (u1Act lam u) (u1Act lam v) = lam * OmegaI u v) ∧
      deriv (fun t : ℝ => hklrMoment (x + t • v)) 0 = omegaI (u1Vec x) v) ∧
    (∀ (n : ℕ) (x v : HKSpace n),
      leviForm hkJ (fun y => -hklrMoment y) x v = (1 / 4 : ℝ) * hkMetric v v ∧
      leviForm hkI (fun y => -hklrMoment y) x v = (1 / 2 : ℝ) * ∑ k : Fin n, ‖v.2 k‖ ^ 2 ∧
      (v ≠ 0 → 0 < leviForm hkJ (fun y => -hklrMoment y) x v)) ∧
    (∀ (N : ℕ) (γ : ℂ → Fin N → ℂ),
      (∀ k : Fin N, Differentiable ℂ (fun ζ => γ ζ k)) →
      ∀ z₀ : ℂ,
        (1 / 4 : ℝ) * realLaplacian (fun ζ => stdExhaustion N (γ ζ)) z₀ =
          ∑ k : Fin N, ‖deriv (fun ζ => γ ζ k) z₀‖ ^ 2) ∧
    ((∀ (N : ℕ) (X : Set (Fin N → ℂ)), IsClosed X →
        ∀ R : ℝ, IsCompact {z ∈ X | stdExhaustion N z ≤ R}) ∧
      IsClosed a1Cone ∧
      (0 : Fin 3 → ℂ) ∈ a1Cone ∧
      (∀ v : Fin 3 → ℂ, deriv (fun t : ℝ => (t • v) 0 * (t • v) 1 - ((t • v) 2) ^ 2) 0 = 0)) ∧
    ((∀ p ∈ axesSpace, p ≠ (0, 0) → naiveBadFn p = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∧
      (∀ r : ℝ, 0 < r → r < 1 →
        ∀ ζ : ℂ, ‖ζ‖ = r → (ζ, (0 : ℂ)) ∈ axesSpace ∧ naiveBadFn (ζ, 0) < naiveBadFn (0, 0))) := by
  sorry

end OMA.S_mo_359913
