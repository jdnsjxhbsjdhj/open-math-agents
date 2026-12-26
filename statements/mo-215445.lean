import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Support

/-!
# Applications and main properties of hyperfunctions (`mo-215445`)

A concrete theorem exhibiting an advantage of Sato hyperfunctions over Schwartz
distributions:

1. Define 1D Sato hyperfunctions as the quotient vector space
   $$\mathcal{B}(\mathbb{R}) = \mathcal{O}(\mathbb{C} \setminus \mathbb{R}) / \mathcal{O}(\mathbb{C}),$$
   using `DifferentiableOn ℂ` on `{z : ℂ | z.im ≠ 0}` modulo restrictions of entire functions.
2. Exhibit the explicit hyperfunction $u = [z \mapsto \exp(1/z)] \in \mathcal{B}(\mathbb{R})$,
   which is holomorphic on $\mathbb{C} \setminus \{0\}$ (hence supported at $\{0\}$) and
   nonzero in $\mathcal{B}(\mathbb{R})$.
3. Its canonical residue pairing with any entire function $\varphi$,
   $$\langle u, \varphi \rangle = \sum_{k=0}^\infty \frac{\varphi^{(k)}(0)}{k!\,(k+1)!},$$
   is well-defined and satisfies $\langle u, z^m \rangle = \frac{1}{(m+1)!} \neq 0$ for all $m \in \mathbb{N}$.
4. In contrast, every Schwartz distribution $T$ supported at $\{0\}$ has finite order:
   there exists $N \in \mathbb{N}$ such that for every $m > N$ and every smooth compactly
   supported cutoff $\chi \in C_c^\infty(\mathbb{R})$ equal to $1$ on a neighborhood of $0$,
   $T(x \mapsto \chi(x) x^m) = 0$. Hence no distribution supported at $\{0\}$ can agree with
   $u$ on all monomials $z^m$ (via any cutoff $\chi$).
-/

namespace OMA.S_mo_215445

/-- The slit complex plane $\mathbb{C} \setminus \mathbb{R}$. -/
def slitPlane : Set ℂ := {z : ℂ | z.im ≠ 0}

/-- Functions holomorphic on $\mathbb{C} \setminus \mathbb{R}$ as a `ℂ`-submodule of `ℂ → ℂ`. -/
def OSlit : Submodule ℂ (ℂ → ℂ) where
  carrier := {f : ℂ → ℂ | DifferentiableOn ℂ f slitPlane}
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiableOn_const 0
  smul_mem' c _ hf := hf.const_smul c

/-- Submodule of `OSlit` consisting of functions that extend to an entire function on `ℂ`. -/
def OEntireInSlit : Submodule ℂ OSlit where
  carrier := {f : OSlit | ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z : ℂ, z.im ≠ 0 → f.val z = h z}
  add_mem' := by
    rintro f g ⟨hf, hfd, hfeq⟩ ⟨hg, hgd, hgeq⟩
    refine ⟨hf + hg, hfd.add hgd, fun z hz => ?_⟩
    simp [hfeq z hz, hgeq z hz]
  zero_mem' := ⟨0, differentiable_const 0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨h, hd, heq⟩
    refine ⟨c • h, hd.const_smul c, fun z hz => ?_⟩
    simp [heq z hz]

/-- One-dimensional Sato hyperfunctions $\mathcal{B}(\mathbb{R}) = \mathcal{O}(\mathbb{C}\setminus\mathbb{R})/\mathcal{O}(\mathbb{C})$. -/
abbrev SatoHyperfunction : Type := OSlit ⧸ OEntireInSlit

/-- The canonical quotient projection $\mathcal{O}(\mathbb{C}\setminus\mathbb{R}) \to \mathcal{B}(\mathbb{R})$. -/
noncomputable def toHyperfunction (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f slitPlane) :
    SatoHyperfunction :=
  Submodule.Quotient.mk ⟨f, hf⟩

/-- The defining function $F(z) = \exp(1/z)$ of an infinite-order hyperfunction supported at $0$. -/
noncomputable def expInv (z : ℂ) : ℂ := Complex.exp (1 / z)

/-- The canonical residue pairing of $[\exp(1/z)]$ with a complex function $\varphi$:
    $\operatorname{Res}_{z=0}(\exp(1/z)\,\varphi(z)) = \sum_{k=0}^\infty \frac{\varphi^{(k)}(0)}{k!(k+1)!}$. -/
noncomputable def expInvPairing (φ : ℂ → ℂ) : ℂ :=
  ∑' k : ℕ, (iteratedDeriv k φ 0) / ((k.factorial : ℂ) * ((k + 1).factorial : ℂ))

/-- A complex-valued Schwartz distribution on $\mathbb{R}$ supported at $\{0\}$:
    a `ℂ`-linear functional on $C_c^\infty(\mathbb{R})$ satisfying a finite-order seminorm
    bound on every compact set $K \subseteq \mathbb{R}$ and vanishing on test functions whose
    topological support does not contain $0$. -/
structure DistributionSupportedAtZero where
  toFun : (ℝ → ℂ) → ℂ
  map_add : ∀ φ ψ : ℝ → ℂ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    toFun (φ + ψ) = toFun φ + toFun ψ
  map_smul : ∀ (c : ℂ) (φ : ℝ → ℂ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    toFun (c • φ) = c * toFun φ
  exists_order_bound : ∀ K : Set ℝ, IsCompact K →
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ K →
      ∀ M : ℝ, 0 ≤ M →
      (∀ j : ℕ, j ≤ N → ∀ x ∈ K, ‖iteratedDeriv j φ x‖ ≤ M) →
      ‖toFun φ‖ ≤ C * M
  supp_zero : ∀ φ : ℝ → ℂ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → 0 ∉ tsupport φ → toFun φ = 0

/-- A smooth compactly supported cutoff function equal to $1$ on a neighborhood of $0$. -/
def IsCutoffAtZero (χ : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ ∀ᶠ x in nhds (0 : ℝ), χ x = 1

/-- Main theorem (`mo-215445`): Sato hyperfunctions strictly generalize distributions via the
    explicit example $u = [\exp(1/z)] \in \mathcal{B}(\mathbb{R})$ supported at $\{0\}$.
    1. $\exp(1/z)$ is holomorphic on $\mathbb{C}\setminus\{0\}$ and hence on $\mathbb{C}\setminus\mathbb{R}$.
    2. Its class $u$ in $\mathcal{B}(\mathbb{R})$ is nonzero (cannot extend to an entire function).
    3. For every $m \in \mathbb{N}$, its residue pairing with $z^m$ is $\frac{1}{(m+1)!} \neq 0$.
    4. By contrast, every distribution $T$ supported at $\{0\}$ has a finite order $N \in \mathbb{N}$
       such that $T(x \mapsto \chi(x) x^m) = 0$ for all $m > N$ and every smooth cutoff $\chi$ near $0$.
    5. Consequently, no distribution supported at $\{0\}$ agrees with $u$ on all monomials. -/
theorem main :
    (DifferentiableOn ℂ expInv {z : ℂ | z ≠ 0}) ∧
    (∃ hf : DifferentiableOn ℂ expInv slitPlane, toHyperfunction expInv hf ≠ 0) ∧
    (∀ m : ℕ, expInvPairing (fun z : ℂ => z ^ m) = 1 / ((m + 1).factorial : ℂ) ∧
      expInvPairing (fun z : ℂ => z ^ m) ≠ 0) ∧
    (∀ T : DistributionSupportedAtZero,
      ∃ N : ℕ, ∀ m : ℕ, N < m → ∀ χ : ℝ → ℂ, IsCutoffAtZero χ →
        T.toFun (fun x : ℝ => χ x * (x : ℂ) ^ m) = 0) ∧
    (¬ ∃ (T : DistributionSupportedAtZero) (χ : ℝ → ℂ),
      IsCutoffAtZero χ ∧
      ∀ m : ℕ, T.toFun (fun x : ℝ => χ x * (x : ℂ) ^ m) = expInvPairing (fun z : ℂ => z ^ m)) := by
  sorry

end OMA.S_mo_215445
