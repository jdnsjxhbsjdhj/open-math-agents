import Mathlib

/-!
# The real (1,1)-classes of a family of ddbar-manifolds form a vector bundle

Source: https://mathoverflow.net/questions/421208
Credit: @Kay0k1

For a holomorphic family of compact ddbar-manifolds over B the post asks whether the union of the
spaces H^{1,1}(X_t, R) is a vector bundle, whether it may be defined as the intersection of F^1 H^2 with
the real cohomology bundle, and whether constancy of dimensions is enough to see this.

Over a small open U in B (an open set of a real normed space E) the bundle of second cohomology groups
is trivialised by Ehresmann's theorem, with constant real structure: the fibre is C^N with real part
R^N.  The steps of the Hodge filtration are smooth subbundles, given by smooth frames f of F^1 and g of
F^2.  The ddbar-property of the fibres gives F^2 inside F^1 and the Hodge decomposition
C^N = F^1 + conj F^2 (direct sum).  Real11 F1 is the space of real vectors in F^1; since they also lie
in conj F^1, these are the real classes of type (1,1).

The theorem says:
1. under these hypotheses the spaces Real11 (F1 t) have, near each point of U, a common rank and a
   smooth frame of real vectors, so they form a smooth subbundle of the trivial bundle R^N;
2. the common rank is a - b, where a = dim F^1 and b = dim F^2;
3. constancy of the dimension of F^1 alone is not enough: for the smooth (indeed linear in t) line
   F^1_t = C (1, t) in C^2, t in C, the space of real vectors in F^1_t has dimension 1 for real t and
   is zero for all other t.
Scope: Ehresmann's theorem, the smoothness of the filtration and the Hodge decomposition of each fibre
enter as the hypotheses describing the local situation; they are not proved here.
-/

namespace OMA.S_mo_421208

/-- Complex conjugation of coordinates. -/
noncomputable def conjV {N : ℕ} (v : Fin N → ℂ) : Fin N → ℂ := fun i => (starRingEnd ℂ) (v i)

/-- The real vector v regarded as a complex vector. -/
noncomputable def toC {N : ℕ} (v : Fin N → ℝ) : Fin N → ℂ := fun i => (v i : ℂ)

/-- The real vectors contained in a complex subspace. -/
noncomputable def Real11 {N : ℕ} (W : Submodule ℂ (Fin N → ℂ)) : Submodule ℝ (Fin N → ℝ) where
  carrier := {v | toC v ∈ W}
  zero_mem' := by
    have : toC (0 : Fin N → ℝ) = 0 := by ext i; simp [toC]
    simp [this]
  add_mem' := by
    intro v w hv hw
    have : toC (v + w) = toC v + toC w := by ext i; simp [toC]
    simp only [Set.mem_setOf_eq, this] at *
    exact W.add_mem hv hw
  smul_mem' := by
    intro c v hv
    have : toC (c • v) = (c : ℂ) • toC v := by ext i; simp [toC]
    simp only [Set.mem_setOf_eq, this] at *
    exact W.smul_mem _ hv

/-- Local description of the Hodge filtration on second cohomology of a family of ddbar-manifolds:
f and g are smooth frames of F^1 and F^2, F^2 lies in F^1, and each vector is uniquely the sum of a
vector of F^1 and the conjugate of a vector of F^2. -/
structure HodgeFamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) (N a b : ℕ)
    (f : Fin a → E → Fin N → ℂ) (g : Fin b → E → Fin N → ℂ) : Prop where
  smooth_f : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) U
  smooth_g : ∀ j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) U
  indep_f : ∀ t ∈ U, LinearIndependent ℂ (fun i => f i t)
  indep_g : ∀ t ∈ U, LinearIndependent ℂ (fun j => g j t)
  le : ∀ t ∈ U, ∀ j, g j t ∈ Submodule.span ℂ (Set.range fun i => f i t)
  hodge : ∀ t ∈ U, IsCompl (Submodule.span ℂ (Set.range fun i => f i t))
    (Submodule.span ℂ (Set.range fun j => conjV (g j t)))

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) (N a b : ℕ)
      (f : Fin a → E → Fin N → ℂ) (g : Fin b → E → Fin N → ℂ), IsOpen U → HodgeFamily U N a b f g →
      (∀ t ∈ U, Module.finrank ℝ (Real11 (Submodule.span ℂ (Set.range fun i => f i t))) + b = a) ∧
      ∀ t₀ ∈ U, ∃ V ⊆ U, IsOpen V ∧ t₀ ∈ V ∧ ∃ e : Fin (a - b) → E → Fin N → ℝ,
        (∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e i) V) ∧
        ∀ t ∈ V, LinearIndependent ℝ (fun i => e i t) ∧
          Submodule.span ℝ (Set.range fun i => e i t) =
            Real11 (Submodule.span ℂ (Set.range fun i => f i t))) ∧
    (∀ t : ℂ, Module.finrank ℂ (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)}) = 1 ∧
      Module.finrank ℝ (Real11 (Submodule.span ℂ {(![1, t] : Fin 2 → ℂ)})) =
        if t.im = 0 then 1 else 0) := by
  sorry

end OMA.S_mo_421208
