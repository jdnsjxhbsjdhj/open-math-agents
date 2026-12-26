import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# From a spherical function to the K-finite module

Source: https://mathoverflow.net/questions/351596 (ronggang, CC BY-SA)
Credit: @PianothShaveck

The question asks for the history and relation of two approaches.
See R. P. Langlands, Harish-Chandra (1923-1983), in particular his
discussion of [1951a] and [1958a,b]. The early study of multiplicities
and infinitesimal characters led to studying the Lie algebra together
with K on K-finite vectors. The spherical papers studied the part of
harmonic analysis involving the trivial K-type on both sides, in the
course of finding the Plancherel measure. Thus the approaches overlap
but the spherical one does not require us to forget the infinitesimal
action. For the wider relation beyond spherical representations see
Yu. A. Neretin, K-Finite Matrix Elements of Irreducible Harish-Chandra
Modules are Hypergeometric Functions (2007).

Here is the concrete bridge. In a spherical representation take a
K-fixed vector v and a K-invariant functional l with l(v)=1. Its
spherical function determines a function model of the irreducible
(g,K)-module: close this one function under linear combinations,
right K-translations and right differentiation. The coefficient map
identifies the whole K-finite module with exactly this space, respecting
both actions. In particular this describes what information the two
pictures share. Representations without K-fixed vectors do not supply
such a normalized function.

We use only the analytic hypotheses needed for this argument. For a
real reductive group take K maximal compact and the one-parameter
subgroups exp(tX) indexed by real Lie algebra elements X. Since the
spaces are complex, stability under these derivatives gives stability
under the complexified Lie algebra. No classification theorem is needed.
-/

namespace OMA.S_mo_351596

noncomputable section

variable {G E J : Type} [Group G] [NormedAddCommGroup E] [NormedSpace ℂ E]

def coeff (π : G →* (E →L[ℂ] E)) (l : E →L[ℂ] ℂ) : E →ₗ[ℂ] (G → ℂ) where
  toFun x g := l (π g x)
  map_add' x y := by ext g; simp
  map_smul' c x := by ext g; simp

def stable (K : Subgroup G) (γ : J → Multiplicative ℝ →* G)
    (W : Submodule ℂ (G → ℂ)) : Prop :=
  (∀ f ∈ W, ∀ k ∈ K, (fun g => f (g * k)) ∈ W) ∧
  (∀ f ∈ W, ∀ j, (fun g => deriv (fun t : ℝ => f (g * γ j (.ofAdd t))) 0) ∈ W)

def invariant (π : G →* (E →L[ℂ] E)) (K : Subgroup G)
    (D : J → E → E) (U : Submodule ℂ E) : Prop :=
  (∀ x ∈ U, ∀ k ∈ K, π k x ∈ U) ∧ (∀ x ∈ U, ∀ j, D j x ∈ U)

theorem main : ∀ (π : G →* (E →L[ℂ] E)) (K : Subgroup G)
    (γ : J → Multiplicative ℝ →* G) (D : J → E → E) (V : Submodule ℂ E)
    (hfin : ∀ x, x ∈ V ↔ FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : K => π k x)))
    (hd : ∀ x ∈ V, ∀ j, HasDerivAt (fun t : ℝ => π (γ j (.ofAdd t)) x) (D j x) 0)
    (hinv : invariant π K D V)
    (hirr : ∀ U : Submodule ℂ E, U ≤ V → invariant π K D U → U = ⊥ ∨ U = V)
    (v : E) (l : E →L[ℂ] ℂ) (hv : ∀ k ∈ K, π k v = v)
    (hl : ∀ k ∈ K, ∀ x, l (π k x) = l x) (hn : l v = 1),
    let C := coeff π l
    (∀ g k k' : G, k ∈ K → k' ∈ K → C v (k * g * k') = C v g) ∧
    Set.InjOn C (V : Set E) ∧
    (∀ x ∈ V, (∀ k ∈ K, ∀ g, C (π k x) g = C x (g * k)) ∧
      ∀ j g, C (D j x) g = deriv (fun t : ℝ => C x (g * γ j (.ofAdd t))) 0) ∧
    IsLeast {W : Submodule ℂ (G → ℂ) | C v ∈ W ∧ stable K γ W} (V.map C) := by
  sorry

end

end OMA.S_mo_351596
