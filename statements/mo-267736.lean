import Mathlib

namespace OMA.S_mo_267736

/-!
# Aomoto complex (A_eta, eta * -): differential, resonance criterion, and Koszul acyclicity

Source: https://mathoverflow.net/q/267736 (question body recalls that multiplication by an odd-
degree class eta in a graded-commutative algebra makes H^*(X) a cochain complex A_eta called the
Aomoto complex, defines the resonance variety V = {alpha in H^1 | H^1(A_alpha) != 0}, and asks for
geometric interpretations of H^*(A_theta) and H^*(A_{d omega}) on LCK manifolds).

Formalized here are the exact algebraic and Koszul-acyclicity identities of Aomoto complexes:
(1) exact Aomoto differential for any square-zero element eta (eta * eta = 0) in any associative
    ring A: left multiplication d_eta(x) = eta * x satisfies d_eta(d_eta(x)) = 0 (hence
    range d_eta <= ker d_eta), and if eta is odd-graded-commutative (eta * eta = 0 from
    2 != 0 and eta * eta = -(eta * eta)), then d_eta^2 = 0 holds automatically;
(2) exact resonance-variety criterion for H^1(A_alpha) != 0: given a skew-symmetric wedge pairing
    w : H1 ->_K H1 ->_K H2, alpha has a nonzero H^1-cohomology class (ker d_alpha not contained
    in span {alpha}) iff there exists beta in H1 such that w alpha beta = 0 and beta is not a
    scalar multiple of alpha;
(3) exact acyclicity of the Koszul/Aomoto complex on the 3-dimensional exterior algebra
    Lambda^*(K^3) (explicitly modeled as K x (Fin 3 -> K) x (Fin 3 -> K) x K with exterior
    product by any nonzero 1-form alpha : Fin 3 -> K): d_alpha^2 = 0 at every degree, and
    H^k(A_alpha) = 0 for all k = 0, 1, 2, 3 (via an explicit contracting homotopy i_v with
    dot v alpha = 1!).

Not formalized: geometric interpretations of Aomoto cohomology H^*(A_theta) for locally
conformally Kahler manifolds or tangent-cone theorem V = TC_1(R).

Credit: @yhay81
-/

universe u v

def aomoto0 {K : Type u} [CommRing K] (α : Fin 3 → K) (c : K) : Fin 3 → K :=
  fun i => α i * c

def aomoto1 {K : Type u} [CommRing K] (α x : Fin 3 → K) : Fin 3 → K :=
  ![α 1 * x 2 - α 2 * x 1, α 2 * x 0 - α 0 * x 2, α 0 * x 1 - α 1 * x 0]

def aomoto2 {K : Type u} [CommRing K] (α y : Fin 3 → K) : K :=
  α 0 * y 0 + α 1 * y 1 + α 2 * y 2

theorem main : (∀ (K : Type u) [Field K] (A : Type v) [Ring A] [Algebra K A] (η : A), (2 : K) ≠ 0 → η * η = -(η * η) → η * η = 0 ∧ ∀ x : A, η * (η * x) = 0) ∧ (∀ (K : Type u) [Field K] (H1 H2 : Type v) [AddCommGroup H1] [Module K H1] [AddCommGroup H2] [Module K H2] (w : H1 →ₗ[K] H1 →ₗ[K] H2) (α : H1), (∀ u : H1, w u u = 0) → (¬(LinearMap.ker (w α) ≤ Submodule.span K {α}) ↔ ∃ β : H1, w α β = 0 ∧ ∀ c : K, β ≠ c • α)) ∧ (∀ (K : Type u) [Field K] (α : Fin 3 → K), (∀ c : K, aomoto1 α (aomoto0 α c) = 0) ∧ (∀ x : Fin 3 → K, aomoto2 α (aomoto1 α x) = 0) ∧ (α ≠ 0 → (∀ c : K, aomoto0 α c = 0 → c = 0) ∧ (∀ x : Fin 3 → K, aomoto1 α x = 0 → ∃ c : K, x = aomoto0 α c) ∧ (∀ y : Fin 3 → K, aomoto2 α y = 0 → ∃ x : Fin 3 → K, y = aomoto1 α x) ∧ (∀ z : K, ∃ y : Fin 3 → K, z = aomoto2 α y))) := by sorry

end OMA.S_mo_267736
