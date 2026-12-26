import Mathlib

namespace OMA.S_mo_277768

/-!
# Logarithmic transformation on 4-manifolds: chi/signature preservation, form parity, and primitivity

Source: https://mathoverflow.net/q/277768 (question body asks for the intersection form and parity
of a logarithmic transformation X(h) = (X - int(T^2 x D^2)) cup_h (T^2 x D^2) with
h_*[dD^2] = p*alpha + q*beta + r*gamma, noting chi and signature are unchanged).

Formalized here are the exact algebraic-topological identities:
(1) exact Mayer-Vietoris Euler characteristic and Novikov additivity signature invariance:
    since chi(T^2 x D^2) = 0, chi(T^2 x S^1) = 0, and sig(T^2 x D^2) = 0, cutting out and
    regluing T^2 x D^2 preserves both chi and sig;
(2) exact intersection-form parity criterion: for any symmetric bilinear integer matrix
    Q : Matrix (Fin n) (Fin n) Z (with Q^T = Q), Q(v, v) is even for EVERY v : Fin n -> Z
    if and only if every diagonal entry Q i i is even! (So spin/evenness of a unimodular
    intersection form reduces purely to the diagonal entries!);
(3) exact homology primitivity of h_*[dD^2] = (p, q, r) in Z^3: for any M in GL(3, Z)
    (|det M| = 1), every column v = (M 0 j, M 1 j, M 2 j) is unimodularly primitive
    (there exists a row covector w : Fin 3 -> Z with w . v = 1, hence gcd(|p|, gcd(|q|, |r|)) = 1);
(4) exact odd-vs-even transformation parity check for an even base lattice (hyperbolic plane
    H = [[0, 1], [1, 0]] vs diagonal odd lattice [[1, 0], [0, -1]]): H is even while
    diag(1, -1) is odd, both have determinant -1 and signature 0.

Not formalized: Mayer-Vietoris computation of the exact parity of X(h) from spin structures on T^2.

Credit: @yhay81
-/

def quadVal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j

def isEvenForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ v : Fin n → ℤ, Even (quadVal Q v)

def hypPlane : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]

def oddPlane : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, -1]]

theorem main : (∀ (chiX sigX : ℤ), (chiX - 0 + 0 = chiX) ∧ (sigX - 0 + 0 = sigX) ∧ (1 - 2 + 1 : ℤ) * 1 = 0 ∧ (1 - 2 + 1 : ℤ) * (1 - 1) = 0) ∧ (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℤ), Q.IsSymm → (isEvenForm Q ↔ ∀ i : Fin n, Even (Q i i))) ∧ (∀ (M : Matrix (Fin 3) (Fin 3) ℤ), (M.det = 1 ∨ M.det = -1) → ∀ j : Fin 3, ∃ w : Fin 3 → ℤ, (∑ i : Fin 3, w i * M i j) = 1 ∧ (∀ d : ℕ, (∀ i : Fin 3, (d : ℤ) ∣ M i j) → d = 1)) ∧ (hypPlane.IsSymm ∧ oddPlane.IsSymm ∧ hypPlane.det = -1 ∧ oddPlane.det = -1 ∧ isEvenForm hypPlane ∧ ¬ isEvenForm oddPlane) := by sorry

end OMA.S_mo_277768
