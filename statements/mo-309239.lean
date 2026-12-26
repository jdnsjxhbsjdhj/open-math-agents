import Mathlib

namespace OMA.S_mo_309239

/-!
# Donaldson-Kronheimer Kuranishi obstruction map: vanishing 1-jet, bracket 2-jet, and gauge equivariance

Source: https://mathoverflow.net/q/309239 (question body quotes Proposition 6.4.3 of
Donaldson-Kronheimer: a holomorphic map psi from a neighborhood of 0 in H^1(End E) to
H^2(End_0 E) vanishing with its derivative at 0, whose 2-jet is the cup-bracket pairing,
equivariant under Aut(E), with zero locus Y = psi^{-1}(0) possibly carrying nilpotent structure).

Formalized here is the exact finite-dimensional matrix-algebra model psi(A) = A^2 (half of
the graded commutator [A, A] = 2 A^2) on M_n(C):
(1) exact vanishing 0-jet and 1-jet at the origin and exact bracket 2-jet:
    psi(0) = 0, d/dt psi(t B)|_{t=0} = 0, and d^2/dt^2 psi(t B)|_{t=0} = 2 B^2;
(2) trace-free target property of the Lie bracket (modeling End_0 E):
    tr(A B - B A) = 0 for all A, B in M_n(C);
(3) exact GL_n(C) gauge equivariance of both psi and the bracket:
    psi(g A g^{-1}) = g psi(A) g^{-1} and [g A g^{-1}, g B g^{-1}] = g [A, B] g^{-1};
(4) concrete nilpotent locus witness in M_2(C): E = [[0, 1], [0, 0]] satisfies E != 0 yet
    psi(t E) = 0 for all t in C (a nonzero tangent vector in the obstructed cone psi^{-1}(0)).

Not formalized: infinite-dimensional Kuranishi slice construction on moduli spaces of
holomorphic vector bundles (Luna etale slice theorem / Donaldson-Kronheimer Prop. 6.4.3).

Credit: @yhay81
-/

def kuranishiPsi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := A * A
def matBracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := A * B - B * A

theorem main : (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n), kuranishiPsi (0 : Matrix (Fin n) (Fin n) ℂ) = 0 ∧ deriv (fun t : ℂ => kuranishiPsi (t • B) i j) 0 = 0 ∧ deriv (deriv (fun t : ℂ => kuranishiPsi (t • B) i j)) 0 = 2 * (B * B) i j) ∧ (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), (matBracket A B).trace = 0) ∧ (∀ (n : ℕ) (A B g : Matrix (Fin n) (Fin n) ℂ), IsUnit g.det → kuranishiPsi (g * A * g⁻¹) = g * kuranishiPsi A * g⁻¹ ∧ matBracket (g * A * g⁻¹) (g * B * g⁻¹) = g * matBracket A B * g⁻¹) ∧ (let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]; E ≠ 0 ∧ ∀ t : ℂ, kuranishiPsi (t • E) = 0) := by sorry

end OMA.S_mo_309239
