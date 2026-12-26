import Mathlib

namespace OMA.S_mo_365272

/-!
# SU(2) Chern-Simons functional: algebraic first variation, su(2) Killing form, and Z-shift invariance

Source: https://mathoverflow.net/q/365272 (question body recalls the Chern-Simons functional
CS(A) = int_Y tr(A ^ dA + (2/3) A ^ A ^ A) for su(2)-connections on a 3-manifold Y and asks
about perturbations beyond Donaldson-Floer holonomy perturbations).

Formalized here are the exact algebraic, Lie-algebraic, and gauge-invariance identities:
(1) exact first variation of the Chern-Simons polynomial CS(A, dA) = tr(A * dA + (2/3) * A^3)
    in M_n(R) (over any Q-algebra / field of characteristic 0): for any perturbation B with
    integrated-by-parts pairing tr(A * dB) = tr(B * dA), the directional derivative at t = 0 of
    t |-> tr((A + t * B) * (dA + t * dB) + (2/3) * (A + t * B)^3) equals
    2 * tr(B * (dA + A * A)) (vanishing for all B iff the curvature F_A = dA + A^2 vanishes!);
(2) exact su(2) basis T_1 = i*sigma_1, T_2 = i*sigma_2, T_3 = i*sigma_3 in M_2(C):
    tracelessness tr(T_a) = 0, skew-Hermiticity T_a^H = -T_a, Lie brackets [T_1, T_2] = 2 * T_3,
    [T_2, T_3] = 2 * T_1, [T_3, T_1] = 2 * T_2, and negative-definite Killing/trace form
    tr(T_a * T_b) = -2 * delta_{ab};
(3) exact circle-valued Chern-Simons gauge invariance: for any integer winding shift k : Z,
    exp(2 * pi * i * (c + k)) = exp(2 * pi * i * c).

Not formalized: Uhlenbeck compactification, infinite-dimensional holonomy perturbations, or
equivariant instanton Floer homology on 3-manifolds.

Credit: @yhay81
-/

noncomputable def csPoly (n : ℕ) (A dA : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * dA + (2 / 3 : ℝ) • (A * A * A))

def su2T1 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, Complex.I], ![Complex.I, 0]]
def su2T2 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, -1], ![1, 0]]
def su2T3 : Matrix (Fin 2) (Fin 2) ℂ := ![![Complex.I, 0], ![0, -Complex.I]]

theorem main : (∀ (n : ℕ) (A dA B dB : Matrix (Fin n) (Fin n) ℝ), Matrix.trace (A * dB) = Matrix.trace (B * dA) → deriv (fun t : ℝ => csPoly n (A + t • B) (dA + t • dB)) 0 = 2 * Matrix.trace (B * (dA + A * A))) ∧ (su2T1.trace = 0 ∧ su2T2.trace = 0 ∧ su2T3.trace = 0 ∧ su2T1.conjTranspose = -su2T1 ∧ su2T2.conjTranspose = -su2T2 ∧ su2T3.conjTranspose = -su2T3) ∧ (su2T1 * su2T2 - su2T2 * su2T1 = (2 : ℂ) • su2T3 ∧ su2T2 * su2T3 - su2T3 * su2T2 = (2 : ℂ) • su2T1 ∧ su2T3 * su2T1 - su2T1 * su2T3 = (2 : ℂ) • su2T2) ∧ ((su2T1 * su2T1).trace = -2 ∧ (su2T2 * su2T2).trace = -2 ∧ (su2T3 * su2T3).trace = -2 ∧ (su2T1 * su2T2).trace = 0 ∧ (su2T2 * su2T3).trace = 0 ∧ (su2T3 * su2T1).trace = 0) ∧ (∀ (c : ℝ) (k : ℤ), Complex.exp (2 * ↑Real.pi * Complex.I * ((c + (k : ℝ) : ℝ) : ℂ)) = Complex.exp (2 * ↑Real.pi * Complex.I * (c : ℂ))) := by sorry

end OMA.S_mo_365272
