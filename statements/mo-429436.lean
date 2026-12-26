import Mathlib

namespace OMA.S_mo_429436

/-!
# Complex volume Vol + i CS (mod 2 pi^2 i), mirror obstruction, and SL_2(C) trace identities

Source: https://mathoverflow.net/q/429436 (question body considers complex volume
V(M, rho) = Vol(M, rho) + i * CS(M, rho) (mod 2 * pi^2 * i) for a closed 3-manifold M and
rho : pi_1(M) -> SL_2(C), and notes the orientation-reversal mirror obstruction CS(Mbar) = -CS(M)).

Formalized here are the exact complex-volume, period-invariance, and SL_2(C) character-variety
trace identities:
(1) exact exponential period invariant exp(V / pi) for V = vol + i * cs:
    - invariance under V |-> V + 2 * pi^2 * i * k (k : Z);
    - norm recovers hyperbolic volume: ||exp(V / pi)|| = exp(vol / pi);
    - orientation reversal (vol, cs) |-> (vol, -cs) conjugates V and exp(V / pi);
    - amphicheirality obstruction: if cs == -cs (mod 2 * pi^2), then cs = m * pi^2 for some m : Z
      (so cs not in pi^2 * Z obstructs any orientation-reversing equivalence!);
(2) exact SL_2(C) character-variety trace identities for any A, B in M_2(C) with det A = det B = 1:
    - tr(A^{-1}) = tr(A) (using the explicit adjugate inverse A^{-1} = ![![d, -b], ![-c, a]]);
    - fundamental Fricke trace identity tr(A * B) + tr(A * B^{-1}) = tr(A) * tr(B);
    - commutator trace formula
      tr(A * B * A^{-1} * B^{-1}) = tr(A)^2 + tr(B)^2 + tr(A * B)^2 - tr(A) * tr(B) * tr(A * B) - 2!

Not formalized: hyperbolic 3-manifold volume computations via Bloch-Wigner dilogarithms or
Meyerhoff's interpretation of CS via lengths/torsions of closed geodesics.

Credit: @yhay81
-/

def sl2Inv (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]

theorem main : (∀ (vol cs : ℝ) (k : ℤ), let V : ℂ := (vol : ℂ) + Complex.I * (cs : ℂ); Complex.exp ((V + 2 * (Real.pi : ℂ) ^ 2 * Complex.I * (k : ℂ)) / (Real.pi : ℂ)) = Complex.exp (V / (Real.pi : ℂ)) ∧ ‖Complex.exp (V / (Real.pi : ℂ))‖ = Real.exp (vol / Real.pi) ∧ starRingEnd ℂ V = (vol : ℂ) + Complex.I * ((-cs : ℝ) : ℂ) ∧ ((∃ k : ℤ, cs - (-cs) = 2 * Real.pi ^ 2 * (k : ℝ)) ↔ ∃ m : ℤ, cs = Real.pi ^ 2 * (m : ℝ))) ∧ (∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), A.det = 1 → B.det = 1 → A * sl2Inv A = 1 ∧ (sl2Inv A).trace = A.trace ∧ (A * B).trace + (A * sl2Inv B).trace = A.trace * B.trace ∧ (A * B * sl2Inv A * sl2Inv B).trace = A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2) := by sorry

end OMA.S_mo_429436
