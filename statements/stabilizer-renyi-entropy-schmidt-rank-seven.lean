import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven

/-- Single-qubit Pauli phase on basis state `|b⟩`: `0=I, 1=X, 2=Y, 3=Z`. -/
def pauliPhase (p : Fin 4) (b : Bool) : ℂ :=
  match p with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => if b then -Complex.I else Complex.I
  | ⟨3, _⟩ => if b then -1 else 1

/-- Whether single-qubit Pauli `p` flips the basis bit (`X` or `Y`). -/
def pauliFlips (p : Fin 4) : Bool :=
  p.val == 1 || p.val == 2

/-- Action of a bipartite Pauli string `(P_A, P_B)` on `((Fin nA → Bool) × (Fin nB → Bool)) → ℂ`. -/
def applyBipPauli {nA nB : ℕ}
    (PA : Fin nA → Fin 4) (PB : Fin nB → Fin 4)
    (ψ : (Fin nA → Bool) × (Fin nB → Bool) → ℂ) :
    (Fin nA → Bool) × (Fin nB → Bool) → ℂ :=
  fun (yA, yB) =>
    let xA : Fin nA → Bool := fun i => xor (yA i) (pauliFlips (PA i))
    let xB : Fin nB → Bool := fun j => xor (yB j) (pauliFlips (PB j))
    (∏ i : Fin nA, pauliPhase (PA i) (xA i)) *
    (∏ j : Fin nB, pauliPhase (PB j) (xB j)) *
    ψ (xA, xB)

/-- Stabilizer purity `F₂(ψ) = 2^{-(nA+nB)} ∑_{P ∈ 𝒫_N} |⟨ψ|P|ψ⟩|⁴`. -/
noncomputable def stabilizerPurity {nA nB : ℕ}
    (ψ : (Fin nA → Bool) × (Fin nB → Bool) → ℂ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ (nA + nB)) *
    ∑ PA : Fin nA → Fin 4, ∑ PB : Fin nB → Fin 4,
      (Complex.normSq
        (∑ xy : (Fin nA → Bool) × (Fin nB → Bool),
          starRingEnd ℂ (ψ xy) * applyBipPauli PA PB ψ xy)) ^ 2

/-- Binary encoding of `j ∈ {0, …, 6}` on `n` qubits (`n ≥ 3`). -/
def binBasis (n : ℕ) (j : Fin 7) : Fin n → Bool :=
  fun k => j.val.testBit k.val

/-- Ordered computational-basis Schmidt-rank-7 state `|ψ_CB⟩ = ∑_{j=0}^6 μ_j |j⟩_A ⊗ |j⟩_B`. -/
def psiCB (nA nB : ℕ) (μ : Fin 7 → ℝ) : (Fin nA → Bool) × (Fin nB → Bool) → ℂ :=
  fun (xA, xB) =>
    ∑ j : Fin 7,
      if xA = binBasis nA j ∧ xB = binBasis nB j then (μ j : ℂ) else 0

/-- Action of a local unitary `U_A ⊗ U_B` on a bipartite state. -/
def applyLocalUnitary {nA nB : ℕ}
    (UA : Matrix (Fin nA → Bool) (Fin nA → Bool) ℂ)
    (UB : Matrix (Fin nB → Bool) (Fin nB → Bool) ℂ)
    (ψ : (Fin nA → Bool) × (Fin nB → Bool) → ℂ) :
    (Fin nA → Bool) × (Fin nB → Bool) → ℂ :=
  fun (xA, xB) =>
    ∑ yA : Fin nA → Bool, ∑ yB : Fin nB → Bool, UA xA yA * UB xB yB * ψ (yA, yB)

/-- A finite complex matrix `U` is unitary iff `U U† = I` (equivalent to `U† U = I` in finite dim). -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  ∀ x y : ι, ∑ z : ι, U x z * starRingEnd ℂ (U y z) = if x = y then 1 else 0

/-- Conjecture (Schmidt rank-7 case of Conjecture 1 / Open Quantum Problems E27):
the ordered computational-basis representative maximizes stabilizer purity `F₂` (equivalently
minimizes stabilizer Rényi-2 entropy `M₂`) over all local unitaries `U_A ⊗ U_B`. -/
theorem main :
    ∀ (nA nB : ℕ), 3 ≤ nA → 3 ≤ nB →
      ∀ (μ : Fin 7 → ℝ),
        (∀ j : Fin 7, 0 < μ j) →
        (∀ i j : Fin 7, i ≤ j → μ j ≤ μ i) →
        (∑ j : Fin 7, (μ j) ^ 2 = 1) →
        ∀ (UA : Matrix (Fin nA → Bool) (Fin nA → Bool) ℂ)
          (UB : Matrix (Fin nB → Bool) (Fin nB → Bool) ℂ),
          IsUnitary UA →
          IsUnitary UB →
          stabilizerPurity (applyLocalUnitary UA UB (psiCB nA nB μ)) ≤
            stabilizerPurity (psiCB nA nB μ) := by
  sorry

end OMA.S_stabilizer_renyi_entropy_schmidt_rank_seven
