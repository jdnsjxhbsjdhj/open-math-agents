import Mathlib

namespace OMA.S_tcs500_4927_a_finite_quantum_gate_set_with_decision

/-- Unitarity predicate for an `N × N` complex matrix (`U† U = I`). -/
def IsUnitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  U.conjTranspose * U = 1

/-- Evaluate a quantum circuit (list of gates) by matrix multiplication. -/
def evalCircuit {N : ℕ} : List (Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ
  | [] => 1
  | U :: rest => U * evalCircuit rest

/-- Born-rule measurement probability `|⟨x | U | x₀⟩|²` of observing basis state `x`
after applying `U` to initial basis state `x₀`. -/
def measProb {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (x₀ x : Fin N) : ℝ :=
  Complex.normSq (U x x₀)

/-- Permutation matrix associated with a classical reversible bijection `σ` on `Fin N`. -/
def permMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if σ j = i then 1 else 0

/-- A matrix is a classical reversible gate if it is a permutation matrix. -/
def IsPermMatrix {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin N), U = permMatrix σ

/-- Acceptance probability of a circuit `U` on an accepting basis subset `Acc ⊆ Fin N`
starting from basis state `x₀`. -/
def acceptProb {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (x₀ : Fin N) (Acc : Finset (Fin N)) : ℝ :=
  ∑ x ∈ Acc, measProb U x₀ x

/-- Bounded-error decision power of a gate-set family `G`: language `L` on inputs `X`
is decided with error at most `1/3` by circuits over `G`. -/
def DecidableByGateSet {X : Type} (dim : X → ℕ)
    (G : ∀ x, Set (Matrix (Fin (dim x)) (Fin (dim x)) ℂ)) (L : X → Prop) : Prop :=
  ∃ (circ : ∀ x, List (Matrix (Fin (dim x)) (Fin (dim x)) ℂ))
    (x₀ : ∀ x, Fin (dim x)) (Acc : ∀ x, Finset (Fin (dim x))),
    (∀ x, ∀ U ∈ circ x, U ∈ G x) ∧
    (∀ x, L x → (2 / 3 : ℝ) ≤ acceptProb (evalCircuit (circ x)) (x₀ x) (Acc x)) ∧
    (∀ x, ¬ L x → acceptProb (evalCircuit (circ x)) (x₀ x) (Acc x) ≤ (1 / 3 : ℝ))

/-- Exact real constant `1 / √2` embedded in `ℂ`. -/
noncomputable def invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

/-- Exact primitive 8th root of unity `e^{iπ/4} = (1 + i) / √2`. -/
noncomputable def zeta8 : ℂ := invSqrt2 * (1 + Complex.I)

/-- Single-qubit Pauli matrices `I, X, Y, Z`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-qubit Hadamard (`H`), phase (`S`), and non-Clifford (`T`) gates. -/
noncomputable def gateH : Matrix (Fin 2) (Fin 2) ℂ :=
  !![invSqrt2, invSqrt2; invSqrt2, -invSqrt2]

def gateS : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.I]

noncomputable def gateT : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, zeta8]

/-- Two-qubit Kronecker product on `Fin 4`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
    B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Two-qubit controlled-NOT (`CNOT`) gate. -/
def gateCNOT : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- Finite set of signed single-qubit Pauli operators `{±1, ±i} · {I, X, Y, Z}`. -/
def IsSignedPauli (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ c ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ),
  ∃ P ∈ ({pauliI, pauliX, pauliY, pauliZ} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
    M = c • P

/-- Binary symplectic representation of an `n`-qubit Pauli operator `(x, z) ∈ 𝔽₂ⁿ × 𝔽₂ⁿ`. -/
abbrev PauliVec (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Symplectic inner product on `𝔽₂²ⁿ` encoding commutativity of `n`-qubit Pauli operators. -/
def sympInner {n : ℕ} (u v : PauliVec n) : ZMod 2 :=
  ∑ i : Fin n, (u.1 i * v.2 i + u.2 i * v.1 i)

/-- Classical Gottesman–Knill symplectic update for Hadamard on qubit `j`. -/
def cliffordH {n : ℕ} (j : Fin n) (u : PauliVec n) : PauliVec n :=
  (Function.update u.1 j (u.2 j), Function.update u.2 j (u.1 j))

/-- Classical Gottesman–Knill symplectic update for Phase `S` on qubit `j`. -/
def cliffordS {n : ℕ} (j : Fin n) (u : PauliVec n) : PauliVec n :=
  (u.1, Function.update u.2 j (u.2 j + u.1 j))

/-- Classical Gottesman–Knill symplectic update for `CNOT` with control `c` and target `t`. -/
def cliffordCNOT {n : ℕ} (c t : Fin n) (u : PauliVec n) : PauliVec n :=
  (Function.update u.1 t (u.1 t + u.1 c), Function.update u.2 c (u.2 c + u.2 t))

/-- Structural theorems on finite quantum gate sets and computational power between P and BQP:
1. Unitary circuits preserve Born probability normalization; gate-set decision power is
   monotone under inclusion; classical reversible (permutation) gate sets generate only
   deterministic `{0, 1}` measurement distributions.
2. The finite Clifford+T gates `{H, S, CNOT, T}` are unitary, and the Clifford generators
   `{H, S, CNOT}` normalize the 1- and 2-qubit Pauli groups.
3. For every `n`, the Gottesman–Knill binary symplectic updates for `H`, `S`, and `CNOT`
   are involutive symplectic automorphisms of `(𝔽₂²ⁿ, sympInner)`, preserving stabilizer
   commutativity.
4. The non-Clifford gate `T` satisfies `T² = S` and `T⁸ = I`, yet `T X T†` is strictly
   outside the signed Pauli group, separating universal `{H, S, CNOT, T}` from the
   classically simulable Clifford subgroup `{H, S, CNOT}`. -/
theorem main :
    (∀ (N : ℕ) (cs : List (Matrix (Fin N) (Fin N) ℂ)),
      (∀ U ∈ cs, IsUnitary U) →
      IsUnitary (evalCircuit cs) ∧
      ∀ x₀ : Fin N, (∀ x, 0 ≤ measProb (evalCircuit cs) x₀ x) ∧
        (∑ x : Fin N, measProb (evalCircuit cs) x₀ x) = 1) ∧
    (∀ (X : Type) (dim : X → ℕ)
      (G₁ G₂ : ∀ x, Set (Matrix (Fin (dim x)) (Fin (dim x)) ℂ)) (L : X → Prop),
      (∀ x, G₁ x ⊆ G₂ x) → DecidableByGateSet dim G₁ L → DecidableByGateSet dim G₂ L) ∧
    (∀ (N : ℕ) (cs : List (Matrix (Fin N) (Fin N) ℂ)),
      (∀ U ∈ cs, IsPermMatrix U) →
      IsPermMatrix (evalCircuit cs) ∧
      ∀ x₀ x : Fin N, measProb (evalCircuit cs) x₀ x = 0 ∨ measProb (evalCircuit cs) x₀ x = 1) ∧
    (IsUnitary gateH ∧ IsUnitary gateS ∧ IsUnitary gateT ∧ IsUnitary gateCNOT ∧
      gateH * pauliX * gateH.conjTranspose = pauliZ ∧
      gateH * pauliZ * gateH.conjTranspose = pauliX ∧
      gateH * pauliY * gateH.conjTranspose = -pauliY ∧
      gateS * pauliX * gateS.conjTranspose = pauliY ∧
      gateS * pauliY * gateS.conjTranspose = -pauliX ∧
      gateS * pauliZ * gateS.conjTranspose = pauliZ ∧
      gateCNOT * kron2 pauliX pauliI * gateCNOT.conjTranspose = kron2 pauliX pauliX ∧
      gateCNOT * kron2 pauliI pauliX * gateCNOT.conjTranspose = kron2 pauliI pauliX ∧
      gateCNOT * kron2 pauliZ pauliI * gateCNOT.conjTranspose = kron2 pauliZ pauliI ∧
      gateCNOT * kron2 pauliI pauliZ * gateCNOT.conjTranspose = kron2 pauliZ pauliZ) ∧
    (∀ (n : ℕ) (j c t : Fin n) (u v : PauliVec n),
      sympInner (cliffordH j u) (cliffordH j v) = sympInner u v ∧
      cliffordH j (cliffordH j u) = u ∧
      sympInner (cliffordS j u) (cliffordS j v) = sympInner u v ∧
      cliffordS j (cliffordS j u) = u ∧
      (c ≠ t →
        sympInner (cliffordCNOT c t u) (cliffordCNOT c t v) = sympInner u v ∧
        cliffordCNOT c t (cliffordCNOT c t u) = u)) ∧
    (gateT * gateT = gateS ∧ gateT ^ 8 = 1 ∧
      ¬ IsSignedPauli (gateT * pauliX * gateT.conjTranspose)) := by
  sorry

end OMA.S_tcs500_4927_a_finite_quantum_gate_set_with_decision
