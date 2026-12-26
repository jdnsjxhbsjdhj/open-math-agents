import Mathlib.Init

/-!
# Partial Formalization of `tcs500-6449-quantum-versus-classical-nonuniform-advi`
## Quantum versus classical nonuniform advice (`BQP/poly ⊆ BQP/qpoly` & Counting Bounds)

This file formalizes the core inclusion and advice-complexity structure underlying the
comparison between classical nonuniform advice (`BQP/poly`) and quantum nonuniform advice
(`BQP/qpoly`):

1. **Classical Advice Languages**: languages `L : List Bool → Prop` decided by a verifier
   `V : List Bool → List Bool → Bool` with a length-bounded classical advice family
   `a : Nat → List Bool`, `(a n).length ≤ bound n`.
2. **Quantum/General Advice Languages**: languages decided by a verifier
   `Vq : List Bool → Q → Bool` using an advice family `q : Nat → Q` with a size/qubit bound
   `qsize : Q → Nat`, `(qsize (q n)) ≤ bound n`.
3. **Unconditional Inclusion (`BQP/poly ⊆ BQP/qpoly` structural embedding)**: whenever classical
   advice embeds faithfully into the quantum advice space without increasing size, every
   classical-advice language is also a quantum-advice language with the exact same size bound.
4. **Closure under Complement**: classical advice languages are closed under complement.
5. **Exact Advice-String Counting Bound**: the total number of binary strings of length `≤ L`
   is strictly less than `2^(L + 1)` (`adviceCount L = 2^(L + 1) - 1`).
-/

namespace OMA.S_tcs500_6449_quantum_versus_classical_nonuniform_advi

/-- A language `L` is decided by verifier `V` with classical advice family `a` of length `≤ bound n`. -/
def HasClassicalAdvice (L : List Bool → Prop) (bound : Nat → Nat) : Prop :=
  ∃ (V : List Bool → List Bool → Bool) (a : Nat → List Bool),
    (∀ n, (a n).length ≤ bound n) ∧
    (∀ x, L x ↔ V x (a x.length) = true)

/-- A language `L` is decided by verifier `Vq` with advice in `Q` of size `≤ bound n`. -/
def HasGeneralAdvice {Q : Type} (qsize : Q → Nat) (L : List Bool → Prop) (bound : Nat → Nat) : Prop :=
  ∃ (Vq : List Bool → Q → Bool) (q : Nat → Q),
    (∀ n, qsize (q n) ≤ bound n) ∧
    (∀ x, L x ↔ Vq x (q x.length) = true)

/-- Number of binary advice strings of length at most `L`: `∑_{i=0}^{L} 2^i`. -/
def adviceCount : Nat → Nat
  | 0 => 1
  | L + 1 => adviceCount L + 2 ^ (L + 1)

/-- Main theorem for quantum vs. classical nonuniform advice (partial):
    1. **Structural Inclusion (`poly ⊆ qpoly`)**: given any faithful embedding
       `embed : List Bool → Q` with left-inverse `decode : Q → List Bool` that preserves size
       (`qsize (embed s) ≤ s.length`), every classical-advice language is a general/quantum-advice
       language with the same bound.
    2. **Closure under Complement**: `HasClassicalAdvice L bound → HasClassicalAdvice (fun x => ¬ L x) bound`.
    3. **Uniform Inclusion**: any decidable language `V : List Bool → Bool` (no advice) lies in
       `HasClassicalAdvice` with constant bound `0`.
    4. **Exact Counting Identity**: for every `L : Nat`, `adviceCount L + 1 = 2 ^ (L + 1)`, so
       strictly fewer than `2 ^ (L + 1)` distinct binary advice strings of length `≤ L` exist. -/
theorem main :
    (∀ {Q : Type} (qsize : Q → Nat) (embed : List Bool → Q) (decode : Q → List Bool),
      (∀ s, decode (embed s) = s) →
      (∀ s, qsize (embed s) ≤ s.length) →
      ∀ (L : List Bool → Prop) (bound : Nat → Nat),
        HasClassicalAdvice L bound → HasGeneralAdvice qsize L bound) ∧
    (∀ (L : List Bool → Prop) (bound : Nat → Nat),
      HasClassicalAdvice L bound → HasClassicalAdvice (fun x => ¬ L x) bound) ∧
    (∀ (V : List Bool → Bool),
      HasClassicalAdvice (fun x => V x = true) (fun _ => 0)) ∧
    (∀ L : Nat, adviceCount L + 1 = 2 ^ (L + 1)) := by
  sorry

end OMA.S_tcs500_6449_quantum_versus_classical_nonuniform_advi
