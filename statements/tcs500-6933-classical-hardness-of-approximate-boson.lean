import Mathlib

namespace OMA.S_tcs500_6933_classical_hardness_of_approximate_boson

/-- Matrix permanent of an `n × n` complex matrix. -/
def perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)

/-- Unitarity predicate `Uᴴ U = I` for an `m × m` complex linear-optical interferometer. -/
def IsUnitary {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  U.conjTranspose * U = 1

/-- Euclidean `ℓ²` norm of a vector on a finite type `α`. -/
noncomputable def l2Norm {α : Type*} [Fintype α] (v : α → ℂ) : ℝ :=
  Real.sqrt (∑ x : α, ‖v x‖ ^ 2)

/-- Operator-norm bound `‖A‖_{2→2} ≤ c` on `ℂ^m`. -/
def OpNormLe {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (c : ℝ) : Prop :=
  ∀ v : Fin m → ℂ, l2Norm (A.mulVec v) ≤ c * l2Norm v

/-- The Aaronson–Arkhipov `n`-photon Boson Sampling probability distribution on ordered mode
outcomes `f : Fin n → Fin m` for interferometer `U` and injective input-mode configuration `ι`:
`P_U(f) = |Perm(U_{f, ι})|² / n!`. (Summing over permutations of `f` recovers the Fock-state
occupation probability `|Perm(U_{S, ι})|² / (s₁! ⋯ sₘ!)`.) -/
noncomputable def bosonProb {n m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (ι : Fin n → Fin m) (f : Fin n → Fin m) : ℝ :=
  ‖perm (Matrix.submatrix U f ι)‖ ^ 2 / (Nat.factorial n : ℝ)

/-- Total variation distance `½ ∑_x |p(x) - q(x)|` between two distributions on a finite type. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ x : α, |p x - q x|) / 2

/-- The 2-mode 50:50 Hong–Ou–Mandel beamsplitter `U_H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def homBeamsplitter : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if i.val = 1 ∧ j.val = 1 then -1 else 1)

/-- Core structural & approximation-reduction theorems for Approximate (Total-Variation)
Boson Sampling (`tcs500-6933`):
1. **Boson Sampling Probability Law & Unitary Permanent Bound**: For every `n, m`, unitary
   interferometer `U`, and injective input `ι : Fin n → Fin m`, `bosonProb U ι` is a valid
   probability distribution (`≥ 0`, summing to `1`), and every `n × n` unitary matrix satisfies
   `‖perm U‖ ≤ 1`.
2. **Gate-Noise Total-Variation Sensitivity (Arkhipov / Aaronson–Arkhipov)**: For any two
   unitary interferometers `U, V` with `‖U - V‖_{2→2} ≤ ε` (`ε ≥ 0`), the total variation
   distance between their `n`-photon Boson Sampling distributions satisfies
   `tvDist (bosonProb U ι) (bosonProb V ι) ≤ n * ε`.
3. **TVD-to-Multiplicative-Permanent Reduction under Anti-Concentration (Aaronson–Arkhipov)**:
   For any approximation `q` to `p = bosonProb U ι`,
   (a) Markov bound: `∀ β > 0, (|{f | β ≤ |p f - q f|}| : ℝ) * β ≤ 2 * tvDist p q`;
   (b) Anti-concentration implies multiplicative permanent approximation: for any `α > 0`
       and `γ > 0`, `(γ * α) * |{f | α ≤ p f ∧ γ * p f < |p f - q f|}| ≤ 2 * tvDist p q`.
4. **Hong–Ou–Mandel Quantum Interference Separation**: The 2-mode 50:50 beamsplitter is unitary,
   suppresses both collision-free outcomes `(0, 1)` and `(1, 0)` to probability `0`, and separates
   Boson Sampling from the uniform distinguishable-particle distribution by exact TVD `1 / 2`. -/
theorem main :
    (∀ (n m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (ι : Fin n → Fin m),
      IsUnitary U → Function.Injective ι →
      (∀ f, 0 ≤ bosonProb U ι f) ∧ ∑ f : Fin n → Fin m, bosonProb U ι f = 1) ∧
    (∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
      IsUnitary U → ‖perm U‖ ≤ 1) ∧
    (∀ (n m : ℕ) (U V : Matrix (Fin m) (Fin m) ℂ) (ι : Fin n → Fin m) (ε : ℝ),
      IsUnitary U → IsUnitary V → Function.Injective ι → 0 ≤ ε →
      OpNormLe (U - V) ε →
      tvDist (bosonProb U ι) (bosonProb V ι) ≤ (n : ℝ) * ε) ∧
    (∀ (n m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (ι : Fin n → Fin m)
      (q : (Fin n → Fin m) → ℝ) (α β γ : ℝ),
      0 ≤ β → 0 ≤ α → 0 ≤ γ →
      (((Finset.univ.filter (fun f => β ≤ |bosonProb U ι f - q f|)).card : ℝ) * β ≤
        2 * tvDist (bosonProb U ι) q) ∧
      (((Finset.univ.filter (fun f =>
        α ≤ bosonProb U ι f ∧ γ * bosonProb U ι f < |bosonProb U ι f - q f|)).card : ℝ) *
        (γ * α) ≤ 2 * tvDist (bosonProb U ι) q)) ∧
    (IsUnitary homBeamsplitter ∧
      bosonProb homBeamsplitter id ![0, 1] = 0 ∧
      bosonProb homBeamsplitter id ![1, 0] = 0 ∧
      tvDist (bosonProb homBeamsplitter id) (fun _ => (1 / 4 : ℝ)) = 1 / 2) := by
  sorry

end OMA.S_tcs500_6933_classical_hardness_of_approximate_boson
