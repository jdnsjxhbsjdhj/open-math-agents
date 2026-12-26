import Mathlib

namespace OMA.S_tcs500_6521_dihedral_hidden_subgroup_problem_in_bqp

/-- The hidden reflection subgroup `H_s = {r 0, sr s} ⊆ D_N` of the dihedral group `D_N`. -/
def hiddenSubgroup (N : ℕ) (s : ZMod N) : Subgroup (DihedralGroup N) where
  carrier := {DihedralGroup.r 0, DihedralGroup.sr s}
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl <;> simp

/-- An oracle `f : D_N → α` hides the reflection subgroup `H_s` (right-coset convention) if
`f g₁ = f g₂ ↔ g₂ * g₁⁻¹ ∈ H_s`. -/
def HidesSubgroup {N : ℕ} {α : Type*} (s : ZMod N) (f : DihedralGroup N → α) : Prop :=
  ∀ g₁ g₂ : DihedralGroup N, f g₁ = f g₂ ↔ g₂ * g₁⁻¹ ∈ hiddenSubgroup N s

/-- Primitive `N`-th root of unity character `ω_N(k) = exp(2π i k / N)` for `k ∈ ZMod N`. -/
noncomputable def rootOfUnity (N : ℕ) [NeZero N] (k : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))

/-- The `N × N` Quantum Fourier Transform matrix `QFT_N(k, x) = ω_N(k * x) / √N`. -/
noncomputable def qftMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun k x =>
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * x)

/-- Dihedral coset quantum state `|C_{s, x}⟩ = (|0, x⟩ + |1, x + s⟩) / √2` on `Bool × ZMod N`. -/
noncomputable def cosetState (N : ℕ) [NeZero N] (s x : ZMod N) : Bool × ZMod N → ℂ :=
  fun p =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      if p.1 = false then (if p.2 = x then 1 else 0)
      else (if p.2 = x + s then 1 else 0)

/-- Action of `I_2 ⊗ QFT_N` on a state `ψ : Bool × ZMod N → ℂ`. -/
noncomputable def applyQFT2 (N : ℕ) [NeZero N] (ψ : Bool × ZMod N → ℂ) : Bool × ZMod N → ℂ :=
  fun p => ∑ y : ZMod N, qftMatrix N p.2 y * ψ (p.1, y)

/-- Kuperberg phase qubit state `|ψ_k(s)⟩ = (|0⟩ + ω_N(s * k) |1⟩) / √2` on `Bool`. -/
noncomputable def kuperbergState (N : ℕ) [NeZero N] (s k : ZMod N) : Bool → ℂ :=
  fun b =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if b = false then 1 else rootOfUnity N (s * k))

/-- Two-qubit CNOT gate `(c, t) ↦ (c, t ^^ c)` acting on a two-qubit state `Bool × Bool → ℂ`. -/
def applyCNOT (ψ : Bool × Bool → ℂ) : Bool × Bool → ℂ :=
  fun p => ψ (p.1, xor p.2 p.1)

/-- Single-qubit Hadamard gate `H = (1/√2)[[1, 1], [1, -1]]` acting on `Bool → ℂ`. -/
noncomputable def applyHadamard (ψ : Bool → ℂ) : Bool → ℂ :=
  fun b =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (ψ false + (if b = false then 1 else -1) * ψ true)

/-- Inner product `⟨φ | ψ⟩ = ∑ b, conj(φ b) * ψ b` on a single qubit. -/
def qubitIP (φ ψ : Bool → ℂ) : ℂ :=
  ∑ b : Bool, star (φ b) * ψ b

/-- Core structural & quantum-algorithmic theorems for the Dihedral Hidden Subgroup Problem
(`tcs500-6521`):
1. **Hidden-Subgroup ↔ Hidden-Shift Equivalence**: An oracle `f : D_N → α` hides `H_s` iff
   `x ↦ f (r x)` is injective and `∀ x, f (sr (x + s)) = f (r x)`.
2. **QFT Unitarity & Dihedral Coset-to-Kuperberg Phase Reduction**: For every `N ≥ 1`, `QFT_N`
   is unitary (`QFTᴴ * QFT = 1`), and applying `I_2 ⊗ QFT_N` to any dihedral coset state
   `|C_{s, x}⟩` yields exact amplitudes `(ω_N(k x) / √N) * |ψ_k(s)⟩` with uniform frequency
   marginal probability `1 / N` for every `k ∈ ZMod N`.
3. **Kuperberg's Quantum Sieve Combination & Exact Parity Extraction**:
   (a) Applying `CNOT` to `|ψ_j(s)⟩ ⊗ |ψ_k(s)⟩` decomposes with exact `1/2` probability each into
       `|ψ_{j + k}(s)⟩ ⊗ |0⟩` and `ω_N(s k) |ψ_{j - k}(s)⟩ ⊗ |1⟩`;
   (b) For even `N = 2 M` (`M ≥ 1`), applying Hadamard to `|ψ_M(s)⟩` yields the exact parity
       bit `s.val % 2` with probability `1`.
4. **Ettinger–Høyer Polynomial Quantum Query Distinguishability**: Averaging the squared
   fidelity `|⟨ψ_k(s) | ψ_k(s')⟩|²` over uniform `k ∈ ZMod N` gives exactly `1` if `s = s'`
   and `1 / 2` if `s ≠ s'`. -/
theorem main :
    (∀ (N : ℕ) (α : Type) (s : ZMod N) (f : DihedralGroup N → α),
      HidesSubgroup s f ↔
        Function.Injective (fun x : ZMod N => f (DihedralGroup.r x)) ∧
        ∀ x : ZMod N, f (DihedralGroup.sr (x + s)) = f (DihedralGroup.r x)) ∧
    (∀ (N : ℕ) [NeZero N],
      (qftMatrix N).conjTranspose * qftMatrix N = 1 ∧
      ∀ (s x k : ZMod N),
        (∀ b : Bool,
          applyQFT2 N (cosetState N s x) (b, k) =
            ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * x) *
              kuperbergState N s k b) ∧
        (∑ b : Bool, ‖applyQFT2 N (cosetState N s x) (b, k)‖ ^ 2 = 1 / (N : ℝ))) ∧
    (∀ (N : ℕ) [NeZero N] (s j k : ZMod N),
      (∀ c : Bool,
        applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, false) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * kuperbergState N s (j + k) c ∧
        applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, true) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (s * k) * kuperbergState N s (j - k) c) ∧
      (∑ c : Bool, ‖applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2)
          (c, false)‖ ^ 2 = 1 / 2) ∧
      (∑ c : Bool, ‖applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2)
          (c, true)‖ ^ 2 = 1 / 2)) ∧
    (∀ (M : ℕ) [NeZero M] (s : ZMod (2 * M)),
      ‖applyHadamard (kuperbergState (2 * M) s (M : ZMod (2 * M))) false‖ ^ 2 =
        (if s.val % 2 = 0 then (1 : ℝ) else 0) ∧
      ‖applyHadamard (kuperbergState (2 * M) s (M : ZMod (2 * M))) true‖ ^ 2 =
        (if s.val % 2 = 0 then (0 : ℝ) else 1)) ∧
    (∀ (N : ℕ) [NeZero N] (s s' : ZMod N),
      (∑ k : ZMod N, ‖qubitIP (kuperbergState N s k) (kuperbergState N s' k)‖ ^ 2) / (N : ℝ) =
        if s = s' then 1 else 1 / 2) := by
  sorry

end OMA.S_tcs500_6521_dihedral_hidden_subgroup_problem_in_bqp
