import Mathlib

namespace OMA.S_tcs500_7272_noninteractive_szk_versus_szk

/-- A finite discrete probability distribution over `α`. -/
def IsDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

/-- Total variation (statistical) distance between two distributions on a finite type `α`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |p x - q x|

/-- Pushforward of a discrete distribution along a map `f : α → β`. -/
def pushforward {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (p : α → ℝ) : β → ℝ :=
  fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), p x

/-- The `k`-fold independent product distribution on `Fin k → α`. -/
def prodPow {α : Type*} (k : ℕ) (p : α → ℝ) : (Fin k → α) → ℝ :=
  fun xs => ∏ i : Fin k, p (xs i)

/-- Sahai-Vadhan XOR-polarization same-bit mixture `1/2 (p ⊗ p + q ⊗ q)` on `α × α`. -/
noncomputable def xorMixSame {α : Type*} (p q : α → ℝ) : α × α → ℝ :=
  fun z => (1 / 2 : ℝ) * (p z.1 * p z.2 + q z.1 * q z.2)

/-- Sahai-Vadhan XOR-polarization opposite-bit mixture `1/2 (p ⊗ q + q ⊗ p)` on `α × α`. -/
noncomputable def xorMixDiff {α : Type*} (p q : α → ℝ) : α × α → ℝ :=
  fun z => (1 / 2 : ℝ) * (p z.1 * q z.2 + q z.1 * p z.2)

/-- Transcript distribution of a non-interactive (CRS) protocol: CRS `r` sampled from `crs`,
prover message `π` sampled from `prover r`. -/
def niszkTranscript {R P : Type*} (crs : R → ℝ) (prover : R → P → ℝ) : R × P → ℝ :=
  fun z => crs z.1 * prover z.1 z.2

/-- Acceptance probability of a verifier `V` on transcript distribution `μ`. -/
def acceptProb {Ω : Type*} [Fintype Ω] (V : Ω → Bool) (μ : Ω → ℝ) : ℝ :=
  ∑ z : Ω, if V z then μ z else 0

/-- A finite-domain `(c, s, ε)`-NISZK protocol for a YES/NO promise specification:
honest transcript accepts with probability `≥ c`, any cheating prover strategy on NO instances
is accepted with probability `≤ s`, and a simulator approximates the honest transcript within
statistical distance `≤ ε`. -/
def HasNISZKProtocol {X : Type*} (yesSet noSet : Set X) (c s ε : ℝ) : Prop :=
  ∃ (rLen pLen : X → ℕ)
    (crs : ∀ x, Fin (rLen x) → ℝ)
    (prover : ∀ x, Fin (rLen x) → Fin (pLen x) → ℝ)
    (V : ∀ x, Fin (rLen x) × Fin (pLen x) → Bool)
    (sim : ∀ x, Fin (rLen x) × Fin (pLen x) → ℝ),
    (∀ x, IsDist (crs x) ∧ (∀ r, IsDist (prover x r)) ∧ IsDist (sim x)) ∧
    (∀ x ∈ yesSet, c ≤ acceptProb (V x) (niszkTranscript (crs x) (prover x))) ∧
    (∀ x ∈ noSet, ∀ cheat : Fin (rLen x) → Fin (pLen x) → ℝ,
      (∀ r, IsDist (cheat r)) → acceptProb (V x) (niszkTranscript (crs x) cheat) ≤ s) ∧
    (∀ x ∈ yesSet, tvDist (niszkTranscript (crs x) (prover x)) (sim x) ≤ ε)

/-- A `k`-fold parallel 2-message public-coin interactive SZK protocol:
verifier sends `k` challenges, prover replies with `k` responses, with completeness `c'`,
unconditional soundness `s'` against arbitrary (possibly correlated) cheating provers,
and simulator statistical distance `≤ ε'`. -/
def HasParallelSZKProtocol {X : Type*} (yesSet noSet : Set X) (k : ℕ) (c' s' ε' : ℝ) : Prop :=
  ∃ (rLen pLen : X → ℕ)
    (vMsg : ∀ x, (Fin k → Fin (rLen x)) → ℝ)
    (prover : ∀ x, (Fin k → Fin (rLen x)) → (Fin k → Fin (pLen x)) → ℝ)
    (V : ∀ x, (Fin k → Fin (rLen x)) × (Fin k → Fin (pLen x)) → Bool)
    (sim : ∀ x, (Fin k → Fin (rLen x)) × (Fin k → Fin (pLen x)) → ℝ),
    (∀ x, IsDist (vMsg x) ∧ (∀ rs, IsDist (prover x rs)) ∧ IsDist (sim x)) ∧
    (∀ x ∈ yesSet, c' ≤ acceptProb (V x) (fun z => vMsg x z.1 * prover x z.1 z.2)) ∧
    (∀ x ∈ noSet, ∀ cheat : (Fin k → Fin (rLen x)) → (Fin k → Fin (pLen x)) → ℝ,
      (∀ rs, IsDist (cheat rs)) →
      acceptProb (V x) (fun z => vMsg x z.1 * cheat z.1 z.2) ≤ s') ∧
    (∀ x ∈ yesSet, tvDist (fun z => vMsg x z.1 * prover x z.1 z.2) (sim x) ≤ ε')

/-- Structural theorems linking NISZK and SZK (Goldreich-Sahai-Vadhan / Sahai-Vadhan):
1. Data processing inequality: deterministic post-processing cannot increase statistical distance.
2. Product subadditivity: `k`-fold independent product distributions satisfy
   `tvDist (p^⊗k) (q^⊗k) ≤ k * tvDist p q`.
3. Sahai-Vadhan XOR polarization: for all distributions `p, q`, the XOR-mixtures are valid
   distributions satisfying the exact squaring identity
   `tvDist (xorMixSame p q) (xorMixDiff p q) = (tvDist p q) ^ 2`.
4. `NISZK ⊆ SZK` with unconditional parallel repetition: every `(c, s, ε)`-NISZK protocol yields
   a `k`-fold parallel 2-message SZK protocol with completeness `c^k`, unconditional soundness
   `s^k` against arbitrary correlated cheating provers, and simulator error at most `k * ε`. -/
theorem main :
    (∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) (p q : α → ℝ),
      tvDist (pushforward f p) (pushforward f q) ≤ tvDist p q) ∧
    (∀ (α : Type) [Fintype α] (k : ℕ) (p q : α → ℝ),
      IsDist p → IsDist q → tvDist (prodPow k p) (prodPow k q) ≤ (k : ℝ) * tvDist p q) ∧
    (∀ (α : Type) [Fintype α] (p q : α → ℝ),
      IsDist p → IsDist q →
        IsDist (xorMixSame p q) ∧ IsDist (xorMixDiff p q) ∧
        tvDist (xorMixSame p q) (xorMixDiff p q) = (tvDist p q) ^ 2) ∧
    (∀ (X : Type) (yesSet noSet : Set X) (c s ε : ℝ) (k : ℕ),
      0 ≤ c → 0 ≤ s →
      HasNISZKProtocol yesSet noSet c s ε →
      HasParallelSZKProtocol yesSet noSet k (c ^ k) (s ^ k) ((k : ℝ) * ε)) := by
  sorry

end OMA.S_tcs500_7272_noninteractive_szk_versus_szk
