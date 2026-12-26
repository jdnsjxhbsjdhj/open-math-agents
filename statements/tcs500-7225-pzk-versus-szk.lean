import Mathlib

namespace OMA.S_tcs500_7225_pzk_versus_szk

/-- Predicate stating that `p : α → ℚ` is a finite probability distribution. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℚ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x : α, p x) = 1

/-- Total variation (statistical) distance between two finite distributions. -/
def tvDist {α : Type*} [Fintype α] (p q : α → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ x : α, |p x - q x|

/-- A Markov kernel (randomized post-processing channel) from `α` to `β`. -/
def IsMarkovKernel {α β : Type*} [Fintype β] (K : α → β → ℚ) : Prop :=
  ∀ x : α, IsProbDist (K x)

/-- Pushforward of a distribution `p` through a Markov kernel `K`. -/
def pushKernel {α β : Type*} [Fintype α] (K : α → β → ℚ) (p : α → ℚ) : β → ℚ :=
  fun y => ∑ x : α, p x * K x y

/-- Independent product distribution `p ⊗ q`. -/
def prodDist {α β : Type*} (p : α → ℚ) (q : β → ℚ) : α × β → ℚ :=
  fun xy => p xy.1 * q xy.2

/-- Sahai–Vadhan 2-fold XOR polarization: even-parity distribution `(p ⊗ p + q ⊗ q) / 2`. -/
def xorEven {α : Type*} (p q : α → ℚ) : α × α → ℚ :=
  fun xy => (1 / 2 : ℚ) * (p xy.1 * p xy.2 + q xy.1 * q xy.2)

/-- Sahai–Vadhan 2-fold XOR polarization: odd-parity distribution `(p ⊗ q + q ⊗ p) / 2`. -/
def xorOdd {α : Type*} (p q : α → ℚ) : α × α → ℚ :=
  fun xy => (1 / 2 : ℚ) * (p xy.1 * q xy.2 + q xy.1 * p xy.2)

/-- Perfect zero-knowledge (PZK) simulation condition for a language `L` and real verifier
view distributions `realView`: there exists a simulator family producing the exact same
transcript distribution (`tvDist = 0`) on every yes-instance. -/
def HasPZK {X : Type} (L : X → Prop) {T : X → Type} [∀ x, Fintype (T x)]
    (realView : ∀ x, T x → ℚ) : Prop :=
  ∃ sim : ∀ x, T x → ℚ, ∀ x, L x → IsProbDist (sim x) ∧ tvDist (realView x) (sim x) = 0

/-- Statistical zero-knowledge (SZK) simulation condition for a language `L`, instance size
`size`, and real verifier view distributions `realView`: there exists a simulator family
whose statistical distance from `realView` is negligible in `size x` on yes-instances. -/
def HasSZK {X : Type} (L : X → Prop) (size : X → ℕ) {T : X → Type} [∀ x, Fintype (T x)]
    (realView : ∀ x, T x → ℚ) : Prop :=
  ∃ sim : ∀ x, T x → ℚ,
    (∀ x, L x → IsProbDist (sim x)) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ x, L x → N ≤ size x →
      tvDist (realView x) (sim x) ≤ 1 / ((size x : ℚ) ^ k + 1))

/-- Boolean adjacency matrix representation of a finite graph on `Fin n`. -/
abbrev GraphMat (n : ℕ) := Fin n → Fin n → Bool

/-- Action of a vertex permutation `σ` on a finite graph `G`. -/
def permuteGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : GraphMat n) : GraphMat n :=
  fun u v => G (σ.symm u) (σ.symm v)

/-- Graph isomorphism relation on `GraphMat n`. -/
def AreIsomorphic {n : ℕ} (G₀ G₁ : GraphMat n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), permuteGraph σ G₀ = G₁

/-- Real transcript distribution of the 3-round Goldreich–Micali–Wigderson (GMW)
Graph Isomorphism interactive proof using witness isomorphism `σ : G₀ ≅ G₁`. -/
def gmwRealDist {n : ℕ} (G₀ : GraphMat n) (σ : Equiv.Perm (Fin n)) :
    GraphMat n × Bool × Equiv.Perm (Fin n) → ℚ :=
  fun t =>
    (1 / (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ))) *
      ∑ ρ : Equiv.Perm (Fin n), ∑ b : Bool,
        if t = (permuteGraph ρ G₀, b, if b then ρ * σ.symm else ρ) then 1 else 0

/-- Simulator transcript distribution of the GMW Graph Isomorphism protocol,
which samples a random challenge bit `b` and permutation `τ` without knowing `σ`. -/
def gmwSimDist {n : ℕ} (G₀ G₁ : GraphMat n) :
    GraphMat n × Bool × Equiv.Perm (Fin n) → ℚ :=
  fun t =>
    (1 / (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ))) *
      ∑ τ : Equiv.Perm (Fin n), ∑ b : Bool,
        if t = (permuteGraph τ (if b then G₁ else G₀), b, τ) then 1 else 0

/-- Verifier acceptance probability in the GMW protocol for commitment `H` and
prover response map `resp : Bool → Equiv.Perm (Fin n)`. -/
def gmwAcceptProb {n : ℕ} (G₀ G₁ H : GraphMat n) (resp : Bool → Equiv.Perm (Fin n)) : ℚ :=
  (1 / 2 : ℚ) * ∑ b : Bool,
    if permuteGraph (resp b) (if b then G₁ else G₀) = H then 1 else 0

/-- Structural theorems on PZK versus SZK:
1. Total variation distance properties (`0 ≤ Δ ≤ 1`, `Δ = 0 ↔ equal`, and the
   Markov-kernel data processing inequality).
2. Inclusion `PZK ⊆ SZK`: every perfectly zero-knowledge system is statistically zero-knowledge.
3. Sahai–Vadhan SZK polarization identities: exact 2-fold XOR squaring `Δ(xorEven, xorOdd) = Δ²`
   and tensor-product subadditivity `Δ(p₁ ⊗ p₂, q₁ ⊗ q₂) ≤ Δ(p₁, q₁) + Δ(p₂, q₂)`.
4. The Goldreich–Micali–Wigderson (GMW) Graph Isomorphism protocol has perfect completeness,
   soundness at most `1/2`, and exact zero simulation distance (`tvDist = 0`), placing
   Graph Isomorphism in PZK (and hence SZK). -/
theorem main :
    (∀ (α β : Type) [Fintype α] [Fintype β] (p q : α → ℚ) (K : α → β → ℚ),
      IsProbDist p → IsProbDist q → IsMarkovKernel K →
      0 ≤ tvDist p q ∧ tvDist p q ≤ 1 ∧ (tvDist p q = 0 ↔ p = q) ∧
      IsProbDist (pushKernel K p) ∧
      tvDist (pushKernel K p) (pushKernel K q) ≤ tvDist p q) ∧
    (∀ (X : Type) (L : X → Prop) (size : X → ℕ) (T : X → Type) [∀ x, Fintype (T x)]
      (realView : ∀ x, T x → ℚ),
      HasPZK L realView → HasSZK L size realView) ∧
    (∀ (α β : Type) [Fintype α] [Fintype β] (p₁ q₁ : α → ℚ) (p₂ q₂ : β → ℚ),
      IsProbDist p₁ → IsProbDist q₁ → IsProbDist p₂ → IsProbDist q₂ →
      IsProbDist (xorEven p₁ q₁) ∧ IsProbDist (xorOdd p₁ q₁) ∧
      tvDist (xorEven p₁ q₁) (xorOdd p₁ q₁) = (tvDist p₁ q₁) ^ 2 ∧
      IsProbDist (prodDist p₁ p₂) ∧
      tvDist (prodDist p₁ p₂) (prodDist q₁ q₂) ≤ tvDist p₁ q₁ + tvDist p₂ q₂) ∧
    (∀ (n : ℕ) (G₀ G₁ : GraphMat n),
      (∀ σ : Equiv.Perm (Fin n), permuteGraph σ G₀ = G₁ →
        (∀ ρ : Equiv.Perm (Fin n),
          gmwAcceptProb G₀ G₁ (permuteGraph ρ G₀) (fun b => if b then ρ * σ.symm else ρ) = 1) ∧
        IsProbDist (gmwRealDist G₀ σ) ∧ IsProbDist (gmwSimDist G₀ G₁) ∧
        tvDist (gmwRealDist G₀ σ) (gmwSimDist G₀ G₁) = 0) ∧
      (¬ AreIsomorphic G₀ G₁ →
        ∀ (H : GraphMat n) (resp : Bool → Equiv.Perm (Fin n)),
          gmwAcceptProb G₀ G₁ H resp ≤ 1 / 2)) := by
  sorry

end OMA.S_tcs500_7225_pzk_versus_szk
