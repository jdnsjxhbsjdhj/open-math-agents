import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Quadratic two-way quantum capacity near the Gaussian entanglement-breaking threshold

Source: https://github.com/manolosake/open-math-agents/blob/b3b8f04bf2aeac34ac87760a6ad604892558de10/README.md
Credit: @manolosake

Both laboratories have arbitrary separable quantum memories. Fix a countable basis
in each lab, absorbing any private ancillas into that basis. Squared norms of
unnormalized pure branches include their probabilities. A local operation may be
refined into individual Kraus outcomes and the classical result made public.
Ignoring that extra information recovers a coarse outcome. A laboratory can
also keep a private record coherently.

The noise convention is [Q,P] = i, vacuum variance 1/2, and independent
quadrature shifts of variance t. See Mele, Lami and Giovannetti,
https://arxiv.org/abs/2303.12867, Lemma S4 (S71) and Theorem S5 (S74–S75).
-/

namespace OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

open Filter
noncomputable section

/-- Coordinates ordered as Alice's memory and Bob's memory. The recursion below
starts at a unit vector and only acts on square-summable branches. -/
abbrev Amplitude := ℕ → ℕ → ℂ

/-- A local isometry into classical outcome × output memory. Column
orthonormality is the Kraus completeness relation, including convergence. -/
structure Instrument where
  entry : ℕ → ℕ → ℕ → ℂ
  complete : ∀ i j : ℕ, HasSum
    (fun z : ℕ × ℕ => star (entry z.1 z.2 i) * entry z.1 z.2 j)
    (if i = j then (1 : ℂ) else 0)

def onAlice (K : Instrument) (r : ℕ) (ψ : Amplitude) : Amplitude :=
  fun a b => ∑' i : ℕ, K.entry r a i * ψ i b

def onBob (K : Instrument) (r : ℕ) (ψ : Amplitude) : Amplitude :=
  fun a b => ∑' i : ℕ, K.entry r b i * ψ a i

/-- The channel is pure loss of transmissivity 1/(1+t) followed by
quantum-limited amplification of gain 1+t. For loss l and gain g the
Fock transition is from k+l to k+g, where k is the surviving photon count. -/
def coefficient (t : ℝ) (l g k : ℕ) : ℝ :=
  Real.sqrt (((Nat.choose (k+l) l : ℝ) * Nat.choose (k+g) g * t^(l+g)) /
    (1+t)^(2*k+l+g+1))

/-- Split off Alice's transmitted mode and append the received mode to Bob.
Nat.pair encodes (retained memory, photon count) with unrestricted photon count. -/
def throughChannel (t : ℝ) (l g : ℕ) (ψ : Amplitude) : Amplitude :=
  fun a b =>
    let z := Nat.unpair b
    if g ≤ z.2 then
      let k := z.2 - g
      (coefficient t l g k : ℂ) * ψ (Nat.pair a (k+l)) z.1
    else 0

/-- Project both d-dimensional output registers jointly onto the maximally
entangled vector and sum over both residual memories. -/
def bellOverlap (d : ℕ) (ψ : Amplitude) : ℝ :=
  ∑' z : ℕ × ℕ, ‖∑ i ∈ Finset.range d, ψ (z.1*d+i) (z.2*d+i)‖ ^ 2 / (d : ℝ)

/-- A well-founded adaptive protocol with exactly n forward transmissions on
every path and any number of local rounds. Each local outcome selects a new
continuation for both laboratories. The channel's two environment indices are
hidden, so every term in a transmission uses the same continuation. -/
inductive Protocol (t : ℝ) (d : ℕ) : ℕ → (Amplitude → ℝ) → Prop where
  | finish : Protocol t d 0 (bellOverlap d)
  | alice {n : ℕ} (K : Instrument) (f : ℕ → Amplitude → ℝ)
      (next : ∀ r, Protocol t d n (f r)) :
      Protocol t d n (fun ψ => ∑' r, f r (onAlice K r ψ))
  | bob {n : ℕ} (K : Instrument) (f : ℕ → Amplitude → ℝ)
      (next : ∀ r, Protocol t d n (f r)) :
      Protocol t d n (fun ψ => ∑' r, f r (onBob K r ψ))
  | transmit {n : ℕ} (f : Amplitude → ℝ) (next : Protocol t d n f) :
      Protocol t d (n+1) (fun ψ => ∑' z : ℕ × ℕ, f (throughChannel t z.1 z.2 ψ))

/-- A fixed product start suffices since the laboratories can prepare products
and shared random mixtures by LOCC. Trace-norm limits of such preparations
give the same asymptotic rates by approximation at each block length. -/
def initial : Amplitude := fun a b => if a = 0 ∧ b = 0 then 1 else 0

/-- For each block length choose one protocol, summing every outcome, failures
included. Its target is a single joint register of floor(n R) Bell pairs.
The limit is taken with the noise margin fixed. -/
def Achievable (δ R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ f : ℕ → Amplitude → ℝ,
    (∀ n : ℕ, Protocol (1-δ) (2 ^ ⌊(n : ℝ) * R⌋₊) n (f n)) ∧
    Tendsto (fun n => f n initial) atTop (nhds 1)

/-- Two-way entanglement-generation capacity, in Bell pairs per channel use. -/
def capacity (δ : ℝ) : ENNReal :=
  sSup (ENNReal.ofReal '' {R : ℝ | Achievable δ R})

theorem main : ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ENNReal.ofReal (c * δ^2) ≤ capacity δ := by
  sorry

end
end OMA.S_quadratic_two_way_capacity_additive_gaussian_noise
