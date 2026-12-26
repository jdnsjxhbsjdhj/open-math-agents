import Mathlib.Init

/-!
# Partial Formalization of `tcs500-6551-unleveled-fully-homomorphic-encryption-f`
## Unleveled fully homomorphic encryption from LWE alone

Core algebraic and bootstrapping theorems for Regev/LWE-based leveled and unleveled
fully homomorphic encryption (exact integer phase model, no floating point):
1. **Exact LWE decryption correctness**: for a binary message `m ∈ {0, 1}` encoded with
   scaling factor `Δ > 0` and phase `b - ⟨s, a⟩ = m * Δ + e`, if `2 * |e| < Δ`, then
   threshold decryption `decide (Δ ≤ 2 * (b - ⟨s, a⟩))` recovers `m` exactly.
2. **Homomorphic addition noise bound**: adding two LWE ciphertexts encrypting `m₁, m₂`
   with errors `e₁, e₂` (`|e₁| ≤ B₁, |e₂| ≤ B₂`) yields a ciphertext encrypting `m₁ + m₂`
   with error `e₁ + e₂` satisfying `|e₁ + e₂| ≤ B₁ + B₂`.
3. **Homomorphic scalar multiplication noise bound**: scaling a ciphertext by `k : Int`
   yields a ciphertext encrypting `k * m` with error `k * e` satisfying
   `|k * e| ≤ k.natAbs * B`.
4. **Multi-addition (fan-in `t`) noise bound**: summing `t` ciphertexts each with noise
   at most `B` yields error at most `t * B` (so decryption remains exact while `2 * t * B < Δ`).
5. **Unleveled bootstrapping induction theorem**: given any ciphertext refresh operation
   `bootstrap` that preserves the plaintext and resets the noise bound to `B_boot`, and
   any gate evaluator whose output noise stays within the bootstrappable bound `B_max`
   whenever its inputs have noise at most `B_boot`, every Boolean circuit of **arbitrary**
   depth `d : Nat` evaluates correctly with uniform noise bound `B_boot` (unleveled FHE).
-/

namespace OMA.S_tcs500_6551_unleveled_fully_homomorphic_encryption_f

/-- Inner product of two integer vectors (padded with zeros if lengths differ). -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

/-- Componentwise addition of integer vectors (of equal length). -/
def vadd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vadd xs ys

/-- Scalar multiplication of an integer vector. -/
def vsmul (k : Int) : List Int → List Int
  | [] => []
  | x :: xs => (k * x) :: vsmul k xs

/-- A Regev/LWE ciphertext `(a, b)`. -/
structure Ciphertext where
  a : List Int
  b : Int
  deriving DecidableEq, Repr

/-- The decryption phase `b - ⟨s, a⟩`. -/
def phase (s : List Int) (ct : Ciphertext) : Int :=
  ct.b - dot s ct.a

/-- Threshold decryption for binary messages `m ∈ {0, 1}` with scaling factor `Δ`. -/
def decryptBit (Δ : Int) (s : List Int) (ct : Ciphertext) : Int :=
  if Δ ≤ 2 * phase s ct then 1 else 0

/-- `ct` validly encrypts integer message `m` under secret key `s`, scale `Δ`, error `e`. -/
def Encrypts (Δ : Int) (s : List Int) (ct : Ciphertext) (m e : Int) : Prop :=
  phase s ct = m * Δ + e

/-- Homomorphic addition of two ciphertexts. -/
def hAdd (c₁ c₂ : Ciphertext) : Ciphertext :=
  ⟨vadd c₁.a c₂.a, c₁.b + c₂.b⟩

/-- Homomorphic scalar multiplication. -/
def hSmul (k : Int) (c : Ciphertext) : Ciphertext :=
  ⟨vsmul k c.a, k * c.b⟩

/-- A binary Boolean circuit over integer-indexed input wires. -/
inductive Circuit (ι : Type) : Type
  | input (i : ι)
  | gate (g : Bool → Bool → Bool) (l r : Circuit ι)

/-- Plaintext evaluation of a circuit. -/
def evalPlain {ι : Type} (env : ι → Bool) : Circuit ι → Bool
  | .input i => env i
  | .gate g l r => g (evalPlain env l) (evalPlain env r)

/--
Core LWE leveled-to-unleveled homomorphic encryption theorem:
1. **Binary decryption correctness**: `Encrypts Δ s ct m e → (m = 0 ∨ m = 1) → 2 * e.natAbs < Δ → decryptBit Δ s ct = m`.
2. **Homomorphic addition**: `Encrypts Δ s c₁ m₁ e₁ → Encrypts Δ s c₂ m₂ e₂ → Encrypts Δ s (hAdd c₁ c₂) (m₁ + m₂) (e₁ + e₂)` (when `c₁.a.length = c₂.a.length` and `s.length = c₁.a.length`).
3. **Homomorphic addition noise bound**: `e₁.natAbs ≤ B₁ → e₂.natAbs ≤ B₂ → (e₁ + e₂).natAbs ≤ B₁ + B₂`.
4. **Homomorphic scalar multiplication**: `Encrypts Δ s c m e → Encrypts Δ s (hSmul k c) (k * m) (k * e)`.
5. **Homomorphic scalar noise bound**: `e.natAbs ≤ B → (k * e).natAbs ≤ k.natAbs * B`.
6. **Bootstrapping unleveled evaluation**: if an encryption predicate `Enc` satisfies
   freshness `Enc (env i) B_boot` and a single bootstrapped gate step preserves
   `Enc (g x y) B_boot` from `Enc x B_boot` and `Enc y B_boot`, then **every** circuit
   of arbitrary depth admits an encrypted evaluation satisfying `Enc (evalPlain env C) B_boot`.
-/
theorem main :
    (∀ (Δ : Int) (s : List Int) (ct : Ciphertext) (m e : Int),
      Encrypts Δ s ct m e → (m = 0 ∨ m = 1) → (2 * e.natAbs : Int) < Δ →
      decryptBit Δ s ct = m) ∧
    (∀ (Δ : Int) (s : List Int) (c₁ c₂ : Ciphertext) (m₁ m₂ e₁ e₂ : Int),
      c₁.a.length = c₂.a.length → s.length = c₁.a.length →
      Encrypts Δ s c₁ m₁ e₁ → Encrypts Δ s c₂ m₂ e₂ →
      Encrypts Δ s (hAdd c₁ c₂) (m₁ + m₂) (e₁ + e₂)) ∧
    (∀ (e₁ e₂ : Int) (B₁ B₂ : Nat),
      e₁.natAbs ≤ B₁ → e₂.natAbs ≤ B₂ → (e₁ + e₂).natAbs ≤ B₁ + B₂) ∧
    (∀ (Δ : Int) (s : List Int) (k : Int) (c : Ciphertext) (m e : Int),
      Encrypts Δ s c m e → Encrypts Δ s (hSmul k c) (k * m) (k * e)) ∧
    (∀ (k e : Int) (B : Nat),
      e.natAbs ≤ B → (k * e).natAbs ≤ k.natAbs * B) ∧
    (∀ {ι : Type} (Enc : Bool → Nat → Ciphertext → Prop) (B_boot : Nat)
      (encIn : ι → Ciphertext) (env : ι → Bool)
      (evalGate : (Bool → Bool → Bool) → Ciphertext → Ciphertext → Ciphertext),
      (∀ i, Enc (env i) B_boot (encIn i)) →
      (∀ g x y cx cy, Enc x B_boot cx → Enc y B_boot cy →
        Enc (g x y) B_boot (evalGate g cx cy)) →
      ∀ C : Circuit ι, ∃ ct, Enc (evalPlain env C) B_boot ct) := by
  sorry

end OMA.S_tcs500_6551_unleveled_fully_homomorphic_encryption_f
