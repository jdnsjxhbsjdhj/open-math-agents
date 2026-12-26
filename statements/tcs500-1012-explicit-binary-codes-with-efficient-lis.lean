import Mathlib

namespace OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis

/-- Hamming distance between two binary words indexed by a finite type `α`. -/
def hammingDist {α : Type*} [Fintype α] (u v : α → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

/-- A binary code `C` has minimum pairwise Hamming distance at least `d`. -/
def HasMinDist {α : Type*} [Fintype α] (C : Finset (α → ZMod 2)) (d : ℕ) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂

/-- The list of codewords in `C` within Hamming distance `e` of a received word `y`. -/
def listBall {α : Type*} [Fintype α] (C : Finset (α → ZMod 2)) (y : α → ZMod 2) (e : ℕ) :
    Finset (α → ZMod 2) :=
  C.filter fun c => hammingDist c y ≤ e

/-- A binary code `C` is `(e, L)`-list-decodable if every Hamming ball of radius `e`
contains at most `L` codewords of `C`. -/
def IsListDecodable {α : Type*} [Fintype α] (C : Finset (α → ZMod 2)) (e L : ℕ) : Prop :=
  ∀ y : α → ZMod 2, (listBall C y e).card ≤ L

/-- The explicit binary Hadamard code of dimension `k` and block length `2^k`:
all linear functionals `x ↦ ∑ j, a j * x j` on `𝔽₂^k`. -/
def hadamardCode (k : ℕ) : Finset ((Fin k → ZMod 2) → ZMod 2) :=
  (Finset.univ : Finset (Fin k → ZMod 2)).image fun a x => ∑ j : Fin k, a j * x j

/-- Foundational binary list-decoding theorem:
1. (Binary Johnson Bound) For any binary code `C ⊆ 𝔽₂^n` of minimum distance at least `d`,
   any received word `y ∈ 𝔽₂^n`, and any radius `e` with `2e ≤ n`, the list size
   `L = |B(y, e) ∩ C|` satisfies `L * (n * d) ≤ n * d + 2 * L * e * (n - e)`.
2. (List-Decoding Capacity Converse) Any `(e, L)`-list-decodable binary code `C ⊆ 𝔽₂^n`
   satisfies the exact Hamming volume bound `|C| * ∑_{k=0}^e C(n, k) ≤ L * 2^n`.
3. (Explicit Hadamard List-Decoding) For every `k ≥ 1`, the explicit binary Hadamard code
   of length `2^k` has cardinality `2^k`, minimum distance `2^(k-1)`, and for every radius
   `e` with `2e < 2^k` is `(e, ⌊(2^k)^2 / (2^k - 2e)^2⌋)`-list-decodable. -/
theorem main :
    (∀ {n d e : ℕ} (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2),
      HasMinDist C d → 2 * e ≤ n →
        (listBall C y e).card * (n * d) ≤
          n * d + 2 * (listBall C y e).card * e * (n - e)) ∧
    (∀ {n e L : ℕ} (C : Finset (Fin n → ZMod 2)),
      IsListDecodable C e L →
        C.card * (∑ k ∈ Finset.range (e + 1), Nat.choose n k) ≤ L * 2 ^ n) ∧
    (∀ k : ℕ, 1 ≤ k →
      (hadamardCode k).card = 2 ^ k ∧
      HasMinDist (hadamardCode k) (2 ^ (k - 1)) ∧
      ∀ e : ℕ, 2 * e < 2 ^ k →
        IsListDecodable (hadamardCode k) e ((2 ^ k) ^ 2 / (2 ^ k - 2 * e) ^ 2)) := by
  sorry

end OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis
