import Mathlib

namespace OMA.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code

/-- Hamming weight of a binary vector over `ZMod 2`. -/
def hammingWeight {m : ℕ} (v : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- Hamming distance between two binary vectors over `ZMod 2`. -/
def hammingDist {m : ℕ} (u v : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

/-- A binary generator matrix `A` has minimum code distance at least `d` if every
nonzero secret `x` encodes to a codeword of Hamming weight at least `d`. -/
def HasMinDist {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (d : ℕ) : Prop :=
  ∀ x : Fin n → ZMod 2, x ≠ 0 → d ≤ hammingWeight (A.mulVec x)

/-- `s` is a Nearest Codeword solution for `(A, y)` if `A * s` minimizes the Hamming
distance to `y` over all codewords in the image of `A`. -/
def IsNearestCodeword {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (y : Fin m → ZMod 2) (s : Fin n → ZMod 2) : Prop :=
  ∀ x : Fin n → ZMod 2, hammingDist (A.mulVec s) y ≤ hammingDist (A.mulVec x) y

/-- Coordinate-permuted and basis-randomized generator matrix. -/
def randomizeMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => (A * U.val) (σ i) j

/-- Coordinate-permuted and secret-shifted target vector. -/
def randomizeTarget {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) (σ : Equiv.Perm (Fin m))
    (y : Fin m → ZMod 2) (r : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  fun i => y (σ i) + ((randomizeMatrix A U σ).mulVec r) i

/-- Structural low-noise LPN and Nearest Codeword theorem over `𝔽₂`:
for any generator matrix `A ∈ 𝔽₂^{m × n}` with minimum distance at least `d > 2t`:
1. Every low-noise LPN instance `y = A s + e` with `wt(e) ≤ t` has `s` as its unique
   Nearest Codeword solution, with strict Hamming distance gap `≥ d - t` to every `x ≠ s`.
2. Any worst-case Nearest Codeword instance `(A, y)` admits an exact distance-preserving
   re-randomization under secret shifts `r`, invertible basis changes `U ∈ GL_n(𝔽₂)`,
   and coordinate permutations `σ ∈ S_m`, preserving minimum distance `d` and mapping
   Nearest Codeword solutions bijectively via `s' ↦ U (s' - r)`.
3. The Hamming sphere-packing bound `2^n * ∑_{k=0}^t C(m, k) ≤ 2^m` holds. -/
theorem main :
    ∀ {m n t d : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      HasMinDist A d → 2 * t < d →
      (∀ (s : Fin n → ZMod 2) (e : Fin m → ZMod 2),
        hammingWeight e ≤ t →
          IsNearestCodeword A (A.mulVec s + e) s ∧
          ∀ x : Fin n → ZMod 2, x ≠ s →
            d - t ≤ hammingDist (A.mulVec x) (A.mulVec s + e)) ∧
      (∀ (y : Fin m → ZMod 2) (r : Fin n → ZMod 2)
        (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) (σ : Equiv.Perm (Fin m)),
          HasMinDist (randomizeMatrix A U σ) d ∧
          ∀ s' : Fin n → ZMod 2,
            (IsNearestCodeword (randomizeMatrix A U σ) (randomizeTarget A U σ y r) s' ↔
              IsNearestCodeword A y (U.val.mulVec (s' - r))) ∧
            hammingDist ((randomizeMatrix A U σ).mulVec s') (randomizeTarget A U σ y r) =
              hammingDist (A.mulVec (U.val.mulVec (s' - r))) y) ∧
      2 ^ n * (∑ k ∈ Finset.range (t + 1), Nat.choose m k) ≤ 2 ^ m := by
  sorry

end OMA.S_tcs500_6454_low_noise_lpn_hardness_from_nearest_code
