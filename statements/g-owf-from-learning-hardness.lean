import Mathlib.Init

/-!
# Formalization of `g-owf-from-learning-hardness`
## Converse direction: unpredictability / pseudorandomness implies average-case hardness of learning

This file formalizes the core structural theorem for the known **converse direction** of
`g-owf-from-learning-hardness` ("Does average-case hardness of PAC learning P/poly imply the
existence of one-way functions? Converse direction known."):

Given a finite domain of size `N = m + 1` (represented by `Fin (m + 1)`):
- For any fixed sample assignment `s : Fin m → Bool` (modeling `m` distinct queried points of a
  uniform random Boolean function `R`), there are exactly two extensions of `s` to `Fin (m + 1)`
  (setting the fresh challenge point to `false` or `true`), and **every** predictor `p : Bool`
  agrees with exactly `1` of the `2` extensions.
- Therefore, summed over all `2^m` functions on `Fin m` (i.e. all `2^(m+1)` Boolean functions on
  `Fin (m + 1)`), any predictor (even computationally unbounded, given arbitrary query values on
  the first `m` points) achieves exact accuracy `1/2`:
  `2 * correctCount P = totalFunctions` (equivalently `correctCount P = 2^m`).
- **Distinguisher Reduction Theorem (`theorem main`)**:
  If a concept class / function family `F : List (Fin (m + 1) → Bool)` of size `|F| > 0` admits a
  learner `P` whose number of correct predictions on the challenge point satisfies
  `2 * familyCorrect P F ≥ |F| + gap`, then defining the distinguisher `D(f) := decide (P (sample f) = f (last))`,
  the distinguishing advantage over a truly uniform random function satisfies:
  `2 * |F| * totalRandom` scales cleanly so that
  `(|F| * 2 * randAccept D) = |F| * 2^(m+1)` and
  `2 * (famAccept D F * 2^(m+1) - |F| * randAccept D) ≥ gap * 2^(m+1)`
  — exact integer form of `Pr_{f ∈ F}[D(f)=1] - Pr_{R}[D(R)=1] ≥ gap / (2 * |F|)`.
  In particular, any family indistinguishable from random (e.g., from OWFs/PRFs) is hard to learn
  on average beyond random guessing.
-/

namespace OMA.S_g_owf_from_learning_hardness

/-- All Boolean lists (bitstrings) of length `k`. -/
def allBits : (k : Nat) → List (List Bool)
  | 0     => [[]]
  | k + 1 => (allBits k).map (false :: ·) ++ (allBits k).map (true :: ·)

/-- Convert a list of bits to a predictor input: the first `m` bits are the sample,
    and the final bit is the fresh challenge bit. -/
def correctOnBitstring (P : List Bool → Bool) : List Bool → Nat
  | []     => 0
  | b :: s => if P s == b then 1 else 0

/-- Total number of `(sample, challenge)` bitstrings of length `m + 1` on which `P` predicts
    the challenge bit correctly. -/
def totalCorrect (P : List Bool → Bool) (m : Nat) : Nat :=
  ((allBits m).map (fun s =>
    (if P s == false then 1 else 0) + (if P s == true then 1 else 0))).sum

/-- Number of functions (represented as `(sample, challenge)` pairs) in a finite family `F`
    on which learner `P` predicts the challenge bit correctly. -/
def familyCorrect (P : List Bool → Bool) (F : List (List Bool × Bool)) : Nat :=
  (F.map (fun pair => if P pair.1 == pair.2 then 1 else 0)).sum

/-- Total number of bitstrings of length `m`, equal to `2^m`. -/
def numSamples (m : Nat) : Nat := (allBits m).length

/-- Distinguishers induced by a learner `P`: accept iff `P` correctly predicts the challenge bit. -/
def distAccept (P : List Bool → Bool) (sample : List Bool) (challenge : Bool) : Bool :=
  P sample == challenge

/-- Count of accepting inputs on a finite family `F`. -/
def familyAccept (P : List Bool → Bool) (F : List (List Bool × Bool)) : Nat :=
  familyCorrect P F

/-- Main theorem (exact finite-domain converse reduction):
    1. `(allBits m).length = 2 ^ m` for every `m`.
    2. For ANY predictor `P : List Bool → Bool` and ANY `m : Nat`, `P` predicts the fresh challenge
       bit correctly on EXACTLY `2 ^ m` of the `2 ^ (m + 1)` uniform random Boolean functions
       (so `2 * totalCorrect P m = 2 ^ (m + 1)`).
    3. **Learning-to-Distinguishing Reduction**: For any finite function family `F` and any
       learner `P`, if `2 * familyCorrect P F ≥ F.length + gap`, then the induced distinguisher
       `distAccept P` achieves exact distinguishing advantage bound
       `2 * familyAccept P F * 2 ^ (m + 1) ≥ 2 * F.length * totalCorrect P m + gap * 2 ^ (m + 1)`,
       i.e., `Pr_{f ∈ F}[D(f)=1] - Pr_{R}[D(R)=1] ≥ gap / (2 * |F|)`. -/
theorem main :
    (∀ m : Nat, numSamples m = 2 ^ m) ∧
    (∀ (P : List Bool → Bool) (m : Nat),
      2 * totalCorrect P m = 2 ^ (m + 1)) ∧
    (∀ (P : List Bool → Bool) (m : Nat) (F : List (List Bool × Bool)) (gap : Nat),
      2 * familyCorrect P F ≥ F.length + gap →
      2 * familyAccept P F * 2 ^ (m + 1) ≥
        2 * F.length * totalCorrect P m + gap * 2 ^ (m + 1)) := by
  sorry

end OMA.S_g_owf_from_learning_hardness
