import Mathlib.Init

namespace OMA.S_mo_515519

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- Core structural lemmas behind Hankel-determinant irrationality proofs for `ζ(5)`
    and motivic weight bounds in `ℚ[ζ(5)]`:
    (1) **Weight bound for Hankel determinant terms**: for an `n × n` Hankel matrix whose
        `(i, j)`-entry lies in `ℚ[ζ(5)]` of degree at most `i + j` (motivic weight `≤ 5 * (i + j)`),
        every permutation term `∑_{i < n} 5 * (i + σ i)` has total motivic weight exactly
        `5 * n * (n - 1)` whenever `σ` preserves the sum of indices `{0, ..., n - 1}`.
    (2) **Integer linear-form irrationality obstruction**: no rational `a / D` (`D > 0`) admits
        a nonzero integer linear form `p * D - q * a` with `|p * D - q * a| * D < D`. -/
theorem main :
    (∀ (n : Nat) (σ : Nat → Nat),
      sumNat σ n = sumNat id n →
      sumNat (fun i => 5 * (i + σ i)) n = 5 * n * (n - 1)) ∧
    (∀ (a D p q : Int),
      0 < D →
      p * D ≠ q * a →
      ¬ ((p * D - q * a).natAbs < 1)) ∧
    (∀ (a D : Int),
      0 < D →
      (∀ (p q : Int), p * D ≠ q * a →
        (1 : Int) ≤ Int.ofNat (p * D - q * a).natAbs)) := by
  sorry

end OMA.S_mo_515519
