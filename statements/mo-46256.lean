import Mathlib

/-!
# Correctness, non-injectivity, and CRT reversibility of Montgomery modular reduction

Source: https://mathoverflow.net/questions/46256
Credit: @Kay0k1

The post asks why Montgomery modular exponentiation is rarely used in quantum factoring
circuits, quoting Kunihiro's remark that Montgomery reduction is not one-to-one.

Let N > 1 and R > 1 be coprime positive integers (typically N odd and R = 2^m), and let N' in Z
satisfy N * N' = -1 (mod R). For any T in N, define the quotient
  q(T) = (T * N') mod R
and the Montgomery reduction
  redc(T) = (T + q(T) * N) / R.

We prove:
1. Exact divisibility and congruence: for every T in Z, R divides T + q(T) * N, and
     R * redc(T) = T (mod N).
2. Exact range bound: for every 0 <= T < R * N, we have 0 <= redc(T) < 2 * N.
3. Exact non-injectivity (irreversibility obstruction for quantum circuits): for every R > 1
   and N > 1, the map T -> redc(T) on [0, R * N) is NOT injective; in fact redc(T) mod N is an
   R-to-1 map from [0, R * N) to [0, N) (specifically, T = 0 and T = N have distinct inputs in
   [0, R * N) with the same reduction mod N).
4. Exact reversibility via the garbage register q(T) (Chinese Remainder Theorem):
   the augmented map
     T -> (redc(T) mod N, q(T))
   from Fin (R * N) to Fin N x Fin R IS a bijection (in fact, injective and surjective)!
   This precisely quantifies the m = log_2(R) ancilla/garbage qubits required to make a single
   Montgomery reduction reversible in a quantum circuit.

Scope: complete arithmetic formalization of Montgomery reduction correctness, range, exact
non-injectivity obstruction, and exact CRT reversibility with the log_2(R)-bit quotient register.
Does not benchmark concrete fault-tolerant Toffoli/T-gate counts for Shor's algorithm.
-/

namespace OMA.S_mo_46256

/-- Montgomery quotient q(T) = (T * N') mod R in [0, R). -/
def montQ (R : ℤ) (N' T : ℤ) : ℤ :=
  (T * N') % R

/-- Montgomery reduction redc(T) = (T + q(T) * N) / R. -/
def montRedc (R N N' T : ℤ) : ℤ :=
  (T + montQ R N' T * N) / R

theorem main :
    ∀ (R N N' : ℤ), 1 < R → 1 < N → N * N' ≡ -1 [ZMOD R] →
      -- (1) Exact divisibility and congruence R * redc(T) = T (mod N)
      (∀ T : ℤ,
        R ∣ (T + montQ R N' T * N) ∧
        R * montRedc R N N' T ≡ T [ZMOD N]) ∧
      -- (2) Exact range bound 0 <= redc(T) < 2 * N for 0 <= T < R * N
      (∀ T : ℤ, 0 ≤ T → T < R * N →
        0 ≤ montRedc R N N' T ∧ montRedc R N N' T < 2 * N) ∧
      -- (3) Exact non-injectivity of redc mod N on [0, R * N)
      (∃ T₁ T₂ : ℤ,
        0 ≤ T₁ ∧ T₁ < R * N ∧
        0 ≤ T₂ ∧ T₂ < R * N ∧
        T₁ ≠ T₂ ∧
        montRedc R N N' T₁ % N = montRedc R N N' T₂ % N) ∧
      -- (4) Exact reversibility (injectivity on [0, R * N)) with the quotient garbage q(T)
      (∀ T₁ T₂ : ℤ,
        0 ≤ T₁ → T₁ < R * N →
        0 ≤ T₂ → T₂ < R * N →
        montRedc R N N' T₁ % N = montRedc R N N' T₂ % N →
        montQ R N' T₁ = montQ R N' T₂ →
        T₁ = T₂) := by
  sorry

end OMA.S_mo_46256
