import Mathlib

/-!
# Kernels of p(sigma) and fixed fields: cyclotomic factors are the exact obstruction

Source: https://mathoverflow.net/questions/269348
Credit: @Kay0k1

In Hrushovski's proof of Manin-Mumford, ker p(sigma) is locally modular exactly when p has no
cyclotomic factor. The final step of the proof compares ker p(sigma) with the fixed group of
sigma^N. This is the exact algebraic content of that step, for an arbitrary abelian group G with
an endomorphism s:

p has no cyclotomic factor if and only if for every N > 0 there is a nonzero integer m, depending
only on p and N, such that m kills every x with p(s) x = 0 and s^N x = x.
-/

namespace OMA.S_mo_269348

open Polynomial

theorem main :
    ∀ p : ℤ[X],
      (∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ p) ↔
        (∀ N : ℕ, 0 < N → ∃ m : ℤ, m ≠ 0 ∧
          ∀ (G : Type) [AddCommGroup G] (s : Module.End ℤ G) (x : G),
            aeval s p x = 0 → (s ^ N) x = x → m • x = 0) := by
  sorry

end OMA.S_mo_269348
