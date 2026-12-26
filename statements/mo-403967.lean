import Mathlib

/-!
# A regular unipotent operator has a one dimensional socle

Source: https://mathoverflow.net/questions/403967
Credit: @Kay0k1

The question calls an abelian variety over Q_p cool if the maximal semisimple subrepresentation
(the socle) of its Tate module is a line, and asks for cool abelian varieties of large dimension.
Main formalizes the linear algebra mechanism that produces a one dimensional socle: on K^(n+1)
let N be the regular nilpotent shift (N v) i = v (i+1). Then the kernel of N is exactly the line
spanned by the first basis vector e_0, and every nonzero N-stable subspace contains e_0. Hence in any
representation on K^(n+1) in which some group element acts by 1 + N, every nonzero
subrepresentation contains the line K e_0, so the socle is at most that line, in every dimension.
Scope: this is only the linear algebra model. No abelian variety or Galois representation is
constructed, and the existence question of the post (also with good reduction) is not decided.
Partial fit.
-/

namespace OMA.S_mo_403967

/-- The regular nilpotent shift on K^n: (N v) i = v (i+1), and zero in the last coordinate. -/
def shift (K : Type) [Field K] (n : ℕ) (v : Fin n → K) : Fin n → K :=
  fun i => if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (W : Submodule K (Fin (n + 1) → K)),
    (∀ v ∈ W, shift K (n + 1) v ∈ W) →
    ((∀ v : Fin (n + 1) → K, shift K (n + 1) v = 0 ↔ ∀ i : Fin (n + 1), i ≠ 0 → v i = 0) ∧
     (W ≠ ⊥ → (Pi.single 0 1 : Fin (n + 1) → K) ∈ W)) := by
  sorry

end OMA.S_mo_403967
