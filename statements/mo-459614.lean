import Mathlib

/-!
Source: https://mathoverflow.net/questions/459614
Credit: @Kay0k1

Given an additive free coordinate on normal invariants and a lift of one, every fiber is parametrized uniquely by the kernel. A surjective structure map gives a simultaneous family of representatives. This does not construct geometric surgery representatives.
-/

namespace OMA.S_mo_459614

theorem main :
  ∀ {N S : Type} [AddCommGroup N] (p : N →+ ℤ) (u : N), p u = 1 →
    ∀ η : S → N, Function.Surjective η →
    ∃ lift : ℤ → p.ker → S,
      (∀ n t, η (lift n t) = n • u + t.val) ∧
      ∀ x : N, ∃! q : ℤ × p.ker, η (lift q.1 q.2) = x := by
  sorry

end OMA.S_mo_459614
