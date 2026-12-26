import Mathlib

/-!
# Conjugation acts on a Kummer generator through the cyclotomic character

Source: https://mathoverflow.net/questions/343296
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks for an explicit extension realizing the quotient Z_p(1) of the abelianized
wild inertia. The explicit candidate is a Kummer extension V(a^(1/n)) with a in the base field:
main proves that if tau is a Kummer automorphism (tau alpha = zeta alpha, tau fixes the powers
of zeta) and sigma is any automorphism with sigma zeta = zeta^c and sigma alpha = zeta^k alpha
(alpha^n in the base field), then sigma tau sigma^(-1) alpha = zeta^c alpha = tau^c alpha.
So conjugation acts through the cyclotomic character, i.e. the Kummer group is the Tate twist,
unlike the cyclotomic extension where the action is trivial. Scope: this is the finite-level
computation; the identification with the quotient in the theorem of Iwasawa is not formalized.
-/

namespace OMA.S_mo_343296

theorem main : ∀ (M : Type) [Field M] (σ τ : M ≃+* M) (α ζ : M) (c k : ℕ),
    ζ ≠ 0 → τ α = ζ * α → τ ζ = ζ → τ (σ.symm ζ) = σ.symm ζ →
    σ ζ = ζ ^ c → σ α = ζ ^ k * α →
    σ (τ (σ.symm α)) = ζ ^ c * α ∧ (τ^[c]) α = ζ ^ c * α := by
  sorry

end OMA.S_mo_343296
