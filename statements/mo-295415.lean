import Mathlib

/-!
# Jacquet–Langlands Ramification Parity and Finite-Order Nebentypus Characters

Source: https://mathoverflow.net/questions/295415 (question body on abelian
varieties associated to Hilbert modular forms with arbitrary nebentypus under
Jacquet–Langlands conditions).

1. Ramification parity for a quaternion algebra `B / F` over a totally real
   field `F` of degree `d := [F : ℚ]` split at `r ≤ d` real places and ramified
   at a finite set `S` of finite places (`Even (S.card + (d - r))`):
   - `Even S.card ↔ Even (d - r)`.
   - For a Shimura curve (`r = 1`, `1 ≤ d`): `Even S.card ↔ Odd d`, so when
     `Even d`, at least one finite ramified place is forced (`S.Nonempty`).
2. Central nebentypus character order: for any `N ≥ 1` and any Dirichlet
   nebentypus character `χ : (ZMod N)ˣ →* ℂˣ`, every `g : (ZMod N)ˣ` satisfies
   `χ g ^ Nat.totient N = 1`.

What is not formalized: constructing abelian varieties attached to Hilbert
modular forms with arbitrary nebentypus (generalizing Zhang 2001).

Credit: @yhay81
-/

namespace OMA.S_mo_295415

theorem main : (∀ (d r : ℕ) (S : Finset ℕ), r ≤ d → Even (S.card + (d - r)) → (Even S.card ↔ Even (d - r)) ∧ (r = 1 → 1 ≤ d → (Even S.card ↔ Odd d) ∧ (Even d → S.Nonempty))) ∧ (∀ (N : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) (g : (ZMod N)ˣ), χ g ^ Nat.totient N = 1) := by sorry

end OMA.S_mo_295415
