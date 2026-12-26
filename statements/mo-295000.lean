import Mathlib

/-!
# Pushforward of Homologically Trivial Cycles and Lifting Obstructions

Source: https://mathoverflow.net/questions/295000 (question body asking
whether a homologically trivial `1`-cycle `γ ∈ CH_1(X)` is the pushforward
of a homologically trivial divisor `γ̃ ∈ Pic^0(S̃)` on a desingularized surface
`S̃ → S ⊂ X`).

For abelian groups `PicS, CHX, H2S, H2X` with cycle-class homomorphisms
`clS : PicS →+ H2S`, `clX : CHX →+ H2X`, and pushforward homomorphisms
`p : PicS →+ CHX`, `pH : H2S →+ H2X` satisfying `clX (p x) = pH (clS x)`:
1. Pushforward preserves homological triviality: `∀ x ∈ clS.ker, p x ∈ clX.ker`.
2. If `p` is surjective and `pH` is injective, then every `γ ∈ clX.ker` lifts
   to some `γ̃ ∈ clS.ker` with `p γ̃ = γ` (i.e., `clS.ker.map p = clX.ker`).
3. Obstruction when `pH` is not injective: there exist `p = id : ℤ →+ ℤ`,
   `clS = id : ℤ →+ ℤ`, `clX = 0 : ℤ →+ ℤ`, `pH = 0 : ℤ →+ ℤ` satisfying
   `clX ∘ p = pH ∘ clS` with `p` surjective, yet `1 ∈ clX.ker` has no preimage
   in `clS.ker = ⊥`.

What is not formalized: Chow groups `CH_1(X)` of complex threefolds,
resolution of surface singularities, or Hironaka's example.

Credit: @yhay81
-/

namespace OMA.S_mo_295000

theorem main : (∀ (PicS CHX H2S H2X : Type) [AddCommGroup PicS] [AddCommGroup CHX] [AddCommGroup H2S] [AddCommGroup H2X] (clS : PicS →+ H2S) (clX : CHX →+ H2X) (p : PicS →+ CHX) (pH : H2S →+ H2X), (∀ x : PicS, clX (p x) = pH (clS x)) → clS.ker.map p ≤ clX.ker ∧ (Function.Surjective p → Function.Injective pH → clS.ker.map p = clX.ker)) ∧ (∃ (clS clX p pH : ℤ →+ ℤ), (∀ x : ℤ, clX (p x) = pH (clS x)) ∧ Function.Surjective p ∧ (1 : ℤ) ∈ clX.ker ∧ (1 : ℤ) ∉ clS.ker.map p) := by sorry

end OMA.S_mo_295000
