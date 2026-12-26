import Mathlib

/-!
# Insufficiency of Algebraic de Rham First Chern Class for Ampleness in Characteristic p

Source: https://mathoverflow.net/q/475035 (question body and comments C0, C4 by Jason Starr).

In characteristic `0`, Kodaira's embedding theorem states that a line bundle `L` on a smooth
projective complex manifold is ample iff its de Rham first Chern class `c₁(L) ∈ H²_dR(M)` is
positive. In comment C4, Jason Starr explains why the algebraic de Rham first Chern class
fails to detect ampleness in positive characteristic `p > 0`:
since `H²_dR(X)` is a vector space over a characteristic-`p` field (in particular `p • ω = 0`),
the logarithmic first Chern class satisfies `c₁(L) = c₁((L^∨)^{⊗(p-1)})`, because `-(p - 1) ≡ 1`
modulo `p`. Thus an ample line bundle `L` and the anti-ample bundle `(L^∨)^{⊗(p-1)}` share
the exact same algebraic de Rham first Chern class!

We formalize:
1. **General char-`p` Chern-class collision:** for any commutative group `G` (modeling `Pic(X)`,
   written additively), any `ZMod p`-module (or additive group `V` with `p • v = 0` for all `v`),
   any homomorphism `c1 : G →+ V`, and any prime `p` (`p ≥ 2`):
   - `c1 (p • L) = 0`,
   - `c1 (-((p - 1 : ℕ) • L)) = c1 L` (i.e., `c₁((L^∨)^{⊗(p-1)}) = c₁(L)`),
   - hence if `A ⊆ G` is any ampleness predicate satisfying `L ∈ A → -((p - 1 : ℕ) • L) ∉ A`,
     then NO predicate `P : V → Prop` can satisfy `∀ L, L ∈ A ↔ P (c1 L)`.
2. **Concrete `dlog` realization on `(ZMod p)[X]` and `ℙ¹_{𝔽_p}`:**
   - For any polynomial `f ∈ (ZMod p)[X]` and any prime `p`, `(f ^ p).derivative = 0` and
     `dlog_num(f) := f.derivative` satisfies `((f ^ p).derivative * f = 0)` and the exact
     collision `(f.derivative * g) = (-(p - 1 : ℤ) • (f.derivative * g))` in `(ZMod p)[X]`!
   - On `Pic(ℙ¹_{𝔽_p}) ≅ ℤ` (`𝒪(d) ↦ d`), the algebraic de Rham first Chern class
     `c1_dR(d) = (d : ZMod p) ∈ ZMod p` satisfies:
     - `c1_dR(1) = c1_dR(-(p - 1)) = 1` even though `𝒪(1)` is ample (`1 > 0`) and
       `𝒪(-(p - 1))` is anti-ample (`-(p - 1) < 0`)!
     - `c1_dR(p) = c1_dR(0) = 0` even though `𝒪(p)` is ample and `𝒪(0)` is trivial!
     - No function `P : ZMod p → Prop` characterizes ampleness `d > 0` via `c1_dR(d)`.
     - Even more sharply: for any prime `p` and any `c ∈ ZMod p`, there exist both `d₁ > 0`
       and `d₂ < 0` in `ℤ` with `(d₁ : ZMod p) = c = (d₂ : ZMod p)`!
3. **Characteristic-`0` contrast on `Pic(ℙ¹_ℂ) = ℤ`:** `c1(d) = d : ℤ` strictly distinguishes
   `d` from `-(p - 1) * d` for every `d ≠ 0` and every `p ≥ 2`, and `d > 0` is read off from `c1(d)`.

Not formalized: the sufficiency of the `ℓ`-adic cycle class (`ℓ ≠ p`) via Nakai–Moishezon
(comment C0/C4), or non-proper Ohsawa counterexamples over `ℂ`.

Credit: @yhay81
-/

namespace OMA.S_mo_475035

theorem main : ∀ (p : ℕ), Nat.Prime p → (∀ (G V : Type) [AddCommGroup G] [AddCommGroup V] (hpV : ∀ v : V, p • v = 0) (c1 : G →+ V) (L : G), c1 (p • L) = 0 ∧ c1 (-((p - 1 : ℕ) • L)) = c1 L) ∧ (∀ (G V : Type) [AddCommGroup G] [AddCommGroup V] (hpV : ∀ v : V, p • v = 0) (c1 : G →+ V) (A : G → Prop) (L : G), A L → ¬ A (-((p - 1 : ℕ) • L)) → ¬ ∃ P : V → Prop, ∀ M : G, A M ↔ P (c1 M)) ∧ (∀ (f : Polynomial (ZMod p)), (f ^ p).derivative = 0 ∧ ((p - 1 : ℕ) : ZMod p) • (-f.derivative) = f.derivative) ∧ (((1 : ℤ) : ZMod p) = ((-(p - 1 : ℤ)) : ZMod p) ∧ 0 < (1 : ℤ) ∧ (-(p - 1 : ℤ)) < 0 ∧ ((p : ℤ) : ZMod p) = ((0 : ℤ) : ZMod p) ∧ (¬ ∃ P : ZMod p → Prop, ∀ d : ℤ, 0 < d ↔ P (d : ZMod p)) ∧ (∀ c : ZMod p, (∃ d₁ : ℤ, 0 < d₁ ∧ (d₁ : ZMod p) = c) ∧ (∃ d₂ : ℤ, d₂ < 0 ∧ (d₂ : ZMod p) = c))) ∧ (∀ d : ℤ, d ≠ 0 → -((p - 1 : ℤ) * d) ≠ d) := by sorry

end OMA.S_mo_475035
