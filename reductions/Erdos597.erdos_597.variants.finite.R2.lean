import FormalConjectures.ErdosProblems.«597»

namespace OMA.R_Erdos597_erdos_597_variants_finite_R2

open Cardinal Ordinal Erdos597
open scoped Cardinal Ordinal

-- Credit: @bigdegenenergy.
/-- The blue target is a finite matching, with isolated vertices allowed. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
    (∀ a b c, G.Adj a b → G.Adj a c → b = c) →
    OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G

/-- The remaining finite targets have two edges with a common endpoint. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.CliqueFree 4 →
    (∃ a b c, G.Adj a b ∧ G.Adj a c ∧ b ≠ c) →
    OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G

theorem main : H1 → H2 → type_of% @Erdos597.erdos_597.variants.finite := by
  classical
  intro h₁ h₂ W _ G hG
  by_cases h : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ b ≠ c
  · exact h₂ W G hG h
  · apply h₁ W G
    intro a b c hab hac
    by_contra hne
    exact h ⟨a, b, c, hab, hac, hne⟩

end OMA.R_Erdos597_erdos_597_variants_finite_R2
