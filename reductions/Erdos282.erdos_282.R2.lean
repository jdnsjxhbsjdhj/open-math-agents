import FormalConjectures.ErdosProblems.«282»

/-!
Splits the odd-denominator greedy Egyptian fraction conjecture according to the residue
of `x.den` modulo `4` (`x.den % 4 = 1` vs `x.den % 4 = 3`).
-/

namespace OMA.R_Erdos282_erdos_282_R2

open Filter Erdos282

/-- Denominators `x.den ≡ 1 [MOD 4]`. -/
def H1 : Prop :=
  ∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → x.den % 4 = 1 →
    greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

/-- Denominators `x.den ≡ 3 [MOD 4]`. -/
def H2 : Prop :=
  ∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → x.den % 4 = 3 →
    greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

theorem main : H1 → H2 → type_of% @Erdos282.erdos_282 := by
  intro h1 h2 x hx hx_den
  obtain ⟨m, hm⟩ := hx_den
  have hmod : x.den % 4 = 1 ∨ x.den % 4 = 3 := by omega
  rcases hmod with h1m | h3m
  · exact h1 hx h1m
  · exact h2 hx h3m

end OMA.R_Erdos282_erdos_282_R2
