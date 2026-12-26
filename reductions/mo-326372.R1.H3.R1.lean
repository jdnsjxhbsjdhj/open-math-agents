import OMAReductions.R_mo_326372_R1
import Mathlib

/-!
Sub-reduction of `mo-326372.R1.H3` (`cov(M) < d < c`) by the ultrafilter number `u` versus `d`:
- `H1`: If `u < d`, an asymptotically discrete free ultrafilter exists (via Ketonen's theorem
  that every free ultrafilter with a filter base of cardinality `< d` is a P-point, and
  Petrenko-Protasov's theorem that every free P-point is asymptotically discrete).
- `H2`: The remaining open regime `cov(M) < d < c` and `d ≤ u`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_326372_R1_H3_R1
open OMA.S_mo_326372 OMA.R_mo_326372_R1

/-- Regime 3a (`u < d`): a free ultrafilter of character `< d` is a P-point (Ketonen) and hence
asymptotically discrete (Petrenko-Protasov). -/
def H1 : Prop :=
  sInf {c : Cardinal.{0} | ∃ (𝒰 : Ultrafilter ℕ) (B : Set (Set ℕ)),
      (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      (∀ A ∈ B, A ∈ 𝒰) ∧ (∀ A ∈ 𝒰, ∃ b ∈ B, b ⊆ A) ∧ Cardinal.mk B = c} <
    sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c} →
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      IsAsymptoticallyDiscreteUltrafilter 𝒰

/-- Regime 3b (`cov(M) < d < c` and `d ≤ u`): the narrowed open cardinal regime. -/
def H2 : Prop :=
  sInf {c : Cardinal.{0} | ∃ S : Set (Set (ℕ → ℕ)),
      (∀ A ∈ S, IsMeagre A) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = c} <
    sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c} ∧
    sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c} <
    Cardinal.continuum ∧
    sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c} ≤
    sInf {c : Cardinal.{0} | ∃ (𝒰 : Ultrafilter ℕ) (B : Set (Set ℕ)),
      (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      (∀ A ∈ B, A ∈ 𝒰) ∧ (∀ A ∈ 𝒰, ∃ b ∈ B, b ⊆ A) ∧ Cardinal.mk B = c} →
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      IsAsymptoticallyDiscreteUltrafilter 𝒰

theorem main : H1 → H2 → OMA.R_mo_326372_R1.H3 := by
  intro h1 h2 hreg
  let d : Cardinal.{0} :=
    sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c}
  let u : Cardinal.{0} :=
    sInf {c : Cardinal.{0} | ∃ (𝒰 : Ultrafilter ℕ) (B : Set (Set ℕ)),
      (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      (∀ A ∈ B, A ∈ 𝒰) ∧ (∀ A ∈ 𝒰, ∃ b ∈ B, b ⊆ A) ∧ Cardinal.mk B = c}
  rcases lt_or_ge u d with hud | hdu
  · exact h1 hud
  · exact h2 ⟨hreg.1, hreg.2, hdu⟩

end OMA.R_mo_326372_R1_H3_R1
