import OMAReductions.R_mo_326372_R1_H3_R1
import Mathlib

/-!
Sub-reduction of `mo-326372.R1.H3.R1.H2` (`cov(M) < d < c` and `d ≤ u`) via Petrenko-Protasov
T-points:
- `H1`: Every free P-point on `ℕ` is a T-point.
- `H2`: Every free Q-point on `ℕ` is a T-point.
- `H3`: Every free T-point on `ℕ` is an asymptotically discrete ultrafilter.
- `H4`: The remaining open core: in the cardinal regime `cov(M) < d < c` and `d ≤ u`, if there
  is no free P-point, no free Q-point, and no free T-point, then an asymptotically discrete free
  ultrafilter still exists.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_326372_R1_H3_R1_H2_R1
open OMA.S_mo_326372

/-- Petrenko-Protasov: every free P-point on `ℕ` is a T-point. -/
def H1 : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite →
    (∀ A : ℕ → Set ℕ, (∀ n : ℕ, A n ∈ 𝒰) → ∃ U ∈ 𝒰, ∀ n : ℕ, (U \ A n).Finite) →
    ∀ P : ℕ → ℕ → ℕ,
      (∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s) →
      ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)

/-- Petrenko-Protasov: every free Q-point on `ℕ` is a T-point. -/
def H2 : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite →
    (∀ h : ℕ → ℕ, (∀ k : ℕ, (h ⁻¹' {k}).Finite) → ∃ U ∈ 𝒰, Set.InjOn h U) →
    ∀ P : ℕ → ℕ → ℕ,
      (∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s) →
      ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)

/-- Petrenko-Protasov: every free T-point on `ℕ` is an asymptotically discrete ultrafilter. -/
def H3 : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite →
    (∀ P : ℕ → ℕ → ℕ,
      (∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s) →
      ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)) →
    IsAsymptoticallyDiscreteUltrafilter 𝒰

/-- Remaining open core: `cov(M) < d < c`, `d ≤ u`, and no free P-points, Q-points, or T-points. -/
def H4 : Prop :=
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
      (∀ A ∈ B, A ∈ 𝒰) ∧ (∀ A ∈ 𝒰, ∃ b ∈ B, b ⊆ A) ∧ Cardinal.mk B = c} ∧
    (¬ ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ A : ℕ → Set ℕ, (∀ n : ℕ, A n ∈ 𝒰) → ∃ U ∈ 𝒰, ∀ n : ℕ, (U \ A n).Finite) ∧
    (¬ ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ h : ℕ → ℕ, (∀ k : ℕ, (h ⁻¹' {k}).Finite) → ∃ U ∈ 𝒰, Set.InjOn h U) ∧
    (¬ ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ P : ℕ → ℕ → ℕ,
        (∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s) →
        ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)) →
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      IsAsymptoticallyDiscreteUltrafilter 𝒰

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_326372_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 hreg
  by_cases hT : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
    ∀ P : ℕ → ℕ → ℕ,
      (∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s) →
      ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)
  · rcases hT with ⟨𝒰, hfree, htp⟩
    exact ⟨𝒰, hfree, h3 𝒰 hfree htp⟩
  · have hnoP : ¬ ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ A : ℕ → Set ℕ, (∀ n : ℕ, A n ∈ 𝒰) → ∃ U ∈ 𝒰, ∀ n : ℕ, (U \ A n).Finite := by
      rintro ⟨𝒰, hfree, hpp⟩
      exact hT ⟨𝒰, hfree, h1 𝒰 hfree hpp⟩
    have hnoQ : ¬ ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ h : ℕ → ℕ, (∀ k : ℕ, (h ⁻¹' {k}).Finite) → ∃ U ∈ 𝒰, Set.InjOn h U := by
      rintro ⟨𝒰, hfree, hqp⟩
      exact hT ⟨𝒰, hfree, h2 𝒰 hfree hqp⟩
    exact h4 ⟨hreg.1, hreg.2.1, hreg.2.2, hnoP, hnoQ, hT⟩

end OMA.R_mo_326372_R1_H3_R1_H2_R1
