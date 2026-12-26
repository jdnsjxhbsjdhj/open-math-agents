import OMAReductions.R_mo_326372_R1_H3_R1_H2_R1
import Mathlib

/-!
Sub-reduction of `mo-326372.R1.H3.R1.H2.R1.H4` via cellular T-points (Banakh-Protasov,
arXiv:2004.01979, Section 4, Problem 4.4) and permutation reduction:
- `H1`: Every free cellular T-point on `ℕ` is asymptotically discrete on every permutation
  `σ : Equiv.Perm ℕ` (proved via two 3-adic shifted nested interval partitions).
- `H2`: For every free ultrafilter on `ℕ`, asymptotic discreteness on permutations
  `σ : Equiv.Perm ℕ` implies full asymptotic discreteness on all injective maps `f : ℕ → ℤ`.
- `H3`: The narrowed open core: in the regime `cov(M) < d < c`, `d ≤ u`, with no free P-point,
  no free Q-point, no free T-point, and no free cellular T-point, there still exists a free
  ultrafilter on `ℕ` that is asymptotically discrete on every permutation `σ : Equiv.Perm ℕ`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_326372_R1_H3_R1_H2_R1_H4_R1
open OMA.S_mo_326372

/-- Every free cellular T-point on `ℕ` is asymptotically discrete on every permutation
`σ : Equiv.Perm ℕ`. -/
def H1 : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite →
    (∀ P : ℕ → ℕ → ℕ,
      (∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s) →
      (∀ k n m : ℕ, P k n = P k m → P (k + 1) n = P (k + 1) m) →
      ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)) →
    ∀ σ : Equiv.Perm ℕ, ∃ U ∈ 𝒰, IsAsymptoticallyDiscrete ((fun n : ℕ => (σ n : ℤ)) '' U)

/-- For every free ultrafilter on `ℕ`, testing asymptotic discreteness on permutations
`σ : Equiv.Perm ℕ` suffices for all injective maps `f : ℕ → ℤ`. -/
def H2 : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite →
    (∀ σ : Equiv.Perm ℕ, ∃ U ∈ 𝒰, IsAsymptoticallyDiscrete ((fun n : ℕ => (σ n : ℤ)) '' U)) →
    IsAsymptoticallyDiscreteUltrafilter 𝒰

/-- Narrowed open core: `cov(M) < d < c`, `d ≤ u`, and no free P-points, Q-points, T-points,
or cellular T-points, reduced to permutations `σ : Equiv.Perm ℕ`. -/
def H3 : Prop :=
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
        ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)) ∧
    (¬ ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ P : ℕ → ℕ → ℕ,
        (∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s) →
        (∀ k n m : ℕ, P k n = P k m → P (k + 1) n = P (k + 1) m) →
        ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)) →
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ σ : Equiv.Perm ℕ, ∃ U ∈ 𝒰, IsAsymptoticallyDiscrete ((fun n : ℕ => (σ n : ℤ)) '' U)

theorem main : H1 → H2 → H3 → OMA.R_mo_326372_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 hreg
  by_cases hCT : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
    ∀ P : ℕ → ℕ → ℕ,
      (∀ k : ℕ, ∃ M : ℕ, ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, P k n = c → n ∈ s) →
      (∀ k n m : ℕ, P k n = P k m → P (k + 1) n = P (k + 1) m) →
      ∃ U ∈ 𝒰, ∀ k : ℕ, ∃ F : Set ℕ, F.Finite ∧ Set.InjOn (P k) (U \ F)
  · rcases hCT with ⟨𝒰, hfree, hctp⟩
    exact ⟨𝒰, hfree, h2 𝒰 hfree (h1 𝒰 hfree hctp)⟩
  · rcases h3 ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.2.2, hCT⟩
      with ⟨𝒰, hfree, hperm⟩
    exact ⟨𝒰, hfree, h2 𝒰 hfree hperm⟩

end OMA.R_mo_326372_R1_H3_R1_H2_R1_H4_R1
