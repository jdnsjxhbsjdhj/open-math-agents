import OMAStatements.S_mo_326372
import Mathlib

/-!
Case split of MathOverflow 326372 by the cardinal characteristics `cov(M)`, `d`, and `c`:
- `H1`: If `d = c`, an asymptotically discrete free ultrafilter exists (via Ketonen's theorem
  that `d = c` yields a P-point, and Petrenko-Protasov's theorem that every P-point is
  asymptotically discrete).
- `H2`: If `d ≤ cov(M)`, an asymptotically discrete free ultrafilter exists (via the
  Bartoszynski-Mathias construction of a Q-point, and Petrenko-Protasov's theorem that
  every Q-point is asymptotically discrete).
- `H3`: The remaining open cardinal regime `cov(M) < d < c`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_326372_R1
open OMA.S_mo_326372

/-- Regime 1 (`d = c`): P-points exist (Ketonen) and yield asymptotically discrete ultrafilters. -/
def H1 : Prop :=
  sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c} =
    Cardinal.continuum →
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      IsAsymptoticallyDiscreteUltrafilter 𝒰

/-- Regime 2 (`d ≤ cov(M)`): Q-points exist and yield asymptotically discrete ultrafilters. -/
def H2 : Prop :=
  sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c} ≤
    sInf {c : Cardinal.{0} | ∃ S : Set (Set (ℕ → ℕ)),
      (∀ A ∈ S, IsMeagre A) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = c} →
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      IsAsymptoticallyDiscreteUltrafilter 𝒰

/-- Regime 3 (`cov(M) < d < c`): the remaining open set-theoretic regime. -/
def H3 : Prop :=
  sInf {c : Cardinal.{0} | ∃ S : Set (Set (ℕ → ℕ)),
      (∀ A ∈ S, IsMeagre A) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = c} <
    sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c} ∧
    sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c} <
    Cardinal.continuum →
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      IsAsymptoticallyDiscreteUltrafilter 𝒰

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_326372.main := by
  intro h1 h2 h3
  let d : Cardinal.{0} :=
    sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ),
      (∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) ∧ Cardinal.mk F = c}
  let covM : Cardinal.{0} :=
    sInf {c : Cardinal.{0} | ∃ S : Set (Set (ℕ → ℕ)),
      (∀ A ∈ S, IsMeagre A) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = c}
  have hle : d ≤ Cardinal.continuum := by
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨Set.univ, fun g => ⟨g, Set.mem_univ g, 0, fun _ _ => le_rfl⟩, ?_⟩
    simp [Cardinal.mk_univ, Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  by_cases heq : d = Cardinal.continuum
  · exact h1 heq
  · have hlt : d < Cardinal.continuum := lt_of_le_of_ne hle heq
    by_cases hcov : d ≤ covM
    · exact h2 hcov
    · exact h3 ⟨lt_of_not_ge hcov, hlt⟩

end OMA.R_mo_326372_R1
