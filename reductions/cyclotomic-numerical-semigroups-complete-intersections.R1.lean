import OMAStatements.S_cyclotomic_numerical_semigroups_complete_intersections

/-!
# Delorme gluing induction for cyclotomic numerical semigroups
Credit: @nilsonchang

Reduces the Ciolan-Garcia-Sanchez-Moree conjecture to three structural statements
by strong induction on the genus (number of gaps) of a numerical semigroup:
- H1: The trivial numerical semigroup N is a complete intersection.
- H2 (Delorme gluing sufficiency): A gluing of two complete-intersection numerical
  semigroups is a complete intersection.
- H3 (Cyclotomic gluing decomposition): Every nontrivial cyclotomic numerical
  semigroup decomposes as a gluing of two cyclotomic numerical semigroups of
  strictly smaller genus.
-/

namespace OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1

open OMA.S_cyclotomic_numerical_semigroups_complete_intersections

def H1 : Prop :=
  IsCompleteIntersection (⊤ : AddSubmonoid ℕ)

def H2 : Prop :=
  ∀ (S S₁ S₂ : AddSubmonoid ℕ)
    (_ : IsNumericalSemigroup S) (_ : IsNumericalSemigroup S₁) (_ : IsNumericalSemigroup S₂)
    (d₁ d₂ : ℕ),
    0 < d₁ → 0 < d₂ → Nat.Coprime d₁ d₂ →
    d₁ ∈ S₂ → d₁ ∉ minGens S₂ →
    d₂ ∈ S₁ → d₂ ∉ minGens S₁ →
    (∀ x : ℕ, x ∈ S ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, x = d₁ * a + d₂ * b) →
    IsCompleteIntersection S₁ → IsCompleteIntersection S₂ →
    IsCompleteIntersection S

def H3 : Prop :=
  ∀ (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S),
    S ≠ ⊤ → IsCyclotomic S hS →
    ∃ (S₁ S₂ : AddSubmonoid ℕ) (hS₁ : IsNumericalSemigroup S₁) (hS₂ : IsNumericalSemigroup S₂)
      (d₁ d₂ : ℕ),
      0 < d₁ ∧ 0 < d₂ ∧ Nat.Coprime d₁ d₂ ∧
      d₁ ∈ S₂ ∧ d₁ ∉ minGens S₂ ∧
      d₂ ∈ S₁ ∧ d₂ ∉ minGens S₁ ∧
      (∀ x : ℕ, x ∈ S ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, x = d₁ * a + d₂ * b) ∧
      IsCyclotomic S₁ hS₁ ∧ IsCyclotomic S₂ hS₂ ∧
      (Set.Finite.toFinset hS₁).card < (Set.Finite.toFinset hS).card ∧
      (Set.Finite.toFinset hS₂).card < (Set.Finite.toFinset hS).card

theorem main :
    H1 → H2 → H3 →
    type_of% @OMA.S_cyclotomic_numerical_semigroups_complete_intersections.main := by
  intro hbase hglue hdecomp S hS hcyc
  have key : ∀ (n : ℕ) (T : AddSubmonoid ℕ) (hT : IsNumericalSemigroup T),
      (Set.Finite.toFinset hT).card = n → IsCyclotomic T hT → IsCompleteIntersection T := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih T hT hcard hTcyc
    by_cases htop : T = ⊤
    · subst htop
      exact hbase
    · rcases hdecomp T hT htop hTcyc with
        ⟨S₁, S₂, hS₁, hS₂, d₁, d₂, hd₁, hd₂, hcop, hd₁S₂, hd₁mg, hd₂S₁, hd₂mg,
         hmem, hcyc₁, hcyc₂, hlt₁, hlt₂⟩
      have hci₁ : IsCompleteIntersection S₁ :=
        ih (Set.Finite.toFinset hS₁).card (hcard ▸ hlt₁) S₁ hS₁ rfl hcyc₁
      have hci₂ : IsCompleteIntersection S₂ :=
        ih (Set.Finite.toFinset hS₂).card (hcard ▸ hlt₂) S₂ hS₂ rfl hcyc₂
      exact hglue T S₁ S₂ hT hS₁ hS₂ d₁ d₂ hd₁ hd₂ hcop hd₁S₂ hd₁mg hd₂S₁ hd₂mg hmem hci₁ hci₂
  exact key (Set.Finite.toFinset hS).card S hS rfl hcyc

end OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1
