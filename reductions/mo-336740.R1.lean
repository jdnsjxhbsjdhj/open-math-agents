import OMAStatements.S_mo_336740
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_336740

namespace OMA.R_mo_336740_R1

def H1 : Prop :=
  Cardinal.continuum.{0} ≤ Cardinal.aleph 2 →
  ∀ (X : Type) (family : Set (Set X)),
    Cardinal.mk X = Cardinal.aleph 1 →
    Cardinal.mk ↥family = Cardinal.aleph 3 →
    ∃ almostDisjoint : Set (Set X),
      Cardinal.mk ↥almostDisjoint = Cardinal.aleph 3 ∧
      (∀ A ∈ almostDisjoint, ¬ A.Countable) ∧
      (∀ A ∈ almostDisjoint, ∀ B ∈ almostDisjoint, A ≠ B → (A ∩ B).Countable)

def H2 : Prop :=
  ∀ (X : Type) (family : Set (Set X)),
    Cardinal.mk X = Cardinal.aleph 1 →
    Cardinal.mk ↥family = Cardinal.aleph 3 →
    (∀ A ∈ family, ¬ A.Countable) →
    (∀ A ∈ family, ∀ cover : Set (Set X),
      cover ⊆ family \ {A} → cover.Countable → ¬ (A ⊆ ⋃₀ cover)) →
    (¬ ∃ almostDisjoint : Set (Set X),
      Cardinal.mk ↥almostDisjoint = Cardinal.aleph 3 ∧
      (∀ A ∈ almostDisjoint, ¬ A.Countable) ∧
      (∀ A ∈ almostDisjoint, ∀ B ∈ almostDisjoint, A ≠ B → (A ∩ B).Countable)) →
    ∃ (I : Set (Set X)) (F2 : Set (Set X)),
      (∀ Y, Y.Countable → Y ∈ I) ∧
      (∀ Y Z, Y ⊆ Z → Z ∈ I → Y ∈ I) ∧
      (∀ S : Set (Set X), S.Countable → (∀ Y ∈ S, Y ∈ I) → (⋃₀ S) ∈ I) ∧
      (¬ ∃ anti : Set (Set X),
        Cardinal.mk ↥anti = Cardinal.aleph 3 ∧
        (∀ Y ∈ anti, Y ∉ I) ∧
        (∀ Y ∈ anti, ∀ Z ∈ anti, Y ≠ Z → (Y ∩ Z) ∈ I)) ∧
      F2 ⊆ family ∧
      Cardinal.mk ↥F2 = Cardinal.aleph 3 ∧
      (∀ A ∈ F2, ∀ cover : Set (Set X),
        cover ⊆ F2 \ {A} → cover.Countable → (A \ ⋃₀ cover) ∉ I)

def H3 : Prop :=
  Cardinal.aleph 3 ≤ Cardinal.continuum.{0} →
  ∀ (X : Type) (I F2 : Set (Set X)),
    Cardinal.mk X = Cardinal.aleph 1 →
    (¬ ∃ almostDisjoint : Set (Set X),
      Cardinal.mk ↥almostDisjoint = Cardinal.aleph 3 ∧
      (∀ A ∈ almostDisjoint, ¬ A.Countable) ∧
      (∀ A ∈ almostDisjoint, ∀ B ∈ almostDisjoint, A ≠ B → (A ∩ B).Countable)) →
    (∀ Y, Y.Countable → Y ∈ I) →
    (∀ Y Z, Y ⊆ Z → Z ∈ I → Y ∈ I) →
    (∀ S : Set (Set X), S.Countable → (∀ Y ∈ S, Y ∈ I) → (⋃₀ S) ∈ I) →
    (¬ ∃ anti : Set (Set X),
      Cardinal.mk ↥anti = Cardinal.aleph 3 ∧
      (∀ Y ∈ anti, Y ∉ I) ∧
      (∀ Y ∈ anti, ∀ Z ∈ anti, Y ≠ Z → (Y ∩ Z) ∈ I)) →
    Cardinal.mk ↥F2 = Cardinal.aleph 3 →
    (∀ A ∈ F2, ∀ cover : Set (Set X),
      cover ⊆ F2 \ {A} → cover.Countable → (A \ ⋃₀ cover) ∉ I) →
    False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_336740.main := by
  intro h1 h2 h3 X family hX hF hUnc hCov
  rcases le_or_gt Cardinal.continuum.{0} (Cardinal.aleph 2) with hle | hgt
  · exact h1 hle X family hX hF
  · have hge3 : Cardinal.aleph 3 ≤ Cardinal.continuum.{0} := by
      have hsucc : Order.succ (Cardinal.aleph 2) = Cardinal.aleph 3 := by
        rw [Cardinal.succ_aleph]
        norm_num
      rw [← hsucc]
      exact Order.succ_le_of_lt hgt
    by_contra hno
    rcases h2 X family hX hF hUnc hCov hno with
      ⟨I, F2, hIctbl, hIdown, hIunion, hIsat, _hF2sub, hF2card, hF2irr⟩
    exact h3 hge3 X I F2 hX hno hIctbl hIdown hIunion hIsat hF2card hF2irr

end OMA.R_mo_336740_R1
