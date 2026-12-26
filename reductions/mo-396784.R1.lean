import OMAStatements.S_mo_396784
import Mathlib

/-!
Reduction of `mo-396784` (countably complete maximal nowhere-meager filters on Cantor space)
to the Gitik-Shelah nonexistence theorem for atomless countably dense kappa-complete ideals
on weakly inaccessible cardinals below the continuum.

- `H1`: Any countably complete maximal nowhere-meager filter on Cantor space yields an atomless,
  countably dense sigma-ideal on Cantor space (its dual ideal).
- `H2`: Any atomless, countably dense sigma-ideal on Cantor space yields a weakly inaccessible
  cardinal `κ ≤ continuum` carrying an atomless, countably dense `κ`-complete ideal on `κ.out`.
- `H3`: No weakly inaccessible cardinal `κ ≤ continuum` carries an atomless, countably dense
  `κ`-complete ideal (Gitik-Shelah 1989 / Kamburelis 1990).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_396784_R1
open OMA.S_mo_396784

/-- `H1`: Dualizing a countably complete maximal nowhere-meager filter yields an atomless,
countably dense sigma-ideal on Cantor space. -/
def H1 : Prop :=
  ∀ F : Filter CantorSpace, IsNowhereMeagerFilter F →
    (∀ G : Filter CantorSpace, G ≤ F → IsNowhereMeagerFilter G → G = F) →
    CountableInterFilter F →
    ∃ I : Set (Set CantorSpace),
      Set.univ ∉ I ∧
      (∀ s t : Set CantorSpace, s ⊆ t → t ∈ I → s ∈ I) ∧
      (∀ f : ℕ → Set CantorSpace, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I) ∧
      (∀ s : Set CantorSpace, s ∉ I → ∃ t ⊆ s, t ∉ I ∧ s \ t ∉ I) ∧
      (∃ A : ℕ → Set CantorSpace, (∀ n, A n ∉ I) ∧ ∀ s : Set CantorSpace, s ∉ I → ∃ n, A n \ s ∈ I)

/-- `H2`: Passing to the additivity cardinal `κ = add(I)` and applying Ulam's matrix produces
a weakly inaccessible cardinal `κ ≤ continuum` carrying an atomless, countably dense
`κ`-complete ideal on `κ.out`. -/
def H2 : Prop :=
  ∀ I : Set (Set CantorSpace),
    Set.univ ∉ I →
    (∀ s t : Set CantorSpace, s ⊆ t → t ∈ I → s ∈ I) →
    (∀ f : ℕ → Set CantorSpace, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I) →
    (∀ s : Set CantorSpace, s ∉ I → ∃ t ⊆ s, t ∉ I ∧ s \ t ∉ I) →
    (∃ A : ℕ → Set CantorSpace, (∀ n, A n ∉ I) ∧ ∀ s : Set CantorSpace, s ∉ I → ∃ n, A n \ s ∈ I) →
    ∃ (κ : Cardinal.{0}) (J : Set (Set κ.out)),
      Cardinal.aleph0 < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ ∧
      κ ≤ Cardinal.continuum ∧
      Set.univ ∉ J ∧
      (∀ s t : Set κ.out, s ⊆ t → t ∈ J → s ∈ J) ∧
      (∀ (ι : Type), Cardinal.mk ι < κ → ∀ f : ι → Set κ.out, (∀ i, f i ∈ J) → (⋃ i, f i) ∈ J) ∧
      (∀ s : Set κ.out, s ∉ J → ∃ t ⊆ s, t ∉ J ∧ s \ t ∉ J) ∧
      (∃ A : ℕ → Set κ.out, (∀ n, A n ∉ J) ∧ ∀ s : Set κ.out, s ∉ J → ∃ n, A n \ s ∈ J)

/-- `H3`: No weakly inaccessible cardinal `κ ≤ continuum` carries an atomless, countably dense
`κ`-complete ideal (Gitik-Shelah 1989). -/
def H3 : Prop :=
  ¬ ∃ (κ : Cardinal.{0}) (J : Set (Set κ.out)),
    Cardinal.aleph0 < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ ∧
    κ ≤ Cardinal.continuum ∧
    Set.univ ∉ J ∧
    (∀ s t : Set κ.out, s ⊆ t → t ∈ J → s ∈ J) ∧
    (∀ (ι : Type), Cardinal.mk ι < κ → ∀ f : ι → Set κ.out, (∀ i, f i ∈ J) → (⋃ i, f i) ∈ J) ∧
    (∀ s : Set κ.out, s ∉ J → ∃ t ⊆ s, t ∉ J ∧ s \ t ∉ J) ∧
    (∃ A : ℕ → Set κ.out, (∀ n, A n ∉ J) ∧ ∀ s : Set κ.out, s ∉ J → ∃ n, A n \ s ∈ J)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_396784.main := by
  intro h1 h2 h3 F hF hmax hcif
  obtain ⟨I, huniv, hmono, hiUnion, hatom, hdense⟩ := h1 F hF hmax hcif
  exact h3 (h2 I huniv hmono hiUnion hatom hdense)

end OMA.R_mo_396784_R1
