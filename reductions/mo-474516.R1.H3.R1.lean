import OMAReductions.R_mo_474516_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Sub-reduction of mo-474516.R1.H3 to ideal coinvariants and an exhausting FG chain

This reduction splits `mo-474516.R1.H3` into three independent parts:
- `H1`: Finitely generated `G`-invariants of every cyclic `ℤ[G]`-module `ℤ[G] ⧸ K` imply
  finitely generated `G`-coinvariants `L ⧸ (I_G * L)` for every left ideal `L` of `ℤ[G]`.
- `H2`: Every countable non-finitely-generated group is the supremum of a strictly increasing
  chain of finitely generated subgroups.
- `H3`: Core contradiction from an exhausting strictly increasing chain of finitely generated
  subgroups, finitely generated cyclic invariants, finitely generated ideal coinvariants,
  and finitely generated subgroup abelianizations.
-/

namespace OMA.R_mo_474516_R1_H3_R1

/-- H1: Finitely generated cyclic invariants imply finitely generated ideal coinvariants
`L ⧸ (I_G * L)` for every left ideal `L` of `ℤ[G]`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G],
    (∀ K : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G ⧸ K),
        (∀ x ∈ s, ∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) ∧
        ∀ x : MonoidAlgebra ℤ G ⧸ K,
          (∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) →
          x ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G ⧸ K))) →
    ∀ L : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ L) ∧
        ∀ x ∈ L, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)),
          x - y ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} * L

/-- H2: Every countable non-finitely-generated group is a strictly increasing union of
finitely generated subgroups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Countable G],
    ¬ Group.FG G →
    ∃ H : ℕ → Subgroup G,
      (∀ n, (H n).FG) ∧
      (∀ n, H n < H (n + 1)) ∧
      (⨆ n, H n = ⊤)

/-- H3: Core contradiction given an exhausting strictly increasing FG chain,
cyclic invariants, ideal coinvariants, and subgroup abelianizations. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (H : ℕ → Subgroup G),
    (∀ n, (H n).FG) →
    (∀ n, H n < H (n + 1)) →
    (⨆ n, H n = ⊤) →
    (∀ K : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G ⧸ K),
        (∀ x ∈ s, ∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) ∧
        ∀ x : MonoidAlgebra ℤ G ⧸ K,
          (∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) →
          x ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G ⧸ K))) →
    (∀ L : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ L) ∧
        ∀ x ∈ L, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)),
          x - y ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} * L) →
    (∀ S : Subgroup G, Group.FG (Abelianization S)) →
    False

theorem main : H1 → H2 → H3 → OMA.R_mo_474516_R1.H3 := by
  intro h1 h2 h3 G _ _ hinv hab
  by_contra hnot
  rcases h2 G hnot with ⟨H, hfg, hlt, hsup⟩
  exact h3 G H hfg hlt hsup hinv (h1 G hinv) hab

end OMA.R_mo_474516_R1_H3_R1
