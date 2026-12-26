import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of mo-474516.R1.H3.R1.H3.R1.H3.R1.H3 via no non-abelian free subgroups,
finite generation of all solvable subgroups, and uniform augmentation-localization trapping.

This reduction splits `mo-474516.R1.H3.R1.H3.R1.H3.R1.H3` into four parts:
- `H1`: Ore-like non-disjointness of principal left ideals rules out injective homomorphisms
  from the rank-2 free group into `G`.
- `H2`: Finite generation of `Abelianization S` for every subgroup `S ≤ G` implies that every
  solvable subgroup of `G` is finitely generated.
- `H3`: Saturated-chain stabilization implies that there exists `N` such that every element of
  the augmentation ideal `I` is multiplied into `L (H N)` by some element of nonzero integer
  augmentation.
- `H4`: Core contradiction enriched with no rank-2 free subgroups, finite generation of all
  solvable subgroups, and uniform trapping of `I` into `L (H 0)`.
-/

namespace OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- H1: Ore-like non-disjointness implies `G` contains no non-abelian free subgroup of rank 2. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G],
    let I : Ideal (MonoidAlgebra ℤ G) :=
      Ideal.span {z | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
    (∀ a b : MonoidAlgebra ℤ G,
      (∀ r : MonoidAlgebra ℤ G, r * a = 0 → r = 0) →
      b ∉ I →
      Ideal.span {a} ⊓ Ideal.span {b} ≠ ⊥) →
    ∀ x y : G, ¬ Function.Injective (FreeGroup.lift (fun b : Bool => if b then x else y))

/-- H2: Finitely generated subgroup abelianizations imply every solvable subgroup is FG. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G],
    (∀ S : Subgroup G, Group.FG (Abelianization S)) →
    ∀ S : Subgroup G, Group.IsSolvable S → S.FG

/-- H3: Saturated-chain stabilization implies uniform integral trapping of `I` into `L (H N)`. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (H : ℕ → Subgroup G),
    let I : Ideal (MonoidAlgebra ℤ G) :=
      Ideal.span {z | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
    let L : Subgroup G → Ideal (MonoidAlgebra ℤ G) := fun S =>
      Ideal.span {z | ∃ h ∈ S, z = MonoidAlgebra.single h (1 : ℤ) - 1}
    (∀ n, H n < H (n + 1)) →
    (⨆ n, H n = ⊤) →
    (∀ (J : ℕ → Ideal (MonoidAlgebra ℤ G)),
      (∀ n, J n ≤ J (n + 1)) →
      (∀ n (m : ℕ), m ≠ 0 → ∀ x : MonoidAlgebra ℤ G, (m : ℤ) • x ∈ J n → x ∈ J n) →
      ∃ N : ℕ, ∀ n ≥ N, J (n + 1) ≤ J n ⊔ (I * J (n + 1))) →
    ∃ N : ℕ, ∀ x ∈ I, ∃ (m : ℕ) (s : MonoidAlgebra ℤ G),
      m ≠ 0 ∧ s - (m : ℤ) • (1 : MonoidAlgebra ℤ G) ∈ I ∧ s * x ∈ L (H N)

/-- H4: Core contradiction with no rank-2 free subgroups, FG solvable subgroups, and trapping
of `I` into `L (H 0)`. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (H : ℕ → Subgroup G),
    let I : Ideal (MonoidAlgebra ℤ G) :=
      Ideal.span {z | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
    let L : Subgroup G → Ideal (MonoidAlgebra ℤ G) := fun S =>
      Ideal.span {z | ∃ h ∈ S, z = MonoidAlgebra.single h (1 : ℤ) - 1}
    (∀ n, (H n).FG) →
    (∀ n, H n < H (n + 1)) →
    (⨆ n, H n = ⊤) →
    (∀ K : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G ⧸ K),
        (∀ x ∈ s, ∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) ∧
        ∀ x : MonoidAlgebra ℤ G ⧸ K,
          (∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) →
          x ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G ⧸ K))) →
    (∀ J : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ J) ∧
        ∀ x ∈ J, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)), x - y ∈ I * J) →
    (∀ S : Subgroup G, Group.FG (Abelianization S)) →
    (∀ (J : ℕ → Ideal (MonoidAlgebra ℤ G)),
      (∀ n, J n ≤ J (n + 1)) →
      (∀ n (m : ℕ), m ≠ 0 → ∀ x : MonoidAlgebra ℤ G, (m : ℤ) • x ∈ J n → x ∈ J n) →
      ∃ N : ℕ, ∀ n ≥ N, J (n + 1) ≤ J n ⊔ (I * J (n + 1))) →
    (∀ n, L (H (n + 1)) ≤ L (H n) ⊔ (I * L (H (n + 1)))) →
    (∀ n (g : G), (∀ h : G, g * h * g⁻¹ ∈ H n ↔ h ∈ H n) → g ∈ H n) →
    (∀ J : ℕ → Ideal (MonoidAlgebra ℤ G), iSupIndep J → ∃ N : ℕ, ∀ n ≥ N, J n ≤ I * J n) →
    (∀ a b : MonoidAlgebra ℤ G, (∀ r, r * a = 0 → r = 0) → b ∉ I → Ideal.span {a} ⊓ Ideal.span {b} ≠ ⊥) →
    (∀ x y : G, ¬ Function.Injective (FreeGroup.lift (fun b : Bool => if b then x else y))) →
    (∀ S : Subgroup G, Group.IsSolvable S → S.FG) →
    (∀ x ∈ I, ∃ (m : ℕ) (s : MonoidAlgebra ℤ G),
      m ≠ 0 ∧ s - (m : ℤ) • (1 : MonoidAlgebra ℤ G) ∈ I ∧ s * x ∈ L (H 0)) →
    False

private lemma mono_of_lt {G : Type} [Group G] {H : ℕ → Subgroup G}
    (hlt : ∀ n, H n < H (n + 1)) : Monotone H := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hlt _).le

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 G _ _ H I L hfg hlt hsup hinv hcoinv hab hsat hstab hsn hind hore
  have hnofree := h1 G hore
  have hsolv := h2 G hab
  rcases h3 G H hlt hsup hsat with ⟨N, hN⟩
  let H' : ℕ → Subgroup G := fun k => H (N + k)
  have hH'_fg : ∀ k, (H' k).FG := fun k => hfg (N + k)
  have hH'_lt : ∀ k, H' k < H' (k + 1) := by
    intro k
    change H (N + k) < H (N + (k + 1))
    rw [show N + (k + 1) = (N + k) + 1 by omega]
    exact hlt (N + k)
  have hH'_sup : ⨆ k, H' k = ⊤ := by
    apply le_antisymm le_top
    rw [← hsup]
    apply iSup_le
    intro n
    have hle : H n ≤ H (N + n) := mono_of_lt hlt (Nat.le_add_left n N)
    exact hle.trans (le_iSup H' n)
  have hH'_stab : ∀ k,
      Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ H' (k + 1), z = MonoidAlgebra.single h (1 : ℤ) - 1} ≤
        Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ H' k, z = MonoidAlgebra.single h (1 : ℤ) - 1} ⊔
          (Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} *
            Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ H' (k + 1), z = MonoidAlgebra.single h (1 : ℤ) - 1}) := by
    intro k
    have hstep := hstab (N + k)
    simpa [H', Nat.add_assoc] using hstep
  have hH'_sn : ∀ k (g : G), (∀ h : G, g * h * g⁻¹ ∈ H' k ↔ h ∈ H' k) → g ∈ H' k := by
    intro k g hg
    exact hsn (N + k) g hg
  have hH'_trap :
      ∀ x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1},
        ∃ (m : ℕ) (s : MonoidAlgebra ℤ G),
          m ≠ 0 ∧
          s - (m : ℤ) • (1 : MonoidAlgebra ℤ G) ∈
            Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} ∧
          s * x ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ h ∈ H' 0, z = MonoidAlgebra.single h (1 : ℤ) - 1} := by
    simpa [H'] using hN
  exact h4 G H' hH'_fg hH'_lt hH'_sup hinv hcoinv hab hsat hH'_stab hH'_sn hind hore hnofree hsolv hH'_trap

end OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1
