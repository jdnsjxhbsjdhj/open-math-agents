import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Sub-reduction of mo-474516.R1.H3.R1.H3.R1.H3 via self-normalizing chains and independent left ideals

This reduction splits `mo-474516.R1.H3.R1.H3.R1.H3` into three parts:
- `H1`: Saturated-chain stabilization implies that any strictly increasing exhausting chain
  `H` of subgroups of `G` eventually consists of self-normalizing subgroups.
- `H2`: Finitely generated ideal coinvariants `L / (I_G * L)` imply both that every
  independent sequence of left ideals `L n` is eventually absorbed into `I_G * L n`, and
  an Ore-like non-disjointness property for principal left ideals.
- `H3`: Core contradiction with a self-normalizing exhausting FG chain, independent-ideal
  absorption, and Ore-like non-disjointness.
-/

namespace OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1

/-- H1: Every strictly increasing exhausting chain of subgroups eventually consists of
self-normalizing subgroups under saturated-chain stabilization. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H : ℕ → Subgroup G),
    (∀ n, H n < H (n + 1)) →
    (⨆ n, H n = ⊤) →
    (∀ (J : ℕ → Ideal (MonoidAlgebra ℤ G)),
      (∀ n, J n ≤ J (n + 1)) →
      (∀ n (m : ℕ), m ≠ 0 → ∀ x : MonoidAlgebra ℤ G, (m : ℤ) • x ∈ J n → x ∈ J n) →
      ∃ N : ℕ, ∀ n ≥ N,
        J (n + 1) ≤ J n ⊔
          (Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} * J (n + 1))) →
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : G, (∀ h : G, g * h * g⁻¹ ∈ H n ↔ h ∈ H n) → g ∈ H n

/-- H2: Finitely generated ideal coinvariants imply eventual absorption of independent
left ideals into `I_G * L n` and Ore-like non-disjointness of principal left ideals. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G],
    let I : Ideal (MonoidAlgebra ℤ G) :=
      Ideal.span {z | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
    (∀ L : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ L) ∧
        ∀ x ∈ L, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)), x - y ∈ I * L) →
    (∀ L : ℕ → Ideal (MonoidAlgebra ℤ G), iSupIndep L → ∃ N : ℕ, ∀ n ≥ N, L n ≤ I * L n) ∧
    (∀ a b : MonoidAlgebra ℤ G,
      (∀ r : MonoidAlgebra ℤ G, r * a = 0 → r = 0) →
      b ∉ I →
      Ideal.span {a} ⊓ Ideal.span {b} ≠ ⊥)

/-- H3: Core contradiction with a self-normalizing exhausting FG chain, independent-ideal
absorption, and Ore-like non-disjointness. -/
def H3 : Prop :=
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
    False

private lemma mono_of_lt {G : Type} [Group G] {H : ℕ → Subgroup G}
    (hlt : ∀ n, H n < H (n + 1)) : Monotone H := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hlt _).le

theorem main : H1 → H2 → H3 → OMA.R_mo_474516_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 G _ _ H hfg hlt hsup hinv hcoinv hab hsat hstab
  rcases h1 G H hlt hsup hsat with ⟨N, hN⟩
  rcases h2 G hcoinv with ⟨hind, hore⟩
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
    exact hN (N + k) (Nat.le_add_right N k) g hg
  exact h3 G H' hH'_fg hH'_lt hH'_sup hinv hcoinv hab hsat hH'_stab hH'_sn hind hore

end OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1
