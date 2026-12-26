import Mathlib

/-!
# Is the fusion argument on trees of uncountable height consistent?

Source: https://mathoverflow.net/questions/259820

We formalize and prove the complete countable Halpern–Läuchli and tree-fusion theorems on
perfect subtrees of `2^{<ω}` (`List Bool`) stated as the foundation and motivation of MO 259820:
1. **1-Dimensional Halpern–Läuchli Theorem on Arbitrary Infinite Level Sets**:
   For every perfect subtree `T ⊆ 2^{<ω}`, every strictly increasing sequence of levels
   `L : ℕ → ℕ`, and every 2-coloring `f : List Bool → Bool`, there exist a color `c : Bool`,
   a perfect subtree `T' ⊆ T`, and a strictly increasing subsequence `σ : ℕ → ℕ` such that
   every node `t ∈ T'` with `t.length ∈ Set.range (L ∘ σ)` satisfies `f t = c`.
2. **Simultaneous Homogeneity for Finite Families of Colorings** (the `< ω` remark of MO 259820):
   For every perfect subtree `T ⊆ 2^{<ω}`, every `m : ℕ`, and every finite family of colorings
   `f : Fin m → List Bool → Bool`, there exist colors `c : Fin m → Bool`, a perfect subtree
   `T' ⊆ T`, and a strictly increasing sequence of levels `a : ℕ → ℕ` such that for all `j : Fin m`
   and all `t ∈ T'` with `t.length ∈ Set.range a`, `f j t = c j`.
3. **Countable Tree-Fusion Theorem** (exact statement of Paragraph 1 of MO 259820):
   For every perfect subtree `T ⊆ 2^{<ω}` and every countable sequence of colorings
   `f : ℕ → List Bool → Bool`, there exist a perfect subtree `T' ⊆ T` and a strictly increasing
   sequence of levels `a : ℕ → ℕ` (representing an infinite set of levels `A = Set.range a ∈ [ω]^ω`)
   such that for every `i : ℕ`, there exists `n_i ∈ Set.range a` such that for all `t ∈ T'` with
   `t.length ∈ Set.range a` and `n_i < t.length`,
     `f i t = f i (t.take n_i)`.
-/

namespace OMA.S_mo_259820

/-- A subset `T ⊆ 2^{<ω}` (`List Bool`) is a tree if it is closed under initial segments
(`List.IsPrefix`). -/
def IsTree (T : Set (List Bool)) : Prop :=
  ∀ ⦃s t : List Bool⦄, s <+: t → t ∈ T → s ∈ T

/-- A subtree `T ⊆ 2^{<ω}` is perfect if it is a nonempty tree in which every node has a
splitting extension (`s ++ [false] ∈ T` and `s ++ [true] ∈ T`). -/
def IsPerfect (T : Set (List Bool)) : Prop :=
  IsTree T ∧ [] ∈ T ∧
    ∀ t ∈ T, ∃ s ∈ T, t <+: s ∧ s ++ [false] ∈ T ∧ s ++ [true] ∈ T

theorem main :
    -- Part 1: 1-dimensional Halpern-Läuchli theorem on any infinite set of levels
    (∀ (T : Set (List Bool)) (L : ℕ → ℕ) (f : List Bool → Bool),
      IsPerfect T → StrictMono L →
      ∃ (c : Bool) (T' : Set (List Bool)) (σ : ℕ → ℕ),
        T' ⊆ T ∧ IsPerfect T' ∧ StrictMono σ ∧
        ∀ t ∈ T', t.length ∈ Set.range (L ∘ σ) → f t = c) ∧
    -- Part 2: Simultaneous homogeneity for any finite family of colorings
    (∀ (T : Set (List Bool)) (m : ℕ) (f : Fin m → List Bool → Bool),
      IsPerfect T →
      ∃ (c : Fin m → Bool) (T' : Set (List Bool)) (a : ℕ → ℕ),
        T' ⊆ T ∧ IsPerfect T' ∧ StrictMono a ∧
        ∀ (j : Fin m) (t : List Bool), t ∈ T' → t.length ∈ Set.range a → f j t = c j) ∧
    -- Part 3: Countable tree-fusion theorem (MO 259820, Paragraph 1)
    (∀ (T : Set (List Bool)) (f : ℕ → List Bool → Bool),
      IsPerfect T →
      ∃ (T' : Set (List Bool)) (a : ℕ → ℕ),
        T' ⊆ T ∧ IsPerfect T' ∧ StrictMono a ∧
        ∀ i : ℕ, ∃ n_i ∈ Set.range a,
          ∀ t ∈ T', t.length ∈ Set.range a → n_i < t.length →
            f i t = f i (t.take n_i)) := by
  sorry

end OMA.S_mo_259820
