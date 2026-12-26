import OMAStatements.S_mo_163306

/-!
# Distinctness of `M ≠ N` and Non-Isomorphism `C_4 ≇ C_2 × C_2` in mo-163306

Because every element of `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` squares to `1` while
`Multiplicative.ofAdd (1 : ZMod 4)` does not, `Multiplicative (ZMod 4)` and the Klein four-group are
non-isomorphic; consequently any candidate `(P, M, N)` in `mo-163306` satisfies `M ≠ N` and `M < ⊤`,
`N < ⊤`.
-/

namespace OMA.R_mo_163306_R1

/-- Non-isomorphism `C_4 ≇ C_2 × C_2` and consequent distinctness `M ≠ N` with `M < ⊤`, `N < ⊤`. -/
def H1 : Prop :=
  ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
  ∀ (P : Type) [Group P] (M N : Subgroup P) [M.Normal] [N.Normal],
    Nonempty (P ⧸ M ≃* Multiplicative (ZMod 4)) →
    Nonempty (P ⧸ N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
    M ≠ N

/-- Existence of a finite `2`-group meeting `mo-163306` with distinct normal subgroups `M ≠ N`. -/
def H2 : Prop :=
  ¬ Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (M N : Subgroup P)
    (_ : M.Normal) (_ : N.Normal),
    M ≠ N ∧
    IsPGroup 2 P ∧
    Nonempty (M ≃* N) ∧
    Nonempty (P ⧸ M ≃* Multiplicative (ZMod 4)) ∧
    Nonempty (P ⧸ N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)

theorem main : H1 → H2 → type_of% @OMA.S_mo_163306.main := by
  rintro ⟨hnoniso, _⟩ h2
  obtain ⟨P, hG, hF, M, N, hMN, hNN, _, hp, hiso, hqM, hqN, hinter⟩ := h2 hnoniso
  exact ⟨P, hG, hF, M, N, hMN, hNN, hp, hiso, hqM, hqN, hinter⟩

end OMA.R_mo_163306_R1
