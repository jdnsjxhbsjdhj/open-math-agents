import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1

namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R2

open SimpleGraph Filter

/-- The two-block obstruction below the critical order. -/
def H1 : Prop :=
  ∀ (n m : ℕ), m < 2 * n - 1 → ∃ C : SimpleGraph (Fin m),
    ¬ (⊤ : SimpleGraph (Fin 3)).IsContained C ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → ¬ G.IsContained Cᶜ

/-- Complete a sparse graph to the prescribed edge count by adding missing edges. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard ≤ 2 * n + 1 →
    ∃ D : SimpleGraph (Fin n), G ≤ D ∧ D.edgeSet.ncard = 2 * n + 1

/-- Only saturated triangle-free hosts with independence number below n
and guests at the exact edge budget need to be considered. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ C : SimpleGraph (Fin (2 * n - 1)),
    Maximal (fun B => ¬ (⊤ : SimpleGraph (Fin 3)).IsContained B) C →
    ¬ (⊤ : SimpleGraph (Fin n)).IsContained Cᶜ →
    ∀ D : SimpleGraph (Fin n), D.Connected → D.edgeSet.ncard = 2 * n + 1 →
      D.IsContained Cᶜ

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1.H1 := by
  classical
  intro lower extend pack
  unfold H3 at pack
  unfold OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1.H1
  filter_upwards [pack, eventually_ge_atTop 6] with n hp hn
  apply Nat.lt_of_succ_le
  apply Erdos1182.le_F
  · rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left n (show 5 ≤ n - 1 by omega)
    omega
  intro G hc he
  obtain ⟨D, hGD, hd⟩ := extend n hn G he
  let S := {m : ℕ | ∀ C : SimpleGraph (Fin m),
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ}
  have hu : 2 * n - 1 ∈ S := by
    intro C
    by_cases ht : (⊤ : SimpleGraph (Fin 3)).IsContained C
    · exact Or.inl ht
    right
    let T := {B : SimpleGraph (Fin (2 * n - 1)) |
      C ≤ B ∧ ¬ (⊤ : SimpleGraph (Fin 3)).IsContained B}
    obtain ⟨B, ⟨hCB, hb⟩, hm⟩ :=
      (Set.toFinite T).exists_maximal (show T.Nonempty from ⟨C, le_rfl, ht⟩)
    have hmax : Maximal (fun A => ¬ (⊤ : SimpleGraph (Fin 3)).IsContained A) B :=
      ⟨hb, fun A ha hBA => hm ⟨hCB.trans hBA, ha⟩ hBA⟩
    apply IsContained.mono_right _ (compl_le_compl hCB)
    by_cases hk : (⊤ : SimpleGraph (Fin n)).IsContained Bᶜ
    · exact IsContained.mono_left le_top hk
    exact IsContained.mono_left hGD (hp B hmax hk D (hc.mono hGD) hd)
  change sInf S = 2 * n - 1
  refine le_antisymm (Nat.sInf_le hu) ?_
  by_contra! h
  obtain ⟨C, ht, hg⟩ := lower n _ h
  exact hg G hc ((Nat.sInf_mem (show S.Nonempty from ⟨_, hu⟩) C).resolve_left ht)

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R2
