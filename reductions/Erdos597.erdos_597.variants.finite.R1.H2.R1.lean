import OMAReductions.R_Erdos597_erdos_597_variants_finite_R1

/-!
A colouring missing a finite K₄-free graph has a least order of failure.
At that order we may add edges until the missing graph is K₄-saturated.
The blue graph is then universal for all smaller K₄-free graphs, but cannot
even contain a clique of the critical order. The open step asks for a red
ordinal clique under these simultaneous restrictions.
-/

namespace OMA.R_Erdos597_erdos_597_variants_finite_R1_H2_R1

open Cardinal Ordinal SimpleGraph
open scoped Cardinal Ordinal

/-- Finite saturation on the original vertex set. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W), G.CliqueFree 4 →
    ∃ M : SimpleGraph W, G ≤ M ∧ Maximal (fun F : SimpleGraph W => F.CliqueFree 4) M

theorem saturation : H1 := by
  intro W _ G hG
  let S : Set (SimpleGraph W) := {F | G ≤ F ∧ F.CliqueFree 4}
  obtain ⟨M, hM, hm⟩ := S.toFinite.exists_maximal ⟨G, le_rfl, hG⟩
  change G ≤ M ∧ M.CliqueFree 4 at hM
  exact ⟨M, hM.1, hM.2, fun F hF hle => hm ⟨hM.1.trans hle, hF⟩ hle⟩

/-- The critical order case. Containment here only requires preservation of edges. -/
def H2 : Prop :=
  ∀ (red blue : SimpleGraph ((ω_ 1) ^ (2 : ℕ) : Ordinal.{0}).ToType),
    IsCompl red blue →
    ∀ (W : Type) [Fintype W] (M : SimpleGraph W),
      Maximal (fun F : SimpleGraph W => F.CliqueFree 4) M →
      (∀ (V : Type) [Fintype V] (F : SimpleGraph V),
        Fintype.card V < Fintype.card W → F.CliqueFree 4 → F ⊑ blue) →
      ¬ (completeGraph W ⊑ blue) →
      ¬ (M ⊑ blue) →
      ∃ s, red.IsClique s ∧ typeLT s = (ω_ 1) * ω

theorem main : H1 → H2 → OMA.R_Erdos597_erdos_597_variants_finite_R1.H2 := by
  classical
  intro hsat hcrit W _ G hG _ red blue hc
  by_cases hg : G ⊑ blue
  · obtain ⟨f⟩ := hg
    exact Or.inr ⟨f.toHom, f.injective, fun _ _ hab => f.toHom.map_adj hab⟩
  left
  let missing : ℕ → Prop := fun n =>
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V),
      Fintype.card V = n ∧ F.CliqueFree 4 ∧ ¬ (F ⊑ blue)
  have hex : ∃ n, missing n := ⟨_, W, inferInstance, G, rfl, hG, hg⟩
  obtain ⟨V, inst, F, hcard, hF, hmiss⟩ := Nat.find_spec hex
  obtain ⟨M, hle, hmax⟩ := hsat V F hF
  have hm : ¬ (M ⊑ blue) := fun h => hmiss (h.mono_left hle)
  apply hcrit red blue hc V M hmax _ _ hm
  · intro U iU K hlt hK
    by_contra hn
    rw [hcard] at hlt
    exact Nat.find_min hex hlt ⟨U, iU, K, rfl, hK, hn⟩
  · exact fun h => hm (h.mono_left le_top)

end OMA.R_Erdos597_erdos_597_variants_finite_R1_H2_R1
