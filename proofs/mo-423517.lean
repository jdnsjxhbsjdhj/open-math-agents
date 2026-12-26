import OMAStatements.S_mo_423517

open OMA.S_mo_423517

namespace OMA.P423517

variable {Γ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)} {P : Set Ordinal.{0}}

theorem mem_M (ξ κ : Ordinal.{0}) : κ ∈ M Γ P ξ ↔ κ ∈ P ∧ ∀ β, β < ξ → Indescribable Γ (M Γ P β) κ := by
  rw [M]
  rfl

theorem anti (β ξ : Ordinal.{0}) (h : β ≤ ξ) : M Γ P ξ ⊆ M Γ P β := by
  intro κ hκ
  rw [mem_M] at hκ ⊢
  exact ⟨hκ.1, fun γ hγ => hκ.2 γ (lt_of_lt_of_le hγ h)⟩

theorem least (β ξ : Ordinal.{0}) (h : β < ξ) (κ : Ordinal.{0}) (hκ : κ ∈ M Γ P ξ)
    (φ : Ordinal.{0} → Set Ordinal.{0} → Prop) (hφ : φ ∈ Γ) (A : Set Ordinal.{0}) (hA : φ κ (A ∩ Set.Iio κ)) :
    ∃ π, IsLeast {ρ | ρ ∈ M Γ P β ∧ φ ρ (A ∩ Set.Iio ρ)} π ∧ π < κ ∧ π ∉ M Γ P (Order.succ β) := by
  obtain ⟨π0, h1, h2, h3⟩ := ((mem_M ξ κ).1 hκ).2 β h φ hφ A hA
  let S : Set Ordinal.{0} := {ρ | ρ ∈ M Γ P β ∧ φ ρ (A ∩ Set.Iio ρ)}
  have hS : S.Nonempty := ⟨π0, h1, h3⟩
  have hm : sInf S ∈ S := csInf_mem hS
  have hl : ∀ ρ ∈ S, sInf S ≤ ρ := fun ρ hρ => csInf_le' hρ
  refine ⟨sInf S, ⟨hm, fun ρ hρ => hl ρ hρ⟩, lt_of_le_of_lt (hl π0 ⟨h1, h3⟩) h2, ?_⟩
  intro hs
  obtain ⟨π1, k1, k2, k3⟩ := ((mem_M _ _).1 hs).2 β (Order.lt_succ β) φ hφ A hm.2
  exact absurd (hl π1 ⟨k1, k3⟩) (not_le.2 k2)

theorem bound (hT : (fun _ _ => True) ∈ Γ) (ξ : Ordinal.{0}) : ∀ κ ∈ M Γ P ξ, ξ ≤ κ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro κ hκ
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨π, h1, h2, -⟩ := ((mem_M ξ κ).1 hκ).2 κ hlt _ hT ∅ trivial
    exact absurd (ih κ hlt π h1) (not_le.2 h2)

theorem all (Δ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (hE : Expresses Γ Δ P) (κ : Ordinal.{0}) (hP : κ ∈ P)
    (hκ : Indescribable Δ P κ) (ξ : Ordinal.{0}) : ξ ≤ κ → κ ∈ M Γ P ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξ
    rw [mem_M]
    refine ⟨hP, fun β hβ φ hφ A hA => ?_⟩
    have hβκ : β < κ := lt_of_lt_of_le hβ hξ
    obtain ⟨ψ, hψ, B, hB⟩ := hE φ hφ A β
    obtain ⟨π, h1, h2, h3⟩ := hκ ψ hψ B ((hB κ hP).2 ⟨hβκ, hA, ih β hβ hβκ.le⟩)
    have h4 := (hB π h1).1 h3
    exact ⟨π, h4.2.2, h2, h4.2.1⟩

end OMA.P423517

theorem OMA.solution : type_of% @OMA.S_mo_423517.main := by
  intro Γ P hT
  refine ⟨⟨?_, OMA.P423517.anti, OMA.P423517.bound hT⟩, OMA.P423517.least, ?_⟩
  · ext κ
    rw [OMA.P423517.mem_M]
    exact ⟨fun h => h.1, fun h => ⟨h, fun β hβ => absurd hβ not_lt_zero⟩⟩
  · intro Δ hE κ hP hκ
    have h := OMA.P423517.all Δ hE κ hP hκ
    refine ⟨h, fun β hβ => ?_⟩
    obtain ⟨π, h1, h2, h3⟩ := OMA.P423517.least β κ hβ κ (h κ le_rfl) _ hT ∅ trivial
    exact ⟨π, h2, h1.1.1, h3⟩
