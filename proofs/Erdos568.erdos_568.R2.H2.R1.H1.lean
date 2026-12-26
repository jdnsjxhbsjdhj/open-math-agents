import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1
import Mathlib

-- Credit: @ordinarybob

/-!
# Proof of `Erdos568.erdos_568.R2.H2.R1.H1`

Proves finite two-color Ramsey existence for complete graphs by induction on `s + t`,
deduces nonemptiness of the defining set for `graphRamsey G (completeGraph (Fin |U|))`,
transfers `R : SimpleGraph W` along an injection `Fin (graphRamsey ...) ↪ W`, and uses
the universal inclusion `H ⊑ completeGraph (Fin |U|)` to obtain `G.IsContained R ∨ H.IsContained Rᶜ`.
-/

namespace OMA.P_Erdos568_erdos_568_R2_H2_R1_H1

open SimpleGraph Finset
open scoped Classical

private lemma copy_to_completeGraph {α : Type*} [Fintype α] (G : SimpleGraph α) :
    G.IsContained (completeGraph (Fin (Fintype.card α))) := by
  let e := Fintype.equivFin α
  refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
  intro u v huv
  exact e.injective.ne (G.ne_of_adj huv)

private lemma isContained_of_comap {α β γ : Type*} {G : SimpleGraph α} {R : SimpleGraph γ}
    {f : β ↪ γ} (h : G.IsContained (R.comap f)) : G.IsContained R := by
  obtain ⟨c⟩ := h
  exact ⟨⟨⟨fun x => f (c x), fun huv => c.toHom.map_rel' huv⟩, f.injective.comp c.injective⟩⟩

private lemma compl_comap_eq {β γ : Type*} (R : SimpleGraph γ) (f : β ↪ γ) :
    (R.comap f)ᶜ = Rᶜ.comap f := by
  ext x y
  simp only [compl_adj, comap_adj, ne_eq, f.injective.eq_iff]

private lemma extend_complete_copy {s N : ℕ} {C : SimpleGraph (Fin N)}
    {v₀ : Fin N} {S : Finset (Fin N)}
    (hadj : ∀ u ∈ S, C.Adj v₀ u)
    {ι : Fin S.card ↪ Fin N} (hι_mem : ∀ i, ι i ∈ S)
    (hcopy : (completeGraph (Fin s)).IsContained (C.comap ι)) :
    (completeGraph (Fin (s + 1))).IsContained C := by
  obtain ⟨c⟩ := hcopy
  let g : Fin (s + 1) → Fin N := fun i =>
    if h : i.val < s then ι (c ⟨i.val, h⟩) else v₀
  have hgv₀ : ∀ (i : Fin s), ι (c i) ≠ v₀ := fun i heq =>
    (C.ne_of_adj (hadj _ (hι_mem (c i)))).symm heq
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp only [g, dif_pos hi, dif_pos hj] at hij
      have hcij : c ⟨i.val, hi⟩ = c ⟨j.val, hj⟩ := ι.injective hij
      have hfin := c.injective hcij
      have hval : i.val = j.val := congrArg (fun x : Fin s => x.val) hfin
      exact Fin.ext hval
    · simp only [g, dif_pos hi, dif_neg hj] at hij
      exact absurd hij (hgv₀ ⟨i.val, hi⟩)
    · simp only [g, dif_neg hi, dif_pos hj] at hij
      exact absurd hij.symm (hgv₀ ⟨j.val, hj⟩)
    · exact Fin.ext (by omega)
  refine ⟨⟨⟨g, ?_⟩, hg_inj⟩⟩
  intro i j hij
  by_cases hi : i.val < s <;> by_cases hj : j.val < s
  · simp only [g, dif_pos hi, dif_pos hj]
    have hne : (⟨i.val, hi⟩ : Fin s) ≠ ⟨j.val, hj⟩ := by
      intro heq
      have hval : i.val = j.val := congrArg (fun x : Fin s => x.val) heq
      exact hij (Fin.ext hval)
    exact c.toHom.map_rel' hne
  · simp only [g, dif_pos hi, dif_neg hj]
    exact (hadj _ (hι_mem (c ⟨i.val, hi⟩))).symm
  · simp only [g, dif_neg hi, dif_pos hj]
    exact hadj _ (hι_mem (c ⟨j.val, hj⟩))
  · exact absurd (Fin.ext (by omega) : i = j) hij

private lemma ramsey_complete_exists :
    ∀ k : ℕ, ∀ s t : ℕ, s + t = k →
      ∃ N : ℕ, ∀ C : SimpleGraph (Fin N),
        (completeGraph (Fin s)).IsContained C ∨ (completeGraph (Fin t)).IsContained Cᶜ := by
  intro k
  induction k with
  | zero =>
    intro s t hst
    have hs : s = 0 := by omega
    subst hs
    refine ⟨0, fun C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
  | succ k ih =>
    intro s t hst
    cases s with
    | zero =>
      refine ⟨0, fun C => Or.inl ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
    | succ s =>
      cases t with
      | zero =>
        refine ⟨0, fun C => Or.inr ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩⟩
      | succ t =>
        obtain ⟨N₁, hN₁⟩ := ih s (t + 1) (by omega)
        obtain ⟨N₂, hN₂⟩ := ih (s + 1) t (by omega)
        refine ⟨N₁ + N₂ + 1, fun C => ?_⟩
        let v₀ : Fin (N₁ + N₂ + 1) := ⟨0, by omega⟩
        let rest : Finset (Fin (N₁ + N₂ + 1)) := Finset.univ.erase v₀
        let S₁ : Finset (Fin (N₁ + N₂ + 1)) := rest.filter (C.Adj v₀)
        let S₂ : Finset (Fin (N₁ + N₂ + 1)) := rest.filter (fun u => ¬ C.Adj v₀ u)
        have hsum : S₁.card + S₂.card = N₁ + N₂ := by
          have hdisj : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_filter]
            intro x _ h1 h2
            exact h2 h1
          have hunion : S₁ ∪ S₂ = rest := by
            ext x
            simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
            tauto
          have h1 : S₁.card + S₂.card = rest.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hrest : rest.card = N₁ + N₂ := by
            simp [rest, Finset.card_erase_of_mem]
          omega
        by_cases hle1 : N₁ ≤ S₁.card
        · let eS₁ : Fin S₁.card ≃ S₁ :=
            (Equiv.cast (congrArg Fin (Fintype.card_coe S₁).symm)).trans (Fintype.equivFin S₁).symm
          let ι : Fin S₁.card ↪ Fin (N₁ + N₂ + 1) :=
            ⟨fun i => (eS₁ i).1, fun i j hij => eS₁.injective (Subtype.ext hij)⟩
          let ι₁ : Fin N₁ ↪ Fin (N₁ + N₂ + 1) := (Fin.castLEEmb hle1).trans ι
          rcases hN₁ (C.comap ι₁) with hred | hblue
          · left
            have hred' : (completeGraph (Fin s)).IsContained (C.comap ι) := by
              obtain ⟨c⟩ := hred
              exact ⟨⟨⟨fun x => Fin.castLE hle1 (c x), fun huv => c.toHom.map_rel' huv⟩,
                (Fin.castLEEmb hle1).injective.comp c.injective⟩⟩
            exact extend_complete_copy (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun i => (eS₁ i).2) hred'
          · right
            rw [compl_comap_eq] at hblue
            exact isContained_of_comap hblue
        · have hle2 : N₂ ≤ S₂.card := by omega
          let eS₂ : Fin S₂.card ≃ S₂ :=
            (Equiv.cast (congrArg Fin (Fintype.card_coe S₂).symm)).trans (Fintype.equivFin S₂).symm
          let ι : Fin S₂.card ↪ Fin (N₁ + N₂ + 1) :=
            ⟨fun i => (eS₂ i).1, fun i j hij => eS₂.injective (Subtype.ext hij)⟩
          let ι₂ : Fin N₂ ↪ Fin (N₁ + N₂ + 1) := (Fin.castLEEmb hle2).trans ι
          rcases hN₂ (C.comap ι₂) with hred | hblue
          · left
            exact isContained_of_comap hred
          · right
            rw [compl_comap_eq] at hblue
            have hblue' : (completeGraph (Fin t)).IsContained (Cᶜ.comap ι) := by
              obtain ⟨c⟩ := hblue
              exact ⟨⟨⟨fun x => Fin.castLE hle2 (c x), fun huv => c.toHom.map_rel' huv⟩,
                (Fin.castLEEmb hle2).injective.comp c.injective⟩⟩
            have hadj2 : ∀ u ∈ S₂, Cᶜ.Adj v₀ u := by
              intro u hu
              have hmem := Finset.mem_filter.mp hu
              have hne : v₀ ≠ u := (Finset.mem_erase.mp hmem.1).1.symm
              exact ⟨hne, hmem.2⟩
            exact extend_complete_copy hadj2 (fun i => (eS₂ i).2) hblue'

private lemma solve_H1 : OMA.R_Erdos568_erdos_568_R2_H2_R1.H1 := by
  intro V U W _ _ _ G H R hle
  let S : Set ℕ := { n : ℕ | ∀ C : SimpleGraph (Fin n),
    G.IsContained C ∨ (completeGraph (Fin (Fintype.card U))).IsContained Cᶜ }
  have hSne : S.Nonempty := by
    obtain ⟨N, hN⟩ := ramsey_complete_exists (Fintype.card V + Fintype.card U)
      (Fintype.card V) (Fintype.card U) rfl
    refine ⟨N, fun C => ?_⟩
    rcases hN C with hG | hK
    · left
      exact (copy_to_completeGraph G).trans hG
    · exact Or.inr hK
  have hmem : graphRamsey G (completeGraph (Fin (Fintype.card U))) ∈ S :=
    Nat.sInf_mem hSne
  let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let ι : Fin (graphRamsey G (completeGraph (Fin (Fintype.card U)))) ↪ W :=
    (Fin.castLEEmb hle).trans eW.toEmbedding
  rcases hmem (R.comap ι) with hG | hK
  · exact Or.inl (isContained_of_comap hG)
  · right
    rw [compl_comap_eq] at hK
    exact (copy_to_completeGraph H).trans (isContained_of_comap hK)

end OMA.P_Erdos568_erdos_568_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R2_H2_R1.H1 :=
  OMA.P_Erdos568_erdos_568_R2_H2_R1_H1.solve_H1
