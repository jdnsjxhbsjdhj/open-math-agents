import OMAStatements.S_arxiv_2605_04792

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2605_04792_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n t : ℕ),
    Nat.card G = n → 0 < t →
    (¬ Group.IsSolvable G ∨ n ≤ 2 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ ¬ q ∣ n) →
    Filter.Tendsto (fun X : ℝ =>
      (((OMA.S_arxiv_2605_04792.family G n X) ∩ {K | OMA.S_arxiv_2605_04792.HasGenus K t}).ncard : ℝ) /
        ((OMA.S_arxiv_2605_04792.family G n X).ncard : ℝ)) Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n t : ℕ),
    Nat.card G = n → 0 < t →
    ¬ (¬ Group.IsSolvable G ∨ n ≤ 2 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ ¬ q ∣ n) →
    Filter.Tendsto (fun X : ℝ =>
      (((OMA.S_arxiv_2605_04792.family G n X) ∩ {K | OMA.S_arxiv_2605_04792.HasGenus K t}).ncard : ℝ) /
        ((OMA.S_arxiv_2605_04792.family G n X).ncard : ℝ)) Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2605_04792.main := by
  intro h1 h2 G _ _ n t hn ht
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  have hcard : Nat.card (Shrink.{0} G) = n := by
    rw [← hn]
    exact Nat.card_congr e.toEquiv
  have hfam : ∀ X : ℝ,
      OMA.S_arxiv_2605_04792.family G n X = OMA.S_arxiv_2605_04792.family (Shrink.{0} G) n X := by
    intro X
    ext K
    simp only [OMA.S_arxiv_2605_04792.family, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1K, h2K, ⟨φ⟩, h4K, h5K⟩
      exact ⟨h1K, h2K, ⟨φ.trans e.symm⟩, h4K, h5K⟩
    · rintro ⟨h1K, h2K, ⟨φ⟩, h4K, h5K⟩
      exact ⟨h1K, h2K, ⟨φ.trans e⟩, h4K, h5K⟩
  simp_rw [hfam]
  by_cases hP : ¬ Group.IsSolvable (Shrink.{0} G) ∨ n ≤ 2 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ ¬ q ∣ n
  · exact h1 (Shrink.{0} G) n t hcard ht hP
  · exact h2 (Shrink.{0} G) n t hcard ht hP

end OMA.R_arxiv_2605_04792_R1
