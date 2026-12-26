import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Find a maximum independent set and count the outside vertices it dominates. -/

open scoped BigOperators

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H2

private def closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin n) :
    Finset (Fin n) :=
  insert x (F.neighborFinset x)

private def InCliqueComponent {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (x : Fin n) : Prop :=
  (closed F x).card = 4 ∧
  ∀ u ∈ closed F x, ∀ v ∈ closed F x, u ≠ v → F.Adj u v

private noncomputable def outside {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ¬ InCliqueComponent F x

private def MaximumIndependent {n : ℕ} (F : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  F.IsIndepSet (I : Set (Fin n)) ∧
  ∀ J : Finset (Fin n), F.IsIndepSet (J : Set (Fin n)) → J.card ≤ I.card

private def CoreIndependent {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (I : Finset (Fin n)) : Prop :=
  MaximumIndependent F I ∧ (∀ x ∉ I, (F.neighborFinset x \ I).card ≤ 2)

private theorem mem_closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {x y : Fin n} : y ∈ closed F x ↔ y = x ∨ F.Adj x y := by
  simp [closed]

private theorem closed_symm {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {x y : Fin n} (h : y ∈ closed F x) : x ∈ closed F y := by
  rcases (mem_closed F).mp h with heq | hadj
  · exact (mem_closed F).mpr (Or.inl heq.symm)
  · exact (mem_closed F).mpr (Or.inr hadj.symm)

private theorem outside_closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.maxDegree ≤ 3) {x y : Fin n} (hx : x ∈ outside F)
    (hy : y ∈ closed F x) : y ∈ outside F := by
  classical
  have hx' : ¬ InCliqueComponent F x := by simpa [outside] using hx
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and]
  intro hcl
  have hxy : x ∈ closed F y := closed_symm F hy
  have hcard : (closed F x).card ≤ 4 := by
    have hxN : x ∉ F.neighborFinset x := by simp
    rw [closed, Finset.card_insert_of_notMem hxN, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg := (F.degree_le_maxDegree x).trans hF
    omega
  have hsub : closed F y ⊆ closed F x := by
    intro z hz
    by_cases heq : z = x
    · exact (mem_closed F).mpr (Or.inl heq)
    · exact (mem_closed F).mpr (Or.inr (hcl.2 x hxy z hz (Ne.symm heq)))
  have heq : closed F y = closed F x :=
    Finset.eq_of_subset_of_card_le hsub (hcard.trans hcl.1.ge)
  exact hx' ⟨heq ▸ hcl.1, heq ▸ hcl.2⟩

private theorem independent_dominates {n : ℕ} (F : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hI : MaximumIndependent F I)
    (x : Fin n) (hx : x ∉ I) : ∃ y ∈ I, F.Adj x y := by
  classical
  by_contra! hnone
  have hnew : F.IsIndepSet ((insert x I : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv hne
    change u ∈ insert x I at hu
    change v ∈ insert x I at hv
    rcases Finset.mem_insert.mp hu with rfl | huI
    · rcases Finset.mem_insert.mp hv with heq | hv
      · exact (hne heq.symm).elim
      · exact hnone _ hv
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact fun h => hnone _ huI h.symm
      · exact hI.1 huI hv hne
  have hmax := hI.2 (insert x I) hnew
  rw [Finset.card_insert_of_notMem hx] at hmax
  omega

private theorem balanced_independent {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.maxDegree ≤ 3) : ∃ I : Finset (Fin n), CoreIndependent F I ∧
      (outside F).card ≤ 4 * (I ∩ outside F).card := by
  classical
  let choices := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun I : Finset (Fin n) => F.IsIndepSet (I : Set (Fin n)))
  have hchoices : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image choices Finset.card hchoices
  have hImax : MaximumIndependent F I := by
    refine ⟨(Finset.mem_filter.mp hI).2, fun J hJ => ?_⟩
    exact hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)
  have hdom := independent_dominates F I hImax
  have hdeg (x : Fin n) (hx : x ∉ I) : (F.neighborFinset x \ I).card ≤ 2 := by
    obtain ⟨y, hy, hxy⟩ := hdom x hx
    have hyN : y ∈ F.neighborFinset x := by simpa using hxy
    have hsub : F.neighborFinset x \ I ⊆ (F.neighborFinset x).erase y := by
      intro z hz
      obtain ⟨hzN, hzI⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_erase.mpr ⟨fun h => hzI (h.symm ▸ hy), hzN⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyN, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hm := (F.degree_le_maxDegree x).trans hF
    omega
  refine ⟨I, ⟨hImax, hdeg⟩, ?_⟩
  have hcover : outside F ⊆ (I ∩ outside F).biUnion (closed F) := by
    intro x hx
    by_cases hxI : x ∈ I
    · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_inter.mpr ⟨hxI, hx⟩, by simp [closed]⟩
    obtain ⟨y, hy, hxy⟩ := hdom x hxI
    have hyx : y ∈ closed F x := (mem_closed F).mpr (Or.inr hxy)
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_inter.mpr ⟨hy, outside_closed F hF hx hyx⟩,
      closed_symm F hyx⟩
  refine (Finset.card_le_card hcover).trans ?_
  rw [Nat.mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ 4 ?_
  intro x _
  have hx := (F.degree_le_maxDegree x).trans hF
  simpa [closed, SimpleGraph.card_neighborFinset_eq_degree] using
    (Finset.card_insert_le x (F.neighborFinset x)).trans (Nat.add_le_add_right hx 1)

theorem solve : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro n F _ hF
  exact balanced_independent F hF

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  exact OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H2.solve
