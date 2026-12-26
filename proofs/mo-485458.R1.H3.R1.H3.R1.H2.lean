import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory
open scoped ENNReal FinsetFamily

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H2

open OMA.R_mo_485458_R1_H3_R1_H3_R1 (measurable_graph)

private lemma weight_modular {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (G H : SimpleGraph (Fin n)) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G} *
        (SimpleGraph.binomialRandom (Fin n) p).real {H} =
      (SimpleGraph.binomialRandom (Fin n) p).real {G ⊓ H} *
        (SimpleGraph.binomialRandom (Fin n) p).real {G ⊔ H} := by
  classical
  let m := (Nat.card (Fin n)).choose 2
  have hcard (F : SimpleGraph (Fin n)) : F.edgeSet.ncard ≤ m := by
    simpa [m, Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset,
      Nat.card_eq_fintype_card] using F.card_edgeFinset_le_card_choose_two
  have he : (G ⊓ H).edgeSet.ncard + (G ⊔ H).edgeSet.ncard =
      G.edgeSet.ncard + H.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_inf, SimpleGraph.edgeSet_sup, Set.ncard_inter_add_ncard_union]
  have hm : m - (G ⊓ H).edgeSet.ncard + (m - (G ⊔ H).edgeSet.ncard) =
      m - G.edgeSet.ncard + (m - H.edgeSet.ncard) := by
    have hG := hcard G
    have hH := hcard H
    have hInf := hcard (G ⊓ H)
    have hSup := hcard (G ⊔ H)
    omega
  simp only [measureReal_def, SimpleGraph.binomialRandom_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_pow]
  change (_ ^ G.edgeSet.ncard * _ ^ (m - G.edgeSet.ncard)) *
      (_ ^ H.edgeSet.ncard * _ ^ (m - H.edgeSet.ncard)) =
    (_ ^ (G ⊓ H).edgeSet.ncard * _ ^ (m - (G ⊓ H).edgeSet.ncard)) *
      (_ ^ (G ⊔ H).edgeSet.ncard * _ ^ (m - (G ⊔ H).edgeSet.ncard))
  rw [mul_mul_mul_comm, mul_mul_mul_comm (_ ^ (G ⊓ H).edgeSet.ncard),
    ← pow_add, ← pow_add, ← pow_add, ← pow_add, he, hm]

private lemma measure_sum {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p).real A =
      ∑ G ∈ A.toFinite.toFinset, (SimpleGraph.binomialRandom (Fin n) p).real {G} := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let L := A.toFinite.toFinset
  have hA : A = ⋃ G ∈ L, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp [L]
  have hd : Set.PairwiseDisjoint (L : Set (SimpleGraph (Fin n)))
      (fun G => ({G} : Set (SimpleGraph (Fin n)))) := by
    intro G _ H _ hne
    exact Set.disjoint_singleton.mpr hne
  have hMeas : μ A = ∑ G ∈ L, μ {G} := by
    conv_lhs => rw [hA]
    exact measure_biUnion_finset hd fun G _ => measurable_graph _
  change (μ A).toReal = ∑ G ∈ L, (μ {G}).toReal
  rw [hMeas, ENNReal.toReal_sum]
  exact fun _ _ => measure_ne_top _ _

theorem conditional_harris (n : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (F : SimpleGraph (Fin n)) (S T : Set (SimpleGraph (Fin n)))
    (hS : IsLowerSet S) (hT : IsLowerSet T) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    μ.real (S ∩ Set.Ici F) * μ.real (T ∩ Set.Ici F) ≤
      μ.real ((S ∩ T) ∩ Set.Ici F) * μ.real (Set.Ici F) := by
  classical
  dsimp only
  let C := Set.Ici F
  let w : SimpleGraph (Fin n) → ℝ := fun G => (SimpleGraph.binomialRandom (Fin n) p).real {G}
  let L := (S ∩ C).toFinite.toFinset
  let R := (T ∩ C).toFinite.toFinset
  let I := ((S ∩ T) ∩ C).toFinite.toFinset
  let U := C.toFinite.toFinset
  have hw : 0 ≤ w := fun _ => measureReal_nonneg
  have hFour := four_functions_theorem w w w w hw hw hw hw
    (fun G H => (weight_modular p G H).le) L R
  have hI : L ⊼ R ⊆ I := by
    intro G hG
    obtain ⟨X, hX, Y, hY, rfl⟩ := Finset.mem_infs.mp hG
    have hx : X ∈ S ∩ C := by simpa only [L, Set.Finite.mem_toFinset] using hX
    have hy : Y ∈ T ∩ C := by simpa only [R, Set.Finite.mem_toFinset] using hY
    simp only [I, Set.Finite.mem_toFinset]
    exact ⟨⟨hS inf_le_left hx.1, hT inf_le_right hy.1⟩, le_inf (show F ≤ X from hx.2) (show F ≤ Y from hy.2)⟩
  have hU : L ⊻ R ⊆ U := by
    intro G hG
    obtain ⟨X, hX, Y, _, rfl⟩ := Finset.mem_sups.mp hG
    have hx : X ∈ S ∩ C := by simpa only [L, Set.Finite.mem_toFinset] using hX
    simp only [U, Set.Finite.mem_toFinset]
    exact (show F ≤ X from hx.2).trans le_sup_left
  rw [measure_sum p (S ∩ C), measure_sum p (T ∩ C),
    measure_sum p ((S ∩ T) ∩ C), measure_sum p C]
  change (∑ G ∈ L, w G) * (∑ G ∈ R, w G) ≤ (∑ G ∈ I, w G) * (∑ G ∈ U, w G)
  exact hFour.trans (mul_le_mul
    (Finset.sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => hw _)
    (Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => hw _)
    (Finset.sum_nonneg fun _ _ => hw _) (Finset.sum_nonneg fun _ _ => hw _))

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H2.conditional_harris
