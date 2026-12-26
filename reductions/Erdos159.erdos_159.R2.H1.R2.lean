import OMAReductions.R_Erdos159_erdos_159_R2

namespace OMA.R_Erdos159_erdos_159_R2_H1_R2

open scoped Classical
open Finset SimpleGraph

/-- Generic greedy packing for variable-size blocks. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (D : ℝ) (U : Finset (Fin m)),
    (∀ S ⊆ U, S.Nonempty → (∃ I ⊆ S, I.Nonempty ∧ G.IsIndepSet (I : Set (Fin m)) ∧
    ∃ B : Finset (Fin m), I ⊆ B ∧ (B.card : ℝ) ≤ D * I.card ∧
      ∀ x ∈ I, ∀ y ∈ S, G.Adj x y → y ∈ B)) →
    ∃ I ⊆ U, G.IsIndepSet (I : Set (Fin m)) ∧ (U.card : ℝ) ≤ D * I.card

theorem packing : H1 := by
  intro m G D U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro h
    by_cases hu : U.Nonempty
    · obtain ⟨I, hi, hne, hind, B, hib, hb, hadj⟩ := h U le_rfl hu
      obtain ⟨x, hx⟩ := hne
      have hs : U \ B ⊂ U :=
        ⟨sdiff_subset, fun he => (mem_sdiff.mp (he (hi hx))).2 (hib hx)⟩
      obtain ⟨J, hj, hjind, hjc⟩ := ih _ hs (fun S hS => h S (hS.trans hs.1))
      have hd : Disjoint I J := Finset.disjoint_left.mpr fun _ ha ha' =>
        (mem_sdiff.mp (hj ha')).2 (hib ha)
      refine ⟨I ∪ J, union_subset hi (hj.trans hs.1), ?_, ?_⟩
      · rw [coe_union, isIndepSet_iff, Set.pairwise_union]
        refine ⟨hind, hjind, ?_⟩
        intro a ha b hbj _
        have hn := mem_sdiff.mp (hj hbj)
        have hab : ¬ G.Adj a b := fun e => hn.2 (hadj a ha b hn.1 e)
        exact ⟨hab, fun e => hab e.symm⟩
      · have hc : (U.card : ℝ) ≤ ((U \ B).card : ℝ) + B.card := by
          exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := U) (t := B))
        rw [card_union_of_disjoint hd, Nat.cast_add, mul_add]
        linarith
    · rw [not_nonempty_iff_eq_empty.mp hu]
      exact ⟨∅, by simp⟩

/-- Only dense cores of quadratic order need a local witness. An independent
n-set also suffices, regardless of its neighborhood. -/
def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n → m ≤ n * n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      (∀ v : Fin m, 2 * (univ.filter (G.Adj v)).card ≤ n) →
      ∀ S : Finset (Fin m), S.Nonempty →
      (∀ v ∈ S, A * (n : ℝ) ^ (1 - ε) < ((S.filter (G.Adj v)).card : ℝ) + 1) →
      (∃ I ⊆ S, I.Nonempty ∧ G.IsIndepSet (I : Set (Fin m)) ∧
    ∃ B : Finset (Fin m), I ⊆ B ∧ (B.card : ℝ) ≤ (A * (n : ℝ) ^ (1 - ε)) * I.card ∧
      ∀ x ∈ I, ∀ y ∈ S, G.Adj x y → y ∈ B) ∨
        ∃ I ⊆ S, G.IsIndepSet (I : Set (Fin m)) ∧ n ≤ I.card

lemma single {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (D : ℝ) (v : Fin m) (hv : v ∈ S)
    (hc : ((S.filter (G.Adj v)).card : ℝ) + 1 ≤ D) : (∃ I ⊆ S, I.Nonempty ∧ G.IsIndepSet (I : Set (Fin m)) ∧
    ∃ B : Finset (Fin m), I ⊆ B ∧ (B.card : ℝ) ≤ D * I.card ∧
      ∀ x ∈ I, ∀ y ∈ S, G.Adj x y → y ∈ B) := by
  refine ⟨{v}, singleton_subset_iff.mpr hv, by simp, by simp,
    insert v (S.filter (G.Adj v)), by simp, ?_, ?_⟩
  · simp only [card_singleton, Nat.cast_one, mul_one]
    exact le_trans (by exact_mod_cast Finset.card_insert_le v (S.filter (G.Adj v))) hc
  · simp only [mem_singleton, forall_eq]
    exact fun y hy e => mem_insert_of_mem (mem_filter.mpr ⟨hy, e⟩)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2.H1 := by
  rintro pack ⟨ε, A, he, ha, core⟩
  refine ⟨ε, A, he, ha, ?_⟩
  intro n m G hn hc ht hi hd
  have small (I : Finset (Fin m)) (hI : G.IsIndepSet (I : Set (Fin m))) : I.card < n := by
    by_contra! hge
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hge
    apply hi
    apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
    intro hfree
    have hclique : Gᶜ.IsClique (I : Set (Fin m)) := by
      simpa only [isClique_compl] using hI
    exact hfree J ⟨hclique.subset hJI, hJ⟩
  have bound (D : ℝ) (hp : 0 ≤ D) (h : ∀ S : Finset (Fin m), S.Nonempty → (∃ I ⊆ S, I.Nonempty ∧ G.IsIndepSet (I : Set (Fin m)) ∧
    ∃ B : Finset (Fin m), I ⊆ B ∧ (B.card : ℝ) ≤ D * I.card ∧
      ∀ x ∈ I, ∀ y ∈ S, G.Adj x y → y ∈ B)) :
      (m : ℝ) ≤ D * n := by
    obtain ⟨I, _, hI, hcard⟩ := pack m G D univ (fun S _ => h S)
    simp only [card_univ, Fintype.card_fin] at hcard
    exact hcard.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (small I hI).le) hp)
  have quad : m ≤ n * n := by
    suffices (m : ℝ) ≤ (n : ℝ) * n by exact_mod_cast this
    apply bound n (by positivity)
    rintro S ⟨v, hv⟩
    apply single G S _ v hv
    have hle : (S.filter (G.Adj v)).card ≤ (univ.filter (G.Adj v)).card :=
      card_le_card (filter_subset_filter _ (subset_univ S))
    have hvd := hd v
    exact_mod_cast (show (S.filter (G.Adj v)).card + 1 ≤ n by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (2 : ℝ) - ε = (1 - ε) + 1 by ring, Real.rpow_add hn', Real.rpow_one,
    ← mul_assoc]
  apply bound _ (by positivity)
  intro S hs
  by_cases h : ∀ v ∈ S, A * (n : ℝ) ^ (1 - ε) < ((S.filter (G.Adj v)).card : ℝ) + 1
  · rcases core n m G hn quad hc ht hd S hs h with ok | ⟨I, _, hI, hge⟩
    · exact ok
    · exact False.elim ((small I hI).not_ge hge)
  · push Not at h
    obtain ⟨v, hv, hle⟩ := h
    exact single G S _ v hv hle

end OMA.R_Erdos159_erdos_159_R2_H1_R2
