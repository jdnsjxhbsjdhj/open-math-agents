import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2

-- Credit: @bigdegenenergy

open Finset SimpleGraph

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2_H1

private def petersenInc : Fin 10 → Finset (Fin 15)
  | 0 => {0, 4, 5}
  | 1 => {0, 1, 6}
  | 2 => {1, 2, 7}
  | 3 => {2, 3, 8}
  | 4 => {3, 4, 9}
  | 5 => {5, 10, 14}
  | 6 => {6, 12, 13}
  | 7 => {7, 10, 11}
  | 8 => {8, 13, 14}
  | 9 => {9, 11, 12}

private lemma mem_petersenStars_iff (s : Finset (Fin 15)) :
    s ∈ ({({0, 4, 5} : Finset (Fin 15)), {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
      {5, 10, 14}, {6, 12, 13}, {7, 10, 11}, {8, 13, 14}, {9, 11, 12}} :
        Finset (Finset (Fin 15))) →
      ∃ u : Fin 10, s = petersenInc u := by
  intro h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩

/-- Ten shortest cycle covers of the Petersen graph (four cycles each, total length 21),
    using every edge of the Petersen graph exactly 14 times in total. -/
private def petCov : Fin 10 → Fin 4 → Finset (Fin 15)
  | 0, 0 => {0, 1, 2, 3, 4}
  | 0, 1 => {4, 5, 9, 10, 11}
  | 0, 2 => {0, 5, 6, 13, 14}
  | 0, 3 => {2, 7, 8, 11, 12, 13}
  | 1, 0 => {0, 1, 2, 3, 4}
  | 1, 1 => {1, 6, 7, 11, 12}
  | 1, 2 => {0, 5, 6, 13, 14}
  | 1, 3 => {3, 8, 9, 10, 11, 14}
  | 2, 0 => {0, 1, 2, 3, 4}
  | 2, 1 => {3, 8, 9, 12, 13}
  | 2, 2 => {2, 7, 8, 10, 14}
  | 2, 3 => {0, 5, 6, 10, 11, 12}
  | 3, 0 => {0, 1, 5, 7, 10}
  | 3, 1 => {2, 3, 7, 9, 11}
  | 3, 2 => {1, 2, 6, 8, 13}
  | 3, 3 => {4, 5, 9, 12, 13, 14}
  | 4, 0 => {0, 1, 5, 7, 10}
  | 4, 1 => {3, 4, 5, 8, 14}
  | 4, 2 => {10, 11, 12, 13, 14}
  | 4, 3 => {1, 2, 3, 6, 9, 12}
  | 5, 0 => {2, 3, 7, 9, 11}
  | 5, 1 => {0, 4, 6, 9, 12}
  | 5, 2 => {3, 4, 5, 8, 14}
  | 5, 3 => {1, 6, 7, 10, 13, 14}
  | 6, 0 => {4, 5, 9, 10, 11}
  | 6, 1 => {1, 6, 7, 11, 12}
  | 6, 2 => {3, 8, 9, 12, 13}
  | 6, 3 => {0, 1, 2, 5, 8, 14}
  | 7, 0 => {4, 5, 9, 10, 11}
  | 7, 1 => {1, 6, 7, 11, 12}
  | 7, 2 => {2, 7, 8, 10, 14}
  | 7, 3 => {0, 3, 4, 6, 8, 13}
  | 8, 0 => {0, 4, 6, 9, 12}
  | 8, 1 => {1, 2, 6, 8, 13}
  | 8, 2 => {10, 11, 12, 13, 14}
  | 8, 3 => {2, 3, 4, 5, 7, 10}
  | 9, 0 => {3, 8, 9, 12, 13}
  | 9, 1 => {2, 7, 8, 10, 14}
  | 9, 2 => {0, 5, 6, 13, 14}
  | 9, 3 => {0, 1, 4, 7, 9, 11}

private lemma petersenInc_card : ∀ u : Fin 10, (petersenInc u).card = 3 := by
  decide +kernel

private lemma petCov_even :
    ∀ (k : Fin 10) (j : Fin 4) (u : Fin 10),
      ((petersenInc u).filter (fun i => i ∈ petCov k j)).card % 2 = 0 := by
  decide +kernel

private lemma petCov_covers :
    ∀ (k : Fin 10) (i : Fin 15), ∃ j : Fin 4, i ∈ petCov k j := by
  decide +kernel

private lemma petCov_mult :
    ∀ i : Fin 15, (∑ k : Fin 10, ∑ j : Fin 4, if i ∈ petCov k j then 1 else 0) = 14 := by
  decide +kernel

/-- Pulling back any Petersen even edge set along a Petersen colouring gives an even edge set. -/
private lemma pullback_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcub : ∀ v, G.degree v = 3) (φ : Sym2 V → Fin 15)
    (hφ : ∀ v : V, ∃ u : Fin 10, (G.incidenceFinset v).image φ = petersenInc u)
    (A : Finset (Fin 15))
    (hA : ∀ u : Fin 10, ((petersenInc u).filter (fun i => i ∈ A)).card % 2 = 0) (v : V) :
    Even (((G.edgeFinset.filter (fun e => φ e ∈ A)).filter (v ∈ ·)).card) := by
  obtain ⟨u, hu⟩ := hφ v
  have hcard_inc : (G.incidenceFinset v).card = 3 := by
    rw [card_incidenceFinset_eq_degree, hcub]
  have hcard_eq : ((G.incidenceFinset v).image φ).card = (G.incidenceFinset v).card := by
    rw [hu, petersenInc_card u, hcard_inc]
  have hinj : Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V)) :=
    Finset.injOn_of_card_image_eq hcard_eq
  have hfilt : (G.edgeFinset.filter (fun e => φ e ∈ A)).filter (v ∈ ·) =
      (G.incidenceFinset v).filter (fun e => φ e ∈ A) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, incidenceFinset_eq_filter,
      Finset.mem_filter]
    tauto
  have hbij : ((G.incidenceFinset v).filter (fun e => φ e ∈ A)).card =
      ((petersenInc u).filter (fun i => i ∈ A)).card := by
    refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨?_, he.2⟩
      rw [← hu]
      exact Finset.mem_image_of_mem φ he.1
    · intro e1 he1 e2 he2 hEq
      exact hinj (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1 hEq
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hi' : i ∈ (G.incidenceFinset v).image φ := hu ▸ hi.1
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi'
      exact ⟨e, Finset.mem_filter.mpr ⟨he, hi.2⟩, rfl⟩
  rw [hfilt, hbij, Nat.even_iff]
  exact hA u

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2_H1

open OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2_H1 in
theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro V _ _ G _ _ _ hcub ⟨φ, hφ0⟩
  have hφ : ∀ v : V, ∃ u : Fin 10, (G.incidenceFinset v).image φ = petersenInc u :=
    fun v => mem_petersenStars_iff _ (hφ0 v)
  let S : Fin 10 → Fin 4 → Finset (Sym2 V) :=
    fun k j => G.edgeFinset.filter (fun e => φ e ∈ petCov k j)
  have hsum : ∑ k : Fin 10, ∑ j : Fin 4, #(S k j) = 14 * #G.edgeFinset := by
    have h1 : ∀ k : Fin 10, ∑ j : Fin 4, #(S k j) =
        ∑ e ∈ G.edgeFinset, ∑ j : Fin 4, if φ e ∈ petCov k j then 1 else 0 := by
      intro k
      simp only [S, Finset.card_filter]
      exact Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc
      ∑ e ∈ G.edgeFinset, ∑ k : Fin 10, ∑ j : Fin 4, (if φ e ∈ petCov k j then 1 else 0)
        = ∑ _e ∈ G.edgeFinset, 14 :=
          Finset.sum_congr rfl (fun e _ => petCov_mult (φ e))
      _ = 14 * #G.edgeFinset := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨k0, _, hk0⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 10))
      (fun k => ∑ j : Fin 4, #(S k j)) Finset.univ_nonempty
  have hmin : 10 * (∑ j : Fin 4, #(S k0 j)) ≤ 14 * #G.edgeFinset := by
    rw [← hsum]
    calc
      10 * (∑ j : Fin 4, #(S k0 j))
        = ∑ _k : Fin 10, (∑ j : Fin 4, #(S k0 j)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ k : Fin 10, (∑ j : Fin 4, #(S k j)) :=
            Finset.sum_le_sum (fun k hk => hk0 k hk)
  have hcov_j : ∀ j : Fin 4, ∃ C : Multiset (Cycle G),
      (∀ e ∈ S k0 j, ∃ c ∈ C, e ∈ c.edges) ∧ Arxiv.«2607.06396».totalLength C ≤ #(S k0 j) := by
    intro j
    exact OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.even_set_cover
      G (S k0 j) (Finset.filter_subset _ _) (pullback_even G hcub φ hφ (petCov k0 j) (petCov_even k0 j))
  obtain ⟨C0, hc0, hl0⟩ := hcov_j 0
  obtain ⟨C1, hc1, hl1⟩ := hcov_j 1
  obtain ⟨C2, hc2, hl2⟩ := hcov_j 2
  obtain ⟨C3, hc3, hl3⟩ := hcov_j 3
  refine ⟨C0 + C1 + C2 + C3, ?_, ?_⟩
  · intro e he
    obtain ⟨j, hj⟩ := petCov_covers k0 (φ e)
    have hmem : e ∈ S k0 j := Finset.mem_filter.mpr ⟨he, hj⟩
    fin_cases j
    · obtain ⟨c, hc, hce⟩ := hc0 e hmem; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hc1 e hmem; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hc2 e hmem; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hc3 e hmem; exact ⟨c, by simp [hc], hce⟩
  · have htot : Arxiv.«2607.06396».totalLength (C0 + C1 + C2 + C3) ≤ ∑ j : Fin 4, #(S k0 j) := by
      simp only [Arxiv.«2607.06396».totalLength_add, Fin.sum_univ_four]
      omega
    have hnat : 5 * Arxiv.«2607.06396».totalLength (C0 + C1 + C2 + C3) ≤ 7 * #G.edgeFinset := by
      omega
    have hq : (5 : ℚ) * Arxiv.«2607.06396».totalLength (C0 + C1 + C2 + C3) ≤ 7 * #G.edgeFinset := by
      exact_mod_cast hnat
    linarith
