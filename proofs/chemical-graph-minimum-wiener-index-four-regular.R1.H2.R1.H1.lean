import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1

-- Credit: @longvvy
-- Credit: @bigdog69-lab

/-!
# Lower bound on the Wiener index of chemical graphs with deficit-4 deficient clique

Proves `OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1.H1` by elementary
distance-layer and radius-3 ball counting around the deficient clique `S` and its closed
neighborhood `M`.
-/

namespace OMA.P_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1_H1

open SimpleGraph
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators

private lemma dist_eq_zero_iff_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {u v : Fin n} :
    G.dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    rw [h] at hp
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact SimpleGraph.dist_self

private lemma dist_le_add_one_of_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {u w v : Fin n} (hadj : G.Adj w v) :
    G.dist u v ≤ G.dist u w + 1 := by
  obtain ⟨p, hp⟩ := (hconn u w).exists_walk_length_eq_dist
  have h := SimpleGraph.dist_le (p.concat hadj)
  simpa [hp] using h

private lemma exists_pred_of_dist_eq_succ {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {u v : Fin n} {k : ℕ} (h : G.dist u v = k + 1) :
    ∃ w : Fin n, G.dist u w = k ∧ G.Adj w v := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  have hrev : p.reverse.length = k + 1 := by simp [hp, h]
  cases hpr : p.reverse with
  | nil =>
    rw [hpr] at hrev
    simp at hrev
  | @cons _ w _ hadj q =>
    refine ⟨w, ?_, hadj.symm⟩
    have hqlen : q.length = k := by
      rw [hpr] at hrev
      simpa using hrev
    have hle : G.dist u w ≤ k := by
      have := SimpleGraph.dist_le q.reverse
      simpa [hqlen] using this
    have hge : k + 1 ≤ G.dist u w + 1 := by
      rw [← h]
      exact dist_le_add_one_of_adj hconn hadj.symm
    omega

private lemma degree_pos_of_connected {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (v : Fin n) :
    1 ≤ G.degree v := by
  have hne : ∃ w : Fin n, w ≠ v := by
    by_cases hv : v.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      simp at hval
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      simp at hval
      omega
  obtain ⟨w, hw⟩ := hne
  have hpos : 0 < G.dist v w := by
    by_contra h0
    have hz : G.dist v w = 0 := by omega
    exact hw ((dist_eq_zero_iff_eq hconn).mp hz).symm
  obtain ⟨u, _, hadj⟩ := exists_pred_of_dist_eq_succ hconn (u := w) (v := v)
    (k := G.dist w v - 1) (by rw [SimpleGraph.dist_comm]; omega)
  have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨u, hu⟩

private lemma layer_succ_card_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (u : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun v => G.dist u v = k + 1).card ≤
      ∑ w ∈ Finset.univ.filter (fun v => G.dist u v = k), (G.degree w - 1) := by
  classical
  let Lk := Finset.univ.filter (fun v : Fin n => G.dist u v = k)
  let Lk1 := Finset.univ.filter (fun v : Fin n => G.dist u v = k + 1)
  have hsub : Lk1 ⊆ Lk.biUnion (fun w =>
      (G.neighborFinset w).filter (fun v => G.dist u v = k + 1)) := by
    intro v hv
    have hdv : G.dist u v = k + 1 := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hdw, hadj⟩ := exists_pred_of_dist_eq_succ hconn hdv
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw⟩,
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w v).mpr hadj, hdv⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine Finset.sum_le_sum fun w hw => ?_
  have hdw : G.dist u w = k := (Finset.mem_filter.mp hw).2
  obtain ⟨p, hdp, hadj⟩ := exists_pred_of_dist_eq_succ hconn (u := u) (v := w) (k := k - 1) (by omega)
  have hp_mem : p ∈ G.neighborFinset w := (G.mem_neighborFinset w p).mpr hadj.symm
  have hsubw : (G.neighborFinset w).filter (fun v => G.dist u v = k + 1) ⊆
      (G.neighborFinset w).erase p := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvn, hdv⟩
    refine Finset.mem_erase.mpr ⟨?_, hvn⟩
    rintro rfl
    omega
  have hc := Finset.card_le_card hsubw
  rw [Finset.card_erase_of_mem hp_mem, G.card_neighborFinset_eq_degree] at hc
  exact hc

private lemma sum_degrees_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg4 : ∀ v, G.degree v ≤ 4) (hdef : (∑ v : Fin n, (4 - G.degree v)) = 4) :
    (∑ v : Fin n, G.degree v) + 4 = 4 * n := by
  have h1 : (∑ v : Fin n, (4 - G.degree v)) + (∑ v : Fin n, G.degree v) = 4 * n := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ v : Fin n, (4 - G.degree v) + G.degree v = 4 := fun v => Nat.sub_add_cancel (hdeg4 v)
    simp [h, Nat.mul_comm]
  omega

private lemma sum_dist_small {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg4 : ∀ v, G.degree v ≤ 4)
    (hdef : (∑ v : Fin n, (4 - G.degree v)) = 4) :
    2 * (n * (n - 3) + 1) ≤ ∑ u : Fin n, ∑ v : Fin n, G.dist u v := by
  have hpt : ∀ u v : Fin n,
      2 ≤ G.dist u v + (if v = u then 2 else 0) + (if G.Adj u v then 1 else 0) := by
    intro u v
    by_cases huv : v = u
    · subst huv
      simp
    · by_cases hadj : G.Adj u v
      · have h1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        simp [huv, hadj, h1]
      · have h2 : 1 < G.dist u v :=
          hconn.one_lt_dist_of_ne_of_not_adj (Ne.symm huv) hadj
        simp [huv, hadj]
        omega
  have hsum : ∑ u : Fin n, ∑ v : Fin n, (2 : ℕ) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        (G.dist u v + (if v = u then 2 else 0) + (if G.Adj u v then 1 else 0)) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
  have hdiag : (∑ u : Fin n, ∑ v : Fin n, if v = u then (2 : ℕ) else 0) = 2 * n := by
    simp [Nat.mul_comm]
  have hadjs : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (1 : ℕ) else 0) =
      ∑ u : Fin n, G.degree u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp [G.mem_neighborFinset]
  have hdegsum := sum_degrees_eq G hdeg4 hdef
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [hdiag, hadjs] at hsum
  have hnn : n * (n * 2) = 2 * (n * n) := by ring
  have hmul : 2 * (n * (n - 3) + 1) + 6 * n = 2 * (n * n) + 2 := by
    zify [show 3 ≤ n by omega]
    ring
  omega

private lemma sum_layer2_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    (∑ u : Fin n, (Finset.univ.filter fun v => G.dist u v = 2).card) ≤
      ∑ w : Fin n, G.degree w * (G.degree w - 1) := by
  have h1 : (∑ u : Fin n, (Finset.univ.filter fun v => G.dist u v = 2).card) ≤
      ∑ u : Fin n, ∑ w ∈ G.neighborFinset u, (G.degree w - 1) := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hl := layer_succ_card_le G hconn u 1 (le_refl 1)
    have hL1 : (Finset.univ.filter fun v => G.dist u v = 1) = G.neighborFinset u := by
      ext v
      simp [G.mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]
    rw [hL1] at hl
    exact hl
  refine h1.trans_eq ?_
  have h2 : (∑ u : Fin n, ∑ w ∈ G.neighborFinset u, (G.degree w - 1)) =
      ∑ u : Fin n, ∑ w : Fin n, if G.Adj u w then G.degree w - 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp [G.mem_neighborFinset]
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h3 : (∑ u : Fin n, if G.Adj u w then G.degree w - 1 else 0) =
      ∑ u ∈ G.neighborFinset w, (G.degree w - 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [G.mem_neighborFinset, G.adj_comm]
  rw [h3, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]

private lemma master_dist_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg4 : ∀ v, G.degree v ≤ 4)
    (hdef : (∑ v : Fin n, (4 - G.degree v)) = 4) :
    3 * (n * n) + 8 + (∑ w : Fin n, (12 - G.degree w * (G.degree w - 1))) +
      (∑ u : Fin n, (Finset.univ.filter fun v => 4 ≤ G.dist u v).card) ≤
      (∑ u : Fin n, ∑ v : Fin n, G.dist u v) + 23 * n := by
  have hpt : ∀ u v : Fin n,
      3 + (if 4 ≤ G.dist u v then 1 else 0) ≤
        G.dist u v + (if v = u then 3 else 0) + (if G.dist u v = 1 then 2 else 0) +
          (if G.dist u v = 2 then 1 else 0) := by
    intro u v
    by_cases huv : v = u
    · subst huv
      simp
    · have hpos : G.dist u v ≠ 0 := fun h => huv ((dist_eq_zero_iff_eq hconn).mp h).symm
      by_cases h1 : G.dist u v = 1
      · simp [huv, h1]
      · by_cases h2 : G.dist u v = 2
        · simp [huv, h2]
        · by_cases h4 : 4 ≤ G.dist u v
          · rw [if_pos h4, if_neg huv, if_neg h1, if_neg h2]; omega
          · rw [if_neg h4, if_neg huv, if_neg h1, if_neg h2]; omega
  have hsum :
      (∑ u : Fin n, ∑ v : Fin n, (3 + if 4 ≤ G.dist u v then (1 : ℕ) else 0)) ≤
      ∑ u : Fin n, ∑ v : Fin n,
        (G.dist u v + (if v = u then 3 else 0) + (if G.dist u v = 1 then 2 else 0) +
          (if G.dist u v = 2 then 1 else 0)) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
  have hdiag : (∑ u : Fin n, ∑ v : Fin n, if v = u then (3 : ℕ) else 0) = 3 * n := by
    simp [Nat.mul_comm]
  have hL1 : (∑ u : Fin n, ∑ v : Fin n, if G.dist u v = 1 then (2 : ℕ) else 0) =
      2 * ∑ u : Fin n, G.degree u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm,
      ← G.card_neighborFinset_eq_degree]
    rw [show (Finset.univ.filter fun v => G.dist u v = 1) = G.neighborFinset u by
      ext v; simp [G.mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]]
  have hL2 : (∑ u : Fin n, ∑ v : Fin n, if G.dist u v = 2 then (1 : ℕ) else 0) =
      ∑ u : Fin n, (Finset.univ.filter fun v => G.dist u v = 2).card := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have hL4 : (∑ u : Fin n, ∑ v : Fin n, if 4 ≤ G.dist u v then (1 : ℕ) else 0) =
      ∑ u : Fin n, (Finset.univ.filter fun v => 4 ≤ G.dist u v).card := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have hL2le := sum_layer2_le G hconn
  have hdegsum := sum_degrees_eq G hdeg4 hdef
  have htwoDelta :
      (∑ w : Fin n, G.degree w * (G.degree w - 1)) +
        (∑ w : Fin n, (12 - G.degree w * (G.degree w - 1))) = 12 * n := by
    rw [← Finset.sum_add_distrib]
    have hle12 : ∀ w : Fin n, G.degree w * (G.degree w - 1) ≤ 12 := by
      intro w
      have := hdeg4 w
      interval_cases G.degree w <;> omega
    have h : ∀ w : Fin n,
        G.degree w * (G.degree w - 1) + (12 - G.degree w * (G.degree w - 1)) = 12 :=
      fun w => Nat.add_sub_cancel' (hle12 w)
    simp [h, Nat.mul_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [hdiag, hL1, hL2, hL4] at hsum
  have hnn3 : n * (n * 3) = 3 * (n * n) := by ring
  omega

private lemma closed_finset_eq_univ {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    S = Finset.univ := by
  obtain ⟨w, hw⟩ := hne
  apply Finset.eq_univ_of_forall
  intro v
  have h := (SimpleGraph.reachable_iff_reflTransGen w v).mp (hconn w v)
  induction h with
  | refl => exact hw
  | tail _ e ih => exact hclosed _ ih _ e

private lemma classify_deficient_clique {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg4 : ∀ v, G.degree v ≤ 4)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v : Fin n, (4 - G.degree v)) = 4) :
    let S := Finset.univ.filter fun v : Fin n => G.degree v < 4
    (∃ u v, u ≠ v ∧ S = {u, v} ∧ G.degree u = 1 ∧ G.degree v = 3) ∨
    (∃ u v, u ≠ v ∧ S = {u, v} ∧ G.degree u = 2 ∧ G.degree v = 2) ∨
    (∃ u v₁ v₂, u ≠ v₁ ∧ u ≠ v₂ ∧ v₁ ≠ v₂ ∧ S = {u, v₁, v₂} ∧
      G.degree u = 2 ∧ G.degree v₁ = 3 ∧ G.degree v₂ = 3) := by
  intro S
  have hsumS : (∑ v ∈ S, (4 - G.degree v)) = 4 := by
    refine Eq.trans ?_ hdef
    apply Finset.sum_subset (Finset.subset_univ S)
    intro v _ hv
    have h4 := hdeg4 v
    have hnot : ¬ G.degree v < 4 := fun hlt => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    omega
  have hsub : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr
      (hclique u v (Finset.mem_filter.mp hu).2
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
        (Finset.ne_of_mem_erase hv).symm)
  have hdeg_ge : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsub u hu)
    simpa [Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree] using h
  have hpos : ∀ v : Fin n, 1 ≤ G.degree v := degree_pos_of_connected (by omega) G hconn
  have hScard_le3 : S.card ≤ 3 := by
    by_contra hbig
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    have hdu := (Finset.mem_filter.mp hu).2
    have hcu := hdeg_ge u hu
    have hsize : S.card = 4 := by omega
    have hclosed : ∀ w ∈ S, ∀ v, G.Adj w v → v ∈ S := by
      intro w hw v hv
      have hdw := (Finset.mem_filter.mp hw).2
      have hcw := hdeg_ge w hw
      have he : S.erase w = G.neighborFinset w := by
        apply Finset.eq_of_subset_of_card_le (hsub w hw)
        rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hw]
        omega
      have hv' : v ∈ S.erase w := he ▸ (G.mem_neighborFinset w v).mpr hv
      exact Finset.mem_of_mem_erase hv'
    have hfull := closed_finset_eq_univ G hconn S ⟨u, hu⟩ hclosed
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hsize
    omega
  have hScard_ne0 : S.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero.mp h0] at hsumS
    simp at hsumS
  have hScard_ne1 : S.card ≠ 1 := by
    intro h1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    rw [hu, Finset.sum_singleton] at hsumS
    have := hpos u
    omega
  have hScard_23 : S.card = 2 ∨ S.card = 3 := by omega
  rcases hScard_23 with h2 | h3
  · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
    have ha_mem : a ∈ S := hSab ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ S := hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have ha : G.degree a < 4 := (Finset.mem_filter.mp ha_mem).2
    have hb : G.degree b < 4 := (Finset.mem_filter.mp hb_mem).2
    have hpa := hpos a
    have hpb := hpos b
    rw [hSab, Finset.sum_pair hab] at hsumS
    by_cases hda1 : G.degree a = 1
    · exact Or.inl ⟨a, b, hab, hSab, hda1, by omega⟩
    · by_cases hdb1 : G.degree b = 1
      · exact Or.inl ⟨b, a, hab.symm, by rw [hSab, Finset.pair_comm], hdb1, by omega⟩
      · exact Or.inr (Or.inl ⟨a, b, hab, hSab, by omega, by omega⟩)
  · obtain ⟨a, b, c, hab, hac, hbc, hSabc⟩ := Finset.card_eq_three.mp h3
    have ha_mem : a ∈ S := hSabc ▸ Finset.mem_insert_self a {b, c}
    have hb_mem : b ∈ S :=
      hSabc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})
    have hc_mem : c ∈ S :=
      hSabc ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have hda_lt : G.degree a < 4 := (Finset.mem_filter.mp ha_mem).2
    have hdb_lt : G.degree b < 4 := (Finset.mem_filter.mp hb_mem).2
    have hdc_lt : G.degree c < 4 := (Finset.mem_filter.mp hc_mem).2
    have hda_ge : 2 ≤ G.degree a := by have := hdeg_ge a ha_mem; omega
    have hdb_ge : 2 ≤ G.degree b := by have := hdeg_ge b hb_mem; omega
    have hdc_ge : 2 ≤ G.degree c := by have := hdeg_ge c hc_mem; omega
    have hsum3 : (4 - G.degree a) + (4 - G.degree b) + (4 - G.degree c) = 4 := by
      rw [hSabc, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsumS
      omega
    right; right
    by_cases hda2 : G.degree a = 2
    · exact ⟨a, b, c, hab, hac, hbc, hSabc, hda2, by omega, by omega⟩
    · by_cases hdb2 : G.degree b = 2
      · refine ⟨b, a, c, hab.symm, hbc, hac, ?_, hdb2, by omega, by omega⟩
        rw [hSabc]; ext x; simp; tauto
      · refine ⟨c, a, b, hac.symm, hbc.symm, hab, ?_, by omega, by omega, by omega⟩
        rw [hSabc]; ext x; simp; tauto

private lemma dist_le_two_of_mem_M_of_mem_S {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    {x w : Fin n}
    (hx : G.degree x < 4 ∨ ∃ y : Fin n, G.degree y < 4 ∧ G.Adj x y)
    (hw : G.degree w < 4) :
    G.dist x w ≤ 2 := by
  rcases hx with hxS | ⟨y, hyS, hxy⟩
  · by_cases hxw : x = w
    · subst hxw; simp
    · have h1 : G.dist x w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hclique x w hxS hw hxw)
      omega
  · by_cases hyw : y = w
    · subst hyw
      have h1 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
      omega
    · have hyw_adj : G.Adj y w := hclique y w hyS hw hyw
      have hxy1 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
      have h2 := dist_le_add_one_of_adj hconn (u := x) hyw_adj
      omega

private lemma dist_le_three_of_mem_M {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    {x y : Fin n}
    (hx : G.degree x < 4 ∨ ∃ s : Fin n, G.degree s < 4 ∧ G.Adj x s)
    (hy : G.degree y < 4 ∨ ∃ t : Fin n, G.degree t < 4 ∧ G.Adj y t) :
    G.dist x y ≤ 3 := by
  rcases hy with hyS | ⟨t, htS, hyt⟩
  · exact (dist_le_two_of_mem_M_of_mem_S G hconn hclique hx hyS).trans (by omega)
  · have hxt := dist_le_two_of_mem_M_of_mem_S G hconn hclique hx htS
    have hxy := dist_le_add_one_of_adj hconn (u := x) hyt.symm
    omega

private lemma ball3_bound {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg4 : ∀ v, G.degree v ≤ 4)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v : Fin n, (4 - G.degree v)) = 4)
    {x : Fin n} (hx : G.degree x < 4 ∨ ∃ y : Fin n, G.degree y < 4 ∧ G.Adj x y) :
    (Finset.univ.filter fun y => G.dist x y ≤ 3).card +
      12 * (4 - G.degree x) + 3 * (∑ y ∈ G.neighborFinset x, (4 - G.degree y)) ≤ 49 := by
  let L0 := Finset.univ.filter (fun y : Fin n => G.dist x y = 0)
  let L1 := Finset.univ.filter (fun y : Fin n => G.dist x y = 1)
  let L2 := Finset.univ.filter (fun y : Fin n => G.dist x y = 2)
  let L3 := Finset.univ.filter (fun y : Fin n => G.dist x y = 3)
  let B3 := Finset.univ.filter (fun y : Fin n => G.dist x y ≤ 3)
  have hpos : ∀ v : Fin n, 1 ≤ G.degree v := degree_pos_of_connected (by omega) G hconn
  have hL0 : L0 = {x} := by
    ext y
    simp [L0, dist_eq_zero_iff_eq hconn, eq_comm]
  have hL1 : L1 = G.neighborFinset x := by
    ext y
    simp [L1, G.mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]
  have hL0c : L0.card = 1 := by simp [hL0]
  have hL1c : L1.card = G.degree x := by rw [hL1, G.card_neighborFinset_eq_degree]
  have hB3_eq : B3 = ((L0 ∪ L1) ∪ L2) ∪ L3 := by
    ext y
    simp only [B3, L0, L1, L2, L3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hd01 : Disjoint L0 L1 := by
    rw [Finset.disjoint_left]; intro y h0 h1
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hd012 : Disjoint (L0 ∪ L1) L2 := by
    rw [Finset.disjoint_left]; intro y h01 h2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hd0123 : Disjoint ((L0 ∪ L1) ∪ L2) L3 := by
    rw [Finset.disjoint_left]; intro y h012 h3
    have h3' := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    · have := (Finset.mem_filter.mp h2).2; omega
  have hB3c : B3.card = 1 + L1.card + L2.card + L3.card := by
    rw [hB3_eq, Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01, hL0c]
  have hdeg_del : ∀ v : Fin n, (G.degree v - 1) + (4 - G.degree v) = 3 := by
    intro v; have := hpos v; have := hdeg4 v; omega
  have hL2b : L2.card + ∑ y ∈ L1, (4 - G.degree y) ≤ 3 * L1.card := by
    have h : L2.card ≤ ∑ y ∈ L1, (G.degree y - 1) := layer_succ_card_le G hconn x 1 (le_refl 1)
    have hadd : (∑ y ∈ L1, (G.degree y - 1)) + (∑ y ∈ L1, (4 - G.degree y)) = 3 * L1.card := by
      rw [← Finset.sum_add_distrib]
      simp [hdeg_del, Nat.mul_comm]
    omega
  have hL3b : L3.card + ∑ z ∈ L2, (4 - G.degree z) ≤ 3 * L2.card := by
    have h : L3.card ≤ ∑ z ∈ L2, (G.degree z - 1) := layer_succ_card_le G hconn x 2 (by omega)
    have hadd : (∑ z ∈ L2, (G.degree z - 1)) + (∑ z ∈ L2, (4 - G.degree z)) = 3 * L2.card := by
      rw [← Finset.sum_add_distrib]
      simp [hdeg_del, Nat.mul_comm]
    omega
  have hsumB2 : (4 - G.degree x) + (∑ y ∈ L1, (4 - G.degree y)) +
      (∑ z ∈ L2, (4 - G.degree z)) = 4 := by
    have hu : ∑ w ∈ (L0 ∪ L1) ∪ L2, (4 - G.degree w) =
        (4 - G.degree x) + (∑ y ∈ L1, (4 - G.degree y)) + (∑ z ∈ L2, (4 - G.degree z)) := by
      rw [Finset.sum_union hd012, Finset.sum_union hd01, hL0, Finset.sum_singleton]
    rw [← hu]
    refine Eq.trans ?_ hdef
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    by_contra hne0
    have hwS : G.degree w < 4 := by have := hdeg4 w; omega
    have hdw : G.dist x w ≤ 2 := dist_le_two_of_mem_M_of_mem_S G hconn hclique hx hwS
    apply hw
    simp only [L0, L1, L2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdx4 : L1.card + (4 - G.degree x) = 4 := by
    rw [hL1c]
    exact Nat.add_sub_cancel' (hdeg4 x)
  change B3.card + 12 * (4 - G.degree x) + 3 * (∑ y ∈ G.neighborFinset x, (4 - G.degree y)) ≤ 49
  rw [← hL1]
  omega

private lemma sum_Lge4_ge_twice_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (M A : Finset (Fin n))
    (hM : ∀ x, x ∈ M ↔ G.degree x < 4 ∨ ∃ y : Fin n, G.degree y < 4 ∧ G.Adj x y)
    (hAM : A ⊆ M) :
    2 * ∑ x ∈ A, (Finset.univ.filter fun y => 4 ≤ G.dist x y).card ≤
      ∑ u : Fin n, (Finset.univ.filter fun y => 4 ≤ G.dist u y).card := by
  let f : Fin n → ℕ := fun u => (Finset.univ.filter fun y => 4 ≤ G.dist u y).card
  have hsplit : (∑ u : Fin n, f u) =
      (∑ u ∈ M, f u) + (∑ u ∈ Finset.univ.filter (fun u => u ∉ M), f u) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun u => u ∈ M) f
    have hMf : Finset.univ.filter (fun u => u ∈ M) = M := by ext u; simp
    rw [hMf] at h1
    exact h1.symm
  have hpart1 : ∑ x ∈ A, f x ≤ ∑ u ∈ M, f u :=
    Finset.sum_le_sum_of_subset_of_nonneg hAM (fun _ _ _ => Nat.zero_le _)
  have hpart2 : ∑ x ∈ A, f x ≤ ∑ u ∈ Finset.univ.filter (fun u => u ∉ M), f u := by
    have hle1 : (∑ u ∈ Finset.univ.filter (fun u => u ∉ M),
        ∑ x ∈ A, if 4 ≤ G.dist u x then (1 : ℕ) else 0) ≤
        ∑ u ∈ Finset.univ.filter (fun u => u ∉ M), f u := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hsub : A.filter (fun x => 4 ≤ G.dist u x) ⊆
          Finset.univ.filter (fun y => 4 ≤ G.dist u y) :=
        Finset.filter_subset_filter _ (Finset.subset_univ A)
      simpa [f, Finset.sum_filter] using Finset.card_le_card hsub
    refine le_trans ?_ hle1
    rw [Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
    symm
    have hcomm : (∑ u ∈ Finset.univ.filter (fun u => u ∉ M), if 4 ≤ G.dist u x then (1 : ℕ) else 0) =
        ∑ u ∈ Finset.univ.filter (fun u => u ∉ M), if 4 ≤ G.dist x u then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun u _ => by rw [SimpleGraph.dist_comm]
    rw [hcomm]
    have hfull : (∑ u ∈ Finset.univ.filter (fun u => u ∉ M), if 4 ≤ G.dist x u then (1 : ℕ) else 0) =
        ∑ u : Fin n, if 4 ≤ G.dist x u then (1 : ℕ) else 0 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      have huM : u ∈ M := by
        by_contra hnu
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnu⟩)
      have h3 : G.dist x u ≤ 3 :=
        dist_le_three_of_mem_M G hconn hclique ((hM x).mp (hAM hx)) ((hM u).mp huM)
      simp [show ¬ 4 ≤ G.dist x u by omega]
    rw [hfull, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  change 2 * ∑ x ∈ A, f x ≤ ∑ u : Fin n, f u
  omega

private lemma ball3_add_Lge4 {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    (Finset.univ.filter fun y => G.dist x y ≤ 3).card +
      (Finset.univ.filter fun y => 4 ≤ G.dist x y).card = n := by
  have hd : Disjoint (Finset.univ.filter fun y : Fin n => G.dist x y ≤ 3)
      (Finset.univ.filter fun y : Fin n => 4 ≤ G.dist x y) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [← Finset.card_union_of_disjoint hd]
  have hu : (Finset.univ.filter fun y : Fin n => G.dist x y ≤ 3) ∪
      (Finset.univ.filter fun y : Fin n => 4 ≤ G.dist x y) = Finset.univ := by
    ext y; simp; omega
  rw [hu, Finset.card_univ, Fintype.card_fin]

private lemma sum_Lge4_S_bound {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg4 : ∀ v, G.degree v ≤ 4)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v : Fin n, (4 - G.degree v)) = 4) :
    let S := Finset.univ.filter fun v : Fin n => G.degree v < 4
    S.card * n + 36 + 12 * S.card ≤
      S.card * 49 + ∑ x ∈ S, (Finset.univ.filter fun y => 4 ≤ G.dist x y).card := by
  intro S
  have hpt : ∀ x ∈ S,
      n + 9 * (4 - G.degree x) + 12 ≤
        49 + (Finset.univ.filter fun y => 4 ≤ G.dist x y).card := by
    intro x hx
    have hxS : G.degree x < 4 := (Finset.mem_filter.mp hx).2
    have hb := ball3_bound hn G hconn hdeg4 hclique hdef (Or.inl hxS)
    have hbn := ball3_add_Lge4 G x
    have hsumN : (4 - G.degree x) + ∑ y ∈ G.neighborFinset x, (4 - G.degree y) = 4 := by
      have hnot : x ∉ G.neighborFinset x := G.notMem_neighborFinset_self x
      have hins := Finset.sum_insert (f := fun y : Fin n => 4 - G.degree y) hnot
      rw [← hins]
      refine Eq.trans ?_ hdef
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      by_contra hne0
      have hwS : G.degree w < 4 := by have := hdeg4 w; omega
      apply hw
      by_cases hwx : w = x
      · exact Finset.mem_insert.mpr (Or.inl hwx)
      · exact Finset.mem_insert.mpr
          (Or.inr ((G.mem_neighborFinset x w).mpr (hclique x w hxS hwS (Ne.symm hwx))))
    omega
  have hsum := Finset.sum_le_sum hpt
  have hsumS : (∑ x ∈ S, (4 - G.degree x)) = 4 := by
    refine Eq.trans ?_ hdef
    apply Finset.sum_subset (Finset.subset_univ S)
    intro v _ hv
    have h4 := hdeg4 v
    have hnot : ¬ G.degree v < 4 := fun hlt => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    hsumS] at hsum
  omega

private lemma sum_Lge4_M_bound {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg4 : ∀ v, G.degree v ≤ 4)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v : Fin n, (4 - G.degree v)) = 4)
    (M : Finset (Fin n))
    (hM : ∀ x, x ∈ M ↔ G.degree x < 4 ∨ ∃ y : Fin n, G.degree y < 4 ∧ G.Adj x y) :
    M.card * n + 48 + 3 * (∑ y : Fin n, G.degree y * (4 - G.degree y)) ≤
      M.card * 49 + ∑ x ∈ M, (Finset.univ.filter fun y => 4 ≤ G.dist x y).card := by
  have hpt : ∀ x ∈ M,
      n + 12 * (4 - G.degree x) + 3 * (∑ y ∈ G.neighborFinset x, (4 - G.degree y)) ≤
        49 + (Finset.univ.filter fun y => 4 ≤ G.dist x y).card := by
    intro x hx
    have hb := ball3_bound hn G hconn hdeg4 hclique hdef ((hM x).mp hx)
    have hbn := ball3_add_Lge4 G x
    omega
  have hsum := Finset.sum_le_sum hpt
  have hsumM : (∑ x ∈ M, (4 - G.degree x)) = 4 := by
    refine Eq.trans ?_ hdef
    apply Finset.sum_subset (Finset.subset_univ M)
    intro v _ hv
    have h4 := hdeg4 v
    have hnot : ¬ G.degree v < 4 := fun hlt => hv ((hM v).mpr (Or.inl hlt))
    omega
  have hswap : (∑ x ∈ M, ∑ y ∈ G.neighborFinset x, (4 - G.degree y)) =
      ∑ y : Fin n, G.degree y * (4 - G.degree y) := by
    have h1 : (∑ x ∈ M, ∑ y ∈ G.neighborFinset x, (4 - G.degree y)) =
        ∑ x ∈ M, ∑ y : Fin n, if G.Adj x y then (4 - G.degree y) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp [G.mem_neighborFinset]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : G.degree y < 4
    · have h2 : (∑ x ∈ M, if G.Adj x y then (4 - G.degree y) else 0) =
          ∑ x : Fin n, if G.Adj x y then (4 - G.degree y) else 0 := by
        apply Finset.sum_subset (Finset.subset_univ M)
        intro x _ hx
        have hna : ¬ G.Adj x y := fun hadj => hx ((hM x).mpr (Or.inr ⟨y, hy, hadj⟩))
        simp [hna]
      rw [h2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        show (Finset.univ.filter fun x => G.Adj x y) = G.neighborFinset y by
          ext x; simp [G.mem_neighborFinset, G.adj_comm],
        G.card_neighborFinset_eq_degree]
    · have hy0 : 4 - G.degree y = 0 := by have := hdeg4 y; omega
      simp [hy0]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    hsumM, hswap] at hsum
  omega

private lemma card_M_ge_succ_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Finset (Fin n))
    (hM : ∀ x, x ∈ M ↔ G.degree x < 4 ∨ ∃ y : Fin n, G.degree y < 4 ∧ G.Adj x y)
    {w : Fin n} (hw : G.degree w < 4) :
    G.degree w + 1 ≤ M.card := by
  have hsub : insert w (G.neighborFinset w) ⊆ M := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxn
    · exact (hM x).mpr (Or.inl hw)
    · exact (hM x).mpr (Or.inr ⟨w, hw, ((G.mem_neighborFinset w x).mp hxn).symm⟩)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self w),
    G.card_neighborFinset_eq_degree] at hc
  exact hc

private lemma sum_on_S {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg4 : ∀ v, G.degree v ≤ 4) (f : ℕ → ℕ) (hf4 : f 4 = 0) :
    (∑ v : Fin n, f (G.degree v)) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin n => G.degree v < 4), f (G.degree v) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  have h4 := hdeg4 v
  have hnot : ¬ G.degree v < 4 := fun hlt => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have heq : G.degree v = 4 := by omega
  rw [heq, hf4]

end OMA.P_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1.H1 := by
  classical
  open OMA.P_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1_H1 in
  intro n hn G hc hclique0 hdef0
  have hconn : G.Connected := hc.1
  have hdeg4 : ∀ v : Fin n, G.degree v ≤ 4 := fun v => by convert hc.2 v using 1
  have hclique : ∀ u v : Fin n, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v :=
    fun u v hu hv huv => hclique0 u v (by convert hu using 1) (by convert hv using 1) huv
  have hdef : (∑ v : Fin n, (4 - G.degree v)) = 4 := by convert hdef0 using 1
  suffices hmain :
      2 * (if n ≤ 15 then n * (n - 3) + 1
        else if n = 16 then 211
        else if n = 17 then 248
        else if n ≤ 41 then (n * (3 * n - 23) / 2) + 5
        else if n ≤ 50 then (n * (3 * n - 23) / 2) + (2 * n - 31)
        else if n ≤ 55 then (n * (3 * n - 23) / 2) + (4 * n - 118)
        else (n * (3 * n - 23) / 2) + (3 * n - 69)) ≤
      ∑ u : Fin n, ∑ v : Fin n, G.dist u v by
    change _ ≤ (∑ u : Fin n, ∑ v : Fin n, G.dist u v) / 2
    omega
  by_cases h15 : n ≤ 15
  · rw [if_pos h15]
    exact sum_dist_small hn G hconn hdeg4 hdef
  rw [if_neg h15]
  set S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => G.degree v < 4 with hS_def
  set M : Finset (Fin n) := Finset.univ.filter fun x : Fin n =>
    G.degree x < 4 ∨ ∃ y : Fin n, G.degree y < 4 ∧ G.Adj x y
  have hM : ∀ x, x ∈ M ↔ G.degree x < 4 ∨ ∃ y : Fin n, G.degree y < 4 ∧ G.Adj x y := by
    intro x; simp [M]
  have hSM : S ⊆ M := by
    intro x hx
    exact (hM x).mpr (Or.inl (Finset.mem_filter.mp hx).2)
  have hmaster := master_dist_bound G hconn hdeg4 hdef
  have h3n23 : n * (3 * n - 23) + 23 * n = 3 * (n * n) := by
    zify [show 23 ≤ 3 * n by omega]
    ring
  have hclass :
      (∃ u v, u ≠ v ∧ S = {u, v} ∧ G.degree u = 1 ∧ G.degree v = 3) ∨
      (∃ u v, u ≠ v ∧ S = {u, v} ∧ G.degree u = 2 ∧ G.degree v = 2) ∨
      (∃ u v₁ v₂, u ≠ v₁ ∧ u ≠ v₂ ∧ v₁ ≠ v₂ ∧ S = {u, v₁, v₂} ∧
        G.degree u = 2 ∧ G.degree v₁ = 3 ∧ G.degree v₂ = 3) :=
    classify_deficient_clique hn G hconn hdeg4 hclique hdef
  have htwoDelta_ge : 18 ≤ ∑ w : Fin n, (12 - G.degree w * (G.degree w - 1)) := by
    rw [sum_on_S G hdeg4 (fun d => 12 - d * (d - 1)) (by norm_num), ← hS_def]
    rcases hclass with ⟨u, v, huv, hS, hdu, hdv⟩ | ⟨u, v, huv, hS, hdu, hdv⟩ |
      ⟨u, v₁, v₂, h1, h2, h3, hS, hdu, hdv1, hdv2⟩
    · rw [hS, Finset.sum_pair huv, hdu, hdv]
    · rw [hS, Finset.sum_pair huv, hdu, hdv]; norm_num
    · rw [hS, Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3, hdu, hdv1, hdv2]
      norm_num
  have hScard_ge : 2 ≤ S.card := by
    rcases hclass with ⟨u, v, huv, hS, _, _⟩ | ⟨u, v, huv, hS, _, _⟩ |
      ⟨u, v₁, v₂, h1, h2, h3, hS, _, _, _⟩
    · rw [hS, Finset.card_pair huv]
    · rw [hS, Finset.card_pair huv]
    · rw [hS, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]; omega
  by_cases h16 : n = 16
  · subst h16; simp only [ite_true]; omega
  rw [if_neg h16]
  by_cases h17 : n = 17
  · subst h17; simp only [ite_true]; omega
  rw [if_neg h17]
  by_cases h41 : n ≤ 41
  · rw [if_pos h41]
    have hdiv : 2 * (n * (3 * n - 23) / 2) ≤ n * (3 * n - 23) := by omega
    omega
  rw [if_neg h41]
  by_cases h50 : n ≤ 50
  · rw [if_pos h50]
    have hS4 : S.card * n + 36 + 12 * S.card ≤
        S.card * 49 + ∑ x ∈ S, (Finset.univ.filter fun y => 4 ≤ G.dist x y).card :=
      sum_Lge4_S_bound hn G hconn hdeg4 hclique hdef
    have hdbl := sum_Lge4_ge_twice_subset G hconn hclique M S hM hSM
    have hmulS : 2 * (n - 37) ≤ S.card * (n - 37) := Nat.mul_le_mul_right _ hScard_ge
    have hS4' : S.card * (n - 37) + 36 ≤
        ∑ x ∈ S, (Finset.univ.filter fun y => 4 ≤ G.dist x y).card := by
      have : S.card * (n - 37) + S.card * 37 = S.card * n := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have hdiv : 2 * (n * (3 * n - 23) / 2) ≤ n * (3 * n - 23) := by omega
    omega
  rw [if_neg h50]
  have hM4 := sum_Lge4_M_bound hn G hconn hdeg4 hclique hdef M hM
  have hdbl := sum_Lge4_ge_twice_subset G hconn hclique M M hM (Finset.Subset.refl M)
  have hdiv : 2 * (n * (3 * n - 23) / 2) ≤ n * (3 * n - 23) := by omega
  have hM_mul : M.card * (n - 49) + M.card * 49 = M.card * n := by
    rw [← Nat.mul_add]; congr 1; omega
  rcases hclass with ⟨u, v, huv, hS, hdu, hdv⟩ | ⟨u, v, huv, hS, hdu, hdv⟩ |
    ⟨u, v₁, v₂, h1, h2, h3, hS, hdu, hdv1, hdv2⟩
  · have h2D : (∑ w : Fin n, (12 - G.degree w * (G.degree w - 1))) = 18 := by
      rw [sum_on_S G hdeg4 (fun d => 12 - d * (d - 1)) (by norm_num), ← hS_def, hS,
        Finset.sum_pair huv, hdu, hdv]
    have hDs : (∑ y : Fin n, G.degree y * (4 - G.degree y)) = 6 := by
      rw [sum_on_S G hdeg4 (fun d => d * (4 - d)) (by norm_num), ← hS_def, hS,
        Finset.sum_pair huv, hdu, hdv]
    have hMc : 4 ≤ M.card := by
      have := card_M_ge_succ_degree G M hM (w := v) (by omega)
      omega
    have hMge : 4 * (n - 49) ≤ M.card * (n - 49) := Nat.mul_le_mul_right _ hMc
    split_ifs <;> omega
  · have h2D : (∑ w : Fin n, (12 - G.degree w * (G.degree w - 1))) = 20 := by
      rw [sum_on_S G hdeg4 (fun d => 12 - d * (d - 1)) (by norm_num), ← hS_def, hS,
        Finset.sum_pair huv, hdu, hdv]
    have hDs : (∑ y : Fin n, G.degree y * (4 - G.degree y)) = 8 := by
      rw [sum_on_S G hdeg4 (fun d => d * (4 - d)) (by norm_num), ← hS_def, hS,
        Finset.sum_pair huv, hdu, hdv]
    have hMc : 3 ≤ M.card := by
      have := card_M_ge_succ_degree G M hM (w := u) (by omega)
      omega
    have hMge : 3 * (n - 49) ≤ M.card * (n - 49) := Nat.mul_le_mul_right _ hMc
    split_ifs <;> omega
  · have h2D : (∑ w : Fin n, (12 - G.degree w * (G.degree w - 1))) = 22 := by
      rw [sum_on_S G hdeg4 (fun d => 12 - d * (d - 1)) (by norm_num), ← hS_def, hS,
        Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3, hdu, hdv1, hdv2]
      norm_num
    have hDs : (∑ y : Fin n, G.degree y * (4 - G.degree y)) = 10 := by
      rw [sum_on_S G hdeg4 (fun d => d * (4 - d)) (by norm_num), ← hS_def, hS,
        Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3, hdu, hdv1, hdv2]
      norm_num
    have hMc : 4 ≤ M.card := by
      have := card_M_ge_succ_degree G M hM (w := v₁) (by omega)
      omega
    have hMge : 4 * (n - 49) ≤ M.card * (n - 49) := Nat.mul_le_mul_right _ hMc
    split_ifs <;> omega
