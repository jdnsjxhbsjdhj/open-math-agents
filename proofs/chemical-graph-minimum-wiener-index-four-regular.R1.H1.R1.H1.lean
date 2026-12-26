import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1

-- Step chemical-graph-minimum-wiener-index-four-regular.R1.H1.R1.H1: hypothesis H1 of reduction chemical-graph-minimum-wiener-index-four-regular.R1.H1.R1
-- Credit: @csjune

namespace ChemWienerDeficit2

open SimpleGraph
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
noncomputable section
open Classical

private def sph {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.dist u v = k)

private def ball {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.dist u v ≤ k)

private def far {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => k ≤ G.dist u v)

private def defic {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  4 - G.degree v

private lemma dist_triangle {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u v w : Fin n) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hconn v w).exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at hle
  exact hle

private lemma dist_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u v : Fin n) : G.dist u v = 0 ↔ u = v := by
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  exact ⟨fun h => h.resolve_right (not_not.mpr (hconn u v)), Or.inl⟩

private lemma deg_pos_of_connected {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (u : Fin n) : 1 ≤ G.degree u := by
  have hne : ∃ v : Fin n, v ≠ u := by
    by_cases h0 : u.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have h' : (1 : ℕ) = u.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have h' : (0 : ℕ) = u.val := congrArg Fin.val h; omega⟩
  obtain ⟨v, hvu⟩ := hne
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact absurd rfl hvu
  | @cons _ w _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩

private lemma exists_pred_of_dist_succ {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u v : Fin n) (k : ℕ) (hd : G.dist u v = k + 1) :
    ∃ w : Fin n, G.Adj w v ∧ G.dist u w = k := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  have hrev : p.reverse.length = k + 1 := by simp [hp, hd]
  cases hr : p.reverse with
  | nil => simp [hr] at hrev
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj.symm, ?_⟩
    have hq : q.length = k := by simp [hr] at hrev; omega
    have hle : G.dist u w ≤ k := by
      have h := SimpleGraph.dist_le q.reverse
      simpa [hq] using h
    have htri := dist_triangle G hconn u w v
    have h1 : G.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    omega

private lemma card_sph_zero {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u : Fin n) : (sph G u 0).card = 1 := by
  have h : sph G u 0 = {u} := by
    ext v
    simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      dist_eq_zero_iff G hconn, eq_comm]
  rw [h, Finset.card_singleton]

private lemma sph_one_eq {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    sph G u 1 = G.neighborFinset u := by
  ext v
  simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset,
    SimpleGraph.dist_eq_one_iff_adj]

private lemma card_sph_one {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (sph G u 1).card = G.degree u := by
  rw [sph_one_eq, G.card_neighborFinset_eq_degree]

private lemma card_sph_succ_le {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    (sph G u (k + 1)).card ≤ ∑ w ∈ sph G u k, (G.degree w - 1) := by
  have hsub : sph G u (k + 1) ⊆
      (sph G u k).biUnion (fun w => (G.neighborFinset w).filter (fun v => G.dist u v = k + 1)) := by
    intro v hv
    simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨w, hadj, hw⟩ := exists_pred_of_dist_succ G hconn u v k hv
    exact Finset.mem_biUnion.mpr ⟨w, by simp [sph, hw],
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w v).mpr hadj, hv⟩⟩
  calc (sph G u (k + 1)).card
      ≤ ((sph G u k).biUnion
          (fun w => (G.neighborFinset w).filter (fun v => G.dist u v = k + 1))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ w ∈ sph G u k, ((G.neighborFinset w).filter (fun v => G.dist u v = k + 1)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ w ∈ sph G u k, (G.degree w - 1) := by
        apply Finset.sum_le_sum
        intro w hw
        simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hwk : G.dist u w = (k - 1) + 1 := by omega
        obtain ⟨p, hpw, hpdist⟩ := exists_pred_of_dist_succ G hconn u w (k - 1) hwk
        have hpmem : p ∈ G.neighborFinset w := (G.mem_neighborFinset w p).mpr hpw.symm
        have hsub' : (G.neighborFinset w).filter (fun v => G.dist u v = k + 1) ⊆
            (G.neighborFinset w).erase p := by
          intro v hv
          simp only [Finset.mem_filter] at hv
          exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hv; omega, hv.1⟩
        have hc := Finset.card_le_card hsub'
        rw [Finset.card_erase_of_mem hpmem, G.card_neighborFinset_eq_degree] at hc
        exact hc

private lemma card_ball_succ {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (k : ℕ) :
    (ball G u (k + 1)).card = (ball G u k).card + (sph G u (k + 1)).card := by
  have hunion : ball G u (k + 1) = ball G u k ∪ sph G u (k + 1) := by
    ext v
    simp only [ball, sph, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint (ball G u k) (sph G u (k + 1)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [ball, sph, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma card_ball_zero {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (u : Fin n) : (ball G u 0).card = 1 := by
  have h : ball G u 0 = sph G u 0 := by
    ext v; simp [ball, sph]
  rw [h, card_sph_zero G hconn u]

private lemma card_ball_add_far {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (k : ℕ) :
    (ball G u k).card + (far G u (k + 1)).card = n := by
  have hunion : ball G u k ∪ far G u (k + 1) = Finset.univ := by
    ext v
    simp only [ball, far, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hdisj : Disjoint (ball G u k) (far G u (k + 1)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [ball, far, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma card_ball2_add_far3 {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (ball G u 2).card + (far G u 3).card = n :=
  card_ball_add_far G u 2

private lemma card_ball3_add_far4 {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (ball G u 3).card + (far G u 4).card = n :=
  card_ball_add_far G u 3

private lemma card_sph_succ_defic_le {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (u : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    (sph G u (k + 1)).card + ∑ w ∈ sph G u k, defic G w ≤ 3 * (sph G u k).card := by
  have h1 := card_sph_succ_le G hc.1 u k hk
  have hsum : (∑ w ∈ sph G u k, (G.degree w - 1)) + (∑ w ∈ sph G u k, defic G w) =
      3 * (sph G u k).card := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ w ∈ sph G u k, (G.degree w - 1) + defic G w = 3 := by
      intro w _
      have hpos := deg_pos_of_connected hn G hc.1 w
      have hle := hc.2 w
      simp only [defic]
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma card_ball_two_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (u : Fin n) :
    (ball G u 2).card + (∑ w ∈ G.neighborFinset u, defic G w) + 4 * defic G u ≤ 17 := by
  have hb0 : (ball G u 0).card = 1 := card_ball_zero G hc.1 u
  have hb1 : (ball G u 1).card = (ball G u 0).card + (sph G u 1).card := card_ball_succ G u 0
  have hb2 : (ball G u 2).card = (ball G u 1).card + (sph G u 2).card := card_ball_succ G u 1
  have hs1 : (sph G u 1).card = G.degree u := card_sph_one G u
  have hs2 : (sph G u 2).card + ∑ w ∈ sph G u 1, defic G w ≤ 3 * (sph G u 1).card :=
    card_sph_succ_defic_le hn G hc u 1 (le_refl 1)
  rw [sph_one_eq, G.card_neighborFinset_eq_degree] at hs2
  have hdu : G.degree u + defic G u = 4 := by have := hc.2 u; simp only [defic]; omega
  omega

private lemma card_ball_three_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (u : Fin n) :
    (ball G u 3).card + (∑ z ∈ sph G u 2, defic G z) +
      4 * (∑ y ∈ G.neighborFinset u, defic G y) + 13 * defic G u ≤ 53 := by
  have hb0 : (ball G u 0).card = 1 := card_ball_zero G hc.1 u
  have hb1 : (ball G u 1).card = (ball G u 0).card + (sph G u 1).card := card_ball_succ G u 0
  have hb2 : (ball G u 2).card = (ball G u 1).card + (sph G u 2).card := card_ball_succ G u 1
  have hb3 : (ball G u 3).card = (ball G u 2).card + (sph G u 3).card := card_ball_succ G u 2
  have hs1 : (sph G u 1).card = G.degree u := card_sph_one G u
  have hs2 : (sph G u 2).card + ∑ w ∈ sph G u 1, defic G w ≤ 3 * (sph G u 1).card :=
    card_sph_succ_defic_le hn G hc u 1 (le_refl 1)
  rw [sph_one_eq, G.card_neighborFinset_eq_degree] at hs2
  have hs3 : (sph G u 3).card + ∑ w ∈ sph G u 2, defic G w ≤ 3 * (sph G u 2).card :=
    card_sph_succ_defic_le hn G hc u 2 (by omega)
  have hdu : G.degree u + defic G u = 4 := by have := hc.2 u; simp only [defic]; omega
  omega

private lemma sum_far_ge_twice_subset {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (A : Finset (Fin n)) (hdiam : ∀ a ∈ A, ∀ b ∈ A, G.dist a b < k) :
    2 * ∑ a ∈ A, (far G a k).card ≤ ∑ u : Fin n, (far G u k).card := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => k ≤ G.dist p.1 p.2)
  let P1 : Finset (Fin n × Fin n) := P.filter (fun p => p.1 ∈ A)
  let P2 : Finset (Fin n × Fin n) := P.filter (fun p => p.2 ∈ A)
  have hPcard : P.card = ∑ u : Fin n, (far G u k).card := by
    simp only [P, far, Finset.card_filter, Fintype.sum_prod_type]
  have hP1card : P1.card = ∑ a ∈ A, (far G a k).card := by
    simp only [P1, P, far, Finset.filter_filter, Finset.card_filter, Fintype.sum_prod_type]
    have h1 : ∀ u : Fin n, (∑ v : Fin n, if k ≤ G.dist u v ∧ u ∈ A then 1 else 0) =
        if u ∈ A then ∑ v : Fin n, if k ≤ G.dist u v then 1 else 0 else 0 := by
      intro u; by_cases hu : u ∈ A <;> simp [hu]
    simp only [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hP2card : P2.card = P1.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [P2, P1, P, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap_prod_mk] at hp ⊢
      exact ⟨by rw [SimpleGraph.dist_comm]; exact hp.1, hp.2⟩
    · intro p1 _ p2 _ h
      exact Prod.swap_injective h
    · intro ⟨u, v⟩ hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [P2, P1, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [SimpleGraph.dist_comm]; exact hp.1, hp.2⟩
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [P1, P2, P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hlt := hdiam u h1.2 v h2.2
    omega
  have hsub : P1 ∪ P2 ⊆ P := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hP2card, hP1card, hPcard] at hle
  omega

private lemma sum_dist_ge_deg_far3 {n : ℕ} (G : SimpleGraph (Fin n)) (hc : Chemical G) :
    2 * n * n + (∑ u : Fin n, defic G u) + (∑ u : Fin n, (far G u 3).card) ≤
      (∑ u : Fin n, ∑ v : Fin n, G.dist u v) + 6 * n := by
  have hrow : ∀ u : Fin n,
      2 * n + (far G u 3).card ≤ (∑ v : Fin n, G.dist u v) + 2 + G.degree u := by
    intro u
    have hpt : ∀ v : Fin n,
        2 + (if 3 ≤ G.dist u v then 1 else 0) ≤
          G.dist u v + (if u = v then 2 else 0) + (if G.dist u v = 1 then 1 else 0) := by
      intro v
      by_cases huv : u = v
      · subst huv; simp
      · have hne : G.dist u v ≠ 0 := mt (dist_eq_zero_iff G hc.1 u v).mp huv
        split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpt v)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite, mul_one] at hs
    have hf3 : (Finset.univ.filter (fun v : Fin n => 3 ≤ G.dist u v)).card = (far G u 3).card := rfl
    have hf0 : (Finset.univ.filter (fun v : Fin n => u = v)).card = 1 := by
      have : (Finset.univ.filter (fun v : Fin n => u = v)) = {u} := by ext v; simp [eq_comm]
      rw [this, Finset.card_singleton]
    have hf1 : (Finset.univ.filter (fun v : Fin n => G.dist u v = 1)).card = G.degree u := by
      exact card_sph_one G u
    rw [hf3, hf0, hf1] at hs
    omega
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hrow u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at htot
  have hdeg : (∑ u : Fin n, G.degree u) + (∑ u : Fin n, defic G u) = 4 * n := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ u : Fin n, G.degree u + defic G u = 4 := fun u => by
      have := hc.2 u; simp only [defic]; omega
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have hmul : n * (2 * n) = 2 * n * n := by ring
  omega

private lemma sum_sph_two_le_sum_deg_mul {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    (∑ u : Fin n, (sph G u 2).card) ≤ ∑ w : Fin n, G.degree w * (G.degree w - 1) := by
  calc (∑ u : Fin n, (sph G u 2).card)
      ≤ ∑ u : Fin n, ∑ w ∈ sph G u 1, (G.degree w - 1) :=
        Finset.sum_le_sum (fun u _ => card_sph_succ_le G hconn u 1 (le_refl 1))
    _ = ∑ u : Fin n, ∑ w : Fin n, if G.Adj u w then G.degree w - 1 else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        rw [sph_one_eq, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w; simp [G.mem_neighborFinset]
    _ = ∑ w : Fin n, ∑ u : Fin n, if G.Adj u w then G.degree w - 1 else 0 := Finset.sum_comm
    _ = ∑ w : Fin n, G.degree w * (G.degree w - 1) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun u : Fin n => G.Adj u w) = G.neighborFinset w := by
          ext u; simp [G.mem_neighborFinset, SimpleGraph.adj_comm]
        rw [hf, Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]

private lemma sum_dist_ge_three_far4 {n : ℕ} (G : SimpleGraph (Fin n)) (hc : Chemical G) :
    3 * n * n + (∑ u : Fin n, (far G u 4).card) ≤
      (∑ u : Fin n, ∑ v : Fin n, G.dist u v) + 3 * n + 2 * (∑ u : Fin n, G.degree u) +
        (∑ w : Fin n, G.degree w * (G.degree w - 1)) := by
  have hrow : ∀ u : Fin n,
      3 * n + (far G u 4).card ≤
        (∑ v : Fin n, G.dist u v) + 3 + 2 * G.degree u + (sph G u 2).card := by
    intro u
    have hpt : ∀ v : Fin n,
        3 + (if 4 ≤ G.dist u v then 1 else 0) ≤
          G.dist u v + (if u = v then 3 else 0) + (if G.dist u v = 1 then 2 else 0) +
            (if G.dist u v = 2 then 1 else 0) := by
      intro v
      by_cases huv : u = v
      · subst huv; simp
      · have hne : G.dist u v ≠ 0 := mt (dist_eq_zero_iff G hc.1 u v).mp huv
        split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpt v)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite, mul_one] at hs
    have hf4 : (Finset.univ.filter (fun v : Fin n => 4 ≤ G.dist u v)).card = (far G u 4).card := rfl
    have hf0 : (Finset.univ.filter (fun v : Fin n => u = v)).card = 1 := by
      have : (Finset.univ.filter (fun v : Fin n => u = v)) = {u} := by ext v; simp [eq_comm]
      rw [this, Finset.card_singleton]
    have hf1 : (Finset.univ.filter (fun v : Fin n => G.dist u v = 1)).card = G.degree u :=
      card_sph_one G u
    have hf2 : (Finset.univ.filter (fun v : Fin n => G.dist u v = 2)).card = (sph G u 2).card := rfl
    rw [hf4, hf0, hf1, hf2] at hs
    omega
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hrow u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at htot
  have hs2 := sum_sph_two_le_sum_deg_mul G hc.1
  have hmul : n * (3 * n) = 3 * n * n := by ring
  omega

private lemma sum_dist_deficit2_base {n : ℕ} (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (hdef : (∑ v : Fin n, defic G v) = 2) :
    3 * n * n + 14 + (∑ u : Fin n, (far G u 4).card) ≤
      (∑ u : Fin n, ∑ v : Fin n, G.dist u v) + 23 * n := by
  have hmain := sum_dist_ge_three_far4 G hc
  have hdeg : (∑ u : Fin n, G.degree u) + 2 = 4 * n := by
    rw [← hdef, ← Finset.sum_add_distrib]
    have hpt : ∀ u : Fin n, G.degree u + defic G u = 4 := fun u => by
      have := hc.2 u; simp only [defic]; omega
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have hquad : (∑ w : Fin n, G.degree w * (G.degree w - 1)) + 10 ≤ 12 * n := by
    have hpt : ∀ w : Fin n, G.degree w * (G.degree w - 1) + 5 * defic G w ≤ 12 := by
      intro w
      have hdw : G.degree w ≤ 4 := hc.2 w
      have hdw2 : 2 ≤ G.degree w := by
        have hle := Finset.single_le_sum (f := fun v => defic G v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
        rw [hdef] at hle
        simp only [defic] at hle
        omega
      simp only [defic]
      interval_cases G.degree w <;> omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hpt w)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hdef] at hs
    omega
  omega

private lemma deficit2_cases {n : ℕ} (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v : Fin n, defic G v) = 2) :
    (∃ a : Fin n, G.degree a = 2 ∧ ∀ v ≠ a, G.degree v = 4) ∨
    (∃ a b : Fin n, a ≠ b ∧ G.Adj a b ∧ G.degree a = 3 ∧ G.degree b = 3) := by
  have hex : ∃ a : Fin n, 0 < defic G a := by
    by_contra hall
    push Not at hall
    have hz : (∑ v : Fin n, defic G v) = 0 :=
      Finset.sum_eq_zero (fun v _ => Nat.eq_zero_of_le_zero (hall v))
    omega
  obtain ⟨a, ha⟩ := hex
  have hda_le := hc.2 a
  have hdefa_le : defic G a ≤ 2 := by
    have := Finset.single_le_sum (f := fun v => defic G v)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  by_cases ha2 : defic G a = 2
  · left
    refine ⟨a, by simp only [defic] at ha2; omega, ?_⟩
    intro v hva
    have hsub : (∑ w ∈ ({a, v} : Finset (Fin n)), defic G w) ≤ 2 := by
      rw [← hdef]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hva.symm] at hsub
    have hdv := hc.2 v
    simp only [defic] at hsub ha2
    omega
  · right
    have ha1 : defic G a = 1 := by omega
    have hrest : (∑ v ∈ Finset.univ.erase a, defic G v) = 1 := by
      have h := Finset.add_sum_erase Finset.univ (fun v => defic G v) (Finset.mem_univ a)
      omega
    have hex2 : ∃ b ∈ Finset.univ.erase a, 0 < defic G b := by
      by_contra hall
      push Not at hall
      have hz : (∑ v ∈ Finset.univ.erase a, defic G v) = 0 :=
        Finset.sum_eq_zero (fun v hv => Nat.eq_zero_of_le_zero (hall v hv))
      omega
    obtain ⟨b, hbmem, hbpos⟩ := hex2
    have hba : b ≠ a := Finset.ne_of_mem_erase hbmem
    have hble : defic G b ≤ 1 := by
      have := Finset.single_le_sum (f := fun v => defic G v)
        (fun _ _ => Nat.zero_le _) hbmem
      omega
    have hda3 : G.degree a = 3 := by simp only [defic] at ha1; omega
    have hdb3 : G.degree b = 3 := by have := hc.2 b; simp only [defic] at hbpos hble; omega
    exact ⟨a, b, hba.symm, hclique a b (by omega) (by omega) hba.symm, hda3, hdb3⟩

private lemma far3_deficit2_ge {n : ℕ} (hn : 16 ≤ n) (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v : Fin n, defic G v) = 2) :
    (n = 16 → 4 ≤ ∑ u : Fin n, (far G u 3).card) ∧
    (n = 17 → 18 ≤ ∑ u : Fin n, (far G u 3).card) := by
  rcases deficit2_cases G hc hclique hdef with ⟨a, hda, hrest⟩ | ⟨a, b, hab, hadj, hda, hdb⟩
  · have hBa : (ball G a 2).card ≤ 9 := by
      have h := card_ball_two_bound (by omega) G hc a
      have hfa : defic G a = 2 := by simp [defic, hda]
      omega
    have hfa : n - 9 ≤ (far G a 3).card := by
      have := card_ball2_add_far3 G a
      omega
    constructor
    · intro hn16
      have hsub := sum_far_ge_twice_subset G 3 {a} (by intro x hx y hy; simp at hx hy; subst hx; subst hy; simp)
      simp only [Finset.sum_singleton] at hsub
      omega
    · intro hn17
      have hcard2 : (G.neighborFinset a).card = 2 := by
        rw [G.card_neighborFinset_eq_degree, hda]
      obtain ⟨b1, b2, hbne, hN⟩ := Finset.card_eq_two.mp hcard2
      have hb1a : G.Adj a b1 := (G.mem_neighborFinset a b1).mp (by rw [hN]; simp)
      have hb2a : G.Adj a b2 := (G.mem_neighborFinset a b2).mp (by rw [hN]; simp)
      have hb1ne : b1 ≠ a := hb1a.ne.symm
      have hb2ne : b2 ≠ a := hb2a.ne.symm
      have hBb : ∀ b : Fin n, G.Adj a b → (ball G b 2).card ≤ 15 := by
        intro b hab'
        have h := card_ball_two_bound (by omega) G hc b
        have hamem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab'.symm
        have hsum := Finset.single_le_sum (f := fun w => defic G w)
          (fun _ _ => Nat.zero_le _) hamem
        have hfa' : defic G a = 2 := by simp [defic, hda]
        omega
      have hBb1 := hBb b1 hb1a
      have hBb2 := hBb b2 hb2a
      have hfb1 : n - 15 ≤ (far G b1 3).card := by have := card_ball2_add_far3 G b1; omega
      have hfb2 : n - 15 ≤ (far G b2 3).card := by have := card_ball2_add_far3 G b2; omega
      let A : Finset (Fin n) := {a, b1, b2}
      have hdiam : ∀ x ∈ A, ∀ y ∈ A, G.dist x y < 3 := by
        intro x hx y hy
        have hda1 : G.dist a b1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hb1a
        have hda2 : G.dist a b2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hb2a
        have hd1a : G.dist b1 a = 1 := by rw [SimpleGraph.dist_comm]; exact hda1
        have hd2a : G.dist b2 a = 1 := by rw [SimpleGraph.dist_comm]; exact hda2
        have hd12 : G.dist b1 b2 ≤ 2 := by
          have := dist_triangle G hc.1 b1 a b2; omega
        have hd21 : G.dist b2 b1 ≤ 2 := by rw [SimpleGraph.dist_comm]; exact hd12
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          (try simp only [SimpleGraph.dist_self]) <;> omega
      have hsub := sum_far_ge_twice_subset G 3 A hdiam
      have hsumA : ∑ x ∈ A, (far G x 3).card =
          (far G a 3).card + (far G b1 3).card + (far G b2 3).card := by
        have ha_not : a ∉ ({b1, b2} : Finset (Fin n)) := by
          simp [hb1ne.symm, hb2ne.symm]
        simp only [A, Finset.sum_insert ha_not, Finset.sum_pair hbne]
        omega
      omega
  · have hBa : (ball G a 2).card ≤ 12 := by
      have h := card_ball_two_bound (by omega) G hc a
      have hbmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hadj
      have hsum := Finset.single_le_sum (f := fun w => defic G w)
        (fun _ _ => Nat.zero_le _) hbmem
      have hfa : defic G a = 1 := by simp [defic, hda]
      have hfb : defic G b = 1 := by simp [defic, hdb]
      omega
    have hBb : (ball G b 2).card ≤ 12 := by
      have h := card_ball_two_bound (by omega) G hc b
      have hamem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hadj.symm
      have hsum := Finset.single_le_sum (f := fun w => defic G w)
        (fun _ _ => Nat.zero_le _) hamem
      have hfa : defic G a = 1 := by simp [defic, hda]
      have hfb : defic G b = 1 := by simp [defic, hdb]
      omega
    have hfa : n - 12 ≤ (far G a 3).card := by have := card_ball2_add_far3 G a; omega
    have hfb : n - 12 ≤ (far G b 3).card := by have := card_ball2_add_far3 G b; omega
    have hdiam : ∀ x ∈ ({a, b} : Finset (Fin n)), ∀ y ∈ ({a, b} : Finset (Fin n)),
        G.dist x y < 3 := by
      intro x hx y hy
      have hdab : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have hdba : G.dist b a = 1 := by rw [SimpleGraph.dist_comm]; exact hdab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        (try simp only [SimpleGraph.dist_self]) <;> omega
    have hsub := sum_far_ge_twice_subset G 3 {a, b} hdiam
    rw [Finset.sum_pair hab] at hsub
    constructor <;> intro _ <;> omega

private lemma far4_deficit2_ge {n : ℕ} (hn : 42 ≤ n) (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (hclique : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v : Fin n, defic G v) = 2) :
    2 * (2 * n - 72) ≤ ∑ u : Fin n, (far G u 4).card := by
  have hex : ∃ a b : Fin n, a ≠ b ∧ G.Adj a b ∧ (ball G a 3).card + (ball G b 3).card ≤ 72 := by
    rcases deficit2_cases G hc hclique hdef with ⟨a, hda, hrest⟩ | ⟨a, b, hab, hadj, hda, hdb⟩
    · have hpos : 0 < (G.neighborFinset a).card := by
        rw [G.card_neighborFinset_eq_degree, hda]; omega
      obtain ⟨b, hbmem⟩ := Finset.card_pos.mp hpos
      have hadj : G.Adj a b := (G.mem_neighborFinset a b).mp hbmem
      have hBa : (ball G a 3).card ≤ 27 := by
        have h := card_ball_three_bound (by omega) G hc a
        have hfa : defic G a = 2 := by simp [defic, hda]
        omega
      have hBb : (ball G b 3).card ≤ 45 := by
        have h := card_ball_three_bound (by omega) G hc b
        have hamem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hadj.symm
        have hsum := Finset.single_le_sum (f := fun w => defic G w)
          (fun _ _ => Nat.zero_le _) hamem
        have hfa : defic G a = 2 := by simp [defic, hda]
        omega
      exact ⟨a, b, hadj.ne, hadj, by omega⟩
    · have hBa : (ball G a 3).card ≤ 36 := by
        have h := card_ball_three_bound (by omega) G hc a
        have hbmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hadj
        have hsum := Finset.single_le_sum (f := fun w => defic G w)
          (fun _ _ => Nat.zero_le _) hbmem
        have hfa : defic G a = 1 := by simp [defic, hda]
        have hfb : defic G b = 1 := by simp [defic, hdb]
        omega
      have hBb : (ball G b 3).card ≤ 36 := by
        have h := card_ball_three_bound (by omega) G hc b
        have hamem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hadj.symm
        have hsum := Finset.single_le_sum (f := fun w => defic G w)
          (fun _ _ => Nat.zero_le _) hamem
        have hfa : defic G a = 1 := by simp [defic, hda]
        have hfb : defic G b = 1 := by simp [defic, hdb]
        omega
      exact ⟨a, b, hab, hadj, by omega⟩
  obtain ⟨a, b, hab, hadj, hballs⟩ := hex
  have hdiam : ∀ x ∈ ({a, b} : Finset (Fin n)), ∀ y ∈ ({a, b} : Finset (Fin n)),
      G.dist x y < 4 := by
    intro x hx y hy
    have hdab : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hdba : G.dist b a = 1 := by rw [SimpleGraph.dist_comm]; exact hdab
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      (try simp only [SimpleGraph.dist_self]) <;> omega
  have hsub := sum_far_ge_twice_subset G 4 {a, b} hdiam
  rw [Finset.sum_pair hab] at hsub
  have hfa := card_ball3_add_far4 G a
  have hfb := card_ball3_add_far4 G b
  omega

private theorem main_proof :
    OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1.H1 := by
  intro n hn G hc hclique hdef
  have hdef' : (∑ v : Fin n, defic G v) = 2 := hdef
  unfold wiener
  by_cases h15 : n ≤ 15
  · simp only [h15, ↓reduceIte]
    have h1 := sum_dist_ge_deg_far3 G hc
    rw [hdef'] at h1
    have hmul : 2 * (n * (n - 3) + 1) + 6 * n = 2 * n * n + 2 := by
      have hsq : n * (n - 3) + 3 * n = n * n := by
        zify [show 3 ≤ n by omega]; ring
      have h2 : 2 * n * n = 2 * (n * n) := by ring
      omega
    omega
  · simp only [h15, ↓reduceIte]
    by_cases h16 : n = 16
    · simp only [h16, ↓reduceIte]
      have h1 := sum_dist_ge_deg_far3 G hc
      have h3 := (far3_deficit2_ge (by omega) G hc hclique hdef').1 h16
      rw [hdef'] at h1
      have hsq : 2 * n * n = 512 := by rw [h16]
      omega
    · simp only [h16, ↓reduceIte]
      by_cases h17 : n = 17
      · simp only [h17, ↓reduceIte]
        have h1 := sum_dist_ge_deg_far3 G hc
        have h3 := (far3_deficit2_ge (by omega) G hc hclique hdef').2 h17
        rw [hdef'] at h1
        have hsq : 2 * n * n = 578 := by rw [h17]
        omega
      · simp only [h17, ↓reduceIte]
        have hbase := sum_dist_deficit2_base G hc hdef'
        have hmul : n * (3 * n - 23) + 23 * n = 3 * n * n := by
          zify [show 23 ≤ 3 * n by omega]; ring
        have hdiv : 2 * (n * (3 * n - 23) / 2) ≤ n * (3 * n - 23) :=
          Nat.mul_div_le (n * (3 * n - 23)) 2
        by_cases h41 : n ≤ 41
        · simp only [h41, ↓reduceIte]
          omega
        · simp only [h41, ↓reduceIte]
          have h4 := far4_deficit2_ge (by omega) G hc hclique hdef'
          omega

end
end ChemWienerDeficit2

theorem OMA.solution : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1.H1 :=
  ChemWienerDeficit2.main_proof
