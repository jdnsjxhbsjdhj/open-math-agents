import OMAStatements.S_chemical_graph_minimum_wiener_index_four_regular

/-! Credit: @mrjohnson27
    The deficient vertices form a clique (Knor–Škrekovski–Tepeh,
    MATCH 81 (2019) 119–132, Proposition 6; arXiv:2303.11405 Observation 3).
    Prove it from the exact Wiener
    index encoding, then reduce to one, two, or three deficient vertices.
    Their degree sum has even total deficiency by handshaking. -/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1

open SimpleGraph
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
noncomputable section
open Classical

private theorem degree_sup_edge_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (a b x : Fin n) (hab : a ≠ b) :
    (G ⊔ edge a b).degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_sup]
  by_cases ha : x = a
  · subst x
    have he : (edge a b).neighborFinset a = {b} := by
      ext y
      simp [mem_neighborFinset, edge_adj, hab, eq_comm]; aesop
    rw [he, if_pos (Or.inl rfl)]
    exact (Finset.card_union_le _ _).trans_eq (by simp)
  by_cases hb : x = b
  · subst x
    have he : (edge a b).neighborFinset b = {a} := by
      ext y
      simp [mem_neighborFinset, edge_adj, hab.symm, eq_comm]; aesop
    rw [he, if_pos (Or.inr rfl)]
    exact (Finset.card_union_le _ _).trans_eq (by simp)
  · have he : (edge a b).neighborFinset x = ∅ := by
      ext y
      simp [mem_neighborFinset, edge_adj, ha, hb]
    simp [he, ha, hb]

private theorem sum_gap_at {α : Type} [Fintype α] (f g : α → ℕ) (x : α)
    (h : ∀ y, f y ≤ g y) (hx : f x + 1 ≤ g x) :
    (∑ y, f y) + 1 ≤ ∑ y, g y := by
  have hrest : (∑ y ∈ Finset.univ.erase x, f y) ≤
      ∑ y ∈ Finset.univ.erase x, g y := Finset.sum_le_sum fun y _ => h y
  have hf := Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)
  have hg := Finset.sum_erase_add Finset.univ g (Finset.mem_univ x)
  omega

private theorem wiener_strict_sup_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (a b : Fin n) (hab : a ≠ b) (hna : ¬G.Adj a b) :
    wiener (G ⊔ edge a b) < wiener G := by
  let H := G ⊔ edge a b
  have hle : G ≤ H := le_sup_left
  have hdist : ∀ u v, H.dist u v ≤ G.dist u v :=
    fun u v => (hconn u v).dist_anti hle
  have hd : H.dist a b + 1 ≤ G.dist a b := by
    have hha : H.Adj a b := Or.inr <| (edge_adj a b a b).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩
    rw [dist_eq_one_iff_adj.mpr hha]
    exact hconn.one_lt_dist_of_ne_of_not_adj hab hna
  have hdb : H.dist b a + 1 ≤ G.dist b a := by
    rw [SimpleGraph.dist_comm (G:=H) (u:=b) (v:=a), SimpleGraph.dist_comm (G:=G) (u:=b) (v:=a)]
    exact hd
  let f : Fin n → ℕ := fun u => ∑ v, H.dist u v
  let g : Fin n → ℕ := fun u => ∑ v, G.dist u v
  have hrow : ∀ u, f u ≤ g u := fun u => Finset.sum_le_sum fun v _ => hdist u v
  have ha : f a + 1 ≤ g a := sum_gap_at _ _ b (hdist a) hd
  have hb : f b + 1 ≤ g b := sum_gap_at _ _ a (hdist b) hdb
  have hrows : ∀ u, f u + (if u = a ∨ u = b then 1 else 0) ≤ g u := by
    intro u
    split_ifs with hu
    · rcases hu with rfl|rfl <;> assumption
    · simpa using hrow u
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun u _ => hrows u
  rw [Finset.sum_add_distrib] at hs
  have hcount : (∑ u : Fin n, if u = a ∨ u = b then (1:ℕ) else 0) = 2 := by
    have h : (Finset.univ.filter fun u : Fin n => u = a ∨ u = b) = {a,b} := by
      ext u; simp
    rw [← Finset.sum_filter, h]
    simp [hab]
  rw [hcount] at hs
  change (∑ u, f u) / 2 < (∑ u, g u) / 2
  omega

private theorem deficient_clique {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : Chemical G) (hmin : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H)
    (a b : Fin n) (ha : G.degree a < 4) (hb : G.degree b < 4) (hab : a ≠ b) :
    G.Adj a b := by
  by_contra hna
  let H := G ⊔ edge a b
  have hH : Chemical H := by
    refine ⟨hc.1.mono le_sup_left, ?_⟩
    intro x
    have h : H.degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
      unfold H
      convert degree_sup_edge_bound G a b x hab using 1
    have hdegree : H.degree x ≤ 4 := by
      split_ifs at h with hx
      · rcases hx with rfl | rfl <;> omega
      · have hm := hc.2 x
        omega
    convert hdegree using 1
    exact congrArg (fun i : Fintype (H.neighborSet x) => @SimpleGraph.degree _ H x i)
      (Subsingleton.elim _ _)
  exact (not_lt_of_ge (hmin H hH)) (wiener_strict_sup_edge G hc.1 a b hab hna)

private theorem closed_finset_eq_univ {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    S = Finset.univ := by
  obtain ⟨w,hw⟩ := hne
  apply Finset.eq_univ_of_forall
  intro v
  have h := (reachable_iff_reflTransGen w v).mp (hconn w v)
  induction h with
  | refl => exact hw
  | tail _ e ih => exact hclosed _ ih _ e

private theorem deficient_size {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (S : Finset (Fin n))
    (hmem : ∀ x, x ∈ S ↔ G.degree x < 4)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    S.card ≤ 3 := by
  by_contra hbig
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsubset : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr (hcl u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm)
  have hdeg : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsubset u hu)
    simpa [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree] using h
  obtain ⟨u,hu⟩ := hne
  have hdu := (hmem u).mp hu
  have hcu := hdeg u hu
  have hsize : S.card = 4 := by omega
  have hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S := by
    intro w hw v hv
    have hd := (hmem w).mp hw
    have hde := hdeg w hw
    have he : S.erase w = G.neighborFinset w := by
      apply Finset.eq_of_subset_of_card_le (hsubset w hw)
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hw]
      omega
    have hv' : v ∈ S.erase w := he ▸ (G.mem_neighborFinset w v).mpr hv
    exact Finset.mem_of_mem_erase hv'
  have hfull := closed_finset_eq_univ G hc.1 S ⟨u,hu⟩ hclosed
  rw [hfull, Finset.card_univ, Fintype.card_fin] at hsize
  omega

/-- A nonempty clique of deficient vertices has total deficiency two or four.
Evenness comes from the handshaking lemma, and connectedness supplies
at least one edge leaving the proper clique. -/
private theorem deficit_two_or_four {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hmem : ∀ x, x ∈ S ↔ G.degree x < 4)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    (∑ v, (4 - G.degree v)) = 2 ∨ (∑ v, (4 - G.degree v)) = 4 := by
  have hs := deficient_size hn G hc S hmem hcl
  have hp : 0 < S.card := Finset.card_pos.mpr hne
  have hproper : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have hcross : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
    by_contra hn
    push Not at hn
    apply hproper
    apply closed_finset_eq_univ G hc.1 S hne
    intro u hu v hv
    by_contra hv'
    exact hn u hu v hv' hv
  have hsubset : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr (hcl u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm)
  have hdeg : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsubset u hu)
    simpa [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree] using h
  obtain ⟨u,hu,v,hv,hadj⟩ := hcross
  have hdu : S.card ≤ G.degree u := by
    have hss : insert v (S.erase u) ⊆ G.neighborFinset u := by
      intro w hw
      rcases Finset.mem_insert.mp hw with he|hw
      · rw [he]
        exact (G.mem_neighborFinset u v).mpr hadj
      · exact hsubset u hu hw
    have hv' : v ∉ S.erase u := fun he => hv (Finset.mem_of_mem_erase he)
    have h := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hv', Finset.card_erase_of_mem hu,
      card_neighborFinset_eq_degree] at h
    omega
  have hbound : ∀ w ∈ S, 4 - G.degree w ≤ 5 - S.card := by
    intro w hw
    have h := hdeg w hw
    omega
  have hstrict : 4 - G.degree u < 5 - S.card := by omega
  have htotal : (∑ w ∈ S, (4 - G.degree w)) < S.card * (5 - S.card) := by
    have h := Finset.sum_lt_sum hbound ⟨u,hu,hstrict⟩
    simpa using h
  have hsum : (∑ w ∈ S, (4 - G.degree w)) = ∑ w, (4 - G.degree w) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro w _ hw
    have h := hc.2 w
    have hn : ¬ G.degree w < 4 := fun hlt => hw ((hmem w).mpr hlt)
    omega
  have hupper : S.card * (5 - S.card) ≤ 6 := by
    interval_cases h : S.card <;> omega
  have hpositive : 0 < ∑ w, (4 - G.degree w) := by
    have h := (hmem u).mp hu
    have hl := Finset.single_le_sum (f := fun w => 4-G.degree w)
      (fun w _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum' : (∑ w, (4 - G.degree w)) + (∑ w, G.degree w) = 4 * n := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ w : Fin n, (4 - G.degree w) + G.degree w = 4 :=
      fun w => Nat.sub_add_cancel (hc.2 w)
    simp [h, Nat.mul_comm]
  rw [hsum] at htotal
  omega

/-- Case of exactly one missing bond: the total valence deficit is two.
The deficient vertices form a clique, hence either one degree-two vertex
or two adjacent degree-three vertices. -/
def H1 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
  (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
  (∑ v, (4 - G.degree v)) = 2 →
  ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- Case of exactly two missing bonds: the total valence deficit is four.
The deficient clique has at most three vertices (in fact the degree
multisets are {1,3}, {2,2}, or {2,3,3}). -/
def H2 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
  (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
  (∑ v, (4 - G.degree v)) = 4 →
  ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 →
    type_of% @OMA.S_chemical_graph_minimum_wiener_index_four_regular.main := by
  intro h1 h2 n hn G hc hmin x
  by_contra hne
  have hlt : G.degree x < 4 := by
    have h := hc.2 x
    omega
  have hcl : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v :=
    fun u v hu hv huv => deficient_clique G hc hmin u v hu hv huv
  let S := (Finset.univ.filter fun v : Fin n => G.degree v < 4)
  have hmem : ∀ v, v ∈ S ↔ G.degree v < 4 := by intro v; simp [S]
  have hs : S.Nonempty := ⟨x,(hmem x).mpr hlt⟩
  have hcl' : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v :=
    fun u hu v hv huv => hcl u v ((hmem u).mp hu) ((hmem v).mp hv) huv
  rcases deficit_two_or_four hn G hc S hs hmem hcl' with h|h
  · obtain ⟨H,hH,hW⟩ := h1 n hn G hc hcl h
    exact (not_lt_of_ge (hmin H hH)) hW
  · obtain ⟨H,hH,hW⟩ := h2 n hn G hc hcl h
    exact (not_lt_of_ge (hmin H hH)) hW

end
end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1
