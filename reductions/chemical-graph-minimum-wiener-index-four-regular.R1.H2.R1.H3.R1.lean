import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1

/-!
Reduction of `chemical-graph-minimum-wiener-index-four-regular.R1.H2.R1.H3`
by exact classification of the deficit-four deficient clique.

For a connected graph on `n ≥ 5` vertices with maximum degree at most `4`,
a deficient clique `S` of total deficit `∑ v, (4 - G.degree v) = 4` has size
`2` or `3` (size `1` forces an isolated vertex, size `4` forces a disconnected
`K₄` component). The degree multisets on `S` are therefore exactly:
* `H1`: `{1, 3}` (two adjacent vertices of degrees `1` and `3`);
* `H2`: `{2, 2}` (two adjacent vertices of degree `2`);
* `H3`: `{2, 3, 3}` (a triangle of vertices with degrees `2, 3, 3`).
-/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1_H3_R1

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
open Classical

private lemma deg_pos_of_connected {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (u : Fin n) : 1 ≤ G.degree u := by
  have hne : ∃ v : Fin n, v ≠ u := by
    by_cases h : u.val = 0
    · exact ⟨⟨1, by omega⟩, fun heq => by
        have hv : (1 : ℕ) = u.val := congrArg Fin.val heq
        omega⟩
    · exact ⟨⟨0, by omega⟩, fun heq => by
        have hv : (0 : ℕ) = u.val := congrArg Fin.val heq
        omega⟩
  obtain ⟨v, hvu⟩ := hne
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact absurd rfl hvu
  | cons hadj _ =>
    have hmem : _ ∈ G.neighborFinset u := (G.mem_neighborFinset u _).mpr hadj
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, hmem⟩

private lemma not_closed_proper {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (S : Finset (Fin n)) (hne : S.Nonempty) (hprop : S.card < n) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha⟩ := hne
  have hnex : ∃ b : Fin n, b ∉ S := by
    by_contra hall
    push Not at hall
    have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hprop
    omega
  obtain ⟨b, hb⟩ := hnex
  obtain ⟨p⟩ := hconn.preconnected a b
  have hwalk : ∀ {x y : Fin n} (w : G.Walk x y), x ∈ S → y ∈ S := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons x z y hadj rest ih =>
      intro hx
      have hz : z ∈ S := by
        by_contra hnz
        exact hno x hx z hnz hadj
      exact ih hz
  exact hb (hwalk p ha)

private lemma deficit_four_cases {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (hcl : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    (hdef : (∑ v, (4 - G.degree v)) = 4) :
    (∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 3 ∧
      ∀ x : Fin n, x ≠ u → x ≠ v → G.degree x = 4) ∨
    (∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 ∧
      ∀ x : Fin n, x ≠ u → x ≠ v → G.degree x = 4) ∨
    (∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      G.degree u = 2 ∧ G.degree v = 3 ∧ G.degree w = 3 ∧
      ∀ x : Fin n, x ≠ u → x ≠ v → x ≠ w → G.degree x = 4) := by
  let S : Finset (Fin n) := Finset.univ.filter fun v => G.degree v < 4
  have hmem : ∀ v, v ∈ S ↔ G.degree v < 4 := fun v => by simp [S]
  have hsumS : ∑ v ∈ S, (4 - G.degree v) = 4 := by
    calc ∑ v ∈ S, (4 - G.degree v)
        = ∑ v : Fin n, (4 - G.degree v) := by
          refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => ?_
          have hle := hc.2 v
          have hge : ¬ G.degree v < 4 := fun h => hv ((hmem v).mpr h)
          omega
      _ = 4 := hdef
  have hpos : ∀ v ∈ S, 1 ≤ 4 - G.degree v := fun v hv => by
    have := (hmem v).mp hv; omega
  have hcard_le : S.card ≤ 4 := by
    calc S.card = ∑ _ ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ S, (4 - G.degree v) := Finset.sum_le_sum hpos
      _ = 4 := hsumS
  have hcard_ne0 : S.card ≠ 0 := by
    intro h0
    have hE : S = ∅ := Finset.card_eq_zero.mp h0
    rw [hE] at hsumS
    simp at hsumS
  have hcard_ne1 : S.card ≠ 1 := by
    intro h1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    rw [hu, Finset.sum_singleton] at hsumS
    have hdp := deg_pos_of_connected (by omega) G hc.1 u
    omega
  have hdeg_cl : ∀ x ∈ S, S.card - 1 ≤ G.degree x := by
    intro x hx
    have hsub : S.erase x ⊆ G.neighborFinset x := fun y hy =>
      (G.mem_neighborFinset x y).mpr (hcl x y ((hmem x).mp hx)
        ((hmem y).mp (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm)
    have h := Finset.card_le_card hsub
    simpa [Finset.card_erase_of_mem hx, SimpleGraph.card_neighborFinset_eq_degree] using h
  have hcard_ne4 : S.card ≠ 4 := by
    intro h4
    have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu, v, hv, hadj⟩ := not_closed_proper G hc.1 S hneS (by omega)
    have hsub : insert v (S.erase u) ⊆ G.neighborFinset u := by
      intro y hy
      rcases Finset.mem_insert.mp hy with hy_eq | hy'
      · rw [hy_eq]; exact (G.mem_neighborFinset u v).mpr hadj
      · exact (G.mem_neighborFinset u y).mpr (hcl u y ((hmem u).mp hu)
          ((hmem y).mp (Finset.mem_of_mem_erase hy')) (Finset.ne_of_mem_erase hy').symm)
    have hvnot : v ∉ S.erase u := fun h => hv (Finset.mem_of_mem_erase h)
    have hdu : 4 ≤ G.degree u := by
      have h := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvnot, Finset.card_erase_of_mem hu,
        SimpleGraph.card_neighborFinset_eq_degree] at h
      omega
    have := (hmem u).mp hu
    omega
  have h23 : S.card = 2 ∨ S.card = 3 := by omega
  rcases h23 with h2 | h3
  · obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp h2
    rw [hS, Finset.sum_pair huv] at hsumS
    have huS : u ∈ S := by rw [hS]; simp
    have hvS : v ∈ S := by rw [hS]; simp
    have hult : G.degree u < 4 := (hmem u).mp huS
    have hvlt : G.degree v < 4 := (hmem v).mp hvS
    have hdu : 1 ≤ G.degree u := deg_pos_of_connected (by omega) G hc.1 u
    have hdv : 1 ≤ G.degree v := deg_pos_of_connected (by omega) G hc.1 v
    have hother : ∀ x : Fin n, x ≠ u → x ≠ v → G.degree x = 4 := fun x hxu hxv => by
      have hnx : x ∉ S := by rw [hS]; simp [hxu, hxv]
      have hge : ¬ G.degree x < 4 := fun h => hnx ((hmem x).mpr h)
      have hle := hc.2 x
      omega
    have hsplit : (G.degree u = 1 ∧ G.degree v = 3) ∨
        (G.degree u = 3 ∧ G.degree v = 1) ∨
        (G.degree u = 2 ∧ G.degree v = 2) := by omega
    rcases hsplit with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact .inl ⟨u, v, huv, hcl u v hult hvlt huv, ha, hb, hother⟩
    · exact .inl ⟨v, u, huv.symm, hcl v u hvlt hult huv.symm, hb, ha,
        fun x hxv hxu => hother x hxu hxv⟩
    · exact .inr (.inl ⟨u, v, huv, hcl u v hult hvlt huv, ha, hb, hother⟩)
  · right; right
    obtain ⟨u, v, w, huv, huw, hvw, hS⟩ := Finset.card_eq_three.mp h3
    rw [hS, Finset.sum_insert (by simp [huv, huw]), Finset.sum_pair hvw] at hsumS
    have huS : u ∈ S := by rw [hS]; simp
    have hvS : v ∈ S := by rw [hS]; simp
    have hwS : w ∈ S := by rw [hS]; simp
    have hult : G.degree u < 4 := (hmem u).mp huS
    have hvlt : G.degree v < 4 := (hmem v).mp hvS
    have hwlt : G.degree w < 4 := (hmem w).mp hwS
    have hdu : 2 ≤ G.degree u := by have := hdeg_cl u huS; omega
    have hdv : 2 ≤ G.degree v := by have := hdeg_cl v hvS; omega
    have hdw : 2 ≤ G.degree w := by have := hdeg_cl w hwS; omega
    have hother : ∀ x : Fin n, x ≠ u → x ≠ v → x ≠ w → G.degree x = 4 := fun x h1 h2 h3 => by
      have hnx : x ∉ S := by rw [hS]; simp [h1, h2, h3]
      have hge : ¬ G.degree x < 4 := fun h => hnx ((hmem x).mpr h)
      have hle := hc.2 x
      omega
    have hsplit : (G.degree u = 2 ∧ G.degree v = 3 ∧ G.degree w = 3) ∨
        (G.degree v = 2 ∧ G.degree u = 3 ∧ G.degree w = 3) ∨
        (G.degree w = 2 ∧ G.degree u = 3 ∧ G.degree v = 3) := by omega
    rcases hsplit with ⟨ha, hb, hc'⟩ | ⟨ha, hb, hc'⟩ | ⟨ha, hb, hc'⟩
    · exact ⟨u, v, w, huv, huw, hvw, hcl u v hult hvlt huv, hcl u w hult hwlt huw,
        hcl v w hvlt hwlt hvw, ha, hb, hc', hother⟩
    · exact ⟨v, u, w, huv.symm, hvw, huw, hcl v u hvlt hult huv.symm, hcl v w hvlt hwlt hvw,
        hcl u w hult hwlt huw, ha, hb, hc', fun x h1 h2 h3 => hother x h2 h1 h3⟩
    · exact ⟨w, u, v, huw.symm, hvw.symm, huv, hcl w u hwlt hult huw.symm, hcl w v hwlt hvlt hvw.symm,
        hcl u v hult hvlt huv, ha, hb, hc', fun x h1 h2 h3 => hother x h2 h3 h1⟩

/-- Deficit four with degree multiset `{1, 3}` (two adjacent vertices of degrees `1` and `3`). -/
def H1 : Prop := ∀ n : ℕ, 52 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 3 ∧
      ∀ x : Fin n, x ≠ u → x ≠ v → G.degree x = 4) →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else if n ≤ 50 then (n * (3*n - 23) / 2) + (2*n - 31)
      else if n ≤ 55 then (n * (3*n - 23) / 2) + (4*n - 118)
      else (n * (3*n - 23) / 2) + (3*n - 69)) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- Deficit four with degree multiset `{2, 2}` (two adjacent vertices of degree `2`). -/
def H2 : Prop := ∀ n : ℕ, 52 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 ∧
      ∀ x : Fin n, x ≠ u → x ≠ v → G.degree x = 4) →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else if n ≤ 50 then (n * (3*n - 23) / 2) + (2*n - 31)
      else if n ≤ 55 then (n * (3*n - 23) / 2) + (4*n - 118)
      else (n * (3*n - 23) / 2) + (3*n - 69)) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- Deficit four with degree multiset `{2, 3, 3}` (a triangle of vertices with degrees `2, 3, 3`). -/
def H3 : Prop := ∀ n : ℕ, 52 < n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      G.degree u = 2 ∧ G.degree v = 3 ∧ G.degree w = 3 ∧
      ∀ x : Fin n, x ≠ u → x ≠ v → x ≠ w → G.degree x = 4) →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else if n ≤ 50 then (n * (3*n - 23) / 2) + (2*n - 31)
      else if n ≤ 55 then (n * (3*n - 23) / 2) + (4*n - 118)
      else (n * (3*n - 23) / 2) + (3*n - 69)) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 → H3 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1.H3 := by
  intro h1 h2 h3 n hn G hc clique deficit bound
  rcases deficit_four_cases (by omega) G hc clique deficit with c13 | c22 | c233
  · exact h1 n hn G hc c13 bound
  · exact h2 n hn G hc c22 bound
  · exact h3 n hn G hc c233 bound

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1_H3_R1
