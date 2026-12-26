import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3

namespace OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R1
open SimpleGraph
open scoped Classical

/-- The small cubic base case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    Nonempty (Fin n) → (∀ v, K.degree v = 3) → n < 6 →
    ∃ (v : Fin n) (w : K.Walk v v), w.IsCycle ∧ w.length = 4

/-- A locally maximal cut leaves at most one uncut edge at each vertex. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    (∀ v, K.degree v = 3) →
    ∃ c : Fin n → Bool, ∀ u v w, K.Adj u v → K.Adj u w →
      c u = c v → c u = c w → v = w

/-- Search in a bipartite spanning graph of minimum degree two completed
by a matching on at least eight vertices. Every large even shore enclosed
by at most three vertices contains a matching edge in its interior. -/
def H3 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    (∀ v, K.degree v = 3) → ∀ c : Fin n → Bool,
    (∀ u v w, K.Adj u v → K.Adj u w → c u = c v → c u = c w → v = w) →
    8 ≤ (Finset.univ.filter (fun u => ∃ v, K.Adj u v ∧ c u = c v)).card →
    (∀ S D : Finset (Fin n), Disjoint S D → 6 ≤ S.card + D.card →
      Even (S.card + D.card) → D.card ≤ 3 →
      (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S ∪ D) →
      ∃ u ∈ S, ∃ v ∈ S, K.Adj u v ∧ c u = c v) →
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1_H1_R3.H2 := by
  intro small cut search n K inst ne cubic shore
  by_cases hn : n < 6
  · obtain ⟨v, w, hw, hl⟩ := small n K ne cubic hn
    exact ⟨2, v, w, le_rfl, hw, hl⟩
  obtain ⟨c, stable⟩ := cut n K cubic
  have interior : ∀ S D : Finset (Fin n), Disjoint S D → 6 ≤ S.card + D.card →
      Even (S.card + D.card) → D.card ≤ 3 →
      (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S ∪ D) →
      ∃ u ∈ S, ∃ v ∈ S, K.Adj u v ∧ c u = c v := by
    intro S D hd hs he hD closed
    by_contra! bad
    let A := S.filter (fun u => c u = true)
    let B := S.filter (fun u => c u = false)
    have ab : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u ha hb
      exact (show true ≠ false by decide) ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    have eq : A ∪ B = S := by
      ext u
      cases h : c u <;> simp [A, B, h]
    have size : A.card + B.card = S.card := by
      rw [← Finset.card_union_of_disjoint ab, eq]
    have bound := shore A B D ab (hd.mono_left (Finset.filter_subset _ _))
      (hd.mono_left (Finset.filter_subset _ _)) (by rwa [size]) (by rwa [size])
    apply (show ¬ 4 ≤ D.card by omega)
    apply bound
    · simp only [A, Finset.mem_filter]
      rintro u ⟨hu, cu⟩ v ⟨hv, cv⟩ adj
      exact bad u hu v hv adj (cu.trans cv.symm)
    · simp only [B, Finset.mem_filter]
      rintro u ⟨hu, cu⟩ v ⟨hv, cv⟩ adj
      exact bad u hu v hv adj (cu.trans cv.symm)
    · simp only [A, B, Finset.mem_filter, Finset.mem_union]
      rintro u ⟨hu, cu⟩ v adj
      rcases Finset.mem_union.mp (closed u hu v adj) with hv | hv
      · exact Or.inl ⟨hv, by have := bad u hu v hv adj; cases h : c v <;> grind⟩
      · exact Or.inr hv
    · simp only [A, B, Finset.mem_filter, Finset.mem_union]
      rintro u ⟨hu, cu⟩ v adj
      rcases Finset.mem_union.mp (closed u hu v adj) with hv | hv
      · exact Or.inl ⟨hv, by have := bad u hu v hv adj; cases h : c v <;> grind⟩
      · exact Or.inr hv
  have evenN : Even n := by
    simpa [cubic, show Odd (3 : ℕ) from ⟨1, rfl⟩] using K.even_card_odd_degree_vertices
  have cover (D : Finset (Fin n))
      (hit : ∀ u v, K.Adj u v → c u = c v → u ∈ D ∨ v ∈ D) : 4 ≤ D.card := by
    by_contra! low
    have sz : (Dᶜ).card + D.card = n := by simp
    obtain ⟨u, hu, v, hv, adj, same⟩ := interior Dᶜ D (Finset.disjoint_left.mpr (fun _ h => Finset.mem_compl.mp h))
      (by omega) (by rwa [sz]) (by omega) (by
        intro u hu v adj
        apply Finset.mem_union.mpr
        exact or_iff_not_imp_right.mpr (fun h => Finset.mem_compl.mpr h))
    exact (hit u v adj same).elim (Finset.mem_compl.mp hu) (Finset.mem_compl.mp hv)
  let L := Finset.univ.filter (fun u => ∃ v, K.Adj u v ∧ c u = c v ∧ u < v)
  let R := Finset.univ.filter (fun u => ∃ v, K.Adj u v ∧ c u = c v ∧ v < u)
  have left : 4 ≤ L.card := by
    apply cover
    intro u v adj same
    rcases lt_or_gt_of_ne adj.ne with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, adj, same, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, adj.symm, same.symm, h⟩)
  have right : 4 ≤ R.card := by
    apply cover
    intro u v adj same
    rcases lt_or_gt_of_ne adj.ne with h | h
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, adj.symm, same.symm, h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, adj, same, h⟩)
  have dis : Disjoint L R := by
    simp only [Finset.disjoint_left, L, R, Finset.mem_filter]
    rintro u ⟨_, v, a, b, h⟩ ⟨_, w, d, e, g⟩
    exact (ne_of_lt (g.trans h)) (stable u w v d a e b)
  apply search n K cubic c stable _ interior
  apply le_trans (b := (L ∪ R).card)
  · rw [Finset.card_union_of_disjoint dis]
    omega
  · apply Finset.card_le_card
    intro u hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hu with h | h <;>
      obtain ⟨_, v, a, b, _⟩ := Finset.mem_filter.mp h <;> exact ⟨v, a, b⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R1
