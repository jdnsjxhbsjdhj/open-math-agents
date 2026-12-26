import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1

-- Credit: @lfzax
/-
The upper bound on the number of isomorphism classes splits by minimum
degree. The proof excludes degrees below four using an elementary proof of
R(3,6) ≤ 18 and excludes degrees above six by the independent neighbourhood
bound. The three covering families have sizes 3, 178 and 10. Their entries
need neither be distinct nor satisfy the Ramsey conditions themselves.
The proof of the smaller Ramsey bound follows the mathematical argument
in Mayank Kejriwal, Small Ramsey numbers in Lean, §4.2 (arXiv:2612.04412),
a variant of D. Cariolaro's method. The family sizes were obtained by
enumeration and compared with McKay's 22-vertex catalogue at
https://users.cecs.anu.edu.au/~bdm/data/ramsey.html.
-/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∃ A : Fin 3 → SimpleGraph (Fin 16 ⊕ Fin 6),
    ∀ (G : SimpleGraph (Fin 16 ⊕ Fin 6)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
      ∀ v, G.degree v = 4 → (∀ w, G.degree v ≤ G.degree w) →
      ∃ i, Nonempty (A i ≃g G)

def H2 : Prop :=
  ∃ A : Fin 178 → SimpleGraph (Fin 16 ⊕ Fin 6),
    ∀ (G : SimpleGraph (Fin 16 ⊕ Fin 6)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
      ∀ v, G.degree v = 5 → (∀ w, G.degree v ≤ G.degree w) →
      ∃ i, Nonempty (A i ≃g G)

def H3 : Prop :=
  ∃ A : Fin 10 → SimpleGraph (Fin 16 ⊕ Fin 6),
    ∀ (G : SimpleGraph (Fin 16 ⊕ Fin 6)) [DecidableRel G.Adj],
      G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
      G.IsRegularOfDegree 6 →
      ∃ i, Nonempty (A i ≃g G)

section

/- Elementary upper bounds R(3,3) ≤ 6, R(3,4) ≤ 9 and R(3,5) ≤ 14. -/

namespace RamseySmall

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {k : ℕ}

-- An independent k-set among the non-neighbours extends by the deleted vertex.
theorem peel (G : SimpleGraph V) (h3 : G.CliqueFree 3)
    (hk : Gᶜ.CliqueFree (k + 1)) (v : V) :
    (G.induce (Gᶜ.neighborSet v)).CliqueFree 3 ∧
    (G.induce (Gᶜ.neighborSet v))ᶜ.CliqueFree k := by
  have eq : (G.induce (Gᶜ.neighborSet v))ᶜ = Gᶜ.induce (Gᶜ.neighborSet v) := by
    ext x y
    change (x ≠ y ∧ ¬G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬G.Adj x.val y.val)
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
  rw [eq, cliqueFree_induce_iff, cliqueFree_induce_iff]
  refine ⟨h3.cliqueFreeOn, ?_⟩
  intro t ht hc
  exact hk (insert v t) (hc.insert (fun _ hb => ht hb))

variable [Fintype V]

-- In a triangle-free graph every open neighbourhood is independent.
theorem degree_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) (v : V) : G.degree v < k := by
  have independent : Gᶜ.IsClique (G.neighborFinset v) := by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree h3 v
  exact lt_of_not_ge fun h => hk.mono h (G.neighborFinset v) ⟨independent, rfl⟩

theorem r33_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) :
    Fintype.card V ≤ 5 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have lo := degree_lt G h3 hc v
  have hi := degree_lt Gᶜ hc (by simpa using h3 : Gᶜᶜ.CliqueFree 3) v
  rw [G.degree_compl] at hi
  omega

theorem r34_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) :
    Fintype.card V ≤ 8 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  -- Equality would force a cubic graph on nine vertices.
  have forced (w : V) : G.degree w = 3 ∧ Fintype.card V = 9 := by
    have up := degree_lt G h3 hc w
    obtain ⟨ht, hi⟩ := peel G h3 hc w
    have rem := r33_card _ ht hi
    rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
    omega
  have deg (w : V) : G.degree w = 3 := (forced w).1
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp only [deg, sum_const, card_univ, nsmul_eq_mul, (forced v).2] at handshake
  omega

theorem r35_card (G : SimpleGraph V) (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) :
    Fintype.card V ≤ 13 := by
  by_contra! many
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have up := degree_lt G h3 hc v
  obtain ⟨ht, hi⟩ := peel G h3 hc v
  have rem := r34_card _ ht hi
  rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl] at rem
  omega

theorem r35_of_card (G : SimpleGraph V) (card : 14 ≤ Fintype.card V)
    (h3 : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : False :=
  (Nat.not_lt_of_ge (r35_card G h3 hc)) card

theorem r35 : ∀ G : SimpleGraph (Fin 14), G.CliqueFree 3 → Gᶜ.CliqueFree 5 → False :=
  fun G => r35_of_card G (by simp)

end RamseySmall

/- Constraints on a hypothetical (3,6)-graph of order 18.
    Mathematical reference: Mayank Kejriwal, Small Ramsey numbers in Lean,
    §4.2, steps 1–3, https://arxiv.org/abs/2612.04412. -/

namespace RamseySix
open SimpleGraph Finset
open scoped Classical

private theorem no_triangle (G : SimpleGraph (Fin 18)) (tri : G.CliqueFree 3)
    {u x y : Fin 18} (ux : G.Adj u x) (uy : G.Adj u y) :
    ¬ G.Adj x y :=
  fun xy => tri {u, x, y} (is3Clique_triple_iff.mpr ⟨ux, uy, xy⟩)

private theorem adjacent_disjoint (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) {x y : Fin 18} (xy : G.Adj x y) :
    Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  exact no_triangle G tri xy ((G.mem_neighborFinset x z).mp hx)
    ((G.mem_neighborFinset y z).mp hy)


theorem degree_bounds (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) (v : Fin 18) : 4 ≤ G.degree v ∧ G.degree v ≤ 5 := by
  have up := RamseySmall.degree_lt G tri small v
  obtain ⟨ht, hi⟩ := RamseySmall.peel G tri small v
  have rem := RamseySmall.r35_card _ ht hi
  rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at rem
  omega

-- The vertices outside both closed neighbourhoods cannot contain an independent
-- four-set. Its union with the two centres would be an independent six-set.
theorem union_ge (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) {x y : Fin 18} (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    8 ≤ (G.neighborFinset x ∪ G.neighborFinset y).card := by
  let D := (({x, y} : Finset (Fin 18)) ∪ (G.neighborFinset x ∪ G.neighborFinset y))ᶜ
  let H := G.induce (D : Set (Fin 18))
  have ht : H.CliqueFree 3 := by
    unfold H
    rw [cliqueFree_induce_iff]
    exact tri.cliqueFreeOn
  have hi : Hᶜ.CliqueFree 4 := by
    have eq : Hᶜ = Gᶜ.induce (D : Set (Fin 18)) := by
      ext a b
      change (a ≠ b ∧ ¬G.Adj a.val b.val) ↔ (a.val ≠ b.val ∧ ¬G.Adj a.val b.val)
      exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩,
        fun h => ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩⟩
    rw [eq, cliqueFree_induce_iff]
    intro S hS ind
    have outside (z : Fin 18) (hz : z ∈ S) : Gᶜ.Adj x z ∧ Gᶜ.Adj y z := by
      have hz' : z ∈ D := hS hz
      simp only [D, mem_compl, mem_union, mem_insert, mem_singleton,
        mem_neighborFinset, not_or] at hz'
      exact ⟨⟨Ne.symm hz'.1.1, hz'.2.1⟩, ⟨Ne.symm hz'.1.2, hz'.2.2⟩⟩
    have first := ind.insert (a := y) (fun z hz => (outside z hz).2)
    apply small (insert x (insert y S))
    apply first.insert
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact ⟨hne, hxy⟩
    · exact (outside z h).1
  have bound : D.card ≤ 8 := by
    rw [← Fintype.card_coe D]
    exact RamseySmall.r34_card H ht hi
  unfold D at bound
  rw [Finset.card_compl, Fintype.card_fin] at bound
  have cap := Finset.card_union_le ({x, y} : Finset (Fin 18))
    (G.neighborFinset x ∪ G.neighborFinset y)
  rw [show ({x, y} : Finset (Fin 18)).card = 2 by simp [hne]] at cap
  omega

private theorem overlap_bound (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) {x y : Fin 18} (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card + 8 ≤ G.degree x + G.degree y := by
  have bound := union_ge G tri small hne hxy
  have eq := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at eq
  omega

theorem common_le (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) {x y : Fin 18} (hne : x ≠ y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2 := by
  by_cases hxy : G.Adj x y
  · rw [Finset.disjoint_iff_inter_eq_empty.mp (adjacent_disjoint G tri hxy)]
    simp
  have bound := overlap_bound G tri small hne hxy
  have left := (degree_bounds G tri small x).2
  have right := (degree_bounds G tri small y).2
  omega

-- If v had degree four, the two open neighbourhoods of any incident edge,
-- after removing the endpoints, would be disjoint and have no cross edge.
theorem regular (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) : G.IsRegularOfDegree 5 := by
  intro v
  obtain ⟨lo, up⟩ := degree_bounds G tri small v
  by_contra bad
  have four : G.degree v = 4 := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset v).card by rw [card_neighborFinset_eq_degree]; omega)
  have vu := (G.mem_neighborFinset v u).mp hu
  have hv := (G.mem_neighborFinset u v).mpr vu.symm
  let P := (G.neighborFinset v).erase u
  let Q := (G.neighborFinset u).erase v
  have cross (x : Fin 18) (hx : x ∈ P) (y : Fin 18) (hy : y ∈ Q) : ¬ G.Adj x y := by
    intro xy
    obtain ⟨xu, xv⟩ := Finset.mem_erase.mp hx
    obtain ⟨yv, yu⟩ := Finset.mem_erase.mp hy
    have uy := (G.mem_neighborFinset u y).mp yu
    have nonedge := no_triangle G tri vu.symm uy
    have bound := overlap_bound G tri small yv.symm nonedge
    have both : ({x, u} : Finset (Fin 18)) ⊆ G.neighborFinset v ∩ G.neighborFinset y := by
      apply insert_subset (mem_inter.mpr ⟨xv, (G.mem_neighborFinset y x).mpr xy.symm⟩)
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hu, (G.mem_neighborFinset y u).mpr uy.symm⟩)
    have lower := Finset.card_le_card both
    rw [show ({x, u} : Finset (Fin 18)).card = 2 by simp [xu]] at lower
    have upper := (degree_bounds G tri small y).2
    omega
  have ind : Gᶜ.IsClique (P ∪ Q : Finset (Fin 18)) := by
    intro x hx y hy hne
    refine ⟨hne, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact no_triangle G tri ((G.mem_neighborFinset v x).mp (mem_erase.mp hx).2)
        ((G.mem_neighborFinset v y).mp (mem_erase.mp hy).2)
    · exact cross x hx y hy
    · exact fun xy => cross y hy x hx xy.symm
    · exact no_triangle G tri ((G.mem_neighborFinset u x).mp (mem_erase.mp hx).2)
        ((G.mem_neighborFinset u y).mp (mem_erase.mp hy).2)
  have apart : Disjoint P Q := Finset.disjoint_of_subset_left (erase_subset _ _)
    (Finset.disjoint_of_subset_right (erase_subset _ _) (adjacent_disjoint G tri vu))
  have size : 6 ≤ (P ∪ Q).card := by
    rw [card_union_of_disjoint apart]
    unfold P Q
    rw [card_erase_of_mem hu, card_erase_of_mem hv, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree]
    have minU := (degree_bounds G tri small u).1
    omega
  exact small.mono size (P ∪ Q) ⟨ind, rfl⟩

theorem common_pos (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) {x y : Fin 18} (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  by_contra! h
  have apart : Disjoint (G.neighborFinset x) (G.neighborFinset y) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have ind : Gᶜ.IsNClique 5 (G.neighborFinset x) := by
    refine ⟨?_, regular G tri small x⟩
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree tri x
  apply small (insert y (G.neighborFinset x))
  apply ind.insert
  intro z hz
  refine ⟨?_, fun yz => Finset.disjoint_left.mp apart hz ((G.mem_neighborFinset y z).mpr yz)⟩
  intro e
  have miss : Gᶜ.Adj x y := ⟨hne, hxy⟩
  exact miss.2 (e.symm ▸ (G.mem_neighborFinset x z).mp hz)

end RamseySix

/- Finite incidence argument for Step 4 on p. 6 of Kejriwal, arXiv:2612.04412. -/

namespace RamseySix
open Finset

theorem owners (P Q : Finset (Fin 18)) (B L : Fin 18 → Finset (Fin 18))
    (hp : P.card = 5) (hq : Q.card = 12)
    (hb : ∀ u ∈ P, B u ⊆ Q ∧ (B u).card = 4)
    (hl : ∀ x ∈ Q, L x ⊆ P ∧ (L x).card ≤ 2)
    (adj : ∀ u ∈ P, ∀ x ∈ Q, x ∈ B u ↔ u ∈ L x)
    (hne : ∀ x ∈ Q, (L x).Nonempty)
    (hall : ∀ u ∈ P, ∀ T ⊆ P, ((B u).filter (fun x => L x ⊆ T)).card ≤ T.card) :
    ∃ u ∈ P, ∃ w ∈ P, u ≠ w ∧ Disjoint (B u) (B w) ∧
      (∃ a ∈ B u, L a = {u}) ∧ (∃ b ∈ B w, L b = {w}) := by
  classical
  let own (u : Fin 18) := ∃ a ∈ B u, L a = {u}
  let owners := P.filter own
  let privatePts := Q.filter fun x => (L x).card = 1
  -- Count the same incidences by points and by blocks.
  have total : ∑ x ∈ Q, (L x).card = 20 := by
    have left (x : Fin 18) (hx : x ∈ Q) : L x = P.filter (fun u => x ∈ B u) := by
      ext u
      rw [mem_filter]
      exact ⟨fun h => ⟨(hl x hx).1 h, (adj u ((hl x hx).1 h) x hx).mpr h⟩,
        fun h => (adj u h.1 x hx).mp h.2⟩
    have right (u : Fin 18) (hu : u ∈ P) : Q.filter (fun x => x ∈ B u) = B u := by
      ext x
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hb u hu).1 h, h⟩⟩
    calc
      _ = ∑ x ∈ Q, (P.filter fun u => x ∈ B u).card :=
        sum_congr rfl fun x hx => congrArg Finset.card (left x hx)
      _ = ∑ u ∈ P, (Q.filter fun x => x ∈ B u).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ = ∑ _u ∈ P, 4 := sum_congr rfl fun u hu => by rw [right u hu, (hb u hu).2]
      _ = 20 := by simp [hp]
  have four : 4 ≤ privatePts.card := by
    have bound : (∑ _x ∈ Q, 2) ≤
        ∑ x ∈ Q, ((L x).card + if (L x).card = 1 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      have pos := (hne x hx).card_pos
      split <;> omega
    rw [Finset.sum_add_distrib, total, ← Finset.card_filter, Finset.sum_const, hq] at bound
    change 24 ≤ 20 + privatePts.card at bound
    omega
  -- The singleton case of Hall gives at most one private point per owner.
  have many : 4 ≤ owners.card := by
    let single (u : Fin 18) := (B u).filter fun x => L x ⊆ {u}
    have sub : privatePts ⊆ owners.biUnion single := by
      intro x hx
      obtain ⟨hxQ, hcard⟩ := mem_filter.mp hx
      obtain ⟨u, hu⟩ := card_eq_one.mp hcard
      have hit : u ∈ L x := by simp [hu]
      have huP := (hl x hxQ).1 hit
      have hxB := (adj u huP x hxQ).mpr hit
      exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨huP, x, hxB, hu⟩,
        mem_filter.mpr ⟨hxB, by simp [hu]⟩⟩
    have cap : ∀ u ∈ owners, (single u).card ≤ 1 := by
      intro u hu
      have h := (mem_filter.mp hu).1
      simpa only [single, card_singleton] using hall u h {u} (singleton_subset_iff.mpr h)
    simpa only [Nat.mul_one] using
      (four.trans (card_le_card sub)).trans (card_biUnion_le_card_mul owners single 1 cap)
  obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) many)
  obtain ⟨huP, huOwn⟩ := mem_filter.mp hu
  obtain ⟨a, ha, haL⟩ := huOwn
  -- Each nonprivate point in this block can reach at most one other index.
  let others := (B u).erase a
  let reach := others.biUnion fun x => (L x).erase u
  have few : reach.card ≤ 3 := by
    have cap : ∀ x ∈ others, ((L x).erase u).card ≤ 1 := by
      intro x hx
      have hxB := (mem_erase.mp hx).2
      have hxQ := (hb u huP).1 hxB
      rw [card_erase_of_mem ((adj u huP x hxQ).mp hxB)]
      have := (hl x hxQ).2
      omega
    have count : others.card = 3 := by
      unfold others
      rw [card_erase_of_mem ha, (hb u huP).2]
    simpa only [reach, count, Nat.mul_one] using
      card_biUnion_le_card_mul others (fun x => (L x).erase u) 1 cap
  have less : reach.card < (P.erase u).card := by
    rw [card_erase_of_mem huP, hp]
    omega
  obtain ⟨w, hw, hfar⟩ := exists_mem_notMem_of_card_lt_card less
  obtain ⟨hwu, hwP⟩ := mem_erase.mp hw
  have apart : Disjoint (B u) (B w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hwx
    have hit := (adj w hwP x ((hb u huP).1 hx)).mp hwx
    have hxa : x ≠ a := by
      intro e
      rw [e, haL, mem_singleton] at hit
      exact hwu hit
    exact hfar (mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxa, hx⟩, mem_erase.mpr ⟨hwu, hit⟩⟩)
  refine ⟨u, huP, w, hwP, hwu.symm, apart, ⟨a, ha, haL⟩, ?_⟩
  -- If w has no private point, every other index owns one. The three
  -- remaining owners can each share at most one point with w by Hall.
  by_contra hn
  have eq : owners = P.erase w := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hvP, hvOwn⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hvOwn), hvP⟩
    · rw [card_erase_of_mem hwP, hp]
      exact many
  let I := (P.erase w).erase u
  have cap : ∀ v ∈ I, (B v ∩ B w).card ≤ 1 := by
    intro v hv
    have hvE := (mem_erase.mp hv).2
    obtain ⟨hvw, hvP⟩ := mem_erase.mp hvE
    have hvO : v ∈ owners := eq.symm ▸ hvE
    obtain ⟨b, hbv, hbl⟩ := (mem_filter.mp hvO).2
    have fresh : b ∉ B v ∩ B w := by
      intro h
      have hit := (adj w hwP b ((hb v hvP).1 hbv)).mp (mem_inter.mp h).2
      rw [hbl, mem_singleton] at hit
      exact hvw hit.symm
    have subset : insert b (B v ∩ B w) ⊆ (B v).filter (fun x => L x ⊆ {v, w}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_filter.mpr ⟨hbv, by simp [hbl]⟩
      obtain ⟨hxv, hxw⟩ := mem_inter.mp h
      have hxQ := (hb v hvP).1 hxv
      have pair : ({v, w} : Finset (Fin 18)) ⊆ L x := by
        exact insert_subset ((adj v hvP x hxQ).mp hxv)
          (singleton_subset_iff.mpr ((adj w hwP x hxQ).mp hxw))
      have he := eq_of_subset_of_card_le pair (by simpa [hvw] using (hl x hxQ).2)
      exact mem_filter.mpr ⟨hxv, he.symm.subset⟩
    have bound := (card_le_card subset).trans (hall v hvP {v, w} (insert_subset hvP (singleton_subset_iff.mpr hwP)))
    rw [card_insert_of_notMem fresh] at bound
    have size : ({v, w} : Finset (Fin 18)).card = 2 := by simp [hvw]
    rw [size] at bound
    omega
  have sub : B w ⊆ I.biUnion fun v => B v ∩ B w := by
    intro x hx
    have hxQ := (hb w hwP).1 hx
    have hnot : ¬ L x ⊆ {w} := by
      intro h
      exact hn ⟨x, hx, Finset.Subset.antisymm h
        (singleton_subset_iff.mpr ((adj w hwP x hxQ).mp hx))⟩
    obtain ⟨v, hv, hvw⟩ := Finset.not_subset.mp hnot
    have hvP := (hl x hxQ).1 hv
    have hxv := (adj v hvP x hxQ).mpr hv
    have hvu : v ≠ u := fun e => Finset.disjoint_left.mp apart (e ▸ hxv) hx
    exact mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hvu, mem_erase.mpr
      ⟨fun h => hvw (mem_singleton.mpr h), hvP⟩⟩, mem_inter.mpr ⟨hxv, hx⟩⟩
  have bound := (card_le_card sub).trans
    (card_biUnion_le_card_mul I (fun v => B v ∩ B w) 1 cap)
  have hI : I.card = 3 := by
    unfold I
    rw [card_erase_of_mem (mem_erase.mpr ⟨hwu.symm, huP⟩ : u ∈ P.erase w),
      card_erase_of_mem hwP, hp]
  rw [(hb w hwP).2, hI] at bound
  exact (by decide : ¬ (4 : ℕ) ≤ 3 * 1) bound

end RamseySix

namespace RamseySix
open Finset

/-- Each link has at most one element besides u. The two filters therefore cover S,
and the link of a places it in both. Their cardinal bounds leave no room for overlap. -/
theorem force (P S : Finset (Fin 18)) (L : Fin 18 → Finset (Fin 18)) (u w a : Fin 18)
    (hp : P.card = 5) (hs : S.card = 4) (hu : u ∈ P) (hw : w ∈ P) (ne : u ≠ w)
    (ha : a ∈ S) (pa : L a = {u})
    (links : ∀ x ∈ S, L x ⊆ P ∧ u ∈ L x ∧ w ∉ L x ∧ (L x).card ≤ 2)
    (hall : ∀ T ⊆ P, (S.filter (fun x => L x ⊆ T)).card ≤ T.card)
    (D : Finset (Fin 18)) (hd : D ⊆ P) (du : u ∉ D) (dw : w ∉ D)
    (contradiction : (S.filter (fun x => L x ⊆ insert u D)).card + 1 ≤ (insert u D).card) :
    False := by
  let A := S.filter fun x => L x ⊆ insert u D
  let B := S.filter fun x => L x ⊆ P \ insert w D
  have cover : S ⊆ A ∪ B := by
    intro x hx
    obtain ⟨sub, hux, hwx, size⟩ := links x hx
    by_cases h : Disjoint (L x) D
    · refine mem_union.mpr (.inr (mem_filter.mpr ⟨hx, ?_⟩))
      intro y hy
      refine mem_sdiff.mpr ⟨sub hy, ?_⟩
      intro hin
      rcases mem_insert.mp hin with rfl | hyD
      · exact hwx hy
      · exact disjoint_left.mp h hy hyD
    · obtain ⟨y, hy, hyD⟩ := not_disjoint_iff.mp h
      have uy : u ≠ y := fun e => du (e.symm ▸ hyD)
      have pair : ({u, y} : Finset (Fin 18)) ⊆ L x :=
        insert_subset_iff.mpr ⟨hux, singleton_subset_iff.mpr hy⟩
      have eq := eq_of_subset_of_card_le pair (by rw [card_pair_eq_two_iff.mpr uy]; exact size)
      refine mem_union.mpr (.inl (mem_filter.mpr ⟨hx, ?_⟩))
      rw [← eq]
      exact insert_subset_insert u (singleton_subset_iff.mpr hyD)
  have overlap : 0 < (A ∩ B).card := by
    refine card_pos.mpr ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨ha, ?_⟩, mem_filter.mpr ⟨ha, ?_⟩⟩⟩
    · rw [pa]
      exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · rw [pa]
      exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hu, by simp [ne, du]⟩)
  have bound : B.card ≤ (P \ insert w D).card := hall (P \ insert w D) sdiff_subset
  have cap := card_sdiff_add_card_eq_card (insert_subset_iff.mpr ⟨hw, hd⟩)
  rw [card_insert_of_notMem dw] at cap
  change A.card + 1 ≤ (insert u D).card at contradiction
  rw [card_insert_of_notMem du] at contradiction
  have union_bound := card_le_card cover
  have total := card_union_add_card_inter A B
  omega

theorem share (S' : Finset (Fin 18)) (L : Fin 18 → Finset (Fin 18)) (u a : Fin 18)
    (ha : a ∈ S') (pa : L a = {u})
    (one : (S'.filter (fun x => L x ⊆ ({u} : Finset (Fin 18)))).card ≤ 1)
    (D : Finset (Fin 18)) (x : Fin 18) (hx : x ∈ S') (hsub : L x ⊆ insert u D) :
    x = a ∨ ∃ z ∈ D, z ∈ L x := by
  by_cases h : Disjoint D (L x)
  · left
    refine card_le_one.mp one x (mem_filter.mpr ⟨hx, ?_⟩) a (mem_filter.mpr ⟨ha, ?_⟩)
    · intro y hy
      exact mem_singleton.mpr ((mem_insert.mp (hsub hy)).resolve_right
        (fun hyD => disjoint_left.mp h hyD hy))
    · simp [pa]
  · exact .inr (not_disjoint_iff.mp h)

end RamseySix

/- An elementary 18-point bound following M. Kejriwal, Small Ramsey numbers
in Lean (arXiv:2612.04412), §4.2, a variant of D. Cariolaro's argument. -/
namespace RamseySix
open SimpleGraph Finset
open scoped Classical

variable (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]

theorem linked_count (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6)
    (v : Fin 18) (I T : Finset (Fin 18)) (ti : T ⊆ G.neighborFinset v)
    (outside : I ⊆ Gᶜ.neighborFinset v) (ind : Gᶜ.IsClique I)
    (links : ∀ x ∈ I, G.neighborFinset x ∩ G.neighborFinset v ⊆ T) :
    I.card ≤ T.card := by
  let U := G.neighborFinset v \ T
  have hu : Gᶜ.IsClique (G.neighborFinset v) := by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree tri v
  have apart : Disjoint I U := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    exact ((Gᶜ.mem_neighborFinset v x).mp (outside hx)).2
      ((G.mem_neighborFinset v x).mp (mem_sdiff.mp h).1)
  have cross (x) (hx : x ∈ I) (y) (hy : y ∈ U) : ¬ G.Adj x y := fun edge =>
    (mem_sdiff.mp hy).2 (links x hx (mem_inter.mpr
      ⟨(G.mem_neighborFinset x y).mpr edge, (mem_sdiff.mp hy).1⟩))
  have both : Gᶜ.IsClique (I ∪ U : Finset (Fin 18)) := by
    intro x hx y hy ne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact ind hx hy ne
    · exact ⟨ne, cross x hx y hy⟩
    · exact ⟨ne, fun e => cross y hy x hx e.symm⟩
    · exact hu (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ne
  have bound : (I ∪ U).card < 6 := by
    by_contra! ge
    exact small.mono ge _ ⟨both, rfl⟩
  have size : U.card = 5 - T.card := by
    rw [show U = G.neighborFinset v \ T from rfl, card_sdiff_of_subset ti,
      card_neighborFinset_eq_degree, regular G tri small v]
  rw [card_union_of_disjoint apart] at bound
  omega

theorem r36 (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 6) : False := by
  let v : Fin 18 := 0
  let P := G.neighborFinset v
  let Q := Gᶜ.neighborFinset v
  let B := fun u => G.neighborFinset u ∩ Q
  let L := fun x => G.neighborFinset x ∩ P
  have reg := regular G tri small
  have hp : P.card = 5 := reg v
  have hq : Q.card = 12 := by
    change Gᶜ.degree v = 12
    rw [G.degree_compl, Fintype.card_fin, reg v]
  have bn (u x) : x ∈ B u ↔ G.Adj u x ∧ x ∈ Q := by simp [B]
  have ln (x u) : u ∈ L x ↔ G.Adj x u ∧ u ∈ P := by simp [L]
  have adj (u) (hu : u ∈ P) (x) (hx : x ∈ Q) : x ∈ B u ↔ u ∈ L x := by
    rw [bn, ln, G.adj_comm u x]
    simp [hu, hx]
  have noTriangle {u x y : Fin 18} (a : G.Adj u x) (b : G.Adj u y) : ¬ G.Adj x y :=
    fun c => tri _ (is3Clique_triple_iff.mpr ⟨a, b, c⟩)
  have hb (u) (hu : u ∈ P) : B u ⊆ Q ∧ (B u).card = 4 := by
    have vu := (G.mem_neighborFinset v u).mp hu
    have eq : B u = (G.neighborFinset u).erase v := by
      ext x
      rw [bn, mem_erase, G.mem_neighborFinset u x]
      constructor
      · rintro ⟨a,h⟩
        exact ⟨((Gᶜ.mem_neighborFinset v x).mp h).1.symm,a⟩
      · rintro ⟨ne,a⟩
        exact ⟨a, (Gᶜ.mem_neighborFinset v x).mpr ⟨ne.symm, noTriangle vu.symm a⟩⟩
    refine ⟨fun x h => ((bn u x).mp h).2, ?_⟩
    rw [eq, card_erase_of_mem ((G.mem_neighborFinset u v).mpr vu.symm),
      card_neighborFinset_eq_degree, reg u]
  have hl (x) (hx : x ∈ Q) : L x ⊆ P ∧ (L x).card ≤ 2 :=
    ⟨fun _ h => (mem_inter.mp h).2,
      common_le G tri small ((Gᶜ.mem_neighborFinset v x).mp hx).1.symm⟩
  have nonempty (x) (hx : x ∈ Q) : (L x).Nonempty := by
    by_contra hn
    have cnt := linked_count G tri small v {x} ∅ (empty_subset _)
      (singleton_subset_iff.mpr hx) (by simp) (by
        intro y hy z hz
        rw [mem_singleton] at hy
        subst y
        exact (hn ⟨z,hz⟩).elim)
    simp at cnt
  have hall (u) (hu : u ∈ P) (T : Finset (Fin 18)) (ht : T ⊆ P) :
      ((B u).filter fun x => L x ⊆ T).card ≤ T.card := by
    apply linked_count G tri small v _ T ht
    · exact (filter_subset _ _).trans (hb u hu).1
    · intro x hx y hy ne
      exact ⟨ne, noTriangle ((bn u x).mp (mem_filter.mp hx).1).1
        ((bn u y).mp (mem_filter.mp hy).1).1⟩
    · exact fun x hx => (mem_filter.mp hx).2
  obtain ⟨u,hu,w,hw,ne,dis,⟨a,ha,pa⟩,⟨b,hb',pb⟩⟩ :=
    owners P Q B L hp hq hb hl adj nonempty hall
  have all_adj (r s t : Fin 18) (hr : r ∈ P) (hs : s ∈ P) (rs : r ≠ s)
      (part : Disjoint (B r) (B s)) (ht : t ∈ B r) (pt : L t = {r})
      (d : Fin 18) (hd : d ∈ Q) (dr : d ∉ B r) (ds : d ∉ B s) : G.Adj t d := by
    by_contra no
    have lnk (x) (hx : x ∈ B r) :
        L x ⊆ P ∧ r ∈ L x ∧ s ∉ L x ∧ (L x).card ≤ 2 := by
      have hq' := (hb r hr).1 hx
      exact ⟨(hl x hq').1, (adj r hr x hq').mp hx,
        fun h => Finset.disjoint_left.mp part hx ((adj s hs x hq').mpr h), (hl x hq').2⟩
    let T := insert r (L d)
    let C := (B r).filter fun x => L x ⊆ T
    have dn : d ∉ C := fun h => dr (mem_filter.mp h).1
    have one : ((B r).filter fun x => L x ⊆ ({r} : Finset (Fin 18))).card ≤ 1 := by
      simpa using hall r hr {r} (singleton_subset_iff.mpr hr)
    have avoid (x) (hx : x ∈ C) : ¬ G.Adj x d := by
      obtain ⟨hx, sub⟩ := mem_filter.mp hx
      rcases share (B r) L r t ht pt one (L d) x hx sub with eq | ⟨z,hz,hit⟩
      · exact eq.symm ▸ no
      · exact noTriangle ((ln x z).mp hit).1.symm ((ln d z).mp hz).1.symm
    have ct : (insert d C).card ≤ T.card := by
      refine linked_count G tri small v _ _ (insert_subset hr (hl d hd).1)
        (insert_subset hd ((filter_subset _ _).trans (hb r hr).1)) ?_ ?_
      · intro x hx y hy diff
        rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
        · exact (diff rfl).elim
        · exact ⟨diff, fun e => avoid y hy e.symm⟩
        · exact ⟨diff, avoid x hx⟩
        · exact ⟨diff, noTriangle ((bn r x).mp (mem_filter.mp hx).1).1
            ((bn r y).mp (mem_filter.mp hy).1).1⟩
      · intro x hx
        rcases mem_insert.mp hx with eq | h
        · subst x
          exact subset_insert _ _
        · exact (mem_filter.mp h).2
    rw [card_insert_of_notMem dn] at ct
    exact force P (B r) L r s t hp (hb r hr).2 hr hs rs ht pt lnk (hall r hr)
      (L d) (hl d hd).1 (mt (adj r hr d hd).mpr dr) (mt (adj s hs d hd).mpr ds) ct
  let D := Q \ (B u ∪ B w)
  have size : D.card = 4 := by
    unfold D
    rw [card_sdiff_of_subset (union_subset (hb u hu).1 (hb w hw).1), hq,
      card_union_of_disjoint dis, (hb u hu).2, (hb w hw).2]
  have sub : D ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    intro d hd
    obtain ⟨q,notin⟩ := mem_sdiff.mp hd
    have dr : d ∉ B u := fun h => notin (mem_union_left _ h)
    have ds : d ∉ B w := fun h => notin (mem_union_right _ h)
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (all_adj u w a hu hw ne dis ha pa d q dr ds), (G.mem_neighborFinset _ _).mpr
      (all_adj w u b hw hu ne.symm dis.symm hb' pb d q ds dr)⟩
  have diff : a ≠ b := fun eq => Finset.disjoint_left.mp dis ha (eq.symm ▸ hb')
  have few := (card_le_card sub).trans (common_le G tri small diff)
  omega

end RamseySix

end

private theorem min_cases (G : SimpleGraph (Fin 16 ⊕ Fin 6)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : Gᶜ.CliqueFree 7) :
    G.IsRegularOfDegree 6 ∨ ∃ v, (∀ w, G.degree v ≤ G.degree w) ∧
      (G.degree v = 4 ∨ G.degree v = 5) := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have least (w) : G.degree v ≤ G.degree w := hv ▸ G.minDegree_le_degree w
  have upper (w) : G.degree w ≤ 6 := Nat.le_of_lt_succ (RamseySmall.degree_lt G tri small w)
  have lower : 4 ≤ G.degree v := by
    by_contra! low
    have size : Fintype.card (Fin 18) ≤ Fintype.card (Gᶜ.neighborSet v) := by
      rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl]
      simp only [Fintype.card_fin, Fintype.card_sum]
      omega
    obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le size
    obtain ⟨t,s⟩ := RamseySmall.peel G tri small v
    let A := G.induce (Gᶜ.neighborSet v)
    let e : A.comap p ↪g A := SimpleGraph.Embedding.comap p A
    let c : (A.comap p)ᶜ ↪g Aᶜ := SimpleGraph.Embedding.complEquiv e
    exact RamseySix.r36 (A.comap p) (CliqueFree.comap e.isContained t)
      (CliqueFree.comap c.isContained s)
  by_cases h : G.degree v = 6
  · exact Or.inl (fun w => le_antisymm (upper w) (h.ge.trans (least w)))
  · exact Or.inr ⟨v,least,by have := upper v; omega⟩

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨four,c4⟩ ⟨five,c5⟩ ⟨six,c6⟩
  let I := Fin 3 ⊕ Fin 178 ⊕ Fin 10
  let B : I → SimpleGraph (Fin 16 ⊕ Fin 6) := Sum.elim four (Sum.elim five six)
  have cover (G : SimpleGraph (Fin 16 ⊕ Fin 6)) (h3 : G.CliqueFree 3) (h7 : Gᶜ.CliqueFree 7) :
      ∃ i, Nonempty (B i ≃g G) := by
    rcases min_cases G h3 h7 with hreg | ⟨v, least, d⟩
    · obtain ⟨i, hi⟩ := c6 G h3 h7 hreg
      exact ⟨.inr (.inr i), hi⟩
    rcases d with d | d
    · obtain ⟨i, hi⟩ := c4 G h3 h7 v d least
      exact ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := c5 G h3 h7 v d least
      exact ⟨.inr (.inl i), hi⟩
  intro A valid distinct G h3 h7
  choose f hf using fun i => cover (A i) (valid i).1 (valid i).2
  have inj : Function.Injective f := by
    intro i j h
    by_contra hne
    obtain ⟨ei⟩ := hf i
    have hj := hf j
    rw [← h] at hj
    obtain ⟨ej⟩ := hj
    exact distinct i j hne ⟨ei.symm.trans ej⟩
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by simp [I]⟩
  obtain ⟨k, hk⟩ := cover G h3 h7
  obtain ⟨i, rfl⟩ := bij.2 k
  obtain ⟨ei⟩ := hf i
  obtain ⟨eg⟩ := hk
  exact ⟨i, ⟨ei.symm.trans eg⟩⟩

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1
