import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1_H1_R1

/-! Proof of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R1.H1.R1.H2`:
section 15 of L. Ghidelli, arXiv:1708.08502v2 (lines 2583-2604, Lemma 15.1), the charge bound for
the auxiliary face symbol `Sum.inr true` (the diamond), = Proposition 3.4 (ix).

`Z` is the set of vertices whose face vector is `{5,6,7}` or `{3,3,5,7}`, and the hypothesis says
that `phi (., Sum.inr true)` is the indicator of `Z`.  Both face vectors have curvature exactly
`1/5 + 1/6 + 1/7 - 1/2 = 1/3 + 1/3 + 1/5 + 1/7 - 1 = 1/105 = 2/210`, so each vertex of `Z` carries
charge `1/105 - 2/209 = -1/21945`.  Curvature is positive at every vertex and sums to `2` over all
vertices -- the Gauss-Bonnet identity, which the Euler equation of the preamble yields -- so
`(1/105) * card Z <= 2`, that is `card Z <= 210` (Lemma 15.1), and the total charge is at least
`-210/21945 = -2/209`.

`sum_face_contributions` and `gaussBonnet` are the Gauss-Bonnet argument, copied from the merged
proof of `opg-what-is-the-largest-graph-of-positive-curvature.R2.H2`; `curvature_vector` and its
two literal instances `curv_triple`, `curv_quad` are the curvature layer, `K(v) = 1 - |f(v)|/2 +
sum of the reciprocals of f(v)` (paper section 1.1). -/

namespace OMA.Sec15

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped Classical

/-! ### Gauss-Bonnet -/

private theorem sum_face_contributions {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

/-- Gauss-Bonnet: the Euler equation makes the total curvature exactly `2`. -/
private theorem gaussBonnet {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (h : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast h
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

/-! ### The curvature layer -/

private theorem card_triple (x y z : ℕ) : (({x, y, z} : Multiset ℕ)).card = 3 := by simp

private theorem card_quad (x y z t : ℕ) : (({x, y, z, t} : Multiset ℕ)).card = 4 := by simp

private theorem inv_sum_triple (x y z : ℕ) :
    ((({x, y, z} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

private theorem inv_sum_quad (x y z t : ℕ) :
    ((({x, y, z, t} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

private theorem curv_triple_val (x y z : ℕ) :
    (1 : ℚ) - ((({x, y, z} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ - 1 / 2 := by
  rw [inv_sum_triple, card_triple]
  push_cast
  ring

private theorem curv_quad_val (x y z t : ℕ) :
    (1 : ℚ) - ((({x, y, z, t} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z, t} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [inv_sum_quad, card_quad]
  push_cast
  ring

section Geometry

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The instance bridge: inside `curvature` the `Fintype G.Dart` instance comes from the
`classical` tactic, so the sum prints identically but is a different atom. -/
private theorem curvature_eq (r : Equiv.Perm G.Dart) (v : Fin n) :
    curvature r v = 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 +
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹ := by
  unfold curvature; congr 1

/-- `K(v) = 1 - |f(v)|/2 + sum over the face vector of the reciprocals` (paper section 1.1). -/
private theorem curvature_vector (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m) :
    curvature r v = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum := by
  classical
  have hcard : m.card = Nat.card (G.neighborSet v) := by
    rw [← hm, Multiset.card_map, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v
  have hsum : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
      = (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum := by
    rw [← hm, Multiset.map_map]
    rfl
  rw [curvature_eq, hsum, hcard]

/-- `K(v)` at a three-face vertex. -/
private theorem curv_triple (r : Equiv.Perm G.Dart) (v : Fin n) (x y z : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ - 1 / 2 := by
  rw [curvature_vector r v _ hm, curv_triple_val]

/-- `K(v)` at a four-face vertex. -/
private theorem curv_quad (r : Equiv.Perm G.Dart) (v : Fin n) (x y z t : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z, t}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [curvature_vector r v _ hm, curv_quad_val]

/-! ### Section 15 -/

/-- **Lemma 15.1 and Proposition 3.4 (ix).**  `phi (., Sum.inr true)` is the indicator of the set
`Z` of vertices of face vector `{5,6,7}` or `{3,3,5,7}`; both have `K(v) = 1/105`, so the charge is
`-1/21945` per vertex of `Z`, and positivity of the curvature together with Gauss-Bonnet give
`card Z <= 210`, hence the bound `-2/209`. -/
private theorem sec15_charge (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (heuler : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2)
    (hpos : ∀ v, 0 < curvature r v)
    (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
    (hspec : ∀ v (m : Multiset ℕ),
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
      (m = {5, 6, 7} ∨ m = {3, 3, 5, 7} → φ v (Sum.inr true) = 1) ∧
      (m ≠ {5, 6, 7} → m ≠ {3, 3, 5, 7} → φ v (Sum.inr true) = 0)) :
    (-2 / 209 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inr true) := by
  classical
  -- `Z`, presented through `phi` itself so that its membership test is one equation.
  set Z : Finset (Fin n) := Finset.univ.filter (fun v => φ v (Sum.inr true) = 1) with hZ
  have hmemZ : ∀ v, v ∈ Z ↔ φ v (Sum.inr true) = 1 := by
    intro v
    rw [hZ, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ v, h⟩⟩
  -- On `Z` the face vector is one of the two diamond vectors, hence `K(v) = 1/105`.
  have hK : ∀ v ∈ Z, curvature r v = 1 / 105 := by
    intro v hv
    have h2 := (hspec v _ rfl).2
    have hone : φ v (Sum.inr true) = 1 := (hmemZ v).1 hv
    by_cases ha : Multiset.map (faceSize r)
        (Finset.univ.filter fun d : G.Dart => d.fst = v).val = ({5, 6, 7} : Multiset ℕ)
    · rw [curv_triple r v 5 6 7 ha]; norm_num
    · by_cases hb : Multiset.map (faceSize r)
          (Finset.univ.filter fun d : G.Dart => d.fst = v).val = ({3, 3, 5, 7} : Multiset ℕ)
      · rw [curv_quad r v 3 3 5 7 hb]; norm_num
      · exact absurd (hone.symm.trans (h2 ha hb)) (by norm_num)
  -- Off `Z` the pairing vanishes.
  have hzero : ∀ v, v ∉ Z → φ v (Sum.inr true) = 0 := by
    intro v hv
    have hne : φ v (Sum.inr true) ≠ 1 := fun h => hv ((hmemZ v).2 h)
    refine (hspec v _ rfl).2 (fun ha => hne ?_) (fun hb => hne ?_)
    · exact (hspec v _ rfl).1 (Or.inl ha)
    · exact (hspec v _ rfl).1 (Or.inr hb)
  -- The summand is the indicator of `Z` scaled by `1/105 - 2/209 = -1/21945`.
  have hterm : ∀ v : Fin n, (curvature r v - 2 / 209) * φ v (Sum.inr true)
      = if v ∈ Z then (-1 / 21945 : ℚ) else 0 := by
    intro v
    by_cases hv : v ∈ Z
    · rw [if_pos hv, hK v hv, (hmemZ v).1 hv]; norm_num
    · rw [if_neg hv, hzero v hv, mul_zero]
  -- Lemma 15.1: `card Z <= 210`.
  have hsub : ∑ v ∈ Z, curvature r v ≤ ∑ v, curvature r v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
      (fun v _ _ => le_of_lt (hpos v))
  have hZsum : ∑ v ∈ Z, curvature r v = (Z.card : ℚ) * (1 / 105) := by
    rw [Finset.sum_congr rfl hK, Finset.sum_const, nsmul_eq_mul]
  rw [hZsum, gaussBonnet G r heuler] at hsub
  have hcongr : ∑ v : Fin n, (curvature r v - 2 / 209) * φ v (Sum.inr true)
      = ∑ v : Fin n, (if v ∈ Z then (-1 / 21945 : ℚ) else 0) :=
    Finset.sum_congr rfl (fun v _ => hterm v)
  have hfin : ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inr true)
      = (Z.card : ℚ) * (-1 / 21945) := by
    rw [finsum_eq_sum_of_fintype, hcongr, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  rw [hfin]
  linarith

end Geometry

end OMA.Sec15

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1_H1_R1.H2 := by
  intro n G _ r _ heuler _ hpos φ hspec _
  exact OMA.Sec15.sec15_charge G r heuler hpos φ hspec
