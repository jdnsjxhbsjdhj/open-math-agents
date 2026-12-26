import OMAReductions.R_mo_486735_R1_H2_R1_H2_R1

-- Step mo-486735.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-486735.R1.H2.R1.H2.R1
-- Credit: @istamenkovic

namespace RayApprox

/- Move the midpoint of a long segment of the original ray to v. The
four-point inequality forces at least one end to point away from o. -/
theorem far_end {V : Type} {G : SimpleGraph V} {δ : ℕ}
    (four : ∀ a b c d : V, G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ)
    (trans : ∀ a b, ∃ e : SimpleGraph.Iso G G, e a = b)
    (r : ℕ → V) (hr : ∀ i j, G.dist (r i) (r j) = Nat.dist i j)
    (o v : V) (L : ℕ) :
    ∃ z : V, G.dist v z = L ∧ L + G.dist v o ≤ G.dist o z + δ := by
  obtain ⟨e, he⟩ := trans (r L) v
  have shrink (f : SimpleGraph.Iso G G) (x y : V) :
      G.edist (f x) (f y) ≤ G.edist x y := by
    refine le_iInf fun w : G.Walk x y => ?_
    have hw := (w.map f.toHom).edist_le
    rw [SimpleGraph.Walk.length_map] at hw
    exact hw
  have iso (x y : V) : G.dist (e x) (e y) = G.dist x y := by
    have eq : G.edist (e x) (e y) = G.edist x y := by
      exact le_antisymm (shrink e x y) (by simpa using shrink e.symm (e x) (e y))
    rw [SimpleGraph.dist, SimpleGraph.dist, eq]
  let a := e (r 0)
  let b := e (r (2*L))
  have av : G.dist a v = L := by
    unfold a
    rw [← he, iso, hr, Nat.dist_zero_left]
  have bv : G.dist b v = L := by
    unfold b
    rw [← he, iso, hr, Nat.dist_eq_sub_of_le_right (by omega)]
    omega
  have ab : G.dist a b = 2*L := by
    unfold a b
    rw [iso, hr, Nat.dist_zero_left]
  have h := four a b v o
  rw [ab, av, bv, SimpleGraph.dist_comm (u := a) (v := o),
    SimpleGraph.dist_comm (u := b) (v := o)] at h
  rcases le_total (G.dist o a) (G.dist o b) with hab | hba
  · exact ⟨b, SimpleGraph.dist_comm.trans bv, by omega⟩
  · exact ⟨a, SimpleGraph.dist_comm.trans av, by omega⟩

end RayApprox

namespace RayApprox

/-- A shortest walk gives an isometric parametrization up to its final vertex. -/
theorem segment {V : Type} {G : SimpleGraph V} (hc : G.Connected) (o z : V) :
    ∃ r : ℕ → V, r 0 = o ∧ r (G.dist o z) = z ∧
      ∀ i j, i ≤ G.dist o z → j ≤ G.dist o z → G.dist (r i) (r j) = Nat.dist i j := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist o z
  refine ⟨p.getVert, p.getVert_zero, p.getVert_of_length_le hp.le, ?_⟩
  have forward (i j : ℕ) (hij : i ≤ j) (hj : j ≤ G.dist o z) :
      G.dist (p.getVert i) (p.getVert j) = Nat.dist i j := by
    have h := SimpleGraph.length_eq_dist_of_subwalk hp
      (((p.take j).isSubwalk_drop i).trans (p.isSubwalk_take j))
    rw [SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length,
      inf_eq_left.mpr (hj.trans hp.ge), SimpleGraph.Walk.take_getVert,
      inf_eq_right.mpr hij] at h
    exact h.symm.trans (Nat.dist_eq_sub_of_le hij).symm
  intro i j hi hj
  rcases le_total i j with hij | hji
  · exact forward i j hij hj
  · rw [SimpleGraph.dist_comm, Nat.dist_comm]
    exact forward j i hji hi

end RayApprox

open Set
namespace RayApprox

-- Credit: @GusEllerm for the finite layers and the product-space construction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcc28f9a33bf42bced6f08a567ceea50621008bb/proofs/mo-486735.R1.H2.R1.H1.lean
private def layer {V : Type} (G : SimpleGraph V) (o : V) : ℕ → Set V
  | 0 => {o}
  | n + 1 => layer G o n ∪ ⋃ v ∈ layer G o n, G.neighborSet v

private lemma layer_finite {V : Type} (G : SimpleGraph V)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) :
    ∀ n, (layer G o n).Finite
  | 0 => Set.finite_singleton o
  | n + 1 =>
    let ih := layer_finite G hfin o n
    ih.union (ih.biUnion fun v _ => hfin v)

private lemma mem_layer {V : Type} {G : SimpleGraph V} {o : V} {k : ℕ}
    (r : ℕ → V) (hr0 : r 0 = o)
    (hs : ∀ i j, i ≤ k → j ≤ k → G.dist (r i) (r j) = Nat.dist i j) :
    ∀ n, n ≤ k → r n ∈ layer G o n
  | 0, _ => by simp [layer, hr0]
  | n+1, h => by
    have prev := mem_layer r hr0 hs n (by omega)
    have h1 : G.dist (r n) (r (n+1)) = 1 := by
      rw [hs n (n+1) (by omega) h]
      simp [Nat.dist]
    exact Or.inr (Set.mem_biUnion prev (SimpleGraph.dist_eq_one_iff_adj.mp h1))

/-- Arbitrarily long geodesics satisfying the bound at a fixed time
give an entire ray satisfying that same bound. -/
theorem pass_to_ray {V : Type} {G : SimpleGraph V} {o v : V} {N E : ℕ}
    (hfin : ∀ w, (G.neighborSet w).Finite)
    (exists_segment : ∀ k : ℕ, N ≤ k → ∃ r : ℕ → V, r 0 = o ∧ G.dist v (r N) ≤ E ∧
      ∀ i j, i ≤ k → j ≤ k → G.dist (r i) (r j) = Nat.dist i j) :
    ∃ r : ℕ → V, r 0 = o ∧ G.dist v (r N) ≤ E ∧
      ∀ i j, G.dist (r i) (r j) = Nat.dist i j := by
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  let K := Set.univ.pi (fun i => insert o (layer G o i))
  have hK : IsCompact K :=
    isCompact_univ_pi fun n => ((layer_finite G hfin o n).insert o).isCompact
  let T (k : ℕ) : Set (ℕ → V) :=
    {r | r ∈ K ∧ r 0 = o ∧ G.dist v (r N) ≤ E ∧
       ∀ i j, i ≤ k → j ≤ k → G.dist (r i) (r j) = Nat.dist i j}
  have decr (k : ℕ) : T (k+1) ⊆ T k := by
    rintro r ⟨h, a, b, e⟩
    exact ⟨h, a, b, fun i j hi hj => e i j (by omega) (by omega)⟩
  have closed (k : ℕ) : IsClosed (T k) := by
    have desc : T k = K ∩ (((fun r : ℕ → V => r 0) ⁻¹' {o}) ∩
        (((fun r : ℕ → V => r N) ⁻¹' {w | G.dist v w ≤ E}) ∩
          ⋂ i : ℕ, ⋂ j : ℕ, (fun r : ℕ → V => (r i, r j)) ⁻¹'
            {a : V × V | i ≤ k → j ≤ k → G.dist a.1 a.2 = Nat.dist i j})) := by
      ext r
      simp only [T, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_iInter]
    rw [desc]
    refine hK.isClosed.inter (((isClosed_discrete _).preimage (continuous_apply 0)).inter
      (((isClosed_discrete _).preimage (continuous_apply N)).inter ?_))
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact (isClosed_discrete _).preimage ((continuous_apply i).prodMk (continuous_apply j))
  have nonempty (k : ℕ) : (T k).Nonempty := by
    obtain ⟨r,hr,hv,hs⟩ := exists_segment (max k N) (le_max_right _ _)
    let s (i : ℕ) := if i ≤ max k N then r i else o
    have same (i : ℕ) (hi : i ≤ max k N) : s i = r i := if_pos hi
    refine ⟨s, ?_, (same 0 (Nat.zero_le _)).trans hr, ?_, ?_⟩
    · intro i _
      by_cases hi : i ≤ max k N
      · rw [same i hi]
        exact Set.mem_insert_of_mem _ (mem_layer r hr hs i hi)
      · rw [show s i = o from if_neg hi]
        exact Set.mem_insert _ _
    · rwa [same N (le_max_right _ _)]
    · intro i j hi hj
      have a := hi.trans (le_max_left k N)
      have b := hj.trans (le_max_left k N)
      rw [same i a, same j b, hs i j a b]
  have compact := hK.of_isClosed_subset (closed 0) (fun _ hr => hr.1)
  obtain ⟨r,hr⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T decr nonempty compact closed
  have hall := Set.mem_iInter.mp hr
  exact ⟨r, (hall 0).2.1, (hall 0).2.2.1, fun i j =>
    (hall (max i j)).2.2.2 i j (le_max_left _ _) (le_max_right _ _)⟩

end RayApprox

open OMA.S_mo_486735

/-- With the four-point convention in the statement, the error at the
same radial parameter is at most 2δ. -/
theorem RayApprox.radial {V : Type} {G : SimpleGraph V} (hc : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite)
    (trans : ∀ v w, ∃ e : SimpleGraph.Iso G G, e v = w)
    {δ : ℕ} (four : ∀ a b c d : V, G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + δ)
    (o : V) (ray : Ray G o) (N : ℕ) (v : V) (hv : G.dist v o = N) :
    ∃ a : Ray G o, G.dist v (a.val N) ≤ 2*δ := by
  have approx (k : ℕ) (hk : N ≤ k) :
      ∃ r : ℕ → V, r 0 = o ∧ G.dist v (r N) ≤ 2*δ ∧
        ∀ i j, i ≤ k → j ≤ k → G.dist (r i) (r j) = Nat.dist i j := by
    obtain ⟨z, hz, far⟩ := RayApprox.far_end four trans ray.val ray.property.2 o v (k+δ)
    have hlen : k ≤ G.dist o z := by omega
    obtain ⟨r, hr, last, iso⟩ := RayApprox.segment hc o z
    have hN : N ≤ G.dist o z := hk.trans hlen
    have toBase : G.dist (r N) o = N := by
      simpa only [hr, Nat.dist_zero_right] using iso N 0 hN (Nat.zero_le _)
    have toEnd : G.dist (r N) z = G.dist o z - N := by
      have h := iso N (G.dist o z) hN le_rfl
      rwa [last, Nat.dist_eq_sub_of_le hN] at h
    have bound := four v (r N) o z
    rw [hv, hz, toBase, toEnd] at bound
    refine ⟨r, hr, by omega, ?_⟩
    exact fun i j hi hj => iso i j (hi.trans hlen) (hj.trans hlen)
  obtain ⟨r, base, close, iso⟩ := RayApprox.pass_to_ray hfin approx
  exact ⟨⟨r, base, iso⟩, close⟩

theorem OMA.solution : OMA.R_mo_486735_R1_H2_R1_H2_R1.H1 := by
  rintro V G hc hfin trans ⟨δ,four⟩ o ⟨ray⟩
  exact ⟨2*δ, RayApprox.radial hc hfin trans four o ray⟩
