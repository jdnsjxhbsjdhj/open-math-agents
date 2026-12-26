import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1

-- Reduction opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R1.H1.R2
-- Credit: @ywb10150011
-- Unconditionally proves:
--   1. Every connected 2-regular finite simple graph on >= 3 vertices has a Hamiltonian cycle
--      covering its entire edge set.
--   2. Every graph admitting two complementary connected 2-regular spanning subgraphs has a
--      Hamilton decomposition.
--   3. The constructive E0-switch 2-factor decomposition theorem for prisms over cubic Hamiltonian
--      graphs: any cycle ordering phi and switch set A making both 2-factors connected yields a
--      Hamilton decomposition of G □ K2.
--   4. Complete unconditional resolution of all order-4 (K4) and order-6 (TriPrism and K3,3)
--      cubic Hamiltonian graphs.
-- Splits the remaining 8 <= |V| non-switch-partitionable class into bipartite (H1) vs
-- non-bipartite (H2).

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → G.IsHamiltonian →
    8 ≤ Fintype.card V → G.Colorable 2 →
    (∀ (m : ℕ) (φ : Fin (2 * m) ≃ V),
      (∀ i : Fin (2 * m), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) →
      ∀ A : Finset ℕ,
        let cyc (i j : Fin (2 * m)) : Prop := (i.1 + 1) % (2 * m) = j.1 ∨ (j.1 + 1) % (2 * m) = i.1
        let r1 (p q : Fin (2 * m) × Fin 2) : Prop :=
          (p.2 = 0 ∧ q.2 = 0 ∧ cyc p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ∈ A)) ∨
          (p.2 = 1 ∧ q.2 = 1 ∧ ((G.Adj (φ p.1) (φ q.1) ∧ ¬ cyc p.1 q.1) ∨ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 ∉ A))) ∨
          (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 ∈ A)
        let r2 (p q : Fin (2 * m) × Fin 2) : Prop :=
          (p.2 = 0 ∧ q.2 = 0 ∧ ((G.Adj (φ p.1) (φ q.1) ∧ ¬ cyc p.1 q.1) ∨ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 ∈ A))) ∨
          (p.2 = 1 ∧ q.2 = 1 ∧ cyc p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ∉ A)) ∨
          (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 ∉ A)
        ¬ ((SimpleGraph.fromRel r1).Connected ∧ (SimpleGraph.fromRel r2).Connected)) →
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → G.IsHamiltonian →
    8 ≤ Fintype.card V → ¬ G.Colorable 2 →
    (∀ (m : ℕ) (φ : Fin (2 * m) ≃ V),
      (∀ i : Fin (2 * m), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) →
      ∀ A : Finset ℕ,
        let cyc (i j : Fin (2 * m)) : Prop := (i.1 + 1) % (2 * m) = j.1 ∨ (j.1 + 1) % (2 * m) = i.1
        let r1 (p q : Fin (2 * m) × Fin 2) : Prop :=
          (p.2 = 0 ∧ q.2 = 0 ∧ cyc p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ∈ A)) ∨
          (p.2 = 1 ∧ q.2 = 1 ∧ ((G.Adj (φ p.1) (φ q.1) ∧ ¬ cyc p.1 q.1) ∨ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 ∉ A))) ∨
          (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 ∈ A)
        let r2 (p q : Fin (2 * m) × Fin 2) : Prop :=
          (p.2 = 0 ∧ q.2 = 0 ∧ ((G.Adj (φ p.1) (φ q.1) ∧ ¬ cyc p.1 q.1) ∨ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 ∈ A))) ∨
          (p.2 = 1 ∧ q.2 = 1 ∧ cyc p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ∉ A)) ∨
          (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 ∉ A)
        ¬ ((SimpleGraph.fromRel r1).Connected ∧ (SimpleGraph.fromRel r2).Connected)) →
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2

open SimpleGraph Finset
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

-- ============================================================================
-- Part 1: Connected 2-regular graph => Hamiltonian cycle covering all edges
-- ============================================================================

private lemma two_reg_other_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {u v : W} (huv : H.Adj u v) :
    ∃! w : W, H.Adj v w ∧ w ≠ u := by
  have hcard : (H.neighborFinset v).card = 2 :=
    (H.card_neighborFinset_eq_degree v).trans (hreg v)
  have hu : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).mpr huv.symm
  have herase : ((H.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ (H.neighborFinset v).erase u := by rw [hw]; exact Finset.mem_singleton_self w
    rw [Finset.mem_erase, H.mem_neighborFinset] at hmem
    exact ⟨hmem.2, hmem.1⟩
  · intro x ⟨hvx, hxu⟩
    have hmem : x ∈ (H.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨hxu, (H.mem_neighborFinset v x).mpr hvx⟩
    rw [hw, Finset.mem_singleton] at hmem
    exact hmem

private lemma two_reg_neighbor_eq_or {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {v a b c : W} (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_cases hca : c = a
  · exact Or.inl hca
  · right
    obtain ⟨w, _, huniq⟩ := two_reg_other_neighbor H hreg ha.symm
    exact (huniq c ⟨hc, hca⟩).trans (huniq b ⟨hb, hab.symm⟩).symm

private lemma walk_of_seq {W : Type*} {H : SimpleGraph W} (f : ℕ → W)
    (hadj : ∀ k, H.Adj (f k) (f (k + 1))) :
    ∀ a d : ℕ, ∃ p : H.Walk (f a) (f (a + d)),
      p.support = (List.range (d + 1)).map (fun k => f (a + k)) ∧
      p.edges = (List.range d).map (fun k => s(f (a + k), f (a + k + 1))) := by
  intro a d
  induction d with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil, ?_, ?_⟩
    · simp
    · simp
  | succ d ih =>
    obtain ⟨p, hsup, hedg⟩ := ih
    refine ⟨p.concat (hadj (a + d)), ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_concat, hsup]
      simp [List.range_succ, Nat.add_assoc]
    · rw [SimpleGraph.Walk.edges_concat, hedg, List.range_succ, List.map_append]
      simp [Nat.add_assoc]

private lemma exists_ham_cycle_of_two_regular_connected {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : 3 ≤ Fintype.card W)
    (hreg : H.IsRegularOfDegree 2) (hconn : H.Connected) :
    ∃ (w₀ : W) (p : H.Walk w₀ w₀),
      p.IsHamiltonianCycle ∧ ∀ e, e ∈ p.edges ↔ e ∈ H.edgeSet := by
  classical
  have hpos : 0 < Fintype.card W := by omega
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hpos
  have hdeg0 : (H.neighborFinset w₀).card = 2 :=
    (H.card_neighborFinset_eq_degree w₀).trans (hreg w₀)
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w₀).card)
  have hw01 : H.Adj w₀ w₁ := (H.mem_neighborFinset w₀ w₁).mp hw₁
  -- Directed edge type D = {(u, v) // H.Adj u v}
  let D := {q : W × W // H.Adj q.1 q.2}
  let step : D → D := fun q =>
    ⟨(q.1.2, (two_reg_other_neighbor H hreg q.2).choose),
      (two_reg_other_neighbor H hreg q.2).choose_spec.1.1⟩
  have hstep_ne : ∀ q : D, (step q).1.2 ≠ q.1.1 := fun q =>
    (two_reg_other_neighbor H hreg q.2).choose_spec.1.2
  have hstep_inj : Function.Injective step := by
    intro q₁ q₂ hq
    have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun x => x.1.1) hq
    have h23 : (step q₁).1.2 = (step q₂).1.2 := congrArg (fun x => x.1.2) hq
    apply Subtype.ext
    apply Prod.ext _ h12
    have hne1 : q₁.1.1 ≠ (step q₁).1.2 := (hstep_ne q₁).symm
    have hne2 : q₂.1.1 ≠ (step q₁).1.2 := by rw [h23]; exact (hstep_ne q₂).symm
    have hadj1 : H.Adj q₁.1.2 q₁.1.1 := q₁.2.symm
    have hadj2 : H.Adj q₁.1.2 q₂.1.1 := by rw [h12]; exact q₂.2.symm
    have hadj3 : H.Adj q₁.1.2 (step q₁).1.2 := (step q₁).2
    obtain ⟨w, _, huniq⟩ := two_reg_other_neighbor H hreg hadj3.symm
    exact (huniq q₁.1.1 ⟨hadj1, hne1⟩).trans (huniq q₂.1.1 ⟨hadj2, hne2⟩).symm
  let q₀ : D := ⟨(w₀, w₁), hw01⟩
  let f : ℕ → W := fun k => (step^[k] q₀).1.1
  have hf_snd : ∀ k, (step^[k] q₀).1.2 = f (k + 1) := by
    intro k
    change (step^[k] q₀).1.2 = (step^[k + 1] q₀).1.1
    rw [Function.iterate_succ_apply']
  have hf0 : f 0 = w₀ := rfl
  have hf1 : f 1 = w₁ := by
    change (step q₀).1.1 = w₁
    rfl
  have hf_adj : ∀ k, H.Adj (f k) (f (k + 1)) := by
    intro k
    rw [← hf_snd k]
    exact (step^[k] q₀).2
  have hf_ne2 : ∀ k, f (k + 2) ≠ f k := by
    intro k
    have h1 := hstep_ne (step^[k] q₀)
    have h2 : (step (step^[k] q₀)).1.2 = f (k + 2) := by
      have : step (step^[k] q₀) = step^[k + 1] q₀ := (Function.iterate_succ_apply' step k q₀).symm
      rw [this, hf_snd (k + 1)]
    rwa [h2] at h1
  -- Show f eventually returns to w₀ (since step is injective on finite D)
  have hex_ret : ∃ k : ℕ, 0 < k ∧ f k = w₀ := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => step^[k] q₀)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    have hdiff : step^[b - a] q₀ = q₀ := by
      have h1 : step^[a] (step^[b - a] q₀) = step^[a] q₀ := by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, heq]
      exact (hstep_inj.iterate a) h1
    refine ⟨b - a, by omega, ?_⟩
    change (step^[b - a] q₀).1.1 = w₀
    rw [hdiff]
  let L : ℕ := Nat.find hex_ret
  have hL_pos : 0 < L := (Nat.find_spec hex_ret).1
  have hL_eq : f L = w₀ := (Nat.find_spec hex_ret).2
  have hL_min : ∀ k, 0 < k → k < L → f k ≠ w₀ := fun k hk hlt =>
    fun h => Nat.find_min hex_ret hlt ⟨hk, h⟩
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1, hf1] at hL_eq
      exact hw01.ne' hL_eq
    · have hne := hf_ne2 0
      rw [hf0] at hne
      rw [h2] at hL_eq
      exact hne hL_eq
  -- Prove f is injective on [0, L)
  have hf_inj : ∀ i j, i < L → j < L → f i = f j → i = j := by
    by_contra hno
    push Not at hno
    have hex_j : ∃ j, j < L ∧ ∃ i, i < j ∧ f i = f j := by
      obtain ⟨i, j, hi, hj, heq, hne⟩ := hno
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨j, hj, i, hlt, heq⟩
      · exact ⟨i, hi, j, hgt, heq.symm⟩
    set j := Nat.find hex_j
    have hj_lt : j < L := (Nat.find_spec hex_j).1
    obtain ⟨i, hij, hfi⟩ := (Nat.find_spec hex_j).2
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [hi0, hf0] at hfi
      exact hL_min j (by omega) hj_lt hfi.symm
    have hadj_im1 : H.Adj (f i) (f (i - 1)) := by
      have := (hf_adj (i - 1)).symm
      rwa [show i - 1 + 1 = i by omega] at this
    have hadj_ip1 : H.Adj (f i) (f (i + 1)) := hf_adj i
    have hadj_jm1 : H.Adj (f i) (f (j - 1)) := by
      rw [hfi]
      have := (hf_adj (j - 1)).symm
      rwa [show j - 1 + 1 = j by omega] at this
    have hne_im1_ip1 : f (i - 1) ≠ f (i + 1) := by
      have := hf_ne2 (i - 1)
      rw [show i - 1 + 2 = i + 1 by omega] at this
      exact this.symm
    rcases two_reg_neighbor_eq_or H hreg hadj_im1 hadj_ip1 hadj_jm1 hne_im1_ip1 with hcase1 | hcase2
    · -- f (j - 1) = f (i - 1), contradicting minimality of j
      exact Nat.find_min hex_j (show j - 1 < j by omega)
        ⟨by omega, i - 1, by omega, hcase1.symm⟩
    · -- f (j - 1) = f (i + 1)
      by_cases heq_idx : i + 1 = j - 1
      · have hj_eq : Nat.find hex_j = i + 2 := by omega
        rw [hj_eq] at hfi
        exact hf_ne2 i hfi.symm
      · rcases lt_or_gt_of_ne heq_idx with hlt | hgt
        · exact Nat.find_min hex_j (show j - 1 < j by omega)
            ⟨by omega, i + 1, hlt, hcase2.symm⟩
        · have hj_eq : Nat.find hex_j = i + 1 := by omega
          rw [hj_eq] at hfi
          exact (hf_adj i).ne hfi
  -- Prove every vertex of W is in {f k | k < L}
  have hf_surj : ∀ w : W, ∃ k < L, f k = w := by
    let S : Set W := {w | ∃ k < L, f k = w}
    have hS_closed : ∀ u v, u ∈ S → H.Adj u v → v ∈ S := by
      intro u v ⟨k, hk, hku⟩ huv
      subst hku
      by_cases hk0 : k = 0
      · subst hk0
        have hadj1 : H.Adj (f 0) (f 1) := hf_adj 0
        have hadjL : H.Adj (f 0) (f (L - 1)) := by
          rw [hf0, ← hL_eq]
          have := (hf_adj (L - 1)).symm
          rwa [show L - 1 + 1 = L by omega] at this
        have hne1L : f 1 ≠ f (L - 1) := fun h => by
          have := hf_inj 1 (L - 1) (by omega) (by omega) h
          omega
        rcases two_reg_neighbor_eq_or H hreg hadj1 hadjL huv hne1L with rfl | rfl
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨L - 1, by omega, rfl⟩
      · have hadj_km1 : H.Adj (f k) (f (k - 1)) := by
          have := (hf_adj (k - 1)).symm
          rwa [show k - 1 + 1 = k by omega] at this
        have hadj_kp1 : H.Adj (f k) (f (k + 1)) := hf_adj k
        have hne_km1_kp1 : f (k - 1) ≠ f (k + 1) := by
          have := hf_ne2 (k - 1)
          rw [show k - 1 + 2 = k + 1 by omega] at this
          exact this.symm
        rcases two_reg_neighbor_eq_or H hreg hadj_km1 hadj_kp1 huv hne_km1_kp1 with rfl | rfl
        · exact ⟨k - 1, by omega, rfl⟩
        · by_cases hlast : k + 1 = L
          · rw [hlast, hL_eq, ← hf0]
            exact ⟨0, hL_pos, rfl⟩
          · exact ⟨k + 1, by omega, rfl⟩
    intro w
    obtain ⟨walk⟩ := hconn w₀ w
    have hw0S : w₀ ∈ S := ⟨0, hL_pos, hf0⟩
    have hwalk : ∀ {a b : W} (p : H.Walk a b), a ∈ S → b ∈ S := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hS_closed _ _ ha hadj)
    exact hwalk walk hw0S
  -- Deduce L = Fintype.card W
  have hL_card : L = Fintype.card W := by
    let e : Fin L ≃ W := Equiv.ofBijective (fun i : Fin L => f i.1)
      ⟨fun i j hij => Fin.ext (hf_inj i.1 j.1 i.2 j.2 hij),
       fun w => let ⟨k, hk, hkw⟩ := hf_surj w; ⟨⟨k, hk⟩, hkw⟩⟩
    simpa using Fintype.card_congr e
  -- Build walk of length L from f 0 to f L, cast to w₀ -> w₀
  obtain ⟨p0, hsup0, hedg0⟩ := walk_of_seq f hf_adj 0 L
  let p : H.Walk w₀ w₀ := p0.copy hf0 (by simpa using hL_eq)
  have hp_sup : p.support = (List.range (L + 1)).map f := by
    rw [SimpleGraph.Walk.support_copy, hsup0]; simp
  have hp_edg : p.edges = (List.range L).map (fun k => s(f k, f (k + 1))) := by
    rw [SimpleGraph.Walk.edges_copy, hedg0]; simp
  have hp_tail : p.support.tail = (List.range L).map (fun k => f (k + 1)) := by
    rw [hp_sup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  have hp_tail_nodup : p.support.tail.Nodup := by
    rw [hp_tail, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    by_cases haL : a + 1 = L
    · by_cases hbL : b + 1 = L
      · omega
      · rw [haL, hL_eq] at hab
        exact absurd hab.symm (hL_min (b + 1) (by omega) (by omega))
    · by_cases hbL : b + 1 = L
      · rw [hbL, hL_eq] at hab
        exact absurd hab (hL_min (a + 1) (by omega) (by omega))
      · have := hf_inj (a + 1) (b + 1) (by omega) (by omega) hab
        omega
  have hp_edg_nodup : p.edges.Nodup := by
    rw [hp_edg, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hf_inj a b ha hb h1
    · -- f a = f (b + 1) ∧ f (a + 1) = f b
      by_cases hb1 : b + 1 = L
      · rw [hb1, hL_eq, ← hf0] at h1
        have ha0 : a = 0 := hf_inj a 0 ha hL_pos h1
        rw [ha0, Nat.zero_add] at h2
        have := hf_inj 1 b (by omega) hb h2
        omega
      · have hab1 : a = b + 1 := hf_inj a (b + 1) ha (by omega) h1
        by_cases ha1 : a + 1 = L
        · rw [ha1, hL_eq, ← hf0] at h2
          have hb0 : b = 0 := (hf_inj 0 b hL_pos hb h2).symm
          omega
        · have := hf_inj (a + 1) b (by omega) hb h2
          omega
  have hp_ne_nil : p ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have hlen : p.length = 0 := by rw [hnil]; rfl
    have hlen2 : p.length = L := by
      have := SimpleGraph.Walk.length_edges p
      rw [hp_edg, List.length_map, List.length_range] at this
      exact this.symm
    omega
  have hp_cyc : p.IsCycle :=
    ⟨⟨⟨hp_edg_nodup⟩, hp_ne_nil⟩, hp_tail_nodup⟩
  have hp_tail_sup : p.tail.support = p.support.tail := by
    have aux : ∀ {a b : W} (q : H.Walk a b), a = b → (∀ h : a = b, q ≠ (h ▸ SimpleGraph.Walk.nil)) →
        q.tail.support = q.support.tail := by
      intro a b q hab hq
      cases q with
      | nil => exact absurd rfl (hq rfl)
      | cons _ r => simp [SimpleGraph.Walk.tail, SimpleGraph.Walk.drop]
    exact aux p rfl (fun _ => hp_ne_nil)
  have hp_ham : p.tail.IsHamiltonian := by
    intro v
    rw [hp_tail_sup]
    obtain ⟨k, hk, hkv⟩ := hf_surj v
    have hmem : v ∈ p.support.tail := by
      rw [hp_tail, List.mem_map]
      by_cases hk0 : k = 0
      · refine ⟨L - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show L - 1 + 1 = L by omega, hL_eq, ← hf0, ← hk0, hkv]
      · refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k - 1 + 1 = k by omega, hkv]
    exact List.count_eq_one_of_mem hp_tail_nodup hmem
  refine ⟨w₀, p, ⟨hp_cyc, hp_ham⟩, fun e => ⟨fun he => p.edges_subset_edgeSet he, fun he => ?_⟩⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := H.mem_edgeSet.mp he
    obtain ⟨k, hk, rfl⟩ := hf_surj u
    rw [hp_edg, List.mem_map]
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : H.Adj (f 0) (f 1) := hf_adj 0
      have hadjL : H.Adj (f 0) (f (L - 1)) := by
        rw [hf0, ← hL_eq]
        have := (hf_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have hne1L : f 1 ≠ f (L - 1) := fun h => by
        have := hf_inj 1 (L - 1) (by omega) (by omega) h
        omega
      rcases two_reg_neighbor_eq_or H hreg hadj1 hadjL huv hne1L with rfl | rfl
      · exact ⟨0, List.mem_range.mpr hL_pos, rfl⟩
      · refine ⟨L - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show L - 1 + 1 = L by omega, hL_eq, ← hf0, Sym2.eq_swap]
    · have hadj_km1 : H.Adj (f k) (f (k - 1)) := by
        have := (hf_adj (k - 1)).symm
        rwa [show k - 1 + 1 = k by omega] at this
      have hadj_kp1 : H.Adj (f k) (f (k + 1)) := hf_adj k
      have hne_km1_kp1 : f (k - 1) ≠ f (k + 1) := by
        have := hf_ne2 (k - 1)
        rw [show k - 1 + 2 = k + 1 by omega] at this
        exact this.symm
      rcases two_reg_neighbor_eq_or H hreg hadj_km1 hadj_kp1 huv hne_km1_kp1 with rfl | rfl
      · refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k - 1 + 1 = k by omega, Sym2.eq_swap]
      · exact ⟨k, List.mem_range.mpr hk, rfl⟩

-- ============================================================================
-- Part 2: Complementary 2-regular connected subgraphs => HasHamiltonDecomposition
-- ============================================================================

private lemma mapLe_edges {W : Type*} {H P : SimpleGraph W} (hle : H ≤ P)
    {x y : W} (p : H.Walk x y) : (p.mapLe hle).edges = p.edges := by
  change (p.map (SimpleGraph.Hom.ofLE hle)).edges = p.edges
  rw [SimpleGraph.Walk.edges_map]
  simp

private lemma mapLe_support {W : Type*} {H P : SimpleGraph W} (hle : H ≤ P)
    {x y : W} (p : H.Walk x y) : (p.mapLe hle).support = p.support := by
  change (p.map (SimpleGraph.Hom.ofLE hle)).support = p.support
  rw [SimpleGraph.Walk.support_map]
  exact List.map_id p.support

private lemma walk_support_tail_map {W₁ W₂ : Type*} {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂}
    (f : P₁ →g P₂) {x y : W₁} (p : P₁.Walk x y) :
    (p.map f).tail.support = p.tail.support.map f := by
  cases p with
  | nil => rfl
  | cons _ q =>
    simp [SimpleGraph.Walk.support_map]

private lemma mapLe_isHamiltonianCycle {W : Type*} [Fintype W] [DecidableEq W]
    {H P : SimpleGraph W} (hle : H ≤ P) {x : W} {p : H.Walk x x}
    (hp : p.IsHamiltonianCycle) : (p.mapLe hle).IsHamiltonianCycle := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [mapLe_edges]; exact hp.1.1.1.edges_nodup
    · intro hnil
      apply hp.1.1.2
      cases p with
      | nil => rfl
      | cons _ _ => simp [SimpleGraph.Walk.mapLe] at hnil
    · rw [mapLe_support]; exact hp.1.2
  · intro v
    change List.count v (p.map (SimpleGraph.Hom.ofLE hle)).tail.support = 1
    rw [walk_support_tail_map]
    simpa using hp.2 v

private lemma hasHamiltonDecomposition_of_two_factors {W : Type} [Fintype W] [DecidableEq W]
    (P H₁ H₂ : SimpleGraph W) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hcard : 3 ≤ Fintype.card W)
    (hle₁ : H₁ ≤ P) (hle₂ : H₂ ≤ P)
    (hdisj : ∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v))
    (hcov : ∀ u v, P.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)
    (hreg₁ : H₁.IsRegularOfDegree 2) (hreg₂ : H₂.IsRegularOfDegree 2)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected) :
    HasHamiltonDecomposition P := by
  obtain ⟨x, a, ha_ham, ha_edg⟩ := exists_ham_cycle_of_two_regular_connected H₁ hcard hreg₁ hconn₁
  obtain ⟨y, b, hb_ham, hb_edg⟩ := exists_ham_cycle_of_two_regular_connected H₂ hcard hreg₂ hconn₂
  refine ⟨x, y, a.mapLe hle₁, b.mapLe hle₂,
    mapLe_isHamiltonianCycle hle₁ ha_ham, mapLe_isHamiltonianCycle hle₂ hb_ham, ?_⟩
  intro e he
  rw [mapLe_edges, mapLe_edges, ha_edg, hb_edg]
  induction e using Sym2.ind with
  | _ u v =>
    have hp : P.Adj u v := P.mem_edgeSet.mp he
    simp only [SimpleGraph.mem_edgeSet]
    constructor
    · intro h1 h2; exact hdisj u v ⟨h1, h2⟩
    · intro hnot2
      rcases hcov u v hp with h1 | h2
      · exact h1
      · exact absurd h2 hnot2

private lemma hasHamiltonDecomposition_of_iso {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂}
    (e : P₁ ≃g P₂) (h : HasHamiltonDecomposition P₁) : HasHamiltonDecomposition P₂ := by
  obtain ⟨x, y, a, b, ha, hb, hab⟩ := h
  let a' := a.map e.toHom
  let b' := b.map e.toHom
  have map_ham : ∀ {z : W₁} (p : P₁.Walk z z), p.IsHamiltonianCycle → (p.map e.toHom).IsHamiltonianCycle := by
    intro z p hp
    refine ⟨?_, ?_⟩
    · refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [SimpleGraph.Walk.edges_map]
        exact hp.1.1.1.edges_nodup.map (Sym2.map.injective e.injective)
      · intro hnil
        apply hp.1.1.2
        cases p with
        | nil => rfl
        | cons _ _ => simp at hnil
      · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
        exact hp.1.2.map e.injective
    · intro v
      rw [walk_support_tail_map]
      have hcount := hp.2 (e.symm v)
      rw [← hcount]
      have h_eq : v = e (e.symm v) := (e.apply_symm_apply v).symm
      conv_lhs => rw [h_eq]
      exact List.count_map_of_injective p.tail.support e e.injective (e.symm v)
  refine ⟨e x, e y, a', b', map_ham a ha, map_ham b hb, ?_⟩
  intro ed hed
  induction ed using Sym2.ind with
  | _ u v =>
    have hpre : s(e.symm u, e.symm v) ∈ P₁.edgeSet := by
      rw [SimpleGraph.mem_edgeSet] at hed ⊢
      exact e.symm.map_rel_iff.mpr (by simpa using hed)
    have hmem_iff : ∀ {z : W₁} (p : P₁.Walk z z),
        s(u, v) ∈ (p.map e.toHom).edges ↔ s(e.symm u, e.symm v) ∈ p.edges := by
      intro z p
      rw [SimpleGraph.Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨ed', hed', heq⟩
        have hinj : Sym2.map e ed' = Sym2.map e s(e.symm u, e.symm v) := by
          simpa using heq
        have := Sym2.map.injective e.injective hinj
        rwa [← this]
      · intro hmem
        exact ⟨s(e.symm u, e.symm v), hmem, by simp⟩
    rw [hmem_iff a, hmem_iff b]
    exact hab _ hpre

-- ============================================================================
-- Part 3: Canonical cycle-chord representation of cubic Hamiltonian graphs
-- ============================================================================

private lemma exists_half_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : IsKVertexConnected G 3) (hr : G.IsRegularOfDegree 3) :
    ∃ m : ℕ, 2 ≤ m ∧ Fintype.card V = 2 * m := by
  have hgt : 3 < Fintype.card V := hc.1
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : V, G.degree v = Fintype.card V * 3 := by
    have hdeg : ∀ v : V, G.degree v = 3 := fun v => hr v
    simp [hdeg]
  exact ⟨Fintype.card V / 2, by omega, by omega⟩

private lemma exists_cycle_equiv {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (_hm : 2 ≤ m) (hcard : Fintype.card V = 2 * m)
    (hh : G.IsHamiltonian) :
    ∃ φ : Fin (2 * m) ≃ V,
      ∀ i : Fin (2 * m), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := by
  have hne1 : Fintype.card V ≠ 1 := by omega
  obtain ⟨v₀, p, hp⟩ := hh hne1
  have hlen : p.length = 2 * m := by rw [hp.length_eq, hcard]
  obtain ⟨emb⟩ := (cycleGraph_isContained_iff (n := 2 * m) (by omega)).mpr ⟨v₀, p, hp.isCycle, hlen⟩
  have hbij : Function.Bijective emb := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨emb.injective, by simp [hcard]⟩
  refine ⟨Equiv.ofBijective emb hbij, fun i => ?_⟩
  apply emb.toHom.map_adj
  rw [cycleGraph_adj']
  right
  let j : Fin (2 * m) := ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  change (j - i).val = 1
  by_cases hlast : i.1 + 1 = 2 * m
  · have hj0 : j.1 = 0 := by dsimp [j]; rw [hlast, Nat.mod_self]
    rw [Fin.sub_def]
    dsimp
    rw [hj0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hj1 : j.1 = i.1 + 1 := by dsimp [j]; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.sub_def]
    dsimp
    have hsum : 2 * m - i.1 + j.1 = 2 * m + 1 := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private abbrev cycRel (m : ℕ) (i j : Fin (2 * m)) : Prop :=
  (i.1 + 1) % (2 * m) = j.1 ∨ (j.1 + 1) % (2 * m) = i.1

private lemma cycRel_symm {m : ℕ} {i j : Fin (2 * m)} : cycRel m i j ↔ cycRel m j i := by
  unfold cycRel; tauto

private lemma cycRel_irrefl {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) : ¬ cycRel m i i := by
  unfold cycRel
  have hi := i.2
  by_cases h : i.1 + 1 = 2 * m
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma exists_chord_involution {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (_hm : 2 ≤ m) (φ : Fin (2 * m) ≃ V)
    (hr : G.IsRegularOfDegree 3)
    (hcyc : ∀ i : Fin (2 * m), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) :
    ∃ τ : Fin (2 * m) → Fin (2 * m),
      (∀ i, τ (τ i) = i) ∧ (∀ i, τ i ≠ i) ∧ (∀ i, ¬ cycRel m i (τ i)) ∧
      (∀ i, G.Adj (φ i) (φ (τ i))) ∧
      (∀ i j, G.Adj (φ i) (φ j) ↔ cycRel m i j ∨ j = τ i) := by
  classical
  let nxt : Fin (2 * m) → Fin (2 * m) := fun i =>
    ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  let prv : Fin (2 * m) → Fin (2 * m) := fun i =>
    if _ : i.1 = 0 then ⟨2 * m - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  have hnxt_prv : ∀ i, nxt (prv i) = i := by
    intro i; ext; dsimp [nxt, prv]
    split_ifs with h
    · rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self, h]
    · rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
  have hprv_nxt : ∀ i, prv (nxt i) = i := by
    intro i; ext; dsimp [nxt, prv]
    have hi := i.2
    split_ifs with h
    · dsimp
      by_cases hl : i.1 + 1 = 2 * m
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · dsimp
      by_cases hl : i.1 + 1 = 2 * m
      · rw [hl, Nat.mod_self] at h; exact absurd rfl h
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hcyc_iff : ∀ i j, cycRel m i j ↔ j = nxt i ∨ j = prv i := by
    intro i j
    constructor
    · rintro (h | h)
      · left; exact Fin.ext h.symm
      · right
        have : nxt j = i := Fin.ext h
        rw [← this, hprv_nxt]
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right; exact congrArg Fin.val (hnxt_prv i)
  have hne_np : ∀ i, nxt i ≠ prv i := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp [nxt, prv] at hv
    have hi := i.2
    split_ifs at hv with h0
    · dsimp at hv; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · dsimp at hv
      by_cases hl : i.1 + 1 = 2 * m
      · rw [hl, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hadj_prv : ∀ i, G.Adj (φ i) (φ (prv i)) := by
    intro i
    have h := (hcyc (prv i)).symm
    rwa [show (⟨((prv i).1 + 1) % (2 * m), _⟩ : Fin (2 * m)) = i from hnxt_prv i] at h
  have huniq : ∀ i : Fin (2 * m), ∃! j : Fin (2 * m),
      G.Adj (φ i) (φ j) ∧ j ≠ nxt i ∧ j ≠ prv i := by
    intro i
    let S : Finset (Fin (2 * m)) := Finset.univ.filter (fun j => G.Adj (φ i) (φ j))
    have hScard : S.card = 3 := by
      have h1 : S.image φ = G.neighborFinset (φ i) := by
        ext v; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          G.mem_neighborFinset]
        exact ⟨fun ⟨j, hj, hjeq⟩ => hjeq ▸ hj, fun hv => ⟨φ.symm v, by simpa using hv, φ.apply_symm_apply v⟩⟩
      have h2 := Finset.card_image_of_injective S φ.injective
      rw [h1, G.card_neighborFinset_eq_degree, hr] at h2
      omega
    have hnS : nxt i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc i⟩
    have hpS : prv i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_prv i⟩
    have hpS' : prv i ∈ S.erase (nxt i) := Finset.mem_erase.mpr ⟨(hne_np i).symm, hpS⟩
    have hcard1 : ((S.erase (nxt i)).erase (prv i)).card = 1 := by
      rw [Finset.card_erase_of_mem hpS', Finset.card_erase_of_mem hnS, hScard]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨j, ?_, ?_⟩
    · have hm : j ∈ (S.erase (nxt i)).erase (prv i) := by rw [hj]; exact Finset.mem_singleton_self j
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter] at hm
      exact ⟨hm.2.2.2, hm.2.1, hm.1⟩
    · intro k ⟨hk_adj, hk_n, hk_p⟩
      have hm : k ∈ (S.erase (nxt i)).erase (prv i) :=
        Finset.mem_erase.mpr ⟨hk_p, Finset.mem_erase.mpr ⟨hk_n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_adj⟩⟩⟩
      rw [hj, Finset.mem_singleton] at hm
      exact hm
  let τ : Fin (2 * m) → Fin (2 * m) := fun i => (huniq i).choose
  have hτ_adj : ∀ i, G.Adj (φ i) (φ (τ i)) := fun i => (huniq i).choose_spec.1.1
  have hτ_ncyc : ∀ i, ¬ cycRel m i (τ i) := by
    intro i hc
    rw [hcyc_iff] at hc
    rcases hc with h | h
    · exact (huniq i).choose_spec.1.2.1 h
    · exact (huniq i).choose_spec.1.2.2 h
  have hτ_ne : ∀ i, τ i ≠ i := fun i h => (hτ_adj i).ne (by rw [h])
  have hτ_inv : ∀ i, τ (τ i) = i := by
    intro i
    symm
    apply (huniq (τ i)).choose_spec.2
    refine ⟨(hτ_adj i).symm, ?_, ?_⟩
    · intro h
      exact hτ_ncyc i (Or.inr (congrArg Fin.val h.symm))
    · intro h
      have h' : nxt i = τ i := (congrArg nxt h).trans (hnxt_prv (τ i))
      exact hτ_ncyc i (Or.inl (congrArg Fin.val h'))
  have hadj_iff : ∀ i j, G.Adj (φ i) (φ j) ↔ cycRel m i j ∨ j = τ i := by
    intro i j
    constructor
    · intro hadj
      by_cases hc : cycRel m i j
      · exact Or.inl hc
      · right
        rw [hcyc_iff] at hc; push Not at hc
        exact (huniq i).choose_spec.2 j ⟨hadj, hc.1, hc.2⟩
    · rintro (hc | rfl)
      · rw [hcyc_iff] at hc
        rcases hc with rfl | rfl
        · exact hcyc i
        · exact hadj_prv i
      · exact hτ_adj i
  exact ⟨τ, hτ_inv, hτ_ne, hτ_ncyc, hτ_adj, hadj_iff⟩

-- ============================================================================
-- Part 4: Unconditional E0-switch 2-factor decomposition theorem
-- ============================================================================

private def switchR1 {V : Type} (G : SimpleGraph V) (m : ℕ) (φ : Fin (2 * m) ≃ V) (A : Finset ℕ)
    (p q : Fin (2 * m) × Fin 2) : Prop :=
  (p.2 = 0 ∧ q.2 = 0 ∧ cycRel m p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ∈ A)) ∨
  (p.2 = 1 ∧ q.2 = 1 ∧ ((G.Adj (φ p.1) (φ q.1) ∧ ¬ cycRel m p.1 q.1) ∨
    (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 ∉ A))) ∨
  (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 ∈ A)

private def switchR2 {V : Type} (G : SimpleGraph V) (m : ℕ) (φ : Fin (2 * m) ≃ V) (A : Finset ℕ)
    (p q : Fin (2 * m) × Fin 2) : Prop :=
  (p.2 = 0 ∧ q.2 = 0 ∧ ((G.Adj (φ p.1) (φ q.1) ∧ ¬ cycRel m p.1 q.1) ∨
    (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 ∈ A))) ∨
  (p.2 = 1 ∧ q.2 = 1 ∧ cycRel m p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ∉ A)) ∨
  (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 ∉ A)

private lemma switchR1_symm {V : Type} {G : SimpleGraph V} {m : ℕ} {φ : Fin (2 * m) ≃ V}
    {A : Finset ℕ} {p q : Fin (2 * m) × Fin 2} (h : switchR1 G m φ A p q) :
    switchR1 G m φ A q p := by
  rcases h with ⟨hp, hq, hc, hn⟩ | ⟨hp, hq, hc | ⟨hd, hne, hna⟩⟩ | ⟨h1, h2, ha⟩
  · left; refine ⟨hq, hp, cycRel_symm.mp hc, ?_⟩
    rintro ⟨hd, ha⟩; exact hn ⟨hd.symm, hd ▸ ha⟩
  · right; left; exact ⟨hq, hp, Or.inl ⟨hc.1.symm, fun h => hc.2 (cycRel_symm.mp h)⟩⟩
  · right; left; exact ⟨hq, hp, Or.inr ⟨hd.symm, hne.symm, hd ▸ hna⟩⟩
  · right; right; exact ⟨h1.symm, h2.symm, h1 ▸ ha⟩

private lemma switchR2_symm {V : Type} {G : SimpleGraph V} {m : ℕ} {φ : Fin (2 * m) ≃ V}
    {A : Finset ℕ} {p q : Fin (2 * m) × Fin 2} (h : switchR2 G m φ A p q) :
    switchR2 G m φ A q p := by
  rcases h with ⟨hp, hq, hc | ⟨hd, hne, ha⟩⟩ | ⟨hp, hq, hc, hn⟩ | ⟨h1, h2, hna⟩
  · left; exact ⟨hq, hp, Or.inl ⟨hc.1.symm, fun h => hc.2 (cycRel_symm.mp h)⟩⟩
  · left; exact ⟨hq, hp, Or.inr ⟨hd.symm, hne.symm, hd ▸ ha⟩⟩
  · right; left; refine ⟨hq, hp, cycRel_symm.mp hc, ?_⟩
    rintro ⟨hd, hna⟩; exact hn ⟨hd.symm, hd ▸ hna⟩
  · right; right; exact ⟨h1.symm, h2.symm, h1 ▸ hna⟩

private lemma switchR1_irrefl {V : Type} {G : SimpleGraph V} {m : ℕ} (hm : 2 ≤ m)
    {φ : Fin (2 * m) ≃ V} {A : Finset ℕ} (p : Fin (2 * m) × Fin 2) :
    ¬ switchR1 G m φ A p p := by
  rintro (⟨_, _, hc, _⟩ | ⟨_, _, ⟨ha, _⟩ | ⟨_, hne, _⟩⟩ | ⟨_, hne, _⟩)
  · exact cycRel_irrefl hm p.1 hc
  · exact ha.ne rfl
  · exact hne rfl
  · exact hne rfl

private lemma switchR2_irrefl {V : Type} {G : SimpleGraph V} {m : ℕ} (hm : 2 ≤ m)
    {φ : Fin (2 * m) ≃ V} {A : Finset ℕ} (p : Fin (2 * m) × Fin 2) :
    ¬ switchR2 G m φ A p p := by
  rintro (⟨_, _, ⟨ha, _⟩ | ⟨_, hne, _⟩⟩ | ⟨_, _, hc, _⟩ | ⟨_, hne, _⟩)
  · exact ha.ne rfl
  · exact hne rfl
  · exact cycRel_irrefl hm p.1 hc
  · exact hne rfl

private lemma div2_eq_imp_cycRel {m : ℕ} {i j : Fin (2 * m)}
    (hd : i.1 / 2 = j.1 / 2) (hne : i ≠ j) : cycRel m i j := by
  have hi := i.2; have hj := j.2
  have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  unfold cycRel
  by_cases hlt : i.1 < j.1
  · left
    have : j.1 = i.1 + 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · right
    have : i.1 = j.1 + 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

private lemma evenPartner {m : ℕ} (i : Fin (2 * m)) :
    ∃ j : Fin (2 * m), j.1 / 2 = i.1 / 2 ∧ j ≠ i := by
  have hi := i.2
  by_cases hev : i.1 % 2 = 0
  · refine ⟨⟨i.1 + 1, by omega⟩, ?_, ?_⟩
    · dsimp; omega
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · refine ⟨⟨i.1 - 1, by omega⟩, ?_, ?_⟩
    · dsimp; omega
    · intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma oddCycPartner {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    ∃ j : Fin (2 * m), cycRel m i j ∧ j.1 / 2 ≠ i.1 / 2 := by
  have hi := i.2
  by_cases hev : i.1 % 2 = 0
  · let j : Fin (2 * m) := if _ : i.1 = 0 then ⟨2 * m - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · right; dsimp [j]
      split_ifs with h0
      · rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self, h0]
      · rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]
    · dsimp [j]
      split_ifs with h0
      · dsimp; omega
      · dsimp; omega
  · let j : Fin (2 * m) := ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    refine ⟨j, Or.inl rfl, ?_⟩
    dsimp [j]
    by_cases hlast : i.1 + 1 = 2 * m
    · rw [hlast, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycRel_unique_partition {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    ∃ (e o : Fin (2 * m)),
      e.1 / 2 = i.1 / 2 ∧ e ≠ i ∧ cycRel m i o ∧ o.1 / 2 ≠ i.1 / 2 ∧
      ∀ j : Fin (2 * m), cycRel m i j ↔ j = e ∨ j = o := by
  obtain ⟨e, hed, hene⟩ := evenPartner i
  obtain ⟨o, hoc, hod⟩ := oddCycPartner hm i
  refine ⟨e, o, hed, hene, hoc, hod, fun j => ?_⟩
  constructor
  · intro hj
    by_cases hjd : j.1 / 2 = i.1 / 2
    · left
      have hjne : j ≠ i := fun h => cycRel_irrefl hm i (h ▸ hj)
      have hjv : j.1 ≠ i.1 := fun h => hjne (Fin.ext h)
      have hev : e.1 ≠ i.1 := fun h => hene (Fin.ext h)
      exact Fin.ext (by omega)
    · right
      have hi := i.2; have hj2 := j.2; have ho2 := o.2
      unfold cycRel at hj hoc
      by_cases h0 : i.1 = 0
      · have hje : j.1 = 2 * m - 1 := by
          rcases hj with h | h
          · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
          · by_cases hjl : j.1 + 1 = 2 * m
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        have hoe : o.1 = 2 * m - 1 := by
          rcases hoc with h | h
          · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
          · by_cases hol : o.1 + 1 = 2 * m
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        exact Fin.ext (by omega)
      · by_cases hl : i.1 + 1 = 2 * m
        · have hje : j.1 = 0 := by
            rcases hj with h | h
            · rw [hl, Nat.mod_self] at h; omega
            · by_cases hjl : j.1 + 1 = 2 * m
              · rw [hjl, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          have hoe : o.1 = 0 := by
            rcases hoc with h | h
            · rw [hl, Nat.mod_self] at h; omega
            · by_cases hol : o.1 + 1 = 2 * m
              · rw [hol, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          exact Fin.ext (by omega)
        · have hje : j.1 = i.1 + 1 ∨ j.1 + 1 = i.1 := by
            rcases hj with h | h
            · left; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
            · right
              by_cases hjl : j.1 + 1 = 2 * m
              · rw [hjl, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          have hoe : o.1 = i.1 + 1 ∨ o.1 + 1 = i.1 := by
            rcases hoc with h | h
            · left; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
            · right
              by_cases hol : o.1 + 1 = 2 * m
              · rw [hol, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          exact Fin.ext (by omega)
  · rintro (rfl | rfl)
    · exact div2_eq_imp_cycRel hed.symm hene.symm
    · exact hoc

private lemma hasHamiltonDecomposition_of_switch_partition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3)
    (m : ℕ) (hm : 2 ≤ m) (φ : Fin (2 * m) ≃ V)
    (hcyc : ∀ i : Fin (2 * m), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
    (A : Finset ℕ)
    (hconn₁ : (SimpleGraph.fromRel (switchR1 G m φ A)).Connected)
    (hconn₂ : (SimpleGraph.fromRel (switchR2 G m φ A)).Connected) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  obtain ⟨τ, _, hτ_ne, hτ_ncyc, hτ_adj, hadj_iff⟩ := exists_chord_involution G m hm φ hr hcyc
  let H₁ := SimpleGraph.fromRel (switchR1 G m φ A)
  let H₂ := SimpleGraph.fromRel (switchR2 G m φ A)
  let P : SimpleGraph (Fin (2 * m) × Fin 2) := (G.comap φ) □ (⊤ : SimpleGraph (Fin 2))
  have hH1_iff : ∀ p q, H₁.Adj p q ↔ switchR1 G m φ A p q := by
    intro p q
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact switchR1_symm h
    · intro h
      exact ⟨fun heq => by subst heq; exact switchR1_irrefl hm p h, Or.inl h⟩
  have hH2_iff : ∀ p q, H₂.Adj p q ↔ switchR2 G m φ A p q := by
    intro p q
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact switchR2_symm h
    · intro h
      exact ⟨fun heq => by subst heq; exact switchR2_irrefl hm p h, Or.inl h⟩
  have hle₁ : H₁ ≤ P := by
    intro p q hpq
    rw [hH1_iff] at hpq
    rcases hpq with ⟨hp, hq, hc, _⟩ | ⟨hp, hq, ⟨ha, _⟩ | ⟨hd, hne, _⟩⟩ | ⟨h1, h2, _⟩
    · left; exact ⟨(hadj_iff p.1 q.1).mpr (Or.inl hc), by rw [hp, hq]⟩
    · left; exact ⟨ha, by rw [hp, hq]⟩
    · left; exact ⟨(hadj_iff p.1 q.1).mpr (Or.inl (div2_eq_imp_cycRel hd hne)), by rw [hp, hq]⟩
    · right; exact ⟨h2, h1⟩
  have hle₂ : H₂ ≤ P := by
    intro p q hpq
    rw [hH2_iff] at hpq
    rcases hpq with ⟨hp, hq, ⟨ha, _⟩ | ⟨hd, hne, _⟩⟩ | ⟨hp, hq, hc, _⟩ | ⟨h1, h2, _⟩
    · left; exact ⟨ha, by rw [hp, hq]⟩
    · left; exact ⟨(hadj_iff p.1 q.1).mpr (Or.inl (div2_eq_imp_cycRel hd hne)), by rw [hp, hq]⟩
    · left; exact ⟨(hadj_iff p.1 q.1).mpr (Or.inl hc), by rw [hp, hq]⟩
    · right; exact ⟨h2, h1⟩
  have hdisj : ∀ p q, ¬ (H₁.Adj p q ∧ H₂.Adj p q) := by
    intro p q ⟨h1, h2⟩
    rw [hH1_iff] at h1; rw [hH2_iff] at h2
    rcases h1 with ⟨hp1, hq1, hc1, hn1⟩ | ⟨hp1, hq1, ⟨_, hnc1⟩ | ⟨hd1, _, hna1⟩⟩ | ⟨h1a, h1b, ha1⟩ <;>
      rcases h2 with ⟨hp2, hq2, ⟨_, hnc2⟩ | ⟨hd2, _, ha2⟩⟩ | ⟨hp2, hq2, hc2, hn2⟩ | ⟨h2a, h2b, hna2⟩
    · exact hnc2 hc1
    · exact hn1 ⟨hd2, ha2⟩
    · simp_all
    · exact h2b (by rw [hp1, hq1])
    · simp_all
    · simp_all
    · exact hnc1 hc2
    · exact h2b (by rw [hp1, hq1])
    · simp_all
    · simp_all
    · exact hn2 ⟨hd1, hna1⟩
    · exact h2b (by rw [hp1, hq1])
    · exact h1b (by rw [hp2, hq2])
    · exact h1b (by rw [hp2, hq2])
    · exact h1b (by rw [hp2, hq2])
    · exact hna2 ha1
  have hcov : ∀ p q, P.Adj p q → H₁.Adj p q ∨ H₂.Adj p q := by
    intro p q hpq
    rw [hH1_iff, hH2_iff]
    rcases hpq with ⟨hadj, hb⟩ | ⟨hne, hi⟩
    · generalize hp2 : p.2 = b
      fin_cases b
      · have hp0 : p.2 = 0 := by simpa using hp2
        have hq0 : q.2 = 0 := by rw [← hb, hp0]
        by_cases hc : cycRel m p.1 q.1
        · by_cases hA : p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ∈ A
          · right; left; exact ⟨hp0, hq0, Or.inr ⟨hA.1, hadj.ne, hA.2⟩⟩
          · left; left; exact ⟨hp0, hq0, hc, hA⟩
        · right; left; exact ⟨hp0, hq0, Or.inl ⟨hadj, hc⟩⟩
      · have hp1 : p.2 = 1 := by simpa using hp2
        have hq1 : q.2 = 1 := by rw [← hb, hp1]
        by_cases hc : cycRel m p.1 q.1
        · by_cases hA : p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ∉ A
          · left; right; left; exact ⟨hp1, hq1, Or.inr ⟨hA.1, hadj.ne, hA.2⟩⟩
          · right; right; left; exact ⟨hp1, hq1, hc, hA⟩
        · left; right; left; exact ⟨hp1, hq1, Or.inl ⟨hadj, hc⟩⟩
    · by_cases hA : p.1.1 / 2 ∈ A
      · left; right; right; exact ⟨hi, hne, hA⟩
      · right; right; right; exact ⟨hi, hne, hA⟩
  -- Prove 2-regularity of H₁ and H₂
  have deg_of_two : ∀ (H : SimpleGraph (Fin (2 * m) × Fin 2)) [DecidableRel H.Adj]
      (p n₁ n₂ : Fin (2 * m) × Fin 2), n₁ ≠ n₂ →
      (∀ q, H.Adj p q ↔ q = n₁ ∨ q = n₂) → H.degree p = 2 := by
    intro H _ p n₁ n₂ hne hiff
    rw [← H.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset p = {n₁, n₂} := by
      ext q; simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact hiff q
    rw [hset, Finset.card_pair hne]
  have hreg₁ : H₁.IsRegularOfDegree 2 := by
    intro p
    obtain ⟨e, o, hed, hene, hoc, hod, hcyc_eq⟩ := cycRel_unique_partition hm p.1
    rcases p with ⟨i, b⟩
    fin_cases b
    · by_cases hA : i.1 / 2 ∈ A
      · refine deg_of_two H₁ (i, 0) (o, 0) (i, 1) (by simp) fun q => ?_
        rw [hH1_iff]; rcases q with ⟨j, c⟩; fin_cases c
        · simp [switchR1, hcyc_eq, hA]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact absurd hed.symm hnot
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hod.symm⟩
        · simp [switchR1, hA, eq_comm]
      · refine deg_of_two H₁ (i, 0) (e, 0) (o, 0) (by intro h; have h1 : e = o := congrArg Prod.fst h; exact hod (h1 ▸ hed)) fun q => ?_
        rw [hH1_iff]; rcases q with ⟨j, c⟩; fin_cases c
        · simp [switchR1, hcyc_eq, hA]
        · simp [switchR1, hA]
    · by_cases hA : i.1 / 2 ∈ A
      · refine deg_of_two H₁ (i, 1) (τ i, 1) (i, 0) (by simp) fun q => ?_
        rw [hH1_iff]; rcases q with ⟨j, c⟩; fin_cases c
        · simp [switchR1, hA, eq_comm]
        · simp only [Fin.mk_one, switchR1, hA, hadj_iff, Prod.mk.injEq, and_true, true_and, false_and, and_false,
            or_false, false_or, not_true_eq_false, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ne_eq]
          constructor
          · rintro ⟨hc | rfl, hnc⟩
            · exact absurd hc hnc
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hτ_ncyc i⟩
      · refine deg_of_two H₁ (i, 1) (τ i, 1) (e, 1)
          (by intro h; have h1 : τ i = e := congrArg Prod.fst h; exact hτ_ncyc i (h1 ▸ div2_eq_imp_cycRel hed.symm hene.symm)) fun q => ?_
        rw [hH1_iff]; rcases q with ⟨j, c⟩; fin_cases c
        · simp [switchR1, hA]
        · simp only [Fin.mk_one, switchR1, hA, hadj_iff, Prod.mk.injEq, and_true, true_and, false_and, and_false,
            or_false, false_or, not_true_eq_false, not_false_eq_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ne_eq]
          constructor
          · rintro (⟨hc | rfl, hnc⟩ | ⟨hd, hne⟩)
            · exact absurd hc hnc
            · exact Or.inl rfl
            · right
              have hje := (hcyc_eq j).mp (div2_eq_imp_cycRel hd hne)
              rcases hje with rfl | rfl
              · rfl
              · exact absurd hd.symm hod
          · rintro (rfl | rfl)
            · exact Or.inl ⟨Or.inr rfl, hτ_ncyc i⟩
            · exact Or.inr ⟨hed.symm, hene.symm⟩
  have hreg₂ : H₂.IsRegularOfDegree 2 := by
    intro p
    obtain ⟨e, o, hed, hene, hoc, hod, hcyc_eq⟩ := cycRel_unique_partition hm p.1
    rcases p with ⟨i, b⟩
    fin_cases b
    · by_cases hA : i.1 / 2 ∈ A
      · refine deg_of_two H₂ (i, 0) (τ i, 0) (e, 0)
          (by intro h; have h1 : τ i = e := congrArg Prod.fst h; exact hτ_ncyc i (h1 ▸ div2_eq_imp_cycRel hed.symm hene.symm)) fun q => ?_
        rw [hH2_iff]; rcases q with ⟨j, c⟩; fin_cases c
        · simp only [Fin.zero_eta, switchR2, hA, hadj_iff, Prod.mk.injEq, and_true, true_and, false_and, and_false,
            or_false, not_true_eq_false, not_false_eq_true, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ne_eq]
          constructor
          · rintro (⟨hc | rfl, hnc⟩ | ⟨hd, hne⟩)
            · exact absurd hc hnc
            · exact Or.inl rfl
            · right
              have hje := (hcyc_eq j).mp (div2_eq_imp_cycRel hd hne)
              rcases hje with rfl | rfl
              · rfl
              · exact absurd hd.symm hod
          · rintro (rfl | rfl)
            · exact Or.inl ⟨Or.inr rfl, hτ_ncyc i⟩
            · exact Or.inr ⟨hed.symm, hene.symm⟩
        · simp [switchR2, hA]
      · refine deg_of_two H₂ (i, 0) (τ i, 0) (i, 1) (by simp) fun q => ?_
        rw [hH2_iff]; rcases q with ⟨j, c⟩; fin_cases c
        · simp only [Fin.zero_eta, switchR2, hA, hadj_iff, Prod.mk.injEq, and_true, true_and, false_and, and_false,
            or_false, not_true_eq_false, not_false_eq_true, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ne_eq]
          constructor
          · rintro ⟨hc | rfl, hnc⟩
            · exact absurd hc hnc
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hτ_ncyc i⟩
        · simp [switchR2, hA, eq_comm]
    · by_cases hA : i.1 / 2 ∈ A
      · refine deg_of_two H₂ (i, 1) (e, 1) (o, 1)
          (by intro h; have h1 : e = o := congrArg Prod.fst h; exact hod (h1 ▸ hed)) fun q => ?_
        rw [hH2_iff]; rcases q with ⟨j, c⟩; fin_cases c
        · simp [switchR2, hA]
        · simp [switchR2, hcyc_eq, hA]
      · refine deg_of_two H₂ (i, 1) (o, 1) (i, 0) (by simp) fun q => ?_
        rw [hH2_iff]; rcases q with ⟨j, c⟩; fin_cases c
        · simp [switchR2, hA, eq_comm]
        · simp [switchR2, hcyc_eq, hA]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact absurd hed.symm hnot
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hod.symm⟩
  have hcardP : 3 ≤ Fintype.card (Fin (2 * m) × Fin 2) := by
    simp; omega
  have hdecP : HasHamiltonDecomposition P :=
    hasHamiltonDecomposition_of_two_factors P H₁ H₂ hcardP hle₁ hle₂ hdisj hcov hreg₁ hreg₂ hconn₁ hconn₂
  let iso : P ≃g (G □ (⊤ : SimpleGraph (Fin 2))) :=
    { toEquiv := Equiv.prodCongr φ (Equiv.refl (Fin 2))
      map_rel_iff' := by
        intro p q
        simp [P, SimpleGraph.boxProd_adj] }
  exact hasHamiltonDecomposition_of_iso iso hdecP

-- ============================================================================
-- Part 5: Unconditional resolution of order-4 (m = 2) and order-6 (m = 3)
-- ============================================================================

private lemma connected_of_reach_zero {W : Type*} [Fintype W] (H : SimpleGraph W)
    (w₀ : W) (h : ∀ w : W, H.Reachable w₀ w) : H.Connected :=
  haveI : Nonempty W := ⟨w₀⟩
  SimpleGraph.Connected.mk (fun u v => (h u).symm.trans (h v))

private lemma m2_prism_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hr : G.IsRegularOfDegree 3)
    (φ : Fin (2 * 2) ≃ V)
    (hcyc : ∀ i : Fin (2 * 2), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * 2), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨τ, _, hτ_ne, hτ_ncyc, _, hadj_iff⟩ := exists_chord_involution G 2 le_rfl φ hr hcyc
  have hτ : ∀ i : Fin 4, τ i = ⟨(i.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩ := by
    intro i
    have h1 := hτ_ne i
    have h2 := hτ_ncyc i
    unfold cycRel at h2
    fin_cases i <;> (generalize hti : τ _ = x; fin_cases x <;> simp_all)
  have hadj_concr : ∀ i j : Fin 4, G.Adj (φ i) (φ j) ↔ cycRel 2 i j ∨ j.1 = (i.1 + 2) % 4 := by
    intro i j
    rw [hadj_iff i j, hτ i, Fin.ext_iff]
  let A : Finset ℕ := {0}
  let H₁ := SimpleGraph.fromRel (switchR1 G 2 φ A)
  let H₂ := SimpleGraph.fromRel (switchR2 G 2 φ A)
  have hstep1 : ∀ p q : Fin 4 × Fin 2,
      ((p.2 = 0 ∧ q.2 = 0 ∧ cycRel 2 p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 = 0)) ∨
       (p.2 = 1 ∧ q.2 = 1 ∧ ((q.1.1 = (p.1.1 + 2) % 4 ∧ ¬ cycRel 2 p.1 q.1) ∨
         (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 ≠ 0))) ∨
       (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 = 0)) → H₁.Reachable p q := by
    intro p q h
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.fromRel_adj]
    have hr1 : switchR1 G 2 φ A p q := by
      simp only [switchR1, A, Finset.mem_singleton, hadj_concr]
      rcases h with h | ⟨hp, hq, ⟨h1, h2⟩ | h⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hp, hq, Or.inl ⟨Or.inr h1, h2⟩⟩)
      · exact Or.inr (Or.inl ⟨hp, hq, Or.inr h⟩)
      · exact Or.inr (Or.inr h)
    exact ⟨fun heq => by subst heq; exact switchR1_irrefl le_rfl p hr1, Or.inl hr1⟩
  have hstep2 : ∀ p q : Fin 4 × Fin 2,
      ((p.2 = 0 ∧ q.2 = 0 ∧ ((q.1.1 = (p.1.1 + 2) % 4 ∧ ¬ cycRel 2 p.1 q.1) ∨
         (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 = 0))) ∨
       (p.2 = 1 ∧ q.2 = 1 ∧ cycRel 2 p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ≠ 0)) ∨
       (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 ≠ 0)) → H₂.Reachable p q := by
    intro p q h
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.fromRel_adj]
    have hr2 : switchR2 G 2 φ A p q := by
      simp only [switchR2, A, Finset.mem_singleton, hadj_concr]
      rcases h with ⟨hp, hq, ⟨h1, h2⟩ | h⟩ | h | h
      · exact Or.inl ⟨hp, hq, Or.inl ⟨Or.inr h1, h2⟩⟩
      · exact Or.inl ⟨hp, hq, Or.inr h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    exact ⟨fun heq => by subst heq; exact switchR2_irrefl le_rfl p hr2, Or.inl hr2⟩
  have hconn₁ : H₁.Connected := by
    apply connected_of_reach_zero H₁ (0, 0)
    have r1 : H₁.Reachable (0, 0) (3, 0) := hstep1 _ _ (by decide)
    have r2 : H₁.Reachable (3, 0) (2, 0) := hstep1 _ _ (by decide)
    have r3 : H₁.Reachable (2, 0) (1, 0) := hstep1 _ _ (by decide)
    have r4 : H₁.Reachable (1, 0) (1, 1) := hstep1 _ _ (by decide)
    have r5 : H₁.Reachable (1, 1) (3, 1) := hstep1 _ _ (by decide)
    have r6 : H₁.Reachable (3, 1) (2, 1) := hstep1 _ _ (by decide)
    have r7 : H₁.Reachable (2, 1) (0, 1) := hstep1 _ _ (by decide)
    rintro ⟨i, b⟩
    fin_cases i <;> fin_cases b
    · exact SimpleGraph.Reachable.refl _
    · exact r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7)))))
    · exact r1.trans (r2.trans r3)
    · exact r1.trans (r2.trans (r3.trans r4))
    · exact r1.trans r2
    · exact r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6))))
    · exact r1
    · exact r1.trans (r2.trans (r3.trans (r4.trans r5)))
  have hconn₂ : H₂.Connected := by
    apply connected_of_reach_zero H₂ (0, 0)
    have r1 : H₂.Reachable (0, 0) (1, 0) := hstep2 _ _ (by decide)
    have r2 : H₂.Reachable (1, 0) (3, 0) := hstep2 _ _ (by decide)
    have r3 : H₂.Reachable (3, 0) (3, 1) := hstep2 _ _ (by decide)
    have r4 : H₂.Reachable (3, 1) (0, 1) := hstep2 _ _ (by decide)
    have r5 : H₂.Reachable (0, 1) (1, 1) := hstep2 _ _ (by decide)
    have r6 : H₂.Reachable (1, 1) (2, 1) := hstep2 _ _ (by decide)
    have r7 : H₂.Reachable (2, 1) (2, 0) := hstep2 _ _ (by decide)
    rintro ⟨i, b⟩
    fin_cases i <;> fin_cases b
    · exact SimpleGraph.Reachable.refl _
    · exact r1.trans (r2.trans (r3.trans r4))
    · exact r1
    · exact r1.trans (r2.trans (r3.trans (r4.trans r5)))
    · exact r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7)))))
    · exact r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6))))
    · exact r1.trans r2
    · exact r1.trans (r2.trans r3)
  exact hasHamiltonDecomposition_of_switch_partition G hr 2 le_rfl φ hcyc A hconn₁ hconn₂

private lemma m3_switch_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hr : G.IsRegularOfDegree 3)
    (φ : Fin (2 * 3) ≃ V)
    (hcyc : ∀ i : Fin (2 * 3), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * 3), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
    (τ₀ : Fin 6 → Fin 6) (hadj_concr : ∀ i j : Fin 6, G.Adj (φ i) (φ j) ↔ cycRel 3 i j ∨ j = τ₀ i)
    (a : ℕ)
    (L₁ L₂ : List (Fin 6 × Fin 2))
    (hL1_chain : L₁.IsChain (fun p q =>
      (p.2 = 0 ∧ q.2 = 0 ∧ cycRel 3 p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 = a)) ∨
      (p.2 = 1 ∧ q.2 = 1 ∧ ((q.1 = τ₀ p.1 ∧ ¬ cycRel 3 p.1 q.1) ∨
        (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 ≠ a))) ∨
      (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 = a)))
    (hL1_all : ∀ x : Fin 6 × Fin 2, x ∈ L₁)
    (hL2_chain : L₂.IsChain (fun p q =>
      (p.2 = 0 ∧ q.2 = 0 ∧ ((q.1 = τ₀ p.1 ∧ ¬ cycRel 3 p.1 q.1) ∨
        (p.1.1 / 2 = q.1.1 / 2 ∧ p.1 ≠ q.1 ∧ p.1.1 / 2 = a))) ∨
      (p.2 = 1 ∧ q.2 = 1 ∧ cycRel 3 p.1 q.1 ∧ ¬ (p.1.1 / 2 = q.1.1 / 2 ∧ p.1.1 / 2 ≠ a)) ∨
      (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.1 / 2 ≠ a)))
    (hL2_all : ∀ x : Fin 6 × Fin 2, x ∈ L₂) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  let A : Finset ℕ := {a}
  let H₁ := SimpleGraph.fromRel (switchR1 G 3 φ A)
  let H₂ := SimpleGraph.fromRel (switchR2 G 3 φ A)
  have conn_of_list : ∀ (H : SimpleGraph (Fin 6 × Fin 2)) (L : List (Fin 6 × Fin 2)),
      L.IsChain H.Adj → (∀ x, x ∈ L) → H.Connected := by
    intro H L hch hall
    have hne : L ≠ [] := fun h => by have := hall (0, 0); rw [h] at this; simp at this
    obtain ⟨x₀, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine connected_of_reach_zero H x₀ (fun w => ?_)
    have hw := hall w
    have aux : ∀ (l : List (Fin 6 × Fin 2)) (u : Fin 6 × Fin 2),
        (u :: l).IsChain H.Adj → w ∈ u :: l → H.Reachable u w := by
      intro l
      induction l with
      | nil =>
        intro u _ hmem
        simp at hmem; subst hmem; exact SimpleGraph.Reachable.refl _
      | cons y ys ih =>
        intro u hcl hmem
        rw [List.isChain_cons_cons] at hcl
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact SimpleGraph.Reachable.refl _
        · exact (SimpleGraph.Adj.reachable hcl.1).trans (ih y hcl.2 hmem')
    exact aux xs x₀ hch hw
  have hconn₁ : H₁.Connected := by
    refine conn_of_list H₁ L₁ (hL1_chain.imp fun p q h => ?_) hL1_all
    rw [SimpleGraph.fromRel_adj]
    have hr1 : switchR1 G 3 φ A p q := by
      simp only [switchR1, A, Finset.mem_singleton, hadj_concr]
      rcases h with h | ⟨hp, hq, ⟨h1, h2⟩ | h⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hp, hq, Or.inl ⟨Or.inr h1, h2⟩⟩)
      · exact Or.inr (Or.inl ⟨hp, hq, Or.inr h⟩)
      · exact Or.inr (Or.inr h)
    exact ⟨fun heq => by subst heq; exact switchR1_irrefl (by decide : 2 ≤ 3) p hr1, Or.inl hr1⟩
  have hconn₂ : H₂.Connected := by
    refine conn_of_list H₂ L₂ (hL2_chain.imp fun p q h => ?_) hL2_all
    rw [SimpleGraph.fromRel_adj]
    have hr2 : switchR2 G 3 φ A p q := by
      simp only [switchR2, A, Finset.mem_singleton, hadj_concr]
      rcases h with ⟨hp, hq, ⟨h1, h2⟩ | h⟩ | h | h
      · exact Or.inl ⟨hp, hq, Or.inl ⟨Or.inr h1, h2⟩⟩
      · exact Or.inl ⟨hp, hq, Or.inr h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    exact ⟨fun heq => by subst heq; exact switchR2_irrefl (by decide : 2 ≤ 3) p hr2, Or.inl hr2⟩
  exact hasHamiltonDecomposition_of_switch_partition G hr 3 (by omega) φ hcyc A hconn₁ hconn₂

private def k33Cycle1 : List (Fin 6 × Fin 2) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0),
   (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1)]

private def k33Cycle2 : List (Fin 6 × Fin 2) :=
  [(0, 0), (5, 0), (2, 0), (2, 1), (1, 1), (1, 0),
   (4, 0), (4, 1), (5, 1), (0, 1), (3, 1), (3, 0)]

private def cycListAdj (L : List (Fin 6 × Fin 2)) (p q : Fin 6 × Fin 2) : Bool :=
  (List.range 12).any fun k =>
    let u := L.getD k (0, 0)
    let v := L.getD ((k + 1) % 12) (0, 0)
    (p == u && q == v) || (p == v && q == u)

private lemma k33_prism_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : Fin (2 * 3) ≃ V)
    (hadj_concr : ∀ i j : Fin 6, G.Adj (φ i) (φ j) ↔ cycRel 3 i j ∨ j.1 = (i.1 + 3) % 6) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  let P : SimpleGraph (Fin 6 × Fin 2) := (G.comap φ) □ (⊤ : SimpleGraph (Fin 2))
  let H₁ : SimpleGraph (Fin 6 × Fin 2) := SimpleGraph.fromRel (fun p q => cycListAdj k33Cycle1 p q = true)
  let H₂ : SimpleGraph (Fin 6 × Fin 2) := SimpleGraph.fromRel (fun p q => cycListAdj k33Cycle2 p q = true)
  have hH1_iff : ∀ p q, H₁.Adj p q ↔ cycListAdj k33Cycle1 p q = true := by
    intro p q; rw [SimpleGraph.fromRel_adj]
    revert p q; decide +kernel
  have hH2_iff : ∀ p q, H₂.Adj p q ↔ cycListAdj k33Cycle2 p q = true := by
    intro p q; rw [SimpleGraph.fromRel_adj]
    revert p q; decide +kernel
  have hP_iff : ∀ p q : Fin 6 × Fin 2, P.Adj p q ↔
      ((cycRel 3 p.1 q.1 ∨ q.1.1 = (p.1.1 + 3) % 6) ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) := by
    intro p q
    simp only [P, SimpleGraph.boxProd_adj, SimpleGraph.comap_adj, hadj_concr, SimpleGraph.top_adj]
    tauto
  have hle₁ : H₁ ≤ P := by
    intro p q h; rw [hH1_iff] at h; rw [hP_iff]
    revert p q h; decide +kernel
  have hle₂ : H₂ ≤ P := by
    intro p q h; rw [hH2_iff] at h; rw [hP_iff]
    revert p q h; decide +kernel
  have hdisj : ∀ p q, ¬ (H₁.Adj p q ∧ H₂.Adj p q) := by
    intro p q; rw [hH1_iff, hH2_iff]
    revert p q; decide +kernel
  have hcov : ∀ p q, P.Adj p q → H₁.Adj p q ∨ H₂.Adj p q := by
    intro p q; rw [hP_iff, hH1_iff, hH2_iff]
    revert p q; decide +kernel
  have hreg₁ : H₁.IsRegularOfDegree 2 := by
    intro p
    rw [← H₁.card_neighborFinset_eq_degree]
    have hset : H₁.neighborFinset p = Finset.univ.filter (fun q => cycListAdj k33Cycle1 p q = true) := by
      ext q; simp [H₁.mem_neighborFinset, hH1_iff]
    rw [hset]; revert p; decide +kernel
  have hreg₂ : H₂.IsRegularOfDegree 2 := by
    intro p
    rw [← H₂.card_neighborFinset_eq_degree]
    have hset : H₂.neighborFinset p = Finset.univ.filter (fun q => cycListAdj k33Cycle2 p q = true) := by
      ext q; simp [H₂.mem_neighborFinset, hH2_iff]
    rw [hset]; revert p; decide +kernel
  have conn_of_list : ∀ (H : SimpleGraph (Fin 6 × Fin 2)) (L : List (Fin 6 × Fin 2)),
      L.IsChain H.Adj → (∀ x, x ∈ L) → H.Connected := by
    intro H L hch hall
    have hne : L ≠ [] := fun h => by have := hall (0, 0); rw [h] at this; simp at this
    obtain ⟨x₀, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine connected_of_reach_zero H x₀ (fun w => ?_)
    have aux : ∀ (l : List (Fin 6 × Fin 2)) (u : Fin 6 × Fin 2),
        (u :: l).IsChain H.Adj → w ∈ u :: l → H.Reachable u w := by
      intro l
      induction l with
      | nil => intro u _ hm; simp at hm; subst hm; exact SimpleGraph.Reachable.refl _
      | cons y ys ih =>
        intro u hcl hm
        rw [List.isChain_cons_cons] at hcl
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact SimpleGraph.Reachable.refl _
        · exact (SimpleGraph.Adj.reachable hcl.1).trans (ih y hcl.2 hm')
    exact aux xs x₀ hch (hall w)
  have hconn₁ : H₁.Connected := by
    refine conn_of_list H₁ k33Cycle1 ?_ (by decide +kernel)
    have hch : k33Cycle1.IsChain (fun p q => cycListAdj k33Cycle1 p q = true) := by decide +kernel
    exact hch.imp (fun p q h => (hH1_iff p q).mpr h)
  have hconn₂ : H₂.Connected := by
    refine conn_of_list H₂ k33Cycle2 ?_ (by decide +kernel)
    have hch : k33Cycle2.IsChain (fun p q => cycListAdj k33Cycle2 p q = true) := by decide +kernel
    exact hch.imp (fun p q h => (hH2_iff p q).mpr h)
  have hdecP : HasHamiltonDecomposition P :=
    hasHamiltonDecomposition_of_two_factors P H₁ H₂ (by decide) hle₁ hle₂ hdisj hcov hreg₁ hreg₂ hconn₁ hconn₂
  let iso : P ≃g (G □ (⊤ : SimpleGraph (Fin 2))) :=
    { toEquiv := Equiv.prodCongr φ (Equiv.refl (Fin 2))
      map_rel_iff' := by intro p q; simp [P, SimpleGraph.boxProd_adj] }
  exact hasHamiltonDecomposition_of_iso iso hdecP

private lemma m3_prism_decomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hr : G.IsRegularOfDegree 3)
    (φ : Fin (2 * 3) ≃ V)
    (hcyc : ∀ i : Fin (2 * 3), G.Adj (φ i) (φ ⟨(i.1 + 1) % (2 * 3), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨τ, hτ_inv, hτ_ne, hτ_ncyc, _, hadj_iff⟩ := exists_chord_involution G 3 (by omega) φ hr hcyc
  -- Classify the 4 valid chord involutions on Fin 6
  have h0_cases : τ 0 = 2 ∨ τ 0 = 3 ∨ τ 0 = 4 := by
    have hne := hτ_ne 0; have hnc := hτ_ncyc 0; unfold cycRel at hnc
    generalize ht0 : τ 0 = x; fin_cases x <;> simp_all
  rcases h0_cases with ht0 | ht0 | ht0
  · -- Case T1: τ 0 = 2 => τ 2 = 0, τ 1 = 4, τ 4 = 1, τ 3 = 5, τ 5 = 3
    have ht2 : τ 2 = 0 := by rw [← ht0, hτ_inv]
    have ht1 : τ 1 = 4 := by
      have hne := hτ_ne 1; have hnc := hτ_ncyc 1; unfold cycRel at hnc
      have hinj : ∀ x, τ 1 = x → τ x = 1 := fun x hx => by rw [← hx, hτ_inv]
      generalize h : τ 1 = x; fin_cases x <;> try simp_all
      · -- τ 1 = 3, τ 3 = 1 => τ 4 cannot be any vertex in Fin 6
        have hne4 := hτ_ne 4; have hnc4 := hτ_ncyc 4
        have hinj4 : ∀ y, τ 4 = y → τ y = 4 := fun y hy => by rw [← hy, hτ_inv]
        generalize h4 : τ 4 = y; fin_cases y <;> simp_all
      · -- τ 1 = 5, τ 5 = 1 => τ 3 cannot be any vertex in Fin 6
        have hne3 := hτ_ne 3; have hnc3 := hτ_ncyc 3
        have hinj3 : ∀ y, τ 3 = y → τ y = 3 := fun y hy => by rw [← hy, hτ_inv]
        generalize h3 : τ 3 = y; fin_cases y <;> simp_all
    have ht4 : τ 4 = 1 := by rw [← ht1, hτ_inv]
    have ht3 : τ 3 = 5 := by
      have hne := hτ_ne 3; have hnc := hτ_ncyc 3; unfold cycRel at hnc
      have hinj : ∀ x, τ 3 = x → τ x = 3 := fun x hx => by rw [← hx, hτ_inv]
      generalize h : τ 3 = x; fin_cases x <;> simp_all
    have ht5 : τ 5 = 3 := by rw [← ht3, hτ_inv]
    let τ₁ : Fin 6 → Fin 6 := ![2, 4, 0, 5, 1, 3]
    have hτ_eq : ∀ i, τ i = τ₁ i := by intro i; fin_cases i <;> simp [τ₁, ht0, ht1, ht2, ht3, ht4, ht5]
    refine m3_switch_connected G hr φ hcyc τ₁ (fun i j => by rw [hadj_iff, hτ_eq]) 0
      [(0, 0), (0, 1), (2, 1), (3, 1), (5, 1), (4, 1), (1, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)]
      [(0, 0), (1, 0), (4, 0), (4, 1), (3, 1), (3, 0), (5, 0), (5, 1), (0, 1), (1, 1), (2, 1), (2, 0)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · -- Case τ 0 = 3 => either τ 1 = 4 (K33) or τ 1 = 5 (T3)
    have ht3 : τ 3 = 0 := by rw [← ht0, hτ_inv]
    have ht1_cases : τ 1 = 4 ∨ τ 1 = 5 := by
      have hne := hτ_ne 1; have hnc := hτ_ncyc 1; unfold cycRel at hnc
      have hinj : ∀ x, τ 1 = x → τ x = 1 := fun x hx => by rw [← hx, hτ_inv]
      generalize h : τ 1 = x; fin_cases x <;> simp_all
    rcases ht1_cases with ht1 | ht1
    · -- K33: τ = ![3, 4, 5, 0, 1, 2]
      have ht4 : τ 4 = 1 := by rw [← ht1, hτ_inv]
      have ht2 : τ 2 = 5 := by
        have hne := hτ_ne 2; have hnc := hτ_ncyc 2; unfold cycRel at hnc
        have hinj : ∀ x, τ 2 = x → τ x = 2 := fun x hx => by rw [← hx, hτ_inv]
        generalize h : τ 2 = x; fin_cases x <;> simp_all
      have ht5 : τ 5 = 2 := by rw [← ht2, hτ_inv]
      have hτ_eq : ∀ i : Fin 6, (τ i).1 = (i.1 + 3) % 6 := by
        intro i; fin_cases i <;> simp [ht0, ht1, ht2, ht3, ht4, ht5]
      exact k33_prism_decomp G φ (fun i j => by rw [hadj_iff, Fin.ext_iff, hτ_eq])
    · -- T3: τ = ![3, 5, 4, 0, 2, 1]
      have ht5 : τ 5 = 1 := by rw [← ht1, hτ_inv]
      have ht2 : τ 2 = 4 := by
        have hne := hτ_ne 2; have hnc := hτ_ncyc 2; unfold cycRel at hnc
        have hinj : ∀ x, τ 2 = x → τ x = 2 := fun x hx => by rw [← hx, hτ_inv]
        generalize h : τ 2 = x; fin_cases x <;> simp_all
      have ht4 : τ 4 = 2 := by rw [← ht2, hτ_inv]
      let τ₃ : Fin 6 → Fin 6 := ![3, 5, 4, 0, 2, 1]
      have hτ_eq : ∀ i, τ i = τ₃ i := by intro i; fin_cases i <;> simp [τ₃, ht0, ht1, ht2, ht3, ht4, ht5]
      refine m3_switch_connected G hr φ hcyc τ₃ (fun i j => by rw [hadj_iff, hτ_eq]) 0
        [(0, 0), (0, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)]
        [(0, 0), (1, 0), (5, 0), (5, 1), (0, 1), (1, 1), (2, 1), (2, 0), (4, 0), (4, 1), (3, 1), (3, 0)]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · -- Case T2: τ 0 = 4 => τ 4 = 0, τ 1 = 3, τ 3 = 1, τ 2 = 5, τ 5 = 2
    have ht4 : τ 4 = 0 := by rw [← ht0, hτ_inv]
    have ht1 : τ 1 = 3 := by
      have hne := hτ_ne 1; have hnc := hτ_ncyc 1; unfold cycRel at hnc
      have hinj : ∀ x, τ 1 = x → τ x = 1 := fun x hx => by rw [← hx, hτ_inv]
      generalize h : τ 1 = x; fin_cases x <;> try simp_all
      -- Case τ 1 = 5, τ 5 = 1: then τ 2 cannot be any vertex in Fin 6
      have hne2 := hτ_ne 2; have hnc2 := hτ_ncyc 2
      have hinj2 : ∀ y, τ 2 = y → τ y = 2 := fun y hy => by rw [← hy, hτ_inv]
      generalize h2 : τ 2 = y; fin_cases y <;> simp_all
    have ht3 : τ 3 = 1 := by rw [← ht1, hτ_inv]
    have ht2 : τ 2 = 5 := by
      have hne := hτ_ne 2; have hnc := hτ_ncyc 2; unfold cycRel at hnc
      have hinj : ∀ x, τ 2 = x → τ x = 2 := fun x hx => by rw [← hx, hτ_inv]
      generalize h : τ 2 = x; fin_cases x <;> simp_all
    have ht5 : τ 5 = 2 := by rw [← ht2, hτ_inv]
    let τ₂ : Fin 6 → Fin 6 := ![4, 3, 5, 1, 0, 2]
    have hτ_eq : ∀ i, τ i = τ₂ i := by intro i; fin_cases i <;> simp [τ₂, ht0, ht1, ht2, ht3, ht4, ht5]
    refine m3_switch_connected G hr φ hcyc τ₂ (fun i j => by rw [hadj_iff, hτ_eq]) 1
      [(0, 0), (1, 0), (2, 0), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 0), (4, 0), (5, 0)]
      [(0, 0), (0, 1), (5, 1), (5, 0), (2, 0), (3, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (4, 0)]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- ============================================================================
-- Part 6: Main reduction theorem
-- ============================================================================

theorem main : H1 → H2 →
    OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1.H1 := by
  intro h1 h2 V _ _ G _ hc hr hp hh
  obtain ⟨m, hm, hcard⟩ := exists_half_card G hc hr
  obtain ⟨φ, hcyc⟩ := exists_cycle_equiv G m hm hcard hh
  by_cases hm2 : m = 2
  · subst hm2
    exact m2_prism_decomp G hr φ hcyc
  · by_cases hm3 : m = 3
    · subst hm3
      exact m3_prism_decomp G hr φ hcyc
    · have hcard8 : 8 ≤ Fintype.card V := by omega
      by_cases hsw : ∃ (m' : ℕ) (φ' : Fin (2 * m') ≃ V)
          (_ : ∀ i : Fin (2 * m'), G.Adj (φ' i) (φ' ⟨(i.1 + 1) % (2 * m'), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
          (A : Finset ℕ),
          (SimpleGraph.fromRel (switchR1 G m' φ' A)).Connected ∧
          (SimpleGraph.fromRel (switchR2 G m' φ' A)).Connected
      · obtain ⟨m', φ', hcyc', A, hc1, hc2⟩ := hsw
        have hm' : 2 ≤ m' := by
          have := Fintype.card_congr φ'
          simp at this
          omega
        exact hasHamiltonDecomposition_of_switch_partition G hr m' hm' φ' hcyc' A hc1 hc2
      · push Not at hsw
        by_cases hbip : G.Colorable 2
        · exact h1 V G hc hr hp hh hcard8 hbip (fun m' φ' hcyc' A ⟨hc1, hc2⟩ => hsw m' φ' hcyc' A hc1 hc2)
        · exact h2 V G hc hr hp hh hcard8 hbip (fun m' φ' hcyc' A ⟨hc1, hc2⟩ => hsw m' φ' hcyc' A hc1 hc2)

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2
