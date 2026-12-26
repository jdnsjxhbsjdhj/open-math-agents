import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1

-- Credit: @drdedge
-- Source: https://arxiv.org/abs/2612.04745, Question 7.1 at degree three.
-- Source: https://github.com/bigdog69-lab/open-math-agents/blob/8ede9e1b6b8698614200f8037f4e22609429ccd8/research/chemistry/cubic/proof.md
-- Source: https://github.com/the-omega-institute/trureturing/blob/2cb53e71c82a3c708e4c739a09ba210ec474998e/Problems/prizmic-2026-question-7-1-cubic-order-40.md

/- Use closed-ball counts to penalize far-apart vertices. At small
orders compare the resulting lower bounds to explicit cubic graphs,
certified below by the kernel using their adjacency tables. -/

namespace OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1

open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private lemma predecessor (h : G.Connected) (v x : Fin n) {k : ℕ}
    (hx : G.dist v x = k + 1) : ∃ y, G.Adj x y ∧ G.dist v y = k := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist x v
  rw [SimpleGraph.dist_comm, hx] at hp
  cases p with
  | nil => simp at hp
  | @cons x y v e q =>
    refine ⟨y, e, ?_⟩
    rw [Walk.length_cons] at hp
    have hl := dist_le q
    rw [SimpleGraph.dist_comm] at hl
    have hu := h.dist_triangle (u := v) (v := y) (w := x)
    rw [dist_eq_one_iff_adj.mpr e.symm] at hu
    omega

/-- After the first step each vertex has at most two forward neighbours.
Summing two successive shell bounds controls the growth of a closed ball. -/
private lemma ball_growth (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r+1} + 2 ≤ 2 * (#{w | G.dist v w ≤ r} + 2) ∧
    #{w | G.dist v w ≤ r+1+1} + 2 * #{w | G.dist v w ≤ r} ≤
      3 * #{w | G.dist v w ≤ r+1} := by
  classical
  let B := fun i => univ.filter fun w => G.dist v w ≤ i
  let S := fun i => univ.filter fun w => G.dist v w = i
  have decomp (i : ℕ) : #(B i) + #(S (i+1)) = #(B (i+1)) := by
    have he := card_filter_add_card_filter_not (s := B (i+1)) (fun w => G.dist v w ≤ i)
    have h₁ : (B (i+1)).filter (fun w => G.dist v w ≤ i) = B i := by
      ext w
      simp only [B, mem_filter, mem_univ, true_and]
      omega
    have h₂ : (B (i+1)).filter (fun w => ¬G.dist v w ≤ i) = S (i+1) := by
      ext w
      simp only [B, S, mem_filter, mem_univ, true_and]
      omega
    rw [h₁, h₂] at he
    exact he
  have grow (k : ℕ) : #(S (k+1+1)) ≤ 2 * #(S (k+1)) := by
    let F := fun x => (G.neighborFinset x).filter fun y => G.dist v y = k+1+1
    have sub : S (k+1+1) ⊆ (S (k+1)).biUnion F := by
      intro y hy
      have dy := (mem_filter.mp hy).2
      obtain ⟨x, e, hx⟩ := predecessor h.1 v y dy
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr e.symm, dy⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _x ∈ S (k+1), 2 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨z, e, hz⟩ := predecessor h.1 v x (mem_filter.mp hx).2
        have strict : F x ⊂ G.neighborFinset x := by
          refine (ssubset_iff_of_subset (filter_subset _ _)).mpr
            ⟨z, (G.mem_neighborFinset x z).mpr e, ?_⟩
          intro hmem
          have := (mem_filter.mp hmem).2
          omega
        have ht := card_lt_card strict
        rw [card_neighborFinset_eq_degree, h.2] at ht
        exact Nat.le_of_lt_succ ht
      _ = _ := by simp [Nat.mul_comm]
  have step (i : ℕ) : #(B (i+1+1)) + 2 * #(B i) ≤ 3 * #(B (i+1)) := by
    have h₁ := decomp i
    have h₂ := decomp (i+1)
    have h₃ := grow i
    omega
  refine ⟨?_, step r⟩
  change #(B (r+1)) + 2 ≤ 2 * (#(B r) + 2)
  induction r with
  | zero =>
    have hb : B 0 = {v} := by ext w; simp [B, h.1.dist_eq_zero_iff, eq_comm]
    have hs : S 1 = G.neighborFinset v := by ext w; simp [S, dist_eq_one_iff_adj]
    rw [← decomp, hb, hs, card_neighborFinset_eq_degree, h.2, card_singleton]
  | succ r ih =>
    have := step r
    omega

private lemma ball_step (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r+1} + 2 ≤ 2 * (#{w | G.dist v w ≤ r} + 2) :=
  (ball_growth h v r).1

private lemma ball_cap (h : ConnCubic G) (v : Fin n) (r : ℕ) :
    #{w | G.dist v w ≤ r} + 2 ≤ 3 * 2^r := by
  induction r with
  | zero =>
    have he : (univ.filter fun w => G.dist v w ≤ 0) = {v} := by
      ext w
      simp [h.1.dist_eq_zero_iff, eq_comm]
    rw [he, card_singleton]
    exact le_rfl
  | succ r ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact (ball_step h v r).trans (by omega)


/-- Reverse the direction of summation across a cut. The two sets
need not be disjoint, so this also counts edges within a shell. -/
private lemma reverse_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S T : Finset (Fin n)) (w : Fin n → ℕ) :
    (∑ u ∈ S, ∑ v ∈ T ∩ G.neighborFinset u, w v) =
      ∑ v ∈ T, #(S ∩ G.neighborFinset v) * w v := by
  have eq (U : Finset (Fin n)) (x : Fin n) :
      U ∩ G.neighborFinset x = U.filter (fun y => G.Adj x y) := by
    ext y
    simp
  simp_rw [eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have eq' (u : Fin n) : (if G.Adj u v then w v else 0) =
      if G.Adj v u then w v else 0 := if_congr (G.adj_comm u v) rfl rfl
  simp_rw [eq', ← sum_filter]
  simp

private lemma covered_by {α : Type*} [DecidableEq α] (T : Finset α)
    (S : Finset (Fin n)) (F : Fin n → Finset α)
    (h : ∀ a ∈ T, ∃ i ∈ S, a ∈ F i) : #T ≤ ∑ u ∈ S, #(F u) := by
  have sub : T ⊆ S.biUnion F := fun _ ha => mem_biUnion.mpr (h _ ha)
  exact (card_le_card sub).trans card_biUnion_le

/-- p,h,f count edges to the preceding, current and next shell.
T is the sum of the parents' potentials. -/
private lemma forward_step (p h f m T : ℕ) (hp : 1 ≤ p) (hd : p+h+f=3)
    (hT : p ≤ T) (hm : m ≤ T) :
    f * (T + 2*(p-1)) + h*m ≤ 2*T := by
  have extra : f * (2*(p-1)) ≤ (p-1)*T := by
    by_cases he : p = 1
    · simp [he]
    rw [← Nat.mul_assoc, Nat.mul_comm _ (p-1)]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add]
  refine (Nat.add_le_add (Nat.add_le_add_left extra _) (Nat.mul_le_mul_left h hm)).trans ?_
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- In one shell, a path from a neighbour of the root can either be
shortest or use one lateral edge. The potential charges two extra units
for every additional possible start of a shortest path. -/
private lemma propagate [DecidableRel G.Adj] (P C F : Finset (Fin n))
    (m b M B : Fin n → ℕ)
    (prior : ∀ v ∈ P, 1 ≤ m v ∧ m v ≤ b v)
    (split : ∀ u ∈ C, 1 ≤ #(P ∩ G.neighborFinset u) ∧
      #(P ∩ G.neighborFinset u) + #(C ∩ G.neighborFinset u) +
        #(F ∩ G.neighborFinset u) = 3)
    (short : ∀ u ∈ C, 1 ≤ M u ∧ M u ≤ ∑ v ∈ P ∩ G.neighborFinset u, m v)
    (near : ∀ u ∈ C, B u ≤ (∑ v ∈ P ∩ G.neighborFinset u, b v) +
      ∑ v ∈ C ∩ G.neighborFinset u, M v) :
    (∑ u ∈ C, #(F ∩ G.neighborFinset u) * (B u + 2*(M u-1))) ≤
    2 * ∑ v ∈ P, #(C ∩ G.neighborFinset v) * (b v + 2*(m v-1)) := by
  let L := fun v => b v + 2*(m v-1)
  let T := fun u => ∑ v ∈ P ∩ G.neighborFinset u, L v
  let E := fun u => ∑ v ∈ C ∩ G.neighborFinset u, M v
  let h := fun u => #(C ∩ G.neighborFinset u)
  let f := fun u => #(F ∩ G.neighborFinset u)
  have point (u : Fin n) (hu : u ∈ C) :
      f u * (B u + 2*(M u-1)) + h u * M u ≤ 2 * T u + E u := by
    obtain ⟨hp,hd⟩ := split u hu
    let s := P ∩ G.neighborFinset u
    have hmv : #s ≤ ∑ v ∈ s, m v := by
      simpa using (sum_le_sum (s := s) (f := fun _ => 1)
        (g := m) fun v hv => (prior v (mem_inter.mp hv).1).1)
    have hml : (∑ v ∈ s, m v) ≤ T u :=
      sum_le_sum fun v hv => (prior v (mem_inter.mp hv).1).2.trans (Nat.le_add_right _ _)
    have heq : T u + 2 * #s = (∑ v ∈ s, b v) + 2 * ∑ v ∈ s, m v := by
      have hs : (∑ _v ∈ s, (2:ℕ)) = 2 * #s := by simp [Nat.mul_comm]
      change (∑ v ∈ s, L v) + _ = _
      rw [← hs, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have := (prior v (mem_inter.mp hv).1).1
      unfold L
      omega
    have hx := short u hu
    have hb := near u hu
    have hk := forward_step #s (h u) (f u) (M u) (T u) hp hd (hmv.trans hml) (hx.2.trans hml)
    have hcost : B u + 2*(M u-1) ≤ T u + 2*(#s-1) + E u := by
      change B u ≤ (∑ v ∈ s, b v) + E u at hb
      change 1 ≤ M u ∧ M u ≤ ∑ v ∈ s, m v at hx
      change 1 ≤ #s at hp
      omega
    have extra : f u * E u ≤ E u := by
      by_cases empty : C ∩ G.neighborFinset u = ∅
      · simp [E, empty]
      · have := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
        exact (Nat.mul_le_mul_right (E u) (show f u ≤ 1 by unfold f; omega)).trans_eq (one_mul _)
    have bound := Nat.mul_le_mul_left (f u) hcost
    rw [Nat.mul_add _ _ (E u)] at bound
    clear * - hk bound extra
    omega
  have ht : (∑ u ∈ C, T u) = ∑ v ∈ P, #(C ∩ G.neighborFinset v) * L v :=
    reverse_edges G C P L
  have hs : (∑ u ∈ C, E u) = ∑ v ∈ C, h v * M v := reverse_edges G C C M
  have hsum := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ht, hs] at hsum
  exact Nat.le_of_add_le_add_right hsum

/-- Count all starts that can reach the last layer in at most r steps,
and all starts that can reach the next layer in exactly r steps. -/
private lemma last_step [DecidableRel G.Adj] (P C F : Finset (Fin n))
    (m b M B W : Fin n → ℕ)
    (prior : ∀ v ∈ P, 1 ≤ m v ∧ m v ≤ b v)
    (split : ∀ u ∈ C, 1 ≤ #(P ∩ G.neighborFinset u) ∧
      #(P ∩ G.neighborFinset u) + #(C ∩ G.neighborFinset u) +
        #(F ∩ G.neighborFinset u) = 3)
    (short : ∀ u ∈ C, 1 ≤ M u ∧ M u ≤ ∑ v ∈ P ∩ G.neighborFinset u, m v)
    (near : ∀ u ∈ C, B u ≤ (∑ v ∈ P ∩ G.neighborFinset u, b v) +
      ∑ v ∈ C ∩ G.neighborFinset u, M v)
    (far : ∀ z ∈ F, 1 ≤ W z ∧ W z ≤ ∑ v ∈ C ∩ G.neighborFinset z, M v) :
    (∑ u ∈ C, B u) + (∑ z ∈ F, W z) ≤ 2 * #C +
      ∑ v ∈ P, #(C ∩ G.neighborFinset v) * (b v + 2*(m v-1)) := by
  let L := fun v => b v + 2*(m v-1)
  let E := fun u => ∑ v ∈ C ∩ G.neighborFinset u, M v
  let h := fun u => #(C ∩ G.neighborFinset u)
  let f := fun u => #(F ∩ G.neighborFinset u)
  have point (u : Fin n) (hu : u ∈ C) :
      B u + f u * M u + h u * M u ≤ 2 + (∑ v ∈ P ∩ G.neighborFinset u, L v) + E u := by
    obtain ⟨hp,hd⟩ := split u hu
    let s := P ∩ G.neighborFinset u
    change 1 ≤ #s at hp
    change #s + h u + f u = 3 at hd
    have heq : (∑ v ∈ s, L v) + 2 * #s = (∑ v ∈ s, b v) + 2 * ∑ v ∈ s, m v := by
      have hs : (∑ _v ∈ s, (2:ℕ)) = 2 * #s := by simp [Nat.mul_comm]
      rw [← hs, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have := (prior v (mem_inter.mp hv).1).1
      unfold L
      omega
    have hmv : #s ≤ ∑ v ∈ s, m v := by
      simpa using (sum_le_sum (s := s) (f := fun _ => 1)
        (g := m) fun v hv => (prior v (mem_inter.mp hv).1).1)
    have hb : B u ≤ (∑ v ∈ s, b v) + E u := near u hu
    have hm : M u ≤ ∑ v ∈ s, m v := (short u hu).2
    change _ ≤ 2 + (∑ v ∈ s, L v) + E u
    rw [Nat.add_assoc (B u), ← Nat.add_mul, show f u + h u = 3 - #s by omega]
    have : #s = 1 ∨ #s = 2 ∨ #s = 3 := by omega
    rcases this with e | e | e <;> rw [e] <;> omega
  have hf : (∑ z ∈ F, W z) ≤ ∑ u ∈ C, f u * M u :=
    (sum_le_sum fun z hz => (far z hz).2).trans_eq (reverse_edges G F C M)
  have hsum := sum_le_sum point
  have hs : (∑ u ∈ C, E u) = ∑ v ∈ C, h v * M v := reverse_edges G C C M
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_const, smul_eq_mul, Nat.mul_comm _ 2, reverse_edges G C P L, hs] at hsum
  exact (Nat.add_le_add_left hf _).trans (Nat.le_of_add_le_add_right hsum)

/-- Every edge joins consecutive levels or stays within a level. -/
private lemma adjacent_levels (hc : G.Connected) (x : Fin n) {u v : Fin n} (e : G.Adj u v) :
    G.dist x v ≤ G.dist x u + 1 ∧ G.dist x u ≤ G.dist x v + 1 := by
  constructor
  · simpa only [dist_eq_one_iff_adj.mpr e] using hc.dist_triangle (u := x) (v := u) (w := v)
  · simpa only [dist_eq_one_iff_adj.mpr e.symm] using hc.dist_triangle (u := x) (v := v) (w := u)

/-- Split the three neighbours into parents, peers and successors. -/
private lemma count_shells (hg : ConnCubic G) (x u : Fin n)
    (S : ℕ → Finset (Fin n)) (hs : ∀ i v, v ∈ S i ↔ G.dist x v = i)
    (i : ℕ) (hu : u ∈ S (i+1)) :
    1 ≤ #(S i ∩ G.neighborFinset u) ∧
      #(S i ∩ G.neighborFinset u) + #(S (i+1) ∩ G.neighborFinset u) +
        #(S (i+1+1) ∩ G.neighborFinset u) = 3 := by
  have hx := (hs _ _).mp hu
  obtain ⟨a,e,ha⟩ := predecessor hg.1 x u hx
  refine ⟨card_pos.mpr ⟨a, mem_inter.mpr ⟨(hs _ _).mpr ha, (G.mem_neighborFinset _ _).mpr e⟩⟩, ?_⟩
  let T := fun k => S k ∩ G.neighborFinset u
  have mem (j : ℕ) (v : Fin n) : v ∈ T j ↔ G.dist x v = j ∧ G.Adj u v := by
    simp only [T, mem_inter, hs, mem_neighborFinset]
  have h₁ : Disjoint (T i) (T (i+1)) := by
    rw [Finset.disjoint_left]
    intro v h h'
    rw [mem] at h h'
    omega
  have h₂ : Disjoint (T i ∪ T (i+1)) (T (i+1+1)) := by
    rw [Finset.disjoint_left]
    intro v h h'
    simp only [mem_union, mem] at h h'
    omega
  have eq : T i ∪ T (i+1) ∪ T (i+1+1) = G.neighborFinset u := by
    ext v
    simp only [mem_union, mem, mem_neighborFinset]
    by_cases e : G.Adj u v
    · simp only [e, and_true, iff_true]
      have := adjacent_levels hg.1 x e
      omega
    · simp [e]
  have hcard := congrArg card eq
  rw [card_union_of_disjoint h₂, card_union_of_disjoint h₁,
    card_neighborFinset_eq_degree, hg.2] at hcard
  exact hcard

/-- For a vertex at distance i+2, reach it from a neighbour a of x
using the last step on a shortest a-to-u path. This step must enter
from the preceding shell, unless there is one spare step. -/
private lemma reach_bounds (hc : G.Connected) (x : Fin n)
    (S : ℕ → Finset (Fin n)) (hs : ∀ i v, v ∈ S i ↔ G.dist x v = i)
    (R : ℕ → Fin n → Finset (Fin n))
    (hr : ∀ t u a, a ∈ R t u ↔ G.Adj x a ∧ G.dist a u ≤ t)
    (i : ℕ) (u : Fin n) (hu : u ∈ S (i+1+1)) :
    (#(R (i+1) u) ≤ ∑ v ∈ S (i+1) ∩ G.neighborFinset u, #(R i v)) ∧
    (#(R (i+1+1) u) ≤ (∑ v ∈ S (i+1) ∩ G.neighborFinset u, #(R (i+1) v)) +
      ∑ v ∈ S (i+1+1) ∩ G.neighborFinset u, #(R (i+1) v)) := by
  have dx := (hs _ _).mp hu
  have last (a : Fin n) (ha : G.Adj x a) :
      ∃ v, G.Adj u v ∧ G.dist a v + 1 = G.dist a u ∧
        i+1 ≤ G.dist x v ∧ G.dist x v ≤ 1 + G.dist a v := by
    have hx := hc.dist_triangle (u := x) (v := a) (w := u)
    rw [dist_eq_one_iff_adj.mpr ha] at hx
    obtain ⟨v,e,hv⟩ := predecessor hc a u
      (show G.dist a u = G.dist a u - 1 + 1 by omega)
    have he := (adjacent_levels hc x e).2
    have hq := hc.dist_triangle (u := x) (v := a) (w := v)
    rw [dist_eq_one_iff_adj.mpr ha] at hq
    exact ⟨v,e,by omega,by omega,hq⟩
  constructor
  · refine covered_by _ _ _ fun a ha => ?_
    obtain ⟨ea,da⟩ := (hr _ _ _).mp ha
    obtain ⟨v,e,hv,l,r⟩ := last a ea
    exact ⟨v, mem_inter.mpr ⟨(hs _ _).mpr (by omega), (G.mem_neighborFinset _ _).mpr e⟩,
      (hr _ _ _).mpr ⟨ea,by omega⟩⟩
  · let P := S (i+1) ∩ G.neighborFinset u
    let C := S (i+1+1) ∩ G.neighborFinset u
    have hdis : Disjoint P C := by
      rw [Finset.disjoint_left]
      intro v hv hw
      have h := (hs _ _).mp (mem_inter.mp hv).1
      have g := (hs _ _).mp (mem_inter.mp hw).1
      omega
    rw [← sum_union hdis]
    refine covered_by _ _ _ fun a ha => ?_
    obtain ⟨ea,da⟩ := (hr _ _ _).mp ha
    obtain ⟨v,e,hv,l,r⟩ := last a ea
    refine ⟨v, ?_, (hr _ _ _).mpr ⟨ea,by omega⟩⟩
    simp only [P, C, mem_union, mem_inter, hs, mem_neighborFinset, e, and_true]
    omega

private lemma shell_starts (hg : ConnCubic G) (x : Fin n)
    (S : ℕ → Finset (Fin n)) (hs : ∀ i v, v ∈ S i ↔ G.dist x v = i)
    (R : ℕ → Fin n → Finset (Fin n))
    (hr : ∀ t u a, a ∈ R t u ↔ G.Adj x a ∧ G.dist a u ≤ t)
    (k : ℕ) :
    (∑ u ∈ S (k+1+1), #(R (k+1+1) u)) +
        (∑ u ∈ S (k+1+1+1), #(R (k+1+1) u)) ≤
      2 * #(S (k+1+1)) + 3 * 2^(k+1) := by
  let m := fun i u => #(R i u)
  have prior (i : ℕ) (v : Fin n) (hv : v ∈ S (i+1)) :
      1 ≤ m i v ∧ m i v ≤ m (i+1) v := by
    have dv := (hs _ _).mp hv
    obtain ⟨a,e,ha⟩ := predecessor hg.1 v x (G.dist_comm.trans dv)
    refine ⟨card_pos.mpr ⟨a, (hr _ _ _).mpr ⟨e, (G.dist_comm.trans ha).le⟩⟩,
      card_le_card fun a h => ?_⟩
    obtain ⟨ea,da⟩ := (hr _ _ _).mp h
    exact (hr _ _ _).mpr ⟨ea, Nat.le_succ_of_le da⟩
  have short (i : ℕ) (u : Fin n) (hu : u ∈ S (i+1+1)) :
      1 ≤ m (i+1) u ∧ m (i+1) u ≤ ∑ v ∈ S (i+1) ∩ G.neighborFinset u, m i v :=
    ⟨(prior _ _ hu).1, (reach_bounds hg.1 x S hs R hr i u hu).1⟩
  have near (i : ℕ) (u : Fin n) (hu : u ∈ S (i+1+1)) :
      m (i+1+1) u ≤ (∑ v ∈ S (i+1) ∩ G.neighborFinset u, m (i+1) v) +
        ∑ v ∈ S (i+1+1) ∩ G.neighborFinset u, m (i+1) v :=
    (reach_bounds hg.1 x S hs R hr i u hu).2
  have split (i : ℕ) := fun u => count_shells hg x u S hs i
  refine (last_step (G := G) (S (k+1)) (S (k+1+1)) (S (k+1+1+1))
    (m k) (m (k+1)) (m (k+1)) (m (k+1+1)) (m (k+1+1))
    (prior k) (split (k+1)) (short k) (near k) (short (k+1))).trans ?_
  apply Nat.add_le_add_left
  induction k with
  | succ k ih =>
    refine (propagate (G := G) (S (k+1)) (S (k+1+1)) (S (k+1+1+1))
      (m k) (m (k+1)) (m (k+1)) (m (k+1+1)) (prior k) (split (k+1))
      (short k) (near k)).trans ?_
    rw [pow_succ _ (k+1), ← Nat.mul_assoc]
    omega
  | zero =>
    have one : S 1 = G.neighborFinset x := by ext u; simp [hs, dist_eq_one_iff_adj]
    calc
      _ ≤ ∑ _u ∈ S 1, 2 := by
        refine sum_le_sum fun u hu => ?_
        have e := dist_eq_one_iff_adj.mp ((hs _ _).mp hu)
        have h₀ : R 0 u = {u} := by
          ext v
          simp only [hr, Nat.le_zero, hg.1.dist_eq_zero_iff, mem_singleton]
          exact and_iff_right_of_imp fun hv => hv.symm ▸ e
        have h₁ : R 1 u = insert u (S 1 ∩ G.neighborFinset u) := by
          ext v
          simp only [hr, mem_insert, mem_inter, mem_neighborFinset, hs, dist_eq_one_iff_adj]
          by_cases he : v = u
          · simp [he, e]
          · have hpos := hg.1.pos_dist_of_ne he
            have heq : G.dist v u ≤ 1 ↔ G.dist v u = 1 := by omega
            rw [heq, dist_eq_one_iff_adj]
            simp [he, G.adj_comm u v]
        obtain ⟨hp, hd⟩ := split 0 u hu
        change #(S 0 ∩ G.neighborFinset u) + #(S 1 ∩ G.neighborFinset u) +
          #(S 2 ∩ G.neighborFinset u) = 3 at hd
        change #(S 2 ∩ G.neighborFinset u) * (#(R 1 u) + 2*(#(R 0 u)-1)) ≤ 2
        rw [h₀, h₁, card_insert_of_notMem (by simp), card_singleton]
        have hcases : #(S 1 ∩ G.neighborFinset u) = 0 ∨
            #(S 1 ∩ G.neighborFinset u) = 1 ∨ #(S 1 ∩ G.neighborFinset u) = 2 := by omega
        rcases hcases with h | h | h <;> rw [h] <;> omega
      _ = _ := by rw [sum_const, one, card_neighborFinset_eq_degree, hg.2]; rfl

/-- A cubic graph cannot have a small ball at x without a corresponding
loss at its neighbours. This bound allows arbitrary short cycles. -/
private lemma neighbour_balls (hg : ConnCubic G) (x : Fin n) (k : ℕ) :
    (∑ a ∈ G.neighborFinset x, #{u | G.dist a u ≤ k+1+1}) ≤
      #{u | G.dist x u ≤ k+1} + 2*#{u | G.dist x u ≤ k+1+1} + 3*2^(k+1) := by
  let S := fun i => univ.filter fun v => G.dist x v = i
  let B := fun i => univ.filter fun v => G.dist x v ≤ i
  let R := fun t u => (G.neighborFinset x).filter fun a => G.dist a u ≤ t
  have hs (i) (v) : v ∈ S i ↔ G.dist x v = i := by simp [S]
  have hr (t u a) : a ∈ R t u ↔ G.Adj x a ∧ G.dist a u ≤ t := by simp [R]
  have ht := shell_starts hg x S hs R hr k
  have count : (∑ a ∈ G.neighborFinset x, #{u | G.dist a u ≤ k+1+1}) =
      ∑ u, #(R (k+1+1) u) := by
    have cf (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
        #(s.filter p) = ∑ u ∈ s, if p u then 1 else 0 := by simp
    simp only [R, cf]
    rw [sum_comm]
  let r := k+1+1
  have point (u : Fin n) :
      #(R r u) = (if G.dist x u ≤ k+1 then 3 else 0) +
        (if G.dist x u = r then #(R r u) else 0) +
        (if G.dist x u = r+1 then #(R r u) else 0) := by
    by_cases h : G.dist x u ≤ k+1
    · have eq : R r u = G.neighborFinset x := by
        ext a
        rw [hr, mem_neighborFinset]
        refine and_iff_left_of_imp fun ha => ?_
        have hy := hg.1.dist_triangle (u := a) (v := x) (w := u)
        rw [dist_eq_one_iff_adj.mpr ha.symm] at hy
        unfold r
        omega
      rw [eq, card_neighborFinset_eq_degree, hg.2]
      unfold r
      split_ifs <;> omega
    by_cases h' : r + 1 < G.dist x u
    · have empty : R r u = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨e,d⟩ := (hr _ _ _).mp ha
        have := hg.1.dist_triangle (u := x) (v := a) (w := u)
        rw [dist_eq_one_iff_adj.mpr e] at this
        omega
      simp [empty, h]
    unfold r at h' ⊢
    split_ifs <;> omega
  have split : #(B (k+1)) + #(S r) = #(B r) := by
    have eq : B (k+1) ∪ S r = B r := by
      ext v
      simp only [B, mem_union, mem_filter, mem_univ, hs, true_and, r]
      omega
    rw [← eq, card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro v h m
    have := (mem_filter.mp h).2
    have hu := (hs _ _).mp m
    unfold r at hu
    omega
  have tot := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun v _ => point v)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, sum_const, smul_eq_mul] at tot
  change (∑ u, #(R r u)) = #(B (k+1)) * 3 +
    (∑ u ∈ S r, #(R r u)) + ∑ u ∈ S (r+1), #(R r u) at tot
  rw [count]
  change (∑ u, #(R r u)) ≤ #(B (k+1)) + 2*#(B r) + 3*2^(k+1)
  change (∑ u ∈ S r, #(R r u)) + (∑ u ∈ S (r+1), #(R r u)) ≤
    2*#(S r) + 3*2^(k+1) at ht
  omega

private lemma distant_balls (h : G.Connected) (x y : Fin n) (r s : ℕ)
    (hd : r+s < G.dist x y) :
    #{v | G.dist x v ≤ r} + #{v | G.dist y v ≤ s} ≤ n := by
  have hdis : Disjoint (univ.filter fun v => G.dist x v ≤ r)
      (univ.filter fun v => G.dist y v ≤ s) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    have hu := (mem_filter.mp h₁).2
    have hv := (mem_filter.mp h₂).2
    have ht := h.dist_triangle (u := x) (v := v) (w := y)
    rw [SimpleGraph.dist_comm (u := v) (v := y)] at ht
    omega
  rw [← card_union_of_disjoint hdis]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Row i has at least one unit of excess for every vertex outside its
radius-four ball and the opposite pole's closed neighbourhood. -/
private lemma outside_row (U V : Finset (Fin n)) (i : Fin n)
    (hu : ∀ j ∈ U, G.dist i j ≤ 4) :
    n ≤ #{v | G.dist i v ≤ 4} + #V + ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - 4) := by
  have point (j : Fin n) :
      1 ≤ ((if G.dist i j ≤ 4 then 1 else 0) + (if j ∈ V then 1 else 0)) +
        (if j ∈ (U ∪ V)ᶜ then G.dist i j - 4 else 0) := by
    simp only [mem_compl, mem_union]
    by_cases e : j ∈ U
    · have := hu j e
      split_ifs <;> omega
    · simp only [e, false_or]
      split_ifs <;> omega
  have t := sum_le_sum (s := univ) fun j _ => point j
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter] at t
  have eq (s : Finset (Fin n)) : (univ.filter fun j => j ∈ s) = s := by ext j; simp
  rw [eq V, eq (U ∪ V)ᶜ] at t
  simpa using t

private lemma outer_excess (h : ConnCubic G) (x y : Fin n) (d : 7 ≤ G.dist x y) :
    let U := insert x (G.neighborFinset x)
    let V := insert y (G.neighborFinset y)
    n + 2 * (10 - #{z | G.dist x z ≤ 2}) ≤
      (∑ i ∈ U, ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - 4)) +
        32 + 3 * (10 - #{z | G.dist y z ≤ 2}) := by
  intro U V
  have near (i : Fin n) (hi : i ∈ U) : G.dist x i ≤ 1 := by
    rcases mem_insert.mp hi with rfl | e
    · simp
    · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp e)).le
  have row (i : Fin n) (hi : i ∈ U) :
      n ≤ #{z | G.dist i z ≤ 4} + #V + ∑ j ∈ (U ∪ V)ᶜ, (G.dist i j - 4) := by
    apply outside_row
    intro j hj
    have := h.1.dist_triangle (u := i) (v := x) (w := j)
    rw [SimpleGraph.dist_comm (u := i) (v := x)] at this
    have a := near i hi
    have b := near j hj
    omega
  have cu : #U = 4 := by
    unfold U
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have cv : #V = 4 := by
    unfold V
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have hs := sum_le_sum row
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const,
    smul_eq_mul, cu, cv] at hs
  have split : (∑ i ∈ U, #{z | G.dist i z ≤ 4}) =
      #{z | G.dist x z ≤ 4} + ∑ i ∈ G.neighborFinset x, #{z | G.dist i z ≤ 4} := by
    unfold U
    rw [sum_insert (by simp)]
  rw [split] at hs
  have nb := neighbour_balls h x 2
  have hb := distant_balls h.1 x y 4 2 d
  have step := ball_step h x 2
  have cap := ball_cap h x 2
  norm_num at nb step cap
  omega
/-- Truncate distances at r. A pair contributes to the ball count once
for each unused step below r, and to the final term for each step above r. -/
private lemma layers (G : SimpleGraph (Fin n)) (r : ℕ) :
    (∑ u, ∑ v, G.dist u v) +
      (∑ u, ∑ k ∈ range r, #{v | G.dist u v ≤ k}) =
    n * (n * r) + ∑ u, ∑ v, (G.dist u v - r) := by
  have point (d : ℕ) : d + (∑ k ∈ range r, if d ≤ k then 1 else 0) = r + (d - r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      split <;> omega
  have row (u : Fin n) : (∑ v, G.dist u v) + (∑ k ∈ range r, #{v | G.dist u v ≤ k}) =
      n * r + ∑ v, (G.dist u v - r) := by
    have card (k : ℕ) : #{v | G.dist u v ≤ k} =
        ∑ v, if G.dist u v ≤ k then 1 else 0 := by simp
    simp_rw [card]
    rw [sum_comm (s := range r), ← sum_add_distrib]
    simp_rw [point]
    simp [sum_add_distrib]
  rw [← sum_add_distrib]
  simp_rw [row]
  simp [sum_add_distrib]


/-- Count the rectangle between two disjoint sets and their rectangles
to the exterior, in both orientations. -/
private lemma rectangles (f : Fin n → Fin n → ℕ) (sym : ∀ i j, f i j = f j i)
    (U V : Finset (Fin n)) (h : Disjoint U V) :
    let Z := (U ∪ V)ᶜ
    2 * (∑ i ∈ U, ∑ j ∈ V, f i j) +
      2 * ((∑ i ∈ U, ∑ j ∈ Z, f i j) + (∑ i ∈ V, ∑ j ∈ Z, f i j)) ≤
      ∑ i, ∑ j, f i j := by
  intro Z
  have rev (A B : Finset (Fin n)) :
      (∑ i ∈ A, ∑ j ∈ B, f i j) = ∑ i ∈ B, ∑ j ∈ A, f i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sym _ _
  have part (A B C : Finset (Fin n)) (hd : Disjoint B C) :
      (∑ i ∈ A, ∑ j ∈ B, f i j) + (∑ i ∈ A, ∑ j ∈ C, f i j) ≤
        ∑ i ∈ A, ∑ j, f i j := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_union hd]
    exact sum_le_sum_of_subset (subset_univ _)
  have h₁ := part U V Z (disjoint_compl_right.mono_left subset_union_right)
  have h₂ := part V U Z (disjoint_compl_right.mono_left subset_union_left)
  have h₃ := part Z U V h
  rw [rev V U] at h₂
  rw [rev Z U, rev Z V] at h₃
  have total : (∑ i ∈ U, ∑ j, f i j) + (∑ i ∈ V, ∑ j, f i j) +
      (∑ i ∈ Z, ∑ j, f i j) = ∑ i, ∑ j, f i j := by
    rw [← sum_union h]
    exact sum_add_sum_compl _ _
  omega

/-- Across the two closed one-step neighbourhoods of distant poles,
the poles themselves have one extra step of separation. Counting both
orientations gives an ordered-distance penalty of 16 + 32b. -/
private lemma pole_penalty (h : ConnCubic G) (r b : ℕ) (hr : 1 ≤ r)
    (u v : Fin n) (huv : r + 2 + b ≤ G.dist u v) :
    let B := fun x => insert x (G.neighborFinset x)
    let Z := (B u ∪ B v)ᶜ
    16 + 32*b + 2 * ((∑ i ∈ B u, ∑ j ∈ Z, (G.dist i j-r)) +
      ∑ i ∈ B v, ∑ j ∈ Z, (G.dist i j-r)) ≤
      ∑ i, ∑ j, (G.dist i j - r) := by
  intro B Z
  have self (x : Fin n) : x ∈ B x := mem_insert_self _ _
  have card (x : Fin n) : #(B x) = 4 := by
    rw [show B x = insert x (G.neighborFinset x) from rfl,
      card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.2]
  have near (x i : Fin n) (hi : i ∈ B x) :
      G.dist x i + (if i = x then 1 else 0) = 1 := by
    rcases mem_insert.mp hi with rfl | he
    · simp
    · have he' := (G.mem_neighborFinset x i).mp he
      rw [dist_eq_one_iff_adj.mpr he', if_neg he'.ne.symm]
  have cross (x y : Fin n) (hxy : G.dist x y = G.dist u v) :
      8 + 16 * b ≤ ∑ i ∈ B x, ∑ j ∈ B y, (G.dist i j - r) := by
    calc
      _ = ∑ i ∈ B x, ∑ j ∈ B y,
          (b + (if i = x then 1 else 0) + (if j = y then 1 else 0)) := by
        simp [sum_add_distrib, card, self, mul_add]
        omega
      _ ≤ _ := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have ht := h.1.dist_triangle (u := x) (v := i) (w := y)
        have hs := h.1.dist_triangle (u := i) (v := j) (w := y)
        rw [SimpleGraph.dist_comm (u := j) (v := y)] at hs
        have hx := near x i hi
        have hy := near y j hj
        omega
  have disj : Disjoint (B u) (B v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ht := h.1.dist_triangle (u := u) (v := i) (w := v)
    rw [SimpleGraph.dist_comm (u := i) (v := v)] at ht
    have hu := near u i hi
    have hv := near v i hj
    omega
  have total := rectangles (fun i j => G.dist i j - r)
    (fun i j => by rw [SimpleGraph.dist_comm]) (B u) (B v) disj
  refine le_trans (Nat.add_le_add_right ?_ _) total
  have := cross u v rfl
  omega

private lemma distant_penalty (h : ConnCubic G) (r b : ℕ) (hr : 1 ≤ r)
    (hd : r + 2 + b ≤ G.diam) :
    16 + 32 * b ≤ ∑ i, ∑ j, (G.dist i j - r) := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨u,v,he⟩ := G.exists_dist_eq_diam
  exact (Nat.le_add_right _ _).trans (pole_penalty h r b hr u v (hd.trans_eq he.symm))

/-- The first two shortfalls of an individual second ball are paid for
by that ball and the forced shortfall in the next ball. -/
private lemma prefix_four (h : ConnCubic G) (x : Fin n) :
    (∑ k ∈ range 4, #{v | G.dist x v ≤ k}) +
      2 * (10 - #{v | G.dist x v ≤ 2}) ≤ 37 := by
  have a := ball_cap h x 0
  have b := ball_cap h x 1
  have c := ball_cap h x 2
  have d := ball_step h x 2
  norm_num [sum_range_succ] at *
  omega

private lemma two_terms (s : Fin n → ℕ) {x y : Fin n} (h : x ≠ y) :
    s x + s y ≤ ∑ v, s v := by
  have sub : ({x,y} : Finset (Fin n)) ⊆ univ := subset_univ _
  have t := sum_le_sum_of_subset (f := s) sub
  simpa [h] using t

/-- Uniform lower bound for graphs of diameter at least seven. Each
neighbourhood of a pole contributes terms both to the opposite pole's
neighbourhood and to the exterior. -/
private lemma diameter_seven (h : ConnCubic G) (d : 7 ≤ G.diam) :
    4*n*n + 4*n ≤ (∑ i, ∑ j, G.dist i j) + 37*n + 80 := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨x,y,hd⟩ := G.exists_dist_eq_diam
  have dxy : 7 ≤ G.dist x y := d.trans_eq hd.symm
  have dyx : 7 ≤ G.dist y x := dxy.trans_eq G.dist_comm
  have ne : x ≠ y := by rintro rfl; simp at dxy
  have hx := outer_excess h x y dxy
  have hy := outer_excess h y x dyx
  dsimp only at hx hy
  rw [union_comm] at hy
  have tail := pole_penalty h 4 1 (by decide) x y dxy
  dsimp only at tail
  let w := fun u => 2 * (10 - #{z | G.dist u z ≤ 2})
  have hw := two_terms w ne
  have cap := sum_le_sum (s := univ) fun u _ => prefix_four h u
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at cap
  have mass := layers G 4
  rw [Nat.mul_comm n 4, ← Nat.mul_assoc, Nat.mul_comm n 4] at mass
  rw [Nat.mul_comm 37 n]
  unfold w at hw
  omega

private lemma covered (h : ConnCubic G) (v : Fin n) (r : ℕ) (hd : G.diam ≤ r) :
    #{w | G.dist v w ≤ r} = n := by
  have : Nonempty (Fin n) := h.1.nonempty
  have hball (w : Fin n) : G.dist v w ≤ r :=
    (G.dist_le_diam (connected_iff_ediam_ne_top.mp h.1)).trans hd
  simp [hball]

/-- Attaining the Moore bound at one radius forces every inner ball to
be full as well. This includes the exceptional case of order 22. -/
private lemma saturated (h : ConnCubic G) (v : Fin n) (k r : ℕ) (hk : k ≤ r)
    (ht : #{w | G.dist v w ≤ r} + 2 = 3 * 2^r) :
    #{w | G.dist v w ≤ k} + 2 = 3 * 2^k := by
  induction r with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; exact ht
  | succ r ih =>
    rcases eq_or_lt_of_le hk with rfl | he
    · exact ht
    · apply ih (Nat.le_of_lt_succ he)
      have hs := ball_step h v r
      have hc := ball_cap h v r
      rw [pow_succ, ← Nat.mul_assoc] at ht
      omega

private lemma full_mass (h : ConnCubic G) (r : ℕ) (hd : G.diam ≤ r)
    (hn : n + 2 = 3 * 2^r) :
    (∑ i, ∑ j, G.dist i j) + n * (∑ k ∈ range r, (3 * 2^k - 2)) = n * (n * r) := by
  have : Nonempty (Fin n) := h.1.nonempty
  have he (i j : Fin n) : G.dist i j - r = 0 :=
    Nat.sub_eq_zero_of_le ((G.dist_le_diam (connected_iff_ediam_ne_top.mp h.1)).trans hd)
  have row (i : Fin n) : (∑ k ∈ range r, #{w | G.dist i w ≤ k}) =
      ∑ k ∈ range r, (3 * 2^k - 2) := by
    refine sum_congr rfl fun k hk => ?_
    have hx := saturated h i k r (mem_range.mp hk).le (by rw [covered h i r hd, hn])
    omega
  simpa only [row, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, he, mul_zero,
    add_zero] using layers G r

/-- A separated pair makes the Moore lower bound strict by a known amount. -/
private lemma mass_bound (h : ConnCubic G) (r b : ℕ) (hr : 1 ≤ r)
    (hd : r + 2 + b ≤ G.diam) :
    n * (n * r) + (16 + 32 * b) ≤
      (∑ i, ∑ j, G.dist i j) + n * (∑ k ∈ range r, (3 * 2^k - 2)) := by
  have row (i : Fin n) : (∑ k ∈ range r, #{v | G.dist i v ≤ k}) ≤
      ∑ k ∈ range r, (3 * 2^k - 2) := by
    refine sum_le_sum fun k _ => ?_
    exact Nat.le_sub_of_add_le (ball_cap h i k)
  have hb := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hb
  refine (Nat.add_le_add_left (distant_penalty h r b hr hd) _).trans ?_
  rw [← layers]
  exact Nat.add_le_add_left hb _

private lemma minimal_sum (C : SimpleGraph (Fin n)) (hc : ConnCubic C) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      ∀ H : SimpleGraph (Fin n), ConnCubic H → (∑ i, ∑ j, G.dist i j) ≤
        ∑ i, ∑ j, H.dist i j := by
  let S := {w | ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) = w}
  obtain ⟨G, hg, he⟩ := Nat.sInf_mem (s := S) ⟨_, C, hc, rfl⟩
  exact ⟨G, hg, fun H h => he.le.trans (Nat.sInf_le (s := S) ⟨H, h, rfl⟩)⟩

/-- If a cubic witness lies close enough to the Moore bound, a graph
that minimizes the ordered distance sum cannot have excessive diameter.
At the Moore order itself one may use a larger gap, since diameter r
then provides a perfect witness. -/
private lemma short_order (r m : ℕ) (hr : 1 ≤ r) (lo : 3 * 2^(r-1) < n + 2)
    (hw : m + n * (∑ k ∈ range r, (3 * 2^k - 2)) < n * (n * r) +
      (if n + 2 = 3 * 2^r then 48 else 16))
    (w : ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ (∑ i, ∑ j, C.dist i j) ≤ m) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧
      G.diam ≤ D n + 1 := by
  obtain ⟨C, hc, hwc⟩ := w
  have hD : ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = D n :=
    Nat.sInf_mem (s := {d | ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = d})
      ⟨C.diam, C, hc, rfl⟩
  obtain ⟨H, hh, he⟩ := hD
  obtain ⟨G, hg, hmin⟩ := minimal_sum C hc
  refine ⟨G, hg, fun K hk => Nat.div_le_div_right (hmin K hk), ?_⟩
  have hlow : r ≤ H.diam := by
    by_contra! hl
    obtain ⟨v⟩ := hh.1.nonempty
    have hb := ball_cap hh v (r-1)
    rw [covered hh v (r-1) (by omega)] at hb
    exact lo.not_ge hb
  by_contra! hd
  have hbase := mass_bound hg r 0 hr (by omega)
  have hu := (hmin C hc).trans hwc
  split at hw
  · rename_i hfull
    rcases eq_or_lt_of_le hlow with heq | hlt
    · have ht := full_mass hh r heq.ge hfull
      have := hmin H hh
      omega
    · have := mass_bound hg r 1 hr (by omega)
      omega
  · omega

/-- For n ≥ 44, even a diameter-four graph falling two places short
of the Moore order has full inner balls. -/
private lemma rigid_four (h : ConnCubic G) (hn : 44 ≤ n) (hd : G.diam ≤ 4) :
    (∑ i, ∑ j, G.dist i j) + 37*n = 4*n*n := by
  have : Nonempty (Fin n) := h.1.nonempty
  have he (i j : Fin n) : G.dist i j - 4 = 0 :=
    Nat.sub_eq_zero_of_le ((G.dist_le_diam (connected_iff_ediam_ne_top.mp h.1)).trans hd)
  have row (i : Fin n) : (∑ k ∈ range 4, #{v | G.dist i v ≤ k}) = 37 := by
    have hc := covered h i 4 hd
    have a := ball_cap h i 0
    have b := ball_cap h i 1
    have c := ball_cap h i 2
    have d := ball_cap h i 3
    have p := ball_step h i 0
    have q := ball_step h i 1
    have z := ball_step h i 2
    have t := ball_step h i 3
    have s := (ball_growth h i 2).2
    norm_num [sum_range_succ] at *
    have h₃ : 21 ≤ #{w | G.dist i w ≤ 3} := by omega
    have h₂ : 10 ≤ #{w | G.dist i w ≤ 2} := by omega
    omega
  have ht := layers G 4
  simp only [row, he, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at ht
  rwa [Nat.mul_comm n 37, Nat.mul_comm n 4, ← Nat.mul_assoc, Nat.mul_comm n 4] at ht

/-- An explicit comparison rules out diameter at least seven. If a
diameter-four graph exists at order 44, rigidity instead makes it
optimal. Thus no diameter classification is required at order 44. -/
private lemma medium_order (m : ℕ) (hn : 44 ≤ n ∨ 5 ≤ D n)
    (hw : m + 37*n + 80 < 4*n*n + 4*n)
    (w : ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ (∑ i, ∑ j, C.dist i j) ≤ m) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧
      G.diam ≤ D n + 1 := by
  obtain ⟨C,hc,hwc⟩ := w
  obtain ⟨G,hg,hmin⟩ := minimal_sum C hc
  refine ⟨G,hg,fun H h => Nat.div_le_div_right (hmin H h), ?_⟩
  have hu := (hmin C hc).trans hwc
  have hD : ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = D n :=
    Nat.sInf_mem (s := {d | ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = d})
      ⟨C.diam, C, hc, rfl⟩
  obtain ⟨H,hh,he⟩ := hD
  by_contra! hd
  by_cases hi : 5 ≤ D n
  · have := diameter_seven hg (by omega)
    omega
  have rigid := rigid_four hh (by omega) (by omega)
  obtain ⟨v⟩ := hh.1.nonempty
  have low : 4 ≤ D n := by
    by_contra! hx
    have t := ball_cap hh v 3
    rw [covered hh v 3 (by omega)] at t
    norm_num at t
    omega
  have t := mass_bound hg 4 0 (by decide) (by omega)
  norm_num [sum_range_succ] at t
  rw [Nat.mul_comm n 37, Nat.mul_comm n 4, ← Nat.mul_assoc, Nat.mul_comm n 4] at t
  have := hmin H hh
  omega

/-- A fourth ball and the opposite second ball together have at most n
vertices. At order 50 this adds twelve ordered units to the sixteen
units of excess already forced by the poles. -/
private lemma gap_five (h : ConnCubic G) (hd : 7 ≤ G.diam) :
    n * (n * 5) + 128 ≤ (∑ i, ∑ j, G.dist i j) + n * 83 + 2*n := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨x,y,hxy⟩ := G.exists_dist_eq_diam
  have hn : x ≠ y := by rintro rfl; simp at hxy; omega
  have h₁ := distant_balls h.1 x y 4 2 (by omega)
  have h₂ := distant_balls h.1 y x 4 2 (by rw [SimpleGraph.dist_comm]; omega)
  let deficit := fun i => 83 - ∑ k ∈ range 5, #{v | G.dist i v ≤ k}
  have slack : 112 ≤ deficit x + deficit y + 2*n := by
    have a := ball_cap h x 0
    have b := ball_cap h x 1
    have c := ball_cap h x 3
    have d := ball_cap h y 0
    have e := ball_cap h y 1
    have f := ball_cap h y 3
    norm_num [deficit, sum_range_succ] at a b c d e f ⊢
    omega
  have row (i : Fin n) : (∑ k ∈ range 5, #{v | G.dist i v ≤ k}) + deficit i = 83 := by
    have a := ball_cap h i 0
    have b := ball_cap h i 1
    have c := ball_cap h i 2
    have d := ball_cap h i 3
    have e := ball_cap h i 4
    norm_num [deficit, sum_range_succ] at a b c d e ⊢
    omega
  have eq := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ => row i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at eq
  have hs := two_terms deficit hn
  have ht := distant_penalty h 5 0 (by decide) (by omega)
  have hl := layers G 5
  omega
/-- A reachable vertex j is marked by the bit at position 7j.
Modulo 127 each mark contributes one since 2^7 = 128. Thus the remainder
is a certified lower bound for the size of the marked set. -/
private lemma count_marks (m : ℕ) (s : Finset (Fin n))
    (h : ∀ i, m.testBit i → ∃ v ∈ s, 7 * v.val = i) : m % 127 ≤ #s := by
  have sub : m.bitIndices.toFinset ⊆ s.image (fun v => 7 * v.val) := by
    intro i hi
    exact mem_image.mpr (h i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)))
  have hm : (∑ i ∈ m.bitIndices.toFinset, 2 ^ i) ≡
      (∑ _i ∈ m.bitIndices.toFinset, 1) [MOD 127] := by
    apply Nat.ModEq.sum
    intro i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp (sub hi)
    rw [pow_mul]
    simpa only [one_pow] using (show (2 : ℕ)^7 ≡ 1 [MOD 127] by decide).pow v.val
  rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices] at hm
  simp only [sum_const, smul_eq_mul, mul_one] at hm
  exact le_trans (le_of_eq hm) ((Nat.mod_le _ _).trans ((card_le_card sub).trans card_image_le))

/-- In base 100, the three successive digits for vertex i are the
labels of its neighbours in increasing order. Read from left to right
starting at vertex zero. The underscores separate vertices.
Starting at a vertex, form the bit mask of its ball from those of its
neighbours. The final masks certify connectivity. The earlier ones bound
the total distance by the layer formula. -/
private lemma table [NeZero n] (r W data : ℕ) (valid :
    let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
    let a := fun i => Fin.ofNat n (row i / 10_000)
    let b := fun i => Fin.ofNat n (row i / 100 % 100)
    let c := fun i => Fin.ofNat n (row i % 100)
    (∀ i, a i < b i ∧ b i < c i ∧ i ≠ a i ∧ i ≠ b i ∧ i ≠ c i ∧
      (i = a (a i) ∨ i = b (a i) ∨ i = c (a i)) ∧
      (i = a (b i) ∨ i = b (b i) ∨ i = c (b i)) ∧
      (i = a (c i) ∨ i = b (c i) ∨ i = c (c i))) ∧
    (let atIndex := fun (f : Fin n → ℕ) (i : Fin n) =>
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun j _ => f (Fin.ofNat n (j+1))) i.val
    let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
      (atIndex fun v => 2 ^ (7 * v.val))
      (fun _ prev => atIndex fun v =>
        2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
    (∀ u, n ≤ mark r u % 127) ∧
    n * (n * r) ≤ W + ∑ u, ∑ k ∈ range r, mark k u % 127)) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ W := by
  let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
  let a := fun i => Fin.ofNat n (row i / 10_000)
  let b := fun i => Fin.ofNat n (row i / 100 % 100)
  let c := fun i => Fin.ofNat n (row i % 100)
  obtain ⟨rows,check⟩ := valid
  let K : SimpleGraph (Fin n) := {
    Adj i j := j = a i ∨ j = b i ∨ j = c i
    symm := ⟨by
      intro i j hij
      obtain ⟨_, _, _, _, _, ha, hb, hc⟩ := rows i
      rcases hij with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc⟩
    loopless := ⟨by
      intro i h
      obtain ⟨_, _, ha, hb, hc, _⟩ := rows i
      exact h.elim ha (Or.rec hb hc)⟩ }
  let atIndex := fun (f : Fin n → ℕ) (i : Fin n) =>
    Nat.rec (motive := fun _ => ℕ) (f 0) (fun j _ => f (Fin.ofNat n (j+1))) i.val
  let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
    (atIndex fun v => 2 ^ (7 * v.val))
    (fun _ prev => atIndex fun v =>
      2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
  -- Force the index first so routes to the same vertex share kernel reductions.
  have idx (f : Fin n → ℕ) (i : Fin n) : atIndex f i = f i := by
    obtain ⟨_ | i, h⟩ := i
    · rfl
    change f (Fin.ofNat n (i+1)) = f ⟨i+1,h⟩
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt h)
  have seen (k : ℕ) (i : Fin n) (l : ℕ) (hl : (mark k i).testBit l) :
      ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k) ∧ 7 * j.val = l := by
    induction k generalizing i with
    | zero =>
      have eq : mark 0 i = 2 ^ (7 * i.val) := idx (fun v => 2 ^ (7 * v.val)) i
      rw [eq] at hl
      rw [Nat.testBit_two_pow] at hl
      exact ⟨i, ⟨.refl i, (SimpleGraph.dist_self).le⟩, of_decide_eq_true hl⟩
    | succ k ih =>
      have via (t : Fin n) (e : K.Adj i t) (ht : (mark k t).testBit l) :
          ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k+1) ∧ 7 * j.val = l := by
        obtain ⟨j, ⟨p, h⟩, eq⟩ := ih t ht
        refine ⟨j, ⟨e.reachable.trans p, ?_⟩, eq⟩
        exact (e.reachable.dist_triangle_left j).trans (by rw [dist_eq_one_iff_adj.mpr e]; omega)
      have eq : mark (k+1) i = 2 ^ (7 * i.val) ||| mark k (a i) ||| mark k (b i) |||
          mark k (c i) := idx (fun v => 2 ^ (7 * v.val) |||
            mark k (a v) ||| mark k (b v) ||| mark k (c v)) i
      rw [eq] at hl
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
      rcases hl with ((eq | ha) | hb) | hc
      · exact ⟨i, ⟨.refl i, by simp⟩, eq⟩
      · exact via _ (.inl rfl) ha
      · exact via _ (.inr (.inl rfl)) hb
      · exact via _ (.inr (.inr rfl)) hc
  have cover (i j : Fin n) : K.Reachable i j ∧ K.dist i j ≤ r := by
    let s := univ.filter fun v => K.Reachable i v ∧ K.dist i v ≤ r
    have sub : n ≤ #s := by
      refine (check.1 i).trans (count_marks _ _ ?_)
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen r i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, eq⟩
    have full : s = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa using sub)
    exact (mem_filter.mp (show j ∈ s from full.symm ▸ mem_univ j)).2
  refine ⟨K, ⟨⟨fun i j => (cover i j).1⟩, ?_⟩, ?_⟩
  · intro i
    obtain ⟨hab, hbc, _⟩ := rows i
    change a i < b i at hab
    change b i < c i at hbc
    rw [← card_neighborFinset_eq_degree]
    trans #({a i, b i, c i} : Finset (Fin n))
    · congr 1
      ext j
      simp only [mem_neighborFinset, mem_insert, mem_singleton]
      rfl
    · simp [hab.ne, hbc.ne, (hab.trans hbc).ne]
  · have bound : (∑ i, ∑ k ∈ range r, mark k i % 127) ≤
        ∑ i, ∑ k ∈ range r, #{j | K.dist i j ≤ k} := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => count_marks _ _ ?_
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen k i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv.2⟩, eq⟩
    have zero : (∑ i, ∑ j, (K.dist i j - r)) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => Nat.sub_eq_zero_of_le (cover i j).2
    have eq := layers K r
    rw [zero, add_zero] at eq
    exact Nat.le_of_add_le_add_right (eq.trans_le (check.2.trans (Nat.add_le_add_left bound W)))

private lemma witness12 :
    ∃ G : SimpleGraph (Fin 12), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 252 := by
  exact table 3 252
    (010308_000409_040708_001011_010206_060810_040511_020911_000205_010710_030509_030607)
    (by decide +kernel)

private lemma witness14 :
    ∃ G : SimpleGraph (Fin 14), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 378 := by
  exact table 3 378
    (030609_081013_070811_000410_030713_060712_000511_020405_010209_000812_010311_020610 * 1_000_000^2 +
      050913_010412)
    (by decide +kernel)

private lemma witness16 :
    ∃ G : SimpleGraph (Fin 16), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 528 := by
  exact table 3 528
    (071015_021113_010315_020507_050812_030409_091114_000313_041011_050610_000809_010608 * 1_000_000^4 +
      041415_010714_061213_000212)
    (by decide +kernel)

private lemma witness18 :
    ∃ G : SimpleGraph (Fin 18), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 702 := by
  exact table 3 702
    (101415_070811_071314_040717_031011_061214_051517_010203_010915_081016_000409_010412 * 1_000_000^6 +
      051116_021617_000205_000608_091213_030613)
    (by decide +kernel)

private lemma witness20 :
    ∃ G : SimpleGraph (Fin 20), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 900 := by
  exact table 3 900
    (041718_050611_030512_021516_001213_010214_011819_091014_101517_071316_070819_011315 * 1_000_000^8 +
      020419_040911_050717_030811_030918_000814_000616_061012)
    (by decide +kernel)

private lemma witness22 :
    ∃ G : SimpleGraph (Fin 22), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 1146 := by
  exact table 4 1146
    (020311_152021_000708_001019_141621_061519_050717_020612_021415_101417_030920_001821 * 1_000_000^10 +
      071320_121618_040809_010508_041319_060918_111317_030516_011012_010411)
    (by decide +kernel)

private lemma witness24 :
    ∃ G : SimpleGraph (Fin 24), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 1416 := by
  exact table 4 1416
    (071023_051420_030719_020617_081619_011219_031422_000218_041123_121721_001222_081421 * 1_000_000^12 +
      050910_161820_010611_172023_041322_030915_071321_020405_011315_091118_061016_000815)
    (by decide +kernel)

private lemma witness26 :
    ∃ G : SimpleGraph (Fin 26), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 1742 := by
  exact table 4 1742
    ((041219_020304_011324_010517_000111_030722_151622_050925_111418_071819_122224_040816 * 1_000_000^12 +
      001020_022325_081723_061923_061121_031420_080924_000915_121721_162025_050610_131415) * 1_000_000^2 +
      021018_071321)
    (by decide +kernel)

private lemma witness28 :
    ∃ G : SimpleGraph (Fin 28), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 2100 := by
  exact table 4 2100
    ((131720_030815_122426_011225_051018_040717_171923_050816_010711_162022_041527_082123 * 1_000_000^12 +
      020319_001524_232527_011013_070926_000506_042122_061222_000925_111824_091819_061114) * 1_000_000^4 +
      021321_031420_021627_101426)
    (by decide +kernel)

private lemma witness30 :
    ∃ G : SimpleGraph (Fin 30), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 2490 := by
  exact table 4 2490
    ((020615_021820_000126_091115_212429_131528_000710_061721_131718_032529_061427_032027 * 1_000_000^12 +
      172325_050816_101925_000305_132229_070812_010819_141824_011121_040720_162627_122628) * 1_000_000^6 +
      041928_091214_022223_101122_052324_040916)
    (by decide +kernel)

private lemma witness32 :
    ∃ G : SimpleGraph (Fin 32), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 2912 := by
  exact table 4 2912
    ((050620_121924_151824_101520_162731_001130_001625_192026_222627_101327_030923_051729 * 1_000_000^12 +
      011317_091225_182829_020331_040621_111231_021425_010721_000307_161928_082430_102830) * 1_000_000^8 +
      010222_061318_070829_040809_142123_111426_052223_041517)
    (by decide +kernel)

private lemma witness34 :
    ∃ G : SimpleGraph (Fin 34), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 3366 := by
  exact table 4 3366
    ((252930_111933_040717_192023_021633_081722_172829_021530_052025_142132_152027_011330 * 1_000_000^12 +
      161829_112231_092425_071032_041223_020506_122232_010321_030810_091928_051318_031631) * 1_000_000^10 +
      142633_000814_242731_102628_062127_000612_000711_132326_091518_010424)
    (by decide +kernel)

private lemma witness36 :
    ∃ G : SimpleGraph (Fin 36), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 3856 := by
  exact table 5 3856
    ((141723_020920_010512_062134_082832_021923_030819_262731_040625_012728_223135_232630 * 1_000_000^12 +
      021824_242526_001528_141622_152025_002124_122930_050631_011633_031735_101529_000511) * 1_000_000^12 +
      121317_081316_071113_070934_040914_182234_111832_071019_043033_203235_032729_102133)
    (by decide +kernel)

private lemma witness38 :
    ∃ G : SimpleGraph (Fin 38), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 4370 := by
  exact table 4 4370
    (((142435_031521_111333_011224_323336_262837_071236_062229_092634_081027_091925_021734 * 1_000_000^12 +
      030634_021628_002231_011723_131924_111531_192036_101618_183137_013037_071427_152532) * 1_000_000^12 +
      000316_102329_050835_092230_051329_072528_212733_141720_042335_020430_081112_002632) * 1_000_000^2 +
      040618_052021)
    (by decide +kernel)

private lemma witness40 :
    ∃ G : SimpleGraph (Fin 40), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 4948 := by
  exact table 5 4948
    (((062731_123237_222830_101320_173638_103135_001826_111229_141938_173435_030530_072739 * 1_000_000^12 +
      010713_031216_083132_272836_131726_040916_062329_082124_032436_193739_022637_182434) * 1_000_000^12 +
      192023_283234_061622_001115_021525_071833_021033_000514_011425_293038_092325_050939) * 1_000_000^4 +
      041520_012122_040833_112135)
    (by decide +kernel)

private lemma witness42 :
    ∃ G : SimpleGraph (Fin 42), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 5566 := by
  exact table 5 5566
    (((020727_182939_001628_081431_133536_061719_051127_001030_030934_082627_071337_062025 * 1_000_000^12 +
      133438_041012_032336_232437_022433_052329_012635_052133_113941_193132_252832_141517) * 1_000_000^12 +
      151641_112236_091840_000609_022238_011738_073139_032130_212240_161935_081241_041833) * 1_000_000^6 +
      041425_101540_122829_012030_263237_202434)
    (by decide +kernel)

private lemma witness44 :
    ∃ G : SimpleGraph (Fin 44), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 6204 := by
  exact table 5 6204
    (((052038_263143_040622_182135_020524_000426_022939_114143_162537_173337_111730_071012 * 1_000_000^12 +
      113839_202330_222832_272830_082341_091024_031924_182342_001340_032836_021441_131619) * 1_000_000^12 +
      041718_082729_010527_152526_141521_062534_101315_013342_143340_093132_293540_033443) * 1_000_000^8 +
      213738_080936_001236_061242_203234_071622_193139_010735)
    (by decide +kernel)

private lemma witness50 :
    ∃ G : SimpleGraph (Fin 50), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 8374 := by
  exact table 5 8374
    ((((102244_252634_172037_051243_060847_031046_041332_132740_042144_101541_000509_152447 * 1_000_000^12 +
      031320_060712_303845_091139_424348_023844_233749_253141_021225_083148_002734_183242) * 1_000_000^12 +
      113336_011920_012847_072236_264546_394048_143241_192135_062330_243843_012242_313649) * 1_000_000^12 +
      242735_021839_141733_152937_072945_091930_162334_031633_000817_142840_052849_041126) * 1_000_000^2 +
      162129_183546)
    (by decide +kernel)

private lemma witness58 :
    ∃ G : SimpleGraph (Fin 58), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 12008 := by
  exact table 6 12008
    ((((050624_083033_102125_205053_324050_000751_003344_054243_011141_343638_024647_083450 * 1_000_000^12 +
      225456_184849_282930_293856_323744_193742_132327_172049_031929_023652_124055_182457) * 1_000_000^12 +
      002353_024955_313537_183139_144651_141520_011431_262730_041646_010655_091148_265254) * 1_000_000^12 +
      092143_161726_091544_274043_042239_084247_071741_073639_061638_485154_102832_104157) * 1_000_000^10 +
      133445_131925_030411_052845_213553_032452_123545_222533_121557_234756)
    (by decide +kernel)

private lemma witness60 :
    ∃ G : SimpleGraph (Fin 60), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 13020 := by
  exact table 5 13020
    ((((010959_004446_030540_023347_183554_023655_395459_103654_102328_004057_070849_414559 * 1_000_000^12 +
      131924_123243_254456_495758_183437_315255_041621_122241_314158_182648_192536_083444) * 1_000_000^12 +
      123751_142226_212527_265057_083247_333558_395156_172034_132850_032956_162331_042943) * 1_000_000^12 +
      050722_162440_424853_063052_020937_111920_384655_133546_011423_114748_014243_032845) * 1_000_000^12 +
      213845_101553_273252_243053_173950_384951_040607_051742_143033_091527_152029_000611)
    (by decide +kernel)

private lemma witness62 :
    ∃ G : SimpleGraph (Fin 62), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 14088 := by
  exact table 6 14088
    (((((223661_031026_375159_014251_224954_233441_101131_091825_202954_072140_010617_063657 * 1_000_000^12 +
      141519_394550_121635_122526_144446_104049_073258_122756_083260_093844_000423_052258) * 1_000_000^12 +
      262861_071543_011524_193655_243853_083855_535759_063452_182057_424758_053144_144849) * 1_000_000^12 +
      001127_024354_212829_134056_091739_055659_033355_253752_162134_136061_165160_334850) * 1_000_000^12 +
      354753_041735_134752_020346_314350_283048_040837_272942_193941_113032_182333_023041) * 1_000_000^2 +
      204546_002445)
    (by decide +kernel)

private lemma witness70 :
    ∃ G : SimpleGraph (Fin 70), ConnCubic G ∧ (∑ i, ∑ j, G.dist i j) ≤ 18690 := by
  exact table 5 18690
    (((((275761_101213_293961_062861_353655_182444_030744_062050_495365_384252_013767_202223 * 1_000_000^12 +
      013949_011638_454665_283454_131754_163060_055963_485262_071147_303233_114959_112648) * 1_000_000^12 +
      055556_384464_232764_002640_031569_025862_172157_404243_215969_213658_156566_044854) * 1_000_000^12 +
      043337_103650_091325_021268_273167_505253_093169_314668_050625_145864_144347_204660) * 1_000_000^12 +
      192335_081222_073741_606263_091941_084156_151635_042468_245357_003056_293345_182232) * 1_000_000^10 +
      174751_000203_192951_185166_252645_081434_346367_104066_394355_283242)
    (by decide +kernel)

/-- The ordered sums of the explicit witnesses suffice for every
even order from 12 through 38. No enumeration of all graphs is needed. -/
private lemma finite_range (he : Even n) (lo : 12 ≤ n) (hi : n ≤ 38) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧
      G.diam ≤ D n + 1 := by
  obtain ⟨k, hk⟩ := he
  have : n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 26 ∨
      n = 28 ∨ n = 30 ∨ n = 32 ∨ n = 34 ∨ n = 36 ∨ n = 38 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact short_order 3 252 (by decide) (by decide) (by decide +kernel) witness12
  · exact short_order 3 378 (by decide) (by decide) (by decide +kernel) witness14
  · exact short_order 3 528 (by decide) (by decide) (by decide +kernel) witness16
  · exact short_order 3 702 (by decide) (by decide) (by decide +kernel) witness18
  · exact short_order 3 900 (by decide) (by decide) (by decide +kernel) witness20
  · exact short_order 3 1146 (by decide) (by decide) (by decide +kernel) witness22
  · exact short_order 4 1416 (by decide) (by decide) (by decide +kernel) witness24
  · exact short_order 4 1742 (by decide) (by decide) (by decide +kernel) witness26
  · exact short_order 4 2100 (by decide) (by decide) (by decide +kernel) witness28
  · exact short_order 4 2490 (by decide) (by decide) (by decide +kernel) witness30
  · exact short_order 4 2912 (by decide) (by decide) (by decide +kernel) witness32
  · exact short_order 4 3366 (by decide) (by decide) (by decide +kernel) witness34
  · exact short_order 4 3856 (by decide) (by decide) (by decide +kernel) witness36
  · exact short_order 4 4370 (by decide) (by decide) (by decide +kernel) witness38

/-- The two remaining small orders only need a diameter lower bound. -/
def H1 : Prop := ∀ n : ℕ, (n = 40 ∨ n = 42) → 5 ≤ D n

/-- At the remaining orders, replace a graph of excessive diameter
without increasing its Wiener index. No optimality is assumed. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 46 ≤ n → n ≠ 50 → n ≠ 58 → n ≠ 60 → n ≠ 62 → n ≠ 70 →
    ∀ H : SimpleGraph (Fin n), ConnCubic H → 5 ≤ H.diam →
    ∀ G : SimpleGraph (Fin n), ConnCubic G → H.diam + 1 < G.diam →
      ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ C.diam ≤ H.diam + 1 ∧ wiener C ≤ wiener G

theorem main : H1 → H2 → OMA.R_minimum_wiener_cubic_diameter_plus_one_R1.H2 := by
  intro low high n he hn hd
  by_cases small : n ≤ 38
  · exact finite_range he hn small
  by_cases med : n ≤ 44
  · obtain ⟨k, hk⟩ := he
    have : n = 40 ∨ n = 42 ∨ n = 44 := by omega
    rcases this with rfl | rfl | rfl
    · exact medium_order 4948 (.inr (low 40 (.inl rfl))) (by decide) witness40
    · exact medium_order 5566 (.inr (low 42 (.inr rfl))) (by decide) witness42
    · exact medium_order 6204 (.inl le_rfl) (by decide) witness44
  have hn46 : 46 ≤ n := by obtain ⟨k, hk⟩ := he; omega
  by_cases a58 : n = 58
  · subst n
    exact short_order 5 12008 (by decide) (by decide) (by decide +kernel) witness58
  by_cases a60 : n = 60
  · subst n
    exact short_order 5 13020 (by decide) (by decide) (by decide +kernel) witness60
  by_cases a62 : n = 62
  · subst n
    exact short_order 5 14088 (by decide) (by decide) (by decide +kernel) witness62
  by_cases a70 : n = 70
  · subst n
    exact short_order 5 18690 (by decide) (by decide) (by decide +kernel) witness70
  let S : Set ℕ := {d | ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = d}
  have hs : S.Nonempty := by
    by_contra h
    have emp := Set.not_nonempty_iff_eq_empty.mp h
    change 3 ≤ sInf S at hd
    rw [emp, Nat.sInf_empty] at hd
    omega
  obtain ⟨H, hh, eh⟩ := Nat.sInf_mem (s := S) hs
  change H.diam = D n at eh
  obtain ⟨G, hg, hmin⟩ := minimal_sum H hh
  have opt : ∀ K : SimpleGraph (Fin n), ConnCubic K → wiener G ≤ wiener K :=
    fun K hk => Nat.div_le_div_right (hmin K hk)
  by_cases good : G.diam ≤ D n + 1
  · exact ⟨G, hg, opt, good⟩
  have lo : 4 ≤ H.diam := by
    by_contra! lt
    obtain ⟨v⟩ := hh.1.nonempty
    have t := ball_cap hh v 3
    rw [covered hh v 3 (by omega)] at t
    norm_num at t
    omega
  by_cases d4 : H.diam ≤ 4
  · exfalso
    have rigid := rigid_four hh (by omega) d4
    have t := mass_bound hg 4 0 (by decide) (by omega)
    norm_num [sum_range_succ] at t
    rw [Nat.mul_comm n 37, Nat.mul_comm n 4, ← Nat.mul_assoc, Nat.mul_comm n 4] at t
    have := hmin H hh
    omega
  by_cases a50 : n = 50
  · subst n
    obtain ⟨C, hc, hc'⟩ := witness50
    have raw := (hmin C hc).trans hc'
    have bad := gap_five hg (by omega)
    exfalso
    omega
  obtain ⟨C, hc, dh, wc⟩ :=
    high n he hn46 a50 a58 a60 a62 a70 H hh (by omega) G hg (by omega)
  exact ⟨C, hc, fun K hk => wc.trans (opt K hk), by omega⟩

end OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1
