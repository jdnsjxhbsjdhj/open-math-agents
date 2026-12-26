import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1

/-
# Order 23 cuts via two density bounds and a smaller graph

An ordered count is twice the number of undirected edges. The first
and third hypotheses are the two outer ranges of a finite cut problem.
In the remaining range, fix one vertex of maximum degree and color it
false. All of its neighbors form an independent set. Once the residual
vertices have colors, every neighbor can be placed optimally on its
own. Identical attachment sets therefore need only their multiplicity.

For at most ten residual vertices, average all neighborhood cuts.
Each profile contributes at most 13 to the sum of undirected costs.
The degree second moment then gives a strict mean below 20. At the
other end, maximum degree six forces a six-regular graph with 69
edges. Deleting one edge and using parity proves that case.
The reduction does not rely on completeness of an extremal catalogue.
-/

-- Credit: @Wineondili
namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1_H2_R2

open Finset SimpleGraph
open scoped Classical

/-- The low range supplies a cut after deleting a single edge from a six-regular graph. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) ≤ 136 →
    ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ 38

/-- Residual problem after eliminating a maximum-degree vertex and all of its
neighbors. The multiplicity of a profile is the number of neighbors with that
set of attachments to the residual graph. -/
def H2 : Prop :=
  ∀ n d : ℕ, n + d = 22 → 11 ≤ n → n ≤ 15 → 7 ≤ d →
  ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.CliqueFree 3 →
  ∀ b : Finset (Fin n) → ℕ, (∑ P, b P) = d →
  (∀ P, 0 < b P → H.IsIndepSet (P : Set (Fin n)) ∧ P.card + 1 ≤ d) →
  (∀ i, H.degree i + (∑ P, if i ∈ P then b P else 0) ≤ d) →
  40 ≤ (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) →
  138 ≤ 2*d + (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) + 2*(∑ P, b P * P.card) →
  2*d + (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) + 2*(∑ P, b P * P.card) ≤ 174 →
  ∃ c : Fin n → Bool,
    (∑ i, ∑ j, if H.Adj i j ∧ c i = c j then 1 else 0 : ℕ) +
    2 * (∑ P, b P * min (P.filter (fun i => c i = true)).card
      (1 + (P.filter (fun i => c i = false)).card)) ≤ 38

/-- A cut for the upper band, where 20 monochromatic edges are allowed. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj], G.CliqueFree 3 →
    176 ≤ (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) →
    (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) ≤ 198 →
    ∃ c : Fin 23 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ 40

lemma degree_row {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (∑ x, if G.Adj v x then 1 else 0 : ℕ) = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]

/-- The ordered cost of every cut of a six-regular graph on 23 vertices
is congruent to two modulo four. -/
lemma regular_six_round (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (reg : ∀ i, G.degree i = 6) (c : Fin 23 → Bool)
    (hc : (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ 40) :
    (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ 38 := by
  let K : SimpleGraph (Fin 23) := {
    Adj := fun i j => G.Adj i j ∧ c i = true ∧ c j = true
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun i h => G.loopless.irrefl i h.1⟩ }
  let _ : DecidableRel K.Adj := fun i j =>
    inferInstanceAs (Decidable (G.Adj i j ∧ c i = true ∧ c j = true))
  let w (i j : Fin 23) := if c i = true then (if G.Adj i j then (1:ℕ) else 0) else 0
  have wh (i j : Fin 23) :
      (if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) + w i j + w j i =
      (if G.Adj i j then 1 else 0 : ℕ) + 2*(if K.Adj i j then 1 else 0 : ℕ) := by
    change _ = _ + 2 * (if G.Adj i j ∧ c i = true ∧ c j = true then (1 : ℕ) else 0)
    have casesC (x : Fin 23) : c x = false ∨ c x = true := by cases c x <;> simp
    rcases casesC i with hi|hi <;> rcases casesC j with hj|hj <;> by_cases he : G.Adj i j <;>
      simp [w, hi, hj, G.adj_comm j i, he]
  have hs : (∑ i, ∑ j, w i j) = 6*(univ.filter (fun i => c i = true)).card := by
    calc
      _ = ∑ i, if c i = true then 6 else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases h : c i = true
        · simp only [w, if_pos h, degree_row G, reg]
        · simp [w, h]
      _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
  have ht : (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) = 138 := by
    simp_rw [degree_row G, reg]
    simp
  have hq : (∑ i, ∑ j, if K.Adj i j then 1 else 0 : ℕ) = 2*K.edgeFinset.card := by
    simp_rw [degree_row K]
    exact K.sum_degrees_eq_twice_card_edges
  have hr : (∑ i, ∑ j, w j i) = 6*(univ.filter (fun i => c i = true)).card := by
    rw [sum_comm, hs]
  have equal := sum_congr (s₁ := univ) rfl (fun i _ =>
    sum_congr (s₁ := univ) rfl (fun j _ => wh i j))
  simp only [sum_add_distrib, ← mul_sum, hs, hr, ht, hq] at equal
  omega

lemma regular_six (h1 : H1) (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (reg : ∀ i, G.degree i = 6) :
    ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ 38 := by
  have htG : (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) = 138 := by
    simp_rw [degree_row G, reg]
    simp
  obtain ⟨u,v,huv⟩ : ∃ u v, G.Adj u v := by
    by_contra! h
    simp [h] at htG
  let K := G \ edge u v
  have leKG : K ≤ G := fun i j e => ((sdiff_adj _ _ _ _).mp e).1
  have tf : K.CliqueFree 3 := fun S h => ht S (IsNClique.mono leKG h)
  let e (i j : Fin 23) := if i = u ∧ j = v then (1:ℕ) else 0
  have sm : (∑ i, ∑ j, e i j) = 1 := by
    calc
      _ = ∑ i : Fin 23, if i = u then 1 else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases h : i = u <;> simp [e,h]
      _ = 1 := by simp
  have sr : (∑ i, ∑ j, e j i) = 1 := by rw [sum_comm, sm]
  have del (i j : Fin 23) :
      (if G.Adj i j then 1 else 0 : ℕ) =
        (if K.Adj i j then 1 else 0 : ℕ) + e i j + e j i := by
    by_cases h : i = u ∧ j = v
    · obtain ⟨rfl,rfl⟩ := h
      simp [K, sdiff_adj, edge_adj, huv, huv.ne, Ne.symm huv.ne, e]
    by_cases g : j = u ∧ i = v
    · obtain ⟨rfl,rfl⟩ := g
      simp [K, sdiff_adj, edge_adj, huv.symm, huv.ne, Ne.symm huv.ne, e]
    have gg : ¬ (i = v ∧ j = u) := fun t => g t.symm
    simp [K, sdiff_adj, edge_adj, e, h, g, gg]
  have hk : (∑ i, ∑ j, if K.Adj i j then 1 else 0 : ℕ) ≤ 136 := by
    simp_rw [del] at htG
    simp only [sum_add_distrib, sm, sr] at htG
    omega
  obtain ⟨c,hc⟩ := h1 K tf hk
  refine ⟨c, regular_six_round G reg c ?_⟩
  have keep (i j : Fin 23) :
      (if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤
        (if K.Adj i j ∧ c i = c j then 1 else 0 : ℕ) + e i j + e j i := by
    by_cases h : c i = c j
    · simpa only [h, eq_self_iff_true, and_true] using (del i j).le
    simp [h]
  apply le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => keep i j)))
  simp only [sum_add_distrib, sm, sr]
  omega

lemma compress {n : ℕ} (A : Finset (Fin 23)) (P : Fin 23 → Finset (Fin n))
    (b : Finset (Fin n) → ℕ) (hb : ∀ S, b S = (A.filter (fun x => P x = S)).card)
    (w : Finset (Fin n) → ℕ) :
    (∑ x ∈ A, w (P x)) = ∑ S, b S * w S := by
  rw [← sum_fiberwise A P (fun x => w (P x))]
  apply sum_congr rfl
  intro S _
  rw [hb, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2

lemma split_row {n : ℕ} (v : Fin 23) (A : Finset (Fin 23)) (hv : v ∉ A)
    (f : Fin n ↪ Fin 23) (hf : univ.map f = univ \ insert v A) (w : Fin 23 → ℕ) :
    (∑ i, w i) = w v + (∑ x ∈ A, w x) + ∑ j, w (f j) := by
  rw [← sum_map univ f w, hf, ← sum_insert hv, add_comm]
  exact (sum_sdiff (subset_univ (insert v A))).symm

/-- Sum ordered pairs by the center, its independent neighborhood and the residual. -/
lemma split_pairs {n : ℕ} (v : Fin 23) (A : Finset (Fin 23)) (hv : v ∉ A)
    (f : Fin n ↪ Fin 23) (hf : univ.map f = univ \ insert v A)
    (w : Fin 23 → Fin 23 → ℕ) (sym : ∀ i j, w i j = w j i)
    (diag : w v v = 0) (out : ∀ i, w v (f i) = 0)
    (ind : ∀ x ∈ A, ∀ y ∈ A, w x y = 0) :
    (∑ i, ∑ j, w i j) = (∑ i, ∑ j, w (f i) (f j)) +
      2 * ∑ x ∈ A, (w x v + ∑ j, w x (f j)) := by
  have row := split_row v A hv f hf
  have center : ∑ j, w v j = ∑ x ∈ A, w x v := by
    rw [row (w v)]
    simp only [diag, out, sum_const_zero, add_zero, zero_add]
    exact sum_congr rfl fun x _ => sym v x
  have neighbors : (∑ x ∈ A, ∑ j, w x j) = ∑ x ∈ A, (w x v + ∑ j, w x (f j)) := by
    refine sum_congr rfl fun x hx => ?_
    rw [row (w x), sum_eq_zero (ind x hx), add_zero]
  have outside : (∑ i, ∑ j, w (f i) j) =
      (∑ x ∈ A, ∑ i, w x (f i)) + ∑ i, ∑ j, w (f i) (f j) := by
    rw [sum_comm (s := A), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [row (w (f i)), sym (f i) v, out, zero_add]
    exact congrArg (· + ∑ j, w (f i) (f j)) (sum_congr rfl fun x _ => sym (f i) x)
  rw [row (fun i => ∑ j, w i j), center, neighbors, outside, sum_add_distrib]
  omega

lemma profile_row {n : ℕ} (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (f : Fin n ↪ Fin 23) (P : Fin 23 → Finset (Fin n))
    (hp : ∀ x i, i ∈ P x ↔ G.Adj x (f i)) (x : Fin 23) (c : Fin n → Bool) (a : Bool) :
    (∑ j, if G.Adj x (f j) ∧ a = c j then 1 else 0 : ℕ) = ((P x).filter (fun i => c i = a)).card := by
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext i
  simp [hp, eq_comm (a := a)]

/-- Given a residual coloring, all neighbors of the center choose their
cheaper side independently. The formula counts each undirected edge twice. -/
lemma extend_color {n : ℕ} (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (v : Fin 23)
    (A : Finset (Fin 23)) (ha : ∀ x, x ∈ A ↔ G.Adj v x) (hv : v ∉ A)
    (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y)
    (f : Fin n ↪ Fin 23) (hf : univ.map f = univ \ insert v A)
    (P : Fin 23 → Finset (Fin n)) (hp : ∀ x i, i ∈ P x ↔ G.Adj x (f i))
    (b : Finset (Fin n) → ℕ) (hb : ∀ S, b S = (A.filter (fun x => P x = S)).card)
    (c : Fin n → Bool) :
    ∃ g : Fin 23 → Bool,
    (∑ i, ∑ j, if G.Adj i j ∧ g i = g j then 1 else 0 : ℕ) =
      (∑ i, ∑ j, if G.Adj (f i) (f j) ∧ c i = c j then 1 else 0 : ℕ) +
      2 * (∑ S, b S * min (S.filter (fun i => c i = true)).card
        (1 + (S.filter (fun i => c i = false)).card)) := by
  let r (S : Finset (Fin n)) := (S.filter (fun i => c i = true)).card
  let l (S : Finset (Fin n)) := 1 + (S.filter (fun i => c i = false)).card
  let pick (S : Finset (Fin n)) := decide (r S ≤ l S)
  let g (x : Fin 23) := if x ∈ A then pick (P x) else
    if x = v then false else Function.extend f c (fun _ => false) x
  have gv : g v = false := by simp [g, hv]
  have non (i : Fin n) : f i ≠ v ∧ f i ∉ A := by
    have hi : f i ∈ univ.map f := mem_map.mpr ⟨i, mem_univ _, rfl⟩
    rw [hf] at hi
    simpa using hi
  have gf (i : Fin n) : g (f i) = c i := by
    simp only [g, if_neg (non i).2, if_neg (non i).1, f.injective.extend_apply]
  have ga (x : Fin 23) (hx : x ∈ A) : g x = pick (P x) := by simp [g, hx]
  let w (i j : Fin 23) := if G.Adj i j ∧ g i = g j then (1 : ℕ) else 0
  have sym (i j : Fin 23) : w i j = w j i := by
    simp only [w, G.adj_comm i j, eq_comm (a := g i)]
  have out (i : Fin n) : w v (f i) = 0 := by
    have hh : ¬ G.Adj v (f i) := mt (ha (f i)).mpr (non i).2
    simp [w, hh]
  have independent : ∀ x ∈ A, ∀ y ∈ A, w x y = 0 := by
    intro x hx y hy
    simp [w, ind x hx y hy]
  refine ⟨g, ?_⟩
  change (∑ i, ∑ j, w i j) = _ + 2 * ∑ S, b S * min (r S) (l S)
  rw [split_pairs v A hv f hf w sym (by simp [w]) out independent,
      ← compress A P b hb (fun S => min (r S) (l S))]
  congr 1
  · simp only [w, gf]
  · refine congrArg (2 * ·) (sum_congr rfl fun x hx => ?_)
    have hadj := ((ha x).mp hx).symm
    simp only [w, gv, gf, hadj, true_and, profile_row G f P hp, ga x hx, pick]
    by_cases h : r (P x) ≤ l (P x)
    · simp only [decide_eq_true h, Bool.true_eq_false, if_false, zero_add, min_eq_left h]
      rfl
    · simp only [decide_eq_false h, if_true, min_eq_right (le_of_not_ge h)]
      rfl

lemma edge_decomposition {n : ℕ} (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (v : Fin 23)
    (A : Finset (Fin 23)) (ha : ∀ x, x ∈ A ↔ G.Adj v x) (hv : v ∉ A)
    (ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y)
    (f : Fin n ↪ Fin 23) (hf : univ.map f = univ \ insert v A)
    (P : Fin 23 → Finset (Fin n)) (hp : ∀ x i, i ∈ P x ↔ G.Adj x (f i))
    (b : Finset (Fin n) → ℕ) (hb : ∀ S, b S = (A.filter (fun x => P x = S)).card) :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) =
      2*A.card + (∑ i, ∑ j, if G.Adj (f i) (f j) then 1 else 0 : ℕ) + 2*(∑ S, b S * S.card) ∧
    (∀ x ∈ A, G.degree x = 1 + (P x).card) ∧
    (∀ i, G.degree (f i) = (G.comap f).degree i + (∑ S, if i ∈ S then b S else 0)) := by
  let w (i j : Fin 23) := if G.Adj i j then (1 : ℕ) else 0
  have sym (i j : Fin 23) : w i j = w j i := by simp only [w, G.adj_comm i j]
  have out (i : Fin n) : w v (f i) = 0 := by
    have hi : f i ∈ univ.map f := mem_map.mpr ⟨i, mem_univ _, rfl⟩
    rw [hf] at hi
    have h : f i ∉ A := fun h => (mem_sdiff.mp hi).2 (mem_insert_of_mem h)
    simp [w, ← ha, h]
  have independent : ∀ x ∈ A, ∀ y ∈ A, w x y = 0 := by
    intro x hx y hy
    simp [w, ind x hx y hy]
  have atv (x : Fin 23) (hx : x ∈ A) : w x v = 1 := if_pos ((ha x).mp hx).symm
  have size (x : Fin 23) : (∑ j, w x (f j)) = (P x).card := by
    simp only [w, sum_boole, Nat.cast_id]
    congr 1
    ext i
    simp [hp]
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i, ∑ j, w i j) = 2*A.card + (∑ i, ∑ j, w (f i) (f j)) + _
    rw [split_pairs v A hv f hf w sym (by simp [w]) out independent, sum_add_distrib,
        show (∑ x ∈ A, w x v) = A.card from
          (sum_congr rfl atv).trans (card_eq_sum_ones _).symm]
    simp_rw [size]
    rw [compress A P b hb Finset.card]
    omega
  · intro x hx
    rw [← degree_row G]
    change (∑ j, w x j) = _
    rw [split_row v A hv f hf (w x), atv x hx, sum_eq_zero (independent x hx), size, add_zero]
  · intro i
    rw [← degree_row G, ← degree_row (G.comap f)]
    change (∑ j, w (f i) j) = (∑ j, w (f i) (f j)) + _
    rw [split_row v A hv f hf (w (f i)), sym (f i) v, out, zero_add, add_comm]
    congr 1
    calc
      _ = ∑ x ∈ A, if i ∈ P x then 1 else 0 := by
        apply sum_congr rfl
        intro x _
        rw [sym]
        simp [w, hp]
      _ = _ := by
        rw [compress A P b hb (fun S => if i ∈ S then 1 else 0)]
        simp

/-- A neighborhood is independent, so the cut whose true side is that
neighborhood charges only edges disjoint from the neighborhood. -/
lemma neigh_identity {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (x : Fin n) :
    (∑ i, ∑ j, if H.Adj i j ∧ decide (H.Adj x i) = decide (H.Adj x j) then 1 else 0 : ℕ) +
      2 * (∑ i ∈ H.neighborFinset x, H.degree i) =
    (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) := by
  let a (i j : Fin n) := if H.Adj x i then (if H.Adj i j then (1 : ℕ) else 0) else 0
  have ap (i j : Fin n) :
      (if H.Adj i j ∧ decide (H.Adj x i) = decide (H.Adj x j) then 1 else 0 : ℕ) +
        a i j + a j i = (if H.Adj i j then 1 else 0 : ℕ) := by
    by_cases he : H.Adj i j
    · by_cases hi : H.Adj x i <;> by_cases hj : H.Adj x j
      · exact (H.isIndepSet_neighborSet_of_triangleFree ht x hi hj he.ne he).elim
      all_goals simp [a, he, he.symm, hi, hj]
    · simp [a, he, H.adj_comm j i]
  have ax : (∑ i, ∑ j, a i j) = ∑ i ∈ H.neighborFinset x, H.degree i := by
    rw [neighborFinset_eq_filter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : H.Adj x i
    · simp only [a, if_pos h, degree_row H]
    · simp [a, h]
  have ar : (∑ i, ∑ j, a j i) = ∑ i ∈ H.neighborFinset x, H.degree i := by
    rw [sum_comm, ax]
  have hs := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => ap i j
  simp only [sum_add_distrib, ax, ar] at hs
  omega

lemma all_neighborhoods {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (sn : n ≤ 10)
    (ge : 40 ≤ (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ)) :
    (∑ x, ∑ i, ∑ j, if H.Adj i j ∧ decide (H.Adj x i) = decide (H.Adj x j)
      then 1 else 0 : ℕ) + 640 ≤ 72 * n := by
  have dg (i : Fin n) :
      (∑ x, if H.Adj x i then H.degree i else 0) = H.degree i * H.degree i := by
    simp only [H.adj_comm _ i]
    rw [← sum_filter, sum_const, ← H.neighborFinset_eq_filter,
      H.card_neighborFinset_eq_degree, smul_eq_mul]
  have sq : (∑ x, ∑ i ∈ H.neighborFinset x, H.degree i) = ∑ i, H.degree i * H.degree i := by
    simp_rw [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => dg i
  have low (a : ℕ) : 8*a ≤ a*a + 16 := by
    have l : (8:ℤ)*a ≤ (a:ℤ)*a + 16 := by nlinarith only [sq_nonneg ((a:ℤ)-4)]
    exact_mod_cast l
  have lower := sum_le_sum (s := univ) fun i _ => low (H.degree i)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at lower
  have equality := sum_congr (s₁ := univ) rfl fun x _ => neigh_identity H ht x
  rw [sum_add_distrib, ← mul_sum, sq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at equality
  simp_rw [degree_row H] at ge
  simp_rw [degree_row H] at equality
  have dt := Nat.mul_le_mul sn (le_refl (∑ i, H.degree i))
  have diff := Nat.mul_le_mul_left (10-n) ge
  rw [Nat.sub_mul, Nat.sub_mul] at diff
  omega

/-- In an independent profile of size p, a vertex with q neighbors receives
charge min(q,1+p−q). Only p=3 and p=5 might exceed 13 total charges by the
trivial maximum. In those cases vertices with at most half the profile as
neighbors must account for enough edges inside the complement. -/
lemma ten_arithmetic (p m k t s : ℕ) (sz : m+p ≤ 10) (et : 20 ≤ s + m*k)
    (lt : t + ((p+1)/2 - p/2)*k ≤ m*((p+1)/2))
    (st : s + t + 2*((p+1)/2 - p/2)*k ≤ m*(p+1)) :
    t ≤ 13 := by
  by_contra bad
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
      p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
        p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
  all_goals first | omega | skip
  · have : k = 0 := by omega
    rw [this, mul_zero] at et
    omega
  · have aux : m*k ≤ 5*k := Nat.mul_le_mul_right _ (by omega)
    omega

lemma ten_charge {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (sn : n ≤ 10)
    (ge : 40 ≤ (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ))
    (P : Finset (Fin n)) (hp : H.IsIndepSet (P : Set (Fin n))) :
    (∑ x, min (P.filter (fun i => decide (H.Adj x i) = true)).card
        (1 + (P.filter (fun i => decide (H.Adj x i) = false)).card)) ≤ 13 := by
  let p := P.card
  let B := univ \ P
  let m := B.card
  let q (x : Fin n) := (P.filter (H.Adj x)).card
  let z (x : Fin n) := (P.filter (fun i => ¬ H.Adj x i)).card
  let φ (x : Fin n) := min (q x) (1+z x)
  let low (x : Fin n) := if 2*q x ≤ p then (1:ℕ) else 0
  let k := ∑ x ∈ B, low x
  let t := ∑ x ∈ B, φ x
  let s := ∑ x ∈ B, q x
  let a (i j : Fin n) := if H.Adj i j then (1:ℕ) else 0
  have sz : m+p ≤ 10 := by
    have hs : m+p = n := by
      simpa only [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ P)
    exact hs.trans_le sn
  have qp (x : Fin n) : q x + z x = p := card_filter_add_card_filter_not (H.Adj x)
  have qeq (x : Fin n) : q x = ∑ i ∈ P, a x i := card_filter _ _
  have none (x : Fin n) (hx : x ∈ P) : q x = 0 := by
    rw [qeq]
    refine sum_eq_zero fun y hy => if_neg ?_
    exact fun e => hp hx hy e.ne e
  have core : (∑ x ∈ P, ∑ y, a x y) = s := by
    refine (show (∑ x ∈ P, ∑ y, a x y) = ∑ x ∈ P, ∑ y ∈ B, a x y from ?_).trans ?_
    · refine sum_congr rfl fun x hx => ?_
      rw [← sum_sdiff (f := a x) (subset_univ P), ← qeq, none x hx, add_zero]
    · rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [qeq]
      exact sum_congr rfl fun x _ => by simp only [a, H.adj_comm x y]
  have total : (∑ i, ∑ j, a i j) = (∑ i ∈ B, ∑ j ∈ B, a i j) + s + s := by
    rw [← sum_sdiff (f := fun i => ∑ j, a i j) (subset_univ P), core]
    congr 1
    rw [show s = ∑ i ∈ B, q i from rfl, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [qeq]
    exact (sum_sdiff (subset_univ P)).symm
  have both (i j : Fin n) (adj : H.Adj i j) : q i + q j ≤ p := by
    have dis : Disjoint (P.filter (H.Adj i)) (P.filter (H.Adj j)) := by
      apply Finset.disjoint_left.mpr
      intro x hi hj
      exact H.isIndepSet_neighborSet_of_triangleFree ht x
        (mem_filter.mp hi).2.symm (mem_filter.mp hj).2.symm adj.ne adj
    change (P.filter (H.Adj i)).card + (P.filter (H.Adj j)).card ≤ P.card
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have cost (i j : Fin n) : a i j ≤ low i + low j := by
    by_cases h : H.Adj i j
    · have := both i j h
      simp only [a, if_pos h, low]
      split <;> split <;> omega
    simp [a,h]
  have et : 20 ≤ s + m*k := by
    have small := sum_le_sum (s := B) fun i _ =>
      sum_le_sum (s := B) fun j _ => cost i j
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at small
    change (∑ i ∈ B, ∑ j ∈ B, a i j) ≤ m*k + m*k at small
    change 40 ≤ ∑ i, ∑ j, a i j at ge
    rw [total] at ge
    omega
  let δ := (p+1)/2 - p/2
  have v1 (x : Fin n) : φ x + δ * low x ≤ (p+1)/2 := by
    have h := qp x
    unfold φ δ low
    split <;> simp only [mul_one, mul_zero] <;> omega
  have v2 (x : Fin n) : q x + φ x + 2 * δ * low x ≤ p+1 := by
    have h := qp x
    unfold φ δ low
    split <;> simp only [mul_one, mul_zero] <;> omega
  have lt := sum_le_sum (s := B) fun i _ => v1 i
  have st := sum_le_sum (s := B) fun i _ => v2 i
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at lt st
  rw [← mul_add] at st
  have bound : t ≤ 13 := ten_arithmetic p m k t s sz et lt st
  have vanish : ∑ i ∈ P, φ i = 0 := sum_eq_zero fun i hi => by simp [φ, none i hi]
  have cut : (∑ i, φ i) ≤ 13 := by
    rw [← sum_sdiff (f := φ) (subset_univ P), vanish, add_zero]
    exact bound
  simpa only [decide_eq_true_eq, decide_eq_false_iff_not] using cut

/-- Average all residual neighborhood cuts and extend each profile on its
own cheaper side. The margin is strict already at ten vertices. -/
lemma ten_cut {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (sn : n ≤ 10) (sz : n + d = 22)
    (ge : 40 ≤ (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ))
    (b : Finset (Fin n) → ℕ) (sum_b : (∑ P, b P) = d)
    (supp : ∀ P, 0 < b P → H.IsIndepSet (P : Set (Fin n)) ∧ P.card + 1 ≤ d) :
    ∃ c : Fin n → Bool,
    (∑ i, ∑ j, if H.Adj i j ∧ c i = c j then 1 else 0 : ℕ) +
    2 * (∑ P, b P * min (P.filter (fun i => c i = true)).card
      (1 + (P.filter (fun i => c i = false)).card)) ≤ 38 := by
  let c (x i : Fin n) := decide (H.Adj x i)
  let cost (x : Fin n) := ∑ i, ∑ j, if H.Adj i j ∧ c x i = c x j then (1:ℕ) else 0
  let loss (x : Fin n) (P : Finset (Fin n)) := min (P.filter (fun i => c x i = true)).card
      (1 + (P.filter (fun i => c x i = false)).card)
  have avg : (∑ x, cost x) + 640 ≤ 72 * n := all_neighborhoods H ht sn ge
  have weights : (∑ x, ∑ P, b P * loss x P) ≤ d*13 := by
    rw [sum_comm, ← sum_b, sum_mul]
    refine sum_le_sum fun P _ => ?_
    rw [← mul_sum]
    by_cases h : 0 < b P
    · exact Nat.mul_le_mul_left _ (ten_charge H ht sn ge P (supp P h).1)
    simp only [show b P = 0 by omega, zero_mul, le_refl]
  have parity : (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) = 2*H.edgeFinset.card := by
    simp_rw [degree_row H]
    exact H.sum_degrees_eq_twice_card_edges
  by_contra no
  have expensive (x : Fin n) : 40 ≤ cost x + 2 * ∑ P, b P * loss x P := by
    have bad : ¬ cost x + 2 * (∑ P, b P * loss x P) ≤ 38 := fun h => no ⟨c x,h⟩
    have eq := neigh_identity H ht x
    rw [parity] at eq
    change cost x + _ = _ at eq
    omega
  have total := sum_le_sum (s := univ) fun x _ => expensive x
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, ← mul_sum] at total
  omega

lemma residual_cut (h : H2) (n d : ℕ) (sz : n + d = 22) (hn : n ≤ 15) (hd : 7 ≤ d)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (ht : H.CliqueFree 3)
    (b : Finset (Fin n) → ℕ) (sum_b : (∑ P, b P) = d)
    (supp : ∀ P, 0 < b P → H.IsIndepSet (P : Set (Fin n)) ∧ P.card + 1 ≤ d)
    (degs : ∀ i, H.degree i + (∑ P, if i ∈ P then b P else 0) ≤ d)
    (lo : 138 ≤ 2*d + (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) + 2*(∑ P, b P * P.card))
    (hi : 2*d + (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) + 2*(∑ P, b P * P.card) ≤ 174) :
    ∃ c : Fin n → Bool,
    (∑ i, ∑ j, if H.Adj i j ∧ c i = c j then 1 else 0 : ℕ) +
    2 * (∑ P, b P * min (P.filter (fun i => c i = true)).card
      (1 + (P.filter (fun i => c i = false)).card)) ≤ 38 := by
  by_cases near : (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) ≤ 38
  · refine ⟨fun _ => false, ?_⟩
    simpa using near
  have ge : 40 ≤ (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) := by
    simp_rw [degree_row H] at near ⊢
    have hsum := H.sum_degrees_eq_twice_card_edges
    omega
  by_cases small : n ≤ 10
  · exact ten_cut H ht small sz ge b sum_b supp
  exact h n d sz (by omega) hn hd H ht b sum_b supp degs ge lo hi

/-- Eliminate the star of a maximum-degree vertex, with the residual indexed
by Fin n. Every cost and edge count in the conclusion and hypotheses is ordered. -/
lemma star (h1 : H1) (h : H2) (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (ht : G.CliqueFree 3)
    (lo : 138 ≤ (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ))
    (hi : (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) ≤ 174) :
    ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ 38 := by
  obtain ⟨v, _, hv⟩ :=
    univ.exists_max_image (fun x => G.degree x) ⟨0, mem_univ _⟩
  by_cases hd : 7 ≤ G.degree v
  case neg =>
    have cap (x : Fin 23) (hx : x ∈ univ) : G.degree x ≤ 6 := le_trans (hv x hx) (by omega)
    have total := sum_le_sum cap
    have sum6 : (∑ _ : Fin 23, 6 : ℕ) = 138 := by simp
    simp_rw [degree_row G] at lo
    have eq : (∑ i, G.degree i) = ∑ _ : Fin 23, 6 := by omega
    exact regular_six h1 G ht (fun i => (sum_eq_sum_iff_of_le cap).mp eq i (mem_univ _))
  let A := G.neighborFinset v
  let d := A.card
  have ha : ∀ x, x ∈ A ↔ G.Adj v x := G.mem_neighborFinset v
  have nv : v ∉ A := fun e => G.loopless.irrefl _ ((ha v).mp e)
  have ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y := by
    intro x hx y hy hxy
    exact G.isIndepSet_neighborSet_of_triangleFree ht v
      ((ha x).mp hx) ((ha y).mp hy) hxy.ne hxy
  have bound (x : Fin 23) : G.degree x ≤ d :=
    (hv x (mem_univ x)).trans_eq (G.card_neighborFinset_eq_degree v).symm
  have hd' : 7 ≤ d := hd.trans_eq (G.card_neighborFinset_eq_degree v).symm
  let R := univ \ insert v A
  let n := R.card
  have sz : n + d = 22 := by
    have e := card_sdiff_add_card_eq_card (subset_univ (insert v A))
    rw [card_insert_of_notMem nv, card_univ, Fintype.card_fin] at e
    change n + (d+1) = 23 at e
    omega
  let f := (R.orderEmbOfFin (show R.card = n from rfl)).toEmbedding
  have hf : univ.map f = univ \ insert v A := R.map_orderEmbOfFin_univ _
  let P (x : Fin 23) := univ.filter (fun i => G.Adj x (f i))
  have hp (x : Fin 23) (i : Fin n) : i ∈ P x ↔ G.Adj x (f i) := by simp [P]
  let b (S : Finset (Fin n)) := (A.filter (fun x => P x = S)).card
  have hb : ∀ S, b S = (A.filter (fun x => P x = S)).card := fun _ => rfl
  have sum_b : ∑ S, b S = d := by
    simpa only [mul_one, sum_const, smul_eq_mul, d] using
      (compress A P b hb (fun _ => 1)).symm
  obtain ⟨count, prof, res⟩ := edge_decomposition G v A ha nv ind f hf P hp b hb
  have tf : (G.comap f).CliqueFree 3 :=
    CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨f, le_rfl⟩) ht
  have supp (S : Finset (Fin n)) (hs : 0 < b S) :
      (G.comap f).IsIndepSet (S : Set (Fin n)) ∧ S.card + 1 ≤ d := by
    obtain ⟨x,hx⟩ := card_pos.mp hs
    obtain ⟨ha, rfl⟩ := mem_filter.mp hx
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij hg
      exact G.isIndepSet_neighborSet_of_triangleFree ht x ((hp x i).mp hi)
        ((hp x j).mp hj) (f.injective.ne hij) hg
    · rw [Nat.add_comm, ← prof x ha]
      exact bound x
  have degs (i : Fin n) : (G.comap f).degree i + (∑ S, if i ∈ S then b S else 0) ≤ d := by
    rw [← res]
    exact bound _
  rw [count] at lo hi
  obtain ⟨c,hc⟩ := residual_cut h n d sz (by omega) hd' (G.comap f) tf b sum_b supp degs lo hi
  obtain ⟨g,hg⟩ := extend_color G v A ha nv ind f hf P hp b hb c
  exact ⟨g, hg.trans_le hc⟩

lemma low (h1 : H1) (h2 : H2) (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (h : (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) ≤ 174) :
    ∃ c : Fin 23 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ 38 := by
  by_cases e : (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) ≤ 136
  · exact h1 G ht e
  apply star h1 h2 G ht _ h
  simp_rw [degree_row G] at e ⊢
  have := G.sum_degrees_eq_twice_card_edges
  omega

lemma high (h1 : H1) (h2 : H2) (h3 : H3)
    (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (ht : G.CliqueFree 3)
    (h : (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) ≤ 198) :
    ∃ c : Fin 23 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ 40 := by
  by_cases e : (∑ i, ∑ j, if G.Adj i j then 1 else 0 : ℕ) ≤ 174
  · obtain ⟨c,hc⟩ := low h1 h2 G ht e
    exact ⟨c,hc.trans (by decide)⟩
  refine h3 G ht ?_ h
  simp_rw [degree_row G] at e ⊢
  have := G.sum_degrees_eq_twice_card_edges
  omega

/-- A cut of the relabeled induced subgraph extends arbitrarily outside the set. -/
lemma lift_cut (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (U : Finset (Fin 25)) (hu : U.card = 23) (B k : ℕ)
    (cut : ∀ (H : SimpleGraph (Fin 23)) [DecidableRel H.Adj], H.CliqueFree 3 →
      (∑ i, ∑ j, if H.Adj i j then 1 else 0 : ℕ) ≤ B →
      ∃ c : Fin 23 → Bool,
        (∑ i, ∑ j, if H.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ k)
    (he : (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j then 1 else 0 : ℕ) ≤ B) :
    ∃ c : Fin 25 → Bool, (∑ i ∈ U, ∑ j ∈ U,
      if G.Adj i j ∧ c i = c j then 1 else 0 : ℕ) ≤ k := by
  let f := (U.orderEmbOfFin hu).toEmbedding
  have heq : univ.map f = U := U.map_orderEmbOfFin_univ hu
  have tf : (G.comap f).CliqueFree 3 :=
    CliqueFree.comap (isContained_iff_exists_le_comap.mpr ⟨f, le_rfl⟩) ht
  rw [← heq, sum_map] at he
  simp only [sum_map] at he
  obtain ⟨c,hc⟩ := cut (G.comap f) tf he
  refine ⟨fun x => c (Function.invFun f x), ?_⟩
  simp only [← heq, sum_map, Function.leftInverse_invFun f.injective _]
  exact hc

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 G ht U hu _
  exact ⟨lift_cut G ht U hu 174 38 (low h1 h2), lift_cut G ht U hu 198 40 (high h1 h2 h3)⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1_H2_R2
