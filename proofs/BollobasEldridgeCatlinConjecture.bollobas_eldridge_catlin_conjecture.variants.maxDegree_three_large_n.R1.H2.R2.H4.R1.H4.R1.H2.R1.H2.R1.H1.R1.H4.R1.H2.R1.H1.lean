import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @huurou
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/33b699cc25a311ed596efcaa42bd1d8d23c68b9a/proofs/BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R1.H2.R2.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean
-- Adapted to the matching H1 declaration in reduction PR #373626.

/-!
Decomposition of a graph of maximum degree three.

Remove vertices with three neighbors that do not disconnect their component, as long as possible
(the set `J`). A count of edges shows that `J` has at most a quarter of the vertices, plus one for
each large component. In the rest, at most one edge that is not in the spanning forest leaves the
descendants of each vertex (`out_unique`). Thus, after the removal of the levels in one residue class,
each piece has at most two tops and bounded size (`pieces`).
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1

/-- The graph without the vertices of `J`. -/
def del {V : Type} (F : SimpleGraph V) (J : Finset V) : SimpleGraph V where
  Adj u v := F.Adj u v ∧ u ∉ J ∧ v ∉ J
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `J` is an independent set of vertices with three neighbors, and every other vertex of a large
component is connected to the root of the component outside `J`. -/
def Good {V : Type} (F : SimpleGraph V) (rep : V → V) (Lg : V → Prop) (J : Finset V) : Prop :=
  (∀ j ∈ J, Lg j ∧ rep j ≠ j) ∧
  (∀ j ∈ J, ∃ s : Finset V, s.card = 3 ∧ ∀ u ∈ s, F.Adj j u) ∧
  (∀ i ∈ J, ∀ j ∈ J, ¬ F.Adj i j) ∧
  ∀ v, v ∉ J → Lg v → (del F J).Reachable v (rep v)

/-- `v` is a descendant of `t`. -/
def D {V : Type} (par : V → V) (t v : V) : Prop := ∃ i : ℕ, par^[i] v = t

/-- A rooted spanning forest of the graph without `J`. -/
structure Forest {V : Type} (F : SimpleGraph V) (rep : V → V) (Lg : V → Prop) (J : Finset V)
    (lev : V → ℕ) (par : V → V) : Prop where
  p1 : ∀ v, v ∉ J → Lg v → rep v ≠ v → F.Adj v (par v) ∧ par v ∉ J ∧ lev v = lev (par v) + 1
  p2 : ∀ v, ¬ (v ∉ J ∧ Lg v ∧ rep v ≠ v) → par v = v
  p3 : ∀ v, rep v = v → lev v = 0
  p4 : ∀ u v, F.Adj u v → u ∉ J → v ∉ J → Lg u → lev u ≤ lev v + 1

theorem reach_rep {V : Type} {F : SimpleGraph V} {rep : V → V}
    (h1 : ∀ u v, F.Adj u v → rep u = rep v) {J : Finset V} {u v : V}
    (h : (del F J).Reachable u v) : rep u = rep v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (h1 _ _ hab.1).trans ih

theorem forest {V : Type} {F : SimpleGraph V} {rep : V → V} {Lg : V → Prop}
    (h1 : ∀ u v, F.Adj u v → rep u = rep v) (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    {J : Finset V} (hJ : Good F rep Lg J) : ∃ lev par, Forest F rep Lg J lev par := by
  classical
  have key : ∀ v, ∃ u, (v ∉ J ∧ Lg v ∧ rep v ≠ v) → (del F J).Adj v u ∧
      (del F J).dist v (rep v) = (del F J).dist u (rep u) + 1 := by
    intro v
    by_cases hv : v ∉ J ∧ Lg v ∧ rep v ≠ v
    · have hr := hJ.2.2.2 v hv.1 hv.2.1
      have e0 : ∀ u, F.Adj v u → rep u = rep v := fun u h => (h1 _ _ h).symm
      have hv3 := hv.2.2
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      clear hv hr
      generalize rep v = r at *
      cases p with
      | nil => exact absurd rfl hv3
      | @cons _ u _ hu q =>
        refine ⟨u, fun _ => ⟨hu, ?_⟩⟩
        rw [e0 u hu.1, ← hp]
        have a1 : (del F J).dist u r ≤ q.length := SimpleGraph.dist_le q
        obtain ⟨q', hq'⟩ := (show (del F J).Reachable u r from ⟨q⟩).exists_walk_length_eq_dist
        have a2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hu q')
        rw [← hp] at a2
        simp only [SimpleGraph.Walk.length_cons] at a2 ⊢
        omega
    · exact ⟨v, fun h => absurd h hv⟩
  choose f hf using key
  refine ⟨fun v => (del F J).dist v (rep v),
    fun v => if v ∉ J ∧ Lg v ∧ rep v ≠ v then f v else v, ?_, ?_, ?_, ?_⟩
  · intro v a b c
    have h := hf v ⟨a, b, c⟩
    simp only [if_pos (show v ∉ J ∧ Lg v ∧ rep v ≠ v from ⟨a, b, c⟩)]
    exact ⟨h.1.1, h.1.2.2, h.2⟩
  · intro v hv
    simp only [if_neg hv]
  · intro v hv
    simp [hv]
  · intro u v huv hu hv hLu
    have e : rep u = rep v := h1 _ _ huv
    obtain ⟨q, hq⟩ := (hJ.2.2.2 v hv (hL _ _ huv hLu)).exists_walk_length_eq_dist
    have hadj : (del F J).Adj u v := ⟨huv, hu, hv⟩
    have a := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj q)
    simp only [SimpleGraph.Walk.length_cons] at a
    show (del F J).dist u (rep u) ≤ (del F J).dist v (rep v) + 1
    rw [e]
    omega

section
variable {V : Type} {F : SimpleGraph V} {rep : V → V} {Lg : V → Prop} {J : Finset V}
  {lev : V → ℕ} {par : V → V}

theorem D_refl (t : V) : D par t t := ⟨0, rfl⟩

theorem D_eq {t v : V} (h : v = t) : D par t v := ⟨0, h⟩

theorem D_up {t v : V} (h : D par t (par v)) : D par t v := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by simpa [Function.iterate_succ_apply] using hi⟩

theorem D_trans {s t v : V} (h : D par s t) (h' : D par t v) : D par s v := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨i + j, by rw [Function.iterate_add_apply, hj, hi]⟩

theorem Forest.lev_le (hf : Forest F rep Lg J lev par) (v : V) : lev (par v) ≤ lev v := by
  by_cases h : v ∉ J ∧ Lg v ∧ rep v ≠ v
  · have := (hf.p1 v h.1 h.2.1 h.2.2).2.2
    omega
  · rw [hf.p2 v h]

theorem Forest.lev_D (hf : Forest F rep Lg J lev par) {t v : V} (h : D par t v) :
    lev t ≤ lev v := by
  obtain ⟨i, rfl⟩ := h
  induction i generalizing v with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih.trans (hf.lev_le v)

theorem Forest.keep (hf : Forest F rep Lg J lev par) (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    {v : V} (h1 : v ∉ J) (h2 : Lg v) : par v ∉ J ∧ Lg (par v) := by
  by_cases h : rep v ≠ v
  · have := hf.p1 v h1 h2 h
    exact ⟨this.2.1, hL _ _ this.1 h2⟩
  · rw [hf.p2 v (fun h' => h h'.2.2)]
    exact ⟨h1, h2⟩

theorem Forest.keepi (hf : Forest F rep Lg J lev par) (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    {v : V} (h1 : v ∉ J) (h2 : Lg v) (i : ℕ) : par^[i] v ∉ J ∧ Lg (par^[i] v) := by
  induction i generalizing v with
  | zero => exact ⟨h1, h2⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have := hf.keep hL h1 h2
    exact ih this.1 this.2

theorem Forest.back (hf : Forest F rep Lg J lev par) {t v : V} (h1 : t ∉ J) (h2 : Lg t)
    (h : D par t v) : v ∉ J ∧ Lg v := by
  by_cases hv : v ∉ J ∧ Lg v ∧ rep v ≠ v
  · exact ⟨hv.1, hv.2.1⟩
  · obtain ⟨i, hi⟩ := h
    have : par^[i] v = v := Function.iterate_fixed (hf.p2 v hv) i
    rw [this] at hi
    exact hi ▸ ⟨h1, h2⟩

/-- A nonroot vertex can be added to `J` when each child has an exit. -/
theorem key [DecidableEq V] (h1 : ∀ u v, F.Adj u v → rep u = rep v)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v) (hrr : ∀ v, rep (rep v) = rep v)
    (hJ : Good F rep Lg J) (hf : Forest F rep Lg J lev par) {w : V} (hw : w ∉ J) (hwL : Lg w)
    (hwr : rep w ≠ w) (hdeg : ∃ s : Finset V, s.card = 3 ∧ ∀ u ∈ s, F.Adj w u)
    (hwJ : ∀ u, F.Adj w u → u ∉ J)
    (hex : ∀ c, c ∉ J → Lg c → rep c ≠ c → par c = w →
      ∃ x y, D par c x ∧ y ∉ J ∧ F.Adj x y ∧ ¬ D par w y) : Good F rep Lg (insert w J) := by
  have ni : ∀ v, v ∉ J → v ≠ w → v ∉ insert w J := fun v a b h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact b h
    · exact a h
  have A : ∀ k v, lev v = k → v ∉ J → Lg v → ¬ D par w v →
      (del F (insert w J)).Reachable v (rep v) := by
    intro k
    induction k with
    | zero =>
      intro v hk a b c
      by_cases hr : rep v = v
      · rw [hr]
      · have := (hf.p1 v a b hr).2.2
        omega
    | succ k ih =>
      intro v hk a b c
      by_cases hr : rep v = v
      · rw [hr]
      · obtain ⟨q1, q2, q3⟩ := hf.p1 v a b hr
        have c' : ¬ D par w (par v) := fun h => c (D_up h)
        have r := ih (par v) (by omega) q2 (hL _ _ q1 b) c'
        rw [← h1 _ _ q1] at r
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨q1, ?_, ?_⟩) r
        · exact ni v a fun h => c (D_eq h)
        · exact ni _ q2 fun h => c' (D_eq h)
  have B : ∀ c, lev c = lev w + 1 → ∀ i v, par^[i] v = c → v ∉ J → Lg v →
      (del F (insert w J)).Reachable v c := by
    intro c hc i
    have nw : ∀ v, D par c v → v ≠ w := by
      rintro v hv rfl
      have := hf.lev_D hv
      omega
    induction i with
    | zero =>
      intro v hv _ _
      rw [← hv]
      exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro v hv a b
      rw [Function.iterate_succ_apply] at hv
      by_cases hr : rep v = v
      · rw [hf.p2 v (fun h => h.2.2 hr)] at hv
        exact ih v hv a b
      · obtain ⟨q1, q2, q3⟩ := hf.p1 v a b hr
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨q1, ?_, ?_⟩)
          (ih (par v) hv q2 (hL _ _ q1 b))
        · exact ni v a (nw v (D_up ⟨i, hv⟩))
        · exact ni _ q2 (nw _ ⟨i, hv⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨hwL, hwr⟩
    · exact hJ.1 j hj
  · intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hdeg
    · exact hJ.2.1 j hj
  · intro i hi j hj hij
    rcases Finset.mem_insert.1 hi with hi' | hi' <;>
      rcases Finset.mem_insert.1 hj with hj' | hj'
    · exact hij.ne (hi'.trans hj'.symm)
    · exact hwJ _ (hi' ▸ hij) hj'
    · exact hwJ _ (hj' ▸ hij.symm) hi'
    · exact hJ.2.2.1 i hi' j hj' hij
  · intro v hv hvL
    have a : v ∉ J := fun h => hv (Finset.mem_insert_of_mem h)
    have b : v ≠ w := fun h => hv (h ▸ Finset.mem_insert_self _ _)
    by_cases hD : D par w v
    · classical
      have h3 := Nat.find_spec hD
      have h4 := fun m => @Nat.find_min _ _ hD m
      generalize Nat.find hD = i at h3 h4
      cases i with
      | zero => exact absurd h3 b
      | succ i =>
        rw [Function.iterate_succ_apply'] at h3
        have h5 := h4 i (Nat.lt_succ_self i)
        obtain ⟨k1, k2⟩ := hf.keepi hL a hvL i
        have k3 : rep (par^[i] v) ≠ par^[i] v := by
          intro h
          rw [hf.p2 _ (fun h' => h'.2.2 h)] at h3
          exact h5 h3
        have k4 := (hf.p1 _ k1 k2 k3).2.2
        rw [h3] at k4
        obtain ⟨x, y, e1, e2, e3, e4⟩ := hex _ k1 k2 k3 h3
        obtain ⟨m1, m2⟩ := hf.back k1 k2 e1
        have r1 := B _ k4 i v rfl a hvL
        obtain ⟨i', hi'⟩ := e1
        have r2 := B _ k4 i' x hi' m1 m2
        have r3 := A _ y rfl e2 (hL _ _ e3 m2) e4
        have xw : x ≠ w := by
          rintro rfl
          have := hf.lev_D ⟨i', hi'⟩
          omega
        have yw : y ≠ w := fun h => e4 (D_eq h)
        have r4 : (del F (insert w J)).Reachable x y :=
          SimpleGraph.Adj.reachable ⟨e3, ni _ m1 xw, ni _ e2 yw⟩
        have r5 := (r1.trans r2.symm).trans (r4.trans r3)
        have := reach_rep h1 r5
        rw [hrr] at this
        rw [this]
        exact r5
    · exact A _ v rfl a hvL hD

/-- The edges that leave the descendants of `t`, without the edge to the parent of `t`. -/
def Out (F : SimpleGraph V) (J : Finset V) (par : V → V) (t x y : V) : Prop :=
  D par t x ∧ ¬ D par t y ∧ y ∉ J ∧ F.Adj x y ∧ ¬ (x = t ∧ y = par t)

/-- At most one edge leaves the descendants of `t`. -/
theorem out_unique [DecidableEq V] (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3)
    (h1 : ∀ u v, F.Adj u v → rep u = rep v)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v) (hrr : ∀ v, rep (rep v) = rep v)
    (hJ : Good F rep Lg J) (hmax : ∀ w ∉ J, ¬ Good F rep Lg (insert w J))
    (hf : Forest F rep Lg J lev par) (B : ℕ) (hB : ∀ v, lev v ≤ B) :
    ∀ k t, B - lev t = k → t ∉ J → Lg t → rep t ≠ t → ∀ x1 y1 x2 y2,
      Out F J par t x1 y1 → Out F J par t x2 y2 → x1 = x2 ∧ y1 = y2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t hk ht htL htr x1 y1 x2 y2 o1 o2
  by_contra hne
  obtain ⟨q1, q2, q3⟩ := hf.p1 t ht htL htr
  have ex : ∀ x y, Out F J par t x y → ∃ a, F.Adj t a ∧ a ∉ J ∧ a ≠ par t ∧
      ((x = t ∧ a = y) ∨ (par a = t ∧ rep a ≠ a ∧ D par a x)) := by
    rintro x y ⟨o1, o2, o3, o4, o5⟩
    by_cases hx : x = t
    · subst hx
      exact ⟨y, o4, o3, fun h => o5 ⟨rfl, h⟩, Or.inl ⟨rfl, rfl⟩⟩
    · classical
      obtain ⟨m1, m2⟩ := hf.back ht htL o1
      have h3 := Nat.find_spec o1
      have h4 := fun m => @Nat.find_min _ _ o1 m
      generalize Nat.find o1 = i at h3 h4
      cases i with
      | zero => exact absurd h3 hx
      | succ i =>
        rw [Function.iterate_succ_apply'] at h3
        have h5 := h4 i (Nat.lt_succ_self i)
        obtain ⟨k1, k2⟩ := hf.keepi hL m1 m2 i
        have k3 : rep (par^[i] x) ≠ par^[i] x := by
          intro h
          rw [hf.p2 _ (fun h' => h'.2.2 h)] at h3
          exact h5 h3
        obtain ⟨k4, k5, k6⟩ := hf.p1 _ k1 k2 k3
        rw [h3] at k4 k6
        refine ⟨par^[i] x, k4.symm, k1, ?_, Or.inr ⟨h3, k3, i, rfl⟩⟩
        intro h
        rw [h] at k6
        omega
  obtain ⟨a1, b1, b2, b3, b4⟩ := ex _ _ o1
  obtain ⟨a2, c1, c2, c3, c4⟩ := ex _ _ o2
  have hDc : ∀ a, par a = t → D par t a := fun a h => ⟨1, h⟩
  have ha : a1 ≠ a2 := by
    rintro rfl
    rcases b4 with ⟨rfl, rfl⟩ | ⟨b5, b6, b7⟩ <;> rcases c4 with ⟨rfl, c5⟩ | ⟨c5, c6, c7⟩
    · exact hne ⟨rfl, c5⟩
    · exact o1.2.1 (hDc _ c5)
    · subst c5
      exact o2.2.1 (hDc _ b5)
    · have hlev := (hf.p1 a1 b2 (hL _ _ b1 htL) b6).2.2
      rw [b5] at hlev
      have hBa := hB a1
      have oc : ∀ x y, Out F J par t x y → D par a1 x → Out F J par a1 x y := by
        rintro x y ⟨_, p2, p3, p4, _⟩ hx
        refine ⟨hx, fun h => p2 (D_trans (hDc _ b5) h), p3, p4, ?_⟩
        rintro ⟨_, h⟩
        rw [b5] at h
        exact p2 (D_eq h)
      exact hne (ih _ (by omega) a1 rfl b2 (hL _ _ b1 htL) b6 x1 y1 x2 y2
        (oc _ _ o1 b7) (oc _ _ o2 c7))
  have hs : ({par t, a1, a2} : Finset V).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, Ne.symm b3, Ne.symm c3, ha, rfl⟩
  have hsa : ∀ u ∈ ({par t, a1, a2} : Finset V), F.Adj t u ∧ u ∉ J := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨q1, q2⟩
    · exact ⟨b1, b2⟩
    · exact ⟨c1, c2⟩
  have hall : ∀ u, F.Adj t u → u ∈ ({par t, a1, a2} : Finset V) := by
    intro u hu
    by_contra hn
    have := hF t (insert u {par t, a1, a2}) (by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu
      · exact (hsa v hv).1)
    rw [Finset.card_insert_of_notMem hn, hs] at this
    omega
  refine hmax t ht (key h1 hL hrr hJ hf ht htL htr ⟨_, hs, fun u hu => (hsa u hu).1⟩
    (fun u hu => (hsa u (hall u hu)).2) ?_)
  intro c hc hcL hcr hct
  obtain ⟨d1, d2, d3⟩ := hf.p1 c hc hcL hcr
  rw [hct] at d1 d3
  have := hall c d1.symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h
  · rw [h] at d3
    omega
  · subst h
    rcases b4 with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact absurd (hDc _ hct) (h ▸ o1.2.1)
    · exact ⟨x1, y1, h, o1.2.2.1, o1.2.2.2.1, o1.2.1⟩
  · subst h
    rcases c4 with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact absurd (hDc _ hct) (h ▸ o2.2.1)
    · exact ⟨x2, y2, h, o2.2.2.1, o2.2.2.2.1, o2.2.1⟩

/-- Every large component whose vertices all have three neighbors meets `J`. -/
theorem meets [Fintype V] [DecidableEq V]
    (h1 : ∀ u v, F.Adj u v → rep u = rep v)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v) (hrr : ∀ v, rep (rep v) = rep v)
    (hJ : Good F rep Lg J) (hmax : ∀ w ∉ J, ¬ Good F rep Lg (insert w J))
    (hf : Forest F rep Lg J lev par) (S : Finset V) (hne : S.Nonempty)
    (hc : ∀ v ∈ S, ∀ u, F.Adj v u → u ∈ S) (hSJ : ∀ v ∈ S, v ∉ J ∧ Lg v)
    (h3 : ∀ v ∈ S, ∃ s : Finset V, s.card = 3 ∧ ∀ u ∈ s, F.Adj v u) : False := by
  obtain ⟨v, hv, hvm⟩ := S.exists_max_image lev hne
  have hvr : rep v ≠ v := by
    intro hr
    obtain ⟨s, hs, hs'⟩ := h3 v hv
    obtain ⟨u, hu⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    have hu := hs' u hu
    have huS := hc v hv u hu
    have e := h1 _ _ hu
    have : rep u ≠ u := by
      rw [← e, hr]
      exact hu.ne
    have a := (hf.p1 u (hSJ u huS).1 (hSJ u huS).2 this).2.2
    have b := hvm u huS
    have c := hf.p3 v hr
    omega
  refine hmax v (hSJ v hv).1 (key h1 hL hrr hJ hf (hSJ v hv).1 (hSJ v hv).2 hvr (h3 v hv)
    (fun u hu => (hSJ u (hc v hv u hu)).1) ?_)
  intro c hcJ hcL hcr hct
  obtain ⟨d1, d2, d3⟩ := hf.p1 c hcJ hcL hcr
  rw [hct] at d1 d3
  have := hvm c (hc v hv c d1.symm)
  omega
end

/-- The number of vertices in `J`. -/
theorem count {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {rep : V → V}
    {Lg : V → Prop} {J : Finset V} {lev : V → ℕ} {par : V → V}
    (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    (hJ : Good F rep Lg J) (hf : Forest F rep Lg J lev par) (N R : Finset V)
    (hN : ∀ v, v ∈ N ↔ Lg v) (hR : ∀ v, v ∈ R ↔ Lg v ∧ rep v = v) :
    4 * J.card ≤ N.card + 2 * R.card := by
  classical
  have hJN : J ⊆ N := fun j hj => (hN j).2 (hJ.1 j hj).1
  have hRK : R ⊆ N \ J := by
    intro v hv
    have := (hR v).1 hv
    exact Finset.mem_sdiff.2 ⟨(hN v).2 this.1, fun h => (hJ.1 v h).2 this.2⟩
  let E : Finset (V × V) := Finset.univ.filter fun p => p.1 ∈ N \ J ∧ F.Adj p.1 p.2
  have hE : E.card ≤ 3 * (N \ J).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) ?_ 3 ?_
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.1
    · intro b _
      have : ((E.filter fun a => a.1 = b).image Prod.snd).card = (E.filter fun a => a.1 = b).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        have hx := (Finset.mem_filter.1 hx).2
        have hy := (Finset.mem_filter.1 hy).2
        exact Prod.ext (hx.trans hy.symm) hxy
      rw [← this]
      apply hF b
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      rw [← hp2]
      exact (Finset.mem_filter.1 hp1).2.2
  let A1 : Finset (V × V) := E.filter fun p => p.2 ∈ J
  have hA1 : 3 * J.card ≤ A1.card := by
    refine Finset.mul_card_image_le_card_of_maps_to (f := Prod.snd) ?_ 3 ?_
    · intro p hp
      exact (Finset.mem_filter.1 hp).2
    · intro j hj
      obtain ⟨s, hs, hs'⟩ := hJ.2.1 j hj
      rw [← hs, ← Finset.card_image_of_injective s (f := fun u => (u, j))
        (fun a b h => (Prod.ext_iff.1 h).1)]
      apply Finset.card_le_card
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      have hu := hs' u hu
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finset.mem_sdiff.2 ⟨(hN u).2 (hL _ _ hu (hJ.1 j hj).1), ?_⟩, hu.symm⟩, hj⟩, rfl⟩
      exact fun h => hJ.2.2.1 j hj u h hu
  have hM : ∀ v ∈ (N \ J) \ R, F.Adj v (par v) ∧ par v ∉ J ∧ lev v = lev (par v) + 1 ∧
      v ∈ N \ J ∧ par v ∈ N \ J := by
    intro v hv
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 a
    have hLv := (hN v).1 a1
    have := hf.p1 v a2 hLv fun h => b ((hR v).2 ⟨hLv, h⟩)
    exact ⟨this.1, this.2.1, this.2.2, a,
      Finset.mem_sdiff.2 ⟨(hN _).2 (hL _ _ this.1 hLv), this.2.1⟩⟩
  let A2 : Finset (V × V) := ((N \ J) \ R).image fun v => (v, par v)
  let A3 : Finset (V × V) := ((N \ J) \ R).image fun v => (par v, v)
  have hA2 : A2.card = ((N \ J) \ R).card :=
    Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1
  have hA3 : A3.card = ((N \ J) \ R).card :=
    Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2
  have d23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨w, hw, h⟩ := Finset.mem_image.1 hq
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    simp only at e1 e2
    have a := (hM v hv).2.2.1
    have b := (hM w hw).2.2.1
    rw [e1] at b
    rw [← e2] at a
    omega
  have d1 : Disjoint A1 (A2 ∪ A3) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hp2 := (Finset.mem_filter.1 hp).2
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
      exact (hM v hv).2.1 hp2
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
      exact (Finset.mem_sdiff.1 (hM v hv).2.2.2.1).2 hp2
  have hsub : A1 ∪ (A2 ∪ A3) ⊆ E := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact (Finset.mem_filter.1 hp).1
    · rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hM v hv).2.2.2.1, (hM v hv).1⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hM v hv).2.2.2.2, (hM v hv).1.symm⟩
  have h5 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d23, hA2, hA3] at h5
  have h6 := Finset.card_sdiff_add_card_eq_card hRK
  have h7 := Finset.card_sdiff_add_card_eq_card hJN
  omega

/-- The number of vertices that reach `t` in exactly `i` parent steps. -/
theorem fib {V : Type} [Fintype V] [DecidableEq V] (par : V → V)
    (h : ∀ t, (Finset.univ.filter fun v => par v = t).card ≤ 4) (i : ℕ) :
    ∀ t, (Finset.univ.filter fun v => par^[i] v = t).card ≤ 4 ^ i := by
  induction i with
  | zero =>
    intro t
    rw [pow_zero]
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    have a : x = t := (Finset.mem_filter.1 hx).2
    have b : y = t := (Finset.mem_filter.1 hy).2
    exact a.trans b.symm
  | succ i ih =>
    intro t
    have := Finset.card_le_mul_card_image_of_maps_to (f := par)
      (s := Finset.univ.filter fun v => par^[i + 1] v = t)
      (t := Finset.univ.filter fun v => par^[i] v = t) (by
        intro v hv
        have := (Finset.mem_filter.1 hv).2
        rw [Function.iterate_succ_apply] at this
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩) 4 (by
        intro b _
        refine le_trans (Finset.card_le_card ?_) (h b)
        intro v hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩)
    calc _ ≤ _ := this
      _ ≤ 4 * 4 ^ i := Nat.mul_le_mul_left _ (ih t)
      _ = 4 ^ (i + 1) := by ring

theorem fib2 {V : Type} [Fintype V] [DecidableEq V] (par : V → V)
    (h : ∀ t, (Finset.univ.filter fun v => par v = t).card ≤ 4) (l : ℕ) (t : V) :
    (Finset.univ.filter fun v => ∃ i < l, par^[i] v = t).card ≤ l * 4 ^ l := by
  have h1 : (Finset.univ.filter fun v => ∃ i < l, par^[i] v = t) ⊆
      (Finset.range l).biUnion fun i => Finset.univ.filter fun v => par^[i] v = t := by
    intro v hv
    obtain ⟨i, hi, h⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  refine (Finset.card_le_card h1).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ (4 ^ l) ?_).trans (by simp)
  intro i hi
  exact (fib par h i t).trans (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.1 hi).le)

theorem band {l m m' : ℕ} (hl : 0 < l) (h : m ≤ m' + 1) (h' : m' ≤ m + 1)
    (a : m % l ≠ l - 1) (b : m' % l ≠ l - 1) : m / l = m' / l := by
  have key : ∀ x, x % l ≠ l - 1 → (x + 1) / l = x / l := by
    intro x hx
    have h1 := Nat.mod_lt x hl
    have h2 := Nat.div_add_mod x l
    rw [Nat.div_eq_iff hl]
    have h3 : x / l * l = l * (x / l) := Nat.mul_comm _ _
    constructor
    · omega
    · omega
  rcases (by omega : m = m' ∨ m = m' + 1 ∨ m' = m + 1) with rfl | rfl | rfl
  · rfl
  · exact key _ b
  · exact (key _ a).symm

/-- The large components fall into bounded pieces after the removal of few vertices. -/
theorem pieces {V : Type} [Fintype V] [LinearOrder V] {F : SimpleGraph V} {rep : V → V}
    {Lg : V → Prop} {J : Finset V} {lev : V → ℕ} {par : V → V}
    (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3)
    (h1 : ∀ u v, F.Adj u v → rep u = rep v)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    (hf : Forest F rep Lg J lev par)
    (hout : ∀ t, t ∉ J → Lg t → rep t ≠ t → ∀ x1 y1 x2 y2,
      Out F J par t x1 y1 → Out F J par t x2 y2 → x1 = x2 ∧ y1 = y2)
    (l : ℕ) (hl : 0 < l) (R : Finset V) (hR : ∀ v, v ∈ R ↔ Lg v ∧ rep v = v) :
    ∃ (Q : Finset V) (lab : V → V), l * Q.card ≤ Fintype.card V + l * (R.card * (l * 4 ^ l)) ∧
      (∀ u v, Lg u → u ∉ J → v ∉ J → u ∉ Q → v ∉ Q → F.Adj u v → lab u = lab v) ∧
      ∀ (t : V) (S : Finset V), (∀ v ∈ S, (Lg v ∧ v ∉ J ∧ v ∉ Q) ∧ lab v = t) →
        S.card ≤ 2 * (l * 4 ^ l) := by
  classical
  have hch : ∀ t, (Finset.univ.filter fun v => par v = t).card ≤ 4 := by
    intro t
    have h2 : (Finset.univ.filter fun v => par v = t) ⊆
        insert t (Finset.univ.filter fun v => F.Adj t v) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      by_cases h : v ∉ J ∧ Lg v ∧ rep v ≠ v
      · have := (hf.p1 v h.1 h.2.1 h.2.2).1
        rw [hv] at this
        exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, this.symm⟩)
      · rw [hf.p2 v h] at hv
        exact hv ▸ Finset.mem_insert_self _ _
    have h3 := hF t (Finset.univ.filter fun v => F.Adj t v) fun u hu => (Finset.mem_filter.1 hu).2
    have h4 := Finset.card_le_card h2
    have h5 := Finset.card_insert_le t (Finset.univ.filter fun v => F.Adj t v)
    omega
  have hlv : ∀ i v, v ∉ J → Lg v → i ≤ lev v → lev (par^[i] v) = lev v - i ∧
      (par^[i] v) ∉ J ∧ Lg (par^[i] v) ∧ rep (par^[i] v) = rep v := by
    intro i
    induction i with
    | zero => intro v a b _; exact ⟨rfl, a, b, rfl⟩
    | succ i ih =>
      intro v a b hi
      have hr : rep v ≠ v := fun h => by
        have := hf.p3 v h
        omega
      obtain ⟨q1, q2, q3⟩ := hf.p1 v a b hr
      rw [Function.iterate_succ_apply]
      obtain ⟨r1, r2, r3, r4⟩ := ih (par v) q2 (hL _ _ q1 b) (by omega)
      exact ⟨by omega, r2, r3, r4.trans (h1 _ _ q1).symm⟩
  have hroot : ∀ v, v ∉ J → Lg v → lev v = 0 → rep v = v := by
    intro v a b c
    by_contra h
    have := (hf.p1 v a b h).2.2
    omega
  -- the level class
  obtain ⟨a, ha, hac⟩ : ∃ a < l, l * (Finset.univ.filter fun v => lev v % l = a).card ≤
      Fintype.card V := by
    by_contra hcon
    push Not at hcon
    have h2 : Fintype.card V = ∑ a ∈ Finset.range l,
        (Finset.univ.filter fun v => lev v % l = a).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_coe.2
        (Finset.mem_range.2 (Nat.mod_lt _ hl))
    have h3 : ∑ a ∈ Finset.range l, Fintype.card V < ∑ a ∈ Finset.range l,
        l * (Finset.univ.filter fun v => lev v % l = a).card :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hl⟩
        fun a ha => hcon a (Finset.mem_range.1 ha)
    rw [← Finset.mul_sum, ← h2] at h3
    simp at h3
  let Q1 := Finset.univ.filter fun v => lev v % l = a
  let Q2 := Finset.univ.filter fun v => v ∉ J ∧ Lg v ∧ lev v ≤ a
  have hQ2 : Q2.card ≤ R.card * (l * 4 ^ l) := by
    rw [Nat.mul_comm]
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun v => par^[lev v] v) ?_ _ ?_
    · intro v hv
      obtain ⟨_, b1, b2, b3⟩ := Finset.mem_filter.1 hv
      obtain ⟨r1, r2, r3, r4⟩ := hlv (lev v) v b1 b2 le_rfl
      exact (hR _).2 ⟨r3, hroot _ r2 r3 (by omega)⟩
    · intro t _
      refine (Finset.card_le_card ?_).trans (fib2 par hch l t)
      intro v hv
      obtain ⟨hv, e⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lev v,
        lt_of_le_of_lt (Finset.mem_filter.1 hv).2.2.2 ha, e⟩
  let i : V → ℕ := fun v => (lev v - (a + 1)) % l
  let top : V → V := fun v => par^[i v] v
  let W : V → Prop := fun v => Lg v ∧ v ∉ J ∧ v ∉ Q1 ∪ Q2
  have hW : ∀ v, W v → a + 1 ≤ lev v ∧ (lev v - (a + 1)) % l ≠ l - 1 ∧ i v ≤ lev v - (a + 1) := by
    rintro v ⟨b1, b2, b3⟩
    rw [Finset.mem_union, not_or] at b3
    have c1 : ¬ lev v ≤ a := fun h => b3.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, b2, b1, h⟩)
    have c2 : lev v % l ≠ a := fun h => b3.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    refine ⟨by omega, fun h => c2 ?_, Nat.mod_le _ _⟩
    have e1 := Nat.div_add_mod (lev v - (a + 1)) l
    rw [h] at e1
    have e2 : lev v = a + l * ((lev v - (a + 1)) / l + 1) := by
      rw [Nat.mul_add]
      omega
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have htop : ∀ v, W v → lev (top v) = (a + 1) + l * ((lev v - (a + 1)) / l) ∧ top v ∉ J ∧
      Lg (top v) ∧ rep (top v) ≠ top v := by
    intro v hv
    obtain ⟨b1, b2, b3⟩ := hW v hv
    obtain ⟨r1, r2, r3, r4⟩ := hlv (i v) v hv.2.1 hv.1 (by omega)
    have e1 := Nat.div_add_mod (lev v - (a + 1)) l
    have e2 : i v = (lev v - (a + 1)) % l := rfl
    have e3 : lev (top v) = (a + 1) + l * ((lev v - (a + 1)) / l) := by
      show lev (par^[i v] v) = _
      omega
    refine ⟨e3, r2, r3, fun h => ?_⟩
    have := hf.p3 _ h
    omega
  have hbd : ∀ x y, W x → W y → F.Adj x y → lev (top x) = lev (top y) := by
    intro x y hx hy hxy
    have p1 := hf.p4 x y hxy hx.2.1 hy.2.1 hx.1
    have p2 := hf.p4 y x hxy.symm hy.2.1 hx.2.1 hy.1
    rw [(htop x hx).1, (htop y hy).1, band hl (m := lev x - (a + 1)) (m' := lev y - (a + 1))
      (by omega) (by omega) (hW x hx).2.1 (hW y hy).2.1]
  have hO : ∀ x y, W x → W y → F.Adj x y → top x ≠ top y → Out F J par (top x) x y := by
    intro x y hx hy hxy hne
    refine ⟨⟨i x, rfl⟩, ?_, hy.2.1, hxy, ?_⟩
    · rintro ⟨j, hj⟩
      have e := hbd x y hx hy hxy
      obtain ⟨b1, b2, b3⟩ := hW y hy
      have hj' : j ≤ lev y := by
        by_contra hcon
        obtain ⟨m, rfl⟩ : ∃ m, j = m + lev y := ⟨j - lev y, by omega⟩
        obtain ⟨r1, r2, r3, r4⟩ := hlv (lev y) y hy.2.1 hy.1 le_rfl
        have r5 := hroot _ r2 r3 (by omega)
        rw [Function.iterate_add_apply,
          Function.iterate_fixed (hf.p2 _ fun h => h.2.2 r5) m] at hj
        exact (htop x hx).2.2.2 (hj ▸ r5)
      have r := (hlv j y hy.2.1 hy.1 hj').1
      have r' := (hlv (i y) y hy.2.1 hy.1 (by omega)).1
      rw [hj] at r
      have r'' : lev (top y) = lev y - i y := r'
      have : j = i y := by omega
      subst this
      exact hne hj.symm
    · rintro ⟨_, h⟩
      obtain ⟨c1, c2, c3, c4⟩ := htop x hx
      have r := (hf.p1 _ c2 c3 c4).2.2
      have e := hbd x y hx hy hxy
      have p2 := hf.p4 x y hxy hx.2.1 hy.2.1 hx.1
      obtain ⟨b1, b2, b3⟩ := hW y hy
      have r' := (hlv (i y) y hy.2.1 hy.1 (by omega)).1
      have r'' : lev (top y) = lev y - i y := r'
      rw [← h] at r
      have hx' : lev (top x) ≤ lev x := by
        have r' := (hlv (i x) x hx.2.1 hx.1 (by have := (hW x hx).2.2; omega)).1
        have r'' : lev (top x) = lev x - i x := r'
        omega
      omega
  have huq : ∀ x1 y1 x2 y2, W x1 → W y1 → W x2 → W y2 → F.Adj x1 y1 → F.Adj x2 y2 →
      top x1 ≠ top y1 → top x2 ≠ top y2 → top x1 = top x2 → top y1 = top y2 := by
    intro x1 y1 x2 y2 a1 a2 a3 a4 a5 a6 a7 a8 a9
    obtain ⟨c1, c2, c3, c4⟩ := htop x1 a1
    have o1 := hO x1 y1 a1 a2 a5 a7
    have o2 := hO x2 y2 a3 a4 a6 a8
    rw [← a9] at o2
    rw [(hout _ c2 c3 c4 _ _ _ _ o1 o2).2]
  let K : V → V → Prop := fun s t => ∃ x y, W x ∧ W y ∧ F.Adj x y ∧ top x = s ∧ top y = t ∧ s ≠ t
  have hKu : ∀ s t t', K s t → K s t' → t = t' := by
    rintro s t t' ⟨x, y, b1, b2, b3, rfl, rfl, b4⟩ ⟨x', y', c1, c2, c3, c4, rfl, c5⟩
    exact huq x y x' y' b1 b2 c1 c2 b3 c3 b4 (c4 ▸ c5) c4.symm
  have hKs : ∀ s t, K s t → K t s := by
    rintro s t ⟨x, y, b1, b2, b3, b4, b5, b6⟩
    exact ⟨y, x, b2, b1, b3.symm, b5, b4, b6.symm⟩
  let p : V → V := fun s => if h : ∃ t, K s t then h.choose else s
  have hp1 : ∀ s t, K s t → p s = t := by
    intro s t h
    have h' : ∃ t, K s t := ⟨t, h⟩
    simp only [p, dif_pos h']
    exact hKu _ _ _ h'.choose_spec h
  have hp2 : ∀ s, p s = s ∨ p (p s) = s := by
    intro s
    by_cases h : ∃ t, K s t
    · obtain ⟨t, h⟩ := h
      right
      rw [hp1 _ _ h]
      exact hp1 _ _ (hKs _ _ h)
    · left
      simp only [p, dif_neg h]
  refine ⟨Q1 ∪ Q2, fun v => min (top v) (p (top v)), ?_, ?_, ?_⟩
  · have := Finset.card_union_le Q1 Q2
    calc l * (Q1 ∪ Q2).card ≤ l * (Q1.card + Q2.card) := Nat.mul_le_mul_left _ this
      _ = l * Q1.card + l * Q2.card := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add hac (Nat.mul_le_mul_left _ hQ2)
  · intro u v b1 b2 b3 b4 b5 huv
    have hu : W u := ⟨b1, b2, b4⟩
    have hv : W v := ⟨hL _ _ huv b1, b3, b5⟩
    by_cases h : top u = top v
    · simp only [h]
    · have k1 : K (top u) (top v) := ⟨u, v, hu, hv, huv, rfl, rfl, h⟩
      simp only [hp1 _ _ k1, hp1 _ _ (hKs _ _ k1)]
      exact min_comm _ _
  · intro t S hS
    have hsub : S ⊆
        (Finset.univ.filter fun v => ∃ i < l, par^[i] v = t) ∪
        (Finset.univ.filter fun v => ∃ i < l, par^[i] v = p t) := by
      intro v hv
      have hv : min (top v) (p (top v)) = t := (hS v hv).2
      have hi : i v < l := Nat.mod_lt _ hl
      have : top v = t ∨ top v = p t := by
        rcases min_choice (top v) (p (top v)) with h | h
        · exact Or.inl (h.symm.trans hv)
        · rw [h] at hv
          rcases hp2 (top v) with h' | h'
          · exact Or.inl (h'.symm.trans hv)
          · right
            rw [← hv, h']
      rcases this with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, i v, hi, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, i v, hi, h⟩)
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le (Finset.univ.filter fun v => ∃ i < l, par^[i] v = t)
      (Finset.univ.filter fun v => ∃ i < l, par^[i] v = p t)
    have h4 := fib2 par hch l t
    have h5 := fib2 par hch l (p t)
    omega

theorem col3 {V : Type} [DecidableEq V] {F : SimpleGraph V} (k : ℕ) :
    ∀ S : Finset V, S.card = k → (∀ S' ⊆ S, S'.Nonempty → ∃ v ∈ S', ∀ s ⊆ S',
      (∀ u ∈ s, F.Adj v u) → s.card ≤ 2) →
    ∃ c : V → Fin 3, ∀ u ∈ S, ∀ v ∈ S, F.Adj u v → c u ≠ c v := by
  classical
  induction k with
  | zero =>
    intro S hS _
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    intro S hS h
    obtain ⟨v, hv, hv2⟩ := h S subset_rfl (Finset.card_pos.1 (by omega))
    obtain ⟨c, hc⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
      fun S' hS' => h S' (hS'.trans (Finset.erase_subset _ _))
    obtain ⟨x, hx⟩ : ∃ x : Fin 3, x ∉ (S.filter fun u => F.Adj v u).image c := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun x _ => hcon x :
        (Finset.univ : Finset (Fin 3)) ⊆ (S.filter fun u => F.Adj v u).image c)
      have h2 := hv2 (S.filter fun u => F.Adj v u) (Finset.filter_subset _ _)
        fun u hu => (Finset.mem_filter.1 hu).2
      have h3 := Finset.card_image_le (s := S.filter fun u => F.Adj v u) (f := c)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hx' : ∀ u ∈ S, F.Adj v u → c u ≠ x := fun u hu hvu e =>
      hx (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, hvu⟩, e⟩)
    refine ⟨fun u => if u = v then x else c u, ?_⟩
    intro u hu w hw huw
    by_cases e1 : u = v <;> by_cases e2 : w = v
    · exact absurd (e1.trans e2.symm) huw.ne
    · simp only [e1, e2, if_true, if_false]
      exact (hx' w hw (e1 ▸ huw)).symm
    · simp only [e1, e2, if_true, if_false]
      exact hx' u hu (e2 ▸ huw.symm)
    · simp only [e1, e2, if_false]
      exact hc u (Finset.mem_erase.2 ⟨e1, hu⟩) w (Finset.mem_erase.2 ⟨e2, hw⟩) huw

/-- An independent set extends to an independent set of any size up to a quarter. -/
theorem extend {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3) (J : Finset V)
    (hJ : ∀ u ∈ J, ∀ v ∈ J, ¬ F.Adj u v) (k : ℕ) (h1 : J.card ≤ k)
    (h2 : 4 * k ≤ Fintype.card V + 1) :
    ∃ I : Finset V, J ⊆ I ∧ I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v := by
  classical
  obtain ⟨M, hM, hMm⟩ := (Finset.univ.filter fun M : Finset V => J ⊆ M ∧
    ∀ u ∈ M, ∀ v ∈ M, ¬ F.Adj u v).exists_max_image Finset.card
    ⟨J, Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_rfl, hJ⟩⟩
  obtain ⟨_, hJM, hMi⟩ := Finset.mem_filter.1 hM
  have hdom : (Finset.univ : Finset V) ⊆
      M.biUnion fun v => insert v (Finset.univ.filter fun u => F.Adj v u) := by
    intro u _
    by_contra hu
    have h3 : u ∉ M := fun h => hu (Finset.mem_biUnion.2 ⟨u, h, Finset.mem_insert_self _ _⟩)
    have h4 : ∀ v ∈ M, ¬ F.Adj v u := fun v hv h => hu (Finset.mem_biUnion.2
      ⟨v, hv, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩)
    have h5 := hMm (insert u M) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hJM.trans (Finset.subset_insert _ _), by
        intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with ha' | ha' <;>
          rcases Finset.mem_insert.1 hb with hb' | hb'
        · exact hab.ne (ha'.trans hb'.symm)
        · exact h4 b hb' (ha' ▸ hab.symm)
        · exact h4 a ha' (hb' ▸ hab)
        · exact hMi a ha' b hb' hab⟩)
    rw [Finset.card_insert_of_notMem h3] at h5
    omega
  have h3 := (Finset.card_le_card hdom).trans (Finset.card_biUnion_le_card_mul _ _ 4 (by
    intro v _
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hF v _ ?_))
    exact fun u hu => (Finset.mem_filter.1 hu).2))
  rw [Finset.card_univ] at h3
  obtain ⟨I, a, b, c⟩ := Finset.exists_subsuperset_card_eq hJM h1 (by omega : k ≤ M.card)
  exact ⟨I, a, c, fun u hu v hv => hMi u (b hu) v (b hv)⟩

/-- Combinatorial form of the decomposition. -/
theorem decomp {V : Type} [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3) (l N₀ k : ℕ) (hl : 0 < l)
    (hk : 4 * k ≤ Fintype.card V + 1) :
    ∃ (I Q Q' : Finset V) (r : ℕ) (c : V → Fin 4) (b : V → V), I.card = k ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧ N₀ * r ≤ Fintype.card V ∧
      l * Q.card ≤ Fintype.card V + l * (r * (l * 4 ^ l)) ∧
      4 * Q'.card ≤ Fintype.card V + 2 * r - 4 * k ∧
      (∀ u v, u ∉ I → v ∉ I → F.Adj u v → c u ≠ c v) ∧
      (∀ v, v ∉ I → v ∉ Q ∪ Q' → c v ≠ 3) ∧
      (∀ u v, u ∉ I → v ∉ I → u ∉ Q ∪ Q' → v ∉ Q ∪ Q' → F.Adj u v → b u = b v) ∧
      ∀ (t : V) (S : Finset V), (∀ v ∈ S, v ∉ I ∧ v ∉ Q ∪ Q' ∧ b v = t) →
        S.card ≤ N₀ + 2 * (l * 4 ^ l) := by
  classical
  let rep : V → V := fun v => (F.connectedComponentMk v).out
  have hrc : ∀ v, F.connectedComponentMk (rep v) = F.connectedComponentMk v :=
    fun v => Quot.out_eq _
  have h0 : ∀ u v, F.Reachable u v → rep u = rep v := fun u v h =>
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound h)
  have h1 : ∀ u v, F.Adj u v → rep u = rep v := fun u v h => h0 _ _ h.reachable
  have h2 : ∀ v, F.Reachable v (rep v) := fun v =>
    (SimpleGraph.ConnectedComponent.exact (hrc v)).symm
  have hrr : ∀ v, rep (rep v) = rep v := fun v => (h0 _ _ (h2 v)).symm
  let sz : V → ℕ := fun v => (Finset.univ.filter fun u => rep u = rep v).card
  have hsz : ∀ u v, rep u = rep v → sz u = sz v := fun u v h => by simp only [sz, h]
  let Lg : V → Prop := fun v => N₀ < sz v
  have hL : ∀ u v, F.Adj u v → Lg u → Lg v := fun u v h h' => by
    show N₀ < sz v
    rw [← hsz _ _ (h1 _ _ h)]
    exact h'
  have hE : Good F rep Lg ∅ := by
    refine ⟨by simp, by simp, by simp, fun v _ _ => ?_⟩
    refine (h2 v).mono ?_
    intro a b hab
    exact ⟨hab, by simp, by simp⟩
  obtain ⟨J, hJ, hJm⟩ := (Finset.univ.filter fun J : Finset V => Good F rep Lg J).exists_max_image
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hE⟩⟩
  have hJ := (Finset.mem_filter.1 hJ).2
  have hmax : ∀ w ∉ J, ¬ Good F rep Lg (insert w J) := by
    intro w hw h
    have := hJm _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [Finset.card_insert_of_notMem hw] at this
    omega
  obtain ⟨lev, par, hf⟩ := forest h1 hL hJ
  have hout := fun t => out_unique hF h1 hL hrr hJ hmax hf (Finset.univ.sup lev)
    (fun v => Finset.le_sup (Finset.mem_univ v)) _ t rfl
  let N := Finset.univ.filter fun v => Lg v
  let R := Finset.univ.filter fun v => Lg v ∧ rep v = v
  let RS := Finset.univ.filter fun v => (¬ Lg v ∧ 4 ≤ sz v) ∧ rep v = v
  have hR : ∀ v, v ∈ R ↔ Lg v ∧ rep v = v := fun v => by simp [R]
  have hN : ∀ v, v ∈ N ↔ Lg v := fun v => by simp [N]
  have c1 := count hF hL hJ hf N R hN hR
  have c2 : N₀ * R.card ≤ N.card := by
    refine Finset.mul_card_image_le_card_of_maps_to (f := rep) ?_ N₀ ?_
    · intro v hv
      refine (hR _).2 ⟨?_, hrr v⟩
      show N₀ < sz (rep v)
      rw [hsz _ _ (hrr v)]
      exact (hN v).1 hv
    · intro t ht
      obtain ⟨a, b⟩ := (hR t).1 ht
      refine le_trans (Nat.le_of_lt a) (Finset.card_le_card ?_)
      intro u hu
      have hu := (Finset.mem_filter.1 hu).2
      refine Finset.mem_filter.2 ⟨(hN u).2 ?_, hu.trans b⟩
      show N₀ < sz u
      rw [hsz _ _ hu]
      exact a
  have c3 : 4 * RS.card ≤ (Finset.univ \ N).card := by
    refine Finset.mul_card_image_le_card_of_maps_to
      (s := (Finset.univ \ N).filter fun v => 4 ≤ sz v) (f := rep) ?_ 4 ?_ |>.trans
      (Finset.card_le_card (Finset.filter_subset _ _))
    · intro v hv
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
      have a := (Finset.mem_sdiff.1 a).2
      rw [hN] at a
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, ?_⟩, hrr v⟩
      · show ¬ N₀ < sz (rep v)
        rw [hsz _ _ (hrr v)]
        exact a
      · rw [hsz _ _ (hrr v)]
        exact b
    · intro t ht
      obtain ⟨⟨a, b⟩, d⟩ := (Finset.mem_filter.1 ht).2
      refine le_trans b (Finset.card_le_card ?_)
      intro u hu
      have hu := (Finset.mem_filter.1 hu).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩,
        ?_⟩, hu.trans d⟩
      · rw [hN]
        show ¬ N₀ < sz u
        rw [hsz _ _ hu]
        exact a
      · rw [hsz _ _ hu]
        exact b
  have c4 : (Finset.univ \ N).card + N.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hRS : ∀ v, v ∈ RS ↔ (¬ Lg v ∧ 4 ≤ sz v) ∧ rep v = v := fun v => by simp [RS]
  -- the independent set
  have hJi : ∀ u ∈ J ∪ RS, ∀ v ∈ J ∪ RS, ¬ F.Adj u v := by
    intro u hu v hv huv
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    · exact hJ.2.2.1 u hu v hv huv
    · exact ((hRS v).1 hv).1.1 (hL _ _ huv (hJ.1 u hu).1)
    · exact ((hRS u).1 hu).1.1 (hL _ _ huv.symm (hJ.1 v hv).1)
    · have := h1 _ _ huv
      rw [((hRS u).1 hu).2, ((hRS v).1 hv).2] at this
      exact huv.ne this
  have c5 := Finset.card_union_le J RS
  obtain ⟨J', hJ', hJ'c⟩ := Finset.exists_subset_card_eq (min_le_left (J ∪ RS).card k)
  obtain ⟨I, hI1, hI2, hI3⟩ := extend hF J' (fun u hu v hv => hJi u (hJ' hu) v (hJ' hv)) k
    (hJ'c ▸ min_le_right _ _) hk
  obtain ⟨Q, lab, d1, d2, d3⟩ := pieces hF h1 hL hf hout l hl R hR
  -- the coloring
  have hcl : ∀ S' : Finset V, S' ⊆ Finset.univ \ (J ∪ RS) → S'.Nonempty → ∃ v ∈ S', ∀ s ⊆ S',
      (∀ u ∈ s, F.Adj v u) → s.card ≤ 2 := by
    intro S' hS' hne
    by_contra hcon
    push Not at hcon
    have e1 : ∀ v ∈ S', ∃ s : Finset V, s.card = 3 ∧ (∀ u ∈ s, F.Adj v u) ∧ s ⊆ S' := by
      intro v hv
      obtain ⟨s, a, b, c⟩ := hcon v hv
      have := hF v s b
      exact ⟨s, by omega, b, a⟩
    have e2 : ∀ v ∈ S', ∀ u, F.Adj v u → u ∈ S' := by
      intro v hv u hu
      obtain ⟨s, a, b, c⟩ := e1 v hv
      by_contra hn
      have := hF v (insert u s) (by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hu
        · exact b w hw)
      rw [Finset.card_insert_of_notMem fun h => hn (c h)] at this
      omega
    have e3 : ∀ u v, F.Reachable u v → u ∈ S' → v ∈ S' := by
      rintro u v ⟨p⟩
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih (e2 _ hu _ h)
    have e4 : ∀ v ∈ S', Lg v := by
      intro v hv
      by_contra hLv
      obtain ⟨s, a, b, c⟩ := e1 v hv
      have e5 : 4 ≤ sz v := by
        have : (insert v s).card = 4 := by
          rw [Finset.card_insert_of_notMem fun h => (b v h).ne rfl, a]
        rw [← this]
        apply Finset.card_le_card
        intro u hu
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.1 hu with rfl | hu
        · rfl
        · exact (h1 _ _ (b u hu)).symm
      have e6 := e3 _ _ (h2 v) hv
      refine (Finset.mem_sdiff.1 (hS' e6)).2 (Finset.mem_union_right _ ((hRS _).2 ⟨⟨?_, ?_⟩, hrr v⟩))
      · show ¬ N₀ < sz (rep v)
        rw [hsz _ _ (hrr v)]
        exact hLv
      · rw [hsz _ _ (hrr v)]
        exact e5
    exact meets h1 hL hrr hJ hmax hf S' hne e2
      (fun v hv => ⟨fun h => (Finset.mem_sdiff.1 (hS' hv)).2 (Finset.mem_union_left _ h), e4 v hv⟩)
      (fun v hv => by
        obtain ⟨s, a, b, _⟩ := e1 v hv
        exact ⟨s, a, b⟩)
  obtain ⟨c0, hc0⟩ := col3 _ _ rfl hcl
  have hout : ∀ v, v ∉ I → v ∉ Q ∪ ((J ∪ RS) \ J') → v ∉ Q ∧ v ∉ J ∪ RS := by
    intro v hv hv'
    rw [Finset.mem_union, not_or, Finset.mem_sdiff, not_and, not_not] at hv'
    exact ⟨hv'.1, fun h => hv (hI1 (hv'.2 h))⟩
  refine ⟨I, Q, (J ∪ RS) \ J', R.card, fun v => if v ∈ J ∪ RS then 3 else (c0 v).castSucc,
    fun v => if Lg v then lab v else rep v, hI2, hI3, by omega, d1, ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hJ'
    rw [hJ'c] at this
    omega
  · intro u v hu hv huv
    have hlt : ∀ x : Fin 3, x.castSucc ≠ (3 : Fin 4) := by decide
    by_cases e1 : u ∈ J ∪ RS <;> by_cases e2 : v ∈ J ∪ RS
    · exact absurd huv (hJi u e1 v e2)
    · simp only [if_pos e1, if_neg e2]
      exact (hlt _).symm
    · simp only [if_neg e1, if_pos e2]
      exact hlt _
    · simp only [if_neg e1, if_neg e2]
      intro h
      exact hc0 u (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, e1⟩) v
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, e2⟩) huv (Fin.castSucc_injective _ h)
  · intro v hv hv'
    have hlt : ∀ x : Fin 3, x.castSucc ≠ (3 : Fin 4) := by decide
    simp only [if_neg (hout v hv hv').2]
    exact hlt _
  · intro u v hu hv hu' hv' huv
    obtain ⟨a1, a2⟩ := hout u hu hu'
    obtain ⟨b1, b2⟩ := hout v hv hv'
    by_cases h : Lg u
    · simp only [if_pos h, if_pos (hL _ _ huv h)]
      exact d2 u v h (fun h => a2 (Finset.mem_union_left _ h))
        (fun h => b2 (Finset.mem_union_left _ h)) a1 b1 huv
    · simp only [if_neg h, if_neg (fun h' => h (hL _ _ huv.symm h'))]
      exact h1 _ _ huv
  · intro t S hS
    have g1 := d3 t (S.filter fun v => Lg v) (by
      intro v hv
      obtain ⟨hv, hLv⟩ := Finset.mem_filter.1 hv
      obtain ⟨a, b, e⟩ := hS v hv
      obtain ⟨a1, a2⟩ := hout v a b
      simp only [if_pos hLv] at e
      exact ⟨⟨hLv, fun h => a2 (Finset.mem_union_left _ h), a1⟩, e⟩)
    have g2 : (S.filter fun v => ¬ Lg v).card ≤ N₀ := by
      rcases (S.filter fun v => ¬ Lg v).eq_empty_or_nonempty with h | ⟨w, hw⟩
      · rw [h]
        simp
      · have hr : ∀ v ∈ S.filter fun v => ¬ Lg v, rep v = t := by
          intro v hv
          obtain ⟨hv, hLv⟩ := Finset.mem_filter.1 hv
          have e := (hS v hv).2.2
          simpa only [if_neg hLv] using e
        have hw2 : sz w ≤ N₀ := not_lt.1 (Finset.mem_filter.1 hw).2
        refine le_trans (Finset.card_le_card ?_) hw2
        intro v hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hr v hv).trans (hr w hw).symm⟩
    have g3 := Finset.card_filter_add_card_filter_not (s := S) (fun v => Lg v)
    omega

theorem guest (η : ℝ) (hη : 0 < η) : ∃ C : ℕ, ∀ (n k : ℕ) (F : SimpleGraph (Fin n))
    [DecidableRel F.Adj], F.maxDegree ≤ 3 → (1 - η) * (n : ℝ) ≤ 4 * (k : ℝ) → 4 * k ≤ n + 1 →
    ∃ (I Q : Finset (Fin n)) (c : Fin n → Fin 4) (b : Fin n → Fin n),
      I.card = k ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧ (Q.card : ℝ) ≤ η * n ∧
      (∀ u v, u ∉ I → v ∉ I → F.Adj u v → c u ≠ c v) ∧
      (∀ v, v ∉ I → v ∉ Q → c v ≠ 3) ∧
      (∀ u v, u ∉ I → v ∉ I → u ∉ Q → v ∉ Q → F.Adj u v → b u = b v) ∧
      ∀ t, (Finset.univ.filter fun v => v ∉ I ∧ v ∉ Q ∧ b v = t).card ≤ C := by
  obtain ⟨l, hl⟩ := exists_nat_gt (4 / η)
  have hl0 : (0 : ℝ) < l := lt_trans (by positivity) hl
  have hl1 : 0 < l := by exact_mod_cast hl0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * ((l * 4 ^ l : ℕ) + 1 : ℝ) / η)
  refine ⟨N₀ + 2 * (l * 4 ^ l), ?_⟩
  intro n k F _ hF hk1 hk2
  have hF' : ∀ v (s : Finset (Fin n)), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3 := by
    intro v s hs
    refine le_trans (Finset.card_le_card ?_) ((F.degree_le_maxDegree v).trans hF)
    intro u hu
    exact (F.mem_neighborFinset v u).2 (hs u hu)
  obtain ⟨I, Q, Q', r, c, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    decomp hF' l N₀ k hl1 (by simpa using hk2)
  rw [Fintype.card_fin] at a3 a4 a5
  refine ⟨I, Q ∪ Q', c, b, a1, a2, ?_, a6, a7, a8, ?_⟩
  · have b1 : ((Q ∪ Q').card : ℝ) ≤ Q.card + Q'.card := by
      exact_mod_cast Finset.card_union_le Q Q'
    generalize l * 4 ^ l = M at *
    have b2 : (l : ℝ) * Q.card ≤ n + l * (r * M) := by exact_mod_cast a4
    have b3 : (N₀ : ℝ) * r ≤ n := by exact_mod_cast a3
    have b4 : 4 * (Q'.card : ℝ) ≤ η * n + 2 * r := by
      by_cases h : 4 * k ≤ n + 2 * r
      · have : 4 * Q'.card + 4 * k ≤ n + 2 * r := by omega
        have : 4 * (Q'.card : ℝ) + 4 * k ≤ n + 2 * r := by exact_mod_cast this
        linarith
      · have : Q'.card = 0 := by omega
        rw [this]
        have : (0 : ℝ) ≤ η * n := by positivity
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        simp
        linarith
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [div_lt_iff₀ hη] at hl hN₀
    have b5 : 8 * ((M : ℝ) + 1) * r ≤ η * n := by
      calc 8 * ((M : ℝ) + 1) * r ≤ N₀ * η * r := mul_le_mul_of_nonneg_right hN₀.le hr
        _ = η * (N₀ * r) := by ring
        _ ≤ η * n := mul_le_mul_of_nonneg_left b3 hη.le
    have b6 : (Q.card : ℝ) ≤ η * n / 4 + r * M := by
      have e : (l : ℝ) * Q.card ≤ l * (η * n / 4 + r * M) := by
        have : (4 : ℝ) * n ≤ l * η * n := mul_le_mul_of_nonneg_right hl.le hn
        nlinarith
      exact le_of_mul_le_mul_left e hl0
    nlinarith
  · intro t
    exact a9 t _ fun v hv => (Finset.mem_filter.1 hv).2


end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1.guest
