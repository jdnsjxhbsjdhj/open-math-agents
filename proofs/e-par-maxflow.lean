import OMAStatements.S_e_par_maxflow
import Mathlib

namespace OMA.S_e_par_maxflow

open scoped BigOperators

/-! ### Section 1: Cut-Flow Identity, Weak Duality & Residual Superposition -/

lemma sum_skew_eq_zero {n : ℕ} (f : FlowMatrix n) (hskew : ∀ u v, f u v = -f v u)
    (S : Finset (Fin n)) :
    ∑ u ∈ S, ∑ v ∈ S, f u v = 0 := by
  have h1 : ∑ u ∈ S, ∑ v ∈ S, f u v = - ∑ u ∈ S, ∑ v ∈ S, f u v := by
    calc ∑ u ∈ S, ∑ v ∈ S, f u v
        = ∑ u ∈ S, ∑ v ∈ S, (-f v u) :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hskew u v))
      _ = - ∑ u ∈ S, ∑ v ∈ S, f v u := by simp [Finset.sum_neg_distrib]
      _ = - ∑ v ∈ S, ∑ u ∈ S, f v u := by rw [Finset.sum_comm]
  linarith

lemma cut_flow_and_weak_duality {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f : FlowMatrix n) (S : Finset (Fin n))
    (hf : IsValidFlow cap s t f) (hS : IsSTCut s t S) :
    flowVal f s = cutFlow f S ∧ flowVal f s ≤ cutCap cap S := by
  have hsum_lhs : ∑ u ∈ S, ∑ w : Fin n, f u w = flowVal f s := by
    rw [Finset.sum_eq_single s]
    · rfl
    · intro u hu hus
      have hut : u ≠ t := fun h => hS.2 (h ▸ hu)
      exact hf.2.2 u hus hut
    · intro hs; exact absurd hS.1 hs
  have hsum_rhs : ∑ u ∈ S, ∑ w : Fin n, f u w = cutFlow f S := by
    have hsplit : ∀ u ∈ S, ∑ w : Fin n, f u w = (∑ v ∈ S, f u v) + (∑ v ∈ Sᶜ, f u v) := by
      intro u _
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    calc ∑ u ∈ S, ∑ w : Fin n, f u w
        = ∑ u ∈ S, ((∑ v ∈ S, f u v) + (∑ v ∈ Sᶜ, f u v)) :=
          Finset.sum_congr rfl hsplit
      _ = (∑ u ∈ S, ∑ v ∈ S, f u v) + cutFlow f S := by
          rw [Finset.sum_add_distrib]; rfl
      _ = 0 + cutFlow f S := by rw [sum_skew_eq_zero f hf.1 S]
      _ = cutFlow f S := zero_add _
  have heq : flowVal f s = cutFlow f S := hsum_lhs.symm.trans hsum_rhs
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold cutFlow cutCap
  exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hf.2.1 u v))

lemma residual_superposition {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f g : FlowMatrix n)
    (hf : IsValidFlow cap s t f) (hg : IsResidualFlow cap s t f g) :
    IsValidFlow cap s t (addFlow f g) ∧
    flowVal (addFlow f g) s = flowVal f s + flowVal g s := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v
    unfold addFlow
    rw [hf.1 u v, hg.1 u v]
    ring
  · intro u v
    unfold addFlow
    have h := hg.2.1 u v
    unfold resCap at h
    linarith
  · intro v hvs hvt
    unfold addFlow
    rw [Finset.sum_add_distrib, hf.2.2 v hvs hvt, hg.2.2 v hvs hvt, add_zero]
  · unfold flowVal addFlow
    exact Finset.sum_add_distrib

/-! ### Section 2: Walks, Distances & Shortest-Path Lemmas -/

lemma hasWalkLen_zero_iff {n : ℕ} (G : Fin n → Fin n → Prop) (u v : Fin n) :
    HasWalkLen G 0 u v ↔ u = v := Iff.rfl

lemma hasWalkLen_trans {n : ℕ} {G : Fin n → Fin n → Prop} {k₁ k₂ : ℕ} {u v w : Fin n}
    (h1 : HasWalkLen G k₁ u v) (h2 : HasWalkLen G k₂ v w) :
    HasWalkLen G (k₁ + k₂) u w := by
  induction k₂ generalizing w with
  | zero =>
      rw [hasWalkLen_zero_iff] at h2
      simpa [h2] using h1
  | succ k ih =>
      rcases h2 with ⟨x, hvx, hxw⟩
      exact ⟨x, ih hvx, hxw⟩

lemma graphDist_le_n {n : ℕ} (G : Fin n → Fin n → Prop) (s u : Fin n) :
    graphDist G s u ≤ n := by
  classical
  unfold graphDist
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

lemma graphDist_self {n : ℕ} (G : Fin n → Fin n → Prop) (s : Fin n) :
    graphDist G s s = 0 := by
  classical
  unfold graphDist
  have h : ∃ k < n, HasWalkLen G k s s := ⟨0, s.pos, rfl⟩
  rw [dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h ⟨s.pos, rfl⟩)

lemma graphDist_spec {n : ℕ} (G : Fin n → Fin n → Prop) (s u : Fin n)
    (hlt : graphDist G s u < n) :
    HasWalkLen G (graphDist G s u) s u := by
  classical
  unfold graphDist at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Nat.find_spec h).2
  · omega

lemma graphDist_le_of_hasWalkLen {n : ℕ} (G : Fin n → Fin n → Prop) (s u : Fin n)
    {k : ℕ} (hw : HasWalkLen G k s u) :
    graphDist G s u ≤ k := by
  by_cases hkn : k < n
  · classical
    unfold graphDist
    have h : ∃ j < n, HasWalkLen G j s u := ⟨k, hkn, hw⟩
    rw [dif_pos h]
    exact Nat.find_min' h ⟨hkn, hw⟩
  · exact le_trans (graphDist_le_n G s u) (le_of_not_gt hkn)

lemma graphDist_triangle {n : ℕ} (G : Fin n → Fin n → Prop) (s u v : Fin n)
    (huv : G u v) : graphDist G s v ≤ graphDist G s u + 1 := by
  by_cases hu : graphDist G s u < n
  · have hw : HasWalkLen G (graphDist G s u + 1) s v :=
      ⟨u, graphDist_spec G s u hu, huv⟩
    exact graphDist_le_of_hasWalkLen G s v hw
  · have hle : graphDist G s v ≤ n := graphDist_le_n G s v
    omega

lemma hasWalkLen_short_of_hasWalkLen {n : ℕ} (G : Fin n → Fin n → Prop) (s : Fin n) :
    ∀ k (u : Fin n), HasWalkLen G k s u → ∃ j < n, HasWalkLen G j s u := by
  intro k u hw
  classical
  have hex : ∃ j, HasWalkLen G j s u := ⟨k, hw⟩
  let m := Nat.find hex
  have hm : HasWalkLen G m s u := Nat.find_spec hex
  have hmin : ∀ j, HasWalkLen G j s u → m ≤ j := fun j hj => Nat.find_min' hex hj
  suffices hmn : m < n from ⟨m, hmn, hm⟩
  by_contra hge
  have hnm : n ≤ m := le_of_not_gt hge
  -- Extract a function `v : Fin (m + 1) → Fin n` along the walk of length `m`
  have hex_seq : ∀ d (x : Fin n), HasWalkLen G d s x →
      ∃ seq : ℕ → Fin n, seq 0 = s ∧ seq d = x ∧
        ∀ i < d, G (seq i) (seq (i + 1)) := by
    intro d
    induction d with
    | zero =>
        intro x hx
        rw [hasWalkLen_zero_iff] at hx
        refine ⟨fun _ => s, rfl, hx, fun i hi => by omega⟩
    | succ d ih =>
        intro x ⟨y, hy, hyx⟩
        obtain ⟨seq, h0, hd, hstep⟩ := ih y hy
        refine ⟨fun i => if i ≤ d then seq i else x, ?_, ?_, ?_⟩
        · simp [h0]
        · simp
        · intro i hi
          by_cases hid : i < d
          · have h1 : i ≤ d := le_of_lt hid
            have h2 : i + 1 ≤ d := hid
            simp [h1, h2, hstep i hid]
          · have hieq : i = d := by omega
            subst hieq
            simp [hd, hyx]
  obtain ⟨seq, h0, hlast, hstep⟩ := hex_seq m u hm
  have hnot_inj : ¬ Function.Injective (fun i : Fin (m + 1) => seq i.1) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
    omega
  rw [Function.Injective] at hnot_inj
  push_neg at hnot_inj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab_eq.symm hab_ne.symm (by omega)
  -- Build a strictly shorter walk of length `m - (b - a)` from `s` to `u`
  have hwalk_prefix : ∀ r ≤ m, HasWalkLen G r s (seq r) := by
    intro r
    induction r with
    | zero => intro _; rw [h0]; rfl
    | succ r ih =>
        intro hr
        exact ⟨seq r, ih (by omega), hstep r (by omega)⟩
  have hwalk_suffix : ∀ len, b.1 + len ≤ m →
      HasWalkLen G len (seq b.1) (seq (b.1 + len)) := by
    intro len
    induction len with
    | zero => intro _; simp [hasWalkLen_zero_iff]
    | succ len ih =>
        intro hlen
        have hprev := ih (by omega)
        have hedge := hstep (b.1 + len) (by omega)
        exact ⟨seq (b.1 + len), hprev, by simpa [Nat.add_assoc] using hedge⟩
  have h1 : HasWalkLen G a.1 s (seq a.1) := hwalk_prefix a.1 (by omega)
  have h2 : HasWalkLen G (m - b.1) (seq b.1) (seq (b.1 + (m - b.1))) :=
    hwalk_suffix (m - b.1) (by omega)
  have h2' : HasWalkLen G (m - b.1) (seq a.1) u := by
    rw [hab_eq]
    have hbm : b.1 + (m - b.1) = m := by omega
    simpa [hbm, hlast] using h2
  have hshort : HasWalkLen G (a.1 + (m - b.1)) s u := hasWalkLen_trans h1 h2'
  have hle := hmin _ hshort
  omega

lemma graphDist_lt_n_iff_hasWalk {n : ℕ} (G : Fin n → Fin n → Prop) (s u : Fin n) :
    graphDist G s u < n ↔ ∃ k, HasWalkLen G k s u := by
  constructor
  · intro hlt
    exact ⟨graphDist G s u, graphDist_spec G s u hlt⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, hjn, hj⟩ := hasWalkLen_short_of_hasWalkLen G s k u hk
    exact lt_of_le_of_lt (graphDist_le_of_hasWalkLen G s u hj) hjn

/-! ### Section 3: Max-Flow Min-Cut Characterization & Constructive Existence -/

lemma cut_of_unreachable {n : ℕ} (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n)
    (hst : s ≠ t) (hf : IsValidFlow cap s t f)
    (hunreach : graphDist (resAdj cap f) s t = n) :
    ∃ S : Finset (Fin n), IsSTCut s t S ∧ flowVal f s = cutCap cap S := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => graphDist (resAdj cap f) s v < n)
  have hsS : s ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, graphDist_self]
    exact s.pos
  have htS : t ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hunreach]
    omega
  have hST : IsSTCut s t S := ⟨hsS, htS⟩
  refine ⟨S, hST, ?_⟩
  rw [(cut_flow_and_weak_duality cap s t f S hf hST).1]
  unfold cutFlow cutCap
  refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => ?_))
  have hu_lt : graphDist (resAdj cap f) s u < n := (Finset.mem_filter.mp hu).2
  have hv_not : ¬ graphDist (resAdj cap f) s v < n := by
    intro hlt
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩
    exact (Finset.mem_compl.mp hv) hvS
  have hnot_adj : ¬ resAdj cap f u v := by
    intro hadj
    obtain ⟨k, hk⟩ := (graphDist_lt_n_iff_hasWalk (resAdj cap f) s u).mp hu_lt
    have hv_reach : ∃ j, HasWalkLen (resAdj cap f) j s v := ⟨k + 1, ⟨u, hk, hadj⟩⟩
    exact hv_not ((graphDist_lt_n_iff_hasWalk (resAdj cap f) s v).mpr hv_reach)
  unfold resAdj resCap at hnot_adj
  have hle : f u v ≤ (cap u v : ℤ) := hf.2.1 u v
  linarith

/-- Unit residual flow along a `Nodup` path `p`. -/
def pathFlow {n : ℕ} (p : List (Fin n)) (u v : Fin n) : ℤ := by
  classical
  exact (if (u, v) ∈ pathEdges p then 1 else 0) - (if (v, u) ∈ pathEdges p then 1 else 0)

lemma mem_pathEdges_mem_list {n : ℕ} :
    ∀ (p : List (Fin n)) (e : Fin n × Fin n),
      e ∈ pathEdges p → e.1 ∈ p ∧ e.2 ∈ p
  | [], _, h => by simp [pathEdges] at h
  | [_], _, h => by simp [pathEdges] at h
  | a :: b :: rest, e, h => by
      simp only [pathEdges, List.mem_cons] at h
      rcases h with rfl | h'
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h1, h2⟩ := mem_pathEdges_mem_list (b :: rest) e h'
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

lemma pathFlow_sum {n : ℕ} :
    ∀ (p : List (Fin n)) (a b : Fin n),
      p.Nodup → IsWalk (fun _ _ => True) a b p →
      ∀ v : Fin n, ∑ w : Fin n, pathFlow p v w =
        (if v = a then (1 : ℤ) else 0) - (if v = b then 1 else 0)
  | [], _, _, _, hw, _ => False.elim hw
  | [x], a, b, _, hw, v => by
      rcases hw with ⟨rfl, rfl⟩
      classical
      unfold pathFlow
      simp [pathEdges]
  | x :: y :: rest, a, b, hnd, hw, v => by
      rcases hw with ⟨rfl, _, hrest⟩
      have hnd_cons := List.nodup_cons.mp hnd
      have hx_not_mem : x ∉ y :: rest := hnd_cons.1
      have hnd_rest : (y :: rest).Nodup := hnd_cons.2
      have hxy_ne : x ≠ y := fun heq => hx_not_mem (heq ▸ List.mem_cons_self)
      have h_not_in1 : (x, y) ∉ pathEdges (y :: rest) := fun hmem =>
        hx_not_mem (mem_pathEdges_mem_list (y :: rest) (x, y) hmem).1
      have h_not_in2 : (y, x) ∉ pathEdges (y :: rest) := fun hmem =>
        hx_not_mem (mem_pathEdges_mem_list (y :: rest) (y, x) hmem).2
      have hdecomp : ∀ w : Fin n,
          pathFlow (x :: y :: rest) v w =
            ((if v = x ∧ w = y then (1 : ℤ) else 0) -
             (if v = y ∧ w = x then (1 : ℤ) else 0)) +
            pathFlow (y :: rest) v w := by
        intro w
        classical
        unfold pathFlow
        simp only [pathEdges, List.mem_cons, Prod.mk.injEq]
        by_cases h1 : v = x ∧ w = y
        · rcases h1 with ⟨hv, hw⟩
          rw [hv, hw]
          have hne_yx : ¬ (y = x ∧ x = y) := fun h => hxy_ne h.2
          simp [h_not_in1, h_not_in2, hne_yx, hxy_ne]
        · by_cases h2 : v = y ∧ w = x
          · rcases h2 with ⟨hv, hw⟩
            rw [hv, hw]
            have hne_xy : ¬ (x = y ∧ y = x) := fun h => hxy_ne h.1
            simp [h_not_in1, h_not_in2, hne_xy]
          · have h2' : ¬ (w = x ∧ v = y) := fun h => h2 ⟨h.2, h.1⟩
            simp [h1, h2, h2']
      calc ∑ w : Fin n, pathFlow (x :: y :: rest) v w
          = ∑ w : Fin n, (((if v = x ∧ w = y then (1 : ℤ) else 0) -
              (if v = y ∧ w = x then (1 : ℤ) else 0)) + pathFlow (y :: rest) v w) :=
            Finset.sum_congr rfl (fun w _ => hdecomp w)
        _ = (∑ w : Fin n, if v = x ∧ w = y then (1 : ℤ) else 0) -
            (∑ w : Fin n, if v = y ∧ w = x then (1 : ℤ) else 0) +
            ∑ w : Fin n, pathFlow (y :: rest) v w := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (if v = x then (1 : ℤ) else 0) - (if v = y then 1 else 0) +
            ((if v = y then (1 : ℤ) else 0) - (if v = b then 1 else 0)) := by
            rw [pathFlow_sum (y :: rest) y b hnd_rest hrest v]
            have hs1 : ∑ w : Fin n, (if v = x ∧ w = y then (1 : ℤ) else 0) =
                if v = x then 1 else 0 := by
              rw [Finset.sum_eq_single y]
              · simp
              · intro w _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ y) h
            have hs2 : ∑ w : Fin n, (if v = y ∧ w = x then (1 : ℤ) else 0) =
                if v = y then 1 else 0 := by
              rw [Finset.sum_eq_single x]
              · simp
              · intro w _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ x) h
            rw [hs1, hs2]
        _ = (if v = x then (1 : ℤ) else 0) - (if v = b then 1 else 0) := by ring

lemma isWalk_edges_adj {n : ℕ} {G : Fin n → Fin n → Prop} :
    ∀ {s t : Fin n} (p : List (Fin n)),
      IsWalk G s t p → ∀ e ∈ pathEdges p, G e.1 e.2
  | _, _, [], hw, _, _ => False.elim hw
  | _, _, [_], _, _, h => by simp [pathEdges] at h
  | _, _, a :: b :: rest, hw, e, he => by
      rcases hw with ⟨rfl, hab, hrest⟩
      simp only [pathEdges, List.mem_cons] at he
      rcases he with rfl | he'
      · exact hab
      · exact isWalk_edges_adj (b :: rest) hrest e he'

lemma isWalk_mono {n : ℕ} {G₁ G₂ : Fin n → Fin n → Prop}
    (hsub : ∀ u v, G₁ u v → G₂ u v) :
    ∀ {s t : Fin n} (p : List (Fin n)), IsWalk G₁ s t p → IsWalk G₂ s t p
  | _, _, [], hw => False.elim hw
  | _, _, [_], hw => hw
  | _, _, _ :: _ :: rest, hw => ⟨hw.1, hsub _ _ hw.2.1, isWalk_mono hsub (_ :: rest) hw.2.2⟩

lemma exists_walk_of_hasWalkLen {n : ℕ} {G : Fin n → Fin n → Prop} :
    ∀ (k : ℕ) (s t : Fin n), HasWalkLen G k s t →
      ∃ p : List (Fin n), IsWalk G s t p ∧ p.length = k + 1 := by
  intro k
  induction k with
  | zero =>
      intro s t h
      rw [hasWalkLen_zero_iff] at h
      subst h
      exact ⟨[s], ⟨rfl, rfl⟩, rfl⟩
  | succ k ih =>
      intro s t ⟨w, hsw, hwt⟩
      -- Append `t` at the end of the walk from `s` to `w`
      obtain ⟨p, hp, hlen⟩ := ih s w hsw
      have happend : ∀ {u w : Fin n} (q : List (Fin n)),
          IsWalk G u w q → G w t → IsWalk G u t (q ++ [t]) := by
        intro u w q
        induction q generalizing u with
        | nil => intro h; exact False.elim h
        | cons a rest ihq =>
            cases rest with
            | nil =>
                intro h hwt'
                rcases h with ⟨rfl, rfl⟩
                exact ⟨rfl, hwt', ⟨rfl, rfl⟩⟩
            | cons b tail =>
                intro h hwt'
                rcases h with ⟨rfl, hab, htail⟩
                exact ⟨rfl, hab, ihq htail hwt'⟩
      refine ⟨p ++ [t], happend p hp hwt, ?_⟩
      simp [hlen]

lemma exists_nodup_walk_of_walk {n : ℕ} {G : Fin n → Fin n → Prop} :
    ∀ (m : ℕ) (s t : Fin n) (p : List (Fin n)),
      p.length ≤ m → IsWalk G s t p → ∃ q : List (Fin n), q.Nodup ∧ IsWalk G s t q := by
  intro m
  induction m with
  | zero =>
      intro s t p hlen hw
      cases p with
      | nil => exact False.elim hw
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro s t p hlen hw
      by_cases hnd : p.Nodup
      · exact ⟨p, hnd, hw⟩
      · -- Split `p` into a shorter walk by shortcutting a repeated vertex
        have hshortcut : ∀ {s t : Fin n} (p : List (Fin n)),
            IsWalk G s t p → ¬ p.Nodup →
            ∃ q : List (Fin n), q.length < p.length ∧ IsWalk G s t q := by
          intro s' t' p' hw'
          induction p' generalizing s' with
          | nil => intro; exact False.elim hw'
          | cons a rest ihp =>
              intro hnotnd
              rw [List.nodup_cons] at hnotnd
              push_neg at hnotnd
              by_cases ha : a ∈ rest
              · -- Find suffix starting at `a` inside `rest`
                have hdrop : ∀ {x : Fin n} (r : List (Fin n)),
                    IsWalk G x t' r → a ∈ r →
                    ∃ q : List (Fin n), q.length ≤ r.length ∧ IsWalk G a t' q := by
                  intro x r
                  induction r generalizing x with
                  | nil => intro hr; exact False.elim hr
                  | cons c cs ihr =>
                      intro hr hmem
                      rcases List.mem_cons.mp hmem with rfl | hmem'
                      · have hcx : a = x := by
                          cases cs with
                          | nil => exact hr.1
                          | cons _ _ => exact hr.1
                        subst hcx
                        exact ⟨a :: cs, le_rfl, hr⟩
                      · cases cs with
                        | nil => simp at hmem'
                        | cons d ds =>
                            rcases hr with ⟨rfl, _, hds⟩
                            obtain ⟨q, hql, hqw⟩ := ihr hds hmem'
                            exact ⟨q, by simp at hql ⊢; omega, hqw⟩
                cases rest with
                | nil => simp at ha
                | cons b tail =>
                    rcases hw' with ⟨rfl, _, hrest⟩
                    obtain ⟨q, hql, hqw⟩ := hdrop (b :: tail) hrest ha
                    exact ⟨q, by simp at hql ⊢; omega, hqw⟩
              · have hnot_rest : ¬ rest.Nodup := fun hr => hnotnd ha hr
                cases rest with
                | nil => exact False.elim (hnot_rest List.nodup_nil)
                | cons b tail =>
                    rcases hw' with ⟨rfl, hab, hrest⟩
                    obtain ⟨q, hql, hqw⟩ := ihp hrest hnot_rest
                    cases q with
                    | nil => exact False.elim hqw
                    | cons c cs =>
                        have hcb : c = b := by
                          cases cs with
                          | nil => exact hqw.1
                          | cons _ _ => exact hqw.1
                        subst hcb
                        exact ⟨a :: c :: cs, by simp at hql ⊢; omega, ⟨rfl, hab, hqw⟩⟩
        obtain ⟨q, hql, hqw⟩ := hshortcut p hw hnd
        exact ih s t q (by omega) hqw

lemma exists_unit_augment {n : ℕ} (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n)
    (hst : s ≠ t) (hf : IsValidFlow cap s t f)
    (hreach : graphDist (resAdj cap f) s t < n) :
    ∃ g : FlowMatrix n, IsResidualFlow cap s t f g ∧ flowVal g s = 1 := by
  have hw := graphDist_spec (resAdj cap f) s t hreach
  obtain ⟨p, hp, _⟩ := exists_walk_of_hasWalkLen _ s t hw
  obtain ⟨q, hnd, hq⟩ := exists_nodup_walk_of_walk p.length s t p le_rfl hp
  refine ⟨pathFlow q, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v
    classical
    unfold pathFlow
    ring
  · intro u v
    classical
    unfold pathFlow
    have hres_nn : 0 ≤ resCap cap f u v := by
      unfold resCap; linarith [hf.2.1 u v]
    by_cases h1 : (u, v) ∈ pathEdges q
    · have hadj : 0 < resCap cap f u v := isWalk_edges_adj q hq (u, v) h1
      split_ifs <;> omega
    · split_ifs <;> omega
  · intro v hvs hvt
    have hsum := pathFlow_sum q s t hnd (isWalk_mono (fun _ _ _ => trivial) q hq) v
    simp [hvs, hvt] at hsum
    exact hsum
  · unfold flowVal
    have hsum := pathFlow_sum q s t hnd (isWalk_mono (fun _ _ _ => trivial) q hq) s
    simp [hst] at hsum
    exact hsum

lemma exists_maxFlow_minCut {n : ℕ} (cap : CapMatrix n) (s t : Fin n) (hst : s ≠ t) :
    ∃ (f : FlowMatrix n) (S : Finset (Fin n)),
      IsValidFlow cap s t f ∧ IsSTCut s t S ∧
      flowVal f s = cutCap cap S ∧
      ∀ f' : FlowMatrix n, IsValidFlow cap s t f' → flowVal f' s ≤ flowVal f s := by
  let S₀ : Finset (Fin n) := {s}
  have hS₀ : IsSTCut s t S₀ := ⟨Finset.mem_singleton_self s, by simp [S₀, Ne.symm hst]⟩
  have hbuild : ∀ (gap : ℕ) (f : FlowMatrix n),
      IsValidFlow cap s t f →
      cutCap cap S₀ - flowVal f s ≤ (gap : ℤ) →
      ∃ f' : FlowMatrix n, IsValidFlow cap s t f' ∧ graphDist (resAdj cap f') s t = n := by
    intro gap
    induction gap with
    | zero =>
        intro f hf hgap
        by_cases hreach : graphDist (resAdj cap f) s t < n
        · obtain ⟨g, hg, hval⟩ := exists_unit_augment cap s t f hst hf hreach
          obtain ⟨hfg, hfg_val⟩ := residual_superposition cap s t f g hf hg
          have hbound := (cut_flow_and_weak_duality cap s t (addFlow f g) S₀ hfg hS₀).2
          simp only [Nat.cast_zero] at hgap
          linarith
        · exact ⟨f, hf, le_antisymm (graphDist_le_n _ _ _) (le_of_not_gt hreach)⟩
    | succ gap ih =>
        intro f hf hgap
        by_cases hreach : graphDist (resAdj cap f) s t < n
        · obtain ⟨g, hg, hval⟩ := exists_unit_augment cap s t f hst hf hreach
          obtain ⟨hfg, hfg_val⟩ := residual_superposition cap s t f g hf hg
          exact ih (addFlow f g) hfg (by push_cast at hgap ⊢; linarith)
        · exact ⟨f, hf, le_antisymm (graphDist_le_n _ _ _) (le_of_not_gt hreach)⟩
  let f₀ : FlowMatrix n := fun _ _ => 0
  have hf₀ : IsValidFlow cap s t f₀ := by
    refine ⟨fun _ _ => rfl, fun u v => ?_, fun _ _ _ => by simp [f₀]⟩
    exact Int.natCast_nonneg (cap u v)
  have hcap_nn : 0 ≤ cutCap cap S₀ := by
    unfold cutCap
    exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => Int.natCast_nonneg _))
  have hf₀_val : flowVal f₀ s = 0 := by simp [flowVal, f₀]
  obtain ⟨f, hf, hunreach⟩ :=
    hbuild (cutCap cap S₀).toNat f₀ hf₀ (by rw [hf₀_val, sub_zero, Int.toNat_of_nonneg hcap_nn])
  obtain ⟨S, hST, hval_eq⟩ := cut_of_unreachable cap s t f hst hf hunreach
  refine ⟨f, S, hf, hST, hval_eq, fun f' hf' => ?_⟩
  rw [hval_eq]
  exact (cut_flow_and_weak_duality cap s t f' S hf' hST).2

/-! ### Section 4: Dinic Parallel Blocking-Flow Phase Progress & `n`-Phase Convergence -/

lemma blockingFlow_edge_level_bound {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f g : FlowMatrix n) (hf : IsValidFlow cap s t f) (hblk : IsBlockingFlow cap s t f g)
    {u v : Fin n} (hadj : resAdj cap (addFlow f g) u v) :
    graphDist (resAdj cap f) s v ≤ graphDist (resAdj cap f) s u + 1 := by
  by_cases hprev : resAdj cap f u v
  · exact graphDist_triangle (resAdj cap f) s u v hprev
  · unfold resAdj resCap addFlow at hadj
    unfold resAdj resCap at hprev
    have hf_le : f u v ≤ (cap u v : ℤ) := hf.2.1 u v
    have hguv_neg : g u v < 0 := by linarith
    have hgvu_pos : 0 < g v u := by rw [hblk.1.1 u v] at hguv_neg; linarith
    have hlev : graphDist (resAdj cap f) s u = graphDist (resAdj cap f) s v + 1 :=
      hblk.2.1 v u hgvu_pos
    omega

lemma blockingFlow_dist_le_of_walk {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f g : FlowMatrix n) (hf : IsValidFlow cap s t f) (hblk : IsBlockingFlow cap s t f g) :
    ∀ (k : ℕ) (w : Fin n),
      HasWalkLen (resAdj cap (addFlow f g)) k s w →
      graphDist (resAdj cap f) s w ≤ k
  | 0, w, hw => by
      rw [hasWalkLen_zero_iff] at hw
      subst hw
      simp [graphDist_self]
  | k + 1, w, ⟨u, hu, huw⟩ => by
      have ih := blockingFlow_dist_le_of_walk cap s t f g hf hblk k u hu
      have hstep := blockingFlow_edge_level_bound cap s t f g hf hblk huw
      omega

lemma blockingFlow_dist_mono {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f g : FlowMatrix n) (hf : IsValidFlow cap s t f) (hblk : IsBlockingFlow cap s t f g)
    (w : Fin n) :
    graphDist (resAdj cap f) s w ≤ graphDist (resAdj cap (addFlow f g)) s w := by
  by_cases hlt : graphDist (resAdj cap (addFlow f g)) s w < n
  · exact blockingFlow_dist_le_of_walk cap s t f g hf hblk _ w
      (graphDist_spec (resAdj cap (addFlow f g)) s w hlt)
  · have hge : n ≤ graphDist (resAdj cap (addFlow f g)) s w := le_of_not_gt hlt
    exact le_trans (graphDist_le_n _ _ _) hge

lemma blockingFlow_tight_walk_is_old_walk {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f g : FlowMatrix n) (hf : IsValidFlow cap s t f) (hblk : IsBlockingFlow cap s t f g) :
    ∀ (p : List (Fin n)) (u v : Fin n),
      IsWalk (resAdj cap (addFlow f g)) u v p →
      graphDist (resAdj cap f) s v = graphDist (resAdj cap f) s u + (p.length - 1) →
      IsWalk (resAdj cap f) u v p
  | [], _, _, hw, _ => False.elim hw
  | [x], u, v, hw, _ => hw
  | a :: b :: rest, u, v, hw, hlen => by
      rcases hw with ⟨rfl, hab, hrest⟩
      -- Walk bound from `b` to `v`
      have hwalk_bound : ∀ (q : List (Fin n)) (x y : Fin n),
          IsWalk (resAdj cap (addFlow f g)) x y q →
          graphDist (resAdj cap f) s y ≤ graphDist (resAdj cap f) s x + (q.length - 1) := by
        intro q
        induction q with
        | nil => intro _ _ h; exact False.elim h
        | cons c cs ihq =>
            cases cs with
            | nil =>
                intro x y h
                rcases h with ⟨rfl, rfl⟩
                simp
            | cons d ds =>
                intro x y h
                rcases h with ⟨rfl, hcd, hds⟩
                have h1 := blockingFlow_edge_level_bound cap s t f g hf hblk hcd
                have h2 := ihq d y hds
                simp at h2 ⊢
                omega
      have hrest_bd := hwalk_bound (b :: rest) b v hrest
      have hab_bd := blockingFlow_edge_level_bound cap s t f g hf hblk hab
      have hlen_simp : (a :: b :: rest).length - 1 = 1 + ((b :: rest).length - 1) := by simp; omega
      have hdb_eq : graphDist (resAdj cap f) s b = graphDist (resAdj cap f) s a + 1 := by omega
      have hdv_eq : graphDist (resAdj cap f) s v =
          graphDist (resAdj cap f) s b + ((b :: rest).length - 1) := by omega
      have hab_old : resAdj cap f a b := by
        by_contra hnot
        unfold resAdj resCap addFlow at hab
        unfold resAdj resCap at hnot
        have hf_le : f a b ≤ (cap a b : ℤ) := hf.2.1 a b
        have hgab_neg : g a b < 0 := by linarith
        have hgba_pos : 0 < g b a := by rw [hblk.1.1 a b] at hgab_neg; linarith
        have hrev : graphDist (resAdj cap f) s a = graphDist (resAdj cap f) s b + 1 :=
          hblk.2.1 b a hgba_pos
        omega
      exact ⟨rfl, hab_old,
        blockingFlow_tight_walk_is_old_walk cap s t f g hf hblk (b :: rest) b v hrest hdv_eq⟩

lemma blockingFlow_strict_progress {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (f g : FlowMatrix n) (hf : IsValidFlow cap s t f) (hblk : IsBlockingFlow cap s t f g)
    (hreach : graphDist (resAdj cap f) s t < n) :
    graphDist (resAdj cap f) s t < graphDist (resAdj cap (addFlow f g)) s t := by
  have hle := blockingFlow_dist_mono cap s t f g hf hblk t
  by_contra hnot_lt
  have heq : graphDist (resAdj cap (addFlow f g)) s t = graphDist (resAdj cap f) s t := by omega
  have hreach' : graphDist (resAdj cap (addFlow f g)) s t < n := heq ▸ hreach
  have hw' := graphDist_spec (resAdj cap (addFlow f g)) s t hreach'
  obtain ⟨p, hp_new, hplen⟩ := exists_walk_of_hasWalkLen _ s t hw'
  have hplen_old : p.length = graphDist (resAdj cap f) s t + 1 := by omega
  have htight : graphDist (resAdj cap f) s t =
      graphDist (resAdj cap f) s s + (p.length - 1) := by
    rw [graphDist_self, zero_add, hplen_old]; omega
  have hp_old : IsWalk (resAdj cap f) s t p :=
    blockingFlow_tight_walk_is_old_walk cap s t f g hf hblk p s t hp_new htight
  obtain ⟨e, he_mem, hsat⟩ := hblk.2.2 p hp_old hplen_old
  have he_adj : resAdj cap (addFlow f g) e.1 e.2 := isWalk_edges_adj p hp_new e he_mem
  unfold resAdj resCap addFlow at he_adj
  unfold resCap at hsat
  linarith

lemma blockingFlow_n_phases_exact {n : ℕ} (cap : CapMatrix n) (s t : Fin n)
    (seq : Fin (n + 1) → FlowMatrix n)
    (hst : s ≠ t)
    (h0 : IsValidFlow cap s t (seq 0))
    (hstep : ∀ i : Fin n,
      (graphDist (resAdj cap (seq i.castSucc)) s t = n ∧ seq i.succ = seq i.castSucc) ∨
      (∃ g : FlowMatrix n,
        IsBlockingFlow cap s t (seq i.castSucc) g ∧
        seq i.succ = addFlow (seq i.castSucc) g)) :
    IsValidFlow cap s t (seq (Fin.last n)) ∧
    ∀ f' : FlowMatrix n, IsValidFlow cap s t f' →
      flowVal f' s ≤ flowVal (seq (Fin.last n)) s := by
  have hinv : ∀ k : Fin (n + 1),
      IsValidFlow cap s t (seq k) ∧
      (graphDist (resAdj cap (seq k)) s t = n ∨ k.1 ≤ graphDist (resAdj cap (seq k)) s t) := by
    intro k
    induction k using Fin.induction with
    | zero =>
        exact ⟨h0, Or.inr (Nat.zero_le _)⟩
    | succ i ih =>
        obtain ⟨hvalid_i, hdist_i⟩ := ih
        rcases hstep i with ⟨hunr, heq⟩ | ⟨g, hblk, heq⟩
        · rw [heq]
          exact ⟨hvalid_i, Or.inl hunr⟩
        · rw [heq]
          refine ⟨(residual_superposition cap s t (seq i.castSucc) g hvalid_i hblk.1).1, ?_⟩
          by_cases hlt : graphDist (resAdj cap (seq i.castSucc)) s t < n
          · have hprog := blockingFlow_strict_progress cap s t (seq i.castSucc) g hvalid_i hblk hlt
            rcases hdist_i with hunr | hge
            · omega
            · right; simp at hge ⊢; omega
          · have hunr : graphDist (resAdj cap (seq i.castSucc)) s t = n :=
              le_antisymm (graphDist_le_n _ _ _) (le_of_not_gt hlt)
            have hmono := blockingFlow_dist_mono cap s t (seq i.castSucc) g hvalid_i hblk t
            have hle := graphDist_le_n (resAdj cap (addFlow (seq i.castSucc) g)) s t
            left; omega
  obtain ⟨hvalid_last, hdist_last⟩ := hinv (Fin.last n)
  have hunreach : graphDist (resAdj cap (seq (Fin.last n))) s t = n := by
    have hle := graphDist_le_n (resAdj cap (seq (Fin.last n))) s t
    rcases hdist_last with h | h
    · exact h
    · simp at h; omega
  obtain ⟨S, hST, hval_eq⟩ := cut_of_unreachable cap s t (seq (Fin.last n)) hst hvalid_last hunreach
  refine ⟨hvalid_last, fun f' hf' => ?_⟩
  rw [hval_eq]
  exact (cut_flow_and_weak_duality cap s t f' S hf' hST).2

/-! ### Section 5: Main Theorem Assembly -/

theorem main_proof :
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n) (S : Finset (Fin n)),
      IsValidFlow cap s t f → IsSTCut s t S →
      flowVal f s = cutFlow f S ∧ flowVal f s ≤ cutCap cap S) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f g : FlowMatrix n),
      IsValidFlow cap s t f → IsResidualFlow cap s t f g →
      IsValidFlow cap s t (addFlow f g) ∧
      flowVal (addFlow f g) s = flowVal f s + flowVal g s) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n),
      s ≠ t → IsValidFlow cap s t f → graphDist (resAdj cap f) s t = n →
      ∃ S : Finset (Fin n), IsSTCut s t S ∧ flowVal f s = cutCap cap S) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n),
      s ≠ t →
      ∃ (f : FlowMatrix n) (S : Finset (Fin n)),
        IsValidFlow cap s t f ∧ IsSTCut s t S ∧
        flowVal f s = cutCap cap S ∧
        ∀ f' : FlowMatrix n, IsValidFlow cap s t f' → flowVal f' s ≤ flowVal f s) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f g : FlowMatrix n),
      IsValidFlow cap s t f → IsBlockingFlow cap s t f g →
      (∀ w : Fin n,
        graphDist (resAdj cap f) s w ≤ graphDist (resAdj cap (addFlow f g)) s w) ∧
      (graphDist (resAdj cap f) s t < n →
        graphDist (resAdj cap f) s t < graphDist (resAdj cap (addFlow f g)) s t)) ∧
    (∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (seq : Fin (n + 1) → FlowMatrix n),
      s ≠ t →
      IsValidFlow cap s t (seq 0) →
      (∀ i : Fin n,
        (graphDist (resAdj cap (seq i.castSucc)) s t = n ∧ seq i.succ = seq i.castSucc) ∨
        (∃ g : FlowMatrix n,
          IsBlockingFlow cap s t (seq i.castSucc) g ∧
          seq i.succ = addFlow (seq i.castSucc) g)) →
      IsValidFlow cap s t (seq (Fin.last n)) ∧
      ∀ f' : FlowMatrix n, IsValidFlow cap s t f' →
        flowVal f' s ≤ flowVal (seq (Fin.last n)) s) :=
  ⟨fun _ cap s t f S hf hS => cut_flow_and_weak_duality cap s t f S hf hS,
   fun _ cap s t f g hf hg => residual_superposition cap s t f g hf hg,
   fun _ cap s t f hst hf hunr => cut_of_unreachable cap s t f hst hf hunr,
   fun _ cap s t hst => exists_maxFlow_minCut cap s t hst,
   fun _ cap s t f g hf hblk =>
     ⟨blockingFlow_dist_mono cap s t f g hf hblk,
      blockingFlow_strict_progress cap s t f g hf hblk⟩,
   fun _ cap s t seq hst h0 hstep => blockingFlow_n_phases_exact cap s t seq hst h0 hstep⟩

end OMA.S_e_par_maxflow

theorem OMA.solution :
    type_of% @OMA.S_e_par_maxflow.main :=
  OMA.S_e_par_maxflow.main_proof
