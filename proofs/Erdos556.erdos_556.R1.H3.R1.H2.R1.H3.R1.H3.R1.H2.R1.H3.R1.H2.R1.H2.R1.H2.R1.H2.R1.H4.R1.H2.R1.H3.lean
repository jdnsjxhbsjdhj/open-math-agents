import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3` (Regime `2B-SubB`, `41 <= n <= 63` odd, `OddShiftDFLY.asym_dfly_R_cluster_cap`)
-/

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Fin Arithmetic, Cycle and Path Bridges -/

theorem fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

theorem fin_mk_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {a : ℕ} (ha : a + 1 < n) :
    (⟨a, by omega⟩ : Fin n) + 1 = ⟨a + 1, ha⟩ := by
  apply Fin.ext
  rw [fin_val_add_one hn]
  simp [ha]

/-- A simple path of length `L` between `u` and `v` in `G`. -/
def HasPath {V : Type*} (G : SimpleGraph V) (u v : V) (L : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length = L

/-- An injective map `f : Fin L -> V` with cyclic adjacency gives `cycleGraph L ⊑ G` for `L >= 3`. -/
theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

/-- Conversely, `cycleGraph L ⊑ G` for `L >= 3` yields an injective cyclic map `Fin L -> V`. -/
theorem exists_fin_adj_of_cycleGraph {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (hc : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨c⟩ := hc
  refine ⟨c.toHom, c.injective, ?_⟩
  intro i
  apply c.toHom.map_rel
  rw [SimpleGraph.cycleGraph_adj']
  right
  have hsub : i + 1 - i = (1 : Fin L) := add_sub_cancel_left i 1
  rw [hsub]
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)]

/-- A walk built from a function `f : Fin (L + 1) -> V` with consecutive adjacency. -/
def walkOfFin {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V),
      (∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) →
      G.Walk (f 0) (f (Fin.last L))
  | 0, _, _ => Walk.nil
  | _ + 1, f, hadj =>
      Walk.cons (hadj 0)
        (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))

theorem walkOfFin_length {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).length = L
  | 0, _, _ => rfl
  | L + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).length = L + 1
      rw [Walk.length_cons, walkOfFin_length]

theorem walkOfFin_support {V : Type*} {G : SimpleGraph V} :
    ∀ {L : ℕ} (f : Fin (L + 1) → V) (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFin f hadj).support = List.ofFn f
  | 0, f, _ => by
      simp [walkOfFin, List.ofFn_succ]
  | _ + 1, f, hadj => by
      change (Walk.cons (hadj 0) (walkOfFin (fun j => f j.succ) (fun i => hadj i.succ))).support =
        List.ofFn f
      rw [Walk.support_cons, walkOfFin_support, Fin.castSucc_zero]; symm; exact List.ofFn_succ

theorem hasPath_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)) :
    HasPath G (f 0) (f (Fin.last L)) L := by
  refine ⟨walkOfFin f hadj, ?_, walkOfFin_length f hadj⟩
  rw [Walk.isPath_def, walkOfFin_support]
  exact List.nodup_ofFn.mpr hinj

/-- Extract a `Fin (L + 1) -> V` representation from `HasPath G u v L`. -/
theorem exists_fin_of_hasPath {V : Type*} {G : SimpleGraph V} {u v : V} {L : ℕ}
    (hp : HasPath G u v L) :
    ∃ f : Fin (L + 1) → V, Function.Injective f ∧ f 0 = u ∧ f (Fin.last L) = v ∧
      ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
  obtain ⟨p, hpath, hlen⟩ := hp
  let f : Fin (L + 1) → V := fun i => p.getVert i.val
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hsup_len : p.support.length = L + 1 := by rw [Walk.length_support, hlen]
    have hnd := hpath.support_nodup
    have hget : p.support[i.val]'(by omega) = p.support[j.val]'(by omega) := by
      rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
      exact hij
    have h1 := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i.val, by omega⟩)
      (a₂ := ⟨j.val, by omega⟩) hget
    exact Fin.ext (Fin.mk.inj h1)
  · simp [f]
  · simp [f, Fin.last, ← hlen]
  · intro i
    have hi_lt := i.isLt
    exact p.adj_getVert_succ (by simp [Fin.castSucc]; omega)

/-- Helper: adding a single edge `u ~ v` to `G`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

theorem le_addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

theorem adj_addEdge {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]

end GraphLib

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Cyclic Shift Helpers on `Fin L` -/

/-- For any nonempty subset `B ⊆ Fin L` and `t >= 1`, the union of `t` consecutive shifts
`{x + s | x ∈ B, 0 <= s < t}` has cardinality at least `min L (B.card + t - 1)`. -/
theorem card_shift_union_ge {L : ℕ} [NeZero L] (hL : 2 ≤ L) (B : Finset (Fin L)) (hBne : B.Nonempty) :
    ∀ t : ℕ, 1 ≤ t →
      min L (B.card + t - 1) ≤
        ((Finset.univ : Finset (Fin L)).filter (fun y => ∃ s : ℕ, s < t ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)).card := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _
    by_cases ht0 : t = 0
    · subst ht0
      have hsub : B ⊆ (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < 0 + 1 ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B) := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, 0, Nat.zero_lt_one, ?_⟩
        have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
        rw [h0, sub_zero]; exact hy
      have hcard_le := Finset.card_le_card hsub
      omega
    · set S := (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < t ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
      set S' := (Finset.univ : Finset (Fin L)).filter
          (fun y => ∃ s : ℕ, s < t + 1 ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
      have hSS' : S ⊆ S' := by
        intro y hy; rw [Finset.mem_filter] at hy ⊢
        obtain ⟨_, s, hs, hB⟩ := hy
        exact ⟨Finset.mem_univ y, s, by omega, hB⟩
      have hih := ih (by omega)
      by_cases hfull : S.card = L
      · have hle := Finset.card_le_card hSS'; omega
      · -- Since S is nonempty and S != univ, there exists x ∈ S with x + 1 ∉ S!
        have hSne : S.Nonempty := by
          obtain ⟨b, hb⟩ := hBne
          refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, 0, by omega, ?_⟩⟩
          have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
          rw [h0, sub_zero]; exact hb
        have hex_step : ∃ x ∈ S, x + 1 ∉ S := by
          by_contra hall; push Not at hall
          obtain ⟨x0, hx0⟩ := hSne
          have hreach : ∀ k : ℕ, x0 + ⟨k % L, Nat.mod_lt k (by omega)⟩ ∈ S := by
            intro k
            induction k with
            | zero =>
              have h0 : (⟨0 % L, Nat.mod_lt 0 (by omega)⟩ : Fin L) = 0 := Fin.ext (by simp)
              rw [h0, add_zero]; exact hx0
            | succ k ihk =>
              have hstep : x0 + ⟨(k + 1) % L, Nat.mod_lt (k + 1) (by omega)⟩ =
                  (x0 + ⟨k % L, Nat.mod_lt k (by omega)⟩) + 1 := by
                rw [add_assoc]; congr 1
                have hmod := fin_val_add_one hL ⟨k % L, Nat.mod_lt k (by omega)⟩
                apply Fin.ext
                by_cases hlt : k % L + 1 < L
                · rw [hmod, if_pos hlt]; dsimp
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
                  exact Nat.mod_eq_of_lt hlt
                · rw [hmod, if_neg hlt]; dsimp
                  have heq : k % L + 1 = L := by have := Nat.mod_lt k (by omega : 0 < L); omega
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), heq, Nat.mod_self]
              rw [hstep]; exact hall _ ihk
          have hall_in : (Finset.univ : Finset (Fin L)) ⊆ S := by
            intro y _
            have hmk : (⟨(y - x0).val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = y - x0 :=
              Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (y - x0).isLt)
            have hy : y = x0 + ⟨(y - x0).val % L, Nat.mod_lt _ (by omega)⟩ := by
              rw [hmk, add_sub_cancel]
            rw [hy]; exact hreach (y - x0).val
          have hcard := Finset.card_le_card hall_in
          have hle_L := Finset.card_le_card (Finset.subset_univ S)
          rw [Finset.card_univ, Fintype.card_fin] at hcard hle_L; omega
        obtain ⟨x, hxS, hx1nS⟩ := hex_step
        -- Show x + 1 ∈ S'!
        have hx1S' : x + 1 ∈ S' := by
          rw [Finset.mem_filter] at hxS
          obtain ⟨_, s, hs, hB⟩ := hxS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s + 1, by omega, ?_⟩
          have heq : (x + 1) - ⟨(s + 1) % L, Nat.mod_lt (s + 1) (by omega)⟩ =
              x - ⟨s % L, Nat.mod_lt s (by omega)⟩ := by
            have hstep : (⟨(s + 1) % L, Nat.mod_lt (s + 1) (by omega)⟩ : Fin L) =
                ⟨s % L, Nat.mod_lt s (by omega)⟩ + 1 := by
              have hmod := fin_val_add_one hL ⟨s % L, Nat.mod_lt s (by omega)⟩
              apply Fin.ext
              by_cases hlt : s % L + 1 < L
              · rw [hmod, if_pos hlt]; dsimp
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
                exact Nat.mod_eq_of_lt hlt
              · rw [hmod, if_neg hlt]; dsimp
                have heq' : s % L + 1 = L := by have := Nat.mod_lt s (by omega : 0 < L); omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), heq', Nat.mod_self]
            rw [hstep]; abel
          rw [heq]; exact hB
        have hlt : S.card < S'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hSS', fun h => hx1nS (h ▸ hx1S')⟩)
        omega

end GraphLib


/-
# Shared Classical Extremal Cycle Backbone — Part 6: Asymmetric DFLY Bipanconnectivity

Complete, self-contained, lint.py-compliant Lean 4.33.1 formalization of the
Asymmetric DFLY Bipanconnectivity Theorem (`ASYM_DFLY_PROOF.md`, accepted `#10`):

Let `G` be a bipartite graph with bipartition `(X, Y)` of sizes `2 <= |X| = a <= |Y| = b`
satisfying `deg(x) >= (b + 1) / 2 + 1` for all `x ∈ X` and `deg(y) >= (a + 1) / 2 + 1`
for all `y ∈ Y`. Then for every pair of distinct vertices `u, v`:
1. (Case `XX`) `u, v ∈ X`: `HasPath G u v l` for every even `l ∈ [2, 2 * a - 2]`.
2. (Case `XY`/`YX`) `u ∈ X, v ∈ Y` (or `u ∈ Y, v ∈ X`): `HasPath G u v l` for every odd
   `l ∈ [3, 2 * a - 1]`.
3. (Case `YY`) `u, v ∈ Y`: `HasPath G u v l` for every even `l ∈ [2, min (2 * a) (2 * b - 2)]`.
-/

namespace GraphLib

open SimpleGraph Finset

/-- Wrapper around `hasPath_of_fin_adj` with explicit endpoint equalities. -/
theorem hasPath_of_fin_adj_ends {V : Type*} {G : SimpleGraph V} {u v : V} {l : ℕ}
    (q : Fin (l + 1) → V) (hqinj : Function.Injective q)
    (h0 : q 0 = u) (hl : q (Fin.last l) = v)
    (hqadj : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ)) :
    HasPath G u v l := by
  rw [← h0, ← hl]
  exact hasPath_of_fin_adj q hqinj hqadj


/- ### Section 1: Four Elementary Path-Lengthening Surgeries (`l -> l + 2`) -/

/-- Surgery 1: replace a single edge `(z i, z (i + 1))` of a path `z : Fin (l + 1) -> V`
by a 3-path `z i - w1 - w2 - z (i + 1)` using two distinct external vertices `w1, w2 ∉ Im(z)`. -/
theorem hasPath_replace_1_by_3 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i : ℕ} (hi : i + 1 ≤ l) {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 w2)
    (h3 : G.Adj w2 (z ⟨i + 1, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val = i + 2 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact Fin.ext (Fin.mk.inj (hzinj hab))
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ, hk3])]
          exact h2
        · by_cases hk4 : k.val = i + 2
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk4]),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega)]
            have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨i + 1, by omega⟩ :=
              Fin.ext (by simp [Fin.succ, hk4])
            rw [this]; exact h3
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega)]
            have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
            have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
            rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 2: replace a 2-path `(z i, z (i + 1), z (i + 2))` of `z : Fin (l + 1) -> V`
by a 4-path `z i - w1 - w2 - w3 - z (i + 2)` using three pairwise distinct external vertices. -/
theorem hasPath_replace_2_by_4 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i : ℕ} (hi : i + 2 ≤ l) {w1 w2 w3 : V}
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw23 : w2 ≠ w3)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k)
    (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (hw3 : ∀ k : Fin (l + 1), w3 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 w2)
    (h3 : G.Adj w2 w3) (h4 : G.Adj w3 (z ⟨i + 2, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val = i + 2 then w2
    else if h4 : k.val = i + 3 then w3
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab.symm (hw3 _)
    all_goals try exact absurd hab (hw3 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals try exact absurd hab hw13
    all_goals try exact absurd hab.symm hw13
    all_goals try exact absurd hab hw23
    all_goals try exact absurd hab.symm hw23
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ, hk3])]
          exact h2
        · by_cases hk4 : k.val = i + 2
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk4]),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk4])]
            exact h3
          · by_cases hk5 : k.val = i + 3
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
              have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨i + 2, by omega⟩ :=
                Fin.ext (by simp [Fin.succ, hk5])
              rw [this]; exact h4
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                dif_neg (by simp; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
              have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
              have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                  (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
              rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 3 (Case 1): `z_0 .. z_i - w1 - z_j .. z_{i+1} - w2 - z_{j+1} .. z_l` (`i + 2 <= j < l`). -/
theorem hasPath_surgery_case1 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < l)
    {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 (z ⟨j, by omega⟩))
    (h3 : G.Adj (z ⟨i + 1, by omega⟩) w2) (h4 : G.Adj w2 (z ⟨j + 1, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  -- Segments: [0..i] -> z k; i+1 -> w1; [i+2..j+1] -> z (i + j + 2 - k); j+2 -> w2; [j+3..l+2] -> z (k - 2)
  let q : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val ≤ i then z ⟨k.val, by omega⟩
    else if h2 : k.val = i + 1 then w1
    else if h3 : k.val ≤ j + 1 then z ⟨i + j + 2 - k.val, by omega⟩
    else if h4 : k.val = j + 2 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [q]; rw [dif_pos (by simp)]; rfl
  · dsimp only [q]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [q]
    by_cases hk1 : k.val + 1 ≤ i
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val = i
      · rw [dif_pos (by simp [hk2]), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ, hk2])]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp [hk2])
        rw [this]; exact h1
      · by_cases hk3 : k.val = i + 1
        · rw [dif_neg (by simp; omega), dif_pos (by simp [hk3]),
            dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
            dif_pos (by simp [Fin.succ]; omega)]
          have : (⟨i + j + 2 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨j, by omega⟩ :=
            Fin.ext (by simp [Fin.succ, hk3])
          rw [this]; exact h2
        · by_cases hk4 : k.val + 1 ≤ j + 1
          · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_pos (by simp [Fin.succ]; omega)]
            set p := i + j + 1 - k.val
            have heq1 : (⟨i + j + 2 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) =
                (⟨p, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ, p]; omega)
            have heq2 : (⟨i + j + 2 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                (⟨p, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [Fin.succ, p])
            rw [heq1, heq2]; exact (hzadj ⟨p, by omega⟩).symm
          · by_cases hk5 : k.val = j + 1
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk5])]
              have : (⟨i + j + 2 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨i + 1, by omega⟩ :=
                Fin.ext (by simp [hk5]; omega)
              rw [this]; exact h3
            · by_cases hk6 : k.val = j + 2
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_pos (by simp [hk6]),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨j + 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.succ, hk6])
                rw [this]; exact h4
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_neg (by simp; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
                have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
                rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/-- Surgery 4 (Subcase 2c): `z_0 .. z_{p-1} - z_{q-1} .. z_p - w1 - w2 - z_q .. z_l` (`1 <= p`, `p + 2 <= q <= l`). -/
theorem hasPath_surgery_sub2c {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p + 2 ≤ q) (hq : q ≤ l)
    {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨p - 1, by omega⟩) (z ⟨q - 1, by omega⟩))
    (h2 : G.Adj (z ⟨p, by omega⟩) w1) (h3 : G.Adj w1 w2)
    (h4 : G.Adj w2 (z ⟨q, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
  -- Segments: [0..p-1] -> z k; [p..q-1] -> z (p + q - 1 - k); q -> w1; q+1 -> w2; [q+2..l+2] -> z (k - 2)
  let r : Fin (l + 2 + 1) → V := fun k =>
    if h1 : k.val < p then z ⟨k.val, by omega⟩
    else if h2 : k.val < q then z ⟨p + q - 1 - k.val, by omega⟩
    else if h3 : k.val = q then w1
    else if h4 : k.val = q + 1 then w2
    else z ⟨k.val - 2, by have := k.isLt; omega⟩
  apply hasPath_of_fin_adj_ends r
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [r] at hab
    split_ifs at hab
    all_goals try exact Fin.ext (by omega)
    all_goals try exact absurd hab.symm (hw1 _)
    all_goals try exact absurd hab (hw1 _)
    all_goals try exact absurd hab.symm (hw2 _)
    all_goals try exact absurd hab (hw2 _)
    all_goals try exact absurd hab hw12
    all_goals try exact absurd hab.symm hw12
    all_goals (have := Fin.mk.inj (hzinj hab); exact Fin.ext (by omega))
  · dsimp only [r]; rw [dif_pos (by simp; omega)]; rfl
  · dsimp only [r]
    rw [dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega),
      dif_neg (by simp [Fin.last]; omega), dif_neg (by simp [Fin.last]; omega)]
    congr 1
  · intro k
    have hk := k.isLt
    dsimp only [r]
    by_cases hk1 : k.val + 1 < p
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).castSucc := rfl
      have heq2 : (⟨k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = (⟨k.val, by omega⟩ : Fin l).succ := rfl
      rw [heq1, heq2]; exact hzadj ⟨k.val, by omega⟩
    · by_cases hk2 : k.val + 1 = p
      · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega),
          dif_pos (by simp [Fin.succ]; omega)]
        have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨p - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have heq2 : (⟨p + q - 1 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨q - 1, by omega⟩ :=
          Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact h1
      · by_cases hk3 : k.val + 1 < q
        · rw [dif_neg (by simp; omega), dif_pos (by simp; omega),
            dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ]; omega)]
          set s := p + q - 2 - k.val
          have heq1 : (⟨p + q - 1 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) =
              (⟨s, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ, s]; omega)
          have heq2 : (⟨p + q - 1 - k.succ.val, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
              (⟨s, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [Fin.succ, s]; omega)
          rw [heq1, heq2]; exact (hzadj ⟨s, by omega⟩).symm
        · by_cases hk4 : k.val + 1 = q
          · rw [dif_neg (by simp; omega), dif_pos (by simp; omega),
              dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
              dif_pos (by simp [Fin.succ]; omega)]
            have : (⟨p + q - 1 - k.castSucc.val, by simp; omega⟩ : Fin (l + 1)) = ⟨p, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [this]; exact h2
          · by_cases hk5 : k.val = q
            · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_pos (by simp [hk5]),
                dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                dif_neg (by simp [Fin.succ]; omega), dif_pos (by simp [Fin.succ, hk5])]
              exact h3
            · by_cases hk6 : k.val = q + 1
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_pos (by simp [hk6]),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) = ⟨q, by omega⟩ :=
                  Fin.ext (by simp [Fin.succ, hk6])
                rw [this]; exact h4
              · rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
                  dif_neg (by simp; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega),
                  dif_neg (by simp [Fin.succ]; omega), dif_neg (by simp [Fin.succ]; omega)]
                have heq1 : (⟨k.castSucc.val - 2, by omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).castSucc := Fin.ext (by simp)
                have heq2 : (⟨k.succ.val - 2, by simp [Fin.succ]; omega⟩ : Fin (l + 1)) =
                    (⟨k.val - 2, by omega⟩ : Fin l).succ := Fin.ext (by simp [Fin.succ]; omega)
                rw [heq1, heq2]; exact hzadj ⟨k.val - 2, by omega⟩

/- ### Section 2: Bipartite Parity & Common-Neighbor Helpers -/

/-- A bipartite partition of `G` into disjoint finsets `X, Y` covering all vertices. -/
structure Bipartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  X : Finset V
  Y : Finset V
  hdisj : Disjoint X Y
  hcover : X ∪ Y = Finset.univ
  hedge : ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)

theorem Bipartition.mem_Y_of_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (B : Bipartition G) {x y : V} (hx : x ∈ B.X) (h : G.Adj x y) : y ∈ B.Y := by
  rcases B.hedge x y h with ⟨_, hy⟩ | ⟨hy, _⟩
  · exact hy
  · exact absurd hx (Finset.disjoint_right.mp B.hdisj hy)

theorem Bipartition.mem_X_of_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (B : Bipartition G) {y x : V} (hy : y ∈ B.Y) (h : G.Adj y x) : x ∈ B.X := by
  rcases B.hedge y x h with ⟨hx, _⟩ | ⟨_, hx⟩
  · exact absurd hy (Finset.disjoint_left.mp B.hdisj hx)
  · exact hx

theorem Bipartition.neighborFinset_subset_Y {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G) {x : V} (hx : x ∈ B.X) :
    G.neighborFinset x ⊆ B.Y := fun _ hy =>
  B.mem_Y_of_adj hx ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)

theorem Bipartition.neighborFinset_subset_X {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G) {y : V} (hy : y ∈ B.Y) :
    G.neighborFinset y ⊆ B.X := fun _ hx =>
  B.mem_X_of_adj hy ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)

/-- Parity alternation along a path in a bipartite graph. -/
theorem bip_path_parity {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (B : Bipartition G)
    {l : ℕ} (z : Fin (l + 1) → V) (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ)) :
    (z 0 ∈ B.X → ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y)) ∧
    (z 0 ∈ B.Y → ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.Y) ∧ (k.val % 2 = 1 → z k ∈ B.X)) := by
  have aux : ∀ (k : ℕ) (hk : k ≤ l),
      (z 0 ∈ B.X → (k % 2 = 0 → z ⟨k, by omega⟩ ∈ B.X) ∧ (k % 2 = 1 → z ⟨k, by omega⟩ ∈ B.Y)) ∧
      (z 0 ∈ B.Y → (k % 2 = 0 → z ⟨k, by omega⟩ ∈ B.Y) ∧ (k % 2 = 1 → z ⟨k, by omega⟩ ∈ B.X)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun h0 => ⟨fun _ => h0, fun h => by omega⟩, fun h0 => ⟨fun _ => h0, fun h => by omega⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihX, ihY⟩ := ih (by omega)
      have hadj : G.Adj (z ⟨k, by omega⟩) (z ⟨k + 1, by omega⟩) := hzadj ⟨k, by omega⟩
      constructor
      · intro h0
        obtain ⟨hX, hY⟩ := ihX h0
        exact ⟨fun hm => B.mem_X_of_adj (hY (by omega)) hadj,
               fun hm => B.mem_Y_of_adj (hX (by omega)) hadj⟩
      · intro h0
        obtain ⟨hY, hX⟩ := ihY h0
        exact ⟨fun hm => B.mem_Y_of_adj (hX (by omega)) hadj,
               fun hm => B.mem_X_of_adj (hY (by omega)) hadj⟩
  exact ⟨fun h0 k => (aux k.val (by have := k.isLt; omega)).1 h0,
         fun h0 k => (aux k.val (by have := k.isLt; omega)).2 h0⟩

/-- Common-neighbor lower bound: two subsets of `S` with sum of sizes `>= |S| + 2` share `>= 2` elements. -/
theorem card_inter_ge_two {V : Type*} [DecidableEq V] {A B S : Finset V}
    (hA : A ⊆ S) (hB : B ⊆ S) (hsum : S.card + 2 ≤ A.card + B.card) :
    2 ≤ (A ∩ B).card := by
  have hu := Finset.card_union_add_card_inter A B
  have hle : (A ∪ B).card ≤ S.card := Finset.card_le_card (Finset.union_subset hA hB)
  omega

/-- Complete bipartite path builder (`K_{a, b}` handles Step 0: `a ∈ {2, 3}`!). -/
theorem hasPath_complete_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (B : Bipartition G)
    (hcomp : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y)
    {u v : V} (huv : u ≠ v) {l : ℕ} (hl2 : 2 ≤ l)
    (hspec :
      (u ∈ B.X ∧ v ∈ B.X ∧ l % 2 = 0 ∧ l / 2 + 1 ≤ B.X.card ∧ l / 2 ≤ B.Y.card) ∨
      (u ∈ B.X ∧ v ∈ B.Y ∧ l % 2 = 1 ∧ (l + 1) / 2 ≤ B.X.card ∧ (l + 1) / 2 ≤ B.Y.card) ∨
      (u ∈ B.Y ∧ v ∈ B.Y ∧ l % 2 = 0 ∧ l / 2 ≤ B.X.card ∧ l / 2 + 1 ≤ B.Y.card)) :
    HasPath G u v l := by
  classical
  rcases hspec with ⟨huX, hvX, hpar, hXsz, hYsz⟩ | ⟨huX, hvY, hpar, hXsz, hYsz⟩ | ⟨huY, hvY, hpar, hXsz, hYsz⟩
  · -- Case XX
    let Xr := (B.X.erase u).erase v
    have hXr : Xr.card = B.X.card - 2 := by
      have hv_in : v ∈ B.X.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvX⟩
      dsimp only [Xr]; rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huX]; omega
    have eX := Xr.equivFin
    have eY := B.Y.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eX.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eY.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huX, fun h => by omega⟩
      · exact ⟨fun _ => hvX, fun h => by omega⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (Finset.erase_subset _ _ (eX.symm _).2), fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => (eY.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hap,
          dif_neg (by omega), dif_neg (by omega), dif_neg hbp] at hab
        have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega)
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact hcomp _ ((hz_mem k.castSucc).1 (by simpa using hp)) _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega))
      · exact (hcomp _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).2 (by simp; omega))).symm
  · -- Case XY
    let Xr := B.X.erase u
    let Yr := B.Y.erase v
    have hXr : Xr.card = B.X.card - 1 := Finset.card_erase_of_mem huX
    have hYr : Yr.card = B.Y.card - 1 := Finset.card_erase_of_mem hvY
    have eX := Xr.equivFin
    have eY := Yr.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eX.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eY.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.X) ∧ (k.val % 2 = 1 → z k ∈ B.Y) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huX, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => hvY⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (eX.symm _).2, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => Finset.erase_subset _ _ (eY.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_left.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try (have hm := (eX.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eX.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try (have hm := (eY.symm ⟨b.val / 2, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact hcomp _ ((hz_mem k.castSucc).1 (by simpa using hp)) _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega))
      · exact (hcomp _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).2 (by simp; omega))).symm
  · -- Case YY
    let Yr := (B.Y.erase u).erase v
    have hYr : Yr.card = B.Y.card - 2 := by
      have hv_in : v ∈ B.Y.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvY⟩
      dsimp only [Yr]; rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem huY]; omega
    have eX := B.X.equivFin
    have eY := Yr.equivFin
    let z : Fin (l + 1) → V := fun k =>
      if h0 : k.val = 0 then u
      else if hl : k.val = l then v
      else if hp : k.val % 2 = 0 then (eY.symm ⟨k.val / 2 - 1, by have := k.isLt; omega⟩).1
      else (eX.symm ⟨k.val / 2, by have := k.isLt; omega⟩).1
    have hz_mem : ∀ k : Fin (l + 1), (k.val % 2 = 0 → z k ∈ B.Y) ∧ (k.val % 2 = 1 → z k ∈ B.X) := by
      intro k; dsimp only [z]
      split_ifs with h0 hl hp
      · exact ⟨fun _ => huY, fun h => by omega⟩
      · exact ⟨fun _ => hvY, fun h => by omega⟩
      · exact ⟨fun _ => Finset.erase_subset _ _ (Finset.erase_subset _ _ (eY.symm _).2), fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => (eX.symm _).2⟩
    apply hasPath_of_fin_adj_ends z
    · intro a b hab; have ha := a.isLt; have hb := b.isLt
      have hsame_par : a.val % 2 = b.val % 2 := by
        by_contra hne
        by_cases hap : a.val % 2 = 0
        · exact Finset.disjoint_right.mp B.hdisj ((hz_mem a).1 hap) (hab ▸ (hz_mem b).2 (by omega))
        · exact Finset.disjoint_right.mp B.hdisj ((hz_mem b).1 (by omega)) (hab.symm ▸ (hz_mem a).2 (by omega))
      dsimp only [z] at hab
      by_cases hap : a.val % 2 = 0
      · have hbp : b.val % 2 = 0 := by omega
        split_ifs at hab
        all_goals try exact Fin.ext (by omega)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try (have hm := (eY.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eY.symm ⟨b.val / 2 - 1, by omega⟩).2; rw [← hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl))
        all_goals try (have hm := (eY.symm ⟨a.val / 2 - 1, by omega⟩).2; rw [hab] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl))
        all_goals (have h1 := Fin.mk.inj (eY.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega))
      · have hbp : b.val % 2 ≠ 0 := by omega
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg hap,
          dif_neg (by omega), dif_neg (by omega), dif_neg hbp] at hab
        have h1 := Fin.mk.inj (eX.symm.injective (Subtype.ext hab)); exact Fin.ext (by omega)
    · dsimp only [z]; rw [dif_pos (by simp)]
    · dsimp only [z]; rw [dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
    · intro k
      by_cases hp : k.val % 2 = 0
      · exact (hcomp _ ((hz_mem k.succ).2 (by simp [Fin.succ]; omega)) _ ((hz_mem k.castSucc).1 (by simpa using hp))).symm
      · exact hcomp _ ((hz_mem k.castSucc).2 (by simp; omega)) _ ((hz_mem k.succ).1 (by simp [Fin.succ]; omega))

/- ### Section 3: Step 1 (Base Lengths 2, 3, 4) & Step 2 (Inductive Lengthening `l -> l + 2`) -/

/-- Base lengths `l ∈ {2, 4}` for same-side pairs (`XX` or `YY`) when `a, b >= 4`. -/
theorem asym_dfly_base_same {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    (ha4 : 4 ≤ B.X.card) (hb4 : 4 ≤ B.Y.card)
    {u v : V} (hu : u ∈ B.X) (hv : v ∈ B.X) (huv : u ≠ v) :
    HasPath G u v 2 ∧ HasPath G u v 4 := by
  have hcnX : ∀ x1 ∈ B.X, ∀ x2 ∈ B.X, 2 ≤ (G.neighborFinset x1 ∩ G.neighborFinset x2).card := by
    intro x1 hx1 x2 hx2
    apply card_inter_ge_two (B.neighborFinset_subset_Y hx1) (B.neighborFinset_subset_Y hx2)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegX x1 hx1; have h2 := hdegX x2 hx2; omega
  have hcnY : ∀ y1 ∈ B.Y, ∀ y2 ∈ B.Y, 2 ≤ (G.neighborFinset y1 ∩ G.neighborFinset y2).card := by
    intro y1 hy1 y2 hy2
    apply card_inter_ge_two (B.neighborFinset_subset_X hy1) (B.neighborFinset_subset_X hy2)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegY y1 hy1; have h2 := hdegY y2 hy2; omega
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  constructor
  · -- l = 2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u ∩ G.neighborFinset v).card by have := hcnX u hu v hv; omega)
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy
    have hyY : y ∈ B.Y := B.mem_Y_of_adj hu hy.1
    let q : Fin 3 → V := ![u, y, v]
    apply hasPath_of_fin_adj_ends q
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
      · exact absurd hab (hXY_ne u hu y hyY)
      · exact absurd hab huv
      · exact absurd hab.symm (hXY_ne u hu y hyY)
      · exact absurd hab.symm (hXY_ne v hv y hyY)
      · exact absurd hab.symm huv
      · exact absurd hab (hXY_ne v hv y hyY)
    · rfl
    · rfl
    · intro i; fin_cases i
      · exact hy.1
      · exact hy.2.symm
  · -- l = 4
    have build4 : ∀ {y1 x1 y2 : V}, y1 ∈ B.Y → x1 ∈ B.X → y2 ∈ B.Y →
        y1 ≠ y2 → x1 ≠ u → x1 ≠ v →
        G.Adj u y1 → G.Adj y1 x1 → G.Adj x1 y2 → G.Adj y2 v → HasPath G u v 4 := by
      intro y1 x1 y2 hy1 hx1 hy2 hy12 hx1u hx1v h1 h2 h3 h4
      let q : Fin 5 → V := ![u, y1, x1, y2, v]
      apply hasPath_of_fin_adj_ends q
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
        all_goals try exact absurd hab (hXY_ne _ hu _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hu _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy2)
        all_goals try exact absurd hab (hXY_ne _ hv _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hv _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hv _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hv _ hy2)
        all_goals try exact absurd hab (hXY_ne _ hx1 _ hy1)
        all_goals try exact absurd hab.symm (hXY_ne _ hx1 _ hy1)
        all_goals try exact absurd hab (hXY_ne _ hx1 _ hy2)
        all_goals try exact absurd hab.symm (hXY_ne _ hx1 _ hy2)
        all_goals try exact absurd hab huv
        all_goals try exact absurd hab.symm huv
        all_goals try exact absurd hab hx1u.symm
        all_goals try exact absurd hab hx1u
        all_goals try exact absurd hab hx1v
        all_goals try exact absurd hab hx1v.symm
        all_goals try exact absurd hab hy12
        all_goals exact absurd hab.symm hy12
      · rfl
      · rfl
      · intro i; fin_cases i
        · exact h1
        · exact h2
        · exact h3
        · exact h4
    by_cases hNeq : G.neighborFinset u = G.neighborFinset v
    · -- Subcase B: N(u) = N(v)
      have hdu : 3 ≤ (G.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
      have huy1 : G.Adj u y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1
      have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu huy1
      have hdy1 : 3 ≤ (G.neighborFinset y1).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegY y1 hy1Y; omega
      have hcard_x1 : 1 ≤ ((G.neighborFinset y1).erase u |>.erase v).card := by
        have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset y1) (a := u)
        have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset y1).erase u) (a := v)
        omega
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset y1).erase u).erase v).card by omega)
      rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx1
      have hx1X : x1 ∈ B.X := B.mem_X_of_adj hy1Y hx1.2.2
      have hcn := hcnX x1 hx1X v hv
      have hcard_y2 : 1 ≤ ((G.neighborFinset x1 ∩ G.neighborFinset v).erase y1).card := by
        have := Finset.pred_card_le_card_erase (s := G.neighborFinset x1 ∩ G.neighborFinset v) (a := y1)
        omega
      obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset x1 ∩ G.neighborFinset v).erase y1).card by omega)
      rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy2
      exact build4 hy1Y hx1X (B.mem_Y_of_adj hv hy2.2.2) hy2.1.symm hx1.2.1 hx1.1
        huy1 hx1.2.2 hy2.2.1 hy2.2.2.symm
    · -- Subcase A: N(u) != N(v) -> wlog pick y1 in N(u) \ N(v) or N(v) \ N(u)
      have hdiff : (∃ y1 ∈ G.neighborFinset u, y1 ∉ G.neighborFinset v) ∨
          (∃ y1 ∈ G.neighborFinset v, y1 ∉ G.neighborFinset u) := by
        by_contra hnone; push Not at hnone
        exact hNeq (Finset.Subset.antisymm hnone.1 hnone.2)
      rcases hdiff with ⟨y1, hy1u, hy1nv⟩ | ⟨y1, hy1v, hy1nu⟩
      · have huy1 : G.Adj u y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1u
        have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu huy1
        have hdv : 3 ≤ (G.neighborFinset v).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX v hv; omega
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset v).erase y1).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := y1); omega)
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy2
        have hy2Y : y2 ∈ B.Y := B.mem_Y_of_adj hv hy2.2
        have hcn := hcnY y1 hy1Y y2 hy2Y
        have hv_notin : v ∉ G.neighborFinset y1 ∩ G.neighborFinset y2 := by
          intro h; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at h
          exact hy1nv ((SimpleGraph.mem_neighborFinset _ _ _).mpr h.1.symm)
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y1 ∩ G.neighborFinset y2).erase u).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset y1 ∩ G.neighborFinset y2) (a := u); omega)
        rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
        have hx1v : x1 ≠ v := fun h => hv_notin (h ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.2⟩)
        exact build4 hy1Y (B.mem_X_of_adj hy1Y hx1.2.1) hy2Y hy2.1.symm hx1.1 hx1v
          huy1 hx1.2.1 hx1.2.2.symm hy2.2.symm
      · have hvy1 : G.Adj v y1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy1v
        have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hv hvy1
        have hdu : 3 ≤ (G.neighborFinset u).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset u).erase y1).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := y1); omega)
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy2
        have hy2Y : y2 ∈ B.Y := B.mem_Y_of_adj hu hy2.2
        have hcn := hcnY y2 hy2Y y1 hy1Y
        have hu_notin : u ∉ G.neighborFinset y2 ∩ G.neighborFinset y1 := by
          intro h; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at h
          exact hy1nu ((SimpleGraph.mem_neighborFinset _ _ _).mpr h.2.symm)
        obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y2 ∩ G.neighborFinset y1).erase v).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset y2 ∩ G.neighborFinset y1) (a := v); omega)
        rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
        have hx1u : x1 ≠ u := fun h => hu_notin (h ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hx1.2.2⟩)
        exact build4 hy2Y (B.mem_X_of_adj hy2Y hx1.2.1) hy1Y hy2.1 hx1u hx1.1
          hy2.2 hx1.2.1 hx1.2.2.symm hvy1.symm

/-- Base length `l = 3` for cross-side pairs (`XY`) when `a, b >= 4`. -/
theorem asym_dfly_base_cross {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    (_ha4 : 4 ≤ B.X.card) (hb4 : 4 ≤ B.Y.card)
    {u v : V} (hu : u ∈ B.X) (hv : v ∈ B.Y) :
    HasPath G u v 3 := by
  have hdu : 3 ≤ (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegX u hu; omega
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset u).erase v).card by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := v); omega)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy1
  have hy1Y : y1 ∈ B.Y := B.mem_Y_of_adj hu hy1.2
  have hcnY : 2 ≤ (G.neighborFinset y1 ∩ G.neighborFinset v).card := by
    apply card_inter_ge_two (B.neighborFinset_subset_X hy1Y) (B.neighborFinset_subset_X hv)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hdegY y1 hy1Y; have h2 := hdegY v hv; omega
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset y1 ∩ G.neighborFinset v).erase u).card by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset y1 ∩ G.neighborFinset v) (a := u); omega)
  rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx1
  have hx1X : x1 ∈ B.X := B.mem_X_of_adj hy1Y hx1.2.1
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  let q : Fin 4 → V := ![u, y1, x1, v]
  apply hasPath_of_fin_adj_ends q
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp [q] at hab ⊢
    all_goals try exact absurd hab (hXY_ne _ hu _ hy1Y)
    all_goals try exact absurd hab.symm (hXY_ne _ hu _ hy1Y)
    all_goals try exact absurd hab (hXY_ne _ hu _ hv)
    all_goals try exact absurd hab.symm (hXY_ne _ hu _ hv)
    all_goals try exact absurd hab (hXY_ne _ hx1X _ hy1Y)
    all_goals try exact absurd hab.symm (hXY_ne _ hx1X _ hy1Y)
    all_goals try exact absurd hab (hXY_ne _ hx1X _ hv)
    all_goals try exact absurd hab.symm (hXY_ne _ hx1X _ hv)
    all_goals try exact absurd hab hx1.1.symm
    all_goals try exact absurd hab hx1.1
    all_goals try exact absurd hab hy1.1
    all_goals exact absurd hab.symm hy1.1
  · rfl
  · rfl
  · intro i; fin_cases i
    · exact hy1.2
    · exact hx1.2.1
    · exact hx1.2.2.symm

/-- Inductive lengthening step (`l -> l + 2`) of Asymmetric DFLY (`ASYM_DFLY_PROOF.md` Step 2). -/
theorem asym_dfly_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (hab : B.X.card ≤ B.Y.card)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y)
    {u v : V} {l : ℕ}
    (hcase :
      (u ∈ B.X ∧ v ∈ B.X ∧ 4 ≤ l ∧ l % 2 = 0 ∧ l + 4 ≤ 2 * B.X.card) ∨
      (u ∈ B.X ∧ v ∈ B.Y ∧ 3 ≤ l ∧ l % 2 = 1 ∧ l + 3 ≤ 2 * B.X.card) ∨
      (u ∈ B.Y ∧ v ∈ B.Y ∧ 4 ≤ l ∧ l % 2 = 0 ∧ l + 2 ≤ min (2 * B.X.card) (2 * B.Y.card - 2)))
    (hp : HasPath G u v l) :
    HasPath G u v (l + 2) := by
  classical
  set a := B.X.card
  set b := B.Y.card
  have hXY_ne : ∀ x ∈ B.X, ∀ y ∈ B.Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp B.hdisj hx (h ▸ hy)
  obtain ⟨z, hzinj, hz0, hzl, hzadj⟩ := exists_fin_of_hasPath hp
  -- Vertex sets on and off the path P
  let VP : Finset V := Finset.univ.image z
  let X1 : Finset V := B.X ∩ VP
  let Y1 : Finset V := B.Y ∩ VP
  let X0 : Finset V := B.X \ VP
  let Y0 : Finset V := B.Y \ VP
  have hX_split : X1.card + X0.card = a := by
    have h1 := Finset.card_sdiff_add_card_inter B.X VP
    dsimp only [X1, X0, a]; omega
  have hY_split : Y1.card + Y0.card = b := by
    have h1 := Finset.card_sdiff_add_card_inter B.Y VP
    dsimp only [Y1, Y0, b]; omega
  have hnot_on : ∀ w, w ∉ VP → ∀ k : Fin (l + 1), w ≠ z k := fun w hw k h =>
    hw (h ▸ Finset.mem_image_of_mem z (Finset.mem_univ k))
  have hpar := bip_path_parity B z hzadj
  -- Compute exact sizes of X1, Y1 and check: a1 <= a - 1, a0 >= 1, b0 >= 1, l >= 3,
  -- plus existence of 2-paths on X1 and Y1!
  have hVP_card : VP.card = l + 1 := by
    rw [Finset.card_image_of_injective _ hzinj, Finset.card_univ, Fintype.card_fin]
  have hXY_VP : X1.card + Y1.card = l + 1 := by
    have hu : X1 ∪ Y1 = VP := by
      ext w; simp only [X1, Y1, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hw
        have hcov : w ∈ B.X ∪ B.Y := by rw [B.hcover]; exact Finset.mem_univ w
        rcases Finset.mem_union.mp hcov with hX | hY
        · exact Or.inl ⟨hX, hw⟩
        · exact Or.inr ⟨hY, hw⟩
    have hdisj1 : Disjoint X1 Y1 :=
      B.hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj1, hu, hVP_card]
  have hX1_eq : ∀ (h0X : z 0 ∈ B.X), X1.card = l / 2 + 1 := by
    intro h0X
    have hbij : X1.card = ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card := by
      refine (Finset.card_bij (fun k _ => z k) ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_inter.mpr ⟨(hpar.1 h0X k).1 hk.2, Finset.mem_image_of_mem z (Finset.mem_univ k)⟩
      · intro k1 _ k2 _ h; exact hzinj h
      · intro w hw
        rw [Finset.mem_inter, Finset.mem_image] at hw
        obtain ⟨hwX, k, _, rfl⟩ := hw
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
        by_contra hodd
        have hY := (hpar.1 h0X k).2 (by omega)
        exact Finset.disjoint_left.mp B.hdisj hwX hY
    rw [hbij]
    have hcard_ev : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card = l / 2 + 1 := by
      have hbij2 : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card =
          (Finset.range (l / 2 + 1)).card := by
        refine Finset.card_bij (fun k _ => k.val / 2) ?_ ?_ ?_
        · intro k hk; have := k.isLt; rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 heq
          rw [Finset.mem_filter] at hk1 hk2
          exact Fin.ext (by omega)
        · intro m hm; rw [Finset.mem_range] at hm
          refine ⟨⟨2 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      rw [hbij2, Finset.card_range]
    exact hcard_ev
  have hY1_eq : ∀ (h0Y : z 0 ∈ B.Y), Y1.card = l / 2 + 1 := by
    intro h0Y
    have hbij : Y1.card = ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card := by
      refine (Finset.card_bij (fun k _ => z k) ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_inter.mpr ⟨(hpar.2 h0Y k).1 hk.2, Finset.mem_image_of_mem z (Finset.mem_univ k)⟩
      · intro k1 _ k2 _ h; exact hzinj h
      · intro w hw
        rw [Finset.mem_inter, Finset.mem_image] at hw
        obtain ⟨hwY, k, _, rfl⟩ := hw
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, rfl⟩
        by_contra hodd
        have hX := (hpar.2 h0Y k).2 (by omega)
        exact Finset.disjoint_right.mp B.hdisj hwY hX
    rw [hbij]
    have hbij2 : ((Finset.univ : Finset (Fin (l + 1))).filter (fun k => k.val % 2 = 0)).card =
        (Finset.range (l / 2 + 1)).card := by
      refine Finset.card_bij (fun k _ => k.val / 2) ?_ ?_ ?_
      · intro k hk; have := k.isLt; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_filter] at hk1 hk2; exact Fin.ext (by omega)
      · intro m hm; rw [Finset.mem_range] at hm
        refine ⟨⟨2 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hbij2, Finset.card_range]
  have hbounds : 3 ≤ l ∧ X1.card ≤ a - 1 ∧ 1 ≤ X0.card ∧ 1 ≤ Y0.card := by
    rcases hcase with ⟨huX, _, hl4, hpar_l, hlmax⟩ | ⟨huX, _, hl3, hpar_l, hlmax⟩ | ⟨huY, _, hl4, hpar_l, hlmax⟩
    · have := hX1_eq (hz0.symm ▸ huX); omega
    · have := hX1_eq (hz0.symm ▸ huX); omega
    · have := hY1_eq (hz0.symm ▸ huY); omega
  obtain ⟨hl3, ha1_le, ha0_pos, hb0_pos⟩ := hbounds
  -- Both a 2-path in X1 and a 2-path in Y1 exist along P (using indices 0,1,2 and 1,2,3)!
  have h2pathX : ∃ (i : ℕ) (hi : i + 2 ≤ l), z ⟨i, by omega⟩ ∈ B.X ∧ z ⟨i + 2, by omega⟩ ∈ B.X := by
    rcases hcase with ⟨huX, _, hl4, _, _⟩ | ⟨huX, _, hl3', _, _⟩ | ⟨huY, _, hl4, _, _⟩
    · exact ⟨0, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨0, by omega⟩).1 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨2, by omega⟩).1 (by dsimp)⟩
    · exact ⟨0, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨0, by omega⟩).1 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨2, by omega⟩).1 (by dsimp)⟩
    · exact ⟨1, by omega, (hpar.2 (hz0.symm ▸ huY) ⟨1, by omega⟩).2 rfl,
        (hpar.2 (hz0.symm ▸ huY) ⟨3, by omega⟩).2 (by dsimp)⟩
  have h2pathY : ∃ (j : ℕ) (hj : j + 2 ≤ l), z ⟨j, by omega⟩ ∈ B.Y ∧ z ⟨j + 2, by omega⟩ ∈ B.Y := by
    rcases hcase with ⟨huX, _, hl4, _, _⟩ | ⟨huX, _, hl3', _, _⟩ | ⟨huY, _, hl4, _, _⟩
    · exact ⟨1, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨1, by omega⟩).2 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨3, by omega⟩).2 (by dsimp)⟩
    · exact ⟨1, by omega, (hpar.1 (hz0.symm ▸ huX) ⟨1, by omega⟩).2 rfl,
        (hpar.1 (hz0.symm ▸ huX) ⟨3, by omega⟩).2 (by dsimp)⟩
    · exact ⟨0, by omega, (hpar.2 (hz0.symm ▸ huY) ⟨0, by omega⟩).1 rfl,
        (hpar.2 (hz0.symm ▸ huY) ⟨2, by omega⟩).1 (by dsimp)⟩
  -- Assume for contradiction no (u, v)-path of length l + 2 exists!
  by_contra hno
  have hno_z : ¬ HasPath G (z 0) (z (Fin.last l)) (l + 2) := by rwa [hz0, hzl]
  -- Split into Case 1 (E(X0, Y0) = ∅) vs Case 2 (∃ x0 ∈ X0, y0 ∈ Y0, x0 ~ y0)!
  by_cases hcross : ∃ x0 ∈ X0, ∃ y0 ∈ Y0, G.Adj x0 y0
  · -- Case 2: E(X0, Y0) != ∅
    obtain ⟨x0, hx0, y0, hy0, hx0y0⟩ := hcross
    have hx0X : x0 ∈ B.X := (Finset.mem_sdiff.mp hx0).1
    have hx0nP : x0 ∉ VP := (Finset.mem_sdiff.mp hx0).2
    have hy0Y : y0 ∈ B.Y := (Finset.mem_sdiff.mp hy0).1
    have hy0nP : y0 ∉ VP := (Finset.mem_sdiff.mp hy0).2
    let S := G.neighborFinset x0 ∩ Y1
    let T := G.neighborFinset y0 ∩ X1
    have hx0_split : (G.neighborFinset x0 ∩ Y0).card + S.card = G.degree x0 := by
      have hu : (G.neighborFinset x0 ∩ Y0) ∪ S = G.neighborFinset x0 := by
        ext w; simp only [S, Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw
          have hwY : w ∈ B.Y := B.neighborFinset_subset_Y hx0X hw
          by_cases hP : w ∈ VP
          · exact Or.inr ⟨hw, hwY, hP⟩
          · exact Or.inl ⟨hw, hwY, hP⟩
      have hd : Disjoint (G.neighborFinset x0 ∩ Y0) S := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
      rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
    have hy0_split : (G.neighborFinset y0 ∩ X0).card + T.card = G.degree y0 := by
      have hu : (G.neighborFinset y0 ∩ X0) ∪ T = G.neighborFinset y0 := by
        ext w; simp only [T, X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw
          have hwX : w ∈ B.X := B.neighborFinset_subset_X hy0Y hw
          by_cases hP : w ∈ VP
          · exact Or.inr ⟨hw, hwX, hP⟩
          · exact Or.inl ⟨hw, hwX, hP⟩
      have hd : Disjoint (G.neighborFinset y0 ∩ X0) T := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
      rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hs0 : S.card = 0
    · -- Subcase 2a: s = 0
      obtain ⟨i, hi, hziX, hzi2X⟩ := h2pathX
      have hcn_Y0 : ∀ x ∈ B.X, 2 ≤ ((G.neighborFinset x ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).card := by
        intro x hxX
        have hx_split : (G.neighborFinset x ∩ Y0).card + (G.neighborFinset x ∩ Y1).card = G.degree x := by
          have hu : (G.neighborFinset x ∩ Y0) ∪ (G.neighborFinset x ∩ Y1) = G.neighborFinset x := by
            ext w; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hw
              have hwY := B.neighborFinset_subset_Y hxX hw
              by_cases hP : w ∈ VP
              · exact Or.inr ⟨hw, hwY, hP⟩
              · exact Or.inl ⟨hw, hwY, hP⟩
          have hd : Disjoint (G.neighborFinset x ∩ Y0) (G.neighborFinset x ∩ Y1) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have hY1_le : (G.neighborFinset x ∩ Y1).card ≤ Y1.card := Finset.card_le_card Finset.inter_subset_right
        apply card_inter_ge_two Finset.inter_subset_right Finset.inter_subset_right
        have hdx := hdegX x hxX; have hdx0 := hdegX x0 hx0X; omega
      obtain ⟨y', hy'⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset (z ⟨i, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).card by have := hcn_Y0 _ hziX; omega)
      obtain ⟨y'', hy''⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset (z ⟨i + 2, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)).erase y').card by
        have h1 := hcn_Y0 _ hzi2X
        have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset (z ⟨i + 2, by omega⟩) ∩ Y0) ∩ (G.neighborFinset x0 ∩ Y0)) (a := y')
        omega)
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy'
      rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hy''
      have hy'Y : y' ∈ B.Y := (Finset.mem_sdiff.mp hy'.1.2).1
      have hy''Y : y'' ∈ B.Y := (Finset.mem_sdiff.mp hy''.2.1.2).1
      exact hno_z (hasPath_replace_2_by_4 z hzinj hzadj hi
        (hXY_ne x0 hx0X y' hy'Y).symm hy''.1.symm (hXY_ne x0 hx0X y'' hy''Y)
        (hnot_on y' (Finset.mem_sdiff.mp hy'.1.2).2) (hnot_on x0 hx0nP)
        (hnot_on y'' (Finset.mem_sdiff.mp hy''.2.1.2).2)
        hy'.1.1 hy'.2.1.symm hy''.2.2.1 hy''.2.1.1.symm)
    · by_cases ht0 : T.card = 0
      · -- Subcase 2b: t = 0
        obtain ⟨j, hj, hzjY, hzj2Y⟩ := h2pathY
        have hcn_X0 : ∀ y ∈ B.Y, 2 ≤ ((G.neighborFinset y ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).card := by
          intro y hyY
          have hy_split : (G.neighborFinset y ∩ X0).card + (G.neighborFinset y ∩ X1).card = G.degree y := by
            have hu : (G.neighborFinset y ∩ X0) ∪ (G.neighborFinset y ∩ X1) = G.neighborFinset y := by
              ext w; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hw
                have hwX := B.neighborFinset_subset_X hyY hw
                by_cases hP : w ∈ VP
                · exact Or.inr ⟨hw, hwX, hP⟩
                · exact Or.inl ⟨hw, hwX, hP⟩
            have hd : Disjoint (G.neighborFinset y ∩ X0) (G.neighborFinset y ∩ X1) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hX1_le : (G.neighborFinset y ∩ X1).card ≤ X1.card := Finset.card_le_card Finset.inter_subset_right
          apply card_inter_ge_two Finset.inter_subset_right Finset.inter_subset_right
          have hdy := hdegY y hyY; have hdy0 := hdegY y0 hy0Y; omega
        obtain ⟨x', hx'⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset (z ⟨j, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).card by have := hcn_X0 _ hzjY; omega)
        obtain ⟨x'', hx''⟩ := Finset.card_pos.mp (show 0 < (((G.neighborFinset (z ⟨j + 2, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)).erase x').card by
          have h1 := hcn_X0 _ hzj2Y
          have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset (z ⟨j + 2, by omega⟩) ∩ X0) ∩ (G.neighborFinset y0 ∩ X0)) (a := x')
          omega)
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx'
        rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx''
        have hx'X : x' ∈ B.X := (Finset.mem_sdiff.mp hx'.1.2).1
        have hx''X : x'' ∈ B.X := (Finset.mem_sdiff.mp hx''.2.1.2).1
        exact hno_z (hasPath_replace_2_by_4 z hzinj hzadj hj
          (hXY_ne x' hx'X y0 hy0Y) hx''.1.symm (hXY_ne x'' hx''X y0 hy0Y).symm
          (hnot_on x' (Finset.mem_sdiff.mp hx'.1.2).2) (hnot_on y0 hy0nP)
          (hnot_on x'' (Finset.mem_sdiff.mp hx''.2.1.2).2)
          hx'.1.1 hx'.2.1.symm hx''.2.2.1 hx''.2.1.1.symm)
      · -- Subcase 2c: s >= 1 and t >= 1
        have hs1 : 1 ≤ S.card := by omega
        have ht1 : 1 ≤ T.card := by omega
        -- (1) For any z_p ∈ S and path-neighbor z_k of z_p, N_{Y0}(z_k) ∩ N_{Y0}(x0) = ∅!
        have hdisj_x : ∀ (p : Fin (l + 1)), z p ∈ S → ∀ (k : Fin (l + 1)),
            (p.val = k.val + 1 ∨ k.val = p.val + 1) →
            Disjoint (G.neighborFinset (z k) ∩ Y0) (G.neighborFinset x0 ∩ Y0) := by
          intro p hp k hpk
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy1 hy2
          have hyY : y ∈ B.Y := (Finset.mem_sdiff.mp hy1.2).1
          have hynP : y ∉ VP := (Finset.mem_sdiff.mp hy1.2).2
          have hx0zp : G.Adj x0 (z p) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hp).1
          have hpk_lt := p.isLt; have hk_lt := k.isLt
          rcases hpk with h1 | h1
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := k.val) (by omega)
              (hXY_ne x0 hx0X y hyY).symm (hnot_on y hynP) (hnot_on x0 hx0nP)
              (by convert hy1.1 using 2) hy2.1.symm
              (by convert hx0zp using 2; exact Fin.ext (by dsimp; omega)))
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := p.val) (by omega)
              (hXY_ne x0 hx0X y hyY) (hnot_on x0 hx0nP) (hnot_on y hynP)
              (by convert hx0zp.symm using 2) hy2.1
              (by convert hy1.1.symm using 2; exact Fin.ext (by dsimp; omega)))
        have hdisj_y : ∀ (q : Fin (l + 1)), z q ∈ T → ∀ (k : Fin (l + 1)),
            (q.val = k.val + 1 ∨ k.val = q.val + 1) →
            Disjoint (G.neighborFinset (z k) ∩ X0) (G.neighborFinset y0 ∩ X0) := by
          intro q hq k hqk
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx1 hx2
          have hxX : x ∈ B.X := (Finset.mem_sdiff.mp hx1.2).1
          have hxnP : x ∉ VP := (Finset.mem_sdiff.mp hx1.2).2
          have hy0zq : G.Adj y0 (z q) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hq).1
          have hq_lt := q.isLt; have hk_lt := k.isLt
          rcases hqk with h1 | h1
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := k.val) (by omega)
              (hXY_ne x hxX y0 hy0Y) (hnot_on x hxnP) (hnot_on y0 hy0nP)
              (by convert hx1.1 using 2) hx2.1.symm
              (by convert hy0zq using 2; exact Fin.ext (by dsimp; omega)))
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := q.val) (by omega)
              (hXY_ne x hxX y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x hxnP)
              (by convert hy0zq.symm using 2) hx2.1
              (by convert hx1.1.symm using 2; exact Fin.ext (by dsimp; omega)))
        -- Deduce s >= 2 and t >= 2!
        have hs2 : 2 ≤ S.card := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2
          rw [Finset.mem_image] at hwP
          obtain ⟨p, _, rfl⟩ := hwP
          have hp_lt := p.isLt
          have hex_k : ∃ k : Fin (l + 1), (p.val = k.val + 1 ∨ k.val = p.val + 1) ∧ G.Adj (z k) (z p) := by
            by_cases hp0 : p.val = 0
            · refine ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
              have heq : p = (⟨0, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [hp0])
              rw [heq]; exact (hzadj ⟨0, by omega⟩).symm
            · refine ⟨⟨p.val - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
              convert hzadj ⟨p.val - 1, by omega⟩ using 2
              · rfl
              · exact Fin.ext (by simp [Fin.succ]; omega)
          obtain ⟨k, hpk, hadj_kp⟩ := hex_k
          have hzkX : z k ∈ B.X := B.mem_X_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1 hadj_kp.symm
          have hd := hdisj_x p hw k hpk
          have hu_le : (G.neighborFinset (z k) ∩ Y0).card + (G.neighborFinset x0 ∩ Y0).card ≤ Y0.card := by
            rw [← Finset.card_union_of_disjoint hd]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          have hzk_split : (G.neighborFinset (z k) ∩ Y0).card + (G.neighborFinset (z k) ∩ Y1).card = G.degree (z k) := by
            have hu : (G.neighborFinset (z k) ∩ Y0) ∪ (G.neighborFinset (z k) ∩ Y1) = G.neighborFinset (z k) := by
              ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hy
                have hyY := B.neighborFinset_subset_Y hzkX hy
                by_cases hP : y ∈ VP
                · exact Or.inr ⟨hy, hyY, hP⟩
                · exact Or.inl ⟨hy, hyY, hP⟩
            have hd2 : Disjoint (G.neighborFinset (z k) ∩ Y0) (G.neighborFinset (z k) ∩ Y1) := by
              rw [Finset.disjoint_left]; intro y h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hY1_le : (G.neighborFinset (z k) ∩ Y1).card ≤ Y1.card := Finset.card_le_card Finset.inter_subset_right
          have hdxk := hdegX (z k) hzkX; have hdx0 := hdegX x0 hx0X; omega
        have ht2 : 2 ≤ T.card := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2
          rw [Finset.mem_image] at hwP
          obtain ⟨q, _, rfl⟩ := hwP
          have hq_lt := q.isLt
          have hex_k : ∃ k : Fin (l + 1), (q.val = k.val + 1 ∨ k.val = q.val + 1) ∧ G.Adj (z k) (z q) := by
            by_cases hq0 : q.val = 0
            · refine ⟨⟨1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
              have heq : q = (⟨0, by omega⟩ : Fin l).castSucc := Fin.ext (by simp [hq0])
              rw [heq]; exact (hzadj ⟨0, by omega⟩).symm
            · refine ⟨⟨q.val - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
              convert hzadj ⟨q.val - 1, by omega⟩ using 2
              · rfl
              · exact Fin.ext (by simp [Fin.succ]; omega)
          obtain ⟨k, hqk, hadj_kq⟩ := hex_k
          have hzkY : z k ∈ B.Y := B.mem_Y_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1 hadj_kq.symm
          have hd := hdisj_y q hw k hqk
          have hu_le : (G.neighborFinset (z k) ∩ X0).card + (G.neighborFinset y0 ∩ X0).card ≤ X0.card := by
            rw [← Finset.card_union_of_disjoint hd]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          have hzk_split : (G.neighborFinset (z k) ∩ X0).card + (G.neighborFinset (z k) ∩ X1).card = G.degree (z k) := by
            have hu : (G.neighborFinset (z k) ∩ X0) ∪ (G.neighborFinset (z k) ∩ X1) = G.neighborFinset (z k) := by
              ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hx
                have hxX := B.neighborFinset_subset_X hzkY hx
                by_cases hP : x ∈ VP
                · exact Or.inr ⟨hx, hxX, hP⟩
                · exact Or.inl ⟨hx, hxX, hP⟩
            have hd2 : Disjoint (G.neighborFinset (z k) ∩ X0) (G.neighborFinset (z k) ∩ X1) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
            rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
          have hX1_le : (G.neighborFinset (z k) ∩ X1).card ≤ X1.card := Finset.card_le_card Finset.inter_subset_right
          have hdyk := hdegY (z k) hzkY; have hdy0 := hdegY y0 hy0Y; omega
        -- (2) Left-shifts S^- and T^- have no edges between them!
        let Sidx : Finset (Fin (l + 1)) := Finset.univ.filter (fun p => 0 < p.val ∧ z p ∈ S)
        let Tidx : Finset (Fin (l + 1)) := Finset.univ.filter (fun q => 0 < q.val ∧ z q ∈ T)
        let Sminus : Finset V := Sidx.image (fun p => z ⟨p.val - 1, by have := p.isLt; omega⟩)
        let Tminus : Finset V := Tidx.image (fun q => z ⟨q.val - 1, by have := q.isLt; omega⟩)
        have hSidx_card : S.card - 1 ≤ Sidx.card := by
          have hsub : S.erase (z 0) ⊆ Sidx.image z := by
            intro w hw
            rw [Finset.mem_erase] at hw
            have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw.2).2).2
            rw [Finset.mem_image] at hwP
            obtain ⟨p, _, rfl⟩ := hwP
            refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_, hw.2⟩, rfl⟩
            by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
          have hle : (S.erase (z 0)).card ≤ Sidx.card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have h1 := Finset.pred_card_le_card_erase (s := S) (a := z 0)
          omega
        have hTidx_card : T.card - 1 ≤ Tidx.card := by
          have hsub : T.erase (z 0) ⊆ Tidx.image z := by
            intro w hw
            rw [Finset.mem_erase] at hw
            have hwP : w ∈ VP := (Finset.mem_inter.mp (Finset.mem_inter.mp hw.2).2).2
            rw [Finset.mem_image] at hwP
            obtain ⟨q, _, rfl⟩ := hwP
            refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_, hw.2⟩, rfl⟩
            by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
          have hle : (T.erase (z 0)).card ≤ Tidx.card :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have h1 := Finset.pred_card_le_card_erase (s := T) (a := z 0)
          omega
        have hSm_card : Sminus.card = Sidx.card := by
          refine Finset.card_image_of_injOn (fun p1 hp1 p2 hp2 heq => ?_)
          rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          have := Fin.mk.inj (hzinj heq); exact Fin.ext (by omega)
        have hTm_card : Tminus.card = Tidx.card := by
          refine Finset.card_image_of_injOn (fun q1 hq1 q2 hq2 heq => ?_)
          rw [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
          have := Fin.mk.inj (hzinj heq); exact Fin.ext (by omega)
        have hSm_sub : Sminus ⊆ X1 := by
          intro x hx; rw [Finset.mem_image] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          rw [Finset.mem_filter] at hp
          have hp_lt := p.isLt
          have hadj_p : G.Adj (z ⟨p.val - 1, by omega⟩) (z p) := by
            convert hzadj ⟨p.val - 1, by omega⟩ using 2
            · rfl
            · exact Fin.ext (by simp [Fin.succ]; omega)
          exact Finset.mem_inter.mpr ⟨B.mem_X_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hp.2.2).2).1 hadj_p.symm,
            Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
        have hTm_sub : Tminus ⊆ Y1 := by
          intro y hy; rw [Finset.mem_image] at hy
          obtain ⟨q, hq, rfl⟩ := hy
          rw [Finset.mem_filter] at hq
          have hq_lt := q.isLt
          have hadj_q : G.Adj (z ⟨q.val - 1, by omega⟩) (z q) := by
            convert hzadj ⟨q.val - 1, by omega⟩ using 2
            · rfl
            · exact Fin.ext (by simp [Fin.succ]; omega)
          exact Finset.mem_inter.mpr ⟨B.mem_Y_of_adj (Finset.mem_inter.mp (Finset.mem_inter.mp hq.2.2).2).1 hadj_q.symm,
            Finset.mem_image_of_mem z (Finset.mem_univ _)⟩
        -- No edge between Sminus and Tminus!
        have hno_ST : ∀ p ∈ Sidx, ∀ q ∈ Tidx,
            ¬ G.Adj (z ⟨p.val - 1, by have := p.isLt; omega⟩) (z ⟨q.val - 1, by have := q.isLt; omega⟩) := by
          intro p hp q hq hadj_pq
          rw [Finset.mem_filter] at hp hq
          have hp_lt := p.isLt; have hq_lt := q.isLt
          have hzpY : z p ∈ B.Y := (Finset.mem_inter.mp (Finset.mem_inter.mp hp.2.2).2).1
          have hzqX : z q ∈ B.X := (Finset.mem_inter.mp (Finset.mem_inter.mp hq.2.2).2).1
          have hx0zp : G.Adj x0 (z p) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hp.2.2).1
          have hy0zq : G.Adj y0 (z q) := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hq.2.2).1
          have hpq_ne : p.val ≠ q.val := fun h =>
            hXY_ne (z q) hzqX (z p) hzpY (congrArg z (Fin.ext h.symm))
          by_cases h1 : p.val + 1 = q.val
          · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := p.val) (by omega)
              (hXY_ne x0 hx0X y0 hy0Y) (hnot_on x0 hx0nP) (hnot_on y0 hy0nP)
              (by convert hx0zp.symm using 2) hx0y0
              (by convert hy0zq using 2; exact Fin.ext (by dsimp; omega)))
          · by_cases h2 : q.val + 1 = p.val
            · exact hno_z (hasPath_replace_1_by_3 z hzinj hzadj (i := q.val) (by omega)
                (hXY_ne x0 hx0X y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x0 hx0nP)
                (by convert hy0zq.symm using 2) hx0y0.symm
                (by convert hx0zp using 2; exact Fin.ext (by dsimp; omega)))
            · by_cases hlt : p.val < q.val
              · exact hno_z (hasPath_surgery_sub2c z hzinj hzadj (p := p.val) (q := q.val)
                  hp.2.1 (by omega) (by omega) (hXY_ne x0 hx0X y0 hy0Y)
                  (hnot_on x0 hx0nP) (hnot_on y0 hy0nP) hadj_pq
                  (by convert hx0zp.symm using 2) hx0y0 (by convert hy0zq using 2))
              · exact hno_z (hasPath_surgery_sub2c z hzinj hzadj (p := q.val) (q := p.val)
                  hq.2.1 (by omega) (by omega) (hXY_ne x0 hx0X y0 hy0Y).symm
                  (hnot_on y0 hy0nP) (hnot_on x0 hx0nP) hadj_pq.symm
                  (by convert hy0zq.symm using 2) hx0y0.symm (by convert hx0zp using 2))
        -- (3) Two-sided degree contradiction: t <= s - 1 AND s <= t - 1!
        obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < Sidx.card)
        have hp0_f := Finset.mem_filter.mp hp0
        have hp0_lt := p0.isLt
        let xStar := z ⟨p0.val - 1, by omega⟩
        have hxStar_mem : xStar ∈ Sminus := Finset.mem_image_of_mem _ hp0
        have hxStarX : xStar ∈ B.X := (Finset.mem_inter.mp (hSm_sub hxStar_mem)).1
        have hxStar_disj_Y0 : Disjoint (G.neighborFinset xStar ∩ Y0) (G.neighborFinset x0 ∩ Y0) :=
          hdisj_x p0 hp0_f.2.2 ⟨p0.val - 1, by omega⟩ (Or.inl (by dsimp; omega))
        have hxStar_disj_Tm : Disjoint (G.neighborFinset xStar ∩ Y1) Tminus := by
          rw [Finset.disjoint_right]
          intro y hyTm hyN
          rw [Finset.mem_image] at hyTm; obtain ⟨q, hq, rfl⟩ := hyTm
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hyN
          exact hno_ST p0 hp0 q hq hyN.1
        have hxStar_Y1_le : (G.neighborFinset xStar ∩ Y1).card + Tminus.card ≤ Y1.card := by
          rw [← Finset.card_union_of_disjoint hxStar_disj_Tm]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hTm_sub)
        have hxStar_Y0_le : (G.neighborFinset xStar ∩ Y0).card + (G.neighborFinset x0 ∩ Y0).card ≤ Y0.card := by
          rw [← Finset.card_union_of_disjoint hxStar_disj_Y0]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        have hxStar_split : (G.neighborFinset xStar ∩ Y0).card + (G.neighborFinset xStar ∩ Y1).card = G.degree xStar := by
          have hu : (G.neighborFinset xStar ∩ Y0) ∪ (G.neighborFinset xStar ∩ Y1) = G.neighborFinset xStar := by
            ext y; simp only [Y0, Y1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hy; have hyY := B.neighborFinset_subset_Y hxStarX hy
              by_cases hP : y ∈ VP
              · exact Or.inr ⟨hy, hyY, hP⟩
              · exact Or.inl ⟨hy, hyY, hP⟩
          have hd2 : Disjoint (G.neighborFinset xStar ∩ Y0) (G.neighborFinset xStar ∩ Y1) := by
            rw [Finset.disjoint_left]; intro y h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have h_t_le : T.card + 1 ≤ S.card := by
          have h1 := hdegX xStar hxStarX; have h2 := hdegX x0 hx0X; omega
        -- Symmetrically pick q0 ∈ Tidx to get S.card + 1 <= T.card!
        obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Tidx.card)
        have hq0_f := Finset.mem_filter.mp hq0
        have hq0_lt := q0.isLt
        let yStar := z ⟨q0.val - 1, by omega⟩
        have hyStar_mem : yStar ∈ Tminus := Finset.mem_image_of_mem _ hq0
        have hyStarY : yStar ∈ B.Y := (Finset.mem_inter.mp (hTm_sub hyStar_mem)).1
        have hyStar_disj_X0 : Disjoint (G.neighborFinset yStar ∩ X0) (G.neighborFinset y0 ∩ X0) :=
          hdisj_y q0 hq0_f.2.2 ⟨q0.val - 1, by omega⟩ (Or.inl (by dsimp; omega))
        have hyStar_disj_Sm : Disjoint (G.neighborFinset yStar ∩ X1) Sminus := by
          rw [Finset.disjoint_right]
          intro x hxSm hxN
          rw [Finset.mem_image] at hxSm; obtain ⟨p, hp, rfl⟩ := hxSm
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hxN
          exact hno_ST p hp q0 hq0 hxN.1.symm
        have hyStar_X1_le : (G.neighborFinset yStar ∩ X1).card + Sminus.card ≤ X1.card := by
          rw [← Finset.card_union_of_disjoint hyStar_disj_Sm]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hSm_sub)
        have hyStar_X0_le : (G.neighborFinset yStar ∩ X0).card + (G.neighborFinset y0 ∩ X0).card ≤ X0.card := by
          rw [← Finset.card_union_of_disjoint hyStar_disj_X0]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        have hyStar_split : (G.neighborFinset yStar ∩ X0).card + (G.neighborFinset yStar ∩ X1).card = G.degree yStar := by
          have hu : (G.neighborFinset yStar ∩ X0) ∪ (G.neighborFinset yStar ∩ X1) = G.neighborFinset yStar := by
            ext x; simp only [X0, X1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hx; have hxX := B.neighborFinset_subset_X hyStarY hx
              by_cases hP : x ∈ VP
              · exact Or.inr ⟨hx, hxX, hP⟩
              · exact Or.inl ⟨hx, hxX, hP⟩
          have hd2 : Disjoint (G.neighborFinset yStar ∩ X0) (G.neighborFinset yStar ∩ X1) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2
          rw [← Finset.card_union_of_disjoint hd2, hu, SimpleGraph.card_neighborFinset_eq_degree]
        have h1 := hdegY yStar hyStarY; have h2 := hdegY y0 hy0Y; omega
  · -- Case 1: E(X0, Y0) = ∅
    push Not at hcross
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < X0.card)
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < Y0.card)
    have hx0X : x0 ∈ B.X := (Finset.mem_sdiff.mp hx0).1
    have hx0nP : x0 ∉ VP := (Finset.mem_sdiff.mp hx0).2
    have hy0Y : y0 ∈ B.Y := (Finset.mem_sdiff.mp hy0).1
    have hy0nP : y0 ∉ VP := (Finset.mem_sdiff.mp hy0).2
    have hx0_sub : G.neighborFinset x0 ⊆ Y1 := by
      intro w hw
      have hwY := B.neighborFinset_subset_Y hx0X hw
      refine Finset.mem_inter.mpr ⟨hwY, ?_⟩
      by_contra hnotP
      exact hcross x0 hx0 w (Finset.mem_sdiff.mpr ⟨hwY, hnotP⟩) ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
    have hy0_sub : G.neighborFinset y0 ⊆ X1 := by
      intro w hw
      have hwX := B.neighborFinset_subset_X hy0Y hw
      refine Finset.mem_inter.mpr ⟨hwX, ?_⟩
      by_contra hnotP
      exact hcross w (Finset.mem_sdiff.mpr ⟨hwX, hnotP⟩) y0 hy0 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).symm
    let MXY : Finset (Fin l) := Finset.univ.filter (fun k => z k.castSucc ∈ B.X ∧ z k.succ ∈ B.Y)
    let Aset : Finset (Fin l) := MXY.filter (fun k => G.Adj y0 (z k.castSucc))
    let Bset : Finset (Fin l) := MXY.filter (fun k => G.Adj x0 (z k.succ))
    have hM_le : MXY.card ≤ X1.card := by
      refine Finset.card_le_card_of_injOn (fun k => z k.castSucc) ?_ ?_
      · intro k hk; rw [Finset.mem_coe, Finset.mem_filter] at hk
        exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hk.2.1, Finset.mem_image_of_mem z (Finset.mem_univ _)⟩)
      · intro k1 _ k2 _ heq; exact Fin.ext (Fin.mk.inj (hzinj heq))
    -- Lower bound |(N(y0).erase (z (last l)))| <= |Aset| and |(N(x0).erase (z 0))| <= |Bset|!
    have hA_er : ((G.neighborFinset y0).erase (z (Fin.last l))).card ≤ Aset.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : ∃ k : Fin l, z k.castSucc = w then h.choose else ⟨0, by omega⟩) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hwX1 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2)
        rw [Finset.mem_inter, Finset.mem_image] at hwX1
        obtain ⟨hwX, k0, _, rfl⟩ := hwX1
        have hk0_lt : k0.val < l := by
          have hlt := k0.isLt
          by_contra hge; apply hw.1; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
        have hex : ∃ k : Fin l, z k.castSucc = z k0 := ⟨⟨k0.val, hk0_lt⟩, rfl⟩
        simp only [dif_pos hex, Finset.mem_coe, Aset, MXY, Finset.mem_filter, Finset.mem_univ, true_and]
        set k := hex.choose
        have hk_eq : z k.castSucc = z k0 := hex.choose_spec
        have hzkY : z k.succ ∈ B.Y := B.mem_Y_of_adj (hk_eq.symm ▸ hwX) (hzadj k)
        exact ⟨⟨hk_eq.symm ▸ hwX, hzkY⟩, hk_eq.symm ▸ hw.2⟩
      · intro w1 hw1 w2 hw2 heq
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1 hw2
        have h1 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw1.2)
        have h2 := hy0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw2.2)
        rw [Finset.mem_inter, Finset.mem_image] at h1 h2
        obtain ⟨_, k1, _, hk1⟩ := h1; obtain ⟨_, k2, _, hk2⟩ := h2
        have hex1 : ∃ k : Fin l, z k.castSucc = w1 := by
          have hlt : k1.val < l := by have := k1.isLt; by_contra hge; apply hw1.1; rw [← hk1]; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
          exact ⟨⟨k1.val, hlt⟩, hk1⟩
        have hex2 : ∃ k : Fin l, z k.castSucc = w2 := by
          have hlt : k2.val < l := by have := k2.isLt; by_contra hge; apply hw2.1; rw [← hk2]; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
          exact ⟨⟨k2.val, hlt⟩, hk2⟩
        simp only [dif_pos hex1, dif_pos hex2] at heq
        rw [← hex1.choose_spec, ← hex2.choose_spec, heq]
    have hA_ge : G.degree y0 - 1 ≤ Aset.card := by
      have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset y0) (a := z (Fin.last l))
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
    have hB_er : ((G.neighborFinset x0).erase (z 0)).card ≤ Bset.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => if h : ∃ k : Fin l, z k.succ = w then h.choose else ⟨0, by omega⟩) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        have hwY1 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2)
        rw [Finset.mem_inter, Finset.mem_image] at hwY1
        obtain ⟨hwY, k0, _, rfl⟩ := hwY1
        have hk0_pos : 0 < k0.val := by
          by_contra h0; apply hw.1; congr 1; exact Fin.ext (by dsimp; omega)
        have hk0_lt := k0.isLt
        have hex : ∃ k : Fin l, z k.succ = z k0 :=
          ⟨⟨k0.val - 1, by omega⟩, by congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        simp only [dif_pos hex, Finset.mem_coe, Bset, MXY, Finset.mem_filter, Finset.mem_univ, true_and]
        set k := hex.choose
        have hk_eq : z k.succ = z k0 := hex.choose_spec
        have hzkX : z k.castSucc ∈ B.X := B.mem_X_of_adj (hk_eq.symm ▸ hwY) (hzadj k).symm
        exact ⟨⟨hzkX, hk_eq.symm ▸ hwY⟩, hk_eq.symm ▸ hw.2⟩
      · intro w1 hw1 w2 hw2 heq
        rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1 hw2
        have h1 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw1.2)
        have h2 := hx0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw2.2)
        rw [Finset.mem_inter, Finset.mem_image] at h1 h2
        obtain ⟨_, k1, _, hk1⟩ := h1; obtain ⟨_, k2, _, hk2⟩ := h2
        have hex1 : ∃ k : Fin l, z k.succ = w1 := by
          have h0 : 0 < k1.val := by by_contra h; apply hw1.1; rw [← hk1]; congr 1; exact Fin.ext (by dsimp; omega)
          have := k1.isLt
          exact ⟨⟨k1.val - 1, by omega⟩, by rw [← hk1]; congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        have hex2 : ∃ k : Fin l, z k.succ = w2 := by
          have h0 : 0 < k2.val := by by_contra h; apply hw2.1; rw [← hk2]; congr 1; exact Fin.ext (by dsimp; omega)
          have := k2.isLt
          exact ⟨⟨k2.val - 1, by omega⟩, by rw [← hk2]; congr 1; exact Fin.ext (by simp [Fin.succ]; omega)⟩
        simp only [dif_pos hex1, dif_pos hex2] at heq
        rw [← hex1.choose_spec, ← hex2.choose_spec, heq]
    have hB_ge : G.degree x0 - 1 ≤ Bset.card := by
      have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset x0) (a := z 0)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
    have hAB_sum : G.degree y0 + G.degree x0 - 1 ≤ Aset.card + Bset.card := by
      rcases hcase with ⟨huX, _, _, _, _⟩ | ⟨huX, _, _, _, _⟩ | ⟨_, hvY, _, _, _⟩
      · have hz0_not : z 0 ∉ G.neighborFinset x0 := fun h =>
          Finset.disjoint_left.mp B.hdisj (hz0.symm ▸ huX) (B.neighborFinset_subset_Y hx0X h)
        rw [Finset.erase_eq_of_notMem hz0_not, SimpleGraph.card_neighborFinset_eq_degree] at hB_er
        omega
      · have hz0_not : z 0 ∉ G.neighborFinset x0 := fun h =>
          Finset.disjoint_left.mp B.hdisj (hz0.symm ▸ huX) (B.neighborFinset_subset_Y hx0X h)
        rw [Finset.erase_eq_of_notMem hz0_not, SimpleGraph.card_neighborFinset_eq_degree] at hB_er
        omega
      · have hzl_not : z (Fin.last l) ∉ G.neighborFinset y0 := fun h =>
          Finset.disjoint_right.mp B.hdisj (hzl.symm ▸ hvY) (B.neighborFinset_subset_X hy0Y h)
        rw [Finset.erase_eq_of_notMem hzl_not, SimpleGraph.card_neighborFinset_eq_degree] at hA_er
        omega
    have hAB_inter : 2 ≤ (Aset ∩ Bset).card := by
      apply card_inter_ge_two (show Aset ⊆ MXY from Finset.filter_subset _ _) (show Bset ⊆ MXY from Finset.filter_subset _ _)
      have hdy0 := hdegY y0 hy0Y; have hdx0 := hdegX x0 hx0X; omega
    obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Aset ∩ Bset).card)
    have hord : ∃ i j : Fin l, i ∈ Aset ∩ Bset ∧ j ∈ Aset ∩ Bset ∧ i.val < j.val := by
      rcases lt_or_gt_of_ne (fun h => hk12 (Fin.ext h)) with h | h
      · exact ⟨k1, k2, hk1, hk2, h⟩
      · exact ⟨k2, k1, hk2, hk1, h⟩
    obtain ⟨i, j, hiAB, hjAB, hij_lt⟩ := hord
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hiAB hjAB
    have hi_lt := i.isLt; have hj_lt := j.isLt
    -- Since z i.castSucc ∈ X and z j.castSucc ∈ X, they cannot be adjacent on P, so i + 2 <= j!
    have hij2 : i.val + 2 ≤ j.val := by
      by_contra hlt
      have heq : j.val = i.val + 1 := by omega
      have hsame : z i.succ = z j.castSucc := by congr 1; exact Fin.ext (by simp [Fin.succ, heq])
      exact Finset.disjoint_left.mp B.hdisj hjAB.1.1.2.1 (hsame ▸ hiAB.1.1.2.2)
    exact hno_z (hasPath_surgery_case1 z hzinj hzadj (i := i.val) (j := j.val) hij2 hj_lt
      (hXY_ne x0 hx0X y0 hy0Y).symm (hnot_on y0 hy0nP) (hnot_on x0 hx0nP)
      hiAB.1.2.symm hjAB.1.2
      (by convert hiAB.2.2.symm using 2; exact Fin.ext (by simp [Fin.succ]))
      (by convert hjAB.2.2 using 2; exact Fin.ext (by simp [Fin.succ])))

/- ### Section 4: Main Asymmetric DFLY Bipanconnectivity Theorem -/

/-- Asymmetric DFLY Bipanconnectivity Theorem (`ASYM_DFLY_PROOF.md`, accepted `#10`):
In a bipartite graph `G` with bipartition `(X, Y)` of sizes `2 <= |X| = a <= |Y| = b`
and minimum degrees `deg(x) >= (b + 1) / 2 + 1` (`x ∈ X`), `deg(y) >= (a + 1) / 2 + 1` (`y ∈ Y`):
1. Every distinct `u, v ∈ X` are joined by paths of all even lengths `l ∈ [2, 2 * a - 2]`.
2. Every `u ∈ X, v ∈ Y` (or `u ∈ Y, v ∈ X`) are joined by paths of all odd lengths `l ∈ [3, 2 * a - 1]`.
3. Every distinct `u, v ∈ Y` are joined by paths of all even lengths `l ∈ [2, min (2 * a) (2 * b - 2)]`. -/
theorem asym_dfly_bipanconnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (B : Bipartition G)
    (ha2 : 2 ≤ B.X.card) (hab : B.X.card ≤ B.Y.card)
    (hdegX : ∀ x ∈ B.X, (B.Y.card + 1) / 2 + 1 ≤ G.degree x)
    (hdegY : ∀ y ∈ B.Y, (B.X.card + 1) / 2 + 1 ≤ G.degree y) :
    (∀ u ∈ B.X, ∀ v ∈ B.X, u ≠ v → ∀ l, 2 ≤ l → l ≤ 2 * B.X.card - 2 → l % 2 = 0 → HasPath G u v l) ∧
    (∀ u ∈ B.X, ∀ v ∈ B.Y, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l) ∧
    (∀ u ∈ B.Y, ∀ v ∈ B.X, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l) ∧
    (∀ u ∈ B.Y, ∀ v ∈ B.Y, u ≠ v → ∀ l, 2 ≤ l → l ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → l % 2 = 0 → HasPath G u v l) := by
  have hrev : ∀ {u v : V} {l : ℕ}, HasPath G u v l → HasPath G v u l := by
    intro u v l ⟨p, hp, hlen⟩
    exact ⟨p.reverse, hp.reverse, by simp [hlen]⟩
  by_cases ha3 : B.X.card ≤ 3
  · -- Step 0: a ∈ {2, 3} -> G = K_{a, b}!
    have hcomp : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y := by
      intro x hx y hy
      have hdy : B.X.card ≤ (G.neighborFinset y).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdegY y hy; omega
      have hsub := B.neighborFinset_subset_X hy
      have heq : G.neighborFinset y = B.X := Finset.eq_of_subset_of_card_le hsub hdy
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (heq.symm ▸ hx) |>.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv l hl2 hlmax hpar
      exact hasPath_complete_bipartite B hcomp huv hl2 (Or.inl ⟨hu, hv, hpar, by omega, by omega⟩)
    · intro u hu v hv l hl3 hlmax hpar
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp B.hdisj hu (h ▸ hv)
      exact hasPath_complete_bipartite B hcomp huv (by omega) (Or.inr (Or.inl ⟨hu, hv, hpar, by omega, by omega⟩))
    · intro u hu v hv l hl3 hlmax hpar
      have hvu : v ≠ u := fun h => Finset.disjoint_left.mp B.hdisj hv (h ▸ hu)
      exact hrev (hasPath_complete_bipartite B hcomp hvu (by omega) (Or.inr (Or.inl ⟨hv, hu, hpar, by omega, by omega⟩)))
    · intro u hu v hv huv l hl2 hlmax hpar
      exact hasPath_complete_bipartite B hcomp huv hl2 (Or.inr (Or.inr ⟨hu, hv, hpar, by omega, by omega⟩))
  · -- Main case: a >= 4 (so b >= 4)
    have ha4 : 4 ≤ B.X.card := by omega
    have hb4 : 4 ≤ B.Y.card := by omega
    -- Swap bipartition helper for YY base case!
    let Bswap : Bipartition G :=
      ⟨B.Y, B.X, B.hdisj.symm, by rw [Finset.union_comm, B.hcover],
        fun u v h => (B.hedge u v h).symm⟩
    have hXX : ∀ u ∈ B.X, ∀ v ∈ B.X, u ≠ v → ∀ l, 2 ≤ l → l ≤ 2 * B.X.card - 2 → l % 2 = 0 → HasPath G u v l := by
      intro u hu v hv huv l hl2 hlmax hpar
      have hbase := asym_dfly_base_same B hdegX hdegY ha4 hb4 hu hv huv
      by_cases hl2_eq : l = 2
      · exact hl2_eq ▸ hbase.1
      · suffices ∀ m : ℕ, 4 + 2 * m ≤ 2 * B.X.card - 2 → HasPath G u v (4 + 2 * m) by
          have hm : l = 4 + 2 * ((l - 4) / 2) := by omega
          rw [hm]; exact this ((l - 4) / 2) (by omega)
        intro m
        induction m with
        | zero => intro _; exact hbase.2
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hstep : 4 + 2 * (m + 1) = (4 + 2 * m) + 2 := by omega
          rw [hstep]
          exact asym_dfly_step B hab hdegX hdegY (Or.inl ⟨hu, hv, by omega, by omega, by omega⟩) hprev
    have hXY : ∀ u ∈ B.X, ∀ v ∈ B.Y, ∀ l, 3 ≤ l → l ≤ 2 * B.X.card - 1 → l % 2 = 1 → HasPath G u v l := by
      intro u hu v hv l hl3 hlmax hpar
      have hbase := asym_dfly_base_cross B hdegX hdegY ha4 hb4 hu hv
      suffices ∀ m : ℕ, 3 + 2 * m ≤ 2 * B.X.card - 1 → HasPath G u v (3 + 2 * m) by
        have hm : l = 3 + 2 * ((l - 3) / 2) := by omega
        rw [hm]; exact this ((l - 3) / 2) (by omega)
      intro m
      induction m with
      | zero => intro _; exact hbase
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep : 3 + 2 * (m + 1) = (3 + 2 * m) + 2 := by omega
        rw [hstep]
        exact asym_dfly_step B hab hdegX hdegY (Or.inr (Or.inl ⟨hu, hv, by omega, by omega, by omega⟩)) hprev
    have hYY : ∀ u ∈ B.Y, ∀ v ∈ B.Y, u ≠ v → ∀ l, 2 ≤ l → l ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → l % 2 = 0 → HasPath G u v l := by
      intro u hu v hv huv l hl2 hlmax hpar
      have hbase := asym_dfly_base_same Bswap hdegY hdegX hb4 ha4 hu hv huv
      by_cases hl2_eq : l = 2
      · exact hl2_eq ▸ hbase.1
      · suffices ∀ m : ℕ, 4 + 2 * m ≤ min (2 * B.X.card) (2 * B.Y.card - 2) → HasPath G u v (4 + 2 * m) by
          have hm : l = 4 + 2 * ((l - 4) / 2) := by omega
          rw [hm]; exact this ((l - 4) / 2) (by omega)
        intro m
        induction m with
        | zero => intro _; exact hbase.2
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hstep : 4 + 2 * (m + 1) = (4 + 2 * m) + 2 := by omega
          rw [hstep]
          exact asym_dfly_step B hab hdegX hdegY (Or.inr (Or.inr ⟨hu, hv, by omega, by omega, by omega⟩)) hprev
    exact ⟨hXX, hXY, fun u hu v hv l hl3 hlmax hpar => hrev (hXY v hv u hu l hl3 hlmax hpar), hYY⟩

end GraphLib


namespace OddCycleLibD1

open SimpleGraph Finset

private lemma fin_val_zero {L : ℕ} [NeZero L] : (0 : Fin L).val = 0 := Nat.zero_mod L

/- ### Section 1: Minimal Cycle-from-List Helpers -/

private theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private theorem cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V} {U : Set V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hmem : ∀ x ∈ vs, x ∈ U)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < vs.length), G.Adj vs[i] vs[i + 1])
    (hwrap : G.Adj vs[vs.length - 1] vs[0]) :
    cycleGraph vs.length ⊑ G.induce U := by
  have hne : NeZero vs.length := ⟨by omega⟩
  let g : Fin vs.length → ↑U := fun i => ⟨vs[i.val], hmem vs[i.val] (List.getElem_mem _)⟩
  apply cycleGraph_of_fin_adj hlen g
  · intro a b hab
    have hval : vs[a.val] = vs[b.val] := congrArg Subtype.val hab
    have hidx : a.val = b.val := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext hidx
  · intro i
    show G.Adj vs[i.val] vs[(i + 1).val]
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        exact Nat.mod_eq_of_lt hlt
      simp only [hadd]
      exact hchain i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        have : i.val + 1 = vs.length := by omega
        rw [this, Nat.mod_self]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]
      exact hwrap

private lemma mod_eq_cancel_add {L a i j : ℕ} (hi : i < L) (hj : j < L)
    (h : (a + i) % L = (a + j) % L) : i = j := by
  have hme : i ≡ j [MOD L] := Nat.ModEq.add_left_cancel' a h
  have hmod : i % L = j % L := hme
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

private def cycArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) : List V :=
  (List.range len).map (fun i => f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

private lemma cycArc_length {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) :
    (cycArc f a len).length = len := by simp [cycArc]

private lemma cycArc_getElem {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len i : ℕ)
    (hi : i < (cycArc f a len).length) :
    (cycArc f a len)[i] = f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simp [cycArc]

private lemma cycArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) (hlen : len ≤ L) :
    (cycArc f a len).Nodup := by
  rw [cycArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact mod_eq_cancel_add (by omega) (by omega) (congrArg Fin.val (f.injective heq))

private lemma cycArc_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L ↪ V) (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (a len : ℕ) :
    (cycArc f a len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [cycArc_length] at hi
  simp only [cycArc_getElem]
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [← hnext]
  exact hadj _

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := hl (l.length - 1 - (i + 1)) (by omega)
  have h2 := h1.symm
  have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  convert h2 using 2; omega

private lemma isChain_append {V : Type*} {G : SimpleGraph V} (A B : List V)
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hlink : ∀ (hneA : A ≠ []) (hneB : B ≠ []), G.Adj (A.getLast hneA) (B.head hneB)) :
    (A ++ B).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hA hB ⊢
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hA i h1
  · by_cases h2 : i < A.length
    · have hiA : i = A.length - 1 := by omega
      have hiB : i + 1 - A.length = 0 := by omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hneA : A ≠ [] := by intro h; simp [h] at h2
      have hneB : B ≠ [] := by intro h; simp [h] at hi; omega
      have hL1 : A[i] = A.getLast hneA := by simp only [hiA]; exact (List.getLast_eq_getElem hneA).symm
      have hH2 : B[i + 1 - A.length] = B.head hneB := by simp only [hiB]; exact (List.head_eq_getElem_zero hneB).symm
      rw [hL1, hH2]
      exact hlink hneA hneB
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have : i + 1 - A.length = (i - A.length) + 1 := by omega
      simp only [this]
      exact hB (i - A.length) (by omega)

/-- Convert `Fin L ↪ V` to `ZMod L ↪ V` and back. -/
private def finToZModEmb {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) : ZMod L ↪ V :=
  ⟨fun z => f ⟨z.val, ZMod.val_lt z⟩, fun a b h => by
    have hv : a.val = b.val := congrArg Fin.val (f.injective h)
    exact (ZMod.val_injective L) hv⟩

private lemma finToZModEmb_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L ↪ V) (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (z : ZMod L) :
    G.Adj (finToZModEmb f z) (finToZModEmb f (z + 1)) := by
  show G.Adj (f ⟨z.val, ZMod.val_lt z⟩) (f ⟨(z + 1).val, ZMod.val_lt (z + 1)⟩)
  have hnext : (⟨z.val, ZMod.val_lt z⟩ : Fin L) + 1 = ⟨(z + 1).val, ZMod.val_lt (z + 1)⟩ := by
    apply Fin.ext
    dsimp only
    rw [Fin.val_add, Fin.val_one', ZMod.val_add, ZMod.val_one'' (by omega : L ≠ 1)]
    have h1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    dsimp only; rw [h1]
  rw [← hnext]
  exact hadj _

private def zmodToFinEmb {V : Type*} {L : ℕ} [NeZero L] (fz : ZMod L ↪ V) : Fin L ↪ V :=
  ⟨fun i => fz (i.val : ZMod L), fun a b h => by
    have h1 : (a.val : ZMod L) = (b.val : ZMod L) := fz.injective h
    have h2 : (a.val : ZMod L).val = (b.val : ZMod L).val := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at h2
    exact Fin.ext h2⟩

private lemma zmodToFinEmb_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (fz : ZMod L ↪ V) (hadj : ∀ z : ZMod L, G.Adj (fz z) (fz (z + 1))) (j : Fin L) :
    G.Adj (zmodToFinEmb fz j) (zmodToFinEmb fz (j + 1)) := by
  show G.Adj (fz (j.val : ZMod L)) (fz ((j + 1).val : ZMod L))
  have hnext : ((j + 1).val : ZMod L) = (j.val : ZMod L) + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  rw [hnext]
  exact hadj _

/- ### Section 2: Degree Bound `e(O) <= k * L` -/

private lemma odd_cycle_of_even_chord {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (x : Fin L) (d : ℕ) (hd_lo : 2 ≤ d) (hd_hi : d ≤ L - 3)
    (hch : G.Adj (f x) (f ⟨(x.val + d) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (d + 1) ⊑ G.induce U := by
  let vs := cycArc f x.val (d + 1)
  have hlen : vs.length = d + 1 := cycArc_length f x.val (d + 1)
  have hnodup : vs.Nodup := cycArc_nodup f x.val (d + 1) (by omega)
  have hvs_mem : ∀ v ∈ vs, v ∈ U := by
    intro v hv
    simp only [vs, cycArc, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact hmem _
  have hch_vs := List.isChain_iff_getElem.mp (cycArc_chain (by omega) f hadj x.val (d + 1))
  have hwrap : G.Adj vs[vs.length - 1] vs[0] := by
    simp only [vs, cycArc_length, cycArc_getElem, Nat.add_zero]
    have h0 : (⟨x.val % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = x := by
      apply Fin.ext; exact Nat.mod_eq_of_lt x.isLt
    have hd1 : d + 1 - 1 = d := by omega
    simp only [h0, hd1]
    exact hch.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem hch_vs hwrap
  rwa [hlen] at hcyc

/-- Degree bound: every vertex of a shortest odd cycle `O` of odd length `L >= 2*k + 3` has
`<= 2*k` neighbors on `O`, so `|{(x, y) : G.Adj (f x) (f y)}| <= 2 * k * L`. -/
theorem cycle_chord_deg_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {k L : ℕ} [NeZero L]
    (hk : 2 ≤ k) (hL_odd : Odd L) (hL_ge : 2 * k + 3 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U)) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤ 2 * k * L := by
  have hfib : ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card =
      ∑ x : Fin L, ((Finset.univ : Finset (Fin L)).filter (fun y => G.Adj (f x) (f y))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1; ext x; rw [Finset.card_filter]
  rw [hfib]
  calc ∑ x : Fin L, ((Finset.univ : Finset (Fin L)).filter (fun y => G.Adj (f x) (f y))).card
      ≤ ∑ _x : Fin L, 2 * k := by
        apply Finset.sum_le_sum
        intro x _
        let N := (Finset.univ : Finset (Fin L)).filter (fun y => G.Adj (f x) (f y))
        let Allowed := ({1, L - 1} : Finset ℕ) ∪
          ((Finset.range (k - 1)).image (fun i => 2 * i + 2)) ∪
          ((Finset.range (k - 1)).image (fun i => L - 2 * k + 2 * i + 2))
        have hmaps : Set.MapsTo (fun y : Fin L => (y - x).val) (N : Set (Fin L)) (Allowed : Set ℕ) := by
          intro y hy
          simp only [Finset.mem_coe, N, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hne : y ≠ x := fun h => by subst h; exact G.loopless.irrefl _ hy
          have hd_pos : 0 < (y - x).val := by
            by_contra h0
            have : y - x = 0 := Fin.ext (by rw [fin_val_zero]; omega)
            exact hne (sub_eq_zero.mp this)
          have hd_lt : (y - x).val < L := (y - x).isLt
          have hxy : y = ⟨(x.val + (y - x).val) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            apply Fin.ext
            have hadd : (x + (y - x)).val = (x.val + (y - x).val) % L := Fin.val_add _ _
            rwa [add_sub_cancel] at hadd
          have hch1 : G.Adj (f x) (f ⟨(x.val + (y - x).val) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
            rwa [← hxy]
          have hpos2 : 0 < (x - y).val := by
            by_contra h0
            have : x - y = 0 := Fin.ext (by rw [fin_val_zero]; omega)
            exact hne (sub_eq_zero.mp this).symm
          have hyx_val : (x - y).val = L - (y - x).val := by
            have hadd : ((y - x) + (x - y)).val = ((y - x).val + (x - y).val) % L := Fin.val_add _ _
            have h0 : (y - x) + (x - y) = 0 := by abel
            rw [h0, fin_val_zero] at hadd
            have hlt2 := (x - y).isLt
            have hdm := (Nat.div_add_mod ((y - x).val + (x - y).val) L).symm
            have hq1 : ((y - x).val + (x - y).val) / L = 1 := by nlinarith
            rw [hq1, mul_one, ← hadd, add_zero] at hdm
            omega
          have hyx_eq : x = ⟨(y.val + (L - (y - x).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            apply Fin.ext
            have hadd : (y + (x - y)).val = (y.val + (x - y).val) % L := Fin.val_add _ _
            rw [add_sub_cancel, hyx_val] at hadd
            exact hadd
          have hch2 : G.Adj (f y) (f ⟨(y.val + (L - (y - x).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
            rw [← hyx_eq]; exact hy.symm
          rcases hL_odd with ⟨m, hmL⟩
          let d := (y - x).val
          simp only [Finset.mem_coe, Allowed, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_range]
          by_cases h1 : d = 1
          · left; left; left; exact h1
          · by_cases hL1 : d = L - 1
            · left; left; right; exact hL1
            · by_cases hev : d % 2 = 0
              · by_cases hbig : 2 * k ≤ d
                · exfalso
                  have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj x d (by omega) (by omega) hch1
                  exact hno (d + 1) ⟨d / 2, by omega⟩ (by omega) (by omega) hcyc
                · left; right; exact ⟨d / 2 - 1, by omega, by omega⟩
              · by_cases hsmall : d ≤ L - 2 * k
                · exfalso
                  have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj y (L - d) (by omega) (by omega) hch2
                  exact hno (L - d + 1) ⟨(L - d) / 2, by omega⟩ (by omega) (by omega) hcyc
                · right; exact ⟨(d - (L - 2 * k + 2)) / 2, by omega, by omega⟩
        have hinj : Set.InjOn (fun y : Fin L => (y - x).val) (N : Set (Fin L)) := by
          intro a _ b _ hab
          have : a - x = b - x := Fin.ext hab
          exact sub_left_inj.mp this
        have hcard_All : Allowed.card ≤ 2 * k := by
          have h1 : ({1, L - 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
          have h2 : ((Finset.range (k - 1)).image (fun i => 2 * i + 2)).card ≤ k - 1 :=
            le_trans Finset.card_image_le (by simp)
          have h3 : ((Finset.range (k - 1)).image (fun i => L - 2 * k + 2 * i + 2)).card ≤ k - 1 :=
            le_trans Finset.card_image_le (by simp)
          have hu1 := Finset.card_union_le ({1, L - 1} : Finset ℕ) ((Finset.range (k - 1)).image (fun i => 2 * i + 2))
          have hu2 := Finset.card_union_le
            (({1, L - 1} : Finset ℕ) ∪ (Finset.range (k - 1)).image (fun i => 2 * i + 2))
            ((Finset.range (k - 1)).image (fun i => L - 2 * k + 2 * i + 2))
          dsimp only [Allowed]
          omega
        exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) hcard_All
    _ = 2 * k * L := by simp [Nat.mul_comm]

/- ### Section 3: Explicit `C_{L-2}` Obstructions (Gap-2, 2-Chord Crossing, 4-Chord Switch) -/

private lemma gap2_pair_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (x y : Fin L) (hd_lo : 2 ≤ (y - x).val) (hd_hi : (y - x).val ≤ L - 2)
    (hx : G.Adj (f x) (f (x + 2))) (hy : G.Adj (f y) (f (y + 2))) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let d := (y - x).val
  let g : Fin L ↪ V := ⟨fun i => f (x + i), fun a b h => add_left_cancel (f.injective h)⟩
  have hg_mem : ∀ j, g j ∈ U := fun j => hmem _
  have hg_adj : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j; show G.Adj (f (x + j)) (f (x + (j + 1)))
    rw [← add_assoc]; exact hadj (x + j)
  have hg_02 : G.Adj (g ⟨0, by omega⟩) (g ⟨2, by omega⟩) := by
    show G.Adj (f (x + ⟨0, by omega⟩)) (f (x + ⟨2, by omega⟩))
    have h0 : x + (⟨0, by omega⟩ : Fin L) = x := by apply Fin.ext; simp
    have h2 : x + (⟨2, by omega⟩ : Fin L) = x + 2 := by
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 2 < L)]
    rw [h0, h2]; exact hx
  have hg_d2 : G.Adj (g ⟨d, by omega⟩) (g ⟨(d + 2) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    show G.Adj (f (x + ⟨d, by omega⟩)) (f (x + ⟨(d + 2) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    have hd_eq : x + (⟨d, by omega⟩ : Fin L) = y := by
      have : (⟨d, by omega⟩ : Fin L) = y - x := Fin.ext rfl
      rw [this, add_sub_cancel]
    have hd2_eq : x + (⟨(d + 2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = y + 2 := by
      have h1 : (⟨(d + 2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = (y - x) + 2 := by
        apply Fin.ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < L), d]
      rw [h1]; abel
    rw [hd_eq, hd2_eq]; exact hy
  let A1 := cycArc g 2 (d - 1)
  let A2 := cycArc g (d + 2) (L - d - 1)
  let vs := A1 ++ A2
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append]
    refine ⟨cycArc_nodup g 2 (d - 1) (by omega), cycArc_nodup g (d + 2) (L - d - 1) (by omega), ?_⟩
    intro u hu v hv huv
    subst huv
    simp only [A1, A2, cycArc, List.mem_map, List.mem_range] at hu hv
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, heq⟩ := hv
    have hv_eq : (d + 2 + j) % L = (2 + i) % L := congrArg Fin.val (g.injective heq)
    rw [Nat.mod_eq_of_lt (by omega : 2 + i < L)] at hv_eq
    by_cases hlt : d + 2 + j < L
    · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
    · have hmod : (d + 2 + j) % L = d + 2 + j - L := by
        have h3 : d + 2 + j = L + (d + 2 + j - L) := by omega
        conv_lhs => rw [h3]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv_eq; omega
  have hvs_mem : ∀ v ∈ vs, v ∈ U := by
    intro v hv
    simp only [vs, List.mem_append, A1, A2, cycArc, List.mem_map] at hv
    rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hg_mem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this; omega
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this; omega
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append A1 A2 (cycArc_chain (by omega) g hg_adj _ _) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [A1, A2, cycArc_length, cycArc_getElem, Nat.add_zero]
    have h1eq : (⟨(2 + (d - 1 - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨d, by omega⟩ := by
      apply Fin.ext; simp only [show 2 + (d - 1 - 1) = d by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1eq]; exact hg_d2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hA1_ne _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hA2_ne, List.head_append_of_ne_nil hA1_ne]
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [A1, A2, cycArc_length, cycArc_getElem, Nat.add_zero]
    have h1eq : (⟨(d + 2 + (L - d - 1 - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨0, by omega⟩ := by
      apply Fin.ext; simp only [show d + 2 + (L - d - 1 - 1) = L by omega, Nat.mod_self]
    have h2eq : (⟨2 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨2, by omega⟩ := by
      apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
    rw [h1eq, h2eq]; exact hg_02
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma card_gap2_le_two {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U)) :
    ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj (f x) (f (x + 2)))).card ≤ 2 := by
  let S := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj (f x) (f (x + 2)))
  by_contra hgt
  push Not at hgt
  change 2 < S.card at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h2 : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have h1 : 1 ≤ ((S.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb']; omega
    obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    exact ⟨a, ha, b, (Finset.mem_erase.mp hb').2, c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2,
      (Finset.mem_erase.mp hb').1.symm, (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1.symm,
      (Finset.mem_erase.mp hc').1.symm⟩
  have hclose : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (y - x).val = 1 ∨ (y - x).val = L - 1 := by
    intro x hx y hy hne
    have hpos : 0 < (y - x).val := by
      by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
    have hlt := (y - x).isLt
    by_contra hbad
    exact hno (gap2_pair_cycle hL f hmem hadj x y (by omega) (by omega)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have h1 := hclose a ha b hb hab
  have h2 := hclose a ha c hc hac
  have h3 := hclose b hb c hc hbc
  have hcb_eq : c - b = (c - a) - (b - a) := by abel
  have hval_cb : (c - b).val = ((c - a).val + L - (b - a).val) % L := by
    rw [hcb_eq, Fin.val_sub]
    have := (b - a).isLt
    have := (c - a).isLt
    congr 1; omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have : (c - b).val = 0 := by rw [hval_cb, h1, h2]; simp [show 1 + L - 1 = L by omega]
    omega
  · have : (c - b).val = L - 2 := by
      rw [hval_cb, h1, h2, show L - 1 + L - 1 = L + (L - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (c - b).val = 2 := by
      rw [hval_cb, h1, h2, show 1 + L - (L - 1) = 2 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (c - b).val = 0 := by rw [hval_cb, h1, h2]; simp [show L - 1 + L - (L - 1) = L by omega]
    omega

private lemma two_chord_crossing_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (g1 a b : ℕ) (hab : a + b = 4) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hg_lo : a < g1) (hg_hi : g1 + b < L)
    (he1 : G.Adj (f ⟨0, by omega⟩) (f ⟨g1, by omega⟩))
    (he2 : G.Adj (f ⟨a, by omega⟩) (f ⟨g1 + b, by omega⟩)) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let A1 := (cycArc f a (g1 - a + 1)).reverse
  let A2 := cycArc f (g1 + b) (L - g1 - b + 1)
  let vs := A1 ++ A2
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (cycArc_nodup f a (g1 - a + 1) (by omega)),
            cycArc_nodup f (g1 + b) (L - g1 - b + 1) (by omega), ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [A1, A2, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, heq⟩ := hy
    have hv : (g1 + b + j) % L = (a + i) % L := congrArg Fin.val (f.injective heq)
    rw [Nat.mod_eq_of_lt (by omega : a + i < L)] at hv
    by_cases hlt : g1 + b + j < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hmod : (g1 + b + j) % L = g1 + b + j - L := by
        have h3 : g1 + b + j = L + (g1 + b + j - L) := by omega
        conv_lhs => rw [h3]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega
  have hvs_mem : ∀ x ∈ vs, x ∈ U := by
    intro x hx
    simp only [vs, List.mem_append, A1, A2, List.mem_reverse, cycArc, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this
  have hA1_head : A1.head hA1_ne = f ⟨g1, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show a + (g1 - a + 1 - 1 - 0) = g1 by omega, Nat.mod_eq_of_lt (by omega : g1 < L)]
  have hA1_last : A1.getLast hA1_ne = f ⟨a, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show g1 - a + 1 - 1 - (g1 - a + 1 - 1) = 0 by omega, Nat.add_zero, Nat.mod_eq_of_lt (by omega : a < L)]
  have hA2_head : A2.head hA2_ne = f ⟨g1 + b, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, cycArc_getElem, Nat.add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA2_last : A2.getLast hA2_ne = f ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show g1 + b + (L - g1 - b + 1 - 1) = L by omega, Nat.mod_self]
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append A1 A2
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
      (cycArc_chain (by omega) f hadj _ _)
    intro _ _; rw [hA1_last, hA2_head]; exact he2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hA1_ne _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hA2_ne, List.head_append_of_ne_nil hA1_ne, hA2_last, hA1_head]
    exact he1
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma four_chord_switch_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 11 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (a1 b1 a2 b2 u2 v1 v2 : ℕ)
    (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2)
    (hsum : a1 + b1 + a2 + b2 = 6)
    (hord1 : a1 ≤ u2) (hord2 : u2 + a2 + b1 ≤ v1) (hord3 : v1 + b2 ≤ v2) (hord4 : v2 ≤ L)
    (hc1_out : G.Adj (f ⟨0, by omega⟩) (f ⟨v1, by omega⟩))
    (hc1_in : G.Adj (f ⟨a1, by omega⟩) (f ⟨v1 - b1, by omega⟩))
    (hc2_out : G.Adj (f ⟨u2, by omega⟩) (f ⟨v2 % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    (hc2_in : G.Adj (f ⟨u2 + a2, by omega⟩) (f ⟨v2 - b2, by omega⟩)) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let A1 := (cycArc f (u2 + a2) ((v1 - b1) - (u2 + a2) + 1)).reverse
  let A2 := (cycArc f v1 ((v2 - b2) - v1 + 1)).reverse
  let A3 := (cycArc f v2 (L - v2 + 1)).reverse
  let A4 := (cycArc f a1 (u2 - a1 + 1)).reverse
  let vs := (A1 ++ A2) ++ (A3 ++ A4)
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, A3, A4, cycArc_length]; omega
  have hA1_mem : ∀ x ∈ A1, ∃ (t : ℕ) (ht : t < L), u2 + a2 ≤ t ∧ t ≤ v1 - b1 ∧ x = f ⟨t, ht⟩ := by
    intro x hx
    simp only [A1, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨u2 + a2 + i, by omega, by omega, by omega, ?_⟩
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA2_mem : ∀ x ∈ A2, ∃ (t : ℕ) (ht : t < L), v1 ≤ t ∧ t ≤ v2 - b2 ∧ x = f ⟨t, ht⟩ := by
    intro x hx
    simp only [A2, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨v1 + i, by omega, by omega, by omega, ?_⟩
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA3_mem : ∀ x ∈ A3, x = f ⟨0, by omega⟩ ∨ ∃ (t : ℕ) (ht : t < L), v2 ≤ t ∧ x = f ⟨t, ht⟩ := by
    intro x hx
    simp only [A3, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    by_cases hlast : v2 + i = L
    · left; congr 1; apply Fin.ext; simp only [hlast, Nat.mod_self]
    · right; refine ⟨v2 + i, by omega, by omega, ?_⟩
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA4_mem : ∀ x ∈ A4, ∃ (t : ℕ) (ht : t < L), a1 ≤ t ∧ t ≤ u2 ∧ x = f ⟨t, ht⟩ := by
    intro x hx
    simp only [A4, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨a1 + i, by omega, by omega, by omega, ?_⟩
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hnodup : vs.Nodup := by
    simp only [vs]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_reverse.mpr (cycArc_nodup f _ _ (by omega)),
             List.nodup_reverse.mpr (cycArc_nodup f _ _ (by omega)), ?_⟩,
            ⟨List.nodup_reverse.mpr (cycArc_nodup f _ _ (by omega)),
             List.nodup_reverse.mpr (cycArc_nodup f _ _ (by omega)), ?_⟩, ?_⟩
    · intro x hx y hy hxy; subst hxy
      obtain ⟨t1, _, _, _, heq1⟩ := hA1_mem x hx
      obtain ⟨t2, _, _, _, heq2⟩ := hA2_mem x hy
      have := congrArg Fin.val (f.injective (heq1.symm.trans heq2)); dsimp only at this; omega
    · intro x hx y hy hxy; subst hxy
      obtain ⟨t4, _, _, _, heq4⟩ := hA4_mem x hy
      rcases hA3_mem x hx with heq3 | ⟨t3, _, _, heq3⟩
      · have := congrArg Fin.val (f.injective (heq3.symm.trans heq4)); dsimp only at this; omega
      · have := congrArg Fin.val (f.injective (heq3.symm.trans heq4)); dsimp only at this; omega
    · intro x hx y hy hxy; subst hxy
      rw [List.mem_append] at hx hy
      rcases hx with hx1 | hx2 <;> rcases hy with hy3 | hy4
      · obtain ⟨t1, _, _, _, heq1⟩ := hA1_mem x hx1
        rcases hA3_mem x hy3 with heq3 | ⟨t3, _, _, heq3⟩
        · have := congrArg Fin.val (f.injective (heq1.symm.trans heq3)); dsimp only at this; omega
        · have := congrArg Fin.val (f.injective (heq1.symm.trans heq3)); dsimp only at this; omega
      · obtain ⟨t1, _, _, _, heq1⟩ := hA1_mem x hx1
        obtain ⟨t4, _, _, _, heq4⟩ := hA4_mem x hy4
        have := congrArg Fin.val (f.injective (heq1.symm.trans heq4)); dsimp only at this; omega
      · obtain ⟨t2, _, _, _, heq2⟩ := hA2_mem x hx2
        rcases hA3_mem x hy3 with heq3 | ⟨t3, _, _, heq3⟩
        · have := congrArg Fin.val (f.injective (heq2.symm.trans heq3)); dsimp only at this; omega
        · have := congrArg Fin.val (f.injective (heq2.symm.trans heq3)); dsimp only at this; omega
      · obtain ⟨t2, _, _, _, heq2⟩ := hA2_mem x hx2
        obtain ⟨t4, _, _, _, heq4⟩ := hA4_mem x hy4
        have := congrArg Fin.val (f.injective (heq2.symm.trans heq4)); dsimp only at this; omega
  have hvs_mem : ∀ x ∈ vs, x ∈ U := by
    intro x hx
    simp only [vs, List.mem_append, A1, A2, A3, A4, List.mem_reverse, cycArc, List.mem_map] at hx
    rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> exact hmem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this
  have hA3_ne : A3 ≠ [] := by intro h; have := congrArg List.length h; simp [A3, cycArc_length] at this
  have hA4_ne : A4 ≠ [] := by intro h; have := congrArg List.length h; simp [A4, cycArc_length] at this
  have hA1_head : A1.head hA1_ne = f ⟨v1 - b1, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show u2 + a2 + (v1 - b1 - (u2 + a2) + 1 - 1 - 0) = v1 - b1 by omega,
      Nat.mod_eq_of_lt (by omega : v1 - b1 < L)]
  have hA1_last : A1.getLast hA1_ne = f ⟨u2 + a2, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show v1 - b1 - (u2 + a2) + 1 - 1 - (v1 - b1 - (u2 + a2) + 1 - 1) = 0 by omega,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega : u2 + a2 < L)]
  have hA2_head : A2.head hA2_ne = f ⟨v2 - b2, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show v1 + (v2 - b2 - v1 + 1 - 1 - 0) = v2 - b2 by omega,
      Nat.mod_eq_of_lt (by omega : v2 - b2 < L)]
  have hA2_last : A2.getLast hA2_ne = f ⟨v1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show v2 - b2 - v1 + 1 - 1 - (v2 - b2 - v1 + 1 - 1) = 0 by omega,
      Nat.add_zero, Nat.mod_eq_of_lt (by omega : v1 < L)]
  have hA3_head : A3.head hA3_ne = f ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A3, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show v2 + (L - v2 + 1 - 1 - 0) = L by omega, Nat.mod_self]
  have hA3_last : A3.getLast hA3_ne = f ⟨v2 % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A3, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show L - v2 + 1 - 1 - (L - v2 + 1 - 1) = 0 by omega, Nat.add_zero]
  have hA4_head : A4.head hA4_ne = f ⟨u2, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A4, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show a1 + (u2 - a1 + 1 - 1 - 0) = u2 by omega, Nat.mod_eq_of_lt (by omega : u2 < L)]
  have hA4_last : A4.getLast hA4_ne = f ⟨a1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A4, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    simp only [show u2 - a1 + 1 - 1 - (u2 - a1 + 1 - 1) = 0 by omega, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : a1 < L)]
  have hch12 : (A1 ++ A2).IsChain G.Adj := by
    apply isChain_append A1 A2
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
    intro _ _; rw [hA1_last, hA2_head]; exact hc2_in
  have hch34 : (A3 ++ A4).IsChain G.Adj := by
    apply isChain_append A3 A4
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
      (isChain_reverse_symm (cycArc_chain (by omega) f hadj _ _))
    intro _ _; rw [hA3_last, hA4_head]; exact hc2_out.symm
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (A1 ++ A2) (A3 ++ A4) hch12 hch34
    intro _ _
    rw [List.getLast_append_of_ne_nil _ hA2_ne, List.head_append_of_ne_nil hA3_ne, hA2_last, hA3_head]
    exact hc1_out.symm
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have h12_ne : A1 ++ A2 ≠ [] := List.append_ne_nil_of_left_ne_nil hA1_ne _
    have h34_ne : A3 ++ A4 ≠ [] := List.append_ne_nil_of_left_ne_nil hA3_ne _
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil h12_ne _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ h34_ne, List.getLast_append_of_ne_nil _ hA4_ne,
        List.head_append_of_ne_nil h12_ne, List.head_append_of_ne_nil hA1_ne, hA4_last, hA1_head]
    exact hc1_in
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

/- ### Section 4: `ZMod L` Chord Algebra + 10-Line Local Discharging -/

private lemma zmod_two_mul_inv2 {L : ℕ} [NeZero L] (hL_odd : Odd L) :
    ∃ inv2 : ZMod L, (2 : ZMod L) * inv2 = 1 := by
  rcases hL_odd with ⟨m, hm⟩
  refine ⟨((m + 1 : ℕ) : ZMod L), ?_⟩
  have h1 : (2 : ZMod L) * ((m + 1 : ℕ) : ZMod L) = ((L + 1 : ℕ) : ZMod L) := by
    push_cast; norm_cast; congr 1; omega
  rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- Predicate on `ZMod L`: chord of sum `s` and gap `g` exists using inverse `inv2` of `2`. -/
private abbrev hasChZ {V : Type*} (G : SimpleGraph V) {L : ℕ} (fz : ZMod L ↪ V)
    (inv2 s : ZMod L) (g : ℕ) : Prop :=
  G.Adj (fz (inv2 * (s - (g : ZMod L)))) (fz (inv2 * (s - (g : ZMod L)) + (g : ZMod L)))

private lemma d1_cross_zmod {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (fz : ZMod L ↪ V) (hmem : ∀ z, fz z ∈ U) (hadj : ∀ z, G.Adj (fz z) (fz (z + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (inv2 : ZMod L) (h2inv : (2 : ZMod L) * inv2 = 1)
    (s : ZMod L) (g1 g2 : ℕ)
    (hg1_lo : 4 ≤ g1) (hg1_hi : g1 ≤ L - 4) (hg2_lo : 4 ≤ g2) (hg2_hi : g2 ≤ L - 4)
    (hdiff : g2 = g1 ∨ g2 = g1 + 2 ∨ g1 = g2 + 2)
    (hc1 : hasChZ G fz inv2 s g1) (hc2 : hasChZ G fz inv2 (s + 4) g2) : False := by
  let x1 : ZMod L := inv2 * (s - (g1 : ZMod L))
  let fxz : ZMod L ↪ V := ⟨fun z => fz (x1 + z), fun a b h => add_left_cancel (fz.injective h)⟩
  let fx : Fin L ↪ V := zmodToFinEmb fxz
  have hfx_mem : ∀ j, fx j ∈ U := fun j => hmem _
  have hfx_adj : ∀ j, G.Adj (fx j) (fx (j + 1)) := by
    apply zmodToFinEmb_adj (by omega) fxz
    intro z; show G.Adj (fz (x1 + z)) (fz (x1 + (z + 1)))
    rw [← add_assoc]; exact hadj (x1 + z)
  have hx1_eq : (2 : ZMod L) * x1 + (g1 : ZMod L) = s := by
    dsimp only [x1]
    calc (2 : ZMod L) * (inv2 * (s - (g1 : ZMod L))) + (g1 : ZMod L)
        = ((2 : ZMod L) * inv2) * (s - (g1 : ZMod L)) + (g1 : ZMod L) := by ring
      _ = s := by rw [h2inv]; ring
  have hfg1 : G.Adj (fx ⟨0, by omega⟩) (fx ⟨g1, by omega⟩) := by
    show G.Adj (fz (x1 + ((0 : ℕ) : ZMod L))) (fz (x1 + (g1 : ZMod L)))
    simpa [x1] using hc1
  have hcheck : ∀ (a b : ℕ), a + b = 4 → 1 ≤ a → 1 ≤ b → g1 + b = a + g2 →
      a < g1 → g1 + b < L → False := by
    intro a b hab ha1 hb1 hgb hal hbl
    have hstart2 : inv2 * (s + 4 - (g2 : ZMod L)) = x1 + (a : ZMod L) := by
      have hcast : (2 : ZMod L) * (a : ZMod L) + (g2 : ZMod L) = (g1 : ZMod L) + 4 := by
        have hnat : 2 * a + g2 = g1 + 4 := by omega
        have := congrArg (Nat.cast (R := ZMod L)) hnat
        push_cast at this; exact this
      calc inv2 * (s + 4 - (g2 : ZMod L))
          = inv2 * (((2 : ZMod L) * x1 + (g1 : ZMod L)) + 4 - (g2 : ZMod L)) := by rw [hx1_eq]
        _ = inv2 * ((2 : ZMod L) * x1 + ((g1 : ZMod L) + 4) - (g2 : ZMod L)) := by ring
        _ = inv2 * ((2 : ZMod L) * x1 + ((2 : ZMod L) * (a : ZMod L) + (g2 : ZMod L)) - (g2 : ZMod L)) := by
            rw [← hcast]
        _ = ((2 : ZMod L) * inv2) * (x1 + (a : ZMod L)) := by ring
        _ = x1 + (a : ZMod L) := by rw [h2inv, one_mul]
    have hfg2 : G.Adj (fx ⟨a, by omega⟩) (fx ⟨g1 + b, by omega⟩) := by
      show G.Adj (fz (x1 + (a : ZMod L))) (fz (x1 + ((g1 + b : ℕ) : ZMod L)))
      have hcast2 : ((g1 + b : ℕ) : ZMod L) = (a : ZMod L) + (g2 : ZMod L) := by
        rw [hgb, Nat.cast_add]
      rw [hcast2, ← add_assoc, ← hstart2]
      exact hc2
    exact hno (two_chord_crossing_cycle (by omega) fx hfx_mem hfx_adj g1 a b hab ha1 hb1 hal hbl hfg1 hfg2)
  rcases hdiff with rfl | rfl | rfl
  · exact hcheck 2 2 rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hcheck 1 3 rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hcheck 3 1 rfl (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma d1_4ch_zmod {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (fz : ZMod L ↪ V) (hmem : ∀ z, fz z ∈ U) (hadj : ∀ z, G.Adj (fz z) (fz (z + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (inv2 : ZMod L) (h2inv : (2 : ZMod L) * inv2 = 1)
    (s1 : ZMod L) (g g1 : ℕ)
    (hg_lo : 4 ≤ g) (hg_hi : g ≤ L - 8)
    (hg1 : g1 = g ∨ g1 = g + 2)
    (hc_in1 : hasChZ G fz inv2 s1 g1) (hc_out1 : hasChZ G fz inv2 s1 (g1 + 2))
    (hc_in2 : hasChZ G fz inv2 (s1 + 8) g) (hc_out2 : hasChZ G fz inv2 (s1 + 8) (g + 4)) : False := by
  let u1 : ZMod L := inv2 * (s1 - ((g1 + 2 : ℕ) : ZMod L))
  let fxz : ZMod L ↪ V := ⟨fun z => fz (u1 + z), fun a b h => add_left_cancel (fz.injective h)⟩
  let fx : Fin L ↪ V := zmodToFinEmb fxz
  have hfx_mem : ∀ j, fx j ∈ U := fun j => hmem _
  have hfx_adj : ∀ j, G.Adj (fx j) (fx (j + 1)) := by
    apply zmodToFinEmb_adj (by omega) fxz
    intro z; show G.Adj (fz (u1 + z)) (fz (u1 + (z + 1)))
    rw [← add_assoc]; exact hadj (u1 + z)
  have hu1_eq : (2 : ZMod L) * u1 + ((g1 + 2 : ℕ) : ZMod L) = s1 := by
    dsimp only [u1]
    calc (2 : ZMod L) * (inv2 * (s1 - ((g1 + 2 : ℕ) : ZMod L))) + ((g1 + 2 : ℕ) : ZMod L)
        = ((2 : ZMod L) * inv2) * (s1 - ((g1 + 2 : ℕ) : ZMod L)) + ((g1 + 2 : ℕ) : ZMod L) := by ring
      _ = s1 := by rw [h2inv]; ring
  -- Helper: recover edge in fx from hasChZ
  have hmk : ∀ (s : ZMod L) (g' p q : ℕ) (hp : p < L) (hq : q ≤ L),
      q = p + g' → (2 : ZMod L) * (u1 + (p : ZMod L)) + (g' : ZMod L) = s →
      hasChZ G fz inv2 s g' →
      G.Adj (fx ⟨p, hp⟩) (fx ⟨q % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    intro s g' p q hp hq hqp h2eq hch
    have hst : inv2 * (s - (g' : ZMod L)) = u1 + (p : ZMod L) := by
      calc inv2 * (s - (g' : ZMod L))
          = inv2 * (((2 : ZMod L) * (u1 + (p : ZMod L)) + (g' : ZMod L)) - (g' : ZMod L)) := by rw [h2eq]
        _ = ((2 : ZMod L) * inv2) * (u1 + (p : ZMod L)) := by ring
        _ = u1 + (p : ZMod L) := by rw [h2inv, one_mul]
    show G.Adj (fz (u1 + (p : ZMod L))) (fz (u1 + ((q % L : ℕ) : ZMod L)))
    have hq_cast : ((q % L : ℕ) : ZMod L) = (p : ZMod L) + (g' : ZMod L) := by
      rw [ZMod.natCast_mod, hqp, Nat.cast_add]
    rw [hq_cast, ← add_assoc, ← hst]
    exact hch
  have h_fin : ∀ (p q : ℕ) (hp : p < L) (hq : q < L),
      G.Adj (fx ⟨p, hp⟩) (fx ⟨q % L, Nat.mod_lt _ (NeZero.pos L)⟩) →
      G.Adj (fx ⟨p, hp⟩) (fx ⟨q, hq⟩) := by
    intro p q hp hq h
    have : (⟨q % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨q, hq⟩ := Fin.ext (Nat.mod_eq_of_lt hq)
    rwa [← this]
  let d0 := (g1 - g) / 2
  have hd0 : g1 = g + 2 * d0 ∧ (d0 = 0 ∨ d0 = 1) := by
    rcases hg1 with rfl | rfl
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  have hc1_o : G.Adj (fx ⟨0, by omega⟩) (fx ⟨g1 + 2, by omega⟩) := by
    apply h_fin 0 (g1 + 2) (by omega) (by omega)
    apply hmk s1 (g1 + 2) 0 (g1 + 2) (by omega) (by omega) (by omega) _ hc_out1
    rw [← hu1_eq]; push_cast; ring
  have hc1_i : G.Adj (fx ⟨1, by omega⟩) (fx ⟨g1 + 2 - 1, by omega⟩) := by
    apply h_fin 1 (g1 + 2 - 1) (by omega) (by omega)
    apply hmk s1 g1 1 (g1 + 2 - 1) (by omega) (by omega) (by omega) _ hc_in1
    rw [← hu1_eq]; push_cast; ring
  have hc2_o : G.Adj (fx ⟨d0 + 3, by omega⟩) (fx ⟨(g + d0 + 7) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    apply hmk (s1 + 8) (g + 4) (d0 + 3) (g + d0 + 7) (by omega) (by omega) (by omega) _ hc_out2
    rw [← hu1_eq]
    have hnat : 2 * (d0 + 3) + (g + 4) = (g1 + 2) + 8 := by omega
    have hcast := congrArg (Nat.cast (R := ZMod L)) hnat
    push_cast at hcast ⊢
    linear_combination hcast
  have hc2_i : G.Adj (fx ⟨d0 + 3 + 2, by omega⟩) (fx ⟨g + d0 + 7 - 2, by omega⟩) := by
    apply h_fin (d0 + 3 + 2) (g + d0 + 7 - 2) (by omega) (by omega)
    apply hmk (s1 + 8) g (d0 + 3 + 2) (g + d0 + 7 - 2) (by omega) (by omega) (by omega) _ hc_in2
    rw [← hu1_eq]
    have hnat : 2 * (d0 + 3 + 2) + g = (g1 + 2) + 8 := by omega
    have hcast := congrArg (Nat.cast (R := ZMod L)) hnat
    push_cast at hcast ⊢
    linear_combination hcast
  exact hno (four_chord_switch_cycle (by omega) fx hfx_mem hfx_adj
    1 1 2 2 (d0 + 3) (g1 + 2) (g + d0 + 7)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hc1_o hc1_i hc2_o hc2_i)

private lemma local_discharging_zmod {L : ℕ} [NeZero L] (u : ZMod L → ℕ)
    (hle3 : ∀ j, u j ≤ 3)
    (h1 : ∀ j, 2 ≤ u j → u (j + 1) = 0 ∧ u (j - 1) = 0)
    (h2 : ∀ j, u j = 3 → u (j + 2) ≤ 1 ∧ u (j - 2) ≤ 1) :
    ∑ j : ZMod L, u j ≤ L := by
  let c : ZMod L → ℤ := fun j =>
    (u j : ℤ) - (if 2 ≤ u j then 1 else 0) - (if u j = 3 then 1 else 0) +
    (if 2 ≤ u (j - 1) then 1 else 0) + (if u (j + 1) = 3 then 1 else 0)
  have hsum_eq : ∑ j : ZMod L, c j = ∑ j : ZMod L, (u j : ℤ) := by
    have hshift1 : ∑ j : ZMod L, (if 2 ≤ u (j - 1) then (1 : ℤ) else 0) =
        ∑ j : ZMod L, (if 2 ≤ u j then (1 : ℤ) else 0) :=
      Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ (fun _ => rfl)
    have hshift2 : ∑ j : ZMod L, (if u (j + 1) = 3 then (1 : ℤ) else 0) =
        ∑ j : ZMod L, (if u j = 3 then (1 : ℤ) else 0) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    simp only [c, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift1, hshift2]
    ring
  have hc_le : ∀ j : ZMod L, c j ≤ 1 := by
    intro j
    have hj3 := hle3 j
    by_cases h3 : u j = 3
    · have hnb := h1 j (by omega); simp only [c, h3, hnb.1, hnb.2]; norm_num
    · by_cases h2v : u j = 2
      · have hnb := h1 j (by omega); simp only [c, h2v, hnb.1, hnb.2]; norm_num
      · by_cases h1v : u j = 1
        · have hm : ¬ (2 ≤ u (j - 1)) := by
            intro hm2; have := (h1 (j - 1) hm2).1; rw [sub_add_cancel] at this; omega
          have hp : u (j + 1) ≠ 3 := by
            intro hp3; have := (h1 (j + 1) (by omega)).2; rw [add_sub_cancel_right] at this; omega
          simp only [c, h1v, hm, hp]; norm_num
        · have h0v : u j = 0 := by omega
          by_cases hp3 : u (j + 1) = 3
          · have hm1 : u (j - 1) ≤ 1 := by
              have := (h2 (j + 1) hp3).2
              have hr : j + 1 - 2 = j - 1 := by ring
              rwa [hr] at this
            have hm : ¬ (2 ≤ u (j - 1)) := by omega
            simp only [c, h0v, hp3, hm]; norm_num
          · simp only [c, h0v, hp3]; split_ifs <;> norm_num
  have hZ : (∑ j : ZMod L, (u j : ℤ)) ≤ (L : ℤ) := by
    rw [← hsum_eq]
    calc ∑ j : ZMod L, c j ≤ ∑ _j : ZMod L, (1 : ℤ) := Finset.sum_le_sum (fun j _ => hc_le j)
      _ = (L : ℤ) := by simp [ZMod.card]
  exact_mod_cast hZ

/-- Theorem D1 Part 1: for any even `g` with `4 <= g <= L - 8`, `∑_{s ∈ ZMod L} w_s <= L`. -/
private lemma d1_triple_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (fz : ZMod L ↪ V) (hmem : ∀ z, fz z ∈ U) (hadj : ∀ z, G.Adj (fz z) (fz (z + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (inv2 : ZMod L) (h2inv : (2 : ZMod L) * inv2 = 1)
    (g : ℕ) (hg_lo : 4 ≤ g) (hg_hi : g ≤ L - 8) :
    ∑ s : ZMod L, ((if hasChZ G fz inv2 s g then 1 else 0) +
                   (if hasChZ G fz inv2 s (g + 2) then 1 else 0) +
                   (if hasChZ G fz inv2 s (g + 4) then 1 else 0)) ≤ L := by
  let w : ZMod L → ℕ := fun s =>
    (if hasChZ G fz inv2 s g then 1 else 0) +
    (if hasChZ G fz inv2 s (g + 2) then 1 else 0) +
    (if hasChZ G fz inv2 s (g + 4) then 1 else 0)
  let u : ZMod L → ℕ := fun j => w (4 * j)
  have h4inv : (4 : ZMod L) * (inv2 * inv2) = 1 := by
    calc (4 : ZMod L) * (inv2 * inv2) = ((2 : ZMod L) * inv2) * ((2 : ZMod L) * inv2) := by ring
      _ = 1 := by rw [h2inv, one_mul]
  have hbij : Function.Bijective (fun j : ZMod L => (4 : ZMod L) * j) := by
    refine ⟨fun a b h => ?_, fun y => ⟨(inv2 * inv2) * y, ?_⟩⟩
    · calc a = 1 * a := (one_mul a).symm
        _ = (4 * (inv2 * inv2)) * a := by rw [h4inv]
        _ = (inv2 * inv2) * (4 * a) := by ring
        _ = (inv2 * inv2) * (4 * b) := by dsimp only at h; rw [h]
        _ = (4 * (inv2 * inv2)) * b := by ring
        _ = b := by rw [h4inv, one_mul]
    · calc (4 : ZMod L) * ((inv2 * inv2) * y) = (4 * (inv2 * inv2)) * y := by ring
        _ = y := by rw [h4inv, one_mul]
  have hsum_rew : ∑ s : ZMod L, w s = ∑ j : ZMod L, u j :=
    (Fintype.sum_equiv (Equiv.ofBijective _ hbij) u w (fun _ => rfl)).symm
  change ∑ s : ZMod L, w s ≤ L
  rw [hsum_rew]
  -- Reflection helper: reverse cycle fz' z = fz (-z) swaps hasChZ s g' with hasChZ (-s) g'
  let fz' : ZMod L ↪ V := ⟨fun z => fz (-z), fun a b h => neg_injective (fz.injective h)⟩
  have hfz'_mem : ∀ z, fz' z ∈ U := fun z => hmem (-z)
  have hfz'_adj : ∀ z, G.Adj (fz' z) (fz' (z + 1)) := by
    intro z; show G.Adj (fz (-z)) (fz (-(z + 1)))
    have hrew : -z = -(z + 1) + 1 := by ring
    rw [hrew]; exact (hadj (-(z + 1))).symm
  have hrev_ch : ∀ (s : ZMod L) (g' : ℕ), hasChZ G fz inv2 s g' → hasChZ G fz' inv2 (-s) g' := by
    intro s g' hch
    show G.Adj (fz (-(inv2 * (-s - (g' : ZMod L))))) (fz (-(inv2 * (-s - (g' : ZMod L)) + (g' : ZMod L))))
    have h1 : -(inv2 * (-s - (g' : ZMod L))) = inv2 * (s - (g' : ZMod L)) + (g' : ZMod L) := by
      calc -(inv2 * (-s - (g' : ZMod L)))
          = inv2 * (s - (g' : ZMod L)) + ((2 : ZMod L) * inv2) * (g' : ZMod L) := by ring
        _ = inv2 * (s - (g' : ZMod L)) + (g' : ZMod L) := by rw [h2inv, one_mul]
    have h2 : -(inv2 * (-s - (g' : ZMod L)) + (g' : ZMod L)) = inv2 * (s - (g' : ZMod L)) := by
      calc -(inv2 * (-s - (g' : ZMod L)) + (g' : ZMod L))
          = -(inv2 * (-s - (g' : ZMod L))) - (g' : ZMod L) := by ring
        _ = inv2 * (s - (g' : ZMod L)) := by rw [h1]; ring
    rw [h1, h2]; exact hch.symm
  -- Claim 1 helper: 2 <= w s -> w (s + 4) = 0, and 2 <= w (s + 4) -> w s = 0
  have hcross_pair : ∀ (s : ZMod L), (2 ≤ w s ∧ 1 ≤ w (s + 4)) ∨ (1 ≤ w s ∧ 2 ≤ w (s + 4)) → False := by
    intro s hpair
    have hc : ∀ g1 g2, (g1 = g ∨ g1 = g + 2 ∨ g1 = g + 4) → (g2 = g ∨ g2 = g + 2 ∨ g2 = g + 4) →
        (g2 = g1 ∨ g2 = g1 + 2 ∨ g1 = g2 + 2) → hasChZ G fz inv2 s g1 → hasChZ G fz inv2 (s + 4) g2 → False := by
      intro g1 g2 hg1 hg2 hdiff h1 h2
      have hb1 : 4 ≤ g1 ∧ g1 ≤ L - 4 := by rcases hg1 with rfl | rfl | rfl <;> omega
      have hb2 : 4 ≤ g2 ∧ g2 ≤ L - 4 := by rcases hg2 with rfl | rfl | rfl <;> omega
      exact d1_cross_zmod hL fz hmem hadj hno inv2 h2inv s g1 g2 hb1.1 hb1.2 hb2.1 hb2.2 hdiff h1 h2
    dsimp only [w] at hpair
    by_cases a0 : hasChZ G fz inv2 s g <;>
    by_cases a2 : hasChZ G fz inv2 s (g + 2) <;>
    by_cases a4 : hasChZ G fz inv2 s (g + 4) <;>
    by_cases b0 : hasChZ G fz inv2 (s + 4) g <;>
    by_cases b2 : hasChZ G fz inv2 (s + 4) (g + 2) <;>
    by_cases b4 : hasChZ G fz inv2 (s + 4) (g + 4)
    all_goals
      simp only [a0, a2, a4, b0, b2, b4, ↓reduceIte] at hpair
      first
      | omega
      | exact hc g g (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) a0 b0
      | exact hc g (g + 2) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) a0 b2
      | exact hc (g + 2) g (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) a2 b0
      | exact hc (g + 2) (g + 2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) a2 b2
      | exact hc (g + 2) (g + 4) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) a2 b4
      | exact hc (g + 4) (g + 2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) a4 b2
      | exact hc (g + 4) (g + 4) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) a4 b4
  -- Claim 2 helper: (w s = 3 ∧ 2 <= w (s + 8)) ∨ (2 <= w s ∧ w (s + 8) = 3) -> False
  have h4ch_pair : ∀ (s : ZMod L), (w s = 3 ∧ 2 ≤ w (s + 8)) ∨ (2 ≤ w s ∧ w (s + 8) = 3) → False := by
    intro s hpair
    have hdir := fun g1 hg1 h1 h2 h3 h4 =>
      d1_4ch_zmod hL fz hmem hadj hno inv2 h2inv s g g1 hg_lo hg_hi hg1 h1 h2 h3 h4
    have hrev := fun g1 hg1 h1 h2 h3 h4 =>
      d1_4ch_zmod hL fz' hfz'_mem hfz'_adj hno inv2 h2inv (-(s + 8)) g g1 hg_lo hg_hi hg1
        (hrev_ch _ _ h3) (hrev_ch _ _ h4)
        (by rw [show -(s + 8) + 8 = -s by ring]; exact hrev_ch _ _ h1)
        (by rw [show -(s + 8) + 8 = -s by ring]; exact hrev_ch _ _ h2)
    dsimp only [w] at hpair
    by_cases a0 : hasChZ G fz inv2 s g <;>
    by_cases a2 : hasChZ G fz inv2 s (g + 2) <;>
    by_cases a4 : hasChZ G fz inv2 s (g + 4) <;>
    by_cases b0 : hasChZ G fz inv2 (s + 8) g <;>
    by_cases b2 : hasChZ G fz inv2 (s + 8) (g + 2) <;>
    by_cases b4 : hasChZ G fz inv2 (s + 8) (g + 4)
    all_goals
      simp only [a0, a2, a4, b0, b2, b4, ↓reduceIte] at hpair
      first
      | omega
      | exact hdir g (Or.inl rfl) a0 a2 b0 b4
      | exact hdir (g + 2) (Or.inr rfl) a2 a4 b0 b4
      | exact hrev g (Or.inl rfl) a0 a4 b0 b2
      | exact hrev (g + 2) (Or.inr rfl) a0 a4 b2 b4
  -- Apply local discharging!
  apply local_discharging_zmod u
  · intro j; dsimp only [u, w]; split_ifs <;> omega
  · intro j hj2
    refine ⟨?_, ?_⟩
    · by_contra hne
      have h1 : (4 : ZMod L) * (j + 1) = 4 * j + 4 := by ring
      exact hcross_pair (4 * j) (Or.inl ⟨hj2, by dsimp only [u] at hne; rw [h1] at hne; omega⟩)
    · by_contra hne
      have h1 : (4 : ZMod L) * (j - 1) + 4 = 4 * j := by ring
      exact hcross_pair (4 * (j - 1)) (Or.inr ⟨by dsimp only [u] at hne; omega, by rw [h1]; exact hj2⟩)
  · intro j hj3
    refine ⟨?_, ?_⟩
    · by_contra hgt
      have h1 : (4 : ZMod L) * (j + 2) = 4 * j + 8 := by ring
      exact h4ch_pair (4 * j) (Or.inl ⟨hj3, by dsimp only [u] at hgt; rw [h1] at hgt; omega⟩)
    · by_contra hgt
      have h1 : (4 : ZMod L) * (j - 2) + 8 = 4 * j := by ring
      exact h4ch_pair (4 * (j - 2)) (Or.inr ⟨by dsimp only [u] at hgt; omega, by rw [h1]; exact hj3⟩)

/- ### Section 5: Main Theorem D1 (`6 * e(O) <= L^2 + 6 * L`) -/

/-- Exact Theorem D1 for general odd `n` (`11 <= n < L`, `L` odd):
when `G[U]` contains no odd cycle of length in `[n, L - 2]`, every even chord gap in `[n - 1, L - 3]`
is forbidden, leaving `M = (n - 5) / 2` active even gaps in `[4, n - 3]`, grouped into `q = M / 3`
triples (`<= L` each) + `r = M % 3` singletons (`<= (L - 1) / 2` each). -/
theorem thm_d1_chord_exact_n {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {n L : ℕ} [NeZero L]
    (hn_odd : Odd n) (hn_ge : 11 ≤ n) (hL_odd : Odd L) (hn_lt : n < L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno_all : ∀ L' : ℕ, Odd L' → n ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U)) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      2 * (L + 2 + ((n - 5) / 2 / 3) * L + ((n - 5) / 2 % 3) * ((L - 1) / 2)) := by
  have hL_ge : 13 ≤ L := by rcases hn_odd with ⟨a, rfl⟩; rcases hL_odd with ⟨b, rfl⟩; omega
  have hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U) := by
    refine hno_all (L - 2) ?_ ?_ (by omega)
    · rcases hL_odd with ⟨b, rfl⟩; exact ⟨b - 1, by omega⟩
    · rcases hn_odd with ⟨a, rfl⟩; rcases hL_odd with ⟨b, rfl⟩; omega
  obtain ⟨inv2, h2inv⟩ := zmod_two_mul_inv2 hL_odd
  let fz : ZMod L ↪ V := finToZModEmb f
  have hfz_mem : ∀ z, fz z ∈ U := fun z => hmem _
  have hfz_adj : ∀ z, G.Adj (fz z) (fz (z + 1)) := finToZModEmb_adj (by omega) f hadj
  -- Single even gap bound: for 4 <= g <= L - 4, 2 * |{s : hasChZ G fz inv2 s g}| <= L - 1
  have hsingle_gap : ∀ g : ℕ, 4 ≤ g → g ≤ L - 4 →
      2 * ((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s g)).card ≤ L - 1 := by
    intro g hg_lo hg_hi
    let S := (Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s g)
    let S4 := S.image (fun s => s + 4)
    have hdisj : Disjoint S S4 := by
      rw [Finset.disjoint_left]
      intro y hyS hyS4
      simp only [S4, Finset.mem_image] at hyS4
      obtain ⟨s, hsS, rfl⟩ := hyS4
      exact d1_cross_zmod hL_ge fz hfz_mem hfz_adj hno inv2 h2inv s g g hg_lo hg_hi hg_lo hg_hi (Or.inl rfl)
        (Finset.mem_filter.mp hsS).2 (Finset.mem_filter.mp hyS).2
    have hcard4 : S4.card = S.card :=
      Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)
    have hleL : 2 * S.card ≤ L := by
      have hu := Finset.card_le_univ (S ∪ S4)
      rw [Finset.card_union_of_disjoint hdisj, hcard4, ZMod.card] at hu
      omega
    rcases hL_odd with ⟨m, hmL⟩
    change 2 * S.card ≤ L - 1
    omega
  -- Partition ordered edges of O: |Eord| = 2 * |Eeven|
  let Eord := (Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))
  let Eeven := Eord.filter (fun p => (p.2 - p.1).val % 2 = 0)
  have hEord_eq : Eord.card = 2 * Eeven.card := by
    let Eodd := Eord.filter (fun p => ¬ (p.2 - p.1).val % 2 = 0)
    have hsplit : Eord.card = Eeven.card + Eodd.card :=
      (Finset.card_filter_add_card_filter_not (s := Eord) (p := fun p : Fin L × Fin L => (p.2 - p.1).val % 2 = 0)).symm
    have hbij_eo : Eodd.card = Eeven.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Eodd, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl (f p.2) (by have h' := hp.1; rwa [h] at h')
        have hpos1 : 0 < (p.2 - p.1).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
        have hpos2 : 0 < (p.1 - p.2).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega)))
        have hadd : ((p.2 - p.1) + (p.1 - p.2)).val = ((p.2 - p.1).val + (p.1 - p.2).val) % L := Fin.val_add _ _
        have h0 : (p.2 - p.1) + (p.1 - p.2) = 0 := by abel
        rw [h0, fin_val_zero] at hadd
        have hlt1 := (p.2 - p.1).isLt; have hlt2 := (p.1 - p.2).isLt
        have hdm := (Nat.div_add_mod ((p.2 - p.1).val + (p.1 - p.2).val) L).symm
        have hq1 : ((p.2 - p.1).val + (p.1 - p.2).val) / L = 1 := by nlinarith
        rw [hq1, mul_one, ← hadd, add_zero] at hdm
        rcases hL_odd with ⟨m, hmL⟩
        exact ⟨hp.1.symm, by omega⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        simp only [Eodd, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨(p.2, p.1), ⟨hp.1.symm, ?_⟩, rfl⟩
        have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl (f p.2) (by have h' := hp.1; rwa [h] at h')
        have hpos1 : 0 < (p.2 - p.1).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
        have hpos2 : 0 < (p.1 - p.2).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega)))
        have hadd : ((p.2 - p.1) + (p.1 - p.2)).val = ((p.2 - p.1).val + (p.1 - p.2).val) % L := Fin.val_add _ _
        have h0 : (p.2 - p.1) + (p.1 - p.2) = 0 := by abel
        rw [h0, fin_val_zero] at hadd
        have hlt1 := (p.2 - p.1).isLt; have hlt2 := (p.1 - p.2).isLt
        have hdm := (Nat.div_add_mod ((p.2 - p.1).val + (p.1 - p.2).val) L).symm
        have hq1 : ((p.2 - p.1).val + (p.1 - p.2).val) / L = 1 := by nlinarith
        rw [hq1, mul_one, ← hadd, add_zero] at hdm
        rcases hL_odd with ⟨m, hmL⟩
        dsimp only
        omega
    omega
  -- Bound Eeven by L (cycle edges) + 2 (gap 2) + sum over M = (n - 5)/2 even gaps in [4, n - 3]
  rcases hL_odd with ⟨m, hmL⟩
  rcases hn_odd with ⟨k, hkn⟩
  let M := (n - 5) / 2
  have hM_eq2 : 2 * M = n - 5 := by dsimp only [M]; omega
  let F : ℕ → ℕ := fun t => ((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s (4 + 2 * t))).card
  have hEeven_le : Eeven.card ≤ L + 2 + ∑ t ∈ Finset.range M, F t := by
    let E_cyc := Eeven.filter (fun p => (p.2 - p.1).val = L - 1)
    let E_g2 := Eeven.filter (fun p => (p.2 - p.1).val = 2)
    let E_mid := Eeven.filter (fun p => 4 ≤ (p.2 - p.1).val ∧ (p.2 - p.1).val ≤ n - 3)
    have hcov : Eeven ⊆ E_cyc ∪ (E_g2 ∪ E_mid) := by
      intro p hp
      simp only [Finset.mem_union, E_cyc, E_g2, E_mid, Finset.mem_filter]
      have hord := (Finset.mem_filter.mp hp).1
      have hev := (Finset.mem_filter.mp hp).2
      have hadjp := (Finset.mem_filter.mp hord).2
      have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl (f p.2) (by rwa [h] at hadjp)
      have hpos : 0 < (p.2 - p.1).val := by
        by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
      have hlt := (p.2 - p.1).isLt
      -- Any even gap g in [n - 1, L - 3] yields an odd cycle of length g + 1 in [n, L - 2]!
      have hlt_n1 : (p.2 - p.1).val ≠ L - 1 → (p.2 - p.1).val ≤ n - 3 := by
        intro hneL1
        by_contra hbig
        have hg_lo : n - 1 ≤ (p.2 - p.1).val := by omega
        have hg_hi : (p.2 - p.1).val ≤ L - 3 := by omega
        let g := (p.2 - p.1).val
        have hp2 : p.2 = ⟨(p.1.val + g) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          apply Fin.ext
          have hadd := Fin.val_add p.1 (p.2 - p.1)
          rw [add_sub_cancel] at hadd
          exact hadd
        have hch : G.Adj (f p.1) (f ⟨(p.1.val + g) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
          rwa [← hp2]
        have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj p.1 g (by omega) (by omega) hch
        exact hno_all (g + 1) ⟨g / 2, by omega⟩ (by omega) (by omega) hcyc
      by_cases hL1 : (p.2 - p.1).val = L - 1
      · left; exact ⟨hp, hL1⟩
      · by_cases h2 : (p.2 - p.1).val = 2
        · right; left; exact ⟨hp, h2⟩
        · right; right; exact ⟨hp, by omega, hlt_n1 hL1⟩
    have hcyc_le : E_cyc.card ≤ L := by
      have hinj : Set.InjOn (fun p : Fin L × Fin L => p.1) (E_cyc : Set (Fin L × Fin L)) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [Finset.mem_coe, E_cyc, Finset.mem_filter] at ha hb
        have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
        rw [hab] at hd; exact Prod.ext hab (sub_left_inj.mp hd)
      have hmaps : Set.MapsTo (fun p : Fin L × Fin L => p.1) (E_cyc : Set (Fin L × Fin L))
          ((Finset.univ : Finset (Fin L)) : Set (Fin L)) := fun _ _ => Finset.mem_univ _
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    have hg2_le : E_g2.card ≤ 2 := by
      let S2 := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj (f x) (f (x + 2)))
      have hinj : Set.InjOn (fun p : Fin L × Fin L => p.1) (E_g2 : Set (Fin L × Fin L)) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [Finset.mem_coe, E_g2, Finset.mem_filter] at ha hb
        have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
        rw [hab] at hd; exact Prod.ext hab (sub_left_inj.mp hd)
      have hmaps : Set.MapsTo (fun p : Fin L × Fin L => p.1) (E_g2 : Set (Fin L × Fin L)) (S2 : Set (Fin L)) := by
        intro p hp
        simp only [Finset.mem_coe, E_g2, Eeven, Eord, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hp2 : p.2 = p.1 + 2 := by
          have : p.2 - p.1 = 2 := by
            apply Fin.ext; rw [hp.2]; exact (Nat.mod_eq_of_lt (by omega : 2 < L)).symm
          exact eq_add_of_sub_eq' this
        rw [← hp2]; exact hp.1.1
      exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) (card_gap2_le_two (by omega) f hmem hadj hno)
    have hmid_le : E_mid.card ≤ ∑ t ∈ Finset.range M, F t := by
      have hfib : E_mid.card =
          ∑ t ∈ Finset.range M, (E_mid.filter (fun p => (p.2 - p.1).val = 4 + 2 * t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hp
            have hev := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hr := (Finset.mem_filter.mp hp).2
            exact ⟨((p.2 - p.1).val - 4) / 2, by omega, hp, by omega⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro t1 _ t2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2; omega
      rw [hfib]
      apply Finset.sum_le_sum
      intro t ht
      rw [Finset.mem_range] at ht
      let g := 4 + 2 * t
      let toZ : Fin L × Fin L → ZMod L := fun p => (p.1.val : ZMod L) + (p.2.val : ZMod L)
      have hinj : Set.InjOn toZ ((E_mid.filter (fun p => (p.2 - p.1).val = g)) : Set (Fin L × Fin L)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        have hd_z : ∀ p : Fin L × Fin L, (p.2 - p.1).val = g →
            (p.2.val : ZMod L) - (p.1.val : ZMod L) = (g : ZMod L) := by
          intro p hp
          have h1 : p.2 = p.1 + (p.2 - p.1) := (add_sub_cancel p.1 p.2).symm
          have h2 : (p.2.val : ZMod L) = (p.1.val : ZMod L) + ((p.2 - p.1).val : ZMod L) := by
            have hv : p.2.val = (p.1.val + (p.2 - p.1).val) % L := by
              have := Fin.val_add p.1 (p.2 - p.1); rwa [add_sub_cancel] at this
            rw [hv, ZMod.natCast_mod, Nat.cast_add]
          rw [hp] at h2; linear_combination h2
        have hda := hd_z a ha.2
        have hdb := hd_z b hb.2
        have h2eq : (2 : ZMod L) * (a.1.val : ZMod L) = (2 : ZMod L) * (b.1.val : ZMod L) := by
          have : toZ a = toZ b := hab
          dsimp only [toZ] at this
          linear_combination this - hda + hdb
        have ha1z : (a.1.val : ZMod L) = (b.1.val : ZMod L) := by
          calc (a.1.val : ZMod L) = ((2 : ZMod L) * inv2) * (a.1.val : ZMod L) := by rw [h2inv, one_mul]
            _ = inv2 * ((2 : ZMod L) * (a.1.val : ZMod L)) := by ring
            _ = inv2 * ((2 : ZMod L) * (b.1.val : ZMod L)) := by rw [h2eq]
            _ = ((2 : ZMod L) * inv2) * (b.1.val : ZMod L) := by ring
            _ = (b.1.val : ZMod L) := by rw [h2inv, one_mul]
        have h1 : a.1 = b.1 := by
          have := congrArg ZMod.val ha1z
          rw [ZMod.val_natCast_of_lt a.1.isLt, ZMod.val_natCast_of_lt b.1.isLt] at this
          exact Fin.ext this
        have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
        rw [h1] at hd
        exact Prod.ext h1 (sub_left_inj.mp hd)
      have hmaps : Set.MapsTo toZ ((E_mid.filter (fun p => (p.2 - p.1).val = g)) : Set (Fin L × Fin L))
          (((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s g)) : Set (ZMod L)) := by
        intro p hp
        simp only [Finset.mem_coe, E_mid, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h2 : (p.2.val : ZMod L) = (p.1.val : ZMod L) + (g : ZMod L) := by
          have hv : p.2.val = (p.1.val + (p.2 - p.1).val) % L := by
            have := Fin.val_add p.1 (p.2 - p.1); rwa [add_sub_cancel] at this
          rw [hv, hp.2, ZMod.natCast_mod, Nat.cast_add]
        have hst : inv2 * (toZ p - (g : ZMod L)) = (p.1.val : ZMod L) := by
          dsimp only [toZ]
          calc inv2 * ((p.1.val : ZMod L) + (p.2.val : ZMod L) - (g : ZMod L))
              = inv2 * ((p.1.val : ZMod L) + ((p.1.val : ZMod L) + (g : ZMod L)) - (g : ZMod L)) := by rw [h2]
            _ = ((2 : ZMod L) * inv2) * (p.1.val : ZMod L) := by ring
            _ = (p.1.val : ZMod L) := by rw [h2inv, one_mul]
        show G.Adj (fz (inv2 * (toZ p - (g : ZMod L)))) (fz (inv2 * (toZ p - (g : ZMod L)) + (g : ZMod L)))
        rw [hst, ← h2]
        show G.Adj (f ⟨(p.1.val : ZMod L).val, _⟩) (f ⟨(p.2.val : ZMod L).val, _⟩)
        have hp1 : (⟨(p.1.val : ZMod L).val, ZMod.val_lt _⟩ : Fin L) = p.1 :=
          Fin.ext (ZMod.val_natCast_of_lt p.1.isLt)
        have hp2 : (⟨(p.2.val : ZMod L).val, ZMod.val_lt _⟩ : Fin L) = p.2 :=
          Fin.ext (ZMod.val_natCast_of_lt p.2.isLt)
        rw [hp1, hp2]; exact hp.1.1.1
      exact Finset.card_le_card_of_injOn _ hmaps hinj
    calc Eeven.card ≤ (E_cyc ∪ (E_g2 ∪ E_mid)).card := Finset.card_le_card hcov
      _ ≤ E_cyc.card + (E_g2 ∪ E_mid).card := Finset.card_union_le _ _
      _ ≤ E_cyc.card + (E_g2.card + E_mid.card) := by have := Finset.card_union_le E_g2 E_mid; omega
      _ ≤ L + 2 + ∑ t ∈ Finset.range M, F t := by omega
  -- Group range M into q = M / 3 triples (each <= L) + r = M % 3 singletons (each <= (L - 1)/2)
  have htriple_F : ∀ i : ℕ, 3 * i + 2 < M → F (3 * i) + F (3 * i + 1) + F (3 * i + 2) ≤ L := by
    intro i hi
    let g := 4 + 2 * (3 * i)
    have h1 := d1_triple_bound hL_ge fz hfz_mem hfz_adj hno inv2 h2inv g (by omega) (by omega)
    have hsumF : F (3 * i) + F (3 * i + 1) + F (3 * i + 2) =
        ∑ s : ZMod L, ((if hasChZ G fz inv2 s g then 1 else 0) +
                       (if hasChZ G fz inv2 s (g + 2) then 1 else 0) +
                       (if hasChZ G fz inv2 s (g + 4) then 1 else 0)) := by
      simp only [F, Finset.card_filter, Finset.sum_add_distrib]
      have h1' : 4 + 2 * (3 * i + 1) = g + 2 := by omega
      have h2' : 4 + 2 * (3 * i + 2) = g + 4 := by omega
      simp only [h1', h2']; rfl
    rw [hsumF]; exact h1
  have hsingle_F : ∀ t : ℕ, t < M → 2 * F t ≤ L - 1 := by
    intro t ht; exact hsingle_gap (4 + 2 * t) (by omega) (by omega)
  let q := M / 3
  let r := M % 3
  have hsum_range : ∀ n : ℕ, 3 * n ≤ M → ∑ t ∈ Finset.range (3 * n), F t ≤ n * L := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hprev := ih (by omega)
      have htr := htriple_F n (by omega)
      rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega]
      nlinarith
  have hsum_M : ∑ t ∈ Finset.range M, F t ≤ q * L + r * ((L - 1) / 2) := by
    have hM_eq : M = 3 * q + r := (Nat.div_add_mod M 3).symm
    have hsingle_half : ∀ t : ℕ, t < M → F t ≤ (L - 1) / 2 := by
      intro t ht; have := hsingle_F t ht; omega
    have hhr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hhr with hr0 | hr1 | hr2
    · rw [show M = 3 * q by omega, hr0]; have := hsum_range q (by omega); omega
    · rw [show M = 3 * q + 1 by omega, hr1, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_half (3 * q) (by omega); omega
    · rw [show M = (3 * q + 1) + 1 by omega, hr2, Finset.sum_range_succ, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_half (3 * q) (by omega)
      have := hsingle_half (3 * q + 1) (by omega); omega
  change Eord.card ≤ 2 * (L + 2 + q * L + r * ((L - 1) / 2))
  omega

/-- Polynomial Theorem D1 for general odd `n` (`11 <= n < L`, `L` odd):
`3 * |{(x, y) : G.Adj (f x) (f y)}| <= (n + 3) * L + 6` (equivalently `6 * e(O) <= (n + 3) * L + 6`). -/
theorem thm_d1_chord_bound_n {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {n L : ℕ} [NeZero L]
    (hn_odd : Odd n) (hn_ge : 11 ≤ n) (hL_odd : Odd L) (hn_lt : n < L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno_all : ∀ L' : ℕ, Odd L' → n ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U)) :
    3 * ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      (n + 3) * L + 6 := by
  have hex := thm_d1_chord_exact_n hn_odd hn_ge hL_odd hn_lt f hmem hadj hno_all
  set M := (n - 5) / 2
  set q := M / 3
  set r := M % 3
  have hqr : 3 * q + r = M := Nat.div_add_mod M 3
  have hr_lt : r < 3 := Nat.mod_lt M (by omega)
  have h2M : 2 * M + 5 = n := by rcases hn_odd with ⟨k, rfl⟩; omega
  have h2half : 2 * ((L - 1) / 2) + 1 = L := by rcases hL_odd with ⟨m, rfl⟩; omega
  have hL13 : 13 ≤ L := by rcases hn_odd with ⟨a, rfl⟩; rcases hL_odd with ⟨b, rfl⟩; omega
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 <;> nlinarith

/-- Main Theorem D1 (`n = L - 2` specialization): for any odd cycle `O` of odd length `L >= 13` in `G[U]`,
if `¬ (cycleGraph (L - 2) ⊑ G.induce U)`, then
`3 * |{(x, y) : G.Adj (f x) (f y)}| <= L^2 + L + 6` (equivalently `6 * e(O) <= L^2 + L + 6`). -/
theorem thm_d1_chord_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L]
    (hL_odd : Odd L) (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U)) :
    3 * ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      L * L + L + 6 := by
  have hn_odd : Odd (L - 2) := by rcases hL_odd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
  have h1 := thm_d1_chord_bound_n hn_odd (by omega) hL_odd (by omega) f hmem hadj (by
    intro L' hL'_odd hlo hlt
    have hEq : L' = L - 2 := by rcases hL'_odd with ⟨a, rfl⟩; rcases hL_odd with ⟨b, rfl⟩; omega
    rwa [hEq])
  have h2 : (L - 2 + 3) * L + 6 = L * L + L + 6 := by
    have : L - 2 + 3 = L + 1 := by omega
    rw [this]; ring
  omega

end OddCycleLibD1


namespace OddCycleLibC1

open SimpleGraph Finset

/- ### Section 1: Minimal Cycle-from-List Helpers -/

private theorem cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext
        rw [hxy]
        simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]
    exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private theorem cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V} {U : Set V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hmem : ∀ x ∈ vs, x ∈ U)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < vs.length), G.Adj vs[i] vs[i + 1])
    (hwrap : G.Adj vs[vs.length - 1] vs[0]) :
    cycleGraph vs.length ⊑ G.induce U := by
  have hne : NeZero vs.length := ⟨by omega⟩
  let g : Fin vs.length → ↑U := fun i => ⟨vs[i.val], hmem vs[i.val] (List.getElem_mem _)⟩
  apply cycleGraph_of_fin_adj hlen g
  · intro a b hab
    have hval : vs[a.val] = vs[b.val] := congrArg Subtype.val hab
    have hidx : a.val = b.val := (List.Nodup.getElem_inj_iff hnodup).mp hval
    exact Fin.ext hidx
  · intro i
    show G.Adj vs[i.val] vs[(i + 1).val]
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        exact Nat.mod_eq_of_lt hlt
      simp only [hadd]
      exact hchain i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < vs.length)]
        have : i.val + 1 = vs.length := by omega
        rw [this, Nat.mod_self]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]
      exact hwrap

private lemma mod_eq_cancel_add {L a i j : ℕ} (hi : i < L) (hj : j < L)
    (h : (a + i) % L = (a + j) % L) : i = j := by
  have hme : i ≡ j [MOD L] := Nat.ModEq.add_left_cancel' a h
  have hmod : i % L = j % L := hme
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod

private def cycArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) : List V :=
  (List.range len).map (fun i => f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

private lemma cycArc_length {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) :
    (cycArc f a len).length = len := by simp [cycArc]

private lemma cycArc_getElem {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len i : ℕ)
    (hi : i < (cycArc f a len).length) :
    (cycArc f a len)[i] = f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simp [cycArc]

private lemma cycArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) (hlen : len ≤ L) :
    (cycArc f a len).Nodup := by
  rw [cycArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact mod_eq_cancel_add (by omega) (by omega) (congrArg Fin.val (f.injective heq))

private lemma cycArc_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L ↪ V) (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (a len : ℕ) :
    (cycArc f a len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [cycArc_length] at hi
  simp only [cycArc_getElem]
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [← hnext]
  exact hadj _

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := hl (l.length - 1 - (i + 1)) (by omega)
  have h2 := h1.symm
  convert h2 using 2; omega

private lemma isChain_append {V : Type*} {G : SimpleGraph V} (A B : List V)
    (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hlink : ∀ (hneA : A ≠ []) (hneB : B ≠ []), G.Adj (A.getLast hneA) (B.head hneB)) :
    (A ++ B).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hA hB ⊢
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hA i h1
  · by_cases h2 : i < A.length
    · have hiA : i = A.length - 1 := by omega
      have hiB : i + 1 - A.length = 0 := by omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hneA : A ≠ [] := by intro h; simp [h] at h2
      have hneB : B ≠ [] := by intro h; simp [h] at hi; omega
      have hL1 : A[i] = A.getLast hneA := by simp only [hiA]; exact (List.getLast_eq_getElem hneA).symm
      have hH2 : B[i + 1 - A.length] = B.head hneB := by simp only [hiB]; exact (List.head_eq_getElem_zero hneB).symm
      rw [hL1, hH2]
      exact hlink hneA hneB
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have : i + 1 - A.length = (i - A.length) + 1 := by omega
      simp only [this]
      exact hB (i - A.length) (by omega)

/- ### Section 2: Single-Vertex Detour & External Degree Bounds (`Lemma 1`) -/

private lemma single_vertex_detour_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (v : V) (hvU : v ∈ U) (hv_out : ∀ j, f j ≠ v)
    (x : Fin L) (s : ℕ) (hs_lo : 2 ≤ s) (hs_hi : s ≤ L - 1)
    (h1 : G.Adj v (f x))
    (h2 : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - s + 2) ⊑ G.induce U := by
  let A := cycArc f (x.val + s) (L - s + 1)
  let vs := v :: A
  have hlen : vs.length = L - s + 2 := by simp [vs, A, cycArc_length]
  have hnodup : vs.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, cycArc_nodup f _ _ (by omega)⟩
    intro hvA
    simp only [A, cycArc, List.mem_map] at hvA
    obtain ⟨_, _, heq⟩ := hvA
    exact hv_out _ heq
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_cons, A, cycArc, List.mem_map] at hw
    rcases hw with rfl | ⟨_, _, rfl⟩
    · exact hvU
    · exact hmem _
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; simp [A, cycArc_length] at this
  have hA_head : A.head hA_ne = f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A, cycArc_getElem, Nat.add_zero]
  have hA_last : A.getLast hA_ne = f x := by
    rw [List.getLast_eq_getElem]; simp only [A, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    have hsum : x.val + s + (L - s + 1 - 1) = L + x.val := by omega
    simp only [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
  have hvs_ch : vs.IsChain G.Adj := by
    have : vs = [v] ++ A := rfl
    rw [this]
    apply isChain_append [v] A (List.isChain_singleton v) (cycArc_chain (by omega) f hadj _ _)
    intro _ _; simp only [List.getLast_singleton, hA_head]; exact h2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.cons_ne_nil v A
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs, List.getLast_cons hA_ne, List.head_cons, hA_last]
    exact h1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma card_parity_avoid_window_le_two (d : ℕ) (hd_even : d % 2 = 0) (hd_ge : 2 ≤ d)
    (S : Finset ℕ) (hsub : ∀ a ∈ S, a < d + 6)
    (hpar : ∀ a ∈ S, ∀ b ∈ S, a % 2 = b % 2)
    (havoid : ∀ a ∈ S, ∀ b ∈ S, a < b → ¬ (4 ≤ b - a ∧ b - a ≤ d + 2 ∧ (b - a) % 2 = 0)) :
    S.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let e := S.orderEmbOfFin rfl
  let a := e ⟨0, by omega⟩
  let b := e ⟨1, by omega⟩
  let c := e ⟨2, by omega⟩
  have ha : a ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, by omega⟩
  have hb : b ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨1, by omega⟩
  have hc : c ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨2, by omega⟩
  have hab : a < b := e.strictMono (by show 0 < 1; omega)
  have hbc : b < c := e.strictMono (by show 1 < 2; omega)
  have hac : a < c := lt_trans hab hbc
  have haW := hsub a ha; have hbW := hsub b hb; have hcW := hsub c hc
  have hpab := hpar a ha b hb; have hpbc := hpar b hb c hc
  have h1 := havoid a ha b hb hab
  have h2 := havoid b hb c hc hbc
  have h3 := havoid a ha c hc hac
  omega

/-- External degree bound (`Lemma 1`): `2 * d(v, O) <= L - 1` AND `(d + 6) * d(v, O) <= 4 * L`. -/
theorem external_deg_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {k d L : ℕ} [NeZero L]
    (hk : 5 ≤ k) (hd_even : d % 2 = 0) (hd_ge : 2 ≤ d) (hL_eq : L = 2 * k + 1 + d)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (v : V) (hvU : v ∈ U) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    2 * A.card ≤ L - 1 ∧ (d + 6) * A.card ≤ 4 * L := by
  intro A
  have havoid : ∀ x ∈ A, ∀ s : ℕ, 4 ≤ s → s ≤ d + 2 → s % 2 = 0 →
      ¬ (⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) ∈ A := by
    intro x hx s hs_lo hs_hi hs_ev hxs
    have hxA : G.Adj v (f x) := (Finset.mem_filter.mp hx).2
    have hxsA : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := (Finset.mem_filter.mp hxs).2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj v hvU hv_out x s (by omega) (by omega) hxA hxsA
    exact hno (L - s + 2) ⟨(L - s + 1) / 2, by omega⟩ (by omega) (by omega) hcyc
  have hpart1 : 2 * A.card ≤ L - 1 := by
    let A4 := A.image (fun x : Fin L => (⟨(x.val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L))
    have hdisj : Disjoint A A4 := by
      rw [Finset.disjoint_left]
      intro y hyA hyA4
      simp only [A4, Finset.mem_image] at hyA4
      obtain ⟨x, hxA, rfl⟩ := hyA4
      exact havoid x hxA 4 (by omega) (by omega) (by omega) hyA
    have hinj : Function.Injective (fun x : Fin L => (⟨(x.val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L)) := by
      intro a b hab
      have hv : (a.val + 4) % L = (b.val + 4) % L := congrArg Fin.val hab
      have hcomm : (4 + a.val) % L = (4 + b.val) % L := by rwa [Nat.add_comm 4 a.val, Nat.add_comm 4 b.val]
      exact Fin.ext (mod_eq_cancel_add a.isLt b.isLt hcomm)
    have hleL : 2 * A.card ≤ L := by
      have hu := Finset.card_le_univ (A ∪ A4)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
          Fintype.card_fin] at hu
      omega
    omega
  have hpart2 : (d + 6) * A.card ≤ 4 * L := by
    let inW : Fin L → Fin L → Prop := fun t x => (x - t).val < d + 6
    have hwin_le4 : ∀ t : Fin L, (A.filter (inW t)).card ≤ 4 := by
      intro t
      let Bt := A.filter (inW t)
      let Off := Bt.image (fun x => (x - t).val)
      have hOff_card : Off.card = Bt.card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab
        exact sub_left_inj.mp (Fin.ext hab)
      have hpar_le2 : ∀ par : ℕ, (Off.filter (fun i => i % 2 = par)).card ≤ 2 := by
        intro par
        apply card_parity_avoid_window_le_two d hd_even hd_ge
        · intro a ha
          simp only [Off, Bt, Finset.mem_filter, Finset.mem_image] at ha
          obtain ⟨⟨x, hx, rfl⟩, _⟩ := ha
          exact hx.2
        · intro a ha b hb
          rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        · intro a ha b hb hab ⟨hlo, hhi, hev⟩
          simp only [Off, Bt, Finset.mem_filter, Finset.mem_image] at ha hb
          obtain ⟨⟨x, hx, rfl⟩, _⟩ := ha
          obtain ⟨⟨y, hy, rfl⟩, _⟩ := hb
          have hxA := hx.1
          have hyA := hy.1
          have hy_eq : y = ⟨(x.val + ((y - t).val - (x - t).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            have h1 : y = x + (y - t - (x - t)) := by abel
            have h2 : (y - t - (x - t)).val = (y - t).val - (x - t).val := by
              rw [Fin.val_sub]
              have hlt1 := (y - t).isLt; have hlt2 := (x - t).isLt
              have : L - (x - t).val + (y - t).val = L + ((y - t).val - (x - t).val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            apply Fin.ext
            have hadd := Fin.val_add x (y - t - (x - t))
            rw [← h1, h2] at hadd; exact hadd
          have hy_in : (⟨(x.val + ((y - t).val - (x - t).val)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) ∈ A := by
            rwa [← hy_eq]
          exact havoid x hxA ((y - t).val - (x - t).val) hlo hhi hev hy_in
      have hsplit : Off.card =
          (Off.filter (fun i => i % 2 = 0)).card + (Off.filter (fun i => i % 2 = 1)).card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Off) (p := fun i => i % 2 = 0)
        have h2 : Off.filter (fun i => ¬ i % 2 = 0) = Off.filter (fun i => i % 2 = 1) := by
          ext i; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
        rw [← h2]; exact h1.symm
      have h0 := hpar_le2 0
      have h1 := hpar_le2 1
      change Bt.card ≤ 4
      omega
    have hdouble : ∑ t : Fin L, (A.filter (inW t)).card =
        ∑ x ∈ A, ((Finset.univ : Finset (Fin L)).filter (fun t => inW t x)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have hx_cnt : ∀ x ∈ A, ((Finset.univ : Finset (Fin L)).filter (fun t => inW t x)).card = d + 6 := by
      intro x _
      let g : ℕ → Fin L := fun i => x - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩
      have heq : (Finset.univ : Finset (Fin L)).filter (fun t => inW t x) = (Finset.range (d + 6)).image g := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, g, inW]
        constructor
        · intro hlt
          refine ⟨(x - t).val, hlt, ?_⟩
          have hm : (⟨(x - t).val % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = x - t :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hm]; abel
        · rintro ⟨i, hi, rfl⟩
          have hs : x - (x - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩) = ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by abel
          rw [hs]; simp only [Nat.mod_eq_of_lt (by omega : i < L)]; exact hi
      rw [heq, Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have h1 : (⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨b % L, Nat.mod_lt _ (NeZero.pos L)⟩ :=
          sub_right_inj.mp hab
        have h2 := congrArg Fin.val h1
        simp only [Nat.mod_eq_of_lt (by omega : a < L), Nat.mod_eq_of_lt (by omega : b < L)] at h2
        exact h2
    have hlhs : (d + 6) * A.card = ∑ t : Fin L, (A.filter (inW t)).card := by
      rw [hdouble, Finset.sum_congr rfl hx_cnt, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hlhs]
    calc ∑ t : Fin L, (A.filter (inW t)).card
        ≤ ∑ _t : Fin L, 4 := Finset.sum_le_sum (fun t _ => hwin_le4 t)
      _ = 4 * L := by simp [Nat.mul_comm]
  exact ⟨hpart1, hpart2⟩

/- ### Section 3: 2-Vertex Non-Crossing (3,3) and Crossing (k1+k2=6) `C_{L-2}` Lemmas -/

private lemma non_crossing_33_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v)
    (x y : Fin L) (hd_lo : 3 ≤ (y - x).val) (hd_hi : (y - x).val ≤ L - 3)
    (hu1 : G.Adj u (f x)) (hu2 : G.Adj u (f (x + 3)))
    (hv1 : G.Adj v (f y)) (hv2 : G.Adj v (f (y + 3))) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let d := (y - x).val
  let g : Fin L ↪ V := ⟨fun i => f (x + i), fun a b h => add_left_cancel (f.injective h)⟩
  have hg_mem : ∀ j, g j ∈ U := fun j => hmem _
  have hg_adj : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j; show G.Adj (f (x + j)) (f (x + (j + 1))); rw [← add_assoc]; exact hadj _
  have hgu_out : ∀ j, g j ≠ u := fun j => hu_out (x + j)
  have hgv_out : ∀ j, g j ≠ v := fun j => hv_out (x + j)
  have hgu0 : G.Adj u (g ⟨0, by omega⟩) := by
    show G.Adj u (f (x + ⟨0, by omega⟩))
    rwa [show x + (⟨0, by omega⟩ : Fin L) = x by apply Fin.ext; simp]
  have hgu3 : G.Adj u (g ⟨3, by omega⟩) := by
    show G.Adj u (f (x + ⟨3, by omega⟩))
    have : x + (⟨3, by omega⟩ : Fin L) = x + 3 := by
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 3 < L)]
    rwa [this]
  have hgv0 : G.Adj v (g ⟨d, by omega⟩) := by
    show G.Adj v (f (x + ⟨d, by omega⟩))
    have : x + (⟨d, by omega⟩ : Fin L) = y := by
      have : (⟨d, by omega⟩ : Fin L) = y - x := Fin.ext rfl
      rw [this, add_sub_cancel]
    rwa [this]
  have hgv3 : G.Adj v (g ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    show G.Adj v (f (x + ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    have h1 : (⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = (y - x) + 3 := by
      apply Fin.ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < L), d]
    have h2 : x + ((y - x) + 3) = y + 3 := by abel
    rwa [h1, h2]
  let A1 := cycArc g 3 (d - 2)
  let A2 := cycArc g (d + 3) (L - d - 2)
  let vs := (u :: A1) ++ (v :: A2)
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
    refine ⟨⟨?_, cycArc_nodup g _ _ (by omega)⟩, ⟨?_, cycArc_nodup g _ _ (by omega)⟩, ?_⟩
    · intro h; simp only [A1, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgu_out _ heq
    · intro h; simp only [A2, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgv_out _ heq
    · intro a ha b hb hab; subst hab
      simp only [List.mem_cons, A1, A2, cycArc, List.mem_map, List.mem_range] at ha hb
      rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with heq | ⟨j, hj, heq⟩
      · exact huv heq
      · exact hgu_out _ heq
      · exact hgv_out _ heq
      · have hv_eq : (d + 3 + j) % L = (3 + i) % L := congrArg Fin.val (g.injective heq)
        rw [Nat.mod_eq_of_lt (by omega : 3 + i < L)] at hv_eq
        by_cases hlt : d + 3 + j < L
        · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
        · have hmod : (d + 3 + j) % L = d + 3 + j - L := by
            have h3 : d + 3 + j = L + (d + 3 + j - L) := by omega
            conv_lhs => rw [h3]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hv_eq; omega
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_append, List.mem_cons, A1, A2, cycArc, List.mem_map] at hw
    rcases hw with (rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩)
    · exact huU
    · exact hg_mem _
    · exact hvU
    · exact hg_mem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this; omega
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this; omega
  have hA1_head : A1.head hA1_ne = g ⟨3, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, cycArc_getElem, Nat.add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hA1_last : A1.getLast hA1_ne = g ⟨d, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show 3 + (d - 2 - 1) = d by omega, Nat.mod_eq_of_lt (by omega : d < L)]
  have hA2_head : A2.head hA2_ne = g ⟨(d + 3) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, cycArc_getElem, Nat.add_zero]
  have hA2_last : A2.getLast hA2_ne = g ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d + 3 + (L - d - 2 - 1) = L by omega, Nat.mod_self]
  have hch1 : (u :: A1).IsChain G.Adj := by
    change ([u] ++ A1).IsChain G.Adj
    apply isChain_append [u] A1 (List.isChain_singleton u) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA1_head]; exact hgu3
  have hch2 : (v :: A2).IsChain G.Adj := by
    change ([v] ++ A2).IsChain G.Adj
    apply isChain_append [v] A2 (List.isChain_singleton v) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA2_head]; exact hgv3
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (u :: A1) (v :: A2) hch1 hch2
    intro _ _; simp only [List.getLast_cons hA1_ne, List.head_cons, hA1_last]; exact hgv0.symm
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne1 : u :: A1 ≠ [] := List.cons_ne_nil u A1
    have hne2 : v :: A2 ≠ [] := List.cons_ne_nil v A2
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    simp only [List.getLast_cons hA2_ne, List.head_cons, hA2_last]
    exact hgu0.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma crossing_6_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v)
    (k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk_sum : k1 + k2 = 6)
    (y1 y2 : Fin L) (hd_lo : k1 ≤ (y2 - y1).val) (hd_hi : (y2 - y1).val ≤ L - k2)
    (hv1 : G.Adj v (f y1)) (hu1 : G.Adj u (f ⟨(y1.val + k1) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    (hv2 : G.Adj v (f y2)) (hu2 : G.Adj u (f ⟨(y2.val + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - 2) ⊑ G.induce U := by
  let d := (y2 - y1).val
  let g : Fin L ↪ V := ⟨fun i => f (y1 + i), fun a b h => add_left_cancel (f.injective h)⟩
  have hg_mem : ∀ j, g j ∈ U := fun j => hmem _
  have hg_adj : ∀ j, G.Adj (g j) (g (j + 1)) := by
    intro j; show G.Adj (f (y1 + j)) (f (y1 + (j + 1))); rw [← add_assoc]; exact hadj _
  have hgu_out : ∀ j, g j ≠ u := fun j => hu_out (y1 + j)
  have hgv_out : ∀ j, g j ≠ v := fun j => hv_out (y1 + j)
  have hgv0 : G.Adj v (g ⟨0, by omega⟩) := by
    show G.Adj v (f (y1 + ⟨0, by omega⟩))
    rwa [show y1 + (⟨0, by omega⟩ : Fin L) = y1 by apply Fin.ext; simp]
  have hgu1 : G.Adj u (g ⟨k1, by omega⟩) := by
    show G.Adj u (f (y1 + ⟨k1, by omega⟩))
    have : y1 + (⟨k1, by omega⟩ : Fin L) = ⟨(y1.val + k1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      apply Fin.ext; simp [Fin.val_add]
    rwa [this]
  have hgv2 : G.Adj v (g ⟨d, by omega⟩) := by
    show G.Adj v (f (y1 + ⟨d, by omega⟩))
    have : y1 + (⟨d, by omega⟩ : Fin L) = y2 := by
      have : (⟨d, by omega⟩ : Fin L) = y2 - y1 := Fin.ext rfl; rw [this, add_sub_cancel]
    rwa [this]
  have hgu2 : G.Adj u (g ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    show G.Adj u (f (y1 + ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩))
    have h1 : y1 + (⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) =
        ⟨(y2.val + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      have hy2 : y2 = y1 + ⟨d, by omega⟩ := by
        have : (⟨d, by omega⟩ : Fin L) = y2 - y1 := Fin.ext rfl; rw [this, add_sub_cancel]
      have hy2v : y2.val = (y1.val + d) % L := by
        have := Fin.val_add y1 ⟨d, by omega⟩; rwa [← hy2] at this
      apply Fin.ext
      simp only [Fin.val_add, hy2v, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    rwa [h1]
  let A1 := cycArc g (d + k2) (L - d - k2 + 1)
  let A2 := (cycArc g k1 (d - k1 + 1)).reverse
  let vs := (u :: A1) ++ (v :: A2)
  have hlen : vs.length = L - 2 := by simp [vs, A1, A2, cycArc_length]; omega
  have hnodup : vs.Nodup := by
    rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
    refine ⟨⟨?_, cycArc_nodup g _ _ (by omega)⟩,
            ⟨?_, List.nodup_reverse.mpr (cycArc_nodup g _ _ (by omega))⟩, ?_⟩
    · intro h; simp only [A1, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgu_out _ heq
    · intro h; simp only [A2, List.mem_reverse, cycArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hgv_out _ heq
    · intro a ha b hb hab; subst hab
      simp only [List.mem_cons, A1, A2, List.mem_reverse, cycArc, List.mem_map, List.mem_range] at ha hb
      rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with heq | ⟨j, hj, heq⟩
      · exact huv heq
      · exact hgu_out _ heq
      · exact hgv_out _ heq
      · have hv_eq : (k1 + j) % L = (d + k2 + i) % L := congrArg Fin.val (g.injective heq)
        rw [Nat.mod_eq_of_lt (by omega : k1 + j < L)] at hv_eq
        by_cases hlt : d + k2 + i < L
        · rw [Nat.mod_eq_of_lt hlt] at hv_eq; omega
        · have hmod : (d + k2 + i) % L = 0 := by
            have : d + k2 + i = L := by omega
            rw [this, Nat.mod_self]
          rw [hmod] at hv_eq; omega
  have hvs_mem : ∀ w ∈ vs, w ∈ U := by
    intro w hw
    simp only [vs, List.mem_append, List.mem_cons, A1, A2, List.mem_reverse, cycArc, List.mem_map] at hw
    rcases hw with (rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩)
    · exact huU
    · exact hg_mem _
    · exact hvU
    · exact hg_mem _
  have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this
  have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this
  have hA1_head : A1.head hA1_ne = g ⟨(d + k2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A1, cycArc_getElem, Nat.add_zero]
  have hA1_last : A1.getLast hA1_ne = g ⟨0, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A1, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d + k2 + (L - d - k2 + 1 - 1) = L by omega, Nat.mod_self]
  have hA2_head : A2.head hA2_ne = g ⟨d, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [A2, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show k1 + (d - k1 + 1 - 1 - 0) = d by omega, Nat.mod_eq_of_lt (by omega : d < L)]
  have hA2_last : A2.getLast hA2_ne = g ⟨k1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [A2, List.length_reverse, List.getElem_reverse, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext; simp only [show d - k1 + 1 - 1 - (d - k1 + 1 - 1) = 0 by omega, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : k1 < L)]
  have hch1 : (u :: A1).IsChain G.Adj := by
    change ([u] ++ A1).IsChain G.Adj
    apply isChain_append [u] A1 (List.isChain_singleton u) (cycArc_chain (by omega) g hg_adj _ _)
    intro _ _; simp only [List.getLast_singleton, hA1_head]; exact hgu2
  have hch2 : (v :: A2).IsChain G.Adj := by
    change ([v] ++ A2).IsChain G.Adj
    apply isChain_append [v] A2 (List.isChain_singleton v)
      (isChain_reverse_symm (cycArc_chain (by omega) g hg_adj _ _))
    intro _ _; simp only [List.getLast_singleton, hA2_head]; exact hgv2
  have hvs_ch : vs.IsChain G.Adj := by
    apply isChain_append (u :: A1) (v :: A2) hch1 hch2
    intro _ _; simp only [List.getLast_cons hA1_ne, List.head_cons, hA1_last]; exact hgv0.symm
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne1 : u :: A1 ≠ [] := List.cons_ne_nil u A1
    have hne2 : v :: A2 ≠ [] := List.cons_ne_nil v A2
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    simp only [vs]
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    simp only [List.getLast_cons hA2_ne, List.head_cons, hA2_last]
    exact hgu1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

/- ### Section 4: Zero-Exhaustion Theorem C1 on `ZMod L` (`8 * min(|A|, |B|) <= 3 * L + 25`) -/

/-- Zero-exhaustion start-block charging on `ZMod L`: if `A' ⊆ ZMod L` (`L >= 13`) avoids `+3` and `+4`,
then for any `q1 ∈ {1, 2}, q2 ∈ {2, 3}` (`q1 ≠ q2`), `5 * |A'| <= 3 * |A' ∪ (A' + q1) ∪ (A' + q2)|`. -/
private lemma start_block_charging_zmod_strong {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A' : Finset (ZMod L))
    (hno3 : ∀ x ∈ A', x + 3 ∉ A') (hno4 : ∀ x ∈ A', x + 4 ∉ A')
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A'.card + (if q2 = 3 ∧ A'.Nonempty then 1 else 0) ≤
      3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := by
  let S := A'.filter (fun x => x - 1 ∉ A' ∧ x - 2 ∉ A')
  let blk : ZMod L → Finset (ZMod L) := fun s => A'.filter (fun x => x = s ∨ x = s + 1 ∨ x = s + 2)
  let Qblk : ZMod L → Finset (ZMod L) := fun s => blk s ∪ (blk s).image (· + q1) ∪ (blk s).image (· + q2)
  have hcover : A' ⊆ S.biUnion blk := by
    intro x hx
    rw [Finset.mem_biUnion]
    by_cases h2 : x - 2 ∈ A'
    · refine ⟨x - 2, ?_, ?_⟩
      · simp only [S, Finset.mem_filter]
        refine ⟨h2, fun h3 => hno3 (x - 2 - 1) h3 (by convert hx using 1; ring),
                    fun h4 => hno4 (x - 2 - 2) h4 (by convert hx using 1; ring)⟩
      · exact Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inr (by ring))⟩
    · by_cases h1 : x - 1 ∈ A'
      · refine ⟨x - 1, ?_, ?_⟩
        · simp only [S, Finset.mem_filter]
          refine ⟨h1, fun h11 => h2 (by convert h11 using 1; ring),
                      fun h12 => hno3 (x - 1 - 2) h12 (by convert hx using 1; ring)⟩
        · exact Finset.mem_filter.mpr ⟨hx, Or.inr (Or.inl (by ring))⟩
      · refine ⟨x, Finset.mem_filter.mpr ⟨hx, h1, h2⟩, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
  have hQdisj : (S : Set (ZMod L)).PairwiseDisjoint Qblk := by
    intro s1 hs1 s2 hs2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hmem_Q : ∀ s ∈ S, z ∈ Qblk s → ∃ a ∈ blk s, ∃ q : ZMod L, (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) ∧ z = a + q := by
      intro s _ hz
      simp only [Qblk, Finset.mem_union, Finset.mem_image] at hz
      rcases hz with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
      · exact ⟨z, h0, 0, Or.inl rfl, (add_zero z).symm⟩
      · exact ⟨a, ha, q1, by rcases hq1 with rfl | rfl <;> simp, rfl⟩
      · exact ⟨a, ha, q2, by rcases hq2 with rfl | rfl <;> simp, rfl⟩
    obtain ⟨a1, ha1, r1, hr1, hz_eq1⟩ := hmem_Q s1 hs1 hz1
    obtain ⟨a2, ha2, r2, hr2, hz_eq2⟩ := hmem_Q s2 hs2 hz2
    have hno_close : ∀ (s u : ZMod L), s ∈ S → u ∈ S → s ≠ u →
        ∀ x ∈ blk s, ∀ y ∈ blk u, y ≠ x ∧ y ≠ x + 1 ∧ y ≠ x + 2 ∧ y ≠ x + 3 := by
      intro s u hs hu hsu x hx y hy
      have hxA := (Finset.mem_filter.mp hx).1; have hyA := (Finset.mem_filter.mp hy).1
      have hxo := (Finset.mem_filter.mp hx).2; have hyo := (Finset.mem_filter.mp hy).2
      have hsA := (Finset.mem_filter.mp hs).1; have huA := (Finset.mem_filter.mp hu).1
      have hsno := (Finset.mem_filter.mp hs).2; have huno := (Finset.mem_filter.mp hu).2
      have h3 : y ≠ x + 3 := fun h => hno3 x hxA (h ▸ hyA)
      have hdiff_cases : ∀ (d : ZMod L), (d = 0 ∨ d = 1 ∨ d = 2) → y = x + d → False := by
        intro d hd hyx
        have hus : u - s = 0 ∨ u - s = 1 ∨ u - s = 2 ∨ u - s = 3 ∨ u - s = 4 ∨
                   s - u = 1 ∨ s - u = 2 := by
          rcases hxo with rfl | rfl | rfl <;> rcases hyo with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
          all_goals
            first
            | (left; linear_combination hyx)
            | (right; left; linear_combination hyx)
            | (right; right; left; linear_combination hyx)
            | (right; right; right; left; linear_combination hyx)
            | (right; right; right; right; left; linear_combination hyx)
            | (right; right; right; right; right; left; linear_combination -hyx)
            | (right; right; right; right; right; right; linear_combination -hyx)
        rcases hus with h | h | h | h | h | h | h
        · exact hsu (sub_eq_zero.mp h).symm
        · exact huno.1 (by convert hsA using 1; linear_combination h)
        · exact huno.2 (by convert hsA using 1; linear_combination h)
        · exact hno3 s hsA (by convert huA using 1; linear_combination -h)
        · exact hno4 s hsA (by convert huA using 1; linear_combination -h)
        · exact hsno.1 (by convert huA using 1; linear_combination h)
        · exact hsno.2 (by convert huA using 1; linear_combination h)
      exact ⟨fun h => hdiff_cases 0 (Or.inl rfl) (by simpa using h),
             hdiff_cases 1 (Or.inr (Or.inl rfl)),
             hdiff_cases 2 (Or.inr (Or.inr rfl)), h3⟩
    have h12 := hno_close s1 s2 hs1 hs2 hne a1 ha1 a2 ha2
    have h21 := hno_close s2 s1 hs2 hs1 hne.symm a2 ha2 a1 ha1
    have heq : a1 + r1 = a2 + r2 := hz_eq1.symm.trans hz_eq2
    rcases hr1 with rfl | rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact h12.1 (by linear_combination -heq)
      | exact h12.2.1 (by linear_combination -heq)
      | exact h12.2.2.1 (by linear_combination -heq)
      | exact h12.2.2.2 (by linear_combination -heq)
      | exact h21.2.1 (by linear_combination heq)
      | exact h21.2.2.1 (by linear_combination heq)
      | exact h21.2.2.2 (by linear_combination heq)
  have hlocal : ∀ s ∈ S, 5 * (blk s).card + (if q2 = 3 then 1 else 0) ≤ 3 * (Qblk s).card := by
    intro s hs
    have hsA : s ∈ A' := (Finset.mem_filter.mp hs).1
    have hs_in : s ∈ blk s := Finset.mem_filter.mpr ⟨hsA, Or.inl rfl⟩
    have hinj6 : Set.InjOn (fun i : ℕ => s + (i : ZMod L)) ((Finset.range 6) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have h0 : (a : ZMod L) = (b : ZMod L) := add_left_cancel hab
      have hv := congrArg ZMod.val h0
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hcard_from : ∀ T : Finset ℕ, (∀ i ∈ T, i < 6) → (∀ i ∈ T, s + (i : ZMod L) ∈ Qblk s) →
        T.card ≤ (Qblk s).card := by
      intro T hT6 hTQ
      exact Finset.card_le_card_of_injOn _ (fun i hi => hTQ i hi)
        (hinj6.mono (fun i hi => Finset.mem_range.mpr (hT6 i hi)))
    have hmem_add : ∀ x ∈ blk s, x ∈ Qblk s ∧ x + q1 ∈ Qblk s ∧ x + q2 ∈ Qblk s := by
      intro x hx
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx),
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
    have hne23 : (2 : ZMod L) ≠ 3 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega),
          show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv
      omega
    by_cases h1 : s + 1 ∈ A' <;> by_cases h2 : s + 2 ∈ A'
    · have hblk_le : (blk s).card ≤ 3 := by
        have hsub : blk s ⊆ {s, s + 1, s + 2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
        calc (blk s).card ≤ ({s, s + 1, s + 2} : Finset (ZMod L)).card := Finset.card_le_card hsub
          _ ≤ 3 := by
            have := Finset.card_insert_le s {s + 1, s + 2}
            have := Finset.card_le_two (a := s + 1) (b := s + 2); omega
      have hs1 : s + 1 ∈ blk s := Finset.mem_filter.mpr ⟨h1, Or.inr (Or.inl rfl)⟩
      have hs2 : s + 2 ∈ blk s := Finset.mem_filter.mpr ⟨h2, Or.inr (Or.inr rfl)⟩
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ5 : 5 ≤ (Qblk s).card := by simpa using hT
        rw [if_neg hne23]; omega
      · have hT := hcard_from {0, 1, 2, 3, 4, 5} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add s hs_in).2.2 using 1; norm_num
          · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ6 : 6 ≤ (Qblk s).card := by simpa using hT
        rw [if_pos rfl]; omega
      · exact absurd rfl hq12
      · have hT := hcard_from {0, 1, 2, 3, 4, 5} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add s hs_in).2.2 using 1; norm_num
          · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ6 : 6 ≤ (Qblk s).card := by simpa using hT
        rw [if_pos rfl]; omega
    · have hblk_le : (blk s).card ≤ 2 := by
        have hsub : blk s ⊆ {s, s + 1} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h2
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hs1 : s + 1 ∈ blk s := Finset.mem_filter.mpr ⟨h1, Or.inr (Or.inl rfl)⟩
      have hQ4 : 4 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
      split_ifs <;> omega
    · have hblk_le : (blk s).card ≤ 2 := by
        have hsub : blk s ⊆ {s, s + 2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h1
          · exact Or.inr rfl
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hs2 : s + 2 ∈ blk s := Finset.mem_filter.mpr ⟨h2, Or.inr (Or.inr rfl)⟩
      have hQ4 : 4 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring)
          simpa using hT
      split_ifs <;> omega
    · have hblk_le : (blk s).card ≤ 1 := by
        have hsub : blk s ⊆ {s} := by
          intro x hx; simp only [Finset.mem_singleton]
          rcases (Finset.mem_filter.mp hx).2 with rfl | rfl | rfl
          · rfl
          · exact absurd (Finset.mem_filter.mp hx).1 h1
          · exact absurd (Finset.mem_filter.mp hx).1 h2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hQ3 : 3 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · have hT := hcard_from {0, 1, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 2, 3} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · convert (hmem_add s hs_in).2.1 using 1; norm_num
            · convert (hmem_add s hs_in).2.2 using 1; norm_num)
          simpa using hT
      split_ifs <;> omega
  have hQsub : S.biUnion Qblk ⊆ A' ∪ A'.image (· + q1) ∪ A'.image (· + q2) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨s, _, hzs⟩ := hz
    simp only [Qblk, Finset.mem_union, Finset.mem_image] at hzs ⊢
    rcases hzs with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mp h0).1)
    · exact Or.inl (Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩)
    · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
  have hbonus : (if q2 = 3 ∧ A'.Nonempty then 1 else 0) ≤ ∑ _s ∈ S, (if q2 = 3 then 1 else 0) := by
    split_ifs with h1 h2
    · obtain ⟨x, hx⟩ := h1.2
      obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.mp (hcover hx)
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
      simpa using hpos
    · exact absurd h1.1 h2
    · simp
    · simp
  calc 5 * A'.card + (if q2 = 3 ∧ A'.Nonempty then 1 else 0)
      ≤ 5 * (S.biUnion blk).card + ∑ _s ∈ S, (if q2 = 3 then 1 else 0) :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 (Finset.card_le_card hcover)) hbonus
    _ ≤ 5 * (∑ s ∈ S, (blk s).card) + ∑ _s ∈ S, (if q2 = 3 then 1 else 0) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 5 Finset.card_biUnion_le) _
    _ = ∑ s ∈ S, (5 * (blk s).card + (if q2 = 3 then 1 else 0)) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ∑ s ∈ S, 3 * (Qblk s).card := Finset.sum_le_sum hlocal
    _ = 3 * ∑ s ∈ S, (Qblk s).card := (Finset.mul_sum _ _ _).symm
    _ = 3 * (S.biUnion Qblk).card := by rw [Finset.card_biUnion hQdisj]
    _ ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := Nat.mul_le_mul_left 3 (Finset.card_le_card hQsub)

private def inList6 (b0 b3 b4 b7 b8 b10 : Bool) : List ℕ :=
  (if b0 then [0] else []) ++ [2] ++ (if b3 then [3] else []) ++ (if b4 then [4] else []) ++
  [5] ++ (if b7 then [7] else []) ++ (if b8 then [8] else []) ++ (if b10 then [10] else [])

private def ok6 (b0 b3 b4 b7 b8 b10 : Bool) : Bool :=
  let L := inList6 b0 b3 b4 b7 b8 b10
  L.all (fun i =>
    !(L.contains (i + 4)) &&
    (!(L.contains (i + 3)) || i == 2 || i == 4 || i == 5))

private def qCnt6 (b0 b3 b4 b7 b8 b10 : Bool) (q1 q2 : ℕ) : ℕ :=
  let L := inList6 b0 b3 b4 b7 b8 b10
  ((List.range 14).filter (fun j =>
    L.contains j || (q1 ≤ j && L.contains (j - q1)) || (q2 ≤ j && L.contains (j - q2)))).length

private lemma inList6_nodup (b0 b3 b4 b7 b8 b10 : Bool) :
    (inList6 b0 b3 b4 b7 b8 b10).Nodup := by
  cases b0 <;> cases b3 <;> cases b4 <;> cases b7 <;> cases b8 <;> cases b10 <;> decide

private lemma mem_inList6_imp (b0 b3 b4 b7 b8 b10 : Bool) (i : ℕ)
    (h : i ∈ inList6 b0 b3 b4 b7 b8 b10) :
    (b0 = true ∧ i = 0) ∨ i = 2 ∨ (b3 = true ∧ i = 3) ∨ (b4 = true ∧ i = 4) ∨
    i = 5 ∨ (b7 = true ∧ i = 7) ∨ (b8 = true ∧ i = 8) ∨ (b10 = true ∧ i = 10) := by
  revert h
  cases b0 <;> cases b3 <;> cases b4 <;> cases b7 <;> cases b8 <;> cases b10 <;>
    simp [inList6]

private lemma qCnt6_eq_card (b0 b3 b4 b7 b8 b10 : Bool) (Iin : Finset ℕ) (n1 n2 : ℕ)
    (hmem : ∀ i, i ∈ inList6 b0 b3 b4 b7 b8 b10 ↔ i ∈ Iin) :
    qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 =
      ((Finset.range 14).filter (fun j =>
        j ∈ Iin ∨ (n1 ≤ j ∧ j - n1 ∈ Iin) ∨ (n2 ≤ j ∧ j - n2 ∈ Iin))).card := by
  dsimp only [qCnt6]
  let L6 := inList6 b0 b3 b4 b7 b8 b10
  let pred : ℕ → Bool := fun j =>
    L6.contains j || (n1 ≤ j && L6.contains (j - n1)) || (n2 ≤ j && L6.contains (j - n2))
  have hnd : ((List.range 14).filter pred).Nodup := List.Nodup.filter pred List.nodup_range
  change ((List.range 14).filter pred).length = _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp only [pred, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
  change (j < 14 ∧ ((j ∈ L6 ∨ n1 ≤ j ∧ j - n1 ∈ L6) ∨ n2 ≤ j ∧ j - n2 ∈ L6)) ↔ _
  simp only [L6, hmem]; tauto

private lemma fin6_charging_check :
    ∀ b0 b3 b4 b7 b8 b10 : Bool,
      ok6 b0 b3 b4 b7 b8 b10 = true →
      5 * (inList6 b0 b3 b4 b7 b8 b10).length ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 1 2 + 2 ∧
      5 * (inList6 b0 b3 b4 b7 b8 b10).length + 1 ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 1 3 ∧
      5 * (inList6 b0 b3 b4 b7 b8 b10).length + 1 ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 2 3 := by decide

/-- Full Component Charging Lemma (`THEOREM_C_ALPHA_CROSSING_PROOF.md` Step 3):
for any nonempty dist-4-free `A ⊆ ZMod L` (`L >= 13`) whose `H3(A)` is either empty or contained in
`{y0, y0 + 2, y0 + 3}` for some `y0 ∈ H3(A)`:
- `5 * |A| <= 3 * |A + {0, 1, 2}| + 2`
- `5 * |A| + 1 <= 3 * |A + {0, 1, 3}|` and `5 * |A| + 1 <= 3 * |A + {0, 2, 3}|`. -/
private lemma full_component_charging_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hAne : A.Nonempty)
    (hno4 : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ y0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = y0 ∨ x = y0 + 2 ∨ x = y0 + 3)
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A.card + (if q2 = 3 then 1 else 0) ≤
      3 * (A ∪ A.image (· + q1) ∪ A.image (· + q2)).card + (if q2 = 2 then 2 else 0) := by
  rcases hH3 with hemp | ⟨y0, hy0, hH3_sub⟩
  · have hno3 : ∀ x ∈ A, x + 3 ∉ A := fun x hx hx3 => by
      have hmem : x ∈ A.filter (fun z => z + 3 ∈ A) := Finset.mem_filter.mpr ⟨hx, hx3⟩
      rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty x)
    have h1 := start_block_charging_zmod_strong hL A hno3 hno4 q1 q2 hq1 hq2 hq12
    simp only [hAne, and_true] at h1
    split_ifs at h1 ⊢ <;> omega
  · have hy0A : y0 ∈ A := (Finset.mem_filter.mp hy0).1
    have hy3A : y0 + 3 ∈ A := (Finset.mem_filter.mp hy0).2
    let loI : ℕ := if y0 - 2 ∈ A then 0 else 2
    let hiI : ℕ := if y0 + 6 ∈ A then (if y0 + 8 ∈ A then 10 else 8) else (if y0 + 5 ∈ A then 7 else 5)
    let pos : ℕ → ZMod L := fun i => y0 - 2 + (i : ZMod L)
    have hspan_lt : hiI + 4 - loI ≤ L := by
      by_cases h13 : 14 ≤ L
      · dsimp only [loI, hiI]; split_ifs <;> omega
      · have hL13 : L = 13 := by omega
        by_contra hbig
        have hlo0 : loI = 0 := by dsimp only [loI, hiI] at hbig ⊢; split_ifs at hbig ⊢ <;> omega
        have hhi10 : hiI = 10 := by dsimp only [loI, hiI] at hbig ⊢; split_ifs at hbig ⊢ <;> omega
        have hm2 : y0 - 2 ∈ A := by
          by_contra h; dsimp only [loI] at hlo0; rw [if_neg h] at hlo0; omega
        have hp8 : y0 + 8 ∈ A := by
          by_contra h; dsimp only [hiI] at hhi10; split_ifs at hhi10 <;> omega
        have h8_3 : (y0 + 8) + 3 = y0 - 2 := by
          have h13z : (13 : ZMod L) = 0 := by
            have h1 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
            have h2 : ((13 : ℕ) : ZMod L) = ((L : ℕ) : ZMod L) := congrArg (Nat.cast : ℕ → ZMod L) hL13.symm
            simpa using h2.trans h1
          linear_combination h13z
        have h8H3 : y0 + 8 ∈ A.filter (fun x => x + 3 ∈ A) := Finset.mem_filter.mpr ⟨hp8, h8_3 ▸ hm2⟩
        rcases hH3_sub _ h8H3 with h | h | h
        · have h80 : (8 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h80
          rw [show (8 : ZMod L).val = 8 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 8) (by omega),
              ZMod.val_zero] at hv; omega
        · have h60 : (6 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h60
          rw [show (6 : ZMod L).val = 6 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 6) (by omega),
              ZMod.val_zero] at hv; omega
        · have h50 : (5 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h50
          rw [show (5 : ZMod L).val = 5 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 5) (by omega),
              ZMod.val_zero] at hv; omega
    have hpos_inj : Set.InjOn pos ((Finset.Icc loI (hiI + 3)) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have h0 : (a : ZMod L) = (b : ZMod L) := add_left_cancel hab
      rcases le_total a b with hle | hle
      · have hd : ((b - a : ℕ) : ZMod L) = 0 := by
          rw [Nat.cast_sub hle]; linear_combination -h0
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      · have hd : ((a - b : ℕ) : ZMod L) = 0 := by
          rw [Nat.cast_sub hle]; linear_combination h0
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    let W_in : Finset (ZMod L) := (Finset.Icc loI hiI).image pos
    let A_in : Finset (ZMod L) := A ∩ W_in
    let A_out : Finset (ZMod L) := A \ A_in
    have hdisj_io : Disjoint A_in A_out := disjoint_sdiff_self_right
    have hunion_io : A_in ∪ A_out = A := Finset.union_sdiff_of_subset Finset.inter_subset_left
    have hne_z : ∀ c : ℕ, 1 ≤ c → c < L → (c : ZMod L) ≠ 0 := by
      intro c hc1 hcl h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hcl, ZMod.val_zero] at hv; omega
    have hnot_h3 : ∀ z : ZMod L, z ≠ y0 → z ≠ y0 + 2 → z ≠ y0 + 3 → z + 3 ∈ A → z ∉ A := by
      intro z h0 h2 h3 hz3 hz
      rcases hH3_sub z (Finset.mem_filter.mpr ⟨hz, hz3⟩) with rfl | rfl | rfl
      · exact h0 rfl
      · exact h2 rfl
      · exact h3 rfl
    have hgap_left : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → pos loI - (k : ZMod L) ∉ A := by
      intro k hk1 hk3
      dsimp only [loI, pos]
      split_ifs with hm2
      · have hsimp : y0 - 2 + ((0 : ℕ) : ZMod L) - (k : ZMod L) = y0 - ((k + 2 : ℕ) : ZMod L) := by push_cast; ring
        rw [hsimp]
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · refine hnot_h3 _ (fun h => hne_z 3 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 6 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hy0A using 1; norm_num
        · intro h4; exact hno4 (y0 - 4) (by convert h4 using 1; norm_num) (by convert hy0A using 1; ring)
        · refine hnot_h3 _ (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 7 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 8 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hm2 using 1; norm_num; ring
      · have hsimp : y0 - 2 + ((2 : ℕ) : ZMod L) - (k : ZMod L) = y0 - (k : ZMod L) := by push_cast; ring
        rw [hsimp]
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · intro h1; exact hno4 (y0 - 1) (by simpa using h1) (by convert hy3A using 1; ring)
        · simpa using hm2
        · refine hnot_h3 _ (fun h => hne_z 3 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 6 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hy0A using 1; norm_num
    have hgap_right : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → pos hiI + (k : ZMod L) ∉ A := by
      intro k hk1 hk3
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      dsimp only [hiI, pos]
      split_ifs with h6 h8 h5
      · rcases hk_cases with rfl | rfl | rfl
        · intro h9; exact hnot_h3 (y0 + 6)
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 4 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h9 using 1; norm_num; ring) h6
        · intro h10; exact hno4 (y0 + 6) h6 (by convert h10 using 1; norm_num; ring)
        · intro h11; exact hnot_h3 (y0 + 8)
            (fun h => hne_z 8 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 5 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h11 using 1; norm_num; ring) h8
      · rcases hk_cases with rfl | rfl | rfl
        · intro h7; exact hno4 (y0 + 3) hy3A (by convert h7 using 1; norm_num; ring)
        · intro h8'; exact h8 (by convert h8' using 1; norm_num; ring)
        · intro h9; exact hnot_h3 (y0 + 6)
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 4 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h9 using 1; norm_num; ring) h6
      · rcases hk_cases with rfl | rfl | rfl
        · intro h6'; exact h6 (by convert h6' using 1; norm_num; ring)
        · intro h7; exact hno4 (y0 + 3) hy3A (by convert h7 using 1; norm_num; ring)
        · intro h8'; exact hnot_h3 (y0 + 5)
            (fun h => hne_z 5 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 2 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h8' using 1; norm_num; ring) h5
      · rcases hk_cases with rfl | rfl | rfl
        · intro h4; exact hno4 y0 hy0A (by convert h4 using 1; norm_num; ring)
        · intro h5'; exact h5 (by convert h5' using 1; norm_num; ring)
        · intro h6'; exact h6 (by convert h6' using 1; norm_num; ring)
    have hAout_no3 : ∀ x ∈ A_out, x + 3 ∉ A_out := by
      intro x hx hx3
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hx3A : x + 3 ∈ A := (Finset.mem_sdiff.mp hx3).1
      have hxnot : x ∉ A_in := (Finset.mem_sdiff.mp hx).2
      have hW_mem : ∀ i : ℕ, loI ≤ i → i ≤ hiI → pos i ∈ W_in := fun i h1 h2 =>
        Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
      have hlo_le2 : loI ≤ 2 := by dsimp only [loI]; split_ifs <;> omega
      have h5_le_hi : 5 ≤ hiI := by dsimp only [hiI]; split_ifs <;> omega
      rcases hH3_sub x (Finset.mem_filter.mpr ⟨hxA, hx3A⟩) with rfl | rfl | rfl
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 2 hlo_le2 (by omega) using 1; dsimp only [pos]; norm_num⟩)
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 4 (by omega) (by omega) using 1; dsimp only [pos]; norm_num; ring⟩)
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 5 (by omega) h5_le_hi using 1; dsimp only [pos]; norm_num; ring⟩)
    have hAout_no4 : ∀ x ∈ A_out, x + 4 ∉ A_out := fun x hx hx4 =>
      hno4 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx4).1
    let Qop : Finset (ZMod L) → Finset (ZMod L) := fun X => X ∪ X.image (· + q1) ∪ X.image (· + q2)
    have hQdisj_io : Disjoint (Qop A_in) (Qop A_out) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hmemQ : ∀ X : Finset (ZMod L), z ∈ Qop X → ∃ x ∈ X, ∃ r : ℕ, r ≤ 3 ∧ z = x + (r : ZMod L) := by
        intro X hz
        simp only [Qop, Finset.mem_union, Finset.mem_image] at hz
        rcases hz with (h0 | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
        · exact ⟨z, h0, 0, by omega, by simp⟩
        · rcases hq1 with rfl | rfl
          · exact ⟨x, hx, 1, by omega, by norm_num⟩
          · exact ⟨x, hx, 2, by omega, by norm_num⟩
        · rcases hq2 with rfl | rfl
          · exact ⟨x, hx, 2, by omega, by norm_num⟩
          · exact ⟨x, hx, 3, by omega, by norm_num⟩
      obtain ⟨x1, hx1, r1, hr1, hz_eq1⟩ := hmemQ A_in hz1
      obtain ⟨x2, hx2, r2, hr2, hz_eq2⟩ := hmemQ A_out hz2
      have hx2A : x2 ∈ A := (Finset.mem_sdiff.mp hx2).1
      have hx2not : x2 ∉ W_in := fun hw => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mpr ⟨hx2A, hw⟩)
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx1).2
      simp only [Finset.mem_Icc] at hi1
      have hx2_eq : x2 = pos i1 + (r1 : ZMod L) - (r2 : ZMod L) := by linear_combination hz_eq1 - hz_eq2
      by_cases hge : r2 ≤ i1 + r1
      · let j := i1 + r1 - r2
        have hx2_pos : x2 = pos j := by
          rw [hx2_eq]; dsimp only [pos, j]
          rw [Nat.cast_sub hge, Nat.cast_add]; ring
        by_cases hj_lo : j < loI
        · have hk1 : 1 ≤ loI - j := by omega
          have hk3 : loI - j ≤ 3 := by omega
          have hcast : ((loI - j : ℕ) : ZMod L) = (loI : ZMod L) - (j : ZMod L) := Nat.cast_sub (by omega)
          have heq : x2 = pos loI - ((loI - j : ℕ) : ZMod L) := by
            rw [hx2_pos, hcast]; dsimp only [pos]; ring
          exact hgap_left (loI - j) hk1 hk3 (heq ▸ hx2A)
        · by_cases hj_hi : j ≤ hiI
          · exact hx2not (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩, hx2_pos.symm⟩)
          · have hk1 : 1 ≤ j - hiI := by omega
            have hk3 : j - hiI ≤ 3 := by omega
            have hcast : ((j - hiI : ℕ) : ZMod L) = (j : ZMod L) - (hiI : ZMod L) := Nat.cast_sub (by omega)
            have heq : x2 = pos hiI + ((j - hiI : ℕ) : ZMod L) := by
              rw [hx2_pos, hcast]; dsimp only [pos]; ring
            exact hgap_right (j - hiI) hk1 hk3 (heq ▸ hx2A)
      · have hk1 : 1 ≤ loI + r2 - (i1 + r1) := by omega
        have hk3 : loI + r2 - (i1 + r1) ≤ 3 := by omega
        have hcast : ((loI + r2 - (i1 + r1) : ℕ) : ZMod L) = (loI : ZMod L) + (r2 : ZMod L) - ((i1 : ZMod L) + (r1 : ZMod L)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
        have heq : x2 = pos loI - ((loI + r2 - (i1 + r1) : ℕ) : ZMod L) := by
          rw [hx2_eq, hcast]; dsimp only [pos]; ring
        exact hgap_left (loI + r2 - (i1 + r1)) hk1 hk3 (heq ▸ hx2A)
    have h_out : 5 * A_out.card ≤ 3 * (Qop A_out).card := by
      have h1 := start_block_charging_zmod_strong hL A_out hAout_no3 hAout_no4 q1 q2 hq1 hq2 hq12
      change 5 * A_out.card + _ ≤ 3 * (Qop A_out).card at h1
      omega
    -- Bound A_in via fin6_charging_check (only 6 free booleans)!
    let Iin : Finset ℕ := (Finset.Icc loI hiI).filter (fun i => pos i ∈ A)
    have hAin_card : A_in.card = Iin.card := by
      symm
      refine Finset.card_bij (fun i _ => pos i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩⟩
      · intro a ha b hb hab
        exact hpos_inj
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2; omega⟩)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2; omega⟩) hab
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_inter.mp hz).1⟩, rfl⟩
    have h2in : 2 ∈ Iin := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩,
       by dsimp only [pos]; convert hy0A using 1; norm_num⟩
    have h5in : 5 ∈ Iin := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩,
       by dsimp only [pos]; convert hy3A using 1; norm_num; ring⟩
    have h1out : 1 ∉ Iin := fun h => hno4 (pos 1) (Finset.mem_filter.mp h).2 (by dsimp only [pos]; convert hy3A using 1; norm_num; ring)
    have h6out : 6 ∉ Iin := fun h => hno4 y0 hy0A (by have h' := (Finset.mem_filter.mp h).2; dsimp only [pos] at h'; convert h' using 1; norm_num; ring)
    have h9out : 9 ∉ Iin := fun h => hno4 (y0 + 3) hy3A (by have h' := (Finset.mem_filter.mp h).2; dsimp only [pos] at h'; convert h' using 1; norm_num; ring)
    let b0 := decide (0 ∈ Iin); let b3 := decide (3 ∈ Iin); let b4 := decide (4 ∈ Iin)
    let b7 := decide (7 ∈ Iin); let b8 := decide (8 ∈ Iin); let b10 := decide (10 ∈ Iin)
    let L6 := inList6 b0 b3 b4 b7 b8 b10
    have hL6_nodup : L6.Nodup := inList6_nodup b0 b3 b4 b7 b8 b10
    have hL6_mem : ∀ i : ℕ, i ∈ L6 ↔ i ∈ Iin := by
      intro i
      have hi11 : i ∈ Iin → i ≤ 10 := fun h => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
        dsimp only [hiI] at this; split_ifs at this <;> omega
      constructor
      · intro h
        have hcases := mem_inList6_imp b0 b3 b4 b7 b8 b10 i h
        rcases hcases with ⟨hb, rfl⟩ | rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩
        · exact of_decide_eq_true hb
        · exact h2in
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
        · exact h5in
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
      · intro hi
        have hle := hi11 hi
        dsimp only [L6, inList6]
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hb : b0 = true := decide_eq_true hi; simp [hb]
        · exact absurd hi h1out
        · simp
        · have hb : b3 = true := decide_eq_true hi; simp [hb]
        · have hb : b4 = true := decide_eq_true hi; simp [hb]
        · simp
        · exact absurd hi h6out
        · have hb : b7 = true := decide_eq_true hi; simp [hb]
        · have hb : b8 = true := decide_eq_true hi; simp [hb]
        · exact absurd hi h9out
        · have hb : b10 = true := decide_eq_true hi; simp [hb]
    have hL6_len : L6.length = Iin.card := by
      rw [← List.toFinset_card_of_nodup hL6_nodup]
      congr 1; ext i; rw [List.mem_toFinset, hL6_mem]
    have hok6 : ok6 b0 b3 b4 b7 b8 b10 = true := by
      dsimp only [ok6]
      rw [List.all_eq_true]
      intro i hi
      have hiIn : i ∈ Iin := (hL6_mem i).mp hi
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_false_iff_not, beq_iff_eq]
      constructor
      · intro h4
        have h4I : i + 4 ∈ Iin := (hL6_mem (i + 4)).mp h4
        exact hno4 (pos i) (Finset.mem_filter.mp hiIn).2
          (by have h' := (Finset.mem_filter.mp h4I).2; dsimp only [pos] at h' ⊢; convert h' using 1; push_cast; ring)
      · by_cases h3 : i + 3 ∈ L6
        · have h3I : i + 3 ∈ Iin := (hL6_mem (i + 3)).mp h3
          have hH3i : pos i ∈ A.filter (fun x => x + 3 ∈ A) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiIn).2,
              by have h' := (Finset.mem_filter.mp h3I).2; dsimp only [pos] at h' ⊢; convert h' using 1; push_cast; ring⟩
          have hi_in_icc : i ∈ Finset.Icc loI (hiI + 3) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hiIn).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiIn).1).2; omega⟩
          rcases hH3_sub (pos i) hH3i with h | h | h
          · left; left; right
            have h2icc : 2 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h2icc (by rw [h]; dsimp only [pos]; norm_num)
          · left; right
            have h4icc : 4 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h4icc (by rw [h]; dsimp only [pos]; norm_num; ring)
          · right
            have h5icc : 5 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h5icc (by rw [h]; dsimp only [pos]; norm_num; ring)
        · left; left; left; exact h3
    have hchk := fin6_charging_check b0 b3 b4 b7 b8 b10 hok6
    have hpopQ_le : ∀ (n1 n2 : ℕ), q1 = (n1 : ZMod L) → q2 = (n2 : ZMod L) → n1 ≤ 3 → n2 ≤ 3 →
        qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 ≤ (Qop A_in).card := by
      intro n1 n2 hn1 hn2 hn1_le hn2_le
      let Jq : Finset ℕ := (Finset.range 14).filter (fun j =>
        j ∈ Iin ∨ (n1 ≤ j ∧ j - n1 ∈ Iin) ∨ (n2 ≤ j ∧ j - n2 ∈ Iin))
      have hJq_eq : qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 = Jq.card :=
        qCnt6_eq_card b0 b3 b4 b7 b8 b10 Iin n1 n2 hL6_mem
      rw [hJq_eq]
      have hJq_icc : ∀ j ∈ Jq, j ∈ Finset.Icc loI (hiI + 3) := by
        intro j hj
        have hor := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_Icc]
        rcases hor with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1; omega
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1; omega
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1; omega
      have hmaps : Set.MapsTo pos (Jq : Set ℕ) (Qop A_in : Set (ZMod L)) := by
        intro j hj
        have hor := (Finset.mem_filter.mp hj).2
        have hmem_Ain : ∀ i ∈ Iin, pos i ∈ A_in := fun i hi =>
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩⟩
        simp only [Finset.mem_coe, Qop, Finset.mem_union, Finset.mem_image]
        rcases hor with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl (hmem_Ain j h0))
        · exact Or.inl (Or.inr ⟨pos (j - n1), hmem_Ain _ h2, by dsimp only [pos]; rw [hn1, Nat.cast_sub h1]; ring⟩)
        · exact Or.inr ⟨pos (j - n2), hmem_Ain _ h2, by dsimp only [pos]; rw [hn2, Nat.cast_sub h1]; ring⟩
      exact Finset.card_le_card_of_injOn pos hmaps (hpos_inj.mono (fun j hj => hJq_icc j hj))
    have h_in : 5 * A_in.card + (if q2 = 3 then 1 else 0) ≤
        3 * (Qop A_in).card + (if q2 = 2 then 2 else 0) := by
      have hlen_eq : A_in.card = (inList6 b0 b3 b4 b7 b8 b10).length := by
        rw [hAin_card, ← hL6_len]
      have hne23 : (2 : ZMod L) ≠ 3 := by
        intro h; have hv := congrArg ZMod.val h
        rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega),
            show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv; omega
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hq := hpopQ_le 1 2 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_neg hne23, if_pos rfl]; omega
      · have hq := hpopQ_le 1 3 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_pos rfl, if_neg hne23.symm]; omega
      · exact absurd rfl hq12
      · have hq := hpopQ_le 2 3 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_pos rfl, if_neg hne23.symm]; omega
    have hA_card_eq : A.card = A_in.card + A_out.card := by
      rw [← hunion_io, Finset.card_union_of_disjoint hdisj_io]
    have hQsub : Qop A_in ∪ Qop A_out ⊆ Qop A := by
      intro z hz
      have hmono : ∀ X : Finset (ZMod L), X ⊆ A → Qop X ⊆ Qop A := fun X hXA =>
        Finset.union_subset_union (Finset.union_subset_union hXA (Finset.image_subset_image hXA))
          (Finset.image_subset_image hXA)
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact hmono A_in Finset.inter_subset_left h1
      · exact hmono A_out Finset.sdiff_subset h2
    have hQ_card_ge : (Qop A_in).card + (Qop A_out).card ≤ (Qop A).card := by
      rw [← Finset.card_union_of_disjoint hQdisj_io]
      exact Finset.card_le_card hQsub
    change 5 * A.card + (if q2 = 3 then 1 else 0) ≤ 3 * (Qop A).card + (if q2 = 2 then 2 else 0)
    omega

/-- Pure `ZMod L` asymmetric Theorem C1 core (`5 * |A| + 3 * |B| <= 3 * L + 25` when `|H3(A)| <= 2`). -/

private lemma zmod_val_small {L : ℕ} [NeZero L] (n : ℕ) (hn : n < L) :
    ((n : ℕ) : ZMod L).val = n := ZMod.val_natCast_of_lt hn

private lemma mod_eq_imp_sum {L a b c : ℕ} (ha : a < L) (hb : b < L) (_hc : c < L)
    (h : (a + b) % L = c) : a + b = c ∨ a + b = L + c := by
  rcases Nat.lt_or_ge (a + b) L with hlt | hge
  · left; rw [Nat.mod_eq_of_lt hlt] at h; omega
  · right
    have h1 : a + b = L + (a + b - L) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
    omega

private lemma thm_c1_asym_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hA_no4 : ∀ x ∈ A, x + 4 ∉ A) (hB_no4 : ∀ x ∈ B, x + 4 ∉ B)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ y0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = y0 ∨ x = y0 + 2 ∨ x = y0 + 3)
    (hcr : ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A →
      ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    5 * A.card + 3 * B.card ≤ 3 * L + 14 := by
  by_cases hAemp : A = ∅
  · subst hAemp
    have hB_le : B.card ≤ L := by simpa [ZMod.card] using Finset.card_le_univ B
    simp; omega
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
  let Sk : ℕ → Finset (ZMod L) := fun k => B.filter (fun y => y + (k : ZMod L) ∈ A)
  -- Helper: (z - w).val + (w - z).val = L when z ≠ w
  have hval_neg : ∀ z w : ZMod L, z ≠ w → (z - w).val + (w - z).val = L := by
    intro z w hne
    have hpos1 : 0 < (z - w).val := by
      by_contra h0; exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega)))
    have hpos2 : 0 < (w - z).val := by
      by_contra h0; exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))).symm
    have hsum : ((z - w).val + (w - z).val) % L = 0 := by
      rw [← ZMod.val_add, show (z - w) + (w - z) = 0 by ring, ZMod.val_zero]
    have hlt1 := ZMod.val_lt (z - w); have hlt2 := ZMod.val_lt (w - z)
    have hcases := mod_eq_imp_sum hlt1 hlt2 (by omega) hsum
    omega
  -- Bound |S_3| <= 3
  have hS3 : (Sk 3).card ≤ 3 := by
    by_cases hemp : Sk 3 = ∅
    · simp [hemp]
    · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let T := (Sk 3).image (fun y : ZMod L => (y - y0 + 2).val)
      have hT_card : T.card = (Sk 3).card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab
        have : a - y0 + 2 = b - y0 + 2 := (ZMod.val_injective L) hab
        linear_combination this
      have hT_sub : ∀ a ∈ T, a < 5 := by
        intro a ha
        simp only [T, Finset.mem_image] at ha
        obtain ⟨y, hy, rfl⟩ := ha
        have h1 := hcr 3 3 (by omega) (by omega) rfl y0 (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
          y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
        have hlt := ZMod.val_lt (y - y0)
        rw [ZMod.val_add, show (2 : ZMod L).val = 2 from by simpa using zmod_val_small (L := L) 2 (by omega)]
        by_cases hsm : (y - y0).val < 3
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hbig : L - 2 ≤ (y - y0).val := by omega
          rw [show (y - y0).val + 2 = L + ((y - y0).val + 2 - L) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      have hT_diam : ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ≤ 2 := by
        intro a ha b hb hab
        simp only [T, Finset.mem_image] at ha hb
        obtain ⟨y1, hy1, rfl⟩ := ha; obtain ⟨y2, hy2, rfl⟩ := hb
        have ha5 := hT_sub _ (Finset.mem_image.mpr ⟨y1, hy1, rfl⟩)
        have hb5 := hT_sub _ (Finset.mem_image.mpr ⟨y2, hy2, rfl⟩)
        have h1 := hcr 3 3 (by omega) (by omega) rfl y1 (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy1).2
          y2 (Finset.mem_filter.mp hy2).1 (Finset.mem_filter.mp hy2).2
        have hsub : (y2 - y1).val = (y2 - y0 + 2).val - (y1 - y0 + 2).val := by
          have heq : y2 - y1 = (y2 - y0 + 2) - (y1 - y0 + 2) := by ring
          have hadd : ((y1 - y0 + 2).val + (y2 - y1).val) % L = (y2 - y0 + 2).val := by
            rw [← ZMod.val_add]; congr 1; ring
          have hlt := ZMod.val_lt (y2 - y1)
          have hcases := mod_eq_imp_sum (by omega) hlt (by omega) hadd
          omega
        omega
      by_contra hgt3
      push Not at hgt3
      let e := T.orderEmbOfFin rfl
      have h0 : e ⟨0, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨0, by omega⟩
      have h3 : e ⟨3, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨3, by omega⟩
      have s01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (by show 0 < 1; omega)
      have s12 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ := e.strictMono (by show 1 < 2; omega)
      have s23 : e ⟨2, by omega⟩ < e ⟨3, by omega⟩ := e.strictMono (by show 2 < 3; omega)
      have hd := hT_diam _ h0 _ h3 (by omega)
      omega
  -- Bounds on a1, a5 when both S1, S5 nonempty
  let a1 := (Sk 1 \ Sk 3).card
  let a5 := (Sk 5 \ Sk 3).card
  let a2 := (Sk 2 \ Sk 3).card
  let a4 := (Sk 4 \ Sk 3).card
  have ha15 : (Sk 1 = ∅ ∨ Sk 5 = ∅) ∨ (a1 ≤ 1 ∧ a5 ≤ 1) := by
    by_cases h1e : Sk 1 = ∅
    · exact Or.inl (Or.inl h1e)
    · by_cases h5e : Sk 5 = ∅
      · exact Or.inl (Or.inr h5e)
      · right
        obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
        obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr h5e
        refine ⟨?_, ?_⟩
        · let T1 := (Sk 1 \ Sk 3).image (fun x : ZMod L => (x - y0).val)
          have hT1_card : T1.card = a1 := by
            apply Finset.card_image_of_injOn
            intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination this
          have hT1_mem : ∀ t ∈ T1, t = 1 ∨ t = 3 := by
            intro t ht
            simp only [T1, Finset.mem_image, Finset.mem_sdiff] at ht
            obtain ⟨x, ⟨hx1, hx3⟩, rfl⟩ := ht
            have hno_cr := hcr 1 5 (by omega) (by omega) rfl x (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx1).2
              y0 (Finset.mem_filter.mp hy0).1 (Finset.mem_filter.mp hy0).2
            have hy0B := (Finset.mem_filter.mp hy0).1; have hy0A := (Finset.mem_filter.mp hy0).2
            have hxB := (Finset.mem_filter.mp hx1).1; have hxA := (Finset.mem_filter.mp hx1).2
            have hne0 : (x - y0).val ≠ 0 := by
              intro h0
              have hxy : x = y0 := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
              rw [hxy] at hxA
              exact hA_no4 (y0 + 1) (by simpa using hxA) (by convert hy0A using 1; norm_num; ring)
            have hle4 : (x - y0).val ≤ 4 := by
              have hne : x ≠ y0 := fun h => hne0 (by rw [h, sub_self, ZMod.val_zero])
              have hsum := hval_neg x y0 hne
              have hlt := ZMod.val_lt (x - y0)
              by_contra hgt4; exact hno_cr ⟨by omega, by omega⟩
            have hne2 : (x - y0).val ≠ 2 := by
              intro h2
              have hxy : x - y0 = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
              have hx3' : x + (3 : ZMod L) ∈ A := by convert hy0A using 1; norm_num; linear_combination hxy
              exact hx3 (Finset.mem_filter.mpr ⟨hxB, hx3'⟩)
            have hne4 : (x - y0).val ≠ 4 := by
              intro h4
              have hxy : x - y0 = 4 := (ZMod.val_injective L) (by rw [h4]; symm; simpa using zmod_val_small (L := L) 4 (by omega))
              exact hB_no4 y0 hy0B (by convert hxB using 1; linear_combination -hxy)
            omega
          by_contra hgt1
          push Not at hgt1
          have h1in : 1 ∈ T1 := by
            by_contra hn1
            have hsub : T1 ⊆ {3} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT1_mem t ht with rfl | rfl
              · exact absurd ht hn1
              · rfl
            have := Finset.card_le_card hsub; simp at this; omega
          have h3in : 3 ∈ T1 := by
            by_contra hn3
            have hsub : T1 ⊆ {1} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT1_mem t ht with rfl | rfl
              · rfl
              · exact absurd ht hn3
            have := Finset.card_le_card hsub; simp at this; omega
          simp only [T1, Finset.mem_image, Finset.mem_sdiff] at h1in h3in
          obtain ⟨x1, ⟨hx1_1, hx1_n3⟩, h1eq⟩ := h1in
          obtain ⟨x3, ⟨hx3_1, _⟩, h3eq⟩ := h3in
          have hx1_eq : x1 - y0 = 1 := (ZMod.val_injective L) (by rw [h1eq]; symm; simpa using zmod_val_small (L := L) 1 (by omega))
          have hx3_eq : x3 - y0 = 3 := (ZMod.val_injective L) (by rw [h3eq]; symm; simpa using zmod_val_small (L := L) 3 (by omega))
          have hx1_3A : x1 + (3 : ZMod L) ∈ A := by
            convert (Finset.mem_filter.mp hx3_1).2 using 1; norm_num; linear_combination hx1_eq - hx3_eq
          exact hx1_n3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx1_1).1, hx1_3A⟩)
        · let T5 := (Sk 5 \ Sk 3).image (fun y : ZMod L => (x0 - y).val)
          have hT5_card : T5.card = a5 := by
            apply Finset.card_image_of_injOn
            intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination -this
          have hT5_mem : ∀ t ∈ T5, t = 1 ∨ t = 3 := by
            intro t ht
            simp only [T5, Finset.mem_image, Finset.mem_sdiff] at ht
            obtain ⟨y, ⟨hy5, hy3⟩, rfl⟩ := ht
            have hno_cr := hcr 1 5 (by omega) (by omega) rfl x0 (Finset.mem_filter.mp hx0).1 (Finset.mem_filter.mp hx0).2
              y (Finset.mem_filter.mp hy5).1 (Finset.mem_filter.mp hy5).2
            have hx0B := (Finset.mem_filter.mp hx0).1; have hx0A := (Finset.mem_filter.mp hx0).2
            have hyB := (Finset.mem_filter.mp hy5).1; have hyA := (Finset.mem_filter.mp hy5).2
            have hne0 : (x0 - y).val ≠ 0 := by
              intro h0
              have hxy : x0 = y := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
              rw [hxy] at hx0A
              exact hA_no4 (y + 1) (by simpa using hx0A) (by convert hyA using 1; norm_num; ring)
            have hle4 : (x0 - y).val ≤ 4 := by
              have hne : x0 ≠ y := fun h => hne0 (by rw [h, sub_self, ZMod.val_zero])
              have hsum := hval_neg x0 y hne
              have hlt := ZMod.val_lt (x0 - y)
              by_contra hgt4; exact hno_cr ⟨by omega, by omega⟩
            have hne2 : (x0 - y).val ≠ 2 := by
              intro h2
              have hxy : x0 - y = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
              have hy3' : y + (3 : ZMod L) ∈ A := by convert hx0A using 1; norm_num; linear_combination -hxy
              exact hy3 (Finset.mem_filter.mpr ⟨hyB, hy3'⟩)
            have hne4 : (x0 - y).val ≠ 4 := by
              intro h4
              have hxy : x0 - y = 4 := (ZMod.val_injective L) (by rw [h4]; symm; simpa using zmod_val_small (L := L) 4 (by omega))
              exact hB_no4 y hyB (by convert hx0B using 1; linear_combination -hxy)
            omega
          by_contra hgt1
          push Not at hgt1
          have h1in : 1 ∈ T5 := by
            by_contra hn1
            have hsub : T5 ⊆ {3} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT5_mem t ht with rfl | rfl
              · exact absurd ht hn1
              · rfl
            have := Finset.card_le_card hsub; simp at this; omega
          have h3in : 3 ∈ T5 := by
            by_contra hn3
            have hsub : T5 ⊆ {1} := fun t ht => by
              simp only [Finset.mem_singleton]
              rcases hT5_mem t ht with rfl | rfl
              · rfl
              · exact absurd ht hn3
            have := Finset.card_le_card hsub; simp at this; omega
          simp only [T5, Finset.mem_image, Finset.mem_sdiff] at h1in h3in
          obtain ⟨y1, ⟨hy1_5, hy1_n3⟩, h1eq⟩ := h1in
          obtain ⟨y3, ⟨hy3_5, _⟩, h3eq⟩ := h3in
          have hy1_eq : x0 - y1 = 1 := (ZMod.val_injective L) (by rw [h1eq]; symm; simpa using zmod_val_small (L := L) 1 (by omega))
          have hy3_eq : x0 - y3 = 3 := (ZMod.val_injective L) (by rw [h3eq]; symm; simpa using zmod_val_small (L := L) 3 (by omega))
          have hy1_3A : y1 + (3 : ZMod L) ∈ A := by
            convert (Finset.mem_filter.mp hy3_5).2 using 1; norm_num; linear_combination -hy1_eq + hy3_eq
          exact hy1_n3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy1_5).1, hy1_3A⟩)
  -- Bound min(a2, a4) <= 1
  have ha24 : a2 ≤ 1 ∨ a4 ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h2ge, h4ge⟩ := hboth
    obtain ⟨x1, hx1, x2, hx2, hxne⟩ : ∃ x1 ∈ Sk 2 \ Sk 3, ∃ x2 ∈ Sk 2 \ Sk 3, x1 ≠ x2 := by
      obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (Sk 2 \ Sk 3).card)
      obtain ⟨x2, hx2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < ((Sk 2 \ Sk 3).erase x1).card)
      exact ⟨x1, hx1, x2, (Finset.mem_erase.mp hx2').2, (Finset.mem_erase.mp hx2').1.symm⟩
    obtain ⟨y1, hy1, y2, hy2, hyne⟩ : ∃ y1 ∈ Sk 4 \ Sk 3, ∃ y2 ∈ Sk 4 \ Sk 3, y1 ≠ y2 := by
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (Sk 4 \ Sk 3).card)
      obtain ⟨y2, hy2'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1]; omega : 0 < ((Sk 4 \ Sk 3).erase y1).card)
      exact ⟨y1, hy1, y2, (Finset.mem_erase.mp hy2').2, (Finset.mem_erase.mp hy2').1.symm⟩
    have hpair_xy : ∀ x ∈ Sk 2 \ Sk 3, ∀ y ∈ Sk 4 \ Sk 3,
        (x - y + 1).val = 0 ∨ (x - y + 1).val = 1 ∨ (x - y + 1).val = 3 ∨ (x - y + 1).val = 4 := by
      intro x hx y hy
      have hx2 := (Finset.mem_sdiff.mp hx).1; have hxn3 := (Finset.mem_sdiff.mp hx).2
      have hy4 := (Finset.mem_sdiff.mp hy).1
      have hno_cr := hcr 2 4 (by omega) (by omega) rfl x (Finset.mem_filter.mp hx2).1 (Finset.mem_filter.mp hx2).2
        y (Finset.mem_filter.mp hy4).1 (Finset.mem_filter.mp hy4).2
      have hle4 : (x - y + 1).val ≤ 4 := by
        have hlt := ZMod.val_lt (y - x)
        have hsm : (y - x).val ≤ 1 ∨ L - 3 ≤ (y - x).val := by omega
        have hadd : ((x - y + 1).val + (y - x).val) % L = 1 := by
          rw [← ZMod.val_add, show (x - y + 1) + (y - x) = 1 by ring, ZMod.val_one'' (by omega : L ≠ 1)]
        have hlt1 := ZMod.val_lt (x - y + 1)
        have hcases := mod_eq_imp_sum hlt1 hlt (by omega) hadd
        omega
      have hne2 : (x - y + 1).val ≠ 2 := by
        intro h2
        have hxy : x - y + 1 = 2 := (ZMod.val_injective L) (by rw [h2]; symm; simpa using zmod_val_small (L := L) 2 (by omega))
        have hx3A : x + (3 : ZMod L) ∈ A := by
          convert (Finset.mem_filter.mp hy4).2 using 1; norm_num; linear_combination hxy
        exact hxn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx2).1, hx3A⟩)
      omega
    have hgap_x : ∀ a ∈ Sk 2 \ Sk 3, ∀ b ∈ Sk 2 \ Sk 3, a ≠ b →
        b ≠ a + 1 ∧ a ≠ b + 1 ∧ b ≠ a + 4 ∧ a ≠ b + 4 := by
      intro a ha b hb _
      have ha2 := (Finset.mem_sdiff.mp ha).1; have han3 := (Finset.mem_sdiff.mp ha).2
      have hb2 := (Finset.mem_sdiff.mp hb).1; have hbn3 := (Finset.mem_sdiff.mp hb).2
      refine ⟨fun h => han3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha2).1, by
                convert (Finset.mem_filter.mp hb2).2 using 1; norm_num; linear_combination -h⟩),
              fun h => hbn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb2).1, by
                convert (Finset.mem_filter.mp ha2).2 using 1; norm_num; linear_combination -h⟩),
              fun h => hB_no4 a (Finset.mem_filter.mp ha2).1 (h ▸ (Finset.mem_filter.mp hb2).1),
              fun h => hB_no4 b (Finset.mem_filter.mp hb2).1 (h ▸ (Finset.mem_filter.mp ha2).1)⟩
    have hgap_y : ∀ a ∈ Sk 4 \ Sk 3, ∀ b ∈ Sk 4 \ Sk 3, a ≠ b →
        b ≠ a + 1 ∧ a ≠ b + 1 ∧ b ≠ a + 4 ∧ a ≠ b + 4 := by
      intro a ha b hb _
      have ha4 := (Finset.mem_sdiff.mp ha).1; have han3 := (Finset.mem_sdiff.mp ha).2
      have hb4 := (Finset.mem_sdiff.mp hb).1; have hbn3 := (Finset.mem_sdiff.mp hb).2
      refine ⟨fun h => hbn3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb4).1, by
                convert (Finset.mem_filter.mp ha4).2 using 1; norm_num; linear_combination h⟩),
              fun h => han3 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha4).1, by
                convert (Finset.mem_filter.mp hb4).2 using 1; norm_num; linear_combination h⟩),
              fun h => hB_no4 a (Finset.mem_filter.mp ha4).1 (h ▸ (Finset.mem_filter.mp hb4).1),
              fun h => hB_no4 b (Finset.mem_filter.mp hb4).1 (h ▸ (Finset.mem_filter.mp ha4).1)⟩
    have p11 := hpair_xy x1 hx1 y1 hy1
    have p21 := hpair_xy x2 hx2 y1 hy1
    have p12 := hpair_xy x1 hx1 y2 hy2
    have p22 := hpair_xy x2 hx2 y2 hy2
    have gx := hgap_x x1 hx1 x2 hx2 hxne
    have gy := hgap_y y1 hy1 y2 hy2 hyne
    have hsum4 : ((x1 - y1 + 1).val + (x2 - y2 + 1).val) % L =
                 ((x1 - y2 + 1).val + (x2 - y1 + 1).val) % L := by
      rw [← ZMod.val_add, ← ZMod.val_add]; congr 1; ring
    have hval_step : ∀ (u w : ZMod L) (c : ℕ), c < 5 → u.val < 5 → w.val = u.val + c → w = u + (c : ZMod L) := by
      intro u w c hc hu hw
      apply (ZMod.val_injective L)
      rw [hw, ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hdx_ne : (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val ∧
                  (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val + 1 ∧
                  (x1 - y1 + 1).val ≠ (x2 - y1 + 1).val + 1 ∧
                  (x2 - y1 + 1).val ≠ (x1 - y1 + 1).val + 4 ∧
                  (x1 - y1 + 1).val ≠ (x2 - y1 + 1).val + 4 := by
      refine ⟨fun h => hxne (by have := (ZMod.val_injective L) h; linear_combination -this),
              fun h => gx.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.2.1 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gx.2.2.2 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this)⟩
    have hdy_ne : (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val ∧
                  (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val + 1 ∧
                  (x1 - y1 + 1).val ≠ (x1 - y2 + 1).val + 1 ∧
                  (x1 - y2 + 1).val ≠ (x1 - y1 + 1).val + 4 ∧
                  (x1 - y1 + 1).val ≠ (x1 - y2 + 1).val + 4 := by
      refine ⟨fun h => hyne (by have := (ZMod.val_injective L) h; linear_combination this),
              fun h => gy.2.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.1 (by have := hval_step _ _ 1 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.2.2.2 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this),
              fun h => gy.2.2.1 (by have := hval_step _ _ 4 (by omega) (by omega) h; norm_num at this; linear_combination this)⟩
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsum4
    omega
  -- Combine full_component_charging_zmod on A with (ka, kb)!
  have hfinish : ∀ (ka kb : ℕ), (ka = 1 ∨ ka = 5) → (kb = 2 ∨ kb = 4) →
      3 * ((Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3) +
        (if (ka = 1 ∧ kb = 2) ∨ (ka = 5 ∧ kb = 4) then 2 else 0) ≤
        14 + (if (ka = 1 ∧ kb = 4) ∨ (ka = 5 ∧ kb = 2) then 1 else 0) →
      5 * A.card + 3 * B.card ≤ 3 * L + 14 := by
    intro ka kb hka hkb hbudget
    let AP := A.image (fun x => x - (ka : ZMod L)) ∪
              A.image (fun x => x - (kb : ZMod L)) ∪
              A.image (fun x => x - (3 : ZMod L))
    have hB_AP : (B ∩ AP).card ≤ (Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3 := by
      have hsub : B ∩ AP ⊆ (Sk ka \ Sk 3) ∪ ((Sk kb \ Sk 3) ∪ Sk 3) := by
        intro y hy
        simp only [Finset.mem_inter, AP, Finset.mem_union, Finset.mem_image] at hy
        obtain ⟨hyB, hAP⟩ := hy
        by_cases hy3 : y ∈ Sk 3
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hy3)
        · rcases hAP with (⟨x, hxA, hxeq⟩ | ⟨x, hxA, hxeq⟩) | ⟨x, hxA, hxeq⟩
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; linear_combination -hxeq⟩, hy3⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; linear_combination -hxeq⟩, hy3⟩))
          · exact absurd (Finset.mem_filter.mpr ⟨hyB, by convert hxA using 1; norm_num; linear_combination -hxeq⟩) hy3
      calc (B ∩ AP).card ≤ ((Sk ka \ Sk 3) ∪ ((Sk kb \ Sk 3) ∪ Sk 3)).card := Finset.card_le_card hsub
        _ ≤ (Sk ka \ Sk 3).card + ((Sk kb \ Sk 3) ∪ Sk 3).card := Finset.card_union_le _ _
        _ ≤ (Sk ka \ Sk 3).card + ((Sk kb \ Sk 3).card + (Sk 3).card) := by
            have := Finset.card_union_le (Sk kb \ Sk 3) (Sk 3); omega
        _ ≤ (Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3 := by omega
    have hB_plus_AP : B.card + AP.card ≤ L + ((Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3) := by
      have hu := Finset.card_union_add_card_inter B AP
      have hleL : (B ∪ AP).card ≤ L := by
        have := Finset.card_le_univ (B ∪ AP); simpa [ZMod.card] using this
      omega
    have h5A_le : 5 * A.card + (if (ka = 1 ∧ kb = 4) ∨ (ka = 5 ∧ kb = 2) then 1 else 0) ≤
        3 * AP.card + (if (ka = 1 ∧ kb = 2) ∨ (ka = 5 ∧ kb = 4) then 2 else 0) := by
      have hshift_card : ∀ (m0 q1 q2 : ZMod L),
          (q1 = 1 ∨ q1 = 2) → (q2 = 2 ∨ q2 = 3) → q1 ≠ q2 →
          (∀ x ∈ A, x - m0 ∈ AP ∧ x + q1 - m0 ∈ AP ∧ x + q2 - m0 ∈ AP) →
          5 * A.card + (if q2 = 3 then 1 else 0) ≤ 3 * AP.card + (if q2 = 2 then 2 else 0) := by
        intro m0 q1 q2 hq1 hq2 hq12 hmem_sh
        let Qset := A ∪ A.image (· + q1) ∪ A.image (· + q2)
        have h1 := full_component_charging_zmod hL A hAne hA_no4 hH3 q1 q2 hq1 hq2 hq12
        have hmaps : Set.MapsTo (fun z : ZMod L => z - m0) (Qset : Set (ZMod L)) (AP : Set (ZMod L)) := by
          intro z hz
          simp only [Finset.mem_coe, Qset, Finset.mem_union, Finset.mem_image] at hz ⊢
          rcases hz with (hx | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
          · exact (hmem_sh z hx).1
          · exact (hmem_sh x hx).2.1
          · exact (hmem_sh x hx).2.2
        have hinj : Set.InjOn (fun z : ZMod L => z - m0) (Qset : Set (ZMod L)) :=
          fun a _ b _ h => sub_left_inj.mp h
        have hle := Finset.card_le_card_of_injOn _ hmaps hinj
        dsimp only [Qset] at hle
        omega
      have hne_z : ∀ a b : ℕ, a < b → b < 5 → (a : ZMod L) ≠ (b : ZMod L) := by
        intro a b hab hb h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hne23 : (2 : ZMod L) ≠ 3 := by simpa using hne_z 2 3 (by omega) (by omega)
      rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
      · have h := hshift_card 3 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_neg hne23, if_pos rfl] at h; simpa using h
      · have h := hshift_card 4 1 3 (Or.inl rfl) (Or.inr rfl) (by simpa using hne_z 1 3 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_pos rfl, if_neg hne23.symm] at h; simpa using h
      · have h := hshift_card 5 2 3 (Or.inr rfl) (Or.inr rfl) (by simpa using hne_z 2 3 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_pos rfl, if_neg hne23.symm] at h; simpa using h
      · have h := hshift_card 5 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)⟩)
        rw [if_neg hne23, if_pos rfl] at h; simpa using h
    omega
  rcases ha15 with (h1e | h5e) | ⟨ha1_le, ha5_le⟩ <;> rcases ha24 with ha2_le | ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) (by simp [h1e]; omega)
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp [h1e]; omega)
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp [h5e]; omega)
  · exact hfinish 5 4 (Or.inr rfl) (Or.inr rfl) (by simp [h5e]; omega)
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp; omega)
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp; omega)

/-- Tight Theorem C1 (`+14`): `8 * min(d(u, O), d(v, O)) <= 3 * L + 14` for all `L >= 13`. -/
theorem thm_c1_pair_bound_14 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 14 := by
  intro Afin Bfin
  -- Lift neighborhoods to ZMod L via z ↦ ⟨z.val, ZMod.val_lt z⟩
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
  let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
  have hcard_eq : ∀ (w : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj w (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj w (f (toFin z)))).card := by
    intro w
    refine Finset.card_bij (fun (x : Fin L) _ => (x.val : ZMod L)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : toFin (x.val : ZMod L) = x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      rwa [heq]
    · intro a _ b _ h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
      exact Fin.ext hv
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨toFin z, hz, by simp [toFin]⟩
  have hAcard : Afin.card = Az.card := hcard_eq u
  have hBcard : Bfin.card = Bz.card := hcard_eq v
  -- Bridge ZMod L arithmetic to Fin L for single-vertex, non-crossing, and crossing lemmas
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z w : ZMod L), (toFin z - toFin w).val = (z - w).val := by
    intro z w
    have h1 : toFin z = toFin w + ⟨(z - w).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z - toFin w = ⟨(z - w).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (w : V), w ∈ U → (∀ j, f j ≠ w) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj w (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro w hwU hw_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj w hwU hw_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hcr_gen : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
    intro u0 v0 hu0 hv0 huv0 hu0_out hv0_out Au Bv k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A ⟨hlo, hhi⟩
    have hv1 := (Finset.mem_filter.mp hy1).2
    have hu1 := (Finset.mem_filter.mp hy1A).2
    have hv2 := (Finset.mem_filter.mp hy2).2
    have hu2 := (Finset.mem_filter.mp hy2A).2
    rw [htoFin_add] at hu1 hu2
    rw [← htoFin_sub] at hlo hhi
    exact hno (crossing_6_cycle (by omega) f hmem hadj u0 v0 hu0 hv0 huv0 hu0_out hv0_out
      k1 k2 hk1 hk2 hks (toFin y1) (toFin y2) hlo hhi hv1 hu1 hv2 hu2)
  -- Either H3(Bz) = ∅ or H3(Az) fits in {x0, x0 + 2, x0 + 3}!
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  by_cases hBemp : H3B = ∅
  · have h1 := thm_c1_asym_zmod hL_ge Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out) (Or.inl hBemp)
      (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA_struct : H3A = ∅ ∨
        ∃ x0 ∈ H3A, ∀ x ∈ H3A, x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      by_cases hAemp : H3A = ∅
      · exact Or.inl hAemp
      · right
        let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
        have hT_ne : T.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hAemp).image _
        have hT_sub : ∀ a ∈ T, a < 5 := by
          intro a ha
          simp only [T, Finset.mem_image] at ha
          obtain ⟨x, hx, rfl⟩ := ha
          have hnc : ¬ (3 ≤ (y0 - x).val ∧ (y0 - x).val ≤ L - 3) := by
            intro ⟨hlo, hhi⟩
            have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hu2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
            have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).1).2
            have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).2).2
            have h3eq : ∀ z : ZMod L, toFin (z + 3) = toFin z + 3 := by
              intro z; apply Fin.ext; dsimp only [toFin]
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              have hf3 : (3 : Fin L).val = 3 := by change 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
              rw [ZMod.val_add, Fin.val_add, hz3, hf3]
            rw [h3eq] at hu2 hv2
            rw [← htoFin_sub] at hlo hhi
            exact hno (non_crossing_33_cycle (by omega) f hmem hadj u v huU hvU huv hu_out hv_out
              (toFin x) (toFin y0) hlo hhi hu1 hu2 hv1 hv2)
          have hlt := ZMod.val_lt (y0 - x)
          have hadd : ((x - y0 + 2).val + (y0 - x).val) % L = 2 := by
            rw [← ZMod.val_add, show (x - y0 + 2) + (y0 - x) = 2 by ring]
            simpa using zmod_val_small (L := L) 2 (by omega)
          have hlt1 := ZMod.val_lt (x - y0 + 2)
          have hcases := mod_eq_imp_sum hlt1 hlt (by omega) hadd
          omega
        have hT_no_adj : ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ≠ 1 ∧ b - a ≠ 4 := by
          intro a ha b hb hab
          simp only [T, Finset.mem_image] at ha hb
          obtain ⟨x1, hx1, rfl⟩ := ha; obtain ⟨x2, hx2, rfl⟩ := hb
          have hx1A := (Finset.mem_filter.mp hx1).1
          have hx2A := (Finset.mem_filter.mp hx2).1
          have hx2_3A := (Finset.mem_filter.mp hx2).2
          have h1lt := hT_sub _ (Finset.mem_image.mpr ⟨x1, hx1, rfl⟩)
          have h2lt := hT_sub _ (Finset.mem_image.mpr ⟨x2, hx2, rfl⟩)
          refine ⟨fun h1 => ?_, fun h4 => ?_⟩
          · have hstep : x2 = x1 + 1 := by
              have : x2 - y0 + 2 = (x1 - y0 + 2) + 1 := (ZMod.val_injective L) (by
                rw [ZMod.val_add (x1 - y0 + 2) 1, ZMod.val_one'' (by omega : L ≠ 1), Nat.mod_eq_of_lt (by omega)]; omega)
              linear_combination this
            exact hno4 u huU hu_out x1 hx1A (by convert hx2_3A using 1; rw [hstep]; ring)
          · have hstep : x2 = x1 + 4 := by
              have : x2 - y0 + 2 = (x1 - y0 + 2) + 4 := (ZMod.val_injective L) (by
                have hz4 : (4 : ZMod L).val = 4 := by simpa using zmod_val_small (L := L) 4 (by omega)
                rw [ZMod.val_add (x1 - y0 + 2) 4, hz4, Nat.mod_eq_of_lt (by omega)]; omega)
              linear_combination this
            exact hno4 u huU hu_out x1 hx1A (hstep ▸ hx2A)
        let m0 := T.min' hT_ne
        have hm0_mem : m0 ∈ T := Finset.min'_mem T hT_ne
        obtain ⟨x0, hx0, hx0_eq⟩ := Finset.mem_image.mp hm0_mem
        refine ⟨x0, hx0, ?_⟩
        intro x hx
        have htx : (x - y0 + 2).val ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hle : m0 ≤ (x - y0 + 2).val := Finset.min'_le T _ htx
        have hlt5 := hT_sub _ htx
        have hm5 := hT_sub _ hm0_mem
        by_cases heq : (x - y0 + 2).val = m0
        · left
          have : x - y0 + 2 = x0 - y0 + 2 := (ZMod.val_injective L) (heq.trans hx0_eq.symm)
          linear_combination this
        · have hno14 := hT_no_adj m0 hm0_mem _ htx (by omega)
          have hdiff : (x - y0 + 2).val - m0 = 2 ∨ (x - y0 + 2).val - m0 = 3 := by omega
          rcases hdiff with hd2 | hd3
          · right; left
            have : x - y0 + 2 = (x0 - y0 + 2) + 2 := (ZMod.val_injective L) (by
              have hz2 : (2 : ZMod L).val = 2 := by simpa using zmod_val_small (L := L) 2 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 2, hx0_eq, hz2, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          · right; right
            have : x - y0 + 2 = (x0 - y0 + 2) + 3 := (ZMod.val_injective L) (by
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 3, hx0_eq, hz3, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
    have h1 := thm_c1_asym_zmod hL_ge Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out) hA_struct
      (hcr_gen u v huU hvU huv hu_out hv_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega

/-- Main Theorem C1 (`+25` compatibility wrapper): `8 * min(d(u, O), d(v, O)) <= 3 * L + 25`. -/
theorem thm_c1_pair_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 25 := by
  have h := thm_c1_pair_bound_14 hL_ge f hmem hadj hno u v huU hvU huv hu_out hv_out
  dsimp only at h ⊢; omega

end OddCycleLibC1


/-
# Edge Partition & Theorem C1 Sum Helpers (`OddEdgeSplit.lean`)

Clean, zero-dependency (`import Mathlib`) helpers for assembling `r_o = 1` and `r_o = 2`:
1. `card_edgeFinset_partition2`: for disjoint `A, B` covering `Finset.univ`:
     `e(G) = e(G[A]) + e(G[B]) + cross(A, B)`.
2. `card_edgeFinset_partition3`: for pairwise disjoint `A, B, C` covering `Finset.univ`:
     `e(G) = e(G[A]) + e(G[B]) + e(G[C]) + cross(A, B) + cross(A, C) + cross(B, C)`.
3. `cross_sum_of_c1_pair`: given `∀ u v ∈ W, u ≠ v → 8 * min(d(u), d(v)) ≤ 3 * L + 25`
   and `∀ u ∈ W, 2 * d(u) ≤ L - 1`, proves `8 * ∑ u ∈ W, d(u) ≤ W.card * (3 * L + 25) + L`.
4. `cross_sum_of_deg_cap`: given `∀ u ∈ W, c * d(u) ≤ B`, proves `c * ∑ u ∈ W, d(u) ≤ W.card * B`.
-/

namespace OddEdgeSplit

open SimpleGraph Finset

def crossEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ a ∈ A, (B.filter (G.Adj a)).card

lemma crossEdges_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  have h1 : crossEdges G A B = ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
    unfold crossEdges
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => by rw [Finset.card_filter])
  have h2 : crossEdges G B A = ((B ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card := by
    unfold crossEdges
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun b _ => by rw [Finset.card_filter])
  rw [h1, h2]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩

lemma crossEdges_union_left {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A1 A2 B : Finset V} (hd : Disjoint A1 A2) :
    crossEdges G (A1 ∪ A2) B = crossEdges G A1 B + crossEdges G A2 B :=
  Finset.sum_union hd

lemma crossEdges_union_right {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B1 B2 : Finset V} (hd : Disjoint B1 B2) :
    crossEdges G A (B1 ∪ B2) = crossEdges G A B1 + crossEdges G A B2 := by
  rw [crossEdges_symm, crossEdges_union_left G hd, crossEdges_symm G B1 A, crossEdges_symm G B2 A]

lemma sum_induce_degrees_eq_twice_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ a ∈ A, (A.filter (G.Adj a)).card = 2 * (G.induce (A : Set V)).edgeFinset.card := by
  have hsum := (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges
  rw [← hsum]
  symm
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact x.2
  · intro x1 _ x2 _ h; exact Subtype.ext h
  · intro a ha; exact ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
  · intro x _
    rw [← (G.induce (A : Set V)).card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      have hadj : G.Adj x.val y.val := (SimpleGraph.mem_neighborFinset (G.induce (A : Set V)) x y).mp hy
      exact Finset.mem_filter.mpr ⟨y.2, hadj⟩
    · intro y1 _ y2 _ h; exact Subtype.ext h
    · intro b hb
      exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hb).2, rfl⟩

lemma card_edgeFinset_partition2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hd : Disjoint A B) (hcov : A ∪ B = Finset.univ) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card +
      crossEdges G A B := by
  have hdeg : ∀ v : V, G.degree v = (A.filter (G.Adj v)).card + (B.filter (G.Adj v)).card := by
    intro v
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd))]
    congr 1; ext u
    have hu : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ u)
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hadj; rcases hu with hA | hB; exact Or.inl ⟨hA, hadj⟩; exact Or.inr ⟨hB, hadj⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← hcov, Finset.sum_union hd] at hsum
  have hA : ∑ a ∈ A, G.degree a = 2 * (G.induce (A : Set V)).edgeFinset.card + crossEdges G A B := by
    rw [Finset.sum_congr rfl (fun a _ => hdeg a), Finset.sum_add_distrib,
        sum_induce_degrees_eq_twice_edges G A]
    rfl
  have hB : ∑ b ∈ B, G.degree b = crossEdges G B A + 2 * (G.induce (B : Set V)).edgeFinset.card := by
    rw [Finset.sum_congr rfl (fun b _ => hdeg b), Finset.sum_add_distrib,
        sum_induce_degrees_eq_twice_edges G B]
    rfl
  rw [hA, hB, crossEdges_symm G B A] at hsum
  omega

lemma card_edgeFinset_partition3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Finset.univ) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card +
      (G.induce (C : Set V)).edgeFinset.card +
      crossEdges G A B + crossEdges G A C + crossEdges G B C := by
  have hAB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have h1 := card_edgeFinset_partition2 G hAB_C hcov
  have hAB_ind : (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card +
      crossEdges G A B := by
    let A' : Finset ↑(A ∪ B : Finset V) := Finset.univ.filter (fun x => x.val ∈ A)
    let B' : Finset ↑(A ∪ B : Finset V) := Finset.univ.filter (fun x => x.val ∈ B)
    have hd' : Disjoint A' B' := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
    have hcov' : A' ∪ B' = Finset.univ := by
      ext x; simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_union.mp x.2
    have h2 := card_edgeFinset_partition2 (G.induce ((A ∪ B : Finset V) : Set V)) hd' hcov'
    have hA_eq : ((G.induce ((A ∪ B : Finset V) : Set V)).induce (A' : Set ↑((A ∪ B : Finset V) : Set V))).edgeFinset.card =
        (G.induce (A : Set V)).edgeFinset.card := by
      let e : ↑(A' : Set ↑((A ∪ B : Finset V) : Set V)) ≃ ↑(A : Set V) :=
        { toFun := fun x => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y => ⟨⟨y.val, Finset.mem_union_left B y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      refine Finset.card_bij (fun ed _ => Sym2.map e ed) ?_ ?_ ?_
      · intro ed hed; induction ed using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk]
          have hadj : G.Adj a.1.val b.1.val := SimpleGraph.mem_edgeFinset.mp hed
          exact SimpleGraph.mem_edgeFinset.mpr hadj
      · intro e1 _ e2 _ h; exact Sym2.map.injective e.injective h
      · intro ed hed; induction ed using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp hed
          refine ⟨s(e.symm a, e.symm b), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
          rw [Sym2.map_mk, e.apply_symm_apply, e.apply_symm_apply]
    have hB_eq : ((G.induce ((A ∪ B : Finset V) : Set V)).induce (B' : Set ↑((A ∪ B : Finset V) : Set V))).edgeFinset.card =
        (G.induce (B : Set V)).edgeFinset.card := by
      let e : ↑(B' : Set ↑((A ∪ B : Finset V) : Set V)) ≃ ↑(B : Set V) :=
        { toFun := fun x => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y => ⟨⟨y.val, Finset.mem_union_right A y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      refine Finset.card_bij (fun ed _ => Sym2.map e ed) ?_ ?_ ?_
      · intro ed hed; induction ed using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk]
          have hadj : G.Adj a.1.val b.1.val := SimpleGraph.mem_edgeFinset.mp hed
          exact SimpleGraph.mem_edgeFinset.mpr hadj
      · intro e1 _ e2 _ h; exact Sym2.map.injective e.injective h
      · intro ed hed; induction ed using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a.val b.val := SimpleGraph.mem_edgeFinset.mp hed
          refine ⟨s(e.symm a, e.symm b), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
          rw [Sym2.map_mk, e.apply_symm_apply, e.apply_symm_apply]
    have hcr_eq : crossEdges (G.induce ((A ∪ B : Finset V) : Set V)) A' B' = crossEdges G A B := by
      unfold crossEdges
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro a ha; exact ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      · intro x _
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2,
            (Finset.mem_filter.mp hy).2⟩
        · intro y1 _ y2 _ h; exact Subtype.ext h
        · intro b hb
          exact ⟨⟨b, Finset.mem_union_right A (Finset.mem_filter.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).1⟩,
              (Finset.mem_filter.mp hb).2⟩, rfl⟩
    omega
  rw [h1, hAB_ind, crossEdges_union_left G hAB]
  omega

/-- Tight Theorem C1 (`+14`) sum bound: `8 * ∑ u ∈ W, d(u) ≤ W.card * (3 * L + 14) + L`. -/
lemma cross_sum_of_c1_pair_14 {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (L : ℕ)
    (hcap : ∀ u ∈ W, 2 * d u ≤ L - 1)
    (hpair : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 8 * min (d u) (d v) ≤ 3 * L + 14) :
    8 * (∑ u ∈ W, d u) ≤ W.card * (3 * L + 14) + L := by
  by_cases hall : ∀ u ∈ W, 8 * d u ≤ 3 * L + 14
  · have h1 : 8 * (∑ u ∈ W, d u) = ∑ u ∈ W, (8 * d u) := Finset.mul_sum _ _ _
    have h2 : ∑ u ∈ W, (8 * d u) ≤ ∑ _u ∈ W, (3 * L + 14) := Finset.sum_le_sum hall
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  · push Not at hall
    obtain ⟨u0, hu0, hbig⟩ := hall
    have hrest : ∀ v ∈ W.erase u0, 8 * d v ≤ 3 * L + 14 := by
      intro v hv
      have hne : u0 ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hvW : v ∈ W := Finset.mem_of_mem_erase hv
      have hp := hpair u0 hu0 v hvW hne
      have : min (d u0) (d v) = d v := min_eq_right (by omega)
      rw [this] at hp; exact hp
    have hsplit : ∑ u ∈ W, d u = d u0 + ∑ v ∈ W.erase u0, d v :=
      (Finset.add_sum_erase W d hu0).symm
    have hsum_rest : 8 * (∑ v ∈ W.erase u0, d v) ≤ (W.erase u0).card * (3 * L + 14) := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ W.erase u0, (8 * d v)
          ≤ ∑ _v ∈ W.erase u0, (3 * L + 14) := Finset.sum_le_sum hrest
        _ = (W.erase u0).card * (3 * L + 14) := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_e : (W.erase u0).card + 1 = W.card := by
      rw [Finset.card_erase_of_mem hu0]; have := Finset.card_pos.mpr ⟨u0, hu0⟩; omega
    have hu0_cap := hcap u0 hu0
    rw [hsplit]
    have hmul : (W.erase u0).card * (3 * L + 14) + (3 * L + 14) = W.card * (3 * L + 14) := by
      rw [← hcard_e]; ring
    omega

/-- Theorem C1 sum bound: if at most one `u ∈ W` has `8 * d(u) > 3 * L + 25` and every `u ∈ W`
has `2 * d(u) ≤ L - 1`, then `8 * ∑ u ∈ W, d(u) ≤ W.card * (3 * L + 25) + L`. -/
lemma cross_sum_of_c1_pair {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (L : ℕ)
    (hcap : ∀ u ∈ W, 2 * d u ≤ L - 1)
    (hpair : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 8 * min (d u) (d v) ≤ 3 * L + 25) :
    8 * (∑ u ∈ W, d u) ≤ W.card * (3 * L + 25) + L := by
  by_cases hall : ∀ u ∈ W, 8 * d u ≤ 3 * L + 25
  · have h1 : 8 * (∑ u ∈ W, d u) = ∑ u ∈ W, (8 * d u) := Finset.mul_sum _ _ _
    have h2 : ∑ u ∈ W, (8 * d u) ≤ ∑ _u ∈ W, (3 * L + 25) := Finset.sum_le_sum hall
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  · push Not at hall
    obtain ⟨u0, hu0, hbig⟩ := hall
    have hrest : ∀ v ∈ W.erase u0, 8 * d v ≤ 3 * L + 25 := by
      intro v hv
      have hne : u0 ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hvW : v ∈ W := Finset.mem_of_mem_erase hv
      have hp := hpair u0 hu0 v hvW hne
      have : min (d u0) (d v) = d v := min_eq_right (by omega)
      rw [this] at hp; exact hp
    have hsplit : ∑ u ∈ W, d u = d u0 + ∑ v ∈ W.erase u0, d v :=
      (Finset.add_sum_erase W d hu0).symm
    have hsum_rest : 8 * (∑ v ∈ W.erase u0, d v) ≤ (W.erase u0).card * (3 * L + 25) := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ W.erase u0, (8 * d v)
          ≤ ∑ _v ∈ W.erase u0, (3 * L + 25) := Finset.sum_le_sum hrest
        _ = (W.erase u0).card * (3 * L + 25) := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_e : (W.erase u0).card + 1 = W.card := by
      rw [Finset.card_erase_of_mem hu0]; have := Finset.card_pos.mpr ⟨u0, hu0⟩; omega
    have hu0_cap := hcap u0 hu0
    rw [hsplit]
    have hmul : (W.erase u0).card * (3 * L + 25) + (3 * L + 25) = W.card * (3 * L + 25) := by
      rw [← hcard_e]; ring
    omega

/-- Uniform per-vertex cap sum bound. -/
lemma cross_sum_of_deg_cap {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (c B : ℕ)
    (hcap : ∀ u ∈ W, c * d u ≤ B) :
    c * (∑ u ∈ W, d u) ≤ W.card * B := by
  rw [Finset.mul_sum]
  calc ∑ u ∈ W, (c * d u) ≤ ∑ _u ∈ W, B := Finset.sum_le_sum hcap
    _ = W.card * B := by rw [Finset.sum_const, smul_eq_mul]

/-- Bridge: `2 * e(G[image f]) = |{(i, j) : G.Adj (f i) (f j)}|`. -/
lemma twice_induce_image_edges_eq_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (f : Fin L ↪ V) :
    2 * (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card =
      ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card := by
  rw [← sum_induce_degrees_eq_twice_edges G (Finset.univ.image f), Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun v hv => (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose) ?_ ?_ ?_
  · intro v hv
    have hspec := (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec.2]; exact (Finset.mem_filter.mp hv).2⟩
  · intro v1 hv1 v2 hv2 heq
    have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hv1).1).choose_spec.2
    have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hv2).1).choose_spec.2
    rw [← h1, ← h2, heq]
  · intro j hj
    refine ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩, ?_⟩
    apply f.injective
    exact (Finset.mem_image.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩)).1).choose_spec.2

/-- Bridge: `crossEdges G W (image f) = ∑ u ∈ W, |{x : G.Adj u (f x)}|`. -/
lemma crossEdges_image_eq_sum {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) {L : ℕ} (f : Fin L ↪ V) :
    crossEdges G W (Finset.univ.image f) =
      ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card := by
  unfold crossEdges
  refine Finset.sum_congr rfl (fun u _ => ?_)
  refine Finset.card_bij (fun v hv => (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose) ?_ ?_ ?_
  · intro v hv
    have hspec := (Finset.mem_image.mp (Finset.mem_filter.mp hv).1).choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hspec.2]; exact (Finset.mem_filter.mp hv).2⟩
  · intro v1 hv1 v2 hv2 heq
    have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hv1).1).choose_spec.2
    have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hv2).1).choose_spec.2
    rw [← h1, ← h2, heq]
  · intro j hj
    refine ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩, ?_⟩
    apply f.injective
    exact (Finset.mem_image.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩)).1).choose_spec.2

/-- Bridge: `crossEdges G (image f1) (image f2) = |{(i, j) : G.Adj (f1 i) (f2 j)}|`. -/
lemma crossEdges_image_image_eq_pairs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L1 L2 : ℕ} (f1 : Fin L1 ↪ V) (f2 : Fin L2 ↪ V) :
    crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) =
      ((Finset.univ : Finset (Fin L1 × Fin L2)).filter (fun p => G.Adj (f1 p.1) (f2 p.2))).card := by
  rw [crossEdges_image_eq_sum, Finset.sum_image (fun _ _ _ _ h => f1.injective h),
      Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => (Finset.card_filter _ _))

end OddEdgeSplit


/-
# Lemma 6: 6-Line Shift-Union AsymDFLY Cross-Edge Bound (`OddShiftDFLY.lean`)

Proves BOTH regimes of the AsymDFLY cross-edge bound against an odd cycle `O` of length
`L = 2*k + 1 + d` (`k >= 250`, `2 <= d <= 50`, `Even d`) in a `C_{2k+1}`-free graph `G`:
1. `asym_dfly_cross_lo_a` (`d + 4 <= a <= k`):
   `4 * (e(A, O) + e(B, O)) <= (a + b) * (L - a + d + 4) + 8 * L`.
2. `asym_dfly_cross_hi_a` (`k + 1 <= a`):
   `2 * (e(A, O) + e(B, O)) <= 2 * b * (d + 4) + L`.
-/

namespace OddShiftDFLY

open SimpleGraph Finset

private lemma cycle_of_path_and_arc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L n l r : ℕ} [NeZero L] [NeZero n]
    (hL3 : 3 ≤ L) (hn3 : 3 ≤ n) (hr_lo : 1 ≤ r) (hr_hi : r ≤ L - 1)
    (hn_eq : l + 2 + (L - r) = n)
    {f : Fin L → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {S : Finset V} (hdisj : ∀ u ∈ S, ∀ i : Fin L, u ≠ f i)
    {u v : ↑S} (hp : GraphLib.HasPath (G.induce (S : Set V)) u v l)
    {x y : Fin L} (hy_eq : y = x + ⟨r, by omega⟩)
    (hux : G.Adj u.val (f x)) (hvy : G.Adj v.val (f y)) :
    cycleGraph n ⊑ G := by
  obtain ⟨p, hpath, hplen⟩ := hp
  have hsup_len : p.support.length = l + 1 := by rw [SimpleGraph.Walk.length_support, hplen]
  let g : Fin n → V := fun i =>
    if h : i.val < l + 1 then
      (p.support[i.val]'(by omega)).val
    else
      f (y + ⟨i.val - (l + 1), by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < l + 1 <;> by_cases hb : b.val < l + 1
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hsub : p.support[a.val]'(by omega) = p.support[b.val]'(by omega) := Subtype.ext hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hpath.support_nodup).mp hsub)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hdisj _ (p.support[a.val]'(by omega)).2 _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hdisj _ (p.support[b.val]'(by omega)).2 _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := add_left_cancel (hfinj hab)
      have hv := congrArg Fin.val heq
      simp only at hv
      exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 :=
      GraphLib.fin_val_add_one (by omega) i
    by_cases h1 : i.val < l
    · have h1' : i.val < l + 1 := by omega
      have h2' : (i + 1).val < l + 1 := by rw [hsucc]; split_ifs <;> omega
      have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc]; split_ifs <;> omega
      simp only [g, h1', h2', ↓reduceDIte]
      have hstep := (List.isChain_iff_getElem.mp p.isChain_adj_support) i.val (by omega)
      have heq2 : p.support[(i + 1).val]'(by omega) = p.support[i.val + 1]'(by omega) := by
        simp only [hval2]
      rw [heq2]; exact hstep
    · by_cases h2 : i.val = l
      · have h1' : i.val < l + 1 := by omega
        have h2' : ¬ (i + 1).val < l + 1 := by rw [hsucc]; split_ifs <;> omega
        have hval2 : (i + 1).val = l + 1 := by rw [hsucc]; split_ifs <;> omega
        simp only [g, h1', h2', ↓reduceDIte]
        have hlast : p.support[i.val]'(by omega) = v := by
          have := SimpleGraph.Walk.getLast_support p
          rw [List.getLast_eq_getElem] at this
          convert this using 2; omega
        have hzero : (⟨(i + 1).val - (l + 1), by omega⟩ : Fin L) = 0 := Fin.ext (by simp [hval2])
        rw [hlast, hzero, add_zero]
        exact hvy
      · by_cases h3 : i.val + 1 < n
        · have h1' : ¬ i.val < l + 1 := by omega
          have h2' : ¬ (i + 1).val < l + 1 := by rw [hsucc, if_pos h3]; omega
          have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos h3]
          simp only [g, h1', h2', ↓reduceDIte]
          have hstep : y + ⟨(i + 1).val - (l + 1), by omega⟩ =
              (y + ⟨i.val - (l + 1), by omega⟩) + 1 := by
            rw [add_assoc]; congr 1
            apply Fin.ext; symm
            rw [GraphLib.fin_val_add_one (by omega)]
            change (if i.val - (l + 1) + 1 < L then i.val - (l + 1) + 1 else 0) = (i + 1).val - (l + 1)
            split_ifs <;> omega
          rw [hstep]
          exact hcyc _
        · have hi_last : i.val = n - 1 := by omega
          have h1' : ¬ i.val < l + 1 := by omega
          have hval2 : (i + 1).val = 0 := by rw [hsucc, if_neg h3]
          have h2' : (i + 1).val < l + 1 := by omega
          simp only [g, h1', h2', ↓reduceDIte]
          have hhead : p.support[(i + 1).val]'(by omega) = u := by
            have := SimpleGraph.Walk.head_support p
            rw [List.head_eq_getElem_zero] at this
            convert this using 2
          have hil : i.val - (l + 1) < L := by omega
          have hwrap : y + ⟨i.val - (l + 1), hil⟩ = x := by
            rw [hy_eq, add_assoc]
            have hz : (⟨r, by omega⟩ : Fin L) + ⟨i.val - (l + 1), hil⟩ = 0 := by
              apply Fin.ext
              rw [Fin.val_add]
              simp only [Fin.val_zero]
              have hsum : r + (i.val - (l + 1)) = L := by omega
              rw [hsum, Nat.mod_self]
            rw [hz, add_zero]
          rw [hhead, hwrap]
          exact hux.symm
  exact GraphLib.cycleGraph_of_fin_adj hn3 g hg_inj hg_adj

private lemma single_no_gap_d2 {V : Type*} {G : SimpleGraph V}
    {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    {u : V} (hdisj : ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    {x : Fin (2 * k + 1 + d)}
    (h1 : G.Adj u (f x)) (h2 : G.Adj u (f (x + ⟨d + 2, by omega⟩))) :
    False := by
  let n := 2 * k + 1
  let L := 2 * k + 1 + d
  have : NeZero n := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  let y : Fin L := x + ⟨d + 2, by omega⟩
  let g : Fin n → V := fun i =>
    if h : i.val = 0 then u
    else f (y + ⟨i.val - 1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd hab (hdisj _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact absurd hab.symm (hdisj _)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have heq := add_left_cancel (hfinj hab)
      have hv := congrArg Fin.val heq
      simp only at hv; exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i
    have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 :=
      GraphLib.fin_val_add_one (by omega) i
    by_cases h0 : i.val = 0
    · have hval2 : (i + 1).val = 1 := by rw [hsucc]; split_ifs <;> omega
      have h2' : ¬ (i + 1).val = 0 := by omega
      simp only [g, h0, h2', ↓reduceDIte]
      have hz : (⟨(i + 1).val - 1, by omega⟩ : Fin L) = 0 := Fin.ext (by simp [hval2])
      rw [hz, add_zero]; exact h2
    · by_cases hlt : i.val + 1 < n
      · have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos hlt]
        have h2' : ¬ (i + 1).val = 0 := by omega
        simp only [g, h0, h2', ↓reduceDIte]
        have hstep : y + ⟨(i + 1).val - 1, by omega⟩ = (y + ⟨i.val - 1, by omega⟩) + 1 := by
          have ha : (⟨(i + 1).val - 1, by omega⟩ : Fin L) = ⟨i.val - 1, by omega⟩ + 1 := by
            apply Fin.ext; symm
            rw [GraphLib.fin_val_add_one (by omega)]
            change (if i.val - 1 + 1 < L then i.val - 1 + 1 else 0) = (i + 1).val - 1
            split_ifs <;> omega
          rw [ha, ← add_assoc]
        rw [hstep]; exact hcyc _
      · have hval2 : (i + 1).val = 0 := by rw [hsucc, if_neg hlt]
        have hi1 : i.val - 1 < 2 * k + 1 + d := by omega
        simp only [g, h0, hval2, ↓reduceDIte]
        have hwrap : y + ⟨i.val - 1, hi1⟩ = x := by
          apply Fin.ext
          change (y.val + (i.val - 1)) % L = x.val
          have hyval : y.val = (x.val + (d + 2)) % L := Fin.val_add _ _
          rw [hyval, Nat.mod_add_mod, add_assoc]
          have hsum : (d + 2) + (i.val - 1) = L := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        rw [hwrap]; exact h1.symm
  exact hno (GraphLib.cycleGraph_of_fin_adj (by omega) g hg_inj hg_adj)

/-- Extract `HasPath` inside `G.induce (A ∪ B)` from an AsymDFLY bipartite core `(A, B)`. -/
private lemma asym_dfly_induce_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA3 : 3 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    let S := A ∪ B
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ A → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ B → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ B →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ A →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) := by
  intro S
  let H : SimpleGraph (↑S) :=
    { Adj := fun x y => G.Adj x.val y.val ∧ ((x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A))
      symm := ⟨fun _ _ ⟨hadj, hside⟩ => ⟨hadj.symm, hside.symm.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl _ hadj⟩ }
  let Xh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ A)
  let Yh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ B)
  have hXh_card : Xh.card = A.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hYh_card : Yh.card = B.card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro b hb; exact ⟨⟨b, Finset.mem_union_right A hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  let Bip : GraphLib.Bipartition H :=
    { X := Xh, Y := Yh
      hdisj := Finset.disjoint_left.mpr (fun x hx hy =>
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      hcover := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Xh, Yh, Finset.mem_filter, true_and]
        exact Finset.mem_union.mp x.2
      hedge := fun u v ⟨_, hside⟩ => by
        rcases hside with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩⟩ }
  have hdegX : ∀ x ∈ Bip.X, (Bip.Y.card + 1) / 2 + 1 ≤ H.degree x := by
    intro x hx
    have hxA : x.val ∈ A := (Finset.mem_filter.mp hx).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.Y.card = B.card from hYh_card]
    have hcard_nb : (B.filter (G.Adj x.val)).card ≤ (H.neighborFinset x).card := by
      refine Finset.card_le_card_of_injOn (fun b => if hb : b ∈ B then ⟨b, Finset.mem_union_right A hb⟩ else x) ?_ ?_
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter] at hb
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hb.1, ↓reduceDIte]
        exact ⟨hb.2, Or.inl ⟨hxA, hb.1⟩⟩
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
        simp only [hb1.1, hb2.1, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    exact le_trans (hdegA x.val hxA) hcard_nb
  have hdegY : ∀ y ∈ Bip.Y, (Bip.X.card + 1) / 2 + 1 ≤ H.degree y := by
    intro y hy
    have hyB : y.val ∈ B := (Finset.mem_filter.mp hy).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.X.card = A.card from hXh_card]
    have hcard_nb : (A.filter (G.Adj y.val)).card ≤ (H.neighborFinset y).card := by
      refine Finset.card_le_card_of_injOn (fun a => if ha : a ∈ A then ⟨a, Finset.mem_union_left B ha⟩ else y) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ha.1, ↓reduceDIte]
        exact ⟨ha.2, Or.inr ⟨hyB, ha.1⟩⟩
      · intro a1 ha1 a2 ha2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
        simp only [ha1.1, ha2.1, ↓reduceDIte] at heq
        exact congrArg Subtype.val heq
    exact le_trans (hdegB y.val hyB) hcard_nb
  have hdfly := GraphLib.asym_dfly_bipanconnected Bip (by rw [show Bip.X.card = A.card from hXh_card]; omega)
    (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; exact hAB)
    hdegX hdegY
  have hlift : ∀ {u v : ↑S} {l : ℕ}, GraphLib.HasPath H u v l → GraphLib.HasPath (G.induce (S : Set V)) u v l := by
    intro u v l ⟨p, hp, hlen⟩
    let hom : H →g G.induce (S : Set V) := ⟨id, fun h => h.1⟩
    refine ⟨p.map hom, SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_map]; exact hp.support_nodup.map (fun _ _ h => h)), by simp [hlen]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv hne l hl1 hl2 hpar
    exact hlift (hdfly.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)
  · intro u v hu hv hne l hl1 hl2 hpar
    exact hlift (hdfly.2.2.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1
      (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; omega) hpar)
  · intro u v hu hv l hl1 hl2 hpar
    exact hlift (hdfly.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)
  · intro u v hu hv l hl1 hl2 hpar
    exact hlift (hdfly.2.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1
      (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)

/-- Doubling bijection `phi : Fin L → Fin L`, `x ↦ 2 * x` for odd `L`. -/
private lemma doubling_bijective {L : ℕ} [NeZero L] (hodd : Odd L) :
    Function.Bijective (fun x : Fin L => x + x) := by
  have hfin : Fintype.card (Fin L) = Fintype.card (Fin L) := rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  rcases hodd with ⟨m, hL⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  rw [Fin.val_add, Fin.val_add] at hv
  have ha := a.isLt; have hb := b.isLt
  have hcase : ∀ x : ℕ, x < L → (x + x) % L = if x + x < L then x + x else x + x - L := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase a.val ha, hcase b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private lemma doubling_add_mk {L : ℕ} [NeZero L] (x : Fin L) (t : ℕ) (ht : 2 * t < L) :
    (x + ⟨t, by omega⟩) + (x + ⟨t, by omega⟩) = (x + x) + ⟨2 * t, ht⟩ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; omega

/-- **Lemma 6, Regime 1 (`d + 4 <= a <= k`):**
`4 * (e(A, O) + e(B, O)) <= (a + b) * (L - a + d + 4) + 8 * L`. -/
theorem asym_dfly_cross_lo_a {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 10 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 50) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : d + 4 ≤ A.card) (hA_hi : A.card ≤ k) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    4 * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
         ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      (A.card + B.card) * ((2 * k + 1 + d) - A.card + d + 4) + 8 * (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let NZ : V → Finset (Fin L) := fun u => Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hNZ_card : ∀ u, (NZ u).card = degO u := by
    intro u
    refine Finset.card_bij (fun z _ => dbl z) ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · intro a _ b _ h; exact hdbl_bij.1 h
    · intro x hx
      obtain ⟨z, rfl⟩ := hdbl_bij.2 x
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  have hdegO_le : ∀ u, degO u ≤ L := fun u => by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun x => G.Adj u (f x))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  -- Helper: bound 4 * sum over a same-side set W ⊆ S whose pairs have all even paths 2..2a-2!
  have hside_bound : ∀ (W : Finset V), W ⊆ S → 2 ≤ W.card →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      4 * ∑ u ∈ W, degO u ≤ W.card * (L - A.card + d + 4) + 4 * L := by
    intro W hWS hW2 hWpaths
    have hpair : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (NZ u).Nonempty → (NZ v).Nonempty →
        2 * (degO u + degO v) ≤ L - A.card + d + 4 := by
      intro u huW v hvW huv hXne hYne
      have huS : u ∈ S := hWS huW
      have hvS : v ∈ S := hWS hvW
      let gf : Fin L := ⟨g, by omega⟩
      have hno_g : ∀ w ∈ S, Disjoint (NZ w) ((NZ w).image (· + gf)) := by
        intro w hwS
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz2
        have h1 : G.Adj w (f (dbl z0)) := (Finset.mem_filter.mp hz0).2
        have h2 : G.Adj w (f (dbl (z0 + gf))) := (Finset.mem_filter.mp hz1).2
        have hdbl_g : dbl (z0 + gf) = dbl z0 + ⟨d + 2, by omega⟩ := by
          have h := doubling_add_mk z0 g (by omega : 2 * g < L)
          have hfg : (⟨d + 2, by omega⟩ : Fin L) = ⟨2 * g, by omega⟩ := Fin.ext (by simp [h2g])
          rw [hfg]; exact h
        rw [hdbl_g] at h2
        exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisjO w hwS) h1 h2
      let Au := NZ u ∪ (NZ u).image (· + gf)
      let Bv := NZ v ∪ (NZ v).image (· + gf)
      have hAu_card : Au.card = 2 * degO u := by
        rw [Finset.card_union_of_disjoint (hno_g u huS),
            Finset.card_image_of_injective _ (add_left_injective gf), hNZ_card]; omega
      have hBv_card : Bv.card = 2 * degO v := by
        rw [Finset.card_union_of_disjoint (hno_g v hvS),
            Finset.card_image_of_injective _ (add_left_injective gf), hNZ_card]; omega
      let s0 : Fin L := ⟨2 * g + 1, by omega⟩
      let B0 := Au.image (· + s0)
      have hB0_card : B0.card = 2 * degO u := by
        rw [Finset.card_image_of_injective _ (add_left_injective s0), hAu_card]
      have hB0ne : B0.Nonempty := by
        obtain ⟨x, hx⟩ := hXne
        exact ⟨x + s0, Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩⟩
      let T : ℕ := A.card - d - 3
      have hT_pos : 1 ≤ T := by omega
      let U := (Finset.univ : Finset (Fin L)).filter
        (fun z => ∃ s : ℕ, s < T ∧ z - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B0)
      have hU_ge : min L (B0.card + T - 1) ≤ U.card :=
        GraphLib.card_shift_union_ge (by omega : 2 ≤ L) B0 hB0ne T hT_pos
      have hforbid_j : ∀ z1 ∈ NZ u, ∀ z2 ∈ NZ v, ∀ j : ℕ, 1 ≤ j → (hj2 : j ≤ A.card - 1) →
          z2 ≠ z1 + ⟨g + j, by dsimp only [L, g]; omega⟩ := by
        intro z1 hz1 z2 hz2 j hj1 hj2 heq
        have h1 : G.Adj u (f (dbl z1)) := (Finset.mem_filter.mp hz1).2
        have h2 : G.Adj v (f (dbl z2)) := (Finset.mem_filter.mp hz2).2
        have hjk : j ≤ k - 1 := by omega
        have h2gj : 2 * (g + j) < L := by dsimp only [L, g]; omega
        have hdbl_eq : dbl z2 = dbl z1 + ⟨2 * (g + j), h2gj⟩ := by
          rw [heq]; exact doubling_add_mk z1 (g + j) h2gj
        have hpath := hWpaths ⟨u, huS⟩ ⟨v, hvS⟩ huW hvW (fun h => huv (congrArg Subtype.val h))
          (2 * j) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq h1 h2)
      have hUBv_disj : Disjoint U Bv := by
        rw [Finset.disjoint_left]
        intro z hzU hzBv
        obtain ⟨s, hsT, hzsB0⟩ := (Finset.mem_filter.mp hzU).2
        obtain ⟨w, hwAu, hw_eq⟩ := Finset.mem_image.mp hzsB0
        have hs_lt : s < L := by omega
        have hzs : z = w + s0 + ⟨s, hs_lt⟩ := by
          have hmod : (⟨s % L, Nat.mod_lt s (by omega)⟩ : Fin L) = ⟨s, hs_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hs_lt)
          rw [hmod] at hw_eq; exact eq_add_of_sub_eq hw_eq.symm
        have hs_bound : s < A.card - d - 3 := hsT
        rcases Finset.mem_union.mp hwAu with hwu | hwu' <;>
        rcases Finset.mem_union.mp hzBv with hzv | hzv'
        · -- z = w + (2g + 1 + s) => j = g + 1 + s
          have heq : z = w + ⟨g + (g + 1 + s), by omega⟩ := by
            rw [hzs, add_assoc]; congr 1; apply Fin.ext
            change ((2 * g + 1) + s) % L = g + (g + 1 + s)
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact hforbid_j w hwu z hzv (g + 1 + s) (by omega) (by omega) heq
        · -- y + g = w + (2g + 1 + s) => y = w + (g + 1 + s), j = 1 + s
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzv'
          have heq : y = w + ⟨g + (1 + s), by omega⟩ := by
            apply add_right_cancel (b := gf)
            rw [hzs, add_assoc, add_assoc]; congr 1; apply Fin.ext
            change ((2 * g + 1) + s) % L = ((g + (1 + s)) + g) % L
            congr 1; omega
          exact hforbid_j w hwu y hy (1 + s) (by omega) (by omega) heq
        · -- z = x + g + (2g + 1 + s) => j = 2g + 1 + s
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwu'
          have hs1 : (2 * g + 1) + s < L := by dsimp only [L, g]; omega
          have hs2 : g + ((2 * g + 1) + s) < L := by dsimp only [L, g]; omega
          have heq : z = x + ⟨g + (2 * g + 1 + s), by omega⟩ := by
            rw [hzs, add_assoc, add_assoc]; congr 1; apply Fin.ext
            change (g + ((2 * g + 1) + s) % L) % L = g + (2 * g + 1 + s)
            rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2]
          exact hforbid_j x hx z hzv (2 * g + 1 + s) (by omega) (by omega) heq
        · -- y + g = x + g + (2g + 1 + s) => y = x + (2g + 1 + s), j = g + 1 + s
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwu'
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzv'
          have hs1 : (2 * g + 1) + s < L := by dsimp only [L, g]; omega
          have heq : y = x + ⟨g + (g + 1 + s), by omega⟩ := by
            apply add_right_cancel (b := gf)
            have h1 : s0 + ⟨s, hs_lt⟩ = ⟨g + (g + 1 + s), by omega⟩ := by
              apply Fin.ext; change ((2 * g + 1) + s) % L = g + (g + 1 + s)
              rw [Nat.mod_eq_of_lt hs1]; omega
            rw [hzs, show x + gf + s0 + ⟨s, hs_lt⟩ = (x + (s0 + ⟨s, hs_lt⟩)) + gf by abel, h1]
          exact hforbid_j x hx y hy (g + 1 + s) (by omega) (by omega) heq
      have hsum_le : U.card + Bv.card ≤ L := by
        have := Finset.card_le_univ (U ∪ Bv)
        rw [Finset.card_union_of_disjoint hUBv_disj, Fintype.card_fin] at this
        exact this
      have hBv_pos : 1 ≤ Bv.card := by
        rw [hBv_card]; have := Finset.card_pos.mpr hYne; rw [hNZ_card] at this; omega
      have hmin_eq : min L (B0.card + T - 1) = B0.card + T - 1 := by
        by_cases h : L ≤ B0.card + T - 1
        · rw [min_eq_left h] at hU_ge; omega
        · exact min_eq_right (by omega)
      rw [hmin_eq, hB0_card] at hU_ge
      rw [hBv_card] at hsum_le
      omega
    -- Sum over W using max u0 and second-max v0!
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u0, hu0W, hu0_max⟩ := Finset.exists_max_image W degO hWne
    let W1 := W.erase u0
    have hW1_card : W1.card = W.card - 1 := Finset.card_erase_of_mem hu0W
    have hW1_ne : W1.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v0, hv0W1, hv0_max⟩ := Finset.exists_max_image W1 degO hW1_ne
    have hv0W : v0 ∈ W := (Finset.mem_erase.mp hv0W1).2
    have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0W1).1
    have hsplit : ∑ u ∈ W, degO u = degO u0 + ∑ u ∈ W1, degO u := by
      rw [← Finset.add_sum_erase W degO hu0W]
    by_cases hv0z : degO v0 = 0
    · have hrest : ∑ u ∈ W1, degO u = 0 :=
        Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hv0z ▸ hv0_max u hu))
      rw [hsplit, hrest, add_zero]
      have := hdegO_le u0; omega
    · have hv0_le : degO v0 ≤ degO u0 := hu0_max v0 hv0W
      have hXne : (NZ u0).Nonempty := Finset.card_pos.mp (by rw [hNZ_card]; omega)
      have hYne : (NZ v0).Nonempty := Finset.card_pos.mp (by rw [hNZ_card]; omega)
      have hp := hpair u0 hu0W v0 hv0W hv0_ne.symm hXne hYne
      have h4v0 : 4 * degO v0 ≤ L - A.card + d + 4 := by omega
      have hrest_le : 4 * ∑ u ∈ W1, degO u ≤ W1.card * (L - A.card + d + 4) := by
        calc 4 * ∑ u ∈ W1, degO u = ∑ u ∈ W1, 4 * degO u := by rw [Finset.mul_sum]
          _ ≤ ∑ _u ∈ W1, (L - A.card + d + 4) := Finset.sum_le_sum (fun u hu => by
              have := hv0_max u hu; omega)
          _ = W1.card * (L - A.card + d + 4) := by rw [Finset.sum_const, smul_eq_mul]
      have hu0_le := hdegO_le u0
      rw [hsplit, mul_add]
      have hmul : W1.card * (L - A.card + d + 4) ≤ W.card * (L - A.card + d + 4) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have hA_bd := hside_bound A Finset.subset_union_left (by omega) hpaths.1
  have hB_bd := hside_bound B Finset.subset_union_right (by omega) hpaths.2.1
  change 4 * (∑ u ∈ A, degO u + ∑ v ∈ B, degO v) ≤ (A.card + B.card) * (L - A.card + d + 4) + 8 * L
  rw [mul_add, add_mul]
  omega

/-- **Lemma 6, Regime 2 (`k + 1 <= a`, any even `d >= 2`, `k >= 5`):**
`2 * (e(A, O) + e(B, O)) <= 2 * b * (d + 4) + L`. -/
theorem asym_dfly_cross_hi_a_any {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    2 * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
         ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      2 * B.card * (d + 4) + (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let NZ : V → Finset (Fin L) := fun u => Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hNZ_card : ∀ u, (NZ u).card = degO u := by
    intro u
    refine Finset.card_bij (fun z _ => dbl z) ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · intro a _ b _ h; exact hdbl_bij.1 h
    · intro x hx
      obtain ⟨z, rfl⟩ := hdbl_bij.2 x
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  let gf : Fin L := ⟨g, by omega⟩
  have hno_g : ∀ w ∈ S, Disjoint (NZ w) ((NZ w).image (· + gf)) := by
    intro w hwS
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz2
    have h1 : G.Adj w (f (dbl z0)) := (Finset.mem_filter.mp hz0).2
    have h2 : G.Adj w (f (dbl (z0 + gf))) := (Finset.mem_filter.mp hz1).2
    have hdbl_g : dbl (z0 + gf) = dbl z0 + ⟨d + 2, by omega⟩ := by
      have h := doubling_add_mk z0 g (by omega : 2 * g < L)
      have hfg : (⟨d + 2, by omega⟩ : Fin L) = ⟨2 * g, by omega⟩ := Fin.ext (by simp [h2g])
      rw [hfg]; exact h
    rw [hdbl_g] at h2
    exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisjO w hwS) h1 h2
  have hdeg_half : ∀ w ∈ S, 2 * degO w ≤ L := by
    intro w hwS
    have h := Finset.card_le_univ (NZ w ∪ (NZ w).image (· + gf))
    rw [Finset.card_union_of_disjoint (hno_g w hwS),
        Finset.card_image_of_injective _ (add_left_injective gf),
        hNZ_card, Fintype.card_fin] at h
    omega
  -- Same-side pair bound: if u != v on the same side BOTH have degO > 0, then degO v <= g + 1 = d2 + 2!
  have hsame_cap : ∀ (W : Finset V), W ⊆ S →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 0 < degO u → degO v ≤ d2 + 2 := by
    intro W hWS hWpaths u huW v hvW huv hupos
    have huS := hWS huW; have hvS := hWS hvW
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hupos)
    have hforb : ∀ z ∈ NZ v, (z - z0 + gf).val < 2 * g + 1 := by
      intro z hz
      by_contra hge
      push Not at hge
      -- Let t = (z - z0).val; then g + 1 <= t <= L - g - 1!
      have ht_lo : g + 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - g - 1 := by
        have hv1 := (z - z0).isLt
        have hadd : (z - z0 + gf).val = ((z - z0).val + g) % L := Fin.val_add _ _
        rw [hadd] at hge
        by_cases hlt : (z - z0).val + g < L
        · rw [Nat.mod_eq_of_lt hlt] at hge; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hge; omega
      by_cases hhalf : (z - z0).val ≤ g + (k - 1)
      · let j := (z - z0).val - g
        have h2gj : 2 * (g + j) < L := by dsimp only [L, g, j]; omega
        have hjeq : z = z0 + ⟨g + j, by omega⟩ := by
          have hsub : z - z0 = ⟨g + j, by omega⟩ := Fin.ext (by simp [j]; omega)
          exact eq_add_of_sub_eq' hsub
        have hdbl_eq : dbl z = dbl z0 + ⟨2 * (g + j), h2gj⟩ := by
          have h := doubling_add_mk z0 (g + j) h2gj
          rw [← hjeq] at h; exact h
        have hpath := hWpaths ⟨u, huS⟩ ⟨v, hvS⟩ huW hvW (fun h => huv (congrArg Subtype.val h))
          (2 * j) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
      · -- Symmetric direction: z0 - z has value L - (z - z0).val ∈ [g + 1, g + k - 1]!
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z - z0).isLt; have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let j := (z0 - z).val - g
        have h2gj : 2 * (g + j) < L := by dsimp only [L, g, j]; omega
        have hjeq : z0 = z + ⟨g + j, by omega⟩ := by
          have hsub : z0 - z = ⟨g + j, by omega⟩ := Fin.ext (by simp [j]; omega)
          exact eq_add_of_sub_eq' hsub
        have hdbl_eq : dbl z0 = dbl z + ⟨2 * (g + j), h2gj⟩ := by
          have h := doubling_add_mk z (g + j) h2gj
          rw [← hjeq] at h; exact h
        have hpath := hWpaths ⟨v, hvS⟩ ⟨u, huS⟩ hvW huW (fun h => huv (congrArg Subtype.val h).symm)
          (2 * j) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
    -- Map NZ v ∪ (NZ v + g) into [0, 3*g + 1)? Even better: map NZ v into Fin (2 * g + 1) and pair i with i + g!
    let M : Finset ℕ := (NZ v).image (fun z => (z - z0 + gf).val)
    have hM_card : M.card = degO v := by
      rw [← hNZ_card, Finset.card_image_of_injective]
      intro a b hab
      have h1 : a - z0 + gf = b - z0 + gf := Fin.ext hab
      have h2 := add_right_cancel h1
      exact sub_left_inj.mp h2
    have hM_sub : M ⊆ Finset.range (2 * g + 1) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (hforb z hz)
    have hM_nog : ∀ t ∈ M, t + g ∉ M := by
      intro t ht htg
      obtain ⟨z1, hz1, ht1⟩ := Finset.mem_image.mp ht
      obtain ⟨z2, hz2, ht2⟩ := Finset.mem_image.mp htg
      have hlt1 := hforb z1 hz1
      have hlt2 := hforb z2 hz2
      have hfeq : z2 - z0 + gf = (z1 - z0 + gf) + gf := by
        apply Fin.ext; rw [ht2, Fin.val_add, ht1]; change t + g = (t + g) % L
        exact (Nat.mod_eq_of_lt (by omega)).symm
      have hz2eq : z2 = z1 + gf := by
        have := add_right_cancel hfeq
        have hsub : z2 - z0 = (z1 + gf) - z0 := by
          calc z2 - z0 = (z1 - z0) + gf := this
            _ = (z1 + gf) - z0 := by abel
        exact sub_left_inj.mp hsub
      exact Finset.disjoint_left.mp (hno_g v hvS) hz2 (Finset.mem_image.mpr ⟨z1, hz1, hz2eq.symm⟩)
    -- Disjoint union M ⊔ (M + g) ⊆ range (3 * g + 1)? Wait: M ⊆ range (2*g + 1) and M + g has elements up to 3*g!
    -- Even better: split M into M_lo = M ∩ range g and M_hi = M \ range g!
    -- Actually M_lo + g ⊆ [g, 2*g) is disjoint from M_hi ∩ [g, 2*g), so |M ∩ range (2*g)| <= g, plus {2*g} <= 1 => |M| <= g + 1!
    let M0 := M.filter (fun t => t < g)
    let M1 := M.filter (fun t => g ≤ t ∧ t < 2 * g)
    let M2 := M.filter (fun t => t = 2 * g)
    have hM_part : M.card ≤ M0.card + M1.card + M2.card := by
      have hsub : M ⊆ (M0 ∪ M1) ∪ M2 := by
        intro t ht
        have hlt := Finset.mem_range.mp (hM_sub ht)
        by_cases h1 : t < g
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h1⟩))
        · by_cases h2 : t < 2 * g
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by omega⟩)
      calc M.card ≤ ((M0 ∪ M1) ∪ M2).card := Finset.card_le_card hsub
        _ ≤ (M0 ∪ M1).card + M2.card := Finset.card_union_le _ _
        _ ≤ M0.card + M1.card + M2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have h01 : M0.card + M1.card ≤ g := by
      have hdisj01 : Disjoint (M0.image (· + g)) M1 := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy1
        exact hM_nog t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hy2).1
      have hsub01 : M0.image (· + g) ∪ M1 ⊆ Finset.Ico g (2 * g) := by
        intro y hy
        rcases Finset.mem_union.mp hy with h | h
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
          have := (Finset.mem_filter.mp ht).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · have := (Finset.mem_filter.mp h).2; exact Finset.mem_Ico.mpr this
      have hc := Finset.card_le_card hsub01
      rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ (add_left_injective g),
          Nat.card_Ico] at hc
      omega
    have hM2_le : M2.card ≤ 1 := by
      have hsub2 : M2 ⊆ {2 * g} := fun t ht => Finset.mem_singleton.mpr (Finset.mem_filter.mp ht).2
      exact le_trans (Finset.card_le_card hsub2) (by simp)
    omega
  -- Opposite-side cap: if u ∈ A and v ∈ B BOTH have degO > 0, then degO u <= d + 5 and degO v <= d + 5!
  have hopp_cap : ∀ u ∈ A, ∀ v ∈ B, 0 < degO u → degO v ≤ d + 5 := by
    intro u huA v hvB hupos
    have huS := Finset.mem_union_left B huA
    have hvS := Finset.mem_union_right A hvB
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hupos)
    have hforb : ∀ z ∈ NZ v, (z - z0).val = 0 ∨ (k - 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - k + 1) := by
      intro z hz
      by_contra hbad
      push Not at hbad
      have hne0 : (z - z0).val ≠ 0 := hbad.1
      have hlt_L := (z - z0).isLt
      by_cases hlo : (z - z0).val ≤ k - 2
      · let m := (z - z0).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z = z0 + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z0 = dbl z + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z = dbl z0 + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z0 m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.2 ⟨v, hvS⟩ ⟨u, huS⟩ hvB huA
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
      · have hhi : L - (k - 2) ≤ (z - z0).val := by have := hbad.2; omega
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let m := (z0 - z).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z0 = z + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z = dbl z0 + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z0 = dbl z + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.1 ⟨u, huS⟩ ⟨v, hvS⟩ huA hvB
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
    have hsub : (NZ v).image (fun z => (z - z0).val) ⊆ insert 0 (Finset.Icc (k - 1) (L - k + 1)) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      rcases hforb z hz with h0 | hI
      · exact Finset.mem_insert_self 0 _ |> fun h => h0.symm ▸ h
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr hI)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · rw [hNZ_card] at hcard
      have hcard2 := Finset.card_insert_le 0 (Finset.Icc (k - 1) (L - k + 1))
      rw [Nat.card_Icc] at hcard2
      omega
    · intro a b hab; exact sub_left_inj.mp (Fin.ext hab)
  have hopp_cap' : ∀ u ∈ A, ∀ v ∈ B, 0 < degO v → degO u ≤ d + 5 := by
    intro u huA v hvB hvpos
    have huS := Finset.mem_union_left B huA
    have hvS := Finset.mem_union_right A hvB
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by rw [hNZ_card]; exact hvpos)
    have hforb : ∀ z ∈ NZ u, (z - z0).val = 0 ∨ (k - 1 ≤ (z - z0).val ∧ (z - z0).val ≤ L - k + 1) := by
      intro z hz
      by_contra hbad
      push Not at hbad
      have hne0 : (z - z0).val ≠ 0 := hbad.1
      have hlt_L := (z - z0).isLt
      by_cases hlo : (z - z0).val ≤ k - 2
      · let m := (z - z0).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z = z0 + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z0 = dbl z + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z = dbl z0 + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z0 m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.1 ⟨u, huS⟩ ⟨v, hvS⟩ huA hvB
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hz0).2)
      · have hhi : L - (k - 2) ≤ (z - z0).val := by have := hbad.2; omega
        have hrev : (z0 - z).val = L - (z - z0).val := by
          have h1 : (z - z0) + (z0 - z) = 0 := by abel
          have h2 := congrArg Fin.val h1
          rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
          have := (z0 - z).isLt
          by_cases hlt : (z - z0).val + (z0 - z).val < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        let m := (z0 - z).val
        have h2m : 2 * m < L := by dsimp only [L, m]; omega
        have hmeq : z0 = z + ⟨m, by omega⟩ := eq_add_of_sub_eq' (Fin.ext rfl)
        have hdbl_eq : dbl z = dbl z0 + ⟨L - 2 * m, by omega⟩ := by
          have h1 : dbl z0 = dbl z + ⟨2 * m, h2m⟩ := by
            have h := doubling_add_mk z m h2m
            rw [← hmeq] at h; exact h
          rw [h1, add_assoc]
          have hzero : (⟨2 * m, by omega⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : 2 * m + (L - 2 * m) = L := by omega
            rw [this, Nat.mod_self]
          rw [hzero, add_zero]
        have hpath := hpaths.2.2.2 ⟨v, hvS⟩ ⟨u, huS⟩ hvB huA
          (2 * (k - 1 - m) + 1) (by omega) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisjO hpath hdbl_eq (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hz).2)
    have hsub : (NZ u).image (fun z => (z - z0).val) ⊆ insert 0 (Finset.Icc (k - 1) (L - k + 1)) := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      rcases hforb z hz with h0 | hI
      · exact Finset.mem_insert_self 0 _ |> fun h => h0.symm ▸ h
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr hI)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · rw [hNZ_card] at hcard
      have hcard2 := Finset.card_insert_le 0 (Finset.Icc (k - 1) (L - k + 1))
      rw [Nat.card_Icc] at hcard2
      omega
    · intro a b hab; exact sub_left_inj.mp (Fin.ext hab)
  -- Now split on |A_pos| >= 2 and |B_pos| >= 2!
  let Apos := A.filter (fun u => 0 < degO u)
  let Bpos := B.filter (fun v => 0 < degO v)
  have hsumA : ∑ u ∈ A, degO u = ∑ u ∈ Apos, degO u := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => ?_); split_ifs <;> omega
  have hsumB : ∑ v ∈ B, degO v = ∑ v ∈ Bpos, degO v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> omega
  change 2 * (∑ u ∈ A, degO u + ∑ v ∈ B, degO v) ≤ 2 * B.card * (d + 4) + L
  rw [hsumA, hsumB]
  have hA2_bd : 2 ≤ Apos.card → ∑ u ∈ Apos, degO u ≤ A.card * (d2 + 2) := by
    intro h2
    calc ∑ u ∈ Apos, degO u ≤ ∑ _u ∈ Apos, (d2 + 2) := Finset.sum_le_sum (fun u hu => by
            have huA := (Finset.mem_filter.mp hu).1
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (Apos.erase u).card)
            have hwne := (Finset.mem_erase.mp hw).1
            have hwP := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
            exact hsame_cap A Finset.subset_union_left hpaths.1 w hwP.1 u huA hwne hwP.2)
      _ = Apos.card * (d2 + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ A.card * (d2 + 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hB2_bd : 2 ≤ Bpos.card → ∑ v ∈ Bpos, degO v ≤ B.card * (d2 + 2) := by
    intro h2
    calc ∑ v ∈ Bpos, degO v ≤ ∑ _v ∈ Bpos, (d2 + 2) := Finset.sum_le_sum (fun v hv => by
            have hvB := (Finset.mem_filter.mp hv).1
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega : 0 < (Bpos.erase v).card)
            have hwne := (Finset.mem_erase.mp hw).1
            have hwP := Finset.mem_filter.mp (Finset.mem_erase.mp hw).2
            exact hsame_cap B Finset.subset_union_right hpaths.2.1 w hwP.1 v hvB hwne hwP.2)
      _ = Bpos.card * (d2 + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hA1_bd : Apos.card ≤ 1 → 2 * ∑ u ∈ Apos, degO u ≤ L := by
    intro h1
    by_cases h0 : Apos.card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : Apos.card = 1)
      have huA : u ∈ A := (Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)).1
      rw [hu, Finset.sum_singleton]
      exact hdeg_half u (Finset.mem_union_left B huA)
  have hB1_bd : Bpos.card ≤ 1 → 2 * ∑ v ∈ Bpos, degO v ≤ L := by
    intro h1
    by_cases h0 : Bpos.card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : Bpos.card = 1)
      have hvB : v ∈ B := (Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self v)).1
      rw [hv, Finset.sum_singleton]
      exact hdeg_half v (Finset.mem_union_right A hvB)
  by_cases hA2 : 2 ≤ Apos.card <;> by_cases hB2 : 2 ≤ Bpos.card
  · have h1 := hA2_bd hA2; have h2 := hB2_bd hB2
    have hABmul : A.card * (d2 + 2) ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ hAB
    have hmul4 : 2 * (B.card * (d2 + 2) + B.card * (d2 + 2)) = 2 * B.card * (d + 4) := by
      have : 4 * (d2 + 2) = 2 * (d + 4) := by omega
      nlinarith
    omega
  · have h1 := hA2_bd hA2; have h2 := hB1_bd (by omega)
    have hABmul : A.card * (d2 + 2) ≤ B.card * (d2 + 2) := Nat.mul_le_mul_right _ hAB
    have hmul : 2 * (B.card * (d2 + 2)) ≤ 2 * B.card * (d + 4) := by nlinarith
    omega
  · have h1 := hA1_bd (by omega); have h2 := hB2_bd hB2
    have hmul : 2 * (B.card * (d2 + 2)) ≤ 2 * B.card * (d + 4) := by nlinarith
    omega
  · -- Both Apos.card <= 1 and Bpos.card <= 1!
    by_cases hA0 : Apos.card = 0
    · rw [Finset.card_eq_zero.mp hA0, Finset.sum_empty, zero_add]
      have := hB1_bd (by omega); omega
    · by_cases hB0 : Bpos.card = 0
      · rw [Finset.card_eq_zero.mp hB0, Finset.sum_empty, add_zero]
        have := hA1_bd (by omega); omega
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : Apos.card = 1)
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : Bpos.card = 1)
        have huP := Finset.mem_filter.mp (hu ▸ Finset.mem_singleton_self u)
        have hvP := Finset.mem_filter.mp (hv ▸ Finset.mem_singleton_self v)
        have hdu := hopp_cap' u huP.1 v hvP.1 hvP.2
        have hdv := hopp_cap u huP.1 v hvP.1 huP.2
        rw [hu, hv, Finset.sum_singleton, Finset.sum_singleton]
        nlinarith

/-- Backwards-compatible wrapper for `asym_dfly_cross_hi_a`. -/
theorem asym_dfly_cross_hi_a {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 10 ≤ k) (hd_lo : 2 ≤ d) (_hd_hi : d ≤ 50) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : k + 1 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    2 * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
         ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      2 * B.card * (d + 4) + (2 * k + 1 + d) :=
  asym_dfly_cross_hi_a_any (by omega) hd_lo hd_ev hno hfinj hcyc A B hdisj hdisjO hA_lo hAB hdegA hdegB

/-- **Sliding-Window Interval-Avoidance Bound on `Fin L`:**
If `W ⊆ Fin L` avoids all forward shifts `r ∈ [p, q]` (`1 ≤ p ≤ q`, `q + 1 ≤ L`),
then `(q + 1) * W.card ≤ p * L`. -/
private lemma card_avoid_interval_le {L p q : ℕ} [NeZero L]
    (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q + 1 ≤ L)
    (W : Finset (Fin L))
    (hforb : ∀ x ∈ W, ∀ y ∈ W, ∀ r : ℕ, p ≤ r → ∀ hr : r ≤ q, y ≠ x + ⟨r, by omega⟩) :
    (q + 1) * W.card ≤ p * L := by
  let P := ((Finset.univ : Finset (Fin L)) ×ˢ W).filter (fun sw => (sw.2 - sw.1).val < q + 1)
  have hL : P.card = (q + 1) * W.card := by
    have hsum : P.card = ∑ w ∈ W, ((Finset.univ : Finset (Fin L)).filter (fun s => (w - s).val < q + 1)).card := by
      simp only [P, Finset.card_filter, Finset.sum_product_right]
    rw [hsum]
    have hconst : ∀ w ∈ W, ((Finset.univ : Finset (Fin L)).filter (fun s => (w - s).val < q + 1)).card = q + 1 := by
      intro w _
      conv_rhs => rw [← Finset.card_range (q + 1)]
      symm
      refine Finset.card_bij (fun t ht => w - ⟨t, by have := Finset.mem_range.mp ht; omega⟩) ?_ ?_ ?_
      · intro t ht
        have ht' : t < q + 1 := Finset.mem_range.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hsub : w - (w - ⟨t, by omega⟩) = ⟨t, by omega⟩ := by abel
        rw [hsub]; exact ht'
      · intro a ha b hb hab
        have h1 : (⟨a, by have := Finset.mem_range.mp ha; omega⟩ : Fin L) =
            ⟨b, by have := Finset.mem_range.mp hb; omega⟩ := sub_right_inj.mp hab
        exact congrArg Fin.val h1
      · intro s hs
        have hlt := (Finset.mem_filter.mp hs).2
        refine ⟨(w - s).val, Finset.mem_range.mpr hlt, ?_⟩
        have hws : (⟨(w - s).val, by omega⟩ : Fin L) = w - s := Fin.ext rfl
        rw [hws]; abel
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hU : P.card ≤ p * L := by
    have hsum : P.card = ∑ s : Fin L, (W.filter (fun w => (w - s).val < q + 1)).card := by
      simp only [P, Finset.card_filter, Finset.sum_product]
    rw [hsum]
    calc ∑ s : Fin L, (W.filter (fun w => (w - s).val < q + 1)).card
        ≤ ∑ _s : Fin L, p := by
          apply Finset.sum_le_sum
          intro s _
          let T := W.filter (fun w => (w - s).val < q + 1)
          change T.card ≤ p
          by_cases hne : T.Nonempty
          · obtain ⟨w0, hw0T, hw0_min⟩ := Finset.exists_min_image T (fun w => (w - s).val) hne
            have hw0W : w0 ∈ W := (Finset.mem_filter.mp hw0T).1
            have hw0_lt : (w0 - s).val < q + 1 := (Finset.mem_filter.mp hw0T).2
            have hinj : Set.InjOn (fun w : Fin L => (w - s).val - (w0 - s).val) (T : Set (Fin L)) := by
              intro a ha b hb hab
              have ha_ge : (w0 - s).val ≤ (a - s).val := hw0_min a ha
              have hb_ge : (w0 - s).val ≤ (b - s).val := hw0_min b hb
              have hv : (a - s).val = (b - s).val := by dsimp only at hab; omega
              exact sub_left_inj.mp (Fin.ext hv)
            have hmaps : Set.MapsTo (fun w : Fin L => (w - s).val - (w0 - s).val) (T : Set (Fin L))
                (Finset.range p : Set ℕ) := by
              intro w hw
              have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
              have hw_lt : (w - s).val < q + 1 := (Finset.mem_filter.mp hw).2
              have hw_ge : (w0 - s).val ≤ (w - s).val := hw0_min w hw
              simp only [Finset.mem_coe, Finset.mem_range]
              by_contra hge
              let r := (w - s).val - (w0 - s).val
              have hr_lo : p ≤ r := by omega
              have hr_hi : r ≤ q := by omega
              have hweq : w = w0 + ⟨r, by omega⟩ := by
                have hws : w - s = (w0 - s) + ⟨r, by omega⟩ := by
                  apply Fin.ext
                  rw [Fin.val_add]
                  dsimp only [r]
                  rw [Nat.mod_eq_of_lt (by omega)]
                  omega
                calc w = (w - s) + s := (sub_add_cancel w s).symm
                  _ = ((w0 - s) + ⟨r, by omega⟩) + s := by rw [hws]
                  _ = ((w0 - s) + s) + ⟨r, by omega⟩ := by abel
                  _ = w0 + ⟨r, by omega⟩ := by rw [sub_add_cancel]
              exact hforb w0 hw0W w hwW r hr_lo hr_hi hweq
            have hle := Finset.card_le_card_of_injOn _ hmaps hinj
            rw [Finset.card_range] at hle; exact hle
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = p * L := by simp [mul_comm]
  omega

/-- **Sliding-Window Subthreshold AsymDFLY Bound (`2 <= a <= k`):**
`(d / 2 + a + 1) * (e(A, O) + e(B, O)) ≤ (a + b) * (d / 2 + 2) * L + 2 * (d / 2 + a + 1) * L`. -/
theorem asym_dfly_cross_win {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : 3 ≤ A.card) (hA_hi : A.card ≤ k) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    (d / 2 + A.card + 1) *
      (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
       ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      (A.card + B.card) * (d / 2 + 2) * (2 * k + 1 + d) +
      2 * (d / 2 + A.card + 1) * (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  have hside : ∀ (W : Finset V), W ⊆ S →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (d2 + A.card + 1) * ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card ≤
        W.card * (d2 + 2) * L + (d2 + A.card + 1) * L := by
    intro W hWS hWpaths
    let degW : Fin L → ℕ := fun z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
    have hsum_eq : ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        ∑ z : Fin L, degW z := by
      have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
          (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := by
        intro u _
        symm
        refine Finset.card_bij (fun z _ => dbl z) ?_ ?_ ?_
        · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · intro a _ b _ h; exact hdbl_bij.1 h
        · intro x hx
          obtain ⟨z, rfl⟩ := hdbl_bij.2 x
          exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      rw [Finset.sum_congr rfl h1]
      simp only [degW, Finset.card_filter]
      exact Finset.sum_comm
    let Heavy := (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW z)
    have hHeavy_le : (d2 + A.card + 1) * Heavy.card ≤ (d2 + 2) * L := by
      refine card_avoid_interval_le (p := d2 + 2) (q := d2 + A.card) (by omega) (by omega) (by omega) Heavy ?_
      intro z1 hz1 z2 hz2 r hr_lo hr_hi hzeq
      have h1_ge : 2 ≤ (W.filter (fun u => G.Adj u (f (dbl z1)))).card := (Finset.mem_filter.mp hz1).2
      have h2_ge : 2 ≤ (W.filter (fun u => G.Adj u (f (dbl z2)))).card := (Finset.mem_filter.mp hz2).2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (fun u => G.Adj u (f (dbl z1)))).card)
      have huW : u ∈ W := (Finset.mem_filter.mp hu).1
      have hu_adj : G.Adj u (f (dbl z1)) := (Finset.mem_filter.mp hu).2
      have her_pos : 0 < ((W.filter (fun v => G.Adj v (f (dbl z2)))).erase u).card := by
        have := Finset.card_erase_le (s := W.filter (fun v => G.Adj v (f (dbl z2)))) (a := u)
        by_cases hmem : u ∈ W.filter (fun v => G.Adj v (f (dbl z2)))
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
      have huv : v ≠ u := (Finset.mem_erase.mp hv).1
      have hv_f := Finset.mem_filter.mp (Finset.mem_erase.mp hv).2
      have hvW : v ∈ W := hv_f.1
      have hv_adj : G.Adj v (f (dbl z2)) := hv_f.2
      let j := r - g
      have h2r_lt : 2 * r < L := by dsimp only [L, g]; omega
      have hdbl_eq : dbl z2 = dbl z1 + ⟨2 * r, h2r_lt⟩ := by
        rw [hzeq]; exact doubling_add_mk z1 r h2r_lt
      have hpath := hWpaths ⟨u, hWS huW⟩ ⟨v, hWS hvW⟩ huW hvW (fun h => huv (congrArg Subtype.val h).symm)
        (2 * j) (by dsimp only [j, g]; omega) (by dsimp only [j, g]; omega) (by omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [L, j, g]; omega) hfinj hcyc hdisjO hpath hdbl_eq hu_adj hv_adj)
    have hsum_le : ∑ z : Fin L, degW z ≤ Heavy.card * W.card + L := by
      calc ∑ z : Fin L, degW z
          ≤ ∑ z : Fin L, (if z ∈ Heavy then W.card else 1) := by
            apply Finset.sum_le_sum
            intro z _
            split_ifs with hz
            · exact Finset.card_filter_le _ _
            · have : ¬ (2 ≤ degW z) := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              omega
        _ ≤ ∑ z : Fin L, ((if z ∈ Heavy then W.card else 0) + 1) := by
            apply Finset.sum_le_sum; intro z _; split_ifs <;> omega
        _ = (∑ z : Fin L, if z ∈ Heavy then W.card else 0) + L := by
            rw [Finset.sum_add_distrib]; simp
        _ = Heavy.card * W.card + L := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    rw [hsum_eq]
    have hmul : (d2 + A.card + 1) * (Heavy.card * W.card) ≤ (d2 + 2) * L * W.card := by
      have := Nat.mul_le_mul_right W.card hHeavy_le
      linarith
    have hmul2 : (d2 + A.card + 1) * (Heavy.card * W.card + L) ≤ W.card * (d2 + 2) * L + (d2 + A.card + 1) * L := by
      nlinarith
    exact le_trans (Nat.mul_le_mul_left _ hsum_le) hmul2
  have hA := hside A Finset.subset_union_left (fun u v hu hv hne l hl1 hl2 hlev =>
    hpaths.1 u v hu hv hne l hl1 hl2 hlev)
  have hB := hside B Finset.subset_union_right (fun u v hu hv hne l hl1 hl2 hlev =>
    hpaths.2.1 u v hu hv hne l hl1 hl2 hlev)
  have hd2_eq : d / 2 = d2 := by omega
  rw [hd2_eq]
  change (d2 + A.card + 1) * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card +
      ∑ v ∈ B, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card) ≤
    (A.card + B.card) * (d2 + 2) * L + 2 * (d2 + A.card + 1) * L
  linarith

/-- **Zero-Remainder Endpoint-Disjoint Cluster Packing Lemma (`R_cluster_eff`):**
If `deg : Fin L → ℕ` satisfies `deg z ≤ M`, `Heavy = {z : 2 ≤ deg z}` avoids cyclic distances
`r ∈ [p, q]` (`2 ≤ p`, `2 * p - 1 ≤ q`, `p + q ≤ L`), and every pair at distance `p - 1` satisfies
`deg z + deg (z + (p - 1)) ≤ M`, then `(p - 1 + q) * ∑ z, deg z ≤ ((p - 1) * M + q) * L`. -/
private lemma weighted_cluster_eff_le {L p q M : ℕ} [NeZero L]
    (hp : 2 ≤ p) (hpq : 2 * p - 1 ≤ q) (hL : p + q ≤ L) (hM1 : 1 ≤ M)
    (deg : Fin L → ℕ) (hM : ∀ z, deg z ≤ M)
    (hforb : ∀ z1, 2 ≤ deg z1 → ∀ z2, 2 ≤ deg z2 → ∀ r, p ≤ r → r ≤ q →
      z2 ≠ z1 + ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    (hdisj_end : ∀ z, deg z + deg (z + ⟨p - 1, by omega⟩) ≤ M) :
    (p - 1 + q) * (∑ z : Fin L, deg z) ≤ ((p - 1) * M + q) * L := by
  let Heavy : Finset (Fin L) := Finset.univ.filter (fun z => 2 ≤ deg z)
  let S : Finset (Fin L) := Heavy.filter (fun s => ∀ j : ℕ, 1 ≤ j → j < p → s - ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∉ Heavy)
  let Js : Fin L → Finset ℕ := fun s => (Finset.range p).filter (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy)
  have h0_in : ∀ s ∈ S, 0 ∈ Js s := by
    intro s hs
    have hsH : s ∈ Heavy := (Finset.mem_filter.mp hs).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hz : s + (⟨0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = s := by apply Fin.ext; simp
    rwa [hz]
  let last : Fin L → ℕ := fun s => if h : (Js s).Nonempty then (Js s).max' h else 0
  have hlast_mem : ∀ s ∈ S, last s ∈ Js s := by
    intro s hs
    have hne : (Js s).Nonempty := ⟨0, h0_in s hs⟩
    dsimp only [last]; rw [dif_pos hne]; exact Finset.max'_mem (Js s) hne
  have hlast_le : ∀ s ∈ S, ∀ j ∈ Js s, j ≤ last s := by
    intro s hs j hj
    have hne : (Js s).Nonempty := ⟨0, h0_in s hs⟩
    dsimp only [last]; rw [dif_pos hne]; exact Finset.le_max' (Js s) j hj
  have hlast_lt : ∀ s ∈ S, last s < p := fun s hs => Finset.mem_range.mp (Finset.mem_filter.mp (hlast_mem s hs)).1
  let C : Fin L → Finset (Fin L) := fun s => (Js s).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)
  let R : Fin L → Finset (Fin L) := fun s =>
    (Finset.range (last s + q + 1)).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)
  have hmk_add : ∀ (x : Fin L) (a b : ℕ) (ha : a < L) (hb : b < L) (hab : a + b < L),
      (x + ⟨a, ha⟩) + ⟨b, hb⟩ = x + ⟨a + b, hab⟩ := by
    intro x a b ha hb hab
    apply Fin.ext
    simp only [Fin.val_add]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hsub_add_mk : ∀ (x : Fin L) (a : ℕ) (ha : a < L), (x - ⟨a, ha⟩) + ⟨a, ha⟩ = x :=
    fun x a ha => sub_add_cancel x ⟨a, ha⟩
  -- 1. Cover: Heavy ⊆ S.biUnion C
  have hcover : Heavy ⊆ S.biUnion C := by
    intro z hz
    let Pred := (Finset.range p).filter (fun j => z - ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy)
    have h0P : 0 ∈ Pred := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have : z - (⟨0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = z := by apply Fin.ext; simp
      rwa [this]
    let j0 := Pred.max' ⟨0, h0P⟩
    have hj0_mem : j0 ∈ Pred := Finset.max'_mem Pred ⟨0, h0P⟩
    have hj0_lt : j0 < p := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
    let s := z - ⟨j0 % L, Nat.mod_lt _ (NeZero.pos L)⟩
    have hsH : s ∈ Heavy := (Finset.mem_filter.mp hj0_mem).2
    have hsS : s ∈ S := by
      refine Finset.mem_filter.mpr ⟨hsH, ?_⟩
      intro i hi1 hip hmem
      have hsi : s - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩ = z - ⟨(j0 + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
        have hm_j0 : j0 % L = j0 := Nat.mod_eq_of_lt (by omega)
        have hm_i : i % L = i := Nat.mod_eq_of_lt (by omega)
        have hm_ji : (j0 + i) % L = j0 + i := Nat.mod_eq_of_lt (by omega)
        dsimp only [s]; simp only [hm_j0, hm_i, hm_ji]
        have h1 : (z - ⟨j0 + i, by omega⟩) + ⟨i, by omega⟩ = z - ⟨j0, by omega⟩ := by
          have h2 : ((z - ⟨j0 + i, by omega⟩) + ⟨i, by omega⟩) + ⟨j0, by omega⟩ = z := by
            rw [hmk_add _ i j0 (by omega) (by omega) (by omega)]
            have hcom : (⟨i + j0, by omega⟩ : Fin L) = ⟨j0 + i, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hcom]; exact sub_add_cancel z _
          exact eq_sub_of_add_eq h2
        exact (eq_sub_of_add_eq h1).symm
      rw [hsi] at hmem
      by_cases hlt : j0 + i < p
      · have hle := Finset.le_max' Pred (j0 + i) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩)
        omega
      · exact hforb (z - ⟨(j0 + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩) (Finset.mem_filter.mp hmem).2 z (Finset.mem_filter.mp hz).2
          (j0 + i) (by omega) (by omega) (sub_add_cancel z _).symm
    refine Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_image.mpr ⟨j0, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0_lt, ?_⟩
      have : s + ⟨j0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ = z := sub_add_cancel z _
      rwa [this]
    · exact sub_add_cancel z _
  -- 2. No other start lies inside R s
  have hno_start_in_R : ∀ s ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ last s + q →
      s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∉ S := by
    intro s hs j hj1 hjhi hmemS
    have hlt := hlast_lt s hs
    have hsH : s ∈ Heavy := (Finset.mem_filter.mp hs).1
    have hmemH : s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy := (Finset.mem_filter.mp hmemS).1
    by_cases hjp : j < p
    · have hprev := (Finset.mem_filter.mp hmemS).2 j hj1 hjp
      rw [add_sub_cancel_right] at hprev
      exact hprev hsH
    · by_cases hjq : j ≤ q
      · exact hforb s (Finset.mem_filter.mp hsH).2 (s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)
          (Finset.mem_filter.mp hmemH).2 j (by omega) hjq rfl
      · let r := j - last s
        have hr_lo : p ≤ r := by omega
        have hr_hi : r ≤ q := by omega
        have hlastH : s + ⟨last s % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy := (Finset.mem_filter.mp (hlast_mem s hs)).2
        have heq : s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ =
            (s + ⟨last s % L, Nat.mod_lt _ (NeZero.pos L)⟩) + ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          have hm_j : j % L = j := Nat.mod_eq_of_lt (by omega)
          have hm_l : last s % L = last s := Nat.mod_eq_of_lt (by omega)
          have hm_r : r % L = r := Nat.mod_eq_of_lt (by omega)
          simp only [hm_j, hm_l, hm_r]
          rw [hmk_add s (last s) r (by omega) (by omega) (by omega)]
          congr 1; apply Fin.ext; dsimp only [r]; omega
        exact hforb (s + ⟨last s % L, Nat.mod_lt _ (NeZero.pos L)⟩) (Finset.mem_filter.mp hlastH).2
          (s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩) (Finset.mem_filter.mp hmemH).2 r hr_lo hr_hi heq
  -- 3. R s are pairwise disjoint across s ∈ S
  have hRdisj : (S : Set (Fin L)).PairwiseDisjoint R := by
    intro s1 hs1 s2 hs2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [R, Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨j1, hj1, rfl⟩ := hx1
    obtain ⟨j2, hj2, heq⟩ := hx2
    have hlt1 := hlast_lt s1 hs1; have hlt2 := hlast_lt s2 hs2
    have hm1 : j1 % L = j1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : j2 % L = j2 := Nat.mod_eq_of_lt (by omega)
    simp only [hm1, hm2] at heq
    rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
    · have hs1_eq : s1 = s2 + ⟨(j2 - j1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
        have hm12 : (j2 - j1) % L = j2 - j1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm12]
        have h1 : s2 + ⟨j2, by omega⟩ = (s2 + ⟨j2 - j1, by omega⟩) + ⟨j1, by omega⟩ := by
          rw [hmk_add s2 (j2 - j1) j1 (by omega) (by omega) (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
        exact add_right_cancel (heq.symm.trans h1)
      exact hno_start_in_R s2 hs2 (j2 - j1) (by omega) (by omega) (hs1_eq ▸ hs1)
    · exact hne (add_right_cancel heq).symm
    · have hs2_eq : s2 = s1 + ⟨(j1 - j2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
        have hm12 : (j1 - j2) % L = j1 - j2 := Nat.mod_eq_of_lt (by omega)
        simp only [hm12]
        have h1 : s1 + ⟨j1, by omega⟩ = (s1 + ⟨j1 - j2, by omega⟩) + ⟨j2, by omega⟩ := by
          rw [hmk_add s1 (j1 - j2) j2 (by omega) (by omega) (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
        exact add_right_cancel (heq.trans h1)
      exact hno_start_in_R s1 hs1 (j1 - j2) (by omega) (by omega) (hs2_eq ▸ hs2)
  -- 4. Cardinality of R s and C s
  have hRcard : ∀ s ∈ S, (R s).card = last s + q + 1 := by
    intro s hs
    have hlt := hlast_lt s hs
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have h1 := add_left_cancel hab
    have h2 := congrArg Fin.val h1
    dsimp only at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    exact h2
  have hCcard : ∀ s ∈ S, (C s).card = (Js s).card := by
    intro s hs
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha_lt : a < p := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb_lt : b < p := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h1 := congrArg Fin.val (add_left_cancel hab)
    dsimp only at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  -- 5. Per-cluster local charging: (p - 1 + q) * ∑ z ∈ C s, (deg z - 1) ≤ (p - 1) * (M - 1) * (R s).card
  have hlocal : ∀ s ∈ S, (p - 1 + q) * (∑ z ∈ C s, (deg z - 1)) ≤ (p - 1) * (M - 1) * (R s).card := by
    intro s hs
    have hlt := hlast_lt s hs
    have hRc := hRcard s hs
    have hCc := hCcard s hs
    have hJ_le_last : (Js s).card ≤ last s + 1 := by
      have hsub : Js s ⊆ Finset.range (last s + 1) := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hlast_le s hs j hj))
      simpa using Finset.card_le_card hsub
    have hC_le_p : (C s).card ≤ p := by
      rw [hCc]; exact le_trans (Finset.card_filter_le _ _) (by simp)
    by_cases hfull : (C s).card ≤ p - 1
    · have hsum_le : ∑ z ∈ C s, (deg z - 1) ≤ (C s).card * (M - 1) := by
        calc ∑ z ∈ C s, (deg z - 1) ≤ ∑ _z ∈ C s, (M - 1) :=
              Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
          _ = (C s).card * (M - 1) := by simp
      have hratio : (p - 1 + q) * (C s).card ≤ (p - 1) * (R s).card := by nlinarith
      calc (p - 1 + q) * (∑ z ∈ C s, (deg z - 1))
          ≤ (p - 1 + q) * ((C s).card * (M - 1)) := Nat.mul_le_mul_left _ hsum_le
        _ = ((p - 1 + q) * (C s).card) * (M - 1) := by ring
        _ ≤ ((p - 1) * (R s).card) * (M - 1) := Nat.mul_le_mul_right _ hratio
        _ = (p - 1) * (M - 1) * (R s).card := by ring
    · have hCp : (C s).card = p := by omega
      have hJp : Js s = Finset.range p := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp; omega)
      have hlast_eq : last s = p - 1 := by
        have h1 : p - 1 ≤ last s := hlast_le s hs (p - 1) (by rw [hJp]; exact Finset.mem_range.mpr (by omega))
        omega
      let z0 : Fin L := s
      let z1 : Fin L := s + ⟨p - 1, by omega⟩
      have hz0_in : z0 ∈ C s := by
        refine Finset.mem_image.mpr ⟨0, by rw [hJp]; exact Finset.mem_range.mpr (by omega), ?_⟩
        apply Fin.ext; simp [z0]
      have hz1_in : z1 ∈ C s := by
        refine Finset.mem_image.mpr ⟨p - 1, by rw [hJp]; exact Finset.mem_range.mpr (by omega), ?_⟩
        simp [z1, Nat.mod_eq_of_lt (by omega : p - 1 < L)]
      have hz_ne : z0 ≠ z1 := by
        intro h
        have h0 : (⟨p - 1, by omega⟩ : Fin L) = 0 := by
          have : z0 + (0 : Fin L) = z0 + ⟨p - 1, by omega⟩ := by simpa [z0, z1] using h
          exact (add_left_cancel this).symm
        have := congrArg Fin.val h0
        simp at this; omega
      let Pair : Finset (Fin L) := {z0, z1}
      have hPair_sub : Pair ⊆ C s := by
        intro z hz; simp only [Pair, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hRest_card : (C s \ Pair).card = p - 2 := by
        have hPc : Pair.card = 2 := Finset.card_pair hz_ne
        have hsp := Finset.card_sdiff_add_card_eq_card hPair_sub
        omega
      have hsum_pair : ∑ z ∈ Pair, (deg z - 1) ≤ M - 1 := by
        rw [Finset.sum_pair hz_ne]
        have hd := hdisj_end s
        have hdeg0 : 2 ≤ deg z0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
        have hz1H : z1 ∈ Heavy := by
          have := hlast_mem s hs
          have hmem := (Finset.mem_filter.mp this).2
          have hm : (p - 1) % L = p - 1 := Nat.mod_eq_of_lt (by omega)
          simpa [z1, hlast_eq, hm] using hmem
        have hdeg1 : 2 ≤ deg z1 := (Finset.mem_filter.mp hz1H).2
        dsimp only [z0, z1] at hdeg0 hdeg1 ⊢
        omega
      have hsum_rest : ∑ z ∈ C s \ Pair, (deg z - 1) ≤ (p - 2) * (M - 1) := by
        calc ∑ z ∈ C s \ Pair, (deg z - 1) ≤ ∑ _z ∈ C s \ Pair, (M - 1) :=
              Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
          _ = (p - 2) * (M - 1) := by simp [hRest_card]
      have hsum_C : ∑ z ∈ C s, (deg z - 1) ≤ (p - 1) * (M - 1) := by
        have hsp := (Finset.sum_sdiff hPair_sub (f := fun z => deg z - 1)).symm
        have hadd : (p - 2) * (M - 1) + (M - 1) = (p - 1) * (M - 1) := by
          have : p - 2 + 1 = p - 1 := by omega
          calc (p - 2) * (M - 1) + (M - 1) = (p - 2 + 1) * (M - 1) := by ring
            _ = (p - 1) * (M - 1) := by rw [this]
        omega
      have hRge : p - 1 + q ≤ (R s).card := by omega
      calc (p - 1 + q) * (∑ z ∈ C s, (deg z - 1))
          ≤ (p - 1 + q) * ((p - 1) * (M - 1)) := Nat.mul_le_mul_left _ hsum_C
        _ = (p - 1) * (M - 1) * (p - 1 + q) := by ring
        _ ≤ (p - 1) * (M - 1) * (R s).card := Nat.mul_le_mul_left _ hRge
  -- 6. Sum over S and combine with non-heavy vertices
  have hHeavy_sum : (p - 1 + q) * (∑ z ∈ Heavy, (deg z - 1)) ≤ (p - 1) * (M - 1) * L := by
    have hbiu : ∀ (U : Finset (Fin L)), ∑ z ∈ U.biUnion C, (deg z - 1) ≤ ∑ s ∈ U, ∑ z ∈ C s, (deg z - 1) := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hun : ∑ z ∈ C a ∪ U.biUnion C, (deg z - 1) ≤
            ∑ z ∈ C a, (deg z - 1) + ∑ z ∈ U.biUnion C, (deg z - 1) := by
          have := Finset.sum_union_inter (s₁ := C a) (s₂ := U.biUnion C) (f := fun z => deg z - 1)
          omega
        omega
    have h1 : ∑ z ∈ Heavy, (deg z - 1) ≤ ∑ s ∈ S, ∑ z ∈ C s, (deg z - 1) :=
      le_trans (Finset.sum_le_sum_of_subset hcover) (hbiu S)
    calc (p - 1 + q) * (∑ z ∈ Heavy, (deg z - 1))
        ≤ (p - 1 + q) * (∑ s ∈ S, ∑ z ∈ C s, (deg z - 1)) := Nat.mul_le_mul_left _ h1
      _ = ∑ s ∈ S, (p - 1 + q) * (∑ z ∈ C s, (deg z - 1)) := Finset.mul_sum _ _ _
      _ ≤ ∑ s ∈ S, (p - 1) * (M - 1) * (R s).card := Finset.sum_le_sum hlocal
      _ = (p - 1) * (M - 1) * (∑ s ∈ S, (R s).card) := (Finset.mul_sum _ _ _).symm
      _ = (p - 1) * (M - 1) * (S.biUnion R).card := by rw [Finset.card_biUnion hRdisj]
      _ ≤ (p - 1) * (M - 1) * L := by
          refine Nat.mul_le_mul_left _ ?_
          have := Finset.card_le_univ (S.biUnion R)
          simpa using this
  have htot_le : ∑ z : Fin L, deg z ≤ (∑ z ∈ Heavy, (deg z - 1)) + L := by
    calc ∑ z : Fin L, deg z
        ≤ ∑ z : Fin L, ((if z ∈ Heavy then deg z - 1 else 0) + 1) := by
          apply Finset.sum_le_sum; intro z _
          split_ifs with hz
          · have := (Finset.mem_filter.mp hz).2; omega
          · have : ¬ (2 ≤ deg z) := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); omega
      _ = (∑ z : Fin L, if z ∈ Heavy then deg z - 1 else 0) + L := by rw [Finset.sum_add_distrib]; simp
      _ = (∑ z ∈ Heavy, (deg z - 1)) + L := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hstep : (p - 1 + q) * ((∑ z ∈ Heavy, (deg z - 1)) + L) ≤ ((p - 1) * (M - 1) + (p - 1 + q)) * L := by
    have hmul : (p - 1 + q) * ((∑ z ∈ Heavy, (deg z - 1)) + L) =
        (p - 1 + q) * (∑ z ∈ Heavy, (deg z - 1)) + (p - 1 + q) * L := by ring
    rw [hmul]; nlinarith
  have hid : (p - 1) * (M - 1) + (p - 1 + q) = (p - 1) * M + q := by
    have hM_eq : M - 1 + 1 = M := by omega
    calc (p - 1) * (M - 1) + (p - 1 + q) = (p - 1) * (M - 1 + 1) + q := by ring
      _ = (p - 1) * M + q := by rw [hM_eq]
  rw [hid] at hstep
  exact le_trans (Nat.mul_le_mul_left _ htot_le) hstep

/-- **Zero-Remainder Cluster-Effective Subthreshold AsymDFLY Bound (`R_cluster_eff`):**
For `5 <= k`, even `d >= 2`, `d / 2 + 3 <= A.card <= k` (`2 * p - 1 <= q` and `p + q <= L`),
`(d + A.card + 1) * (e(A, O) + e(B, O)) <= ((A.card + B.card) * (d / 2 + 1) + (d + 2 * A.card)) * L`. -/
theorem asym_dfly_cross_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA_lo : d / 2 + 3 ≤ A.card) (hA_hi : A.card ≤ k) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    (d + A.card + 1) *
      (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
       ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      ((A.card + B.card) * (d / 2 + 1) + (d + 2 * A.card)) * (2 * k + 1 + d) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths A B hdisj (by omega) hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  have hside : ∀ (W : Finset V), W ⊆ S → 1 ≤ W.card →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (2 * d2 + A.card + 1) * ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card ≤
        ((d2 + 1) * W.card + (d2 + A.card)) * L := by
    intro W hWS hW1 hWpaths
    let degW : Fin L → ℕ := fun z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
    have hsum_eq : ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        ∑ z : Fin L, degW z := by
      have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
          (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := by
        intro u _
        symm
        refine Finset.card_bij (fun z _ => dbl z) ?_ ?_ ?_
        · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · intro a _ b _ h; exact hdbl_bij.1 h
        · intro x hx
          obtain ⟨z, rfl⟩ := hdbl_bij.2 x
          exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      rw [Finset.sum_congr rfl h1]
      simp only [degW, Finset.card_filter]
      exact Finset.sum_comm
    rw [hsum_eq]
    have hcl := weighted_cluster_eff_le (L := L) (p := d2 + 2) (q := d2 + A.card) (M := W.card)
      (by omega) (by omega) (by dsimp only [L]; omega) hW1 degW
      (fun z => Finset.card_filter_le _ _)
      (by
        intro z1 hz1 z2 hz2 r hr_lo hr_hi hzeq
        have h1_ge : 2 ≤ (W.filter (fun u => G.Adj u (f (dbl z1)))).card := hz1
        have h2_ge : 2 ≤ (W.filter (fun u => G.Adj u (f (dbl z2)))).card := hz2
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (fun u => G.Adj u (f (dbl z1)))).card)
        have huW : u ∈ W := (Finset.mem_filter.mp hu).1
        have hu_adj : G.Adj u (f (dbl z1)) := (Finset.mem_filter.mp hu).2
        have her_pos : 0 < ((W.filter (fun v => G.Adj v (f (dbl z2)))).erase u).card := by
          by_cases hmem : u ∈ W.filter (fun v => G.Adj v (f (dbl z2)))
          · rw [Finset.card_erase_of_mem hmem]; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
        have huv : v ≠ u := (Finset.mem_erase.mp hv).1
        have hv_f := Finset.mem_filter.mp (Finset.mem_erase.mp hv).2
        have hvW : v ∈ W := hv_f.1
        have hv_adj : G.Adj v (f (dbl z2)) := hv_f.2
        let j := r - g
        have h2r_lt : 2 * r < L := by dsimp only [L, g]; omega
        have hrm : r % L = r := Nat.mod_eq_of_lt (by omega)
        have hdbl_eq : dbl z2 = dbl z1 + ⟨2 * r, h2r_lt⟩ := by
          rw [hzeq]; simp only [hrm]; exact doubling_add_mk z1 r h2r_lt
        have hpath := hWpaths ⟨u, hWS huW⟩ ⟨v, hWS hvW⟩ huW hvW (fun h => huv (congrArg Subtype.val h).symm)
          (2 * j) (by dsimp only [j, g]; omega) (by dsimp only [j, g]; omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega)
          (by dsimp only [L, j, g]; omega) hfinj hcyc hdisjO hpath hdbl_eq hu_adj hv_adj))
      (by
        intro z
        let F1 := W.filter (fun u => G.Adj u (f (dbl z)))
        let F2 := W.filter (fun u => G.Adj u (f (dbl (z + ⟨d2 + 2 - 1, by omega⟩))))
        have hdisjF : Disjoint F1 F2 := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have huW : u ∈ W := (Finset.mem_filter.mp hu1).1
          have hadj1 : G.Adj u (f (dbl z)) := (Finset.mem_filter.mp hu1).2
          have hadj2 : G.Adj u (f (dbl (z + ⟨d2 + 2 - 1, by omega⟩))) := (Finset.mem_filter.mp hu2).2
          have h2g_lt : 2 * g < L := by dsimp only [L, g]; omega
          have hdbl_g : dbl (z + ⟨d2 + 2 - 1, by omega⟩) = dbl z + ⟨d + 2, by dsimp only [L]; omega⟩ := by
            have h1 : (⟨d2 + 2 - 1, by omega⟩ : Fin L) = ⟨g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
            rw [h1]
            dsimp only [dbl]
            rw [doubling_add_mk z g h2g_lt]
            congr 1; apply Fin.ext; exact h2g
          rw [hdbl_g] at hadj2
          exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisjO u (hWS huW)) hadj1 hadj2
        have hu_sub : F1 ∪ F2 ⊆ W := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hc := Finset.card_le_card hu_sub
        rw [Finset.card_union_of_disjoint hdisjF] at hc
        exact hc)
    have h1 : d2 + 2 - 1 + (d2 + A.card) = 2 * d2 + A.card + 1 := by omega
    have h2 : (d2 + 2 - 1) * W.card + (d2 + A.card) = (d2 + 1) * W.card + (d2 + A.card) := by
      rw [show d2 + 2 - 1 = d2 + 1 by omega]
    rw [h1, h2] at hcl
    exact hcl
  have hA := hside A Finset.subset_union_left (by omega) (fun u v hu hv hne l hl1 hl2 hlev =>
    hpaths.1 u v hu hv hne l hl1 hl2 hlev)
  have hB := hside B Finset.subset_union_right (by omega) (fun u v hu hv hne l hl1 hl2 hlev =>
    hpaths.2.1 u v hu hv hne l hl1 hl2 hlev)
  have hd2_eq : d / 2 = d2 := by omega
  rw [hd2_eq]
  change (d + A.card + 1) * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card +
      ∑ v ∈ B, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card) ≤
    ((A.card + B.card) * (d2 + 1) + (d + 2 * A.card)) * L
  have h2d : d = 2 * d2 := by omega
  rw [h2d]
  nlinarith


-- =============================================================================
-- Sharp Tiny-Order AsymDFLY Cross-Edge Bounds (`11 <= n <= 53`)
-- =============================================================================

/-- Exact integer `R_cluster_eff(L, p, q)` effective heavy-vertex cap. -/
def RClusterEff (L p q : ℕ) : ℕ :=
  if q < p then L
  else if L / 2 ≤ q ∧ 3 * (p - 1) < L then min (p - 1) L
  else if q < 2 * p - 1 then min L ((p * L) / (q + 1))
  else
    let pm := p - 1
    let t0 := L / (pm + q)
    let r := L % (pm + q)
    max (min pm L) (t0 * pm + (r - q))

private lemma fin_mk_mod_eq {L : ℕ} [NeZero L] (a : ℕ) (ha : a < L) :
    (⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨a, ha⟩ :=
  Fin.ext (Nat.mod_eq_of_lt ha)

/-- Excess heavy-degree bound: `∑_{z ∈ Heavy} (deg z - 1) ≤ RClusterEff L p q * (M - 1)`. -/
private lemma excess_le_RClusterEff {L p q M : ℕ} [NeZero L]
    (hp : 2 ≤ p) (hpL : p ≤ L) (hqL : q ≤ (L - 1) / 2) (hM1 : 1 ≤ M)
    (deg : Fin L → ℕ) (hM : ∀ z, deg z ≤ M)
    (hforb : ∀ z1, 2 ≤ deg z1 → ∀ z2, 2 ≤ deg z2 → ∀ r, p ≤ r → r ≤ q →
      z2 ≠ z1 + ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    (hdisj_end : ∀ z, deg z + deg (z + ⟨p - 1, by omega⟩) ≤ M) :
    ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ deg z), (deg z - 1) ≤
      RClusterEff L p q * (M - 1) := by
  let Heavy : Finset (Fin L) := Finset.univ.filter (fun z => 2 ≤ deg z)
  change ∑ z ∈ Heavy, (deg z - 1) ≤ RClusterEff L p q * (M - 1)
  have htriv : ∑ z ∈ Heavy, (deg z - 1) ≤ Heavy.card * (M - 1) := by
    calc ∑ z ∈ Heavy, (deg z - 1) ≤ ∑ _z ∈ Heavy, (M - 1) :=
          Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
      _ = Heavy.card * (M - 1) := by simp
  have hHleL : Heavy.card ≤ L := by have := Finset.card_le_univ Heavy; simpa using this
  dsimp only [RClusterEff]
  split_ifs with hqp hqhalf hq2p
  · exact le_trans htriv (Nat.mul_le_mul_right _ hHleL)
  · have hmin_eq : min (p - 1) L = p - 1 := min_eq_left (by omega)
    rw [hmin_eq]
    by_cases hHemp : Heavy = ∅
    · rw [hHemp]; simp
    · have hHne : Heavy.Nonempty := Finset.nonempty_iff_ne_empty.mpr hHemp
      have hdist_small : ∀ z1 ∈ Heavy, ∀ z2 ∈ Heavy, (z2 - z1).val < p ∨ L - p < (z2 - z1).val := by
        intro z1 hz1 z2 hz2
        by_contra hmid; push Not at hmid
        have hlt := (z2 - z1).isLt
        by_cases hle : (z2 - z1).val ≤ L / 2
        · have heq : z2 = z1 + ⟨(z2 - z1).val % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            rw [fin_mk_mod_eq _ hlt]; exact (add_sub_cancel z1 z2).symm
          exact hforb z1 (Finset.mem_filter.mp hz1).2 z2 (Finset.mem_filter.mp hz2).2
            (z2 - z1).val hmid.1 (by omega) heq
        · have hrev : (z1 - z2).val = L - (z2 - z1).val := by
            have h1 : (z2 - z1) + (z1 - z2) = 0 := by abel
            have h2 := congrArg Fin.val h1; rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
            have := (z1 - z2).isLt
            by_cases hlt' : (z2 - z1).val + (z1 - z2).val < L
            · rw [Nat.mod_eq_of_lt hlt'] at h2; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
          have heq : z1 = z2 + ⟨(z1 - z2).val % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            rw [fin_mk_mod_eq _ (z1 - z2).isLt]; exact (add_sub_cancel z2 z1).symm
          exact hforb z2 (Finset.mem_filter.mp hz2).2 z1 (Finset.mem_filter.mp hz1).2
            (z1 - z2).val (by omega) (by omega) heq
      obtain ⟨z0, hz0⟩ := hHne
      let Pred := (Finset.range p).filter (fun j => z0 - ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy)
      have h0P : 0 ∈ Pred := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        have : z0 - (⟨0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = z0 := by apply Fin.ext; simp
        rwa [this]⟩
      let j0 := Pred.max' ⟨0, h0P⟩
      have hj0_mem : j0 ∈ Pred := Finset.max'_mem Pred ⟨0, h0P⟩
      have hj0_lt : j0 < p := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
      let s := z0 - ⟨j0 % L, Nat.mod_lt _ (NeZero.pos L)⟩
      have hsH : s ∈ Heavy := (Finset.mem_filter.mp hj0_mem).2
      have hsub : Heavy ⊆ (Finset.range p).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
        intro z hz
        rcases hdist_small s hsH z hz with hlo | hhi
        · refine Finset.mem_image.mpr ⟨(z - s).val, Finset.mem_range.mpr hlo, ?_⟩
          rw [fin_mk_mod_eq _ (z - s).isLt]; exact add_sub_cancel s z
        · exfalso
          have hrev : (s - z).val = L - (z - s).val := by
            have h1 : (z - s) + (s - z) = 0 := by abel
            have h2 := congrArg Fin.val h1; rw [Fin.val_add] at h2; simp only [Fin.val_zero] at h2
            have := (z - s).isLt; have := (s - z).isLt
            by_cases hlt' : (z - s).val + (s - z).val < L
            · rw [Nat.mod_eq_of_lt hlt'] at h2; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
          let i := (s - z).val
          have hi_pos : 1 ≤ i := by have := (z - s).isLt; omega
          have hi_lt : i < p := by omega
          have hji_ltL : j0 + i < L := by omega
          have hz_eq : z = z0 - ⟨(j0 + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            have hsz : s - ⟨i, by omega⟩ = z := by
              have : s - z = ⟨i, by omega⟩ := Fin.ext rfl
              exact sub_eq_of_eq_add' (eq_add_of_sub_eq this)
            rw [← hsz]; dsimp only [s]
            rw [fin_mk_mod_eq j0 (by omega), fin_mk_mod_eq (j0 + i) hji_ltL, sub_sub]
            congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt hji_ltL
          by_cases hji : j0 + i < p
          · have hle := Finset.le_max' Pred (j0 + i) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, hz_eq ▸ hz⟩)
            omega
          · have hz0z : (z0 - z).val = j0 + i := by
              have : z0 - z = ⟨(j0 + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by rw [hz_eq]; abel
              rw [this]; exact Nat.mod_eq_of_lt hji_ltL
            rcases hdist_small z hz z0 hz0 with h1 | h2 <;> omega
      by_cases hle : Heavy.card ≤ p - 1
      · exact le_trans htriv (Nat.mul_le_mul_right _ hle)
      · have hcard_img : ((Finset.range p).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)).card ≤ p :=
          le_trans Finset.card_image_le (by simp)
        have hHp : Heavy.card = p := by have := Finset.card_le_card hsub; omega
        have heq_set : Heavy = (Finset.range p).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        let z1 : Fin L := s + ⟨p - 1, by omega⟩
        have hz1H : z1 ∈ Heavy := by
          rw [heq_set]; refine Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [fin_mk_mod_eq (p - 1) (by omega)]
        have hs_ne_z1 : s ≠ z1 := fun h => by
          have h0 : (⟨p - 1, by omega⟩ : Fin L) = 0 := (add_left_cancel (by simpa [z1] using h : s + 0 = s + ⟨p - 1, by omega⟩)).symm
          have := congrArg Fin.val h0; simp at this; omega
        let Pair : Finset (Fin L) := {s, z1}
        have hPsub : Pair ⊆ Heavy := fun z hz => by
          simp only [Pair, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have hsumP : ∑ z ∈ Pair, (deg z - 1) ≤ M - 1 := by
          rw [Finset.sum_pair hs_ne_z1]
          have := hdisj_end s; have := (Finset.mem_filter.mp hsH).2; have := (Finset.mem_filter.mp hz1H).2
          dsimp only [z1] at *; omega
        have hrest_c : (Heavy \ Pair).card = p - 2 := by
          have := Finset.card_sdiff_add_card_eq_card hPsub; rw [Finset.card_pair hs_ne_z1] at this; omega
        have hsumR : ∑ z ∈ Heavy \ Pair, (deg z - 1) ≤ (p - 2) * (M - 1) := by
          calc ∑ z ∈ Heavy \ Pair, (deg z - 1) ≤ ∑ _z ∈ Heavy \ Pair, (M - 1) :=
                Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
            _ = (p - 2) * (M - 1) := by simp [hrest_c]
        have hsp := (Finset.sum_sdiff hPsub (f := fun z => deg z - 1)).symm
        have hadd : (p - 2) * (M - 1) + (M - 1) = (p - 1) * (M - 1) := by
          have : p - 2 + 1 = p - 1 := by omega
          calc (p - 2) * (M - 1) + (M - 1) = (p - 2 + 1) * (M - 1) := by ring
            _ = (p - 1) * (M - 1) := by rw [this]
        omega
  · have hca := card_avoid_interval_le (L := L) (p := p) (q := q) (by omega) (by omega) (by omega) Heavy
      (fun x hx y hy r hr1 hr2 => by
        have h := hforb x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2 r hr1 hr2
        rwa [fin_mk_mod_eq r (by omega)] at h)
    have hHle : Heavy.card ≤ (p * L) / (q + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    exact le_trans htriv (Nat.mul_le_mul_right _ (le_min hHleL hHle))
  · have hq_ge : 2 * p - 1 ≤ q := by omega
    have hL_ge : p + q ≤ L := by omega
    let S : Finset (Fin L) := Heavy.filter (fun s => ∀ j : ℕ, 1 ≤ j → j < p → s - ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∉ Heavy)
    let Js : Fin L → Finset ℕ := fun s => (Finset.range p).filter (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy)
    have h0_in : ∀ s ∈ S, 0 ∈ Js s := fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      have hz : s + (⟨0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = s := by apply Fin.ext; simp
      rw [hz]; exact (Finset.mem_filter.mp hs).1⟩
    let last : Fin L → ℕ := fun s => if h : (Js s).Nonempty then (Js s).max' h else 0
    have hlast_mem : ∀ s ∈ S, last s ∈ Js s := fun s hs => by
      dsimp only [last]; rw [dif_pos ⟨0, h0_in s hs⟩]; exact Finset.max'_mem _ _
    have hlast_le : ∀ s ∈ S, ∀ j ∈ Js s, j ≤ last s := fun s hs j hj => by
      dsimp only [last]; rw [dif_pos ⟨0, h0_in s hs⟩]; exact Finset.le_max' _ j hj
    have hlast_lt : ∀ s ∈ S, last s < p := fun s hs => Finset.mem_range.mp (Finset.mem_filter.mp (hlast_mem s hs)).1
    let C : Fin L → Finset (Fin L) := fun s => (Js s).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    let R : Fin L → Finset (Fin L) := fun s => (Finset.range (last s + q + 1)).image (fun j => s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    have hmk_add : ∀ (x : Fin L) (a b : ℕ) (ha : a < L) (hb : b < L) (hab : a + b < L),
        (x + ⟨a, ha⟩) + ⟨b, hb⟩ = x + ⟨a + b, hab⟩ := fun x a b ha hb hab => by
      apply Fin.ext; simp only [Fin.val_add]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hcover : Heavy ⊆ S.biUnion C := by
      intro z hz
      let Pred := (Finset.range p).filter (fun j => z - ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy)
      have h0P : 0 ∈ Pred := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        have : z - (⟨0 % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = z := by apply Fin.ext; simp
        rwa [this]⟩
      let j0 := Pred.max' ⟨0, h0P⟩
      have hj0_mem : j0 ∈ Pred := Finset.max'_mem Pred ⟨0, h0P⟩
      have hj0_lt : j0 < p := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
      let s := z - ⟨j0 % L, Nat.mod_lt _ (NeZero.pos L)⟩
      have hsH : s ∈ Heavy := (Finset.mem_filter.mp hj0_mem).2
      have hsS : s ∈ S := by
        refine Finset.mem_filter.mpr ⟨hsH, fun i hi1 hip hmem => ?_⟩
        have hsi : s - ⟨i % L, Nat.mod_lt _ (NeZero.pos L)⟩ = z - ⟨(j0 + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          dsimp only [s]
          rw [fin_mk_mod_eq j0 (by omega), fin_mk_mod_eq i (by omega), fin_mk_mod_eq (j0 + i) (by omega), sub_sub]
          congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by omega : j0 + i < L)
        rw [hsi] at hmem
        by_cases hlt : j0 + i < p
        · have hle := Finset.le_max' Pred (j0 + i) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩); omega
        · exact hforb _ (Finset.mem_filter.mp hmem).2 z (Finset.mem_filter.mp hz).2
            (j0 + i) (by omega) (by omega) (sub_add_cancel z _).symm
      refine Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_image.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0_lt, ?_⟩, sub_add_cancel z _⟩⟩
      rwa [sub_add_cancel]
    have hno_start_in_R : ∀ s ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ last s + q →
        s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∉ S := by
      intro s hs j hj1 hjhi hmemS
      have hlt := hlast_lt s hs
      have hsH : s ∈ Heavy := (Finset.mem_filter.mp hs).1
      have hmemH : s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy := (Finset.mem_filter.mp hmemS).1
      by_cases hjp : j < p
      · have hprev := (Finset.mem_filter.mp hmemS).2 j hj1 hjp; rw [add_sub_cancel_right] at hprev; exact hprev hsH
      · by_cases hjq : j ≤ q
        · exact hforb s (Finset.mem_filter.mp hsH).2 _ (Finset.mem_filter.mp hmemH).2 j (by omega) hjq rfl
        · let r := j - last s
          have hlastH : s + ⟨last s % L, Nat.mod_lt _ (NeZero.pos L)⟩ ∈ Heavy := (Finset.mem_filter.mp (hlast_mem s hs)).2
          have heq : s + ⟨j % L, Nat.mod_lt _ (NeZero.pos L)⟩ =
              (s + ⟨last s % L, Nat.mod_lt _ (NeZero.pos L)⟩) + ⟨r % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
            rw [fin_mk_mod_eq j (by omega), fin_mk_mod_eq (last s) (by omega), fin_mk_mod_eq r (by omega),
                hmk_add s (last s) r (by omega) (by omega) (by omega)]
            congr 1; apply Fin.ext; dsimp only [r]; omega
          exact hforb _ (Finset.mem_filter.mp hlastH).2 _ (Finset.mem_filter.mp hmemH).2 r (by omega) (by omega) heq
    have hRdisj : (S : Set (Fin L)).PairwiseDisjoint R := by
      intro s1 hs1 s2 hs2 hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [R, Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨j1, hj1, rfl⟩ := hx1; obtain ⟨j2, hj2, heq⟩ := hx2
      have hlt1 := hlast_lt s1 hs1; have hlt2 := hlast_lt s2 hs2
      rw [fin_mk_mod_eq j1 (by omega), fin_mk_mod_eq j2 (by omega)] at heq
      rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
      · have hs1_eq : s1 = s2 + ⟨(j2 - j1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          rw [fin_mk_mod_eq (j2 - j1) (by omega)]
          have h1 : s2 + ⟨j2, by omega⟩ = (s2 + ⟨j2 - j1, by omega⟩) + ⟨j1, by omega⟩ := by
            rw [hmk_add s2 (j2 - j1) j1 (by omega) (by omega) (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
          exact add_right_cancel (heq.symm.trans h1)
        exact hno_start_in_R s2 hs2 (j2 - j1) (by omega) (by omega) (hs1_eq ▸ hs1)
      · exact hne (add_right_cancel heq).symm
      · have hs2_eq : s2 = s1 + ⟨(j1 - j2) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          rw [fin_mk_mod_eq (j1 - j2) (by omega)]
          have h1 : s1 + ⟨j1, by omega⟩ = (s1 + ⟨j1 - j2, by omega⟩) + ⟨j2, by omega⟩ := by
            rw [hmk_add s1 (j1 - j2) j2 (by omega) (by omega) (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
          exact add_right_cancel (heq.trans h1)
        exact hno_start_in_R s1 hs1 (j1 - j2) (by omega) (by omega) (hs2_eq ▸ hs2)
    have hRcard : ∀ s ∈ S, (R s).card = last s + q + 1 := fun s hs => by
      have hlt := hlast_lt s hs
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      have h2 := congrArg Fin.val (add_left_cancel hab); dsimp only at h2
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    have hCcard : ∀ s ∈ S, (C s).card = (Js s).card := fun s hs => by
      rw [Finset.card_image_of_injOn]
      intro a ha b hb hab
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have h1 := congrArg Fin.val (add_left_cancel hab); dsimp only at h1
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    let eff : Fin L → ℕ := fun s => min (C s).card (p - 1)
    have heff_sum : ∀ s ∈ S, ∑ z ∈ C s, (deg z - 1) ≤ eff s * (M - 1) := by
      intro s hs
      have hlt := hlast_lt s hs; have hCc := hCcard s hs
      have hC_le_p : (C s).card ≤ p := by rw [hCc]; exact le_trans (Finset.card_filter_le _ _) (by simp)
      by_cases hfull : (C s).card ≤ p - 1
      · rw [show eff s = (C s).card from min_eq_left hfull]
        calc ∑ z ∈ C s, (deg z - 1) ≤ ∑ _z ∈ C s, (M - 1) := Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
          _ = (C s).card * (M - 1) := by simp
      · rw [show eff s = p - 1 from min_eq_right (by omega)]
        have hCp : (C s).card = p := by omega
        have hJp : Js s = Finset.range p := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp; omega)
        have hlast_eq : last s = p - 1 := by
          have := hlast_le s hs (p - 1) (by rw [hJp]; exact Finset.mem_range.mpr (by omega)); omega
        let z0 : Fin L := s; let z1 : Fin L := s + ⟨p - 1, by omega⟩
        have hz0_in : z0 ∈ C s := Finset.mem_image.mpr ⟨0, by rw [hJp]; exact Finset.mem_range.mpr (by omega), by apply Fin.ext; simp [z0]⟩
        have hz1_in : z1 ∈ C s := Finset.mem_image.mpr ⟨p - 1, by rw [hJp]; exact Finset.mem_range.mpr (by omega), by rw [fin_mk_mod_eq (p - 1) (by omega)]⟩
        have hz_ne : z0 ≠ z1 := fun h => by
          have h0 : (⟨p - 1, by omega⟩ : Fin L) = 0 := (add_left_cancel (by simpa [z0, z1] using h : z0 + 0 = z0 + ⟨p - 1, by omega⟩)).symm
          have := congrArg Fin.val h0; simp at this; omega
        let Pair : Finset (Fin L) := {z0, z1}
        have hPsub : Pair ⊆ C s := fun z hz => by simp only [Pair, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have hsumP : ∑ z ∈ Pair, (deg z - 1) ≤ M - 1 := by
          rw [Finset.sum_pair hz_ne]
          have hd := hdisj_end s
          have hdeg0 : 2 ≤ deg z0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
          have hz1H : z1 ∈ Heavy := by
            have hmem := (Finset.mem_filter.mp (hlast_mem s hs)).2
            rw [hlast_eq, fin_mk_mod_eq (p - 1) (by omega)] at hmem; exact hmem
          have hdeg1 : 2 ≤ deg z1 := (Finset.mem_filter.mp hz1H).2
          dsimp only [z0, z1] at hdeg0 hdeg1 ⊢; omega
        have hRc : (C s \ Pair).card = p - 2 := by
          have := Finset.card_sdiff_add_card_eq_card hPsub; rw [Finset.card_pair hz_ne] at this; omega
        have hsumR : ∑ z ∈ C s \ Pair, (deg z - 1) ≤ (p - 2) * (M - 1) := by
          calc ∑ z ∈ C s \ Pair, (deg z - 1) ≤ ∑ _z ∈ C s \ Pair, (M - 1) := Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (hM z) 1)
            _ = (p - 2) * (M - 1) := by simp [hRc]
        have hsp := (Finset.sum_sdiff hPsub (f := fun z => deg z - 1)).symm
        have hadd : (p - 2) * (M - 1) + (M - 1) = (p - 1) * (M - 1) := by
          have : p - 2 + 1 = p - 1 := by omega
          calc (p - 2) * (M - 1) + (M - 1) = (p - 2 + 1) * (M - 1) := by ring
            _ = (p - 1) * (M - 1) := by rw [this]
        omega
    have heff_R : ∀ s ∈ S, eff s + q ≤ (R s).card := fun s hs => by
      have hRc := hRcard s hs; have hCc := hCcard s hs
      have hJ_le : (Js s).card ≤ last s + 1 := by
        simpa using Finset.card_le_card (show Js s ⊆ Finset.range (last s + 1) from fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlast_le s hs j hj)))
      dsimp only [eff]; omega
    have hE_le1 : ∑ s ∈ S, eff s ≤ S.card * (p - 1) := by
      calc ∑ s ∈ S, eff s ≤ ∑ _s ∈ S, (p - 1) := Finset.sum_le_sum (fun s _ => min_le_right _ _)
        _ = S.card * (p - 1) := by simp
    have hE_le2 : (∑ s ∈ S, eff s) + S.card * q ≤ L := by
      calc (∑ s ∈ S, eff s) + S.card * q = ∑ s ∈ S, (eff s + q) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ s ∈ S, (R s).card := Finset.sum_le_sum heff_R
        _ = (S.biUnion R).card := (Finset.card_biUnion hRdisj).symm
        _ ≤ L := by have := Finset.card_le_univ (S.biUnion R); simpa using this
    let pm := p - 1
    let t0 := L / (pm + q)
    let r := L % (pm + q)
    have hdiv_eq : t0 * (pm + q) + r = L := by
      have h := Nat.div_add_mod L (pm + q); dsimp only [t0, r]; linarith
    have hr_lt : r < pm + q := Nat.mod_lt L (by dsimp only [pm]; omega)
    have hE_bound : ∑ s ∈ S, eff s ≤ max (min pm L) (t0 * pm + (r - q)) := by
      by_cases hkt : S.card ≤ t0
      · have h1 : S.card * pm ≤ t0 * pm := Nat.mul_le_mul_right pm hkt
        have hE1' : ∑ s ∈ S, eff s ≤ S.card * pm := hE_le1
        exact le_trans (le_trans hE1' h1) (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
      · have hk1 : t0 + 1 ≤ S.card := by omega
        have hqmul : (t0 + 1) * q ≤ S.card * q := Nat.mul_le_mul_right q hk1
        have h2 : ∑ s ∈ S, eff s ≤ t0 * pm + (r - q) := by
          have hsub : (∑ s ∈ S, eff s) + (t0 + 1) * q ≤ t0 * (pm + q) + r := by linarith
          by_cases hrq : q ≤ r
          · have : t0 * (pm + q) + r = t0 * pm + (t0 + 1) * q + (r - q) := by
              have : r = q + (r - q) := by omega
              nlinarith
            omega
          · have hzero : r - q = 0 := by omega
            rw [hzero, add_zero]
            have : t0 * (pm + q) + r < t0 * pm + (t0 + 1) * q := by nlinarith
            omega
        exact le_trans h2 (le_max_right _ _)
    have hbiu : ∀ (U : Finset (Fin L)), ∑ z ∈ U.biUnion C, (deg z - 1) ≤ ∑ s ∈ U, ∑ z ∈ C s, (deg z - 1) := by
      intro U; induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have := Finset.sum_union_inter (s₁ := C a) (s₂ := U.biUnion C) (f := fun z => deg z - 1); omega
    calc ∑ z ∈ Heavy, (deg z - 1)
        ≤ ∑ z ∈ S.biUnion C, (deg z - 1) := Finset.sum_le_sum_of_subset hcover
      _ ≤ ∑ s ∈ S, ∑ z ∈ C s, (deg z - 1) := hbiu S
      _ ≤ ∑ s ∈ S, eff s * (M - 1) := Finset.sum_le_sum heff_sum
      _ = (∑ s ∈ S, eff s) * (M - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ max (min pm L) (t0 * pm + (r - q)) * (M - 1) := Nat.mul_le_mul_right _ hE_bound

/-- Full `asym_dfly_induce_paths` including `B`-side paths up to `min (2 * A.card) (2 * B.card - 2)`. -/
private lemma asym_dfly_induce_paths_full {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA3 : 3 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) :
    let S := A ∪ B
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ A → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ 2 * A.card - 2 → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ B → u ≠ v →
      ∀ l, 2 ≤ l → l ≤ min (2 * A.card) (2 * B.card - 2) → l % 2 = 0 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ A → v.val ∈ B →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) ∧
    (∀ u v : ↑S, u.val ∈ B → v.val ∈ A →
      ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) := by
  intro S
  let H : SimpleGraph (↑S) :=
    { Adj := fun x y => G.Adj x.val y.val ∧ ((x.val ∈ A ∧ y.val ∈ B) ∨ (x.val ∈ B ∧ y.val ∈ A))
      symm := ⟨fun _ _ ⟨hadj, hside⟩ => ⟨hadj.symm, hside.symm.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl _ hadj⟩ }
  let Xh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ A)
  let Yh : Finset (↑S) := (Finset.univ : Finset (↑S)).filter (fun x => x.val ∈ B)
  have hXh_card : Xh.card = A.card := Finset.card_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, Finset.mem_union_left B ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
  have hYh_card : Yh.card = B.card := Finset.card_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, Finset.mem_union_right A hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
  let Bip : GraphLib.Bipartition H :=
    { X := Xh, Y := Yh
      hdisj := Finset.disjoint_left.mpr (fun x hx hy => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      hcover := by ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Xh, Yh, Finset.mem_filter, true_and]; exact Finset.mem_union.mp x.2
      hedge := fun u v ⟨_, hside⟩ => by
        rcases hside with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩⟩ }
  have hdegX : ∀ x ∈ Bip.X, (Bip.Y.card + 1) / 2 + 1 ≤ H.degree x := fun x hx => by
    have hxA : x.val ∈ A := (Finset.mem_filter.mp hx).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.Y.card = B.card from hYh_card]
    refine le_trans (hdegA x.val hxA) (Finset.card_le_card_of_injOn (fun b => if hb : b ∈ B then ⟨b, Finset.mem_union_right A hb⟩ else x) ?_ ?_)
    · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter] at hb
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hb.1, ↓reduceDIte]; exact ⟨hb.2, Or.inl ⟨hxA, hb.1⟩⟩
    · intro b1 hb1 b2 hb2 heq; simp only [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
      simp only [hb1.1, hb2.1, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
  have hdegY : ∀ y ∈ Bip.Y, (Bip.X.card + 1) / 2 + 1 ≤ H.degree y := fun y hy => by
    have hyB : y.val ∈ B := (Finset.mem_filter.mp hy).2
    rw [← H.card_neighborFinset_eq_degree, show Bip.X.card = A.card from hXh_card]
    refine le_trans (hdegB y.val hyB) (Finset.card_le_card_of_injOn (fun a => if ha : a ∈ A then ⟨a, Finset.mem_union_left B ha⟩ else y) ?_ ?_)
    · intro a ha; simp only [Finset.mem_coe, Finset.mem_filter] at ha
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ha.1, ↓reduceDIte]; exact ⟨ha.2, Or.inr ⟨hyB, ha.1⟩⟩
    · intro a1 ha1 a2 ha2 heq; simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
      simp only [ha1.1, ha2.1, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
  have hdfly := GraphLib.asym_dfly_bipanconnected Bip (by rw [show Bip.X.card = A.card from hXh_card]; omega)
    (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; exact hAB) hdegX hdegY
  have hlift : ∀ {u v : ↑S} {l : ℕ}, GraphLib.HasPath H u v l → GraphLib.HasPath (G.induce (S : Set V)) u v l := by
    intro u v l ⟨p, hp, hlen⟩
    let hom : H →g G.induce (S : Set V) := ⟨id, fun h => h.1⟩
    exact ⟨p.map hom, SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_map]; exact hp.support_nodup.map (fun _ _ h => h)), by simp [hlen]⟩
  exact ⟨fun u v hu hv hne l hl1 hl2 hpar => hlift (hdfly.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1 (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar),
         fun u v hu hv hne l hl1 hl2 hpar => hlift (hdfly.2.2.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hne l hl1 (by rw [show Bip.X.card = A.card from hXh_card, show Bip.Y.card = B.card from hYh_card]; exact hl2) hpar),
         fun u v hu hv l hl1 hl2 hpar => hlift (hdfly.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1 (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar),
         fun u v hu hv l hl1 hl2 hpar => hlift (hdfly.2.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) l hl1 (by rw [show Bip.X.card = A.card from hXh_card]; exact hl2) hpar)⟩

/-- **Exact `R_cluster_eff` + `ncap` + per-vertex `cap` AsymDFLY Cross-Edge Bound:**
Matches `c1, c2, cb` of `dfly_cr_for_np` directly (returning a 3-way split on `eB = 0`, `eA = 0`, `both > 0`). -/
theorem asym_dfly_R_cluster_cap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA3 : 3 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (cap : ℕ) (hcap : ∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ cap) :
    let L := 2 * k + 1 + d
    let eA := ∑ u ∈ A, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
    let eB := ∑ v ∈ B, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card
    let p := d / 2 + 2
    let qA := min (d / 2 + A.card) ((L - 1) / 2)
    let qB := min (d / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
    let wA := RClusterEff L p qA
    let wB := RClusterEff L p qB
    let m_forb := min (A.card - 1) (k - 2)
    let ncap := L - 2 * m_forb
    let wA2 := min wA ncap
    let wB2 := min wB ncap
    (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap)) ∧
    (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap)) ∧
    (0 < eA → 0 < eB → eA + eB ≤
      min (wA2 * A.card + (ncap - wA2)) (A.card * cap) +
      min (wB2 * B.card + (ncap - wB2)) (B.card * cap)) := by
  intro L eA eB p qA qB wA wB m_forb ncap wA2 wB2
  have hLdef : L = 2 * k + 1 + d := rfl
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  rcases hd_ev with ⟨d2, hd_eq⟩
  have hd2_eq : d / 2 = d2 := by omega
  have hp_def : p = d2 + 2 := by dsimp only [p]; omega
  have hLodd : Odd L := ⟨k + d2, by omega⟩
  let g : ℕ := d2 + 1
  have h2g : 2 * g = d + 2 := by omega
  let S := A ∪ B
  have hpaths := asym_dfly_induce_paths_full A B hdisj hA3 hAB hdegA hdegB
  let dbl : Fin L → Fin L := fun z => z + z
  have hdbl_bij : Function.Bijective dbl := doubling_bijective hLodd
  let degW : Finset V → Fin L → ℕ := fun W z => (W.filter (fun u => G.Adj u (f (dbl z)))).card
  have hsum_dbl : ∀ W : Finset V, ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card = ∑ z : Fin L, degW W z := by
    intro W
    have h1 : ∀ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card =
        (Finset.univ.filter (fun z : Fin L => G.Adj u (f (dbl z)))).card := fun u _ => by
      symm; refine Finset.card_bij (fun z _ => dbl z)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => hdbl_bij.1 h)
        (fun x hx => by obtain ⟨z, rfl⟩ := hdbl_bij.2 x; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [Finset.sum_congr rfl h1]; simp only [degW, Finset.card_filter]; exact Finset.sum_comm
  have hcap_sum : ∀ W : Finset V, W ⊆ S → ∑ u ∈ W, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card ≤ W.card * cap := fun W hWS => by
    calc ∑ u ∈ W, _ ≤ ∑ _u ∈ W, cap := Finset.sum_le_sum (fun u hu => hcap u (hWS hu))
      _ = W.card * cap := by simp
  have hside_excess : ∀ (W : Finset V) (q : ℕ), W ⊆ S → 1 ≤ W.card → q ≤ (L - 1) / 2 →
      (∀ u v : ↑S, u.val ∈ W → v.val ∈ W → u ≠ v →
        ∀ j : ℕ, 1 ≤ j → g + j ≤ q → GraphLib.HasPath (G.induce (S : Set V)) u v (2 * j)) →
      ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW W z), (degW W z - 1) ≤
        RClusterEff L p q * (W.card - 1) := by
    intro W q hWS hW1 hqhalf hWp
    refine excess_le_RClusterEff (L := L) (p := p) (q := q) (M := W.card)
      (by omega) (by omega) hqhalf hW1 (degW W)
      (fun z => Finset.card_filter_le _ _) ?_ ?_
    · intro z1 hz1 z2 hz2 r hr1 hr2 hzeq
      dsimp only [degW] at hz1 hz2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (fun u => G.Adj u (f (dbl z1)))).card)
      have huW := (Finset.mem_filter.mp hu).1; have hu_adj := (Finset.mem_filter.mp hu).2
      have her_pos : 0 < ((W.filter (fun v => G.Adj v (f (dbl z2)))).erase u).card := by
        by_cases hm : u ∈ W.filter (fun v => G.Adj v (f (dbl z2)))
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp her_pos
      have huv := (Finset.mem_erase.mp hv).1; have hvW := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).1
      have hv_adj := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
      let j := r - g
      have h2r : 2 * r < L := by omega
      have hdbl_eq : dbl z2 = dbl z1 + ⟨2 * r, h2r⟩ := by
        rw [hzeq, fin_mk_mod_eq r (by omega)]; exact doubling_add_mk z1 r h2r
      have hpath := hWp ⟨u, hWS huW⟩ ⟨v, hWS hvW⟩ huW hvW (fun h => huv (congrArg Subtype.val h).symm) j
        (by dsimp only [j, g]; omega) (by dsimp only [j, g]; omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega)
        (by dsimp only [j, g]; omega) hfinj hcyc hdisjO hpath hdbl_eq hu_adj hv_adj)
    · intro z
      let F1 := W.filter (fun u => G.Adj u (f (dbl z)))
      let F2 := W.filter (fun u => G.Adj u (f (dbl (z + ⟨p - 1, by omega⟩))))
      have hdisjF : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have huW := (Finset.mem_filter.mp hu1).1
        have h1 := (Finset.mem_filter.mp hu1).2; have h2 := (Finset.mem_filter.mp hu2).2
        have hpg : (⟨p - 1, by omega⟩ : Fin L) = ⟨g, by dsimp only [g]; omega⟩ := Fin.ext (by dsimp only [g]; omega)
        rw [hpg] at h2
        have hdbl_g : dbl (z + ⟨g, by dsimp only [g]; omega⟩) = dbl z + ⟨d + 2, by omega⟩ := by
          dsimp only [dbl]; rw [doubling_add_mk z g (by dsimp only [g]; omega)]; congr 1; apply Fin.ext; exact h2g
        rw [hdbl_g] at h2
        exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisjO u (hWS huW)) h1 h2
      have hc := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset (fun u => G.Adj u (f (dbl z))) W)
        (Finset.filter_subset (fun u => G.Adj u (f (dbl (z + ⟨p - 1, by omega⟩)))) W))
      rwa [Finset.card_union_of_disjoint hdisjF] at hc
  have hExA : ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW A z), (degW A z - 1) ≤ wA * (A.card - 1) :=
    hside_excess A qA Finset.subset_union_left (by omega) (min_le_right _ _) (fun u v hu hv hne j hj1 hj2 =>
      hpaths.1 u v hu hv hne (2 * j) (by omega) (by dsimp only [qA, g] at hj2; omega) (by omega))
  have hExB : ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW B z), (degW B z - 1) ≤ wB * (B.card - 1) :=
    hside_excess B qB Finset.subset_union_right (by omega) (min_le_right _ _) (fun u v hu hv hne j hj1 hj2 =>
      hpaths.2.1 u v hu hv hne (2 * j) (by omega) (by dsimp only [qB, g] at hj2; split_ifs at hj2 <;> omega) (by omega))
  have hcomb : ∀ (W : Finset V) (w supBnd : ℕ), 1 ≤ W.card →
      ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W z)).card ≤ supBnd →
      ∑ z ∈ (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW W z), (degW W z - 1) ≤ w * (W.card - 1) →
      ∑ z : Fin L, degW W z ≤ min w supBnd * W.card + (supBnd - min w supBnd) := by
    intro W w supBnd hW1 hSup hEx
    let Supp := (Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W z)
    let Heavy := (Finset.univ : Finset (Fin L)).filter (fun z => 2 ≤ degW W z)
    have hsplit : ∑ z : Fin L, degW W z = Supp.card + ∑ z ∈ Heavy, (degW W z - 1) := by
      have h1 : ∀ z : Fin L, degW W z = (if z ∈ Supp then 1 else 0) + (if z ∈ Heavy then degW W z - 1 else 0) := fun z => by
        simp only [Supp, Heavy, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_add_distrib,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_ite_mem, Finset.univ_inter]
    have hEx2 : ∑ z ∈ Heavy, (degW W z - 1) ≤ supBnd * (W.card - 1) := by
      have hsub : Heavy ⊆ Supp := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hz).2; omega⟩
      calc ∑ z ∈ Heavy, (degW W z - 1) ≤ ∑ _z ∈ Heavy, (W.card - 1) :=
            Finset.sum_le_sum (fun z _ => Nat.sub_le_sub_right (Finset.card_filter_le _ _) 1)
        _ = Heavy.card * (W.card - 1) := by simp
        _ ≤ supBnd * (W.card - 1) := Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hsub) hSup)
    have hExMin : ∑ z ∈ Heavy, (degW W z - 1) ≤ min w supBnd * (W.card - 1) := by
      rcases le_total w supBnd with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have hmin_le : min w supBnd ≤ supBnd := min_le_right _ _
    have hid : supBnd + min w supBnd * (W.card - 1) = min w supBnd * W.card + (supBnd - min w supBnd) := by
      have hW_eq : W.card - 1 + 1 = W.card := by omega
      have h1 : min w supBnd * (W.card - 1) + min w supBnd = min w supBnd * W.card := by
        calc min w supBnd * (W.card - 1) + min w supBnd = min w supBnd * (W.card - 1 + 1) := by ring
          _ = min w supBnd * W.card := by rw [hW_eq]
      omega
    have hSupp_le : Supp.card ≤ supBnd := hSup
    omega
  have hsupp_opp : ∀ (W1 W2 : Finset V), W1 ⊆ S → W2 ⊆ S →
      (∀ u v : ↑S, u.val ∈ W1 → v.val ∈ W2 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (∀ u v : ↑S, u.val ∈ W2 → v.val ∈ W1 → ∀ l, 3 ≤ l → l ≤ 2 * A.card - 1 → l % 2 = 1 → GraphLib.HasPath (G.induce (S : Set V)) u v l) →
      (0 < ∑ v ∈ W2, (Finset.univ.filter (fun x : Fin L => G.Adj v (f x))).card) →
      ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W1 z)).card ≤ ncap := by
    intro W1 W2 hW1 hW2 hp12 hp21 hpos2
    rw [hsum_dbl W2] at hpos2
    obtain ⟨z0, _, hz0pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ z : Fin L, degW W2 z ≠ 0)
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz0pos)
    have hv0W := (Finset.mem_filter.mp hv0).1; have hv0_adj := (Finset.mem_filter.mp hv0).2
    let Forb : Finset (Fin L) :=
      ((Finset.Icc 1 m_forb).image (fun j => z0 + ⟨k - 1 - j, by omega⟩)) ∪
      ((Finset.Icc 1 m_forb).image (fun j => z0 - ⟨k - 1 - j, by omega⟩))
    have hFdisj : Disjoint ((Finset.Icc 1 m_forb).image (fun j => z0 + ⟨k - 1 - j, by omega⟩))
        ((Finset.Icc 1 m_forb).image (fun j => z0 - ⟨k - 1 - j, by omega⟩)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j2, hj2, h2e⟩ := Finset.mem_image.mp h2
      simp only [Finset.mem_Icc] at hj1 hj2
      have hsum0 : (⟨k - 1 - j1, by omega⟩ : Fin L) + ⟨k - 1 - j2, by omega⟩ = 0 := by
        have h' : z0 + ⟨k - 1 - j1, by omega⟩ + ⟨k - 1 - j2, by omega⟩ = z0 := by rw [← h2e, sub_add_cancel]
        exact add_left_cancel (a := z0) (by rw [← add_assoc, h', add_zero])
      have hv := congrArg Fin.val hsum0; rw [Fin.val_add] at hv; simp only [Fin.val_zero] at hv
      rw [Nat.mod_eq_of_lt (by dsimp only [m_forb] at *; omega)] at hv
      dsimp only [m_forb] at *; omega
    have hFcard : Forb.card = 2 * m_forb := by
      rw [Finset.card_union_of_disjoint hFdisj, Finset.card_image_of_injOn, Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have hv := congrArg Fin.val (sub_right_inj.mp hab); dsimp only at hv; dsimp only [m_forb] at *; omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have hv := congrArg Fin.val (add_left_cancel hab); dsimp only at hv; dsimp only [m_forb] at *; omega
    have hdisj_supp : Disjoint ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W1 z)) Forb := by
      rw [Finset.disjoint_left]; intro z hzS hzF
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hzS).2; omega : 0 < degW W1 z)
      have hu0W := (Finset.mem_filter.mp hu0).1; have hu0_adj := (Finset.mem_filter.mp hu0).2
      rcases Finset.mem_union.mp hzF with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1; simp only [Finset.mem_Icc] at hj
        let m := k - 1 - j
        have h2m : 2 * m < L := by dsimp only [m]; omega
        have hdbl_eq : dbl z0 = dbl (z0 + ⟨m, by omega⟩) + ⟨L - 2 * m, by omega⟩ := by
          have hd : dbl (z0 + ⟨m, by omega⟩) = dbl z0 + ⟨2 * m, h2m⟩ := doubling_add_mk z0 m h2m
          rw [hd, add_assoc]
          have h0 : (⟨2 * m, h2m⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show 2 * m + (L - 2 * m) = L by omega, Nat.mod_self]
          rw [h0, add_zero]
        have hpath := hp12 ⟨u0, hW1 hu0W⟩ ⟨v0, hW2 hv0W⟩ hu0W hv0W (2 * j + 1) (by omega) (by dsimp only [m_forb] at hj; omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by dsimp only [m, m_forb] at *; omega)
          (by dsimp only [m]; omega) hfinj hcyc hdisjO hpath hdbl_eq hu0_adj hv0_adj)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2; simp only [Finset.mem_Icc] at hj
        let m := k - 1 - j
        have h2m : 2 * m < L := by dsimp only [m]; omega
        have hdbl_eq : dbl (z0 - ⟨m, by omega⟩) = dbl z0 + ⟨L - 2 * m, by omega⟩ := by
          have hd : dbl ((z0 - ⟨m, by omega⟩) + ⟨m, by omega⟩) = dbl (z0 - ⟨m, by omega⟩) + ⟨2 * m, h2m⟩ :=
            doubling_add_mk (z0 - ⟨m, by omega⟩) m h2m
          rw [sub_add_cancel] at hd
          rw [hd, add_assoc]
          have h0 : (⟨2 * m, h2m⟩ : Fin L) + ⟨L - 2 * m, by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]; rw [show 2 * m + (L - 2 * m) = L by omega, Nat.mod_self]
          rw [h0, add_zero]
        have hpath := hp21 ⟨v0, hW2 hv0W⟩ ⟨u0, hW1 hu0W⟩ hv0W hu0W (2 * j + 1) (by omega) (by dsimp only [m_forb] at hj; omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by dsimp only [m, m_forb] at *; omega)
          (by dsimp only [m]; omega) hfinj hcyc hdisjO hpath hdbl_eq hv0_adj hu0_adj)
    have hle := Finset.card_le_univ (((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW W1 z)) ∪ Forb)
    rw [Finset.card_union_of_disjoint hdisj_supp, hFcard, Fintype.card_fin] at hle
    dsimp only [ncap]; omega
  have hRCE_le_L : ∀ q : ℕ, RClusterEff L p q ≤ L := fun q => by
    dsimp only [RClusterEff]; split_ifs with h1 h2 h3
    · exact le_refl L
    · exact min_le_right _ _
    · exact min_le_left _ _
    · apply max_le (min_le_right _ _)
      have hdiv : L / (p - 1 + q) * (p - 1 + q) + L % (p - 1 + q) = L := by have := Nat.div_add_mod L (p - 1 + q); linarith
      have hqge : 1 ≤ q := by omega
      have h1' : L / (p - 1 + q) * (p - 1) + L / (p - 1 + q) * q + L % (p - 1 + q) = L := by nlinarith
      have h2' : L % (p - 1 + q) - q ≤ L % (p - 1 + q) := Nat.sub_le _ _
      omega
  refine ⟨fun hB0 => ?_, fun hA0 => ?_, fun hApos hBpos => ?_⟩
  · rw [hB0, add_zero]
    refine le_min ?_ (hcap_sum A Finset.subset_union_left)
    have hSupL : ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW A z)).card ≤ L := by
      have := Finset.card_le_univ ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW A z)); simpa using this
    have hc := hcomb A wA L (by omega) hSupL hExA
    rw [min_eq_left (hRCE_le_L qA)] at hc
    dsimp only [eA]; rwa [hsum_dbl A]
  · rw [hA0, zero_add]
    refine le_min ?_ (hcap_sum B Finset.subset_union_right)
    have hSupL : ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW B z)).card ≤ L := by
      have := Finset.card_le_univ ((Finset.univ : Finset (Fin L)).filter (fun z => 1 ≤ degW B z)); simpa using this
    have hc := hcomb B wB L (by omega) hSupL hExB
    rw [min_eq_left (hRCE_le_L qB)] at hc
    dsimp only [eB]; rwa [hsum_dbl B]
  · have hSupA := hsupp_opp A B Finset.subset_union_left Finset.subset_union_right hpaths.2.2.1 hpaths.2.2.2 hBpos
    have hSupB := hsupp_opp B A Finset.subset_union_right Finset.subset_union_left hpaths.2.2.2 hpaths.2.2.1 hApos
    have hA_le : eA ≤ min (wA2 * A.card + (ncap - wA2)) (A.card * cap) :=
      le_min (by dsimp only [eA]; rw [hsum_dbl A]; exact hcomb A wA ncap (by omega) hSupA hExA) (hcap_sum A Finset.subset_union_left)
    have hB_le : eB ≤ min (wB2 * B.card + (ncap - wB2)) (B.card * cap) :=
      le_min (by dsimp only [eB]; rw [hsum_dbl B]; exact hcomb B wB ncap (by omega) hSupB hExB) (hcap_sum B Finset.subset_union_right)
    exact add_le_add hA_le hB_le

/-- Helper: build `cycleGraph (2*k + 1) ⊑ G` from a path of length `2*k - 3` in `S` plus 3 distinct vertices `f c1, f c2, f c3` on `O`. -/
private lemma cycle_of_path_and_3 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L k : ℕ} [NeZero L] (hk : 5 ≤ k)
    {f : Fin L → V} (hfinj : Function.Injective f)
    {S : Finset V} (hdisj : ∀ u ∈ S, ∀ i : Fin L, u ≠ f i)
    {u v : ↑S} (hp : GraphLib.HasPath (G.induce (S : Set V)) u v (2 * k - 3))
    {c1 c2 c3 : Fin L} (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hv1 : G.Adj v.val (f c1)) (ha12 : G.Adj (f c1) (f c2)) (ha23 : G.Adj (f c2) (f c3)) (h3u : G.Adj (f c3) u.val) :
    cycleGraph (2 * k + 1) ⊑ G := by
  let n := 2 * k + 1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hpath, hplen⟩ := hp
  have hsup_len : p.support.length = 2 * k - 2 := by rw [SimpleGraph.Walk.length_support, hplen]; omega
  let g : Fin n → V := fun i =>
    if h : i.val < 2 * k - 2 then (p.support[i.val]'(by omega)).val
    else if i.val = 2 * k - 2 then f c1
    else if i.val = 2 * k - 1 then f c2
    else f c3
  have hg_inj : Function.Injective g := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val < 2 * k - 2 <;> by_cases hb1 : b.val < 2 * k - 2
    · simp only [g, ha1, hb1, ↓reduceDIte] at hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hpath.support_nodup).mp (Subtype.ext hab))
    · simp only [g, ha1, hb1, ↓reduceDIte] at hab
      split_ifs at hab <;> exact absurd hab (hdisj _ (p.support[a.val]'(by omega)).2 _)
    · simp only [g, ha1, hb1, ↓reduceDIte] at hab
      split_ifs at hab <;> exact absurd hab.symm (hdisj _ (p.support[b.val]'(by omega)).2 _)
    · simp only [g, ha1, hb1, ↓reduceDIte] at hab
      split_ifs at hab with h1 h2 h3 h4 h5 h6
      · exact Fin.ext (by omega)
      · exact absurd (hfinj hab) h12
      · exact absurd (hfinj hab) h13
      · exact absurd (hfinj hab).symm h12
      · exact Fin.ext (by omega)
      · exact absurd (hfinj hab) h23
      · exact absurd (hfinj hab).symm h13
      · exact absurd (hfinj hab).symm h23
      · exact Fin.ext (by omega)
  have hg_adj : ∀ i : Fin n, G.Adj (g i) (g (i + 1)) := by
    intro i; have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := GraphLib.fin_val_add_one (by omega) i
    by_cases h1 : i.val < 2 * k - 3
    · have ha1 : i.val < 2 * k - 2 := by omega
      have hb1 : (i + 1).val < 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
      have hval2 : (i + 1).val = i.val + 1 := by rw [hsucc]; split_ifs <;> omega
      simp only [g, ha1, hb1, ↓reduceDIte]
      have hstep := (List.isChain_iff_getElem.mp p.isChain_adj_support) i.val (by omega)
      have heq2 : p.support[(i + 1).val]'(by omega) = p.support[i.val + 1]'(by omega) := by simp only [hval2]
      rw [heq2]; exact hstep
    · by_cases h2 : i.val = 2 * k - 3
      · have ha1 : i.val < 2 * k - 2 := by omega
        have hb1 : ¬ (i + 1).val < 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
        have hval2 : (i + 1).val = 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
        dsimp only [g]; rw [dif_pos ha1, dif_neg hb1, if_pos hval2]
        have hlast : p.support[i.val]'(by omega) = v := by
          have := SimpleGraph.Walk.getLast_support p; rw [List.getLast_eq_getElem] at this; convert this using 2; omega
        rw [hlast]; exact hv1
      · by_cases h3 : i.val = 2 * k - 2
        · have ha1 : ¬ i.val < 2 * k - 2 := by omega
          have hb1 : ¬ (i + 1).val < 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
          have hval2 : (i + 1).val = 2 * k - 1 := by rw [hsucc]; split_ifs <;> omega
          dsimp only [g]; rw [dif_neg ha1, if_pos h3, dif_neg hb1, if_neg (by omega), if_pos hval2]
          exact ha12
        · by_cases h4 : i.val = 2 * k - 1
          · have ha1 : ¬ i.val < 2 * k - 2 := by omega
            have hb1 : ¬ (i + 1).val < 2 * k - 2 := by rw [hsucc]; split_ifs <;> omega
            have hval2 : (i + 1).val = 2 * k := by rw [hsucc]; split_ifs <;> omega
            dsimp only [g]; rw [dif_neg ha1, if_neg (by omega), if_pos h4, dif_neg hb1, if_neg (by omega), if_neg (by omega)]
            exact ha23
          · have h5 : i.val = 2 * k := by omega
            have ha1 : ¬ i.val < 2 * k - 2 := by omega
            have hval2 : (i + 1).val = 0 := by rw [hsucc]; split_ifs <;> omega
            have hb1 : (i + 1).val < 2 * k - 2 := by omega
            dsimp only [g]; rw [dif_neg ha1, if_neg (by omega), if_neg (by omega), dif_pos hb1]
            have hhead : p.support[(i + 1).val]'(by omega) = u := by
              simp only [hval2]; have := SimpleGraph.Walk.head_support p; rw [List.head_eq_getElem_zero] at this; convert this using 2
            rw [hhead]; exact h3u
  exact GraphLib.cycleGraph_of_fin_adj (by omega) g hg_inj hg_adj

end OddShiftDFLY

namespace OddSharpOO

open SimpleGraph Finset

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma cycleGraph_of_fin_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcases : (a - b).val = 1 ∨ (b - a).val = 1 := SimpleGraph.cycleGraph_adj'.mp hab
  have hstep : ∀ x y : Fin L, (y - x).val = 1 → G.Adj (f x) (f y) := by
    intro x y hxy
    have hy : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext; rw [hxy]; simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
      exact eq_add_of_sub_eq' h1
    rw [hy]; exact hadj x
  rcases hcases with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private lemma cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V}
    (vs : List V) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hchain : vs.IsChain G.Adj)
    (hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega))) :
    cycleGraph vs.length ⊑ G := by
  have hne : NeZero vs.length := ⟨by omega⟩
  apply cycleGraph_of_fin_adj hlen (fun i : Fin vs.length => vs[i.val])
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  · intro i
    have hi := i.isLt
    by_cases hlt : i.val + 1 < vs.length
    · have hadd : (i + 1).val = i.val + 1 := by
        rw [fin_val_add_one (by omega), if_pos hlt]
      simp only [hadd]
      exact (List.isChain_iff_getElem.mp hchain) i.val hlt
    · have hadd : (i + 1).val = 0 := by
        rw [fin_val_add_one (by omega), if_neg hlt]
      have heq : i.val = vs.length - 1 := by omega
      simp only [hadd, heq]; exact hwrap

private lemma isChain_append {V : Type*} {R : V → V → Prop} :
    ∀ (l1 l2 : List V), l1.IsChain R → l2.IsChain R →
      (∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []), R (l1.getLast h1) (l2.head h2)) →
      (l1 ++ l2).IsChain R := by
  intro l1 l2 h1 h2 hlink
  rw [List.isChain_iff_getElem]; intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l1.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact (List.isChain_iff_getElem.mp h1) i hlt
  · by_cases hi1 : i < l1.length
    · have hne1 : l1 ≠ [] := by intro h; simp [h] at hi1
      have hne2 : l2 ≠ [] := by intro h; simp [h] at hi; omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
      have hlast : l1[i] = l1.getLast hne1 := by
        rw [List.getLast_eq_getElem hne1]; congr 1; omega
      have hhead : l2[i + 1 - l1.length] = l2.head hne2 := by
        rw [List.head_eq_getElem_zero hne2]; congr 1; omega
      rw [hlast, hhead]; exact hlink hne1 hne2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := (List.isChain_iff_getElem.mp h2) (i - l1.length) (by omega)
      convert hstep using 2; omega

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have h1 := hl (l.length - 1 - (i + 1)) (by omega)
  have h2 := h1.symm
  convert h2 using 2; omega

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℕ) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α)
    (I : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ P.biUnion I, f x ≤ ∑ p ∈ P, ∑ x ∈ I p, f x := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_nat _ _ _) (Nat.add_le_add_left ih _)

private lemma doubling_bijective {L : ℕ} [NeZero L] (hodd : Odd L) :
    Function.Bijective (fun x : Fin L => x + x) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  rcases hodd with ⟨m, hL⟩
  intro a b hab
  have hv := congrArg Fin.val hab
  rw [Fin.val_add, Fin.val_add] at hv
  have ha := a.isLt; have hb := b.isLt
  have hcase : ∀ x : ℕ, x < L → (x + x) % L = if x + x < L then x + x else x + x - L := by
    intro x hx; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hcase a.val ha, hcase b.val hb] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

/- ### Part 1: Universal 2-Cross-Edge Cycle & 4-Clique Bound (`4 * e(O1, O2) <= L1 * L2`) -/

private def fwdArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ) : List V :=
  (List.range len).map (fun s => f ⟨(a + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

private lemma fwdArc_len {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ) :
    (fwdArc f a len).length = len := by simp [fwdArc]

private lemma fwdArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V)
    (hf : Function.Injective f) (a len : ℕ) (hlen : len ≤ L) :
    (fwdArc f a len).Nodup := by
  rw [fwdArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have hv : (a + i) % L = (a + j) % L := congrArg Fin.val (hf heq)
  have hme : i ≡ j [MOD L] := Nat.ModEq.add_left_cancel' a hv
  have hmod : i % L = j % L := hme
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

private lemma fwdArc_chain {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L → V) (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) (a len : ℕ) :
    (fwdArc f a len).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]; intro i hi
  simp only [fwdArc, List.length_map, List.length_range] at hi
  simp only [fwdArc, List.getElem_map, List.getElem_range]
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_add_mod, Nat.add_assoc]
  rw [← hnext]; exact hcyc _

private lemma fwdArc_head {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ)
    (hne : fwdArc f a len ≠ []) :
    (fwdArc f a len).head hne = f ⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [List.head_eq_getElem_zero]; simp [fwdArc]

private lemma fwdArc_last {V : Type*} {L : ℕ} [NeZero L] (f : Fin L → V) (a len : ℕ)
    (hne : fwdArc f a len ≠ []) :
    (fwdArc f a len).getLast hne = f ⟨(a + (len - 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [List.getLast_eq_getElem]; simp [fwdArc]

/-- Two cross-edges `(a1, b1)` and `(a2, b2)` with `a1 ≠ a2`, `b1 ≠ b2` form a cycle of length
`s1 + s2 + 2` for ANY choice of `s1 ∈ {(a2 - a1).val, (a1 - a2).val}` and
`s2 ∈ {(b2 - b1).val, (b1 - b2).val}`. -/
private lemma two_cross_edge_cycle {V : Type*} {G : SimpleGraph V}
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 3 ≤ L1) (hL2 : 3 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    {a1 a2 : Fin L1} {b1 b2 : Fin L2}
    (ha : a1 ≠ a2) (hb : b1 ≠ b2)
    (he1 : G.Adj (f1 a1) (f2 b1)) (he2 : G.Adj (f1 a2) (f2 b2))
    {s1 s2 : ℕ} (hs1 : s1 = (a2 - a1).val ∨ s1 = (a1 - a2).val)
    (hs2 : s2 = (b2 - b1).val ∨ s2 = (b1 - b2).val) :
    cycleGraph (s1 + s2 + 2) ⊑ G := by
  have h1_pos : 0 < (a2 - a1).val ∧ 0 < (a1 - a2).val := by
    constructor
    · by_contra h0; exact ha (sub_eq_zero.mp (Fin.ext (by change (a2 - a1).val = 0; omega))).symm
    · by_contra h0; exact ha (sub_eq_zero.mp (Fin.ext (by change (a1 - a2).val = 0; omega)))
  have h2_pos : 0 < (b2 - b1).val ∧ 0 < (b1 - b2).val := by
    constructor
    · by_contra h0; exact hb (sub_eq_zero.mp (Fin.ext (by change (b2 - b1).val = 0; omega))).symm
    · by_contra h0; exact hb (sub_eq_zero.mp (Fin.ext (by change (b1 - b2).val = 0; omega)))
  have hA1 : ∃ A1 : List V, A1.length = s1 + 1 ∧ A1.Nodup ∧ A1.IsChain G.Adj ∧
      (∀ hne : A1 ≠ [], A1.head hne = f1 a1 ∧ A1.getLast hne = f1 a2) ∧
      (∀ w ∈ A1, ∃ i : Fin L1, w = f1 i) := by
    rcases hs1 with rfl | rfl
    · refine ⟨fwdArc f1 a1.val ((a2 - a1).val + 1), fwdArc_len _ _ _,
        fwdArc_nodup f1 hf1 _ _ (by have := (a2 - a1).isLt; omega),
        fwdArc_chain (by omega) f1 hcyc1 _ _, ?_, ?_⟩
      · intro hne; rw [fwdArc_head _ _ _ hne, fwdArc_last _ _ _ hne]
        refine ⟨congrArg f1 (Fin.ext (Nat.mod_eq_of_lt a1.isLt)), congrArg f1 (Fin.ext ?_)⟩
        have hadd := Fin.val_add a1 (a2 - a1)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [fwdArc, List.mem_map] at hw; obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
    · refine ⟨(fwdArc f1 a2.val ((a1 - a2).val + 1)).reverse, by simp [fwdArc_len],
        List.nodup_reverse.mpr (fwdArc_nodup f1 hf1 _ _ (by have := (a1 - a2).isLt; omega)),
        isChain_reverse_symm (fwdArc_chain (by omega) f1 hcyc1 _ _), ?_, ?_⟩
      · intro hne
        have hne' : fwdArc f1 a2.val ((a1 - a2).val + 1) ≠ [] := by intro h; simp [h] at hne
        rw [List.head_reverse, List.getLast_reverse, fwdArc_last _ _ _ hne', fwdArc_head _ _ _ hne']
        refine ⟨congrArg f1 (Fin.ext ?_), congrArg f1 (Fin.ext (Nat.mod_eq_of_lt a2.isLt))⟩
        have hadd := Fin.val_add a2 (a1 - a2)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [List.mem_reverse, fwdArc, List.mem_map] at hw
        obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
  have hA2 : ∃ A2 : List V, A2.length = s2 + 1 ∧ A2.Nodup ∧ A2.IsChain G.Adj ∧
      (∀ hne : A2 ≠ [], A2.head hne = f2 b2 ∧ A2.getLast hne = f2 b1) ∧
      (∀ w ∈ A2, ∃ j : Fin L2, w = f2 j) := by
    rcases hs2 with rfl | rfl
    · refine ⟨(fwdArc f2 b1.val ((b2 - b1).val + 1)).reverse, by simp [fwdArc_len],
        List.nodup_reverse.mpr (fwdArc_nodup f2 hf2 _ _ (by have := (b2 - b1).isLt; omega)),
        isChain_reverse_symm (fwdArc_chain (by omega) f2 hcyc2 _ _), ?_, ?_⟩
      · intro hne
        have hne' : fwdArc f2 b1.val ((b2 - b1).val + 1) ≠ [] := by intro h; simp [h] at hne
        rw [List.head_reverse, List.getLast_reverse, fwdArc_last _ _ _ hne', fwdArc_head _ _ _ hne']
        refine ⟨congrArg f2 (Fin.ext ?_), congrArg f2 (Fin.ext (Nat.mod_eq_of_lt b1.isLt))⟩
        have hadd := Fin.val_add b1 (b2 - b1)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [List.mem_reverse, fwdArc, List.mem_map] at hw
        obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
    · refine ⟨fwdArc f2 b2.val ((b1 - b2).val + 1), fwdArc_len _ _ _,
        fwdArc_nodup f2 hf2 _ _ (by have := (b1 - b2).isLt; omega),
        fwdArc_chain (by omega) f2 hcyc2 _ _, ?_, ?_⟩
      · intro hne; rw [fwdArc_head _ _ _ hne, fwdArc_last _ _ _ hne]
        refine ⟨congrArg f2 (Fin.ext (Nat.mod_eq_of_lt b2.isLt)), congrArg f2 (Fin.ext ?_)⟩
        have hadd := Fin.val_add b2 (b1 - b2)
        rw [add_sub_cancel] at hadd; simp only [Nat.add_sub_cancel]; exact hadd.symm
      · intro w hw; simp only [fwdArc, List.mem_map] at hw; obtain ⟨s, _, rfl⟩ := hw; exact ⟨_, rfl⟩
  obtain ⟨A1, hA1_len, hA1_nd, hA1_ch, hA1_end, hA1_mem⟩ := hA1
  obtain ⟨A2, hA2_len, hA2_nd, hA2_ch, hA2_end, hA2_mem⟩ := hA2
  have hne1 : A1 ≠ [] := by intro h; simp [h] at hA1_len
  have hne2 : A2 ≠ [] := by intro h; simp [h] at hA2_len
  let vs := A1 ++ A2
  have hlen : vs.length = s1 + s2 + 2 := by simp [vs, hA1_len, hA2_len]; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨hA1_nd, hA2_nd, ?_⟩
    intro x hx y hy heq; subst heq
    obtain ⟨i, rfl⟩ := hA1_mem x hx; obtain ⟨j, h2⟩ := hA2_mem _ hy
    exact hdisj i j h2
  have hch : vs.IsChain G.Adj := by
    apply isChain_append A1 A2 hA1_ch hA2_ch
    intro h1 h2; rw [(hA1_end h1).2, (hA2_end h2).1]; exact he2
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 _
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne]
    simp only [vs, List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
    rw [(hA2_end hne2).2, (hA1_end hne1).1]; exact he1.symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rwa [hlen] at hcyc

/-- Universal 4-clique O-O bound: for all odd `13 <= L1 <= L2 <= 2 * L1 - 7` in a `C_{L1 - 2}`-free
graph `G`, `4 * e(O1, O2) <= L1 * L2`. -/
theorem four_clique_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (hL1_lo : 13 ≤ L1) (hL12 : L1 ≤ L2) (hL2_hi : L2 ≤ 2 * L1 - 7)
    (hodd1 : Odd L1) (hodd2 : Odd L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    4 * (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤
      L1 * L2 := by
  have hDelta_ev : (L2 - L1) % 2 = 0 := by
    rcases hodd1 with ⟨m1, rfl⟩; rcases hodd2 with ⟨m2, rfl⟩; omega
  let e : ℕ := (L2 - L1) / 2 + 2
  have he_lo : 2 ≤ e := by dsimp only [e]; omega
  have he_hi : e + 4 ≤ L1 - 1 := by dsimp only [e]; omega
  let E : Finset (Fin L1 × Fin L2) := Finset.univ.filter (fun p => G.Adj (f1 p.1) (f2 p.2))
  let v0 : Fin L1 × Fin L2 := (0, 0)
  let v1 : Fin L1 × Fin L2 := (⟨2, by omega⟩, ⟨L1 - 6, by omega⟩)
  let v2 : Fin L1 × Fin L2 := (⟨L1 - 4 - e, by omega⟩, ⟨L2 - e, by omega⟩)
  let v3 : Fin L1 × Fin L2 := (⟨L1 - 2 - e, by omega⟩, ⟨L1 - 6 - e, by omega⟩)
  let shift : (Fin L1 × Fin L2) → (Fin L1 × Fin L2) → (Fin L1 × Fin L2) :=
    fun v p => (p.1 + v.1, p.2 + v.2)
  have hshift_inj : ∀ v, Function.Injective (shift v) := by
    intro v p q h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))
  -- Helper: if (da, db) has nonzero coords and one of the 4 arc sums equals L1 - 4, then shift v1, v2 disjoint on E.
  have hconf : ∀ (a1 a2 : Fin L1) (b1 b2 : Fin L2),
      a1 ≠ a2 → b1 ≠ b2 →
      ((a2 - a1).val + (b2 - b1).val = L1 - 4 ∨
       (a2 - a1).val + (b1 - b2).val = L1 - 4 ∨
       (a1 - a2).val + (b2 - b1).val = L1 - 4 ∨
       (a1 - a2).val + (b1 - b2).val = L1 - 4) →
      ¬ (G.Adj (f1 a1) (f2 b1) ∧ G.Adj (f1 a2) (f2 b2)) := by
    intro a1 a2 b1 b2 ha hb hsum ⟨he1, he2⟩
    rcases hsum with h | h | h | h
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inl rfl) (Or.inl rfl)
      rw [show (a2 - a1).val + (b2 - b1).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inl rfl) (Or.inr rfl)
      rw [show (a2 - a1).val + (b1 - b2).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inr rfl) (Or.inl rfl)
      rw [show (a1 - a2).val + (b2 - b1).val + 2 = L1 - 2 by omega] at hc; exact hno hc
    · have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb he1 he2 (Or.inr rfl) (Or.inr rfl)
      rw [show (a1 - a2).val + (b1 - b2).val + 2 = L1 - 2 by omega] at hc; exact hno hc
  have hfin_sub_val : ∀ {L : ℕ} [NeZero L] (x y : Fin L),
      (x - y).val = if y.val ≤ x.val then x.val - y.val else L + x.val - y.val := by
    intro L _ x y
    rw [Fin.val_sub]; have hx := x.isLt; have hy := y.isLt
    split_ifs with h
    · rw [show L - y.val + x.val = L + (x.val - y.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [show L - y.val + x.val = L + x.val - y.val by omega, Nat.mod_eq_of_lt (by omega)]
  have hdisj_pair : ∀ (u w : Fin L1 × Fin L2),
      u.1 ≠ w.1 → u.2 ≠ w.2 →
      ((w.1 - u.1).val + (w.2 - u.2).val = L1 - 4 ∨
       (w.1 - u.1).val + (u.2 - w.2).val = L1 - 4 ∨
       (u.1 - w.1).val + (w.2 - u.2).val = L1 - 4 ∨
       (u.1 - w.1).val + (u.2 - w.2).val = L1 - 4) →
      Disjoint (E.image (shift u)) (E.image (shift w)) := by
    intro u w h1 h2 hsum
    rw [Finset.disjoint_left]
    intro z hzu hzw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hzu
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hzw
    have hpE := (Finset.mem_filter.mp hp).2
    have hqE := (Finset.mem_filter.mp hq).2
    have h1_eq : p.1 - q.1 = w.1 - u.1 := by
      have := congrArg Prod.fst hqp; dsimp only [shift] at this
      calc p.1 - q.1 = (p.1 + u.1) - (q.1 + u.1) := by abel
        _ = (q.1 + w.1) - (q.1 + u.1) := by rw [← this]
        _ = w.1 - u.1 := by abel
    have h2_eq : p.2 - q.2 = w.2 - u.2 := by
      have := congrArg Prod.snd hqp; dsimp only [shift] at this
      calc p.2 - q.2 = (p.2 + u.2) - (q.2 + u.2) := by abel
        _ = (q.2 + w.2) - (q.2 + u.2) := by rw [← this]
        _ = w.2 - u.2 := by abel
    have h1'_eq : q.1 - p.1 = u.1 - w.1 := by rw [← neg_sub p.1 q.1, h1_eq, neg_sub]
    have h2'_eq : q.2 - p.2 = u.2 - w.2 := by rw [← neg_sub p.2 q.2, h2_eq, neg_sub]
    have hne1 : q.1 ≠ p.1 := fun h => h1 (sub_eq_zero.mp (by rw [← h1'_eq, h, sub_self]))
    have hne2 : q.2 ≠ p.2 := fun h => h2 (sub_eq_zero.mp (by rw [← h2'_eq, h, sub_self]))
    rw [← h1_eq, ← h2_eq, ← h1'_eq, ← h2'_eq] at hsum
    exact hconf q.1 p.1 q.2 p.2 hne1 hne2 hsum ⟨hqE, hpE⟩
  -- Check all 6 pairs among {v0, v1, v2, v3}!
  have hd01 : Disjoint (E.image (shift v0)) (E.image (shift v1)) := by
    apply hdisj_pair v0 v1
    · intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    · intro h; have := congrArg Fin.val h; simp [v0, v1] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v1]; omega
  have hd02 : Disjoint (E.image (shift v0)) (E.image (shift v2)) := by
    apply hdisj_pair v0 v2
    · intro h; have := congrArg Fin.val h; simp [v0, v2, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v0, v2, e] at this; omega
    · right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v2, e]; split_ifs <;> omega
  have hd03 : Disjoint (E.image (shift v0)) (E.image (shift v3)) := by
    apply hdisj_pair v0 v3
    · intro h; have := congrArg Fin.val h; simp [v0, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v0, v3, e] at this; omega
    · right; right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v0, v3, e]; split_ifs <;> omega
  have hd12 : Disjoint (E.image (shift v1)) (E.image (shift v2)) := by
    apply hdisj_pair v1 v2
    · intro h; have := congrArg Fin.val h; simp [v1, v2, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v1, v2, e] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v1, v2, e]; split_ifs <;> omega
  have hd13 : Disjoint (E.image (shift v1)) (E.image (shift v3)) := by
    apply hdisj_pair v1 v3
    · intro h; have := congrArg Fin.val h; simp [v1, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v1, v3, e] at this; omega
    · right; left; rw [hfin_sub_val, hfin_sub_val]; simp [v1, v3, e]; split_ifs <;> omega
  have hd23 : Disjoint (E.image (shift v2)) (E.image (shift v3)) := by
    apply hdisj_pair v2 v3
    · intro h; have := congrArg Fin.val h; simp [v2, v3, e] at this; omega
    · intro h; have := congrArg Fin.val h; simp [v2, v3, e] at this; omega
    · left; rw [hfin_sub_val, hfin_sub_val]; simp [v2, v3, e]; split_ifs <;> omega
  have hu := Finset.card_le_univ
    (((E.image (shift v0)) ∪ (E.image (shift v1))) ∪ ((E.image (shift v2)) ∪ (E.image (shift v3))))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hd02, hd03⟩, Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩⟩),
      Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd23,
      Finset.card_image_of_injective _ (hshift_inj v0),
      Finset.card_image_of_injective _ (hshift_inj v1),
      Finset.card_image_of_injective _ (hshift_inj v2),
      Finset.card_image_of_injective _ (hshift_inj v3),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hu
  change 4 * E.card ≤ L1 * L2
  omega

end OddSharpOO



namespace OddProof2BSubB41

open SimpleGraph Finset

private lemma copy_univ_iff_local {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    SimpleGraph.cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ SimpleGraph.cycleGraph L ⊑ G := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => ⟨c x, Set.mem_univ _⟩, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

private def fin_emb_cast {V : Type*} {L L' : ℕ} (h : L = L') (f : Fin L ↪ V) : Fin L' ↪ V :=
  ⟨fun i => f ⟨i.val, h ▸ i.isLt⟩, fun a b heq => Fin.ext (by have h1 := congrArg Fin.val (f.injective heq); exact h1)⟩

private def a0Val (L d : ℕ) : ℕ := min ((L - 1) / 2) ((4 * L) / (d + 6))

private def crABConv (k d a b : ℕ) (isGt : Bool) : ℕ :=
  let L := 2 * k + 1 + d
  let cap := a0Val L d
  if k + 1 ≤ a then 2 * b * (d + 4) + L
  else
    let p := d / 2 + 2
    let qA := min (d / 2 + a) ((L - 1) / 2)
    let qB := min (d / 2 + a + (if isGt then 1 else 0)) ((L - 1) / 2)
    let wA := OddShiftDFLY.RClusterEff L p qA
    let wB := OddShiftDFLY.RClusterEff L p qB
    let m_forb := min (a - 1) (k - 2)
    let ncap := L - 2 * m_forb
    let wA2 := min wA ncap
    let wB2 := min wB ncap
    let c1 := min (wA * a + (L - wA)) (a * cap)
    let c2 := if cap ≤ wB then b * cap else wB * b + (L - wB)
    let c3a := min (wA2 * a + (ncap - wA2)) (a * cap)
    let c3b := if cap ≤ wB2 then b * cap else wB2 * b + (ncap - wB2)
    2 * max c1 (max c2 (c3a + c3b))

private def rLinSlope (L d : ℕ) : ℕ :=
  let a0 := a0Val L d
  if 8 * a0 ≤ 3 * L + 14 then 8 * a0 else 3 * L + 14

private def rLinOff (L d : ℕ) : ℕ :=
  let a0 := a0Val L d
  if 8 * a0 ≤ 3 * L + 14 then 0 else L

private def evalSubBPt (k d1 d2 a b V : ℕ) (isGt : Bool) : Bool :=
  let L1 := 2 * k + 1 + d1
  let L2 := 2 * k + 1 + d2
  let R := V - a - b
  let eC := 4 * ((2 * k + 4) * (L1 + L2) + 12)
  let cr12 := 6 * L1 * L2
  let eS_lhs : ℤ := 3 * ((((a + b : ℕ) : ℤ) ^ 2) + 4 * (a : ℤ) * (b : ℤ) + 8 * (k : ℤ) * (R : ℤ) + 12 * (V : ℤ) - 8 * (k : ℤ))
  let crAB := 12 * (crABConv k d1 a b isGt + crABConv k d2 a b isGt)
  let crR := 3 * ((rLinSlope L1 d1 + rLinSlope L2 d2) * R + rLinOff L1 d1 + rLinOff L2 d2)
  let rhs : ℤ := 4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ))
  decide ((eC : ℤ) + (cr12 : ℤ) + eS_lhs + (crAB : ℤ) + (crR : ℤ) < rhs)

private def checkSubBTuple (k d1 d2 a : ℕ) : Bool :=
  let L1 := 2 * k + 1 + d1
  let L2 := 2 * k + 1 + d2
  let Vmax := 8 * k + 1 - L1 - L2
  let bhi := min (3 * k + 1) (Vmax - a)
  let okEq := evalSubBPt k d1 d2 a a (max (2 * k) (2 * a)) false && evalSubBPt k d1 d2 a a Vmax false
  if bhi < a + 1 then okEq
  else
    let okGt :=
      evalSubBPt k d1 d2 a (a + 1) (max (2 * k) (2 * a + 1)) true &&
      evalSubBPt k d1 d2 a (a + 1) Vmax true &&
      evalSubBPt k d1 d2 a bhi (max (2 * k) (a + bhi)) true &&
      evalSubBPt k d1 d2 a bhi Vmax true &&
      (if a + 1 ≤ 2 * k - a ∧ 2 * k - a ≤ bhi then evalSubBPt k d1 d2 a (2 * k - a) (2 * k) true else true)
    okEq && okGt

private def checkSubBK (k : ℕ) : Bool :=
  let aLo := (4 * k + 5) / 5
  (List.range 6).all fun i1 =>
    let d1 := 2 * (i1 + 1)
    (List.range (6 - i1)).all fun j =>
      let d2 := d1 + 2 * j
      let Vmax := 8 * k + 1 - (2 * k + 1 + d1) - (2 * k + 1 + d2)
      let aHi := min (3 * k + 1) (Vmax / 2)
      if aHi < aLo then true
      else (List.range (aHi - aLo + 1)).all fun ai =>
        checkSubBTuple k d1 d2 (aLo + ai)

private lemma checkSubBK_20 : checkSubBK 20 = true := by decide
private lemma checkSubBK_21 : checkSubBK 21 = true := by decide
private lemma checkSubBK_22 : checkSubBK 22 = true := by decide
private lemma checkSubBK_23 : checkSubBK 23 = true := by decide
private lemma checkSubBK_24 : checkSubBK 24 = true := by decide
private lemma checkSubBK_25 : checkSubBK 25 = true := by decide
private lemma checkSubBK_26 : checkSubBK 26 = true := by decide
private lemma checkSubBK_27 : checkSubBK 27 = true := by decide
private lemma checkSubBK_28 : checkSubBK 28 = true := by decide
private lemma checkSubBK_29 : checkSubBK 29 = true := by decide
private lemma checkSubBK_30 : checkSubBK 30 = true := by decide
private lemma checkSubBK_31 : checkSubBK 31 = true := by decide

private lemma checkSubBTuple_of_all {k d1 d2 a : ℕ}
    (hk1 : 20 ≤ k) (hk2 : k ≤ 31)
    (hd1 : 2 ≤ d1) (hd12 : d1 ≤ d2) (hd2 : d2 ≤ 12) (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0)
    (ha_lo : 4 * k + 1 ≤ 5 * a) (ha_hi : 2 * a ≤ 8 * k + 1 - (2 * k + 1 + d1) - (2 * k + 1 + d2))
    (ha_3k : a ≤ 3 * k + 1) :
    checkSubBTuple k d1 d2 a = true := by
  have hk_ok : checkSubBK k = true := by
    have : k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkSubBK_20
    · exact checkSubBK_21
    · exact checkSubBK_22
    · exact checkSubBK_23
    · exact checkSubBK_24
    · exact checkSubBK_25
    · exact checkSubBK_26
    · exact checkSubBK_27
    · exact checkSubBK_28
    · exact checkSubBK_29
    · exact checkSubBK_30
    · exact checkSubBK_31
  unfold checkSubBK at hk_ok
  have h2 := List.all_eq_true.mp hk_ok (d1 / 2 - 1) (List.mem_range.mpr (by omega))
  dsimp only at h2
  have h3 := List.all_eq_true.mp h2 ((d2 - d1) / 2) (List.mem_range.mpr (by omega))
  rw [show 2 * (d1 / 2 - 1 + 1) = d1 by omega, show d1 + 2 * ((d2 - d1) / 2) = d2 by omega] at h3
  have haLo : (4 * k + 5) / 5 ≤ a := by omega
  have hnot_lt : ¬ (min (3 * k + 1) ((8 * k + 1 - (2 * k + 1 + d1) - (2 * k + 1 + d2)) / 2) < (4 * k + 5) / 5) := by omega
  rw [if_neg hnot_lt] at h3
  have h4 := List.all_eq_true.mp h3 (a - (4 * k + 5) / 5) (List.mem_range.mpr (by omega))
  rwa [show (4 * k + 5) / 5 + (a - (4 * k + 5) / 5) = a by omega] at h4

private lemma convex_quad_max_lt {A B C1 C2 M1 M2 x0 x1 x : ℤ} (hA : 0 ≤ A) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : A * x0 * x0 + B * x0 + max C1 (M1 * x0 + C2) < 0)
    (h1 : A * x1 * x1 + B * x1 + max C1 (M1 * x1 + C2) < 0) :
    A * x * x + B * x + max C1 (M1 * x + C2) < 0 := by
  have hquad : ∀ B' C' : ℤ, A * x0 * x0 + B' * x0 + C' < 0 → A * x1 * x1 + B' * x1 + C' < 0 →
      A * x * x + B' * x + C' < 0 := by
    intro B' C' hq0 hq1
    by_cases heq : x0 = x1
    · have : x = x0 := by omega
      subst this; exact hq0
    · have hpos : 0 < x1 - x0 := by omega
      have hnn : 0 ≤ A * (x1 - x0) * (x1 - x) * (x - x0) :=
        mul_nonneg (mul_nonneg (mul_nonneg hA (by omega)) (by omega)) (by omega)
      have hcomb : (x1 - x0) * (A * x * x + B' * x + C') =
          (x1 - x) * (A * x0 * x0 + B' * x0 + C') + (x - x0) * (A * x1 * x1 + B' * x1 + C') -
          A * (x1 - x0) * (x1 - x) * (x - x0) := by ring
      have hneg1 : (x1 - x) * (A * x0 * x0 + B' * x0 + C') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (le_of_lt hq0)
      have hstrict : (x1 - x) * (A * x0 * x0 + B' * x0 + C') + (x - x0) * (A * x1 * x1 + B' * x1 + C') < 0 := by
        by_cases hx : x = x0
        · subst hx; simp only [sub_self, zero_mul, add_zero]; exact mul_neg_of_pos_of_neg hpos hq0
        · exact add_lt_of_le_of_neg hneg1 (mul_neg_of_pos_of_neg (by omega) hq1)
      have hprod_neg : (x1 - x0) * (A * x * x + B' * x + C') < 0 := by linarith only [hcomb, hstrict, hnn]
      exact neg_of_mul_neg_right hprod_neg (le_of_lt hpos)
  rw [add_max, max_lt_iff] at h0 h1 ⊢
  refine ⟨hquad B C1 h0.1 h1.1, ?_⟩
  have := hquad (B + M1) C2 (by linarith only [h0.2]) (by linarith only [h1.2])
  linarith only [this]

private lemma linear_lt_subB {B C x0 x1 x : ℤ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : B * x0 + C < 0) (h1 : B * x1 + C < 0) : B * x + C < 0 := by
  by_cases heq : x0 = x1
  · have : x = x0 := by omega
    subst this; exact h0
  · have hpos : 0 < x1 - x0 := by omega
    have hcomb : (x1 - x0) * (B * x + C) = (x1 - x) * (B * x0 + C) + (x - x0) * (B * x1 + C) := by ring
    nlinarith

/-- Convex combination of `A*x^2 + B*x + C + sum_i max(K1_i, M2_i*x + K2_i, M3_i*x + K3_i) < 0` on `[x0, x1]`. -/
private lemma convex_2max3_lt {A B C K11 M12 K12 M13 K13 K21 M22 K22 M23 K23 x0 x1 x : ℤ}
    (hA : 0 ≤ A) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : A * x0 * x0 + B * x0 + C + max K11 (max (M12 * x0 + K12) (M13 * x0 + K13)) +
          max K21 (max (M22 * x0 + K22) (M23 * x0 + K23)) < 0)
    (h1 : A * x1 * x1 + B * x1 + C + max K11 (max (M12 * x1 + K12) (M13 * x1 + K13)) +
          max K21 (max (M22 * x1 + K22) (M23 * x1 + K23)) < 0) :
    A * x * x + B * x + C + max K11 (max (M12 * x + K12) (M13 * x + K13)) +
      max K21 (max (M22 * x + K22) (M23 * x + K23)) < 0 := by
  have hq : ∀ P1 Q1 P2 Q2 : ℤ,
      A * x0 * x0 + B * x0 + C + (P1 * x0 + Q1) + (P2 * x0 + Q2) < 0 →
      A * x1 * x1 + B * x1 + C + (P1 * x1 + Q1) + (P2 * x1 + Q2) < 0 →
      A * x * x + B * x + C + (P1 * x + Q1) + (P2 * x + Q2) < 0 := by
    intro P1 Q1 P2 Q2 hq0 hq1
    have h := convex_quad_max_lt (A := A) (B := B + P1 + P2) (C1 := C + Q1 + Q2) (C2 := C + Q1 + Q2) (M1 := 0) (M2 := 0)
      hA hx0 hx1 (by simp only [zero_mul, zero_add, max_self]; linarith only [hq0])
      (by simp only [zero_mul, zero_add, max_self]; linarith only [hq1])
    simp only [zero_mul, zero_add, max_self] at h; linarith only [h]
  rcases max_choice K11 (max (M12 * x + K12) (M13 * x + K13)) with hm1 | hm1
  · rw [hm1]
    rcases max_choice K21 (max (M22 * x + K22) (M23 * x + K23)) with hm2 | hm2
    · rw [hm2]
      have := hq 0 K11 0 K21
        (by linarith only [h0, le_max_left K11 (max (M12 * x0 + K12) (M13 * x0 + K13)), le_max_left K21 (max (M22 * x0 + K22) (M23 * x0 + K23))])
        (by linarith only [h1, le_max_left K11 (max (M12 * x1 + K12) (M13 * x1 + K13)), le_max_left K21 (max (M22 * x1 + K22) (M23 * x1 + K23))])
      linarith only [this]
    · rw [hm2]; rcases max_choice (M22 * x + K22) (M23 * x + K23) with hm2' | hm2'
      · rw [hm2']
        have := hq 0 K11 M22 K22
          (by linarith only [h0, le_max_left K11 (max (M12 * x0 + K12) (M13 * x0 + K13)), le_trans (le_max_left (M22 * x0 + K22) (M23 * x0 + K23)) (le_max_right K21 _)])
          (by linarith only [h1, le_max_left K11 (max (M12 * x1 + K12) (M13 * x1 + K13)), le_trans (le_max_left (M22 * x1 + K22) (M23 * x1 + K23)) (le_max_right K21 _)])
        linarith only [this]
      · rw [hm2']
        have := hq 0 K11 M23 K23
          (by linarith only [h0, le_max_left K11 (max (M12 * x0 + K12) (M13 * x0 + K13)), le_trans (le_max_right (M22 * x0 + K22) (M23 * x0 + K23)) (le_max_right K21 _)])
          (by linarith only [h1, le_max_left K11 (max (M12 * x1 + K12) (M13 * x1 + K13)), le_trans (le_max_right (M22 * x1 + K22) (M23 * x1 + K23)) (le_max_right K21 _)])
        linarith only [this]
  · rw [hm1]; rcases max_choice (M12 * x + K12) (M13 * x + K13) with hm1' | hm1'
    · rw [hm1']; rcases max_choice K21 (max (M22 * x + K22) (M23 * x + K23)) with hm2 | hm2
      · rw [hm2]
        have := hq M12 K12 0 K21
          (by linarith only [h0, le_trans (le_max_left (M12 * x0 + K12) (M13 * x0 + K13)) (le_max_right K11 _), le_max_left K21 (max (M22 * x0 + K22) (M23 * x0 + K23))])
          (by linarith only [h1, le_trans (le_max_left (M12 * x1 + K12) (M13 * x1 + K13)) (le_max_right K11 _), le_max_left K21 (max (M22 * x1 + K22) (M23 * x1 + K23))])
        linarith only [this]
      · rw [hm2]; rcases max_choice (M22 * x + K22) (M23 * x + K23) with hm2' | hm2'
        · rw [hm2']
          have := hq M12 K12 M22 K22
            (by linarith only [h0, le_trans (le_max_left (M12 * x0 + K12) (M13 * x0 + K13)) (le_max_right K11 _), le_trans (le_max_left (M22 * x0 + K22) (M23 * x0 + K23)) (le_max_right K21 _)])
            (by linarith only [h1, le_trans (le_max_left (M12 * x1 + K12) (M13 * x1 + K13)) (le_max_right K11 _), le_trans (le_max_left (M22 * x1 + K22) (M23 * x1 + K23)) (le_max_right K21 _)])
          linarith only [this]
        · rw [hm2']
          have := hq M12 K12 M23 K23
            (by linarith only [h0, le_trans (le_max_left (M12 * x0 + K12) (M13 * x0 + K13)) (le_max_right K11 _), le_trans (le_max_right (M22 * x0 + K22) (M23 * x0 + K23)) (le_max_right K21 _)])
            (by linarith only [h1, le_trans (le_max_left (M12 * x1 + K12) (M13 * x1 + K13)) (le_max_right K11 _), le_trans (le_max_right (M22 * x1 + K22) (M23 * x1 + K23)) (le_max_right K21 _)])
          linarith only [this]
    · rw [hm1']; rcases max_choice K21 (max (M22 * x + K22) (M23 * x + K23)) with hm2 | hm2
      · rw [hm2]
        have := hq M13 K13 0 K21
          (by linarith only [h0, le_trans (le_max_right (M12 * x0 + K12) (M13 * x0 + K13)) (le_max_right K11 _), le_max_left K21 (max (M22 * x0 + K22) (M23 * x0 + K23))])
          (by linarith only [h1, le_trans (le_max_right (M12 * x1 + K12) (M13 * x1 + K13)) (le_max_right K11 _), le_max_left K21 (max (M22 * x1 + K22) (M23 * x1 + K23))])
        linarith only [this]
      · rw [hm2]; rcases max_choice (M22 * x + K22) (M23 * x + K23) with hm2' | hm2'
        · rw [hm2']
          have := hq M13 K13 M22 K22
            (by linarith only [h0, le_trans (le_max_right (M12 * x0 + K12) (M13 * x0 + K13)) (le_max_right K11 _), le_trans (le_max_left (M22 * x0 + K22) (M23 * x0 + K23)) (le_max_right K21 _)])
            (by linarith only [h1, le_trans (le_max_right (M12 * x1 + K12) (M13 * x1 + K13)) (le_max_right K11 _), le_trans (le_max_left (M22 * x1 + K22) (M23 * x1 + K23)) (le_max_right K21 _)])
          linarith only [this]
        · rw [hm2']
          have := hq M13 K13 M23 K23
            (by linarith only [h0, le_trans (le_max_right (M12 * x0 + K12) (M13 * x0 + K13)) (le_max_right K11 _), le_trans (le_max_right (M22 * x0 + K22) (M23 * x0 + K23)) (le_max_right K21 _)])
            (by linarith only [h1, le_trans (le_max_right (M12 * x1 + K12) (M13 * x1 + K13)) (le_max_right K11 _), le_trans (le_max_right (M22 * x1 + K22) (M23 * x1 + K23)) (le_max_right K21 _)])
          linarith only [this]

private lemma crAB_le_crABConv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : Even d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (A B : Finset V) (hdisj : Disjoint A B)
    (hdisjO : ∀ u ∈ A ∪ B, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hA3 : 3 ≤ A.card) (hAB : A.card ≤ B.card)
    (hdegA : ∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card)
    (hdegB : ∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card)
    (hcap : ∀ u ∈ A ∪ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ a0Val (2 * k + 1 + d) d) :
    2 * (∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card +
         ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card) ≤
      crABConv k d A.card B.card (decide (A.card < B.card)) := by
  unfold crABConv; dsimp only
  by_cases hhi : k + 1 ≤ A.card
  · rw [if_pos hhi]
    exact OddShiftDFLY.asym_dfly_cross_hi_a_any hk hd_lo hd_ev hno hfinj hcyc A B hdisj hdisjO hhi hAB hdegA hdegB
  · rw [if_neg hhi]
    have hrc := OddShiftDFLY.asym_dfly_R_cluster_cap hk hd_lo hd_ev hno hfinj hcyc A B hdisj hdisjO hA3 hAB hdegA hdegB (a0Val (2 * k + 1 + d) d) hcap
    dsimp only at hrc
    have hlt_eq : (if decide (A.card < B.card) = true then 1 else 0) = (if A.card < B.card then 1 else 0) := by
      by_cases h : A.card < B.card <;> simp [h]
    rw [hlt_eq]
    set eA := ∑ u ∈ A, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card
    set eB := ∑ v ∈ B, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj v (f x))).card
    have hle_b : ∀ (w b cap L' : ℕ), min (w * b + (L' - w)) (b * cap) ≤ if cap ≤ w then b * cap else w * b + (L' - w) := by
      intro w b cap L'; split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
    by_cases hB0 : eB = 0
    · exact Nat.mul_le_mul_left 2 (le_trans (hrc.1 hB0) (le_max_left _ _))
    · by_cases hA0 : eA = 0
      · exact Nat.mul_le_mul_left 2 (le_trans (hrc.2.1 hA0) (le_trans (hle_b _ _ _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
      · exact Nat.mul_le_mul_left 2 (le_trans (hrc.2.2 (by omega) (by omega)) (le_trans (Nat.add_le_add_left (hle_b _ _ _ _) _) (le_trans (le_max_right _ _) (le_max_right _ _))))

set_option maxHeartbeats 800000 in
lemma solve_2B_subB : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro n m hn hn63 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1_lo hL12 hL2_hi ho1 ho2 hd hf1 hf2 hm1 hm2
  dsimp only
  intro S A B hS_def hS_ge hAS hBS hdisjAB hA5 hAB hB_hi hdegA hdegB heS_bd
  classical
  rcases hodd with ⟨k, rfl⟩
  have hk_lo : 20 ≤ k := by omega
  have hk_hi : k ≤ 31 := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv] at hS_ge hA5 hB_hi heS_bd ⊢
  obtain ⟨d1, hd1_def⟩ : ∃ d : ℕ, d = L1 - (2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨d2, hd2_def⟩ : ∃ d : ℕ, d = L2 - (2 * k + 1) := ⟨_, rfl⟩
  have hd1_lo : 2 ≤ d1 := by omega
  have hd12 : d1 ≤ d2 := by omega
  have hd2_hi : d2 ≤ 12 := by omega
  have hd1e : d1 % 2 = 0 := by rcases ho1 with ⟨j, hj⟩; omega
  have hd2e : d2 % 2 = 0 := by rcases ho2 with ⟨j, hj⟩; omega
  have hd1_ev : Even d1 := ⟨d1 / 2, by omega⟩
  have hd2_ev : Even d2 := ⟨d2 / 2, by omega⟩
  have hL1_eq : L1 = 2 * k + 1 + d1 := by omega
  have hL2_eq : L2 = 2 * k + 1 + d2 := by omega
  let C1 : Finset (Fin m) := Finset.univ.image f1
  let C2 : Finset (Fin m) := Finset.univ.image f2
  have hdisj12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1; obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hv2; exact hd i j hji.symm
  have hdisj1S : Disjoint C1 S := by
    rw [Finset.disjoint_left]; intro v hv1 hvS; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1; rw [hS_def] at hvS; exact (Finset.mem_filter.mp hvS).2.1 ⟨i, rfl⟩
  have hdisj2S : Disjoint C2 S := by
    rw [Finset.disjoint_left]; intro v hv2 hvS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv2; rw [hS_def] at hvS; exact (Finset.mem_filter.mp hvS).2.2 ⟨j, rfl⟩
  have hcov : C1 ∪ C2 ∪ S = Finset.univ := by
    ext v; rw [hS_def]; simp only [C1, C2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, iff_true]
    rcases Classical.em (∃ i, f1 i = v) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases Classical.em (∃ j, f2 j = v) with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hC1c : C1.card = L1 := by rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hC2c : C2.card = L2 := by rw [Finset.card_image_of_injective _ f2.injective, Finset.card_univ, Fintype.card_fin]
  have hL12_le_m : L1 + L2 ≤ m := by
    have := Finset.card_le_univ (C1 ∪ C2); rw [Finset.card_union_of_disjoint hdisj12, hC1c, hC2c, Fintype.card_fin] at this; exact this
  have hSc : S.card = m - (L1 + L2) := by
    have h12_S : Disjoint (C1 ∪ C2) S := Finset.disjoint_union_left.mpr ⟨hdisj1S, hdisj2S⟩
    have hu := Finset.card_union_of_disjoint h12_S
    rw [hcov, Finset.card_union_of_disjoint hdisj12, Finset.card_univ, Fintype.card_fin, hC1c, hC2c] at hu; omega
  have hpart := OddEdgeSplit.card_edgeFinset_partition3 G hdisj12 hdisj1S hdisj2S hcov
  rw [OddEdgeSplit.crossEdges_symm G C1 S, OddEdgeSplit.crossEdges_symm G C2 S] at hpart
  set V := S.card
  set a := A.card
  set b := B.card
  set eC1 := (G.induce (C1 : Set (Fin m))).edgeFinset.card
  set eC2 := (G.induce (C2 : Set (Fin m))).edgeFinset.card
  set eS := (G.induce (S : Set (Fin m))).edgeFinset.card
  set cr12 := OddEdgeSplit.crossEdges G C1 C2
  set cr1 := OddEdgeSplit.crossEdges G S C1
  set cr2 := OddEdgeSplit.crossEdges G S C2
  suffices hgoal : 6 * (eC1 + eC2 + eS + cr12 + cr1 + cr2) < 16 * k * k + 2 * k + 6 * k * (L1 + L2 + V) by
    clear hdegA hdegB hd1e hd2e hd1_ev hd2_ev
    have h1 : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
    have h2 : 4 * (2 * k + 1) - 4 = 8 * k := by omega
    have h3 : L1 + L2 + V = m := by omega
    rw [h1, h2, hpart]
    zify [show m ≤ 8 * k + 1 by omega] at hgoal ⊢
    have h3z : (L1 : ℤ) + (L2 : ℤ) + (V : ℤ) = (m : ℤ) := by exact_mod_cast h3
    nlinarith
  have hno_univ : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce (Set.univ : Set (Fin m))) :=
    fun L' ho hlo hlt hc => hm1 L' hlo hlt ho (copy_univ_iff_local.mp hc)
  have hno_pred1 : ¬ (cycleGraph (L1 - 2) ⊑ G.induce (Set.univ : Set (Fin m))) :=
    hno_univ (L1 - 2) (by rcases ho1 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩) (by omega) (by omega)
  let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
  have hf2_mem : ∀ j : Fin L2, f2 j ∈ U1 := fun j ⟨i, hi⟩ => hd i j hi
  have hSU1 : ∀ v ∈ S, v ∈ U1 := fun v hv => by rw [hS_def] at hv; exact (Finset.mem_filter.mp hv).2.1
  have hno_U1 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) :=
    fun L' ho hlo hlt hc => hm2 L' hlo hlt ho hc
  have hno_pred2 : ¬ (cycleGraph (L2 - 2) ⊑ G.induce U1) :=
    hno_U1 (L2 - 2) (by rcases ho2 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩) (by omega) (by omega)
  have hdisj_S1 : ∀ v ∈ S, ∀ i : Fin L1, f1 i ≠ v := fun v hv i h => by rw [hS_def] at hv; exact (Finset.mem_filter.mp hv).2.1 ⟨i, h⟩
  have hdisj_S2 : ∀ v ∈ S, ∀ j : Fin L2, f2 j ≠ v := fun v hv j h => by rw [hS_def] at hv; exact (Finset.mem_filter.mp hv).2.2 ⟨j, h⟩
  have hdeg1_S : ∀ v ∈ S, 2 * ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ L1 - 1 ∧
      ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ a0Val L1 d1 := by
    intro v hv
    have h12 := OddCycleLibC1.external_deg_bound (by omega) hd1e hd1_lo hL1_eq f1 (fun _ => Set.mem_univ _) hf1 hno_univ v (Set.mem_univ _) (hdisj_S1 v hv)
    refine ⟨h12.1, ?_⟩; unfold a0Val; exact le_min (by omega) (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact h12.2))
  have hdeg2_S : ∀ v ∈ S, 2 * ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ L2 - 1 ∧
      ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ a0Val L2 d2 := by
    intro v hv
    have h12 := OddCycleLibC1.external_deg_bound (by omega) hd2e (by omega) hL2_eq f2 hf2_mem hf2 hno_U1 v (hSU1 v hv) (hdisj_S2 v hv)
    refine ⟨h12.1, ?_⟩; unfold a0Val; exact le_min (by omega) (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact h12.2))
  have heC1 : 6 * eC1 ≤ (2 * k + 4) * L1 + 6 := by
    have h1 := @OddCycleLibD1.thm_d1_chord_bound_n _ G _ Set.univ (2 * k + 1) L1 hne1 ⟨k, rfl⟩ (by omega) ho1 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_univ
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f1
    have h1' : 3 * ((Finset.univ : Finset (Fin L1 × Fin L1)).filter (fun p => G.Adj (f1 p.1) (f1 p.2))).card ≤ (2 * k + 4) * L1 + 6 := by
      calc _ ≤ (2 * k + 1 + 3) * L1 + 6 := h1
        _ = (2 * k + 4) * L1 + 6 := by ring
    dsimp only [eC1, C1]; omega
  have heC2 : 6 * eC2 ≤ (2 * k + 4) * L2 + 6 := by
    have h1 := @OddCycleLibD1.thm_d1_chord_bound_n _ G _ U1 (2 * k + 1) L2 hne2 ⟨k, rfl⟩ (by omega) ho2 (by omega) f2 hf2_mem hf2 hno_U1
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f2
    have h1' : 3 * ((Finset.univ : Finset (Fin L2 × Fin L2)).filter (fun p => G.Adj (f2 p.1) (f2 p.2))).card ≤ (2 * k + 4) * L2 + 6 := by
      calc _ ≤ (2 * k + 1 + 3) * L2 + 6 := h1
        _ = (2 * k + 4) * L2 + 6 := by ring
    dsimp only [eC2, C2]; omega
  have h4c : 4 * cr12 ≤ L1 * L2 := by
    have hcr12_eq : cr12 = (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card := by
      change OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) = _
      rw [OddEdgeSplit.crossEdges_image_eq_sum G (Finset.univ.image f1) f2, Finset.sum_image (fun _ _ _ _ h => f1.injective h)]
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl (fun i _ => Finset.card_filter _ _)
    rw [hcr12_eq]
    exact OddSharpOO.four_clique_oo_bound (by omega) hL12 (by omega) ho1 ho2 f1.injective f2.injective
      hd hf1 hf2 (fun hc => hno_pred1 (copy_univ_iff_local.mpr hc))
  -- Split S into (A ∪ B) and Rem = S \ (A ∪ B)
  have hAB_sub : A ∪ B ⊆ S := Finset.union_subset hAS hBS
  have hAB_card : (A ∪ B).card = a + b := Finset.card_union_of_disjoint hdisjAB
  have hab_le_V : a + b ≤ V := by rw [← hAB_card]; exact Finset.card_le_card hAB_sub
  let Rem : Finset (Fin m) := S \ (A ∪ B)
  have hRem_card : Rem.card = V - (a + b) := by rw [Finset.card_sdiff_of_subset hAB_sub, hAB_card]
  have hcr1_split : cr1 = OddEdgeSplit.crossEdges G (A ∪ B) C1 + OddEdgeSplit.crossEdges G Rem C1 := by
    change OddEdgeSplit.crossEdges G S C1 = _
    rw [← Finset.union_sdiff_of_subset hAB_sub]; exact Finset.sum_union Finset.disjoint_sdiff
  have hcr2_split : cr2 = OddEdgeSplit.crossEdges G (A ∪ B) C2 + OddEdgeSplit.crossEdges G Rem C2 := by
    change OddEdgeSplit.crossEdges G S C2 = _
    rw [← Finset.union_sdiff_of_subset hAB_sub]; exact Finset.sum_union Finset.disjoint_sdiff
  have hcrR1 : 8 * OddEdgeSplit.crossEdges G Rem C1 ≤ rLinSlope L1 d1 * (V - a - b) + rLinOff L1 d1 := by
    have hR : Rem.card = V - a - b := by omega
    unfold rLinSlope rLinOff; dsimp only
    split_ifs with ha
    · have h1 : OddEdgeSplit.crossEdges G Rem C1 ≤ Rem.card * a0Val L1 d1 := by
        rw [OddEdgeSplit.crossEdges_image_eq_sum G Rem f1]
        calc ∑ v ∈ Rem, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card
            ≤ ∑ _v ∈ Rem, a0Val L1 d1 := Finset.sum_le_sum (fun v hv => (hdeg1_S v (Finset.sdiff_subset hv)).2)
          _ = Rem.card * a0Val L1 d1 := by simp
      rw [hR] at h1; linarith only [h1]
    · rw [OddEdgeSplit.crossEdges_image_eq_sum G Rem f1]
      have h1 := OddEdgeSplit.cross_sum_of_c1_pair_14 Rem _ L1
        (fun v hv => (hdeg1_S v (Finset.sdiff_subset hv)).1)
        (fun u hu v hv huv => OddCycleLibC1.thm_c1_pair_bound_14 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_pred1
          u v (Set.mem_univ _) (Set.mem_univ _) huv (hdisj_S1 u (Finset.sdiff_subset hu)) (hdisj_S1 v (Finset.sdiff_subset hv)))
      rw [hR] at h1; linarith only [h1]
  have hcrR2 : 8 * OddEdgeSplit.crossEdges G Rem C2 ≤ rLinSlope L2 d2 * (V - a - b) + rLinOff L2 d2 := by
    have hR : Rem.card = V - a - b := by omega
    unfold rLinSlope rLinOff; dsimp only
    split_ifs with ha
    · have h1 : OddEdgeSplit.crossEdges G Rem C2 ≤ Rem.card * a0Val L2 d2 := by
        rw [OddEdgeSplit.crossEdges_image_eq_sum G Rem f2]
        calc ∑ v ∈ Rem, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card
            ≤ ∑ _v ∈ Rem, a0Val L2 d2 := Finset.sum_le_sum (fun v hv => (hdeg2_S v (Finset.sdiff_subset hv)).2)
          _ = Rem.card * a0Val L2 d2 := by simp
      rw [hR] at h1; linarith only [h1]
    · rw [OddEdgeSplit.crossEdges_image_eq_sum G Rem f2]
      have h1 := OddEdgeSplit.cross_sum_of_c1_pair_14 Rem _ L2
        (fun v hv => (hdeg2_S v (Finset.sdiff_subset hv)).1)
        (fun u hu v hv huv => OddCycleLibC1.thm_c1_pair_bound_14 (by omega) f2 hf2_mem hf2 hno_pred2
          u v (hSU1 u (Finset.sdiff_subset hu)) (hSU1 v (Finset.sdiff_subset hv)) huv (hdisj_S2 u (Finset.sdiff_subset hu)) (hdisj_S2 v (Finset.sdiff_subset hv)))
      rw [hR] at h1; linarith only [h1]
  have hcrAB1 : 2 * OddEdgeSplit.crossEdges G (A ∪ B) C1 ≤ crABConv k d1 a b (decide (a < b)) := by
    let f1c := fin_emb_cast hL1_eq f1
    have hsum_eq : OddEdgeSplit.crossEdges G (A ∪ B) C1 =
        ∑ u ∈ A, ((Finset.univ : Finset (Fin (2 * k + 1 + d1))).filter (fun i => G.Adj u (f1c i))).card +
        ∑ v ∈ B, ((Finset.univ : Finset (Fin (2 * k + 1 + d1))).filter (fun i => G.Adj v (f1c i))).card := by
      rw [OddEdgeSplit.crossEdges_image_eq_sum G (A ∪ B) f1, Finset.sum_union hdisjAB]
      have hcon : ∀ X : Finset (Fin m), ∑ u ∈ X, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card =
          ∑ u ∈ X, ((Finset.univ : Finset (Fin (2 * k + 1 + d1))).filter (fun i => G.Adj u (f1c i))).card := fun X =>
        Finset.sum_congr rfl (fun u _ => Finset.card_bij (fun i _ => ⟨i.val, hL1_eq ▸ i.isLt⟩)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * k + 1 + d1) → ℕ) h))
          (fun j hj => ⟨⟨j.val, hL1_eq.symm ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩))
      rw [hcon A, hcon B]
    rw [hsum_eq]
    exact crAB_le_crABConv (by omega) hd1_lo hd1_ev hno f1c.injective
      (fun i => by
        have h1 : f1c (i + 1) = f1 (⟨i.val, hL1_eq.symm ▸ i.isLt⟩ + 1) := congrArg f1 (by apply Fin.ext; simp [Fin.val_add, hL1_eq])
        rw [h1]; exact hf1 _)
      A B hdisjAB (fun u hu i => (hdisj_S1 u (hAB_sub hu) ⟨i.val, hL1_eq.symm ▸ i.isLt⟩).symm)
      (by omega) hAB hdegA hdegB (fun u hu => by
        have hceq : ((Finset.univ : Finset (Fin (2 * k + 1 + d1))).filter (fun i => G.Adj u (f1c i))).card =
            ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card :=
          Finset.card_bij (fun i _ => ⟨i.val, hL1_eq.symm ▸ i.isLt⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L1 → ℕ) h))
            (fun j hj => ⟨⟨j.val, hL1_eq ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
        rw [hceq, ← hL1_eq]; exact (hdeg1_S u (hAB_sub hu)).2)
  have hcrAB2 : 2 * OddEdgeSplit.crossEdges G (A ∪ B) C2 ≤ crABConv k d2 a b (decide (a < b)) := by
    let f2c := fin_emb_cast hL2_eq f2
    have hsum_eq : OddEdgeSplit.crossEdges G (A ∪ B) C2 =
        ∑ u ∈ A, ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun j => G.Adj u (f2c j))).card +
        ∑ v ∈ B, ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun j => G.Adj v (f2c j))).card := by
      rw [OddEdgeSplit.crossEdges_image_eq_sum G (A ∪ B) f2, Finset.sum_union hdisjAB]
      have hcon : ∀ X : Finset (Fin m), ∑ u ∈ X, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card =
          ∑ u ∈ X, ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun j => G.Adj u (f2c j))).card := fun X =>
        Finset.sum_congr rfl (fun u _ => Finset.card_bij (fun j _ => ⟨j.val, hL2_eq ▸ j.isLt⟩)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * k + 1 + d2) → ℕ) h))
          (fun i hi => ⟨⟨i.val, hL2_eq.symm ▸ i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩))
      rw [hcon A, hcon B]
    rw [hsum_eq]
    exact crAB_le_crABConv (by omega) (by omega) hd2_ev hno f2c.injective
      (fun j => by
        have h1 : f2c (j + 1) = f2 (⟨j.val, hL2_eq.symm ▸ j.isLt⟩ + 1) := congrArg f2 (by apply Fin.ext; simp [Fin.val_add, hL2_eq])
        rw [h1]; exact hf2 _)
      A B hdisjAB (fun u hu j => (hdisj_S2 u (hAB_sub hu) ⟨j.val, hL2_eq.symm ▸ j.isLt⟩).symm)
      (by omega) hAB hdegA hdegB (fun u hu => by
        have hceq : ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun j => G.Adj u (f2c j))).card =
            ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card :=
          Finset.card_bij (fun j _ => ⟨j.val, hL2_eq.symm ▸ j.isLt⟩)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L2 → ℕ) h))
            (fun i hi => ⟨⟨i.val, hL2_eq ▸ i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
        rw [hceq, ← hL2_eq]; exact (hdeg2_S u (hAB_sub hu)).2)
  -- Consult decide oracle checkSubBTuple k d1 d2 a = true!
  set Vmax := 8 * k + 1 - L1 - L2
  have hV_le_max : V ≤ Vmax := by omega
  have hchk := checkSubBTuple_of_all hk_lo hk_hi hd1_lo hd12 hd2_hi hd1e hd2e hA5 (by omega) (by omega)
  unfold checkSubBTuple at hchk
  have hL1d : 2 * k + 1 + d1 = L1 := hL1_eq.symm
  have hL2d : 2 * k + 1 + d2 = L2 := hL2_eq.symm
  have hVmax_eq : 8 * k + 1 - L1 - L2 = Vmax := rfl
  simp only [hL1d, hL2d, hVmax_eq] at hchk
  -- Define exact linear-in-V, convex-in-b master inequality F(b, V, isGt) < 0!
  suffices hmaster : evalSubBPt k d1 d2 a b V (decide (a < b)) = true by
    unfold evalSubBPt at hmaster
    simp only [hL1d, hL2d, decide_eq_true_eq] at hmaster
    have h24 : 24 * (eC1 + eC2 + eS + cr12 + cr1 + cr2 : ℤ) <
        4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)) := by
      have heS_z : 24 * (eS : ℤ) ≤ 3 * (((a : ℤ) + (b : ℤ)) ^ 2 + 4 * (a : ℤ) * (b : ℤ) + 8 * (k : ℤ) * ((V - a - b : ℕ) : ℤ) + 12 * (V : ℤ) - 8 * (k : ℤ)) := by
        have hsub_eq : V - (a + b) = V - a - b := by omega
        rw [hsub_eq] at heS_bd
        zify at heS_bd; linarith only [heS_bd]
      zify at heC1 heC2 h4c hcr1_split hcr2_split hcrR1 hcrR2 hcrAB1 hcrAB2
      have hab_dec : decide ((a : ℤ) < (b : ℤ)) = decide (a < b) := by simp
      rw [hab_dec] at hcrAB1 hcrAB2
      push_cast at heS_z hmaster ⊢
      linarith only [heC1, heC2, h4c, heS_z, hcr1_split, hcr2_split, hcrR1, hcrR2, hcrAB1, hcrAB2, hmaster]
    have : 4 * (6 * ((eC1 + eC2 + eS + cr12 + cr1 + cr2 : ℕ) : ℤ)) <
        4 * ((16 * k * k + 2 * k + 6 * k * (L1 + L2 + V) : ℕ) : ℤ) := by push_cast at h24 ⊢; linarith only [h24]
    exact_mod_cast (lt_of_mul_lt_mul_left this (by omega : (0 : ℤ) ≤ 4))
  -- Prove evalSubBPt k d1 d2 a b V (decide (a < b)) = true from polygon corners in hchk!
  -- First helper: for fixed (b, isGt), evalSubBPt is LINEAR in V on [V0, V1] (where a + b <= V0 <= V <= V1)!
  have heval_lin_V : ∀ (bb V0 V1 VV : ℕ) (ig : Bool), a + bb ≤ V0 → V0 ≤ VV → VV ≤ V1 →
      evalSubBPt k d1 d2 a bb V0 ig = true → evalSubBPt k d1 d2 a bb V1 ig = true →
      evalSubBPt k d1 d2 a bb VV ig = true := by
    intro bb V0 V1 VV ig hlo h0 h1 he0 he1
    unfold evalSubBPt at he0 he1 ⊢
    simp only [hL1d, hL2d, decide_eq_true_eq] at he0 he1 ⊢
    push_cast at he0 he1 ⊢
    have hR0 : ((V0 - a - bb : ℕ) : ℤ) = (V0 : ℤ) - (a : ℤ) - (bb : ℤ) := by omega
    have hR1 : ((V1 - a - bb : ℕ) : ℤ) = (V1 : ℤ) - (a : ℤ) - (bb : ℤ) := by omega
    have hRV : ((VV - a - bb : ℕ) : ℤ) = (VV : ℤ) - (a : ℤ) - (bb : ℤ) := by omega
    rw [hR0] at he0; rw [hR1] at he1; rw [hRV]
    let BV : ℤ := 24 * (k : ℤ) + 36 + 3 * ((rLinSlope L1 d1 + rLinSlope L2 d2 : ℕ) : ℤ) - 24 * (k : ℤ)
    let CV : ℤ := ((4 * ((2 * k + 4) * (L1 + L2) + 12) : ℕ) : ℤ) + ((6 * L1 * L2 : ℕ) : ℤ) +
      3 * ((((a + bb : ℕ) : ℤ) ^ 2) + 4 * (a : ℤ) * (bb : ℤ) - 8 * (k : ℤ) * ((a : ℤ) + (bb : ℤ)) - 8 * (k : ℤ)) +
      ((12 * (crABConv k d1 a bb ig + crABConv k d2 a bb ig) : ℕ) : ℤ) +
      3 * (-((rLinSlope L1 d1 + rLinSlope L2 d2 : ℕ) : ℤ) * ((a : ℤ) + (bb : ℤ)) + ((rLinOff L1 d1 + rLinOff L2 d2 : ℕ) : ℤ)) -
      4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ))
    have hlin := linear_lt_subB (B := BV) (C := CV) (x0 := (V0 : ℤ)) (x1 := (V1 : ℤ)) (x := (VV : ℤ))
      (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by dsimp only [BV, CV]; push_cast at he0 ⊢; linarith only [he0])
      (by dsimp only [BV, CV]; push_cast at he1 ⊢; linarith only [he1])
    dsimp only [BV, CV] at hlin; push_cast at hlin ⊢; linarith only [hlin]
  -- Second helper: for fixed V-mode (either V = Vconst >= a + b1 OR V = a + b), evalSubBPt with ig = true is CONVEX in b on [b0, b1]!
  have heval_conv_b : ∀ (b0 b1 bb : ℕ) (vmode : Bool) (Vc : ℕ),
      b0 ≤ bb → bb ≤ b1 →
      (vmode = true → a + b1 ≤ Vc) →
      evalSubBPt k d1 d2 a b0 (if vmode then Vc else a + b0) true = true →
      evalSubBPt k d1 d2 a b1 (if vmode then Vc else a + b1) true = true →
      evalSubBPt k d1 d2 a bb (if vmode then Vc else a + bb) true = true := by
    intro b0 b1 bb vmode Vc h0 h1 hVc he0 he1
    -- Express crABConv k d a x true as max K1 (max (M2 * x + K2) (M3 * x + K3)) in ℤ!
    have hcr_form : ∀ (d : ℕ), ∃ K1 M2 K2 M3 K3 : ℤ, ∀ x : ℕ,
        ((crABConv k d a x true : ℕ) : ℤ) = max K1 (max (M2 * (x : ℤ) + K2) (M3 * (x : ℤ) + K3)) := by
      intro d; unfold crABConv; dsimp only
      by_cases hhi : k + 1 ≤ a
      · refine ⟨(2 * k + 1 + d : ℤ), 2 * ((d + 4 : ℕ) : ℤ), (2 * k + 1 + d : ℤ), 2 * ((d + 4 : ℕ) : ℤ), (2 * k + 1 + d : ℤ), fun x => ?_⟩
        rw [if_pos hhi]; push_cast
        have h1 : (2 * (k : ℤ) + 1 + (d : ℤ)) ≤ 2 * ((d : ℤ) + 4) * (x : ℤ) + (2 * (k : ℤ) + 1 + (d : ℤ)) := by
          have hnn : (0 : ℤ) ≤ 2 * ((d : ℤ) + 4) * (x : ℤ) := by positivity
          linarith only [hnn]
        rw [max_self, max_eq_right h1]; ring
      · set L := 2 * k + 1 + d
        set cap := a0Val L d
        set p := d / 2 + 2
        set qA := min (d / 2 + a) ((L - 1) / 2)
        set qB := min (d / 2 + a + 1) ((L - 1) / 2)
        set wA := OddShiftDFLY.RClusterEff L p qA
        set wB := OddShiftDFLY.RClusterEff L p qB
        set m_forb := min (a - 1) (k - 2)
        set ncap := L - 2 * m_forb
        set wA2 := min wA ncap
        set wB2 := min wB ncap
        set c1 := min (wA * a + (L - wA)) (a * cap)
        set c3a := min (wA2 * a + (ncap - wA2)) (a * cap)
        let M2 : ℤ := if cap ≤ wB then 2 * (cap : ℤ) else 2 * (wB : ℤ)
        let K2 : ℤ := if cap ≤ wB then 0 else 2 * ((L - wB : ℕ) : ℤ)
        let M3 : ℤ := if cap ≤ wB2 then 2 * (cap : ℤ) else 2 * (wB2 : ℤ)
        let K3 : ℤ := 2 * (c3a : ℤ) + if cap ≤ wB2 then 0 else 2 * ((ncap - wB2 : ℕ) : ℤ)
        refine ⟨2 * (c1 : ℤ), M2, K2, M3, K3, fun x => ?_⟩
        rw [if_neg hhi]; simp only [↓reduceIte]
        have hm1 : ((2 * max c1 (max (if cap ≤ wB then x * cap else wB * x + (L - wB))
            (c3a + if cap ≤ wB2 then x * cap else wB2 * x + (ncap - wB2))) : ℕ) : ℤ) =
            max (2 * (c1 : ℤ)) (max (M2 * (x : ℤ) + K2) (M3 * (x : ℤ) + K3)) := by
          push_cast [Nat.cast_max]; dsimp only [M2, K2, M3, K3]
          rw [mul_max_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 2), mul_max_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 2)]
          have heq2 : (2 : ℤ) * (if cap ≤ wB then (x : ℤ) * (cap : ℤ) else (wB : ℤ) * (x : ℤ) + ((L - wB : ℕ) : ℤ)) =
              (if cap ≤ wB then 2 * (cap : ℤ) else 2 * (wB : ℤ)) * (x : ℤ) + (if cap ≤ wB then 0 else 2 * ((L - wB : ℕ) : ℤ)) := by
            split_ifs <;> ring
          have heq3 : (2 : ℤ) * ((c3a : ℤ) + if cap ≤ wB2 then (x : ℤ) * (cap : ℤ) else (wB2 : ℤ) * (x : ℤ) + ((ncap - wB2 : ℕ) : ℤ)) =
              (if cap ≤ wB2 then 2 * (cap : ℤ) else 2 * (wB2 : ℤ)) * (x : ℤ) + (2 * (c3a : ℤ) + if cap ≤ wB2 then 0 else 2 * ((ncap - wB2 : ℕ) : ℤ)) := by
            split_ifs <;> ring
          rw [heq2, heq3]
        exact hm1
    obtain ⟨K11, M12, K12, M13, K13, hcr1_f⟩ := hcr_form d1
    obtain ⟨K21, M22, K22, M23, K23, hcr2_f⟩ := hcr_form d2
    unfold evalSubBPt at he0 he1 ⊢
    simp only [hL1d, hL2d, decide_eq_true_eq] at he0 he1 ⊢
    have h12 : ∀ u m1 k1 m2 k2 x : ℤ,
        12 * max u (max (m1 * x + k1) (m2 * x + k2)) =
          max (12 * u) (max ((12 * m1) * x + 12 * k1) ((12 * m2) * x + 12 * k2)) := fun u m1 k1 m2 k2 x => by
      rw [mul_max_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 12), mul_max_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 12)]
      congr 2 <;> ring
    cases vmode
    · -- vmode = false: V = a + x, so R = 0!
      simp only [Bool.false_eq_true, ↓reduceIte] at he0 he1 ⊢
      have hR : ∀ x : ℕ, a + x - a - x = 0 := fun x => by omega
      rw [hR b0] at he0; rw [hR b1] at he1; rw [hR bb]
      push_cast at he0 he1 ⊢
      rw [hcr1_f b0, hcr2_f b0] at he0; rw [hcr1_f b1, hcr2_f b1] at he1; rw [hcr1_f bb, hcr2_f bb]
      have hconv := convex_2max3_lt (A := 3)
        (B := 18 * (a : ℤ) + 36 - 24 * (k : ℤ))
        (C := ((4 * ((2 * k + 4) * (L1 + L2) + 12) : ℕ) : ℤ) + ((6 * L1 * L2 : ℕ) : ℤ) +
              3 * (a : ℤ) * (a : ℤ) + 36 * (a : ℤ) - 24 * (k : ℤ) +
              3 * ((rLinOff L1 d1 + rLinOff L2 d2 : ℕ) : ℤ) -
              4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + a : ℕ) : ℤ)))
        (K11 := 12 * K11) (M12 := 12 * M12) (K12 := 12 * K12) (M13 := 12 * M13) (K13 := 12 * K13)
        (K21 := 12 * K21) (M22 := 12 * M22) (K22 := 12 * K22) (M23 := 12 * M23) (K23 := 12 * K23)
        (x0 := (b0 : ℤ)) (x1 := (b1 : ℤ)) (x := (bb : ℤ))
        (by omega) (by exact_mod_cast h0) (by exact_mod_cast h1)
        (by push_cast at he0 ⊢
            have h12a := h12 K11 M12 K12 M13 K13 (b0 : ℤ)
            have h12b := h12 K21 M22 K22 M23 K23 (b0 : ℤ)
            linarith only [he0, h12a, h12b])
        (by push_cast at he1 ⊢
            have h12a := h12 K11 M12 K12 M13 K13 (b1 : ℤ)
            have h12b := h12 K21 M22 K22 M23 K23 (b1 : ℤ)
            linarith only [he1, h12a, h12b])
      push_cast at hconv ⊢
      have h12a := h12 K11 M12 K12 M13 K13 (bb : ℤ)
      have h12b := h12 K21 M22 K22 M23 K23 (bb : ℤ)
      linarith only [hconv, h12a, h12b]
    · -- vmode = true: V = Vc constant, R = Vc - a - x!
      simp only [↓reduceIte] at he0 he1 ⊢
      have hVc' := hVc rfl
      have hR : ∀ x : ℕ, x ≤ b1 → ((Vc - a - x : ℕ) : ℤ) = (Vc : ℤ) - (a : ℤ) - (x : ℤ) := fun x hx => by omega
      push_cast at he0 he1 ⊢
      rw [hR b0 (by omega)] at he0; rw [hR b1 (le_refl _)] at he1; rw [hR bb h1]
      rw [hcr1_f b0, hcr2_f b0] at he0; rw [hcr1_f b1, hcr2_f b1] at he1; rw [hcr1_f bb, hcr2_f bb]
      have hconv := convex_2max3_lt (A := 3)
        (B := 18 * (a : ℤ) - 24 * (k : ℤ) - 3 * ((rLinSlope L1 d1 + rLinSlope L2 d2 : ℕ) : ℤ))
        (C := ((4 * ((2 * k + 4) * (L1 + L2) + 12) : ℕ) : ℤ) + ((6 * L1 * L2 : ℕ) : ℤ) +
              3 * (a : ℤ) * (a : ℤ) + 24 * (k : ℤ) * ((Vc : ℤ) - (a : ℤ)) + 36 * (Vc : ℤ) - 24 * (k : ℤ) +
              3 * (((rLinSlope L1 d1 + rLinSlope L2 d2 : ℕ) : ℤ) * ((Vc : ℤ) - (a : ℤ)) + ((rLinOff L1 d1 + rLinOff L2 d2 : ℕ) : ℤ)) -
              4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + Vc : ℕ) : ℤ)))
        (K11 := 12 * K11) (M12 := 12 * M12) (K12 := 12 * K12) (M13 := 12 * M13) (K13 := 12 * K13)
        (K21 := 12 * K21) (M22 := 12 * M22) (K22 := 12 * K22) (M23 := 12 * M23) (K23 := 12 * K23)
        (x0 := (b0 : ℤ)) (x1 := (b1 : ℤ)) (x := (bb : ℤ))
        (by omega) (by exact_mod_cast h0) (by exact_mod_cast h1)
        (by push_cast at he0 ⊢
            have h12a := h12 K11 M12 K12 M13 K13 (b0 : ℤ)
            have h12b := h12 K21 M22 K22 M23 K23 (b0 : ℤ)
            linarith only [he0, h12a, h12b])
        (by push_cast at he1 ⊢
            have h12a := h12 K11 M12 K12 M13 K13 (b1 : ℤ)
            have h12b := h12 K21 M22 K22 M23 K23 (b1 : ℤ)
            linarith only [he1, h12a, h12b])
      push_cast at hconv ⊢
      have h12a := h12 K11 M12 K12 M13 K13 (bb : ℤ)
      have h12b := h12 K21 M22 K22 M23 K23 (bb : ℤ)
      linarith only [hconv, h12a, h12b]
  -- Now finish by case split b = a vs a + 1 <= b <= bhi!
  by_cases hba : a = b
  · rw [← hba]; simp only [lt_self_iff_false, decide_false]
    have hokEq : evalSubBPt k d1 d2 a a (max (2 * k) (2 * a)) false = true ∧ evalSubBPt k d1 d2 a a Vmax false = true := by
      by_cases hlt_b : min (3 * k + 1) (Vmax - a) < a + 1
      · rw [if_pos hlt_b] at hchk; exact Bool.and_eq_true _ _ |>.mp hchk
      · rw [if_neg hlt_b] at hchk; simp only [Bool.and_eq_true] at hchk; exact hchk.1
    exact heval_lin_V a (max (2 * k) (2 * a)) Vmax V false (by omega) (by omega) hV_le_max hokEq.1 hokEq.2
  · have hlt : a < b := by omega
    rw [decide_eq_true hlt]
    set bhi := min (3 * k + 1) (Vmax - a)
    have hb_hi : b ≤ bhi := le_min hB_hi (by omega)
    have hnot_lt : ¬ (bhi < a + 1) := by omega
    rw [if_neg hnot_lt] at hchk
    simp only [Bool.and_eq_true, and_assoc] at hchk
    obtain ⟨_, _, h_a1_lo, h_a1_hi, h_bhi_lo, h_bhi_hi, h_mid⟩ := hchk
    -- First get V = Vmax at b by convexity in b on [a+1, bhi]!
    have hVmax_b : evalSubBPt k d1 d2 a b Vmax true = true :=
      heval_conv_b (a + 1) bhi b true Vmax (by omega) hb_hi (fun _ => by omega) h_a1_hi h_bhi_hi
    -- Second get V = max (2*k) (a + b) at b by splitting into a + b <= 2*k vs 2*k <= a + b!
    have hVlo_b : evalSubBPt k d1 d2 a b (max (2 * k) (a + b)) true = true := by
      by_cases hab2k : a + b ≤ 2 * k
      · rw [max_eq_left hab2k]
        by_cases hbhi2k : a + bhi ≤ 2 * k
        · rw [max_eq_left (by omega : 2 * a + 1 ≤ 2 * k)] at h_a1_lo
          rw [max_eq_left hbhi2k] at h_bhi_lo
          exact heval_conv_b (a + 1) bhi b true (2 * k) (by omega) hb_hi (fun _ => hbhi2k) h_a1_lo h_bhi_lo
        · have hmid_ok : a + 1 ≤ 2 * k - a ∧ 2 * k - a ≤ bhi := by omega
          rw [if_pos hmid_ok] at h_mid
          rw [max_eq_left (by omega : 2 * a + 1 ≤ 2 * k)] at h_a1_lo
          exact heval_conv_b (a + 1) (2 * k - a) b true (2 * k) (by omega) (by omega) (fun _ => by omega) h_a1_lo h_mid
      · rw [max_eq_right (by omega : 2 * k ≤ a + b)]
        by_cases ha1_2k : 2 * k ≤ 2 * a + 1
        · rw [max_eq_right ha1_2k] at h_a1_lo
          rw [max_eq_right (by omega : 2 * k ≤ a + bhi)] at h_bhi_lo
          have h1 : evalSubBPt k d1 d2 a (a + 1) (a + (a + 1)) true = true := by
            convert h_a1_lo using 2; omega
          exact heval_conv_b (a + 1) bhi b false 0 (by omega) hb_hi (fun h => by simp at h) h1 h_bhi_lo
        · have hmid_ok : a + 1 ≤ 2 * k - a ∧ 2 * k - a ≤ bhi := by omega
          rw [if_pos hmid_ok] at h_mid
          rw [max_eq_right (by omega : 2 * k ≤ a + bhi)] at h_bhi_lo
          have h1 : evalSubBPt k d1 d2 a (2 * k - a) (a + (2 * k - a)) true = true := by
            convert h_mid using 2; omega
          exact heval_conv_b (2 * k - a) bhi b false 0 (by omega) hb_hi (fun h => by simp at h) h1 h_bhi_lo
    exact heval_lin_V b (max (2 * k) (a + b)) Vmax V true (by omega) (by omega) hV_le_max hVlo_b hVmax_b

end OddProof2BSubB41

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := OddProof2BSubB41.solve_2B_subB
