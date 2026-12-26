import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2` (Regime `2B-SubA`, `41 <= n <= 63` odd)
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

theorem card_edgeFinset_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnuv : ¬ G.Adj u v) :
    letI : DecidableRel (addEdge G u v).Adj := Classical.decRel _
    (addEdge G u v).edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  have hsub : (addEdge G u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, adj_addEdge, Sym2.eq_iff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · right
          refine ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        · exact Or.inl h
  rw [hsub, Finset.card_insert_of_notMem]
  simpa [mem_edgeFinset, mem_edgeSet] using hnuv

theorem degree_le_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    letI : DecidableRel (addEdge G u v).Adj := Classical.decRel _
    G.degree x ≤ (addEdge G u v).degree x := by
  classical
  exact SimpleGraph.degree_le_of_le (le_addEdge G u v)

/- ### Section 2: Reversal Helpers -/

/-- Reverse a suffix `[k, n-1]` of `Fin n`: fixes `j < k` and maps `j >= k` to `n - 1 + k - j`. -/
def revSuffix (n k : ℕ) (_hk : k ≤ n) (j : Fin n) : Fin n :=
  if _h : j.val < k then j
  else ⟨n - 1 + k - j.val, by omega⟩

theorem revSuffix_involutive (n k : ℕ) (hk : k ≤ n) (j : Fin n) :
    revSuffix n k hk (revSuffix n k hk j) = j := by
  have hj := j.isLt
  unfold revSuffix
  by_cases h1 : j.val < k
  · rw [dif_pos h1, dif_pos h1]
  · rw [dif_neg h1]
    have h2 : ¬ (n - 1 + k - j.val < k) := by omega
    rw [dif_neg h2]
    apply Fin.ext; dsimp; omega

theorem revSuffix_injective (n k : ℕ) (hk : k ≤ n) :
    Function.Injective (revSuffix n k hk) :=
  Function.Involutive.injective (revSuffix_involutive n k hk)

/-- Reverse an interior segment `[a, b]` of `Fin n` (`a <= b < n`). -/
def revSeg (n a b : ℕ) (_hab : a ≤ b) (hb : b < n) (j : Fin n) : Fin n :=
  if _h : a ≤ j.val ∧ j.val ≤ b then ⟨a + b - j.val, by omega⟩
  else j

theorem revSeg_involutive (n a b : ℕ) (hab : a ≤ b) (hb : b < n) (j : Fin n) :
    revSeg n a b hab hb (revSeg n a b hab hb j) = j := by
  unfold revSeg
  by_cases h1 : a ≤ j.val ∧ j.val ≤ b
  · rw [dif_pos h1]
    have h2 : a ≤ a + b - j.val ∧ a + b - j.val ≤ b := by omega
    rw [dif_pos h2]
    apply Fin.ext; dsimp; omega
  · rw [dif_neg h1, dif_neg h1]

theorem revSeg_injective (n a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    Function.Injective (revSeg n a b hab hb) :=
  Function.Involutive.injective (revSeg_involutive n a b hab hb)

/- ### Section 4: Ore Hamilton-Connected Theorem (1963) -/

/-- Core Bondy-Chvatal `n+1`-closure step for Hamilton-connectivity. -/
theorem hamPath_of_addEdge_ore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 3 ≤ n)
    {a b : V} (hore : n + 1 ≤ G.degree a + G.degree b)
    (g : Fin n → V) (hginj : Function.Injective g)
    (k : Fin (n - 1))
    (hga : g ⟨k.val, by omega⟩ = a) (hgb : g ⟨k.val + 1, by omega⟩ = b)
    (hpath : ∀ i : Fin (n - 1), i ≠ k →
      G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) :
    HasPath G (g ⟨0, by omega⟩) (g ⟨n - 1, by omega⟩) (n - 1) := by
  have hk_lt := k.isLt
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj a (g ⟨i.val, by omega⟩))
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj b (g ⟨i.val + 1, by omega⟩))
  have hknotA : k ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hga]
    exact fun h => G.ne_of_adj h rfl
  have hknotB : k ∉ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hgb]
    exact fun h => G.ne_of_adj h rfl
  have hAcard : G.degree a ≤ A.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset a).erase (g ⟨n - 1, by omega⟩) ⊆
        A.image (fun i => g ⟨i.val, by omega⟩) := by
      intro x hx
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := hbij.2 x
      have hj_lt := j.isLt
      have hjn : j.val < n - 1 := by
        by_contra hge
        apply hx.1
        congr 1; exact Fin.ext (by (try dsimp); omega)
      refine Finset.mem_image.mpr ⟨⟨j.val, hjn⟩, ?_, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx.2
    have h1 := Finset.card_le_card hsub
    have h2 : (A.image (fun i : Fin (n - 1) => g ⟨i.val, by omega⟩)).card ≤ A.card :=
      Finset.card_image_le
    have h3 : (G.neighborFinset a).card - 1 ≤ ((G.neighborFinset a).erase (g ⟨n - 1, by omega⟩)).card :=
      Finset.pred_card_le_card_erase
    omega
  have hBcard : G.degree b ≤ B.card + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset b).erase (g ⟨0, by omega⟩) ⊆
        B.image (fun i => g ⟨i.val + 1, by omega⟩) := by
      intro x hx
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := hbij.2 x
      have hj_lt := j.isLt
      have hj0 : 0 < j.val := by
        by_contra h0
        apply hx.1
        congr 1; exact Fin.ext (by (try dsimp); omega)
      refine Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩, ?_, by congr 1; exact Fin.ext (by (try dsimp); omega)⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
      rw [heq]; exact hx.2
    have h1 := Finset.card_le_card hsub
    have h2 : (B.image (fun i : Fin (n - 1) => g ⟨i.val + 1, by omega⟩)).card ≤ B.card :=
      Finset.card_image_le
    have h3 : (G.neighborFinset b).card - 1 ≤ ((G.neighborFinset b).erase (g ⟨0, by omega⟩)).card :=
      Finset.pred_card_le_card_erase
    omega
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hsum : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hsub : A ∪ B ⊆ Finset.univ.erase k := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      rcases Finset.mem_union.mp hx with h | h
      · exact hknotA h
      · exact hknotB h
    have hle : (A ∪ B).card ≤ n - 2 := by
      calc (A ∪ B).card ≤ (Finset.univ.erase k).card := Finset.card_le_card hsub
        _ = n - 2 := by simp; omega
    omega
  obtain ⟨m, hm⟩ := hinter
  rw [Finset.mem_inter] at hm
  have hm_lt := m.isLt
  have hmA : G.Adj a (g ⟨m.val, by omega⟩) := (Finset.mem_filter.mp hm.1).2
  have hmB : G.Adj b (g ⟨m.val + 1, by omega⟩) := (Finset.mem_filter.mp hm.2).2
  have hmk : m ≠ k := fun h => hknotA (h ▸ hm.1)
  have hmk_val : m.val ≠ k.val := fun h => hmk (Fin.ext h)
  by_cases hlt : m.val < k.val
  · have hab : m.val + 1 ≤ k.val := by omega
    have hb : k.val < n := by omega
    let perm := revSeg n (m.val + 1) k.val hab hb
    let f : Fin (n - 1 + 1) → V := fun j => g (perm ⟨j.val, by omega⟩)
    have hfinj : Function.Injective f := fun x y hxy => by
      have h1 := revSeg_injective n (m.val + 1) k.val hab hb (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    have hf0 : f 0 = g ⟨0, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp)]; rfl
    have hflast : f (Fin.last (n - 1)) = g ⟨n - 1, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp [Fin.last]; omega)]; rfl
    rw [← hf0, ← hflast]
    apply hasPath_of_fin_adj f hfinj
    intro i
    have hi_lt := i.isLt
    dsimp only [f, perm]
    have hci : (⟨i.castSucc.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := rfl
    have hsi : (⟨i.succ.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := rfl
    rw [hci, hsi]
    by_cases hi1 : i.val < m.val
    · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      rw [h1, h2]
      exact hpath i (fun h => by have := congrArg Fin.val h; omega)
    · by_cases hi2 : i.val = m.val
      · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨m.val, by omega⟩ := by
          unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext hi2
        have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨k.val, by omega⟩ := by
          unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
        rw [h1, h2, hga]
        exact hmA.symm
      · by_cases hi3 : i.val < k.val
        · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ =
              ⟨m.val + 1 + k.val - i.val, by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ =
              ⟨m.val + 1 + k.val - (i.val + 1), by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          rw [h1, h2]
          set p := m.val + 1 + k.val - (i.val + 1)
          have hp_lt : p < n - 1 := by omega
          have hp_ne : (⟨p, hp_lt⟩ : Fin (n - 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have heq1 : (⟨m.val + 1 + k.val - i.val, by omega⟩ : Fin n) = ⟨p + 1, by omega⟩ :=
            Fin.ext (by (try dsimp); omega)
          rw [heq1]
          exact (hpath ⟨p, hp_lt⟩ hp_ne).symm
        · by_cases hi4 : i.val = k.val
          · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨m.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
            have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext (by (try dsimp); omega)
            rw [h1, h2, hgb]
            exact hmB.symm
          · have h1 : revSeg n (m.val + 1) k.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            have h2 : revSeg n (m.val + 1) k.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            rw [h1, h2]
            exact hpath i (fun h => by have := congrArg Fin.val h; omega)
  · have hab : k.val + 1 ≤ m.val := by omega
    have hb : m.val < n := by omega
    let perm := revSeg n (k.val + 1) m.val hab hb
    let f : Fin (n - 1 + 1) → V := fun j => g (perm ⟨j.val, by omega⟩)
    have hfinj : Function.Injective f := fun x y hxy => by
      have h1 := revSeg_injective n (k.val + 1) m.val hab hb (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    have hf0 : f 0 = g ⟨0, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp)]; rfl
    have hflast : f (Fin.last (n - 1)) = g ⟨n - 1, by omega⟩ := by
      dsimp only [f, perm, revSeg]; rw [dif_neg (by simp [Fin.last]; omega)]; rfl
    rw [← hf0, ← hflast]
    apply hasPath_of_fin_adj f hfinj
    intro i
    have hi_lt := i.isLt
    dsimp only [f, perm]
    have hci : (⟨i.castSucc.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := rfl
    have hsi : (⟨i.succ.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := rfl
    rw [hci, hsi]
    by_cases hi1 : i.val < k.val
    · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
      rw [h1, h2]
      exact hpath i (fun h => by have := congrArg Fin.val h; omega)
    · by_cases hi2 : i.val = k.val
      · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨k.val, by omega⟩ := by
          unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext hi2
        have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨m.val, by omega⟩ := by
          unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
        rw [h1, h2, hga]
        exact hmA
      · by_cases hi3 : i.val < m.val
        · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ =
              ⟨k.val + 1 + m.val - i.val, by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ =
              ⟨k.val + 1 + m.val - (i.val + 1), by omega⟩ := by
            unfold revSeg; rw [dif_pos (by (try dsimp); omega)]
          rw [h1, h2]
          set p := k.val + 1 + m.val - (i.val + 1)
          have hp_lt : p < n - 1 := by omega
          have hp_ne : (⟨p, hp_lt⟩ : Fin (n - 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have heq1 : (⟨k.val + 1 + m.val - i.val, by omega⟩ : Fin n) = ⟨p + 1, by omega⟩ :=
            Fin.ext (by (try dsimp); omega)
          rw [heq1]
          exact (hpath ⟨p, hp_lt⟩ hp_ne).symm
        · by_cases hi4 : i.val = m.val
          · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_pos (by (try dsimp); omega)]; apply Fin.ext; dsimp; omega
            have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨m.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]; exact Fin.ext (by (try dsimp); omega)
            rw [h1, h2, hgb]
            exact hmB
          · have h1 : revSeg n (k.val + 1) m.val hab hb ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            have h2 : revSeg n (k.val + 1) m.val hab hb ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
              unfold revSeg; rw [dif_neg (by (try dsimp); omega)]
            rw [h1, h2]
            exact hpath i (fun h => by have := congrArg Fin.val h; omega)

/-- Ore Hamilton-connected theorem (1963): if `n >= 3` and every non-adjacent pair has
degree sum `>= n + 1`, then every pair `u != v` is joined by a Hamiltonian path. -/
theorem ore_hamilton_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V + 1 ≤ G.degree u + G.degree v) :
    ∀ u v : V, u ≠ v → HasPath G u v (Fintype.card V - 1) := by
  classical
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n := ⟨Fintype.card V, rfl⟩
  rw [hcard] at hn hore ⊢
  suffices h : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (⊤ : SimpleGraph V).edgeFinset.card - H.edgeFinset.card ≤ m →
      (∀ x y : V, x ≠ y → ¬ H.Adj x y → n + 1 ≤ H.degree x + H.degree y) →
      ∀ u v : V, u ≠ v → HasPath H u v (n - 1) by
    exact h ((⊤ : SimpleGraph V).edgeFinset.card - G.edgeFinset.card) G le_rfl hore
  intro m
  induction m with
  | zero =>
    intro H _ hmiss _ u v huv
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he ⊢
        exact H.ne_of_adj he
    have heq : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have htop : H = ⊤ := by
      ext x y
      have := Finset.ext_iff.mp heq s(x, y)
      simpa [mem_edgeFinset, mem_edgeSet] using this
    rw [htop]
    let e0 : Fin (n - 1 + 1) ≃ V := (Fintype.equivFinOfCardEq (by omega : Fintype.card V = n - 1 + 1)).symm
    let e1 : Fin (n - 1 + 1) ≃ V := e0.trans (Equiv.swap (e0 0) u)
    have he10 : e1 0 = u := by simp [e1]
    have hne_swap : e1 (Fin.last (n - 1)) ≠ u := by
      rw [← he10]
      exact e1.injective.ne (by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)
    let e2 : Fin (n - 1 + 1) ≃ V := e1.trans (Equiv.swap (e1 (Fin.last (n - 1))) v)
    have he20 : e2 0 = u := by
      simp only [e2, Equiv.trans_apply, he10]
      exact Equiv.swap_apply_of_ne_of_ne hne_swap.symm huv
    have he2last : e2 (Fin.last (n - 1)) = v := by simp [e2]
    rw [← he20, ← he2last]
    apply hasPath_of_fin_adj e2 e2.injective
    intro i
    simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    intro h1
    have := congrArg Fin.val h1
    simp at this
  | succ m ih =>
    intro H _ hmiss hHore u v huv
    by_cases hall : ∀ x y : V, x ≠ y → H.Adj x y
    · have hedg : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj]
          exact ⟨fun h => H.ne_of_adj h, hall x y⟩
      exact ih H (by rw [hedg]; omega) hHore u v huv
    · push Not at hall
      obtain ⟨a, b, hab_ne, hnab⟩ := hall
      let H' := addEdge H a b
      have hcard' : H'.edgeFinset.card = H.edgeFinset.card + 1 :=
        card_edgeFinset_addEdge H hab_ne hnab
      have hle_top : H'.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
        apply Finset.card_le_card
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢
          exact H'.ne_of_adj he
      have hmiss' : (⊤ : SimpleGraph V).edgeFinset.card - H'.edgeFinset.card ≤ m := by omega
      have hHore' : ∀ x y : V, x ≠ y → ¬ H'.Adj x y → n + 1 ≤ H'.degree x + H'.degree y := by
        intro x y hxy hnxy
        have hnxyH : ¬ H.Adj x y := fun h => hnxy ((le_addEdge H a b) h)
        have h1 : H.degree x ≤ H'.degree x := degree_le_addEdge H a b x
        have h2 : H.degree y ≤ H'.degree y := degree_le_addEdge H a b y
        have := hHore x y hxy hnxyH
        omega
      have hp' := ih H' hmiss' hHore' u v huv
      obtain ⟨g0, hg0inj, hg0u, hg0v, hg0adj⟩ := exists_fin_of_hasPath hp'
      by_cases huses : ∀ i : Fin (n - 1), H.Adj (g0 i.castSucc) (g0 i.succ)
      · rw [← hg0u, ← hg0v]
        exact hasPath_of_fin_adj g0 hg0inj huses
      · push Not at huses
        obtain ⟨k, hk⟩ := huses
        have hgk := hg0adj k
        rw [adj_addEdge] at hgk
        rcases hgk with hH | ⟨hab_eq, _⟩
        · exact absurd hH hk
        have hpath_other : ∀ i : Fin (n - 1), i ≠ k → H.Adj (g0 i.castSucc) (g0 i.succ) := by
          intro i hik
          have hi := hg0adj i
          rw [adj_addEdge] at hi
          rcases hi with hH | ⟨hab2, _⟩
          · exact hH
          · exfalso
            have hne1 : i.castSucc ≠ k.castSucc := fun h => hik (Fin.ext (by have := congrArg Fin.val h; simpa using this))
            have hne2 : i.succ ≠ k.succ := fun h => hik (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            have hne3 : i.castSucc ≠ k.succ ∨ i.succ ≠ k.castSucc := by
              by_contra hboth; push Not at hboth
              have h1 := congrArg Fin.val hboth.1
              have h2 := congrArg Fin.val hboth.2
              simp at h1 h2; omega
            rcases hab_eq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hab2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
            · exact hne1 (hg0inj (ha2.trans ha1.symm))
            · rcases hne3 with h | h
              · exact h (hg0inj (ha2.trans hb1.symm))
              · exact h (hg0inj (hb2.trans ha1.symm))
            · rcases hne3 with h | h
              · exact h (hg0inj (ha2.trans hb1.symm))
              · exact h (hg0inj (hb2.trans ha1.symm))
            · exact hne1 (hg0inj (ha2.trans ha1.symm))
        let g : Fin n → V := fun j => g0 ⟨j.val, by omega⟩
        have hginj : Function.Injective g := fun x y hxy =>
          Fin.ext (Fin.mk.inj (hg0inj hxy))
        have hgu : g ⟨0, by omega⟩ = u := hg0u
        have hgv : g ⟨n - 1, by omega⟩ = v := by
          dsimp only [g]
          have hlast : (⟨n - 1, by omega⟩ : Fin (n - 1 + 1)) = Fin.last (n - 1) :=
            Fin.ext (by simp [Fin.last])
          rw [hlast]; exact hg0v
        have hpath_g : ∀ i : Fin (n - 1), i ≠ k →
            H.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) := fun i hik => hpath_other i hik
        rw [← hgu, ← hgv]
        rcases hab_eq with ⟨hga, hgb⟩ | ⟨hgb, hga⟩
        · exact hamPath_of_addEdge_ore hcard hn (hHore a b hab_ne hnab) g hginj k hga hgb hpath_g
        · exact hamPath_of_addEdge_ore hcard hn
            (by rw [add_comm (H.degree b) (H.degree a)]; exact hHore a b hab_ne hnab) g hginj k hgb hga hpath_g

end GraphLib


/-
# Shared Classical Extremal Cycle Backbone — Part 2: Williamson (1977) Panconnectivity

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
  Williamson (1977): If `G` is a simple graph on `n >= 4` vertices with
  `forall v, (n + 1) / 2 + 1 <= G.degree v`, then for every `u != v` and every `L`
  with `2 <= L <= n - 1`, `HasPath G u v L`.

Proof uses ONLY `ore_hamilton_connected` (from `DiracBondy`) and elementary Finset
combinatorics (`indep_interval_card_le`, `indep_odd_max_eq_evens`, `forbidden_shift_sum_le`).
-/

namespace GraphLib

open SimpleGraph Finset

/- ### Section 1: Elementary Independent-Set Lemmas on Intervals -/

/-- A subset `S ⊆ Ico a b` with no consecutive integers has `|S| <= (b - a + 1) / 2`. -/
theorem indep_interval_card_le :
    ∀ (d a b : ℕ) (S : Finset ℕ),
      b - a ≤ d → S ⊆ Finset.Ico a b →
      (∀ x ∈ S, x + 1 ∉ S) →
      S.card ≤ (b - a + 1) / 2 := by
  intro d
  induction d with
  | zero =>
    intro a b S hle hsub _
    have hempty : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have h1 := Finset.mem_Ico.mp (hsub hx)
      omega
    rw [hempty]; simp
  | succ d ih =>
    intro a b S hle hsub hind
    by_cases hab : b ≤ a
    · have hempty : S = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have h1 := Finset.mem_Ico.mp (hsub hx); omega
      rw [hempty]; simp
    by_cases hba1 : b = a + 1
    · have hcard : S.card ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    -- b >= a + 2: split off {a, a + 1}
    let S' : Finset ℕ := S.filter (fun x => a + 2 ≤ x)
    have hsub' : S' ⊆ Finset.Ico (a + 2) b := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := Finset.mem_Ico.mp (hsub hx.1)
      exact Finset.mem_Ico.mpr ⟨hx.2, h1.2⟩
    have hind' : ∀ x ∈ S', x + 1 ∉ S' := by
      intro x hx hx1
      exact hind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hba2 : a + 2 ≤ b := by omega
    have hih : S'.card ≤ (b - (a + 2) + 1) / 2 := ih (a + 2) b S' (by omega) hsub' hind'
    have hsplit : S = S' ∪ S.filter (fun x => x < a + 2) := by
      ext x; simp only [S', Finset.mem_union, Finset.mem_filter]; by_cases h : a + 2 ≤ x <;> simp [h, show x < a + 2 ↔ ¬ (a + 2 ≤ x) by omega]
    have hsmall : (S.filter (fun x => x < a + 2)).card ≤ 1 := by
      by_contra hgt
      have h1 : 1 < (S.filter (fun x => x < a + 2)).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hxI := Finset.mem_Ico.mp (hsub hxS)
      have hyI := Finset.mem_Ico.mp (hsub hyS)
      have hxlt := (Finset.mem_filter.mp hx).2
      have hylt := (Finset.mem_filter.mp hy).2
      by_cases hxa : x = a
      · have hya : y = a + 1 := by omega
        rw [hxa] at hxS; rw [hya] at hyS
        exact hind a hxS hyS
      · have hya : y = a := by omega
        have hxa1 : x = a + 1 := by omega
        rw [hya] at hyS; rw [hxa1] at hxS
        exact hind a hyS hxS
    have hle_sum : S.card ≤ S'.card + (S.filter (fun x => x < a + 2)).card := by
      calc S.card = (S' ∪ S.filter (fun x => x < a + 2)).card := congrArg Finset.card hsplit
        _ ≤ S'.card + (S.filter (fun x => x < a + 2)).card := Finset.card_union_le _ _
    omega

/-- If `S ⊆ range (2*a + 1)` has no consecutive elements and `|S| = a + 1`, then every
even integer `2*j` (`j <= a`) lies in `S`. -/
theorem indep_odd_max_evens :
    ∀ (a : ℕ) (S : Finset ℕ),
      S ⊆ Finset.range (2 * a + 1) →
      (∀ x ∈ S, x + 1 ∉ S) →
      S.card = a + 1 →
      ∀ j : ℕ, j ≤ a → 2 * j ∈ S := by
  intro a
  induction a with
  | zero =>
    intro S hsub _ hcard j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hsub1 : S ⊆ {0} := by
      intro x hx; have := Finset.mem_range.mp (hsub hx); simp; omega
    have heq : S = {0} := Finset.eq_of_subset_of_card_le hsub1 (by simp [hcard])
    rw [heq]; simp
  | succ a ih =>
    intro S hsub hind hcard j hj
    -- First show 2*(a+1) ∈ S (otherwise S ⊆ range (2*a+2) has size <= a+1, contradiction!)
    have htop : 2 * (a + 1) ∈ S := by
      by_contra hnot
      have hsub1 : S ⊆ Finset.Ico 0 (2 * a + 2) := by
        intro x hx
        have h1 := Finset.mem_range.mp (hsub hx)
        have hne : x ≠ 2 * (a + 1) := fun h => hnot (h ▸ hx)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
      have hle := indep_interval_card_le (2 * a + 2) 0 (2 * a + 2) S le_rfl hsub1 hind
      omega
    by_cases hjeq : j = a + 1
    · rw [hjeq]; exact htop
    have hnot_prev : 2 * a + 1 ∉ S := by
      intro hmem
      exact hind (2 * a + 1) hmem (by simpa [show 2 * a + 1 + 1 = 2 * (a + 1) by omega] using htop)
    let S' := S.erase (2 * (a + 1))
    have hsub' : S' ⊆ Finset.range (2 * a + 1) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have h1 := Finset.mem_range.mp (hsub hx.2)
      have h2 : x ≠ 2 * a + 1 := fun h => hnot_prev (h ▸ hx.2)
      exact Finset.mem_range.mpr (by omega)
    have hind' : ∀ x ∈ S', x + 1 ∉ S' := by
      intro x hx hx1
      exact hind x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hx1)
    have hcard' : S'.card = a + 1 := by
      rw [Finset.card_erase_of_mem htop, hcard]; omega
    exact Finset.mem_of_mem_erase (ih S' hsub' hind' hcard' j (by omega))

/-- Forbidden-Shift Sum Lemma: If `A, B ⊆ range L` are nonempty, have no consecutive elements,
and forbid every `|x - y| ∈ [2, r]` (`3 <= r`, `r + 1 <= L`), then `|A| + |B| <= L - r + 2`. -/
theorem forbidden_shift_sum_le {L r : ℕ} (hr : 3 ≤ r) (hrL : r + 1 ≤ L)
    (A B : Finset ℕ) (hAsub : A ⊆ Finset.range L) (hBsub : B ⊆ Finset.range L)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAind : ∀ x ∈ A, x + 1 ∉ A) (hBind : ∀ y ∈ B, y + 1 ∉ B)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, ¬ (2 ≤ Int.natAbs ((x : ℤ) - y) ∧ Int.natAbs ((x : ℤ) - y) ≤ r)) :
    A.card + B.card ≤ L - r + 2 := by
  -- Helper: symmetric bound when min A <= min B
  suffices hsym : ∀ (P Q : Finset ℕ),
      P ⊆ Finset.range L → Q ⊆ Finset.range L →
      (hPne : P.Nonempty) → (hQne : Q.Nonempty) →
      (∀ x ∈ P, x + 1 ∉ P) → (∀ y ∈ Q, y + 1 ∉ Q) →
      (∀ x ∈ P, ∀ y ∈ Q, ¬ (2 ≤ Int.natAbs ((x : ℤ) - y) ∧ Int.natAbs ((x : ℤ) - y) ≤ r)) →
      P.min' hPne ≤ Q.min' hQne →
      P.card + Q.card ≤ L - r + 2 by
    by_cases hle : A.min' hAne ≤ B.min' hBne
    · exact hsym A B hAsub hBsub hAne hBne hAind hBind hforb hle
    · rw [add_comm]
      apply hsym B A hBsub hAsub hBne hAne hBind hAind _ (by omega)
      intro y hy x hx
      have h1 := hforb x hx y hy
      rwa [show Int.natAbs ((y : ℤ) - x) = Int.natAbs ((x : ℤ) - y) by
        rw [← Int.natAbs_neg]; congr 1; ring]
  intro P Q hPsub hQsub hPne hQne hPind hQind hPQ hmin_le
  set p0 := P.min' hPne
  set q0 := Q.min' hQne
  have hp0P : p0 ∈ P := Finset.min'_mem P hPne
  have hq0Q : q0 ∈ Q := Finset.min'_mem Q hQne
  have hp0L : p0 < L := Finset.mem_range.mp (hPsub hp0P)
  have hq0L : q0 < L := Finset.mem_range.mp (hQsub hq0Q)
  have hPQ_forb : ∀ x ∈ P, ∀ y ∈ Q,
      (x ≤ y → y - x < 2 ∨ r < y - x) ∧ (y ≤ x → x - y < 2 ∨ r < x - y) := by
    intro x hx y hy
    have h := hPQ x hx y hy
    constructor
    · intro hxy
      have habs : Int.natAbs ((x : ℤ) - y) = y - x := by omega
      rw [habs] at h; omega
    · intro hyx
      have habs : Int.natAbs ((x : ℤ) - y) = x - y := by omega
      rw [habs] at h; omega
  -- Case 1: q0 = p0
  by_cases hc1 : q0 = p0
  · -- On [0, p0 + r], P ∩ [0, p0 + r] = {p0} and Q ∩ [0, p0 + r] = {p0}
    let Ptail := P.filter (fun x => p0 + r + 1 ≤ x)
    let Qtail := Q.filter (fun y => p0 + r + 1 ≤ y)
    have hPsplit : P ⊆ insert p0 Ptail := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_filter]
      have hge : p0 ≤ x := Finset.min'_le P x hx
      by_cases hx0 : x = p0
      · exact Or.inl hx0
      · right; refine ⟨hx, ?_⟩
        have hne1 : x ≠ p0 + 1 := fun h => hPind p0 hp0P (h ▸ hx)
        have h2 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
        omega
    have hQsplit : Q ⊆ insert p0 Qtail := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_filter]
      have hge : q0 ≤ y := Finset.min'_le Q y hy
      by_cases hy0 : y = p0
      · exact Or.inl hy0
      · right; refine ⟨hy, ?_⟩
        have hne1 : y ≠ p0 + 1 := fun h => hQind q0 hq0Q (by rw [hc1, ← h]; exact hy)
        have h2 := (hPQ_forb p0 hp0P y hy).1 (by omega)
        omega
    have hPt : Ptail.card ≤ (L - (p0 + r + 1) + 1) / 2 := by
      apply indep_interval_card_le L (p0 + r + 1) L Ptail (by omega)
      · intro x hx; rw [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
      · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hQt : Qtail.card ≤ (L - (p0 + r + 1) + 1) / 2 := by
      apply indep_interval_card_le L (p0 + r + 1) L Qtail (by omega)
      · intro y hy; rw [Finset.mem_filter] at hy
        exact Finset.mem_Ico.mpr ⟨hy.2, Finset.mem_range.mp (hQsub hy.1)⟩
      · intro y hy hy1; exact hQind y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy1).1
    have hPcard : P.card ≤ 1 + Ptail.card :=
      (Finset.card_le_card hPsplit).trans (Finset.card_insert_le _ _) |> fun h => by omega
    have hQcard : Q.card ≤ 1 + Qtail.card :=
      (Finset.card_le_card hQsplit).trans (Finset.card_insert_le _ _) |> fun h => by omega
    omega
  -- Case 2: p0 < q0; let a* = max (P ∩ [0, q0 - 1])
  have hp0_lt_q0 : p0 < q0 := by omega
  let Ppre := P.filter (fun x => x < q0)
  have hPpre_ne : Ppre.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0P, hp0_lt_q0⟩⟩
  set a := Ppre.max' hPpre_ne
  have ha_mem : a ∈ Ppre := Finset.max'_mem Ppre hPpre_ne
  have haP : a ∈ P := (Finset.mem_filter.mp ha_mem).1
  have ha_lt : a < q0 := (Finset.mem_filter.mp ha_mem).2
  -- Subcase 2a: q0 = a + 1
  by_cases hc2 : q0 = a + 1
  · -- Check whether a + r + 1 <= L or L <= a + r
    by_cases htail_ok : a + r + 1 ≤ L
    · -- Q ∩ [0, a + r] = {a + 1}; P ∩ [a, a + r + 1] ⊆ {a, a + 2};
      -- P ∩ [0, a - 2] has <= a / 2; tails Q on [a+r+1, L) and P on [a+r+2, L) sum to <= L - a - r - 1!
      let Pleft := P.filter (fun x => x < a)
      let Pright := P.filter (fun x => a + r + 2 ≤ x)
      let Qright := Q.filter (fun y => a + r + 1 ≤ y)
      have hPsub_all : P ⊆ Pleft ∪ ({a, a + 2} : Finset ℕ) ∪ Pright := by
        intro x hx
        simp only [Pleft, Pright, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h1 : x < a
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : x = a
          · exact Or.inl (Or.inr (Or.inl h2))
          · by_cases h3 : x = a + 2
            · exact Or.inl (Or.inr (Or.inr h3))
            · right; refine ⟨hx, ?_⟩
              have hne1 : x ≠ a + 1 := fun h => hPind a haP (h ▸ hx)
              have h4 := (hPQ_forb x hx q0 hq0Q).1
              have h5 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
              omega
      have hQsub_all : Q ⊆ insert q0 Qright := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_filter]
        have hge : q0 ≤ y := Finset.min'_le Q y hy
        by_cases hy0 : y = q0
        · exact Or.inl hy0
        · right; refine ⟨hy, ?_⟩
          have h2 := (hPQ_forb a haP y hy).1 (by omega)
          omega
      -- Note a - 1 ∉ Pleft since a ∈ P and hPind! So Pleft ⊆ Ico 0 (a - 1)
      have hPl : Pleft.card ≤ a / 2 := by
        by_cases ha0 : a = 0
        · have hempty : Pleft = ∅ := by
            ext x; simp only [Pleft, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
          rw [hempty]; simp
        · have hsub : Pleft ⊆ Finset.Ico 0 (a - 1) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            have hne : x ≠ a - 1 := by
              intro h; apply hPind x hx.1; convert haP using 1; omega
            exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
          have h1 := indep_interval_card_le (a - 1) 0 (a - 1) Pleft le_rfl hsub
            (fun x hx hx1 => hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1)
          omega
      have hPr : Pright.card ≤ (L - (a + r + 2) + 1) / 2 := by
        apply indep_interval_card_le L (a + r + 2) L Pright (by omega)
        · intro x hx; rw [Finset.mem_filter] at hx
          exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
        · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
      have hQr : Qright.card ≤ (L - (a + r + 1) + 1) / 2 := by
        apply indep_interval_card_le L (a + r + 1) L Qright (by omega)
        · intro y hy; rw [Finset.mem_filter] at hy
          exact Finset.mem_Ico.mpr ⟨hy.2, Finset.mem_range.mp (hQsub hy.1)⟩
        · intro y hy hy1; exact hQind y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy1).1
      have hPcard : P.card ≤ Pleft.card + 2 + Pright.card := by
        have h1 := Finset.card_le_card hPsub_all
        have h2 := Finset.card_union_le (Pleft ∪ ({a, a + 2} : Finset ℕ)) Pright
        have h3 := Finset.card_union_le Pleft ({a, a + 2} : Finset ℕ)
        have h4 : ({a, a + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      have hQcard : Q.card ≤ 1 + Qright.card := by
        have h1 := (Finset.card_le_card hQsub_all).trans (Finset.card_insert_le _ _)
        omega
      omega
    · -- L <= a + r: Q = {q0} (card 1), and P avoids [a + 1 - r, a - 1] and [a + 3, L - 1]!
      have hQeq : Q ⊆ {q0} := by
        intro y hy
        rw [Finset.mem_singleton]
        have hge : q0 ≤ y := Finset.min'_le Q y hy
        have hyL : y < L := Finset.mem_range.mp (hQsub hy)
        by_contra hne
        have h2 := (hPQ_forb a haP y hy).1 (by omega)
        omega
      have hQcard : Q.card ≤ 1 := (Finset.card_le_card hQeq).trans (by simp)
      let Pfar := P.filter (fun x => x + r ≤ a)
      have hPsub_all : P ⊆ Pfar ∪ ({a, a + 2} : Finset ℕ) := by
        intro x hx
        simp only [Pfar, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        have hxL : x < L := Finset.mem_range.mp (hPsub hx)
        by_cases h1 : x + r ≤ a
        · exact Or.inl ⟨hx, h1⟩
        · by_cases h2 : x = a
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : x = a + 2
            · exact Or.inr (Or.inr h3)
            · exfalso
              have hne1 : x ≠ a + 1 := fun h => hPind a haP (h ▸ hx)
              by_cases hlt : x < q0
              · have h4 := (hPQ_forb x hx q0 hq0Q).1 (by omega)
                omega
              · have h4 := (hPQ_forb x hx q0 hq0Q).2 (by omega)
                omega
      have hPfar_card : Pfar.card ≤ a + 1 - r := by
        by_cases har : a < r
        · have hempty : Pfar = ∅ := by
            ext x; simp only [Pfar, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
          rw [hempty]; simp
        · have hsub : Pfar ⊆ Finset.range (a + 1 - r) := by
            intro x hx; rw [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr (by omega)
          exact (Finset.card_le_card hsub).trans (by simp)
      have hPcard : P.card ≤ Pfar.card + 2 := by
        have h1 := (Finset.card_le_card hPsub_all).trans (Finset.card_union_le _ _)
        have h2 : ({a, a + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        omega
      omega
  · -- Subcase 2b: q0 >= a + 2, hence q0 >= a + r + 1!
    have hgap : a + r + 1 ≤ q0 := by
      have h1 := (hPQ_forb a haP q0 hq0Q).1 (by omega)
      omega
    -- P ∩ [0, q0 - 1] ⊆ [0, a] (size <= a + 1); Q ∩ [0, q0 - 1] = ∅;
    -- on [q0, L - 1], P and Q each have <= (L - q0 + 1) / 2!
    let Pleft := P.filter (fun x => x < q0)
    let Pright := P.filter (fun x => q0 ≤ x)
    have hPsplit : P = Pleft ∪ Pright := by
      ext x; simp only [Pleft, Pright, Finset.mem_union, Finset.mem_filter]; by_cases h : x < q0 <;> simp [h, show q0 ≤ x ↔ ¬ (x < q0) by omega]
    have hPl : Pleft.card ≤ a + 1 := by
      have hsub : Pleft ⊆ Finset.range (a + 1) := by
        intro x hx
        have hle : x ≤ a := Finset.le_max' Ppre x hx
        exact Finset.mem_range.mpr (by omega)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hPr : Pright.card ≤ (L - q0 + 1) / 2 := by
      apply indep_interval_card_le L q0 L Pright (Nat.sub_le L q0)
      · intro x hx; rw [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, Finset.mem_range.mp (hPsub hx.1)⟩
      · intro x hx hx1; exact hPind x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1
    have hQr : Q.card ≤ (L - q0 + 1) / 2 := by
      apply indep_interval_card_le L q0 L Q (Nat.sub_le L q0)
      · intro y hy
        exact Finset.mem_Ico.mpr ⟨Finset.min'_le Q y hy, Finset.mem_range.mp (hQsub hy)⟩
      · exact hQind
    have hPcard : P.card ≤ Pleft.card + Pright.card := by
      calc P.card = (Pleft ∪ Pright).card := by rw [hPsplit]
        _ ≤ Pleft.card + Pright.card := Finset.card_union_le _ _
    have hq_le : q0 ≤ L := by omega
    omega

/- ### Section 2: Path Surgery Helpers -/

/-- Replace the subpath `f i .. f (i + s + 1)` of a `u`-`v` path `f : Fin L -> V` by a disjoint
path `q : Fin (s + 1) -> V` (length `s`), producing a `u`-`v` path of length `L`. -/
theorem hasPath_replace_subpath {V : Type*} {G : SimpleGraph V} {u v : V} {L s : ℕ}
    (hL : 2 ≤ L)
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hf0 : f ⟨0, by omega⟩ = u) (hflast : f ⟨L - 1, by omega⟩ = v)
    (hfadj : ∀ j : Fin (L - 1), G.Adj (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩))
    (q : Fin (s + 1) → V) (hqinj : Function.Injective q)
    (hdisj : ∀ a : Fin (s + 1), ∀ b : Fin L, q a ≠ f b)
    (i : ℕ) (hi : i + s + 1 < L)
    (hleft : G.Adj (f ⟨i, by omega⟩) (q ⟨0, by omega⟩))
    (hright : G.Adj (q ⟨s, by omega⟩) (f ⟨i + s + 1, hi⟩))
    (hqadj : ∀ j : Fin s, G.Adj (q ⟨j.val, by omega⟩) (q ⟨j.val + 1, by omega⟩)) :
    HasPath G u v L := by
  let g : Fin (L + 1) → V := fun t =>
    if h1 : t.val ≤ i then f ⟨t.val, by omega⟩
    else if h2 : t.val ≤ i + s + 1 then q ⟨t.val - (i + 1), by omega⟩
    else f ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by
    dsimp only [g]; rw [dif_pos (by simp)]; exact hf0
  have hglast : g (Fin.last L) = v := by
    dsimp only [g]
    have h1 : ¬ ((Fin.last L).val ≤ i) := by simp [Fin.last]; omega
    have h2 : ¬ ((Fin.last L).val ≤ i + s + 1) := by simp [Fin.last]; omega
    rw [dif_neg h1, dif_neg h2]
    simpa [Fin.last] using hflast
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [g] at hab
    split_ifs at hab with ha1 hb1 hb2 ha2 hb1' hb2' hb1'' hb2''
    · exact Fin.ext (Fin.mk.inj (hfinj hab))
    · exact absurd hab.symm (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); omega
    · exact absurd hab (hdisj _ _)
    · have := Fin.mk.inj (hqinj hab); exact Fin.ext (by omega)
    · exact absurd hab (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); omega
    · exact absurd hab.symm (hdisj _ _)
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    have htc : t.castSucc.val = t.val := rfl
    have hts : t.succ.val = t.val + 1 := rfl
    by_cases h1 : t.val < i
    · rw [dif_pos (by omega), dif_pos (by omega)]
      exact hfadj ⟨t.val, by omega⟩
    · by_cases h2 : t.val = i
      · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have heq1 : (⟨t.castSucc.val, by omega⟩ : Fin L) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨t.succ.val - (i + 1), by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact hleft
      · by_cases h3 : t.val < i + s + 1
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have heq1 : (⟨t.castSucc.val - (i + 1), by omega⟩ : Fin (s + 1)) =
              ⟨t.val - (i + 1), by omega⟩ := rfl
          have heq2 : (⟨t.succ.val - (i + 1), by omega⟩ : Fin (s + 1)) =
              ⟨(t.val - (i + 1)) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1, heq2]
          exact hqadj ⟨t.val - (i + 1), by omega⟩
        · by_cases h4 : t.val = i + s + 1
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
            have heq1 : (⟨t.castSucc.val - (i + 1), by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin L) = ⟨i + s + 1, hi⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1, heq2]; exact hright
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            have heq1 : (⟨t.castSucc.val - 1, by omega⟩ : Fin L) = ⟨t.val - 1, by omega⟩ := rfl
            have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin L) = ⟨(t.val - 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1, heq2]
            exact hfadj ⟨t.val - 1, by omega⟩

/-- Extend a path inside a subset disjoint from `{u, v}` by attaching `u` at the start and `v` at the end. -/
theorem hasPath_extend_ends {V : Type*} {G : SimpleGraph V} {u v a b : V} {s : ℕ}
    (huv : u ≠ v) (q : Fin (s + 1) → V) (hqinj : Function.Injective q)
    (hq0 : q 0 = a) (hqlast : q (Fin.last s) = b)
    (hqadj : ∀ j : Fin s, G.Adj (q j.castSucc) (q j.succ))
    (hnotu : ∀ j, q j ≠ u) (hnotv : ∀ j, q j ≠ v)
    (hua : G.Adj u a) (hbv : G.Adj b v) :
    HasPath G u v (s + 2) := by
  let g : Fin (s + 2 + 1) → V := fun t =>
    if h0 : t.val = 0 then u
    else if hlast : t.val = s + 2 then v
    else q ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by dsimp only [g]; rw [dif_pos (by simp)]
  have hglast : g (Fin.last (s + 2)) = v := by
    dsimp only [g]; rw [dif_neg (by simp [Fin.last]), dif_pos (by simp [Fin.last])]
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [g] at hxy
    split_ifs at hxy with hx0 hy0 hyl hy0' hyl' hxlast hy0'' hyl''
    · exact Fin.ext (by omega)
    · exact absurd hxy huv
    · exact absurd hxy.symm (hnotu _)
    · exact absurd hxy.symm huv
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hnotv _)
    · exact absurd hxy (hnotu _)
    · exact absurd hxy (hnotv _)
    · have := Fin.mk.inj (hqinj hxy); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    by_cases ht0 : t.val = 0
    · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ]),
        dif_neg (by simp [Fin.succ]; omega)]
      have heq : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp [Fin.succ, ht0])
      rw [heq, hq0]; exact hua
    · by_cases htlast : t.val = s + 1
      · rw [dif_neg (by simp [ht0]), dif_neg (by simp; omega),
          dif_neg (by simp [Fin.succ]), dif_pos (by simp [Fin.succ, htlast])]
        have heq : (⟨t.castSucc.val - 1, by simp; omega⟩ : Fin (s + 1)) = Fin.last s :=
          Fin.ext (by simp [Fin.last, htlast])
        rw [heq, hqlast]; exact hbv
      · rw [dif_neg (by simp [ht0]), dif_neg (by simp; omega),
          dif_neg (by simp [Fin.succ]), dif_neg (by simp [Fin.succ]; omega)]
        have heq1 : (⟨t.castSucc.val - 1, by simp; omega⟩ : Fin (s + 1)) =
            (⟨t.val - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
        have heq2 : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (s + 1)) =
            (⟨t.val - 1, by omega⟩ : Fin s).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩

/-- Lift a `HasPath` from an induced subgraph `G.induce S` to `G`. -/
theorem hasPath_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} {L : ℕ} (hp : HasPath (G.induce S) u v L) :
    HasPath G u.val v.val L := by
  obtain ⟨f, hfinj, hf0, hflast, hfadj⟩ := exists_fin_of_hasPath hp
  rw [← hf0, ← hflast]
  exact hasPath_of_fin_adj (fun i => (f i).val) (Subtype.val_injective.comp hfinj) hfadj

/-- Prepend a single vertex `u` to a path `a -> v` avoiding `u`. -/
theorem hasPath_cons_left {V : Type*} {G : SimpleGraph V} {u a v : V} {L : ℕ}
    (hua : G.Adj u a) (hp : HasPath G a v L)
    (q : Fin (L + 1) → V) (hqinj : Function.Injective q)
    (hq0 : q 0 = a) (hqlast : q (Fin.last L) = v)
    (hqadj : ∀ j : Fin L, G.Adj (q j.castSucc) (q j.succ))
    (hnotu : ∀ j, q j ≠ u) :
    HasPath G u v (L + 1) := by
  let _ := hp
  let g : Fin (L + 1 + 1) → V := fun t =>
    if h0 : t.val = 0 then u else q ⟨t.val - 1, by omega⟩
  have hg0 : g 0 = u := by dsimp only [g]; rw [dif_pos (by simp)]
  have hglast : g (Fin.last (L + 1)) = v := by
    dsimp only [g]; rw [dif_neg (by simp [Fin.last])]
    have heq : (⟨(Fin.last (L + 1)).val - 1, by omega⟩ : Fin (L + 1)) = Fin.last L :=
      Fin.ext (by simp [Fin.last])
    rw [heq]; exact hqlast
  rw [← hg0, ← hglast]
  apply hasPath_of_fin_adj g
  · intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    dsimp only [g] at hxy
    split_ifs at hxy with hx0 hy0 hy0'
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hnotu _)
    · exact absurd hxy (hnotu _)
    · have := Fin.mk.inj (hqinj hxy); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    dsimp only [g]
    by_cases ht0 : t.val = 0
    · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ])]
      have heq : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (L + 1)) = 0 := Fin.ext (by simp [Fin.succ, ht0])
      rw [heq, hq0]; exact hua
    · rw [dif_neg (by simp [ht0]), dif_neg (by simp [Fin.succ])]
      have heq1 : (⟨t.castSucc.val - 1, by simp⟩ : Fin (L + 1)) =
          (⟨t.val - 1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
      have heq2 : (⟨t.succ.val - 1, by simp [Fin.succ]; omega⟩ : Fin (L + 1)) =
          (⟨t.val - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
      rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩

/-- Helper: degree of `x ∈ S` in `G.induce S` equals `(G.neighborFinset x ∩ S).card`. -/
theorem card_subtype_mem_finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card {x : V // x ∈ (S : Set V)} = S.card := by
  simp [Fintype.card_coe]

theorem degree_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (x : {v : V // v ∈ (S : Set V)}) :
    (G.induce (S : Set V)).degree x = (G.neighborFinset x.val ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hy, y.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro y hy
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
    refine ⟨⟨y, hy.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy.1, rfl⟩

/- ### Section 3: Williamson (1977) Panconnectivity Theorem -/

/-- Williamson theorem (1977): Every finite simple graph `G` of order `n >= 4` with
minimum degree `delta(G) >= (n + 1) / 2 + 1` (i.e. `>= (n + 2) / 2`) is panconnected:
for every `u != v` and every `L` with `2 <= L <= n - 1`, `HasPath G u v L`. -/
theorem williamson_panconnected :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 4 ≤ n →
      (∀ v : V, (n + 1) / 2 + 1 ≤ G.degree v) →
      ∀ u v : V, u ≠ v → ∀ L : ℕ, 2 ≤ L → L ≤ n - 1 → HasPath G u v L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn hdeg u v huv
    -- Helper: length 2
    have hL2 : HasPath G u v 2 := by
      have hu := hdeg u
      have hv := hdeg v
      have hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hsum := Finset.card_union_of_disjoint hdisj
        have hle : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ n := by
          calc (G.neighborFinset u ∪ G.neighborFinset v).card ≤ (Finset.univ : Finset V).card :=
              Finset.card_le_univ _
            _ = n := by simp [hcard]
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hsum
        omega
      obtain ⟨w, hw⟩ := hinter
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      have hwu : w ≠ u := (G.ne_of_adj hw.1).symm
      have hwv : w ≠ v := (G.ne_of_adj hw.2).symm
      let f : Fin 3 → V := ![u, w, v]
      have hf0 : f 0 = u := rfl
      have hf2 : f (Fin.last 2) = v := rfl
      rw [← hf0, ← hf2]
      apply hasPath_of_fin_adj f
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact absurd hab hwu.symm
        · exact absurd hab huv
        · exact absurd hab hwu
        · exact absurd hab hwv
        · exact absurd hab huv.symm
        · exact absurd hab hwv.symm
      · intro i; fin_cases i
        · exact hw.1
        · exact hw.2.symm
    -- Helper: length 3
    have hL3 : HasPath G u v 3 := by
      have hu := hdeg u
      have hne_x : ((G.neighborFinset u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 : (G.neighborFinset u).card - 1 ≤ ((G.neighborFinset u).erase v).card :=
          Finset.pred_card_le_card_erase
        rw [hempty, Finset.card_empty, SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
      obtain ⟨x, hx⟩ := hne_x
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
      have hxu : x ≠ u := (G.ne_of_adj hx.2).symm
      have hxv : x ≠ v := hx.1
      have hxdeg := hdeg x
      have hvdeg := hdeg v
      have hinter : ((G.neighborFinset x ∩ G.neighborFinset v).erase u).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hcard_inter : (G.neighborFinset x ∩ G.neighborFinset v).card ≤ 1 := by
          have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset x ∩ G.neighborFinset v) (a := u)
          rw [hempty, Finset.card_empty] at h1; omega
        have hiu := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset v)
        have hle : (G.neighborFinset x ∪ G.neighborFinset v).card ≤ n := by
          calc (G.neighborFinset x ∪ G.neighborFinset v).card ≤ (Finset.univ : Finset V).card :=
              Finset.card_le_univ _
            _ = n := by simp [hcard]
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hiu
        omega
      obtain ⟨y, hy⟩ := hinter
      rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinset] at hy
      have hyu : y ≠ u := hy.1
      have hyx : y ≠ x := (G.ne_of_adj hy.2.1).symm
      have hyv : y ≠ v := (G.ne_of_adj hy.2.2).symm
      let f : Fin 4 → V := ![u, x, y, v]
      have hf0 : f 0 = u := rfl
      have hf3 : f (Fin.last 3) = v := rfl
      rw [← hf0, ← hf3]
      apply hasPath_of_fin_adj f
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact absurd hab hxu.symm
        · exact absurd hab hyu.symm
        · exact absurd hab huv
        · exact absurd hab hxu
        · exact absurd hab hyx.symm
        · exact absurd hab hxv
        · exact absurd hab hyu
        · exact absurd hab hyx
        · exact absurd hab hyv
        · exact absurd hab huv.symm
        · exact absurd hab hxv.symm
        · exact absurd hab hyv.symm
      · intro i; fin_cases i
        · exact hx.2
        · exact hy.2.1
        · exact hy.2.2.symm
    -- Helper: length n - 1 by Ore Hamilton-connected
    have hLmax : HasPath G u v (n - 1) := by
      have := ore_hamilton_connected G (by omega) (fun x y _ _ => by
        have hx := hdeg x; have hy := hdeg y; omega) u v huv
      rwa [hcard] at this
    -- Base n = 4
    by_cases hn4 : n = 4
    · intro L hL2_le hL_le
      have hcases : L = 2 ∨ L = 3 := by omega
      rcases hcases with rfl | rfl
      · exact hL2
      · exact hL3
    -- Odd n >= 5: delete any w ∉ {u, v} and apply IH!
    by_cases hodd : Odd n
    · intro L hL2_le hL_le
      by_cases hLeq : L = n - 1
      · rw [hLeq]; exact hLmax
      have hex_w : ((Finset.univ.erase u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase u) (a := v)
        have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset V)) (a := u)
        rw [hempty, Finset.card_empty] at h1
        rw [Finset.card_univ, hcard] at h2
        omega
      obtain ⟨w, hw⟩ := hex_w
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      classical
      let S : Finset V := Finset.univ.erase w
      have hScard : Fintype.card {x : V // x ∈ (S : Set V)} = n - 1 := by
        rw [card_subtype_mem_finset S]; simp [S, hcard]
      have hSdeg : ∀ x : {x : V // x ∈ (S : Set V)},
          ((n - 1) + 1) / 2 + 1 ≤ (G.induce (S : Set V)).degree x := by
        intro x
        rw [degree_induce_eq G S x]
        have hsub : (G.neighborFinset x.val).erase w ⊆ G.neighborFinset x.val ∩ S := by
          intro y hy
          rw [Finset.mem_erase] at hy
          exact Finset.mem_inter.mpr ⟨hy.2, Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset x.val) (a := w)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
        have hxdeg := hdeg x.val
        obtain ⟨k, hk⟩ := hodd
        omega
      have huS : u ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.2.1.symm, Finset.mem_univ _⟩
      have hvS : v ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ _⟩
      have hpS := ih (n - 1) (by omega) (G.induce (S : Set V)) hScard (by omega) hSdeg
        ⟨u, huS⟩ ⟨v, hvS⟩ (fun h => huv (congrArg Subtype.val h)) L hL2_le (by omega)
      exact hasPath_of_induce hpS
    -- Even n = 2*k >= 6
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, hk⟩ := heven
    have hk3 : 3 ≤ k := by omega
    -- Also length n - 2 by deleting any w ∉ {u, v} and applying Ore-HC!
    have hLn2 : HasPath G u v (n - 2) := by
      have hex_w : ((Finset.univ.erase u).erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase u) (a := v)
        have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset V)) (a := u)
        rw [hempty, Finset.card_empty] at h1
        rw [Finset.card_univ, hcard] at h2
        omega
      obtain ⟨w, hw⟩ := hex_w
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      classical
      let S : Finset V := Finset.univ.erase w
      have hScard : Fintype.card {x : V // x ∈ (S : Set V)} = n - 1 := by
        rw [card_subtype_mem_finset S]; simp [S, hcard]
      have hSore : ∀ x y : {x : V // x ∈ (S : Set V)}, x ≠ y →
          ¬ (G.induce (S : Set V)).Adj x y →
          Fintype.card {x : V // x ∈ (S : Set V)} + 1 ≤
            (G.induce (S : Set V)).degree x + (G.induce (S : Set V)).degree y := by
        intro x y _ _
        rw [hScard, degree_induce_eq G S x, degree_induce_eq G S y]
        have hsub1 : (G.neighborFinset x.val).erase w ⊆ G.neighborFinset x.val ∩ S := by
          intro z hz; rw [Finset.mem_erase] at hz
          exact Finset.mem_inter.mpr ⟨hz.2, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩⟩
        have hsub2 : (G.neighborFinset y.val).erase w ⊆ G.neighborFinset y.val ∩ S := by
          intro z hz; rw [Finset.mem_erase] at hz
          exact Finset.mem_inter.mpr ⟨hz.2, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩⟩
        have h1 := (Finset.pred_card_le_card_erase (s := G.neighborFinset x.val) (a := w)).trans
          (Finset.card_le_card hsub1)
        have h2 := (Finset.pred_card_le_card_erase (s := G.neighborFinset y.val) (a := w)).trans
          (Finset.card_le_card hsub2)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
        have hxdeg := hdeg x.val; have hydeg := hdeg y.val
        omega
      have huS : u ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.2.1.symm, Finset.mem_univ _⟩
      have hvS : v ∈ (S : Set V) := Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ _⟩
      have hpS := ore_hamilton_connected (G.induce (S : Set V)) (by rw [hScard]; omega) hSore
        ⟨u, huS⟩ ⟨v, hvS⟩ (fun h => huv (congrArg Subtype.val h))
      rw [hScard, show n - 1 - 1 = n - 2 by omega] at hpS
      exact hasPath_of_induce hpS
    -- Upward induction on L from 2 to n - 1!
    intro L hL2_le hL_le
    induction L with
    | zero => omega
    | succ L' ihL =>
      set L := L' + 1
      by_cases hL_small : L = 2
      · rw [hL_small]; exact hL2
      by_cases hL_3 : L = 3
      · rw [hL_3]; exact hL3
      by_cases hL_top : L = n - 1
      · rw [hL_top]; exact hLmax
      by_cases hL_n2 : L = n - 2
      · rw [hL_n2]; exact hLn2
      -- Now 4 <= L <= n - 3 (so k >= 4, n >= 8)
      have hL4 : 4 ≤ L := by omega
      have hL_hi : L ≤ n - 3 := by omega
      have hprev : HasPath G u v (L - 1) := ihL (by omega) (by omega)
      obtain ⟨f0, hf0inj, hf0u, hf0v, hf0adj⟩ := exists_fin_of_hasPath hprev
      let f : Fin L → V := fun i => f0 ⟨i.val, by omega⟩
      have hfinj : Function.Injective f := fun a b hab => Fin.ext (Fin.mk.inj (hf0inj hab))
      have hfu : f ⟨0, by omega⟩ = u := hf0u
      have hfv : f ⟨L - 1, by omega⟩ = v := by
        dsimp only [f]
        have heq : (⟨L - 1, by omega⟩ : Fin (L - 1 + 1)) = Fin.last (L - 1) :=
          Fin.ext (by simp [Fin.last])
        rw [heq]; exact hf0v
      have hfadj : ∀ j : Fin (L - 1), G.Adj (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩) :=
        fun j => hf0adj j
      -- Suppose for contradiction ¬ HasPath G u v L
      by_contra hnoL
      let Pset : Finset V := Finset.univ.image f
      let R : Finset V := Finset.univ \ Pset
      have hPcard : Pset.card = L := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hRcard : R.card = n - L := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hPcard]
      set r := n - L
      have hr3 : 3 ≤ r := by omega
      have hPR_disj : ∀ z ∈ R, ∀ i : Fin L, z ≠ f i := by
        intro z hz i heq
        have hznot : z ∉ Pset := (Finset.mem_sdiff.mp hz).2
        exact hznot (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      -- Helper: indices on P adjacent to z
      let NP : V → Finset ℕ := fun z =>
        (Finset.range L).filter (fun i => ∃ hi : i < L, G.Adj z (f ⟨i, hi⟩))
      have hNP_card : ∀ z : V, (NP z).card = (G.neighborFinset z ∩ Pset).card := by
        intro z
        apply Finset.card_bij (fun i hi =>
          let hlt : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          f ⟨i, hlt⟩)
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          obtain ⟨hlt, hadj⟩ := hi.2
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj,
            Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
        · intro a _ b _ h; exact Fin.mk.inj (hfinj h)
        · intro y hy
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy.2
          refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ⟨i.isLt, hy.1⟩⟩, by simp⟩
      have hdeg_split : ∀ z : V, G.degree z = (NP z).card + (G.neighborFinset z ∩ R).card := by
        intro z
        rw [hNP_card z, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hpart : G.neighborFinset z = (G.neighborFinset z ∩ Pset) ∪ (G.neighborFinset z ∩ R) := by
          ext y; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
            true_and]; tauto
        have hdisj : Disjoint (G.neighborFinset z ∩ Pset) (G.neighborFinset z ∩ R) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
        exact (congrArg Finset.card hpart).trans (Finset.card_union_of_disjoint hdisj)
      -- Step 1: No z ∈ R has two consecutive neighbors on P!
      have hNP_ind : ∀ z ∈ R, ∀ i ∈ NP z, i + 1 ∉ NP z := by
        intro z hz i hi hi1
        rw [Finset.mem_filter, Finset.mem_range] at hi hi1
        obtain ⟨hi_lt, hadj1⟩ := hi.2
        obtain ⟨hi1_lt, hadj2⟩ := hi1.2
        apply hnoL
        exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
          (fun _ : Fin 1 => z) (fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega))
          (fun _ b => hPR_disj z hz b) i hi1_lt hadj1.symm hadj2 (fun j => Fin.elim0 j)
      have hNP_le : ∀ z ∈ R, (NP z).card ≤ (L + 1) / 2 := by
        intro z hz
        have hsub : NP z ⊆ Finset.Ico 0 L := by
          intro i hi; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
        have h1 := indep_interval_card_le L 0 L (NP z) (by omega) hsub (hNP_ind z hz)
        simpa using h1
      -- Helper: if a, b ∈ R have a path of length s inside R, then NP a and NP b forbid |x - y| = s + 1!
      have hforb_path : ∀ {s : ℕ} {a b : V} (ha : a ∈ R) (hb : b ∈ R),
          HasPath (G.induce (R : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ s →
          ∀ x ∈ NP a, ∀ y ∈ NP b, Int.natAbs ((x : ℤ) - y) ≠ s + 1 := by
        intro s a b ha hb hp x hx y hy habs
        rw [Finset.mem_filter, Finset.mem_range] at hx hy
        obtain ⟨hx_lt, hax⟩ := hx.2
        obtain ⟨hy_lt, hby⟩ := hy.2
        obtain ⟨q0, hq0inj, hq0a, hq0b, hq0adj⟩ := exists_fin_of_hasPath hp
        apply hnoL
        by_cases hxy : x ≤ y
        · have hyx : y = x + s + 1 := by omega
          exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
            (fun j => (q0 j).val) (Subtype.val_injective.comp hq0inj)
            (fun j t => hPR_disj (q0 j).val (q0 j).2 t)
            x (by omega) (by have h0 : (⟨0, by omega⟩ : Fin (s + 1)) = 0 := rfl; rw [h0, hq0a]; exact hax.symm)
            (by
              have hql : (q0 ⟨s, by omega⟩).val = b := by
                have : (⟨s, by omega⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by simp [Fin.last])
                rw [this, hq0b]
              rw [hql]
              have : (⟨x + s + 1, by omega⟩ : Fin L) = ⟨y, hy_lt⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact hby)
            (fun j => hq0adj j)
        · have hxy' : x = y + s + 1 := by omega
          -- Reverse q0 to go from b to a!
          let qrev : Fin (s + 1) → V := fun j => (q0 ⟨s - j.val, by omega⟩).val
          have hqrev_inj : Function.Injective qrev := fun i1 i2 heq => by
            have h1 := Fin.mk.inj (hq0inj (Subtype.ext heq))
            have hi1 := i1.isLt; have hi2 := i2.isLt
            exact Fin.ext (by omega)
          exact hasPath_replace_subpath (by omega) f hfinj hfu hfv hfadj
            qrev hqrev_inj (fun j t => hPR_disj (q0 _).val (q0 _).2 t)
            y (by omega)
            (by
              dsimp only [qrev]
              have : (⟨s - 0, by omega⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by simp [Fin.last])
              rw [this, hq0b]; exact hby.symm)
            (by
              dsimp only [qrev]
              have h0 : (⟨s - s, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp)
              rw [h0, hq0a]
              have : (⟨y + s + 1, by omega⟩ : Fin L) = ⟨x, hx_lt⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact hax)
            (fun j => by
              have hj := j.isLt
              dsimp only [qrev]
              have h1 : (⟨s - j.val, by omega⟩ : Fin (s + 1)) =
                  (⟨s - (j.val + 1), by omega⟩ : Fin s).succ := Fin.ext (by simp; omega)
              have h2 : (⟨s - (j.val + 1), by omega⟩ : Fin (s + 1)) =
                  (⟨s - (j.val + 1), by omega⟩ : Fin s).castSucc := Fin.ext (by simp)
              rw [h1, h2]
              exact (hq0adj ⟨s - (j.val + 1), by omega⟩).symm)
      -- Helper: given a subset T ⊆ R of size t >= 4 satisfying Williamson hypothesis,
      -- if L <= k + 1? Better: split on (1) L <= k vs (2) k + 1 <= L, and Even L vs Odd L!
      -- Helper: panconnected subset T ⊆ R (card t >= 4, min deg >= (t+1)/2 + 1) + forbidden-shift kill when r_T >= 3 and L >= t + 1
      -- Clean reusable killer for Subcase 2: given T ⊆ R with 3 <= t <= L - 1,
      -- if G[T] has an edge a ~ b AND all paths of lengths 2..t-1 between a, b,
      -- then (NP a).card + (NP b).card <= L - t + 2!
      have hshift_bound : ∀ (T : Finset V) (hTR : T ⊆ R) (hT3 : 3 ≤ T.card) (hTL : T.card + 1 ≤ L)
          (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : G.Adj a b)
          (hpan : ∀ s : ℕ, 2 ≤ s → s ≤ T.card - 1 →
            HasPath (G.induce (T : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ s)
          (ha_ne : (NP a).Nonempty) (hb_ne : (NP b).Nonempty),
          (NP a).card + (NP b).card ≤ L - T.card + 2 := by
        intro T hTR hT3 hTL a b ha hb hab hpan ha_ne hb_ne
        apply forbidden_shift_sum_le hT3 hTL (NP a) (NP b)
          (Finset.filter_subset _ _) (Finset.filter_subset _ _) ha_ne hb_ne
          (hNP_ind a (hTR ha)) (hNP_ind b (hTR hb))
        intro x hx y hy ⟨hge2, hleT⟩
        set s := Int.natAbs ((x : ℤ) - y) - 1
        have hs1 : 1 ≤ s := by omega
        have hsT : s ≤ T.card - 1 := by omega
        have hpathR : HasPath (G.induce (R : Set V)) ⟨a, hTR ha⟩ ⟨b, hTR hb⟩ s := by
          by_cases hs_eq1 : s = 1
          · rw [hs_eq1]
            let g : Fin 2 → {v : V // v ∈ (R : Set V)} := ![⟨a, hTR ha⟩, ⟨b, hTR hb⟩]
            have hg0 : g 0 = ⟨a, hTR ha⟩ := rfl
            have hg1 : g (Fin.last 1) = ⟨b, hTR hb⟩ := rfl
            rw [← hg0, ← hg1]
            apply hasPath_of_fin_adj g
            · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
              · exact absurd hij (G.ne_of_adj hab)
              · exact absurd hij (G.ne_of_adj hab).symm
            · intro i; fin_cases i; exact hab
          · have hpT := hpan s (by omega) hsT
            obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpT
            let qR : Fin (s + 1) → {v : V // v ∈ (R : Set V)} := fun j => ⟨(q j).val, hTR (q j).2⟩
            have hqR0 : qR 0 = ⟨a, hTR ha⟩ := Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (T : Set V)} → V) hq0)
            have hqRlast : qR (Fin.last s) = ⟨b, hTR hb⟩ := Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (T : Set V)} → V) hqlast)
            rw [← hqR0, ← hqRlast]
            exact hasPath_of_fin_adj qR (fun i j hij => hqinj (Subtype.ext (congrArg (Subtype.val : {v : V // v ∈ (R : Set V)} → V) hij))) hqadj
        exact hforb_path (hTR ha) (hTR hb) hpathR x hx y hy (by omega)
      -- Helper: lower bound on (NP z).card for z ∈ R: (NP z).card >= (k + 1) - (r - 1) = L - k + 2
      have hNP_lb : ∀ z ∈ R, L + 2 ≤ k + (NP z).card := by
        intro z hz
        have h1 := hdeg_split z
        have h2 := hdeg z
        have h3 : (G.neighborFinset z ∩ R).card ≤ r - 1 := by
          have hsub : G.neighborFinset z ∩ R ⊆ R.erase z := by
            intro w hw
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hz, hRcard] at hc
          exact hc
        omega
      -- Helper: any subset T ⊆ R with 4 <= t < n and min deg >= (t+1)/2 + 1 gives contradiction
      -- if L <= k and u, v have distinct neighbors in T (wait: handle both Even L and Odd L cleanly!)
      classical
      by_cases hLeven : Even L
      · -- Case Even L = 2*a: EVERY z ∈ R has (NP z).card <= a, so G[R] satisfies Williamson IH!
        obtain ⟨a, haL⟩ := hLeven
        have hr4 : 4 ≤ r := by omega
        have hRdeg : ∀ x : {v : V // v ∈ (R : Set V)},
            (r + 1) / 2 + 1 ≤ (G.induce (R : Set V)).degree x := by
          intro x
          rw [degree_induce_eq G R x]
          have h1 := hdeg_split x.val
          have h2 := hdeg x.val
          have h3 := hNP_le x.val x.2
          omega
        have hRpan := ih r (by omega) (G.induce (R : Set V)) (by rw [card_subtype_mem_finset R, hRcard]) hr4 hRdeg
        by_cases hL_le_k : L ≤ k
        · -- Subcase 1 (Even L <= k): |N(u) ∩ R| >= 2 and |N(v) ∩ R| >= 2
          have huR : 2 ≤ (G.neighborFinset u ∩ R).card := by
            have h1 := hdeg_split u; have h2 := hdeg u
            have h3 : (NP u).card ≤ L - 1 := by
              have hsub : NP u ⊆ (Finset.range L).erase 0 := by
                intro i hi
                rw [Finset.mem_filter] at hi
                refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                have : (⟨i, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext h0
                rw [this, hfu] at hadj; exact G.ne_of_adj hadj rfl
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
              exact hc
            omega
          have hvR : 2 ≤ (G.neighborFinset v ∩ R).card := by
            have h1 := hdeg_split v; have h2 := hdeg v
            have h3 : (NP v).card ≤ L - 1 := by
              have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                intro i hi
                rw [Finset.mem_filter] at hi
                refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
              exact hc
            omega
          obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ R).card)
          have hvb_pos : 0 < ((G.neighborFinset v ∩ R).erase a').card := by
            have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := a')
            omega
          obtain ⟨b', hb'⟩ := Finset.card_pos.mp hvb_pos
          rw [Finset.mem_erase] at hb'
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha'
          have hb'2 := Finset.mem_inter.mp hb'.2
          rw [SimpleGraph.mem_neighborFinset] at hb'2
          have hpR := hRpan ⟨a', ha'.2⟩ ⟨b', hb'2.2⟩ (fun h => hb'.1 (congrArg Subtype.val h).symm)
            (L - 2) (by omega) (by omega)
          obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR
          apply hnoL
          have hres := hasPath_extend_ends huv (fun j => (q j).val)
            (Subtype.val_injective.comp hqinj) (congrArg Subtype.val hq0) (congrArg Subtype.val hqlast)
            hqadj (fun j => hfu ▸ hPR_disj (q j).val (q j).2 ⟨0, by omega⟩)
            (fun j => hfv ▸ hPR_disj (q j).val (q j).2 ⟨L - 1, by omega⟩)
            ha'.1 hb'2.1.symm
          rwa [show L - 2 + 2 = L by omega] at hres
        · -- Subcase 2 (Even L >= k + 1): pick any edge a' ~ b' in R and apply hshift_bound!
          obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
          have hda' := hRdeg ⟨a', ha'⟩
          rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
          obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
          have ha_lb := hNP_lb a' ha'
          have hb_lb := hNP_lb b' hb'.2
          have hbd := hshift_bound R (Finset.Subset.refl R) (by omega) (by omega) a' b' ha' hb'.2 hb'.1
            (fun s hs1 hs2 => hRpan ⟨a', ha'⟩ ⟨b', hb'.2⟩
              (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hRcard] at hs2; exact hs2))
            (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
          rw [hRcard] at hbd
          omega
      · -- Case Odd L = 2*a + 1 (L >= 5)
        have hLodd : Odd L := Nat.not_even_iff_odd.mp hLeven
        obtain ⟨a, haL⟩ := hLodd
        have ha2 : 2 ≤ a := by omega
        let S : Finset V := R.filter (fun z => (NP z).card = a + 1)
        by_cases hSempty : S = ∅
        · -- S = ∅: every z ∈ R has (NP z).card <= a!
          have hNP_le_a : ∀ z ∈ R, (NP z).card ≤ a := by
            intro z hz
            have h1 := hNP_le z hz
            have hne : (NP z).card ≠ a + 1 := by
              intro heq
              have : z ∈ S := Finset.mem_filter.mpr ⟨hz, heq⟩
              rw [hSempty] at this; exact Finset.notMem_empty z this
            omega
          have hRdeg : ∀ x : {v : V // v ∈ (R : Set V)},
              (r + 1) / 2 + 1 ≤ (G.induce (R : Set V)).degree x := by
            intro x
            rw [degree_induce_eq G R x]
            have h1 := hdeg_split x.val; have h2 := hdeg x.val; have h3 := hNP_le_a x.val x.2
            omega
          by_cases hr_eq3 : r = 3
          · -- r = 3: G[R] is K_3! Pick any edge a' ~ b' in R, third vertex c' gives length 2!
            obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
            have hda' := hRdeg ⟨a', ha'⟩
            rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
            obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
            have hne_ab : a' ≠ b' := G.ne_of_adj hb'.1
            have hc_pos : 0 < ((R.erase a').erase b').card := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ab.symm, hb'.2⟩),
                Finset.card_erase_of_mem ha', hRcard]; omega
            obtain ⟨c', hc'⟩ := Finset.card_pos.mp hc_pos
            rw [Finset.mem_erase, Finset.mem_erase] at hc'
            -- c' has deg >= 3 in R? Wait: (3+1)/2 + 1 = 3 > 2, IMPOSSIBLE!
            have hle2 : (G.neighborFinset a' ∩ R).card ≤ 2 := by
              have hsub : G.neighborFinset a' ∩ R ⊆ R.erase a' := by
                intro w hw; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ha', hRcard] at hc; omega
            omega
          · -- r >= 5: apply IH to G[R]!
            have hr4 : 4 ≤ r := by omega
            have hRpan := ih r (by omega) (G.induce (R : Set V)) (by rw [card_subtype_mem_finset R, hRcard]) hr4 hRdeg
            by_cases hL_le_k : L ≤ k
            · have huR : 2 ≤ (G.neighborFinset u ∩ R).card := by
                have h1 := hdeg_split u; have h2 := hdeg u
                have h3 : (NP u).card ≤ L - 1 := by
                  have hsub : NP u ⊆ (Finset.range L).erase 0 := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext h0
                    rw [this, hfu] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                omega
              have hvR : 2 ≤ (G.neighborFinset v ∩ R).card := by
                have h1 := hdeg_split v; have h2 := hdeg v
                have h3 : (NP v).card ≤ L - 1 := by
                  have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                    rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                omega
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ R).card)
              have hvb_pos : 0 < ((G.neighborFinset v ∩ R).erase a').card := by
                have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := a')
                omega
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp hvb_pos
              rw [Finset.mem_erase] at hb'
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha'
              have hb'2 := Finset.mem_inter.mp hb'.2
              rw [SimpleGraph.mem_neighborFinset] at hb'2
              have hpR := hRpan ⟨a', ha'.2⟩ ⟨b', hb'2.2⟩ (fun h => hb'.1 (congrArg Subtype.val h).symm)
                (L - 2) (by omega) (by omega)
              obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR
              apply hnoL
              have hres := hasPath_extend_ends huv (fun j => (q j).val)
                (Subtype.val_injective.comp hqinj) (congrArg Subtype.val hq0) (congrArg Subtype.val hqlast)
                hqadj (fun j => hfu ▸ hPR_disj (q j).val (q j).2 ⟨0, by omega⟩)
                (fun j => hfv ▸ hPR_disj (q j).val (q j).2 ⟨L - 1, by omega⟩)
                ha'.1 hb'2.1.symm
              rwa [show L - 2 + 2 = L by omega] at hres
            · obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
              have hda' := hRdeg ⟨a', ha'⟩
              rw [degree_induce_eq G R ⟨a', ha'⟩] at hda'; dsimp at hda'
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R).card)
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have ha_lb := hNP_lb a' ha'
              have hb_lb := hNP_lb b' hb'.2
              have hbd := hshift_bound R (Finset.Subset.refl R) (by omega) (by omega) a' b' ha' hb'.2 hb'.1
                (fun s hs1 hs2 => hRpan ⟨a', ha'⟩ ⟨b', hb'.2⟩
                  (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hRcard] at hs2; exact hs2))
                (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
              rw [hRcard] at hbd
              omega
        · -- S nonempty: every z ∈ S hits ALL even vertices {0, 2, ..., 2*a}, and S is independent!
          obtain ⟨z0, hz0S⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
          have hz0R : z0 ∈ R := (Finset.mem_filter.mp hz0S).1
          have hS_evens : ∀ z ∈ S, ∀ j : ℕ, j ≤ a → 2 * j ∈ NP z := by
            intro z hz
            have hzR := (Finset.mem_filter.mp hz).1
            have hzc := (Finset.mem_filter.mp hz).2
            apply indep_odd_max_evens a (NP z)
            · rw [← haL]; exact Finset.filter_subset _ _
            · exact hNP_ind z hzR
            · exact hzc
          have hS_indep : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ¬ G.Adj z₁ z₂ := by
            intro z₁ hz₁ z₂ hz₂ hadj
            have h0 := hS_evens z₁ hz₁ 0 (by omega)
            have h2 := hS_evens z₂ hz₂ 1 (by omega)
            have h1R : z₁ ∈ R := (Finset.mem_filter.mp hz₁).1
            have h2R : z₂ ∈ R := (Finset.mem_filter.mp hz₂).1
            have hpath1 : HasPath (G.induce (R : Set V)) ⟨z₁, h1R⟩ ⟨z₂, h2R⟩ 1 := by
              let g : Fin 2 → {v : V // v ∈ (R : Set V)} := ![⟨z₁, h1R⟩, ⟨z₂, h2R⟩]
              have hg0 : g 0 = ⟨z₁, h1R⟩ := rfl
              have hg1 : g (Fin.last 1) = ⟨z₂, h2R⟩ := rfl
              rw [← hg0, ← hg1]
              apply hasPath_of_fin_adj g
              · intro i j hij; fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
                · exact absurd hij (G.ne_of_adj hadj)
                · exact absurd hij (G.ne_of_adj hadj).symm
              · intro i; fin_cases i; exact hadj
            exact hforb_path h1R h2R hpath1 0 h0 2 h2 (by decide)
          let R' : Finset V := R.erase z0
          have hR'card : R'.card = r - 1 := by
            rw [Finset.card_erase_of_mem hz0R, hRcard]
          have hR'sub : R' ⊆ R := Finset.erase_subset z0 R
          -- If r = 3: z0 has deg_R(z0) >= 2, so z0 hits some w ∈ R', and w has deg_P(w) >= k - 1 = a + 1 => w ∈ S, contradicting hS_indep!
          by_cases hr_eq3 : r = 3
          · have hdz0 : 2 ≤ (G.neighborFinset z0 ∩ R).card := by
              have h1 := hdeg_split z0; have h2 := hdeg z0; have h3 := (Finset.mem_filter.mp hz0S).2
              omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z0 ∩ R).card)
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
            have hw_lb := hNP_lb w hw.2
            have hw_ub := hNP_le w hw.2
            have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hw.2, by omega⟩
            exact hS_indep z0 hz0S w hwS hw.1
          · -- r >= 5 (odd), so r' = r - 1 >= 4 (even), and G[R'] satisfies Williamson IH!
            have hr'4 : 4 ≤ r - 1 := by omega
            have hR'deg : ∀ x : {v : V // v ∈ (R' : Set V)},
                ((r - 1) + 1) / 2 + 1 ≤ (G.induce (R' : Set V)).degree x := by
              intro x
              rw [degree_induce_eq G R' x]
              have hxR : x.val ∈ R := hR'sub x.2
              have h1 := hdeg_split x.val; have h2 := hdeg x.val
              by_cases hxS : x.val ∈ S
              · have hnxz : ¬ G.Adj x.val z0 := hS_indep x.val hxS z0 hz0S
                have heq : G.neighborFinset x.val ∩ R' = G.neighborFinset x.val ∩ R := by
                  ext y; simp only [R', Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                  constructor
                  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_, h2⟩
                    intro hyz; subst hyz; exact hnxz h1
                rw [heq]
                have h3 := (Finset.mem_filter.mp hxS).2
                omega
              · have hNP_lt : (NP x.val).card ≤ a := by
                  have h3 := hNP_le x.val hxR
                  have hne : (NP x.val).card ≠ a + 1 := fun h => hxS (Finset.mem_filter.mpr ⟨hxR, h⟩)
                  omega
                have hsub : (G.neighborFinset x.val ∩ R).erase z0 ⊆ G.neighborFinset x.val ∩ R' := by
                  intro y hy; rw [Finset.mem_erase, Finset.mem_inter] at hy
                  exact Finset.mem_inter.mpr ⟨hy.2.1, Finset.mem_erase.mpr ⟨hy.1, hy.2.2⟩⟩
                have hc := (Finset.pred_card_le_card_erase (s := G.neighborFinset x.val ∩ R) (a := z0)).trans
                  (Finset.card_le_card hsub)
                omega
            have hR'pan := ih (r - 1) (by omega) (G.induce (R' : Set V))
              (by rw [card_subtype_mem_finset R', hR'card]) hr'4 hR'deg
            by_cases hL_le_k : L ≤ k
            · -- Subcase 1 (Odd L <= k, S ≠ ∅): u - z0 - a' - (len L-3 in R') - b' - v!
              have hz0u : G.Adj u z0 := by
                have h0 := hS_evens z0 hz0S 0 (by omega)
                rw [Finset.mem_filter] at h0
                obtain ⟨hlt, hadj⟩ := h0.2
                have : (⟨0, hlt⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext rfl
                rw [this, hfu] at hadj; exact hadj.symm
              have hvR' : 1 ≤ (G.neighborFinset v ∩ R').card := by
                have h1 := hdeg_split v; have h2 := hdeg v
                have h3 : (NP v).card ≤ L - 1 := by
                  have hsub : NP v ⊆ (Finset.range L).erase (L - 1) := by
                    intro i hi; rw [Finset.mem_filter] at hi
                    refine Finset.mem_erase.mpr ⟨?_, hi.1⟩
                    intro h0; obtain ⟨hlt, hadj⟩ := hi.2
                    have : (⟨i, hlt⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext h0
                    rw [this, hfv] at hadj; exact G.ne_of_adj hadj rfl
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
                  exact hc
                have hsub : (G.neighborFinset v ∩ R).erase z0 ⊆ G.neighborFinset v ∩ R' := by
                  intro y hy; rw [Finset.mem_erase, Finset.mem_inter] at hy
                  exact Finset.mem_inter.mpr ⟨hy.2.1, Finset.mem_erase.mpr ⟨hy.1, hy.2.2⟩⟩
                have hc := (Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ R) (a := z0)).trans
                  (Finset.card_le_card hsub)
                omega
              have hz0R' : 2 ≤ (G.neighborFinset z0 ∩ R').card := by
                have h1 := hdeg_split z0; have h2 := hdeg z0; have h3 := (Finset.mem_filter.mp hz0S).2
                have heq : G.neighborFinset z0 ∩ R' = G.neighborFinset z0 ∩ R := by
                  ext y; simp only [R', Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                  constructor
                  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
                  · rintro ⟨h1, h2⟩; exact ⟨h1, (G.ne_of_adj h1).symm, h2⟩
                rw [heq]; omega
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ R').card)
              have ha_pos : 0 < ((G.neighborFinset z0 ∩ R').erase b').card := by
                have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset z0 ∩ R') (a := b')
                omega
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp ha_pos
              rw [Finset.mem_erase] at ha'
              have ha'2 := Finset.mem_inter.mp ha'.2
              rw [SimpleGraph.mem_neighborFinset] at ha'2
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have hpR' := hR'pan ⟨a', ha'2.2⟩ ⟨b', hb'.2⟩ (fun h => ha'.1 (congrArg Subtype.val h))
                (L - 3) (by omega) (by omega)
              obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath hpR'
              -- Directly check all vertices of z0 :: q are in R (hence ≠ u and ≠ v)!
              let qz : Fin (L - 2 + 1) → V := fun t =>
                if h0 : t.val = 0 then z0 else (q ⟨t.val - 1, by omega⟩).val
              have hqz_inR : ∀ t, qz t ∈ R := by
                intro t; dsimp only [qz]; split_ifs
                · exact hz0R
                · exact hR'sub (q _).2
              have hqz_inj : Function.Injective qz := by
                intro x y hxy
                have hx := x.isLt; have hy := y.isLt
                dsimp only [qz] at hxy
                split_ifs at hxy with hx0 hy0 hy0'
                · exact Fin.ext (by omega)
                · exact absurd hxy.symm (Finset.mem_erase.mp (q _).2).1
                · exact absurd hxy (Finset.mem_erase.mp (q _).2).1
                · have := Fin.mk.inj (hqinj (Subtype.ext hxy)); exact Fin.ext (by omega)
              have hqz_adj : ∀ t : Fin (L - 2), G.Adj (qz t.castSucc) (qz t.succ) := by
                intro t; have ht := t.isLt; dsimp only [qz]
                by_cases ht0 : t.val = 0
                · rw [dif_pos (by simp [ht0]), dif_neg (by simp [Fin.succ])]
                  have heq : (⟨t.succ.val - 1, by omega⟩ : Fin (L - 3 + 1)) = 0 :=
                    Fin.ext (by simp [Fin.succ, ht0])
                  rw [heq, congrArg Subtype.val hq0]; exact ha'2.1
                · rw [dif_neg (by simp [ht0]), dif_neg (by simp [Fin.succ])]
                  have heq1 : (⟨t.castSucc.val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      (⟨t.val - 1, by omega⟩ : Fin (L - 3)).castSucc := Fin.ext (by simp)
                  have heq2 : (⟨t.succ.val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      (⟨t.val - 1, by omega⟩ : Fin (L - 3)).succ := Fin.ext (by simp; omega)
                  rw [heq1, heq2]; exact hqadj ⟨t.val - 1, by omega⟩
              apply hnoL
              have hres := hasPath_extend_ends huv qz hqz_inj
                (by dsimp only [qz]; rw [dif_pos (by simp)])
                (by
                  dsimp only [qz]; rw [dif_neg (by simp [Fin.last]; omega)]
                  have heq : (⟨(Fin.last (L - 2)).val - 1, by omega⟩ : Fin (L - 3 + 1)) =
                      Fin.last (L - 3) := Fin.ext (by simp [Fin.last]; omega)
                  rw [heq, congrArg Subtype.val hqlast])
                hqz_adj
                (fun j => hfu ▸ hPR_disj (qz j) (hqz_inR j) ⟨0, by omega⟩)
                (fun j => hfv ▸ hPR_disj (qz j) (hqz_inR j) ⟨L - 1, by omega⟩)
                hz0u hb'.1.symm
              rwa [show L - 2 + 2 = L by omega] at hres
            · -- Subcase 2 (Odd L >= k + 1, S ≠ ∅, r >= 5): pick edge a' ~ b' in R' and apply hshift_bound with T = R'!
              obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < R'.card)
              have hda' := hR'deg ⟨a', ha'⟩
              rw [degree_induce_eq G R' ⟨a', ha'⟩] at hda'; dsimp at hda'
              obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a' ∩ R').card)
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb'
              have ha_lb := hNP_lb a' (hR'sub ha')
              have hb_lb := hNP_lb b' (hR'sub hb'.2)
              have hbd := hshift_bound R' hR'sub (by omega) (by omega) a' b' ha' hb'.2 hb'.1
                (fun s hs1 hs2 => hR'pan ⟨a', ha'⟩ ⟨b', hb'.2⟩
                  (fun h => G.ne_of_adj hb'.1 (congrArg Subtype.val h)) s hs1 (by rw [hR'card] at hs2; exact hs2))
                (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
              rw [hR'card] at hbd
              omega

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



namespace OddCycleLibD1

open SimpleGraph Finset

private lemma fin_val_zero {L : ℕ} [NeZero L] : (0 : Fin L).val = 0 := Nat.zero_mod L

/-! ### Section 1: Minimal Cycle-from-List Helpers -/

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

/-! ### Section 2: Degree Bound `e(O) <= k * L` -/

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

/-! ### Section 3: Explicit `C_{L-2}` Obstructions (Gap-2, 2-Chord Crossing, 4-Chord Switch) -/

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

/-! ### Section 4: `ZMod L` Chord Algebra + 10-Line Local Discharging -/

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

/-! ### Section 5: Main Theorem D1 (`6 * e(O) <= L^2 + 6 * L`) -/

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

end OddCycleLibD1



namespace OddCycleLibC1

open SimpleGraph Finset

/-! ### Section 1: Minimal Cycle-from-List Helpers -/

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

/-! ### Section 2: Single-Vertex Detour & External Degree Bounds (`Lemma 1`) -/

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

/-! ### Section 3: 2-Vertex Non-Crossing (3,3) and Crossing (k1+k2=6) `C_{L-2}` Lemmas -/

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

/-! ### Section 4: Zero-Exhaustion Theorem C1 on `ZMod L` (`8 * min(|A|, |B|) <= 3 * L + 25`) -/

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

/-! ### Section 6: `P_2` (`u - w - v`) Pair Bounds (`3 * min <= L + 4` for `d >= 2`, `3 * (|A|+|B|) <= 2 * L` for `d >= 4`) -/

private lemma p2_detour_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v)
    (x : Fin L) (s : ℕ) (hs_lo : 2 ≤ s) (hs_hi : s ≤ L - 1)
    (h1 : G.Adj u (f x))
    (h2 : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩)) :
    cycleGraph (L - s + 4) ⊑ G.induce U := by
  let A := cycArc f (x.val + s) (L - s + 1)
  let vs := u :: w :: v :: A
  have hlen : vs.length = L - s + 4 := by simp [vs, A, cycArc_length]
  have hnotA : ∀ z : V, (∀ j, f j ≠ z) → z ∉ A := by
    intro z hz hmemA
    simp only [A, cycArc, List.mem_map] at hmemA
    obtain ⟨_, _, heq⟩ := hmemA
    exact hz _ heq
  have hnodup : vs.Nodup := by
    simp only [vs, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨huw, huv, hnotA u hu_out⟩, ⟨hwv, hnotA w hw_out⟩, hnotA v hv_out, cycArc_nodup f _ _ (by omega)⟩
  have hvs_mem : ∀ z ∈ vs, z ∈ U := by
    intro z hz
    simp only [vs, List.mem_cons, A, cycArc, List.mem_map] at hz
    rcases hz with rfl | rfl | rfl | ⟨_, _, rfl⟩
    · exact huU
    · exact hwU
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
    have h123 : ([u, w, v] : List V).IsChain G.Adj := by
      simp [hadj_uw, hadj_wv]
    have : vs = [u, w, v] ++ A := rfl
    rw [this]
    apply isChain_append [u, w, v] A h123 (cycArc_chain (by omega) f hadj _ _)
    intro _ _; simp only [List.getLast_cons, List.getLast_singleton, hA_head]; exact h2
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := List.cons_ne_nil u _
    rw [(List.getLast_eq_getElem hne).symm, (List.head_eq_getElem_zero hne).symm]
    have hne2 : (v :: A) ≠ [] := List.cons_ne_nil v A
    have hne3 : (w :: v :: A) ≠ [] := List.cons_ne_nil w (v :: A)
    simp only [vs, List.getLast_cons hne3, List.getLast_cons hne2, List.getLast_cons hA_ne, List.head_cons, hA_last]
    exact h1.symm
  have hcyc := cycleGraph_of_nodup_list (U := U) vs (by omega) hnodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hlen] at hcyc

private lemma zmod_eq_add_nat_of_val {L : ℕ} [NeZero L] (a b : ZMod L) (k : ℕ) (hk : k < L)
    (h : (a - b).val = k) : a = b + (k : ZMod L) := by
  have hsub : a - b = (k : ZMod L) := (ZMod.val_injective L) (by rw [h, ZMod.val_natCast_of_lt hk])
  linear_combination hsub

private lemma p2_shift_expansion_ge {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (s1 s2 : ℕ) (hs1 : s1 = 1 ∨ s1 = 5) (hs2 : s2 = 2 ∨ s2 = 4) :
    let P := A.image (fun a => a - (s1 : ZMod L)) ∪ A.image (fun a => a - (s2 : ZMod L)) ∪
             A.image (fun a => a - 3) ∪ A.image (fun a => a - 6)
    2 * A.card ≤ P.card + 1 := by
  intro P
  let Q := P.image (fun z => z + 6)
  have hQcard : Q.card = P.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hA0 : A ⊆ Q := by
    intro a ha
    refine Finset.mem_image.mpr ⟨a - 6, ?_, by ring⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hA3 : A.image (fun a => a + 3) ⊆ Q := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨a - 3, ?_, by ring⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  have hAq : ∀ q : ℕ, (q = 6 - s1 ∨ q = 6 - s2) → ∀ a ∈ A, a + (q : ZMod L) ∈ Q := by
    intro q hq a ha
    rcases hq with rfl | rfl
    · refine Finset.mem_image.mpr ⟨a - (s1 : ZMod L), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      · rcases hs1 with rfl | rfl <;> norm_num <;> ring
    · refine Finset.mem_image.mpr ⟨a - (s2 : ZMod L), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      · rcases hs2 with rfl | rfl <;> norm_num <;> ring
  let H3 := A.filter (fun x => x + 3 ∈ A)
  let U0 := A ∪ A.image (fun a => a + 3)
  have hU0_sub : U0 ⊆ Q := Finset.union_subset hA0 hA3
  have hU0_card : U0.card + H3.card = 2 * A.card := by
    have h1 := Finset.card_union_add_card_inter A (A.image (fun a => a + 3))
    have h2 : (A.image (fun a => a + 3)).card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have h3 : (A ∩ A.image (fun a => a + 3)).card = H3.card := by
      refine Finset.card_bij (fun z _ => z - 3) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_inter] at hz
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hz.2
        have haz : z - 3 = a := by linear_combination haeq.symm
        rw [haz]; exact Finset.mem_filter.mpr ⟨ha, haeq.symm ▸ hz.1⟩
      · intro a _ b _ h; linear_combination h
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        exact ⟨x + 3, Finset.mem_inter.mpr ⟨hxf.2, Finset.mem_image.mpr ⟨x, hxf.1, rfl⟩⟩, by ring⟩
    dsimp only [U0]; rw [h2, h3] at h1; omega
  have hU0_le : U0.card ≤ Q.card := Finset.card_le_card hU0_sub
  by_cases hH3_le1 : H3.card ≤ 1
  · omega
  · rcases hH3 with hE | ⟨x0, hx0, hx0_all⟩
    · have hE' : H3 = ∅ := hE
      rw [hE', Finset.card_empty] at hH3_le1; omega
    · have hx0A : x0 ∈ A := (Finset.mem_filter.mp hx0).1
      have hx0_3A : x0 + 3 ∈ A := (Finset.mem_filter.mp hx0).2
      have hnot_both : ¬ (x0 + 2 ∈ H3 ∧ x0 + 3 ∈ H3) := by
        intro ⟨h2, h3⟩
        have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
        have ha6 : (x0 + 3) + 3 ∈ A := (Finset.mem_filter.mp h3).2
        exact hno4A (x0 + 2) ha2 (by convert ha6 using 1; ring)
      have hH3_le2 : H3.card ≤ 2 := by
        by_cases h2 : x0 + 2 ∈ H3
        · have hsub : H3 ⊆ {x0, x0 + 2} := by
            intro x hx
            rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd ⟨h2, hx⟩ hnot_both
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        · have hsub : H3 ⊆ {x0, x0 + 3} := by
            intro x hx
            rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · exact absurd hx h2
            · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      -- Show there exists a witness z ∈ Q \ U0 so U0.card + 1 ≤ Q.card!
      have hex_wit : ∃ z ∈ Q, z ∉ U0 := by
        have hnotU0 : ∀ z : ZMod L, z ∉ A → z - 3 ∉ A → z ∉ U0 := by
          intro z hz1 hz2 hmem
          rcases Finset.mem_union.mp hmem with hA | hA3'
          · exact hz1 hA
          · obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hA3'
            exact hz2 (by convert ha using 1; linear_combination -haeq)
        by_cases h2 : x0 + 2 ∈ H3
        · have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
          have ha5 : x0 + 5 ∈ A := by convert (Finset.mem_filter.mp h2).2 using 1; ring
          refine ⟨x0 + 4, ?_, hnotU0 _ (hno4A x0 hx0A) ?_⟩
          · rcases hs2 with rfl | rfl
            · exact hAq 4 (Or.inr rfl) x0 hx0A
            · convert hAq 2 (Or.inr rfl) (x0 + 2) ha2 using 1; norm_num; ring
          · intro h1
            have h1' : x0 + 1 ∈ A := by convert h1 using 1; ring
            exact hno4A (x0 + 1) h1' (by convert ha5 using 1; ring)
        · have h3 : x0 + 3 ∈ H3 := by
            by_contra h3
            have hsub : H3 ⊆ {x0} := by
              intro x hx
              rcases hx0_all x hx with rfl | rfl | rfl
              · simp
              · exact absurd hx h2
              · exact absurd hx h3
            have := Finset.card_le_card hsub; simp at this; omega
          have ha6 : x0 + 6 ∈ A := by convert (Finset.mem_filter.mp h3).2 using 1; ring
          have hno2 : x0 + 2 ∉ A := fun hm => hno4A (x0 + 2) hm (by convert ha6 using 1; ring)
          have hno4 : x0 + 4 ∉ A := hno4A x0 hx0A
          have hno7 : x0 + 7 ∉ A := fun hm => hno4A (x0 + 3) hx0_3A (by convert hm using 1; ring)
          rcases hs1 with rfl | rfl
          · rcases hs2 with rfl | rfl
            · -- Q has 4, 5
              by_cases h1 : x0 + 1 ∈ A
              · refine ⟨x0 + 5, ?_, hnotU0 _ (fun hm => hno4A (x0 + 1) h1 (by convert hm using 1; ring)) (by convert hno2 using 1; ring)⟩
                exact hAq 5 (Or.inl rfl) x0 hx0A
              · refine ⟨x0 + 4, ?_, hnotU0 _ hno4 (by convert h1 using 1; ring)⟩
                exact hAq 4 (Or.inr rfl) x0 hx0A
            · -- Q has 2, 5
              by_cases h5 : x0 + 5 ∈ A
              · refine ⟨x0 + 7, ?_, hnotU0 _ hno7 (by convert hno4 using 1; ring)⟩
                convert hAq 2 (Or.inr rfl) (x0 + 5) h5 using 1; norm_num; ring
              · refine ⟨x0 + 5, ?_, hnotU0 _ h5 (by convert hno2 using 1; ring)⟩
                exact hAq 5 (Or.inl rfl) x0 hx0A
          · -- Q has 1 (and 2 or 4)
            by_cases h1 : x0 + 1 ∈ A
            · refine ⟨x0 + 5, ?_, hnotU0 _ (fun hm => hno4A (x0 + 1) h1 (by convert hm using 1; ring)) (by convert hno2 using 1; ring)⟩
              rcases hs2 with rfl | rfl
              · convert hAq 4 (Or.inr rfl) (x0 + 1) h1 using 1; norm_num; ring
              · convert hAq 2 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring
            · refine ⟨x0 + 4, ?_, hnotU0 _ hno4 (by convert h1 using 1; ring)⟩
              convert hAq 1 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring
      obtain ⟨z, hzQ, hzU0⟩ := hex_wit
      have hss : insert z U0 ⊆ Q := Finset.insert_subset_iff.mpr ⟨hzQ, hU0_sub⟩
      have hcard := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem hzU0] at hcard
      omega

private lemma p2_cr_window {L : ℕ} [NeZero L] (hL : 13 ≤ L) (k1 k2 : ℕ)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hks : k1 + k2 = 6)
    (y1 y2 : ZMod L) (hncr : ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    (y2 - y1 + ((k2 - 1 : ℕ) : ZMod L)).val < 5 := by
  have hlt := ZMod.val_lt (y2 - y1)
  have hk2_val : (((k2 - 1 : ℕ) : ZMod L)).val = k2 - 1 := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_add, hk2_val]
  by_cases h1 : (y2 - y1).val < k1
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have h2 : L - k2 < (y2 - y1).val := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma p2_min_P4_inter_le_3 {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hno6 : ∀ y ∈ B, y + 6 ∉ A ∧ y - 6 ∉ A)
    (hcr : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    ∃ s1 s2 : ℕ, (s1 = 1 ∨ s1 = 5) ∧ (s2 = 2 ∨ s2 = 4) ∧
      (B.filter (fun y => y + (s1 : ZMod L) ∈ A) ∪
       B.filter (fun y => y + (s2 : ZMod L) ∈ A) ∪
       B.filter (fun y => y + 3 ∈ A)).card ≤ 3 := by
  let S : ℕ → Finset (ZMod L) := fun k => B.filter (fun y => y + (k : ZMod L) ∈ A)
  have hS_mem : ∀ k y, y ∈ S k ↔ y ∈ B ∧ y + (k : ZMod L) ∈ A := fun k y => Finset.mem_filter
  have hS_win : ∀ k1 k2, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ S k1, ∀ y2 ∈ S k2, (y2 - y1 + ((k2 - 1 : ℕ) : ZMod L)).val < 5 := by
    intro k1 k2 hk1 hk2 hks y1 hy1 y2 hy2
    exact p2_cr_window hL k1 k2 hk1 hk2 hks y1 y2
      (hcr k1 k2 hk1 hk2 hks y1 (hS_mem k1 y1 |>.mp hy1).1 (hS_mem k1 y1 |>.mp hy1).2
        y2 (hS_mem k2 y2 |>.mp hy2).1 (hS_mem k2 y2 |>.mp hy2).2)
  have hS3_sub : ∀ z ∈ S 3, ∀ w ∈ S 3, (w - z + 2).val < 5 := fun z hz w hw => by
    simpa using hS_win 3 3 (by omega) (by omega) rfl z hz w hw
  have hS3_le3 : (S 3).card ≤ 3 := by
    by_cases hE : S 3 = ∅
    · simp [hE]
    · obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      -- Take min of (w - z0 + 2).val over w ∈ S 3
      let T := (S 3).image (fun w => (w - z0 + 2).val)
      have hTne : T.Nonempty := ⟨_, Finset.mem_image.mpr ⟨z0, hz0, rfl⟩⟩
      let m0 := T.min' hTne
      obtain ⟨w0, hw0, hw0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
      have hsub : S 3 ⊆ {w0, w0 + 1, w0 + 2} := by
        intro w hw
        have hlt := hS3_sub w0 hw0 w hw
        have hle : m0 ≤ (w - z0 + 2).val := Finset.min'_le T _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
        have hm5 : m0 < 5 := by dsimp only [m0]; rw [← hw0_eq]; exact hS3_sub z0 hz0 w0 hw0
        have hw5 : (w - z0 + 2).val < 5 := hS3_sub z0 hz0 w hw
        have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
        have hdiff : (w - w0).val = (w - z0 + 2).val - m0 := by
          have heq : w - w0 = (w - z0 + 2) - (w0 - z0 + 2) := by ring
          rw [heq]
          have hadd : ((w - z0 + 2) - (w0 - z0 + 2) + (w0 - z0 + 2)).val = (w - z0 + 2).val := by
            congr 1; ring
          rw [ZMod.val_add, hw0_eq] at hadd
          have hlt1 := ZMod.val_lt ((w - z0 + 2) - (w0 - z0 + 2))
          by_cases hsm : ((w - z0 + 2) - (w0 - z0 + 2)).val + m0 < L
          · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
            -- Impossible because (w - w0 + 2).val < 5!
            have hlt' : (w - w0 + 2).val < 5 := hlt
            rw [heq] at hlt'
            rw [ZMod.val_add, h2v] at hlt'
            by_cases hsm2 : ((w - z0 + 2) - (w0 - z0 + 2)).val + 2 < L
            · rw [Nat.mod_eq_of_lt hsm2] at hlt'; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'; omega
        have hval_le2 : (w - w0).val ≤ 2 := by
          rw [ZMod.val_add, h2v, Nat.mod_eq_of_lt (by omega)] at hlt; omega
        have : (w - w0).val = 0 ∨ (w - w0).val = 1 ∨ (w - w0).val = 2 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases this with h0 | h1 | h2
        · left; simpa using zmod_eq_add_nat_of_val w w0 0 (by omega) h0
        · right; left; simpa using zmod_eq_add_nat_of_val w w0 1 (by omega) h1
        · right; right; simpa using zmod_eq_add_nat_of_val w w0 2 (by omega) h2
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
  -- Fact B: For any y1 ∈ S 1 and y5 ∈ S 5, (y1 - y5).val ∈ {1, 2, 3}!
  have h15_diff : ∀ y1 ∈ S 1, ∀ y5 ∈ S 5, (y1 - y5).val = 1 ∨ (y1 - y5).val = 2 ∨ (y1 - y5).val = 3 := by
    intro y1 hy1 y5 hy5
    have hw := hS_win 5 1 (by omega) (by omega) rfl y5 hy5 y1 hy1
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hw
    have h1B := (hS_mem 1 y1).mp hy1; have h5B := (hS_mem 5 y5).mp hy5
    have hne0 : (y1 - y5).val ≠ 0 := by
      intro h0
      have heq : y1 = y5 := by simpa using zmod_eq_add_nat_of_val y1 y5 0 (by omega) h0
      rw [heq] at h1B
      exact hno4A (y5 + 1) (by simpa using h1B.2) (by convert h5B.2 using 1; norm_num; ring)
    have hne4 : (y1 - y5).val ≠ 4 := by
      intro h4
      have heq : y1 = y5 + 4 := by simpa using zmod_eq_add_nat_of_val y1 y5 4 (by omega) h4
      exact hno4B y5 h5B.1 (heq ▸ h1B.1)
    omega
  -- Fact B2: min(|S 1|, |S 5|) ≤ 1!
  have h15_min : (S 1).card ≤ 1 ∨ (S 5).card ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨y5a, hy5a⟩ := Finset.card_pos.mp (by omega : 0 < (S 5).card)
    obtain ⟨y5b, hy5b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy5a]; omega : 0 < ((S 5).erase y5a).card)
    have hne5 : y5b ≠ y5a := (Finset.mem_erase.mp hy5b).1
    have hy5b' : y5b ∈ S 5 := (Finset.mem_erase.mp hy5b).2
    obtain ⟨y1a, hy1a⟩ := Finset.card_pos.mp (by omega : 0 < (S 1).card)
    obtain ⟨y1b, hy1b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1a]; omega : 0 < ((S 1).erase y1a).card)
    have hne1 : y1b ≠ y1a := (Finset.mem_erase.mp hy1b).1
    have hy1b' : y1b ∈ S 1 := (Finset.mem_erase.mp hy1b).2
    have hno_step1 : ∀ u ∈ S 5, u + 1 ∉ S 5 := by
      intro u hu hu1
      exact (hno6 u ((hS_mem 5 u).mp hu).1).1 (by convert ((hS_mem 5 (u + 1)).mp hu1).2 using 1; norm_num; ring)
    have hdiff_ab : (y1a - y5a).val = 1 ∨ (y1a - y5a).val = 2 ∨ (y1a - y5a).val = 3 := h15_diff y1a hy1a y5a hy5a
    have hdiff_bb : (y1a - y5b).val = 1 ∨ (y1a - y5b).val = 2 ∨ (y1a - y5b).val = 3 := h15_diff y1a hy1a y5b hy5b'
    -- So y5b = y5a + 2 or y5a = y5b + 2!
    have hcase5 : y5b = y5a + 2 ∨ y5a = y5b + 2 := by
      rcases hdiff_ab with ha | ha | ha <;> rcases hdiff_bb with hb | hb | hb
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
          linear_combination e1 - e2) hne5
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          have : y5a = y5b + 1 := by linear_combination e2 - e1
          rw [this] at hy5a; exact hy5a) (hno_step1 y5b hy5b')
      · right
        have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
        have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
        norm_num at e1 e2; linear_combination e2 - e1
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
          have : y5b = y5a + 1 := by linear_combination e1 - e2
          rw [this] at hy5b'; exact hy5b') (hno_step1 y5a hy5a)
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          linear_combination e1 - e2) hne5
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
          have : y5a = y5b + 1 := by linear_combination e2 - e1
          rw [this] at hy5a; exact hy5a) (hno_step1 y5b hy5b')
      · left
        have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
        have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
        norm_num at e1 e2; linear_combination e1 - e2
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          have : y5b = y5a + 1 := by linear_combination e1 - e2
          rw [this] at hy5b'; exact hy5b') (hno_step1 y5a hy5a)
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
          linear_combination e1 - e2) hne5
    have huniq1 : ∀ u ∈ S 5, u + 2 ∈ S 5 → ∀ z ∈ S 1, z = u + 3 := by
      intro u hu hu2 z hz
      have h1 := h15_diff z hz u hu
      have h2 := h15_diff z hz (u + 2) hu2
      have hsub : (z - (u + 2)).val + 2 = (z - u).val ∨ (z - u).val + L = (z - (u + 2)).val + 2 := by
        have hadd : ((z - (u + 2)) + 2).val = (z - u).val := by congr 1; ring
        have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
        rw [ZMod.val_add, h2v] at hadd
        by_cases hsm : (z - (u + 2)).val + 2 < L
        · left; rw [Nat.mod_eq_of_lt hsm] at hadd; exact hadd
        · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
      have h3 : (z - u).val = 3 := by omega
      simpa using zmod_eq_add_nat_of_val z u 3 (by omega) h3
    rcases hcase5 with h | h
    · exact hne1 ((huniq1 y5a hy5a (h ▸ hy5b') y1b hy1b').trans (huniq1 y5a hy5a (h ▸ hy5b') y1a hy1a).symm)
    · exact hne1 ((huniq1 y5b hy5b' (h ▸ hy5a) y1b hy1b').trans (huniq1 y5b hy5b' (h ▸ hy5a) y1a hy1a).symm)
  -- Now split on min(|S 2|, |S 4|) == 0, == 1, or >= 2!
  by_cases h24_0 : (S 2).card = 0 ∨ (S 4).card = 0
  · -- Subcase 1: S 2 = ∅ or S 4 = ∅!
    have hex2 : ∃ s2, (s2 = 2 ∨ s2 = 4) ∧ S s2 = ∅ := by
      rcases h24_0 with h | h
      · exact ⟨2, Or.inl rfl, Finset.card_eq_zero.mp h⟩
      · exact ⟨4, Or.inr rfl, Finset.card_eq_zero.mp h⟩
    obtain ⟨s2, hs2, hSs2⟩ := hex2
    by_cases h15_0 : (S 1).card = 0 ∨ (S 5).card = 0
    · rcases h15_0 with h | h
      · refine ⟨1, s2, Or.inl rfl, hs2, ?_⟩
        change (S 1 ∪ S s2 ∪ S 3).card ≤ 3
        rw [Finset.card_eq_zero.mp h, hSs2]; simp; exact hS3_le3
      · refine ⟨5, s2, Or.inr rfl, hs2, ?_⟩
        change (S 5 ∪ S s2 ∪ S 3).card ≤ 3
        rw [Finset.card_eq_zero.mp h, hSs2]; simp; exact hS3_le3
    · push Not at h15_0
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (S 1).card)
      obtain ⟨y5, hy5⟩ := Finset.card_pos.mp (by omega : 0 < (S 5).card)
      have hd := h15_diff y1 hy1 y5 hy5
      -- d = 1 => y5 ∈ S 2 and y1 ∈ S 4; d = 3 => y1 ∈ S 2 and y5 ∈ S 4; both contradict S s2 = ∅!
      have hd2 : (y1 - y5).val = 2 := by
        rcases hd with h1 | h2 | h3
        · exfalso
          have heq : y1 = y5 + 1 := by simpa using zmod_eq_add_nat_of_val y1 y5 1 (by omega) h1
          have hy5_S2 : y5 ∈ S 2 := (hS_mem 2 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
            by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
          have hy1_S4 : y1 ∈ S 4 := (hS_mem 4 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
            by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
          rcases hs2 with rfl | rfl
          · exact Finset.notMem_empty _ (hSs2 ▸ hy5_S2)
          · exact Finset.notMem_empty _ (hSs2 ▸ hy1_S4)
        · exact h2
        · exfalso
          have heq : y1 = y5 + 3 := by simpa using zmod_eq_add_nat_of_val y1 y5 3 (by omega) h3
          have hy1_S2 : y1 ∈ S 2 := (hS_mem 2 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
            by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
          have hy5_S4 : y5 ∈ S 4 := (hS_mem 4 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
            by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
          rcases hs2 with rfl | rfl
          · exact Finset.notMem_empty _ (hSs2 ▸ hy1_S2)
          · exact Finset.notMem_empty _ (hSs2 ▸ hy5_S4)
      have heq : y1 = y5 + 2 := by simpa using zmod_eq_add_nat_of_val y1 y5 2 (by omega) hd2
      have hy1_S3 : y1 ∈ S 3 := (hS_mem 3 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
        by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
      have hy5_S3 : y5 ∈ S 3 := (hS_mem 3 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
        by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
      rcases h15_min with h1le | h5le
      · have hS1_eq : S 1 = {y1} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (S 1).card = 1)
          have : y1 = a := Finset.mem_singleton.mp (ha ▸ hy1); rwa [← this] at ha
        refine ⟨1, s2, Or.inl rfl, hs2, ?_⟩
        change (S 1 ∪ S s2 ∪ S 3).card ≤ 3
        rw [hS1_eq, hSs2, Finset.union_empty]
        have : ({y1} ∪ S 3) = S 3 := Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy1_S3)
        rw [this]; exact hS3_le3
      · have hS5_eq : S 5 = {y5} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (S 5).card = 1)
          have : y5 = a := Finset.mem_singleton.mp (ha ▸ hy5); rwa [← this] at ha
        refine ⟨5, s2, Or.inr rfl, hs2, ?_⟩
        change (S 5 ∪ S s2 ∪ S 3).card ≤ 3
        rw [hS5_eq, hSs2, Finset.union_empty]
        have : ({y5} ∪ S 3) = S 3 := Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy5_S3)
        rw [this]; exact hS3_le3
  · -- Both S 2 and S 4 are nonempty!
    push Not at h24_0
    by_cases h24_1 : (S 2).card ≤ 1 ∨ (S 4).card ≤ 1
    · -- Subcase 2: min(|S 2|, |S 4|) = 1!
      have hex1 : ∃ s1, (s1 = 1 ∨ s1 = 5) ∧ (S s1).card ≤ 1 := by
        rcases h15_min with h | h
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨5, Or.inr rfl, h⟩
      have hex2 : ∃ s2, (s2 = 2 ∨ s2 = 4) ∧ (S s2).card = 1 := by
        rcases h24_1 with h | h
        · exact ⟨2, Or.inl rfl, by omega⟩
        · exact ⟨4, Or.inr rfl, by omega⟩
      obtain ⟨s1, hs1, hcs1⟩ := hex1
      obtain ⟨s2, hs2, hcs2⟩ := hex2
      by_cases hS3_1 : (S 3).card ≤ 1
      · refine ⟨s1, s2, hs1, hs2, ?_⟩
        change (S s1 ∪ S s2 ∪ S 3).card ≤ 3
        have h1 := Finset.card_union_le (S s1 ∪ S s2) (S 3)
        have h2 := Finset.card_union_le (S s1) (S s2)
        omega
      · -- |S 3| >= 2! Pick two distinct elements z1, z2 ∈ S 3 with z2 = z1 + 1 or z2 = z1 + 2!
        obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (S 3).card)
        obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz1]; omega : 0 < ((S 3).erase z1).card)
        have hz_ne : z2 ≠ z1 := (Finset.mem_erase.mp hz2).1
        have hz2' : z2 ∈ S 3 := (Finset.mem_erase.mp hz2).2
        have hwin := hS3_sub z1 hz1 z2 hz2'
        have hstep : z2 = z1 + 1 ∨ z2 = z1 + 2 ∨ z1 = z2 + 1 ∨ z1 = z2 + 2 := by
          have hv := hwin
          have : (z2 - z1 + 2).val = 0 ∨ (z2 - z1 + 2).val = 1 ∨ (z2 - z1 + 2).val = 2 ∨
                 (z2 - z1 + 2).val = 3 ∨ (z2 - z1 + 2).val = 4 := by omega
          rcases this with h0 | h1 | h2 | h3 | h4
          · right; right; right
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 0 (by omega) (by convert h0 using 2; ring)
            norm_num at e; linear_combination -e
          · right; right; left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 1 (by omega) (by convert h1 using 2; ring)
            norm_num at e; linear_combination -e
          · exfalso
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 2 (by omega) (by convert h2 using 2; ring)
            norm_num at e; exact hz_ne (by linear_combination e)
          · left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
          · right; left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 4 (by omega) (by convert h4 using 2; ring)
            norm_num at e; linear_combination e
        have hS3_ne3 : (S 3).card = 2 := by
          by_contra hne2
          have h3 : (S 3).card = 3 := by omega
          -- If |S 3| = 3, then S 3 = {w0, w0 + 1, w0 + 2}, forcing w0+1, w0+2 ∈ S 2 AND w0, w0+1 ∈ S 4!
          let T := (S 3).image (fun w => (w - z1 + 2).val)
          have hTne : T.Nonempty := ⟨_, Finset.mem_image.mpr ⟨z1, hz1, rfl⟩⟩
          let m0 := T.min' hTne
          obtain ⟨w0, hw0, hw0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
          have hsub3 : S 3 ⊆ {w0, w0 + 1, w0 + 2} := by
            intro w hw
            have hlt := hS3_sub w0 hw0 w hw
            have hle : m0 ≤ (w - z1 + 2).val := Finset.min'_le T _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
            have hm5 : m0 < 5 := by dsimp only [m0]; rw [← hw0_eq]; exact hS3_sub z1 hz1 w0 hw0
            have hw5 : (w - z1 + 2).val < 5 := hS3_sub z1 hz1 w hw
            have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
            have hdiff : (w - w0).val = (w - z1 + 2).val - m0 := by
              have heq : w - w0 = (w - z1 + 2) - (w0 - z1 + 2) := by ring
              rw [heq]
              have hadd : ((w - z1 + 2) - (w0 - z1 + 2) + (w0 - z1 + 2)).val = (w - z1 + 2).val := by congr 1; ring
              rw [ZMod.val_add, hw0_eq] at hadd
              have hlt1 := ZMod.val_lt ((w - z1 + 2) - (w0 - z1 + 2))
              by_cases hsm : ((w - z1 + 2) - (w0 - z1 + 2)).val + m0 < L
              · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
                have hlt' : (w - w0 + 2).val < 5 := hlt; rw [heq] at hlt'
                rw [ZMod.val_add, h2v] at hlt'
                by_cases hsm2 : ((w - z1 + 2) - (w0 - z1 + 2)).val + 2 < L
                · rw [Nat.mod_eq_of_lt hsm2] at hlt'; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'; omega
            have hval_le2 : (w - w0).val ≤ 2 := by
              rw [ZMod.val_add, h2v, Nat.mod_eq_of_lt (by omega)] at hlt; omega
            have : (w - w0).val = 0 ∨ (w - w0).val = 1 ∨ (w - w0).val = 2 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with h0 | h1 | h2
            · left; simpa using zmod_eq_add_nat_of_val w w0 0 (by omega) h0
            · right; left; simpa using zmod_eq_add_nat_of_val w w0 1 (by omega) h1
            · right; right; simpa using zmod_eq_add_nat_of_val w w0 2 (by omega) h2
          have hcard_tri : ({w0, w0 + 1, w0 + 2} : Finset (ZMod L)).card = 3 := by
            have h01 : w0 ≠ w0 + 1 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have h02 : w0 ≠ w0 + 2 := fun h => by
              have : (2 : ZMod L) = 0 := by linear_combination -h
              have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
              have := congrArg ZMod.val this; rw [h2v, ZMod.val_zero] at this; omega
            have h12 : w0 + 1 ≠ w0 + 2 := fun h => h01 (by linear_combination h)
            simp [h01, h02, h12]
          have hS3_eq : S 3 = {w0, w0 + 1, w0 + 2} := Finset.eq_of_subset_of_card_le hsub3 (by omega)
          have hw0_1 : w0 + 1 ∈ S 3 := hS3_eq ▸ by simp
          have hw0_2 : w0 + 2 ∈ S 3 := hS3_eq ▸ by simp
          have hS2_ge2 : 2 ≤ (S 2).card := by
            have h1 : w0 + 1 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp hw0_1).1,
              by convert ((hS_mem 3 _).mp hw0).2 using 1; norm_num; ring⟩
            have h2 : w0 + 2 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp hw0_2).1,
              by convert ((hS_mem 3 _).mp hw0_1).2 using 1; norm_num; ring⟩
            have hne : w0 + 1 ≠ w0 + 2 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have hsub : {w0 + 1, w0 + 2} ⊆ S 2 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
          have hS4_ge2 : 2 ≤ (S 4).card := by
            have h1 : w0 ∈ S 4 := (hS_mem 4 _).mpr ⟨((hS_mem 3 _).mp hw0).1,
              by convert ((hS_mem 3 _).mp hw0_1).2 using 1; norm_num; ring⟩
            have h2 : w0 + 1 ∈ S 4 := (hS_mem 4 _).mpr ⟨((hS_mem 3 _).mp hw0_1).1,
              by convert ((hS_mem 3 _).mp hw0_2).2 using 1; norm_num; ring⟩
            have hne : w0 ≠ w0 + 1 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have hsub : {w0, w0 + 1} ⊆ S 4 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
          rcases hs2 with rfl | rfl <;> omega
        -- Now |S 3| = 2, and either adj (diff 1 => S s2 ⊆ S 3!) or gap 2 (diff 2 => S s1 ⊆ S 3!)
        have hstep1_ok : ∀ a ∈ S 3, a + 1 ∈ S 3 →
            (S s1 ∪ S s2 ∪ S 3).card ≤ 3 := by
          intro a ha ha1
          have ha_S4 : a ∈ S 4 := (hS_mem 4 a).mpr ⟨((hS_mem 3 a).mp ha).1,
            by convert ((hS_mem 3 _).mp ha1).2 using 1; norm_num; ring⟩
          have ha1_S2 : a + 1 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp ha1).1,
            by convert ((hS_mem 3 a).mp ha).2 using 1; norm_num; ring⟩
          have hSs2_sub : S s2 ⊆ S 3 := by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcs2
            rcases hs2 with rfl | rfl
            · have : a + 1 = u := Finset.mem_singleton.mp (hu ▸ ha1_S2)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha1
            · have : a = u := Finset.mem_singleton.mp (hu ▸ ha_S4)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha
          have hu_eq : S s1 ∪ S s2 ∪ S 3 = S s1 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (hSs2_sub h)
              · exact Or.inr h
            · rintro (h | h); exact Or.inl (Or.inl h); exact Or.inr h
          rw [hu_eq]
          have := Finset.card_union_le (S s1) (S 3); omega
        have hstep2_ok : ∀ a ∈ S 3, a + 2 ∈ S 3 →
            (S s1 ∪ S s2 ∪ S 3).card ≤ 3 := by
          intro a ha ha2
          have ha_S5 : a ∈ S 5 := (hS_mem 5 a).mpr ⟨((hS_mem 3 a).mp ha).1,
            by convert ((hS_mem 3 _).mp ha2).2 using 1; norm_num; ring⟩
          have ha2_S1 : a + 2 ∈ S 1 := (hS_mem 1 _).mpr ⟨((hS_mem 3 _).mp ha2).1,
            by convert ((hS_mem 3 a).mp ha).2 using 1; norm_num; ring⟩
          have hSs1_sub : S s1 ⊆ S 3 := by
            have hpos : 0 < (S s1).card := by
              rcases hs1 with rfl | rfl
              · exact Finset.card_pos.mpr ⟨_, ha2_S1⟩
              · exact Finset.card_pos.mpr ⟨_, ha_S5⟩
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (S s1).card = 1)
            rcases hs1 with rfl | rfl
            · have : a + 2 = u := Finset.mem_singleton.mp (hu ▸ ha2_S1)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha2
            · have : a = u := Finset.mem_singleton.mp (hu ▸ ha_S5)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha
          have hu_eq : S s1 ∪ S s2 ∪ S 3 = S s2 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro ((h | h) | h)
              · exact Or.inr (hSs1_sub h)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h); exact Or.inl (Or.inr h); exact Or.inr h
          rw [hu_eq]
          have := Finset.card_union_le (S s2) (S 3); omega
        refine ⟨s1, s2, hs1, hs2, ?_⟩
        rcases hstep with rfl | rfl | rfl | rfl
        · exact hstep1_ok z1 hz1 hz2'
        · exact hstep2_ok z1 hz1 hz2'
        · exact hstep1_ok z2 hz2' hz1
        · exact hstep2_ok z2 hz2' hz1
    · -- Subcase 3: |S 2| >= 2 AND |S 4| >= 2!
      push Not at h24_1
      obtain ⟨y4a, hy4a⟩ := Finset.card_pos.mp (by omega : 0 < (S 4).card)
      obtain ⟨y4b, hy4b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy4a]; omega : 0 < ((S 4).erase y4a).card)
      have hne4 : y4b ≠ y4a := (Finset.mem_erase.mp hy4b).1
      have hy4b' : y4b ∈ S 4 := (Finset.mem_erase.mp hy4b).2
      obtain ⟨x2a, hx2a⟩ := Finset.card_pos.mp (by omega : 0 < (S 2).card)
      -- Every y ∈ S 4 satisfies (y - x2a + 3).val < 5, and diff of any two in S 4 cannot be 2 (hno6) or 4 (hno4B)!
      have h4_no2 : ∀ u ∈ S 4, u + 2 ∉ S 4 := fun u hu hu2 =>
        (hno6 u ((hS_mem 4 u).mp hu).1).1 (by convert ((hS_mem 4 _).mp hu2).2 using 1; norm_num; ring)
      have h4_no4 : ∀ u ∈ S 4, u + 4 ∉ S 4 := fun u hu hu4 =>
        hno4B u ((hS_mem 4 u).mp hu).1 ((hS_mem 4 _).mp hu4).1
      -- Pick min of (y - x2a + 3).val in S 4 -> y0!
      let T4 := (S 4).image (fun y => (y - x2a + 3).val)
      have hT4ne : T4.Nonempty := ⟨_, Finset.mem_image.mpr ⟨y4a, hy4a, rfl⟩⟩
      let m4 := T4.min' hT4ne
      obtain ⟨y0, hy0, hy0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T4 hT4ne)
      have hS4_diff : ∀ y ∈ S 4, y = y0 ∨ y = y0 + 1 ∨ y = y0 + 3 := by
        intro y hy
        have hlt_y : (y - x2a + 3).val < 5 := by simpa using hS_win 2 4 (by omega) (by omega) rfl x2a hx2a y hy
        have hlt_0 : m4 < 5 := by dsimp only [m4]; rw [← hy0_eq]; simpa using hS_win 2 4 (by omega) (by omega) rfl x2a hx2a y0 hy0
        have hle : m4 ≤ (y - x2a + 3).val := Finset.min'_le T4 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        have hsub : (y - y0).val = (y - x2a + 3).val - m4 := by
          have heq : y - y0 = (y - x2a + 3) - (y0 - x2a + 3) := by ring
          rw [heq]
          have hadd : ((y - x2a + 3) - (y0 - x2a + 3) + (y0 - x2a + 3)).val = (y - x2a + 3).val := by congr 1; ring
          rw [ZMod.val_add, hy0_eq] at hadd
          by_cases hsm : ((y - x2a + 3) - (y0 - x2a + 3)).val + m4 < L
          · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
          · have hlt_v := ZMod.val_lt ((y - x2a + 3) - (y0 - x2a + 3))
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
        have : (y - y0).val = 0 ∨ (y - y0).val = 1 ∨ (y - y0).val = 2 ∨ (y - y0).val = 3 ∨ (y - y0).val = 4 := by omega
        rcases this with h0 | h1 | h2 | h3 | h4
        · left; simpa using zmod_eq_add_nat_of_val y y0 0 (by omega) h0
        · right; left; simpa using zmod_eq_add_nat_of_val y y0 1 (by omega) h1
        · exact absurd (by simpa [zmod_eq_add_nat_of_val y y0 2 (by omega) h2] using hy) (h4_no2 y0 hy0)
        · right; right; simpa using zmod_eq_add_nat_of_val y y0 3 (by omega) h3
        · exact absurd (by simpa [zmod_eq_add_nat_of_val y y0 4 (by omega) h4] using hy) (h4_no4 y0 hy0)
      have hS4_not13 : ¬ (y0 + 1 ∈ S 4 ∧ y0 + 3 ∈ S 4) := fun ⟨h1, h3⟩ =>
        h4_no2 (y0 + 1) h1 (by convert h3 using 1; ring)
      by_cases hy01 : y0 + 1 ∈ S 4
      · -- Case 3a: S 4 = {y0, y0 + 1}! Pick P = {5, 4, 3, 6} -> S 5 = {y0} ⊆ S 4, and S 3 \ {y0, y0+1} has size ≤ 1!
        have hS4_eq : S 4 ⊆ {y0, y0 + 1} := by
          intro y hy; rcases hS4_diff y hy with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd ⟨hy01, hy⟩ hS4_not13
        have hy0B : y0 ∈ B := ((hS_mem 4 y0).mp hy0).1
        have hy01B : y0 + 1 ∈ B := ((hS_mem 4 _).mp hy01).1
        have hy04A : y0 + 4 ∈ A := ((hS_mem 4 y0).mp hy0).2
        have hy05A : y0 + 5 ∈ A := by convert ((hS_mem 4 _).mp hy01).2 using 1; norm_num; ring
        have hy0_S5 : y0 ∈ S 5 := (hS_mem 5 y0).mpr ⟨hy0B, hy05A⟩
        have hy01_S3 : y0 + 1 ∈ S 3 := (hS_mem 3 _).mpr ⟨hy01B, by convert hy04A using 1; norm_num; ring⟩
        -- Every x ∈ S 2 satisfies (x - y0).val ∈ {0, 1, 2, 3}!
        have hS2_in : ∀ x ∈ S 2, x = y0 ∨ x = y0 + 1 ∨ x = y0 + 2 ∨ x = y0 + 3 := by
          intro x hx
          have h1 := hS_win 4 2 (by omega) (by omega) rfl y0 hy0 x hx
          have h2 := hS_win 4 2 (by omega) (by omega) rfl (y0 + 1) hy01 x hx
          simp only [show (2 - 1 : ℕ) = 1 by omega, Nat.cast_one] at h1 h2
          -- h1: (x - y0 + 1).val < 5; h2: (x - (y0 + 1) + 1).val = (x - y0).val < 5!
          have h2' : (x - y0).val < 5 := by convert h2 using 2; ring
          have h1' : (x - y0).val ≠ 4 := by
            intro h4
            rw [ZMod.val_add, h4, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          have : (x - y0).val = 0 ∨ (x - y0).val = 1 ∨ (x - y0).val = 2 ∨ (x - y0).val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · left; simpa using zmod_eq_add_nat_of_val x y0 0 (by omega) h0
          · right; left; simpa using zmod_eq_add_nat_of_val x y0 1 (by omega) h1
          · right; right; left; simpa using zmod_eq_add_nat_of_val x y0 2 (by omega) h2
          · right; right; right; simpa using zmod_eq_add_nat_of_val x y0 3 (by omega) h3
        -- Show S 5 ⊆ {y0} using |S 2| >= 2 (forces an element of S 1 in {y0+1, y0+2, y0+3})!
        have hS5_sub : S 5 ⊆ {y0} := by
          -- First find some x1 ∈ S 2 with x1 ≠ y0, so x1 ∈ {y0+1, y0+2, y0+3}!
          obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by
            have h1 := Finset.card_erase_le (s := S 2) (a := y0)
            by_cases hm : y0 ∈ S 2
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega : 0 < ((S 2).erase y0).card)
          have hx1_ne : x1 ≠ y0 := (Finset.mem_erase.mp hx1).1
          have hx1' : x1 ∈ S 2 := (Finset.mem_erase.mp hx1).2
          have hno5_m1 : y0 - 1 ∉ S 5 := fun h =>
            (hno6 (y0 - 1) ((hS_mem 5 _).mp h).1).1 (by convert hy05A using 1; ring)
          have hno5_p1 : y0 + 1 ∉ S 5 := fun h =>
            (hno6 y0 hy0B).1 (by convert ((hS_mem 5 _).mp h).2 using 1; norm_num; ring)
          have hno5_p2 : y0 + 2 ∉ S 5 := fun h =>
            (hno6 (y0 + 1) hy01B).1 (by convert ((hS_mem 5 _).mp h).2 using 1; norm_num; ring)
          have hno5_m3 : y0 - 3 ∉ S 5 := fun h =>
            hno4B (y0 - 3) ((hS_mem 5 _).mp h).1 (by convert hy01B using 1; ring)
          -- Helper: if u ∈ S 1 and u = y0 + 3, every z ∈ S 5 has z = y0 (since z ∈ {y0, y0+1, y0+2}!)
          -- If u ∈ S 1 and u = y0 + 2 (and y0+2 ∈ B), z ∈ {y0-1, y0, y0+1} -> z = y0!
          -- If u ∈ S 1 and u = y0 + 1 (and y0+2 ∈ B), z ∈ {y0-2, y0-1, y0} and y0-2 ∉ B (dist 4 from y0+2)!
          have hS5_of_S1 : ∀ u ∈ S 1, (u = y0 + 3 ∨ (u = y0 + 2 ∧ y0 + 2 ∈ B) ∨ (u = y0 + 1 ∧ y0 + 2 ∈ B)) →
              S 5 ⊆ {y0} := by
            intro u hu hcase z hz
            rw [Finset.mem_singleton]
            have hd := h15_diff u hu z hz
            rcases hcase with rfl | ⟨rfl, hB2⟩ | ⟨rfl, hB2⟩
            · rcases hd with h1 | h2 | h3
              · exfalso; exact hno5_p2 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 3) z 1 (by omega) h1
                  have : z = y0 + 2 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso; exact hno5_p1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 3) z 2 (by omega) h2
                  have : z = y0 + 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · have e := zmod_eq_add_nat_of_val (y0 + 3) z 3 (by omega) h3
                norm_num at e; linear_combination -e
            · rcases hd with h1 | h2 | h3
              · exfalso; exact hno5_p1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 2) z 1 (by omega) h1
                  have : z = y0 + 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · have e := zmod_eq_add_nat_of_val (y0 + 2) z 2 (by omega) h2
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 2) z 3 (by omega) h3
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
            · rcases hd with h1 | h2 | h3
              · have e := zmod_eq_add_nat_of_val (y0 + 1) z 1 (by omega) h1
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 1) z 2 (by omega) h2
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso
                have e := zmod_eq_add_nat_of_val (y0 + 1) z 3 (by omega) h3
                have hz2 : z + 4 = y0 + 2 := by norm_num at e; linear_combination -e
                exact hno4B z ((hS_mem 5 z).mp hz).1 (hz2 ▸ hB2)
          by_cases h3 : y0 + 3 ∈ S 2
          · exact hS5_of_S1 (y0 + 3) ((hS_mem 1 _).mpr ⟨((hS_mem 2 _).mp h3).1, by convert hy04A using 1; norm_num; ring⟩) (Or.inl rfl)
          · by_cases h2 : y0 + 2 ∈ S 2
            · have hB2 : y0 + 2 ∈ B := ((hS_mem 2 _).mp h2).1
              -- Other element of S 2 must be y0 or y0 + 1!
              obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h2]; omega : 0 < ((S 2).erase (y0 + 2)).card)
              have hx2_ne : x2 ≠ y0 + 2 := (Finset.mem_erase.mp hx2).1
              have hx2' : x2 ∈ S 2 := (Finset.mem_erase.mp hx2).2
              rcases hS2_in x2 hx2' with hx2_eq | hx2_eq | hx2_eq | hx2_eq
              · exact hS5_of_S1 (y0 + 1) ((hS_mem 1 _).mpr ⟨hy01B, by convert ((hS_mem 2 _).mp hx2').2 using 1; rw [hx2_eq]; norm_num; ring⟩)
                  (Or.inr (Or.inr ⟨rfl, hB2⟩))
              · exact hS5_of_S1 (y0 + 2) ((hS_mem 1 _).mpr ⟨hB2, by convert ((hS_mem 2 _).mp hx2').2 using 1; rw [hx2_eq]; norm_num; ring⟩)
                  (Or.inr (Or.inl ⟨rfl, hB2⟩))
              · exact absurd hx2_eq hx2_ne
              · exact absurd (hx2_eq ▸ hx2') h3
            · -- Neither y0+2 nor y0+3 in S 2, so S 2 = {y0, y0 + 1}!
              have h0_in : y0 ∈ S 2 := by
                by_contra h0
                have hsub : S 2 ⊆ {y0 + 1} := by
                  intro x hx; rcases hS2_in x hx with rfl | rfl | rfl | rfl
                  · exact absurd hx h0
                  · simp
                  · exact absurd hx h2
                  · exact absurd hx h3
                have := Finset.card_le_card hsub; simp at this; omega
              have h1_in : y0 + 1 ∈ S 2 := by
                rcases hS2_in x1 hx1' with rfl | rfl | rfl | rfl
                · exact absurd rfl hx1_ne
                · exact hx1'
                · exact absurd hx1' h2
                · exact absurd hx1' h3
              -- Here y0+2 ∈ A (from y0 ∈ S 2) and y0+3 ∈ A (from y0+1 ∈ S 2)!
              -- So y0+1 ∈ S 1! Every z ∈ S 5 satisfies (y0+1 - z).val ∈ {1,2,3} => z ∈ {y0, y0-1, y0-2}.
              -- y0-1 ∉ S 5 (hno5_m1), and y0-2 ∉ S 5 because (y0-2)+5 = y0+3 ∈ A AND y0-2 ∈ B, wait: (y0-2)+6 = y0+4 ∈ A (hno6)!!
              intro z hz; rw [Finset.mem_singleton]
              have hy01_S1 : y0 + 1 ∈ S 1 := (hS_mem 1 _).mpr ⟨hy01B, by convert ((hS_mem 2 _).mp h0_in).2 using 1; norm_num; ring⟩
              rcases h15_diff (y0 + 1) hy01_S1 z hz with h1 | h2' | h3'
              · have e := zmod_eq_add_nat_of_val (y0 + 1) z 1 (by omega) h1
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 1) z 2 (by omega) h2'
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso
                have e := zmod_eq_add_nat_of_val (y0 + 1) z 3 (by omega) h3'
                have hz6 : z + 6 = y0 + 4 := by norm_num at e; linear_combination -e
                exact (hno6 z ((hS_mem 5 z).mp hz).1).1 (hz6 ▸ hy04A)
        -- Every z ∈ S 3 satisfies z ∈ {y0-1, y0, y0+1, y0+2}, and ¬ (y0-1 ∈ S 3 ∧ y0+2 ∈ S 3)!
        have hS3_in : ∀ z ∈ S 3, z = y0 - 1 ∨ z = y0 ∨ z = y0 + 1 ∨ z = y0 + 2 := by
          intro z hz
          have hw := hS3_sub (y0 + 1) hy01_S3 z hz
          have hw' : (z - y0 + 1).val < 5 := by convert hw using 2; ring
          have hne4 : (z - y0 + 1).val ≠ 4 := by
            intro h4
            have ez : z = y0 + 3 := by
              have e := zmod_eq_add_nat_of_val (z + 1) y0 4 (by omega) (by convert h4 using 2; ring)
              norm_num at e; linear_combination e
            exact (hno6 y0 hy0B).1 (by convert ((hS_mem 3 z).mp hz).2 using 1; rw [ez]; norm_num; ring)
          have : (z - y0 + 1).val = 0 ∨ (z - y0 + 1).val = 1 ∨ (z - y0 + 1).val = 2 ∨ (z - y0 + 1).val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 0 (by omega) (by convert h0 using 2; ring)
            norm_num at e; linear_combination e
          · right; left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 1 (by omega) (by convert h1 using 2; ring)
            norm_num at e; linear_combination e
          · right; right; left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 2 (by omega) (by convert h2 using 2; ring)
            norm_num at e; linear_combination e
          · right; right; right
            have e := zmod_eq_add_nat_of_val (z + 1) y0 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
        have hS3_notm1p2 : ¬ (y0 - 1 ∈ S 3 ∧ y0 + 2 ∈ S 3) := by
          intro ⟨hm1, hp2⟩
          have hw := hS3_sub (y0 - 1) hm1 (y0 + 2) hp2
          have h5 : ((y0 + 2) - (y0 - 1) + 2 : ZMod L) = (5 : ZMod L) := by ring
          have h5v : (5 : ZMod L).val = 5 := by simpa using ZMod.val_natCast_of_lt (by omega : 5 < L)
          rw [h5, h5v] at hw; omega
        refine ⟨5, 4, Or.inr rfl, Or.inr rfl, ?_⟩
        by_cases hm1 : y0 - 1 ∈ S 3
        · have hsub : S 5 ∪ S 4 ∪ S 3 ⊆ {y0 - 1, y0, y0 + 1} := by
            intro z hz
            rcases Finset.mem_union.mp hz with h54 | h3
            · rcases Finset.mem_union.mp h54 with h5 | h4
              · have := hS5_sub h5; simp at this; simp [this]
              · have := hS4_eq h4; simp at this ⊢; rcases this with rfl | rfl <;> simp
            · rcases hS3_in z h3 with rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd ⟨hm1, h3⟩ hS3_notm1p2
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
        · have hsub : S 5 ∪ S 4 ∪ S 3 ⊆ {y0, y0 + 1, y0 + 2} := by
            intro z hz
            rcases Finset.mem_union.mp hz with h54 | h3
            · rcases Finset.mem_union.mp h54 with h5 | h4
              · have := hS5_sub h5; simp at this; simp [this]
              · have := hS4_eq h4; simp at this ⊢; rcases this with rfl | rfl <;> simp
            · rcases hS3_in z h3 with rfl | rfl | rfl | rfl
              · exact absurd h3 hm1
              · simp
              · simp
              · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
      · -- Case 3b: S 4 = {y0, y0 + 3}! Pick P = {1, 2, 3, 6} -> S 1 ∪ S 2 ∪ S 3 ⊆ {y0+1, y0+2, y0+3}!
        have hy03 : y0 + 3 ∈ S 4 := by
          by_contra h3
          have hsub : S 4 ⊆ {y0} := by
            intro y hy; rcases hS4_diff y hy with rfl | rfl | rfl
            · simp
            · exact absurd hy hy01
            · exact absurd hy h3
          have := Finset.card_le_card hsub; simp at this; omega
        have hy0B : y0 ∈ B := ((hS_mem 4 y0).mp hy0).1
        have hy03B : y0 + 3 ∈ B := ((hS_mem 4 _).mp hy03).1
        have hy04A : y0 + 4 ∈ A := ((hS_mem 4 y0).mp hy0).2
        have hy07A : y0 + 7 ∈ A := by convert ((hS_mem 4 _).mp hy03).2 using 1; norm_num; ring
        have hS2_sub : S 2 ⊆ {y0 + 2, y0 + 3} := by
          intro x hx
          have h1 := hS_win 4 2 (by omega) (by omega) rfl y0 hy0 x hx
          have h2 := hS_win 4 2 (by omega) (by omega) rfl (y0 + 3) hy03 x hx
          simp only [show (2 - 1 : ℕ) = 1 by omega, Nat.cast_one] at h1 h2
          -- h1: (x - y0 + 1).val < 5; h2: (x - y0 - 2).val < 5!
          have hsub : (x - y0 + 1).val = (x - (y0 + 3) + 1).val + 3 ∨
              (x - (y0 + 3) + 1).val + 3 = (x - y0 + 1).val + L := by
            have hadd : ((x - (y0 + 3) + 1) + 3).val = (x - y0 + 1).val := by congr 1; ring
            have h3v : (3 : ZMod L).val = 3 := by simpa using ZMod.val_natCast_of_lt (by omega : 3 < L)
            rw [ZMod.val_add, h3v] at hadd
            by_cases hsm : (x - (y0 + 3) + 1).val + 3 < L
            · left; rw [Nat.mod_eq_of_lt hsm] at hadd; exact hadd.symm
            · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
          have hv : (x - y0 + 1).val = 3 ∨ (x - y0 + 1).val = 4 := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hv with h3 | h4
          · left
            have e := zmod_eq_add_nat_of_val (x + 1) y0 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
          · right
            have e := zmod_eq_add_nat_of_val (x + 1) y0 4 (by omega) (by convert h4 using 2; ring)
            norm_num at e; linear_combination e
        have hy02_S2 : y0 + 2 ∈ S 2 := by
          by_contra h2
          have hsub : S 2 ⊆ {y0 + 3} := by
            intro x hx; have := hS2_sub hx; simp at this ⊢; rcases this with rfl | rfl
            · exact absurd hx h2
            · rfl
          have := Finset.card_le_card hsub; simp at this; omega
        have hy03_S2 : y0 + 3 ∈ S 2 := by
          by_contra h3
          have hsub : S 2 ⊆ {y0 + 2} := by
            intro x hx; have := hS2_sub hx; simp at this ⊢; rcases this with rfl | rfl
            · rfl
            · exact absurd hx h3
          have := Finset.card_le_card hsub; simp at this; omega
        have hy05A : y0 + 5 ∈ A := by convert ((hS_mem 2 _).mp hy03_S2).2 using 1; norm_num; ring
        have hy0_S5 : y0 ∈ S 5 := (hS_mem 5 y0).mpr ⟨hy0B, hy05A⟩
        have hy02_S3 : y0 + 2 ∈ S 3 := (hS_mem 3 _).mpr ⟨((hS_mem 2 _).mp hy02_S2).1, by convert hy05A using 1; norm_num; ring⟩
        refine ⟨1, 2, Or.inl rfl, Or.inl rfl, ?_⟩
        have hsub : S 1 ∪ S 2 ∪ S 3 ⊆ {y0 + 1, y0 + 2, y0 + 3} := by
          intro z hz
          rcases Finset.mem_union.mp hz with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · -- z ∈ S 1: by h15_diff with y0 ∈ S 5, z ∈ {y0+1, y0+2, y0+3}!
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases h15_diff z h1 y0 hy0_S5 with d1 | d2 | d3
              · left; simpa using zmod_eq_add_nat_of_val z y0 1 (by omega) d1
              · right; left; simpa using zmod_eq_add_nat_of_val z y0 2 (by omega) d2
              · right; right; simpa using zmod_eq_add_nat_of_val z y0 3 (by omega) d3
            · have := hS2_sub h2; simp at this ⊢; rcases this with rfl | rfl <;> simp
          · -- z ∈ S 3: by hS3_sub with y0+2 ∈ S 3, (z - y0).val < 5; z=y0 forbidden (y0+3, y0+7 ∈ A), z=y0+4 forbidden (y0, y0+4 ∈ B)!
            have hw := hS3_sub (y0 + 2) hy02_S3 z h3
            have hw' : (z - y0).val < 5 := by convert hw using 2; ring
            have hne0 : (z - y0).val ≠ 0 := fun h0 => by
              have ez : z = y0 := by simpa using zmod_eq_add_nat_of_val z y0 0 (by omega) h0
              exact hno4A (y0 + 3) (by convert ((hS_mem 3 z).mp h3).2 using 1; rw [ez]; norm_num) (by convert hy07A using 1; ring)
            have hne4 : (z - y0).val ≠ 4 := fun h4 => by
              have ez : z = y0 + 4 := by simpa using zmod_eq_add_nat_of_val z y0 4 (by omega) h4
              exact hno4B y0 hy0B (ez ▸ ((hS_mem 3 z).mp h3).1)
            have : (z - y0).val = 1 ∨ (z - y0).val = 2 ∨ (z - y0).val = 3 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with d1 | d2 | d3
            · left; simpa using zmod_eq_add_nat_of_val z y0 1 (by omega) d1
            · right; left; simpa using zmod_eq_add_nat_of_val z y0 2 (by omega) d2
            · right; right; simpa using zmod_eq_add_nat_of_val z y0 3 (by omega) d3
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_three

/-- **Theorem P2 (`d >= 2`):** If `u ≠ v` outside `O` (`L >= 13`) share a common neighbor `w`
outside `O` (`u ~ w ~ v`, a `P_2` in `S`) and `G[U]` has no `C_{L-2}`, then
`3 * min(d(u, O), d(v, O)) <= L + 4`. -/
theorem thm_p2_pair_bound_4 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * min A.card B.card ≤ L + 4 := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
  let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
  have hcard_eq : ∀ (z0 : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))).card := by
    intro z0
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
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z1 z2 : ZMod L), (toFin z1 - toFin z2).val = (z1 - z2).val := by
    intro z1 z2
    have h1 : toFin z1 = toFin z2 + ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z1 - toFin z2 = ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (z0 : V), z0 ∈ U → (∀ j, f j ≠ z0) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro z0 hzU hz_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hz_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hno6_dir : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → u0 ≠ w → w ≠ v0 →
      (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) → G.Adj u0 w → G.Adj w v0 →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au := by
    intro u0 v0 hu0 hv0 huv0 hu0w hwv0 hu0o hv0o h1w h2w Au Bv y hy
    have hv_y := (Finset.mem_filter.mp hy).2
    refine ⟨fun h6 => ?_, fun hm6 => ?_⟩
    · have hu_y6 := (Finset.mem_filter.mp h6).2
      have hadd6 : toFin (y + 6) = ⟨((toFin y).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add y 6
      rw [hadd6] at hu_y6
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v0 w u0 hv0 hwU hu0 huv0.symm hwv0.symm hu0w.symm
        hv0o hw_out hu0o h2w.symm h1w.symm (toFin y) 6 (by omega) (by omega) hv_y hu_y6
      rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno hcyc
    · have hu_ym6 := (Finset.mem_filter.mp hm6).2
      have hadd6 : toFin y = ⟨((toFin (y - 6)).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
        have := htoFin_add (y - 6) 6; simp only [Nat.cast_ofNat, sub_add_cancel] at this; exact this
      rw [hadd6] at hv_y
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u0 w v0 hu0 hwU hv0 huv0 hu0w hwv0
        hu0o hw_out hv0o h1w h2w (toFin (y - 6)) 6 (by omega) (by omega) hu_ym6 hv_y
      rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno hcyc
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
  -- Helper combining expansion + intersection bound on any oriented pair (Au, Bv)
  have hfinish : ∀ (Au Bv : Finset (ZMod L)),
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) →
      (∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au) →
      (Au.filter (fun x => x + 3 ∈ Au) = ∅ ∨
        ∃ x0 ∈ Au.filter (fun x => x + 3 ∈ Au),
          ∀ x ∈ Au.filter (fun x => x + 3 ∈ Au), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      2 * Au.card + Bv.card ≤ L + 4 := by
    intro Au Bv h4A h4B h6 hH3 hcr
    obtain ⟨s1, s2, hs1, hs2, hinter⟩ := p2_min_P4_inter_le_3 hL_ge Au Bv h4A h4B h6 hcr
    have hexp := p2_shift_expansion_ge hL_ge Au h4A hH3 s1 s2 hs1 hs2
    let P := Au.image (fun a => a - (s1 : ZMod L)) ∪ Au.image (fun a => a - (s2 : ZMod L)) ∪
             Au.image (fun a => a - 3) ∪ Au.image (fun a => a - 6)
    have hBI_sub : Bv ∩ P ⊆
        Bv.filter (fun y => y + (s1 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + (s2 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + 3 ∈ Au) := by
      intro y hy
      obtain ⟨hyB, hyP⟩ := Finset.mem_inter.mp hy
      rcases Finset.mem_union.mp hyP with h123 | h6m
      · rcases Finset.mem_union.mp h123 with h12 | h3m
        · rcases Finset.mem_union.mp h12 with h1m | h2m
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h1m
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2m
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h3m
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h6m
        exact absurd (by convert ha using 1; linear_combination -hae) (h6 y hyB).1
    have hBI_le : (Bv ∩ P).card ≤ 3 := le_trans (Finset.card_le_card hBI_sub) hinter
    have hu := Finset.card_union_add_card_inter Bv P
    have hleL : (Bv ∪ P).card ≤ L := by have := Finset.card_le_univ (Bv ∪ P); rwa [ZMod.card] at this
    change 2 * Au.card ≤ P.card + 1 at hexp
    omega
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  by_cases hBemp : H3B = ∅
  · have h1 := hfinish Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out)
      (hno6_dir v u hvU huU huv.symm hwv.symm huw.symm hv_out hu_out hadj_wv.symm hadj_uw.symm)
      (Or.inl hBemp) (hcr_gen v u hvU huU huv.symm hv_out hu_out)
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
    have h1 := hfinish Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out)
      (hno6_dir u v huU hvU huv huw hwv hu_out hv_out hadj_uw hadj_wv)
      hA_struct (hcr_gen u v huU hvU huv hu_out hv_out)
    omega

/-- Compact Bellman-Ford potential on 8-bit sliding window `(a0,a1,a2,a3,b0,b1,b2,b3)` for `d >= 4` `P_2`. -/
private def p2d4Phi (s : ℕ) : ℤ :=
  match s with
  | 8 => 1 | 12 => 2 | 17 => 2 | 19 => 2 | 22 => 1 | 35 => 1 | 38 => 3 | 40 => 1
  | 44 => 3 | 49 => 2 | 50 => 1 | 51 => 4 | 52 => 1 | 54 => 4 | 67 => 1 | 68 => 2
  | 70 => 3 | 72 => 2 | 76 => 5 | 97 => 1 | 98 => 3 | 99 => 4 | 100 => 3 | 102 => 6
  | 104 => 3 | 108 => 6 | 128 => 1 | 130 => 1 | 132 => 2 | 134 => 3 | 136 => 4 | 140 => 5
  | 192 => 2 | 194 => 3 | 196 => 5 | 198 => 6 | 200 => 5 | 204 => 8
  | _ => 0

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def p2d4State (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) : ℕ :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 +
  16 * b2n b0 + 32 * b2n b1 + 64 * b2n b2 + 128 * b2n b3

private lemma p2d4_step_check :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 a4 b4 : Bool,
      (!(a0 && a2) && !(a1 && a3) && !(a0 && a3) && !(a2 && a4) && !(a1 && a4) &&
       !(b0 && b2) && !(b1 && b3) && !(b0 && b3) && !(b2 && b4) && !(b1 && b4) &&
       !(a0 && b3) && !(b0 && a3) && !(a1 && b4) && !(a0 && b4) && !(b1 && a4) && !(b0 && a4)) = true →
      3 * ((b2n a4 : ℤ) + (b2n b4 : ℤ)) - 2 ≤
        p2d4Phi (p2d4State a1 a2 a3 a4 b1 b2 b3 b4) - p2d4Phi (p2d4State a0 a1 a2 a3 b0 b1 b2 b3) := by
  decide

/-- **Theorem P2 (`d >= 4`, zero error term!):** If `u ≠ v` outside `O` (`L >= 11` odd) share a common
neighbor `w` outside `O` and `G[U]` has neither `C_{L-2}` nor `C_{L-4}`, then
`3 * (d(u, O) + d(v, O)) <= 2 * L` (hence `3 * min(d(u, O), d(v, O)) <= L`). -/
theorem thm_p2_d4_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 11 ≤ L) (hL_odd : Odd L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4c : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * (A.card + B.card) ≤ 2 * L := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  -- Doubling map t ↦ 2 * t on ZMod L is a bijection because L is odd!
  have h2_inv : ∃ inv2 : ZMod L, 2 * inv2 = 1 := by
    rcases hL_odd with ⟨m, rfl⟩
    refine ⟨((m + 1 : ℕ) : ZMod (2 * m + 1)), ?_⟩
    have h1 : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
        (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := by push_cast; ring
    rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  obtain ⟨inv2, hinv2⟩ := h2_inv
  let dbl : ZMod L ≃ ZMod L :=
    { toFun := fun t => 2 * t
      invFun := fun t => inv2 * t
      left_inv := fun t => by calc inv2 * (2 * t) = (2 * inv2) * t := by ring
        _ = 1 * t := by rw [hinv2]
        _ = t := one_mul t
      right_inv := fun t => by calc 2 * (inv2 * t) = (2 * inv2) * t := by ring
        _ = 1 * t := by rw [hinv2]
        _ = t := one_mul t }
  let aB : ZMod L → Bool := fun t => decide (G.Adj u (f (toFin (2 * t))))
  let bB : ZMod L → Bool := fun t => decide (G.Adj v (f (toFin (2 * t))))
  have hno_self : ∀ (z0 : V) (hzU : z0 ∈ U) (hzo : ∀ j, f j ≠ z0) (s : ℕ),
      (s = 4 ∨ s = 6) → ∀ z : ZMod L, ¬ (G.Adj z0 (f (toFin z)) ∧ G.Adj z0 (f (toFin (z + (s : ZMod L))))) := by
    intro z0 hzU hzo s hs z ⟨h1, h2⟩
    rw [htoFin_add] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hzo (toFin z) s (by omega) (by omega) h1 h2
    rcases hs with rfl | rfl
    · rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno2 hcyc
    · rw [show L - 6 + 2 = L - 4 by omega] at hcyc; exact hno4c hcyc
  have hno_cross : ∀ (s : ℕ), (s = 6 ∨ s = 8) → ∀ z : ZMod L,
      ¬ (G.Adj u (f (toFin z)) ∧ G.Adj v (f (toFin (z + (s : ZMod L))))) ∧
      ¬ (G.Adj v (f (toFin z)) ∧ G.Adj u (f (toFin (z + (s : ZMod L))))) := by
    intro s hs z
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u w v huU hwU hvU huv huw hwv
        hu_out hw_out hv_out hadj_uw hadj_wv (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4c hcyc
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v w u hvU hwU huU huv.symm hwv.symm huw.symm
        hv_out hw_out hu_out hadj_wv.symm hadj_uw.symm (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4c hcyc
  have hstep : ∀ t : ZMod L,
      3 * ((b2n (aB (t + 4)) : ℤ) + (b2n (bB (t + 4)) : ℤ)) - 2 ≤
        p2d4Phi (p2d4State (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4))
                           (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4))) -
        p2d4Phi (p2d4State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3))
                           (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3))) := by
    intro t
    apply p2d4_step_check
    have ha_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3) → !(aB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [aB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj u (f (toFin (2 * x))) := by
        by_contra hn; simp [hn] at h
      have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by
        by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl
      · exact hno_self u huU hu_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 6 (Or.inr rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hb_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3) → !(bB x && bB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [bB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
      have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl
      · exact hno_self v hvU hv_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 6 (Or.inr rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hab_step : ∀ (x : ZMod L) (d : ℕ), (d = 3 ∨ d = 4) →
        !(aB x && bB (x + (d : ZMod L))) = true ∧ !(bB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      constructor
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj u (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have c1 : !(aB t && aB (t + 2)) = true := by simpa using ha_step t 2 (Or.inl rfl)
    have c2 : !(aB (t + 1) && aB (t + 3)) = true := by
      have h := ha_step (t + 1) 2 (Or.inl rfl)
      rwa [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h
    have c3 : !(aB t && aB (t + 3)) = true := by simpa using ha_step t 3 (Or.inr rfl)
    have c4 : !(aB (t + 2) && aB (t + 4)) = true := by
      have h := ha_step (t + 2) 2 (Or.inl rfl)
      rwa [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c5 : !(aB (t + 1) && aB (t + 4)) = true := by
      have h := ha_step (t + 1) 3 (Or.inr rfl)
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c6 : !(bB t && bB (t + 2)) = true := by simpa using hb_step t 2 (Or.inl rfl)
    have c7 : !(bB (t + 1) && bB (t + 3)) = true := by
      have h := hb_step (t + 1) 2 (Or.inl rfl)
      rwa [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h
    have c8 : !(bB t && bB (t + 3)) = true := by simpa using hb_step t 3 (Or.inr rfl)
    have c9 : !(bB (t + 2) && bB (t + 4)) = true := by
      have h := hb_step (t + 2) 2 (Or.inl rfl)
      rwa [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c10 : !(bB (t + 1) && bB (t + 4)) = true := by
      have h := hb_step (t + 1) 3 (Or.inr rfl)
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c11 : !(aB t && bB (t + 3)) = true := by simpa using (hab_step t 3 (Or.inl rfl)).1
    have c12 : !(bB t && aB (t + 3)) = true := by simpa using (hab_step t 3 (Or.inl rfl)).2
    have c13 : !(aB (t + 1) && bB (t + 4)) = true := by
      have h := (hab_step (t + 1) 3 (Or.inl rfl)).1
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c14 : !(aB t && bB (t + 4)) = true := by simpa using (hab_step t 4 (Or.inr rfl)).1
    have c15 : !(bB (t + 1) && aB (t + 4)) = true := by
      have h := (hab_step (t + 1) 3 (Or.inl rfl)).2
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c16 : !(bB t && aB (t + 4)) = true := by simpa using (hab_step t 4 (Or.inr rfl)).2
    simp only [Bool.decide_eq_true] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]; rfl
  let Φ : ZMod L → ℤ := fun t =>
    p2d4Phi (p2d4State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3))
                       (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)))
  have hsum_le : ∑ t : ZMod L, (3 * ((b2n (aB (t + 4)) : ℤ) + (b2n (bB (t + 4)) : ℤ)) - 2) ≤
      ∑ t : ZMod L, (Φ (t + 1) - Φ t) := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    have h := hstep t
    dsimp only [Φ]
    have e1 : t + 1 + 1 = t + 2 := by ring
    have e2 : t + 1 + 2 = t + 3 := by ring
    have e3 : t + 1 + 3 = t + 4 := by ring
    rw [e1, e2, e3]; exact h
  have htele : ∑ t : ZMod L, (Φ (t + 1) - Φ t) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t : ZMod L, Φ (t + 1) = ∑ t : ZMod L, Φ t :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  have hsum_card : ∀ (z0 : V), (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 4)))))) : ℤ)) =
      (((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card : ℤ) := by
    intro z0
    have hshift : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 4)))))) : ℤ)) =
        ∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ) :=
      Fintype.sum_equiv (Equiv.addRight (4 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift]
    have hdbl : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ)) =
        ∑ z : ZMod L, (b2n (decide (G.Adj z0 (f (toFin z)))) : ℤ) :=
      Fintype.sum_equiv dbl _ _ (fun _ => rfl)
    rw [hdbl]
    let toFinEquiv : ZMod L ≃ Fin L :=
      { toFun := toFin
        invFun := fun x => (x.val : ZMod L)
        left_inv := fun z => ZMod.natCast_zmod_val z
        right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
    have hfin : (∑ z : ZMod L, (b2n (decide (G.Adj z0 (f (toFin z)))) : ℤ)) =
        ∑ x : Fin L, (b2n (decide (G.Adj z0 (f x))) : ℤ) :=
      Fintype.sum_equiv toFinEquiv _ _ (fun _ => rfl)
    rw [hfin]
    have hite : ∀ x : Fin L, (b2n (decide (G.Adj z0 (f x))) : ℤ) = if G.Adj z0 (f x) then 1 else 0 := by
      intro x; by_cases h : G.Adj z0 (f x) <;> simp [b2n, h]
    simp_rw [hite, Finset.sum_boole]
  rw [htele, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card] at hsum_le
  have hAeq := hsum_card u
  have hBeq := hsum_card v
  dsimp only [aB, bB] at hsum_le
  rw [hAeq, hBeq] at hsum_le
  simp only [nsmul_eq_mul] at hsum_le
  zify; linarith

end OddCycleLibC1


/-!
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

/-- **`P_2` `H_big` Edge Split:** If `H ⊆ S` has no `P_2` inside `S` (no two distinct vertices of `H`
share a common neighbor in `S`), then every `w ∈ S` has at most `1` neighbor in `H`, hence
`2 * e(G[S]) ≤ 2 * e(G[S \ H]) + 2 * (S \ H).card + H.card`. -/
lemma p2_Hbig_edge_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S H : Finset V) (hsub : H ⊆ S)
    (hnoP2 : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ∀ w ∈ S, ¬ (G.Adj u w ∧ G.Adj w v)) :
    2 * (G.induce (S : Set V)).edgeFinset.card ≤
      2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card +
        2 * (S \ H).card + H.card := by
  have hdisj : Disjoint (S \ H) H := Finset.sdiff_disjoint
  have hunion : (S \ H) ∪ H = S := Finset.sdiff_union_of_subset hsub
  have hsplit : (G.induce (S : Set V)).edgeFinset.card =
      (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card +
      (G.induce (H : Set V)).edgeFinset.card + crossEdges G (S \ H) H := by
    let A := S \ H
    have hdisjA : Disjoint A H := hdisj
    have hunionA : A ∪ H = S := hunion
    have hsum := sum_induce_degrees_eq_twice_edges G S
    have hdeg_split : ∀ x ∈ S, (S.filter (G.Adj x)).card =
        (A.filter (G.Adj x)).card + (H.filter (G.Adj x)).card := by
      intro x _
      conv_lhs => rw [← hunionA]
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisjA))]
    rw [Finset.sum_congr rfl hdeg_split] at hsum
    conv_lhs at hsum => rw [← hunionA]
    rw [Finset.sum_union hdisjA, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_induce_degrees_eq_twice_edges G A,
        sum_induce_degrees_eq_twice_edges G H] at hsum
    have hcr1 : ∑ x ∈ A, (H.filter (G.Adj x)).card = crossEdges G A H := rfl
    have hcr2 : ∑ x ∈ H, (A.filter (G.Adj x)).card = crossEdges G H A := rfl
    rw [hcr1, hcr2, crossEdges_symm G H A] at hsum
    dsimp only [A] at hsum
    omega
  have hdeg1 : ∀ w ∈ S, (H.filter (fun u => G.Adj w u)).card ≤ 1 := by
    intro w hw
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    by_contra hne
    have huH := (Finset.mem_filter.mp hu).1
    have hwu := (Finset.mem_filter.mp hu).2
    have hvH := (Finset.mem_filter.mp hv).1
    have hwv := (Finset.mem_filter.mp hv).2
    exact hnoP2 u huH v hvH hne w hw ⟨hwu.symm, hwv⟩
  have hcr : crossEdges G (S \ H) H ≤ (S \ H).card := by
    unfold crossEdges
    calc ∑ w ∈ S \ H, (H.filter (fun u => G.Adj w u)).card
        ≤ ∑ _w ∈ S \ H, 1 := Finset.sum_le_sum (fun w hw => hdeg1 w (Finset.sdiff_subset hw))
      _ = (S \ H).card := by simp
  have hH_edges : 2 * (G.induce (H : Set V)).edgeFinset.card ≤ H.card := by
    rw [← sum_induce_degrees_eq_twice_edges G H]
    calc ∑ w ∈ H, (H.filter (fun u => G.Adj w u)).card
        ≤ ∑ _w ∈ H, 1 := Finset.sum_le_sum (fun w hw => hdeg1 w (hsub hw))
      _ = H.card := by simp
  omega

/-- Split a degree sum on `W` into vertices with `d(u) ≤ ap` and `H = W.filter (ap < d ·)`. -/
lemma sum_split_le_thresh {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (ap : ℕ) :
    let H := W.filter (fun u => ap < d u)
    ∑ u ∈ W, d u ≤ (W.card - H.card) * ap + ∑ u ∈ H, d u := by
  intro H
  have hpart := (Finset.sum_filter_add_sum_filter_not W (fun u => ap < d u) d).symm
  have hlow : ∑ u ∈ W.filter (fun u => ¬ ap < d u), d u ≤
      (W.filter (fun u => ¬ ap < d u)).card * ap := by
    calc ∑ u ∈ W.filter (fun u => ¬ ap < d u), d u
        ≤ ∑ _u ∈ W.filter (fun u => ¬ ap < d u), ap :=
          Finset.sum_le_sum (fun u hu => by have := (Finset.mem_filter.mp hu).2; omega)
      _ = (W.filter (fun u => ¬ ap < d u)).card * ap := by simp
  have hcard : H.card + (W.filter (fun u => ¬ ap < d u)).card = W.card :=
    Finset.card_filter_add_card_filter_not (s := W) (p := fun u => ap < d u)
  have hsub : (W.filter (fun u => ¬ ap < d u)).card = W.card - H.card := by omega
  rw [hsub] at hlow
  change ∑ u ∈ W, d u = ∑ u ∈ H, d u + ∑ u ∈ W.filter (fun u => ¬ ap < d u), d u at hpart
  omega

/-- If every pair of distinct vertices in `W` satisfies `min(d u, d v) ≤ ap` and every `u ∈ W`
satisfies `d u ≤ cap`, then `∑ u ∈ W, d u ≤ (W.card - 1) * ap + cap` (when `W` is nonempty),
and unconditionally `∑ u ∈ W, d u ≤ W.card * ap + (cap - ap)`. -/
lemma sum_pair_min_le {V : Type*} [DecidableEq V] (W : Finset V) (d : V → ℕ) (ap cap : ℕ)
    (hcap : ∀ u ∈ W, d u ≤ cap)
    (hpair : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → min (d u) (d v) ≤ ap) :
    (W.Nonempty → ∑ u ∈ W, d u ≤ (W.card - 1) * ap + cap) ∧
    ∑ u ∈ W, d u ≤ W.card * ap + (cap - ap) := by
  have hmain : W.Nonempty → ∑ u ∈ W, d u ≤ (W.card - 1) * ap + cap := by
    intro hne
    by_cases hall : ∀ u ∈ W, d u ≤ ap
    · have h1 : ∑ u ∈ W, d u ≤ W.card * ap := by
        calc ∑ u ∈ W, d u ≤ ∑ _u ∈ W, ap := Finset.sum_le_sum hall
          _ = W.card * ap := by simp
      obtain ⟨u0, hu0⟩ := hne
      have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨u0, hu0⟩
      have hcap0 := hcap u0 hu0
      by_cases hle : ap ≤ cap
      · have : W.card * ap = (W.card - 1) * ap + ap := by
          cases hW : W.card with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
      · have hle2 : ∑ u ∈ W, d u ≤ ∑ _u ∈ W, cap := Finset.sum_le_sum hcap
        simp at hle2
        have : (W.card - 1) * cap ≤ (W.card - 1) * ap := Nat.mul_le_mul_left _ (by omega)
        have hWcap : W.card * cap = (W.card - 1) * cap + cap := by
          cases hW : W.card with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
    · push Not at hall
      obtain ⟨u0, hu0, hbig⟩ := hall
      have hrest : ∀ v ∈ W.erase u0, d v ≤ ap := by
        intro v hv
        have hp := hpair u0 hu0 v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm
        have : min (d u0) (d v) = d v := min_eq_right (by omega)
        rwa [this] at hp
      have hsplit : ∑ u ∈ W, d u = d u0 + ∑ v ∈ W.erase u0, d v :=
        (Finset.add_sum_erase W d hu0).symm
      have hsum_rest : ∑ v ∈ W.erase u0, d v ≤ (W.erase u0).card * ap := by
        calc ∑ v ∈ W.erase u0, d v ≤ ∑ _v ∈ W.erase u0, ap := Finset.sum_le_sum hrest
          _ = (W.erase u0).card * ap := by simp
      rw [Finset.card_erase_of_mem hu0] at hsum_rest
      have := hcap u0 hu0
      omega
  refine ⟨hmain, ?_⟩
  by_cases hne : W.Nonempty
  · have h1 := hmain hne
    have hpos : 1 ≤ W.card := Finset.card_pos.mpr hne
    have hmul : W.card * ap = (W.card - 1) * ap + ap := by
      cases hW : W.card with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    by_cases hle : ap ≤ cap
    · omega
    · have : ∑ u ∈ W, d u ≤ W.card * cap := by
        calc ∑ u ∈ W, d u ≤ ∑ _u ∈ W, cap := Finset.sum_le_sum hcap
          _ = W.card * cap := by simp
      have : W.card * cap ≤ W.card * ap := Nat.mul_le_mul_left _ (by omega)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

end OddEdgeSplit


namespace OddWillCross

open SimpleGraph Finset

private lemma cycle_of_path_and_arc {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L n l r : ℕ} [NeZero L] [NeZero n]
    (hL3 : 3 ≤ L) (hn3 : 3 ≤ n) (hr_lo : 1 ≤ r) (hr_hi : r ≤ L - 1)
    (hn_eq : l + 2 + (L - r) = n)
    {f : Fin L → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    {H0 : Finset V} (hdisj : ∀ u ∈ H0, ∀ i : Fin L, u ≠ f i)
    {u v : ↑H0} (hp : GraphLib.HasPath (G.induce (H0 : Set V)) u v l)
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

/-- Core asymmetric shift-union pair bound for Williamson panconnected `H0`:
for distinct `u, v ∈ H0` with nonempty neighborhoods `X, Y` on `O`:
  `2 * |X| + |Y| <= L - |H0| + d + 7`. -/
private lemma will_pair_asym_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12) (hkd : d + 7 ≤ 2 * k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    {H0 : Finset V} (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : d + 6 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k)
    (hpan : ∀ u v : ↑H0, u ≠ v → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
      GraphLib.HasPath (G.induce (H0 : Set V)) u v l)
    {u v : ↑H0} (huv : u ≠ v)
    (hXne : (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u.val (f x))).Nonempty)
    (hYne : (Finset.univ.filter (fun y : Fin (2 * k + 1 + d) => G.Adj v.val (f y))).Nonempty) :
    2 * (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u.val (f x))).card +
      (Finset.univ.filter (fun y : Fin (2 * k + 1 + d) => G.Adj v.val (f y))).card ≤
      (2 * k + 1 + d) - H0.card + d + 7 := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let X := Finset.univ.filter (fun x : Fin L => G.Adj u.val (f x))
  let Y := Finset.univ.filter (fun y : Fin L => G.Adj v.val (f y))
  let g : Fin L := ⟨d + 2, by omega⟩
  let s0 : Fin L := ⟨d + 4, by omega⟩
  have hdisj_Xg : Disjoint X (X.image (· + g)) := by
    rw [Finset.disjoint_left]
    intro z hzX hzXg
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hzXg
    exact single_no_gap_d2 (by omega) hd_lo hno hfinj hcyc (hdisj u.val u.2)
      (Finset.mem_filter.mp hxX).2 (Finset.mem_filter.mp hzX).2
  let Au := X ∪ X.image (· + g)
  have hAu_card : Au.card = 2 * X.card := by
    rw [Finset.card_union_of_disjoint hdisj_Xg, Finset.card_image_of_injective _ (add_left_injective g)]
    omega
  let B := Au.image (· + s0)
  have hB_card : B.card = 2 * X.card := by
    rw [Finset.card_image_of_injective _ (add_left_injective s0), hAu_card]
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨x + s0, Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩⟩
  let s_hi := min (H0.card - 1) (2 * k - 3)
  let T := s_hi - (d + 4) + 1
  have hT_pos : 1 ≤ T := by omega
  have hT_lo : H0.card - d - 6 ≤ T := by omega
  let U := (Finset.univ : Finset (Fin L)).filter
    (fun z => ∃ s : ℕ, s < T ∧ z - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
  have hU_ge : min L (B.card + T - 1) ≤ U.card :=
    GraphLib.card_shift_union_ge (by omega : 2 ≤ L) B hBne T hT_pos
  have hUY_disj : Disjoint U Y := by
    rw [Finset.disjoint_left]
    intro z hzU hzY
    have hvz : G.Adj v.val (f z) := (Finset.mem_filter.mp hzY).2
    obtain ⟨s, hsT, hzsB⟩ := (Finset.mem_filter.mp hzU).2
    obtain ⟨w, hwAu, hw_eq⟩ := Finset.mem_image.mp hzsB
    have hs_lt : s < L := by omega
    have hzs : z = w + s0 + ⟨s, hs_lt⟩ := by
      have hmod : (⟨s % L, Nat.mod_lt s (by omega)⟩ : Fin L) = ⟨s, hs_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hs_lt)
      rw [hmod] at hw_eq
      exact eq_add_of_sub_eq hw_eq.symm
    rcases Finset.mem_union.mp hwAu with hxX | hxXg
    · have hux : G.Adj u.val (f w) := (Finset.mem_filter.mp hxX).2
      have hr_eq : z = w + ⟨d + 4 + s, by omega⟩ := by
        rw [hzs, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only [s0]; exact Nat.mod_eq_of_lt (by omega)
      have hpath := hpan u v huv (s + 2) (by omega) (by omega)
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
        hfinj hcyc hdisj hpath hr_eq hux hvz)
    · obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hxXg
      have hux : G.Adj u.val (f x) := (Finset.mem_filter.mp hxX).2
      have hs_hi1 : s + d + 4 ≤ H0.card - 1 := by dsimp only [T, s_hi] at hsT; omega
      have hs_hi2 : 2 * d + 6 + s ≤ L - 2 := by dsimp only [T, s_hi, L] at hsT ⊢; omega
      have hr_eq : z = x + ⟨2 * d + 6 + s, by omega⟩ := by
        have hlt1 : d + 4 + s < L := by omega
        have hlt2 : (d + 2) + (d + 4 + s) < L := by omega
        rw [hzs, add_assoc, add_assoc]; congr 1
        apply Fin.ext
        change (g.val + (s0.val + s) % L) % L = 2 * d + 6 + s
        simp only [g, s0]
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
      have hpath := hpan u v huv (s + d + 4) (by omega) hs_hi1
      exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
        hfinj hcyc hdisj hpath hr_eq hux hvz)
  have hsum_le : U.card + Y.card ≤ L := by
    have := Finset.card_le_univ (U ∪ Y)
    rw [Finset.card_union_of_disjoint hUY_disj, Fintype.card_fin] at this
    exact this
  have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr hYne
  have hU_lt : U.card < L := by omega
  have hmin_eq : min L (B.card + T - 1) = B.card + T - 1 := by
    by_cases h : L ≤ B.card + T - 1
    · rw [min_eq_left h] at hU_ge; omega
    · exact min_eq_right (by omega)
  rw [hmin_eq, hB_card] at hU_ge
  change 2 * X.card + Y.card ≤ L - H0.card + d + 7
  omega

/-- **Lemma 5 (Capped Williamson Panconnected Cross-Edge Bound):**
For any Williamson panconnected `H0` (`d + 6 <= |H0| <= 2*k`, `d + 7 <= 2*k`) disjoint from odd cycle `O`
of length `L = 2*k + 1 + d` (`2 <= d <= 12`, `k >= 5`) in a `C_{2k+1}`-free graph `G`, with per-vertex
cross-degree cap `a0`:
  `3 * e(H0, O) <= (|H0| - 1) * (L - |H0| + d + 7) + 3 * a0`. -/
theorem williamson_cross_edge_bound_cap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12) (hkd : d + 7 ≤ 2 * k)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : d + 6 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card)
    (a0 : ℕ) (hcap : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ a0) :
    3 * ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤
      (H0.card - 1) * ((2 * k + 1 + d) - H0.card + d + 7) + 3 * a0 := by
  let L := 2 * k + 1 + d
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := by
    rw [← Finset.add_sum_erase H0 degO hu0H]
  by_cases hv0_zero : degO v0 = 0
  · have hrest : ∑ u ∈ H1, degO u = 0 :=
      Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hv0_zero ▸ hv0_max u hu))
    have hu0_le : degO u0 ≤ a0 := hcap u0 hu0H
    change 3 * ∑ u ∈ H0, degO u ≤ (H0.card - 1) * (L - H0.card + d + 7) + 3 * a0
    rw [hsum_split, hrest, add_zero]
    omega
  · have hpan : ∀ a b : ↑H0, a ≠ b → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
        GraphLib.HasPath (G.induce (H0 : Set V)) a b l := by
      have hcardH : Fintype.card (↑H0) = H0.card := Fintype.card_coe H0
      have hdegH : ∀ a : ↑H0, (H0.card + 1) / 2 + 1 ≤ (G.induce (H0 : Set V)).degree a := by
        intro a
        rw [← (G.induce (H0 : Set V)).card_neighborFinset_eq_degree]
        have hbij : (H0.filter (G.Adj a.val)).card ≤
            ((G.induce (H0 : Set V)).neighborFinset a).card := by
          refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ H0 then ⟨w, hw⟩ else a) ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_filter] at hw
            simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hw.1, ↓reduceDIte]
            exact hw.2
          · intro w1 hw1 w2 hw2 heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
            simp only [hw1.1, hw2.1, ↓reduceDIte] at heq
            exact congrArg Subtype.val heq
        exact le_trans (hdeg a.val a.2) hbij
      exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH (by omega) hdegH
    have hv0_le_u0 : degO v0 ≤ degO u0 := hu0_max v0 hv0H
    have hXne : (Finset.univ.filter (fun x : Fin L => G.Adj u0 (f x))).Nonempty :=
      Finset.card_pos.mp (by change 0 < degO u0; omega)
    have hYne : (Finset.univ.filter (fun y : Fin L => G.Adj v0 (f y))).Nonempty :=
      Finset.card_pos.mp (by change 0 < degO v0; omega)
    have h1 := will_pair_asym_bound hk hd_lo hd_hi hkd hno hfinj hcyc hdisj ht_lo ht_hi hpan
      (u := ⟨u0, hu0H⟩) (v := ⟨v0, hv0H⟩) (fun h => hv0_ne (congrArg Subtype.val h).symm) hXne hYne
    have h2 := will_pair_asym_bound hk hd_lo hd_hi hkd hno hfinj hcyc hdisj ht_lo ht_hi hpan
      (u := ⟨v0, hv0H⟩) (v := ⟨u0, hu0H⟩) (fun h => hv0_ne (congrArg Subtype.val h)) hYne hXne
    have h3v0 : 3 * degO v0 ≤ L - H0.card + d + 7 := by
      change 2 * degO u0 + degO v0 ≤ L - H0.card + d + 7 at h1
      change 2 * degO v0 + degO u0 ≤ L - H0.card + d + 7 at h2
      omega
    have hrest_le : 3 * ∑ u ∈ H1, degO u ≤ H1.card * (L - H0.card + d + 7) := by
      calc 3 * ∑ u ∈ H1, degO u = ∑ u ∈ H1, 3 * degO u := by rw [Finset.mul_sum]
        _ ≤ ∑ _u ∈ H1, (L - H0.card + d + 7) := Finset.sum_le_sum (fun u hu => by
            have := hv0_max u hu; omega)
        _ = H1.card * (L - H0.card + d + 7) := by rw [Finset.sum_const, smul_eq_mul]
    have hu0_le : degO u0 ≤ a0 := hcap u0 hu0H
    change 3 * ∑ u ∈ H0, degO u ≤ (H0.card - 1) * (L - H0.card + d + 7) + 3 * a0
    rw [hsum_split, mul_add, ← hH1_card]
    omega

/-- **Lemma 5 (Williamson Panconnected Cross-Edge Bound):**
For any Williamson panconnected `H0` (`d + 6 <= |H0| <= 2*k`) disjoint from odd cycle `O`
of length `L = 2*k + 1 + d` (`2 <= d <= 12`, `k >= 10`) in a `C_{2k+1}`-free graph `G`:
  `3 * e(H0, O) <= |H0| * (L - |H0| + d + 7) + 3 * L`. -/
theorem williamson_cross_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 10 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : d + 6 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) :
    3 * ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤
      H0.card * ((2 * k + 1 + d) - H0.card + d + 7) + 3 * (2 * k + 1 + d) := by
  have hcap : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ 2 * k + 1 + d :=
    fun u _ => by have := Finset.card_filter_le (Finset.univ : Finset (Fin (2 * k + 1 + d))) (fun x => G.Adj u (f x)); rwa [Finset.card_univ, Fintype.card_fin] at this
  have h := williamson_cross_edge_bound_cap (by omega) hd_lo hd_hi (by omega) hno hfinj hcyc H0 hdisj ht_lo ht_hi hdeg _ hcap
  have hmul : (H0.card - 1) * ((2 * k + 1 + d) - H0.card + d + 7) ≤ H0.card * ((2 * k + 1 + d) - H0.card + d + 7) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **1-Shift Contiguous-Interval Williamson Cross-Edge Bound:**
Given any contiguous forbidden shift interval `[lo, hi]` (`1 <= lo <= hi <= L - 1`) whose elements
each lie in `[d + 4, d + t + 1]` or `[2*k - t, 2*k - 3]` (from forward or reverse paths in panconnected `H0`),
`2 * e(H0, O) <= (|H0| - 1) * (L - (hi - lo + 1) + 1) + 2 * a0`. -/
theorem will_sym_1shift_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d)
    (hno : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : 4 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k + 1 + d)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card)
    (a0 : ℕ) (hcap : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤ a0)
    (lo hi : ℕ) (hlo1 : 1 ≤ lo) (hhiL : hi ≤ (2 * k + 1 + d) - 1) (hlohi : lo ≤ hi)
    (hforb_r : ∀ r : ℕ, lo ≤ r → r ≤ hi →
      (d + 4 ≤ r ∧ r ≤ d + H0.card + 1) ∨ (2 * k + 1 - H0.card - 1 ≤ r ∧ r ≤ 2 * k - 3)) :
    2 * ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * k + 1 + d) => G.Adj u (f x))).card ≤
      (H0.card - 1) * ((2 * k + 1 + d) - (hi - lo + 1) + 1) + 2 * a0 := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := by
    rw [← Finset.add_sum_erase H0 degO hu0H]
  by_cases hv0_zero : degO v0 = 0
  · have hrest : ∑ u ∈ H1, degO u = 0 :=
      Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hv0_zero ▸ hv0_max u hu))
    have hu0_le : degO u0 ≤ a0 := hcap u0 hu0H
    change 2 * ∑ u ∈ H0, degO u ≤ (H0.card - 1) * (L - (hi - lo + 1) + 1) + 2 * a0
    rw [hsum_split, hrest, add_zero]
    omega
  · have hpan : ∀ a b : ↑H0, a ≠ b → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
        GraphLib.HasPath (G.induce (H0 : Set V)) a b l := by
      have hcardH : Fintype.card (↑H0) = H0.card := Fintype.card_coe H0
      have hdegH : ∀ a : ↑H0, (H0.card + 1) / 2 + 1 ≤ (G.induce (H0 : Set V)).degree a := by
        intro a
        rw [← (G.induce (H0 : Set V)).card_neighborFinset_eq_degree]
        have hbij : (H0.filter (G.Adj a.val)).card ≤
            ((G.induce (H0 : Set V)).neighborFinset a).card := by
          refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ H0 then ⟨w, hw⟩ else a) ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_filter] at hw
            simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hw.1, ↓reduceDIte]
            exact hw.2
          · intro w1 hw1 w2 hw2 heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
            simp only [hw1.1, hw2.1, ↓reduceDIte] at heq
            exact congrArg Subtype.val heq
        exact le_trans (hdeg a.val a.2) hbij
      exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH ht_lo hdegH
    let X := Finset.univ.filter (fun x : Fin L => G.Adj u0 (f x))
    let Y := Finset.univ.filter (fun y : Fin L => G.Adj v0 (f y))
    have hv0_le_u0 : degO v0 ≤ degO u0 := hu0_max v0 hv0H
    have hXne : X.Nonempty := Finset.card_pos.mp (by change 0 < degO u0; omega)
    have hYne : Y.Nonempty := Finset.card_pos.mp (by change 0 < degO v0; omega)
    let len := hi - lo + 1
    let s0 : Fin L := ⟨lo, by omega⟩
    let B := X.image (· + s0)
    have hB_card : B.card = X.card := Finset.card_image_of_injective _ (add_left_injective s0)
    have hBne : B.Nonempty := hXne.image _
    let U := (Finset.univ : Finset (Fin L)).filter
      (fun z => ∃ s : ℕ, s < len ∧ z - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B)
    have hU_ge : min L (B.card + len - 1) ≤ U.card :=
      GraphLib.card_shift_union_ge (by omega : 2 ≤ L) B hBne len (by omega)
    have hUY_disj : Disjoint U Y := by
      rw [Finset.disjoint_left]
      intro z hzU hzY
      have hvz : G.Adj v0 (f z) := (Finset.mem_filter.mp hzY).2
      obtain ⟨s, hslen, hzsB⟩ := (Finset.mem_filter.mp hzU).2
      obtain ⟨x, hxX, hx_eq⟩ := Finset.mem_image.mp hzsB
      have hux : G.Adj u0 (f x) := (Finset.mem_filter.mp hxX).2
      have hs_lt : s < L := by omega
      have hr_lt : lo + s < L := by omega
      have hzr : z = x + ⟨lo + s, hr_lt⟩ := by
        have hmod : (⟨s % L, Nat.mod_lt s (by omega)⟩ : Fin L) = ⟨s, hs_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hs_lt)
        rw [hmod] at hx_eq
        have hz1 : z = x + s0 + ⟨s, hs_lt⟩ := eq_add_of_sub_eq hx_eq.symm
        rw [hz1, add_assoc]; congr 1
        apply Fin.ext; rw [Fin.val_add]; simp only [s0]; exact Nat.mod_eq_of_lt hr_lt
      rcases hforb_r (lo + s) (by omega) (by omega) with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · have hpath := hpan ⟨u0, hu0H⟩ ⟨v0, hv0H⟩ (fun h => hv0_ne (congrArg Subtype.val h).symm)
          (lo + s - (d + 2)) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisj hpath hzr hux hvz)
      · have hxz : x = z + ⟨L - (lo + s), by omega⟩ := by
          rw [hzr, add_assoc]
          have h0 : (⟨lo + s, hr_lt⟩ : Fin L) + ⟨L - (lo + s), by omega⟩ = 0 := by
            apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_zero]
            have : (lo + s) + (L - (lo + s)) = L := by omega
            rw [this, Nat.mod_self]
          rw [h0, add_zero]
        have hpath := hpan ⟨v0, hv0H⟩ ⟨u0, hu0H⟩ (fun h => hv0_ne (congrArg Subtype.val h))
          (2 * k - 1 - (lo + s)) (by omega) (by omega)
        exact hno (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
          hfinj hcyc hdisj hpath hxz hvz hux)
    have hsum_le : U.card + Y.card ≤ L := by
      have := Finset.card_le_univ (U ∪ Y)
      rw [Finset.card_union_of_disjoint hUY_disj, Fintype.card_fin] at this; exact this
    have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr hYne
    have hmin_eq : min L (B.card + len - 1) = B.card + len - 1 := by
      by_cases h : L ≤ B.card + len - 1
      · rw [min_eq_left h] at hU_ge; omega
      · exact min_eq_right (by omega)
    rw [hmin_eq, hB_card] at hU_ge
    have h2v0 : 2 * degO v0 ≤ L - len + 1 := by
      have hXc : X.card = degO u0 := rfl
      have hYc : Y.card = degO v0 := rfl
      omega
    have hrest_le : 2 * ∑ u ∈ H1, degO u ≤ H1.card * (L - len + 1) := by
      calc 2 * ∑ u ∈ H1, degO u = ∑ u ∈ H1, 2 * degO u := by rw [Finset.mul_sum]
        _ ≤ ∑ _u ∈ H1, (L - len + 1) := Finset.sum_le_sum (fun u hu => by have := hv0_max u hu; omega)
        _ = H1.card * (L - len + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hu0_le : degO u0 ≤ a0 := hcap u0 hu0H
    change 2 * ∑ u ∈ H0, degO u ≤ (H0.card - 1) * (L - len + 1) + 2 * a0
    rw [hsum_split, mul_add, ← hH1_card]
    omega


private lemma single_interval_le_4 {L d : ℕ} [NeZero L] (hd_lo : 2 ≤ d) (hd_ev : d % 2 = 0)
    (hL : d + 6 ≤ L) (A : Finset (Fin L))
    (hforb : ∀ a ∈ A, ∀ (r : ℕ), 4 ≤ r → (hr2 : r ≤ d + 2) → r % 2 = 0 →
      a + ⟨r, by omega⟩ ∉ A)
    (x0 : Fin L) (len : ℕ) (hlen : len ≤ d + 6) :
    ((Finset.range len).filter (fun r => x0 + ⟨r % L, Nat.mod_lt r (by omega)⟩ ∈ A)).card ≤ 4 := by
  let S := (Finset.range len).filter (fun r => x0 + ⟨r % L, Nat.mod_lt r (by omega)⟩ ∈ A)
  let Se := S.filter (fun r => r % 2 = 0)
  let So := S.filter (fun r => r % 2 = 1)
  have hS_eq : S.card = Se.card + So.card := by
    have hu : Se ∪ So = S := by
      ext r; simp only [Se, So, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hr; by_cases h0 : r % 2 = 0; exact Or.inl ⟨hr, h0⟩; exact Or.inr ⟨hr, by omega⟩
    have hd : Disjoint Se So := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hpar_le2 : ∀ (p : ℕ), p ≤ 1 → (S.filter (fun r => r % 2 = p)).card ≤ 2 := by
    intro p hp
    set Sp := S.filter (fun r => r % 2 = p)
    by_contra hgt
    push Not at hgt
    have hne : Sp.Nonempty := Finset.card_pos.mp (by omega)
    let a := Sp.min' hne
    have ha : a ∈ Sp := Finset.min'_mem Sp hne
    set Sp1 := Sp.erase a
    have hne1 : Sp1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
    let b := Sp1.min' hne1
    have hb1 : b ∈ Sp1 := Finset.min'_mem Sp1 hne1
    have hb : b ∈ Sp := (Finset.mem_erase.mp hb1).2
    have hba : a < b := lt_of_le_of_ne (Finset.min'_le Sp b hb) (Finset.mem_erase.mp hb1).1.symm
    set Sp2 := Sp1.erase b
    have hne2 : Sp2.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha]; omega)
    obtain ⟨c, hc2⟩ := hne2
    have hc1 : c ∈ Sp1 := (Finset.mem_erase.mp hc2).2
    have hc : c ∈ Sp := (Finset.mem_erase.mp hc1).2
    have hcb : b < c := lt_of_le_of_ne (Finset.min'_le Sp1 c hc1) (Finset.mem_erase.mp hc2).1.symm
    have ha_lt : a < len := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have hb_lt : b < len := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
    have hc_lt : c < len := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
    have haA : x0 + ⟨a % L, Nat.mod_lt a (by omega)⟩ ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hbA : x0 + ⟨b % L, Nat.mod_lt b (by omega)⟩ ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have hcA : x0 + ⟨c % L, Nat.mod_lt c (by omega)⟩ ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
    have hap : a % 2 = p := (Finset.mem_filter.mp ha).2
    have hbp : b % 2 = p := (Finset.mem_filter.mp hb).2
    have hcp : c % 2 = p := (Finset.mem_filter.mp hc).2
    have hadd_fin : ∀ (u v : ℕ), (huv : u < v) → (hvL : v < L) →
        (x0 + ⟨u % L, Nat.mod_lt u (by omega)⟩) + ⟨v - u, by omega⟩ = x0 + ⟨v % L, Nat.mod_lt v (by omega)⟩ := by
      intro u v huv hvL
      rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only
      change (u % L + (v - u)) % L = v % L
      rw [Nat.mod_eq_of_lt (by omega : u < L), Nat.mod_eq_of_lt hvL, show u + (v - u) = v by omega, Nat.mod_eq_of_lt hvL]
    by_cases hca : c - a ≤ d + 2
    · exact hforb _ haA (c - a) (by omega) hca (by omega) (by rw [hadd_fin a c (by omega) (by omega)]; exact hcA)
    · by_cases hba4 : 4 ≤ b - a
      · exact hforb _ haA (b - a) hba4 (by omega) (by omega) (by rw [hadd_fin a b hba (by omega)]; exact hbA)
      · exact hforb _ hbA (c - b) (by omega) (by omega) (by omega) (by rw [hadd_fin b c hcb (by omega)]; exact hcA)
  have he2 := hpar_le2 0 (by omega)
  have ho2 := hpar_le2 1 (by omega)
  change S.card ≤ 4
  dsimp only [Se, So] at hS_eq
  omega

private lemma will_block_le_min4 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L d : ℕ} [NeZero L] (hd_lo : 2 ≤ d) (hd_ev : d % 2 = 0) (hL : d + 6 ≤ L)
    (f : Fin L → V) (u : V)
    (hforb : ∀ a : Fin L, G.Adj u (f a) → ∀ (r : ℕ), 4 ≤ r → (hr2 : r ≤ d + 2) → r % 2 = 0 →
      ¬ G.Adj u (f (a + ⟨r, by omega⟩)))
    (x : Fin L) (b len : ℕ) (hlen : len ≤ d + 6) :
    ((Finset.Ico b (b + len)).filter (fun r => G.Adj u (f (x + ⟨r % L, Nat.mod_lt r (by omega)⟩)))).card ≤ min 4 len := by
  refine le_min ?_ (le_trans (Finset.card_filter_le _ _) (by simp))
  let Au := (Finset.univ : Finset (Fin L)).filter (fun j => G.Adj u (f j))
  have hforbU : ∀ a ∈ Au, ∀ (r : ℕ), 4 ≤ r → (hr2 : r ≤ d + 2) → r % 2 = 0 → a + ⟨r, by omega⟩ ∉ Au :=
    fun a ha r hr1 hr2 hrev ha2 => hforb a (Finset.mem_filter.mp ha).2 r hr1 hr2 hrev (Finset.mem_filter.mp ha2).2
  have hbij : ((Finset.Ico b (b + len)).filter (fun r => G.Adj u (f (x + ⟨r % L, Nat.mod_lt r (by omega)⟩)))).card =
      ((Finset.range len).filter (fun t => (x + ⟨b % L, Nat.mod_lt b (by omega)⟩) + ⟨t % L, Nat.mod_lt t (by omega)⟩ ∈ Au)).card := by
    refine Finset.card_bij (fun r _ => r - b) ?_ ?_ ?_
    · intro r hr
      have hrb := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
      have hadj := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have heq : (x + ⟨b % L, Nat.mod_lt b (by omega)⟩) + ⟨(r - b) % L, Nat.mod_lt _ (by omega)⟩ =
          x + ⟨r % L, Nat.mod_lt r (by omega)⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only
        rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_sub_of_le hrb.1]
      rwa [heq]
    · intro r1 hr1 r2 hr2 h
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr1).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr2).1).1; omega
    · intro t ht
      have htl := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2
      refine ⟨b + t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have heq : x + ⟨(b + t) % L, Nat.mod_lt _ (by omega)⟩ =
          (x + ⟨b % L, Nat.mod_lt b (by omega)⟩) + ⟨t % L, Nat.mod_lt t (by omega)⟩ := by
        rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
      rwa [heq]
  rw [hbij]
  exact single_interval_le_4 hd_lo hd_ev hL Au hforbU _ len hlen

private lemma will_forb_single {V : Type*} {G : SimpleGraph V}
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : d % 2 = 0)
    (hno_all : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < 2 * k + 1 + d → ¬ (cycleGraph L' ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (u : V) (hdisj : ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (a : Fin (2 * k + 1 + d)) (hua : G.Adj u (f a))
    (r : ℕ) (hr1 : 4 ≤ r) (hr2 : r ≤ d + 2) (hrev : r % 2 = 0) :
    ¬ G.Adj u (f (a + ⟨r, by omega⟩)) := by
  let L := 2 * k + 1 + d
  have : NeZero L := ⟨by omega⟩
  intro hub
  have hL' : Odd (L - r + 2) := ⟨(L - r + 2) / 2, by omega⟩
  have hneL' : NeZero (L - r + 2) := ⟨by omega⟩
  let emb : Fin (L - r + 2) → V := fun i =>
    if h : i.val ≤ L - r then f (a + ⟨(r + i.val) % L, Nat.mod_lt _ (by omega)⟩) else u
  have hinj : Function.Injective emb := by
    intro i j hij
    by_cases hi : i.val ≤ L - r <;> by_cases hj : j.val ≤ L - r
    · simp only [emb, hi, hj, ↓reduceDIte] at hij
      have heq := add_left_cancel (hfinj hij)
      have hv := congrArg Fin.val heq; dsimp only at hv
      by_cases hiL : i.val = L - r <;> by_cases hjL : j.val = L - r
      · exact Fin.ext (by omega)
      · rw [show r + i.val = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show r + j.val = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · simp only [emb, hi, hj, ↓reduceDIte] at hij; exact absurd hij.symm (hdisj _)
    · simp only [emb, hi, hj, ↓reduceDIte] at hij; exact absurd hij (hdisj _)
    · exact Fin.ext (by omega)
  have hcy : ∀ i : Fin (L - r + 2), G.Adj (emb i) (emb (i + 1)) := by
    intro i
    by_cases hi : i.val < L - r
    · have hi1 : (i + 1).val = i.val + 1 := by rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < L - r + 2)]
      simp only [emb, hi1, show i.val ≤ L - r by omega, show i.val + 1 ≤ L - r by omega, ↓reduceDIte]
      have hstep : a + ⟨(r + (i.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ =
          (a + ⟨(r + i.val) % L, Nat.mod_lt _ (by omega)⟩) + 1 := by
        apply Fin.ext
        change (a.val + (r + (i.val + 1)) % L) % L = ((a.val + (r + i.val) % L) % L + 1 % L) % L
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod,
            show a.val + (r + i.val) % L + 1 = (a.val + 1) + (r + i.val) % L by omega,
            Nat.add_mod_mod]
        congr 1; omega
      rw [hstep]; exact hcyc _
    · by_cases hiE : i.val = L - r
      · have hi1 : (i + 1).val = L - r + 1 := by rw [Fin.val_add]; simp [hiE, Nat.mod_eq_of_lt (by omega : L - r + 1 < L - r + 2)]
        simp only [emb, hi1, show i.val ≤ L - r by omega, show ¬ (L - r + 1 ≤ L - r) by omega, ↓reduceDIte]
        have h0 : a + ⟨(r + i.val) % L, Nat.mod_lt _ (by omega)⟩ = a := by
          have : (⟨(r + i.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = 0 := Fin.ext (by
            change (r + i.val) % L = 0; rw [show r + i.val = L by omega, Nat.mod_self])
          rw [this, add_zero]
        rw [h0]; exact hua.symm
      · have hiL : i.val = L - r + 1 := by omega
        have hi1 : (i + 1).val = 0 := by rw [Fin.val_add]; simp [hiL, show L - r + 1 + 1 = L - r + 2 by omega]
        simp only [emb, hi1, show ¬ (i.val ≤ L - r) by omega, show (0 : ℕ) ≤ L - r by omega, ↓reduceDIte, add_zero]
        have hrm : (⟨r % L, Nat.mod_lt r (by omega)⟩ : Fin L) = ⟨r, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hrm]; exact hub
  refine hno_all (L - r + 2) hL' (by omega) (by omega) ⟨⟨⟨emb, fun {x1 x2} h => ?_⟩, hinj⟩⟩
  rw [SimpleGraph.cycleGraph_adj] at h
  rcases h with h1 | h2
  · have hx : x1 = x2 + 1 := by simpa [add_comm] using eq_add_of_sub_eq h1
    rw [hx]; exact (hcy x2).symm
  · have hx : x2 = x1 + 1 := by simpa [add_comm] using eq_add_of_sub_eq h2
    rw [hx]; exact hcy x1

/-- **Sliding-Window Williamson Bound (`willCrNew`):**
For panconnected `H0` (`4 <= t <= 2*k - 1`) with `LW = d + t + 2 <= L`:
`LW * cr(H0, C) <= L * (4 * (t - 1) + 4 * (LW / (d + 6)) + min 4 (LW % (d + 6)))`. -/
theorem will_sliding_window_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : d % 2 = 0)
    (hno_all : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < 2 * k + 1 + d → ¬ (cycleGraph L' ⊑ G))
    {f : Fin (2 * k + 1 + d) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (ht_lo : 4 ≤ H0.card) (ht_hi : H0.card ≤ 2 * k - 1)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) :
    let L := 2 * k + 1 + d
    let LW := d + H0.card + 2
    LW * ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card ≤
      L * (4 * (H0.card - 1) + 4 * (LW / (d + 6)) + min 4 (LW % (d + 6))) := by
  intro L LW
  have hLpos : 0 < L := by omega
  have : NeZero L := ⟨by omega⟩
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hLW_le : LW ≤ L := by omega
  let step : ℕ → Fin L := fun r => ⟨r % L, Nat.mod_lt r hLpos⟩
  have hpan : ∀ a b : ↑H0, a ≠ b → ∀ l, 2 ≤ l → l ≤ H0.card - 1 →
      GraphLib.HasPath (G.induce (H0 : Set V)) a b l := by
    have hcardH : Fintype.card (↑H0) = H0.card := Fintype.card_coe H0
    have hdegH : ∀ a : ↑H0, (H0.card + 1) / 2 + 1 ≤ (G.induce (H0 : Set V)).degree a := by
      intro a; rw [← (G.induce (H0 : Set V)).card_neighborFinset_eq_degree]
      refine le_trans (hdeg a.val a.2) (Finset.card_le_card_of_injOn (fun w => if hw : w ∈ H0 then ⟨w, hw⟩ else a) ?_ ?_)
      · intro w hw; simp only [Finset.mem_coe, Finset.mem_filter] at hw
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hw.1, ↓reduceDIte]; exact hw.2
      · intro w1 hw1 w2 hw2 heq; simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
        simp only [hw1.1, hw2.1, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
    exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH ht_lo hdegH
  have hforb_single : ∀ u ∈ H0, ∀ a : Fin L, G.Adj u (f a) →
      ∀ (r : ℕ), 4 ≤ r → (hr2 : r ≤ d + 2) → r % 2 = 0 → ¬ G.Adj u (f (a + ⟨r, by omega⟩)) :=
    fun u hu a hua r hr1 hr2 hrev => will_forb_single hk hd_lo hd_ev hno_all hfinj hcyc u (hdisj u hu) a hua r hr1 hr2 hrev
  have hwin : ∀ x : Fin L,
      (∑ u ∈ H0, ((Finset.range LW).filter (fun r => G.Adj u (f (x + step r)))).card) ≤
        4 * (H0.card - 1) + 4 * (LW / (d + 6)) + min 4 (LW % (d + 6)) := by
    intro x
    let cnt : V → ℕ := fun u => ((Finset.range LW).filter (fun r => G.Adj u (f (x + step r)))).card
    change ∑ u ∈ H0, cnt u ≤ _
    set hits := (Finset.range LW).filter (fun r => ∃ u ∈ H0, G.Adj u (f (x + step r)))
    by_cases hne : hits.Nonempty
    · set r0 := hits.min' hne
      have hr0_mem : r0 ∈ hits := Finset.min'_mem hits hne
      have hr0_lt : r0 < LW := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1
      obtain ⟨u0, hu0H, hu0_adj⟩ := (Finset.mem_filter.mp hr0_mem).2
      rw [← Finset.add_sum_erase H0 cnt hu0H]
      have hu0_bd : cnt u0 ≤ 4 * (LW / (d + 6)) + min 4 (LW % (d + 6)) := by
        dsimp only [cnt]
        set q := LW / (d + 6)
        set rem := LW % (d + 6)
        have hLW_eq : LW = q * (d + 6) + rem := by rw [Nat.mul_comm]; exact (Nat.div_add_mod LW (d + 6)).symm
        have hblk : ∀ b len : ℕ, len ≤ d + 6 →
            ((Finset.Ico b (b + len)).filter (fun r => G.Adj u0 (f (x + step r)))).card ≤ min 4 len :=
          fun b len hlen => will_block_le_min4 hd_lo hd_ev (by omega) f u0 (hforb_single u0 hu0H) x b len hlen
        have hdecomp : ∀ m : ℕ, ((Finset.range (m * (d + 6))).filter (fun r => G.Adj u0 (f (x + step r)))).card ≤ 4 * m := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            have hrun : Finset.range ((m + 1) * (d + 6)) = Finset.range (m * (d + 6)) ∪ Finset.Ico (m * (d + 6)) (m * (d + 6) + (d + 6)) := by
              ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; ring_nf; omega
            rw [hrun, Finset.filter_union]
            have hle := Finset.card_union_le
              ((Finset.range (m * (d + 6))).filter (fun r => G.Adj u0 (f (x + step r))))
              ((Finset.Ico (m * (d + 6)) (m * (d + 6) + (d + 6))).filter (fun r => G.Adj u0 (f (x + step r))))
            have hb := le_trans (hblk (m * (d + 6)) (d + 6) (le_refl _)) (min_le_left _ _)
            exact le_trans hle (le_trans (Nat.add_le_add ih hb) (by omega))
        have hrun_tot : Finset.range LW = Finset.range (q * (d + 6)) ∪ Finset.Ico (q * (d + 6)) (q * (d + 6) + rem) := by
          ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hrun_tot, Finset.filter_union]
        have hle := Finset.card_union_le
          ((Finset.range (q * (d + 6))).filter (fun r => G.Adj u0 (f (x + step r))))
          ((Finset.Ico (q * (d + 6)) (q * (d + 6) + rem)).filter (fun r => G.Adj u0 (f (x + step r))))
        have hq_bd := hdecomp q
        have hr_bd := hblk (q * (d + 6)) rem (le_of_lt (Nat.mod_lt LW (by omega)))
        exact le_trans hle (Nat.add_le_add hq_bd hr_bd)
      have hrest_bd : ∑ u ∈ H0.erase u0, cnt u ≤ 4 * (H0.card - 1) := by
        have hterm : ∀ u ∈ H0.erase u0, cnt u ≤ 4 := by
          intro u hu
          have huH : u ∈ H0 := (Finset.mem_erase.mp hu).2
          have hu_ne : u ≠ u0 := (Finset.mem_erase.mp hu).1
          have hsub : (Finset.range LW).filter (fun r => G.Adj u (f (x + step r))) ⊆
              (Finset.Ico r0 (r0 + (d + 4))).filter (fun r => G.Adj u (f (x + step r))) := by
            intro r hr
            have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
            have hur := (Finset.mem_filter.mp hr).2
            have hr_ge : r0 ≤ r := Finset.min'_le hits r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ⟨u, huH, hur⟩⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr_ge, ?_⟩, hur⟩
            by_contra hfar
            have hgap_lo : d + 4 ≤ r - r0 := by omega
            have hgap_hi : r - r0 ≤ d + H0.card + 1 := by omega
            have hzr : x + step r = (x + step r0) + ⟨r - r0, by omega⟩ := by
              rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only [step]
              change r % L = (r0 % L + (r - r0)) % L
              rw [Nat.mod_eq_of_lt (by omega : r < L), Nat.mod_eq_of_lt (by omega : r0 < L),
                  show r0 + (r - r0) = r by omega, Nat.mod_eq_of_lt (by omega : r < L)]
            have hpath := hpan ⟨u0, hu0H⟩ ⟨u, huH⟩ (fun h => hu_ne (congrArg Subtype.val h).symm)
              (r - r0 - (d + 2)) (by omega) (by omega)
            exact hno_all (2 * k + 1) ⟨k, rfl⟩ (le_refl _) (by omega)
              (cycle_of_path_and_arc (by omega) (by omega) (by omega) (by omega) (by omega)
                hfinj hcyc hdisj hpath hzr hu0_adj hur)
          exact le_trans (Finset.card_le_card hsub)
            (le_trans (will_block_le_min4 hd_lo hd_ev (by omega) f u (hforb_single u huH) x r0 (d + 4) (by omega)) (min_le_left _ _))
        calc ∑ u ∈ H0.erase u0, cnt u
            ≤ ∑ _u ∈ H0.erase u0, 4 := Finset.sum_le_sum hterm
          _ = 4 * (H0.card - 1) := by rw [Finset.sum_const, Finset.card_erase_of_mem hu0H, smul_eq_mul, mul_comm]
      omega
    · have h0 : ∑ u ∈ H0, cnt u = 0 := by
        refine Finset.sum_eq_zero (fun u hu => ?_)
        dsimp only [cnt]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r hr
        exact hne ⟨r, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, ⟨u, hu, (Finset.mem_filter.mp hr).2⟩⟩⟩
      omega
  have hsum_eq : ∑ x : Fin L, ∑ u ∈ H0, ((Finset.range LW).filter (fun r => G.Adj u (f (x + step r)))).card =
      LW * ∑ u ∈ H0, (Finset.univ.filter (fun y : Fin L => G.Adj u (f y))).card := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h1 : ∀ r ∈ Finset.range LW,
        ∑ x : Fin L, (if G.Adj u (f (x + step r)) then 1 else 0) =
        (Finset.univ.filter (fun y : Fin L => G.Adj u (f y))).card := by
      intro r _
      rw [Finset.card_filter]
      exact Fintype.sum_bijective (fun x : Fin L => x + step r)
        (Equiv.addRight (step r)).bijective _ _ (fun _ => rfl)
    calc ∑ x : Fin L, ((Finset.range LW).filter (fun r => G.Adj u (f (x + step r)))).card
        = ∑ x : Fin L, ∑ r ∈ Finset.range LW, (if G.Adj u (f (x + step r)) then 1 else 0) :=
          Finset.sum_congr rfl (fun x _ => Finset.card_filter _ _)
      _ = ∑ r ∈ Finset.range LW, ∑ x : Fin L, (if G.Adj u (f (x + step r)) then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ _r ∈ Finset.range LW, (Finset.univ.filter (fun y : Fin L => G.Adj u (f y))).card :=
          Finset.sum_congr rfl h1
      _ = LW * (Finset.univ.filter (fun y : Fin L => G.Adj u (f y))).card := by simp
  calc LW * ∑ u ∈ H0, (Finset.univ.filter (fun y : Fin L => G.Adj u (f y))).card
      = ∑ x : Fin L, ∑ u ∈ H0, ((Finset.range LW).filter (fun r => G.Adj u (f (x + step r)))).card := hsum_eq.symm
    _ ≤ ∑ _x : Fin L, (4 * (H0.card - 1) + 4 * (LW / (d + 6)) + min 4 (LW % (d + 6))) := Finset.sum_le_sum (fun x _ => hwin x)
    _ = L * (4 * (H0.card - 1) + 4 * (LW / (d + 6)) + min 4 (LW % (d + 6))) := by simp

end OddWillCross


namespace OddProof2BSubA41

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

private def faVal (k t m : ℕ) : ℕ :=
  if m ≤ t then m * (m - 1) / 2
  else if m ≤ 2 * k then
    t * (t - 1) / 2 + ((m + 1) / 2) * ((m + 2) / 2) - ((t + 1) / 2) * ((t + 2) / 2)
  else
    t * (t - 1) / 2 + k * (k + 1) - ((t + 1) / 2) * ((t + 2) / 2) + k * (m - 2 * k)

private def eOVal (k L : ℕ) : ℕ :=
  let M := k - 2
  L + 2 + (M / 3) * L + (M % 3) * ((L - 1) / 2)

private def c12Val (L1 L2 d1 d2 : ℕ) : ℕ :=
  let b4 := (L1 * L2) / 4
  if d2 = d1 then min b4 (4 * L2)
  else if d2 = d1 + 2 then min b4 (8 * L2)
  else if d2 = d1 + 4 then min b4 (11 * L2)
  else if d2 = d1 + 6 then min b4 (14 * L2)
  else b4

private def a0Val (L d : ℕ) : ℕ := min ((L - 1) / 2) ((4 * L) / (d + 6))

private def TVal (L d : ℕ) : ℕ :=
  let t2 := (L + 4) / 3
  let t4 := if 4 ≤ d then min t2 (L / 3) else t2
  let t6 := if 6 ≤ d then min t4 ((2 * L) / 7) else t4
  if 8 ≤ d then min t6 (L / 4) else t6

private def crW_cW8 (L d : ℕ) : ℕ := 8 * TVal L d

private def crW_ch8 (L d : ℕ) : ℕ :=
  let T := TVal L d
  let a0 := a0Val L d
  if 6 ≤ d ∨ 8 * a0 ≤ 3 * L + 14 then 8 * (a0 - T) else (3 * L + 14) - 8 * T

private def crW_c08 (L d : ℕ) : ℕ :=
  let a0 := a0Val L d
  if 6 ≤ d ∨ 8 * a0 ≤ 3 * L + 14 then 0 else L

private def willCrOne (kp dp t a0 : ℕ) : ℕ :=
  let L := 2 * kp + 1 + dp
  let np := 2 * kp + 1
  let b0 := t * a0
  let b1 :=
    if 4 ≤ t ∧ t ≤ L then
      let lo1 := dp + 4
      let hi1 := min (L - 1) (dp + t + 1)
      let lo2 := max 1 (np - t - 1)
      let hi2 := np - 4
      let len :=
        if lo1 ≤ hi1 then
          if lo2 ≤ hi2 ∧ lo2 ≤ hi1 + 1 ∧ lo1 ≤ hi2 + 1 then max hi1 hi2 - min lo1 lo2 + 1
          else hi1 - lo1 + 1
        else 0
      if 0 < len ∧ len ≤ L + 1 then ((t - 1) * (L - len + 1)) / 2 + a0 else b0
    else b0
  let b2 :=
    if 2 ≤ dp ∧ dp ≤ 12 ∧ dp + 6 ≤ t ∧ t ≤ 2 * kp ∧ t ≤ L + dp + 7 ∧ 5 ≤ kp then
      ((t - 1) * (L - t + dp + 7) + 3 * a0) / 3
    else b0
  let b3 :=
    if 4 ≤ t ∧ t ≤ 2 * kp - 1 ∧ dp + t + 2 ≤ L then
      let LW := dp + t + 2
      (L * (4 * (t - 1) + 4 * (LW / (dp + 6)) + min 4 (LW % (dp + 6)))) / LW
    else b0
  min b0 (min b1 (min b2 b3))

private def willCrPair (k d t : ℕ) : ℕ :=
  let L := 2 * k + 1 + d
  let a0 := a0Val L d
  min (willCrOne k d t a0) (willCrOne (k + (d - 2) / 2) 2 t a0)

private def checkEndpoint (k d1 d2 t useH V : ℕ) : Bool :=
  let L1 := 2 * k + 1 + d1
  let L2 := 2 * k + 1 + d2
  let W := if useH == 1 then V - t else V
  let cH := if useH == 1 then willCrPair k d1 t + willCrPair k d2 t else 0
  let base24 : ℤ := 24 * ((eOVal k L1 + eOVal k L2 + c12Val L1 L2 d1 d2 + cH : ℕ) : ℤ)
  let cW24 : ℤ := 3 * ((crW_cW8 L1 d1 + crW_cW8 L2 d2 : ℕ) : ℤ)
  let ch24 : ℤ := 3 * ((crW_ch8 L1 d1 + crW_ch8 L2 d2 : ℕ) : ℤ)
  let c024 : ℤ := 3 * ((crW_c08 L1 d1 + crW_c08 L2 d2 : ℕ) : ℤ)
  let rhs24 : ℤ := 4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ))
  let u1 : ℤ := base24 + 24 * (faVal k t V : ℤ) + cW24 * (W : ℤ) + 4 * ch24 + c024
  let u2 : ℤ := base24 + 24 * (faVal k t V : ℤ) + 24 * (V : ℤ) + cW24 * (W : ℤ) + c024 + 5 * (ch24 - 12 * (2 * (k : ℤ) + 1))
  let h3a : ℤ := (V : ℤ) - 2 * (k : ℤ)
  let u3a : ℤ := base24 + 24 * (faVal k t (2 * k) : ℤ) + 24 * (V : ℤ) - 12 * h3a + cW24 * (W : ℤ) + c024 + h3a * ch24
  let h3 : ℤ := (V : ℤ) - 2 * (k : ℤ) + 1
  let u3 : ℤ := base24 + 24 * (faVal k t (2 * k) : ℤ) - 12 * (k : ℤ) * (2 * (k : ℤ) - (V : ℤ)) + 24 * (V : ℤ) + cW24 * (W : ℤ) + c024 + h3 * (ch24 - 12 * ((k : ℤ) + 1))
  let u4 : ℤ := base24 + 24 * (faVal k t (k - 1) : ℤ) + 12 * ((V : ℤ) + (k : ℤ) - 1) + cW24 * (W : ℤ) + (W : ℤ) * ch24 + c024
  decide (u1 < rhs24 ∧ u2 < rhs24 ∧ u3a < rhs24 ∧ u3 < rhs24 ∧ u4 < rhs24)

private def checkSubATuple (k d1 d2 t : ℕ) : Bool :=
  let L1 := 2 * k + 1 + d1
  let L2 := 2 * k + 1 + d2
  let Vmax := 8 * k + 1 - L1 - L2
  let ok0 := checkEndpoint k d1 d2 t 0 (2 * k) && checkEndpoint k d1 d2 t 0 Vmax
  let ok1 := (4 ≤ t) && checkEndpoint k d1 d2 t 1 (2 * k) && checkEndpoint k d1 d2 t 1 Vmax
  ok0 || ok1

private def checkSubARange (k0 len : ℕ) : Bool :=
  (List.range len).all fun ki =>
    let k := k0 + ki
    (List.range 6).all fun i1 =>
      let d1 := 2 * (i1 + 1)
      (List.range (6 - i1)).all fun j =>
        let d2 := d1 + 2 * j
        (List.range (2 * k - 2)).all fun ti =>
          checkSubATuple k d1 d2 (3 + ti)

set_option maxHeartbeats 800000 in
private lemma checkSubA_1 : checkSubARange 20 4 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkSubA_2 : checkSubARange 24 4 = true := by decide
set_option maxHeartbeats 800000 in
private lemma checkSubA_3 : checkSubARange 28 4 = true := by decide

private lemma checkSubATuple_of_all {k d1 d2 t : ℕ}
    (hk1 : 20 ≤ k) (hk2 : k ≤ 31)
    (hd1 : 2 ≤ d1) (hd12 : d1 ≤ d2) (hd2 : d2 ≤ 12) (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0)
    (ht1 : 3 ≤ t) (ht2 : t ≤ 2 * k) :
    checkSubATuple k d1 d2 t = true := by
  have hk_ok : (List.range 6).all (fun i1 =>
      let d1 := 2 * (i1 + 1)
      (List.range (6 - i1)).all fun j =>
        let d2 := d1 + 2 * j
        (List.range (2 * k - 2)).all fun ti => checkSubATuple k d1 d2 (3 + ti)) = true := by
    by_cases h1 : k < 24
    · have := List.all_eq_true.mp checkSubA_1 (k - 20) (List.mem_range.mpr (by omega))
      dsimp only at this; rwa [show 20 + (k - 20) = k by omega] at this
    · by_cases h2 : k < 28
      · have := List.all_eq_true.mp checkSubA_2 (k - 24) (List.mem_range.mpr (by omega))
        dsimp only at this; rwa [show 24 + (k - 24) = k by omega] at this
      · have := List.all_eq_true.mp checkSubA_3 (k - 28) (List.mem_range.mpr (by omega))
        dsimp only at this; rwa [show 28 + (k - 28) = k by omega] at this
  have h2 := List.all_eq_true.mp hk_ok (d1 / 2 - 1) (List.mem_range.mpr (by omega))
  dsimp only at h2
  have h3 := List.all_eq_true.mp h2 ((d2 - d1) / 2) (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 (t - 3) (List.mem_range.mpr (by omega))
  rwa [show 2 * (d1 / 2 - 1 + 1) = d1 by omega, show d1 + 2 * ((d2 - d1) / 2) = d2 by omega, show 3 + (t - 3) = t by omega] at h4

private def checkSmallV2BAll : Bool :=
  (List.range 12).all fun ki =>
    let k := 20 + ki
    (List.range 6).all fun i1 =>
      let d1 := 2 * (i1 + 1)
      (List.range (6 - i1)).all fun j =>
        let d2 := d1 + 2 * j
        let L1 := 2 * k + 1 + d1
        let L2 := 2 * k + 1 + d2
        decide (24 * (eOVal k L1 + eOVal k L2 + c12Val L1 L2 d1 d2 + k * (2 * k)) +
          3 * (2 * k * (3 * L1 + 14) + L1) + 3 * (2 * k * (3 * L2 + 14) + L2) <
          4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + 2 * k)))

private lemma checkSmallV2BAll_ok : checkSmallV2BAll = true := by decide

private lemma poly_2B_smallV (k d1 d2 V : ℕ) (hk1 : 20 ≤ k) (hk2 : k ≤ 31)
    (hd1 : 2 ≤ d1) (hd12 : d1 ≤ d2) (hd2 : d2 ≤ 12) (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0)
    (hV2k : V ≤ 2 * k) :
    let L1 := 2 * k + 1 + d1
    let L2 := 2 * k + 1 + d2
    24 * (eOVal k L1 + eOVal k L2 + c12Val L1 L2 d1 d2 + k * V) +
      3 * (V * (3 * L1 + 14) + L1) + 3 * (V * (3 * L2 + 14) + L2) <
    4 * (16 * k * k + 2 * k + 6 * k * (L1 + L2 + V)) := by
  dsimp only
  have h0 := List.all_eq_true.mp checkSmallV2BAll_ok (k - 20) (List.mem_range.mpr (by omega))
  rw [show 20 + (k - 20) = k by omega] at h0
  have h1 := List.all_eq_true.mp h0 (d1 / 2 - 1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 ((d2 - d1) / 2) (List.mem_range.mpr (by omega))
  dsimp only at h2
  rw [show 2 * (d1 / 2 - 1 + 1) = d1 by omega, show d1 + 2 * ((d2 - d1) / 2) = d2 by omega,
      decide_eq_true_eq] at h2
  have hVmul1 : V * (3 * (2 * k + 1 + d1) + 14) ≤ 2 * k * (3 * (2 * k + 1 + d1) + 14) :=
    Nat.mul_le_mul_right _ hV2k
  have hVmul2 : V * (3 * (2 * k + 1 + d2) + 14) ≤ 2 * k * (3 * (2 * k + 1 + d2) + 14) :=
    Nat.mul_le_mul_right _ hV2k
  have hcancel1 : 24 * (k * (2 * k)) = 4 * (6 * k * (2 * k)) := by ring
  have hcancel2 : 24 * (k * V) = 4 * (6 * k * V) := by ring
  have hdist1 : 4 * (16 * k * k + 2 * k + 6 * k * (2 * k + 1 + d1 + (2 * k + 1 + d2) + 2 * k)) =
      4 * (16 * k * k + 2 * k + 6 * k * (2 * k + 1 + d1 + (2 * k + 1 + d2))) + 4 * (6 * k * (2 * k)) := by ring
  have hdist2 : 4 * (16 * k * k + 2 * k + 6 * k * (2 * k + 1 + d1 + (2 * k + 1 + d2) + V)) =
      4 * (16 * k * k + 2 * k + 6 * k * (2 * k + 1 + d1 + (2 * k + 1 + d2))) + 4 * (6 * k * V) := by ring
  omega

private lemma faVal_step_ge_half (k t m : ℕ) (ht : 3 ≤ t) (ht2k : t ≤ 2 * k) (hm1 : k ≤ m) (hm2 : m < 2 * k) :
    2 * faVal k t m + k ≤ 2 * faVal k t (m + 1) := by
  unfold faVal
  by_cases h1 : m + 1 ≤ t
  · rw [if_pos (by omega : m ≤ t), if_pos h1]
    have htri : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with
      | zero => omega
      | succ r => simp only [Nat.add_sub_cancel]; ring
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, htri]; omega
  · rw [if_neg h1, if_pos (by omega : m + 1 ≤ 2 * k)]
    by_cases h2 : m ≤ t
    · have hmt : m = t := by omega
      rw [hmt, if_pos (le_refl _)]
      have hinc : ((t + 1 + 1) / 2) * ((t + 1 + 2) / 2) = ((t + 1) / 2) * ((t + 2) / 2) + (t + 2) / 2 := by
        rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
        · have e1 : (t + 1 + 1) / 2 = r + 1 := by omega
          have e2 : (t + 1 + 2) / 2 = r + 1 := by omega
          have e3 : (t + 1) / 2 = r := by omega
          have e4 : (t + 2) / 2 = r + 1 := by omega
          simp only [e1, e2, e3, e4]; ring
        · have e1 : (t + 1 + 1) / 2 = r + 1 := by omega
          have e2 : (t + 1 + 2) / 2 = r + 2 := by omega
          have e3 : (t + 1) / 2 = r + 1 := by omega
          have e4 : (t + 2) / 2 = r + 1 := by omega
          simp only [e1, e2, e3, e4]; ring
      rw [hinc]; omega
    · rw [if_neg h2, if_pos (by omega : m ≤ 2 * k)]
      have hle : ((t + 1) / 2) * ((t + 2) / 2) ≤ ((m + 1) / 2) * ((m + 2) / 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hinc : ((m + 1 + 1) / 2) * ((m + 1 + 2) / 2) = ((m + 1) / 2) * ((m + 2) / 2) + (m + 2) / 2 := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · have e1 : (m + 1 + 1) / 2 = r + 1 := by omega
          have e2 : (m + 1 + 2) / 2 = r + 1 := by omega
          have e3 : (m + 1) / 2 = r := by omega
          have e4 : (m + 2) / 2 = r + 1 := by omega
          simp only [e1, e2, e3, e4]; ring
        · have e1 : (m + 1 + 1) / 2 = r + 1 := by omega
          have e2 : (m + 1 + 2) / 2 = r + 2 := by omega
          have e3 : (m + 1) / 2 = r + 1 := by omega
          have e4 : (m + 2) / 2 = r + 1 := by omega
          simp only [e1, e2, e3, e4]; ring
      rw [hinc]; omega

private lemma faVal_down_from_2k (k t m : ℕ) (ht : 3 ≤ t) (ht2k : t ≤ 2 * k) (hm1 : k ≤ m) (hm2 : m ≤ 2 * k) :
    2 * faVal k t m + k * (2 * k - m) ≤ 2 * faVal k t (2 * k) := by
  obtain ⟨r, hr⟩ : ∃ r, 2 * k - m = r := ⟨2 * k - m, rfl⟩
  induction r generalizing m with
  | zero => have : m = 2 * k := by omega
            subst this; simp
  | succ r ih =>
    have hlt : m < 2 * k := by omega
    have hstep := faVal_step_ge_half k t m ht ht2k hm1 hlt
    have hih := ih (m + 1) (by omega) (by omega) (by omega)
    rw [show 2 * k - (m + 1) = r by omega] at hih
    rw [hr, Nat.mul_succ]; omega

private lemma faVal_mono (k t : ℕ) (ht : 3 ≤ t) (ht2k : t ≤ 2 * k) {a b : ℕ} (hab : a ≤ b) :
    faVal k t a ≤ faVal k t b := by
  induction hab with
  | refl => exact le_refl _
  | @step m hle ih =>
    refine le_trans ih ?_
    change faVal k t m ≤ faVal k t (m + 1)
    unfold faVal
    by_cases h1 : m + 1 ≤ t
    · rw [if_pos (by omega), if_pos h1]
      have : m * (m - 1) ≤ (m + 1) * (m + 1 - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · by_cases h2 : m + 1 ≤ 2 * k
      · rw [if_neg h1, if_pos h2]
        by_cases h3 : m ≤ t
        · have hmt : m = t := by omega
          rw [hmt, if_pos (le_refl _)]
          have : ((t + 1) / 2) * ((t + 2) / 2) ≤ ((t + 1 + 1) / 2) * ((t + 1 + 2) / 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        · rw [if_neg h3, if_pos (by omega)]
          have : ((m + 1) / 2) * ((m + 2) / 2) ≤ ((m + 1 + 1) / 2) * ((m + 1 + 2) / 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
      · rw [if_neg h1, if_neg h2]
        by_cases h3 : m ≤ t
        · have hmt : m = 2 * k := by omega
          have hte : t = 2 * k := by omega
          rw [hmt, hte, if_pos (le_refl _)]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k + 2) / 2 = k + 1 := by omega
          rw [h1', h2']; omega
        · by_cases h4 : m ≤ 2 * k
          · have hm2k : m = 2 * k := by omega
            rw [if_neg h3, if_pos h4, hm2k]
            have h1' : (2 * k + 1) / 2 = k := by omega
            have h2' : (2 * k + 2) / 2 = k + 1 := by omega
            rw [h1', h2']; omega
          · rw [if_neg h3, if_neg h4]
            have : k * (m - 2 * k) ≤ k * (m + 1 - 2 * k) := Nat.mul_le_mul_left k (by omega)
            omega

private lemma faVal_sub_ge_2k (k t V h : ℕ) (ht2k : t ≤ 2 * k) (hVh : 2 * k ≤ V - h) (hhV : h ≤ V) :
    faVal k t (V - h) + k * h = faVal k t V := by
  unfold faVal
  by_cases h1 : V - h ≤ t
  · have hVhe : V - h = 2 * k := by omega
    have hte : t = 2 * k := by omega
    rw [if_pos h1, hVhe, hte]
    by_cases h2 : V ≤ 2 * k
    · have hVe : V = 2 * k := by omega
      have hh0 : h = 0 := by omega
      rw [if_pos h2, hVe, hh0]; simp
    · rw [if_neg h2, if_neg h2]
      have e1 : (2 * k + 1) / 2 = k := by omega
      have e2 : (2 * k + 2) / 2 = k + 1 := by omega
      have e3 : V - 2 * k = h := by omega
      rw [e1, e2, e3]; omega
  · by_cases h2 : V - h ≤ 2 * k
    · have hVhe : V - h = 2 * k := by omega
      rw [if_neg h1, if_pos h2, hVhe]
      by_cases h3 : V ≤ 2 * k
      · have hVe : V = 2 * k := by omega
        have hh0 : h = 0 := by omega
        rw [if_neg (by omega), if_pos h3, hVe, hh0]; simp
      · rw [if_neg (by omega), if_neg h3]
        have e1 : (2 * k + 1) / 2 = k := by omega
        have e2 : (2 * k + 2) / 2 = k + 1 := by omega
        have e3 : V - 2 * k = h := by omega
        rw [e1, e2, e3]
    · rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega)]
      have e3 : V - 2 * k = (V - h - 2 * k) + h := by omega
      rw [e3]; ring

private lemma linear_lt_of_endpoints {A B x0 x1 x : ℤ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : A * x0 + B < 0) (h1 : A * x1 + B < 0) : A * x + B < 0 := by
  by_cases heq : x0 = x1
  · have : x = x0 := by omega
    subst this; exact h0
  · have hpos : 0 < x1 - x0 := by omega
    have hcomb : (x1 - x0) * (A * x + B) = (x1 - x) * (A * x0 + B) + (x - x0) * (A * x1 + B) := by ring
    nlinarith

private lemma apply_will_cr_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {kp dp : ℕ} (hk : 5 ≤ kp) (hd_lo : 2 ≤ dp) (hd_hi : dp ≤ 12) (hd_ev : dp % 2 = 0) (hkd : dp + 7 ≤ 2 * kp)
    (hno_all : ∀ L' : ℕ, Odd L' → 2 * kp + 1 ≤ L' → L' < 2 * kp + 1 + dp → ¬ (cycleGraph L' ⊑ G))
    {f : Fin (2 * kp + 1 + dp) → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin (2 * kp + 1 + dp), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * kp + 1 + dp), u ≠ f i)
    (ht4 : 4 ≤ H0.card) (htL : H0.card ≤ 2 * kp + 1 + dp)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card)
    (a0 : ℕ) (hcap : ∀ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj u (f x))).card ≤ a0) :
    ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin (2 * kp + 1 + dp) => G.Adj u (f x))).card ≤
      willCrOne kp dp H0.card a0 := by
  let L := 2 * kp + 1 + dp
  let cr := ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
  have hno : ¬ (cycleGraph (2 * kp + 1) ⊑ G) := hno_all (2 * kp + 1) ⟨kp, rfl⟩ (le_refl _) (by omega)
  have hcr_le : cr ≤ H0.card * a0 := by
    calc cr ≤ ∑ _u ∈ H0, a0 := Finset.sum_le_sum (fun u hu => hcap u hu)
      _ = H0.card * a0 := by simp
  unfold willCrOne; dsimp only
  refine le_min hcr_le (le_min ?_ (le_min ?_ ?_))
  · rw [if_pos ⟨ht4, htL⟩]
    let lo1 := dp + 4
    let hi1 := min (L - 1) (dp + H0.card + 1)
    let lo2 := max 1 (2 * kp + 1 - H0.card - 1)
    let hi2 := 2 * kp + 1 - 4
    by_cases h1 : lo1 ≤ hi1
    · rw [if_pos h1]
      by_cases h2 : lo2 ≤ hi2 ∧ lo2 ≤ hi1 + 1 ∧ lo1 ≤ hi2 + 1
      · rw [if_pos h2]
        by_cases hcond : 0 < max hi1 hi2 - min lo1 lo2 + 1 ∧ max hi1 hi2 - min lo1 lo2 + 1 ≤ L + 1
        · rw [if_pos hcond]
          have hbound := OddWillCross.will_sym_1shift_bound hk hd_lo hno hfinj hcyc H0 hdisj ht4 htL hdeg a0 hcap
            (min lo1 lo2) (max hi1 hi2) (by omega) (by omega) (by omega) (fun r hr1 hr2 => by
              by_cases hsplit : r ≤ hi1
              · by_cases hrlo : lo1 ≤ r
                · left; omega
                · right; omega
              · right; omega)
          dsimp only [lo1, hi1, lo2, hi2, L] at hbound; omega
        · rw [if_neg hcond]; exact hcr_le
      · rw [if_neg h2]
        by_cases hcond : 0 < hi1 - lo1 + 1 ∧ hi1 - lo1 + 1 ≤ L + 1
        · rw [if_pos hcond]
          have hbound := OddWillCross.will_sym_1shift_bound hk hd_lo hno hfinj hcyc H0 hdisj ht4 htL hdeg a0 hcap
            lo1 hi1 (by omega) (by omega) h1 (fun r hr1 hr2 => Or.inl (by omega))
          dsimp only [lo1, hi1, lo2, hi2, L] at hbound; omega
        · rw [if_neg hcond]; exact hcr_le
    · rw [if_neg h1, if_neg (by omega)]; exact hcr_le
  · split_ifs with h2
    · have hbound := OddWillCross.williamson_cross_edge_bound_cap hk hd_lo hd_hi hkd hno hfinj hcyc H0 hdisj
        h2.2.2.1 h2.2.2.2.1 hdeg a0 hcap
      omega
    · exact hcr_le
  · split_ifs with h3
    · have hbound := OddWillCross.will_sliding_window_bound hk hd_lo hd_ev hno_all hfinj hcyc H0 hdisj ht4 h3.2.1 hdeg
      exact (Nat.le_div_iff_mul_le (by omega : 0 < dp + H0.card + 2)).mpr (by rw [mul_comm]; exact hbound)
    · exact hcr_le

/-- Integer-threshold denominator-8 `P_2` split on `W ⊆ S`. -/
private lemma crW_bound_8 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} (S W : Finset V) (hWS : W ⊆ S) (hSU : ∀ v ∈ S, v ∈ U)
    {k d L : ℕ} [NeZero L] (hk : 20 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12) (hd_even : d % 2 = 0)
    (hL_eq : L = 2 * k + 1 + d)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hdisj : ∀ v ∈ S, ∀ j : Fin L, f j ≠ v)
    (hno_all : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (hno_pred : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hp2_T : ∀ u ∈ W, ∀ w ∈ S, ∀ v ∈ W, u ≠ v → G.Adj u w → G.Adj w v →
      min ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj u (f j))).card
          ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card ≤ TVal L d) :
    ∃ H : Finset V, H ⊆ W ∧
      2 * (G.induce (S : Set V)).edgeFinset.card ≤
        2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + 2 * (S.card - H.card) + H.card ∧
      8 * OddEdgeSplit.crossEdges G W (Finset.univ.image f) ≤
        crW_cW8 L d * W.card + crW_ch8 L d * H.card + crW_c08 L d := by
  let deg : V → ℕ := fun v => ((Finset.univ : Finset (Fin L)).filter (fun j => G.Adj v (f j))).card
  let T := TVal L d
  let a0 := a0Val L d
  have hsingle : ∀ v ∈ W, 2 * deg v ≤ L - 1 ∧ deg v ≤ a0 := by
    intro v hv
    have h12 := OddCycleLibC1.external_deg_bound (by omega) hd_even hd_lo hL_eq f hmem hadj hno_all v (hSU v (hWS hv)) (hdisj v (hWS hv))
    refine ⟨h12.1, ?_⟩
    unfold a0 a0Val
    exact le_min (by dsimp only [deg]; omega) (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact h12.2))
  let H : Finset V := W.filter (fun v => T < deg v)
  have hHW : H ⊆ W := Finset.filter_subset _ _
  have hHS : H ⊆ S := Finset.Subset.trans hHW hWS
  have hdegH : ∀ x ∈ S, (H.filter (G.Adj x)).card ≤ 1 := by
    intro x hxS
    by_contra hgt; push Not at hgt
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp hgt
    have hu1H := (Finset.mem_filter.mp hu1).1; have hu2H := (Finset.mem_filter.mp hu2).1
    have h1 := (Finset.mem_filter.mp hu1H).2; have h2 := (Finset.mem_filter.mp hu2H).2
    have hp : min (deg u1) (deg u2) ≤ T := hp2_T u1 (hHW hu1H) x hxS u2 (hHW hu2H) hne (Finset.mem_filter.mp hu1).2.symm (Finset.mem_filter.mp hu2).2
    have hm := min_choice (deg u1) (deg u2); omega
  let S' := S \ H
  have hdisj_SH : Disjoint S' H := Finset.sdiff_disjoint
  have hunion_SH : S' ∪ H = S := Finset.sdiff_union_of_subset hHS
  have hdeg_split : ∀ v : V, (S.filter (G.Adj v)).card = (S'.filter (G.Adj v)).card + (H.filter (G.Adj v)).card := by
    intro v; rw [← hunion_SH, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj_SH))]
  have hedge : 2 * (G.induce (S : Set V)).edgeFinset.card ≤
      2 * (G.induce (S' : Set V)).edgeFinset.card + 2 * (S.card - H.card) + H.card := by
    have hsumS : ∑ v ∈ S', (S.filter (G.Adj v)).card + ∑ v ∈ H, (S.filter (G.Adj v)).card =
        2 * (G.induce (S : Set V)).edgeFinset.card := by
      rw [← Finset.sum_union hdisj_SH, hunion_SH, OddEdgeSplit.sum_induce_degrees_eq_twice_edges G S]
    have hsumS' : ∑ v ∈ S', (S.filter (G.Adj v)).card =
        2 * (G.induce (S' : Set V)).edgeFinset.card + OddEdgeSplit.crossEdges G S' H := by
      rw [Finset.sum_congr rfl (fun v _ => hdeg_split v), Finset.sum_add_distrib, OddEdgeSplit.sum_induce_degrees_eq_twice_edges G S']; rfl
    have hsumH : ∑ v ∈ H, (S.filter (G.Adj v)).card =
        OddEdgeSplit.crossEdges G H S' + ∑ v ∈ H, (H.filter (G.Adj v)).card := by
      rw [Finset.sum_congr rfl (fun v _ => hdeg_split v), Finset.sum_add_distrib]; rfl
    have hcr_le : OddEdgeSplit.crossEdges G S' H ≤ S'.card := by
      calc OddEdgeSplit.crossEdges G S' H = ∑ v ∈ S', (H.filter (G.Adj v)).card := rfl
        _ ≤ ∑ _v ∈ S', 1 := Finset.sum_le_sum (fun v hv => hdegH v (Finset.sdiff_subset hv))
        _ = S'.card := by simp
    have hHH_le : ∑ v ∈ H, (H.filter (G.Adj v)).card ≤ H.card := by
      calc ∑ v ∈ H, (H.filter (G.Adj v)).card ≤ ∑ _v ∈ H, 1 := Finset.sum_le_sum (fun v hv => hdegH v (hHS hv))
        _ = H.card := by simp
    have hcardS' : S'.card = S.card - H.card := Finset.card_sdiff_of_subset hHS
    rw [hsumS', hsumH, OddEdgeSplit.crossEdges_symm G H S'] at hsumS; omega
  let W0 := W \ H
  have hcard_WH : W0.card + H.card = W.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hHW]
  have hcr_eq : OddEdgeSplit.crossEdges G W (Finset.univ.image f) = (∑ v ∈ W0, deg v) + (∑ v ∈ H, deg v) := by
    rw [OddEdgeSplit.crossEdges_image_eq_sum G W f, ← Finset.sdiff_union_of_subset hHW, Finset.sum_union Finset.sdiff_disjoint]
  have hW0_sum : ∑ v ∈ W0, deg v ≤ W0.card * T := by
    calc ∑ v ∈ W0, deg v ≤ ∑ _v ∈ W0, T := Finset.sum_le_sum (fun v hv => by
          have hvW := (Finset.mem_sdiff.mp hv).1; have hvH := (Finset.mem_sdiff.mp hv).2
          have : ¬ (T < deg v) := fun h => hvH (Finset.mem_filter.mpr ⟨hvW, h⟩)
          omega)
      _ = W0.card * T := by simp
  refine ⟨H, hHW, hedge, ?_⟩
  rw [hcr_eq]
  unfold crW_cW8 crW_ch8 crW_c08; dsimp only
  by_cases hcond : 6 ≤ d ∨ 8 * a0 ≤ 3 * L + 14
  · rw [if_pos hcond, if_pos hcond]
    have hH_sum : ∑ v ∈ H, deg v ≤ H.card * a0 := by
      calc ∑ v ∈ H, deg v ≤ ∑ _v ∈ H, a0 := Finset.sum_le_sum (fun v hv => (hsingle v (hHW hv)).2)
        _ = H.card * a0 := by simp
    by_cases hTa : T ≤ a0
    · have h1 : H.card * a0 = H.card * T + H.card * (a0 - T) := by rw [← Nat.mul_add, Nat.add_sub_of_le hTa]
      have h2 : W0.card * T + H.card * T = W.card * T := by rw [← Nat.add_mul, hcard_WH]
      have h3 : 8 * (H.card * (a0 - T)) = 8 * (a0Val L d - TVal L d) * H.card := by dsimp only [a0, T]; ring
      have h4 : 8 * (W.card * T) = 8 * TVal L d * W.card := by dsimp only [T]; ring
      omega
    · have hH0 : H.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; have := (Finset.mem_filter.mp hv).2; have := (hsingle v (hHW hv)).2; omega
      have hW0e : W0.card = W.card := by omega
      rw [hH0] at hH_sum; rw [hW0e] at hW0_sum
      have h4 : 8 * (W.card * T) = 8 * TVal L d * W.card := by dsimp only [T]; ring
      have h5 := Nat.mul_le_mul_left 8 hW0_sum; rw [h4] at h5; omega
  · rw [if_neg hcond, if_neg hcond]
    have hH_sum : 8 * ∑ v ∈ H, deg v ≤ H.card * (3 * L + 14) + L := by
      refine OddEdgeSplit.cross_sum_of_c1_pair_14 H deg L (fun u hu => (hsingle u (hHW hu)).1) ?_
      intro u hu v hv huv
      exact OddCycleLibC1.thm_c1_pair_bound_14 (by omega) f hmem hadj hno_pred u v (hSU u (hHS hu)) (hSU v (hHS hv)) huv (hdisj u (hHS hu)) (hdisj v (hHS hv))
    have h8T_le : 8 * T ≤ 3 * L + 14 := by
      have : T ≤ (L + 4) / 3 := by unfold T TVal; dsimp only; split_ifs <;> omega
      omega
    have h1 : H.card * (3 * L + 14) = H.card * (8 * T) + H.card * ((3 * L + 14) - 8 * T) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le h8T_le]
    have h2 : 8 * (W0.card * T) + H.card * (8 * T) = 8 * TVal L d * W.card := by
      dsimp only [T]; rw [← hcard_WH]; ring
    have h3 : H.card * ((3 * L + 14) - 8 * T) = (3 * L + 14 - 8 * TVal L d) * H.card := by
      dsimp only [T]; exact mul_comm _ _
    omega

private lemma crW_ch8_le (L d : ℕ) (hL : 43 ≤ L) (hd1 : 2 ≤ d) (hd2 : d ≤ 12) :
    crW_ch8 L d ≤ L / 2 + 15 := by
  have hdiv12 : 6 ≤ d → (4 * L) / (d + 6) ≤ (4 * L) / 12 := fun h => Nat.div_le_div_left (by omega) (by omega)
  have hdiv14 : 8 ≤ d → (4 * L) / (d + 6) ≤ (4 * L) / 14 := fun h => Nat.div_le_div_left (by omega) (by omega)
  unfold crW_ch8 TVal a0Val; dsimp only; split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma solve_2B_subA : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro n m hn hn63 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1_lo hL12 hL2_hi ho1 ho2 hd hf1 hf2 hm1 hm2
  dsimp only
  intro hcr_eq hcr_g2 hcr_g4 hcr_g6 hcr_4c hp2_68 hsubA
  classical
  rcases hodd with ⟨k, rfl⟩
  have hk_lo : 20 ≤ k := by omega
  have hk_hi : k ≤ 31 := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv] at hsubA ⊢
  obtain ⟨d1, hd1_def⟩ : ∃ d : ℕ, d = L1 - (2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨d2, hd2_def⟩ : ∃ d : ℕ, d = L2 - (2 * k + 1) := ⟨_, rfl⟩
  have hd1_lo : 2 ≤ d1 := by omega
  have hd12 : d1 ≤ d2 := by omega
  have hd2_hi : d2 ≤ 12 := by omega
  have hd1e : d1 % 2 = 0 := by rcases ho1 with ⟨j, hj⟩; omega
  have hd2e : d2 % 2 = 0 := by rcases ho2 with ⟨j, hj⟩; omega
  have hL1_eq : L1 = 2 * k + 1 + d1 := by omega
  have hL2_eq : L2 = 2 * k + 1 + d2 := by omega
  have hL1_eq2 : L1 = 2 * (k + (d1 - 2) / 2) + 1 + 2 := by omega
  have hL2_eq2 : L2 = 2 * (k + (d2 - 2) / 2) + 1 + 2 := by omega
  have hL1_pred_eq : 2 * (k + (d1 - 2) / 2) + 1 = L1 - 2 := by omega
  have hL2_pred_eq : 2 * (k + (d2 - 2) / 2) + 1 = L2 - 2 := by omega
  let C1 : Finset (Fin m) := Finset.univ.image f1
  let C2 : Finset (Fin m) := Finset.univ.image f2
  let S : Finset (Fin m) := Finset.univ.filter (fun v => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
  have hdisj12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1; obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hv2; exact hd i j hji.symm
  have hdisj1S : Disjoint C1 S := by
    rw [Finset.disjoint_left]; intro v hv1 hvS; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1; exact (Finset.mem_filter.mp hvS).2.1 ⟨i, rfl⟩
  have hdisj2S : Disjoint C2 S := by
    rw [Finset.disjoint_left]; intro v hv2 hvS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv2; exact (Finset.mem_filter.mp hvS).2.2 ⟨j, rfl⟩
  have hcov : C1 ∪ C2 ∪ S = Finset.univ := by
    ext v; simp only [C1, C2, S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, iff_true]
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
  set eC1 := (G.induce (C1 : Set (Fin m))).edgeFinset.card
  set eC2 := (G.induce (C2 : Set (Fin m))).edgeFinset.card
  set eS := (G.induce (S : Set (Fin m))).edgeFinset.card
  set cr12 := OddEdgeSplit.crossEdges G C1 C2
  set cr1 := OddEdgeSplit.crossEdges G S C1
  set cr2 := OddEdgeSplit.crossEdges G S C2
  suffices hgoal : 6 * (eC1 + eC2 + eS + cr12 + cr1 + cr2) < 16 * k * k + 2 * k + 6 * k * (L1 + L2 + V) by
    clear hsubA hp2_68 hcr_eq hcr_g2 hcr_g4 hcr_g6 hcr_4c hd1e hd2e hL1_eq2 hL2_eq2 hL1_pred_eq hL2_pred_eq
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
  have hSU1 : ∀ v ∈ S, v ∈ U1 := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hno_U1 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) :=
    fun L' ho hlo hlt hc => hm2 L' hlo hlt ho hc
  have hno_pred2 : ¬ (cycleGraph (L2 - 2) ⊑ G.induce U1) :=
    hno_U1 (L2 - 2) (by rcases ho2 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩) (by omega) (by omega)
  have hdisj_S1 : ∀ v ∈ S, ∀ i : Fin L1, f1 i ≠ v := fun v hv i h => (Finset.mem_filter.mp hv).2.1 ⟨i, h⟩
  have hdisj_S2 : ∀ v ∈ S, ∀ j : Fin L2, f2 j ≠ v := fun v hv j h => (Finset.mem_filter.mp hv).2.2 ⟨j, h⟩
  have hsingle1 : ∀ v ∈ S, 2 * ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ L1 - 1 :=
    fun v hv => (OddCycleLibC1.external_deg_bound (by omega) hd1e hd1_lo hL1_eq f1 (fun _ => Set.mem_univ _) hf1 hno_univ v (Set.mem_univ _) (hdisj_S1 v hv)).1
  have hsingle2 : ∀ v ∈ S, 2 * ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ L2 - 1 :=
    fun v hv => (OddCycleLibC1.external_deg_bound (by omega) hd2e (by omega) hL2_eq f2 hf2_mem hf2 hno_U1 v (hSU1 v hv) (hdisj_S2 v hv)).1
  have hcr12_eq : cr12 = (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card := by
    change OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) = _
    rw [OddEdgeSplit.crossEdges_image_eq_sum G (Finset.univ.image f1) f2, Finset.sum_image (fun _ _ _ _ h => f1.injective h)]
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl (fun i _ => Finset.card_filter _ _)
  have hc12_le : cr12 ≤ c12Val L1 L2 d1 d2 := by
    clear hsubA hp2_68; unfold c12Val; rw [hcr12_eq]
    have h4 : (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ (L1 * L2) / 4 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by rw [mul_comm]; exact hcr_4c)
    split_ifs with g0 g2 g4 g6
    · exact le_min h4 (hcr_eq (by omega))
    · exact le_min h4 (hcr_g2 (by omega))
    · exact le_min h4 (hcr_g4 (by omega))
    · exact le_min h4 (hcr_g6 (by omega))
    · exact h4
  have heC1_ex : eC1 ≤ eOVal k L1 := by
    clear hsubA hp2_68
    have h1 := @OddCycleLibD1.thm_d1_chord_exact_n _ G _ Set.univ (2 * k + 1) L1 hne1 ⟨k, rfl⟩ (by omega) ho1 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_univ
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f1
    have hM : (2 * k + 1 - 5) / 2 = k - 2 := by omega
    rw [hM] at h1; change 2 * eC1 = _ at h2; unfold eOVal; dsimp only; omega
  have heC2_ex : eC2 ≤ eOVal k L2 := by
    clear hsubA hp2_68
    have h1 := @OddCycleLibD1.thm_d1_chord_exact_n _ G _ U1 (2 * k + 1) L2 hne2 ⟨k, rfl⟩ (by omega) ho2 (by omega) f2 hf2_mem hf2 hno_U1
    have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f2
    have hM : (2 * k + 1 - 5) / 2 = k - 2 := by omega
    rw [hM] at h1; change 2 * eC2 = _ at h2; unfold eOVal; dsimp only; omega
  -- Combined P2 threshold TVal on C1 and C2 for any u-w-v in S!
  have hp2_T1 : ∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u w → G.Adj w v →
      min ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card
          ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ TVal L1 d1 := by
    clear hsubA; intro u hu w hw v hv huv huw hwv
    have ht2 : 3 * min ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card
        ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ L1 + 4 :=
      OddCycleLibC1.thm_p2_pair_bound_4 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_pred1
        u w v (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) huv (G.ne_of_adj huw) (G.ne_of_adj hwv)
        (hdisj_S1 u hu) (hdisj_S1 w hw) (hdisj_S1 v hv) huw hwv
    have h68 := hp2_68 u hu w hw v hv huv huw hwv
    unfold TVal; dsimp only
    have hmc := min_choice ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card
      ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card
    have ht4 : 4 ≤ d1 → 3 * min ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card
        ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ L1 := by
      intro hd4
      have hno4 : ¬ (cycleGraph (L1 - 4) ⊑ G.induce (Set.univ : Set (Fin m))) :=
        hno_univ (L1 - 4) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩) (by omega) (by omega)
      have hs := OddCycleLibC1.thm_p2_d4_bound (by omega) ho1 f1 (fun _ => Set.mem_univ _) hf1 hno_pred1 hno4
        u w v (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) huv (G.ne_of_adj huw) (G.ne_of_adj hwv)
        (hdisj_S1 u hu) (hdisj_S1 w hw) (hdisj_S1 v hv) huw hwv
      omega
    have ht6 : 6 ≤ d1 → 7 * min ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card
        ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ 2 * L1 := by
      intro hd6; have := h68.1 (by omega); omega
    have ht8 : 8 ≤ d1 → 4 * min ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card
        ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ L1 := by
      intro hd8; have := h68.2.1 (by omega); omega
    split_ifs <;> omega
  have hp2_T2 : ∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u w → G.Adj w v →
      min ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card
          ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ TVal L2 d2 := by
    clear hsubA; intro u hu w hw v hv huv huw hwv
    have ht2 : 3 * min ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card
        ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ L2 + 4 :=
      OddCycleLibC1.thm_p2_pair_bound_4 (by omega) f2 hf2_mem hf2 hno_pred2
        u w v (hSU1 u hu) (hSU1 w hw) (hSU1 v hv) huv (G.ne_of_adj huw) (G.ne_of_adj hwv)
        (hdisj_S2 u hu) (hdisj_S2 w hw) (hdisj_S2 v hv) huw hwv
    have h68 := hp2_68 u hu w hw v hv huv huw hwv
    unfold TVal; dsimp only
    have hmc := min_choice ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card
      ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card
    have ht4 : 4 ≤ d2 → 3 * min ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card
        ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ L2 := by
      intro hd4
      have hno4 : ¬ (cycleGraph (L2 - 4) ⊑ G.induce U1) :=
        hno_U1 (L2 - 4) (by rcases ho2 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩) (by omega) (by omega)
      have hs := OddCycleLibC1.thm_p2_d4_bound (by omega) ho2 f2 hf2_mem hf2 hno_pred2 hno4
        u w v (hSU1 u hu) (hSU1 w hw) (hSU1 v hv) huv (G.ne_of_adj huw) (G.ne_of_adj hwv)
        (hdisj_S2 u hu) (hdisj_S2 w hw) (hdisj_S2 v hv) huw hwv
      omega
    have ht6 : 6 ≤ d2 → 7 * min ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card
        ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ 2 * L2 := by
      intro hd6; have := h68.2.2.1 (by omega); omega
    have ht8 : 8 ≤ d2 → 4 * min ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card
        ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ L2 := by
      intro hd8; have := h68.2.2.2 (by omega); omega
    split_ifs <;> omega
  rcases hsubA with ⟨hV_le, heS_le⟩ | ⟨hV_ge, t, ht3, ht2k, hfaS, hsubU, hH0⟩
  · -- V <= 2*k: crude C1 bound closes immediately!
    have heO_le6 : ∀ L : ℕ, 13 ≤ L → 6 * eOVal k L ≤ (2 * k + 4) * L + 6 := by
      intro L hL; unfold eOVal; dsimp only
      have hq := Nat.div_add_mod (k - 2) 3
      have hhalf : 2 * ((L - 1) / 2) ≤ L - 1 := by omega
      have hk2 : k - 2 + 2 = k := by omega
      have hL1 : L - 1 + 1 = L := by omega
      have hmod : (k - 2) % 3 = 0 ∨ (k - 2) % 3 = 1 ∨ (k - 2) % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;> rw [hm] at hq ⊢ <;> nlinarith only [hq, hhalf, hL, hk2, hL1]
    have heC1 : 6 * eC1 ≤ (2 * k + 4) * L1 + 6 := le_trans (Nat.mul_le_mul_left 6 heC1_ex) (heO_le6 L1 (by omega))
    have heC2 : 6 * eC2 ≤ (2 * k + 4) * L2 + 6 := le_trans (Nat.mul_le_mul_left 6 heC2_ex) (heO_le6 L2 (by omega))
    have hcr1_c1 : 8 * cr1 ≤ V * (3 * L1 + 14) + L1 := by
      rw [show cr1 = ∑ v ∈ S, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card from OddEdgeSplit.crossEdges_image_eq_sum G S f1]
      exact OddEdgeSplit.cross_sum_of_c1_pair_14 S _ L1 hsingle1 (fun u hu v hv huv =>
        OddCycleLibC1.thm_c1_pair_bound_14 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_pred1 u v (Set.mem_univ _) (Set.mem_univ _) huv (hdisj_S1 u hu) (hdisj_S1 v hv))
    have hcr2_c1 : 8 * cr2 ≤ V * (3 * L2 + 14) + L2 := by
      rw [show cr2 = ∑ v ∈ S, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card from OddEdgeSplit.crossEdges_image_eq_sum G S f2]
      exact OddEdgeSplit.cross_sum_of_c1_pair_14 S _ L2 hsingle2 (fun u hu v hv huv =>
        OddCycleLibC1.thm_c1_pair_bound_14 (by omega) f2 hf2_mem hf2 hno_pred2 u v (hSU1 u hu) (hSU1 v hv) huv (hdisj_S2 u hu) (hdisj_S2 v hv))
    have hpoly := poly_2B_smallV k d1 d2 V hk_lo hk_hi hd1_lo hd12 hd2_hi hd1e hd2e hV_le
    dsimp only at hpoly
    rw [← hL1_eq, ← hL2_eq] at hpoly
    omega
  · -- 2*k <= V <= Vmax: consult checkSubATuple (0 fails via decide!)
    set Vmax := 8 * k + 1 - L1 - L2
    have hV_le_max : V ≤ Vmax := by omega
    have hchk := checkSubATuple_of_all hk_lo hk_hi hd1_lo hd12 hd2_hi hd1e hd2e ht3 ht2k
    unfold checkSubATuple at hchk
    have hL1d : 2 * k + 1 + d1 = L1 := hL1_eq.symm
    have hL2d : 2 * k + 1 + d2 = L2 := hL2_eq.symm
    simp only [hL1d, hL2d, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have close_from_W : ∀ (W : Finset (Fin m)) (useH : ℕ),
        W ⊆ S → W.card = (if useH == 1 then V - t else V) →
        cr1 + cr2 ≤ (if useH == 1 then willCrPair k d1 t + willCrPair k d2 t else 0) +
          OddEdgeSplit.crossEdges G W C1 + OddEdgeSplit.crossEdges G W C2 →
        checkEndpoint k d1 d2 t useH (2 * k) = true → checkEndpoint k d1 d2 t useH Vmax = true →
        6 * (eC1 + eC2 + eS + cr12 + cr1 + cr2) < 16 * k * k + 2 * k + 6 * k * (L1 + L2 + V) := by
      intro W useH hWS hWc hcr_split he0 he1
      obtain ⟨H1, hH1W, hH1e, hH1cr⟩ := crW_bound_8 S W hWS (fun _ _ => Set.mem_univ _) hk_lo hd1_lo (by omega) hd1e hL1_eq
        f1 (fun _ => Set.mem_univ _) hf1 hdisj_S1 hno_univ hno_pred1 (fun u hu w hw v hv => hp2_T1 u (hWS hu) w hw v (hWS hv))
      obtain ⟨H2, hH2W, hH2e, hH2cr⟩ := crW_bound_8 S W hWS hSU1 hk_lo (by omega) hd2_hi hd2e hL2_eq
        f2 hf2_mem hf2 hdisj_S2 hno_U1 hno_pred2 (fun u hu w hw v hv => hp2_T2 u (hWS hu) w hw v (hWS hv))
      have hexH : ∃ H : Finset (Fin m), H ⊆ W ∧ H1.card ≤ H.card ∧ H2.card ≤ H.card ∧
          2 * eS ≤ 2 * faVal k t (V - H.card) + 2 * (V - H.card) + H.card := by
        by_cases h12 : H1.card ≤ H2.card
        · refine ⟨H2, hH2W, h12, le_refl _, hsubU H2 (Finset.Subset.trans hH2W hWS) hH2e⟩
        · refine ⟨H1, hH1W, le_refl _, by omega, hsubU H1 (Finset.Subset.trans hH1W hWS) hH1e⟩
      obtain ⟨H, hHW, hH1le, hH2le, h2eS_H⟩ := hexH
      set h := H.card
      have hhW : h ≤ W.card := Finset.card_le_card hHW
      have hhV : h ≤ V := le_trans hhW (Finset.card_le_card hWS)
      have hcrW_tot : 8 * (OddEdgeSplit.crossEdges G W C1 + OddEdgeSplit.crossEdges G W C2) ≤
          (crW_cW8 L1 d1 + crW_cW8 L2 d2) * W.card + (crW_ch8 L1 d1 + crW_ch8 L2 d2) * h + (crW_c08 L1 d1 + crW_c08 L2 d2) := by
        have h1 : crW_ch8 L1 d1 * H1.card ≤ crW_ch8 L1 d1 * h := Nat.mul_le_mul_left _ hH1le
        have h2 : crW_ch8 L2 d2 * H2.card ≤ crW_ch8 L2 d2 * h := Nat.mul_le_mul_left _ hH2le
        change 8 * OddEdgeSplit.crossEdges G W C1 ≤ _ at hH1cr
        change 8 * OddEdgeSplit.crossEdges G W C2 ≤ _ at hH2cr
        have hadd : (crW_cW8 L1 d1 + crW_cW8 L2 d2) * W.card = crW_cW8 L1 d1 * W.card + crW_cW8 L2 d2 * W.card := Nat.add_mul _ _ _
        have haddh : (crW_ch8 L1 d1 + crW_ch8 L2 d2) * h = crW_ch8 L1 d1 * h + crW_ch8 L2 d2 * h := Nat.add_mul _ _ _
        omega
      unfold checkEndpoint at he0 he1
      simp only [hL1d, hL2d, decide_eq_true_eq] at he0 he1
      obtain ⟨hu1_0, hu2_0, hu3a_0, hu3_0, hu4_0⟩ := he0
      obtain ⟨hu1_1, hu2_1, hu3a_1, hu3_1, hu4_1⟩ := he1
      set cH := if useH == 1 then willCrPair k d1 t + willCrPair k d2 t else 0
      set base24 : ℤ := 24 * ((eOVal k L1 + eOVal k L2 + c12Val L1 L2 d1 d2 + cH : ℕ) : ℤ)
      set cW24 : ℤ := 3 * ((crW_cW8 L1 d1 + crW_cW8 L2 d2 : ℕ) : ℤ)
      set ch24 : ℤ := 3 * ((crW_ch8 L1 d1 + crW_ch8 L2 d2 : ℕ) : ℤ)
      set c024 : ℤ := 3 * ((crW_c08 L1 d1 + crW_c08 L2 d2 : ℕ) : ℤ)
      have hfaV_lin : ∀ v : ℕ, 2 * k ≤ v → (faVal k t v : ℤ) = (faVal k t (2 * k) : ℤ) + (k : ℤ) * ((v : ℤ) - 2 * (k : ℤ)) := by
        intro v hv
        have hsub := faVal_sub_ge_2k k t v (v - 2 * k) ht2k (by omega) (by omega)
        rw [show v - (v - 2 * k) = 2 * k by omega] at hsub
        zify [hv] at hsub; linarith only [hsub]
      set tsh : ℤ := if useH == 1 then (t : ℤ) else 0
      have hW_lin : ∀ v : ℕ, 2 * k ≤ v → ((if useH == 1 then v - t else v : ℕ) : ℤ) = (v : ℤ) - tsh := by
        intro v hv; dsimp only [tsh]; by_cases hu : (useH == 1) = true
        · simp only [hu, ↓reduceIte]; rw [Nat.cast_sub (by omega)]
        · simp only [hu, Bool.false_eq_true, ↓reduceIte, sub_zero]
      have hW_V : (W.card : ℤ) = (V : ℤ) - tsh := by rw [hWc]; exact hW_lin V hV_ge
      suffices h24 : 24 * (eC1 + eC2 + eS + cr12 + cr1 + cr2 : ℤ) <
          4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)) by
        have : 4 * (6 * ((eC1 + eC2 + eS + cr12 + cr1 + cr2 : ℕ) : ℤ)) <
            4 * ((16 * k * k + 2 * k + 6 * k * (L1 + L2 + V) : ℕ) : ℤ) := by push_cast at h24 ⊢; linarith only [h24]
        exact_mod_cast (lt_of_mul_lt_mul_left this (by omega : (0 : ℤ) ≤ 4))
      have hbase_le : 24 * (eC1 + eC2 + cr12 + cr1 + cr2 : ℤ) ≤ base24 + cW24 * (W.card : ℤ) + ch24 * (h : ℤ) + c024 := by
        zify at heC1_ex heC2_ex hc12_le hcr_split hcrW_tot
        dsimp only [base24, cW24, ch24, c024]; push_cast; linarith only [heC1_ex, heC2_ex, hc12_le, hcr_split, hcrW_tot]
      have hch_nn : 0 ≤ ch24 := by dsimp only [ch24]; positivity
      by_cases hh4 : h ≤ 4
      · have hfaS' : (eS : ℤ) ≤ (faVal k t V : ℤ) := by exact_mod_cast hfaS
        have hch4 : ch24 * (h : ℤ) ≤ 4 * ch24 := by
          have h4z : (h : ℤ) ≤ 4 := by exact_mod_cast hh4
          calc ch24 * (h : ℤ) ≤ ch24 * 4 := mul_le_mul_of_nonneg_left h4z hch_nn
            _ = 4 * ch24 := mul_comm _ _
        have hu1_V : base24 + 24 * (faVal k t V : ℤ) + cW24 * (W.card : ℤ) + 4 * ch24 + c024 <
            4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)) := by
          let A1 : ℤ := 24 * (k : ℤ) + cW24 - 24 * (k : ℤ)
          let B1 : ℤ := base24 + 24 * (faVal k t (2 * k) : ℤ) - 48 * (k : ℤ) * (k : ℤ) - cW24 * tsh + 4 * ch24 + c024 -
            4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ))
          have h0' : A1 * ((2 * k : ℕ) : ℤ) + B1 < 0 := by
            rw [hW_lin (2 * k) (le_refl _)] at hu1_0; dsimp only [A1, B1]; push_cast at hu1_0 ⊢; linarith only [hu1_0]
          have h1' : A1 * (Vmax : ℤ) + B1 < 0 := by
            rw [hfaV_lin Vmax (by omega), hW_lin Vmax (by omega)] at hu1_1; dsimp only [A1, B1]; push_cast at hu1_1 ⊢; linarith only [hu1_1]
          have hV' := linear_lt_of_endpoints (x0 := ((2 * k : ℕ) : ℤ)) (x1 := (Vmax : ℤ)) (x := (V : ℤ))
            (by exact_mod_cast hV_ge) (by exact_mod_cast hV_le_max) h0' h1'
          rw [hfaV_lin V hV_ge, hW_V]; dsimp only [A1, B1] at hV'; push_cast at hV' ⊢; linarith only [hV']
        linarith only [hbase_le, hfaS', hch4, hu1_V]
      · by_cases hh2k : 2 * k ≤ V - h
        · have hsub := faVal_sub_ge_2k k t V h ht2k hh2k hhV
          have heS_u2 : 24 * (eS : ℤ) ≤ 24 * (faVal k t V : ℤ) + 24 * (V : ℤ) - 12 * (2 * (k : ℤ) + 1) * (h : ℤ) := by
            zify [hhV] at h2eS_H hsub; linarith only [h2eS_H, hsub]
          have hu2_V : base24 + 24 * (faVal k t V : ℤ) + 24 * (V : ℤ) + cW24 * (W.card : ℤ) + c024 +
              5 * (ch24 - 12 * (2 * (k : ℤ) + 1)) <
              4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)) := by
            let A2 : ℤ := 24 * (k : ℤ) + 24 + cW24 - 24 * (k : ℤ)
            let B2 : ℤ := base24 + 24 * (faVal k t (2 * k) : ℤ) - 48 * (k : ℤ) * (k : ℤ) - cW24 * tsh + c024 +
              5 * (ch24 - 12 * (2 * (k : ℤ) + 1)) - 4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ))
            have h0' : A2 * ((2 * k : ℕ) : ℤ) + B2 < 0 := by
              rw [hW_lin (2 * k) (le_refl _)] at hu2_0; dsimp only [A2, B2]; push_cast at hu2_0 ⊢; linarith only [hu2_0]
            have h1' : A2 * (Vmax : ℤ) + B2 < 0 := by
              rw [hfaV_lin Vmax (by omega), hW_lin Vmax (by omega)] at hu2_1; dsimp only [A2, B2]; push_cast at hu2_1 ⊢; linarith only [hu2_1]
            have hV' := linear_lt_of_endpoints (x0 := ((2 * k : ℕ) : ℤ)) (x1 := (Vmax : ℤ)) (x := (V : ℤ))
              (by exact_mod_cast hV_ge) (by exact_mod_cast hV_le_max) h0' h1'
            rw [hfaV_lin V hV_ge, hW_V]; dsimp only [A2, B2] at hV'; push_cast at hV' ⊢; linarith only [hV']
          have hu3a_V : base24 + 24 * (faVal k t (2 * k) : ℤ) + 24 * (V : ℤ) - 12 * ((V : ℤ) - 2 * (k : ℤ)) +
              cW24 * (W.card : ℤ) + c024 + ((V : ℤ) - 2 * (k : ℤ)) * ch24 <
              4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)) := by
            let A3a : ℤ := 12 + cW24 + ch24 - 24 * (k : ℤ)
            let B3a : ℤ := base24 + 24 * (faVal k t (2 * k) : ℤ) + 24 * (k : ℤ) - cW24 * tsh + c024 - 2 * (k : ℤ) * ch24 -
              4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ))
            have h0' : A3a * ((2 * k : ℕ) : ℤ) + B3a < 0 := by
              rw [hW_lin (2 * k) (le_refl _)] at hu3a_0; dsimp only [A3a, B3a]; push_cast at hu3a_0 ⊢; linarith only [hu3a_0]
            have h1' : A3a * (Vmax : ℤ) + B3a < 0 := by
              rw [hW_lin Vmax (by omega)] at hu3a_1; dsimp only [A3a, B3a]; push_cast at hu3a_1 ⊢; linarith only [hu3a_1]
            have hV' := linear_lt_of_endpoints (x0 := ((2 * k : ℕ) : ℤ)) (x1 := (Vmax : ℤ)) (x := (V : ℤ))
              (by exact_mod_cast hV_ge) (by exact_mod_cast hV_le_max) h0' h1'
            rw [hW_V]; dsimp only [A3a, B3a] at hV'; push_cast at hV' ⊢; linarith only [hV']
          -- Linear in h on [5, V - 2*k]!
          have hlin_h := linear_lt_of_endpoints
            (A := ch24 - 12 * (2 * (k : ℤ) + 1))
            (B := base24 + 24 * (faVal k t V : ℤ) + 24 * (V : ℤ) + cW24 * (W.card : ℤ) + c024 -
              4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)))
            (x0 := 5) (x1 := (V : ℤ) - 2 * (k : ℤ)) (x := (h : ℤ))
            (by exact_mod_cast (show 5 ≤ h by omega)) (by zify [hhV] at hh2k; linarith only [hh2k])
            (by linarith only [hu2_V])
            (by rw [hfaV_lin V hV_ge]; linarith only [hu3a_V])
          linarith only [hbase_le, heS_u2, hlin_h]
        · by_cases hhk : k ≤ V - h
          · have hdown := faVal_down_from_2k k t (V - h) ht3 ht2k hhk (by omega)
            have heS_u3 : 24 * (eS : ℤ) ≤ 24 * (faVal k t (2 * k) : ℤ) - 12 * (k : ℤ) * (2 * (k : ℤ) - (V : ℤ)) +
                24 * (V : ℤ) - 12 * ((k : ℤ) + 1) * (h : ℤ) := by
              zify [hhV, show V - h ≤ 2 * k by omega] at h2eS_H hdown ⊢; linarith only [h2eS_H, hdown]
            have hu3_V : base24 + 24 * (faVal k t (2 * k) : ℤ) - 12 * (k : ℤ) * (2 * (k : ℤ) - (V : ℤ)) + 24 * (V : ℤ) +
                cW24 * (W.card : ℤ) + c024 + ((V : ℤ) - 2 * (k : ℤ) + 1) * (ch24 - 12 * ((k : ℤ) + 1)) <
                4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)) := by
              let A3 : ℤ := 12 * (k : ℤ) + 24 + cW24 + (ch24 - 12 * ((k : ℤ) + 1)) - 24 * (k : ℤ)
              let B3 : ℤ := base24 + 24 * (faVal k t (2 * k) : ℤ) - 24 * (k : ℤ) * (k : ℤ) - cW24 * tsh + c024 +
                (1 - 2 * (k : ℤ)) * (ch24 - 12 * ((k : ℤ) + 1)) -
                4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ))
              have h0' : A3 * ((2 * k : ℕ) : ℤ) + B3 < 0 := by
                rw [hW_lin (2 * k) (le_refl _)] at hu3_0; dsimp only [A3, B3]; push_cast at hu3_0 ⊢; linarith only [hu3_0]
              have h1' : A3 * (Vmax : ℤ) + B3 < 0 := by
                rw [hW_lin Vmax (by omega)] at hu3_1; dsimp only [A3, B3]; push_cast at hu3_1 ⊢; linarith only [hu3_1]
              have hV' := linear_lt_of_endpoints (x0 := ((2 * k : ℕ) : ℤ)) (x1 := (Vmax : ℤ)) (x := (V : ℤ))
                (by exact_mod_cast hV_ge) (by exact_mod_cast hV_le_max) h0' h1'
              rw [hW_V]; dsimp only [A3, B3] at hV'; push_cast at hV' ⊢; linarith only [hV']
            have hch_neg : ch24 - 12 * ((k : ℤ) + 1) ≤ 0 := by
              have hb1 := crW_ch8_le L1 d1 (by omega) hd1_lo (by omega)
              have hb2 := crW_ch8_le L2 d2 (by omega) (by omega) hd2_hi
              have hsum_nat : 3 * (crW_ch8 L1 d1 + crW_ch8 L2 d2) ≤ 12 * (k + 1) := by omega
              dsimp only [ch24]; exact_mod_cast (by omega : (3 * ((crW_ch8 L1 d1 + crW_ch8 L2 d2 : ℕ) : ℤ)) - 12 * ((k : ℤ) + 1) ≤ 0)
            have hmul3 : (h : ℤ) * (ch24 - 12 * ((k : ℤ) + 1)) ≤ ((V : ℤ) - 2 * (k : ℤ) + 1) * (ch24 - 12 * ((k : ℤ) + 1)) :=
              mul_le_mul_of_nonpos_right (by zify [hhV] at hh2k ⊢; omega) hch_neg
            linarith only [hbase_le, heS_u3, hmul3, hu3_V]
          · have hfa_k1 : faVal k t (V - h) ≤ faVal k t (k - 1) := faVal_mono k t ht3 ht2k (by omega)
            have heS_u4 : 24 * (eS : ℤ) ≤ 24 * (faVal k t (k - 1) : ℤ) + 12 * ((V : ℤ) + (k : ℤ) - 1) := by
              zify [hhV] at h2eS_H hfa_k1; have : (V : ℤ) - (h : ℤ) ≤ (k : ℤ) - 1 := by zify [hhV] at hhk ⊢; omega
              linarith only [h2eS_H, hfa_k1, this]
            have hch_W : ch24 * (h : ℤ) ≤ (W.card : ℤ) * ch24 := by
              have hWz : (h : ℤ) ≤ (W.card : ℤ) := by exact_mod_cast hhW
              calc ch24 * (h : ℤ) ≤ ch24 * (W.card : ℤ) := mul_le_mul_of_nonneg_left hWz hch_nn
                _ = (W.card : ℤ) * ch24 := mul_comm _ _
            have hu4_V : base24 + 24 * (faVal k t (k - 1) : ℤ) + 12 * ((V : ℤ) + (k : ℤ) - 1) +
                cW24 * (W.card : ℤ) + (W.card : ℤ) * ch24 + c024 <
                4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 + V : ℕ) : ℤ)) := by
              let A4 : ℤ := 12 + cW24 + ch24 - 24 * (k : ℤ)
              let B4 : ℤ := base24 + 24 * (faVal k t (k - 1) : ℤ) + 12 * ((k : ℤ) - 1) - (cW24 + ch24) * tsh + c024 -
                4 * (16 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) + 6 * (k : ℤ) * ((L1 + L2 : ℕ) : ℤ))
              have h0' : A4 * ((2 * k : ℕ) : ℤ) + B4 < 0 := by
                rw [hW_lin (2 * k) (le_refl _)] at hu4_0; dsimp only [A4, B4]; push_cast at hu4_0 ⊢; linarith only [hu4_0]
              have h1' : A4 * (Vmax : ℤ) + B4 < 0 := by
                rw [hW_lin Vmax (by omega)] at hu4_1; dsimp only [A4, B4]; push_cast at hu4_1 ⊢; linarith only [hu4_1]
              have hV' := linear_lt_of_endpoints (x0 := ((2 * k : ℕ) : ℤ)) (x1 := (Vmax : ℤ)) (x := (V : ℤ))
                (by exact_mod_cast hV_ge) (by exact_mod_cast hV_le_max) h0' h1'
              rw [hW_V]; dsimp only [A4, B4] at hV'; push_cast at hV' ⊢; linarith only [hV']
            linarith only [hbase_le, heS_u4, hch_W, hu4_V]
    rcases hchk with ⟨he0, he1⟩ | ⟨⟨ht4, he0⟩, he1⟩
    · exact close_from_W S 0 (Finset.Subset.refl S) (by change S.card = V; rfl) (by change cr1 + cr2 ≤ 0 + cr1 + cr2; omega) he0 he1
    · obtain ⟨H0, hH0S, hH0c, hH0d⟩ := hH0 ht4
      let W := S \ H0
      have hWS : W ⊆ S := Finset.sdiff_subset
      have hWc : W.card = V - t := by rw [Finset.card_sdiff_of_subset hH0S, hH0c]
      have hdisjHW : Disjoint H0 W := Finset.disjoint_sdiff
      have hunionHW : H0 ∪ W = S := Finset.union_sdiff_of_subset hH0S
      have hcr1_sp : cr1 = OddEdgeSplit.crossEdges G H0 C1 + OddEdgeSplit.crossEdges G W C1 := by
        change OddEdgeSplit.crossEdges G S C1 = _; rw [← hunionHW]; exact Finset.sum_union hdisjHW
      have hcr2_sp : cr2 = OddEdgeSplit.crossEdges G H0 C2 + OddEdgeSplit.crossEdges G W C2 := by
        change OddEdgeSplit.crossEdges G S C2 = _; rw [← hunionHW]; exact Finset.sum_union hdisjHW
      have hcap1 : ∀ u ∈ H0, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card ≤ a0Val L1 d1 := by
        intro u hu; unfold a0Val
        have h12 := OddCycleLibC1.external_deg_bound (by omega) hd1e hd1_lo hL1_eq f1 (fun _ => Set.mem_univ _) hf1 hno_univ u (Set.mem_univ _) (hdisj_S1 u (hH0S hu))
        exact le_min (by omega) (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact h12.2))
      have hcap2 : ∀ u ∈ H0, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card ≤ a0Val L2 d2 := by
        intro u hu; unfold a0Val
        have h12 := OddCycleLibC1.external_deg_bound (by omega) hd2e (by omega) hL2_eq f2 hf2_mem hf2 hno_U1 u (hSU1 u (hH0S hu)) (hdisj_S2 u (hH0S hu))
        exact le_min (by omega) (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact h12.2))
      have hcrH1 : OddEdgeSplit.crossEdges G H0 C1 ≤ willCrPair k d1 t := by
        clear hfaS hsubU hH0 close_from_W he0 he1 hp2_68 hp2_T1 hp2_T2
        rw [OddEdgeSplit.crossEdges_image_eq_sum G H0 f1]
        unfold willCrPair; dsimp only; refine le_min ?_ ?_
        · let f1c := fin_emb_cast hL1_eq f1
          have hsum_eq : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card =
              ∑ u ∈ H0, ((Finset.univ : Finset (Fin (2 * k + 1 + d1))).filter (fun i => G.Adj u (f1c i))).card :=
            Finset.sum_congr rfl (fun u _ => Finset.card_bij (fun i _ => ⟨i.val, hL1_eq ▸ i.isLt⟩)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * k + 1 + d1) → ℕ) h))
              (fun j hj => ⟨⟨j.val, hL1_eq.symm ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩))
          rw [hsum_eq, ← hH0c]
          refine apply_will_cr_one (by omega) hd1_lo (by omega) hd1e (by omega)
            (fun L' ho hlo hlt => hm1 L' hlo (by omega) ho) f1c.injective
            (fun i => by
              have h1 : f1c (i + 1) = f1 (⟨i.val, hL1_eq.symm ▸ i.isLt⟩ + 1) :=
                congrArg f1 (by apply Fin.ext; simp [Fin.val_add, hL1_eq])
              rw [h1]; exact hf1 _)
            H0 (fun u hu i => (hdisj_S1 u (hH0S hu) ⟨i.val, hL1_eq.symm ▸ i.isLt⟩).symm)
            (by omega) (by omega) (by rw [hH0c]; exact hH0d) (a0Val (2 * k + 1 + d1) d1)
            (fun u hu => by
              have hceq : ((Finset.univ : Finset (Fin (2 * k + 1 + d1))).filter (fun i => G.Adj u (f1c i))).card =
                  ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card :=
                Finset.card_bij (fun i _ => ⟨i.val, hL1_eq.symm ▸ i.isLt⟩)
                  (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
                  (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L1 → ℕ) h))
                  (fun j hj => ⟨⟨j.val, hL1_eq ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
              rw [hceq, ← hL1_eq]; exact hcap1 u hu)
        · let f1c := fin_emb_cast hL1_eq2 f1
          have hsum_eq : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card =
              ∑ u ∈ H0, ((Finset.univ : Finset (Fin (2 * (k + (d1 - 2) / 2) + 1 + 2))).filter (fun i => G.Adj u (f1c i))).card :=
            Finset.sum_congr rfl (fun u _ => Finset.card_bij (fun i _ => ⟨i.val, hL1_eq2 ▸ i.isLt⟩)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * (k + (d1 - 2) / 2) + 1 + 2) → ℕ) h))
              (fun j hj => ⟨⟨j.val, hL1_eq2.symm ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩))
          rw [hsum_eq, ← hH0c]
          refine apply_will_cr_one (by omega) (le_refl 2) (by omega) rfl (by omega)
            (fun L' ho hlo hlt => hm1 L' (by omega) (by omega) ho) f1c.injective
            (fun i => by
              have h1 : f1c (i + 1) = f1 (⟨i.val, hL1_eq2.symm ▸ i.isLt⟩ + 1) :=
                congrArg f1 (by apply Fin.ext; simp [Fin.val_add, hL1_eq2])
              rw [h1]; exact hf1 _)
            H0 (fun u hu i => (hdisj_S1 u (hH0S hu) ⟨i.val, hL1_eq2.symm ▸ i.isLt⟩).symm)
            (by omega) (by omega) (by rw [hH0c]; exact hH0d) (a0Val (2 * k + 1 + d1) d1)
            (fun u hu => by
              have hceq : ((Finset.univ : Finset (Fin (2 * (k + (d1 - 2) / 2) + 1 + 2))).filter (fun i => G.Adj u (f1c i))).card =
                  ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj u (f1 i))).card :=
                Finset.card_bij (fun i _ => ⟨i.val, hL1_eq2.symm ▸ i.isLt⟩)
                  (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
                  (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L1 → ℕ) h))
                  (fun j hj => ⟨⟨j.val, hL1_eq2 ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
              rw [hceq, ← hL1_eq]; exact hcap1 u hu)
      have hcrH2 : OddEdgeSplit.crossEdges G H0 C2 ≤ willCrPair k d2 t := by
        clear hfaS hsubU hH0 close_from_W he0 he1 hcrH1 hp2_68 hp2_T1 hp2_T2
        rw [OddEdgeSplit.crossEdges_image_eq_sum G H0 f2]
        unfold willCrPair; dsimp only
        let liftH0 : {x : Fin m // x ∈ H0} → ↑U1 := fun x => ⟨x.1, hSU1 x.1 (hH0S x.2)⟩
        have hliftH0_inj : Function.Injective liftH0 := fun a b h => Subtype.ext (congrArg (Subtype.val : ↑U1 → Fin m) h)
        let H0u : Finset (↑U1) := H0.attach.image liftH0
        have hH0u_c : H0u.card = H0.card := by rw [Finset.card_image_of_injective _ hliftH0_inj, Finset.card_attach]
        have hH0u_d : ∀ u ∈ H0u, (H0u.card + 1) / 2 + 1 ≤ (H0u.filter ((G.induce U1).Adj u)).card := by
          intro u hu; obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu; rw [hH0u_c]
          have hfeq : (H0u.filter ((G.induce U1).Adj ⟨a, hSU1 a (hH0S ha)⟩)).card = (H0.filter (G.Adj a)).card := by
            refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
            · intro x hx; obtain ⟨hxH, hxA⟩ := Finset.mem_filter.mp hx; obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp hxH
              exact Finset.mem_filter.mpr ⟨hb, hxA⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro b hb; obtain ⟨hbH, hbA⟩ := Finset.mem_filter.mp hb
              exact ⟨⟨b, hSU1 b (hH0S hbH)⟩, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨b, hbH⟩, Finset.mem_attach _ _, rfl⟩, hbA⟩, rfl⟩
          rw [hfeq, hH0c]; exact hH0d a ha
        refine le_min ?_ ?_
        · let f2u : Fin (2 * k + 1 + d2) → ↑U1 := fun i => ⟨f2 ⟨i.val, hL2_eq.symm ▸ i.isLt⟩, hf2_mem _⟩
          have hf2u_inj : Function.Injective f2u := fun a b h =>
            Fin.ext (congrArg (Fin.val : Fin L2 → ℕ) (f2.injective (congrArg (Subtype.val : ↑U1 → Fin m) h)))
          have hsum_eq : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card =
              ∑ u ∈ H0u, ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun i => (G.induce U1).Adj u (f2u i))).card := by
            rw [Finset.sum_image (fun a _ b _ h => hliftH0_inj h), ← Finset.sum_attach H0]
            exact Finset.sum_congr rfl (fun u _ => Finset.card_bij (fun j _ => ⟨j.val, hL2_eq ▸ j.isLt⟩)
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * k + 1 + d2) → ℕ) h))
              (fun i hi => ⟨⟨i.val, hL2_eq.symm ▸ i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩))
          rw [hsum_eq, ← hH0c, ← hH0u_c]
          refine apply_will_cr_one (by omega) (by omega) hd2_hi hd2e (by omega)
            (fun L' ho hlo hlt => hno_U1 L' ho hlo (by omega)) hf2u_inj
            (fun i => by
              change G.Adj (f2 _) (f2 _)
              have h1 : (⟨(i + 1).val, hL2_eq.symm ▸ (i + 1).isLt⟩ : Fin L2) = ⟨i.val, hL2_eq.symm ▸ i.isLt⟩ + 1 := by
                apply Fin.ext; simp [Fin.val_add, hL2_eq]
              rw [h1]; exact hf2 _)
            H0u (fun u hu i heq => by
              obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
              exact hdisj_S2 a (hH0S ha) _ (congrArg (Subtype.val : ↑U1 → Fin m) heq).symm)
            (by omega) (by omega) hH0u_d (a0Val (2 * k + 1 + d2) d2)
            (fun u hu => by
              obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
              have hceq : ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun i => (G.induce U1).Adj ⟨a, hSU1 a (hH0S ha)⟩ (f2u i))).card =
                  ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj a (f2 j))).card :=
                Finset.card_bij (fun i _ => ⟨i.val, hL2_eq.symm ▸ i.isLt⟩)
                  (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
                  (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L2 → ℕ) h))
                  (fun j hj => ⟨⟨j.val, hL2_eq ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
              rw [hceq, ← hL2_eq]; exact hcap2 a ha)
        · let f2u : Fin (2 * (k + (d2 - 2) / 2) + 1 + 2) → ↑U1 := fun i => ⟨f2 ⟨i.val, hL2_eq2.symm ▸ i.isLt⟩, hf2_mem _⟩
          have hf2u_inj : Function.Injective f2u := fun a b h =>
            Fin.ext (congrArg (Fin.val : Fin L2 → ℕ) (f2.injective (congrArg (Subtype.val : ↑U1 → Fin m) h)))
          have hsum_eq : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj u (f2 j))).card =
              ∑ u ∈ H0u, ((Finset.univ : Finset (Fin (2 * (k + (d2 - 2) / 2) + 1 + 2))).filter (fun i => (G.induce U1).Adj u (f2u i))).card := by
            rw [Finset.sum_image (fun a _ b _ h => hliftH0_inj h), ← Finset.sum_attach H0]
            exact Finset.sum_congr rfl (fun u _ => Finset.card_bij (fun j _ => ⟨j.val, hL2_eq2 ▸ j.isLt⟩)
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * (k + (d2 - 2) / 2) + 1 + 2) → ℕ) h))
              (fun i hi => ⟨⟨i.val, hL2_eq2.symm ▸ i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩))
          rw [hsum_eq, ← hH0c, ← hH0u_c]
          refine apply_will_cr_one (by omega) (le_refl 2) (by omega) rfl (by omega)
            (fun L' ho hlo hlt => hno_U1 L' ho (by omega) (by omega)) hf2u_inj
            (fun i => by
              change G.Adj (f2 _) (f2 _)
              have h1 : (⟨(i + 1).val, hL2_eq2.symm ▸ (i + 1).isLt⟩ : Fin L2) = ⟨i.val, hL2_eq2.symm ▸ i.isLt⟩ + 1 := by
                apply Fin.ext; simp [Fin.val_add, hL2_eq2]
              rw [h1]; exact hf2 _)
            H0u (fun u hu i heq => by
              obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
              exact hdisj_S2 a (hH0S ha) _ (congrArg (Subtype.val : ↑U1 → Fin m) heq).symm)
            (by omega) (by omega) hH0u_d (a0Val (2 * k + 1 + d2) d2)
            (fun u hu => by
              obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hu
              have hceq : ((Finset.univ : Finset (Fin (2 * (k + (d2 - 2) / 2) + 1 + 2))).filter (fun i => (G.induce U1).Adj ⟨a, hSU1 a (hH0S ha)⟩ (f2u i))).card =
                  ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj a (f2 j))).card :=
                Finset.card_bij (fun i _ => ⟨i.val, hL2_eq2.symm ▸ i.isLt⟩)
                  (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
                  (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L2 → ℕ) h))
                  (fun j hj => ⟨⟨j.val, hL2_eq2 ▸ j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
              rw [hceq, ← hL2_eq]; exact hcap2 a ha)
      exact close_from_W W 1 hWS (by change W.card = V - t; exact hWc)
        (by change cr1 + cr2 ≤ (willCrPair k d1 t + willCrPair k d2 t) + OddEdgeSplit.crossEdges G W C1 + OddEdgeSplit.crossEdges G W C2; omega) he0 he1

end OddProof2BSubA41

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := OddProof2BSubA41.solve_2B_subA
