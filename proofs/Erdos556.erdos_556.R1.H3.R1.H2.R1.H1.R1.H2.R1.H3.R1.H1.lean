import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1


/-!
# Shared Classical Extremal Cycle Backbone — Part 1: Ore, Dirac, Ore-HC, Bondy

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
1. Cycle and path bridges (`cycleGraph_of_fin_adj`, `exists_fin_adj_of_cycleGraph`,
   `hasPath_of_fin_adj`, `exists_fin_of_hasPath`)
2. Ore theorem (1960): `d(u) + d(v) >= n` for non-adjacent `u != v` implies `cycleGraph n <= G`
3. Dirac theorem (1952): `2 * d(v) >= n` implies `cycleGraph n <= G`
4. Ore Hamilton-connected theorem (1963): `d(u) + d(v) >= n + 1` for non-adjacent `u != v`
   implies every `u != v` has a Hamiltonian path
5. Bondy pancyclicity theorem (1971): Hamiltonian `G` on `n >= 3` vertices with `4 * e(G) > n^2`
   contains `cycleGraph L` for all `3 <= L <= n`
-/

namespace GraphLib

open SimpleGraph Finset

/-! ### Section 1: Fin Arithmetic, Cycle and Path Bridges -/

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

/-! ### Section 2: Reversal Helpers -/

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

/-! ### Section 3: Ore Theorem (1960) and Dirac Theorem (1952) -/

/-- Core Ore closure step: if `G` has a Hamiltonian path from `g 0` to `g (n-1)` with
`d(g 0) + d(g (n-1)) >= n`, then `cycleGraph n ⊑ G`. -/
theorem cycleGraph_of_hamPath_ore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} [NeZero n] (hcard : Fintype.card V = n) (hn : 3 ≤ n)
    (g : Fin n → V) (hginj : Function.Injective g)
    (hpath : ∀ i : Fin (n - 1), G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩))
    (hore : n ≤ G.degree (g ⟨0, by omega⟩) + G.degree (g ⟨n - 1, by omega⟩)) :
    cycleGraph n ⊑ G := by
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hcard]⟩
  let e : Fin n ≃ V := Equiv.ofBijective g hbij
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj (g ⟨0, by omega⟩) (g ⟨i.val + 1, by omega⟩))
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun i => G.Adj (g ⟨n - 1, by omega⟩) (g ⟨i.val, by omega⟩))
  have hAcard : A.card = G.degree (g ⟨0, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun i _ => g ⟨i.val + 1, by omega⟩)
    · intro i hi
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h
      have h1 := Fin.mk.inj (hginj h)
      exact Fin.ext (by omega)
    · intro x hx
      have hadj : G.Adj (g ⟨0, by omega⟩) x := (SimpleGraph.mem_neighborFinset G _ _).mp hx
      let j := e.symm x
      have hj_lt := j.isLt
      have hj : g j = x := e.apply_symm_apply x
      have hj0 : 0 < j.val := by
        by_contra h0
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [← hj, hj_eq] at hadj
        exact G.ne_of_adj hadj rfl
      refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
        rw [hjeq, hj]; exact hadj
      · have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
        rw [hjeq, hj]
  have hBcard : B.card = G.degree (g ⟨n - 1, by omega⟩) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun i _ => g ⟨i.val, by omega⟩)
    · intro i hi
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj (hginj h))
    · intro x hx
      have hadj : G.Adj (g ⟨n - 1, by omega⟩) x := (SimpleGraph.mem_neighborFinset G _ _).mp hx
      let j := e.symm x
      have hj_lt := j.isLt
      have hj : g j = x := e.apply_symm_apply x
      have hjn : j.val < n - 1 := by
        by_contra hge
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [← hj, hj_eq] at hadj
        exact G.ne_of_adj hadj rfl
      refine ⟨⟨j.val, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hjeq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hjeq, hj]; exact hadj
      · have hjeq : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hjeq, hj]
  have hinter : (A ∩ B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hsum : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ B).card ≤ n - 1 := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ _
        _ = n - 1 := by simp
    omega
  obtain ⟨k, hk⟩ := hinter
  rw [Finset.mem_inter] at hk
  have hk_lt := k.isLt
  have hkA : G.Adj (g ⟨0, by omega⟩) (g ⟨k.val + 1, by omega⟩) := (Finset.mem_filter.mp hk.1).2
  have hkB : G.Adj (g ⟨n - 1, by omega⟩) (g ⟨k.val, by omega⟩) := (Finset.mem_filter.mp hk.2).2
  have hk1 : k.val + 1 ≤ n := by omega
  let f : Fin n → V := fun j => g (revSuffix n (k.val + 1) hk1 j)
  apply cycleGraph_of_fin_adj hn f (hginj.comp (revSuffix_injective n (k.val + 1) hk1))
  intro j
  have hj_lt := j.isLt
  have hmod := fin_val_add_one (by omega : 2 ≤ n) j
  dsimp only [f]
  by_cases hj1 : j.val < k.val
  · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨j.val, by omega⟩ := by
      unfold revSuffix; rw [dif_pos (by omega)]
    have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨j.val + 1, by omega⟩ := by
      unfold revSuffix
      have hj1v : (j + 1).val = j.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega)]
      exact Fin.ext hj1v
    rw [h1, h2]
    exact hpath ⟨j.val, by omega⟩
  · by_cases hj2 : j.val = k.val
    · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨k.val, by omega⟩ := by
        unfold revSuffix; rw [dif_pos (by omega)]; exact Fin.ext hj2
      have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨n - 1, by omega⟩ := by
        unfold revSuffix
        have hj1v : (j + 1).val = k.val + 1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_neg (by omega)]
        apply Fin.ext; dsimp; omega
      rw [h1, h2]
      exact hkB.symm
    · by_cases hj3 : j.val + 1 < n
      · have h1 : revSuffix n (k.val + 1) hk1 j = ⟨n - 1 + (k.val + 1) - j.val, by omega⟩ := by
          unfold revSuffix; rw [dif_neg (by omega)]
        have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨n - 1 + (k.val + 1) - (j.val + 1), by omega⟩ := by
          unfold revSuffix
          have hj1v : (j + 1).val = j.val + 1 := by rw [hmod, if_pos hj3]
          rw [dif_neg (by omega)]
          apply Fin.ext; dsimp; omega
        rw [h1, h2]
        have hidx : n - 1 + (k.val + 1) - (j.val + 1) < n - 1 := by omega
        have heq1 : (⟨n - 1 + (k.val + 1) - j.val, by omega⟩ : Fin n) =
            ⟨(n - 1 + (k.val + 1) - (j.val + 1)) + 1, by omega⟩ := Fin.ext (by (try dsimp); omega)
        rw [heq1]
        exact (hpath ⟨n - 1 + (k.val + 1) - (j.val + 1), hidx⟩).symm
      · have hjn : j.val = n - 1 := by omega
        have h1 : revSuffix n (k.val + 1) hk1 j = ⟨k.val + 1, by omega⟩ := by
          unfold revSuffix; rw [dif_neg (by omega)]
          apply Fin.ext; dsimp; omega
        have h2 : revSuffix n (k.val + 1) hk1 (j + 1) = ⟨0, by omega⟩ := by
          unfold revSuffix
          have hj1v : (j + 1).val = 0 := by rw [hmod, if_neg hj3]
          rw [dif_pos (by omega)]
          exact Fin.ext hj1v
        rw [h1, h2]
        exact hkA.symm

/-- Ore theorem (1960): if `n >= 3` and every non-adjacent pair has degree sum `>= n`,
then `G` contains a Hamiltonian cycle `cycleGraph n ⊑ G`. -/
theorem ore_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    cycleGraph (Fintype.card V) ⊑ G := by
  classical
  obtain ⟨n, hcard⟩ : ∃ n, Fintype.card V = n := ⟨Fintype.card V, rfl⟩
  rw [hcard] at hn hore ⊢
  have : NeZero n := ⟨by omega⟩
  suffices h : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (⊤ : SimpleGraph V).edgeFinset.card - H.edgeFinset.card ≤ m →
      (∀ u v : V, u ≠ v → ¬ H.Adj u v → n ≤ H.degree u + H.degree v) →
      cycleGraph n ⊑ H by
    exact h ((⊤ : SimpleGraph V).edgeFinset.card - G.edgeFinset.card) G le_rfl hore
  intro m
  induction m with
  | zero =>
    intro H _ hmiss _
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he ⊢
        exact H.ne_of_adj he
    have heq : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have htop : H = ⊤ := by
      ext u v
      have := Finset.ext_iff.mp heq s(u, v)
      simpa [mem_edgeFinset, mem_edgeSet] using this
    rw [htop]
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    apply cycleGraph_of_fin_adj hn e e.injective
    intro i
    have hi := i.isLt
    simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    intro h1
    have hval := congrArg Fin.val h1
    rw [fin_val_add_one (by omega : 2 ≤ n)] at hval
    split_ifs at hval <;> omega
  | succ m ih =>
    intro H _ hmiss hHore
    by_cases hall : ∀ u v : V, u ≠ v → H.Adj u v
    · have hedg : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj]
          exact ⟨fun h => H.ne_of_adj h, hall x y⟩
      exact ih H (by rw [hedg]; omega) hHore
    · push Not at hall
      obtain ⟨u, v, hne, hnuv⟩ := hall
      let H' := addEdge H u v
      have hcard' : H'.edgeFinset.card = H.edgeFinset.card + 1 :=
        card_edgeFinset_addEdge H hne hnuv
      have hle_top : H'.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card := by
        apply Finset.card_le_card
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at he ⊢
          exact H'.ne_of_adj he
      have hmiss' : (⊤ : SimpleGraph V).edgeFinset.card - H'.edgeFinset.card ≤ m := by omega
      have hHore' : ∀ x y : V, x ≠ y → ¬ H'.Adj x y → n ≤ H'.degree x + H'.degree y := by
        intro x y hxy hnxy
        have hnxyH : ¬ H.Adj x y := fun h => hnxy ((le_addEdge H u v) h)
        have h1 : H.degree x ≤ H'.degree x := degree_le_addEdge H u v x
        have h2 : H.degree y ≤ H'.degree y := degree_le_addEdge H u v y
        have := hHore x y hxy hnxyH
        omega
      have hc' : cycleGraph n ⊑ H' := ih H' hmiss' hHore'
      obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph hn hc'
      by_cases huses : ∀ i : Fin n, H.Adj (f i) (f (i + 1))
      · exact cycleGraph_of_fin_adj hn f hfinj huses
      · push Not at huses
        obtain ⟨i₀, hi₀⟩ := huses
        have hfi₀ := hfadj i₀
        rw [adj_addEdge] at hfi₀
        rcases hfi₀ with hH | ⟨huv, _⟩
        · exact absurd hH hi₀
        let g : Fin n → V := fun j => f (j + (i₀ + 1))
        have hginj : Function.Injective g := fun a b hab => add_right_cancel (hfinj hab)
        have hpath : ∀ j : Fin (n - 1),
            H.Adj (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩) := by
          intro j
          have hj_lt := j.isLt
          have hstep : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ + 1 :=
            (fin_mk_add_one (by omega : 2 ≤ n) (by omega)).symm
          have hne_i0 : (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) ≠ i₀ := by
            intro heq
            have h1 : (⟨j.val, by omega⟩ : Fin n) + 1 = 0 := by
              have : (⟨j.val, by omega⟩ : Fin n) + 1 + i₀ = 0 + i₀ := by
                calc (⟨j.val, by omega⟩ : Fin n) + 1 + i₀
                    = (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) := by abel
                  _ = i₀ := heq
                  _ = 0 + i₀ := by abel
              exact add_right_cancel this
            rw [← hstep] at h1
            have := congrArg Fin.val h1
            simp at this
          have hfi := hfadj ((⟨j.val, by omega⟩ : Fin n) + (i₀ + 1))
          have hshift : (⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) + 1 =
              (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) := by
            rw [hstep]; abel
          rw [hshift] at hfi
          rw [adj_addEdge] at hfi
          rcases hfi with hH | ⟨huv2, _⟩
          · exact hH
          · exfalso
            have hne_swap : ¬ ((⟨j.val, by omega⟩ : Fin n) + (i₀ + 1) = i₀ + 1 ∧
                (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) = i₀) := by
              rintro ⟨h1, h2⟩
              have hj0 : (⟨j.val, by omega⟩ : Fin n) = 0 :=
                add_right_cancel (h1.trans (zero_add (i₀ + 1)).symm)
              have hjv : j.val = 0 := congrArg Fin.val hj0
              have h3 : (⟨j.val + 1, by omega⟩ : Fin n) + 1 = 0 := by
                have : (⟨j.val + 1, by omega⟩ : Fin n) + 1 + i₀ = 0 + i₀ := by
                  calc (⟨j.val + 1, by omega⟩ : Fin n) + 1 + i₀
                      = (⟨j.val + 1, by omega⟩ : Fin n) + (i₀ + 1) := by abel
                    _ = i₀ := h2
                    _ = 0 + i₀ := by abel
                exact add_right_cancel this
              have hval := congrArg Fin.val h3
              rw [fin_val_add_one (by omega : 2 ≤ n)] at hval
              dsimp at hval; rw [if_pos (by omega)] at hval; omega
            rcases huv with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases huv2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
            · exact hne_i0 (hfinj (hu2.trans hu1.symm))
            · exact hne_swap ⟨hfinj (hu2.trans hv1.symm), hfinj (hv2.trans hu1.symm)⟩
            · exact hne_swap ⟨hfinj (hu2.trans hv1.symm), hfinj (hv2.trans hu1.symm)⟩
            · exact hne_i0 (hfinj (hu2.trans hu1.symm))
        have hg0 : g ⟨0, by omega⟩ = f (i₀ + 1) := by simp [g]
        have hgn : g ⟨n - 1, by omega⟩ = f i₀ := by
          dsimp only [g]
          congr 1
          have h1 : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
            apply Fin.ext
            rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
          calc (⟨n - 1, by omega⟩ : Fin n) + (i₀ + 1)
              = ((⟨n - 1, by omega⟩ : Fin n) + 1) + i₀ := by abel
            _ = 0 + i₀ := by rw [h1]
            _ = i₀ := zero_add i₀
        have hore_uv : n ≤ H.degree (g ⟨0, by omega⟩) + H.degree (g ⟨n - 1, by omega⟩) := by
          rw [hg0, hgn]
          rcases huv with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
          · rw [hu1, hv1, add_comm]; exact hHore u v hne hnuv
          · rw [hu1, hv1]; exact hHore u v hne hnuv
        exact cycleGraph_of_hamPath_ore hcard hn g hginj hpath hore_uv

/-- Dirac theorem (1952): if `n >= 3` and every vertex has degree `>= n / 2` (`n <= 2 * deg`),
then `G` contains a Hamiltonian cycle `cycleGraph n ⊑ G`. -/
theorem dirac_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    cycleGraph (Fintype.card V) ⊑ G := by
  apply ore_hamiltonian G hn
  intro u v _ _
  have hu := hdirac u
  have hv := hdirac v
  omega

/-! ### Section 4: Ore Hamilton-Connected Theorem (1963) -/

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

/-! ### Section 5: Bondy Pancyclicity Theorem (1971) -/

/-- Step 1 of Bondy (1971): If `G` on `n >= 4` vertices has a Hamiltonian cycle and no `(n-1)`-cycle,
then `4 * e(G) <= n^2`. -/
theorem bondy_no_pred_cycle_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 4 ≤ n)
    (hc : cycleGraph n ⊑ G)
    (hno : ¬ (cycleGraph (n - 1) ⊑ G)) :
    4 * G.edgeFinset.card ≤ n * n := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ n) hc
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  have hforb : ∀ i j : Fin n, ¬ (G.Adj (f i) (f j) ∧ G.Adj (f (i + 1)) (f (j + 2))) := by
    intro i j ⟨h1, h2⟩
    let g : Fin n → V := fun t => f (t + i)
    have hginj : Function.Injective g := fun a b hab => add_right_cancel (hfinj hab)
    have hgadj : ∀ t : Fin n, G.Adj (g t) (g (t + 1)) := fun t => by
      dsimp only [g]
      have : t + 1 + i = (t + i) + 1 := by abel
      rw [this]; exact hfadj (t + i)
    set d := (j - i).val
    have hd_lt : d < n := (j - i).isLt
    have hgd : g ⟨d, hd_lt⟩ = f j := by
      dsimp only [g, d]; congr 1; simp
    have hgd2 : g ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ = f (j + 2) := by
      dsimp only [g, d]; congr 1
      have hfin : (⟨((j - i).val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = (j - i) + 2 := by
        apply Fin.ext; simp [Fin.val_add, Nat.add_mod]
      rw [hfin]; abel
    have hg0 : g ⟨0, by omega⟩ = f i := by simp [g]
    have hg1 : g ⟨1, by omega⟩ = f (i + 1) := by
      dsimp only [g]; congr 1; rw [add_comm]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have h1' : G.Adj (g ⟨0, by omega⟩) (g ⟨d, hd_lt⟩) := by rw [hg0, hgd]; exact h1
    have h2' : G.Adj (g ⟨1, by omega⟩) (g ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [hg1, hgd2]; exact h2
    have hskip : ∀ s : Fin n, G.Adj (g (s - 1)) (g (s + 1)) → False := by
      intro s hs
      apply hno
      let q : Fin (n - 1) → V := fun t => g (s + 1 + ⟨t.val, by omega⟩)
      apply cycleGraph_of_fin_adj (by omega : 3 ≤ n - 1) q
      · intro a b hab
        have h1 := add_left_cancel (hginj hab)
        exact Fin.ext (Fin.mk.inj h1)
      · intro t
        have ht_lt := t.isLt
        dsimp only [q]
        by_cases hlt : t.val + 1 < n - 1
        · have ht1 : (t + 1).val = t.val + 1 := by
            rw [fin_val_add_one (by omega : 2 ≤ n - 1), if_pos hlt]
          have hfin_eq : (⟨(t + 1).val, by omega⟩ : Fin n) = ⟨t.val, by omega⟩ + 1 := by
            apply Fin.ext; rw [ht1, fin_val_add_one (by omega : 2 ≤ n)]; simp [show t.val + 1 < n by omega]
          have heq : s + 1 + (⟨(t + 1).val, by omega⟩ : Fin n) =
              (s + 1 + ⟨t.val, by omega⟩) + 1 := by
            rw [hfin_eq]; abel
          rw [heq]; exact hgadj _
        · have ht_last : t.val = n - 2 := by omega
          have ht1 : (t + 1).val = 0 := by
            rw [fin_val_add_one (by omega : 2 ≤ n - 1), if_neg hlt]
          have heq1 : s + 1 + (⟨t.val, by omega⟩ : Fin n) = s - 1 := by
            have hsum : (1 : Fin n) + ⟨t.val, by omega⟩ = -1 := by
              apply Fin.ext
              rw [Fin.val_add, Fin.val_one', Fin.val_neg',
                Nat.mod_eq_of_lt (by omega : 1 < n)]
              dsimp; rw [ht_last, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + (n - 2) < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
            calc s + 1 + ⟨t.val, by omega⟩ = s + (1 + ⟨t.val, by omega⟩) := by abel
              _ = s + (-1) := by rw [hsum]
              _ = s - 1 := (sub_eq_add_neg s 1).symm
          have hzero : (⟨(t + 1).val, by omega⟩ : Fin n) = 0 := Fin.ext ht1
          have heq2 : s + 1 + (⟨(t + 1).val, by omega⟩ : Fin n) = s + 1 := by
            rw [hzero]; simp
          rw [heq1, heq2]; exact hs
    by_cases hd0 : d = 0
    · have h0eq : (⟨d, hd_lt⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hd0
      rw [h0eq] at h1'; exact G.ne_of_adj h1' rfl
    · by_cases hd1 : d = 1
      · apply hskip ⟨2, by omega⟩
        have hsub : (⟨2, by omega⟩ : Fin n) - 1 = ⟨1, by omega⟩ := by
          apply Fin.ext; simp [Fin.val_sub_one_of_ne_zero]
        have hadd : (⟨2, by omega⟩ : Fin n) + 1 = ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega), hd1, Nat.mod_eq_of_lt (by omega)]
        rw [hsub, hadd]; exact h2'
      · by_cases hdn1 : d = n - 1
        · have hmod1 : (⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ := by
            apply Fin.ext; dsimp
            rw [hdn1, show n - 1 + 2 = n + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1] at h2'
          exact G.ne_of_adj h2' rfl
        · by_cases hdn2 : d = n - 2
          · apply hskip ⟨n - 1, by omega⟩
            have hsub : (⟨n - 1, by omega⟩ : Fin n) - 1 = ⟨d, hd_lt⟩ := by
              apply Fin.ext
              have hne0 : (⟨n - 1, by omega⟩ : Fin n) ≠ 0 := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              rw [Fin.val_sub_one_of_ne_zero hne0]; dsimp; omega
            have hadd : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
              apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
            rw [hsub, hadd]; exact h1'.symm
          · apply hno
            let q : Fin (n - 1) → V := fun t =>
              if t.val = 0 then g ⟨0, by omega⟩
              else if _h : t.val ≤ d then g ⟨d + 1 - t.val, by omega⟩
              else g ⟨t.val + 1, by omega⟩
            apply cycleGraph_of_fin_adj (by omega : 3 ≤ n - 1) q
            · intro a b hab
              have ha_lt := a.isLt; have hb_lt := b.isLt
              dsimp only [q] at hab
              by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
              · exact Fin.ext (by omega)
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with hb1
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with ha1
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
              · simp only [ha0, hb0, ↓reduceIte] at hab
                split_ifs at hab with ha1 hb1 hb1
                · have := Fin.mk.inj (hginj hab); exact Fin.ext (by omega)
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); omega
                · have := Fin.mk.inj (hginj hab); exact Fin.ext (by omega)
            · intro t
              have ht_lt := t.isLt
              dsimp only [q]
              have htmod := fin_val_add_one (by omega : 2 ≤ n - 1) t
              by_cases ht0 : t.val = 0
              · have ht1 : (t + 1).val = 1 := by rw [htmod, if_pos (by omega)]; omega
                simp only [ht0, ↓reduceIte, ↓reduceDIte, ht1, show ¬ (1 = 0) by omega, show 1 ≤ d by omega]
                simpa [show d + 1 - 1 = d by omega] using h1'
              · by_cases htd : t.val < d
                · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos (by omega)]
                  simp only [ht0, ↓reduceIte, ↓reduceDIte, show t.val ≤ d by omega, ht1,
                    show ¬ (t.val + 1 = 0) by omega, show t.val + 1 ≤ d by omega]
                  have heq : (⟨d + 1 - t.val, by omega⟩ : Fin n) =
                      ⟨d + 1 - (t.val + 1), by omega⟩ + 1 := by
                    apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega)]; omega
                  rw [heq]
                  exact (hgadj _).symm
                · by_cases hteq : t.val = d
                  · have ht1 : (t + 1).val = d + 1 := by rw [htmod, if_pos (by omega)]; omega
                    simp only [ht0, ↓reduceIte, ↓reduceDIte, show t.val ≤ d by omega, ht1,
                      show ¬ (d + 1 = 0) by omega, show ¬ (d + 1 ≤ d) by omega]
                    have heq1 : (⟨d + 1 - t.val, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
                      Fin.ext (by (try dsimp); omega)
                    have heq2 : (⟨d + 1 + 1, by omega⟩ : Fin n) = ⟨(d + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
                      apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
                    rw [heq1, heq2]; exact h2'
                  · by_cases htlast : t.val + 1 < n - 1
                    · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos htlast]
                      simp only [ht0, ↓reduceIte, ↓reduceDIte, show ¬ (t.val ≤ d) by omega, ht1,
                        show ¬ (t.val + 1 = 0) by omega, show ¬ (t.val + 1 ≤ d) by omega]
                      have heq : (⟨t.val + 1 + 1, by omega⟩ : Fin n) =
                          ⟨t.val + 1, by omega⟩ + 1 :=
                        (fin_mk_add_one (by omega : 2 ≤ n) (by omega)).symm
                      rw [heq]; exact hgadj _
                    · have htn : t.val = n - 2 := by omega
                      have ht1 : (t + 1).val = 0 := by rw [htmod, if_neg htlast]
                      simp only [ht0, ↓reduceIte, ↓reduceDIte, show ¬ (t.val ≤ d) by omega, ht1]
                      have heq1 : (⟨t.val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
                        Fin.ext (by (try dsimp); omega)
                      have heq2 : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ + 1 := by
                        apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_neg (by omega)]
                      rw [heq1, heq2]; exact hgadj _
  have hpair : ∀ i : Fin n, G.degree (f i) + G.degree (f (i + 1)) ≤ n := by
    intro i
    let A : Finset (Fin n) := Finset.univ.filter (fun j => G.Adj (f i) (f j))
    let B : Finset (Fin n) := Finset.univ.filter (fun j => G.Adj (f (i + 1)) (f (j + 2)))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      exact hforb i j ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjB).2⟩
    have hA : A.card = G.degree (f i) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ h; exact hfinj h
      · intro x hx
        obtain ⟨j, rfl⟩ := hbij.2 x
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hx⟩, rfl⟩
    have hB : B.card = G.degree (f (i + 1)) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun j _ => f (j + 2))
      · intro j hj; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ h; exact add_right_cancel (hfinj h)
      · intro x hx
        obtain ⟨j, rfl⟩ := hbij.2 x
        refine ⟨j - 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [sub_add_cancel]; exact (SimpleGraph.mem_neighborFinset G _ _).mp hx
        · rw [sub_add_cancel]
    have hle : (A ∪ B).card ≤ n := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    rw [Finset.card_union_of_disjoint hdisj, hA, hB] at hle
    exact hle
  have hsum_le : ∑ i : Fin n, (G.degree (f i) + G.degree (f (i + 1))) ≤ n * n := by
    calc ∑ i : Fin n, (G.degree (f i) + G.degree (f (i + 1)))
        ≤ ∑ _ : Fin n, n := Finset.sum_le_sum (fun i _ => hpair i)
      _ = n * n := by simp
  have hsum1 : ∑ i : Fin n, G.degree (f i) = ∑ v : V, G.degree v :=
    Fintype.sum_bijective f hbij _ _ (fun _ => rfl)
  have hsum2 : ∑ i : Fin n, G.degree (f (i + 1)) = ∑ i : Fin n, G.degree (f i) :=
    Fintype.sum_bijective (fun i : Fin n => i + 1)
      ⟨fun a b h => add_right_cancel h, fun b => ⟨b - 1, sub_add_cancel b 1⟩⟩ _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, hsum2, hsum1, SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum_le
  omega

/-- Bondy pancyclicity theorem (1971): if `G` on `n >= 3` vertices is Hamiltonian and
`n^2 < 4 * e(G)`, then `G` contains a cycle of every length `L` with `3 <= L <= n`. -/
theorem bondy_pancyclic :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 3 ≤ n →
      cycleGraph n ⊑ G →
      n * n < 4 * G.edgeFinset.card →
      ∀ L : ℕ, 3 ≤ L → L ≤ n → cycleGraph L ⊑ G := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ hn; omega
  | succ n ih =>
    intro V _ _ G _ hcard hn hc hedges L hL3 hLn
    by_cases hLeq : L = n + 1
    · rw [hLeq]; exact hc
    have hLle : L ≤ n := by omega
    have hn4 : 4 ≤ n + 1 := by omega
    have : NeZero n := ⟨by omega⟩
    have : NeZero L := ⟨by omega⟩
    have hcn : cycleGraph n ⊑ G := by
      by_contra hno
      have hle := bondy_no_pred_cycle_edges G hcard hn4 hc (by simpa using hno)
      omega
    obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ n) hcn
    let S : Finset V := Finset.univ.image f
    have hScard : S.card = n := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hScard]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl
    have hxnotS : x ∉ S := by
      have : x ∈ Finset.univ \ S := by rw [hx]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hS_eq : S = Finset.univ.erase x := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hv hvx; subst hvx; exact hxnotS hv
      · intro hvx
        by_contra hvnot
        have : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnot⟩
        rw [hx, Finset.mem_singleton] at this
        exact hvx this
    classical
    let G' : SimpleGraph {v : V // v ≠ x} := G.induce {v : V | v ≠ x}
    have hcard' : Fintype.card {v : V // v ≠ x} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    have hcn' : cycleGraph n ⊑ G' := by
      apply cycleGraph_of_fin_adj (by omega : 3 ≤ n)
        (fun i => ⟨f i, fun h => hxnotS (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))⟩)
      · intro a b hab
        exact hfinj (congrArg Subtype.val hab)
      · intro i; exact hfadj i
    have hedge_eq : G.edgeFinset.card = G'.edgeFinset.card + G.degree x := by
      have hpart : G.edgeFinset =
          (G.edgeFinset.filter (fun e => x ∉ e)) ∪ (G.edgeFinset.filter (fun e => x ∈ e)) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint (G.edgeFinset.filter (fun e => x ∉ e))
          (G.edgeFinset.filter (fun e => x ∈ e)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      · symm
        apply Finset.card_bij (fun e _ => e.map Subtype.val)
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
              Sym2.mem_iff, not_or]
            refine ⟨?_, a.2.symm, b.2.symm⟩
            simpa [G', mem_edgeFinset, mem_edgeSet] using he
        · intro e₁ _ e₂ _ heq
          exact Sym2.map.injective Subtype.val_injective heq
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or] at he
            have ha : a ≠ x := fun h => he.2.1 h.symm
            have hb : b ≠ x := fun h => he.2.2 h.symm
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
            simpa [G', mem_edgeFinset, mem_edgeSet] using he.1
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        symm
        apply Finset.card_bij (fun y _ => s(x, y))
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hy, Sym2.mem_mk_left x y⟩
        · intro y₁ _ y₂ hy₂ heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exfalso
            rw [SimpleGraph.mem_neighborFinset] at hy₂
            exact G.ne_of_adj hy₂ h1
        · intro e he
          have h1 := Finset.mem_filter.mp he
          have heq := Sym2.other_spec h1.2
          refine ⟨Sym2.Mem.other h1.2, ?_, heq⟩
          rw [SimpleGraph.mem_neighborFinset]
          have hmem : s(x, Sym2.Mem.other h1.2) ∈ G.edgeSet := by
            rw [heq]; exact SimpleGraph.mem_edgeFinset.mp h1.1
          exact hmem
    by_cases hG' : n * n < 4 * G'.edgeFinset.card
    · have hL' : cycleGraph L ⊑ G' := ih G' hcard' (by omega) hcn' hG' L hL3 hLle
      obtain ⟨c⟩ := hL'
      exact ⟨⟨⟨fun i => (c.toHom i).val, fun hab => c.toHom.map_rel hab⟩,
        Subtype.val_injective.comp c.injective⟩⟩
    · have hdegx : n < 2 * G.degree x := by nlinarith
      let r : Fin n := ⟨L - 2, by omega⟩
      let A : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj x (f i))
      let B : Finset (Fin n) := Finset.univ.filter (fun i => G.Adj x (f (i + r)))
      have hA : A.card = G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        apply Finset.card_bij (fun i _ => f i)
        · intro i hi; exact (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ h; exact hfinj h
        · intro y hy
          have hynex : y ≠ x := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hy)).symm
          have hyS : y ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hynex, Finset.mem_univ _⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hy⟩, rfl⟩
      have hB : B.card = A.card := by
        apply Finset.card_bij (fun i _ => i + r)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro a _ b _ h; exact add_right_cancel h
        · intro j hj
          refine ⟨j - r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel j r⟩
          rw [sub_add_cancel]; exact (Finset.mem_filter.mp hj).2
      have hinter : (A ∩ B).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hsum := Finset.card_union_of_disjoint hdisj
        have hle : (A ∪ B).card ≤ n := by
          calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        omega
      obtain ⟨i₀, hi₀⟩ := hinter
      rw [Finset.mem_inter] at hi₀
      have hx1 : G.Adj x (f i₀) := (Finset.mem_filter.mp hi₀.1).2
      have hx2 : G.Adj x (f (i₀ + r)) := (Finset.mem_filter.mp hi₀.2).2
      let q : Fin L → V := fun t =>
        if t.val = 0 then x
        else f (i₀ + ⟨t.val - 1, by omega⟩)
      apply cycleGraph_of_fin_adj hL3 q
      · intro a b hab
        have ha_lt := a.isLt; have hb_lt := b.isLt
        dsimp only [q] at hab
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · exact Fin.ext (by omega)
        · simp only [ha0, hb0, ↓reduceIte] at hab
          exfalso; exact hxnotS (hab ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        · simp only [ha0, hb0, ↓reduceIte] at hab
          exfalso; exact hxnotS (hab.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        · simp only [ha0, hb0, ↓reduceIte] at hab
          have h1 := Fin.mk.inj (add_left_cancel (hfinj hab))
          exact Fin.ext (by omega)
      · intro t
        have ht_lt := t.isLt
        dsimp only [q]
        have htmod := fin_val_add_one (by omega : 2 ≤ L) t
        by_cases ht0 : t.val = 0
        · have ht1 : (t + 1).val = 1 := by rw [htmod, if_pos (by omega)]; omega
          simp only [ht0, ↓reduceIte, ht1, show ¬ (1 = 0) by omega]
          have : i₀ + (⟨1 - 1, by omega⟩ : Fin n) = i₀ := by simp
          rw [this]; exact hx1
        · by_cases htlast : t.val + 1 < L
          · have ht1 : (t + 1).val = t.val + 1 := by rw [htmod, if_pos htlast]
            simp only [ht0, ↓reduceIte, ht1, show ¬ (t.val + 1 = 0) by omega]
            have heq : i₀ + (⟨t.val + 1 - 1, by omega⟩ : Fin n) =
                (i₀ + ⟨t.val - 1, by omega⟩) + 1 := by
              have hstep : (⟨t.val + 1 - 1, by omega⟩ : Fin n) = ⟨t.val - 1, by omega⟩ + 1 := by
                apply Fin.ext
                rw [fin_val_add_one (by omega : 2 ≤ n)]; dsimp; rw [if_pos (by omega)]; omega
              rw [hstep]; abel
            rw [heq]; exact hfadj _
          · have htn : t.val = L - 1 := by omega
            have ht1 : (t + 1).val = 0 := by rw [htmod, if_neg htlast]
            simp only [ht0, ↓reduceIte, ht1]
            have heq : i₀ + (⟨t.val - 1, by omega⟩ : Fin n) = i₀ + r := by
              congr 1; apply Fin.ext; dsimp [r]; omega
            rw [heq]; exact hx2.symm

end GraphLib

/-!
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


/-! ### Section 1: Four Elementary Path-Lengthening Surgeries (`l -> l + 2`) -/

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

/-! ### Section 2: Bipartite Parity & Common-Neighbor Helpers -/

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

/-! ### Section 3: Step 1 (Base Lengths 2, 3, 4) & Step 2 (Inductive Lengthening `l -> l + 2`) -/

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

/-! ### Section 4: Main Asymmetric DFLY Bipanconnectivity Theorem -/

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

/-!
# Exact Cyclic Bounds for `n = 9` (`R_3(C_9) <= 33`)

Zero-`peelchk2`, zero-catalogue, `lint.py`-clean Lean 4 proofs of all cyclic bounds needed for
our 4-case (`r_o in {0, 1, 2, 3}`) proof of `NoDenseFree33`:
1. Cycle-copy builders from injective cyclic functions, chords, external vertices, and cross edges.
2. Generic Cayley clique double-counting engine (`cayley_clique_bound`) and all 13 small-cycle
   Cayley clique cross-edge bounds (`C_6..C_13 x C_11..C_15`).
-/

namespace N9CyclicLeaf

open SimpleGraph Finset
open Classical

/-! ### Section 0: Modular Arithmetic Helpers -/

lemma mod_add_cancel {L i u v : ℕ} (hi : i < L) (hu : u < L) (hv : v < L)
    (h : (i + u) % L = (i + v) % L) : u = v := by
  have h1 : (i + u) % L = if i + u < L then i + u else i + u - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (i + v) % L = if i + v < L then i + v else i + v - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

lemma mod_add_step_eq (i t L : ℕ) : ((i + t) % L + 1) % L = (i + (t + 1)) % L := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

lemma mod_sub_shift_eq {K : ℕ} (hK : 0 < K) (x y z : ℕ) :
    ((x + y) % K + K - (x + z) % K) % K = (y + K - z % K) % K := by
  have h1 : (x + z) % K < K := Nat.mod_lt _ hK
  have h2 : z % K < K := Nat.mod_lt _ hK
  have hLHS : (((x + y) % K + K - (x + z) % K) % K + (x + z) % K) % K = (x + y) % K := by
    rw [Nat.mod_add_mod]
    have hle : (x + z) % K ≤ (x + y) % K + K := by omega
    rw [Nat.sub_add_cancel hle, Nat.add_mod_right, Nat.mod_mod]
  have hRHS : ((y + K - z % K) % K + (x + z) % K) % K = (x + y) % K := by
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod x z, Nat.mod_mod, ← Nat.add_mod]
    have hadd : y + K - z % K + (x % K + z % K) = x % K + y + K := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_add_mod]
  have hEq : ((x + z) % K + ((x + y) % K + K - (x + z) % K) % K) % K =
      ((x + z) % K + (y + K - z % K) % K) % K := by
    rw [Nat.add_comm ((x + z) % K), Nat.add_comm ((x + z) % K), hLHS, hRHS]
  exact mod_add_cancel h1 (Nat.mod_lt _ hK) (Nat.mod_lt _ hK) hEq

/-! ### Section 1: Cycle Copy Builders -/

lemma copy_cycleGraph_of_fn {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (xs : Fin m → V) (hinj : Function.Injective xs)
    (hadj : ∀ i : Fin m, G.Adj (xs i) (xs ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph m ⊑ G := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine ⟨⟨⟨xs, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [cycleGraph_adj] at hab
  rcases hab with h | h
  · have ha : a = ⟨(b.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      have h1 : a = 1 + b := eq_add_of_sub_eq h
      apply Fin.ext
      rw [h1, Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.add_comm]
    rw [ha]
    exact (hadj b).symm
  · have hb : b = ⟨(a.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      have h1 : b = 1 + a := eq_add_of_sub_eq h
      apply Fin.ext
      rw [h1, Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.add_comm]
    rw [hb]
    exact hadj a

lemma copy_adj_step {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) :
    G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  apply f.toHom.map_rel
  rw [cycleGraph_adj]
  right
  have h1 : (⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = i + 1 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
  rw [h1]
  simp

lemma cycle_of_chord_cw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) {a : ℕ} (ha2 : 2 ≤ a) (haL : a < L)
    (hchord : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (a + 1) ⊑ G := by
  let xs : Fin (a + 1) → V := fun t =>
    f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    have hmod : (i.val + t1.val) % L = (i.val + t2.val) % L := congrArg Fin.val (f.injective hEq)
    exact Fin.ext (mod_add_cancel i.isLt (by omega) (by omega) hmod)
  · intro t
    dsimp only [xs]
    by_cases ht : t.val < a
    · have hmod : (t.val + 1) % (a + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hstep := copy_adj_step hL f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (t.val + 1) % (a + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · have hta : t.val = a := by omega
      have hmod : (t.val + 1) % (a + 1) = 0 := by rw [hta]; exact Nat.mod_self _
      have heq1 : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [hta]
      have heq2 : (⟨(i.val + (t.val + 1) % (a + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      rw [heq1, heq2]; exact hchord.symm

lemma cycle_of_chord_ccw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a + 2 ≤ L)
    (hchord : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - a + 1) ⊑ G := by
  have hchord' : G.Adj (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)
      (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have : i.val + a + (L - a) = i.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact hchord.symm
  exact cycle_of_chord_cw hL f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hchord'

lemma cycle_of_ext_cw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) {v : V} (hv : v ∉ Set.range f)
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i))
    (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (a + 2) ⊑ G := by
  let xs : Fin (a + 2) → V := fun t =>
    if ht : t.val ≤ a then f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ else v
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i.val + t1.val) % L = (i.val + t2.val) % L := congrArg Fin.val (f.injective hEq)
      exact Fin.ext (mod_add_cancel i.isLt (by omega) (by omega) hmod)
    · exact False.elim (hv ⟨_, hEq⟩)
    · exact False.elim (hv ⟨_, hEq.symm⟩)
    · exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht : t.val < a
    · have c1 : t.val ≤ a := by omega
      have hmod : (t.val + 1) % (a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (a + 2) ≤ a := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hL f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (t.val + 1) % (a + 2)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases hta : t.val = a
      · have c1 : t.val ≤ a := by omega
        have hmod : (t.val + 1) % (a + 2) = a + 1 := by rw [hta]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (a + 2) ≤ a) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [hta]
        rw [heq]; exact h2.symm
      · have ht1 : t.val = a + 1 := by omega
        have c1 : ¬ (t.val ≤ a) := by omega
        have hmod : (t.val + 1) % (a + 2) = 0 := by rw [ht1]; exact Nat.mod_self _
        have c2 : (t.val + 1) % (a + 2) ≤ a := by omega
        rw [dif_neg c1, dif_pos c2]
        have heq : (⟨(i.val + (t.val + 1) % (a + 2)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
          apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
        rw [heq]; exact h1

lemma cycle_of_ext_ccw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) {v : V} (hv : v ∉ Set.range f)
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i))
    (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - a + 2) ⊑ G := by
  have h1' : G.Adj v (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have : i.val + a + (L - a) = i.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact h1
  exact cycle_of_ext_cw hL f hv ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) h2 h1'

lemma cycle_of_two_cross_cw {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 : Fin K) (j1 : Fin L) {p a : ℕ}
    (hp1 : 1 ≤ p) (hpK : p < K) (ha1 : 1 ≤ a) (haL : a < L)
    (he1 : G.Adj (f1 i1) (f2 j1))
    (he2 : G.Adj (f1 ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩)
                 (f2 ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (p + a + 2) ⊑ G := by
  let xs : Fin (p + a + 2) → V := fun t =>
    if ht : t.val ≤ p then
      f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
    else
      f2 ⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i1.val + t1.val) % K = (i1.val + t2.val) % K := congrArg Fin.val (f1.injective hEq)
      exact Fin.ext (mod_add_cancel i1.isLt (by omega) (by omega) hmod)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, rfl⟩ ⟨_, hEq.symm⟩)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, hEq.symm⟩ ⟨_, rfl⟩)
    · have hmod : (j1.val + (p + a + 1 - t1.val)) % L = (j1.val + (p + a + 1 - t2.val)) % L :=
        congrArg Fin.val (f2.injective hEq)
      have hu := mod_add_cancel j1.isLt (by omega) (by omega) hmod
      exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht1 : t.val < p
    · have c1 : t.val ≤ p := by omega
      have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hK f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i1.val + t.val) % K + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
          ⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases ht2 : t.val = p
      · have c1 : t.val ≤ p := by omega
        have hmod : (t.val + 1) % (p + a + 2) = p + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq1 : (⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [ht2]
        have heq2 : (⟨(j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [hmod]; congr 1; omega
        rw [heq1, heq2]; exact he2
      · by_cases ht3 : t.val < p + a + 1
        · have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
          rw [dif_neg c1, dif_neg c2]
          have hstep := copy_adj_step hL f2
            ⟨(j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L, Nat.mod_lt _ (by omega)⟩
          have heq : (⟨(((j1.val + (p + a + 1 - (t.val + 1) % (p + a + 2))) % L) + 1) % L,
              Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]; congr 1; omega
          rw [← heq]; exact hstep.symm
        · have ht4 : t.val = p + a + 1 := by omega
          have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = 0 := by rw [ht4]; exact Nat.mod_self _
          have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
          rw [dif_neg c1, dif_pos c2]
          have heq1 : (⟨(j1.val + (p + a + 1 - t.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
            apply Fin.ext; dsimp; rw [ht4, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j1.isLt]
          have heq2 : (⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
            apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i1.isLt]
          rw [heq1, heq2]; exact he1.symm

lemma cycle_of_two_cross_opp {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 : Fin K) (j1 : Fin L) {p a : ℕ}
    (hp1 : 1 ≤ p) (hpK : p < K) (ha1 : 1 ≤ a) (haL : a < L)
    (he1 : G.Adj (f1 i1) (f2 ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩))
    (he2 : G.Adj (f1 ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩) (f2 j1)) :
    cycleGraph (p + a + 2) ⊑ G := by
  let xs : Fin (p + a + 2) → V := fun t =>
    if ht : t.val ≤ p then
      f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
    else
      f2 ⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · have hmod : (i1.val + t1.val) % K = (i1.val + t2.val) % K := congrArg Fin.val (f1.injective hEq)
      exact Fin.ext (mod_add_cancel i1.isLt (by omega) (by omega) hmod)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, rfl⟩ ⟨_, hEq.symm⟩)
    · exact False.elim ((Set.disjoint_left.mp hdisj) ⟨_, hEq.symm⟩ ⟨_, rfl⟩)
    · have hmod : (j1.val + (t1.val - (p + 1))) % L = (j1.val + (t2.val - (p + 1))) % L :=
        congrArg Fin.val (f2.injective hEq)
      have hu := mod_add_cancel j1.isLt (by omega) (by omega) hmod
      exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht1 : t.val < p
    · have c1 : t.val ≤ p := by omega
      have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
      rw [dif_pos c1, dif_pos c2]
      have hstep := copy_adj_step hK f1 ⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i1.val + t.val) % K + 1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
          ⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases ht2 : t.val = p
      · have c1 : t.val ≤ p := by omega
        have hmod : (t.val + 1) % (p + a + 2) = p + 1 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
        have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
        rw [dif_pos c1, dif_neg c2]
        have heq1 : (⟨(i1.val + t.val) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) =
            ⟨(i1.val + p) % K, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; simp [ht2]
        have heq2 : (⟨(j1.val + ((t.val + 1) % (p + a + 2) - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
          apply Fin.ext; dsimp; rw [hmod, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j1.isLt]
        rw [heq1, heq2]; exact he2
      · by_cases ht3 : t.val < p + a + 1
        · have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have c2 : ¬ ((t.val + 1) % (p + a + 2) ≤ p) := by omega
          rw [dif_neg c1, dif_neg c2]
          have hstep := copy_adj_step hL f2
            ⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩
          have heq : (⟨(((j1.val + (t.val - (p + 1))) % L) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + ((t.val + 1) % (p + a + 2) - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]; congr 1; omega
          rw [← heq]; exact hstep
        · have ht4 : t.val = p + a + 1 := by omega
          have c1 : ¬ (t.val ≤ p) := by omega
          have hmod : (t.val + 1) % (p + a + 2) = 0 := by rw [ht4]; exact Nat.mod_self _
          have c2 : (t.val + 1) % (p + a + 2) ≤ p := by omega
          rw [dif_neg c1, dif_pos c2]
          have heq1 : (⟨(j1.val + (t.val - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(j1.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [ht4]; congr 1; omega
          have heq2 : (⟨(i1.val + (t.val + 1) % (p + a + 2)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
            apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i1.isLt]
          rw [heq1, heq2]; exact he1.symm

/-! ### Section 2: Master 2-Edge Cross-Cycle Conflict Predicate & Cayley Clique Engine -/

def crossConflict (K L c di dj : ℕ) : Bool :=
  if di == 0 && dj == 0 then false
  else if di == 0 then (dj + 2 == c) || (L - dj + 2 == c)
  else if dj == 0 then (di + 2 == c) || (K - di + 2 == c)
  else (di + dj + 2 == c) || (di + (L - dj) + 2 == c) ||
       ((K - di) + dj + 2 == c) || ((K - di) + (L - dj) + 2 == c)

lemma cycle_of_crossConflict {V : Type*} {G : SimpleGraph V} {K L c : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (i1 i2 : Fin K) (j1 j2 : Fin L)
    (he1 : G.Adj (f1 i1) (f2 j1)) (he2 : G.Adj (f1 i2) (f2 j2))
    (hconf : crossConflict K L c ((i2.val + K - i1.val) % K) ((j2.val + L - j1.val) % L) = true) :
    cycleGraph c ⊑ G := by
  set di := (i2.val + K - i1.val) % K
  set dj := (j2.val + L - j1.val) % L
  have hdi_lt : di < K := Nat.mod_lt _ (by omega)
  have hdj_lt : dj < L := Nat.mod_lt _ (by omega)
  have hi2 : (⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i2 := by
    apply Fin.ext; dsimp [di]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i1.val + (i2.val + K - i1.val) = i2.val + K := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
  have hj2 : (⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j2 := by
    apply Fin.ext; dsimp [dj]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : j1.val + (j2.val + L - j1.val) = j2.val + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j2.isLt]
  unfold crossConflict at hconf
  by_cases h0 : di = 0 ∧ dj = 0
  · simp [h0.1, h0.2] at hconf
  · have hnot0 : (di == 0 && dj == 0) = false := by simp; intro a b; exact h0 ⟨a, b⟩
    simp only [hnot0, Bool.false_eq_true, ↓reduceIte] at hconf
    by_cases hdi0 : di = 0
    · have hdj_pos : 1 ≤ dj := by omega
      have hi_eq : i1 = i2 := by
        rw [← hi2]; apply Fin.ext; simp [hdi0, Nat.mod_eq_of_lt i1.isLt]
      have hnv : f1 i1 ∉ Set.range f2 := Set.disjoint_left.mp hdisj ⟨i1, rfl⟩
      have he2' : G.Adj (f1 i1) (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
        rw [hi_eq, hj2]; exact he2
      simp [hdi0] at hconf
      rcases hconf with rfl | rfl
      · exact cycle_of_ext_cw hL f2 hnv j1 hdj_pos hdj_lt he1 he2'
      · exact cycle_of_ext_ccw hL f2 hnv j1 hdj_pos hdj_lt he1 he2'
    · have hdiF : (di == 0) = false := beq_false_of_ne hdi0
      simp only [hdiF, Bool.false_eq_true, ↓reduceIte] at hconf
      have hdi_pos : 1 ≤ di := by omega
      by_cases hdj0 : dj = 0
      · have hj_eq : j1 = j2 := by
          rw [← hj2]; apply Fin.ext; simp [hdj0, Nat.mod_eq_of_lt j1.isLt]
        have hnv : f2 j1 ∉ Set.range f1 := Set.disjoint_right.mp hdisj ⟨j1, rfl⟩
        have he2' : G.Adj (f2 j1) (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩) := by
          rw [hj_eq, hi2]; exact he2.symm
        simp [hdj0] at hconf
        rcases hconf with rfl | rfl
        · exact cycle_of_ext_cw hK f1 hnv i1 hdi_pos hdi_lt he1.symm he2'
        · exact cycle_of_ext_ccw hK f1 hnv i1 hdi_pos hdi_lt he1.symm he2'
      · have hdj_pos : 1 ≤ dj := by omega
        simp [hdj0] at hconf
        have he2_eq : G.Adj (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩)
            (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
          rw [hi2, hj2]; exact he2
        have hi1_back : (⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) = i1 := by
          apply Fin.ext; rw [← hi2]; dsimp
          rw [Nat.mod_add_mod]
          have : i1.val + di + (K - di) = i1.val + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i1.isLt]
        have hj1_back : (⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j1 := by
          apply Fin.ext; rw [← hj2]; dsimp
          rw [Nat.mod_add_mod]
          have : j1.val + dj + (L - dj) = j1.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
        rcases hconf with ((rfl | rfl) | rfl) | rfl
        · exact cycle_of_two_cross_cw hK hL f1 f2 hdisj i1 j1 hdi_pos hdi_lt hdj_pos hdj_lt he1 he2_eq
        · have he1' : G.Adj (f1 i1) (f2 ⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hj1_back]; exact he1
          have he2' : G.Adj (f1 ⟨(i1.val + di) % K, Nat.mod_lt _ (by omega)⟩) (f2 j2) := by
            rw [hi2]; exact he2
          exact cycle_of_two_cross_opp hK hL f1 f2 hdisj i1 j2 hdi_pos hdi_lt (by omega) (by omega) he1' he2'
        · have he1' : G.Adj (f1 i2) (f2 ⟨(j1.val + dj) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hj2]; exact he2
          have he2' : G.Adj (f1 ⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩) (f2 j1) := by
            rw [hi1_back]; exact he1
          exact cycle_of_two_cross_opp hK hL f1 f2 hdisj i2 j1 (by omega) (by omega) hdj_pos hdj_lt he1' he2'
        · have he2' : G.Adj (f1 ⟨(i2.val + (K - di)) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(j2.val + (L - dj)) % L, Nat.mod_lt _ (by omega)⟩) := by
            rw [hi1_back, hj1_back]; exact he1
          exact cycle_of_two_cross_cw hK hL f1 f2 hdisj i2 j2 (by omega) (by omega) (by omega) (by omega) he2 he2'

lemma cayley_clique_bound {V : Type*} {G : SimpleGraph V} {K L : ℕ}
    (hK : 3 ≤ K) (hL : 3 ≤ L)
    (f1 : Copy (cycleGraph K) G) (f2 : Copy (cycleGraph L) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (Cs : List ℕ) (hno : ∀ c ∈ Cs, ¬ (cycleGraph c ⊑ G))
    (Q : List (ℕ × ℕ))
    (hQ : ∀ idx1 : Fin Q.length, ∀ idx2 : Fin Q.length, idx1 ≠ idx2 →
      let p1 := Q.get idx1
      let p2 := Q.get idx2
      Cs.any (fun c => crossConflict K L c ((p2.1 + K - p1.1 % K) % K) ((p2.2 + L - p1.2 % L) % L)) = true) :
    Q.length * (Finset.univ.filter (fun p : Fin K × Fin L => G.Adj (f1 p.1) (f2 p.2))).card ≤ K * L := by
  let E := Finset.univ.filter (fun p : Fin K × Fin L => G.Adj (f1 p.1) (f2 p.2))
  have hAtMost1 : ∀ a : Fin K, ∀ b : Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(a.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(b.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card ≤ 1 := by
    intro a b
    rw [Finset.card_le_one]
    intro idx1 h1 idx2 h2
    by_contra hne
    rw [Finset.mem_filter] at h1 h2
    have hconf := hQ idx1 idx2 hne
    rw [List.any_eq_true] at hconf
    rcases hconf with ⟨c, hcMem, hcTrue⟩
    set q1 := Q.get idx1
    set q2 := Q.get idx2
    set i1 : Fin K := ⟨(a.val + q1.1) % K, Nat.mod_lt _ (by omega)⟩
    set i2 : Fin K := ⟨(a.val + q2.1) % K, Nat.mod_lt _ (by omega)⟩
    set j1 : Fin L := ⟨(b.val + q1.2) % L, Nat.mod_lt _ (by omega)⟩
    set j2 : Fin L := ⟨(b.val + q2.2) % L, Nat.mod_lt _ (by omega)⟩
    have hdi : (i2.val + K - i1.val) % K = (q2.1 + K - q1.1 % K) % K :=
      mod_sub_shift_eq (by omega) a.val q2.1 q1.1
    have hdj : (j2.val + L - j1.val) % L = (q2.2 + L - q1.2 % L) % L :=
      mod_sub_shift_eq (by omega) b.val q2.2 q1.2
    rw [← hdi, ← hdj] at hcTrue
    exact hno c hcMem (cycle_of_crossConflict hK hL f1 f2 hdisj i1 i2 j1 j2 h1.2 h2.2 hcTrue)
  have hSumLe : ∑ p : Fin K × Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card ≤ K * L := by
    calc ∑ p : Fin K × Fin L,
          (Finset.univ.filter (fun idx : Fin Q.length =>
            let q := Q.get idx
            G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
                  (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card
        ≤ ∑ _p : Fin K × Fin L, 1 := Finset.sum_le_sum (fun p _ => hAtMost1 p.1 p.2)
      _ = K * L := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hEach : ∀ idx : Fin Q.length,
      ∑ p : Fin K × Fin L,
        (if G.Adj (f1 ⟨(p.1.val + (Q.get idx).1) % K, Nat.mod_lt _ (by omega)⟩)
                  (f2 ⟨(p.2.val + (Q.get idx).2) % L, Nat.mod_lt _ (by omega)⟩) then 1 else 0) =
      E.card := by
    intro idx
    let q := Q.get idx
    let eK : Fin K ≃ Fin K :=
      { toFun := fun a => ⟨(a.val + q.1) % K, Nat.mod_lt _ (by omega)⟩
        invFun := fun a => ⟨(a.val + K - q.1 % K) % K, Nat.mod_lt _ (by omega)⟩
        left_inv := fun a => by
          apply Fin.ext; dsimp
          have h1 : (a.val + q.1) % K + K - q.1 % K = ((0 + (a.val + q.1)) % K + K - (0 + q.1) % K) := by simp
          rw [h1, mod_sub_shift_eq (by omega : 0 < K)]
          have hqdiv : q.1 = K * (q.1 / K) + q.1 % K := (Nat.div_add_mod q.1 K).symm
          have hq : q.1 % K < K := Nat.mod_lt _ (by omega)
          have h3 : a.val + q.1 + K - q.1 % K = a.val + K * (q.1 / K) + K := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
        right_inv := fun a => by
          apply Fin.ext; dsimp
          rw [Nat.mod_add_mod]
          have hqdiv : q.1 = K * (q.1 / K) + q.1 % K := (Nat.div_add_mod q.1 K).symm
          have hq : q.1 % K < K := Nat.mod_lt _ (by omega)
          have h3 : a.val + K - q.1 % K + q.1 = a.val + K * (q.1 / K) + K := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt] }
    let eL : Fin L ≃ Fin L :=
      { toFun := fun b => ⟨(b.val + q.2) % L, Nat.mod_lt _ (by omega)⟩
        invFun := fun b => ⟨(b.val + L - q.2 % L) % L, Nat.mod_lt _ (by omega)⟩
        left_inv := fun b => by
          apply Fin.ext; dsimp
          have h1 : (b.val + q.2) % L + L - q.2 % L = ((0 + (b.val + q.2)) % L + L - (0 + q.2) % L) := by simp
          rw [h1, mod_sub_shift_eq (by omega : 0 < L)]
          have hqdiv : q.2 = L * (q.2 / L) + q.2 % L := (Nat.div_add_mod q.2 L).symm
          have hq : q.2 % L < L := Nat.mod_lt _ (by omega)
          have h3 : b.val + q.2 + L - q.2 % L = b.val + L * (q.2 / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        right_inv := fun b => by
          apply Fin.ext; dsimp
          rw [Nat.mod_add_mod]
          have hqdiv : q.2 = L * (q.2 / L) + q.2 % L := (Nat.div_add_mod q.2 L).symm
          have hq : q.2 % L < L := Nat.mod_lt _ (by omega)
          have h3 : b.val + L - q.2 % L + q.2 = b.val + L * (q.2 / L) + L := by omega
          rw [h3, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt] }
    let eKL : Fin K × Fin L ≃ Fin K × Fin L := Equiv.prodCongr eK eL
    have hbi := Equiv.sum_comp eKL (fun p : Fin K × Fin L => if G.Adj (f1 p.1) (f2 p.2) then 1 else 0)
    rw [Finset.card_filter]
    exact hbi
  have hSwap : ∑ p : Fin K × Fin L,
      (Finset.univ.filter (fun idx : Fin Q.length =>
        let q := Q.get idx
        G.Adj (f1 ⟨(p.1.val + q.1) % K, Nat.mod_lt _ (by omega)⟩)
              (f2 ⟨(p.2.val + q.2) % L, Nat.mod_lt _ (by omega)⟩))).card =
      Q.length * E.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun idx _ => hEach idx)]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [hSwap] at hSumLe
  exact hSumLe

/-! ### Section 3: All 13 Cayley Clique Cross-Edge Bounds -/

lemma cross_C11_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 30 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (2, 5), (5, 9), (7, 3)] (by decide)
  dsimp at h; omega

lemma cross_C11_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 11) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 11 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 35 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (2, 5), (4, 10), (6, 2)] (by decide)
  dsimp at h; omega

lemma cross_C13_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 13) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 13 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 33 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (1, 6), (4, 10), (6, 2), (9, 8)] (by decide)
  dsimp at h; omega

lemma cross_C10_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 10) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 10 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 27 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (3, 0), (3, 4)] (by decide)
  dsimp at h; omega

lemma cross_C6_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 16 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (1, 2), (1, 6)] (by decide)
  dsimp at h; omega

lemma cross_C7_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 9 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 2), (5, 9)] (by decide)
  dsimp at h; omega

lemma cross_C8_C11 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 11) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2)) (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 11 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 22 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9]
    (by intro c hc; simp at hc; subst hc; exact hno9)
    [(0, 0), (1, 5), (2, 10), (3, 4)] (by decide)
  dsimp at h; omega

lemma cross_C6_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 15 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 2), (1, 6), (2, 10)] (by decide)
  dsimp at h; omega

lemma cross_C7_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 8 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 1), (1, 7), (2, 2), (2, 8), (3, 9), (4, 10), (5, 11), (6, 5), (6, 12)] (by decide)
  dsimp at h; omega

lemma cross_C8_C13 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 13) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 13 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 26 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl; exact hno9; exact hno11)
    [(0, 0), (0, 4), (1, 2), (1, 6)] (by decide)
  dsimp at h; omega

lemma cross_C6_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 6) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 6 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 15 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 2), (1, 6), (1, 10)] (by decide)
  dsimp at h; omega

lemma cross_C7_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 7) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 8 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 1), (1, 5), (1, 9), (2, 2), (2, 6), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14)]
    (by decide)
  dsimp at h; omega

lemma cross_C8_C15 {V : Type*} {G : SimpleGraph V}
    (f1 : Copy (cycleGraph 8) G) (f2 : Copy (cycleGraph 15) G)
    (hdisj : Disjoint (Set.range f1) (Set.range f2))
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) (hno11 : ¬ (cycleGraph 11 ⊑ G)) (hno13 : ¬ (cycleGraph 13 ⊑ G)) :
    (Finset.univ.filter (fun p : Fin 8 × Fin 15 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 20 := by
  have h := cayley_clique_bound (by omega) (by omega) f1 f2 hdisj [9, 11, 13]
    (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl; exact hno9; exact hno11; exact hno13)
    [(0, 0), (0, 4), (0, 8), (1, 0), (1, 4), (1, 8)] (by decide)
  dsimp at h; omega

end N9CyclicLeaf

/-!
# Extended Cyclic Bounds for `n = 9` (`R_3(C_9) <= 33`)

Builds on `CyclicN9` to prove:
1. Minimal odd cycle external degree bounds:
   - `ext_deg_min_ge15`: unified 3-clique proof (`{1, 5, L-3}`, `{2, L-2}`, `{3, L-5, L-1}`)
     proving `deg_O(v) <= 4` for ALL minimal odd cycles `L >= 15`.
   - `ext_deg_min_13`: `deg_O(v) <= 4` for minimal `L = 13`.
   - `ext_deg_min_ge13`: combined `deg_O(v) <= 4` for ALL minimal odd cycles `L >= 13`.
   - `ext_deg_C11_le_5`: `deg_O(v) <= 5` for `L = 11`.
-/

namespace N9CyclicLeaf

open SimpleGraph Finset
open Classical

/-! ### Section 1: External Degree Bounds to Minimal Odd Cycles -/

/-- For any odd cycle `f` of length `L >= 11` with no odd cycles in `[9, L)` and any `v ∉ range f`,
no two neighbors of `v` on `f` have an odd arc of length in `[7, L - 4]` (nor even arc with odd
complement in `[7, L - 4]`). -/
lemma ext_no_odd_arc {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 11 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i)) (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    (Odd a → a ≤ 5 ∨ a = L - 2) ∧ (Even a → L - a ≤ 5 ∨ a = 2) := by
  constructor
  · intro haOdd
    by_contra hnot
    push Not at hnot
    have ha7 : 7 ≤ a := by rcases haOdd with ⟨m, hm⟩; omega
    have hcOdd : Odd (a + 2) := by rcases haOdd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hcLt : a + 2 < L := by rcases hOdd with ⟨k, hk⟩; rcases haOdd with ⟨m, hm⟩; omega
    exact hmin (a + 2) (by omega) hcLt hcOdd (cycle_of_ext_cw (by omega) f hv i ha1 haL h1 h2)
  · intro haEven
    by_contra hnot
    push Not at hnot
    have hbOdd : Odd (L - a) := by
      rcases hOdd with ⟨k, hk⟩; rcases haEven with ⟨m, hm⟩; exact ⟨k - m, by omega⟩
    have hb7 : 7 ≤ L - a := by rcases hbOdd with ⟨m, hm⟩; omega
    have hcOdd : Odd (L - a + 2) := by rcases hbOdd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hcLt : L - a + 2 < L := by rcases haEven with ⟨m, hm⟩; omega
    exact hmin (L - a + 2) (by omega) hcLt hcOdd (cycle_of_ext_ccw (by omega) f hv i ha1 haL h1 h2)

/-- Unified 3-clique proof: for EVERY minimal odd cycle of length `L >= 15`, every external vertex
has at most `4` neighbors on `O`!
Shifting `x0 ∈ S` to `0`, every offset `t ∈ T` lies in `{0, 1, 2, 3, 5, L-5, L-3, L-2, L-1}`,
which partitions into `{0}`, `K1 = {1, 5, L-3}`, `K2 = {2, L-2}`, `K3 = {3, L-5, L-1}`
(each clique has pairwise even differences in `{4, 8}`, giving forbidden odd cycles `L - 2` or `L - 6`). -/
lemma ext_deg_min_ge15 {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 15 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 := by
  set S := Finset.univ.filter (fun i : Fin L => G.Adj v (f i))
  by_cases hEmpty : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hEmpty
    have hx0_adj : G.Adj v (f x0) := (Finset.mem_filter.mp hx0).2
    let shift : Fin L → Fin L := fun i => ⟨(i.val + L - x0.val) % L, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro i1 i2 hEq
      have hmod : (i1.val + L - x0.val) % L = (i2.val + L - x0.val) % L := congrArg Fin.val hEq
      have h1 : (L - x0.val + i1.val) % L = (L - x0.val + i2.val) % L := by
        have e1 : L - x0.val + i1.val = i1.val + L - x0.val := by omega
        have e2 : L - x0.val + i2.val = i2.val + L - x0.val := by omega
        rw [e1, e2]; exact hmod
      by_cases hx0z : x0.val = 0
      · rw [hx0z, Nat.sub_zero, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] at h1
        exact Fin.ext h1
      · exact Fin.ext (mod_add_cancel (by omega : L - x0.val < L) i1.isLt i2.isLt h1)
    let T := S.image shift
    have hcard : T.card = S.card := Finset.card_image_of_injective S hshift_inj
    have hT_adj : ∀ t ∈ T, G.Adj v (f ⟨(x0.val + t.val) % L, Nat.mod_lt _ (by omega)⟩) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have heq : (⟨(x0.val + (i.val + L - x0.val) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + (i.val + L - x0.val) = i.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [heq]; exact (Finset.mem_filter.mp hi).2
    have hT_mem : ∀ t ∈ T,
        t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨
        t.val = L - 5 ∨ t.val = L - 3 ∨ t.val = L - 2 ∨ t.val = L - 1 := by
      intro t ht
      by_cases ht0 : t.val = 0
      · left; exact ht0
      · right
        have hres := ext_no_odd_arc (by omega) hOdd f hmin hv x0 (by omega) t.isLt hx0_adj (hT_adj t ht)
        rcases Nat.even_or_odd t.val with hEv | hOd
        · rcases hres.2 hEv with hle | heq
          · rcases hEv with ⟨m, hm⟩; rcases hOdd with ⟨k, hk⟩; omega
          · omega
        · rcases hres.1 hOd with hle | heq
          · rcases hOd with ⟨m, hm⟩; omega
          · omega
    -- No two elements of T can be at clockwise distance 4 or 8 (giving forbidden odd cycles L-2 or L-6):
    have hNoDist48 : ∀ t1 ∈ T, ∀ t2 ∈ T,
        (t2.val + L - t1.val) % L ≠ 4 ∧ (t2.val + L - t1.val) % L ≠ 8 := by
      intro t1 ht1 t2 ht2
      set d := (t2.val + L - t1.val) % L
      have hadj1 := hT_adj t1 ht1
      have hadj2 := hT_adj t2 ht2
      have hidx : (⟨((x0.val + t1.val) % L + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(x0.val + t2.val) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [d]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + t1.val + (t2.val + L - t1.val) = x0.val + t2.val + L := by omega
        rw [this, Nat.add_mod_right]
      have hadj2' : G.Adj v (f ⟨((x0.val + t1.val) % L + d) % L, Nat.mod_lt _ (by omega)⟩) := by
        rw [hidx]; exact hadj2
      constructor
      · intro hd4
        have hres := (ext_no_odd_arc (by omega) hOdd f hmin hv
          ⟨(x0.val + t1.val) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2').2 ⟨2, by omega⟩
        omega
      · intro hd8
        have hres := (ext_no_odd_arc (by omega) hOdd f hmin hv
          ⟨(x0.val + t1.val) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2').2 ⟨4, by omega⟩
        omega
    let p0 : Fin L := ⟨0, by omega⟩
    let K1 : Finset (Fin L) := T.filter (fun t => t.val = 1 ∨ t.val = 5 ∨ t.val = L - 3)
    let K2 : Finset (Fin L) := T.filter (fun t => t.val = 2 ∨ t.val = L - 2)
    let K3 : Finset (Fin L) := T.filter (fun t => t.val = 3 ∨ t.val = L - 5 ∨ t.val = L - 1)
    have hTsub : T ⊆ ({p0} : Finset (Fin L)) ∪ K1 ∪ K2 ∪ K3 := by
      intro t ht
      rcases hT_mem t ht with h | h | h | h | h | h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_singleton.mpr (Fin.ext h))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inl h)⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inl h)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inr h)⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, Or.inr h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr (Or.inr h)⟩)
    have hK1 : K1.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 5 + L - 1 = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 1 + L - (L - 3) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 5 + L - 1 = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
      · exfalso; apply h2.2; rw [ha', hb']; rw [(by omega : 5 + L - (L - 3) = 8), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 1 + L - (L - 3) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.2; rw [ha', hb']; rw [(by omega : 5 + L - (L - 3) = 8), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hK2 : K2.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 2 + L - (L - 2) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 2 + L - (L - 2) = 4), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hK3 : K3.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      have haT := (Finset.mem_filter.mp ha).1
      have hbT := (Finset.mem_filter.mp hb).1
      have h1 := hNoDist48 a haT b hbT
      have h2 := hNoDist48 b hbT a haT
      rcases (Finset.mem_filter.mp ha).2 with ha' | ha' | ha' <;>
        rcases (Finset.mem_filter.mp hb).2 with hb' | hb' | hb'
      · exact Fin.ext (by omega)
      · exfalso; apply h2.2; rw [ha', hb']; rw [(by omega : 3 + L - (L - 5) = 8), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : 3 + L - (L - 1) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.2; rw [ha', hb']; rw [(by omega : 3 + L - (L - 5) = 8), Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : L - 1 + L - (L - 5) = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h1.1; rw [ha', hb']; rw [(by omega : 3 + L - (L - 1) = 4), Nat.mod_eq_of_lt (by omega)]
      · exfalso; apply h2.1; rw [ha', hb']; rw [(by omega : L - 1 + L - (L - 5) = 4 + L), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Fin.ext (by omega)
    have hTle : T.card ≤ 1 + K1.card + K2.card + K3.card := by
      calc T.card ≤ (({p0} : Finset (Fin L)) ∪ K1 ∪ K2 ∪ K3).card := Finset.card_le_card hTsub
        _ ≤ (({p0} : Finset (Fin L)) ∪ K1 ∪ K2).card + K3.card := Finset.card_union_le _ _
        _ ≤ (({p0} : Finset (Fin L)) ∪ K1).card + K2.card + K3.card := by linarith [Finset.card_union_le ({p0} ∪ K1) K2]
        _ ≤ ({p0} : Finset (Fin L)).card + K1.card + K2.card + K3.card := by linarith [Finset.card_union_le {p0} K1]
        _ = 1 + K1.card + K2.card + K3.card := by simp
    omega
  · have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    omega

/-- `L = 13`: instant 4-case partition on `10 ∈ T, 11 ∈ T` (zero `fin_cases` timeouts!). -/
lemma ext_deg_min_13 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 13) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < 13 → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 4 := by
  set S := Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))
  by_cases hEmpty : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hEmpty
    let shift : Fin 13 → Fin 13 := fun i => ⟨(i.val + 13 - x0.val) % 13, Nat.mod_lt _ (by omega)⟩
    have hshift_inj : Function.Injective shift := by
      intro i1 i2 hEq
      have hmod : (i1.val + 13 - x0.val) % 13 = (i2.val + 13 - x0.val) % 13 := congrArg Fin.val hEq
      have h1 : (13 - x0.val + i1.val) % 13 = (13 - x0.val + i2.val) % 13 := by
        have e1 : 13 - x0.val + i1.val = i1.val + 13 - x0.val := by omega
        have e2 : 13 - x0.val + i2.val = i2.val + 13 - x0.val := by omega
        rw [e1, e2]; exact hmod
      by_cases hx0z : x0.val = 0
      · rw [hx0z, Nat.sub_zero, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] at h1
        exact Fin.ext h1
      · exact Fin.ext (mod_add_cancel (by omega : 13 - x0.val < 13) i1.isLt i2.isLt h1)
    let T := S.image shift
    have hcard : T.card = S.card := Finset.card_image_of_injective S hshift_inj
    have hT_adj : ∀ t ∈ T, G.Adj v (f ⟨(x0.val + t.val) % 13, Nat.mod_lt _ (by omega)⟩) := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have heq : (⟨(x0.val + (i.val + 13 - x0.val) % 13) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = i := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + (i.val + 13 - x0.val) = i.val + 13 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [heq]; exact (Finset.mem_filter.mp hi).2
    have hForb : ∀ t1 ∈ T, ∀ t2 ∈ T,
        let d := (t2.val + 13 - t1.val) % 13
        d ≠ 4 ∧ d ≠ 6 ∧ d ≠ 7 ∧ d ≠ 9 := by
      intro t1 ht1 t2 ht2
      set d := (t2.val + 13 - t1.val) % 13
      have hadj1 := hT_adj t1 ht1
      have hadj2 := hT_adj t2 ht2
      have hidx : (⟨((x0.val + t1.val) % 13 + d) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) =
          ⟨(x0.val + t2.val) % 13, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [d]; rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x0.val + t1.val + (t2.val + 13 - t1.val) = x0.val + t2.val + 13 := by omega
        rw [this, Nat.add_mod_right]
      have hadj2' : G.Adj v (f ⟨((x0.val + t1.val) % 13 + d) % 13, Nat.mod_lt _ (by omega)⟩) := by
        rw [hidx]; exact hadj2
      have h0 : ¬ (d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 9) := by
        intro hbad
        have hres := ext_no_odd_arc (by omega) ⟨6, rfl⟩ f hmin hv
          ⟨(x0.val + t1.val) % 13, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hadj1 hadj2'
        rcases hbad with h | h | h | h
        · have := hres.2 ⟨2, by omega⟩; omega
        · have := hres.2 ⟨3, by omega⟩; omega
        · have := hres.1 ⟨3, by omega⟩; omega
        · have := hres.1 ⟨4, by omega⟩; omega
      tauto
    have h0inT : (0 : Fin 13) ∈ T := by
      refine Finset.mem_image.mpr ⟨x0, hx0, ?_⟩
      apply Fin.ext; dsimp [shift]
      have : x0.val + 13 - x0.val = 13 := by omega
      rw [this]
    have hPair : ∀ a b : Fin 13, ((b.val + 13 - a.val) % 13 = 4 ∨ (b.val + 13 - a.val) % 13 = 6 ∨
        (b.val + 13 - a.val) % 13 = 7 ∨ (b.val + 13 - a.val) % 13 = 9) → (T.filter (fun t => t = a ∨ t = b)).card ≤ 1 := by
      intro a b hab
      rw [Finset.card_le_one]; intro x hx y hy
      have hxT := (Finset.mem_filter.mp hx).1
      have hyT := (Finset.mem_filter.mp hy).1
      have h1 := hForb x hxT y hyT
      have h2 := hForb y hyT x hxT
      rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> rcases (Finset.mem_filter.mp hy).2 with rfl | rfl
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    have hno4 : (4 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 4 h; simp at this
    have hno6 : (6 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 6 h; simp at this
    have hno7 : (7 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 7 h; simp at this
    have hno9 : (9 : Fin 13) ∉ T := fun h => by have := hForb 0 h0inT 9 h; simp at this
    have hT_vals : ∀ t ∈ T, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 8 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by
      intro t ht
      have hlt := t.isLt
      have h4 : t.val ≠ 4 := fun h => hno4 (by convert ht; exact Fin.ext h.symm)
      have h6 : t.val ≠ 6 := fun h => hno6 (by convert ht; exact Fin.ext h.symm)
      have h7 : t.val ≠ 7 := fun h => hno7 (by convert ht; exact Fin.ext h.symm)
      have h9 : t.val ≠ 9 := fun h => hno9 (by convert ht; exact Fin.ext h.symm)
      have : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨
             t.val = 8 ∨ t.val = 10 ∨ t.val = 11 ∨ t.val = 12 := by omega
      rcases this with h | h | h | h | h | h | h | h | h <;> simp [Fin.ext_iff, h]
    by_cases h10 : (10 : Fin 13) ∈ T
    · have hno1 : (1 : Fin 13) ∉ T := fun h => by have := hForb 10 h10 1 h; simp at this
      have hno3 : (3 : Fin 13) ∉ T := fun h => by have := hForb 10 h10 3 h; simp at this
      by_cases h11 : (11 : Fin 13) ∈ T
      · have hno2 : (2 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 2 h; simp at this
        have hno5 : (5 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 5 h; simp at this
        have hsub : T ⊆ ({0, 10, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 8 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (hno1 ht)
          · exact False.elim (hno2 ht)
          · exact False.elim (hno3 ht)
          · exact False.elim (hno5 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · simp
          · simp
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp := hPair 8 12 (by decide)
        have h3 : ({0, 10, 11} : Finset (Fin 13)).card ≤ 3 := by decide
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le ({0, 10, 11} : Finset (Fin 13)) (T.filter (fun t => t = 8 ∨ t = 12))
        omega
      · have hsub : T ⊆ ({0, 10} : Finset (Fin 13)) ∪ T.filter (fun t => t = 2 ∨ t = 8) ∪ T.filter (fun t => t = 5 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (hno1 ht)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact False.elim (hno3 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · simp
          · exact False.elim (h11 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 2 8 (by decide)
        have hp2 := hPair 5 12 (by decide)
        have h2 : ({0, 10} : Finset (Fin 13)).card ≤ 2 := by decide
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0, 10} : Finset (Fin 13)) ∪ T.filter (fun t => t = 2 ∨ t = 8)) (T.filter (fun t => t = 5 ∨ t = 12))
        have hu2 := Finset.card_union_le ({0, 10} : Finset (Fin 13)) (T.filter (fun t => t = 2 ∨ t = 8))
        omega
    · by_cases h11 : (11 : Fin 13) ∈ T
      · have hno2 : (2 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 2 h; simp at this
        have hno5 : (5 : Fin 13) ∉ T := fun h => by have := hForb 11 h11 5 h; simp at this
        have hsub : T ⊆ ({0, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 8) ∪ T.filter (fun t => t = 3 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact False.elim (hno2 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact False.elim (hno5 ht)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · exact False.elim (h10 ht)
          · simp
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 1 8 (by decide)
        have hp2 := hPair 3 12 (by decide)
        have h2 : ({0, 11} : Finset (Fin 13)).card ≤ 2 := by decide
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0, 11} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 8)) (T.filter (fun t => t = 3 ∨ t = 12))
        have hu2 := Finset.card_union_le ({0, 11} : Finset (Fin 13)) (T.filter (fun t => t = 1 ∨ t = 8))
        omega
      · have hsub : T ⊆ ({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5) ∪
            T.filter (fun t => t = 2 ∨ t = 8) ∪ T.filter (fun t => t = 3 ∨ t = 12) := by
          intro t ht
          rcases hT_vals t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩))
          · exact False.elim (h10 ht)
          · exact False.elim (h11 ht)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, Or.inr rfl⟩)
        have hp1 := hPair 1 5 (by decide)
        have hp2 := hPair 2 8 (by decide)
        have hp3 := hPair 3 12 (by decide)
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le (({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5) ∪ T.filter (fun t => t = 2 ∨ t = 8)) (T.filter (fun t => t = 3 ∨ t = 12))
        have hu2 := Finset.card_union_le (({0} : Finset (Fin 13)) ∪ T.filter (fun t => t = 1 ∨ t = 5)) (T.filter (fun t => t = 2 ∨ t = 8))
        have hu3 := Finset.card_union_le ({0} : Finset (Fin 13)) (T.filter (fun t => t = 1 ∨ t = 5))
        simp only [Finset.card_singleton] at hu3
        omega
  · have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    omega

/-- Unified minimal odd cycle external degree bound: `deg_O(v) <= 4` for ALL `L >= 13`. -/
lemma ext_deg_min_ge13 {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 13 ≤ L) (hOdd : Odd L)
    (f : Copy (cycleGraph L) G)
    (hmin : ∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ 4 := by
  by_cases h13 : L = 13
  · subst h13; exact ext_deg_min_13 f hmin hv
  · have h15 : 15 ≤ L := by rcases hOdd with ⟨k, hk⟩; omega
    exact ext_deg_min_ge15 h15 hOdd f hmin hv

/-- On `C_11`, every external vertex `v ∉ range f` has at most `5` neighbors. -/
lemma ext_deg_C11_le_5 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 5 := by
  set S := Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))
  have hPair : ∀ i : Fin 11,
      (if i ∈ S then 1 else 0) + (if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0) ≤ 1 := by
    intro i
    by_cases h1 : i ∈ S
    · by_cases h2 : (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S
      · exfalso
        exact hno9 (cycle_of_ext_ccw (by omega) f hv i (by omega) (by omega)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
      · simp [h1, h2]
    · simp [h1]; split_ifs <;> omega
  have hSum : ∑ i : Fin 11,
      ((if i ∈ S then 1 else 0) + (if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0)) ≤ 11 := by
    calc _ ≤ ∑ _i : Fin 11, 1 := Finset.sum_le_sum (fun i _ => hPair i)
      _ = 11 := by simp
  rw [Finset.sum_add_distrib] at hSum
  let e4 : Fin 11 ≃ Fin 11 :=
    { toFun := fun i => ⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + 7) % 11, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
        have h : i.val + 4 + 7 = i.val + 11 := by omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
        have h : i.val + 7 + 4 = i.val + 11 := by omega
        rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  have hshift := Equiv.sum_comp e4 (fun i : Fin 11 => if i ∈ S then 1 else 0)
  have hS1 : (∑ i : Fin 11, if i ∈ S then 1 else 0) = S.card := by simp
  have hS2 : (∑ i : Fin 11, if (⟨(i.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S then 1 else 0) = S.card := by
    rw [← hS1]; exact hshift
  omega

end N9CyclicLeaf

/-!
# Leaf Proof for `n = 9`, `H2.R1.H3.R1.H1` (AsymDFLY Bipartite Block Bound Against `C_13`)
-/

namespace N9Case1Bip13

open SimpleGraph Finset N9CyclicLeaf GraphLib
open Classical

def bipBound13 (m : ℕ) : ℕ :=
  match m with
  | 14 => 90
  | 15 => 98
  | 16 => 107
  | 17 => 116
  | 18 => 125
  | 19 => 134
  | 20 => 144
  | _ => 200

/-! ### Section 1: Cycle Builder From an External Path + Two Cross Edges to `C_L` -/

lemma cycle_of_ext_path_cw {V : Type*} {G : SimpleGraph V} {L l a : ℕ}
    (hL : 3 ≤ L) (hl : 1 ≤ l) (ha1 : 1 ≤ a) (haL : a < L)
    (f : Copy (cycleGraph L) G)
    (q : Fin (l + 1) → V) (hqinj : Function.Injective q)
    (hqadj : ∀ t : Fin l, G.Adj (q t.castSucc) (q t.succ))
    (hqdisj : ∀ t : Fin (l + 1), q t ∉ Set.range f)
    (i : Fin L) (h0 : G.Adj (q 0) (f i))
    (h1 : G.Adj (q (Fin.last l)) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (l + 2 + a) ⊑ G := by
  let xs : Fin (l + 2 + a) → V := fun t =>
    if h : t.val ≤ l then q ⟨t.val, by omega⟩
    else f ⟨(i.val + (l + 1 + a - t.val)) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with h1le h2le h2le'
    · exact Fin.ext (Fin.mk.inj (hqinj hEq))
    · exact False.elim (hqdisj _ ⟨_, hEq.symm⟩)
    · exact False.elim (hqdisj _ ⟨_, hEq⟩)
    · have hmod := congrArg Fin.val (f.injective hEq)
      have hv := mod_add_cancel i.isLt (by omega : l + 1 + a - t1.val < L) (by omega : l + 1 + a - t2.val < L) hmod
      exact Fin.ext (by omega)
  · intro t
    dsimp only [xs]
    by_cases ht_lt : t.val < l
    · have hmod : (t.val + 1) % (l + 2 + a) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [show t.val ≤ l by omega, ↓reduceDIte, hmod, show t.val + 1 ≤ l by omega]
      exact hqadj ⟨t.val, ht_lt⟩
    · by_cases ht_eq : t.val = l
      · have hmod : (t.val + 1) % (l + 2 + a) = l + 1 := by rw [ht_eq]; exact Nat.mod_eq_of_lt (by omega)
        simp only [show t.val ≤ l by omega, ↓reduceDIte, hmod, show ¬ (l + 1) ≤ l by omega]
        have heq1 : (⟨t.val, by omega⟩ : Fin (l + 1)) = Fin.last l := Fin.ext (by simp [ht_eq])
        have heq2 : (⟨(i.val + (l + 1 + a - (l + 1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by apply Fin.ext; dsimp; congr 1; omega
        rw [heq1, heq2]; exact h1
      · by_cases ht_last : t.val = l + 1 + a
        · have hmod : (t.val + 1) % (l + 2 + a) = 0 := by
            have : t.val + 1 = l + 2 + a := by omega
            rw [this, Nat.mod_self]
          simp only [show ¬ t.val ≤ l by omega, ↓reduceDIte, hmod, Nat.zero_le]
          have heq1 : (⟨(i.val + (l + 1 + a - t.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
            apply Fin.ext; dsimp; rw [ht_last, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
          rw [heq1]; exact h0.symm
        · have hmod : (t.val + 1) % (l + 2 + a) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [show ¬ t.val ≤ l by omega, ↓reduceDIte, hmod, show ¬ (t.val + 1) ≤ l by omega]
          have hst := copy_adj_step hL f ⟨(i.val + (l + 1 + a - (t.val + 1))) % L, Nat.mod_lt _ (by omega)⟩
          have heq : (⟨((i.val + (l + 1 + a - (t.val + 1))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(i.val + (l + 1 + a - t.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; rw [mod_add_step_eq]; congr 1; omega
          rw [← heq]; exact hst.symm

lemma cycle_of_ext_path_ccw {V : Type*} {G : SimpleGraph V} {L l a : ℕ}
    (hL : 3 ≤ L) (hl : 1 ≤ l) (ha1 : 1 ≤ a) (haL : a < L)
    (f : Copy (cycleGraph L) G)
    (q : Fin (l + 1) → V) (hqinj : Function.Injective q)
    (hqadj : ∀ t : Fin l, G.Adj (q t.castSucc) (q t.succ))
    (hqdisj : ∀ t : Fin (l + 1), q t ∉ Set.range f)
    (i : Fin L) (h0 : G.Adj (q 0) (f i))
    (h1 : G.Adj (q (Fin.last l)) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (l + 2 + (L - a)) ⊑ G := by
  let qrev : Fin (l + 1) → V := fun t => q ⟨l - t.val, by omega⟩
  have hrev_inj : Function.Injective qrev := by
    intro a1 a2 hEq; have := Fin.mk.inj (hqinj hEq); exact Fin.ext (by omega)
  have hrev_adj : ∀ t : Fin l, G.Adj (qrev t.castSucc) (qrev t.succ) := by
    intro t
    have hst := hqadj ⟨l - 1 - t.val, by omega⟩
    have e1 : (⟨l - 1 - t.val, by omega⟩ : Fin l).succ = ⟨l - t.castSucc.val, by omega⟩ := Fin.ext (by dsimp; omega)
    have e2 : (⟨l - 1 - t.val, by omega⟩ : Fin l).castSucc = ⟨l - t.succ.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [e1, e2] at hst; exact hst.symm
  have hrev_disj : ∀ t : Fin (l + 1), qrev t ∉ Set.range f := fun t => hqdisj _
  have h0' : G.Adj (qrev 0) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩) := by
    have : qrev 0 = q (Fin.last l) := by dsimp [qrev]; congr 1
    rw [this]; exact h1
  have h1' : G.Adj (qrev (Fin.last l)) (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have e1 : qrev (Fin.last l) = q 0 := by dsimp [qrev]; simp
    have e2 : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp; rw [Nat.mod_add_mod, (by omega : i.val + a + (L - a) = i.val + L), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [e1, e2]; exact h0
  exact cycle_of_ext_path_cw hL hl (by omega) (by omega) f qrev hrev_inj hrev_adj hrev_disj
    ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ h0' h1'

/-! ### Section 2: `C_5`-Conflict Proof of `deg_{C_13}(u) <= 2` When Paths `{2, 4, 6}` Exist -/

lemma deg_C13_le_2_of_paths246 {V : Type*} {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (h11 : ¬ (cycleGraph 11 ⊑ G))
    (f : Copy (cycleGraph 13) G)
    {u v : V} (hu : u ∉ Set.range f) (_hv : v ∉ Set.range f)
    (hp2 : HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, _hv⟩ 2)
    (hp4 : HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, _hv⟩ 4)
    (hp6 : HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, _hv⟩ 6)
    (y0 : Fin 13) (hy0 : G.Adj v (f y0)) :
    (Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))).card ≤ 2 := by
  have hNoDist : ∀ (l a : ℕ), 1 ≤ l → 1 ≤ a → a < 13 →
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, _hv⟩ l →
      (l + 2 + a = 9 ∨ l + 2 + a = 11 ∨ l + 2 + (13 - a) = 9 ∨ l + 2 + (13 - a) = 11) →
      ¬ G.Adj u (f ⟨(y0.val + a) % 13, Nat.mod_lt _ (by omega)⟩) := by
    intro l a hl ha1 ha13 hp hlen hux
    obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath hp
    let q' : Fin (l + 1) → V := fun t => (q t).1
    have hq'inj : Function.Injective q' := fun a1 a2 h => hqinj (Subtype.ext h)
    have hq'disj : ∀ t, q' t ∉ Set.range f := fun t => (q t).2
    have hq'0 : G.Adj (q' 0) (f ⟨(y0.val + a) % 13, Nat.mod_lt _ (by omega)⟩) := by
      have : q' 0 = u := congrArg Subtype.val hq0
      rw [this]; exact hux
    have hq'l : G.Adj (q' (Fin.last l)) (f y0) := by
      have : q' (Fin.last l) = v := congrArg Subtype.val hql
      rw [this]; exact hy0
    let x : Fin 13 := ⟨(y0.val + a) % 13, Nat.mod_lt _ (by omega)⟩
    have hy_eq : (⟨(x.val + (13 - a)) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = y0 := by
      apply Fin.ext; dsimp [x]
      rw [Nat.mod_add_mod, (by omega : y0.val + a + (13 - a) = y0.val + 13), Nat.add_mod_right, Nat.mod_eq_of_lt y0.isLt]
    have hq'l' : G.Adj (q' (Fin.last l)) (f ⟨(x.val + (13 - a)) % 13, Nat.mod_lt _ (by omega)⟩) := by
      rw [hy_eq]; exact hq'l
    rcases hlen with h | h | h | h
    · have hc := cycle_of_ext_path_ccw (by omega) hl (by omega : 1 ≤ 13 - a) (by omega) f q' hq'inj hqadj hq'disj x hq'0 hq'l'
      have heq : l + 2 + (13 - (13 - a)) = 9 := by omega
      rw [heq] at hc; exact h9 hc
    · have hc := cycle_of_ext_path_ccw (by omega) hl (by omega : 1 ≤ 13 - a) (by omega) f q' hq'inj hqadj hq'disj x hq'0 hq'l'
      have heq : l + 2 + (13 - (13 - a)) = 11 := by omega
      rw [heq] at hc; exact h11 hc
    · have hc := cycle_of_ext_path_cw (by omega) hl (by omega : 1 ≤ 13 - a) (by omega) f q' hq'inj hqadj hq'disj x hq'0 hq'l'
      rw [h] at hc; exact h9 hc
    · have hc := cycle_of_ext_path_cw (by omega) hl (by omega : 1 ≤ 13 - a) (by omega) f q' hq'inj hqadj hq'disj x hq'0 hq'l'
      rw [h] at hc; exact h11 hc
  let sh (k : ℕ) : Fin 13 := ⟨(y0.val + k) % 13, Nat.mod_lt _ (by omega)⟩
  let S := Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))
  have hsub5 : S ⊆ {sh 0, sh 2, sh 4, sh 9, sh 11} := by
    intro x hx
    have hux := (Finset.mem_filter.mp hx).2
    set a := (x.val + 13 - y0.val) % 13
    have ha_lt : a < 13 := Nat.mod_lt _ (by omega)
    have hx_eq : x = sh a := by
      apply Fin.ext; dsimp [sh, a]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : y0.val + (x.val + 13 - y0.val) = x.val + 13),
          Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    have hux' : G.Adj u (f (sh a)) := hx_eq ▸ hux
    have hcases : a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 9 ∨ a = 11 ∨
        a = 1 ∨ a = 12 ∨ a = 3 ∨ a = 10 ∨ a = 5 ∨ a = 8 ∨ a = 6 ∨ a = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [hx_eq, h]; simp
    · rw [hx_eq, h]; simp
    · rw [hx_eq, h]; simp
    · rw [hx_eq, h]; simp
    · rw [hx_eq, h]; simp
    · exact False.elim (hNoDist 6 1 (by omega) (by omega) (by omega) hp6 (Or.inl rfl) (h ▸ hux'))
    · exact False.elim (hNoDist 6 12 (by omega) (by omega) (by omega) hp6 (Or.inr (Or.inr (Or.inl rfl))) (h ▸ hux'))
    · exact False.elim (hNoDist 4 3 (by omega) (by omega) (by omega) hp4 (Or.inl rfl) (h ▸ hux'))
    · exact False.elim (hNoDist 4 10 (by omega) (by omega) (by omega) hp4 (Or.inr (Or.inr (Or.inl rfl))) (h ▸ hux'))
    · exact False.elim (hNoDist 2 5 (by omega) (by omega) (by omega) hp2 (Or.inl rfl) (h ▸ hux'))
    · exact False.elim (hNoDist 2 8 (by omega) (by omega) (by omega) hp2 (Or.inr (Or.inr (Or.inl rfl))) (h ▸ hux'))
    · exact False.elim (hNoDist 2 6 (by omega) (by omega) (by omega) hp2 (Or.inr (Or.inr (Or.inr rfl))) (h ▸ hux'))
    · exact False.elim (hNoDist 2 7 (by omega) (by omega) (by omega) hp2 (Or.inr (Or.inl rfl)) (h ▸ hux'))
  have hno4 : ∀ k : ℕ, ¬ (sh k ∈ S ∧ sh (k + 4) ∈ S) := by
    rintro k ⟨h1, h2⟩
    have ha1 := (Finset.mem_filter.mp h1).2
    have ha2_raw := (Finset.mem_filter.mp h2).2
    have ha2 : G.Adj u (f ⟨((sh k).val + 4) % 13, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((sh k).val + 4) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = sh (k + 4) := by
        apply Fin.ext; dsimp [sh]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [heq]; exact ha2_raw
    exact h11 (cycle_of_ext_ccw (by omega) f hu (sh k) (by omega) (by omega) ha1 ha2)
  have hno6 : ∀ k : ℕ, ¬ (sh k ∈ S ∧ sh (k + 6) ∈ S) := by
    rintro k ⟨h1, h2⟩
    have ha1 := (Finset.mem_filter.mp h1).2
    have ha2_raw := (Finset.mem_filter.mp h2).2
    have ha2 : G.Adj u (f ⟨((sh k).val + 6) % 13, Nat.mod_lt _ (by omega)⟩) := by
      have heq : (⟨((sh k).val + 6) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = sh (k + 6) := by
        apply Fin.ext; dsimp [sh]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [heq]; exact ha2_raw
    exact h9 (cycle_of_ext_ccw (by omega) f hu (sh k) (by omega) (by omega) ha1 ha2)
  have hsh_mod : ∀ a b : ℕ, a % 13 = b % 13 → sh a = sh b := by
    intro a b hab; apply Fin.ext; dsimp [sh]; rw [Nat.add_mod, hab, ← Nat.add_mod]
  have e04 : ¬ (sh 0 ∈ S ∧ sh 4 ∈ S) := hno4 0
  have e411 : ¬ (sh 4 ∈ S ∧ sh 11 ∈ S) := by
    rintro ⟨h4, h11m⟩
    have h4' : sh (11 + 6) ∈ S := by rwa [hsh_mod (11 + 6) 4 rfl]
    exact hno6 11 ⟨h11m, h4'⟩
  have e112 : ¬ (sh 11 ∈ S ∧ sh 2 ∈ S) := by
    rintro ⟨h11m, h2⟩
    have h2' : sh (11 + 4) ∈ S := by rwa [hsh_mod (11 + 4) 2 rfl]
    exact hno4 11 ⟨h11m, h2'⟩
  have e29 : ¬ (sh 2 ∈ S ∧ sh 9 ∈ S) := by
    rintro ⟨h2, h9m⟩
    have h2' : sh (9 + 6) ∈ S := by rwa [hsh_mod (9 + 6) 2 rfl]
    exact hno6 9 ⟨h9m, h2'⟩
  have e90 : ¬ (sh 9 ∈ S ∧ sh 0 ∈ S) := by
    rintro ⟨h9m, h0⟩
    have h0' : sh (9 + 4) ∈ S := by rwa [hsh_mod (9 + 4) 0 rfl]
    exact hno4 9 ⟨h9m, h0'⟩
  have hcard : S.card ≤ (if sh 0 ∈ S then 1 else 0) + (if sh 4 ∈ S then 1 else 0) +
      (if sh 11 ∈ S then 1 else 0) + (if sh 2 ∈ S then 1 else 0) + (if sh 9 ∈ S then 1 else 0) := by
    let opt (x : Fin 13) : Finset (Fin 13) := if x ∈ S then {x} else ∅
    have hsub' : S ⊆ opt (sh 0) ∪ opt (sh 4) ∪ opt (sh 11) ∪ opt (sh 2) ∪ opt (sh 9) := by
      intro x hx
      have hm := hsub5 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [opt, hx]
    have hoc : ∀ x, (opt x).card = if x ∈ S then 1 else 0 := fun x => by dsimp [opt]; split_ifs <;> simp
    have u4 := Finset.card_union_le (opt (sh 0) ∪ opt (sh 4) ∪ opt (sh 11) ∪ opt (sh 2)) (opt (sh 9))
    have u3 := Finset.card_union_le (opt (sh 0) ∪ opt (sh 4) ∪ opt (sh 11)) (opt (sh 2))
    have u2 := Finset.card_union_le (opt (sh 0) ∪ opt (sh 4)) (opt (sh 11))
    have u1 := Finset.card_union_le (opt (sh 0)) (opt (sh 4))
    have hle := Finset.card_le_card hsub'
    simp only [hoc] at u1 u2 u3 u4
    omega
  change S.card ≤ 2
  by_cases b0 : sh 0 ∈ S <;> by_cases b4 : sh 4 ∈ S <;> by_cases b11 : sh 11 ∈ S <;>
    by_cases b2 : sh 2 ∈ S <;> by_cases b9 : sh 9 ∈ S <;>
    simp_all <;> omega

lemma sum_deg_C13_le_two_mul {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (h11 : ¬ (cycleGraph 11 ⊑ G))
    (f : Copy (cycleGraph 13) G)
    (T : Finset V) (hT2 : 2 ≤ T.card) (hTdisj : ∀ u ∈ T, u ∉ Set.range f)
    (hpaths : ∀ u (hu : u ∈ T), ∀ v (hv : v ∈ T), u ≠ v →
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 2 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 4 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 6) :
    ∑ u ∈ T, (Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))).card ≤ 2 * T.card := by
  let Pos := T.filter (fun u => 0 < (Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))).card)
  by_cases hPos2 : 2 ≤ Pos.card
  · calc ∑ u ∈ T, (Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))).card
        ≤ ∑ _u ∈ T, 2 := Finset.sum_le_sum (fun u hu => by
          have hex : ∃ v ∈ Pos, v ≠ u := by
            by_cases huP : u ∈ Pos
            · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (Pos.erase u).card by
                rw [Finset.card_erase_of_mem huP]; omega)
              exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
            · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Pos.card)
              exact ⟨v, hv, fun h => huP (h ▸ hv)⟩
          obtain ⟨v, hvP, hvu⟩ := hex
          have hvT : v ∈ T := (Finset.mem_filter.mp hvP).1
          have hvpos : 0 < (Finset.univ.filter (fun x : Fin 13 => G.Adj v (f x))).card :=
            (Finset.mem_filter.mp hvP).2
          obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hvpos
          obtain ⟨p2, p4, p6⟩ := hpaths u hu v hvT hvu.symm
          exact deg_C13_le_2_of_paths246 h9 h11 f (hTdisj u hu) (hTdisj v hvT) p2 p4 p6 y0 (Finset.mem_filter.mp hy0).2)
      _ = 2 * T.card := by simp [Nat.mul_comm]
  · have hsplit : ∑ u ∈ T, (Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))).card =
        ∑ u ∈ Pos, (Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))).card := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun u huT huNotP => ?_)
      have : ¬ 0 < (Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))).card :=
        fun h => huNotP (Finset.mem_filter.mpr ⟨huT, h⟩)
      omega
    rw [hsplit]
    calc ∑ u ∈ Pos, (Finset.univ.filter (fun x : Fin 13 => G.Adj u (f x))).card
        ≤ ∑ _u ∈ Pos, 4 := Finset.sum_le_sum (fun u hu => by
          have huT : u ∈ T := (Finset.mem_filter.mp hu).1
          have hmin : ∀ c : ℕ, 9 ≤ c → c < 13 → Odd c → ¬ (cycleGraph c ⊑ G) := by
            intro c hc9 hc13 hcOdd
            have : c = 9 ∨ c = 11 := by rcases hcOdd with ⟨k, hk⟩; omega
            rcases this with rfl | rfl; exact h9; exact h11
          exact ext_deg_min_ge13 (by omega) ⟨6, rfl⟩ f hmin (hTdisj u huT))
      _ = 4 * Pos.card := by simp [Nat.mul_comm]
      _ ≤ 2 * T.card := by omega

/-! ### Section 3: Exact AsymDFLY Peeling Bound `fBip13` -/

def fBip13Tbl : List (List ℕ) := [
  [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52],
  [4, 9, 14, 19, 24, 29, 34, 39, 44, 49, 54, 59, 64, 69],
  [8, 14, 20, 26, 32, 38, 44, 50, 56, 62, 68, 74, 80, 86],
  [12, 19, 26, 33, 39, 45, 51, 58, 64, 71, 77, 84, 90, 97],
  [16, 24, 32, 39, 45, 52, 58, 66, 72, 80, 86, 94, 100, 108],
  [20, 29, 38, 45, 52, 59, 66, 74, 81, 89, 96, 104, 111, 119],
  [24, 34, 44, 51, 58, 66, 73, 82, 89, 98, 105, 114, 121, 130],
  [28, 39, 50, 58, 66, 74, 82, 90, 98, 107, 115, 124, 132, 141],
  [32, 44, 56, 64, 72, 81, 89, 98, 106, 116, 124, 134, 142, 152],
  [36, 49, 62, 71, 80, 89, 98, 107, 116, 125, 134, 144, 153, 163],
  [40, 54, 68, 77, 86, 96, 105, 115, 124, 134, 143, 154, 164, 176],
  [44, 59, 74, 84, 94, 104, 114, 124, 134, 144, 154, 165, 178, 191],
  [48, 64, 80, 90, 100, 111, 121, 132, 142, 153, 164, 178, 192, 206],
  [52, 69, 86, 97, 108, 119, 130, 141, 152, 163, 176, 191, 206, 221]
]

def fBip13 (a b : ℕ) : ℕ := (fBip13Tbl.getD a []).getD b 0

private lemma fBip13_base :
    ∀ a : Fin 14, ∀ b : Fin 14,
      (a.val ≤ 2 ∨ b.val ≤ 2 ∨ (a.val = 3 ∧ b.val = 3)) →
      a.val * b.val + 4 * (a.val + b.val) ≤ fBip13 a.val b.val := by decide

private lemma fBip13_peelX :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      fBip13 (a.val - 1) b.val + (b.val + 1) / 2 + 4 ≤ fBip13 a.val b.val := by decide

private lemma fBip13_peelY :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      fBip13 a.val (b.val - 1) + (a.val + 1) / 2 + 4 ≤ fBip13 a.val b.val := by decide

private lemma fBip13_dfly :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      (if a.val = 3 then 3 * b.val + 12 + 2 * b.val
       else if b.val = 3 then a.val * 3 + 2 * a.val + 12
       else a.val * b.val + 2 * (a.val + b.val)) ≤ fBip13 a.val b.val := by decide

private lemma fBip13_le_bipBound13 :
    ∀ a : Fin 14, ∀ b : Fin 14, 14 ≤ a.val + b.val → a.val + b.val ≤ 20 →
      fBip13 a.val b.val ≤ bipBound13 (a.val + b.val) := by decide

private lemma card_edges_bipartite_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X Y : Finset V)
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Finset.univ)
    (hedge : ∀ u v, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :
    H.edgeFinset.card ≤ X.card * Y.card := by
  have hhs := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, H.degree v = (∑ x ∈ X, H.degree x) + ∑ y ∈ Y, H.degree y := by
    rw [← Finset.sum_union hdisj, hcov]
  have hX : ∑ x ∈ X, H.degree x ≤ X.card * Y.card := by
    calc _ ≤ ∑ _x ∈ X, Y.card := Finset.sum_le_sum (fun x hx => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card (fun y hy => ?_)
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          rcases hedge x y hadj with ⟨_, hyY⟩ | ⟨hxY, _⟩
          · exact hyY
          · exact absurd hx (Finset.disjoint_right.mp hdisj hxY))
      _ = X.card * Y.card := by simp
  have hY : ∑ y ∈ Y, H.degree y ≤ X.card * Y.card := by
    calc _ ≤ ∑ _y ∈ Y, X.card := Finset.sum_le_sum (fun y hy => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card (fun x hx => ?_)
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
          rcases hedge y x hadj with ⟨hyX, _⟩ | ⟨_, hxX⟩
          · exact absurd hy (Finset.disjoint_left.mp hdisj hyX)
          · exact hxX)
      _ = X.card * Y.card := by simp [Nat.mul_comm]
  omega

private lemma card_edgeFinset_induce_insert {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : V) (hv : v ∉ S) :
    (G.induce ((insert v S : Finset V) : Set V)).edgeFinset.card =
    (G.induce (S : Set V)).edgeFinset.card + (S.filter (G.Adj v)).card := by
  have h1 := (G.induce ((insert v S : Finset V) : Set V)).sum_degrees_eq_twice_card_edges
  have h2 := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  have hdeg_ind : ∀ (T : Finset V) (x : ↑(T : Set V)),
      (G.induce (T : Set V)).degree x = (T.filter (G.Adj x.1)).card := by
    intro T x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : T.filter (G.Adj x.1) = ((G.induce (T : Set V)).neighborFinset x).image Subtype.val := by
      ext u; simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
      constructor
      · rintro ⟨huT, hadj⟩; exact ⟨⟨u, huT⟩, hadj, rfl⟩
      · rintro ⟨⟨u, huT⟩, hadj, rfl⟩; exact ⟨huT, hadj⟩
    rw [hbij, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsum1 : ∑ x : ↑((insert v S : Finset V) : Set V), (G.induce ((insert v S : Finset V) : Set V)).degree x =
      ∑ x ∈ insert v S, ((insert v S).filter (G.Adj x)).card := by
    rw [← Finset.sum_coe_sort (insert v S) (fun x => ((insert v S).filter (G.Adj x)).card)]
    exact Finset.sum_congr rfl (fun x _ => hdeg_ind (insert v S) x)
  have hsum2 : ∑ x : ↑(S : Set V), (G.induce (S : Set V)).degree x =
      ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    rw [← Finset.sum_coe_sort S (fun x => (S.filter (G.Adj x)).card)]
    exact Finset.sum_congr rfl (fun x _ => hdeg_ind S x)
  rw [hsum1] at h1; rw [hsum2] at h2
  rw [Finset.sum_insert hv] at h1
  have hv_filt : (insert v S).filter (G.Adj v) = S.filter (G.Adj v) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | huS, hadj⟩
      · exact False.elim (G.ne_of_adj hadj rfl)
      · exact ⟨huS, hadj⟩
    · rintro ⟨huS, hadj⟩; exact ⟨Or.inr huS, hadj⟩
  have hS_filt : ∀ x ∈ S, ((insert v S).filter (G.Adj x)).card =
      (S.filter (G.Adj x)).card + (if G.Adj v x then 1 else 0) := by
    intro x hx
    by_cases hxv : G.Adj v x
    · have hfeq : (insert v S).filter (G.Adj x) = insert v (S.filter (G.Adj x)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | huS, hadj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huS, hadj⟩
        · rintro (rfl | ⟨huS, hadj⟩)
          · exact ⟨Or.inl rfl, hxv.symm⟩
          · exact ⟨Or.inr huS, hadj⟩
      rw [hfeq, Finset.card_insert_of_notMem (fun h => hv (Finset.mem_filter.mp h).1)]
      simp [hxv]
    · have hfeq : (insert v S).filter (G.Adj x) = S.filter (G.Adj x) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | huS, hadj⟩
          · exact False.elim (hxv hadj.symm)
          · exact ⟨huS, hadj⟩
        · rintro ⟨huS, hadj⟩; exact ⟨Or.inr huS, hadj⟩
      rw [hfeq]; simp [hxv]
  rw [hv_filt, Finset.sum_congr rfl hS_filt, Finset.sum_add_distrib] at h1
  have hcnt : (∑ x ∈ S, if G.Adj v x then 1 else 0) = (S.filter (G.Adj v)).card := by
    rw [← Finset.card_filter]
  rw [hcnt] at h1
  omega

private lemma hasPath_induce_mono {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) {u v : ↑S} {l : ℕ}
    (hp : HasPath (G.induce S) u v l) :
    HasPath (G.induce T) ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩ l := by
  obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath hp
  refine hasPath_of_fin_adj_ends (fun t => ⟨(q t).1, hST (q t).2⟩) ?_ ?_ ?_ hqadj
  · intro a b h; exact hqinj (Subtype.ext (congrArg (fun x : ↑T => x.1) h))
  · exact Subtype.ext (congrArg (fun x : ↑S => x.1) hq0)
  · exact Subtype.ext (congrArg (fun x : ↑S => x.1) hql)

/-- Strong induction peeling lemma: for any disjoint independent sets `X, Y` outside `C_13`,
`e(G[X ∪ Y]) + e(X ∪ Y, C_13) <= fBip13 |X| |Y|`. -/
lemma bip_peel_bound_13 {G : SimpleGraph (Fin 33)}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (h11 : ¬ (cycleGraph 11 ⊑ G))
    (f : Copy (cycleGraph 13) G) :
    ∀ m : ℕ, ∀ X Y : Finset (Fin 33),
      X.card + Y.card = m →
      X.card ≤ 13 → Y.card ≤ 13 →
      Disjoint X Y →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      (∀ v ∈ X ∪ Y, v ∉ Set.range f) →
      (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card +
        ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤
      fBip13 X.card Y.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X Y hsum hX13 hY13 hdisj hXind hYind hdisjF
    have hmin13 : ∀ c : ℕ, 9 ≤ c → c < 13 → Odd c → ¬ (cycleGraph c ⊑ G) := by
      intro c hc9 hc13 hcOdd
      have : c = 9 ∨ c = 11 := by rcases hcOdd with ⟨k, hk⟩; omega
      rcases this with rfl | rfl; exact h9; exact h11
    have hdeg4 : ∀ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 4 :=
      fun v hv => ext_deg_min_ge13 (by omega) ⟨6, rfl⟩ f hmin13 (hdisjF v hv)
    let XY : Finset (Fin 33) := X ∪ Y
    let H := G.induce (XY : Set (Fin 33))
    let Xs : Finset ↑(XY : Set (Fin 33)) := Finset.univ.filter (fun v => v.1 ∈ X)
    let Ys : Finset ↑(XY : Set (Fin 33)) := Finset.univ.filter (fun v => v.1 ∈ Y)
    have hXcard : Xs.card = X.card := by
      have hbij : Xs.image Subtype.val = X := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Xs]
        constructor
        · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
        · intro hx; exact ⟨⟨u, Finset.mem_union_left _ hx⟩, hx, rfl⟩
      rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
    have hYcard : Ys.card = Y.card := by
      have hbij : Ys.image Subtype.val = Y := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Ys]
        constructor
        · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
        · intro hy; exact ⟨⟨u, Finset.mem_union_right _ hy⟩, hy, rfl⟩
      rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
    have hdisj_s : Disjoint Xs Ys := by
      rw [Finset.disjoint_left]; intro v hvX hvY
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hvX).2 (Finset.mem_filter.mp hvY).2
    have hcov_s : Xs ∪ Ys = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Xs, Ys]
      exact Finset.mem_union.mp (Finset.mem_coe.mp v.2)
    have hedge_s : ∀ u v : ↑(XY : Set (Fin 33)), H.Adj u v → (u ∈ Xs ∧ v ∈ Ys) ∨ (u ∈ Ys ∧ v ∈ Xs) := by
      intro u v huv
      rcases Finset.mem_union.mp (Finset.mem_coe.mp u.2) with huX | huY <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp v.2) with hvX | hvY
      · exact False.elim (hXind u.1 huX v.1 hvX huv)
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩⟩
      · exact False.elim (hYind u.1 huY v.1 hvY huv)
    have heH_le : (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card ≤ X.card * Y.card := by
      have := card_edges_bipartite_le H Xs Ys hdisj_s hcov_s hedge_s
      rwa [hXcard, hYcard] at this
    have hcr4_XY : ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 4 * (X.card + Y.card) := by
      calc _ ≤ ∑ _v ∈ X ∪ Y, 4 := Finset.sum_le_sum (fun v hv => hdeg4 v hv)
        _ = 4 * (X ∪ Y).card := by simp [Nat.mul_comm]
        _ = 4 * (X.card + Y.card) := by rw [Finset.card_union_of_disjoint hdisj]
    have hcr4_X : ∑ v ∈ X, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 4 * X.card := by
      calc _ ≤ ∑ _v ∈ X, 4 := Finset.sum_le_sum (fun v hv => hdeg4 v (Finset.mem_union_left _ hv))
        _ = 4 * X.card := by simp [Nat.mul_comm]
    have hcr4_Y : ∑ v ∈ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 4 * Y.card := by
      calc _ ≤ ∑ _v ∈ Y, 4 := Finset.sum_le_sum (fun v hv => hdeg4 v (Finset.mem_union_right _ hv))
        _ = 4 * Y.card := by simp [Nat.mul_comm]
    -- Base cases: X.card <= 2 or Y.card <= 2 or (X.card = 3 ∧ Y.card = 3)
    by_cases hbase : X.card ≤ 2 ∨ Y.card ≤ 2 ∨ (X.card = 3 ∧ Y.card = 3)
    · have hfb := fBip13_base ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ hbase
      change X.card * Y.card + 4 * (X.card + Y.card) ≤ fBip13 X.card Y.card at hfb
      omega
    · push Not at hbase
      rcases hbase with ⟨hX3, hY3, hnot33⟩
      have hfX := fBip13_peelX ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
      have hfY := fBip13_peelY ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
      have hfD := fBip13_dfly ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
      change fBip13 (X.card - 1) Y.card + (Y.card + 1) / 2 + 4 ≤ fBip13 X.card Y.card at hfX
      change fBip13 X.card (Y.card - 1) + (X.card + 1) / 2 + 4 ≤ fBip13 X.card Y.card at hfY
      change (if X.card = 3 then 3 * Y.card + 12 + 2 * Y.card
              else if Y.card = 3 then X.card * 3 + 2 * X.card + 12
              else X.card * Y.card + 2 * (X.card + Y.card)) ≤ fBip13 X.card Y.card at hfD
      -- Peel low-degree vertex in X if one exists:
      by_cases hLowX : ∃ x ∈ X, (Y.filter (G.Adj x)).card ≤ (Y.card + 1) / 2
      · obtain ⟨x, hxX, hxdeg⟩ := hLowX
        let X' := X.erase x
        have hX'c : X'.card = X.card - 1 := by rw [Finset.card_erase_of_mem hxX]
        have hxNotXY' : x ∉ X' ∪ Y := by
          intro hm; rcases Finset.mem_union.mp hm with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp hdisj hxX h2
        have hXY_eq : X ∪ Y = insert x (X' ∪ Y) := by
          ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, X']
          by_cases hux : u = x <;> simp [hux, hxX]
        have hfilt_eq : (X' ∪ Y).filter (G.Adj x) = Y.filter (G.Adj x) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, X']
          constructor
          · rintro ⟨⟨_, huX⟩ | huY, hadj⟩
            · exact False.elim (hXind x hxX u huX hadj)
            · exact ⟨huY, hadj⟩
          · rintro ⟨huY, hadj⟩; exact ⟨Or.inr huY, hadj⟩
        have hedge_step : (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card =
            (G.induce ((X' ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card + (Y.filter (G.Adj x)).card := by
          rw [hXY_eq, card_edgeFinset_induce_insert G (X' ∪ Y) x hxNotXY', hfilt_eq]
        have hcr_step : ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card =
            (Finset.univ.filter (fun i : Fin 13 => G.Adj x (f i))).card +
            ∑ v ∈ X' ∪ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card := by
          rw [hXY_eq, Finset.sum_insert hxNotXY']
        have hih := ih (X'.card + Y.card) (by omega) X' Y rfl (by omega) hY13
          (Disjoint.mono_left (Finset.erase_subset _ _) hdisj)
          (fun u hu v hv => hXind u (Finset.erase_subset _ _ hu) v (Finset.erase_subset _ _ hv))
          hYind
          (fun v hv => hdisjF v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
        rw [hX'c] at hih
        have hdx4 := hdeg4 x (Finset.mem_union_left _ hxX)
        rw [hedge_step, hcr_step]; omega
      -- Peel low-degree vertex in Y if one exists:
      · by_cases hLowY : ∃ y ∈ Y, (X.filter (G.Adj y)).card ≤ (X.card + 1) / 2
        · obtain ⟨y, hyY, hydeg⟩ := hLowY
          let Y' := Y.erase y
          have hY'c : Y'.card = Y.card - 1 := by rw [Finset.card_erase_of_mem hyY]
          have hyNotXY' : y ∉ X ∪ Y' := by
            intro hm; rcases Finset.mem_union.mp hm with h1 | h2
            · exact Finset.disjoint_right.mp hdisj hyY h1
            · exact (Finset.mem_erase.mp h2).1 rfl
          have hXY_eq : X ∪ Y = insert y (X ∪ Y') := by
            ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Y']
            by_cases huy : u = y <;> simp [huy, hyY]
          have hfilt_eq : (X ∪ Y').filter (G.Adj y) = X.filter (G.Adj y) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Y']
            constructor
            · rintro ⟨huX | ⟨_, huY⟩, hadj⟩
              · exact ⟨huX, hadj⟩
              · exact False.elim (hYind y hyY u huY hadj)
            · rintro ⟨huX, hadj⟩; exact ⟨Or.inl huX, hadj⟩
          have hedge_step : (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card =
              (G.induce ((X ∪ Y' : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card + (X.filter (G.Adj y)).card := by
            rw [hXY_eq, card_edgeFinset_induce_insert G (X ∪ Y') y hyNotXY', hfilt_eq]
          have hcr_step : ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card =
              (Finset.univ.filter (fun i : Fin 13 => G.Adj y (f i))).card +
              ∑ v ∈ X ∪ Y', (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card := by
            rw [hXY_eq, Finset.sum_insert hyNotXY']
          have hih := ih (X.card + Y'.card) (by omega) X Y' rfl hX13 (by omega)
            (Disjoint.mono_right (Finset.erase_subset _ _) hdisj)
            hXind
            (fun u hu v hv => hYind u (Finset.erase_subset _ _ hu) v (Finset.erase_subset _ _ hv))
            (fun v hv => hdisjF v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
          rw [hY'c] at hih
          have hdy4 := hdeg4 y (Finset.mem_union_right _ hyY)
          rw [hedge_step, hcr_step]; omega
        -- AsymDFLY core! Both sides satisfy the exact degree lower bound!
        · push Not at hLowX hLowY
          have hdegXs : ∀ x ∈ Xs, (Ys.card + 1) / 2 + 1 ≤ H.degree x := by
            intro x hx
            have hxX : x.1 ∈ X := (Finset.mem_filter.mp hx).2
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hYcard]
            have hsub : (Y.filter (G.Adj x.1)) = (H.neighborFinset x).image Subtype.val := by
              ext u; simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, H]
              constructor
              · rintro ⟨huY, hadj⟩; exact ⟨⟨u, Finset.mem_union_right _ huY⟩, hadj, rfl⟩
              · rintro ⟨⟨u, huXY⟩, hadj, rfl⟩
                rcases Finset.mem_union.mp (Finset.mem_coe.mp huXY) with huX | huY
                · exact False.elim (hXind x.1 hxX u huX hadj)
                · exact ⟨huY, hadj⟩
            have hceq : (H.neighborFinset x).card = (Y.filter (G.Adj x.1)).card := by
              rw [hsub, Finset.card_image_of_injective _ Subtype.val_injective]
            have := hLowX x.1 hxX; omega
          have hdegYs : ∀ y ∈ Ys, (Xs.card + 1) / 2 + 1 ≤ H.degree y := by
            intro y hy
            have hyY : y.1 ∈ Y := (Finset.mem_filter.mp hy).2
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hXcard]
            have hsub : (X.filter (G.Adj y.1)) = (H.neighborFinset y).image Subtype.val := by
              ext u; simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, H]
              constructor
              · rintro ⟨huX, hadj⟩; exact ⟨⟨u, Finset.mem_union_left _ huX⟩, hadj, rfl⟩
              · rintro ⟨⟨u, huXY⟩, hadj, rfl⟩
                rcases Finset.mem_union.mp (Finset.mem_coe.mp huXY) with huX | huY
                · exact ⟨huX, hadj⟩
                · exact False.elim (hYind y.1 hyY u huY hadj)
            have hceq : (H.neighborFinset y).card = (X.filter (G.Adj y.1)).card := by
              rw [hsub, Finset.card_image_of_injective _ Subtype.val_injective]
            have := hLowY y.1 hyY; omega
          have hXY_sub : (XY : Set (Fin 33)) ⊆ (Set.range f)ᶜ := fun v hv => hdisjF v (Finset.mem_coe.mp hv)
          have hcr_split : ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card =
              (∑ v ∈ X, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card) +
              (∑ v ∈ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card) :=
            Finset.sum_union hdisj
          by_cases hXY_le : X.card ≤ Y.card
          · let B : Bipartition H := ⟨Xs, Ys, hdisj_s, hcov_s, hedge_s⟩
            obtain ⟨hXX, _, _, hYY⟩ := asym_dfly_bipanconnected B (by dsimp [B]; omega) (by dsimp [B]; omega) hdegXs hdegYs
            have hsumY : ∑ v ∈ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 2 * Y.card := by
              apply sum_deg_C13_le_two_mul h9 h11 f Y (by omega) (fun v hv => hdisjF v (Finset.mem_union_right _ hv))
              intro u hu v hv huv
              let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_right _ hu⟩
              let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_right _ hv⟩
              have hus : us ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
              have hvs : vs ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
              have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
              have hY4 : 4 ≤ Y.card := by omega
              refine ⟨hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                      hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                      hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
            by_cases hXeq3 : X.card = 3
            · rw [hcr_split]; rw [hXeq3] at heH_le hcr4_X hfD ⊢; simp only [↓reduceIte] at hfD; omega
            · have hsumX : ∑ v ∈ X, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 2 * X.card := by
                apply sum_deg_C13_le_two_mul h9 h11 f X (by omega) (fun v hv => hdisjF v (Finset.mem_union_left _ hv))
                intro u hu v hv huv
                let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_left _ hu⟩
                let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_left _ hv⟩
                have hus : us ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
                have hvs : vs ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
                refine ⟨hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                        hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                        hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
              rw [hcr_split]; simp only [hXeq3, show Y.card ≠ 3 by omega, ↓reduceIte] at hfD; omega
          · let B : Bipartition H := ⟨Ys, Xs, hdisj_s.symm, by rw [Finset.union_comm]; exact hcov_s,
              fun u v huv => (hedge_s u v huv).symm⟩
            obtain ⟨hYY, _, _, hXX⟩ := asym_dfly_bipanconnected B (by dsimp [B]; omega) (by dsimp [B]; omega) hdegYs hdegXs
            have hsumX : ∑ v ∈ X, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 2 * X.card := by
              apply sum_deg_C13_le_two_mul h9 h11 f X (by omega) (fun v hv => hdisjF v (Finset.mem_union_left _ hv))
              intro u hu v hv huv
              let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_left _ hu⟩
              let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_left _ hv⟩
              have hus : us ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
              have hvs : vs ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
              have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
              refine ⟨hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                      hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                      hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
            by_cases hYeq3 : Y.card = 3
            · rw [hcr_split]; rw [hYeq3] at heH_le hcr4_Y hfD ⊢; simp only [show X.card ≠ 3 by omega, ↓reduceIte] at hfD; omega
            · have hsumY : ∑ v ∈ Y, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ 2 * Y.card := by
                apply sum_deg_C13_le_two_mul h9 h11 f Y (by omega) (fun v hv => hdisjF v (Finset.mem_union_right _ hv))
                intro u hu v hv huv
                let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_right _ hu⟩
                let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_right _ hv⟩
                have hus : us ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
                have hvs : vs ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
                refine ⟨hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                        hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                        hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
              rw [hcr_split]; simp only [show X.card ≠ 3 by omega, hYeq3, ↓reduceIte] at hfD; omega

/-! ### Section 4: Master Theorem for `H2.R1.H3.R1.H1` -/

theorem case1_bip13_main :
    ∀ G : SimpleGraph (Fin 33),
      ¬ (cycleGraph 9 ⊑ G) →
      ¬ (cycleGraph 11 ⊑ G) →
      (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
      ∀ f : Copy (cycleGraph 13) G,
      ∀ B : Finset (Fin 33),
        (∀ v ∈ B, v ∉ Set.range f) →
        14 ≤ B.card → B.card ≤ 20 →
        (G.induce (B : Set (Fin 33))).IsBipartite →
        (G.induce (B : Set (Fin 33))).edgeFinset.card +
          ∑ v ∈ B, (Finset.univ.filter (fun i : Fin 13 => G.Adj v (f i))).card ≤ bipBound13 B.card := by
  intro G h9 h11 hAlpha f B hdisjF hB14 hB20 hBip
  obtain ⟨col⟩ := hBip
  let X : Finset (Fin 33) := B.filter (fun v => if h : v ∈ B then col ⟨v, h⟩ = 0 else False)
  let Y : Finset (Fin 33) := B.filter (fun v => if h : v ∈ B then col ⟨v, h⟩ = 1 else False)
  have hdXY : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2
    have h1 := (Finset.mem_filter.mp hvY).2
    have hvB : v ∈ B := (Finset.mem_filter.mp hvX).1
    simp only [hvB, ↓reduceDIte] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  have hXY_eq : X ∪ Y = B := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, X, Y]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hvB
      have hc : col ⟨v, hvB⟩ = 0 ∨ col ⟨v, hvB⟩ = 1 := by
        have := (col ⟨v, hvB⟩).isLt; rcases (col ⟨v, hvB⟩) with ⟨val, hval⟩
        have : val = 0 ∨ val = 1 := by omega
        rcases this with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      rcases hc with h0 | h1
      · exact Or.inl ⟨hvB, by simp [hvB, h0]⟩
      · exact Or.inr ⟨hvB, by simp [hvB, h1]⟩
  have hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huB := (Finset.mem_filter.mp hu).1; have hvB := (Finset.mem_filter.mp hv).1
    have h0u := (Finset.mem_filter.mp hu).2; have h0v := (Finset.mem_filter.mp hv).2
    simp only [huB, ↓reduceDIte] at h0u; simp only [hvB, ↓reduceDIte] at h0v
    exact col.valid (show (G.induce (B : Set (Fin 33))).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from huv) (h0u.trans h0v.symm)
  have hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huB := (Finset.mem_filter.mp hu).1; have hvB := (Finset.mem_filter.mp hv).1
    have h1u := (Finset.mem_filter.mp hu).2; have h1v := (Finset.mem_filter.mp hv).2
    simp only [huB, ↓reduceDIte] at h1u; simp only [hvB, ↓reduceDIte] at h1v
    exact col.valid (show (G.induce (B : Set (Fin 33))).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from huv) (h1u.trans h1v.symm)
  have hX13 : X.card ≤ 13 := hAlpha X hXind
  have hY13 : Y.card ≤ 13 := hAlpha Y hYind
  have hcard_sum : X.card + Y.card = B.card := by rw [← Finset.card_union_of_disjoint hdXY, hXY_eq]
  have hpeel := bip_peel_bound_13 h9 h11 f B.card X Y hcard_sum hX13 hY13 hdXY hXind hYind (hXY_eq.symm ▸ hdisjF)
  rw [hXY_eq] at hpeel
  have hnum := fBip13_le_bipBound13 ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp at hnum
  rw [hcard_sum] at hnum
  exact le_trans hpeel hnum

end N9Case1Bip13

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := N9Case1Bip13.case1_bip13_main
