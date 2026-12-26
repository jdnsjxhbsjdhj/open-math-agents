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
# Shared Classical Extremal Cycle Backbone — Part 3: Block-Cut Decomposition

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
1. `IsTwoConnected G` and `IsTwoConnectedOn G S`: `3 <= |S|` and removing any vertex keeps `G[S]` connected
2. `exists_split_or_twoConn`: every finite graph of order `>= 2` is either disconnected,
   has a cut-vertex split `A ∪ B = univ`, `A ∩ B = {c}` with `e(G) = e(G[A]) + e(G[B])` and
   `2 <= |A| <= (|V| + 1) / 2`, is a single edge `K_2`, or is 2-connected
3. `block_cut_decomp`: every finite graph `G` decomposes into a list `Bs : List (Finset V)` of
   blocks (each either an edge `K_2` or 2-connected) with exact edge sum
   `e(G) = ∑_{B ∈ Bs} e(G[B])`, vertex excess `∑_{B ∈ Bs} (|B| - 1) <= |V| - 1`,
   and bipartite inheritance (`(∀ B ∈ Bs, (G.induce B).IsBipartite) -> G.IsBipartite`)
4. `block_cut_dp_bound`: generic superadditive block-cut DP upper bound
-/

namespace GraphLib

open SimpleGraph Finset

/-! ### Section 1: Two-Connectivity and Induced Edge-Count Helpers -/

/-- A finite simple graph `G` is 2-connected if `|V| >= 3` and deleting any vertex leaves a
connected graph. -/
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

/-- `G` induces a 2-connected graph on `S : Finset V`. -/
def IsTwoConnectedOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTwoConnected (G.induce (S : Set V))

/-- A block of `G`: either a single edge `K_2` or a 2-connected induced subgraph. -/
def IsBlock {V : Type*} (G : SimpleGraph V) (B : Finset V) : Prop :=
  (B.card = 2 ∧ ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ G.Adj u v) ∨ IsTwoConnectedOn G B

theorem card_ge_two_of_isBlock {V : Type*} {G : SimpleGraph V} {B : Finset V}
    (hB : IsBlock G B) : 2 ≤ B.card := by
  rcases hB with ⟨h2, _⟩ | ⟨h3, _⟩
  · omega
  · simp [Fintype.card_coe] at h3; omega

theorem isBlock_map_val {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {B : Finset {v : V // v ∈ (S : Set V)}}
    (hB : IsBlock (G.induce (S : Set V)) B) :
    IsBlock G (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rcases hB with ⟨h2, u, hu, v, hv, hne, hadj⟩ | ⟨h3, hconn⟩
  · left
    refine ⟨by simpa using h2, u.val, Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      v.val, Finset.mem_map.mpr ⟨v, hv, rfl⟩, fun h => hne (Subtype.ext h), hadj⟩
  · right
    set B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : 3 ≤ Fintype.card ↑(B' : Set V) := by
      have h1 : Fintype.card ↑(B' : Set V) = B.card := by simp [B', Fintype.card_coe]
      have h2 : Fintype.card ↑(B : Set {v : V // v ∈ (S : Set V)}) = B.card := by simp [Fintype.card_coe]
      omega
    refine ⟨hcard, ?_⟩
    intro v
    obtain ⟨v0, hv0B, hv0eq⟩ := Finset.mem_map.mp v.2
    have hcv0 := hconn ⟨v0, hv0B⟩
    have : Nonempty ↑{u : ↑(B' : Set V) | u ≠ v} := by
      obtain ⟨⟨z0, hz0⟩⟩ := hcv0.nonempty
      refine ⟨⟨⟨z0.val.val, Finset.mem_map.mpr ⟨z0.val, z0.2, rfl⟩⟩, ?_⟩⟩
      intro h; apply hz0; apply Subtype.ext; apply Subtype.ext
      have := congrArg Subtype.val h; dsimp at this; rw [← hv0eq] at this; exact this
    refine SimpleGraph.Connected.mk ?_
    intro x y
    obtain ⟨x0, hx0B, hx0eq⟩ := Finset.mem_map.mp x.val.2
    obtain ⟨y0, hy0B, hy0eq⟩ := Finset.mem_map.mp y.val.2
    have hxne : (⟨x0, hx0B⟩ : {w // w ∈ (B : Set _)}) ≠ ⟨v0, hv0B⟩ := by
      intro h; apply x.2; apply Subtype.ext
      have : x0 = v0 := congrArg Subtype.val h
      rw [← hx0eq, ← hv0eq, this]
    have hyne : (⟨y0, hy0B⟩ : {w // w ∈ (B : Set _)}) ≠ ⟨v0, hv0B⟩ := by
      intro h; apply y.2; apply Subtype.ext
      have : y0 = v0 := congrArg Subtype.val h
      rw [← hy0eq, ← hv0eq, this]
    obtain ⟨p⟩ := hcv0.preconnected ⟨⟨x0, hx0B⟩, hxne⟩ ⟨⟨y0, hy0B⟩, hyne⟩
    let φ : ((G.induce (S : Set V)).induce (B : Set _)).induce {u | u ≠ ⟨v0, hv0B⟩} →g
        (G.induce (B' : Set V)).induce {u | u ≠ v} :=
      ⟨fun z => ⟨⟨z.val.val.val, Finset.mem_map.mpr ⟨z.val.val, z.val.2, rfl⟩⟩, by
        intro h; apply z.2; apply Subtype.ext; apply Subtype.ext
        have := congrArg Subtype.val h; dsimp at this; rw [← hv0eq] at this; exact this⟩,
       fun hab => hab⟩
    have hpx : φ ⟨⟨x0, hx0B⟩, hxne⟩ = x := by
      apply Subtype.ext; apply Subtype.ext; exact hx0eq
    have hpy : φ ⟨⟨y0, hy0B⟩, hyne⟩ = y := by
      apply Subtype.ext; apply Subtype.ext; exact hy0eq
    rw [← hpx, ← hpy]
    exact (p.map φ).reachable

/-- Edge count of an induced subgraph is preserved under `B.map Subtype.val`. -/
theorem card_edgeFinset_induce_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj]
    (B : Finset {v : V // v ∈ (S : Set V)})
    [DecidableRel ((G.induce (S : Set V)).induce (B : Set _)).Adj]
    [DecidableRel (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).Adj] :
    ((G.induce (S : Set V)).induce (B : Set _)).edgeFinset.card =
      (G.induce ((B.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).edgeFinset.card := by
  set B' := B.map ⟨Subtype.val, Subtype.val_injective⟩
  apply Finset.card_bij (fun e _ => e.map (fun z =>
    (⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩ : {v : V // v ∈ (B' : Set V)})))
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢
      exact he
  · intro e₁ _ e₂ _ heq
    apply Sym2.map.injective _ heq
    intro x y hxy
    have hval : x.val.val = y.val.val := congrArg (Subtype.val : {v : V // v ∈ (B' : Set V)} → V) hxy
    exact Subtype.ext (Subtype.ext hval)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨x0, hx0, hx0eq⟩ := Finset.mem_map.mp x.2
      obtain ⟨y0, hy0, hy0eq⟩ := Finset.mem_map.mp y.2
      refine ⟨s(⟨x0, hx0⟩, ⟨y0, hy0⟩), ?_, ?_⟩
      · simp only [mem_edgeFinset, mem_edgeSet] at he ⊢
        change G.Adj x0.val y0.val
        dsimp at hx0eq hy0eq
        rw [hx0eq, hy0eq]; exact he
      · simp only [Sym2.map_mk]
        congr 1 <;> exact Subtype.ext (by assumption)

/-- Edge partition across two subsets `A, B` covering `V` with `|A ∩ B| <= 1` and no edges
between `A \ B` and `B \ A`: `e(G) = e(G[A]) + e(G[B])`. -/
theorem card_edgeFinset_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj]
    [DecidableRel (G.induce (B : Set V)).Adj]
    (hcover : A ∪ B = Finset.univ)
    (hinter : (A ∩ B).card ≤ 1)
    (hno_cross : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y) :
    G.edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card := by
  let EA : Finset (Sym2 V) := (G.induce (A : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let EB : Finset (Sym2 V) := (G.induce (B : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hEA : EA.card = (G.induce (A : Set V)).edgeFinset.card := Finset.card_map _
  have hEB : EB.card = (G.induce (B : Set V)).edgeFinset.card := Finset.card_map _
  have hdisj : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_map.mp heA
    obtain ⟨e2, he2, heq⟩ := Finset.mem_map.mp heB
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
      induction e2 using Sym2.ind with
      | _ x2 y2 =>
        simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        have hne : x1.val ≠ y1.val := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he1)
        have hx1B : x1.val ∈ B := by
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [← h1]; exact x2.2
          · rw [← h2]; exact y2.2
        have hy1B : y1.val ∈ B := by
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact y2.2
          · rw [← h1]; exact x2.2
        have hsub : ({x1.val, y1.val} : Finset V) ⊆ A ∩ B := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨x1.2, hx1B⟩
          · exact Finset.mem_inter.mpr ⟨y1.2, hy1B⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hc
        omega
  have hunion : G.edgeFinset = EA ∪ EB := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [EA, EB, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_edgeFinset, mem_edgeSet]
      constructor
      · intro hadj
        have hx : x ∈ A ∨ x ∈ B := Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)
        have hy : y ∈ A ∨ y ∈ B := Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ y)
        by_cases hxA : x ∈ A
        · by_cases hyA : y ∈ A
          · left; exact ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩), hadj, rfl⟩
          · have hyB : y ∈ B := hy.resolve_left hyA
            by_cases hxB : x ∈ B
            · right; exact ⟨s(⟨x, hxB⟩, ⟨y, hyB⟩), hadj, rfl⟩
            · exact absurd hadj (hno_cross x hxA y hyB hxB hyA)
        · have hxB : x ∈ B := hx.resolve_left hxA
          by_cases hyB : y ∈ B
          · right; exact ⟨s(⟨x, hxB⟩, ⟨y, hyB⟩), hadj, rfl⟩
          · have hyA : y ∈ A := hy.resolve_right hyB
            exact absurd hadj.symm (hno_cross y hyA x hxB hyB hxA)
      · rintro (⟨e1, he1, heq⟩ | ⟨e2, he2, heq⟩)
        · induction e1 using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he1
            · exact he1.symm
        · induction e2 using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he2
            · exact he2.symm
  rw [hunion, Finset.card_union_of_disjoint hdisj, hEA, hEB]

/-- Bipartite inheritance across a split with `|A ∩ B| <= 1` and no cross edges. -/
theorem isBipartite_of_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V)
    (hcover : A ∪ B = Finset.univ)
    (hinter : (A ∩ B).card ≤ 1)
    (hno_cross : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y)
    (hA : (G.induce (A : Set V)).IsBipartite)
    (hB : (G.induce (B : Set V)).IsBipartite) :
    G.IsBipartite := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  -- Flip cB on Fin 2 if there is a shared vertex c ∈ A ∩ B where cA c ≠ cB c
  let flip : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have hflip_inj : Function.Injective flip := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [flip] at hab ⊢
  let needFlip : Prop := ∃ c : V, ∃ hcA : c ∈ A, ∃ hcB : c ∈ B, cA ⟨c, hcA⟩ ≠ cB ⟨c, hcB⟩
  classical
  let cB' : {v : V // v ∈ (B : Set V)} → Fin 2 :=
    fun x => if needFlip then flip (cB x) else cB x
  have hcB'_valid : ∀ x y : {v : V // v ∈ (B : Set V)}, G.Adj x.val y.val → cB' x ≠ cB' y := by
    intro x y hadj
    dsimp only [cB']
    split_ifs
    · exact fun h => cB.valid hadj (hflip_inj h)
    · exact cB.valid hadj
  have hagree : ∀ (c : V) (hcA : c ∈ A) (hcB : c ∈ B), cA ⟨c, hcA⟩ = cB' ⟨c, hcB⟩ := by
    intro c hcA hcB
    dsimp only [cB']
    split_ifs with hnf
    · obtain ⟨c0, hc0A, hc0B, hne⟩ := hnf
      have hcc0 : c = c0 := by
        by_contra hne_c
        have hsub : ({c, c0} : Finset V) ⊆ A ∩ B := by
          intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hcA, hcB⟩
          · exact Finset.mem_inter.mpr ⟨hc0A, hc0B⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne_c] at hc; omega
      subst hcc0
      generalize cA ⟨c, hcA⟩ = a at hne ⊢
      generalize cB ⟨c, hcB⟩ = b at hne ⊢
      fin_cases a <;> fin_cases b <;> simp [flip] at hne ⊢
    · by_contra hne
      exact hnf ⟨c, hcA, hcB, hne⟩
  let col : V → Fin 2 := fun x =>
    if hxA : x ∈ A then cA ⟨x, hxA⟩
    else cB' ⟨x, (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)).resolve_left hxA⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hadj
  dsimp only [col]
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · simp only [hxA, hyA, ↓reduceDIte]
    exact cA.valid hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    have hyB : y ∈ B := (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ y)).resolve_left hyA
    have hxB : x ∈ B := by
      by_contra hxnotB; exact hno_cross x hxA y hyB hxnotB hyA hadj
    rw [hagree x hxA hxB]
    exact hcB'_valid ⟨x, hxB⟩ ⟨y, hyB⟩ hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    have hxB : x ∈ B := (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ x)).resolve_left hxA
    have hyB : y ∈ B := by
      by_contra hynotB; exact hno_cross y hyA x hxB hynotB hxA hadj.symm
    rw [hagree y hyA hyB]
    exact hcB'_valid ⟨x, hxB⟩ ⟨y, hyB⟩ hadj
  · simp only [hxA, hyA, ↓reduceDIte]
    exact hcB'_valid _ _ hadj

/-! ### Section 2: Master Cut-or-TwoConnected Dichotomy -/

/-- Every finite simple graph `G` of order `n >= 2` is either:
(1) disconnected (`A ∪ B = univ`, `A ∩ B = ∅`, `1 <= |A|, |B| < n`, no cross edges),
(2) has a cut-vertex split (`A ∪ B = univ`, `A ∩ B = {c}`, `2 <= |A|, |B| < n`, no cross edges),
(3) a single edge `K_2` (`n = 2`), or
(4) 2-connected (`n >= 3` and `IsTwoConnected G`). -/
theorem exists_split_or_twoConn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    (∃ A B : Finset V, A ∪ B = Finset.univ ∧ A ∩ B = ∅ ∧
      1 ≤ A.card ∧ A.card < Fintype.card V ∧ 1 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∨
    (∃ (A B : Finset V) (c : V), A ∪ B = Finset.univ ∧ A ∩ B = {c} ∧
      2 ≤ A.card ∧ A.card < Fintype.card V ∧ 2 ≤ B.card ∧ B.card < Fintype.card V ∧
      ∀ x ∈ A, ∀ y ∈ B, x ≠ c → y ≠ c → ¬ G.Adj x y) ∨
    (Fintype.card V = 2 ∧ ∀ u v : V, u ≠ v → G.Adj u v) ∨
    IsTwoConnected G := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hconn : G.Connected
  · by_cases hn2 : Fintype.card V = 2
    · right; right; left
      refine ⟨hn2, ?_⟩
      intro u v huv
      obtain ⟨p⟩ := hconn.preconnected u v
      -- A shortest path in a 2-vertex graph between u ≠ v has length 1!
      let q := p.toPath
      have hnd := q.2.support_nodup
      have hlen : q.1.support.length ≤ 2 := by
        have := List.Nodup.length_le_card hnd
        omega
      have hpos : 0 < q.1.length := by
        by_contra h0
        have : q.1.length = 0 := by omega
        exact huv (Walk.eq_of_length_eq_zero this)
      have hlen1 : q.1.length = 1 := by
        have := q.1.length_support; omega
      exact Walk.adj_of_length_eq_one hlen1
    · by_cases h2conn : ∀ v : V, (G.induce {u : V | u ≠ v}).Connected
      · right; right; right; exact ⟨by omega, h2conn⟩
      · push Not at h2conn
        obtain ⟨c, hc⟩ := h2conn
        -- G - c is nonempty (since |V| >= 3) and not connected, so not preconnected!
        have hne_c : Nonempty {u : V // u ≠ c} := by
          have : 1 < (Finset.univ : Finset V).card := by simp; omega
          obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp this
          by_cases hac : a = c
          · exact ⟨⟨b, fun h => hab (hac.trans h.symm)⟩⟩
          · exact ⟨⟨a, hac⟩⟩
        have : Nonempty ↑{u : V | u ≠ c} := hne_c
        have hnotpre : ¬ (G.induce {u : V | u ≠ c}).Preconnected := fun hp => hc (SimpleGraph.Connected.mk hp)
        unfold SimpleGraph.Preconnected at hnotpre
        push Not at hnotpre
        obtain ⟨x0, y0, hxy0⟩ := hnotpre
        let Gc := G.induce {u : V | u ≠ c}
        let C : Finset V := Finset.univ.filter (fun u => ∃ hu : u ≠ c, Gc.Reachable x0 ⟨u, hu⟩)
        let A : Finset V := insert c C
        let B : Finset V := Finset.univ \ C
        have hcnotC : c ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
        have hx0C : x0.val ∈ C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2, Reachable.refl x0⟩
        have hy0notC : y0.val ∉ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨hy, hr⟩
          exact hxy0 hr
        have hAB_union : A ∪ B = Finset.univ := by
          ext u; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and]; tauto
        have hAB_inter : A ∩ B = {c} := by
          ext u; simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | huC, hunotC⟩
            · rfl
            · exact absurd huC hunotC
          · rintro rfl; exact ⟨Or.inl rfl, hcnotC⟩
        have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x0.val, hx0C⟩
        have hAcard : A.card = C.card + 1 := Finset.card_insert_of_notMem hcnotC
        have hBcard : B.card = Fintype.card V - C.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have hA_lt : A.card < Fintype.card V := by
          have : y0.val ∈ Finset.univ \ A := by
            rw [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨Finset.mem_univ _, fun h => h.elim y0.2 hy0notC⟩
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ A, fun h => by rw [h] at this; exact (Finset.mem_sdiff.mp this).2 (Finset.mem_univ _)⟩)
          simpa using hlt
        have hB_ge2 : 2 ≤ B.card := by
          have hsub : ({c, y0.val} : Finset V) ⊆ B := by
            intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotC⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy0notC⟩
          have hc2 := Finset.card_le_card hsub
          rw [Finset.card_pair y0.2.symm] at hc2
          exact hc2
        right; left
        refine ⟨A, B, c, hAB_union, hAB_inter, by omega, hA_lt, hB_ge2, by omega, ?_⟩
        intro x hxA y hyB hxc hyc hadj
        have hxC : x ∈ C := (Finset.mem_insert.mp hxA).resolve_left hxc
        have hynotC : y ∉ C := (Finset.mem_sdiff.mp hyB).2
        obtain ⟨hx', hrx⟩ := (Finset.mem_filter.mp hxC).2
        have hxy_reach : Gc.Reachable ⟨x, hx'⟩ ⟨y, hyc⟩ := Adj.reachable hadj
        exact hynotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc, hrx.trans hxy_reach⟩)
  · -- Disconnected case!
    have : Nonempty V := hneV
    have hnotpre : ¬ G.Preconnected := fun hp => hconn (SimpleGraph.Connected.mk hp)
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    obtain ⟨x0, y0, hxy0⟩ := hnotpre
    let A : Finset V := Finset.univ.filter (fun u => G.Reachable x0 u)
    let B : Finset V := Finset.univ \ A
    have hx0A : x0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x0⟩
    have hy0B : y0 ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hxy0 (Finset.mem_filter.mp h).2⟩
    left
    refine ⟨A, B, ?_, ?_, Finset.card_pos.mpr ⟨x0, hx0A⟩, ?_,
      Finset.card_pos.mpr ⟨y0, hy0B⟩, ?_, ?_⟩
    · ext u; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    · ext u; simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; tauto
    · have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y0, hy0B⟩
      have hsum : B.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x0, hx0A⟩
      have hsum : B.card = Fintype.card V - A.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    · intro x hxA y hyB hadj
      have hrx := (Finset.mem_filter.mp hxA).2
      have hynotA := (Finset.mem_sdiff.mp hyB).2
      exact hynotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.trans hadj.reachable⟩)

/-! ### Section 3: Full Block-Cut Decomposition and Generic DP Bound -/

/-- Full Block-Cut Decomposition Theorem: Every finite simple graph `G` on `V` (`|V| >= 1`)
decomposes into a list `Bs : List (Finset V)` of blocks (each `K_2` or 2-connected) with:
- exact edge sum `e(G) = ∑_{B ∈ Bs} e(G[B])`,
- vertex-excess bound `∑_{B ∈ Bs} (|B| - 1) <= |V| - 1`, and
- bipartite inheritance: if every block `G[B]` is bipartite, then `G` is bipartite. -/
theorem block_cut_decomp :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 1 ≤ n →
      ∃ Bs : List (Finset V),
        (∀ B ∈ Bs, IsBlock G B) ∧
        (Bs.map (fun B => B.card - 1)).sum ≤ n - 1 ∧
        G.edgeFinset.card =
          (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum ∧
        ((∀ B ∈ Bs, (G.induce (B : Set V)).IsBipartite) → G.IsBipartite) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn
    by_cases hn1 : n = 1
    · -- Single vertex: 0 edges, empty block list, bipartite!
      refine ⟨[], by simp, by simp, ?_, ?_⟩
      · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hempty : G.edgeFinset = ∅ := by
          ext e; induction e using Sym2.ind with
          | _ x y =>
            simp only [mem_edgeFinset, mem_edgeSet, Finset.notMem_empty, iff_false]
            intro h; exact G.ne_of_adj h (Subsingleton.elim x y)
        simp [hempty]
      · intro _
        refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
        intro x y hadj
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact absurd (Subsingleton.elim x y) (G.ne_of_adj hadj)
    -- n >= 2: apply exists_split_or_twoConn!
    have hn2 : 2 ≤ Fintype.card V := by omega
    classical
    rcases exists_split_or_twoConn G hn2 with
      ⟨A, B, hcov, hinter, hA1, hAlt, hB1, hBlt, hno⟩ |
      ⟨A, B, c, hcov, hinter, hA2, hAlt, hB2, hBlt, hno⟩ |
      ⟨h2, hadj_all⟩ | h2conn
    · -- Case 1: Disconnected split A, B (|A| + |B| = n)
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B : Set V)} = B.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B.card = n := by
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hinter
        have := Finset.card_union_of_disjoint hdisj
        rw [hcov, Finset.card_univ, hcard] at this; omega
      obtain ⟨BsA, hblkA, hvA, heA, hbipA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA hA1
      obtain ⟨BsB, hblkB, hvB, heB, hbipB⟩ := ih B.card (by omega) (G.induce (B : Set V)) hcardB hB1
      let liftA : Finset {v : V // v ∈ (A : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset {v : V // v ∈ (B : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · exact isBlock_map_val (hblkA S0 hS0)
        · exact isBlock_map_val (hblkB S0 hS0)
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun B => B.card - 1) ∘ liftA)).sum = (BsA.map (fun B => B.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftA]
        have h2 : (BsB.map ((fun B => B.card - 1) ∘ liftB)).sum = (BsB.map (fun B => B.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftB]
        rw [h1, h2]; omega
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftA)).sum =
            (BsA.map (fun (S : Finset _) => ((G.induce (A : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G B S).symm
        rw [h1, h2, ← heA, ← heB]
        exact card_edgeFinset_split G A B hcov (by rw [hinter]; simp) (fun x hx y hy _ _ => hno x hx y hy)
      · intro hall
        apply isBipartite_of_split G A B hcov (by rw [hinter]; simp) (fun x hx y hy _ _ => hno x hx y hy)
        · apply hbipA; intro S hS
          obtain ⟨col⟩ := hall (liftA S) (List.mem_append_left _ (List.mem_map_of_mem hS))
          refine ⟨SimpleGraph.Coloring.mk (fun z => col ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩) ?_⟩
          intro x y hadj; exact col.valid hadj
        · apply hbipB; intro S hS
          obtain ⟨col⟩ := hall (liftB S) (List.mem_append_right _ (List.mem_map_of_mem hS))
          refine ⟨SimpleGraph.Coloring.mk (fun z => col ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩) ?_⟩
          intro x y hadj; exact col.valid hadj
    · -- Case 2: Cut-vertex split A, B with A ∩ B = {c} (|A| + |B| = n + 1)
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B : Set V)} = B.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B.card = n + 1 := by
        have hiu := Finset.card_union_add_card_inter A B
        rw [hcov, hinter, Finset.card_univ, hcard, Finset.card_singleton] at hiu; omega
      have hno' : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y := by
        intro x hxA y hyB hxnotB hynotA
        have hxc : x ≠ c := by
          intro h; apply hxnotB; rw [h]
          exact (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c)).2
        have hyc : y ≠ c := by
          intro h; apply hynotA; rw [h]
          exact (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c)).1
        exact hno x hxA y hyB hxc hyc
      obtain ⟨BsA, hblkA, hvA, heA, hbipA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA (by omega)
      obtain ⟨BsB, hblkB, hvB, heB, hbipB⟩ := ih B.card (by omega) (G.induce (B : Set V)) hcardB (by omega)
      let liftA : Finset {v : V // v ∈ (A : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset {v : V // v ∈ (B : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · exact isBlock_map_val (hblkA S0 hS0)
        · exact isBlock_map_val (hblkB S0 hS0)
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun B => B.card - 1) ∘ liftA)).sum = (BsA.map (fun B => B.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftA]
        have h2 : (BsB.map ((fun B => B.card - 1) ∘ liftB)).sum = (BsB.map (fun B => B.card - 1)).sum := by
          congr 1; apply List.map_congr_left; intro S _; simp [liftB]
        rw [h1, h2]; omega
      · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
        have h1 : (BsA.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftA)).sum =
            (BsA.map (fun (S : Finset _) => ((G.induce (A : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _
          exact (card_edgeFinset_induce_map G B S).symm
        rw [h1, h2, ← heA, ← heB]
        exact card_edgeFinset_split G A B hcov (by rw [hinter]; simp) hno'
      · intro hall
        apply isBipartite_of_split G A B hcov (by rw [hinter]; simp) hno'
        · apply hbipA; intro S hS
          obtain ⟨col⟩ := hall (liftA S) (List.mem_append_left _ (List.mem_map_of_mem hS))
          refine ⟨SimpleGraph.Coloring.mk (fun z => col ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩) ?_⟩
          intro x y hadj; exact col.valid hadj
        · apply hbipB; intro S hS
          obtain ⟨col⟩ := hall (liftB S) (List.mem_append_right _ (List.mem_map_of_mem hS))
          refine ⟨SimpleGraph.Coloring.mk (fun z => col ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.2, rfl⟩⟩) ?_⟩
          intro x y hadj; exact col.valid hadj
    · -- Case 3: Single edge K_2
      refine ⟨[Finset.univ], ?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        left
        have h1 : 1 < (Finset.univ : Finset V).card := by simp [h2]
        obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp h1
        exact ⟨by simp [h2], u, Finset.mem_univ u, v, Finset.mem_univ v, huv, hadj_all u v huv⟩
      · simp [hcard]
      · simp only [List.map_singleton, List.sum_singleton]
        apply Finset.card_bij (fun e _ => e.map (fun v => (⟨v, Finset.mem_univ v⟩ : ↑((Finset.univ : Finset V) : Set V))))
        · intro e he
          induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
        · intro e₁ _ e₂ _ heq
          apply Sym2.map.injective (fun a b h => congrArg Subtype.val h) heq
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            refine ⟨s(x.val, y.val), ?_, by simp⟩
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
      · intro hall
        obtain ⟨col⟩ := hall Finset.univ (List.mem_singleton_self _)
        refine ⟨SimpleGraph.Coloring.mk (fun x => col ⟨x, Finset.mem_univ x⟩) ?_⟩
        intro x y hadj; exact col.valid hadj
    · -- Case 4: 2-connected!
      refine ⟨[Finset.univ], ?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        right
        refine ⟨by simp [h2conn.1], ?_⟩
        intro v
        have hcv := h2conn.2 v.val
        let φ : G.induce {u : V | u ≠ v.val} →g
            (G.induce ((Finset.univ : Finset V) : Set V)).induce {u | u ≠ v} :=
          ⟨fun z => ⟨⟨z.val, Finset.mem_univ _⟩, fun h => z.2 (congrArg Subtype.val h)⟩,
           fun hab => hab⟩
        have : Nonempty ↑{u : ↑((Finset.univ : Finset V) : Set V) | u ≠ v} := by
          obtain ⟨z⟩ := hcv.nonempty; exact ⟨φ z⟩
        refine SimpleGraph.Connected.mk ?_
        intro x y
        obtain ⟨p⟩ := hcv.preconnected ⟨x.val.val, fun h => x.2 (Subtype.ext h)⟩
          ⟨y.val.val, fun h => y.2 (Subtype.ext h)⟩
        exact (p.map φ).reachable
      · simp [hcard]
      · simp only [List.map_singleton, List.sum_singleton]
        apply Finset.card_bij (fun e _ => e.map (fun v => (⟨v, Finset.mem_univ v⟩ : ↑((Finset.univ : Finset V) : Set V))))
        · intro e he
          induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
        · intro e₁ _ e₂ _ heq
          apply Sym2.map.injective (fun a b h => congrArg Subtype.val h) heq
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            refine ⟨s(x.val, y.val), ?_, by simp⟩
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
      · intro hall
        obtain ⟨col⟩ := hall Finset.univ (List.mem_singleton_self _)
        refine ⟨SimpleGraph.Coloring.mk (fun x => col ⟨x, Finset.mem_univ x⟩) ?_⟩
        intro x y hadj; exact col.valid hadj

/-- Generic Block-Cut DP Upper Bound: if `dp : ℕ -> ℕ` is monotone, superadditive on cut-splits
(`dp a + dp b <= dp (a + b - 1)` for `a, b >= 2`), has `dp 2 >= 1`, and bounds every
2-connected induced subgraph of `G`, then `e(G) <= dp |V|`. -/
theorem block_cut_dp_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V)
    (dp : ℕ → ℕ)
    (hmono : Monotone dp)
    (hdp2 : 1 ≤ dp 2)
    (hcut : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → dp a + dp b ≤ dp (a + b - 1))
    (h2conn : ∀ S : Finset V, IsTwoConnectedOn G S →
      (G.induce (S : Set V)).edgeFinset.card ≤ dp S.card) :
    G.edgeFinset.card ≤ dp (Fintype.card V) := by
  classical
  obtain ⟨Bs, hblks, hvsum, hesum, _⟩ := block_cut_decomp (Fintype.card V) G rfl hn
  rw [hesum]
  -- Prove for any list of blocks Bs: sum of edges <= dp (1 + sum (|B| - 1))
  suffices hlist : ∀ L : List (Finset V), (∀ B ∈ L, IsBlock G B) →
      (L.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum ≤
      dp (1 + (L.map (fun B => B.card - 1)).sum) by
    exact (hlist Bs hblks).trans (hmono (by omega))
  intro L
  induction L with
  | nil => intro _; simp
  | cons B L ih =>
    intro hBL
    have hB := hBL B (List.mem_cons_self)
    have hL : ∀ B' ∈ L, IsBlock G B' := fun B' hB' => hBL B' (List.mem_cons_of_mem B hB')
    have hBe : (G.induce (B : Set V)).edgeFinset.card ≤ dp B.card := by
      rcases hB with ⟨h2, _⟩ | h2c
      · rw [h2]
        have hle1 : (G.induce (B : Set V)).edgeFinset.card ≤ 1 := by
          have hdeg_sum := (G.induce (B : Set V)).sum_degrees_eq_twice_card_edges
          have hcardB : Fintype.card ↑(B : Set V) = 2 := by simp [Fintype.card_coe, h2]
          have hdeg_le : ∀ x : ↑(B : Set V), (G.induce (B : Set V)).degree x ≤ 1 := by
            intro x
            have := (G.induce (B : Set V)).degree_lt_card_verts x
            omega
          have hsum_le : ∑ x : ↑(B : Set V), (G.induce (B : Set V)).degree x ≤ 2 := by
            calc ∑ x : ↑(B : Set V), (G.induce (B : Set V)).degree x ≤ ∑ _ : ↑(B : Set V), 1 :=
                Finset.sum_le_sum (fun x _ => hdeg_le x)
              _ = 2 := by simp [h2]
          omega
        omega
      · exact h2conn B h2c
    have hBge2 : 2 ≤ B.card := card_ge_two_of_isBlock hB
    have hih := ih hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hLsum : (L.map (fun B' => B'.card - 1)).sum = 0
    · have hLnil : L = [] := by
        cases L with
        | nil => rfl
        | cons B' L' =>
          have h2' := card_ge_two_of_isBlock (hL B' List.mem_cons_self)
          simp at hLsum; omega
      subst hLnil
      simp only [List.map_nil, List.sum_nil, add_zero]
      have : 1 + (B.card - 1) = B.card := by omega
      rw [this]; exact hBe
    · have h2L : 2 ≤ 1 + (L.map (fun B' => B'.card - 1)).sum := by omega
      have hc := hcut B.card (1 + (L.map (fun B' => B'.card - 1)).sum) hBge2 h2L
      have heq : B.card + (1 + (L.map (fun B' => B'.card - 1)).sum) - 1 =
          1 + (B.card - 1 + (L.map (fun B' => B'.card - 1)).sum) := by omega
      rw [heq] at hc
      omega

end GraphLib

/-!
# Shared Classical Extremal Cycle Backbone — Part 4: Dirac Long Cycle & Kopylov (1977)

Self-contained, lint.py-compliant Lean 4.33.1 formalization of:
1. Crossing-Neighborhood Cycle Lemma (5-line pure arithmetic proof):
   If `P = (x_0, ..., x_L)` is a path in `G`, `A ⊆ N(x_0) ∩ P`, `B ⊆ N(x_L) ∩ P`,
   and `min B < max A`, then `G` has a cycle of length `>= min (L + 1) (|A| + |B|)`.
2. Vine Lemma (Dirac 1952): If `G` is 2-connected and `max A <= min B`, a minimal vine of
   internally disjoint `P`-bridges from `[0, max A)` past `min B` yields a cycle of length
   `>= |A| + |B| + 1`.
3. `dirac_long_cycle_of_path`: Combining (1) and (2), in any 2-connected `G`, for any path
   `P = (x_0, ..., x_L)` with `A ⊆ N(x_0) ∩ P`, `B ⊆ N(x_L) ∩ P` (`|A|, |B| >= 1`),
   `G` has a cycle of length `>= min (L + 1) (|A| + |B|)`.
4. `dirac_long_cycle` (Dirac 1952): Every 2-connected graph of order `n >= 3` with minimum
   degree `>= d` (`d >= 2`) has a cycle of length `>= min n (2 * d)`.
5. `kopylov_circumference` (Kopylov 1977): Every 2-connected `C_{>= k}`-free graph (`5 <= k <= n`)
   satisfies `e(G) <= max (kopFn n k 2) (kopFn n k ((k - 1) / 2))`, where
   `kopFn n k t = (k - t) * (k - t - 1) / 2 + t * (n - (k - t))`.
-/

namespace GraphLib

open SimpleGraph Finset

/-! ### Section 1: Exact Cycle Constructors from Path + Chords / Disjoint Paths -/

/-- The exact Kopylov extremal function `h(n, k, t) = C(k - t, 2) + t * (n - (k - t))`. -/
def kopFn (n k t : ℕ) : ℕ :=
  (k - t) * (k - t - 1) / 2 + t * (n - (k - t))

/-- Given a path `f : Fin (L + 1) -> V` and an edge `f a ~ f b` with `a + 2 <= b <= L`,
we obtain `cycleGraph (b - a + 1) ⊑ G`. -/
theorem cycleGraph_of_path_chord {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ))
    {a b : ℕ} (hab : a + 2 ≤ b) (hb : b ≤ L)
    (hchord : G.Adj (f ⟨a, by omega⟩) (f ⟨b, by omega⟩)) :
    cycleGraph (b - a + 1) ⊑ G := by
  have : NeZero (b - a + 1) := ⟨by omega⟩
  let q : Fin (b - a + 1) → V := fun t => f ⟨a + t.val, by omega⟩
  apply cycleGraph_of_fin_adj (by omega : 3 ≤ b - a + 1) q
  · intro x y hxy
    have h1 := Fin.mk.inj (hfinj hxy)
    exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ b - a + 1) t
    dsimp only [q]
    by_cases hlt : t.val + 1 < b - a + 1
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos hlt]
      have heq1 : (⟨a + t.val, by omega⟩ : Fin (L + 1)) = (⟨a + t.val, by omega⟩ : Fin L).castSucc :=
        Fin.ext rfl
      have heq2 : (⟨a + (t + 1).val, by omega⟩ : Fin (L + 1)) = (⟨a + t.val, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp [ht1]; omega)
      rw [heq1, heq2]; exact hfadj ⟨a + t.val, by omega⟩
    · have htl : t.val = b - a := by omega
      have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg hlt]
      have heq1 : (⟨a + t.val, by omega⟩ : Fin (L + 1)) = ⟨b, by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨a + (t + 1).val, by omega⟩ : Fin (L + 1)) = ⟨a, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2]; exact hchord.symm

/-- Given a path `f : Fin (L + 1) -> V` and crossing chords `f 0 ~ f i` and `f L ~ f j`
with `j < i` (`0 <= j < i <= L`, `L >= 2`, `L + 2 - (i - j) >= 3`),
we obtain `cycleGraph (L + 2 - (i - j)) ⊑ G`. -/
theorem cycleGraph_of_crossing_chords {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    {i j : ℕ} (hj : j < i) (hi : i ≤ L) (h3 : 3 ≤ L + 2 - (i - j))
    (h0i : G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hLj : G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩)) :
    cycleGraph (L + 2 - (i - j)) ⊑ G := by
  set C := L + 2 - (i - j)
  have : NeZero C := ⟨by omega⟩
  -- Cycle order: f 0, f 1, ..., f j, f L, f (L - 1), ..., f i (total j + 1 + L - i + 1 = C)
  let q : Fin C → V := fun t =>
    if h1 : t.val ≤ j then f ⟨t.val, by omega⟩
    else f ⟨L + j + 1 - t.val, by omega⟩
  apply cycleGraph_of_fin_adj h3 q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (Fin.mk.inj (hfinj hab))
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ C) t
    dsimp only [q]
    by_cases h1 : t.val < j
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have heq1 : (⟨t.val, by omega⟩ : Fin (L + 1)) = (⟨t.val, by omega⟩ : Fin L).castSucc := rfl
      have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (L + 1)) = (⟨t.val, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp [ht1])
      rw [heq1, heq2]; exact hfadj ⟨t.val, by omega⟩
    · by_cases h2 : t.val = j
      · have ht1 : (t + 1).val = j + 1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have heq1 : (⟨t.val, by omega⟩ : Fin (L + 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨L + j + 1 - (t + 1).val, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact hLj.symm
      · by_cases h3' : t.val + 1 < C
        · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos h3']
          rw [dif_neg (by omega), dif_neg (by omega)]
          set p := L + j + 1 - (t.val + 1)
          have hp : p < L := by omega
          have heq1 : (⟨L + j + 1 - t.val, by omega⟩ : Fin (L + 1)) = (⟨p, hp⟩ : Fin L).succ :=
            Fin.ext (by simp [p]; omega)
          have heq2 : (⟨L + j + 1 - (t + 1).val, by omega⟩ : Fin (L + 1)) = (⟨p, hp⟩ : Fin L).castSucc :=
            Fin.ext (by simp [p, ht1])
          rw [heq1, heq2]; exact (hfadj ⟨p, hp⟩).symm
        · have htl : t.val = C - 1 := by omega
          have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg h3']
          rw [dif_neg (by omega), dif_pos (by omega)]
          have heq1 : (⟨L + j + 1 - t.val, by omega⟩ : Fin (L + 1)) = ⟨i, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1, heq2]; exact h0i.symm

/-- Crossing-Neighborhood Cycle Lemma (5-line proof):
If `f : Fin (L + 1) -> V` is a path (`L >= 2`), `A ⊆ [1, L]` are indices adjacent to `f 0`,
`B ⊆ [0, L - 1]` are indices adjacent to `f L`, and `∃ j ∈ B, ∃ i ∈ A, j < i`,
then `G` contains a cycle of length `>= min (L + 1) (A.card + B.card)`. -/
theorem crossing_cycle_ge {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 2 ≤ L)
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (A B : Finset ℕ)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hAadj : ∀ i ∈ A, ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hBadj : ∀ j ∈ B, ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
    (hcross : ∃ j ∈ B, ∃ i ∈ A, j < i)
    (h3 : 3 ≤ min (L + 1) (A.card + B.card)) :
    ∃ c : ℕ, min (L + 1) (A.card + B.card) ≤ c ∧ cycleGraph c ⊑ G := by
  set M := min (L + 1) (A.card + B.card)
  -- If there exist j ∈ B, i ∈ A with 1 <= i - j <= L + 2 - M, cycleGraph_of_crossing_chords wins!
  by_cases hgood : ∃ j ∈ B, ∃ i ∈ A, j < i ∧ i - j ≤ L + 2 - M
  · obtain ⟨j, hjB, i, hiA, hji, hgap⟩ := hgood
    obtain ⟨hiL, h0i⟩ := hAadj i hiA
    obtain ⟨hjL, hLj⟩ := hBadj j hjB
    refine ⟨L + 2 - (i - j), by omega,
      cycleGraph_of_crossing_chords f hfinj hfadj hji hiL (by omega) h0i hLj⟩
  · exfalso
    push Not at hgood
    set m := L + 2 - M
    have hm1 : 1 ≤ m := by omega
    -- Choose j* = max {j ∈ B | ∃ i ∈ A, j < i} and i* = min {i ∈ A | j* < i}
    let Bcr := B.filter (fun j => ∃ i ∈ A, j < i)
    have hBcr_ne : Bcr.Nonempty := by
      obtain ⟨j, hj, i, hi, hji⟩ := hcross
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, i, hi, hji⟩⟩
    set jstar := Bcr.max' hBcr_ne
    have hjstar_mem : jstar ∈ Bcr := Finset.max'_mem Bcr hBcr_ne
    have hjstarB : jstar ∈ B := (Finset.mem_filter.mp hjstar_mem).1
    have hAabv_ne : (A.filter (fun i => jstar < i)).Nonempty := by
      obtain ⟨i, hi, hji⟩ := (Finset.mem_filter.mp hjstar_mem).2
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hji⟩⟩
    set istar := (A.filter (fun i => jstar < i)).min' hAabv_ne
    have histar_mem : istar ∈ A.filter (fun i => jstar < i) := Finset.min'_mem _ hAabv_ne
    have histarA : istar ∈ A := (Finset.mem_filter.mp histar_mem).1
    have hji_star : jstar < istar := (Finset.mem_filter.mp histar_mem).2
    have hgap_big : m + 1 ≤ istar - jstar := by
      have := hgood jstar hjstarB istar histarA hji_star
      omega
    -- Left bound: |A ∩ [1, jstar]| + |B ∩ [0, jstar]| <= jstar + 1
    let AL := A.filter (fun i => i ≤ jstar)
    let AR := A.filter (fun i => istar ≤ i)
    let BL := B.filter (fun j => j ≤ jstar)
    let BR := B.filter (fun j => istar ≤ j)
    have hAsplit : A = AL ∪ AR := by
      ext i; simp only [AL, AR, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        by_cases hle : i ≤ jstar
        · exact Or.inl ⟨hi, hle⟩
        · right; refine ⟨hi, ?_⟩
          exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hi, by omega⟩)
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hBsplit : B = BL ∪ BR := by
      ext j; simp only [BL, BR, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        by_cases hle : j ≤ jstar
        · exact Or.inl ⟨hj, hle⟩
        · right; refine ⟨hj, ?_⟩
          by_contra hlt
          have hmem : j ∈ Bcr := Finset.mem_filter.mpr ⟨hj, istar, histarA, by omega⟩
          have := Finset.le_max' Bcr j hmem
          omega
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    -- On [1, jstar]: AL and ((BL.erase jstar).image (· + 1)) are disjoint subsets of Icc 1 jstar!
    have hLeft : AL.card + BL.card ≤ jstar + 1 := by
      let BL' := (BL.erase jstar).image (· + 1)
      have hdisj : Disjoint AL BL' := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        rw [Finset.mem_image] at hiB
        obtain ⟨j, hj, rfl⟩ := hiB
        have hjB : j ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
        have hiA' : j + 1 ∈ A := (Finset.mem_filter.mp hiA).1
        have := hgood j hjB (j + 1) hiA' (by omega)
        omega
      have hsub : AL ∪ BL' ⊆ Finset.Icc 1 jstar := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · rw [Finset.mem_filter] at h
          have h1 := Finset.mem_Icc.mp (hAsub h.1)
          exact Finset.mem_Icc.mpr ⟨h1.1, h.2⟩
        · rw [Finset.mem_image] at h
          obtain ⟨j, hj, rfl⟩ := h
          rw [Finset.mem_erase, Finset.mem_filter] at hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard_u : (AL ∪ BL').card ≤ jstar := by
        have := Finset.card_le_card hsub; simpa using this
      rw [Finset.card_union_of_disjoint hdisj] at hcard_u
      have hBL'_card : BL'.card = (BL.erase jstar).card :=
        Finset.card_image_of_injective _ (fun _ _ h => by omega)
      have hBL_er : BL.card - 1 ≤ (BL.erase jstar).card := Finset.pred_card_le_card_erase
      omega
    -- On [istar, L]: every i ∈ AR and j ∈ BR satisfy i <= j (by maximality of jstar!),
    -- so max AR <= min BR, giving AR.card + BR.card <= L - istar + 1!
    have histar_le_L : istar ≤ L := (Finset.mem_Icc.mp (hAsub histarA)).2
    have hRight : AR.card + BR.card ≤ L - istar + 1 := by
      by_cases hBR_empty : BR = ∅
      · rw [hBR_empty, Finset.card_empty, add_zero]
        have hsub : AR ⊆ Finset.Icc istar L := by
          intro i hi; rw [Finset.mem_filter] at hi
          exact Finset.mem_Icc.mpr ⟨hi.2, (Finset.mem_Icc.mp (hAsub hi.1)).2⟩
        have := Finset.card_le_card hsub; simp only [Nat.card_Icc] at this; omega
      · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hBR_empty
        have hAR_ne : AR.Nonempty := ⟨istar, Finset.mem_filter.mpr ⟨histarA, le_rfl⟩⟩
        set amax := AR.max' hAR_ne
        have hamaxA : amax ∈ A := (Finset.mem_filter.mp (Finset.max'_mem AR hAR_ne)).1
        have hAR_sub : AR ⊆ Finset.Icc istar amax := by
          intro i hi; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.le_max' AR i hi⟩
        have hBR_sub : BR ⊆ Finset.Ico amax L := by
          intro j hj
          have hjB : j ∈ B := (Finset.mem_filter.mp hj).1
          have hjL : j < L := (Finset.mem_Ico.mp (hBsub hjB)).2
          have hj_ge : amax ≤ j := by
            by_contra hlt
            have hmem : j ∈ Bcr := Finset.mem_filter.mpr ⟨hjB, amax, hamaxA, by omega⟩
            have hle := Finset.le_max' Bcr j hmem
            have hj_ge_i : istar ≤ j := (Finset.mem_filter.mp hj).2
            omega
          exact Finset.mem_Ico.mpr ⟨hj_ge, hjL⟩
        have h1 := Finset.card_le_card hAR_sub
        have h2 := Finset.card_le_card hBR_sub
        simp only [Nat.card_Icc, Nat.card_Ico] at h1 h2
        have hamax_le : amax ≤ L := (Finset.mem_Icc.mp (hAsub hamaxA)).2
        have histar_le : istar ≤ amax := Finset.le_max' AR istar (Finset.mem_filter.mpr ⟨histarA, le_rfl⟩)
        omega
    have hAcard : A.card ≤ AL.card + AR.card := by
      calc A.card = (AL ∪ AR).card := congrArg Finset.card hAsplit
        _ ≤ AL.card + AR.card := Finset.card_union_le _ _
    have hBcard : B.card ≤ BL.card + BR.card := by
      calc B.card = (BL ∪ BR).card := congrArg Finset.card hBsplit
        _ ≤ BL.card + BR.card := Finset.card_union_le _ _
    omega

/-! ### Section 2: Dirac's 1952 Vine Lemma & Two-Connected Long Cycle Theorem -/

/-- Two vertex-disjoint simple paths in `G` (represented as injective `Fin` arrays) whose
interiors are disjoint from each other and from a forbidden set, plus a cycle-closing helper
when joined by two vertex-disjoint caps. -/
theorem cycleGraph_of_two_disjoint_paths {V : Type*} {G : SimpleGraph V} {l1 l2 : ℕ}
    (hl : 3 ≤ l1 + l2)
    (p1 : Fin (l1 + 1) → V) (hp1inj : Function.Injective p1)
    (hp1adj : ∀ i : Fin l1, G.Adj (p1 i.castSucc) (p1 i.succ))
    (p2 : Fin (l2 + 1) → V) (hp2inj : Function.Injective p2)
    (hp2adj : ∀ i : Fin l2, G.Adj (p2 i.castSucc) (p2 i.succ))
    (h0 : p1 0 = p2 0) (hlast : p1 (Fin.last l1) = p2 (Fin.last l2))
    (hint : ∀ a : Fin (l1 + 1), ∀ b : Fin (l2 + 1),
      0 < a.val → a.val < l1 → p1 a ≠ p2 b)
    (hl1_pos : 1 ≤ l1) (hl2_pos : 1 ≤ l2) :
    cycleGraph (l1 + l2) ⊑ G := by
  have : NeZero (l1 + l2) := ⟨by omega⟩
  -- Cyclic order: p1 0, p1 1, ..., p1 (l1 - 1), p2 l2 (= p1 l1), p2 (l2 - 1), ..., p2 1
  let q : Fin (l1 + l2) → V := fun t =>
    if h : t.val < l1 then p1 ⟨t.val, by omega⟩
    else p2 ⟨l1 + l2 - t.val, by omega⟩
  apply cycleGraph_of_fin_adj hl q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (Fin.mk.inj (hp1inj hab))
    · by_cases ha0 : a.val = 0
      · have hpa : p1 ⟨a.val, by omega⟩ = p2 0 := by
          have : (⟨a.val, by omega⟩ : Fin (l1 + 1)) = 0 := Fin.ext ha0
          rw [this, h0]
        rw [hpa] at hab
        have h0val : (0 : Fin (l2 + 1)).val = l1 + l2 - b.val := congrArg Fin.val (hp2inj hab)
        simp at h0val; omega
      · exact absurd hab (hint ⟨a.val, by omega⟩ ⟨l1 + l2 - b.val, by omega⟩ (by dsimp; omega) ha1)
    · by_cases hb0 : b.val = 0
      · have hpb : p1 ⟨b.val, by omega⟩ = p2 0 := by
          have : (⟨b.val, by omega⟩ : Fin (l1 + 1)) = 0 := Fin.ext hb0
          rw [this, h0]
        rw [hpb] at hab
        have h0val : l1 + l2 - a.val = (0 : Fin (l2 + 1)).val := congrArg Fin.val (hp2inj hab)
        simp at h0val; omega
      · exact absurd hab.symm (hint ⟨b.val, by omega⟩ ⟨l1 + l2 - a.val, by omega⟩ (by dsimp; omega) hb1')
    · have := Fin.mk.inj (hp2inj hab); exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ l1 + l2) t
    dsimp only [q]
    by_cases h1 : t.val + 1 < l1
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have heq1 : (⟨t.val, by omega⟩ : Fin (l1 + 1)) = (⟨t.val, by omega⟩ : Fin l1).castSucc := rfl
      have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (l1 + 1)) = (⟨t.val, by omega⟩ : Fin l1).succ :=
        Fin.ext (by simp [ht1])
      rw [heq1, heq2]; exact hp1adj ⟨t.val, by omega⟩
    · by_cases h2 : t.val + 1 = l1
      · have ht1 : (t + 1).val = l1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have heq2 : p2 ⟨l1 + l2 - (t + 1).val, by omega⟩ = p1 (Fin.last l1) := by
          have : (⟨l1 + l2 - (t + 1).val, by omega⟩ : Fin (l2 + 1)) = Fin.last l2 :=
            Fin.ext (by simp [Fin.last, ht1])
          rw [this, ← hlast]
        rw [heq2]
        have heq1 : (⟨t.val, by omega⟩ : Fin (l1 + 1)) = (⟨t.val, by omega⟩ : Fin l1).castSucc := rfl
        have heql : Fin.last l1 = (⟨t.val, by omega⟩ : Fin l1).succ :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [heq1, heql]; exact hp1adj ⟨t.val, by omega⟩
      · by_cases h3 : t.val + 1 < l1 + l2
        · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos h3]
          rw [dif_neg (by omega), dif_neg (by omega)]
          set p := l1 + l2 - (t.val + 1)
          have hp : p < l2 := by omega
          have heq1 : (⟨l1 + l2 - t.val, by omega⟩ : Fin (l2 + 1)) = (⟨p, hp⟩ : Fin l2).succ :=
            Fin.ext (by simp [p]; omega)
          have heq2 : (⟨l1 + l2 - (t + 1).val, by omega⟩ : Fin (l2 + 1)) = (⟨p, hp⟩ : Fin l2).castSucc :=
            Fin.ext (by simp [p, ht1])
          rw [heq1, heq2]; exact (hp2adj ⟨p, hp⟩).symm
        · have htl : t.val = l1 + l2 - 1 := by omega
          have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg h3]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have heq1 : (⟨l1 + l2 - t.val, by omega⟩ : Fin (l2 + 1)) = (⟨0, by omega⟩ : Fin l2).succ :=
            Fin.ext (by simp; omega)
          have heq2 : p1 ⟨(t + 1).val, by omega⟩ = p2 (⟨0, by omega⟩ : Fin l2).castSucc := by
            have h1' : (⟨(t + 1).val, by omega⟩ : Fin (l1 + 1)) = 0 := Fin.ext ht1
            rw [h1', h0]; rfl
          rw [heq1, heq2]; exact (hp2adj ⟨0, by omega⟩).symm

/-- A bridge over a path `f : Fin (L + 1) -> V`: a simple path of length `len >= 1`
starting at `f s`, ending at `f t` (`s < t <= L`), with all internal vertices outside `Im(f)`. -/
structure PathBridge {V : Type*} (G : SimpleGraph V) {L : ℕ} (f : Fin (L + 1) → V) where
  s : ℕ
  t : ℕ
  hs : s < t
  ht : t ≤ L
  len : ℕ
  hlen : 1 ≤ len
  pts : Fin (len + 1) → V
  hinj : Function.Injective pts
  h0 : pts 0 = f ⟨s, by omega⟩
  hlast : pts (Fin.last len) = f ⟨t, by omega⟩
  hadj : ∀ i : Fin len, G.Adj (pts i.castSucc) (pts i.succ)
  hint : ∀ i : Fin (len + 1), 0 < i.val → i.val < len → ∀ j : Fin (L + 1), pts i ≠ f j

/-- Given a 2-connected graph `G`, a path `f : Fin (L + 1) -> V`, and any cut index `0 < m < L`,
there exists a `PathBridge G f` jumping strictly across `m` (`b.s < m < b.t`). -/
theorem exists_bridge_across {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (m : ℕ) (hm0 : 0 < m) (hmL : m < L) :
    ∃ b : PathBridge G f, b.s < m ∧ m < b.t := by
  classical
  have hconn := h2c.2 (f ⟨m, by omega⟩)
  have h0ne : f ⟨0, by omega⟩ ≠ f ⟨m, by omega⟩ := fun h => by
    have := Fin.mk.inj (hfinj h); omega
  have hLne : f ⟨L, by omega⟩ ≠ f ⟨m, by omega⟩ := fun h => by
    have := Fin.mk.inj (hfinj h); omega
  -- Consider all simple paths in G - f m from {f i | i < m} to {f j | j > m}; pick one of minimal length!
  let Good : ℕ → Prop := fun len =>
    ∃ (s t : ℕ) (hs : s < m) (ht : m < t) (htL : t ≤ L) (q : Fin (len + 1) → V),
      Function.Injective q ∧ q 0 = f ⟨s, by omega⟩ ∧ q (Fin.last len) = f ⟨t, by omega⟩ ∧
      (∀ i : Fin len, G.Adj (q i.castSucc) (q i.succ)) ∧
      (∀ i : Fin (len + 1), q i ≠ f ⟨m, by omega⟩)
  have hex : ∃ len, Good len := by
    obtain ⟨w⟩ := hconn.preconnected ⟨f ⟨0, by omega⟩, h0ne⟩ ⟨f ⟨L, by omega⟩, hLne⟩
    let p := w.toPath
    obtain ⟨q, hqinj, hq0, hqlast, hqadj⟩ := exists_fin_of_hasPath ⟨p.1, p.2, rfl⟩
    refine ⟨p.1.length, 0, L, hm0, hmL, le_rfl, fun i => (q i).val,
      Subtype.val_injective.comp hqinj, congrArg Subtype.val hq0, congrArg Subtype.val hqlast,
      hqadj, fun i => (q i).2⟩
  let len := Nat.find hex
  have hspec := Nat.find_spec hex
  have hmin : ∀ l < len, ¬ Good l := fun l hl => Nat.find_min hex hl
  obtain ⟨s, t, hs, ht, htL, q, hqinj, hq0, hqlast, hqadj, hqnom⟩ := hspec
  have hlen_pos : 1 ≤ len := by
    by_contra h0
    have hl0 : len = 0 := by omega
    have heq : f ⟨s, by omega⟩ = f ⟨t, by omega⟩ := by
      rw [← hq0, ← hqlast]
      congr 1; exact Fin.ext (by dsimp [Fin.last]; exact hl0.symm)
    have := Fin.mk.inj (hfinj heq); omega
  -- By minimality of len, no internal vertex q i (0 < i < len) lies on f!
  have hint : ∀ i : Fin (len + 1), 0 < i.val → i.val < len → ∀ j : Fin (L + 1), q i ≠ f j := by
    intro i hi0 hilen j heq
    have hj_ne_m : j.val ≠ m := by
      intro hjm; apply hqnom i; rw [heq]; congr 1; exact Fin.ext hjm
    by_cases hjm : j.val < m
    · -- Suffix from i to len is a strictly shorter Good path!
      apply hmin (len - i.val) (by omega)
      refine ⟨j.val, t, hjm, ht, htL, fun r => q ⟨i.val + r.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab; have := Fin.mk.inj (hqinj hab); exact Fin.ext (by omega)
      · dsimp only
        have : (⟨i.val + (0 : Fin (len - i.val + 1)).val, by omega⟩ : Fin (len + 1)) = i :=
          Fin.ext (by simp)
        rw [this, heq]
      · dsimp only
        have : (⟨i.val + (Fin.last (len - i.val)).val, by omega⟩ : Fin (len + 1)) = Fin.last len :=
          Fin.ext (by simp [Fin.last]; omega)
        rw [this, hqlast]
      · intro r; dsimp only
        have heq1 : (⟨i.val + r.castSucc.val, by omega⟩ : Fin (len + 1)) =
            (⟨i.val + r.val, by omega⟩ : Fin len).castSucc := Fin.ext (by simp)
        have heq2 : (⟨i.val + r.succ.val, by omega⟩ : Fin (len + 1)) =
            (⟨i.val + r.val, by omega⟩ : Fin len).succ := Fin.ext (by simp; omega)
        rw [heq1, heq2]; exact hqadj ⟨i.val + r.val, by omega⟩
      · intro r; exact hqnom _
    · -- Prefix from 0 to i is a strictly shorter Good path!
      apply hmin i.val hilen
      refine ⟨s, j.val, hs, by omega, by omega, fun r => q ⟨r.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab; exact Fin.ext (Fin.mk.inj (hqinj hab))
      · exact hq0
      · dsimp only
        have : (⟨(Fin.last i.val).val, by omega⟩ : Fin (len + 1)) = i := Fin.ext (by simp [Fin.last])
        rw [this, heq]
      · intro r; dsimp only
        have heq1 : (⟨r.castSucc.val, by omega⟩ : Fin (len + 1)) = (⟨r.val, by omega⟩ : Fin len).castSucc := rfl
        have heq2 : (⟨r.succ.val, by omega⟩ : Fin (len + 1)) = (⟨r.val, by omega⟩ : Fin len).succ := rfl
        rw [heq1, heq2]; exact hqadj ⟨r.val, by omega⟩
      · intro r; exact hqnom _
  exact ⟨⟨s, t, by omega, htL, len, hlen_pos, q, hqinj, hq0, hqlast, hqadj, hint⟩, hs, ht⟩

/-- Helper: concatenate two paths `p1 : a -> b` (len l1) and `p2 : b -> c` (len l2) that share ONLY `b`. -/
theorem concat_disjoint_paths {V : Type*} {G : SimpleGraph V} {l1 l2 : ℕ}
    (p1 : Fin (l1 + 1) → V) (hp1inj : Function.Injective p1)
    (hp1adj : ∀ i : Fin l1, G.Adj (p1 i.castSucc) (p1 i.succ))
    (p2 : Fin (l2 + 1) → V) (hp2inj : Function.Injective p2)
    (hp2adj : ∀ i : Fin l2, G.Adj (p2 i.castSucc) (p2 i.succ))
    (hjoin : p1 (Fin.last l1) = p2 0)
    (hdisj : ∀ (a : Fin (l1 + 1)) (b : Fin (l2 + 1)), a.val < l1 → 0 < b.val → p1 a ≠ p2 b) :
    ∃ p : Fin (l1 + l2 + 1) → V,
      Function.Injective p ∧
      p 0 = p1 0 ∧
      p (Fin.last (l1 + l2)) = p2 (Fin.last l2) ∧
      (∀ i : Fin (l1 + l2), G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i : Fin (l1 + l2 + 1), (∃ a : Fin (l1 + 1), p i = p1 a) ∨ (∃ b : Fin (l2 + 1), p i = p2 b)) := by
  let p : Fin (l1 + l2 + 1) → V := fun t =>
    if h : t.val ≤ l1 then p1 ⟨t.val, by omega⟩
    else p2 ⟨t.val - l1, by omega⟩
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [p] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (Fin.mk.inj (hp1inj hab))
    · by_cases hal : a.val = l1
      · have : p1 ⟨a.val, by omega⟩ = p2 0 := by
          have : (⟨a.val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 := Fin.ext (by simp [Fin.last, hal])
          rw [this, hjoin]
        rw [this] at hab
        have h0val : (0 : Fin (l2 + 1)).val = b.val - l1 := congrArg Fin.val (hp2inj hab)
        simp at h0val; omega
      · exact absurd hab (hdisj ⟨a.val, by omega⟩ ⟨b.val - l1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    · by_cases hbl : b.val = l1
      · have : p1 ⟨b.val, by omega⟩ = p2 0 := by
          have : (⟨b.val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 := Fin.ext (by simp [Fin.last, hbl])
          rw [this, hjoin]
        rw [this] at hab
        have h0val : a.val - l1 = (0 : Fin (l2 + 1)).val := congrArg Fin.val (hp2inj hab)
        simp at h0val; omega
      · exact absurd hab.symm (hdisj ⟨b.val, by omega⟩ ⟨a.val - l1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    · have := Fin.mk.inj (hp2inj hab); exact Fin.ext (by omega)
  · dsimp only [p]; rw [dif_pos (by simp)]; rfl
  · dsimp only [p]
    by_cases hl2 : l2 = 0
    · subst hl2; rw [dif_pos (by simp [Fin.last])]
      have : (⟨(Fin.last (l1 + 0)).val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 :=
        Fin.ext (by simp [Fin.last])
      rw [this, hjoin]; rfl
    · rw [dif_neg (by simp [Fin.last]; omega)]
      congr 1; apply Fin.ext; simp [Fin.last]
  · intro i
    have hi := i.isLt
    dsimp only [p]
    by_cases h1 : i.val + 1 ≤ l1
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      have heq1 : (⟨i.castSucc.val, by simp; omega⟩ : Fin (l1 + 1)) = (⟨i.val, by omega⟩ : Fin l1).castSucc := rfl
      have heq2 : (⟨i.succ.val, by simp; omega⟩ : Fin (l1 + 1)) = (⟨i.val, by omega⟩ : Fin l1).succ := rfl
      rw [heq1, heq2]; exact hp1adj ⟨i.val, by omega⟩
    · by_cases h2 : i.val = l1
      · rw [dif_pos (by simp [h2]), dif_neg (by simp [Fin.succ]; omega)]
        have heq1 : p1 ⟨i.castSucc.val, by simp; omega⟩ = p2 (⟨0, by omega⟩ : Fin l2).castSucc := by
          have : (⟨i.castSucc.val, by simp; omega⟩ : Fin (l1 + 1)) = Fin.last l1 :=
            Fin.ext (by simp [Fin.last, h2])
          rw [this, hjoin]; rfl
        have heq2 : (⟨i.succ.val - l1, by omega⟩ : Fin (l2 + 1)) = (⟨0, by omega⟩ : Fin l2).succ :=
          Fin.ext (by simp [Fin.succ, h2])
        rw [heq1, heq2]; exact hp2adj ⟨0, by omega⟩
      · rw [dif_neg (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
        have heq1 : (⟨i.castSucc.val - l1, by omega⟩ : Fin (l2 + 1)) =
            (⟨i.val - l1, by omega⟩ : Fin l2).castSucc := Fin.ext (by simp)
        have heq2 : (⟨i.succ.val - l1, by omega⟩ : Fin (l2 + 1)) =
            (⟨i.val - l1, by omega⟩ : Fin l2).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact hp2adj ⟨i.val - l1, by omega⟩
  · intro i; dsimp only [p]; split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- A valid vine of length `m >= 1` from `a` to `b` (`a <= b`) over a path `f : Fin (L + 1) -> V`:
a list of `m` `PathBridge G f` with `s_0 < a < t_0`, `s_{r+1} < t_r < t_{r+1}`, and `b < t_{m-1}`. -/
def IsVine {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin (L + 1) → V}
    (a b : ℕ) (vs : List (PathBridge G f)) : Prop :=
  vs ≠ [] ∧
  (∀ h : vs ≠ [], (vs.head h).s < a ∧ a < (vs.head h).t) ∧
  (∀ h : vs ≠ [], b < (vs.getLast h).t) ∧
  (∀ r (hr : r + 1 < vs.length),
    vs[r + 1].s < vs[r].t ∧ vs[r].t < vs[r + 1].t)

/-- Existence of a vine from `a` to `b` (`0 < a <= b < L`) in any 2-connected graph! -/
theorem exists_vine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (a b : ℕ) (ha0 : 0 < a) (hab : a ≤ b) (hbL : b < L) :
    ∃ vs : List (PathBridge G f), IsVine a b vs := by
  -- Strong induction on `b - t_last`, starting from a single bridge across `a`!
  obtain ⟨b0, hb0s, hb0t⟩ := exists_bridge_across G h2c f hfinj a ha0 (by omega)
  suffices h : ∀ d : ℕ, ∀ vs : List (PathBridge G f),
      (hne : vs ≠ []) →
      (vs.head hne).s < a ∧ a < (vs.head hne).t →
      (∀ r (hr : r + 1 < vs.length), vs[r + 1].s < vs[r].t ∧ vs[r].t < vs[r + 1].t) →
      L - (vs.getLast hne).t ≤ d →
      ∃ vs' : List (PathBridge G f), IsVine a b vs' by
    exact h (L - b0.t) [b0] (by simp) ⟨hb0s, hb0t⟩ (by intro r hr; simp at hr) le_rfl
  intro d
  induction d with
  | zero =>
    intro vs hne hhead hstep hdist
    refine ⟨vs, hne, fun _ => hhead, fun _ => ?_, hstep⟩
    have := (vs.getLast hne).ht; omega
  | succ d ih =>
    intro vs hne hhead hstep hdist
    by_cases hdone : b < (vs.getLast hne).t
    · exact ⟨vs, hne, fun _ => hhead, fun _ => hdone, hstep⟩
    -- Otherwise t_last <= b < L, so pick a bridge across t_last and append!
    set tl := (vs.getLast hne).t
    have htl_pos : 0 < tl := by
      have : 0 < (vs.head hne).t := by omega
      -- Actually tl >= a > 0 (by monotonicity of t along vs!)
      have hmono : ∀ r (hr : r < vs.length), a < vs[r].t := by
        intro r
        induction r with
        | zero => intro _; simpa [List.head_eq_getElem_zero] using hhead.2
        | succ r ihr =>
          intro hr
          have h1 := ihr (by omega)
          have h2 := (hstep r hr).2
          omega
      have hlen_pos : 0 < vs.length := List.length_pos_iff.mpr hne
      have hlast_eq : vs.getLast hne = vs[vs.length - 1]'(by omega) :=
        List.getLast_eq_getElem hne
      have := hmono (vs.length - 1) (by omega)
      rw [← hlast_eq] at this; omega
    obtain ⟨bnew, hbns, hbnt⟩ := exists_bridge_across G h2c f hfinj tl htl_pos (by omega)
    let vs1 := vs ++ [bnew]
    have hne1 : vs1 ≠ [] := by simp [vs1]
    have hhead1 : (vs1.head hne1).s < a ∧ a < (vs1.head hne1).t := by
      simpa [vs1, List.head_append_of_ne_nil hne] using hhead
    have hlast1 : vs1.getLast hne1 = bnew := by simp [vs1]
    have hstep1 : ∀ r (hr : r + 1 < vs1.length), vs1[r + 1].s < vs1[r].t ∧ vs1[r].t < vs1[r + 1].t := by
      intro r hr
      simp only [vs1, List.length_append, List.length_singleton] at hr
      by_cases hr1 : r + 1 < vs.length
      · simp only [vs1, List.getElem_append_left (by omega : r < vs.length),
          List.getElem_append_left hr1]
        exact hstep r hr1
      · have hreq : r = vs.length - 1 := by omega
        have hlen_pos : 0 < vs.length := List.length_pos_iff.mpr hne
        simp only [vs1, List.getElem_append_left (by omega : r < vs.length),
          List.getElem_append_right (by omega : vs.length ≤ r + 1)]
        have hlast_eq : vs[r]'(by omega) = vs.getLast hne := by
          rw [List.getLast_eq_getElem hne]; congr 1
        have hidx0 : r + 1 - vs.length = 0 := by omega
        simp only [hidx0, List.getElem_singleton, hlast_eq]
        exact ⟨hbns, hbnt⟩
    exact ih vs1 hne1 hhead1 hstep1 (by rw [hlast1]; omega)

/-- Minimal vine properties: taking a vine `vs` minimizing `vs.length` automatically guarantees:
1. `vs[1].s >= a` (if `vs.length >= 2`),
2. `vs[vs.length - 2].t <= b` (if `vs.length >= 2`),
3. `vs[r].t <= vs[r + 2].s` (for all `r + 2 < vs.length`), and
4. Any two bridges `vs[r1]` and `vs[r2]` (`r1 < r2`) have **disjoint interiors**! -/
theorem exists_minimal_vine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (a b : ℕ) (ha0 : 0 < a) (hab : a ≤ b) (hbL : b < L) :
    ∃ vs : List (PathBridge G f),
      IsVine a b vs ∧
      (∀ h : 1 < vs.length, a ≤ vs[1].s) ∧
      (∀ h : 1 < vs.length, (vs[vs.length - 2]'(by omega)).t ≤ b) ∧
      (∀ r (hr : r + 2 < vs.length), (vs[r]'(by omega)).t ≤ vs[r + 2].s) ∧
      (∀ r1 r2 (hr1 : r1 < vs.length) (hr2 : r2 < vs.length), r1 < r2 →
        ∀ (i1 : Fin (vs[r1].len + 1)) (i2 : Fin (vs[r2].len + 1)),
          0 < i1.val → i1.val < vs[r1].len → 0 < i2.val → i2.val < vs[r2].len →
          vs[r1].pts i1 ≠ vs[r2].pts i2) := by
  classical
  let HasLen : ℕ → Prop := fun m => ∃ vs : List (PathBridge G f), vs.length = m ∧ IsVine a b vs
  have hex : ∃ m, HasLen m := by
    obtain ⟨vs, hvs⟩ := exists_vine G h2c f hfinj a b ha0 hab hbL
    exact ⟨vs.length, vs, rfl, hvs⟩
  let m := Nat.find hex
  obtain ⟨vs, hlen, hvine⟩ := Nat.find_spec hex
  have hmin : ∀ k < m, ¬ HasLen k := fun k hk => Nat.find_min hex hk
  obtain ⟨hne, hhead, hlast, hstep⟩ := hvine
  refine ⟨vs, ⟨hne, hhead, hlast, hstep⟩, ?_, ?_, ?_, ?_⟩
  · -- (1) vs[1].s >= a (else drop vs[0]!)
    intro h1
    by_contra hlt
    apply hmin (m - 1) (by omega)
    let vs' := vs.tail
    have hlen' : vs'.length = m - 1 := by rw [List.length_tail, hlen]
    have hne' : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨vs', hlen', hne', ?_, ?_, ?_⟩
    · intro _
      have hhd : vs'.head hne' = vs[1] := by
        cases vs with
        | nil => simp at h1
        | cons x xs =>
          cases xs with
          | nil => simp at h1
          | cons y ys => rfl
      rw [hhd]
      have ht1 : a < vs[1].t := by
        have h0 := (hhead hne).2
        rw [List.head_eq_getElem_zero] at h0
        have h01 : vs[0].t < vs[1].t := (hstep 0 h1).2; omega
      exact ⟨by omega, ht1⟩
    · intro _
      have hgl : vs'.getLast hne' = vs.getLast hne := by
        cases vs with
        | nil => simp at h1
        | cons x xs =>
          cases xs with
          | nil => simp at h1
          | cons y ys => rfl
      rw [hgl]; exact hlast hne
    · intro r hr
      have hr' : r + 1 + 1 < vs.length := by simp [vs'] at hr; omega
      have hget : ∀ k (hk : k < vs'.length), vs'[k] = vs[k + 1]'(by simp [vs'] at hk; omega) := by
        intro k hk; cases vs with
        | nil => simp at h1
        | cons x xs => rfl
      rw [hget r (by omega), hget (r + 1) hr]
      exact hstep (r + 1) hr'
  · -- (2) vs[m - 2].t <= b (else drop last element!)
    intro h1
    by_contra hgt
    apply hmin (m - 1) (by omega)
    let vs' := vs.dropLast
    have hlen' : vs'.length = m - 1 := by rw [List.length_dropLast, hlen]
    have hne' : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨vs', hlen', hne', ?_, ?_, ?_⟩
    · intro _
      have hhd : vs'.head hne' = vs.head hne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        exact List.getElem_dropLast (by rw [List.length_dropLast]; omega)
      rw [hhd]; exact hhead hne
    · intro _
      have hgl : vs'.getLast hne' = vs[vs.length - 2]'(by omega) := by
        rw [List.getLast_eq_getElem hne']
        have hlen_dl : vs.dropLast.length = vs.length - 1 := List.length_dropLast
        have hdl : vs'[vs'.length - 1]'(by dsimp only [vs']; omega) = vs[vs'.length - 1]'(by dsimp only [vs']; omega) :=
          List.getElem_dropLast (by dsimp only [vs']; omega)
        rw [hdl]; congr 1; dsimp only [vs']; omega
      rw [hgl]; omega
    · intro r hr
      have hlen_dl : vs.dropLast.length = vs.length - 1 := List.length_dropLast
      have h1' : vs'[r]'(by dsimp only [vs'] at hr ⊢; omega) = vs[r]'(by dsimp only [vs'] at hr; omega) :=
        List.getElem_dropLast (by dsimp only [vs'] at hr ⊢; omega)
      have h2' : vs'[r + 1]'hr = vs[r + 1]'(by dsimp only [vs'] at hr; omega) := List.getElem_dropLast hr
      rw [h1', h2']
      exact hstep r (by dsimp only [vs'] at hr; omega)
  · -- (3) vs[r].t <= vs[r + 2].s (else drop vs[r + 1]!)
    intro r hr
    by_contra hlt
    apply hmin (m - 1) (by omega)
    let vs' := vs.eraseIdx (r + 1)
    have hlen' : vs'.length = m - 1 := by rw [List.length_eraseIdx_of_lt (by omega), hlen]
    have hne' : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlen_er : (vs.eraseIdx (r + 1)).length = vs.length - 1 := List.length_eraseIdx_of_lt (by omega)
    have hget_lt : ∀ k (hk : k ≤ r), vs'[k]'(by dsimp only [vs']; omega) =
        vs[k]'(by omega) := fun k hk => List.getElem_eraseIdx_of_lt (by omega) (by omega)
    have hget_ge : ∀ k (hk : r + 1 ≤ k) (hk2 : k < vs'.length),
        vs'[k] = vs[k + 1]'(by rw [List.length_eraseIdx_of_lt (by omega)] at hk2; omega) :=
      fun k hk hk2 => List.getElem_eraseIdx_of_ge (by omega) hk
    refine ⟨vs', hlen', hne', ?_, ?_, ?_⟩
    · intro _
      rw [List.head_eq_getElem_zero, hget_lt 0 (Nat.zero_le r), ← List.head_eq_getElem_zero hne]
      exact hhead hne
    · intro _
      rw [List.getLast_eq_getElem hne', hget_ge (vs'.length - 1) (by omega) (by omega)]
      have hlast_eq : vs[vs'.length - 1 + 1]'(by omega) = vs.getLast hne := by
        rw [List.getLast_eq_getElem hne]; congr 1; omega
      rw [hlast_eq]; exact hlast hne
    · intro k hk
      by_cases hk1 : k < r
      · rw [hget_lt k (by omega), hget_lt (k + 1) (by omega)]; exact hstep k (by omega)
      · by_cases hk2 : k = r
        · subst hk2
          rw [hget_lt k le_rfl, hget_ge (k + 1) le_rfl hk]
          have h1 := (hstep k (by omega)).2
          have h2 := (hstep (k + 1) (by omega)).2
          have hlt' : vs[k + 1 + 1].s < vs[k].t := by
            change vs[k + 2].s < vs[k].t; omega
          exact ⟨hlt', lt_trans h1 h2⟩
        · rw [hget_ge k (by omega) (by omega), hget_ge (k + 1) (by omega) hk]
          exact hstep (k + 1) (by omega)
  · -- (4) Disjoint interiors: if vs[r1] and vs[r2] (r1 < r2) share an internal vertex,
    -- shortcut vs[r1..r2] into ONE bridge, strictly decreasing vine length!
    intro r1 r2 hr1 hr2 hr12 i1 i2 hi1_0 hi1_l hi2_0 hi2_l hsame
    have ht_mono : ∀ a1 a2 (ha1 : a1 < vs.length) (ha2 : a2 < vs.length), a1 < a2 → vs[a1].t < vs[a2].t := by
      intro a1 a2
      induction a2 with
      | zero => intro _ _ h; omega
      | succ k ih =>
        intro ha1 ha2 hlt
        by_cases heq : a1 = k
        · subst heq; exact (hstep a1 ha2).2
        · have h1 := ih ha1 (by omega) (by omega)
          have h2 := (hstep k ha2).2
          omega
    let b1 := vs[r1]
    let b2 := vs[r2]
    have hb12_t : b1.t < b2.t := ht_mono r1 r2 hr1 hr2 hr12
    have hb1s_lt_b2t : b1.s < b2.t := lt_trans b1.hs hb12_t
    have hb1_ht : b1.t ≤ L := b1.ht
    have hb2_ht : b2.t ≤ L := b2.ht
    have hb1_hs : b1.s < b1.t := b1.hs
    have hb1_len : b1.len = vs[r1].len := rfl
    have hb2_len : b2.len = vs[r2].len := rfl
    let q1 : Fin (i1.val + 1) → V := fun j => b1.pts ⟨j.val, by omega⟩
    have hq1_0 : q1 0 = f ⟨b1.s, by omega⟩ := b1.h0
    have hq1_l : q1 (Fin.last i1.val) = b1.pts i1 := by
      dsimp only [q1]; rfl
    let w1_raw : G.Walk (q1 0) (q1 (Fin.last i1.val)) :=
      walkOfFin q1 (fun j => b1.hadj ⟨j.val, by omega⟩)
    let w1 : G.Walk (f ⟨b1.s, by omega⟩) (b1.pts i1) := w1_raw.copy hq1_0 hq1_l
    let q2 : Fin (b2.len - i2.val + 1) → V := fun j => b2.pts ⟨i2.val + j.val, by omega⟩
    have hq2_0 : q2 0 = b1.pts i1 := by
      dsimp only [q2]; rw [hsame]; congr 1
    have hq2_l : q2 (Fin.last (b2.len - i2.val)) = f ⟨b2.t, by omega⟩ := by
      dsimp only [q2]
      have : (⟨i2.val + (Fin.last (b2.len - i2.val)).val, by omega⟩ : Fin (b2.len + 1)) =
          Fin.last b2.len := Fin.ext (by simp [Fin.last]; omega)
      rw [this, b2.hlast]
    let w2_raw : G.Walk (q2 0) (q2 (Fin.last (b2.len - i2.val))) :=
      walkOfFin q2 (fun j => by
        dsimp only [q2]
        have heq1 : (⟨i2.val + j.castSucc.val, by omega⟩ : Fin (b2.len + 1)) =
            (⟨i2.val + j.val, by omega⟩ : Fin b2.len).castSucc := Fin.ext (by simp)
        have heq2 : (⟨i2.val + j.succ.val, by omega⟩ : Fin (b2.len + 1)) =
            (⟨i2.val + j.val, by omega⟩ : Fin b2.len).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact b2.hadj ⟨i2.val + j.val, by omega⟩)
    let w2 : G.Walk (b1.pts i1) (f ⟨b2.t, by omega⟩) := w2_raw.copy hq2_0 hq2_l
    let p_raw := (w1.append w2).toPath
    let plen := p_raw.1.length
    let q : Fin (plen + 1) → V := fun j => p_raw.1.getVert j.val
    have hq_inj : Function.Injective q := by
      intro x y hxy
      have hnd := p_raw.2.support_nodup
      have hx : x.val < p_raw.1.support.length := by rw [Walk.length_support]; exact x.isLt
      have hy : y.val < p_raw.1.support.length := by rw [Walk.length_support]; exact y.isLt
      have heq_get : p_raw.1.support[x.val] = p_raw.1.support[y.val] := by
        rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]; exact hxy
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq_get)
    have hq_0 : q 0 = f ⟨b1.s, by omega⟩ := Walk.getVert_zero p_raw.1
    have hq_last : q (Fin.last plen) = f ⟨b2.t, by omega⟩ := Walk.getVert_length p_raw.1
    have hq_adj : ∀ j : Fin plen, G.Adj (q j.castSucc) (q j.succ) := fun j =>
      Walk.adj_getVert_succ p_raw.1 j.isLt
    have hplen_pos : 1 ≤ plen := by
      by_contra h0
      have hp0 : plen = 0 := by omega
      have hsame_end : f ⟨b1.s, by omega⟩ = f ⟨b2.t, by omega⟩ := by
        rw [← hq_0, ← hq_last]
        congr 1; exact Fin.ext (by simp [Fin.last, hp0])
      have := Fin.mk.inj (hfinj hsame_end); omega
    have hq_int : ∀ j : Fin (plen + 1), 0 < j.val → j.val < plen → ∀ k : Fin (L + 1), q j ≠ f k := by
      intro j hj0 hjl k hjk
      have hmem : q j ∈ (w1.append w2).support :=
        Walk.support_toPath_subset_support (w1.append w2) (Walk.getVert_mem_support p_raw.1 j.val)
      rw [Walk.mem_support_append_iff] at hmem
      have hne0 : q j ≠ f ⟨b1.s, by omega⟩ := by
        rw [← hq_0]; intro h
        have h0v : j.val = (0 : Fin (plen + 1)).val := congrArg Fin.val (hq_inj h)
        rw [Fin.val_zero] at h0v; omega
      have hnel : q j ≠ f ⟨b2.t, by omega⟩ := by
        rw [← hq_last]; intro h
        have hlv : j.val = (Fin.last plen).val := congrArg Fin.val (hq_inj h)
        simp [Fin.last] at hlv; omega
      rcases hmem with h1 | h2
      · rw [Walk.support_copy, walkOfFin_support] at h1
        rw [List.mem_ofFn] at h1
        obtain ⟨u, hu⟩ := h1
        dsimp only [q1] at hu
        by_cases hu0 : u.val = 0
        · apply hne0; rw [← hu]
          have : (⟨u.val, by omega⟩ : Fin (b1.len + 1)) = 0 := Fin.ext hu0
          rw [this, b1.h0]
        · have hu_lt := u.isLt
          exact b1.hint ⟨u.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) k (hu.trans hjk)
      · rw [Walk.support_copy, walkOfFin_support] at h2
        rw [List.mem_ofFn] at h2
        obtain ⟨u, hu⟩ := h2
        dsimp only [q2] at hu
        by_cases hul : u.val = b2.len - i2.val
        · apply hnel; rw [← hu]
          have : (⟨i2.val + u.val, by omega⟩ : Fin (b2.len + 1)) = Fin.last b2.len :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [this, b2.hlast]
        · have hu_lt := u.isLt
          exact b2.hint ⟨i2.val + u.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) k (hu.trans hjk)
    let bnew : PathBridge G f :=
      ⟨b1.s, b2.t, hb1s_lt_b2t, b2.ht, plen, hplen_pos, q, hq_inj, hq_0, hq_last, hq_adj, hq_int⟩
    let vs' : List (PathBridge G f) := vs.take r1 ++ [bnew] ++ vs.drop (r2 + 1)
    have hlen' : vs'.length = r1 + 1 + (vs.length - (r2 + 1)) := by
      simp [vs', List.length_take, List.length_drop]; omega
    have hlen'_lt : vs'.length < m := by omega
    have hne' : vs' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hget_lt : ∀ k (hk : k < r1), vs'[k]'(by omega) = vs[k]'(by omega) := by
      intro k hk
      have h1 : k < (vs.take r1 ++ [bnew]).length := by simp [List.length_take]; omega
      have h2 : k < (vs.take r1).length := by simp [List.length_take]; omega
      simp only [vs', List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_take]
    have hget_eq : vs'[r1]'(by omega) = bnew := by
      have h1 : r1 < (vs.take r1 ++ [bnew]).length := by simp [List.length_take]; omega
      have h2 : (vs.take r1).length ≤ r1 := by simp [List.length_take]
      have hlen_t : (vs.take r1).length = r1 := by simp [List.length_take]; omega
      simp only [vs', List.getElem_append_left h1, List.getElem_append_right h2, hlen_t, Nat.sub_self,
        List.getElem_singleton]
    have hget_gt : ∀ k (hk1 : r1 < k) (hk2 : k < vs'.length),
        vs'[k] = vs[k + (r2 - r1)]'(by omega) := by
      intro k hk1 hk2
      have hlen_p : (vs.take r1 ++ [bnew]).length = r1 + 1 := by simp [List.length_take]; omega
      have hge : (vs.take r1 ++ [bnew]).length ≤ k := by omega
      simp only [vs', List.getElem_append_right hge, List.getElem_drop, hlen_p]
      congr 1; omega
    apply hmin vs'.length hlen'_lt
    refine ⟨vs', rfl, hne', ?_, ?_, ?_⟩
    · intro _
      rw [List.head_eq_getElem_zero]
      by_cases hr1_0 : r1 = 0
      · subst hr1_0
        rw [hget_eq]
        have h0 := hhead hne
        rw [List.head_eq_getElem_zero] at h0
        exact ⟨h0.1, lt_trans h0.2 hb12_t⟩
      · rw [hget_lt 0 (by omega), ← List.head_eq_getElem_zero hne]
        exact hhead hne
    · intro _
      rw [List.getLast_eq_getElem hne']
      by_cases hr2_last : r2 + 1 = vs.length
      · have hidx : vs'.length - 1 = r1 := by omega
        have heq_l : vs'[vs'.length - 1] = bnew := by
          simpa [hidx] using hget_eq
        rw [heq_l]
        have hl := hlast hne
        rw [List.getLast_eq_getElem hne] at hl
        have : vs[vs.length - 1]'(by omega) = b2 := by
          dsimp only [b2]; congr 1; omega
        rw [this] at hl; exact hl
      · rw [hget_gt (vs'.length - 1) (by omega) (by omega)]
        have hl := hlast hne
        rw [List.getLast_eq_getElem hne] at hl
        have : vs[vs'.length - 1 + (r2 - r1)]'(by omega) = vs[vs.length - 1]'(by omega) := by
          congr 1; omega
        rw [this]; exact hl
    · intro k hk
      by_cases hk1 : k + 1 < r1
      · rw [hget_lt k (by omega), hget_lt (k + 1) hk1]; exact hstep k (by omega)
      · by_cases hk2 : k + 1 = r1
        · rw [hget_lt k (by omega)]
          have heq1 : vs'[k + 1] = bnew := by simpa [hk2] using hget_eq
          rw [heq1]
          have hs_prev := hstep k (by omega)
          have hk_eq : vs[k + 1]'(by omega) = b1 := by dsimp only [b1]; congr 1
          rw [hk_eq] at hs_prev
          exact ⟨hs_prev.1, lt_trans hs_prev.2 hb12_t⟩
        · by_cases hk3 : k = r1
          · have heq0 : vs'[k] = bnew := by simpa [hk3] using hget_eq
            rw [heq0, hget_gt (k + 1) (by omega) hk]
            have hidx : k + 1 + (r2 - r1) = r2 + 1 := by omega
            have hsr2 := hstep r2 (by omega)
            have : vs[k + 1 + (r2 - r1)]'(by omega) = vs[r2 + 1]'(by omega) := by congr 1
            rw [this]; exact hsr2
          · rw [hget_gt k (by omega) (by omega), hget_gt (k + 1) (by omega) hk]
            have hsr := hstep (k + (r2 - r1)) (by omega)
            have : vs[k + 1 + (r2 - r1)]'(by omega) = vs[k + (r2 - r1) + 1]'(by omega) := by
              congr 1; omega
            rw [this]; exact hsr


/-! ### Section 3: Dirac Vine Cycle Theorem & 2-Connected Long Cycle Theorem -/

/-- Reverse a simple path `p : Fin (l + 1) -> V`. -/
def revPath {V : Type*} {l : ℕ} (p : Fin (l + 1) → V) : Fin (l + 1) → V :=
  fun i => p (Fin.rev i)

theorem revPath_injective {V : Type*} {l : ℕ} {p : Fin (l + 1) → V}
    (hp : Function.Injective p) : Function.Injective (revPath p) :=
  hp.comp Fin.rev_injective

theorem revPath_zero {V : Type*} {l : ℕ} (p : Fin (l + 1) → V) :
    revPath p 0 = p (Fin.last l) := by
  dsimp [revPath]; congr 1

theorem revPath_last {V : Type*} {l : ℕ} (p : Fin (l + 1) → V) :
    revPath p (Fin.last l) = p 0 := by
  dsimp [revPath]; congr 1; exact Fin.ext (by simp [Fin.rev, Fin.last])

theorem revPath_adj {V : Type*} {G : SimpleGraph V} {l : ℕ} {p : Fin (l + 1) → V}
    (hadj : ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)) :
    ∀ i : Fin l, G.Adj (revPath p i.castSucc) (revPath p i.succ) := by
  intro i
  have hi := i.isLt
  dsimp only [revPath]
  have heq1 : Fin.rev i.castSucc = (⟨l - 1 - i.val, by omega⟩ : Fin l).succ :=
    Fin.ext (by simp [Fin.rev, Fin.succ]; omega)
  have heq2 : Fin.rev i.succ = (⟨l - 1 - i.val, by omega⟩ : Fin l).castSucc :=
    Fin.ext (by simp [Fin.rev, Fin.succ]; omega)
  rw [heq1, heq2]
  exact (hadj ⟨l - 1 - i.val, by omega⟩).symm

/-- Subpath `f[p .. q]` of `f : Fin (L + 1) -> V` for `p <= q <= L`. -/
def subPath {V : Type*} {L : ℕ} (f : Fin (L + 1) → V) (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    Fin (q - p + 1) → V :=
  fun i => f ⟨p + i.val, by have := i.isLt; omega⟩

theorem subPath_injective {V : Type*} {L : ℕ} {f : Fin (L + 1) → V}
    (hfinj : Function.Injective f) (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    Function.Injective (subPath f p q hpq hq) := by
  intro a b hab
  have := Fin.mk.inj (hfinj hab)
  exact Fin.ext (by omega)

theorem subPath_zero {V : Type*} {L : ℕ} (f : Fin (L + 1) → V)
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    subPath f p q hpq hq 0 = f ⟨p, by omega⟩ := by
  dsimp [subPath]

theorem subPath_last {V : Type*} {L : ℕ} (f : Fin (L + 1) → V)
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    subPath f p q hpq hq (Fin.last (q - p)) = f ⟨q, by omega⟩ := by
  dsimp [subPath]; congr 1; exact Fin.ext (by simp; omega)

theorem subPath_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin (L + 1) → V}
    (hfadj : ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ))
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ L) :
    ∀ i : Fin (q - p), G.Adj (subPath f p q hpq hq i.castSucc) (subPath f p q hpq hq i.succ) := by
  intro i
  have hi := i.isLt
  dsimp only [subPath]
  have heq1 : (⟨p + i.castSucc.val, by omega⟩ : Fin (L + 1)) =
      (⟨p + i.val, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
  have heq2 : (⟨p + i.succ.val, by omega⟩ : Fin (L + 1)) =
      (⟨p + i.val, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
  rw [heq1, heq2]; exact hfadj ⟨p + i.val, by omega⟩

/-- Left cap `f s0 -> f (s0 - 1) -> ... -> f 0 -> f i` of length `s0 + 1` (for `s0 < i <= L`, `f 0 ~ f i`). -/
def leftCap {V : Type*} {L : ℕ} (f : Fin (L + 1) → V) (s0 i : ℕ)
    (hs0 : s0 < i) (hi : i ≤ L) : Fin (s0 + 1 + 1) → V :=
  fun r => if h : r.val ≤ s0 then f ⟨s0 - r.val, by omega⟩ else f ⟨i, by omega⟩

theorem leftCap_spec {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (s0 i : ℕ) (hs0 : s0 < i) (hi : i ≤ L) (h0i : G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩)) :
    Function.Injective (leftCap f s0 i hs0 hi) ∧
    leftCap f s0 i hs0 hi 0 = f ⟨s0, by omega⟩ ∧
    leftCap f s0 i hs0 hi (Fin.last (s0 + 1)) = f ⟨i, by omega⟩ ∧
    (∀ r : Fin (s0 + 1), G.Adj (leftCap f s0 i hs0 hi r.castSucc) (leftCap f s0 i hs0 hi r.succ)) ∧
    (∀ r : Fin (s0 + 1 + 1), 0 < r.val → r.val < s0 + 1 →
      ∃ idx : Fin (L + 1), leftCap f s0 i hs0 hi r = f idx ∧ idx.val < s0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [leftCap] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); omega
    · exact Fin.ext (by omega)
  · dsimp only [leftCap]; rw [dif_pos (by simp)]; rfl
  · dsimp only [leftCap]; rw [dif_neg (by simp [Fin.last])]
  · intro r
    have hr := r.isLt
    dsimp only [leftCap]
    by_cases h1 : r.val + 1 ≤ s0
    · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
      set p := s0 - (r.val + 1)
      have heq1 : (⟨s0 - r.castSucc.val, by omega⟩ : Fin (L + 1)) = (⟨p, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp [Fin.succ, p]; omega)
      have heq2 : (⟨s0 - r.succ.val, by omega⟩ : Fin (L + 1)) = (⟨p, by omega⟩ : Fin L).castSucc :=
        Fin.ext (by simp [Fin.succ, p])
      rw [heq1, heq2]; exact (hfadj ⟨p, by omega⟩).symm
    · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
      have heq1 : (⟨s0 - r.castSucc.val, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq1]; exact h0i
  · intro r hr0 hrl
    dsimp only [leftCap]
    rw [dif_pos (by omega)]
    exact ⟨⟨s0 - r.val, by omega⟩, rfl, by dsimp; omega⟩

/-- Right cap `f j -> f L -> f (L - 1) -> ... -> f tlast` of length `L - tlast + 1`
(for `j < tlast <= L`, `f L ~ f j`). -/
def rightCap {V : Type*} {L : ℕ} (f : Fin (L + 1) → V) (j tlast : ℕ)
    (hjt : j < tlast) (ht : tlast ≤ L) : Fin (L - tlast + 1 + 1) → V :=
  fun r => if h : r.val = 0 then f ⟨j, by omega⟩ else f ⟨L - (r.val - 1), by omega⟩

theorem rightCap_spec {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (j tlast : ℕ) (hjt : j < tlast) (ht : tlast ≤ L)
    (hLj : G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩)) :
    Function.Injective (rightCap f j tlast hjt ht) ∧
    rightCap f j tlast hjt ht 0 = f ⟨j, by omega⟩ ∧
    rightCap f j tlast hjt ht (Fin.last (L - tlast + 1)) = f ⟨tlast, by omega⟩ ∧
    (∀ r : Fin (L - tlast + 1),
      G.Adj (rightCap f j tlast hjt ht r.castSucc) (rightCap f j tlast hjt ht r.succ)) ∧
    (∀ r : Fin (L - tlast + 1 + 1), 0 < r.val → r.val < L - tlast + 1 →
      ∃ idx : Fin (L + 1), rightCap f j tlast hjt ht r = f idx ∧ tlast < idx.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [rightCap] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (by omega)
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); omega
    · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
  · dsimp only [rightCap]; rw [dif_pos (by simp)]
  · dsimp only [rightCap]; rw [dif_neg (by simp [Fin.last])]; congr 1
    exact Fin.ext (by simp [Fin.last]; omega)
  · intro r
    have hr := r.isLt
    dsimp only [rightCap]
    by_cases h0 : r.val = 0
    · rw [dif_pos (by simp [h0]), dif_neg (by simp [Fin.succ])]
      have heq2 : (⟨L - (r.succ.val - 1), by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
        Fin.ext (by simp [Fin.succ, h0])
      rw [heq2]; exact hLj.symm
    · rw [dif_neg (by simp [h0]), dif_neg (by simp [Fin.succ])]
      set p := L - r.val
      have heq1 : (⟨L - (r.castSucc.val - 1), by omega⟩ : Fin (L + 1)) = (⟨p, by omega⟩ : Fin L).succ :=
        Fin.ext (by simp [Fin.succ, p]; omega)
      have heq2 : (⟨L - (r.succ.val - 1), by omega⟩ : Fin (L + 1)) = (⟨p, by omega⟩ : Fin L).castSucc :=
        Fin.ext (by simp [Fin.succ, p])
      rw [heq1, heq2]; exact (hfadj ⟨p, by omega⟩).symm
  · intro r hr0 hrl
    dsimp only [rightCap]
    rw [dif_neg (by omega)]
    exact ⟨⟨L - (r.val - 1), by omega⟩, rfl, by dsimp; omega⟩

/-- Inductive two-disjoint-path backbone along a minimal vine `vs` of length `m >= 2`. -/
theorem vine_two_paths {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (vs : List (PathBridge G f)) (hm2 : 2 ≤ vs.length)
    (hstep : ∀ r (hr : r + 1 < vs.length), vs[r + 1].s < vs[r].t ∧ vs[r].t < vs[r + 1].t)
    (hskip : ∀ r (hr : r + 2 < vs.length), (vs[r]'(by omega)).t ≤ vs[r + 2].s)
    (hdisj_int : ∀ r1 r2 (hr1 : r1 < vs.length) (hr2 : r2 < vs.length), r1 < r2 →
      ∀ (i1 : Fin (vs[r1].len + 1)) (i2 : Fin (vs[r2].len + 1)),
        0 < i1.val → i1.val < vs[r1].len → 0 < i2.val → i2.val < vs[r2].len →
        vs[r1].pts i1 ≠ vs[r2].pts i2)
    (i : ℕ) (hi_gt : vs[0].s < i) (hi_le : i ≤ vs[1].s) :
    ∀ k (hk1 : 1 ≤ k) (hkm : k < vs.length),
      ∃ (lTop lBot : ℕ) (pTop : Fin (lTop + 1) → V) (pBot : Fin (lBot + 1) → V),
        Function.Injective pTop ∧ Function.Injective pBot ∧
        (∀ r : Fin lTop, G.Adj (pTop r.castSucc) (pTop r.succ)) ∧
        (∀ r : Fin lBot, G.Adj (pBot r.castSucc) (pBot r.succ)) ∧
        ((pTop 0 = f ⟨vs[0].s, by have := vs[0].hs; have := vs[0].ht; omega⟩ ∧
          pBot 0 = f ⟨i, by have := vs[1].hs; have := vs[1].ht; omega⟩) ∨
         (pTop 0 = f ⟨i, by have := vs[1].hs; have := vs[1].ht; omega⟩ ∧
          pBot 0 = f ⟨vs[0].s, by have := vs[0].hs; have := vs[0].ht; omega⟩)) ∧
        pTop (Fin.last lTop) = f ⟨(vs[k - 1]'(by omega)).t, by have := (vs[k - 1]'(by omega)).ht; omega⟩ ∧
        pBot (Fin.last lBot) = f ⟨vs[k].t, by have := vs[k].ht; omega⟩ ∧
        (∀ a b, pTop a ≠ pBot b) ∧
        (∀ x, (∃ a, pTop a = x) ∨ (∃ b, pBot b = x) →
          (∃ idx : Fin (L + 1), x = f idx ∧
            (idx.val = vs[0].s ∨ (i ≤ idx.val ∧ idx.val ≤ (vs[k - 1]'(by omega)).t) ∨
              idx.val = vs[k].t)) ∨
          (∃ r, r ≤ k ∧ ∃ hr : r < vs.length, ∃ u : Fin (vs[r].len + 1),
            0 < u.val ∧ u.val < vs[r].len ∧ x = vs[r].pts u)) ∧
        vs[1].s - i + (k + 1) ≤ lTop + lBot := by
  have ht_mono : ∀ a1 a2 (ha1 : a1 < vs.length) (ha2 : a2 < vs.length), a1 < a2 → vs[a1].t < vs[a2].t := by
    intro a1 a2
    induction a2 with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro ha1 ha2 hlt
      by_cases heq : a1 = r
      · subst heq; exact (hstep a1 ha2).2
      · exact lt_trans (ih ha1 (by omega) (by omega)) (hstep r ha2).2
  have hvs0_ht := vs[0].ht; have hvs0_hs := vs[0].hs
  have hvs1_ht := vs[1].ht; have hvs1_hs := vs[1].hs
  have h01 : vs[1].s < vs[0].t ∧ vs[0].t < vs[1].t := hstep 0 (by omega)
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k ih =>
    intro hk1 hkm
    by_cases hk0 : k = 0
    · -- Base case: k + 1 = 1 (bridges vs[0] and vs[1])
      subst hk0
      let seg1 := subPath f i vs[1].s hi_le (by omega)
      have hseg1_inj := subPath_injective hfinj i vs[1].s hi_le (by omega)
      have hseg1_adj := subPath_adj hfadj i vs[1].s hi_le (by omega)
      have hseg1_0 := subPath_zero f i vs[1].s hi_le (by omega)
      have hseg1_l := subPath_last f i vs[1].s hi_le (by omega)
      have hjoin1 : seg1 (Fin.last (vs[1].s - i)) = vs[1].pts 0 := by
        dsimp only [seg1]; rw [hseg1_l, vs[1].h0]
      have hdisj1 : ∀ (a : Fin (vs[1].s - i + 1)) (b : Fin (vs[1].len + 1)),
          a.val < vs[1].s - i → 0 < b.val → seg1 a ≠ vs[1].pts b := by
        intro a b ha hb hEq
        have hb_lt := b.isLt
        by_cases hbl : b.val < vs[1].len
        · exact vs[1].hint b hb hbl ⟨i + a.val, by omega⟩ hEq.symm
        · have hbeq : b = Fin.last vs[1].len := Fin.ext (by simp [Fin.last]; omega)
          rw [hbeq, vs[1].hlast] at hEq
          have := Fin.mk.inj (hfinj hEq); omega
      obtain ⟨pBot, hpBinj, hpB0, hpBl, hpBadj, hpBmem⟩ :=
        concat_disjoint_paths seg1 hseg1_inj hseg1_adj vs[1].pts vs[1].hinj vs[1].hadj hjoin1 hdisj1
      refine ⟨vs[0].len, vs[1].s - i + vs[1].len, vs[0].pts, pBot,
        vs[0].hinj, hpBinj, vs[0].hadj, hpBadj, Or.inl ⟨vs[0].h0, hpB0.trans hseg1_0⟩,
        vs[0].hlast, hpBl.trans vs[1].hlast, ?_, ?_, ?_⟩
      · -- Disjointness of vs[0].pts and pBot
        intro a b hab
        have ha_lt := a.isLt
        rcases hpBmem b with ⟨c, hc⟩ | ⟨c, hc⟩
        · rw [hc] at hab
          by_cases ha0 : a.val = 0
          · have : a = 0 := Fin.ext ha0; rw [this, vs[0].h0] at hab
            have := Fin.mk.inj (hfinj hab); omega
          · by_cases hal : a.val = vs[0].len
            · have : a = Fin.last vs[0].len := Fin.ext (by simp [Fin.last, hal])
              rw [this, vs[0].hlast] at hab
              have hc_lt := c.isLt
              have := Fin.mk.inj (hfinj hab); omega
            · exact vs[0].hint a (by omega) (by omega) ⟨i + c.val, by have := c.isLt; omega⟩ hab
        · rw [hc] at hab
          have hc_lt := c.isLt
          by_cases ha0 : a.val = 0
          · have : a = 0 := Fin.ext ha0; rw [this, vs[0].h0] at hab
            by_cases hc0 : c.val = 0
            · have : c = 0 := Fin.ext hc0; rw [this, vs[1].h0] at hab
              have := Fin.mk.inj (hfinj hab); omega
            · by_cases hcl : c.val = vs[1].len
              · have : c = Fin.last vs[1].len := Fin.ext (by simp [Fin.last, hcl])
                rw [this, vs[1].hlast] at hab
                have := Fin.mk.inj (hfinj hab); omega
              · exact vs[1].hint c (by omega) (by omega) ⟨vs[0].s, by omega⟩ hab.symm
          · by_cases hal : a.val = vs[0].len
            · have : a = Fin.last vs[0].len := Fin.ext (by simp [Fin.last, hal])
              rw [this, vs[0].hlast] at hab
              by_cases hc0 : c.val = 0
              · have : c = 0 := Fin.ext hc0; rw [this, vs[1].h0] at hab
                have := Fin.mk.inj (hfinj hab); omega
              · by_cases hcl : c.val = vs[1].len
                · have : c = Fin.last vs[1].len := Fin.ext (by simp [Fin.last, hcl])
                  rw [this, vs[1].hlast] at hab
                  have := Fin.mk.inj (hfinj hab); omega
                · exact vs[1].hint c (by omega) (by omega) ⟨vs[0].t, by omega⟩ hab.symm
            · by_cases hc0 : c.val = 0
              · have : c = 0 := Fin.ext hc0; rw [this, vs[1].h0] at hab
                exact vs[0].hint a (by omega) (by omega) ⟨vs[1].s, by omega⟩ hab
              · by_cases hcl : c.val = vs[1].len
                · have : c = Fin.last vs[1].len := Fin.ext (by simp [Fin.last, hcl])
                  rw [this, vs[1].hlast] at hab
                  exact vs[0].hint a (by omega) (by omega) ⟨vs[1].t, by omega⟩ hab
                · exact hdisj_int 0 1 (by omega) (by omega) (by omega) a c (by omega) (by omega) (by omega) (by omega) hab
      · -- Vertex-set invariant for k + 1 = 1
        intro x hx
        rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · have ha_lt := a.isLt
          by_cases ha0 : a.val = 0
          · left; refine ⟨⟨vs[0].s, by omega⟩, ?_, Or.inl rfl⟩
            have : a = 0 := Fin.ext ha0; rw [this, vs[0].h0]
          · by_cases hal : a.val = vs[0].len
            · left; refine ⟨⟨vs[0].t, by omega⟩, ?_, Or.inr (Or.inl ⟨by dsimp; omega, le_rfl⟩)⟩
              have : a = Fin.last vs[0].len := Fin.ext (by simp [Fin.last, hal])
              rw [this, vs[0].hlast]
            · right; exact ⟨0, by omega, by omega, a, by omega, by omega, rfl⟩
        · rcases hpBmem b with ⟨c, hc⟩ | ⟨c, hc⟩
          · left; rw [hc]
            have hc_lt := c.isLt
            exact ⟨⟨i + c.val, by omega⟩, rfl, Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)⟩
          · rw [hc]; have hc_lt := c.isLt
            by_cases hc0 : c.val = 0
            · left; refine ⟨⟨vs[1].s, by omega⟩, ?_, Or.inr (Or.inl ⟨hi_le, by dsimp; change vs[1].s ≤ vs[0].t; omega⟩)⟩
              have : c = 0 := Fin.ext hc0; rw [this, vs[1].h0]
            · by_cases hcl : c.val = vs[1].len
              · left; refine ⟨⟨vs[1].t, by omega⟩, ?_, Or.inr (Or.inr rfl)⟩
                have : c = Fin.last vs[1].len := Fin.ext (by simp [Fin.last, hcl])
                rw [this, vs[1].hlast]
              · right; exact ⟨1, by omega, by omega, c, by omega, by omega, rfl⟩
      · have := vs[0].hlen; have := vs[1].hlen; omega
    · -- Inductive step: k >= 1 -> k + 1 (adding bridge vs[k + 1])
      obtain ⟨lTop, lBot, pTop, pBot, hpTinj, hpBinj, hpTadj, hpBadj, hstarts, hpTl, hpBl,
        hTBdisj, hTBmem, hlen_sum⟩ := ih (by omega) (by omega)
      have htk1_le_sk1 : (vs[k - 1]'(by omega)).t ≤ vs[k + 1].s := by
        have h := hskip (k - 1) (by omega)
        have heq : k - 1 + 2 = k + 1 := by omega
        simpa [heq] using h
      have hstep_k := hstep k hkm
      have hsk1_lt_tk : vs[k + 1].s < vs[k].t := hstep_k.1
      have htk_lt_tk1 : vs[k].t < vs[k + 1].t := hstep_k.2
      have htk1_lt_tk : (vs[k - 1]'(by omega)).t < vs[k].t := ht_mono (k - 1) k (by omega) (by omega) (by omega)
      have htk_ht := vs[k].ht
      have htk1_ht := vs[k + 1].ht
      have hi_le_tk1 : i ≤ (vs[k - 1]'(by omega)).t := by
        by_cases hk1_eq : k - 1 = 0
        · have : vs[k - 1]'(by omega) = vs[0] := by congr 1
          rw [this]; omega
        · have := ht_mono 0 (k - 1) (by omega) (by omega) (by omega); omega
      -- Build segBridge = subPath f vs[k-1].t vs[k+1].s ++ vs[k+1].pts
      let seg := subPath f (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hseg_inj := subPath_injective hfinj (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hseg_adj := subPath_adj hfadj (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hseg_0 := subPath_zero f (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hseg_l := subPath_last f (vs[k - 1]'(by omega)).t vs[k + 1].s htk1_le_sk1 (by omega)
      have hjoin_sb : seg (Fin.last (vs[k + 1].s - (vs[k - 1]'(by omega)).t)) = vs[k + 1].pts 0 := by
        dsimp only [seg]; rw [hseg_l, vs[k + 1].h0]
      have hdisj_sb : ∀ (a : Fin (vs[k + 1].s - (vs[k - 1]'(by omega)).t + 1))
          (b : Fin (vs[k + 1].len + 1)),
          a.val < vs[k + 1].s - (vs[k - 1]'(by omega)).t → 0 < b.val → seg a ≠ vs[k + 1].pts b := by
        intro a b ha hb hEq
        have hb_lt := b.isLt
        by_cases hbl : b.val < vs[k + 1].len
        · exact vs[k + 1].hint b hb hbl ⟨(vs[k - 1]'(by omega)).t + a.val, by omega⟩ hEq.symm
        · have : b = Fin.last vs[k + 1].len := Fin.ext (by simp [Fin.last]; omega)
          rw [this, vs[k + 1].hlast] at hEq
          have := Fin.mk.inj (hfinj hEq); omega
      obtain ⟨sb, hsb_inj, hsb_0, hsb_l, hsb_adj, hsb_mem⟩ :=
        concat_disjoint_paths seg hseg_inj hseg_adj vs[k + 1].pts vs[k + 1].hinj vs[k + 1].hadj
          hjoin_sb hdisj_sb
      -- Any vertex sb b with b.val > 0 is disjoint from ALL vertices of pTop and pBot!
      have hsb_fresh : ∀ (b : Fin (vs[k + 1].s - (vs[k - 1]'(by omega)).t + vs[k + 1].len + 1)),
          0 < b.val → ∀ x, (∃ a, pTop a = x) ∨ (∃ c, pBot c = x) → x ≠ sb b := by
        intro b hb x hx hxeq
        have hb_ne0 : sb b ≠ f ⟨(vs[k - 1]'(by omega)).t, by omega⟩ := by
          have hsb0_eq : sb 0 = f ⟨(vs[k - 1]'(by omega)).t, by omega⟩ := hsb_0.trans hseg_0
          rw [← hsb0_eq]; intro h
          have h0v : b.val = (0 : Fin _).val := congrArg Fin.val (hsb_inj h)
          rw [Fin.val_zero] at h0v; omega
        rcases hTBmem x hx with ⟨idx, hxf, hidx⟩ | ⟨r, hrk, hrv, u, hu0, hul, hxu⟩
        · rcases hsb_mem b with ⟨c, hc⟩ | ⟨c, hc⟩
          · rw [hc] at hxeq
            have hc_lt := c.isLt
            have hidx_eq : idx.val = (vs[k - 1]'(by omega)).t + c.val := Fin.mk.inj (hfinj (hxf.symm.trans hxeq))
            by_cases hc0 : c.val = 0
            · apply hb_ne0; rw [hc]; dsimp only [seg, subPath]; congr 1; exact Fin.ext (by dsimp; omega)
            · omega
          · rw [hc] at hxeq; have hc_lt := c.isLt
            by_cases hc0 : c.val = 0
            · have : c = 0 := Fin.ext hc0; rw [this, vs[k + 1].h0] at hxeq
              have hidx_eq : idx.val = vs[k + 1].s := Fin.mk.inj (hfinj (hxf.symm.trans hxeq))
              by_cases heq_t : vs[k + 1].s = (vs[k - 1]'(by omega)).t
              · apply hb_ne0; rw [hc, this, vs[k + 1].h0]; congr 1; exact Fin.ext heq_t
              · omega
            · by_cases hcl : c.val = vs[k + 1].len
              · have : c = Fin.last vs[k + 1].len := Fin.ext (by simp [Fin.last, hcl])
                rw [this, vs[k + 1].hlast] at hxeq
                have hidx_eq : idx.val = vs[k + 1].t := Fin.mk.inj (hfinj (hxf.symm.trans hxeq))
                omega
              · exact vs[k + 1].hint c (by omega) (by omega) idx (hxeq.symm.trans hxf)
        · rcases hsb_mem b with ⟨c, hc⟩ | ⟨c, hc⟩
          · rw [hc] at hxeq
            exact vs[r].hint u hu0 hul ⟨(vs[k - 1]'(by omega)).t + c.val, by have := c.isLt; omega⟩
              (hxu.symm.trans hxeq)
          · rw [hc] at hxeq; have hc_lt := c.isLt
            by_cases hc0 : c.val = 0
            · have : c = 0 := Fin.ext hc0; rw [this, vs[k + 1].h0] at hxeq
              exact vs[r].hint u hu0 hul ⟨vs[k + 1].s, by omega⟩ (hxu.symm.trans hxeq)
            · by_cases hcl : c.val = vs[k + 1].len
              · have : c = Fin.last vs[k + 1].len := Fin.ext (by simp [Fin.last, hcl])
                rw [this, vs[k + 1].hlast] at hxeq
                exact vs[r].hint u hu0 hul ⟨vs[k + 1].t, by omega⟩ (hxu.symm.trans hxeq)
              · exact hdisj_int r (k + 1) hrv hkm (by omega) u c hu0 hul (by omega) (by omega)
                  (hxu.symm.trans hxeq)
      have hjoin_pb : pTop (Fin.last lTop) = sb 0 := by rw [hpTl, hsb_0]; dsimp only [seg]; rw [hseg_0]
      have hdisj_pb : ∀ (a : Fin (lTop + 1))
          (b : Fin (vs[k + 1].s - (vs[k - 1]'(by omega)).t + vs[k + 1].len + 1)),
          a.val < lTop → 0 < b.val → pTop a ≠ sb b := fun a b _ hb =>
        hsb_fresh b hb (pTop a) (Or.inl ⟨a, rfl⟩)
      obtain ⟨pBot', hpB'inj, hpB'0, hpB'l, hpB'adj, hpB'mem⟩ :=
        concat_disjoint_paths pTop hpTinj hpTadj sb hsb_inj hsb_adj hjoin_pb hdisj_pb
      refine ⟨lBot, lTop + (vs[k + 1].s - (vs[k - 1]'(by omega)).t + vs[k + 1].len),
        pBot, pBot', hpBinj, hpB'inj, hpBadj, hpB'adj, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hstarts with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, hpB'0.trans h1⟩
        · exact Or.inl ⟨h2, hpB'0.trans h1⟩
      · simpa using hpBl
      · exact hpB'l.trans (hsb_l.trans vs[k + 1].hlast)
      · intro a b hab
        rcases hpB'mem b with ⟨c, hc⟩ | ⟨c, hc⟩
        · rw [hc] at hab; exact hTBdisj c a hab.symm
        · rw [hc] at hab
          by_cases hc0 : c.val = 0
          · have : c = 0 := Fin.ext hc0
            rw [this, ← hjoin_pb] at hab
            exact hTBdisj (Fin.last lTop) a hab.symm
          · exact hsb_fresh c (by omega) (pBot a) (Or.inr ⟨a, rfl⟩) hab
      · intro x hx
        have hkm1_eq : (vs[k + 1 - 1]'(by omega)).t = vs[k].t := rfl
        rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · rcases hTBmem (pBot a) (Or.inr ⟨a, rfl⟩) with ⟨idx, hxf, hidx⟩ | ⟨r, hrk, hrv, u, hu0, hul, hxu⟩
          · left; refine ⟨idx, hxf, ?_⟩
            rw [hkm1_eq]
            rcases hidx with h1 | ⟨h1, h2⟩ | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨h1, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, le_of_eq h1⟩)
          · right; exact ⟨r, by omega, hrv, u, hu0, hul, hxu⟩
        · rcases hpB'mem b with ⟨c, hc⟩ | ⟨c, hc⟩
          · rw [hc]
            rcases hTBmem (pTop c) (Or.inl ⟨c, rfl⟩) with ⟨idx, hxf, hidx⟩ | ⟨r, hrk, hrv, u, hu0, hul, hxu⟩
            · left; refine ⟨idx, hxf, ?_⟩
              rw [hkm1_eq]
              rcases hidx with h1 | ⟨h1, h2⟩ | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨h1, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, le_of_eq h1⟩)
            · right; exact ⟨r, by omega, hrv, u, hu0, hul, hxu⟩
          · rw [hc]
            rcases hsb_mem c with ⟨d, hd⟩ | ⟨d, hd⟩
            · left; rw [hd]; have hd_lt := d.isLt
              refine ⟨⟨(vs[k - 1]'(by omega)).t + d.val, by omega⟩, rfl, ?_⟩
              rw [hkm1_eq]; exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
            · rw [hd]; have hd_lt := d.isLt
              by_cases hd0 : d.val = 0
              · left; refine ⟨⟨vs[k + 1].s, by omega⟩, ?_, ?_⟩
                · have : d = 0 := Fin.ext hd0; rw [this, vs[k + 1].h0]
                · rw [hkm1_eq]; exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
              · by_cases hdl : d.val = vs[k + 1].len
                · left; refine ⟨⟨vs[k + 1].t, by omega⟩, ?_, Or.inr (Or.inr rfl)⟩
                  have : d = Fin.last vs[k + 1].len := Fin.ext (by simp [Fin.last, hdl])
                  rw [this, vs[k + 1].hlast]
                · right; exact ⟨k + 1, le_rfl, hkm, d, by omega, by omega, rfl⟩
      · have := vs[k + 1].hlen; omega

/-- Dirac's Vine Cycle Theorem (non-crossing case): if `G` is 2-connected and `max A <= min B`,
then `G` contains a cycle of length `>= A.card + B.card + 1`. -/
theorem vine_cycle_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (hL2 : 2 ≤ L) (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (A B : Finset ℕ) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hAadj : ∀ i ∈ A, ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hBadj : ∀ j ∈ B, ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
    (hnoncross : ∀ j ∈ B, ∀ i ∈ A, i ≤ j) :
    ∃ c : ℕ, A.card + B.card + 1 ≤ c ∧ cycleGraph c ⊑ G := by
  set a := A.max' hAne
  set b := B.min' hBne
  have haA : a ∈ A := Finset.max'_mem A hAne
  have hbB : b ∈ B := Finset.min'_mem B hBne
  have ha0 : 0 < a := by have := (Finset.mem_Icc.mp (hAsub haA)).1; omega
  have hab : a ≤ b := hnoncross b hbB a haA
  have hbL : b < L := (Finset.mem_Ico.mp (hBsub hbB)).2
  obtain ⟨vs, ⟨hne, hhead, hlast, hstep⟩, h1_s, hm2_t, hskip, hdisj_int⟩ :=
    exists_minimal_vine G h2c f hfinj a b ha0 hab hbL
  have hm_pos : 0 < vs.length := List.length_pos_iff.mpr hne
  set s0 := vs[0].s
  set tlast := (vs[vs.length - 1]'(by omega)).t
  have hs0_lt_a : s0 < a := by
    have := (hhead hne).1; rwa [List.head_eq_getElem_zero] at this
  have ha_lt_t0 : a < vs[0].t := by
    have := (hhead hne).2; rwa [List.head_eq_getElem_zero] at this
  have hb_lt_tlast : b < tlast := by
    have := hlast hne; rwa [List.getLast_eq_getElem hne] at this
  have htlast_le_L : tlast ≤ L := (vs[vs.length - 1]'(by omega)).ht
  -- Pick i = min (A ∩ (s0, a]) and j = max (B ∩ [b, tlast))
  let Ahi := A.filter (fun x => s0 < x)
  have hAhi_ne : Ahi.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haA, hs0_lt_a⟩⟩
  set i := Ahi.min' hAhi_ne
  have hi_mem : i ∈ Ahi := Finset.min'_mem Ahi hAhi_ne
  have hiA : i ∈ A := (Finset.mem_filter.mp hi_mem).1
  have hs0_lt_i : s0 < i := (Finset.mem_filter.mp hi_mem).2
  have hi_le_a : i ≤ a := Finset.le_max' A i hiA
  let Blo := B.filter (fun x => x < tlast)
  have hBlo_ne : Blo.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbB, hb_lt_tlast⟩⟩
  set j := Blo.max' hBlo_ne
  have hj_mem : j ∈ Blo := Finset.max'_mem Blo hBlo_ne
  have hjB : j ∈ B := (Finset.mem_filter.mp hj_mem).1
  have hj_lt_tlast : j < tlast := (Finset.mem_filter.mp hj_mem).2
  have hb_le_j : b ≤ j := Finset.min'_le B j hjB
  -- Cardinality bounds: |A| <= s0 + (a - i + 1) and |B| <= (j - b + 1) + (L - tlast)
  have hAcard : A.card ≤ s0 + (a - i + 1) := by
    have hsub : A ⊆ Finset.Icc 1 s0 ∪ Finset.Icc i a := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hxs : x ≤ s0
      · exact Or.inl ⟨(Finset.mem_Icc.mp (hAsub hx)).1, hxs⟩
      · right
        exact ⟨Finset.min'_le Ahi x (Finset.mem_filter.mpr ⟨hx, by omega⟩),
          Finset.le_max' A x hx⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.Icc 1 s0) (Finset.Icc i a)
    simp only [Nat.card_Icc] at h2; omega
  have hBcard : B.card ≤ (j - b + 1) + (L - tlast) := by
    have hsub : B ⊆ Finset.Icc b j ∪ Finset.Ico tlast L := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      by_cases hxt : x < tlast
      · left
        exact ⟨Finset.min'_le B x hx, Finset.le_max' Blo x (Finset.mem_filter.mpr ⟨hx, hxt⟩)⟩
      · exact Or.inr ⟨by omega, (Finset.mem_Ico.mp (hBsub hx)).2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.Icc b j) (Finset.Ico tlast L)
    simp only [Nat.card_Icc, Nat.card_Ico] at h2; omega
  obtain ⟨hiL, h0i⟩ := hAadj i hiA
  obtain ⟨hjL, hLj⟩ := hBadj j hjB
  have hLC := leftCap_spec f hfinj hfadj s0 i hs0_lt_i hiL h0i
  have hRC := rightCap_spec f hfinj hfadj j tlast hj_lt_tlast htlast_le_L hLj
  -- Split into m = 1 vs m >= 2!
  by_cases hm1 : vs.length = 1
  · -- Case m = 1: close bridge vs[0] with leftCap ++ f[i..j] ++ rightCap!
    have ht0_eq : vs[0].t = tlast := by
      dsimp only [tlast]; congr 1; congr 1; omega
    let segIJ := subPath f i j (by omega) (by omega)
    have hseg_inj := subPath_injective hfinj i j (by omega) (by omega)
    have hseg_adj := subPath_adj hfadj i j (by omega) (by omega)
    have hseg_0 := subPath_zero f i j (by omega) (by omega)
    have hseg_l := subPath_last f i j (by omega) (by omega)
    have hjoin1 : leftCap f s0 i hs0_lt_i hiL (Fin.last (s0 + 1)) = segIJ 0 := by
      dsimp only [segIJ]; rw [hLC.2.2.1, hseg_0]
    have hdisj1 : ∀ (x : Fin (s0 + 1 + 1)) (y : Fin (j - i + 1)),
        x.val < s0 + 1 → 0 < y.val → leftCap f s0 i hs0_lt_i hiL x ≠ segIJ y := by
      intro x y hx hy hEq
      have hy_lt := y.isLt
      dsimp only [leftCap, segIJ, subPath] at hEq
      rw [dif_pos (by omega)] at hEq
      have := Fin.mk.inj (hfinj hEq); omega
    obtain ⟨pLR1, hp1inj, hp1_0, hp1_l, hp1_adj, hp1_mem⟩ :=
      concat_disjoint_paths (leftCap f s0 i hs0_lt_i hiL) hLC.1 hLC.2.2.2.1
        segIJ hseg_inj hseg_adj hjoin1 hdisj1
    have hjoin2 : pLR1 (Fin.last (s0 + 1 + (j - i))) = rightCap f j tlast hj_lt_tlast htlast_le_L 0 := by
      rw [hp1_l]; dsimp only [segIJ]; rw [hseg_l, hRC.2.1]
    have hdisj2 : ∀ (x : Fin (s0 + 1 + (j - i) + 1)) (y : Fin (L - tlast + 1 + 1)),
        x.val < s0 + 1 + (j - i) → 0 < y.val →
        pLR1 x ≠ rightCap f j tlast hj_lt_tlast htlast_le_L y := by
      intro x y hx hy hEq
      have hy_lt := y.isLt
      dsimp only [rightCap] at hEq
      rw [dif_neg (by omega)] at hEq
      rcases hp1_mem x with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [hu] at hEq; dsimp only [leftCap] at hEq
        split_ifs at hEq with hu1
        · have := Fin.mk.inj (hfinj hEq); omega
        · have := Fin.mk.inj (hfinj hEq); omega
      · rw [hu] at hEq; have hu_lt := u.isLt
        dsimp only [segIJ, subPath] at hEq
        have := Fin.mk.inj (hfinj hEq); omega
    obtain ⟨pAll, hpAinj, hpA_0, hpA_l, hpA_adj, hpA_mem⟩ :=
      concat_disjoint_paths pLR1 hp1inj hp1_adj
        (rightCap f j tlast hj_lt_tlast htlast_le_L) hRC.1 hRC.2.2.2.1 hjoin2 hdisj2
    have hlen_v0 := vs[0].hlen
    refine ⟨vs[0].len + (s0 + 1 + (j - i) + (L - tlast + 1)), by omega, ?_⟩
    apply cycleGraph_of_two_disjoint_paths (by omega)
      vs[0].pts vs[0].hinj vs[0].hadj pAll hpAinj hpA_adj
      (by rw [vs[0].h0, hpA_0, hp1_0, hLC.2.1])
      (by rw [vs[0].hlast, hpA_l, hRC.2.2.1]; congr 1; exact Fin.ext ht0_eq)
      ?_ hlen_v0 (by omega)
    intro x y hx0 hxl hEq
    -- Every vertex of pAll lies in Im(f), whereas vs[0].pts x is outside Im(f)!
    rcases hpA_mem y with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu] at hEq
      rcases hp1_mem u with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [hw] at hEq; dsimp only [leftCap] at hEq
        split_ifs at hEq with hw1
        · exact vs[0].hint x hx0 hxl _ hEq
        · exact vs[0].hint x hx0 hxl _ hEq
      · rw [hw] at hEq; exact vs[0].hint x hx0 hxl _ hEq
    · rw [hu] at hEq; dsimp only [rightCap] at hEq
      split_ifs at hEq with hu1
      · exact vs[0].hint x hx0 hxl _ hEq
      · exact vs[0].hint x hx0 hxl _ hEq
  · -- Case m >= 2: apply vine_two_paths at k = m - 1, attach subPath + rightCap + leftCap!
    have hm2 : 2 ≤ vs.length := by omega
    have hi_le_s1 : i ≤ vs[1].s := le_trans hi_le_a (h1_s (by omega))
    obtain ⟨lTop, lBot, pTop, pBot, hpTinj, hpBinj, hpTadj, hpBadj, hstarts, hpTl, hpBl,
      hTBdisj, hTBmem, hlen_sum⟩ :=
      vine_two_paths f hfinj hfadj vs hm2 hstep hskip hdisj_int i hs0_lt_i hi_le_s1
        (vs.length - 1) (by omega) (by omega)
    have htm2_le_b : (vs[vs.length - 1 - 1]'(by omega)).t ≤ b := by
      have h := hm2_t (by omega)
      have heq : vs.length - 1 - 1 = vs.length - 2 := by omega
      simpa [heq] using h
    have htm2_le_j : (vs[vs.length - 1 - 1]'(by omega)).t ≤ j := le_trans htm2_le_b hb_le_j
    have hs0_lt_tm2 : s0 < (vs[vs.length - 1 - 1]'(by omega)).t := by
      have hmono : ∀ r (hr : r < vs.length), vs[0].t ≤ vs[r].t := by
        intro r
        induction r with
        | zero => intro _; exact le_rfl
        | succ q ihq => intro hq; have h1 := ihq (by omega); have h2 := (hstep q hq).2; omega
      have := hmono (vs.length - 1 - 1) (by omega)
      omega
    -- Extend pTop by f[t_{m-2} .. j] and then rightCap (j .. tlast)
    let segJ := subPath f (vs[vs.length - 1 - 1]'(by omega)).t j htm2_le_j (by omega)
    have hsegJ_inj := subPath_injective hfinj _ j htm2_le_j (by omega)
    have hsegJ_adj := subPath_adj hfadj _ j htm2_le_j (by omega)
    have hsegJ_0 := subPath_zero f _ j htm2_le_j (by omega)
    have hsegJ_l := subPath_last f _ j htm2_le_j (by omega)
    have hjoin_JR : segJ (Fin.last (j - (vs[vs.length - 1 - 1]'(by omega)).t)) =
        rightCap f j tlast hj_lt_tlast htlast_le_L 0 := by dsimp only [segJ]; rw [hsegJ_l, hRC.2.1]
    have hdisj_JR : ∀ (x : Fin (j - (vs[vs.length - 1 - 1]'(by omega)).t + 1))
        (y : Fin (L - tlast + 1 + 1)),
        x.val < j - (vs[vs.length - 1 - 1]'(by omega)).t → 0 < y.val →
        segJ x ≠ rightCap f j tlast hj_lt_tlast htlast_le_L y := by
      intro x y hx hy hEq
      have hy_lt := y.isLt
      dsimp only [segJ, subPath, rightCap] at hEq
      rw [dif_neg (by omega)] at hEq
      have := Fin.mk.inj (hfinj hEq); omega
    obtain ⟨tailR, hTRinj, hTR0, hTRl, hTRadj, hTRmem⟩ :=
      concat_disjoint_paths segJ hsegJ_inj hsegJ_adj
        (rightCap f j tlast hj_lt_tlast htlast_le_L) hRC.1 hRC.2.2.2.1 hjoin_JR hdisj_JR
    -- Every vertex of tailR with index > 0 and < last is f idx with t_{m-2} < idx <= j or tlast < idx!
    have hTR_fresh : ∀ (y : Fin (j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1) + 1)),
        0 < y.val → y.val < j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1) →
        ∀ x, (∃ a, pTop a = x) ∨ (∃ c, pBot c = x) → x ≠ tailR y := by
      intro y hy0 hyl x hx hxeq
      have hy_ne0 : tailR y ≠ f ⟨(vs[vs.length - 1 - 1]'(by omega)).t, by omega⟩ := by
        have htr0 : tailR 0 = f ⟨(vs[vs.length - 1 - 1]'(by omega)).t, by omega⟩ := hTR0.trans hsegJ_0
        rw [← htr0]; intro h
        have h0v : y.val = (0 : Fin _).val := congrArg Fin.val (hTRinj h)
        rw [Fin.val_zero] at h0v; omega
      have hy_nel : tailR y ≠ f ⟨tlast, by omega⟩ := by
        rw [← hRC.2.2.1, ← hTRl]; intro h
        have hlv : y.val = (Fin.last _).val := congrArg Fin.val (hTRinj h)
        simp [Fin.last] at hlv; omega
      have hy_idx : ∃ idx : Fin (L + 1), tailR y = f idx ∧
          (((vs[vs.length - 1 - 1]'(by omega)).t < idx.val ∧ idx.val ≤ j) ∨ tlast < idx.val) := by
        rcases hTRmem y with ⟨u, hu⟩ | ⟨u, hu⟩
        · rw [hu]; have hu_lt := u.isLt
          refine ⟨⟨(vs[vs.length - 1 - 1]'(by omega)).t + u.val, by omega⟩, rfl, Or.inl ⟨?_, by dsimp; omega⟩⟩
          by_cases hu0 : u.val = 0
          · exfalso; apply hy_ne0; rw [hu]; dsimp only [segJ, subPath]; congr 1; exact Fin.ext (by dsimp; omega)
          · dsimp; omega
        · rw [hu]; have hu_lt := u.isLt
          by_cases hu0 : u.val = 0
          · have : u = 0 := Fin.ext hu0; rw [this, hRC.2.1]
            refine ⟨⟨j, by omega⟩, rfl, Or.inl ⟨?_, le_rfl⟩⟩
            by_cases heq_j : j = (vs[vs.length - 1 - 1]'(by omega)).t
            · exfalso; apply hy_ne0; rw [hu, this, hRC.2.1]; congr 1; exact Fin.ext heq_j
            · dsimp; omega
          · by_cases hul : u.val = L - tlast + 1
            · exfalso; apply hy_nel; rw [hu]
              have : u = Fin.last (L - tlast + 1) := Fin.ext (by simp [Fin.last, hul])
              rw [this, hRC.2.2.1]
            · obtain ⟨idx, hidx_eq, hidx_gt⟩ := hRC.2.2.2.2 u (by omega) (by omega)
              exact ⟨idx, hidx_eq, Or.inr hidx_gt⟩
      obtain ⟨idx, hidx_eq, hidx_rng⟩ := hy_idx
      rcases hTBmem x hx with ⟨idx2, hxf, hidx2⟩ | ⟨r, _, hrv, u, hu0, hul, hxu⟩
      · have heq := Fin.mk.inj (hfinj (hxf.symm.trans (hxeq.trans hidx_eq)))
        omega
      · exact vs[r].hint u hu0 hul idx (hxu.symm.trans (hxeq.trans hidx_eq))
    -- Note tailR (last) = f tlast = pBot (last) is NOT on pTop (since pTop and pBot are disjoint!)
    have hTR_disj_pTop : ∀ (a : Fin (lTop + 1))
        (y : Fin (j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1) + 1)),
        a.val < lTop → 0 < y.val → pTop a ≠ tailR y := by
      intro a y ha hy
      have hy_lt := y.isLt
      by_cases hyl : y.val < j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1)
      · exact hTR_fresh y hy hyl (pTop a) (Or.inl ⟨a, rfl⟩)
      · have : y = Fin.last _ := Fin.ext (by simp [Fin.last]; omega)
        rw [this, hTRl, hRC.2.2.1, ← hpBl]
        exact hTBdisj a (Fin.last lBot)
    obtain ⟨path1, hp1inj, hp1_0, hp1_l, hp1_adj, hp1_mem⟩ :=
      concat_disjoint_paths pTop hpTinj hpTadj tailR hTRinj hTRadj (by rw [hpTl, hTR0]; dsimp only [segJ]; rw [hsegJ_0]) hTR_disj_pTop
    -- Build oriented left cap capL from pTop 0 to pBot 0 of length s0 + 1!
    have hcapL : ∃ capL : Fin (s0 + 1 + 1) → V,
        Function.Injective capL ∧
        capL 0 = pTop 0 ∧
        capL (Fin.last (s0 + 1)) = pBot 0 ∧
        (∀ r : Fin (s0 + 1), G.Adj (capL r.castSucc) (capL r.succ)) ∧
        (∀ r : Fin (s0 + 1 + 1), 0 < r.val → r.val < s0 + 1 →
          ∃ idx : Fin (L + 1), capL r = f idx ∧ idx.val < s0) := by
      rcases hstarts with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨leftCap f s0 i hs0_lt_i hiL, hLC.1, hLC.2.1.trans h1.symm,
          hLC.2.2.1.trans h2.symm, hLC.2.2.2.1, hLC.2.2.2.2⟩
      · refine ⟨revPath (leftCap f s0 i hs0_lt_i hiL), revPath_injective hLC.1,
          (revPath_zero _).trans (hLC.2.2.1.trans h1.symm),
          (revPath_last _).trans (hLC.2.1.trans h2.symm),
          revPath_adj hLC.2.2.2.1, ?_⟩
        intro r hr0 hrl
        have hr_lt := r.isLt
        exact hLC.2.2.2.2 (Fin.rev r) (by simp [Fin.rev]; omega) (by simp [Fin.rev]; omega)
    obtain ⟨capL, hCLinj, hCL0, hCLl, hCLadj, hCLint⟩ := hcapL
    have hCL_fresh : ∀ (r : Fin (s0 + 1 + 1)), 0 < r.val → r.val < s0 + 1 →
        ∀ x, (∃ a, pTop a = x) ∨ (∃ c, pBot c = x) → x ≠ capL r := by
      intro r hr0 hrl x hx hxeq
      obtain ⟨idx, hidx_eq, hidx_lt⟩ := hCLint r hr0 hrl
      rcases hTBmem x hx with ⟨idx2, hxf, hidx2⟩ | ⟨q, _, hqv, u, hu0, hul, hxu⟩
      · have heq := Fin.mk.inj (hfinj (hxf.symm.trans (hxeq.trans hidx_eq)))
        omega
      · exact vs[q].hint u hu0 hul idx (hxu.symm.trans (hxeq.trans hidx_eq))
    have hdisj_CL_pBot : ∀ (a : Fin (s0 + 1 + 1)) (b : Fin (lBot + 1)),
        a.val < s0 + 1 → 0 < b.val → capL a ≠ pBot b := by
      intro a b ha hb
      by_cases ha0 : a.val = 0
      · have : a = 0 := Fin.ext ha0; rw [this, hCL0]
        exact hTBdisj 0 b
      · exact (hCL_fresh a (by omega) ha (pBot b) (Or.inr ⟨b, rfl⟩)).symm
    obtain ⟨path2, hp2inj, hp2_0, hp2_l, hp2_adj, hp2_mem⟩ :=
      concat_disjoint_paths capL hCLinj hCLadj pBot hpBinj hpBadj hCLl hdisj_CL_pBot
    -- Close path1 and path2 via cycleGraph_of_two_disjoint_paths!
    have hlen_c : A.card + B.card + 1 ≤
        (lTop + (j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1))) + (s0 + 1 + lBot) := by
      have hs1_ge_a : a ≤ vs[1].s := h1_s (by omega)
      omega
    refine ⟨(lTop + (j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1))) + (s0 + 1 + lBot),
      hlen_c, ?_⟩
    apply cycleGraph_of_two_disjoint_paths (by omega)
      path1 hp1inj hp1_adj path2 hp2inj hp2_adj
      (by rw [hp1_0, hp2_0, hCL0])
      (by rw [hp1_l, hTRl, hRC.2.2.1, hp2_l, hpBl])
      ?_ (by omega) (by omega)
    intro a b ha0 hal hEq
    have ha_ne0 : path1 a ≠ pTop 0 := by
      rw [← hp1_0]; intro h
      have h0v : a.val = (0 : Fin _).val := congrArg Fin.val (hp1inj h)
      rw [Fin.val_zero] at h0v; omega
    have ha_nel : path1 a ≠ f ⟨tlast, by omega⟩ := by
      rw [← hRC.2.2.1, ← hTRl, ← hp1_l]; intro h
      have hlv : a.val = (Fin.last _).val := congrArg Fin.val (hp1inj h)
      simp [Fin.last] at hlv; omega
    rcases hp1_mem a with ⟨u, hu⟩ | ⟨u, hu⟩
    · -- path1 a = pTop u
      rcases hp2_mem b with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [hu, hw] at hEq
        have hw_lt := w.isLt
        by_cases hw0 : w.val = 0
        · have : w = 0 := Fin.ext hw0; rw [this, hCL0] at hEq
          exact ha_ne0 (hu.trans hEq)
        · by_cases hwl : w.val = s0 + 1
          · have : w = Fin.last (s0 + 1) := Fin.ext (by simp [Fin.last, hwl])
            rw [this, hCLl] at hEq
            exact hTBdisj u 0 hEq
          · exact hCL_fresh w (by omega) (by omega) (pTop u) (Or.inl ⟨u, rfl⟩) hEq
      · rw [hu, hw] at hEq; exact hTBdisj u w hEq
    · -- path1 a = tailR u (with 0 < u < last if not = pTop last)
      have hu_lt := u.isLt
      by_cases hu0 : u.val = 0
      · have : u = 0 := Fin.ext hu0
        have hua : path1 a = pTop (Fin.last lTop) := by rw [hu, this, hTR0]; dsimp only [segJ]; rw [hsegJ_0, ← hpTl]
        rcases hp2_mem b with ⟨w, hw⟩ | ⟨w, hw⟩
        · rw [hua, hw] at hEq; have hw_lt := w.isLt
          by_cases hw0 : w.val = 0
          · have : w = 0 := Fin.ext hw0; rw [this, hCL0] at hEq
            exact ha_ne0 (hua.trans hEq)
          · by_cases hwl : w.val = s0 + 1
            · have : w = Fin.last (s0 + 1) := Fin.ext (by simp [Fin.last, hwl])
              rw [this, hCLl] at hEq; exact hTBdisj (Fin.last lTop) 0 hEq
            · exact hCL_fresh w (by omega) (by omega) (pTop (Fin.last lTop)) (Or.inl ⟨Fin.last lTop, rfl⟩) hEq
        · rw [hua, hw] at hEq; exact hTBdisj (Fin.last lTop) w hEq
      · by_cases hul : u.val = j - (vs[vs.length - 1 - 1]'(by omega)).t + (L - tlast + 1)
        · apply ha_nel; rw [hu]
          have : u = Fin.last _ := Fin.ext (by simp [Fin.last, hul])
          rw [this, hTRl, hRC.2.2.1]
        · rcases hp2_mem b with ⟨w, hw⟩ | ⟨w, hw⟩
          · rw [hu, hw] at hEq; have hw_lt := w.isLt
            by_cases hw0 : w.val = 0
            · have : w = 0 := Fin.ext hw0; rw [this, hCL0] at hEq
              exact ha_ne0 (hu.trans hEq)
            · by_cases hwl : w.val = s0 + 1
              · have : w = Fin.last (s0 + 1) := Fin.ext (by simp [Fin.last, hwl])
                rw [this, hCLl] at hEq
                exact (hTR_fresh u (by omega) (by omega) (pBot 0) (Or.inr ⟨0, rfl⟩)) hEq.symm
              · -- capL w has idx < s0, whereas tailR u has idx > t_{m-2} >= s0!
                obtain ⟨idx1, hidx1, hlt1⟩ := hCLint w (by omega) (by omega)
                rcases hTRmem u with ⟨d, hd⟩ | ⟨d, hd⟩
                · rw [hd] at hEq; dsimp only [segJ, subPath] at hEq
                  have := Fin.mk.inj (hfinj (hEq.trans hidx1)); omega
                · rw [hd] at hEq; dsimp only [rightCap] at hEq
                  split_ifs at hEq with hd0
                  · have := Fin.mk.inj (hfinj (hEq.trans hidx1)); omega
                  · have := Fin.mk.inj (hfinj (hEq.trans hidx1)); omega
          · rw [hu, hw] at hEq
            exact (hTR_fresh u (by omega) (by omega) (pBot w) (Or.inr ⟨w, rfl⟩)) hEq.symm

/-- Combined Dirac Two-Connected Path-to-Cycle Lemma: for ANY path `f : Fin (L + 1) -> V`
in a 2-connected graph `G` with endpoint neighbor sets `A ⊆ Icc 1 L` (`A.Nonempty`) and
`B ⊆ Ico 0 L` (`B.Nonempty`), `G` contains a cycle of length `>= min (L + 1) (A.card + B.card)`. -/
theorem dirac_long_cycle_of_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (hL2 : 2 ≤ L) (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    (A B : Finset ℕ) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAsub : A ⊆ Finset.Icc 1 L) (hBsub : B ⊆ Finset.Ico 0 L)
    (hAadj : ∀ i ∈ A, ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hBadj : ∀ j ∈ B, ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
    (h3 : 3 ≤ min (L + 1) (A.card + B.card)) :
    ∃ c : ℕ, min (L + 1) (A.card + B.card) ≤ c ∧ cycleGraph c ⊑ G := by
  by_cases hcross : ∃ j ∈ B, ∃ i ∈ A, j < i
  · exact crossing_cycle_ge hL2 f hfinj hfadj A B hAsub hBsub hAadj hBadj hcross h3
  · push Not at hcross
    obtain ⟨c, hc, hcyc⟩ := vine_cycle_ge G h2c hL2 f hfinj hfadj A B hAne hBne
      hAsub hBsub hAadj hBadj hcross
    exact ⟨c, by omega, hcyc⟩

/-- Dirac (1952) Long Cycle Theorem: every 2-connected graph of order `n >= 3` with
minimum degree `>= d` (`d >= 2`) contains a cycle of length `>= min n (2 * d)`. -/
theorem dirac_long_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ G.degree v) :
    ∃ c : ℕ, min (Fintype.card V) (2 * d) ≤ c ∧ cycleGraph c ⊑ G := by
  classical
  set n := Fintype.card V
  have hn3 : 3 ≤ n := h2c.1
  let HasPathLen : ℕ → Prop := fun L =>
    ∃ f : Fin (L + 1) → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)
  have hle_n : ∀ L, HasPathLen L → L < n := by
    intro L ⟨f, hfinj, _⟩
    have := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin] at this; omega
  have hex0 : HasPathLen 0 := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0⟩ := this
    exact ⟨fun _ => v0, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun i => Fin.elim0 i⟩
  let S := (Finset.range n).filter HasPathLen
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hex0⟩⟩
  set L := S.max' hSne
  have hLmem : HasPathLen L := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hLmax : ∀ L', HasPathLen L' → L' ≤ L := fun L' hL' =>
    Finset.le_max' S L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L' hL'), hL'⟩)
  obtain ⟨f, hfinj, hfadj⟩ := hLmem
  -- Every neighbor of f 0 and f L must lie in Im(f) (otherwise extend f to length L + 1!)
  have hN0_on : ∀ u, G.Adj (f ⟨0, by omega⟩) u → ∃ i : Fin (L + 1), f i = u := by
    intro u hu
    by_contra hno
    push Not at hno
    let f' : Fin (L + 1 + 1) → V := fun k =>
      if h : k.val = 0 then u else f ⟨k.val - 1, by have := k.isLt; omega⟩
    have hf'inj : Function.Injective f' := by
      intro a b hab
      have ha := a.isLt; have hb := b.isLt
      dsimp only [f'] at hab
      split_ifs at hab with ha0 hb0 hb0'
      · exact Fin.ext (by omega)
      · exact absurd hab.symm (hno _)
      · exact absurd hab (hno _)
      · have := Fin.mk.inj (hfinj hab); exact Fin.ext (by omega)
    have hf'adj : ∀ k : Fin (L + 1), G.Adj (f' k.castSucc) (f' k.succ) := by
      intro k
      have hk := k.isLt
      dsimp only [f']
      by_cases hk0 : k.val = 0
      · rw [dif_pos (by simp [hk0]), dif_neg (by simp [Fin.succ])]
        have : (⟨k.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [Fin.succ, hk0])
        rw [this]; exact hu.symm
      · rw [dif_neg (by simp [hk0]), dif_neg (by simp [Fin.succ])]
        have heq1 : (⟨k.castSucc.val - 1, by omega⟩ : Fin (L + 1)) =
            (⟨k.val - 1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp)
        have heq2 : (⟨k.succ.val - 1, by omega⟩ : Fin (L + 1)) =
            (⟨k.val - 1, by omega⟩ : Fin L).succ := Fin.ext (by simp [Fin.succ]; omega)
        rw [heq1, heq2]; exact hfadj ⟨k.val - 1, by omega⟩
    have := hLmax (L + 1) ⟨f', hf'inj, hf'adj⟩
    omega
  have hNL_on : ∀ u, G.Adj (f ⟨L, by omega⟩) u → ∃ i : Fin (L + 1), f i = u := by
    intro u hu
    by_contra hno
    push Not at hno
    let f' : Fin (L + 1 + 1) → V := fun k =>
      if h : k.val ≤ L then f ⟨k.val, by omega⟩ else u
    have hf'inj : Function.Injective f' := by
      intro a b hab
      have ha := a.isLt; have hb := b.isLt
      dsimp only [f'] at hab
      split_ifs at hab with ha1 hb1 hb1'
      · exact Fin.ext (Fin.mk.inj (hfinj hab))
      · exact absurd hab (hno _)
      · exact absurd hab.symm (hno _)
      · exact Fin.ext (by omega)
    have hf'adj : ∀ k : Fin (L + 1), G.Adj (f' k.castSucc) (f' k.succ) := by
      intro k
      have hk := k.isLt
      dsimp only [f']
      by_cases hkl : k.val < L
      · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
        have heq1 : (⟨k.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = (⟨k.val, hkl⟩ : Fin L).castSucc := rfl
        have heq2 : (⟨k.succ.val, by simp; omega⟩ : Fin (L + 1)) = (⟨k.val, hkl⟩ : Fin L).succ := rfl
        rw [heq1, heq2]; exact hfadj ⟨k.val, hkl⟩
      · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
        have : (⟨k.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]; exact hu
    have := hLmax (L + 1) ⟨f', hf'inj, hf'adj⟩
    omega
  let A : Finset ℕ := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
  let B : Finset ℕ := (Finset.Ico 0 L).filter (fun j => ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
  have hAcard : d ≤ A.card := by
    have hdeg0 : d ≤ (G.neighborFinset (f ⟨0, by omega⟩)).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _
    have hinj : (G.neighborFinset (f ⟨0, by omega⟩)).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun u => if h : G.Adj (f ⟨0, by omega⟩) u then (hN0_on u h).choose.val else 0) ?_ ?_
      · intro u hu
        have hadj : G.Adj (f ⟨0, by omega⟩) u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        simp only [dif_pos hadj]
        set idx := (hN0_on u hadj).choose
        have hidx_eq : f idx = u := (hN0_on u hadj).choose_spec
        have hidx_pos : 0 < idx.val := by
          by_contra h0
          have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this] at hidx_eq; rw [← hidx_eq] at hadj
          exact G.ne_of_adj hadj rfl
        have hidx_lt := idx.isLt
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
        have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
        rw [this, hidx_eq]; exact hadj
      · intro u1 hu1 u2 hu2 heq
        have h1 : G.Adj (f ⟨0, by omega⟩) u1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu1
        have h2 : G.Adj (f ⟨0, by omega⟩) u2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu2
        simp only [dif_pos h1, dif_pos h2] at heq
        rw [← (hN0_on u1 h1).choose_spec, ← (hN0_on u2 h2).choose_spec]
        congr 1; exact Fin.ext heq
    omega
  have hBcard : d ≤ B.card := by
    have hdegL : d ≤ (G.neighborFinset (f ⟨L, by omega⟩)).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _
    have hinj : (G.neighborFinset (f ⟨L, by omega⟩)).card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun u => if h : G.Adj (f ⟨L, by omega⟩) u then (hNL_on u h).choose.val else 0) ?_ ?_
      · intro u hu
        have hadj : G.Adj (f ⟨L, by omega⟩) u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        simp only [dif_pos hadj]
        set idx := (hNL_on u hadj).choose
        have hidx_eq : f idx = u := (hNL_on u hadj).choose_spec
        have hidx_ltL : idx.val < L := by
          have hlt := idx.isLt
          by_contra hge
          have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this] at hidx_eq; rw [← hidx_eq] at hadj
          exact G.ne_of_adj hadj rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hidx_ltL⟩, hidx_ltL, ?_⟩
        have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
        rw [this, hidx_eq]; exact hadj
      · intro u1 hu1 u2 hu2 heq
        have h1 : G.Adj (f ⟨L, by omega⟩) u1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu1
        have h2 : G.Adj (f ⟨L, by omega⟩) u2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu2
        simp only [dif_pos h1, dif_pos h2] at heq
        rw [← (hNL_on u1 h1).choose_spec, ← (hNL_on u2 h2).choose_spec]
        congr 1; exact Fin.ext heq
    omega
  have hL2 : 2 ≤ L := by
    have h1 : A.card ≤ L := by
      have := Finset.card_le_card (show A ⊆ Finset.Icc 1 L from Finset.filter_subset _ _)
      simp only [Nat.card_Icc] at this; omega
    omega
  obtain ⟨c, hc, hcyc⟩ := dirac_long_cycle_of_path G h2c hL2 f hfinj hfadj A B
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
    (by omega)
  -- If min n (2*d) <= c we are done; otherwise c >= L + 1 and L + 1 < n, contradicting max L!
  by_cases hdone : min n (2 * d) ≤ c
  · exact ⟨c, hdone, hcyc⟩
  · exfalso
    have hL1_lt_n : L + 1 < n := by omega
    have hc_ge : L + 1 ≤ c := by omega
    have hc3 : 3 ≤ c := by omega
    have : NeZero c := ⟨by omega⟩
    obtain ⟨g, hginj, hgadj⟩ := exists_fin_adj_of_cycleGraph hc3 hcyc
    -- First, c <= L + 1 (since a c-cycle gives a path of length c - 1 <= L)
    have hc_le : c ≤ L + 1 := by
      have : HasPathLen (c - 1) := by
        refine ⟨fun i => g ⟨i.val, by have := i.isLt; omega⟩, ?_, ?_⟩
        · intro x y hxy; exact Fin.ext (Fin.mk.inj (hginj hxy))
        · intro i
          have hi := i.isLt
          have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨i.val, by omega⟩ : Fin c)
          have hlt : i.val + 1 < c := by omega
          have hadd : ((⟨i.val, by omega⟩ : Fin c) + 1).val = i.val + 1 := by
            rw [hmod, if_pos hlt]
          have heq2 : (⟨i.succ.val, by omega⟩ : Fin c) = (⟨i.val, by omega⟩ : Fin c) + 1 :=
            Fin.ext (by simp [Fin.succ, hadd])
          dsimp only; rw [heq2]; exact hgadj ⟨i.val, by omega⟩
      have := hLmax (c - 1) this; omega
    -- Since c = L + 1 < n, there is a vertex outside Im(g)!
    let imgG : Finset V := Finset.univ.image g
    have himg_card : imgG.card = c := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hex_out : ∃ v : V, v ∉ imgG := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ imgG := fun v _ => hall v
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this; omega
    obtain ⟨v0, hv0⟩ := hex_out
    -- Since G is connected (delete a vertex != v0, or take a walk from v0 to g 0 in G):
    have hconnG : G.Connected := by
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      refine SimpleGraph.Connected.mk (fun u w => ?_)
      -- Pick a vertex z distinct from u and w (exists since n >= 3)!
      have hex_z : ∃ z : V, z ≠ u ∧ z ≠ w := by
        have hlt : ({u, w} : Finset V).card < (Finset.univ : Finset V).card := by
          have h1 : ({u, w} : Finset V).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ]; omega
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨z, hz.1, hz.2⟩
      obtain ⟨z, hzu, hzw⟩ := hex_z
      obtain ⟨wk⟩ := (h2c.2 z).preconnected ⟨u, hzu.symm⟩ ⟨w, hzw.symm⟩
      exact ⟨wk.map (SimpleGraph.Embedding.induce {x | x ≠ z}).toHom⟩
    obtain ⟨w⟩ := hconnG.preconnected v0 (g ⟨0, by omega⟩)
    -- Walk from v0 (∉ imgG) to g 0 (∈ imgG) has a first edge entering imgG!
    have hex_edge : ∃ u : V, u ∉ imgG ∧ ∃ r : Fin c, G.Adj u (g r) := by
      suffices ∀ a b (wk : G.Walk a b), a ∉ imgG → b ∈ imgG →
          ∃ u : V, u ∉ imgG ∧ ∃ r : Fin c, G.Adj u (g r) from
        this v0 (g ⟨0, by omega⟩) w hv0 (Finset.mem_image_of_mem g (Finset.mem_univ _))
      intro a b wk
      induction wk with
      | nil => intro ha hb; exact absurd hb ha
      | @cons x y z hxy wk' ih =>
        intro hx hz
        by_cases hy : y ∈ imgG
        · rw [Finset.mem_image] at hy
          obtain ⟨r, _, rfl⟩ := hy
          exact ⟨x, hx, r, hxy⟩
        · exact ih hy hz
    obtain ⟨u, hu_out, r0, hadj_ur⟩ := hex_edge
    have hu_ne : ∀ r : Fin c, u ≠ g r := fun r h =>
      hu_out (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ r))
    -- Open the c-cycle at r0 and prepend u -> path of length c = L + 1!
    have : NeZero c := ⟨by omega⟩
    let pExt : Fin (c + 1) → V := fun k =>
      if h : k.val = 0 then u else g (r0 + ⟨(k.val - 1) % c, Nat.mod_lt _ (by omega)⟩)
    have hpExt_inj : Function.Injective pExt := by
      intro x y hxy
      have hx := x.isLt; have hy := y.isLt
      dsimp only [pExt] at hxy
      split_ifs at hxy with hx0 hy0 hy0'
      · exact Fin.ext (by omega)
      · exact absurd hxy (hu_ne _)
      · exact absurd hxy.symm (hu_ne _)
      · have h1 := add_left_cancel (hginj hxy)
        have h2 := Fin.mk.inj h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
        exact Fin.ext (by omega)
    have hpExt_adj : ∀ k : Fin c, G.Adj (pExt k.castSucc) (pExt k.succ) := by
      intro k
      have hk := k.isLt
      dsimp only [pExt]
      by_cases hk0 : k.val = 0
      · rw [dif_pos (by simp [hk0]), dif_neg (by simp [Fin.succ])]
        have hidx0 : (⟨(k.succ.val - 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = 0 :=
          Fin.ext (by simp [Fin.succ, hk0])
        rw [hidx0, add_zero]; exact hadj_ur
      · rw [dif_neg (by simp [hk0]), dif_neg (by simp [Fin.succ])]
        have hsucc_eq : r0 + ⟨(k.succ.val - 1) % c, Nat.mod_lt _ (by omega)⟩ =
            (r0 + ⟨(k.castSucc.val - 1) % c, Nat.mod_lt _ (by omega)⟩) + 1 := by
          rw [add_assoc]; congr 1
          have h1 : (k.castSucc.val - 1) % c = k.val - 1 := by simp; exact Nat.mod_eq_of_lt (by omega)
          have h2 : (k.succ.val - 1) % c = k.val := by simp [Fin.succ]; exact Nat.mod_eq_of_lt (by omega)
          have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨(k.castSucc.val - 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c)
          apply Fin.ext
          rw [hmod, if_pos (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
          dsimp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsucc_eq]; exact hgadj _
    have := hLmax c ⟨pExt, hpExt_inj, hpExt_adj⟩
    omega


/-! ### Section 4: Kopylov (1977) Circumference Theorem -/

/-- Monotonicity of 2-connectivity under adding edges. -/
theorem isTwoConnected_mono {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (h2c : IsTwoConnected G) : IsTwoConnected G' := by
  refine ⟨h2c.1, fun v => ?_⟩
  have hconn := h2c.2 v
  have : Nonempty ↑{u : V | u ≠ v} := hconn.nonempty
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  obtain ⟨w⟩ := hconn.preconnected x y
  exact ⟨w.map (⟨id, fun h => hle h⟩ : G.induce {u | u ≠ v} →g G'.induce {u | u ≠ v})⟩

/-- If `G` has no `c`-cycle (`c >= 3`) but `addEdge G u v` (`u != v`, `¬ G.Adj u v`) does,
then `G` contains a simple path of length `c - 1` from `u` to `v`. -/
theorem exists_path_of_addEdge_cycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    {c : ℕ} (hc3 : 3 ≤ c) (hnoG : ¬ (cycleGraph c ⊑ G))
    (hcyc : cycleGraph c ⊑ addEdge G u v) :
    ∃ f : Fin (c - 1 + 1) → V,
      Function.Injective f ∧ f 0 = u ∧ f (Fin.last (c - 1)) = v ∧
      ∀ i : Fin (c - 1), G.Adj (f i.castSucc) (f i.succ) := by
  have : NeZero c := ⟨by omega⟩
  obtain ⟨g, hginj, hgadj⟩ := exists_fin_adj_of_cycleGraph hc3 hcyc
  -- Not all edges of g lie in G (else cycleGraph c ⊑ G)!
  have hex_bad : ∃ r : Fin c, ¬ G.Adj (g r) (g (r + 1)) := by
    by_contra hall
    push Not at hall
    exact hnoG (cycleGraph_of_fin_adj hc3 g hginj hall)
  obtain ⟨r, hr_bad⟩ := hex_bad
  have hr_add := hgadj r
  rw [adj_addEdge] at hr_add
  have hr_uv : (g r = u ∧ g (r + 1) = v) ∨ (g r = v ∧ g (r + 1) = u) :=
    (hr_add.resolve_left hr_bad).1
  -- Every other edge (g a, g (a + 1)) for a != r lies in G!
  have hother : ∀ a : Fin c, a ≠ r → G.Adj (g a) (g (a + 1)) := by
    intro a ha
    have h1 := hgadj a
    rw [adj_addEdge] at h1
    rcases h1 with hG | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
    · exact hG
    · exfalso
      rcases hr_uv with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · exact ha (hginj (h1.trans hr1.symm))
      · have heq1 : a = r + 1 := hginj (h1.trans hr2.symm)
        have heq2 : a + 1 = r := hginj (h2.trans hr1.symm)
        have h2steps : r + 1 + 1 = r := by rw [← heq1, heq2]
        have hzero : (1 : Fin c) + 1 = 0 := by
          have := add_left_cancel (a := r) (by simpa [add_assoc] using h2steps)
          exact this
        have hval : ((1 : Fin c) + 1).val = 2 := by
          have h1v : (1 : Fin c).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          have hmod := fin_val_add_one (by omega : 2 ≤ c) (1 : Fin c)
          rw [hmod, if_pos (by omega), h1v]
        rw [hzero, Fin.val_zero] at hval; omega
    · exfalso
      rcases hr_uv with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · have heq1 : a = r + 1 := hginj (h1.trans hr2.symm)
        have heq2 : a + 1 = r := hginj (h2.trans hr1.symm)
        have h2steps : r + 1 + 1 = r := by rw [← heq1, heq2]
        have hzero : (1 : Fin c) + 1 = 0 := by
          have := add_left_cancel (a := r) (by simpa [add_assoc] using h2steps)
          exact this
        have hval : ((1 : Fin c) + 1).val = 2 := by
          have h1v : (1 : Fin c).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
          have hmod := fin_val_add_one (by omega : 2 ≤ c) (1 : Fin c)
          rw [hmod, if_pos (by omega), h1v]
        rw [hzero, Fin.val_zero] at hval; omega
      · exact ha (hginj (h1.trans hr1.symm))
  -- Build the (c - 1)-path from u to v!
  rcases hr_uv with ⟨hru, hrv⟩ | ⟨hrv, hru⟩
  · -- g r = u, g (r + 1) = v: walk backwards r, r - 1, ..., r - (c - 1) = r + 1
    let f : Fin (c - 1 + 1) → V := fun i => g (r - ⟨i.val, by have := i.isLt; omega⟩)
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have h1 := sub_right_injective (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    · dsimp only [f]
      have h0 : (⟨(0 : Fin (c - 1 + 1)).val, by omega⟩ : Fin c) = 0 := Fin.ext (by simp)
      rw [h0, sub_zero]; exact hru
    · dsimp only [f]
      have hl : r - ⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ = r + 1 := by
        rw [sub_eq_iff_eq_add, add_assoc]
        have h1v : (1 : Fin c).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨c - 1, by omega⟩ : Fin c)
        have heq : (1 : Fin c) + ⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ = 0 := by
          rw [add_comm]
          have : (⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ : Fin c) = ⟨c - 1, by omega⟩ :=
            Fin.ext (by simp [Fin.last])
          rw [this]
          apply Fin.ext
          rw [hmod, if_neg (by dsimp; omega), Fin.val_zero]
        rw [heq, add_zero]
      rw [hl]; exact hrv
    · intro i
      have hi := i.isLt
      dsimp only [f]
      set a : Fin c := r - ⟨i.succ.val, by simp [Fin.succ]; omega⟩
      have ha1 : a + 1 = r - ⟨i.castSucc.val, by simp; omega⟩ := by
        dsimp only [a]
        have hstep : (⟨i.succ.val, by simp [Fin.succ]; omega⟩ : Fin c) =
            ⟨i.castSucc.val, by simp; omega⟩ + 1 := by
          have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨i.castSucc.val, by simp; omega⟩ : Fin c)
          apply Fin.ext; rw [hmod, if_pos (by simp; omega)]; simp [Fin.succ]
        rw [hstep]; abel
      have hane : a ≠ r := by
        intro heq
        have h0 : (⟨i.succ.val, by simp [Fin.succ]; omega⟩ : Fin c) = 0 := by
          have := sub_eq_self.mp heq; exact this
        have h0v : i.succ.val = 0 := by
          have := congrArg Fin.val h0; simp at this
        simp [Fin.succ] at h0v
      rw [← ha1]
      exact (hother a hane).symm
  · -- g r = v, g (r + 1) = u: walk forwards r + 1, r + 2, ..., r + 1 + (c - 1) = r
    let f : Fin (c - 1 + 1) → V := fun i => g ((r + 1) + ⟨i.val, by have := i.isLt; omega⟩)
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      have h1 := add_left_cancel (hginj hxy)
      exact Fin.ext (Fin.mk.inj h1)
    · dsimp only [f]
      have h0 : (⟨(0 : Fin (c - 1 + 1)).val, by omega⟩ : Fin c) = 0 := Fin.ext (by simp)
      rw [h0, add_zero]; exact hru
    · dsimp only [f]
      have hl : r + 1 + ⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ = r := by
        rw [add_assoc]
        have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨c - 1, by omega⟩ : Fin c)
        have heq : (1 : Fin c) + ⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ = 0 := by
          rw [add_comm]
          have : (⟨(Fin.last (c - 1)).val, by simp [Fin.last]; omega⟩ : Fin c) = ⟨c - 1, by omega⟩ :=
            Fin.ext (by simp [Fin.last])
          rw [this]
          apply Fin.ext
          rw [hmod, if_neg (by dsimp; omega), Fin.val_zero]
        rw [heq, add_zero]
      rw [hl]; exact hrv
    · intro i
      have hi := i.isLt
      dsimp only [f]
      set a : Fin c := (r + 1) + ⟨i.castSucc.val, by simp; omega⟩
      have ha1 : a + 1 = (r + 1) + ⟨i.succ.val, by simp [Fin.succ]; omega⟩ := by
        dsimp only [a]; rw [add_assoc]; congr 1
        have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨i.castSucc.val, by simp; omega⟩ : Fin c)
        apply Fin.ext; rw [hmod, if_pos (by simp; omega)]; simp [Fin.succ]
      have hane : a ≠ r := by
        intro heq
        have h1 : (1 : Fin c) + ⟨i.castSucc.val, by simp; omega⟩ = 0 := by
          have := add_left_cancel (a := r) (by simpa [a, add_assoc] using heq)
          exact this
        have hmod := fin_val_add_one (by omega : 2 ≤ c) (⟨i.castSucc.val, by simp; omega⟩ : Fin c)
        have hv : ((⟨i.castSucc.val, by simp; omega⟩ : Fin c) + 1).val = i.val + 1 := by
          rw [hmod, if_pos (by simp; omega)]; simp
        rw [add_comm] at h1
        rw [h1, Fin.val_zero] at hv; omega
      rw [← ha1]
      exact hother a hane

/-- Express `(G.induce (S : Set V)).edgeFinset.card` as the number of edges of `G` with both endpoints in `S`. -/
theorem card_edgeFinset_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)).card := by
  classical
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨?_, ?_⟩
    · induction e using Sym2.ind with
      | _ x y => simpa using he
    · intro x hx
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact a.2
        · exact b.2
  · intro e1 _ e2 _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨heG, heS⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∈ S := heS x (Sym2.mem_mk_left x y)
      have hy : y ∈ S := heS y (Sym2.mem_mk_right x y)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset]; exact heG

/-- Deleting a vertex `v ∈ S` removes exactly `(G.neighborFinset v ∩ S).card` induced edges. -/
theorem card_edgeFinset_induce_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card +
      (G.neighborFinset v ∩ S).card := by
  classical
  rw [card_edgeFinset_induce_eq, card_edgeFinset_induce_eq]
  set ES := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)
  have hpart : ES.card = (ES.filter (fun e => v ∈ e)).card + (ES.filter (fun e => v ∉ e)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)),
      Finset.filter_union_filter_not_eq]
  have h1 : (ES.filter (fun e => v ∉ e)).card =
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S.erase v)).card := by
    congr 1; ext e
    simp only [ES, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨heG, heS⟩, hnv⟩
      exact ⟨heG, fun x hx => ⟨fun hxv => hnv (hxv ▸ hx), heS x hx⟩⟩
    · rintro ⟨heG, heE⟩
      exact ⟨⟨heG, fun x hx => (heE x hx).2⟩, fun hve => (heE v hve).1 rfl⟩
  have h2 : (G.neighborFinset v ∩ S).card = (ES.filter (fun e => v ∈ e)).card := by
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      simp only [ES, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨⟨hw.1, fun x hx => ?_⟩, Sym2.mem_mk_left v w⟩
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact hw.2
    · intro w1 _ w2 _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      simp only [ES, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨⟨heG, heS⟩, hve⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · refine ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr heG,
            heS y (Sym2.mem_mk_right _ _)⟩, rfl⟩
        · refine ⟨x, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr heG.symm,
            heS x (Sym2.mem_mk_left _ _)⟩, Sym2.eq_swap⟩
  omega

/-- Edge count of any induced subgraph on `S` is at most `|S| * (|S| - 1) / 2`. -/
theorem card_edgeFinset_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ S.card * (S.card - 1) / 2 := by
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))
  have hcardS : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  have hsum : ∑ v : (S : Set V), (G.induce (S : Set V)).degree v ≤
      ∑ _v : (S : Set V), (S.card - 1) := by
    refine Finset.sum_le_sum (fun v _ => ?_)
    have hlt := (G.induce (S : Set V)).degree_lt_card_verts v
    rw [hcardS] at hlt; omega
  rw [Finset.sum_const, Finset.card_univ, hcardS, smul_eq_mul] at hsum
  omega

/-- Induced edge count on `Finset.univ` equals `G.edgeFinset.card`. -/
theorem card_edgeFinset_induce_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
  rw [card_edgeFinset_induce_eq]
  congr 1; ext e; simp

/-- Core disintegration lemma with floor `r` (`r <= S.card`) and threshold `t`:
iteratively deleting vertices of induced degree `<= t` (stopping if `|S| = r` or min degree `>= t + 1`)
produces `H ⊆ S` with all five Kopylov invariants simultaneously! -/
theorem disintegrate_to_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t r : ℕ) :
    ∀ d : ℕ, ∀ S : Finset V, r ≤ S.card → S.card - r ≤ d →
      ∃ H : Finset V,
        H ⊆ S ∧
        r ≤ H.card ∧
        (H.card = r ∨ ∀ v ∈ H, t + 1 ≤ (G.neighborFinset v ∩ H).card) ∧
        (∀ x ∈ S, x ∉ H → (G.neighborFinset x ∩ H).card ≤ t) ∧
        (G.induce (S : Set V)).edgeFinset.card ≤
          (G.induce (H : Set V)).edgeFinset.card + t * (S.card - H.card) ∧
        (∀ K : Finset V, K ⊆ S → (∀ v ∈ K, t + 1 ≤ (G.neighborFinset v ∩ K).card) → K ⊆ H) := by
  intro d
  induction d with
  | zero =>
    intro S hr hdist
    refine ⟨S, Subset.rfl, hr, Or.inl (by omega), fun x hx hnx => absurd hx hnx,
      by simp, fun K hKS _ => hKS⟩
  | succ d ih =>
    intro S hr hdist
    by_cases hstop : S.card = r ∨ ∀ v ∈ S, t + 1 ≤ (G.neighborFinset v ∩ S).card
    · exact ⟨S, Subset.rfl, hr, hstop, fun x hx hnx => absurd hx hnx, by simp, fun K hKS _ => hKS⟩
    · push Not at hstop
      obtain ⟨hneq, v, hvS, hdegv⟩ := hstop
      let S' := S.erase v
      have hcard' : S'.card = S.card - 1 := Finset.card_erase_of_mem hvS
      have hsub' : S' ⊆ S := Finset.erase_subset v S
      obtain ⟨H, hHS', hrH, hHcore, hHout, hHedges, hHK⟩ := ih S' (by omega) (by omega)
      have hHS : H ⊆ S := Subset.trans hHS' hsub'
      have hHcard_le : H.card ≤ S'.card := Finset.card_le_card hHS'
      refine ⟨H, hHS, hrH, hHcore, ?_, ?_, ?_⟩
      · intro x hxS hxnH
        by_cases hxv : x = v
        · subst hxv
          have hsub_n : G.neighborFinset x ∩ H ⊆ G.neighborFinset x ∩ S :=
            Finset.inter_subset_inter_left hHS
          have := Finset.card_le_card hsub_n; omega
        · exact hHout x (Finset.mem_erase.mpr ⟨hxv, hxS⟩) hxnH
      · have her := card_edgeFinset_induce_erase G S hvS
        have hmul : t * (S.card - H.card) = t * (S'.card - H.card) + t := by
          have : S.card - H.card = (S'.card - H.card) + 1 := by omega
          rw [this, mul_add, mul_one]
        dsimp only [S'] at hHedges hmul
        omega
      · intro K hKS hKdeg
        apply hHK K _ hKdeg
        intro x hxK
        refine Finset.mem_erase.mpr ⟨?_, hKS hxK⟩
        intro hxv; subst hxv
        have hsub_n : G.neighborFinset x ∩ K ⊆ G.neighborFinset x ∩ S :=
          Finset.inter_subset_inter_left hKS
        have := Finset.card_le_card hsub_n
        have := hKdeg x hxK
        omega

/-- Pure-arithmetic convexity of `kopFn n k b` on `2 <= b <= (k - 1) / 2`. -/
theorem kopFn_le_endpoints {n k b : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ n)
    (hb2 : 2 ≤ b) (hba : b ≤ (k - 1) / 2) :
    kopFn n k b ≤ max (kopFn n k 2) (kopFn n k ((k - 1) / 2)) := by
  set a := (k - 1) / 2
  have ha2 : 2 ≤ a := by omega
  have h2_kop : ∀ x : ℕ, x ≤ a → 2 * kopFn n k x = (k - x) * (k - x - 1) + 2 * x * (n - (k - x)) := by
    intro x _
    dsimp only [kopFn]
    have heven : 2 ∣ (k - x) * (k - x - 1) := by
      rcases Nat.even_or_odd (k - x) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (k - x - 1), by rw [hm]; ring⟩
      · have hpred : k - x - 1 = 2 * m := by omega
        exact ⟨(2 * m + 1) * m, by rw [hpred, hm]; ring⟩
    have hdiv := Nat.mul_div_cancel' heven
    have hmul : 2 * ((k - x) * (k - x - 1) / 2 + x * (n - (k - x))) =
        2 * ((k - x) * (k - x - 1) / 2) + 2 * (x * (n - (k - x))) := Nat.mul_add 2 _ _
    rw [hmul, hdiv]; ring
  by_cases ha_eq : a = 2
  · have hb_eq : b = 2 := by omega
    rw [hb_eq]; exact le_max_left _ _
  · -- a > 2: check (a - b) * (2 * kopFn 2) + (b - 2) * (2 * kopFn a) >= (a - 2) * (2 * kopFn b)
    have h2_2 := h2_kop 2 (by omega)
    have h2_b := h2_kop b hba
    have h2_a := h2_kop a le_rfl
    have hconv : (a - 2) * (2 * kopFn n k b) ≤ (a - b) * (2 * kopFn n k 2) + (b - 2) * (2 * kopFn n k a) := by
      zify [hk5, hkn, hb2, hba, ha2, (show b ≤ k by omega), (show a ≤ k by omega),
        (show 2 ≤ k by omega), (show k - b ≤ n by omega), (show k - a ≤ n by omega),
        (show k - 2 ≤ n by omega), (show 1 ≤ k - b by omega), (show 1 ≤ k - a by omega),
        (show 1 ≤ k - 2 by omega)] at h2_2 h2_b h2_a ⊢
      have hab_nn : (0 : ℤ) ≤ (a : ℤ) - b := by omega
      have hb2_nn : (0 : ℤ) ≤ (b : ℤ) - 2 := by omega
      have ha2_nn : (0 : ℤ) ≤ (a : ℤ) - 2 := by omega
      have hcub : (0 : ℤ) ≤ 3 * ((a : ℤ) - b) * ((b : ℤ) - 2) * ((a : ℤ) - 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hab_nn) hb2_nn) ha2_nn
      nlinarith
    set M := max (kopFn n k 2) (kopFn n k a)
    have hle2 : kopFn n k 2 ≤ M := le_max_left _ _
    have hlea : kopFn n k a ≤ M := le_max_right _ _
    have hM : (a - b) * (2 * kopFn n k 2) + (b - 2) * (2 * kopFn n k a) ≤ (a - 2) * (2 * M) := by
      have h1 : (a - b) * (2 * kopFn n k 2) ≤ (a - b) * (2 * M) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (b - 2) * (2 * kopFn n k a) ≤ (b - 2) * (2 * M) := Nat.mul_le_mul_left _ (by omega)
      have hadd : (a - b) + (b - 2) = a - 2 := by omega
      calc (a - b) * (2 * kopFn n k 2) + (b - 2) * (2 * kopFn n k a)
          ≤ (a - b) * (2 * M) + (b - 2) * (2 * M) := Nat.add_le_add h1 h2
        _ = ((a - b) + (b - 2)) * (2 * M) := (Nat.add_mul _ _ _).symm
        _ = (a - 2) * (2 * M) := by rw [hadd]
    have hpos : 0 < 2 * (a - 2) := by omega
    have hfinal : 2 * (a - 2) * kopFn n k b ≤ 2 * (a - 2) * M := by nlinarith
    exact Nat.le_of_mul_le_mul_left hfinal hpos

/-- Kopylov (1977) Circumference Theorem: every 2-connected graph `G` of order `n >= k >= 5`
containing no cycle of length `>= k` satisfies
`e(G) <= max (kopFn n k 2) (kopFn n k ((k - 1) / 2))`,
where `kopFn n k t = (k - t) * (k - t - 1) / 2 + t * (n - (k - t))`. -/
theorem kopylov_circumference {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    {k : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ Fintype.card V)
    (hno : ∀ c, k ≤ c → ¬ (cycleGraph c ⊑ G)) :
    G.edgeFinset.card ≤ max (kopFn (Fintype.card V) k 2) (kopFn (Fintype.card V) k ((k - 1) / 2)) := by
  classical
  set n := Fintype.card V
  -- Step 1: Pass to edge-maximal C_{>= k}-free supergraph by strong induction on missing edges!
  suffices hmax : ∀ d : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      IsTwoConnected G →
      (∀ c, k ≤ c → ¬ (cycleGraph c ⊑ G)) →
      n * n - G.edgeFinset.card ≤ d →
      G.edgeFinset.card ≤ max (kopFn n k 2) (kopFn n k ((k - 1) / 2)) by
    exact hmax (n * n - G.edgeFinset.card) G h2c hno le_rfl
  intro d
  induction d with
  | zero =>
    -- G has >= n^2 edges, impossible since e(G) <= n*(n-1)/2 < n^2!
    intro G _ h2c hno hdist
    have hle : G.edgeFinset.card ≤ n * (n - 1) / 2 := by
      have h := card_edgeFinset_induce_le G Finset.univ
      rw [card_edgeFinset_induce_univ, Finset.card_univ] at h; exact h
    have hlt : n * (n - 1) / 2 < n * n := by
      have hn1 : 1 ≤ n := by omega
      have hn_sub : n - 1 ≤ n := Nat.sub_le n 1
      have : n * (n - 1) < 2 * (n * n) := by nlinarith
      omega
    omega
  | succ d ih =>
    intro G _ h2c hno hdist
    -- If there is a non-edge (u, v) whose addition stays C_{>= k}-free, add it and apply IH!
    by_cases hadd : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ ∀ c, k ≤ c → ¬ (cycleGraph c ⊑ addEdge G u v)
    · obtain ⟨u, v, huv, hnuv, hno'⟩ := hadd
      have hcard_lt : G.edgeFinset.card < (addEdge G u v).edgeFinset.card := by
        rw [card_edgeFinset_addEdge G huv hnuv]; omega
      have hle_max := ih (addEdge G u v) (isTwoConnected_mono (le_addEdge G u v) h2c) hno' (by omega)
      omega
    · -- G is edge-maximal C_{>= k}-free: every non-adjacent pair u != v has a path of length >= k - 1!
      push Not at hadd
      have hpair_path : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
          ∃ L : ℕ, k - 1 ≤ L ∧ ∃ f : Fin (L + 1) → V,
            Function.Injective f ∧ f 0 = u ∧ f (Fin.last L) = v ∧
            ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ) := by
        intro u v huv hnuv
        obtain ⟨c, hck, hcyc⟩ := hadd u v huv hnuv
        obtain ⟨f, hfinj, hf0, hfl, hfadj⟩ :=
          exists_path_of_addEdge_cycle (by omega) (hno c hck) hcyc
        exact ⟨c - 1, by omega, f, hfinj, hf0, hfl, hfadj⟩
      -- Step 2: Disintegrate G to a-core H with floor r = k - a (where a = (k - 1) / 2)!
      set a := (k - 1) / 2
      have ha2 : 2 ≤ a := by omega
      have hka_le : k - a ≤ n := by omega
      obtain ⟨H, _, hHge, hHcore, hHout, hHedges, _⟩ :=
        disintegrate_to_core G a (k - a) n Finset.univ (by rw [Finset.card_univ]; exact hka_le)
          (by rw [Finset.card_univ]; omega)
      rw [card_edgeFinset_induce_univ, Finset.card_univ] at hHedges
      change G.edgeFinset.card ≤ (G.induce (H : Set V)).edgeFinset.card + a * (n - H.card) at hHedges
      -- Case A: H.card = k - a -> e(G) <= kopFn n k a!
      rcases hHcore with hHcard_eq | hHmindeg
      · have hle_H := card_edgeFinset_induce_le G H
        have h1 : G.edgeFinset.card ≤ kopFn n k a := by
          dsimp only [kopFn]; rw [hHcard_eq] at hle_H hHedges; omega
        exact le_trans h1 (le_max_right _ _)
      · -- Case B: H.card >= k - a + 1 (if H.card = k - a we already win too!) and min deg in H >= a + 1
        by_cases hHcard_eq : H.card = k - a
        · have hle_H := card_edgeFinset_induce_le G H
          have h1 : G.edgeFinset.card ≤ kopFn n k a := by
            dsimp only [kopFn]; rw [hHcard_eq] at hle_H hHedges; omega
          exact le_trans h1 (le_max_right _ _)
        have hHcard_gt : k - a + 1 ≤ H.card := by omega
        -- Step 3a: Prove H is a clique!
        have hHclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := by
          by_contra hnot
          push Not at hnot
          obtain ⟨u0, hu0, v0, hv0, huv0, hnuv0⟩ := hnot
          -- Take a LONGEST path in G with BOTH endpoints in H!
          let HasHPath : ℕ → Prop := fun L =>
            ∃ f : Fin (L + 1) → V, Function.Injective f ∧
              f ⟨0, by omega⟩ ∈ H ∧ f ⟨L, by omega⟩ ∈ H ∧
              ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)
          have hle_n : ∀ L, HasHPath L → L < n := by
            intro L ⟨f, hfinj, _, _, _⟩
            have := Fintype.card_le_of_injective f hfinj
            simp only [Fintype.card_fin] at this; omega
          obtain ⟨L0, hL0_ge, f0, hf0inj, hf0_0, hf0_l, hf0adj⟩ := hpair_path u0 v0 huv0 hnuv0
          have hex0 : HasHPath L0 := ⟨f0, hf0inj, by simpa [hf0_0] using hu0,
            by change f0 (Fin.last L0) ∈ H; rw [hf0_l]; exact hv0, hf0adj⟩
          let SP := (Finset.range n).filter HasHPath
          have hSPne : SP.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩⟩
          set L := SP.max' hSPne
          have hLge : k - 1 ≤ L := by
            have := Finset.le_max' SP L0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩)
            omega
          have hLmem : HasHPath L := (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2
          have hLmax : ∀ L', HasHPath L' → L' ≤ L := fun L' hL' =>
            Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L' hL'), hL'⟩)
          obtain ⟨f, hfinj, hf0H, hfLH, hfadj⟩ := hLmem
          -- If f 0 ~ f L, we immediately get cycleGraph (L + 1) ⊑ G with L + 1 >= k!
          by_cases h0L : G.Adj (f ⟨0, by omega⟩) (f ⟨L, by omega⟩)
          · exact hno (L + 1) (by omega) (by
              have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := L) (by omega) le_rfl h0L
              simpa using hcyc)
          · -- Every H-neighbor of f 0 and f L must lie on f!
            have hN0_on : ∀ w ∈ H, G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
              intro w hwH hadj
              by_contra hnoton; push Not at hnoton
              let f' : Fin (L + 1 + 1) → V := fun j =>
                if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
              have hf'inj : Function.Injective f' := by
                intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
                split_ifs at hxy with hx0 hy0 hy0'
                · exact Fin.ext (by omega)
                · exact absurd hxy.symm (hnoton _)
                · exact absurd hxy (hnoton _)
                · have := Fin.mk.inj (hfinj hxy); exact Fin.ext (by omega)
              have hf'adj : ∀ j : Fin (L + 1), G.Adj (f' j.castSucc) (f' j.succ) := by
                intro j; have hj := j.isLt; dsimp only [f']
                by_cases hj0 : j.val = 0
                · rw [dif_pos (by simp [hj0]), dif_neg (by simp [Fin.succ])]
                  have : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
                    Fin.ext (by simp [Fin.succ, hj0])
                  rw [this]; exact hadj.symm
                · rw [dif_neg (by simp [hj0]), dif_neg (by simp [Fin.succ])]
                  have h1 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).castSucc :=
                    Fin.ext (by simp)
                  have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).succ :=
                    Fin.ext (by simp [Fin.succ]; omega)
                  rw [h1, h2]; exact hfadj ⟨j.val - 1, by omega⟩
              have hf'0 : f' ⟨0, by omega⟩ ∈ H := by dsimp only [f']; rw [dif_pos rfl]; exact hwH
              have hf'L : f' ⟨L + 1, by omega⟩ ∈ H := by
                dsimp only [f']; rw [dif_neg (by omega)]; simpa using hfLH
              have := hLmax (L + 1) ⟨f', hf'inj, hf'0, hf'L, hf'adj⟩; omega
            have hNL_on : ∀ w ∈ H, G.Adj (f ⟨L, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
              intro w hwH hadj
              by_contra hnoton; push Not at hnoton
              let f' : Fin (L + 1 + 1) → V := fun j =>
                if h : j.val ≤ L then f ⟨j.val, by omega⟩ else w
              have hf'inj : Function.Injective f' := by
                intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
                split_ifs at hxy with hx1 hy1 hy1'
                · exact Fin.ext (Fin.mk.inj (hfinj hxy))
                · exact absurd hxy (hnoton _)
                · exact absurd hxy.symm (hnoton _)
                · exact Fin.ext (by omega)
              have hf'adj : ∀ j : Fin (L + 1), G.Adj (f' j.castSucc) (f' j.succ) := by
                intro j; have hj := j.isLt; dsimp only [f']
                by_cases hjl : j.val < L
                · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
                  have h1 : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = (⟨j.val, hjl⟩ : Fin L).castSucc := rfl
                  have h2 : (⟨j.succ.val, by simp; omega⟩ : Fin (L + 1)) = (⟨j.val, hjl⟩ : Fin L).succ := rfl
                  rw [h1, h2]; exact hfadj ⟨j.val, hjl⟩
                · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
                  have : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
                    Fin.ext (by simp; omega)
                  rw [this]; exact hadj
              have hf'0 : f' ⟨0, by omega⟩ ∈ H := by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0H
              have hf'L : f' ⟨L + 1, by omega⟩ ∈ H := by dsimp only [f']; rw [dif_neg (by omega)]; exact hwH
              have := hLmax (L + 1) ⟨f', hf'inj, hf'0, hf'L, hf'adj⟩; omega
            let A := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
            let B := (Finset.Ico 0 L).filter (fun j => ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
            have hAcard : a + 1 ≤ A.card := by
              have hdeg0 := hHmindeg (f ⟨0, by omega⟩) hf0H
              have hinj : (G.neighborFinset (f ⟨0, by omega⟩) ∩ H).card ≤ A.card := by
                refine Finset.card_le_card_of_injOn
                  (fun w => if h : w ∈ H ∧ G.Adj (f ⟨0, by omega⟩) w then (hN0_on w h.1 h.2).choose.val else 0) ?_ ?_
                · intro w hw
                  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                  have hcond : w ∈ H ∧ G.Adj (f ⟨0, by omega⟩) w := ⟨hw.2, hw.1⟩
                  simp only [dif_pos hcond]
                  set idx := (hN0_on w hw.2 hw.1).choose
                  have hidx_eq : f idx = w := (hN0_on w hw.2 hw.1).choose_spec
                  have hidx_pos : 0 < idx.val := by
                    by_contra h0
                    have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [this] at hidx_eq; rw [← hidx_eq] at hw; exact G.ne_of_adj hw.1 rfl
                  have hidx_lt := idx.isLt
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
                  have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                  rw [this, hidx_eq]; exact hw.1
                · intro w1 hw1 w2 hw2 heq
                  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw1 hw2
                  simp only [dif_pos (show w1 ∈ H ∧ G.Adj (f ⟨0, by omega⟩) w1 from ⟨hw1.2, hw1.1⟩),
                    dif_pos (show w2 ∈ H ∧ G.Adj (f ⟨0, by omega⟩) w2 from ⟨hw2.2, hw2.1⟩)] at heq
                  rw [← (hN0_on w1 hw1.2 hw1.1).choose_spec, ← (hN0_on w2 hw2.2 hw2.1).choose_spec]
                  congr 1; exact Fin.ext heq
              omega
            have hBcard : a + 1 ≤ B.card := by
              have hdegL := hHmindeg (f ⟨L, by omega⟩) hfLH
              have hinj : (G.neighborFinset (f ⟨L, by omega⟩) ∩ H).card ≤ B.card := by
                refine Finset.card_le_card_of_injOn
                  (fun w => if h : w ∈ H ∧ G.Adj (f ⟨L, by omega⟩) w then (hNL_on w h.1 h.2).choose.val else 0) ?_ ?_
                · intro w hw
                  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                  have hcond : w ∈ H ∧ G.Adj (f ⟨L, by omega⟩) w := ⟨hw.2, hw.1⟩
                  simp only [dif_pos hcond]
                  set idx := (hNL_on w hw.2 hw.1).choose
                  have hidx_eq : f idx = w := (hNL_on w hw.2 hw.1).choose_spec
                  have hidx_ltL : idx.val < L := by
                    have hlt := idx.isLt
                    by_contra hge
                    have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [this] at hidx_eq; rw [← hidx_eq] at hw; exact G.ne_of_adj hw.1 rfl
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hidx_ltL⟩, hidx_ltL, ?_⟩
                  have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                  rw [this, hidx_eq]; exact hw.1
                · intro w1 hw1 w2 hw2 heq
                  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw1 hw2
                  simp only [dif_pos (show w1 ∈ H ∧ G.Adj (f ⟨L, by omega⟩) w1 from ⟨hw1.2, hw1.1⟩),
                    dif_pos (show w2 ∈ H ∧ G.Adj (f ⟨L, by omega⟩) w2 from ⟨hw2.2, hw2.1⟩)] at heq
                  rw [← (hNL_on w1 hw1.2 hw1.1).choose_spec, ← (hNL_on w2 hw2.2 hw2.1).choose_spec]
                  congr 1; exact Fin.ext heq
              omega
            obtain ⟨c, hc, hcyc⟩ := dirac_long_cycle_of_path G h2c (by omega) f hfinj hfadj A B
              (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
              (by omega)
            exact hno c (by omega) hcyc
        -- Step 3b: Prove t := H.card <= k - 2!
        set t := H.card
        have ht_lt_k : t < k := by
          by_contra hge
          -- Clique of size >= k contains cycleGraph k!
          have he := H.equivFin
          have : NeZero k := ⟨by omega⟩
          let q : Fin k → V := fun i => (he.symm ⟨i.val, by have := i.isLt; omega⟩).1
          apply hno k le_rfl
          apply cycleGraph_of_fin_adj (by omega) q
          · intro x y hxy
            have h1 : (⟨x.val, by have := x.isLt; omega⟩ : Fin t) = ⟨y.val, by have := y.isLt; omega⟩ :=
              he.symm.injective (Subtype.ext hxy)
            exact Fin.ext (Fin.mk.inj h1)
          · intro i
            apply hHclique _ (he.symm _).2 _ (he.symm _).2
            intro hxy
            have h1 := he.symm.injective (Subtype.ext hxy)
            have hmod := fin_val_add_one (by omega : 2 ≤ k) i
            have hi := i.isLt
            have hval := Fin.mk.inj h1
            by_cases hlt : i.val + 1 < k
            · rw [hmod, if_pos hlt] at hval; omega
            · rw [hmod, if_neg hlt] at hval; omega
        have ht_le_k2 : t ≤ k - 2 := by
          by_contra hgt
          have hteq : t = k - 1 := by omega
          -- Since H.card = k - 1 < k <= n, pick v0 ∉ H!
          have hex_out : ∃ v0 : V, v0 ∉ H := by
            by_contra hall; push Not at hall
            have := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ H from fun v _ => hall v)
            rw [Finset.card_univ] at this; omega
          obtain ⟨v0, hv0⟩ := hex_out
          -- G is connected, so there is an edge u ~ w with u ∉ H and w ∈ H!
          have hconnG : G.Connected := by
            have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
            refine SimpleGraph.Connected.mk (fun x y => ?_)
            have hlt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
              have h1 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
              rw [Finset.card_univ]; omega
            obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            obtain ⟨wk⟩ := (h2c.2 z).preconnected ⟨x, Ne.symm hz.1⟩ ⟨y, Ne.symm hz.2⟩
            exact ⟨wk.map (SimpleGraph.Embedding.induce {u | u ≠ z}).toHom⟩
          obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
          obtain ⟨wk0⟩ := hconnG.preconnected v0 w0
          have hex_edge : ∃ u : V, u ∉ H ∧ ∃ w ∈ H, G.Adj u w := by
            suffices ∀ x y (wk : G.Walk x y), x ∉ H → y ∈ H → ∃ u : V, u ∉ H ∧ ∃ w ∈ H, G.Adj u w from
              this v0 w0 wk0 hv0 hw0
            intro x y wk
            induction wk with
            | nil => intro hx hy; exact absurd hy hx
            | @cons p q r hpq wk' ih =>
              intro hp hr
              by_cases hq : q ∈ H
              · exact ⟨p, hp, q, hq, hpq⟩
              · exact ih hq hr
          obtain ⟨u, hu_out, w, hwH, hadj_uw⟩ := hex_edge
          -- In G - w (connected by 2-connectivity!), find shortest path from u to H \ {w}!
          have hconn_w := h2c.2 w
          have hex_w' : ∃ w' ∈ H, w' ≠ w := by
            have hlt : ({w} : Finset V).card < H.card := by simp; omega
            obtain ⟨w', hw'H, hw'ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            exact ⟨w', hw'H, Finset.notMem_singleton.mp hw'ne⟩
          obtain ⟨w1, hw1H, hw1ne⟩ := hex_w'
          let GoodP : ℕ → Prop := fun len =>
            ∃ (q : Fin (len + 1) → V),
              Function.Injective q ∧ q 0 = u ∧ q (Fin.last len) ∈ H ∧ q (Fin.last len) ≠ w ∧
              (∀ j : Fin len, G.Adj (q j.castSucc) (q j.succ)) ∧
              (∀ j : Fin (len + 1), q j ≠ w)
          have hexP : ∃ len, GoodP len := by
            obtain ⟨wk⟩ := hconn_w.preconnected ⟨u, fun h => hu_out (h ▸ hwH)⟩ ⟨w1, hw1ne⟩
            let p := wk.toPath
            obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath ⟨p.1, p.2, rfl⟩
            exact ⟨p.1.length, fun j => (q j).1, Subtype.val_injective.comp hqinj,
              congrArg Subtype.val hq0, by dsimp only; rw [congrArg Subtype.val hql]; exact hw1H,
              by dsimp only; rw [congrArg Subtype.val hql]; exact hw1ne, hqadj, fun j => (q j).2⟩
          let plen := Nat.find hexP
          obtain ⟨q, hqinj, hq0, hqlH, hqlne, hqadj, hqnow⟩ := Nat.find_spec hexP
          have hpmin : ∀ l < plen, ¬ GoodP l := fun l hl => Nat.find_min hexP hl
          have hplen_pos : 1 ≤ plen := by
            by_contra h0; have hp0 : plen = 0 := by omega
            have : q (Fin.last plen) = u := by
              rw [← hq0]; congr 1; exact Fin.ext (by dsimp [Fin.last]; exact hp0)
            exact hu_out (this ▸ hqlH)
          -- By minimality of plen, no q j (j < plen) lies in H!
          have hq_out : ∀ j : Fin (plen + 1), j.val < plen → q j ∉ H := by
            intro j hjl hjH
            apply hpmin j.val hjl
            refine ⟨fun r => q ⟨r.val, by have := r.isLt; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x y hxy; exact Fin.ext (Fin.mk.inj (hqinj hxy))
            · exact hq0
            · dsimp only
              have : (⟨(Fin.last j.val).val, by omega⟩ : Fin (plen + 1)) = j := Fin.ext (by simp [Fin.last])
              rw [this]; exact hjH
            · dsimp only
              have : (⟨(Fin.last j.val).val, by omega⟩ : Fin (plen + 1)) = j := Fin.ext (by simp [Fin.last])
              rw [this]; exact hqnow j
            · intro r; dsimp only
              have h1 : (⟨r.castSucc.val, by have := r.isLt; omega⟩ : Fin (plen + 1)) =
                  (⟨r.val, by have := r.isLt; omega⟩ : Fin plen).castSucc := rfl
              have h2 : (⟨r.succ.val, by have := r.isLt; omega⟩ : Fin (plen + 1)) =
                  (⟨r.val, by have := r.isLt; omega⟩ : Fin plen).succ := rfl
              rw [h1, h2]; exact hqadj ⟨r.val, by have := r.isLt; omega⟩
            · intro r; exact hqnow _
          -- Prepend w to q -> path p1 of length plen + 1 >= 2 from w to w' := q (last plen) with interior outside H!
          set w' := q (Fin.last plen)
          let p1 : Fin (plen + 1 + 1) → V := fun j =>
            if h : j.val = 0 then w else q ⟨j.val - 1, by have := j.isLt; omega⟩
          have hp1_inj : Function.Injective p1 := by
            intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [p1] at hxy
            split_ifs at hxy with hx0 hy0 hy0'
            · exact Fin.ext (by omega)
            · exact absurd hxy.symm (hqnow _)
            · exact absurd hxy (hqnow _)
            · have := Fin.mk.inj (hqinj hxy); exact Fin.ext (by omega)
          have hp1_adj : ∀ j : Fin (plen + 1), G.Adj (p1 j.castSucc) (p1 j.succ) := by
            intro j; have hj := j.isLt; dsimp only [p1]
            by_cases hj0 : j.val = 0
            · rw [dif_pos (by simp [hj0]), dif_neg (by simp [Fin.succ])]
              have : (⟨j.succ.val - 1, by omega⟩ : Fin (plen + 1)) = 0 := Fin.ext (by simp [Fin.succ, hj0])
              rw [this, hq0]; exact hadj_uw.symm
            · rw [dif_neg (by simp [hj0]), dif_neg (by simp [Fin.succ])]
              have h1 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (plen + 1)) = (⟨j.val - 1, by omega⟩ : Fin plen).castSucc :=
                Fin.ext (by simp)
              have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin (plen + 1)) = (⟨j.val - 1, by omega⟩ : Fin plen).succ :=
                Fin.ext (by simp [Fin.succ]; omega)
              rw [h1, h2]; exact hqadj ⟨j.val - 1, by omega⟩
          -- Build a Hamiltonian path p2 of the clique H from w to w' (length t - 1 = k - 2)!
          let Hmid := (H.erase w).erase w'
          have hHmid_card : Hmid.card = t - 2 := by
            have hw'in : w' ∈ H.erase w := Finset.mem_erase.mpr ⟨hqlne, hqlH⟩
            dsimp only [Hmid]
            rw [Finset.card_erase_of_mem hw'in, Finset.card_erase_of_mem hwH]
            omega
          have heMid := Hmid.equivFin
          let p2 : Fin (t - 1 + 1) → V := fun j =>
            if h0 : j.val = 0 then w
            else if hl : j.val = t - 1 then w'
            else (heMid.symm ⟨j.val - 1, by have := j.isLt; omega⟩).1
          have hp2_mem : ∀ j : Fin (t - 1 + 1), p2 j ∈ H := by
            intro j; dsimp only [p2]
            split_ifs
            · exact hwH
            · exact hqlH
            · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (heMid.symm _).2)
          have hp2_inj : Function.Injective p2 := by
            intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [p2] at hxy
            split_ifs at hxy with hx0 hy0 hyl hy0' hyl' hxl hxl'
            all_goals try exact Fin.ext (by omega)
            all_goals try exact absurd hxy.symm hqlne
            all_goals try exact absurd hxy hqlne
            · have hm := (heMid.symm ⟨y.val - 1, by omega⟩).2; rw [← hxy] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
            · have hm := (heMid.symm ⟨y.val - 1, by omega⟩).2; rw [← hxy] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl)
            · have hm := (heMid.symm ⟨x.val - 1, by omega⟩).2; rw [hxy] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
            · have hm := (heMid.symm ⟨x.val - 1, by omega⟩).2; rw [hxy] at hm; exact absurd hm (fun h => (Finset.mem_erase.mp h).1 rfl)
            · have h1 := Fin.mk.inj (heMid.symm.injective (Subtype.ext hxy)); exact Fin.ext (by omega)
          have hp2_adj : ∀ j : Fin (t - 1), G.Adj (p2 j.castSucc) (p2 j.succ) := by
            intro j
            apply hHclique (p2 j.castSucc) (hp2_mem _) (p2 j.succ) (hp2_mem _)
            intro h; have := Fin.mk.inj (hp2_inj h); simp at this
          -- Close p1 and p2 into a cycle of length (plen + 1) + (t - 1) >= 2 + (k - 2) = k!
          apply hno ((plen + 1) + (t - 1)) (by omega)
          apply cycleGraph_of_two_disjoint_paths (by omega)
            p1 hp1_inj hp1_adj p2 hp2_inj hp2_adj
            (by dsimp only [p1, p2]; rw [dif_pos (by simp), dif_pos (by simp)])
            (by
              dsimp only [p1, p2]
              rw [dif_neg (by simp [Fin.last]), dif_neg (by simp [Fin.last]; omega), dif_pos (by simp [Fin.last])]
              have : (⟨(Fin.last (plen + 1)).val - 1, by simp [Fin.last]⟩ : Fin (plen + 1)) = Fin.last plen :=
                Fin.ext (by simp [Fin.last])
              rw [this])
            ?_ (by omega) (by omega)
          intro x y hx0 hxl hEq
          have hx_out : p1 x ∉ H := by
            dsimp only [p1]; rw [dif_neg (by omega)]
            exact hq_out ⟨x.val - 1, by have := x.isLt; omega⟩ (by dsimp; omega)
          exact hx_out (hEq ▸ hp2_mem y)
        -- Step 4: Second disintegration at b := k - t ∈ [2, a - 1]!
        set b := k - t
        have hb2 : 2 ≤ b := by omega
        have hba : b ≤ a - 1 := by omega
        have hHdeg_b : ∀ v ∈ H, b + 1 ≤ (G.neighborFinset v ∩ H).card := by
          intro v hvH
          have hsub : H.erase v ⊆ G.neighborFinset v ∩ H := by
            intro w hw
            rw [Finset.mem_erase] at hw
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
              (hHclique v hvH w hw.2 hw.1.symm), hw.2⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hvH] at this
          omega
        obtain ⟨Hb, _, _, hHbcore, _, hHbedges, hHbK⟩ :=
          disintegrate_to_core G b 0 n Finset.univ (Nat.zero_le _) (by rw [Finset.card_univ]; omega)
        rw [card_edgeFinset_induce_univ, Finset.card_univ] at hHbedges
        change G.edgeFinset.card ≤ (G.induce (Hb : Set V)).edgeFinset.card + b * (n - Hb.card) at hHbedges
        have hHsubHb : H ⊆ Hb := hHbK H (Finset.subset_univ H) hHdeg_b
        have hHbmindeg : ∀ v ∈ Hb, b + 1 ≤ (G.neighborFinset v ∩ Hb).card := by
          rcases hHbcore with h0 | hmd
          · exfalso
            have := Finset.card_le_card hHsubHb
            omega
          · exact hmd
        -- Prove Hb = H!
        have hHb_eq_H : Hb = H := by
          by_contra hne
          have hex_diff : ∃ x ∈ Hb, x ∉ H := by
            by_contra hall; push Not at hall
            exact hne (Finset.Subset.antisymm hall hHsubHb)
          obtain ⟨x0, hx0Hb, hx0nH⟩ := hex_diff
          -- Since x0 ∉ H, hHout says |N(x0) ∩ H| <= a < t = H.card, so ∃ y0 ∈ H with ¬ G.Adj x0 y0!
          have hx0degH : (G.neighborFinset x0 ∩ H).card ≤ a := hHout x0 (Finset.mem_univ x0) hx0nH
          have hex_nonadj : ∃ y0 ∈ H, ¬ G.Adj x0 y0 := by
            by_contra hall; push Not at hall
            have hsub : H ⊆ G.neighborFinset x0 ∩ H := fun y hy =>
              Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hall y hy), hy⟩
            have := Finset.card_le_card hsub; omega
          obtain ⟨y0, hy0H, hnxy0⟩ := hex_nonadj
          have hxy0_ne : x0 ≠ y0 := fun h => hx0nH (h ▸ hy0H)
          -- Take a LONGEST path in G with f 0 ∈ Hb \ H and f L ∈ H!
          let HasBPath : ℕ → Prop := fun L =>
            ∃ f : Fin (L + 1) → V, Function.Injective f ∧
              f ⟨0, by omega⟩ ∈ Hb ∧ f ⟨0, by omega⟩ ∉ H ∧ f ⟨L, by omega⟩ ∈ H ∧
              ∀ i : Fin L, G.Adj (f i.castSucc) (f i.succ)
          have hle_n : ∀ L, HasBPath L → L < n := by
            intro L ⟨f, hfinj, _, _, _, _⟩
            have := Fintype.card_le_of_injective f hfinj
            simp only [Fintype.card_fin] at this; omega
          obtain ⟨L0, hL0_ge, f0, hf0inj, hf0_0, hf0_l, hf0adj⟩ := hpair_path x0 y0 hxy0_ne hnxy0
          have hex0 : HasBPath L0 := ⟨f0, hf0inj, by simpa [hf0_0] using hx0Hb,
            by simpa [hf0_0] using hx0nH, by change f0 (Fin.last L0) ∈ H; rw [hf0_l]; exact hy0H, hf0adj⟩
          let SP := (Finset.range n).filter HasBPath
          have hSPne : SP.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩⟩
          set L := SP.max' hSPne
          have hLge : k - 1 ≤ L := by
            have := Finset.le_max' SP L0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L0 hex0), hex0⟩)
            omega
          have hLmem : HasBPath L := (Finset.mem_filter.mp (Finset.max'_mem SP hSPne)).2
          have hLmax : ∀ L', HasBPath L' → L' ≤ L := fun L' hL' =>
            Finset.le_max' SP L' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle_n L' hL'), hL'⟩)
          obtain ⟨f, hfinj, hf0Hb, hf0nH, hfLH, hfadj⟩ := hLmem
          by_cases h0L : G.Adj (f ⟨0, by omega⟩) (f ⟨L, by omega⟩)
          · exact hno (L + 1) (by omega) (by
              have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := L) (by omega) le_rfl h0L
              simpa using hcyc)
          · -- Every Hb-neighbor of f 0 must lie on f (if outside f and in H, closes cycle of length L + 2 >= k + 1!)
            have hN0_on : ∀ w ∈ Hb, G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
              intro w hwHb hadj
              by_contra hnoton; push Not at hnoton
              by_cases hwH : w ∈ H
              · -- w ∈ H and w ∉ Im(f) -> w != f L -> w ~ f L -> cycle (w, f 0, ..., f L) of length L + 2 >= k + 1!
                have hwneL : w ≠ f ⟨L, by omega⟩ := fun h => hnoton ⟨L, by omega⟩ h.symm
                have hwL : G.Adj (f ⟨L, by omega⟩) w := hHclique _ hfLH w hwH hwneL.symm
                have : NeZero (L + 2) := ⟨by omega⟩
                let q : Fin (L + 2) → V := fun j =>
                  if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
                apply hno (L + 2) (by omega)
                apply cycleGraph_of_fin_adj (by omega) q
                · intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [q] at hxy
                  split_ifs at hxy with hx0 hy0 hy0'
                  · exact Fin.ext (by omega)
                  · exact absurd hxy.symm (hnoton _)
                  · exact absurd hxy (hnoton _)
                  · have := Fin.mk.inj (hfinj hxy); exact Fin.ext (by omega)
                · intro j; have hj := j.isLt
                  have hmod := fin_val_add_one (by omega : 2 ≤ L + 2) j
                  dsimp only [q]
                  by_cases hj0 : j.val = 0
                  · have hj1 : (j + 1).val = 1 := by rw [hmod, if_pos (by omega), hj0]
                    rw [dif_pos hj0, dif_neg (by omega)]
                    have : (⟨(j + 1).val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [this]; exact hadj.symm
                  · by_cases hjl : j.val + 1 < L + 2
                    · have hj1 : (j + 1).val = j.val + 1 := by rw [hmod, if_pos hjl]
                      rw [dif_neg hj0, dif_neg (by omega)]
                      have h1 : (⟨j.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).castSucc := rfl
                      have h2 : (⟨(j + 1).val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).succ :=
                        Fin.ext (by simp [Fin.succ, hj1]; omega)
                      rw [h1, h2]; exact hfadj ⟨j.val - 1, by omega⟩
                    · have hj1 : (j + 1).val = 0 := by rw [hmod, if_neg hjl]
                      rw [dif_neg hj0, dif_pos hj1]
                      have : (⟨j.val - 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
                        Fin.ext (by dsimp; omega)
                      rw [this]; exact hwL
              · -- w ∈ Hb \ H and w ∉ Im(f): prepend w to f -> HasBPath (L + 1)!
                let f' : Fin (L + 1 + 1) → V := fun j =>
                  if h : j.val = 0 then w else f ⟨j.val - 1, by have := j.isLt; omega⟩
                have hf'inj : Function.Injective f' := by
                  intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
                  split_ifs at hxy with hx0 hy0 hy0'
                  · exact Fin.ext (by omega)
                  · exact absurd hxy.symm (hnoton _)
                  · exact absurd hxy (hnoton _)
                  · have := Fin.mk.inj (hfinj hxy); exact Fin.ext (by omega)
                have hf'adj : ∀ j : Fin (L + 1), G.Adj (f' j.castSucc) (f' j.succ) := by
                  intro j; have hj := j.isLt; dsimp only [f']
                  by_cases hj0 : j.val = 0
                  · rw [dif_pos (by simp [hj0]), dif_neg (by simp [Fin.succ])]
                    have : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
                      Fin.ext (by simp [Fin.succ, hj0])
                    rw [this]; exact hadj.symm
                  · rw [dif_neg (by simp [hj0]), dif_neg (by simp [Fin.succ])]
                    have h1 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).castSucc :=
                      Fin.ext (by simp)
                    have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin (L + 1)) = (⟨j.val - 1, by omega⟩ : Fin L).succ :=
                      Fin.ext (by simp [Fin.succ]; omega)
                    rw [h1, h2]; exact hfadj ⟨j.val - 1, by omega⟩
                have hf'0Hb : f' ⟨0, by omega⟩ ∈ Hb := by dsimp only [f']; rw [dif_pos rfl]; exact hwHb
                have hf'0nH : f' ⟨0, by omega⟩ ∉ H := by dsimp only [f']; rw [dif_pos rfl]; exact hwH
                have hf'LH : f' ⟨L + 1, by omega⟩ ∈ H := by
                  dsimp only [f']; rw [dif_neg (by omega)]; simpa using hfLH
                have := hLmax (L + 1) ⟨f', hf'inj, hf'0Hb, hf'0nH, hf'LH, hf'adj⟩; omega
            -- Every H-neighbor of f L must lie on f!
            have hNL_on : ∀ w ∈ H, G.Adj (f ⟨L, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
              intro w hwH hadj
              by_contra hnoton; push Not at hnoton
              let f' : Fin (L + 1 + 1) → V := fun j =>
                if h : j.val ≤ L then f ⟨j.val, by omega⟩ else w
              have hf'inj : Function.Injective f' := by
                intro x y hxy; have hx := x.isLt; have hy := y.isLt; dsimp only [f'] at hxy
                split_ifs at hxy with hx1 hy1 hy1'
                · exact Fin.ext (Fin.mk.inj (hfinj hxy))
                · exact absurd hxy (hnoton _)
                · exact absurd hxy.symm (hnoton _)
                · exact Fin.ext (by omega)
              have hf'adj : ∀ j : Fin (L + 1), G.Adj (f' j.castSucc) (f' j.succ) := by
                intro j; have hj := j.isLt; dsimp only [f']
                by_cases hjl : j.val < L
                · rw [dif_pos (by simp; omega), dif_pos (by simp [Fin.succ]; omega)]
                  have h1 : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = (⟨j.val, hjl⟩ : Fin L).castSucc := rfl
                  have h2 : (⟨j.succ.val, by simp; omega⟩ : Fin (L + 1)) = (⟨j.val, hjl⟩ : Fin L).succ := rfl
                  rw [h1, h2]; exact hfadj ⟨j.val, hjl⟩
                · rw [dif_pos (by simp; omega), dif_neg (by simp [Fin.succ]; omega)]
                  have : (⟨j.castSucc.val, by simp; omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ :=
                    Fin.ext (by simp; omega)
                  rw [this]; exact hadj
              have hf'0Hb : f' ⟨0, by omega⟩ ∈ Hb := by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0Hb
              have hf'0nH : f' ⟨0, by omega⟩ ∉ H := by dsimp only [f']; rw [dif_pos (by omega)]; exact hf0nH
              have hf'LH : f' ⟨L + 1, by omega⟩ ∈ H := by dsimp only [f']; rw [dif_neg (by omega)]; exact hwH
              have := hLmax (L + 1) ⟨f', hf'inj, hf'0Hb, hf'0nH, hf'LH, hf'adj⟩; omega
            let A := (Finset.Icc 1 L).filter (fun i => ∃ hi : i ≤ L, G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
            let B := (Finset.Ico 0 L).filter (fun j => ∃ hj : j < L, G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩))
            have hAcard : b + 1 ≤ A.card := by
              have hdeg0 := hHbmindeg (f ⟨0, by omega⟩) hf0Hb
              have hinj : (G.neighborFinset (f ⟨0, by omega⟩) ∩ Hb).card ≤ A.card := by
                refine Finset.card_le_card_of_injOn
                  (fun w => if h : w ∈ Hb ∧ G.Adj (f ⟨0, by omega⟩) w then (hN0_on w h.1 h.2).choose.val else 0) ?_ ?_
                · intro w hw
                  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                  have hcond : w ∈ Hb ∧ G.Adj (f ⟨0, by omega⟩) w := ⟨hw.2, hw.1⟩
                  simp only [dif_pos hcond]
                  set idx := (hN0_on w hw.2 hw.1).choose
                  have hidx_eq : f idx = w := (hN0_on w hw.2 hw.1).choose_spec
                  have hidx_pos : 0 < idx.val := by
                    by_contra h0
                    have : idx = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [this] at hidx_eq; rw [← hidx_eq] at hw; exact G.ne_of_adj hw.1 rfl
                  have hidx_lt := idx.isLt
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
                  have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                  rw [this, hidx_eq]; exact hw.1
                · intro w1 hw1 w2 hw2 heq
                  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw1 hw2
                  simp only [dif_pos (show w1 ∈ Hb ∧ G.Adj (f ⟨0, by omega⟩) w1 from ⟨hw1.2, hw1.1⟩),
                    dif_pos (show w2 ∈ Hb ∧ G.Adj (f ⟨0, by omega⟩) w2 from ⟨hw2.2, hw2.1⟩)] at heq
                  rw [← (hN0_on w1 hw1.2 hw1.1).choose_spec, ← (hN0_on w2 hw2.2 hw2.1).choose_spec]
                  congr 1; exact Fin.ext heq
              omega
            have hBcard : t - 1 ≤ B.card := by
              have hdegL : t - 1 ≤ (G.neighborFinset (f ⟨L, by omega⟩) ∩ H).card := by
                have hsub : H.erase (f ⟨L, by omega⟩) ⊆ G.neighborFinset (f ⟨L, by omega⟩) ∩ H := by
                  intro w hw; rw [Finset.mem_erase] at hw
                  exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
                    (hHclique _ hfLH w hw.2 hw.1.symm), hw.2⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hfLH] at this; exact this
              have hinj : (G.neighborFinset (f ⟨L, by omega⟩) ∩ H).card ≤ B.card := by
                refine Finset.card_le_card_of_injOn
                  (fun w => if h : w ∈ H ∧ G.Adj (f ⟨L, by omega⟩) w then (hNL_on w h.1 h.2).choose.val else 0) ?_ ?_
                · intro w hw
                  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                  have hcond : w ∈ H ∧ G.Adj (f ⟨L, by omega⟩) w := ⟨hw.2, hw.1⟩
                  simp only [dif_pos hcond]
                  set idx := (hNL_on w hw.2 hw.1).choose
                  have hidx_eq : f idx = w := (hNL_on w hw.2 hw.1).choose_spec
                  have hidx_ltL : idx.val < L := by
                    have hlt := idx.isLt
                    by_contra hge
                    have : idx = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [this] at hidx_eq; rw [← hidx_eq] at hw; exact G.ne_of_adj hw.1 rfl
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hidx_ltL⟩, hidx_ltL, ?_⟩
                  have : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx := Fin.ext rfl
                  rw [this, hidx_eq]; exact hw.1
                · intro w1 hw1 w2 hw2 heq
                  rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw1 hw2
                  simp only [dif_pos (show w1 ∈ H ∧ G.Adj (f ⟨L, by omega⟩) w1 from ⟨hw1.2, hw1.1⟩),
                    dif_pos (show w2 ∈ H ∧ G.Adj (f ⟨L, by omega⟩) w2 from ⟨hw2.2, hw2.1⟩)] at heq
                  rw [← (hNL_on w1 hw1.2 hw1.1).choose_spec, ← (hNL_on w2 hw2.2 hw2.1).choose_spec]
                  congr 1; exact Fin.ext heq
              omega
            obtain ⟨c, hc, hcyc⟩ := dirac_long_cycle_of_path G h2c (by omega) f hfinj hfadj A B
              (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
              (by omega)
            exact hno c (by omega) hcyc
        -- Step 5: Finish via Hb = H + convexity of kopFn n k b!
        rw [hHb_eq_H] at hHbedges
        have hle_H := card_edgeFinset_induce_le G H
        have hHt : H.card = t := rfl
        rw [hHt] at hle_H hHbedges
        have hkop_b : G.edgeFinset.card ≤ kopFn n k b := by
          dsimp only [kopFn]
          have hkb : k - b = t := by omega
          rw [hkb]; omega
        exact le_trans hkop_b (kopFn_le_endpoints hk5 hkn hb2 (by omega))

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
# Odd-Ear Parity Miracle for 2-Connected Non-Bipartite `C_{>=9}`-Odd-Free Graphs
-/

namespace N9OddEar

open SimpleGraph Finset GraphLib N9CyclicLeaf
open Classical

/-! ### Section 1: Non-Bipartite Implies Odd Cycle -/

private lemma isBipartite_of_no_odd_closed_walk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hno : ∀ (v : V) (w : G.Walk v v), ¬ Odd w.length) :
    G.IsBipartite := by
  have hrep_ex : ∀ c : G.ConnectedComponent, ∃ r : V, G.connectedComponentMk r = c :=
    fun c => SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c
  let rep : G.ConnectedComponent → V := fun c => Classical.choose (hrep_ex c)
  have hrep_eq : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c => Classical.choose_spec (hrep_ex c)
  let col : V → Fin 2 := fun v =>
    have hreach : G.Reachable (rep (G.connectedComponentMk v)) v :=
      SimpleGraph.ConnectedComponent.exact (hrep_eq _)
    ⟨(Classical.choice hreach).length % 2, Nat.mod_lt _ (by omega)⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv heq
  have hcc : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)
  let r : V := rep (G.connectedComponentMk u)
  have hru : G.Reachable r u := SimpleGraph.ConnectedComponent.exact (hrep_eq _)
  have hrv : G.Reachable r v := SimpleGraph.ConnectedComponent.exact (by dsimp only [r]; rw [hrep_eq, hcc])
  let wu := Classical.choice hru
  let wv := Classical.choice hrv
  have hmod : wu.length % 2 = wv.length % 2 := by
    have h1 : (col u).val = wu.length % 2 := rfl
    have h2 : (col v).val = wv.length % 2 := by
      dsimp only [col]
      have : ∀ (c1 c2 : G.ConnectedComponent) (h : c1 = c2)
          (hr1 : G.Reachable (rep c1) v) (hr2 : G.Reachable (rep c2) v),
          (Classical.choice hr1).length % 2 = (Classical.choice hr2).length % 2 := by
        intro c1 c2 h hr1 hr2; subst h; rfl
      exact this (G.connectedComponentMk v) (G.connectedComponentMk u) hcc.symm _ hrv
    rw [← h1, ← h2, heq]
  let wclosed : G.Walk r r := wu.append (SimpleGraph.Walk.cons huv wv.reverse)
  have hodd : Odd wclosed.length := by
    have hlen : wclosed.length = wu.length + (1 + wv.length) := by
      simp [wclosed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
    exact ⟨(wu.length + wv.length) / 2, by omega⟩
  exact hno r wclosed hodd

theorem exists_odd_cycle_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) :
    ∃ L : ℕ, 3 ≤ L ∧ Odd L ∧ cycleGraph L ⊑ G := by
  have hex : ∃ n : ℕ, Odd n ∧ ∃ (v : V) (w : G.Walk v v), w.length = n := by
    by_contra hnone; push Not at hnone
    exact hnb (isBipartite_of_no_odd_closed_walk G (fun v w hodd => hnone w.length hodd v w rfl))
  let L := Nat.find hex
  have hspec := Nat.find_spec hex
  have hmin : ∀ n < L, ¬ (Odd n ∧ ∃ (v : V) (w : G.Walk v v), w.length = n) :=
    fun n hn => Nat.find_min hex hn
  obtain ⟨hOdd, v, w, hlen⟩ := hspec
  have hL3 : 3 ≤ L := by
    have hlen' : w.length = L := hlen
    rcases hOdd with ⟨k, hk⟩
    by_cases h1 : L = 1
    · cases w with
      | nil => simp [h1] at hlen'
      | cons hadj w' =>
        cases w' with
        | nil => exact False.elim (G.ne_of_adj hadj rfl)
        | cons _ _ => simp at hlen'; omega
    · omega
  let xs : Fin L → V := fun i => w.getVert i.val
  have hxs_adj : ∀ t : Fin L, G.Adj (xs t) (xs ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases hlast : t.val + 1 = L
    · have hmod : (⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hlast, Nat.mod_self])
      rw [hmod]
      have hlen' : w.length = L := hlen
      have h1 : w.getVert L = w.getVert 0 := by
        rw [← hlen', SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      have hadj := w.adj_getVert_succ (by omega : t.val < w.length)
      dsimp only [xs]; rw [hlast, h1] at hadj; exact hadj
    · have hmod : (⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmod]; exact w.adj_getVert_succ (by omega : t.val < w.length)
  have hxs_inj : Function.Injective xs := by
    suffices hcore : ∀ (i j : Fin L), i.val < j.val → xs i = xs j → False by
      intro i j hEq; by_contra hne
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact hcore i j hlt hEq
      · exact hcore j i hgt hEq.symm
    intro i j hlt hEq
    have hwalk_arc : ∀ (a d : ℕ), 1 ≤ d → d < L →
        xs ⟨a % L, Nat.mod_lt _ (by omega)⟩ = xs ⟨(a + d) % L, Nat.mod_lt _ (by omega)⟩ →
        ∃ w' : G.Walk (xs ⟨a % L, Nat.mod_lt _ (by omega)⟩) (xs ⟨a % L, Nat.mod_lt _ (by omega)⟩), w'.length = d := by
      intro a d hd1 hdL hsame
      suffices hpath : ∀ k : ℕ, ∃ p : G.Walk (xs ⟨a % L, Nat.mod_lt _ (by omega)⟩)
          (xs ⟨(a + k) % L, Nat.mod_lt _ (by omega)⟩), p.length = k by
        obtain ⟨p, hp⟩ := hpath d
        have hlen_cast : ∀ {u v : V} (heq : u = v) (q : G.Walk u v),
            ∃ w' : G.Walk u u, w'.length = q.length := by
          intro u v heq q; subst heq; exact ⟨q, rfl⟩
        obtain ⟨w', hw'⟩ := hlen_cast hsame p
        exact ⟨w', hw'.trans hp⟩
      intro k
      induction k with
      | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ k ih =>
        obtain ⟨p, hp⟩ := ih
        have hstep := hxs_adj ⟨(a + k) % L, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((a + k) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(a + (k + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; exact mod_add_step_eq a k L
        rw [heq] at hstep
        exact ⟨p.append (SimpleGraph.Walk.cons hstep SimpleGraph.Walk.nil), by simp [hp]⟩
    have hsame1 : xs ⟨i.val % L, Nat.mod_lt _ (by omega)⟩ = xs ⟨(i.val + (j.val - i.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
      have e1 : (⟨i.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have e2 : (⟨(i.val + (j.val - i.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
        apply Fin.ext; dsimp; rw [(by omega : i.val + (j.val - i.val) = j.val), Nat.mod_eq_of_lt j.isLt]
      rw [e1, e2]; exact hEq
    have hsame2 : xs ⟨j.val % L, Nat.mod_lt _ (by omega)⟩ = xs ⟨(j.val + (L - (j.val - i.val))) % L, Nat.mod_lt _ (by omega)⟩ := by
      have e1 : (⟨j.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      have e2 : (⟨(j.val + (L - (j.val - i.val))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; dsimp; rw [(by omega : j.val + (L - (j.val - i.val)) = i.val + L), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [e1, e2]; exact hEq.symm
    rcases Nat.even_or_odd (j.val - i.val) with ⟨m, hm⟩ | hodd1
    · have hodd2 : Odd (L - (j.val - i.val)) := by rcases hOdd with ⟨k, hk⟩; exact ⟨k - m, by omega⟩
      obtain ⟨w2, hw2⟩ := hwalk_arc j.val (L - (j.val - i.val)) (by omega) (by omega) hsame2
      exact hmin (L - (j.val - i.val)) (by omega) ⟨hodd2, _, w2, hw2⟩
    · obtain ⟨w1, hw1⟩ := hwalk_arc i.val (j.val - i.val) (by omega) (by omega) hsame1
      exact hmin (j.val - i.val) (by omega) ⟨hodd1, _, w1, hw1⟩
  exact ⟨L, hL3, hOdd, copy_cycleGraph_of_fn hL3 xs hxs_inj hxs_adj⟩

/-! ### Section 2: Menger `k = 2` via `Option (Option V)` + `Kopylov.vine_two_paths` -/

private lemma connected_of_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2c : IsTwoConnected G) : G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := h2c.1; omega)
  refine ⟨fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · have h3 : 3 ≤ (Finset.univ : Finset V).card := by simpa using h2c.1
    have hrem : 0 < ((Finset.univ : Finset V) \ {x, y}).card := by
      rw [Finset.card_sdiff, Finset.inter_univ]
      have : ({x, y} : Finset V).card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem
    have hwx : w ≠ x := fun h => (Finset.mem_sdiff.mp hw).2 (by simp [h])
    have hwy : w ≠ y := fun h => (Finset.mem_sdiff.mp hw).2 (by simp [h])
    obtain ⟨p⟩ := (h2c.2 w).preconnected ⟨x, hwx.symm⟩ ⟨y, hwy.symm⟩
    exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩

private def augGraph {V : Type*} (G : SimpleGraph V) (A B : Finset V) : SimpleGraph (Option (Option V)) where
  Adj x y := match x, y with
    | none, some (some v) => v ∈ A
    | some (some v), none => v ∈ A
    | some none, some (some v) => v ∈ B
    | some (some v), some none => v ∈ B
    | some (some u), some (some v) => G.Adj u v
    | _, _ => False
  symm := ⟨fun x y h => by
    rcases x with _ | (_ | u) <;> rcases y with _ | (_ | v) <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x => by
    rcases x with _ | (_ | u)
    · exact id
    · exact id
    · exact G.loopless.irrefl u⟩

private lemma augGraph_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    (A B : Finset V) (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) :
    IsTwoConnected (augGraph G A B) := by
  have hGconn : G.Connected := connected_of_isTwoConnected h2c
  refine ⟨?_, ?_⟩
  · have h1 : Fintype.card (Option (Option V)) = Fintype.card V + 2 := by simp [Fintype.card_option]
    have := h2c.1; omega
  · intro z
    let G' := (augGraph G A B).induce {x | x ≠ z}
    have hreach_VV : ∀ (u v : V) (hu : (some (some u) : Option (Option V)) ≠ z)
        (hv : (some (some v) : Option (Option V)) ≠ z),
        G'.Reachable ⟨some (some u), hu⟩ ⟨some (some v), hv⟩ := by
      intro u v hu hv
      rcases z with _ | (_ | w0)
      · obtain ⟨p⟩ := hGconn.preconnected u v
        let emb : G →g G' := ⟨fun x => ⟨some (some x), Option.some_ne_none _⟩, fun hadj => hadj⟩
        exact ⟨p.map emb⟩
      · obtain ⟨p⟩ := hGconn.preconnected u v
        let emb : G →g G' := ⟨fun x => ⟨some (some x), fun h => Option.some_ne_none _ (Option.some.inj h)⟩, fun hadj => hadj⟩
        exact ⟨p.map emb⟩
      · have huw : u ≠ w0 := fun h => hu (congrArg (fun t => some (some t)) h)
        have hvw : v ≠ w0 := fun h => hv (congrArg (fun t => some (some t)) h)
        obtain ⟨p⟩ := (h2c.2 w0).preconnected ⟨u, huw⟩ ⟨v, hvw⟩
        let emb : G.induce {x | x ≠ w0} →g G' :=
          ⟨fun x => ⟨some (some x.1), fun h => x.2 (Option.some.inj (Option.some.inj h))⟩, fun hadj => hadj⟩
        exact ⟨p.map emb⟩
    have hpickA : ∃ a ∈ A, (some (some a) : Option (Option V)) ≠ z := by
      rcases z with _ | (_ | w0)
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact ⟨a, ha, Option.some_ne_none _⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact ⟨a, ha, fun h => Option.some_ne_none _ (Option.some.inj h)⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (A.erase w0).card by
          have := Finset.pred_card_le_card_erase (s := A) (a := w0); omega)
        exact ⟨a, (Finset.mem_erase.mp ha).2, fun h => (Finset.mem_erase.mp ha).1 (Option.some.inj (Option.some.inj h))⟩
    have hpickB : ∃ b ∈ B, (some (some b) : Option (Option V)) ≠ z := by
      rcases z with _ | (_ | w0)
      · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact ⟨b, hb, Option.some_ne_none _⟩
      · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact ⟨b, hb, fun h => Option.some_ne_none _ (Option.some.inj h)⟩
      · obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (B.erase w0).card by
          have := Finset.pred_card_le_card_erase (s := B) (a := w0); omega)
        exact ⟨b, (Finset.mem_erase.mp hb).2, fun h => (Finset.mem_erase.mp hb).1 (Option.some.inj (Option.some.inj h))⟩
    obtain ⟨a0, ha0A, ha0ne⟩ := hpickA
    obtain ⟨b0, hb0B, hb0ne⟩ := hpickB
    have hto_a0 : ∀ x : ↑({x : Option (Option V) | x ≠ z}), G'.Reachable x ⟨some (some a0), ha0ne⟩ := by
      rintro ⟨x, hx⟩
      rcases x with _ | (_ | u)
      · exact SimpleGraph.Adj.reachable (show G'.Adj ⟨none, hx⟩ ⟨some (some a0), ha0ne⟩ from ha0A)
      · exact (SimpleGraph.Adj.reachable (show G'.Adj ⟨some none, hx⟩ ⟨some (some b0), hb0ne⟩ from hb0B)).trans
          (hreach_VV b0 a0 hb0ne ha0ne)
      · exact hreach_VV u a0 hx ha0ne
    have : Nonempty ↑({x : Option (Option V) | x ≠ z}) := ⟨⟨some (some a0), ha0ne⟩⟩
    exact ⟨fun x y => (hto_a0 x).trans (hto_a0 y).symm⟩

/-- Trim any simple path from `A` to `B` (`Disjoint A B`) to a subpath internally disjoint from `A ∪ B`. -/
private lemma trim_path_AB {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) {l : ℕ} (q : Fin (l + 1) → V) (hqinj : Function.Injective q)
    (hqadj : ∀ t : Fin l, G.Adj (q t.castSucc) (q t.succ))
    (h0 : q 0 ∈ A) (hl : q (Fin.last l) ∈ B) :
    ∃ (l' : ℕ) (q' : Fin (l' + 1) → V),
      1 ≤ l' ∧ Function.Injective q' ∧
      (∀ t : Fin l', G.Adj (q' t.castSucc) (q' t.succ)) ∧
      q' 0 ∈ A ∧ q' (Fin.last l') ∈ B ∧
      (∀ t : Fin (l' + 1), 0 < t.val → t.val < l' → q' t ∉ A ∧ q' t ∉ B) ∧
      (∀ t : Fin (l' + 1), ∃ s : Fin (l + 1), q' t = q s) := by
  -- Pick first index j with q j ∈ B, then last index i < j with q i ∈ A!
  let BS : Finset (Fin (l + 1)) := Finset.univ.filter (fun s => q s ∈ B)
  have hBne : BS.Nonempty := ⟨Fin.last l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  let j := BS.min' hBne
  have hjB : q j ∈ B := (Finset.mem_filter.mp (Finset.min'_mem BS hBne)).2
  have hj_min : ∀ s : Fin (l + 1), s.val < j.val → q s ∉ B := by
    intro s hs hB
    have := Finset.min'_le BS s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
    change j.val ≤ s.val at this; omega
  have hj_pos : 0 < j.val := by
    by_contra h0j
    have : j = 0 := Fin.ext (by dsimp; omega)
    rw [this] at hjB
    exact Finset.disjoint_left.mp hdisj h0 hjB
  let AS : Finset (Fin (l + 1)) := Finset.univ.filter (fun s => s.val < j.val ∧ q s ∈ A)
  have hAne : AS.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos, h0⟩⟩
  let i := AS.max' hAne
  have hi_spec := (Finset.mem_filter.mp (Finset.max'_mem AS hAne)).2
  have hiA : q i ∈ A := hi_spec.2
  have hij : i.val < j.val := hi_spec.1
  have hi_max : ∀ s : Fin (l + 1), i.val < s.val → s.val < j.val → q s ∉ A := by
    intro s hs1 hs2 hA
    have := Finset.le_max' AS s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, hA⟩)
    change s.val ≤ i.val at this; omega
  refine ⟨j.val - i.val, subPath q i.val j.val (by omega) (by omega), by omega,
    subPath_injective hqinj i.val j.val (by omega) (by omega),
    subPath_adj hqadj i.val j.val (by omega) (by omega), ?_, ?_, ?_, ?_⟩
  · rw [subPath_zero]; exact hiA
  · rw [subPath_last]; exact hjB
  · intro t ht1 ht2
    dsimp only [subPath]
    exact ⟨hi_max ⟨i.val + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega),
           hj_min ⟨i.val + t.val, by omega⟩ (by dsimp; omega)⟩
  · intro t; exact ⟨⟨i.val + t.val, by omega⟩, rfl⟩

/-- Menger `k = 2`: in a 2-connected graph, any two disjoint sets `A, B` of size `>= 2`
are connected by two completely vertex-disjoint simple `A`-`B` paths internally disjoint from `A ∪ B`. -/
theorem exists_two_disjoint_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    (A B : Finset V) (hdisj : Disjoint A B) (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) :
    ∃ (l1 l2 : ℕ) (p1 : Fin (l1 + 1) → V) (p2 : Fin (l2 + 1) → V),
      1 ≤ l1 ∧ 1 ≤ l2 ∧ Function.Injective p1 ∧ Function.Injective p2 ∧
      (∀ t : Fin l1, G.Adj (p1 t.castSucc) (p1 t.succ)) ∧
      (∀ t : Fin l2, G.Adj (p2 t.castSucc) (p2 t.succ)) ∧
      p1 0 ∈ A ∧ p1 (Fin.last l1) ∈ B ∧ p2 0 ∈ A ∧ p2 (Fin.last l2) ∈ B ∧
      (∀ t : Fin (l1 + 1), 0 < t.val → t.val < l1 → p1 t ∉ A ∧ p1 t ∉ B) ∧
      (∀ t : Fin (l2 + 1), 0 < t.val → t.val < l2 → p2 t ∉ A ∧ p2 t ∉ B) ∧
      (∀ t1 t2, p1 t1 ≠ p2 t2) := by
  have hGconn : G.Connected := connected_of_isTwoConnected h2c
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨w0⟩ := hGconn.preconnected a0 b0
  let p0 := w0.toPath
  obtain ⟨q0, hq0inj, hq0_0, hq0_l, hq0adj⟩ := exists_fin_of_hasPath ⟨p0.1, p0.2, rfl⟩
  obtain ⟨k, p, hk1, hpinj, hpadj, hpA, hpB, hpint, _⟩ :=
    trim_path_AB hdisj q0 hq0inj hq0adj (hq0_0.symm ▸ ha0) (hq0_l.symm ▸ hb0)
  -- Lift `p` to an s-t path `f` of length `L = k + 2` in `augGraph G A B`:
  let G' := augGraph G A B
  have h2c' : IsTwoConnected G' := augGraph_isTwoConnected G h2c A B hA2 hB2
  let L := k + 2
  let f : Fin (L + 1) → Option (Option V) := fun t =>
    if h0 : t.val = 0 then none
    else if hL : t.val = L then some none
    else some (some (p ⟨t.val - 1, by omega⟩))
  have hfinj : Function.Injective f := by
    intro a b hEq
    dsimp only [f] at hEq
    split_ifs at hEq with ha0 haL hb0 hbL hb0' hbL' hb0'' hbL''
    all_goals first | exact Fin.ext (by omega) | (simp at hEq; done) | (simp at hEq; have := congrArg Fin.val (hpinj hEq); dsimp at this; exact Fin.ext (by omega))
  have hfadj : ∀ t : Fin L, G'.Adj (f t.castSucc) (f t.succ) := by
    intro t
    dsimp only [f, G']
    by_cases h0 : t.val = 0
    · simp only [Fin.val_castSucc, h0, ↓reduceDIte, Fin.val_succ, show ¬ (0 + 1 = 0) by omega,
                 show ¬ (0 + 1 = L) by omega]
      exact hpA
    · by_cases hlast : t.val = k + 1
      · simp only [Fin.val_castSucc, h0, ↓reduceDIte, show ¬ (t.val = L) by omega,
                   Fin.val_succ, show t.val + 1 = L by omega, show ¬ (L = 0) by omega]
        have heq : (⟨t.val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [hlast])
        change p ⟨t.val - 1, by omega⟩ ∈ B
        rw [heq]; exact hpB
      · simp only [Fin.val_castSucc, h0, ↓reduceDIte, show ¬ (t.val = L) by omega,
                   Fin.val_succ, show ¬ (t.val + 1 = 0) by omega, show ¬ (t.val + 1 = L) by omega]
        have hadj := hpadj ⟨t.val - 1, by omega⟩
        have e1 : (⟨t.val - 1, by omega⟩ : Fin k).castSucc = ⟨t.val - 1, by omega⟩ := Fin.ext rfl
        have e2 : (⟨t.val - 1, by omega⟩ : Fin k).succ = ⟨t.val + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [e1, e2] at hadj; exact hadj
  obtain ⟨vs, ⟨hne, hhead, hlast, hstep⟩, h1s, hm2t, hskip, hdisj_int⟩ :=
    exists_minimal_vine G' h2c' f hfinj 1 (L - 1) (by omega) (by omega) (by omega)
  -- Helper: extract a V-path from an internally-G-valued s-t path in G'!
  have hstrip_st : ∀ (l : ℕ) (q : Fin (l + 1) → Option (Option V)) (hl2 : 2 ≤ l),
      Function.Injective q → (∀ t : Fin l, G'.Adj (q t.castSucc) (q t.succ)) →
      q 0 = none → q (Fin.last l) = some none →
      ∃ (r : Fin (l - 1) → V),
        Function.Injective r ∧
        (∀ t : Fin (l - 2), G.Adj (r ⟨t.val, by have := t.isLt; omega⟩) (r ⟨t.val + 1, by have := t.isLt; omega⟩)) ∧
        r ⟨0, by omega⟩ ∈ A ∧ r ⟨l - 2, by omega⟩ ∈ B ∧
        (∀ t : Fin (l - 1), q ⟨t.val + 1, by omega⟩ = some (some (r t))) := by
    intro l q hl2 hqinj hqadj hq0 hql
    have hval : ∀ t : Fin (l - 1), ∃ v : V, q ⟨t.val + 1, by omega⟩ = some (some v) := by
      intro t
      cases hq : q ⟨t.val + 1, by omega⟩ with
      | none =>
        have := congrArg Fin.val (hqinj (hq.trans hq0.symm)); dsimp at this; omega
      | some y =>
        cases y with
        | none =>
          have := congrArg Fin.val (hqinj (hq.trans hql.symm)); simp at this; omega
        | some v => exact ⟨v, rfl⟩
    let r : Fin (l - 1) → V := fun t => (hval t).choose
    have hr_eq : ∀ t : Fin (l - 1), q ⟨t.val + 1, by omega⟩ = some (some (r t)) := fun t => (hval t).choose_spec
    refine ⟨r, ?_, ?_, ?_, ?_, hr_eq⟩
    · intro a b hEq
      have hqeq : q ⟨a.val + 1, by omega⟩ = q ⟨b.val + 1, by omega⟩ := by rw [hr_eq a, hr_eq b, hEq]
      exact Fin.ext (by have := Fin.mk.inj (hqinj hqeq); omega)
    · intro t
      have hadj := hqadj ⟨t.val + 1, by omega⟩
      have e1 : q (⟨t.val + 1, by omega⟩ : Fin l).castSucc = some (some (r ⟨t.val, by omega⟩)) := hr_eq ⟨t.val, by omega⟩
      have e2 : q (⟨t.val + 1, by omega⟩ : Fin l).succ = some (some (r ⟨t.val + 1, by omega⟩)) := hr_eq ⟨t.val + 1, by omega⟩
      rw [e1, e2] at hadj; exact hadj
    · have hadj := hqadj ⟨0, by omega⟩
      have e1 : q (⟨0, by omega⟩ : Fin l).castSucc = none := hq0
      have e2 : q (⟨0, by omega⟩ : Fin l).succ = some (some (r ⟨0, by omega⟩)) := hr_eq ⟨0, by omega⟩
      rw [e1, e2] at hadj; exact hadj
    · have hadj := hqadj ⟨l - 1, by omega⟩
      have e1 : q (⟨l - 1, by omega⟩ : Fin l).castSucc = some (some (r ⟨l - 2, by omega⟩)) := by
        have : (⟨l - 1, by omega⟩ : Fin l).castSucc = ⟨(l - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact hr_eq ⟨l - 2, by omega⟩
      have e2 : q (⟨l - 1, by omega⟩ : Fin l).succ = some none := by
        have : (⟨l - 1, by omega⟩ : Fin l).succ = Fin.last l := Fin.ext (by dsimp; omega)
        rw [this]; exact hql
      rw [e1, e2] at hadj; exact hadj
  -- Now split on vs.length = 1 vs 2 <= vs.length!
  by_cases hlen1 : vs.length = 1
  · let b := vs[0]'(by omega)
    have hbs0 : b.s = 0 := by
      have h1 := (hhead hne).1
      rw [List.head_eq_getElem_zero] at h1
      change b.s < 1 at h1; omega
    have hbtL : b.t = L := by
      have h1 := hlast hne
      rw [List.getLast_eq_getElem] at h1
      have hidx : vs[vs.length - 1]'(by omega) = b := by
        have h0 : vs.length - 1 = 0 := by omega
        simp [b, h0]
      rw [hidx] at h1
      have h2 := b.ht; omega
    have hb0 : b.pts 0 = none := by
      rw [b.h0]
      have : (⟨b.s, by have := b.hs; have := b.ht; omega⟩ : Fin (L + 1)) = 0 := Fin.ext hbs0
      rw [this]; simp [f]
    have hbl : b.pts (Fin.last b.len) = some none := by
      rw [b.hlast]
      have : (⟨b.t, by have := b.ht; omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hbtL
      rw [this]; simp [f, show ¬ L = 0 by omega]
    have hblen2 : 2 ≤ b.len := by
      by_contra hlt
      have h1 : b.len = 1 := by have := b.hlen; omega
      have hadj := b.hadj ⟨0, by omega⟩
      have e0 : b.pts (⟨0, by omega⟩ : Fin b.len).castSucc = none := by
        have : (⟨0, by omega⟩ : Fin b.len).castSucc = 0 := Fin.ext rfl
        rw [this, hb0]
      have e1 : b.pts (⟨0, by omega⟩ : Fin b.len).succ = some none := by
        have : (⟨0, by omega⟩ : Fin b.len).succ = Fin.last b.len := Fin.ext (by dsimp; omega)
        rw [this, hbl]
      rw [e0, e1] at hadj; exact hadj
    obtain ⟨r, hrinj, hradj, hrA, hrB, hr_eq⟩ := hstrip_st b.len b.pts hblen2 b.hinj b.hadj hb0 hbl
    let p2 : Fin ((b.len - 2) + 1) → V := fun t => r ⟨t.val, by omega⟩
    have hp2inj : Function.Injective p2 := fun a b h => Fin.ext (by have := Fin.mk.inj (hrinj h); omega)
    have hp2adj : ∀ t : Fin (b.len - 2), G.Adj (p2 t.castSucc) (p2 t.succ) := fun t => hradj t
    have hp2A : p2 0 ∈ A := hrA
    have hp2B : p2 (Fin.last (b.len - 2)) ∈ B := hrB
    have hdisj_pp2 : ∀ t1 t2, p t1 ≠ p2 t2 := by
      intro t1 t2 hEq
      have h1 : b.pts ⟨t2.val + 1, by omega⟩ = f ⟨t1.val + 1, by omega⟩ := by
        rw [hr_eq ⟨t2.val, by omega⟩]; dsimp [p2] at hEq; rw [← hEq]
        simp [f, show ¬ (t1.val + 1 = L) by omega]
      exact b.hint ⟨t2.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) ⟨t1.val + 1, by omega⟩ h1
    obtain ⟨l2, q2, hl2, hq2inj, hq2adj, hq2A, hq2B, hq2int, hq2sub⟩ :=
      trim_path_AB hdisj p2 hp2inj hp2adj hp2A hp2B
    refine ⟨k, l2, p, q2, hk1, hl2, hpinj, hq2inj, hpadj, hq2adj, hpA, hpB, hq2A, hq2B, hpint, hq2int, ?_⟩
    intro t1 t2; obtain ⟨s, hs⟩ := hq2sub t2; rw [hs]; exact hdisj_pp2 t1 s
  · -- 2 <= vs.length: invoke Kopylov.vine_two_paths with i = 1 and k = vs.length - 1!
    have hm2 : 2 ≤ vs.length := by have := List.length_pos_of_ne_nil hne; omega
    have hvs0s : vs[0].s = 0 := by
      have h1 := (hhead hne).1
      rw [List.head_eq_getElem_zero] at h1; omega
    have hvs1s : 1 ≤ vs[1].s := h1s (by omega)
    have hvslast : vs[vs.length - 1].t = L := by
      have h1 := hlast hne
      rw [List.getLast_eq_getElem] at h1
      have h2 := (vs[vs.length - 1]'(by omega)).ht; omega
    have hvsprev : (vs[vs.length - 2]'(by omega)).t ≤ L - 1 := hm2t (by omega)
    obtain ⟨lTop, lBot, pTop, pBot, hpTop_inj, hpBot_inj, hpTop_adj, hpBot_adj,
            hstarts, hpTop_end, hpBot_end, hdisj_TB, hmem_TB, _⟩ :=
      vine_two_paths f hfinj hfadj vs hm2 hstep hskip hdisj_int 1 (by omega) (by omega)
        (vs.length - 1) (by omega) (by omega)
    have htPrev_idx : (vs[vs.length - 1 - 1]'(by omega)).t = (vs[vs.length - 2]'(by omega)).t := by
      congr 1
    -- Extend pTop from f (vs[m-2].t) to f L along f (strictly avoiding pBot!), and extend whichever starts at f 1 to f 0!
    -- Wait: EVEN SIMPLER! Just extend pTop to f (L - 1) (so both end in B once we strip f L from pBot!),
    -- and strip f 0 from whichever starts at f 0 (the other starts at f 1 ∈ A!!)!
    set tPrev := (vs[vs.length - 2]'(by omega)).t
    have htPrev_le : tPrev ≤ L - 1 := hvsprev
    have htPrev_pos : 1 ≤ tPrev := by
      have h0t : 1 < (vs[0]'(by omega)).t := by
        have h1 := (hhead hne).2; rw [List.head_eq_getElem_zero] at h1; exact h1
      have hmono : ∀ r (hr : r < vs.length), 1 < (vs[r]'(hr)).t := by
        intro r
        induction r with
        | zero => intro _; exact h0t
        | succ r ih =>
          intro hr
          have hst := hstep r hr
          have := ih (by omega)
          omega
      have := hmono (vs.length - 2) (by omega)
      change 1 < tPrev at this; omega
    -- Concatenate pTop with f[tPrev .. L - 1]!
    let tail := subPath f tPrev (L - 1) htPrev_le (by omega)
    have htail_inj : Function.Injective tail := subPath_injective hfinj tPrev (L - 1) htPrev_le (by omega)
    have htail_adj : ∀ r : Fin (L - 1 - tPrev), G'.Adj (tail r.castSucc) (tail r.succ) :=
      subPath_adj hfadj tPrev (L - 1) htPrev_le (by omega)
    have hpTop_tail_disj : ∀ (a : Fin (lTop + 1)) (b : Fin (L - 1 - tPrev + 1)),
        0 < b.val → pTop a ≠ tail b := by
      intro a b hb hEq
      have hm := hmem_TB (pTop a) (Or.inl ⟨a, rfl⟩)
      rw [hEq] at hm
      dsimp only [tail, subPath] at hm
      rcases hm with ⟨idx, hidx, hrange⟩ | ⟨r, _, hr, u, hpos, hlt, hpt⟩
      · have hval := congrArg Fin.val (hfinj hidx)
        dsimp at hval
        rcases hrange with h0 | ⟨_, hle⟩ | hL
        · omega
        · rw [htPrev_idx] at hle; omega
        · omega
      · exact False.elim (vs[r].hint u hpos hlt ⟨tPrev + b.val, by omega⟩ hpt.symm)
    have hpBot_tail_disj : ∀ (a : Fin (lBot + 1)) (b : Fin (L - 1 - tPrev + 1)),
        pBot a ≠ tail b := by
      intro a b hEq
      by_cases hb0 : b.val = 0
      · have : tail b = pTop (Fin.last lTop) := by
          rw [hpTop_end]; dsimp [tail, subPath]; congr 1; exact Fin.ext (by dsimp; rw [htPrev_idx]; omega)
        rw [this] at hEq; exact hdisj_TB (Fin.last lTop) a hEq.symm
      · have hm := hmem_TB (pBot a) (Or.inr ⟨a, rfl⟩)
        rw [hEq] at hm; dsimp only [tail, subPath] at hm
        rcases hm with ⟨idx, hidx, hrange⟩ | ⟨r, _, hr, u, hpos, hlt, hpt⟩
        · have hval := congrArg Fin.val (hfinj hidx); dsimp at hval
          rcases hrange with h0 | ⟨_, hle⟩ | hL
          · omega
          · rw [htPrev_idx] at hle; omega
          · omega
        · exact False.elim (vs[r].hint u hpos hlt ⟨tPrev + b.val, by omega⟩ hpt.symm)
    -- Build extended pTop' of length lTop + (L - 1 - tPrev) ending at f (L - 1) = some (some (p (Fin.last k)))!
    let l1' := lTop + (L - 1 - tPrev)
    let q1 : Fin (l1' + 1) → Option (Option V) := fun t =>
      if h : t.val ≤ lTop then pTop ⟨t.val, by omega⟩
      else tail ⟨t.val - lTop, by omega⟩
    have hq1_inj : Function.Injective q1 := by
      intro a b hEq; dsimp only [q1] at hEq
      split_ifs at hEq with ha hb hb
      · exact Fin.ext (Fin.mk.inj (hpTop_inj hEq))
      · exact False.elim (hpTop_tail_disj _ _ (by dsimp; omega) hEq)
      · exact False.elim (hpTop_tail_disj _ _ (by dsimp; omega) hEq.symm)
      · have := Fin.mk.inj (htail_inj hEq); exact Fin.ext (by omega)
    have hq1_adj : ∀ t : Fin l1', G'.Adj (q1 t.castSucc) (q1 t.succ) := by
      intro t; dsimp only [q1]
      by_cases hlt : t.val < lTop
      · simp only [Fin.val_castSucc, Fin.val_succ, show t.val ≤ lTop by omega, show t.val + 1 ≤ lTop by omega, ↓reduceDIte]
        exact hpTop_adj ⟨t.val, hlt⟩
      · by_cases heq : t.val = lTop
        · simp only [Fin.val_castSucc, Fin.val_succ, show t.val ≤ lTop by omega, show ¬ (t.val + 1 ≤ lTop) by omega, ↓reduceDIte]
          have e1 : pTop ⟨t.val, by omega⟩ = tail 0 := by
            have : (⟨t.val, by omega⟩ : Fin (lTop + 1)) = Fin.last lTop := Fin.ext (by simp [heq])
            rw [this, hpTop_end]; dsimp [tail, subPath]; congr 1
          rw [e1]
          have hst := htail_adj ⟨0, by omega⟩
          have e2 : (⟨0, by omega⟩ : Fin (L - 1 - tPrev)).succ = ⟨t.val + 1 - lTop, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← e2]; exact hst
        · simp only [Fin.val_castSucc, Fin.val_succ, show ¬ t.val ≤ lTop by omega, show ¬ (t.val + 1 ≤ lTop) by omega, ↓reduceDIte]
          have hst := htail_adj ⟨t.val - lTop, by omega⟩
          have e1 : (⟨t.val - lTop, by omega⟩ : Fin (L - 1 - tPrev)).castSucc = ⟨t.val - lTop, by omega⟩ := rfl
          have e2 : (⟨t.val - lTop, by omega⟩ : Fin (L - 1 - tPrev)).succ = ⟨t.val + 1 - lTop, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← e1, ← e2]; exact hst
    have hq1_disj_pBot : ∀ a b, q1 a ≠ pBot b := by
      intro a b; dsimp only [q1]; split_ifs
      · exact hdisj_TB _ b
      · exact (hpBot_tail_disj b _).symm
    have hq1_end : q1 (Fin.last l1') = some (some (p (Fin.last k))) := by
      dsimp only [q1]
      by_cases h0 : L - 1 - tPrev = 0
      · simp only [Fin.val_last, show l1' ≤ lTop by omega, ↓reduceDIte]
        have : (⟨l1', by omega⟩ : Fin (lTop + 1)) = Fin.last lTop := Fin.ext (by dsimp; omega)
        rw [this, hpTop_end]
        have heq_idx : (⟨(vs[vs.length - 1 - 1]'(by omega)).t, by have := (vs[vs.length - 1 - 1]'(by omega)).ht; omega⟩ : Fin (L + 1)) =
            ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; rw [htPrev_idx]; omega)
        rw [heq_idx]; dsimp only [f]
        simp only [show ¬ k + 1 = 0 by omega, show ¬ k + 1 = L by omega, ↓reduceDIte]
        congr 2
      · simp only [Fin.val_last, show ¬ l1' ≤ lTop by omega, ↓reduceDIte]
        have : (⟨l1' - lTop, by omega⟩ : Fin (L - 1 - tPrev + 1)) = Fin.last (L - 1 - tPrev) := Fin.ext (by dsimp; omega)
        rw [this]; dsimp only [tail]; rw [subPath_last]
        dsimp only [f]
        simp only [show ¬ L - 1 = 0 by omega, show ¬ L - 1 = L by omega, ↓reduceDIte]
        congr 2
    have hpBot_end' : pBot (Fin.last lBot) = some none := by
      rw [hpBot_end]; simp [f, hvslast, show ¬ L = 0 by omega]
    -- Helper: extract a V-path from any injective G'-path that avoids `none` and `some none`!
    have hextract : ∀ (len : ℕ) (q : Fin (len + 1) → Option (Option V)),
        Function.Injective q → (∀ t : Fin len, G'.Adj (q t.castSucc) (q t.succ)) →
        (∀ t, q t ≠ none) → (∀ t, q t ≠ some none) →
        ∃ (r : Fin (len + 1) → V),
          Function.Injective r ∧ (∀ t : Fin len, G.Adj (r t.castSucc) (r t.succ)) ∧
          (∀ t, q t = some (some (r t))) := by
      intro len q hqinj hqadj hnn hsn
      have hval : ∀ t, ∃ v : V, q t = some (some v) := by
        intro t; cases hq : q t with
        | none => exact False.elim (hnn t hq)
        | some y => cases y with
          | none => exact False.elim (hsn t hq)
          | some v => exact ⟨v, rfl⟩
      let r : Fin (len + 1) → V := fun t => (hval t).choose
      have hreq : ∀ t, q t = some (some (r t)) := fun t => (hval t).choose_spec
      refine ⟨r, fun a b h => hqinj (by rw [hreq a, hreq b, h]), fun t => ?_, hreq⟩
      have hadj := hqadj t; rw [hreq t.castSucc, hreq t.succ] at hadj; exact hadj
    -- Notice `q1` NEVER hits `some none` (`t`), and `pBot` ONLY hits `some none` at `Fin.last lBot`!
    have hq1_no_t : ∀ t, q1 t ≠ some none := by
      intro t hEq; exact hq1_disj_pBot t (Fin.last lBot) (hEq.trans hpBot_end'.symm)
    -- Split on which of pTop, pBot starts at `f 0 = none` vs `f 1 = some (some (p 0))`!
    have hf0 : f ⟨vs[0].s, by have := vs[0].hs; have := vs[0].ht; omega⟩ = none := by simp [f, hvs0s]
    have hf1 : f ⟨1, by omega⟩ = some (some (p 0)) := by
      dsimp only [f]
      simp only [show ¬ (1 : ℕ) = 0 by omega, show ¬ (1 = L) by omega, ↓reduceDIte]
      rfl
    rcases hstarts with ⟨hsTop, hsBot⟩ | ⟨hsTop, hsBot⟩
    · -- pTop starts at `none`, pBot starts at `some (some (p 0))` and ends at `some none`!
      rw [hf0] at hsTop; rw [hf1] at hsBot
      have hq1_0 : q1 0 = none := by dsimp [q1]; simp [hsTop]
      have hl1'_pos : 1 ≤ l1' := by
        by_contra h0; have : l1' = 0 := by omega
        have : q1 0 = q1 (Fin.last l1') := by congr 1; exact Fin.ext (by simp [this])
        rw [hq1_0, hq1_end] at this; simp at this
      have hlBot_pos : 1 ≤ lBot := by
        by_contra h0; have : lBot = 0 := by omega
        have : pBot 0 = pBot (Fin.last lBot) := by congr 1; exact Fin.ext (by simp [this])
        rw [hsBot, hpBot_end'] at this; simp at this
      let q1_s : Fin ((l1' - 1) + 1) → Option (Option V) := subPath q1 1 l1' hl1'_pos le_rfl
      let q2_s : Fin ((lBot - 1) + 1) → Option (Option V) := subPath pBot 0 (lBot - 1) (Nat.zero_le _) (by omega)
      have hq1_s_nn : ∀ t, q1_s t ≠ none := fun t h => by
        have := Fin.mk.inj (hq1_inj (h.trans hq1_0.symm)); dsimp at this; omega
      have hq1_s_nt : ∀ t, q1_s t ≠ some none := fun t => hq1_no_t _
      have hq2_s_nn : ∀ t, q2_s t ≠ none := fun t h =>
        hq1_disj_pBot 0 ⟨0 + t.val, by omega⟩ (hq1_0.trans h.symm)
      have hq2_s_nt : ∀ t, q2_s t ≠ some none := fun t h => by
        have := Fin.mk.inj (hpBot_inj (h.trans hpBot_end'.symm)); dsimp at this; omega
      obtain ⟨r1, hr1inj, hr1adj, hr1eq⟩ := hextract (l1' - 1) q1_s
        (subPath_injective hq1_inj 1 l1' hl1'_pos le_rfl)
        (subPath_adj hq1_adj 1 l1' hl1'_pos le_rfl) hq1_s_nn hq1_s_nt
      obtain ⟨r2, hr2inj, hr2adj, hr2eq⟩ := hextract (lBot - 1) q2_s
        (subPath_injective hpBot_inj 0 (lBot - 1) (Nat.zero_le _) (by omega))
        (subPath_adj hpBot_adj 0 (lBot - 1) (Nat.zero_le _) (by omega)) hq2_s_nn hq2_s_nt
      have hr1A : r1 0 ∈ A := by
        have hadj := hq1_adj ⟨0, by omega⟩
        have e0 : q1 (⟨0, by omega⟩ : Fin l1').castSucc = none := hq1_0
        have e1 : q1 (⟨0, by omega⟩ : Fin l1').succ = some (some (r1 0)) := hr1eq 0
        rw [e0, e1] at hadj; exact hadj
      have hr1B : r1 (Fin.last (l1' - 1)) ∈ B := by
        have h1 := hr1eq (Fin.last (l1' - 1))
        dsimp only [q1_s] at h1; rw [subPath_last] at h1
        have heq_last : (⟨l1', by omega⟩ : Fin (l1' + 1)) = Fin.last l1' := Fin.ext rfl
        rw [heq_last, hq1_end] at h1
        have := Option.some.inj (Option.some.inj h1); rw [← this]; exact hpB
      have hr2A : r2 0 ∈ A := by
        have h1 := hr2eq 0; dsimp only [q2_s] at h1; rw [subPath_zero] at h1
        have heq0 : (⟨0, by omega⟩ : Fin (lBot + 1)) = 0 := Fin.ext rfl
        rw [heq0, hsBot] at h1
        have := Option.some.inj (Option.some.inj h1); rw [← this]; exact hpA
      have hr2B : r2 (Fin.last (lBot - 1)) ∈ B := by
        have hadj := hpBot_adj ⟨lBot - 1, by omega⟩
        have e0 : pBot (⟨lBot - 1, by omega⟩ : Fin lBot).castSucc = some (some (r2 (Fin.last (lBot - 1)))) := by
          have h1 := hr2eq (Fin.last (lBot - 1))
          dsimp only [q2_s, subPath] at h1
          have heq : (⟨0 + (Fin.last (lBot - 1)).val, by omega⟩ : Fin (lBot + 1)) =
              (⟨lBot - 1, by omega⟩ : Fin lBot).castSucc := Fin.ext (by simp)
          rw [heq] at h1; exact h1
        have e1 : pBot (⟨lBot - 1, by omega⟩ : Fin lBot).succ = some none := by
          have : (⟨lBot - 1, by omega⟩ : Fin lBot).succ = Fin.last lBot := Fin.ext (by dsimp; omega)
          rw [this]; exact hpBot_end'
        rw [e0, e1] at hadj; exact hadj
      have hdisj_r : ∀ a b, r1 a ≠ r2 b := by
        intro a b hEq
        have h1 := hr1eq a; have h2 := hr2eq b
        rw [hEq] at h1
        exact hq1_disj_pBot ⟨1 + a.val, by omega⟩ ⟨0 + b.val, by omega⟩ (h1.trans h2.symm)
      obtain ⟨la, pa, hla, hpainj, hpaadj, hpaA, hpaB, hpaint, hpasub⟩ := trim_path_AB hdisj r1 hr1inj hr1adj hr1A hr1B
      obtain ⟨lb, pb, hlb, hpbinj, hpbadj, hpbA, hpbB, hpbint, hpbsub⟩ := trim_path_AB hdisj r2 hr2inj hr2adj hr2A hr2B
      refine ⟨la, lb, pa, pb, hla, hlb, hpainj, hpbinj, hpaadj, hpbadj, hpaA, hpaB, hpbA, hpbB, hpaint, hpbint, ?_⟩
      intro a b; obtain ⟨sa, hsa⟩ := hpasub a; obtain ⟨sb, hsb⟩ := hpbsub b; rw [hsa, hsb]; exact hdisj_r sa sb
    · -- pTop starts at `some (some (p 0))` (already avoids `none` and `some none`!), pBot starts at `none` and ends at `some none`!
      rw [hf1] at hsTop; rw [hf0] at hsBot
      have hq1_0 : q1 0 = some (some (p 0)) := by dsimp [q1]; simp [hsTop]
      have hq1_nn : ∀ t, q1 t ≠ none := fun t h => hq1_disj_pBot t 0 (h.trans hsBot.symm)
      obtain ⟨r1, hr1inj, hr1adj, hr1eq⟩ := hextract l1' q1 hq1_inj hq1_adj hq1_nn hq1_no_t
      have hlBot2 : 2 ≤ lBot := by
        by_contra hlt
        have hl1 : lBot = 1 := by
          by_cases h0 : lBot = 0
          · have : pBot 0 = pBot (Fin.last lBot) := by congr 1; exact Fin.ext (by simp [h0])
            rw [hsBot, hpBot_end'] at this; simp at this
          · omega
        have hadj := hpBot_adj ⟨0, by omega⟩
        have e0 : pBot (⟨0, by omega⟩ : Fin lBot).castSucc = none := hsBot
        have e1 : pBot (⟨0, by omega⟩ : Fin lBot).succ = some none := by
          have : (⟨0, by omega⟩ : Fin lBot).succ = Fin.last lBot := Fin.ext (by dsimp; omega)
          rw [this]; exact hpBot_end'
        rw [e0, e1] at hadj; exact hadj
      obtain ⟨r2_raw, hr2inj_raw, hr2adj_raw, hr2A, hr2B, hr2eq_raw⟩ :=
        hstrip_st lBot pBot hlBot2 hpBot_inj hpBot_adj hsBot hpBot_end'
      let r2 : Fin ((lBot - 2) + 1) → V := fun t => r2_raw ⟨t.val, by omega⟩
      have hr1A : r1 0 ∈ A := by
        have h1 := hr1eq 0; rw [hq1_0] at h1
        have := Option.some.inj (Option.some.inj h1); rw [← this]; exact hpA
      have hr1B : r1 (Fin.last l1') ∈ B := by
        have h1 := hr1eq (Fin.last l1'); rw [hq1_end] at h1
        have := Option.some.inj (Option.some.inj h1); rw [← this]; exact hpB
      have hdisj_r : ∀ a b, r1 a ≠ r2 b := by
        intro a b hEq
        have h1 := hr1eq a; have h2 := hr2eq_raw ⟨b.val, by omega⟩
        dsimp only [r2] at hEq; rw [hEq] at h1
        exact hq1_disj_pBot a ⟨b.val + 1, by omega⟩ (h1.trans h2.symm)
      obtain ⟨la, pa, hla, hpainj, hpaadj, hpaA, hpaB, hpaint, hpasub⟩ := trim_path_AB hdisj r1 hr1inj hr1adj hr1A hr1B
      obtain ⟨lb, pb, hlb, hpbinj, hpbadj, hpbA, hpbB, hpbint, hpbsub⟩ :=
        trim_path_AB hdisj r2 (fun a b h => Fin.ext (by have := Fin.mk.inj (hr2inj_raw h); omega)) hr2adj_raw hr2A hr2B
      refine ⟨la, lb, pa, pb, hla, hlb, hpainj, hpbinj, hpaadj, hpbadj, hpaA, hpaB, hpbA, hpbB, hpaint, hpbint, ?_⟩
      intro a b; obtain ⟨sa, hsa⟩ := hpasub a; obtain ⟨sb, hsb⟩ := hpbsub b; rw [hsa, hsb]; exact hdisj_r sa sb

/-! ### Section 3: Odd `C_{2r}`-Ear Existence & Parity Miracle (`r <= 6`, `C_7`, and `C_{12}` Diametral Chord!) -/

/-- Build BOTH odd cycles `p + d` and `p + (2*r - d)` from an odd `C_{2r}`-ear! -/
lemma cycles_of_odd_ear {V : Type*} {G : SimpleGraph V} {r p : ℕ}
    (hr2 : 2 ≤ r) (hp : 1 ≤ p)
    (f : Copy (cycleGraph (2 * r)) G)
    (i j : Fin (2 * r)) (hij : i ≠ j)
    (q : Fin (p + 1) → V) (hqinj : Function.Injective q)
    (hqadj : ∀ t : Fin p, G.Adj (q t.castSucc) (q t.succ))
    (hq0 : q 0 = f i) (hql : q (Fin.last p) = f j)
    (hqint : ∀ t : Fin (p + 1), 0 < t.val → t.val < p → q t ∉ Set.range f)
    (hodd : Odd (p + (j.val + 2 * r - i.val) % (2 * r))) :
    let d := (j.val + 2 * r - i.val) % (2 * r)
    cycleGraph (p + d) ⊑ G ∧ cycleGraph (p + (2 * r - d)) ⊑ G := by
  intro d
  let L := 2 * r
  have hL : 3 ≤ L := by omega
  have hd_lt : d < L := Nat.mod_lt _ (by omega)
  have hd_pos : 1 ≤ d := by
    by_contra h0; apply hij; apply Fin.ext
    have hmod : (j.val + L - i.val) % L = 0 := by dsimp [d, L] at *; omega
    have hiL : i.val < L := i.isLt
    have hjL : j.val < L := j.isLt
    by_cases hle : i.val ≤ j.val
    · have : j.val + L - i.val = (j.val - i.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hj_eq : j = ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext; dsimp [d, L]
    have hiL : i.val < 2 * r := i.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : i.val + (j.val + 2 * r - i.val) = j.val + 2 * r),
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have h3a : 3 ≤ p + d := by rcases hodd with ⟨m, hm⟩; omega
  have hodd2 : Odd (p + (L - d)) := by rcases hodd with ⟨m, hm⟩; exact ⟨m + r - d, by omega⟩
  have h3b : 3 ≤ p + (L - d) := by rcases hodd2 with ⟨m, hm⟩; omega
  have hbuild : ∀ (a : ℕ) (ha1 : 1 ≤ a) (haL : a < L)
      (i0 : Fin L) (q0 : Fin (p + 1) → V),
      Function.Injective q0 → (∀ t : Fin p, G.Adj (q0 t.castSucc) (q0 t.succ)) →
      q0 0 = f i0 → q0 (Fin.last p) = f ⟨(i0.val + a) % L, Nat.mod_lt _ (by omega)⟩ →
      (∀ t : Fin (p + 1), 0 < t.val → t.val < p → q0 t ∉ Set.range f) →
      3 ≤ p + a →
      cycleGraph (p + a) ⊑ G := by
    intro a ha1 haL i0 q0 hqi hqa h0 hl hint h3
    let xs : Fin (p + a) → V := fun t =>
      if h : t.val ≤ p then q0 ⟨t.val, by omega⟩
      else f ⟨(i0.val + (p + a - t.val)) % L, Nat.mod_lt _ (by omega)⟩
    refine copy_cycleGraph_of_fn h3 xs ?_ ?_
    · intro t1 t2 hEq; dsimp only [xs] at hEq
      split_ifs at hEq with h1 h2 h2
      · exact Fin.ext (Fin.mk.inj (hqi hEq))
      · by_cases ht10 : t1.val = 0
        · rw [show (⟨t1.val, by omega⟩ : Fin (p + 1)) = 0 from Fin.ext ht10, h0] at hEq
          have hmod := congrArg Fin.val (f.injective hEq)
          have hmod' : (i0.val + 0) % L = (i0.val + (p + a - t2.val)) % L := by simpa [Nat.mod_eq_of_lt i0.isLt] using hmod
          have hv := mod_add_cancel i0.isLt (by omega : 0 < L) (by omega : p + a - t2.val < L) hmod'
          omega
        · by_cases ht1p : t1.val = p
          · rw [show (⟨t1.val, by omega⟩ : Fin (p + 1)) = Fin.last p from Fin.ext ht1p, hl] at hEq
            have hmod := congrArg Fin.val (f.injective hEq)
            have hv := mod_add_cancel i0.isLt haL (by omega : p + a - t2.val < L) hmod
            omega
          · exact False.elim (hint ⟨t1.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) ⟨_, hEq.symm⟩)
      · by_cases ht20 : t2.val = 0
        · rw [show (⟨t2.val, by omega⟩ : Fin (p + 1)) = 0 from Fin.ext ht20, h0] at hEq
          have hmod := congrArg Fin.val (f.injective hEq.symm)
          have hmod' : (i0.val + 0) % L = (i0.val + (p + a - t1.val)) % L := by simpa [Nat.mod_eq_of_lt i0.isLt] using hmod
          have hv := mod_add_cancel i0.isLt (by omega : 0 < L) (by omega : p + a - t1.val < L) hmod'
          omega
        · by_cases ht2p : t2.val = p
          · rw [show (⟨t2.val, by omega⟩ : Fin (p + 1)) = Fin.last p from Fin.ext ht2p, hl] at hEq
            have hmod := congrArg Fin.val (f.injective hEq.symm)
            have hv := mod_add_cancel i0.isLt haL (by omega : p + a - t1.val < L) hmod
            omega
          · exact False.elim (hint ⟨t2.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) ⟨_, hEq⟩)
      · have hmod := congrArg Fin.val (f.injective hEq)
        have hv := mod_add_cancel i0.isLt (by omega : p + a - t1.val < L) (by omega : p + a - t2.val < L) hmod
        exact Fin.ext (by omega)
    · intro t; dsimp only [xs]
      by_cases hlt : t.val < p
      · have hmod : (t.val + 1) % (p + a) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [show t.val ≤ p by omega, ↓reduceDIte, hmod, show t.val + 1 ≤ p by omega]
        exact hqa ⟨t.val, hlt⟩
      · by_cases heqp : t.val = p
        · by_cases ha_eq1 : a = 1
          · have hmod : (t.val + 1) % (p + a) = 0 := by
              have : t.val + 1 = p + a := by omega
              rw [this, Nat.mod_self]
            simp only [show t.val ≤ p by omega, ↓reduceDIte, hmod, Nat.zero_le]
            rw [show (⟨t.val, by omega⟩ : Fin (p + 1)) = Fin.last p from Fin.ext heqp, hl,
                show (⟨0, by omega⟩ : Fin (p + 1)) = 0 from Fin.ext rfl, h0, ha_eq1]
            exact (copy_adj_step hL f i0).symm
          · have hmod : (t.val + 1) % (p + a) = p + 1 := by rw [heqp]; exact Nat.mod_eq_of_lt (by omega)
            simp only [show t.val ≤ p by omega, ↓reduceDIte, hmod, show ¬ (p + 1 ≤ p) by omega]
            rw [show (⟨t.val, by omega⟩ : Fin (p + 1)) = Fin.last p from Fin.ext heqp, hl]
            have hst := copy_adj_step hL f ⟨(i0.val + (p + a - (p + 1))) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i0.val + (p + a - (p + 1))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i0.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]; congr 1; omega
            rw [← heq]; exact hst.symm
        · by_cases hlast : t.val + 1 = p + a
          · have hmod : (t.val + 1) % (p + a) = 0 := by rw [hlast, Nat.mod_self]
            simp only [show ¬ t.val ≤ p by omega, ↓reduceDIte, hmod, Nat.zero_le]
            rw [show (⟨0, by omega⟩ : Fin (p + 1)) = 0 from Fin.ext rfl, h0]
            have hst := copy_adj_step hL f i0
            have heq : (⟨(i0.val + (p + a - t.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i0.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; congr 1; omega
            rw [heq]; exact hst.symm
          · have hmod : (t.val + 1) % (p + a) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [show ¬ t.val ≤ p by omega, ↓reduceDIte, hmod, show ¬ (t.val + 1 ≤ p) by omega]
            have hst := copy_adj_step hL f ⟨(i0.val + (p + a - (t.val + 1))) % L, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((i0.val + (p + a - (t.val + 1))) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                ⟨(i0.val + (p + a - t.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; rw [mod_add_step_eq]; congr 1; omega
            rw [← heq]; exact hst.symm
  constructor
  · exact hbuild d hd_pos hd_lt i q hqinj hqadj hq0 (hql.trans (congrArg f hj_eq)) hqint h3a
  · have hrev0 : revPath q 0 = f j := by rw [revPath_zero]; exact hql
    have hrevl : revPath q (Fin.last p) = f ⟨(j.val + (L - d)) % L, Nat.mod_lt _ (by omega)⟩ := by
      rw [revPath_last, hq0]
      congr 1; apply Fin.ext; dsimp
      rw [congrArg Fin.val hj_eq]; dsimp
      rw [Nat.mod_add_mod, (by omega : i.val + d + (L - d) = i.val + L), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hrevint : ∀ t : Fin (p + 1), 0 < t.val → t.val < p → revPath q t ∉ Set.range f := by
      intro t h1 h2; dsimp only [revPath]
      have hv : t.rev.val = p - t.val := by simp [Fin.val_rev]
      exact hqint t.rev (by omega) (by omega)
    exact hbuild (L - d) (by omega) (by omega) j (revPath q) (revPath_injective hqinj) (revPath_adj hqadj) hrev0 hrevl hrevint h3b

/-- Helper: build the clockwise arc of length `a` along a cycle `g : Copy (cycleGraph L) G` from `k1` to `k1 + a`. -/
private def cycleArc {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (g : Copy (cycleGraph L) G) (k : Fin L) (a : ℕ) (hL : 1 ≤ L) : Fin (a + 1) → V :=
  fun t => g ⟨(k.val + t.val) % L, Nat.mod_lt _ (by omega)⟩

private lemma cycleArc_inj {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (g : Copy (cycleGraph L) G) (k : Fin L) (a : ℕ) (haL : a < L) :
    Function.Injective (cycleArc g k a (by omega)) := by
  intro t1 t2 hEq
  have hmod := congrArg Fin.val (g.injective hEq)
  exact Fin.ext (mod_add_cancel k.isLt (by omega) (by omega) hmod)

private lemma cycleArc_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (g : Copy (cycleGraph L) G) (k : Fin L) (a : ℕ) :
    ∀ t : Fin a, G.Adj (cycleArc g k a (by omega) t.castSucc) (cycleArc g k a (by omega) t.succ) := by
  intro t; dsimp only [cycleArc]
  have hst := copy_adj_step hL g ⟨(k.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
  have heq : (⟨((k.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
      ⟨(k.val + (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext; dsimp; exact mod_add_step_eq k.val t.val L
  change G.Adj (g ⟨(k.val + t.val) % L, _⟩) (g ⟨(k.val + (t.val + 1)) % L, _⟩)
  rw [← heq]; exact hst

/-- Every 2-connected non-bipartite graph containing an even cycle `C_{2r}` (`r >= 2`) has an odd `C_{2r}`-ear! -/
theorem odd_ear_of_nonbip_even_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G) (hnb : ¬ G.IsBipartite)
    {r : ℕ} (hr2 : 2 ≤ r) (f : Copy (cycleGraph (2 * r)) G) :
    ∃ (p : ℕ) (i j : Fin (2 * r)) (q : Fin (p + 1) → V),
      1 ≤ p ∧ i ≠ j ∧ Function.Injective q ∧
      (∀ t : Fin p, G.Adj (q t.castSucc) (q t.succ)) ∧
      q 0 = f i ∧ q (Fin.last p) = f j ∧
      (∀ t : Fin (p + 1), 0 < t.val → t.val < p → q t ∉ Set.range f) ∧
      Odd (p + (j.val + 2 * r - i.val) % (2 * r)) := by
  obtain ⟨LO, hLO3, hLOodd, ⟨g⟩⟩ := exists_odd_cycle_of_not_isBipartite G hnb
  let Cset : Finset V := Finset.univ.image (fun i : Fin (2 * r) => f i)
  let Oset : Finset V := Finset.univ.image (fun k : Fin LO => g k)
  let Iset : Finset V := Oset ∩ Cset
  have hf_inj : Function.Injective (fun i : Fin (2 * r) => f i) := fun _ _ h => f.injective h
  have hg_inj : Function.Injective (fun k : Fin LO => g k) := fun _ _ h => g.injective h
  have hCcard : Cset.card = 2 * r := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hOcard : Oset.card = LO := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hmemC_iff : ∀ v : V, v ∈ Cset ↔ v ∈ Set.range f := by
    intro v; simp [Cset, Set.mem_range]
  -- Case 1: 2 <= Iset.card
  by_cases hI2 : 2 ≤ Iset.card
  · by_contra hnoEar
    push Not at hnoEar
    let Hits : Finset (Fin LO) := Finset.univ.filter (fun k : Fin LO => g k ∈ Set.range f)
    have hHits2 : 2 ≤ Hits.card := by
      have himg : Hits.image (fun k : Fin LO => g k) = Iset := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Iset, Finset.mem_inter, Oset, hmemC_iff, Hits]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hk⟩
        · rintro ⟨⟨k, _, rfl⟩, hv⟩; exact ⟨k, hv, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hg_inj] at hI2; exact hI2
    -- For every k in Hits, its unique index on C_{2r}:
    let idxOf (k : Fin LO) (hk : g k ∈ Set.range f) : Fin (2 * r) := hk.choose
    have hidxOf : ∀ k (hk : g k ∈ Set.range f), f (idxOf k hk) = g k := fun k hk => hk.choose_spec
    -- For every k in Hits, minimum positive forward distance to next hit on O:
    have hexNext : ∀ k ∈ Hits, ∃ d : ℕ, 1 ≤ d ∧ d < LO ∧
        (⟨(k.val + d) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) ∈ Hits := by
      intro k hk
      obtain ⟨k2, hk2⟩ := Finset.card_pos.mp (show 0 < (Hits.erase k).card by
        rw [Finset.card_erase_of_mem hk]; omega)
      have hk2ne : k2 ≠ k := (Finset.mem_erase.mp hk2).1
      have hk2H : k2 ∈ Hits := (Finset.mem_erase.mp hk2).2
      set d := (k2.val + LO - k.val) % LO
      have hd_lt : d < LO := Nat.mod_lt _ (by omega)
      have hk2_eq : k2 = ⟨(k.val + d) % LO, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : k.val + (k2.val + LO - k.val) = k2.val + LO),
            Nat.add_mod_right, Nat.mod_eq_of_lt k2.isLt]
      have hd1 : 1 ≤ d := by
        by_contra h0; apply hk2ne; rw [hk2_eq]; apply Fin.ext; simp [show d = 0 by omega, Nat.mod_eq_of_lt k.isLt]
      exact ⟨d, hd1, hd_lt, hk2_eq ▸ hk2H⟩
    -- Every segment between consecutive hits has EVEN `d + (j - i)` (else odd ear)!
    have hSegEven : ∀ (k : Fin LO) (hk : g k ∈ Set.range f) (d : ℕ) (hd1 : 1 ≤ d) (hdL : d < LO)
        (hk2 : g ⟨(k.val + d) % LO, Nat.mod_lt _ (by omega)⟩ ∈ Set.range f)
        (hint : ∀ s : ℕ, 1 ≤ s → s < d → g ⟨(k.val + s) % LO, Nat.mod_lt _ (by omega)⟩ ∉ Set.range f),
        (d + (idxOf ⟨(k.val + d) % LO, Nat.mod_lt _ (by omega)⟩ hk2).val) % 2 = (idxOf k hk).val % 2 := by
      intro k hk d hd1 hdL hk2 hint
      let i := idxOf k hk
      let j := idxOf ⟨(k.val + d) % LO, Nat.mod_lt _ (by omega)⟩ hk2
      have hij : i ≠ j := by
        intro hEq
        have hgeq : g k = g ⟨(k.val + d) % LO, Nat.mod_lt _ (by omega)⟩ := by
          have e1 : f i = g k := hidxOf k hk
          have e2 : f j = g ⟨(k.val + d) % LO, Nat.mod_lt _ (by omega)⟩ := hidxOf _ hk2
          rw [← e1, ← e2, hEq]
        have hmod := congrArg Fin.val (g.injective hgeq)
        have hmod' : (k.val + 0) % LO = (k.val + d) % LO := by simpa [Nat.mod_eq_of_lt k.isLt] using hmod
        have := mod_add_cancel k.isLt (by omega : 0 < LO) hdL hmod'; omega
      have hnotOdd := hnoEar d i j (cycleArc g k d (by omega)) hd1 hij
        (cycleArc_inj g k d hdL) (cycleArc_adj hLO3 g k d)
        (by
          dsimp [cycleArc]
          have : (⟨k.val % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
          rw [this]; exact (hidxOf k hk).symm)
        (by dsimp [cycleArc]; exact (hidxOf _ hk2).symm)
        (fun t h1 h2 => hint t.val h1 h2)
      -- Since ¬ Odd (d + (j + 2r - i) % 2r), d + j ≡ i (mod 2)!
      have hpar : ((j.val + 2 * r - i.val) % (2 * r)) % 2 = (j.val + i.val) % 2 := by
        have h2dvd : 2 ∣ 2 * r := ⟨r, rfl⟩
        rw [Nat.mod_mod_of_dvd _ h2dvd]; omega
      have : (d + (j.val + 2 * r - i.val) % (2 * r)) % 2 = 0 := by
        rcases Nat.even_or_odd (d + (j.val + 2 * r - i.val) % (2 * r)) with ⟨m, hm⟩ | ho
        · omega
        · exact False.elim (hnotOdd ho)
      omega
    -- Define 2-coloring of Fin LO by walking backwards from t to the most recent hit k!
    have hexBack : ∀ t : Fin LO, ∃ s : ℕ, s < LO ∧ (⟨(t.val + LO - s) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) ∈ Hits := by
      intro t
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < Hits.card)
      set s := (t.val + LO - k.val) % LO
      have hs_lt : s < LO := Nat.mod_lt _ (by omega)
      have heq : (⟨(t.val + LO - s) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k := by
        apply Fin.ext; dsimp [s]
        have h1 : t.val + LO - (t.val + LO - k.val) % LO = (t.val + LO - k.val) / LO * LO + k.val := by
          have hdm := Nat.div_add_mod (t.val + LO - k.val) LO
          rw [Nat.mul_comm] at hdm; omega
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      exact ⟨s, hs_lt, heq.symm ▸ hk⟩
    let backDist (t : Fin LO) : ℕ := Nat.find (hexBack t)
    have hback_spec : ∀ t : Fin LO, backDist t < LO ∧
        (⟨(t.val + LO - backDist t) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) ∈ Hits := fun t => Nat.find_spec (hexBack t)
    have hback_min : ∀ t : Fin LO, ∀ s < backDist t,
        (⟨(t.val + LO - s) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) ∉ Hits := fun t s hs => by
      intro hmem; exact Nat.find_min (hexBack t) hs ⟨by have := (hback_spec t).1; omega, hmem⟩
    let col : Fin LO → ℕ := fun t =>
      let k : Fin LO := ⟨(t.val + LO - backDist t) % LO, Nat.mod_lt _ (by omega)⟩
      ((idxOf k (Finset.mem_filter.mp (hback_spec t).2).2).val + backDist t) % 2
    have hstep_ne : ∀ t : Fin LO, col ⟨(t.val + 1) % LO, Nat.mod_lt _ (by omega)⟩ = (col t + 1) % 2 := by
      intro t
      set t' : Fin LO := ⟨(t.val + 1) % LO, Nat.mod_lt _ (by omega)⟩
      set s := backDist t
      set k : Fin LO := ⟨(t.val + LO - s) % LO, Nat.mod_lt _ (by omega)⟩
      have ht_eq : (⟨(k.val + s) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = t := by
        apply Fin.ext; dsimp [k]
        have hs : s < LO := (hback_spec t).1
        rw [Nat.mod_add_mod, (by omega : t.val + LO - s + s = t.val + LO), Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
      have ht'_eq : (⟨(k.val + (s + 1)) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = t' := by
        apply Fin.ext; dsimp [t']
        have htv : t.val = (k.val + s) % LO := (congrArg Fin.val ht_eq).symm
        rw [htv, mod_add_step_eq]
      have hs_lt_LO : s + 1 < LO := by
        by_contra hge
        have hs_eq : s = LO - 1 := by have := (hback_spec t).1; omega
        -- Then ALL LO-1 vertices other than k are NOT in Hits, contradicting Hits.card >= 2!
        have hsub : Hits ⊆ {k} := by
          intro x hx; simp only [Finset.mem_singleton]
          by_contra hxk
          set d := (t.val + LO - x.val) % LO
          have hd_lt : d < LO := Nat.mod_lt _ (by omega)
          have hx_back : (⟨(t.val + LO - d) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = x := by
            apply Fin.ext; dsimp [d]
            have h1 : t.val + LO - (t.val + LO - x.val) % LO = (t.val + LO - x.val) / LO * LO + x.val := by
              have hdm := Nat.div_add_mod (t.val + LO - x.val) LO
              rw [Nat.mul_comm] at hdm; omega
            rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]
          have hd_ne : d ≠ s := by intro hEq; apply hxk; rw [← hx_back, hEq]
          exact hback_min t d (by omega) (hx_back.symm ▸ hx)
        have := Finset.card_le_card hsub; simp at this; omega
      by_cases ht'H : t' ∈ Hits
      · -- t' is a Hit! So backDist t' = 0, and k -> t' is a minimal segment of length s + 1!
        have hbd0 : backDist t' = 0 := by
          by_contra hne0
          have h0 := hback_min t' 0 (by omega)
          have : (⟨(t'.val + LO - 0) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = t' := by
            apply Fin.ext; simp [Nat.mod_eq_of_lt t'.isLt]
          exact h0 (this.symm ▸ ht'H)
        have hseg := hSegEven k (Finset.mem_filter.mp (hback_spec t).2).2 (s + 1) (by omega) hs_lt_LO
          (ht'_eq.symm ▸ (Finset.mem_filter.mp ht'H).2) (fun u hu1 hu2 => by
            intro hu_in
            have huH : (⟨(k.val + u) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) ∈ Hits :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_in⟩
            have hback_u : (⟨(t.val + LO - (s - u)) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) =
                ⟨(k.val + u) % LO, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp [k]
              have hs : s < LO := (hback_spec t).1
              rw [Nat.mod_add_mod]
              have : t.val + LO - (s - u) = t.val + LO - s + u := by omega
              rw [this]
            exact hback_min t (s - u) (by omega) (hback_u.symm ▸ huH))
        dsimp only [col]
        have heq_t' : (⟨(t'.val + LO - backDist t') % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = t' := by
          apply Fin.ext; dsimp; rw [hbd0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt t'.isLt]
        have hidx_eq : idxOf ⟨(t'.val + LO - backDist t') % LO, Nat.mod_lt _ (by omega)⟩
            (Finset.mem_filter.mp (hback_spec t').2).2 =
            idxOf ⟨(k.val + (s + 1)) % LO, Nat.mod_lt _ (by omega)⟩
            (ht'_eq.symm ▸ (Finset.mem_filter.mp ht'H).2) := by
          apply f.injective
          change f _ = f _
          rw [hidxOf _ _, hidxOf _ _]
          exact (congrArg g heq_t').trans (congrArg g ht'_eq).symm
        rw [hidx_eq, hbd0, Nat.add_zero]
        change _ = (((idxOf k (Finset.mem_filter.mp (hback_spec t).2).2).val + s) % 2 + 1) % 2
        omega
      · -- t' is NOT a Hit! So backDist t' = s + 1 and it resolves to the same k!
        have hbd_eq : backDist t' = s + 1 := by
          apply le_antisymm
          · refine Nat.find_min' (hexBack t') ⟨hs_lt_LO, ?_⟩
            have heq : (⟨(t'.val + LO - (s + 1)) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k := by
              apply Fin.ext; dsimp [t', k]
              have hs : s < LO := (hback_spec t).1
              have h1 : ((t.val + 1) % LO + LO - (s + 1)) % LO = (t.val + LO - s) % LO := by
                by_cases htl : t.val + 1 < LO
                · rw [Nat.mod_eq_of_lt htl]; congr 1; omega
                · have hte : t.val + 1 = LO := by omega
                  rw [hte, Nat.mod_self, Nat.zero_add]
                  have : t.val + LO - s = (LO - (s + 1)) + LO := by omega
                  rw [this, Nat.add_mod_right]
              exact h1
            exact heq.symm ▸ (hback_spec t).2
          · by_contra hlt
            have hlt' : backDist t' ≤ s := by omega
            have h0 : 0 < backDist t' := by
              by_contra h0; apply ht'H
              have heq : (⟨(t'.val + LO - backDist t') % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = t' := by
                apply Fin.ext; dsimp; rw [show backDist t' = 0 by omega, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt t'.isLt]
              exact heq ▸ (hback_spec t').2
            have heq : (⟨(t.val + LO - (backDist t' - 1)) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) =
                ⟨(t'.val + LO - backDist t') % LO, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext
              change (t.val + LO - (backDist t' - 1)) % LO = ((t.val + 1) % LO + LO - backDist t') % LO
              have hbd_lt : backDist t' < LO := (hback_spec t').1
              by_cases htl : t.val + 1 < LO
              · rw [Nat.mod_eq_of_lt htl]; congr 1; omega
              · have hte : t.val + 1 = LO := by omega
                rw [hte, Nat.mod_self, Nat.zero_add]
                have : t.val + LO - (backDist t' - 1) = (LO - backDist t') + LO := by omega
                rw [this, Nat.add_mod_right]
            exact hback_min t (backDist t' - 1) (by omega) (heq.symm ▸ (hback_spec t').2)
        dsimp only [col]
        have hk_eq : (⟨(t'.val + LO - backDist t') % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k := by
          apply Fin.ext; dsimp [t', k]; rw [hbd_eq]
          have hs : s < LO := (hback_spec t).1
          by_cases htl : t.val + 1 < LO
          · rw [Nat.mod_eq_of_lt htl]; congr 1; omega
          · have hte : t.val + 1 = LO := by omega
            rw [hte, Nat.mod_self, Nat.zero_add]
            have : t.val + LO - s = (LO - (s + 1)) + LO := by omega
            rw [this, Nat.add_mod_right]
        have hidx_eq : idxOf ⟨(t'.val + LO - backDist t') % LO, Nat.mod_lt _ (by omega)⟩
            (Finset.mem_filter.mp (hback_spec t').2).2 =
            idxOf k (Finset.mem_filter.mp (hback_spec t).2).2 := by
          apply f.injective
          change f _ = f _
          rw [hidxOf _ _, hidxOf _ _]
          exact congrArg g hk_eq
        rw [hidx_eq, hbd_eq]
        change _ = (((idxOf k (Finset.mem_filter.mp (hback_spec t).2).2).val + s) % 2 + 1) % 2
        omega
    -- Walk around O of odd length LO: col(0) = col(LO % LO) = (col(0) + LO) % 2 != col(0)! Contradiction!
    have hwalk_col : ∀ n : ℕ, col ⟨n % LO, Nat.mod_lt _ (by omega)⟩ = (col ⟨0, by omega⟩ + n) % 2 := by
      intro n; induction n with
      | zero => simp [col]
      | succ n ih =>
        have hst := hstep_ne ⟨n % LO, Nat.mod_lt _ (by omega)⟩
        have heq : (⟨((n % LO) + 1) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) =
            ⟨(n + 1) % LO, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
        rw [heq] at hst; rw [hst, ih]; omega
    have hcontra := hwalk_col LO
    simp only [Nat.mod_self] at hcontra
    rcases hLOodd with ⟨m, hm⟩; omega
  -- Case 2: Iset.card = 1
  · by_cases hI1 : Iset.card = 1
    · obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hI1
      have hv0I : v0 ∈ Iset := by rw [hv0_eq]; exact Finset.mem_singleton_self v0
      have hv0O : v0 ∈ Oset := (Finset.mem_inter.mp hv0I).1
      have hv0C : v0 ∈ Cset := (Finset.mem_inter.mp hv0I).2
      obtain ⟨k0, _, hk0⟩ := Finset.mem_image.mp hv0O
      obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hv0C
      -- Pick a shortest path in G - v0 from (Oset \ {v0}) to (Cset \ {v0})!
      let A : Finset ↑({x : V | x ≠ v0}) := Finset.univ.filter (fun x => x.1 ∈ Oset)
      let B : Finset ↑({x : V | x ≠ v0}) := Finset.univ.filter (fun x => x.1 ∈ Cset)
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        have hxI : x.1 ∈ Iset := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hxA).2, (Finset.mem_filter.mp hxB).2⟩
        rw [hv0_eq, Finset.mem_singleton] at hxI; exact x.2 hxI
      have hAne : A.Nonempty := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (Oset.erase v0).card by rw [Finset.card_erase_of_mem hv0O]; omega)
        exact ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩⟩
      have hBne : B.Nonempty := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (Cset.erase v0).card by rw [Finset.card_erase_of_mem hv0C]; omega)
        exact ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩⟩
      obtain ⟨a0, ha0⟩ := hAne; obtain ⟨b0, hb0⟩ := hBne
      obtain ⟨w0⟩ := (h2c.2 v0).preconnected a0 b0
      let p0 := w0.toPath
      obtain ⟨q0, hq0inj, hq0_0, hq0_l, hq0adj⟩ := exists_fin_of_hasPath ⟨p0.1, p0.2, rfl⟩
      obtain ⟨lq, qq, hlq1, hqqinj, hqqadj, hqqA, hqqB, hqqint, _⟩ :=
        trim_path_AB hdisjAB q0 hq0inj hq0adj (hq0_0.symm ▸ ha0) (hq0_l.symm ▸ hb0)
      obtain ⟨k1, _, hk1⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hqqA).2
      obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hqqB).2
      have hk1ne : k1 ≠ k0 := fun h => (qq 0).2 (by rw [← hk1, h, hk0])
      have hj0ne : j0 ≠ i0 := fun h => (qq (Fin.last lq)).2 (by rw [← hj0, h, hi0])
      set a := (k1.val + LO - k0.val) % LO
      have ha_lt : a < LO := Nat.mod_lt _ (by omega)
      have hk1_eq : k1 = ⟨(k0.val + a) % LO, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [a]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : k0.val + (k1.val + LO - k0.val) = k1.val + LO),
            Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
      have ha1 : 1 ≤ a := by
        by_contra h0; apply hk1ne; rw [hk1_eq]; apply Fin.ext; simp [show a = 0 by omega, Nat.mod_eq_of_lt k0.isLt]
      -- Helper: concatenate any simple arc on O from g k0 = f i0 to g k1 of length `la` with `qq`!
      have hconcat : ∀ (la : ℕ) (arc : Fin (la + 1) → V),
          1 ≤ la → Function.Injective arc → (∀ t : Fin la, G.Adj (arc t.castSucc) (arc t.succ)) →
          arc 0 = f i0 → arc (Fin.last la) = (qq 0).1 →
          (∀ t : Fin (la + 1), arc t ∈ Oset) →
          (∀ t : Fin (la + 1), 0 < t.val → arc t ≠ f i0) →
          Odd ((la + lq) + (j0.val + 2 * r - i0.val) % (2 * r)) →
          ∃ (p : ℕ) (i j : Fin (2 * r)) (q : Fin (p + 1) → V),
            1 ≤ p ∧ i ≠ j ∧ Function.Injective q ∧
            (∀ t : Fin p, G.Adj (q t.castSucc) (q t.succ)) ∧
            q 0 = f i ∧ q (Fin.last p) = f j ∧
            (∀ t : Fin (p + 1), 0 < t.val → t.val < p → q t ∉ Set.range f) ∧
            Odd (p + (j.val + 2 * r - i.val) % (2 * r)) := by
        intro la arc hla harcinj harcadj harc0 harcl harcO harcne0 hodd_tot
        let q : Fin (la + lq + 1) → V := fun t =>
          if h : t.val ≤ la then arc ⟨t.val, by omega⟩
          else (qq ⟨t.val - la, by omega⟩).1
        refine ⟨la + lq, i0, j0, q, by omega, hj0ne.symm, ?_, ?_, ?_, ?_, ?_, hodd_tot⟩
        · intro t1 t2 hEq; dsimp only [q] at hEq
          split_ifs at hEq with h1 h2 h2
          · exact Fin.ext (Fin.mk.inj (harcinj hEq))
          · by_cases ht2l : t2.val - la = lq
            · have hqend : (qq ⟨t2.val - la, by omega⟩).1 = f j0 := by
                have : (⟨t2.val - la, by omega⟩ : Fin (lq + 1)) = Fin.last lq := Fin.ext (by dsimp; omega)
                rw [this, ← hj0]
              rw [hqend] at hEq
              have hI : f j0 ∈ Iset := Finset.mem_inter.mpr ⟨hEq ▸ harcO _, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩⟩
              rw [hv0_eq, Finset.mem_singleton] at hI
              exact False.elim (hj0ne (f.injective (hI.trans hi0.symm)))
            · have hnotO := (hqqint ⟨t2.val - la, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
              exact False.elim (hnotO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ harcO _⟩))
          · by_cases ht1l : t1.val - la = lq
            · have hqend : (qq ⟨t1.val - la, by omega⟩).1 = f j0 := by
                have : (⟨t1.val - la, by omega⟩ : Fin (lq + 1)) = Fin.last lq := Fin.ext (by dsimp; omega)
                rw [this, ← hj0]
              rw [hqend] at hEq
              have hI : f j0 ∈ Iset := Finset.mem_inter.mpr ⟨hEq.symm ▸ harcO _, Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩⟩
              rw [hv0_eq, Finset.mem_singleton] at hI
              exact False.elim (hj0ne (f.injective (hI.trans hi0.symm)))
            · have hnotO := (hqqint ⟨t1.val - la, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1
              exact False.elim (hnotO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm ▸ harcO _⟩))
          · have := Fin.mk.inj (hqqinj (Subtype.ext hEq)); exact Fin.ext (by omega)
        · intro t; dsimp only [q]
          by_cases hlt : t.val < la
          · simp only [Fin.val_castSucc, Fin.val_succ, show t.val ≤ la by omega, show t.val + 1 ≤ la by omega, ↓reduceDIte]
            exact harcadj ⟨t.val, hlt⟩
          · by_cases heq : t.val = la
            · simp only [Fin.val_castSucc, Fin.val_succ, show t.val ≤ la by omega, show ¬ (t.val + 1 ≤ la) by omega, ↓reduceDIte]
              have e1 : arc ⟨t.val, by omega⟩ = (qq 0).1 := by
                rw [show (⟨t.val, by omega⟩ : Fin (la + 1)) = Fin.last la from Fin.ext (by simp [heq]), harcl]
              rw [e1]
              have hst := hqqadj ⟨0, by omega⟩
              have e2 : (⟨0, by omega⟩ : Fin lq).succ = ⟨t.val + 1 - la, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← e2]; exact hst
            · simp only [Fin.val_castSucc, Fin.val_succ, show ¬ t.val ≤ la by omega, show ¬ (t.val + 1 ≤ la) by omega, ↓reduceDIte]
              have hst := hqqadj ⟨t.val - la, by omega⟩
              have e1 : (⟨t.val - la, by omega⟩ : Fin lq).castSucc = ⟨t.val - la, by omega⟩ := rfl
              have e2 : (⟨t.val - la, by omega⟩ : Fin lq).succ = ⟨t.val + 1 - la, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← e1, ← e2]; exact hst
        · dsimp only [q]; simp [harc0]
        · dsimp only [q]; simp only [Fin.val_last, show ¬ (la + lq ≤ la) by omega, ↓reduceDIte]
          have : (⟨la + lq - la, by omega⟩ : Fin (lq + 1)) = Fin.last lq := Fin.ext (by dsimp; omega)
          rw [this, ← hj0]
        · intro t ht1 ht2 hmemC; dsimp only [q] at hmemC
          split_ifs at hmemC with hle
          · have hI : arc ⟨t.val, by omega⟩ ∈ Iset := Finset.mem_inter.mpr ⟨harcO _, (hmemC_iff _).mpr hmemC⟩
            rw [hv0_eq, Finset.mem_singleton] at hI
            exact harcne0 ⟨t.val, by omega⟩ (by dsimp; omega) (hI.trans hi0.symm)
          · have hnotC := (hqqint ⟨t.val - la, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2
            exact hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemC_iff _).mpr hmemC⟩)
      -- Pick whichever of the two arcs of O (length `a` vs length `LO - a`) gives an ODD sum!
      rcases Nat.even_or_odd (a + lq + (j0.val + 2 * r - i0.val) % (2 * r)) with ⟨m, hm⟩ | hodd1
      · have hodd2 : Odd ((LO - a) + lq + (j0.val + 2 * r - i0.val) % (2 * r)) := by
          rcases hLOodd with ⟨k, hk⟩; exact ⟨k + m - a, by omega⟩
        let arc2 := revPath (cycleArc g k1 (LO - a) (by omega))
        refine hconcat (LO - a) arc2 (by omega) (revPath_injective (cycleArc_inj g k1 (LO - a) (by omega)))
          (revPath_adj (cycleArc_adj hLO3 g k1 (LO - a))) ?_ ?_ ?_ ?_ hodd2
        · dsimp only [arc2]; rw [revPath_zero]; dsimp [cycleArc]
          have heq : (⟨(k1.val + (LO - a)) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k0 := by
            apply Fin.ext; dsimp; rw [congrArg Fin.val hk1_eq]; dsimp
            rw [Nat.mod_add_mod, (by omega : k0.val + a + (LO - a) = k0.val + LO), Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
          rw [heq, hk0, hi0]
        · dsimp only [arc2]; rw [revPath_last]; dsimp [cycleArc]
          have heq : (⟨k1.val % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k1 := Fin.ext (Nat.mod_eq_of_lt k1.isLt)
          rw [heq, hk1]
        · intro t; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · intro t htpos hEq
          have hgeq : g ⟨(k1.val + (LO - a - t.val)) % LO, Nat.mod_lt _ (by omega)⟩ = g k0 := by
            dsimp only [arc2, revPath, cycleArc] at hEq
            have hrv : (⟨(k1.val + (LO - a - t.val)) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) =
                ⟨(k1.val + t.rev.val) % LO, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [Fin.val_rev])
            rw [hrv]; exact hEq.trans (hi0.trans hk0.symm)
          have hmod := congrArg Fin.val (g.injective hgeq)
          dsimp at hmod
          rw [congrArg Fin.val hk1_eq] at hmod; dsimp at hmod
          rw [Nat.mod_add_mod] at hmod
          have hmod' : (k0.val + (a + (LO - a - t.val))) % LO = (k0.val + 0) % LO := by
            simpa [Nat.add_assoc, Nat.mod_eq_of_lt k0.isLt] using hmod
          have hv := mod_add_cancel k0.isLt (by omega : a + (LO - a - t.val) < LO) (by omega : 0 < LO) hmod'
          omega
      · refine hconcat a (cycleArc g k0 a (by omega)) ha1 (cycleArc_inj g k0 a ha_lt) (cycleArc_adj hLO3 g k0 a) ?_ ?_ ?_ ?_ hodd1
        · dsimp [cycleArc]
          have heq : (⟨k0.val % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k0 := Fin.ext (Nat.mod_eq_of_lt k0.isLt)
          rw [heq, hk0, hi0]
        · dsimp [cycleArc]; rw [← hk1_eq, hk1]
        · intro t; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · intro t htpos hEq
          have hgeq : g ⟨(k0.val + t.val) % LO, Nat.mod_lt _ (by omega)⟩ = g k0 := by
            dsimp only [cycleArc] at hEq
            exact hEq.trans (hi0.trans hk0.symm)
          have hmod := congrArg Fin.val (g.injective hgeq)
          have hmod' : (k0.val + t.val) % LO = (k0.val + 0) % LO := by simpa [Nat.mod_eq_of_lt k0.isLt] using hmod
          have hv := mod_add_cancel k0.isLt (by omega : t.val < LO) (by omega : 0 < LO) hmod'
          omega
    -- Case 3: Iset.card = 0 (Disjoint Oset Cset) => apply exists_two_disjoint_paths!
    · have hdisjOC : Disjoint Oset Cset :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (show (Oset ∩ Cset).card = 0 by change Iset.card = 0; omega))
      obtain ⟨l1, l2, q1, q2, hl1, hl2, hq1inj, hq2inj, hq1adj, hq2adj,
              hq1O, hq1C, hq2O, hq2C, hq1int, hq2int, hdisj12⟩ :=
        exists_two_disjoint_paths G h2c Oset Cset hdisjOC (by omega) (by omega)
      obtain ⟨k1, _, hk1⟩ := Finset.mem_image.mp hq1O
      obtain ⟨k2, _, hk2⟩ := Finset.mem_image.mp hq2O
      obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp hq1C
      obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp hq2C
      have hk12 : k1 ≠ k2 := fun h => hdisj12 0 0 (by rw [← hk1, h, hk2])
      have hi12 : i1 ≠ i2 := fun h => hdisj12 (Fin.last l1) (Fin.last l2) (by rw [← hi1, h, hi2])
      set a := (k2.val + LO - k1.val) % LO
      have ha_lt : a < LO := Nat.mod_lt _ (by omega)
      have hk2_eq : k2 = ⟨(k1.val + a) % LO, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [a]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : k1.val + (k2.val + LO - k1.val) = k2.val + LO),
            Nat.add_mod_right, Nat.mod_eq_of_lt k2.isLt]
      have ha1 : 1 ≤ a := by
        by_contra h0; apply hk12; rw [hk2_eq]; apply Fin.ext; simp [show a = 0 by omega, Nat.mod_eq_of_lt k1.isLt]
      -- Helper: concatenate q1.rev (length l1) + arc on O (length la) + q2 (length l2) into an odd C-ear!
      have hconcat3 : ∀ (la : ℕ) (arc : Fin (la + 1) → V),
          1 ≤ la → Function.Injective arc → (∀ t : Fin la, G.Adj (arc t.castSucc) (arc t.succ)) →
          arc 0 = q1 0 → arc (Fin.last la) = q2 0 →
          (∀ t : Fin (la + 1), arc t ∈ Oset) →
          Odd ((l1 + la + l2) + (i2.val + 2 * r - i1.val) % (2 * r)) →
          ∃ (p : ℕ) (i j : Fin (2 * r)) (q : Fin (p + 1) → V),
            1 ≤ p ∧ i ≠ j ∧ Function.Injective q ∧
            (∀ t : Fin p, G.Adj (q t.castSucc) (q t.succ)) ∧
            q 0 = f i ∧ q (Fin.last p) = f j ∧
            (∀ t : Fin (p + 1), 0 < t.val → t.val < p → q t ∉ Set.range f) ∧
            Odd (p + (j.val + 2 * r - i.val) % (2 * r)) := by
        intro la arc hla harcinj harcadj harc0 harcl harcO hodd_tot
        let q : Fin (l1 + la + l2 + 1) → V := fun t =>
          if h1 : t.val ≤ l1 then q1 ⟨l1 - t.val, by omega⟩
          else if h2 : t.val ≤ l1 + la then arc ⟨t.val - l1, by omega⟩
          else q2 ⟨t.val - (l1 + la), by omega⟩
        refine ⟨l1 + la + l2, i1, i2, q, by omega, hi12, ?_, ?_, ?_, ?_, ?_, hodd_tot⟩
        · intro t1 t2 hEq; dsimp only [q] at hEq
          split_ifs at hEq with a1 a2 b1 b2 b1' b2' b1'' b2''
          · have := Fin.mk.inj (hq1inj hEq); exact Fin.ext (by omega)
          · -- q1[l1 - t1] = arc[t2 - l1] (t2 > l1 => arc[t2 - l1] != q1 0!)
            by_cases ht1l1 : t1.val = l1
            · rw [show (⟨l1 - t1.val, by omega⟩ : Fin (l1 + 1)) = 0 from Fin.ext (by dsimp; omega), ← harc0] at hEq
              have := Fin.mk.inj (harcinj hEq); dsimp at this; omega
            · by_cases ht10 : t1.val = 0
              · have hC : q1 ⟨l1 - t1.val, by omega⟩ ∈ Cset := by
                  rw [show (⟨l1 - t1.val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 from Fin.ext (by dsimp; omega)]; exact hq1C
                exact False.elim (Finset.disjoint_left.mp hdisjOC (hEq ▸ harcO _) hC)
              · exact False.elim ((hq1int ⟨l1 - t1.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1 (hEq ▸ harcO _))
          · exact False.elim (hdisj12 _ _ hEq)
          · by_cases ht2l1 : t2.val = l1
            · rw [show (⟨l1 - t2.val, by omega⟩ : Fin (l1 + 1)) = 0 from Fin.ext (by dsimp; omega), ← harc0] at hEq
              have := Fin.mk.inj (harcinj hEq.symm); dsimp at this; omega
            · by_cases ht20 : t2.val = 0
              · have hC : q1 ⟨l1 - t2.val, by omega⟩ ∈ Cset := by
                  rw [show (⟨l1 - t2.val, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 from Fin.ext (by dsimp; omega)]; exact hq1C
                exact False.elim (Finset.disjoint_left.mp hdisjOC (hEq.symm ▸ harcO _) hC)
              · exact False.elim ((hq1int ⟨l1 - t2.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1 (hEq.symm ▸ harcO _))
          · have := Fin.mk.inj (harcinj hEq); exact Fin.ext (by omega)
          · -- arc[t1 - l1] = q2[t2 - (l1 + la)] (t2 > l1 + la)
            by_cases ht2end : t2.val = l1 + la + l2
            · have hC : q2 ⟨t2.val - (l1 + la), by omega⟩ ∈ Cset := by
                rw [show (⟨t2.val - (l1 + la), by omega⟩ : Fin (l2 + 1)) = Fin.last l2 from Fin.ext (by dsimp; omega)]; exact hq2C
              exact False.elim (Finset.disjoint_left.mp hdisjOC (hEq ▸ harcO _) hC)
            · exact False.elim ((hq2int ⟨t2.val - (l1 + la), by omega⟩ (by dsimp; omega) (by dsimp; omega)).1 (hEq ▸ harcO _))
          · exact False.elim (hdisj12 _ _ hEq.symm)
          · by_cases ht1end : t1.val = l1 + la + l2
            · have hC : q2 ⟨t1.val - (l1 + la), by omega⟩ ∈ Cset := by
                rw [show (⟨t1.val - (l1 + la), by omega⟩ : Fin (l2 + 1)) = Fin.last l2 from Fin.ext (by dsimp; omega)]; exact hq2C
              exact False.elim (Finset.disjoint_left.mp hdisjOC (hEq.symm ▸ harcO _) hC)
            · exact False.elim ((hq2int ⟨t1.val - (l1 + la), by omega⟩ (by dsimp; omega) (by dsimp; omega)).1 (hEq.symm ▸ harcO _))
          · have := Fin.mk.inj (hq2inj hEq); exact Fin.ext (by omega)
        · intro t; dsimp only [q]
          by_cases h1 : t.val < l1
          · simp only [Fin.val_castSucc, Fin.val_succ, show t.val ≤ l1 by omega, show t.val + 1 ≤ l1 by omega, ↓reduceDIte]
            have hst := hq1adj ⟨l1 - 1 - t.val, by omega⟩
            have e1 : (⟨l1 - 1 - t.val, by omega⟩ : Fin l1).succ = ⟨l1 - t.val, by omega⟩ := Fin.ext (by dsimp; omega)
            have e2 : (⟨l1 - 1 - t.val, by omega⟩ : Fin l1).castSucc = ⟨l1 - (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [e1, e2] at hst; exact hst.symm
          · by_cases h1e : t.val = l1
            · simp only [Fin.val_castSucc, Fin.val_succ, show t.val ≤ l1 by omega, show ¬ (t.val + 1 ≤ l1) by omega,
                         show t.val + 1 ≤ l1 + la by omega, ↓reduceDIte]
              rw [show (⟨l1 - t.val, by omega⟩ : Fin (l1 + 1)) = 0 from Fin.ext (by dsimp; omega), ← harc0]
              have hst := harcadj ⟨0, by omega⟩
              have e2 : (⟨0, by omega⟩ : Fin la).succ = ⟨t.val + 1 - l1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← e2]; exact hst
            · by_cases h2 : t.val < l1 + la
              · simp only [Fin.val_castSucc, Fin.val_succ, show ¬ t.val ≤ l1 by omega, show ¬ (t.val + 1 ≤ l1) by omega,
                           show t.val ≤ l1 + la by omega, show t.val + 1 ≤ l1 + la by omega, ↓reduceDIte]
                have hst := harcadj ⟨t.val - l1, by omega⟩
                have e1 : (⟨t.val - l1, by omega⟩ : Fin la).castSucc = ⟨t.val - l1, by omega⟩ := rfl
                have e2 : (⟨t.val - l1, by omega⟩ : Fin la).succ = ⟨t.val + 1 - l1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [← e1, ← e2]; exact hst
              · by_cases h2e : t.val = l1 + la
                · simp only [Fin.val_castSucc, Fin.val_succ, show ¬ t.val ≤ l1 by omega, show ¬ (t.val + 1 ≤ l1) by omega,
                             show t.val ≤ l1 + la by omega, show ¬ (t.val + 1 ≤ l1 + la) by omega, ↓reduceDIte]
                  rw [show (⟨t.val - l1, by omega⟩ : Fin (la + 1)) = Fin.last la from Fin.ext (by dsimp; omega), harcl]
                  have hst := hq2adj ⟨0, by omega⟩
                  have e2 : (⟨0, by omega⟩ : Fin l2).succ = ⟨t.val + 1 - (l1 + la), by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [← e2]; exact hst
                · simp only [Fin.val_castSucc, Fin.val_succ, show ¬ t.val ≤ l1 by omega, show ¬ (t.val + 1 ≤ l1) by omega,
                             show ¬ t.val ≤ l1 + la by omega, show ¬ (t.val + 1 ≤ l1 + la) by omega, ↓reduceDIte]
                  have hst := hq2adj ⟨t.val - (l1 + la), by omega⟩
                  have e1 : (⟨t.val - (l1 + la), by omega⟩ : Fin l2).castSucc = ⟨t.val - (l1 + la), by omega⟩ := rfl
                  have e2 : (⟨t.val - (l1 + la), by omega⟩ : Fin l2).succ = ⟨t.val + 1 - (l1 + la), by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [← e1, ← e2]; exact hst
        · dsimp only [q]; simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
          have : (⟨l1, by omega⟩ : Fin (l1 + 1)) = Fin.last l1 := Fin.ext rfl
          rw [this, ← hi1]
        · dsimp only [q]; simp only [Fin.val_last, show ¬ (l1 + la + l2 ≤ l1) by omega,
                                     show ¬ (l1 + la + l2 ≤ l1 + la) by omega, ↓reduceDIte]
          have : (⟨l1 + la + l2 - (l1 + la), by omega⟩ : Fin (l2 + 1)) = Fin.last l2 := Fin.ext (by dsimp; omega)
          rw [this, ← hi2]
        · intro t ht1 ht2 hmemC; dsimp only [q] at hmemC
          split_ifs at hmemC with h1 h2
          · by_cases ht1l1 : t.val = l1
            · rw [show (⟨l1 - t.val, by omega⟩ : Fin (l1 + 1)) = 0 from Fin.ext (by dsimp; omega)] at hmemC
              exact Finset.disjoint_left.mp hdisjOC hq1O ((hmemC_iff _).mpr hmemC)
            · exact (hq1int ⟨l1 - t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2 ((hmemC_iff _).mpr hmemC)
          · exact Finset.disjoint_left.mp hdisjOC (harcO _) ((hmemC_iff _).mpr hmemC)
          · exact (hq2int ⟨t.val - (l1 + la), by omega⟩ (by dsimp; omega) (by dsimp; omega)).2 ((hmemC_iff _).mpr hmemC)
      rcases Nat.even_or_odd ((l1 + a + l2) + (i2.val + 2 * r - i1.val) % (2 * r)) with ⟨m, hm⟩ | hodd1
      · have hodd2 : Odd ((l1 + (LO - a) + l2) + (i2.val + 2 * r - i1.val) % (2 * r)) := by
          rcases hLOodd with ⟨k, hk⟩; exact ⟨k + m - a, by omega⟩
        let arc2 := revPath (cycleArc g k2 (LO - a) (by omega))
        refine hconcat3 (LO - a) arc2 (by omega) (revPath_injective (cycleArc_inj g k2 (LO - a) (by omega)))
          (revPath_adj (cycleArc_adj hLO3 g k2 (LO - a))) ?_ ?_ (fun t => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hodd2
        · dsimp only [arc2]; rw [revPath_zero]; dsimp [cycleArc]
          have heq : (⟨(k2.val + (LO - a)) % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k1 := by
            apply Fin.ext; dsimp; rw [congrArg Fin.val hk2_eq]; dsimp
            rw [Nat.mod_add_mod, (by omega : k1.val + a + (LO - a) = k1.val + LO), Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
          rw [heq, hk1]
        · dsimp only [arc2]; rw [revPath_last]; dsimp [cycleArc]
          have heq : (⟨k2.val % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k2 := Fin.ext (Nat.mod_eq_of_lt k2.isLt)
          rw [heq, hk2]
      · refine hconcat3 a (cycleArc g k1 a (by omega)) ha1 (cycleArc_inj g k1 a ha_lt) (cycleArc_adj hLO3 g k1 a) ?_ ?_
          (fun t => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) hodd1
        · dsimp [cycleArc]
          have heq : (⟨k1.val % LO, Nat.mod_lt _ (by omega)⟩ : Fin LO) = k1 := Fin.ext (Nat.mod_eq_of_lt k1.isLt)
          rw [heq, hk1]
        · dsimp [cycleArc]; rw [← hk2_eq, hk2]

/-- **Odd-Ear Parity Miracle:** In any 2-connected non-bipartite graph `G` with NO odd cycle `>= 9`:
1. No even cycle of length `>= 14` exists (`r <= 6`);
2. Any `C_{10}` or `C_{12}` forces `cycleGraph 7 ⊑ G`;
3. Any `C_{12}` has a diametral chord `(i, i + 6)` (splitting `C_{12}` into TWO `C_7`s!). -/
theorem nonbip_even_cycle_no_odd_ge9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G) (hnb : ¬ G.IsBipartite)
    (hnoOdd : ∀ c : ℕ, 9 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G))
    {r : ℕ} (hr5 : 5 ≤ r) (f : Copy (cycleGraph (2 * r)) G) :
    r ≤ 6 ∧ cycleGraph 7 ⊑ G ∧
    (r = 6 → ∃ i : Fin (2 * r), G.Adj (f i) (f ⟨(i.val + 6) % (2 * r), Nat.mod_lt _ (by omega)⟩)) := by
  obtain ⟨p, i, j, q, hp1, hij, hqinj, hqadj, hq0, hql, hqint, hodd⟩ :=
    odd_ear_of_nonbip_even_cycle G h2c hnb (by omega) f
  obtain ⟨hc1, hc2⟩ := cycles_of_odd_ear (by omega) hp1 f i j hij q hqinj hqadj hq0 hql hqint hodd
  set d := (j.val + 2 * r - i.val) % (2 * r)
  have hd_lt : d < 2 * r := Nat.mod_lt _ (by omega)
  have hodd2 : Odd (p + (2 * r - d)) := by rcases hodd with ⟨m, hm⟩; exact ⟨m + r - d, by omega⟩
  have hle1 : p + d ≤ 7 := by
    by_contra hgt; exact hnoOdd (p + d) (by rcases hodd with ⟨m, hm⟩; omega) hodd hc1
  have hle2 : p + (2 * r - d) ≤ 7 := by
    by_contra hgt; exact hnoOdd (p + (2 * r - d)) (by rcases hodd2 with ⟨m, hm⟩; omega) hodd2 hc2
  have hr6 : r ≤ 6 := by omega
  have hc7 : cycleGraph 7 ⊑ G := by
    have hmax7 : p + d = 7 ∨ p + (2 * r - d) = 7 := by
      rcases hodd with ⟨m1, hm1⟩; rcases hodd2 with ⟨m2, hm2⟩; omega
    rcases hmax7 with h1 | h2
    · rwa [h1] at hc1
    · rwa [h2] at hc2
  refine ⟨hr6, hc7, fun hr_eq => ?_⟩
  have hp_eq : p = 1 := by omega
  have hd_eq : d = 6 := by omega
  have hj_eq : j = ⟨(i.val + 6) % (2 * r), Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext; dsimp [d] at hd_eq ⊢
    rw [← hd_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : i.val + (j.val + 2 * r - i.val) = j.val + 2 * r),
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hadj := hqadj ⟨0, by omega⟩
  have e0 : q (⟨0, by omega⟩ : Fin p).castSucc = f i := hq0
  have e1 : q (⟨0, by omega⟩ : Fin p).succ = f j := by
    have : (⟨0, by omega⟩ : Fin p).succ = Fin.last p := Fin.ext (by dsimp; omega)
    rw [this]; exact hql
  rw [e0, e1, hj_eq] at hadj
  exact ⟨i, hadj⟩

end N9OddEar

namespace N9Case1H3

open SimpleGraph GraphLib N9OddEar
open Classical

theorem case1_lge13_h3_main :
    ∀ (G : SimpleGraph (Fin 33)) (B : Finset (Fin 33)),
      (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce (B : Set (Fin 33))).induce {u | u ≠ v}).Connected) →
      ¬ (G.induce (B : Set (Fin 33))).IsBipartite →
      (∀ L : ℕ, 9 ≤ L → Odd L → ¬ (cycleGraph L ⊑ G.induce (B : Set (Fin 33)))) →
      (∀ r : ℕ, 7 ≤ r → ¬ (cycleGraph (2 * r) ⊑ G.induce (B : Set (Fin 33)))) ∧
      (cycleGraph 10 ⊑ G.induce (B : Set (Fin 33)) → cycleGraph 7 ⊑ G.induce (B : Set (Fin 33))) ∧
      (∀ f : Copy (cycleGraph 12) (G.induce (B : Set (Fin 33))),
        ∃ i : Fin 12, (G.induce (B : Set (Fin 33))).Adj (f i) (f ⟨(i.val + 6) % 12, by omega⟩)) := by
  intro G B h2c_sub hnb hnoOdd
  have h2c : IsTwoConnected (G.induce (B : Set (Fin 33))) := ⟨by simpa [Fintype.card_coe] using h2c_sub.1, h2c_sub.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr7 ⟨f⟩
    have hres := nonbip_even_cycle_no_odd_ge9 (G.induce (B : Set (Fin 33))) h2c hnb hnoOdd (by omega : 5 ≤ r) f
    omega
  · intro ⟨f⟩
    exact (nonbip_even_cycle_no_odd_ge9 (G.induce (B : Set (Fin 33))) h2c hnb hnoOdd (by omega : 5 ≤ 5) f).2.1
  · intro f
    exact (nonbip_even_cycle_no_odd_ge9 (G.induce (B : Set (Fin 33))) h2c hnb hnoOdd (by omega : 5 ≤ 6) f).2.2 rfl

end N9Case1H3

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := N9Case1H3.case1_lge13_h3_main
