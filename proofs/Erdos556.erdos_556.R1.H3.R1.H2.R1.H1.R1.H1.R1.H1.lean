import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H1_R1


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
# Leaf Proof for `n = 9`, `H1.R1.H1.R1.H1` (`K_13` Circumference Ramsey Bound)

Proves: given `hop_spanning_ok`, every graph `G : SimpleGraph (Fin 13)` satisfies
`∃ L ≥ 9, cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ`.

Architecture (~100% elementary, zero catalogues):
1. List-based cycle / clique-path / `K_{5,5}` builders.
2. `exists_C8_of_edges_ge39`: via `BlockCut + Kopylov` (`k = 8`), if `e(G) ≥ 39` and `Gᶜ` is
   `C_{≥9}`-free, then `C_8 ⊑ G`.
3. `C_8 + U` (`|U| = 5`):
   - `U_4 = ∅`: 15-line closure via `hop_spanning_ok(5, 8, 5)`.
   - `U_4` with opposite parities: 20-line closure via `Even × Odd` and `Gᶜ`-cliques.
   - `U_4` nonempty same parity (`|U_4| ∈ {1..5}`): `Gᶜ`-clique `K = U_4 ∪ Odd` + Shape-5.
-/

namespace N9Alpha13H1

open SimpleGraph Finset GraphLib
open Classical

/-! ### Section 1: List-Based Cycle, Clique-Path, and `K_{5,5}` Builders -/

private lemma cycle_of_fin_seq {V : Type*} {H : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (f : Fin L → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin L, H.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ H := by
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  have hab' : (a - b : Fin L) = 1 ∨ (b - a : Fin L) = 1 := by
    cases L with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ m => exact hab
  rcases hab' with h | h
  · have ha : a = b + 1 := by rw [add_comm, ← h, sub_add_cancel]
    rw [ha]; exact (hf_adj b).symm
  · have hb : b = a + 1 := by rw [add_comm, ← h, sub_add_cancel]
    rw [hb]; exact hf_adj a

private lemma cycle_of_list {V : Type*} {H : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L)
    (l : List V) (hlen : l.length = L) (hnodup : l.Nodup)
    (hchain : l.IsChain H.Adj)
    (hwrap : H.Adj (l.getLast (by intro h; simp [h] at hlen; omega))
                   (l.head (by intro h; simp [h] at hlen; omega))) :
    cycleGraph L ⊑ H := by
  have : NeZero L := ⟨by omega⟩
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  let f : Fin L → V := fun i => l[i.val]'(by omega)
  have hfinj : Function.Injective f := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  refine cycle_of_fin_seq hL3 f hfinj (fun i => ?_)
  have hiL := i.isLt
  by_cases hil : i.val = L - 1
  · have hi1 : (i + 1 : Fin L).val = 0 := by
      simp [Fin.val_add, hil, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 1 + 1 = L by omega]
    have hlast : f i = l.getLast hne := by
      rw [List.getLast_eq_getElem]; show l[i.val]'(by omega) = l[l.length - 1]'(by omega); congr 1; omega
    have hhead : f (i + 1) = l.head hne := by
      rw [List.head_eq_getElem]; show l[(i + 1 : Fin L).val]'(by omega) = l[0]'(by omega); congr 1
    rw [hlast, hhead]; exact hwrap
  · have hi1 : (i + 1 : Fin L).val = i.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : i.val + 1 < L)]
    have hstep := List.isChain_iff_getElem.mp hchain i.val (by omega)
    simpa only [f, hi1] using hstep

private lemma isChain_append_of_ne_nil {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) (hc1 : l1.IsChain R) (hc2 : l2.IsChain R)
    (hj : R (l1.getLast h1) (l2.head h2)) : (l1 ++ l2).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hc1, hc2, fun a ha b hb => ?_⟩
  rw [List.getLast?_eq_some_getLast h1] at ha
  rw [List.head?_eq_some_head h2] at hb
  cases ha; cases hb; exact hj

private lemma isChain_clique {V : Type*} {H : SimpleGraph V} {K : Finset V}
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v)
    (l : List V) (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ K) : l.IsChain H.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have h1 : l[i] ∈ K := hsub _ (List.getElem_mem _)
  have h2 : l[i + 1] ∈ K := hsub _ (List.getElem_mem _)
  have hne : l[i] ≠ l[i + 1] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  exact hK _ h1 _ h2 hne

private lemma clique_ham_path {V : Type*} [DecidableEq V] {H : SimpleGraph V} {K : Finset V}
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v)
    {u v : V} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v) :
    ∃ l : List V, l.length = K.card ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ K) ∧
      l.IsChain H.Adj ∧ ∃ (hne : l ≠ []), l.head hne = u ∧ l.getLast hne = v := by
  let M : Finset V := (K.erase u).erase v
  let lm : List V := M.toList
  have hlm_nd : lm.Nodup := Finset.nodup_toList M
  have hlm_mem : ∀ x, x ∈ lm ↔ x ∈ M := fun x => Finset.mem_toList
  have hu_nm : u ∉ lm := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ((hlm_mem u).mp h)).2).1 rfl
  have hv_nm : v ∉ lm := fun h => (Finset.mem_erase.mp ((hlm_mem v).mp h)).1 rfl
  let l : List V := u :: (lm ++ [v])
  have hlen : l.length = K.card := by
    have hv' : v ∈ K.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hmcard : lm.length = K.card - 2 := by
      dsimp only [lm, M]; rw [Finset.length_toList, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]; omega
    have hK2 : 2 ≤ K.card := by
      have hsub : ({u, v} : Finset V) ⊆ K := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub; rwa [Finset.card_pair huv] at this
    simp only [l, List.length_cons, List.length_append, List.length_nil]; omega
  have hnd : l.Nodup := by
    dsimp only [l]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨by simp [hu_nm, huv], hlm_nd, List.nodup_singleton v, fun a ha b hb hab => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; exact hv_nm (hab ▸ ha)
  have hmem : ∀ x, x ∈ l ↔ x ∈ K := by
    intro x; simp only [l, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hlm_mem, M, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, _, hx⟩ | rfl) <;> assumption
    · intro hx
      by_cases hxu : x = u; · exact Or.inl hxu
      · by_cases hxv : x = v; · exact Or.inr (Or.inr hxv)
        · exact Or.inr (Or.inl ⟨hxv, hxu, hx⟩)
  refine ⟨l, hlen, hnd, hmem, isChain_clique hK l hnd (fun x hx => (hmem x).mp hx),
    List.cons_ne_nil _ _, rfl, ?_⟩
  simp only [l, List.getLast_cons (List.append_ne_nil_of_right_ne_nil lm (List.cons_ne_nil v [])),
    List.getLast_append_singleton]

private lemma bip_C10_of_K55 {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B) (hA : 5 ≤ A.card) (hB : 5 ≤ B.card)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b) : cycleGraph 10 ⊑ H := by
  obtain ⟨A5, hA5sub, hA5c⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨B5, hB5sub, hB5c⟩ := Finset.exists_subset_card_eq hB
  have eA := A5.equivFinOfCardEq hA5c
  have eB := B5.equivFinOfCardEq hB5c
  let f : Fin 10 → V := fun i =>
    if h : i.val % 2 = 0 then (eA.symm ⟨i.val / 2, by have := i.isLt; omega⟩).1
    else (eB.symm ⟨i.val / 2, by have := i.isLt; omega⟩).1
  have hfinj : Function.Injective f := by
    intro x y hxy; dsimp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · have := congrArg Fin.val (eA.symm.injective (Subtype.ext hxy)); dsimp at this
      exact Fin.ext (by omega)
    · exact False.elim (Finset.disjoint_left.mp hdisj (hA5sub (eA.symm _).2) (hxy ▸ hB5sub (eB.symm _).2))
    · exact False.elim (Finset.disjoint_left.mp hdisj (hxy ▸ hA5sub (eA.symm _).2) (hB5sub (eB.symm _).2))
    · have := congrArg Fin.val (eB.symm.injective (Subtype.ext hxy)); dsimp at this
      exact Fin.ext (by omega)
  refine cycle_of_fin_seq (by omega) f hfinj (fun i => ?_)
  have hi := i.isLt
  have h1 : (i + 1 : Fin 10).val = (i.val + 1) % 10 := by
    rw [Fin.val_add]; simp
  dsimp only [f]
  by_cases he : i.val % 2 = 0
  · rw [dif_pos he, dif_neg (by rw [h1]; omega)]
    exact hAB _ (hA5sub (eA.symm _).2) _ (hB5sub (eB.symm _).2)
  · rw [dif_neg he, dif_pos (by rw [h1]; omega)]
    exact (hAB _ (hA5sub (eA.symm _).2) _ (hB5sub (eB.symm _).2)).symm

private lemma cycle9_of_clique_ge9 {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {K : Finset V} (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) (h9 : 9 ≤ K.card) :
    cycleGraph 9 ⊑ H := by
  obtain ⟨K9, hK9sub, hK9c⟩ := Finset.exists_subset_card_eq h9
  have eK := K9.equivFinOfCardEq hK9c
  refine cycle_of_fin_seq (by omega) (fun i => (eK.symm i).1)
    (fun _ _ h => eK.symm.injective (Subtype.ext h)) (fun i => ?_)
  apply hK _ (hK9sub (eK.symm i).2) _ (hK9sub (eK.symm (i + 1)).2)
  intro h; have h1 := eK.symm.injective (Subtype.ext h)
  have h2 := congrArg Fin.val h1; simp [Fin.val_add] at h2; have := i.isLt; omega

private lemma exists_two_mem {α : Type*} {S : Finset α} (h : 2 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v := Finset.one_lt_card.mp (by omega)

/-! ### Section 2: `BlockCut + Kopylov (k = 8)` Forces `C_8 ⊑ G` When `e(G) ≥ 39` -/

private def dpKop8 (n : ℕ) : ℕ :=
  match n with
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21
  | 8 => 22 | 9 => 24 | 10 => 27 | 11 => 31 | 12 => 36 | 13 => 42 | m => m * (m - 1) / 2

private lemma dpKop8_le_choose (n : ℕ) : dpKop8 n ≤ n * (n - 1) / 2 := by
  match n with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide
  | 7 => decide | 8 => decide | 9 => decide | 10 => decide | 11 => decide | 12 => decide | 13 => decide
  | n + 14 => simp [dpKop8]

private lemma dpKop8_mono : Monotone dpKop8 := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  match n with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide | 6 => decide
  | 7 => decide | 8 => decide | 9 => decide | 10 => decide | 11 => decide | 12 => decide | 13 => decide
  | n + 14 =>
    simp only [dpKop8, Nat.add_sub_cancel]
    have h : (n + 14) * (n + 13) ≤ (n + 15) * (n + 14) := by nlinarith
    exact Nat.div_le_div_right h

private lemma dpKop8_cut (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    dpKop8 a + dpKop8 b ≤ dpKop8 (a + b - 1) := by
  by_cases h13 : a + b - 1 ≤ 13
  · have ha' : a ≤ 12 := by omega
    have hb' : b ≤ 12 := by omega
    interval_cases a <;> interval_cases b <;> simp [dpKop8] at h13 ⊢
  · have hge14 : 14 ≤ a + b - 1 := by omega
    have hval : dpKop8 (a + b - 1) = (a + b - 1) * (a + b - 2) / 2 := by
      obtain ⟨k, hk⟩ : ∃ k, a + b - 1 = k + 14 := ⟨a + b - 15, by omega⟩
      rw [hk, show a + b - 2 = k + 13 by omega]; simp [dpKop8]
    rw [hval]
    have h1 := dpKop8_le_choose a; have h2 := dpKop8_le_choose b
    have hmul : a * (a - 1) + b * (b - 1) ≤ (a + b - 1) * (a + b - 2) := by
      have ha1 : a = (a - 1) + 1 := by omega
      have hb1 : b = (b - 1) + 1 := by omega
      have hsum1 : a + b - 1 = (a - 1) + (b - 1) + 1 := by omega
      have hsum2 : a + b - 2 = (a - 1) + (b - 1) := by omega
      rw [hsum1, hsum2]; nlinarith
    have hdiv : a * (a - 1) / 2 + b * (b - 1) / 2 ≤ (a * (a - 1) + b * (b - 1)) / 2 := by omega
    exact le_trans (Nat.add_le_add h1 h2) (le_trans hdiv (Nat.div_le_div_right hmul))

private lemma card_edgeFinset_le_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  have h := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v : V, G.degree v ≤ Fintype.card V * (Fintype.card V - 1) := by
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
          Finset.sum_le_sum (fun v _ => by have := G.degree_lt_card_verts v; omega)
      _ = Fintype.card V * (Fintype.card V - 1) := by simp
  omega

private lemma edges_le_dpKop8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn1 : 1 ≤ Fintype.card V)
    (hno8 : ∀ c : ℕ, 8 ≤ c → ¬ (cycleGraph c ⊑ G)) :
    G.edgeFinset.card ≤ dpKop8 (Fintype.card V) := by
  refine block_cut_dp_bound G hn1 dpKop8 dpKop8_mono (by decide) dpKop8_cut (fun S h2c => ?_)
  have hcS : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  by_cases hle7 : S.card ≤ 7
  · have htriv := card_edgeFinset_le_choose (G.induce (S : Set V))
    rw [hcS] at htriv
    have hEq : dpKop8 S.card = S.card * (S.card - 1) / 2 := by interval_cases S.card <;> decide
    rw [hEq]; convert htriv
  · have hnoS : ∀ c : ℕ, 8 ≤ c → ¬ (cycleGraph c ⊑ G.induce (S : Set V)) := fun c hc ⟨f⟩ =>
      hno8 c hc ⟨⟨⟨fun x => (f x).1, fun {_ _} hab => f.toHom.map_rel hab⟩,
        fun _ _ h => f.injective (Subtype.ext h)⟩⟩
    have hkop := kopylov_circumference (G.induce (S : Set V)) h2c (by omega : 5 ≤ 8) (by rw [hcS]; omega) hnoS
    rw [hcS] at hkop
    have hle_dp : ∀ m : ℕ, 8 ≤ m → max (kopFn m 8 2) (kopFn m 8 ((8 - 1) / 2)) ≤ dpKop8 m := by
      intro m hm8
      by_cases hm13 : m ≤ 13
      · interval_cases m <;> decide
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 14 := ⟨m - 14, by omega⟩
        have hval : dpKop8 (k + 14) = (k + 14) * (k + 13) / 2 := by simp [dpKop8]
        rw [hval]
        simp only [kopFn, max_le_iff]
        constructor
        · have h1 : 2 * (15 + 2 * (k + 14 - 6)) ≤ (k + 14) * (k + 13) := by
            have : k + 14 - 6 = k + 8 := by omega
            rw [this]; nlinarith
          change 15 + 2 * (k + 14 - 6) ≤ (k + 14) * (k + 13) / 2; omega
        · have h2 : 2 * (10 + 3 * (k + 14 - 5)) ≤ (k + 14) * (k + 13) := by
            have : k + 14 - 5 = k + 9 := by omega
            rw [this]; nlinarith
          change 10 + 3 * (k + 14 - 5) ≤ (k + 14) * (k + 13) / 2; omega
    exact le_trans (by convert hkop) (hle_dp S.card (by omega))

private lemma card_edges_split_disj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.edgeFinset.card ≤ (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges
  have h3 := (G.induce (B : Set V)).sum_degrees_eq_twice_card_edges
  have hdeg_eq : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) →
      ∑ v ∈ S, G.degree v = ∑ x : (S : Set V), (G.induce (S : Set V)).degree x := by
    intro S hno
    rw [← Finset.sum_attach S (fun v => G.degree v)]
    refine Finset.sum_bij (fun x _ => (⟨x.1, x.2⟩ : (S : Set V))) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
      (fun y _ => ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩) (fun x _ => ?_)
    simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    refine Finset.card_bij (fun y hy => ⟨y, by
        by_contra hny; exact hno x.1 x.2 y hny (by simpa [SimpleGraph.mem_neighborSet] using hy)⟩)
      (fun y hy => by simpa [SimpleGraph.mem_neighborSet] using hy)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun y hy => ⟨y.1, by simpa [SimpleGraph.mem_neighborSet] using hy, rfl⟩)
  have hA_no : ∀ u ∈ A, ∀ v ∉ A, ¬ G.Adj u v := fun u hu v hnv => by
    have hvB : v ∈ B := by
      have := hcov ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp this with h | h; exact False.elim (hnv h); exact h
    exact hnoAB u hu v hvB
  have hB_no : ∀ u ∈ B, ∀ v ∉ B, ¬ G.Adj u v := fun u hu v hnv => by
    have hvA : v ∈ A := by
      have := hcov ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp this with h | h; exact h; exact False.elim (hnv h)
    exact fun hadj => hnoAB v hvA u hu hadj.symm
  have htot : ∑ v : V, G.degree v = (∑ v ∈ A, G.degree v) + (∑ v ∈ B, G.degree v) := by
    rw [← hcov, Finset.sum_union hdisj]
  rw [hdeg_eq A hA_no, hdeg_eq B hB_no, h2, h3] at htot
  omega

private lemma card_edges_split_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v0 : V) (A B : Finset V)
    (hvA : v0 ∉ A) (hvB : v0 ∉ B) (hdisj : Disjoint A B)
    (hcov : insert v0 (A ∪ B) = Finset.univ)
    (hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.edgeFinset.card ≤
      (G.induce ((insert v0 A : Finset V) : Set V)).edgeFinset.card +
      (G.induce ((insert v0 B : Finset V) : Set V)).edgeFinset.card := by
  let Av := insert v0 A
  let Bv := insert v0 B
  have hsub : G.edgeFinset ⊆
      (G.induce (Av : Set V)).edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ ∪
      (G.induce (Bv : Set V)).edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    intro e he
    rcases e with ⟨u, w⟩
    have hadj : G.Adj u w := SimpleGraph.mem_edgeFinset.mp he
    have hmem_all : ∀ x : V, x = v0 ∨ x ∈ A ∨ x ∈ B := fun x => by
      have := hcov ▸ Finset.mem_univ x
      rcases Finset.mem_insert.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_union.mp h)
    have hinAv : u ∈ Av ∧ w ∈ Av → s(u, w) ∈ (G.induce (Av : Set V)).edgeFinset.map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := fun ⟨hu, hw⟩ =>
      Finset.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨w, hw⟩), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
    have hinBv : u ∈ Bv ∧ w ∈ Bv → s(u, w) ∈ (G.induce (Bv : Set V)).edgeFinset.map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := fun ⟨hu, hw⟩ =>
      Finset.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨w, hw⟩), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
    rcases hmem_all u with rfl | huA | huB <;> rcases hmem_all w with rfl | hwA | hwB
    · exact False.elim (G.loopless.irrefl _ hadj)
    · exact Finset.mem_union_left _ (hinAv ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hwA⟩)
    · exact Finset.mem_union_right _ (hinBv ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hwB⟩)
    · exact Finset.mem_union_left _ (hinAv ⟨Finset.mem_insert_of_mem huA, Finset.mem_insert_self _ _⟩)
    · exact Finset.mem_union_left _ (hinAv ⟨Finset.mem_insert_of_mem huA, Finset.mem_insert_of_mem hwA⟩)
    · exact False.elim (hnoAB u huA w hwB hadj)
    · exact Finset.mem_union_right _ (hinBv ⟨Finset.mem_insert_of_mem huB, Finset.mem_insert_self _ _⟩)
    · exact False.elim (hnoAB w hwA u huB hadj.symm)
    · exact Finset.mem_union_right _ (hinBv ⟨Finset.mem_insert_of_mem huB, Finset.mem_insert_of_mem hwB⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_map, Finset.card_map] at h1
  exact h1

private lemma exists_C8_of_edges_ge39 (G : SimpleGraph (Fin 13))
    (he39 : 39 ≤ G.edgeFinset.card)
    (hno9G : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ G))
    (hno9Gc : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ Gᶜ)) :
    cycleGraph 8 ⊑ G := by
  by_contra hno8
  have hno8all : ∀ c : ℕ, 8 ≤ c → ¬ (cycleGraph c ⊑ G) := fun c hc => by
    by_cases h9 : 9 ≤ c; exact hno9G c h9
    have : c = 8 := by omega
    subst this; exact hno8
  have hnot2c : ¬ IsTwoConnected G := by
    intro h2c
    have hkop := kopylov_circumference G h2c (by omega : 5 ≤ 8) (by simp) hno8all
    simp only [Fintype.card_fin] at hkop
    have hval : max (kopFn 13 8 2) (kopFn 13 8 ((8 - 1) / 2)) = 34 := by decide
    rw [hval] at hkop; omega
  have hnot2c' : ¬ ∀ v : Fin 13, (G.induce {u : Fin 13 | u ≠ v}).Connected :=
    fun h => hnot2c ⟨by simp, h⟩
  by_cases hconn : G.Connected
  · push Not at hnot2c'
    obtain ⟨v0, hdisc⟩ := hnot2c'
    let H := G.induce {u : Fin 13 | u ≠ v0}
    have hne_sub : Nonempty {u : Fin 13 // u ∈ {u : Fin 13 | u ≠ v0}} :=
      ⟨⟨if v0 = 0 then 1 else 0, by split_ifs with h <;> (intro h'; subst h'; simp_all)⟩⟩
    have hnotpre : ¬ H.Preconnected := fun hp => hdisc ⟨hp⟩
    unfold SimpleGraph.Preconnected at hnotpre; push Not at hnotpre
    obtain ⟨u1, u2, hnr⟩ := hnotpre
    let A : Finset (Fin 13) := (Finset.univ.erase v0).filter (fun x =>
      if h : x ≠ v0 then H.Reachable u1 ⟨x, h⟩ else False)
    let B : Finset (Fin 13) := (Finset.univ.erase v0) \ A
    have hvA : v0 ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hvB : v0 ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hcov : insert v0 (A ∪ B) = Finset.univ := by
      rw [Finset.union_sdiff_of_subset (Finset.filter_subset _ _), Finset.insert_erase (Finset.mem_univ v0)]
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u1.1, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨u1.2, Finset.mem_univ _⟩, by
        have hu1 : u1.1 ≠ v0 := u1.2
        rw [dif_pos hu1]⟩⟩
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨u2.1, Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨u2.2, Finset.mem_univ _⟩, fun h => by
        have hu2 : u2.1 ≠ v0 := u2.2
        have hr := (Finset.mem_filter.mp h).2; rw [dif_pos hu2] at hr; exact hnr hr⟩⟩
    have hsum12 : A.card + B.card = 12 := by
      have := congrArg Finset.card hcov
      rw [Finset.card_insert_of_notMem (by simp [hvA, hvB]), Finset.card_union_of_disjoint hdisj,
          Finset.card_univ, Fintype.card_fin] at this; omega
    have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb hadj
      have ha' : a ≠ v0 := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
      have hb' : b ≠ v0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
      have hra := (Finset.mem_filter.mp ha).2; rw [dif_pos ha'] at hra
      have hrb : H.Reachable u1 ⟨b, hb'⟩ := hra.trans (SimpleGraph.Adj.reachable hadj)
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, by rw [dif_pos hb']; exact hrb⟩)
    by_cases h55 : 5 ≤ A.card ∧ 5 ≤ B.card
    · exact hno9Gc 10 (by omega) (bip_C10_of_K55 hdisj h55.1 h55.2 (fun a ha b hb =>
        ⟨fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb), hnoAB a ha b hb⟩))
    · have hsp := card_edges_split_cut G v0 A B hvA hvB hdisj hcov hnoAB
      have hnoA : ∀ c, 8 ≤ c → ¬ (cycleGraph c ⊑ G.induce ((insert v0 A : Finset (Fin 13)) : Set (Fin 13))) :=
        fun c hc ⟨f⟩ => hno8all c hc ⟨⟨⟨fun x => (f x).1, fun {_ _} hab => f.toHom.map_rel hab⟩,
          fun _ _ h => f.injective (Subtype.ext h)⟩⟩
      have hnoB : ∀ c, 8 ≤ c → ¬ (cycleGraph c ⊑ G.induce ((insert v0 B : Finset (Fin 13)) : Set (Fin 13))) :=
        fun c hc ⟨f⟩ => hno8all c hc ⟨⟨⟨fun x => (f x).1, fun {_ _} hab => f.toHom.map_rel hab⟩,
          fun _ _ h => f.injective (Subtype.ext h)⟩⟩
      have hcA : Fintype.card ((insert v0 A : Finset (Fin 13)) : Set (Fin 13)) = A.card + 1 :=
        (Fintype.card_coe (insert v0 A)).trans (Finset.card_insert_of_notMem hvA)
      have hcB : Fintype.card ((insert v0 B : Finset (Fin 13)) : Set (Fin 13)) = B.card + 1 :=
        (Fintype.card_coe (insert v0 B)).trans (Finset.card_insert_of_notMem hvB)
      have hA_dp : (G.induce ((insert v0 A : Finset (Fin 13)) : Set (Fin 13))).edgeFinset.card ≤ dpKop8 (A.card + 1) := by
        have h := edges_le_dpKop8 (G.induce ((insert v0 A : Finset (Fin 13)) : Set (Fin 13))) (by omega) hnoA
        rw [hcA] at h; convert h
      have hB_dp : (G.induce ((insert v0 B : Finset (Fin 13)) : Set (Fin 13))).edgeFinset.card ≤ dpKop8 (B.card + 1) := by
        have h := edges_le_dpKop8 (G.induce ((insert v0 B : Finset (Fin 13)) : Set (Fin 13))) (by omega) hnoB
        rw [hcB] at h; convert h
      have harith : ∀ a : ℕ, 1 ≤ a → a ≤ 11 → ¬ (5 ≤ a ∧ 5 ≤ 12 - a) →
          dpKop8 (a + 1) + dpKop8 (12 - a + 1) ≤ 37 := by
        intro a h1 h2 h3; interval_cases a <;> simp [dpKop8] at h3 ⊢
      have := harith A.card (by omega) (by omega) (by omega)
      have hBeq : B.card = 12 - A.card := by omega
      rw [hBeq] at hB_dp
      have hsp' : G.edgeFinset.card ≤ (G.induce ((insert v0 A : Finset (Fin 13)) : Set (Fin 13))).edgeFinset.card +
          (G.induce ((insert v0 B : Finset (Fin 13)) : Set (Fin 13))).edgeFinset.card := hsp
      omega
  · have hnotpre : ¬ G.Preconnected := fun hp => hconn ⟨hp⟩
    unfold SimpleGraph.Preconnected at hnotpre; push Not at hnotpre
    obtain ⟨u1, u2, hnr⟩ := hnotpre
    let A : Finset (Fin 13) := Finset.univ.filter (fun x => G.Reachable u1 x)
    let B : Finset (Fin 13) := Finset.univ \ A
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hcov : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u1⟩⟩
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨u2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hnr (Finset.mem_filter.mp h).2⟩⟩
    have hsum13 : A.card + B.card = 13 := by
      have := congrArg Finset.card hcov
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at this; exact this
    have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj =>
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
    by_cases h55 : 5 ≤ A.card ∧ 5 ≤ B.card
    · exact hno9Gc 10 (by omega) (bip_C10_of_K55 hdisj h55.1 h55.2 (fun a ha b hb =>
        ⟨fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb), hnoAB a ha b hb⟩))
    · have hsp := card_edges_split_disj G A B hdisj hcov hnoAB
      have hnoA : ∀ c, 8 ≤ c → ¬ (cycleGraph c ⊑ G.induce (A : Set (Fin 13))) :=
        fun c hc ⟨f⟩ => hno8all c hc ⟨⟨⟨fun x => (f x).1, fun {_ _} hab => f.toHom.map_rel hab⟩,
          fun _ _ h => f.injective (Subtype.ext h)⟩⟩
      have hnoB : ∀ c, 8 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set (Fin 13))) :=
        fun c hc ⟨f⟩ => hno8all c hc ⟨⟨⟨fun x => (f x).1, fun {_ _} hab => f.toHom.map_rel hab⟩,
          fun _ _ h => f.injective (Subtype.ext h)⟩⟩
      have hcA : Fintype.card (A : Set (Fin 13)) = A.card := Fintype.card_coe A
      have hcB : Fintype.card (B : Set (Fin 13)) = B.card := Fintype.card_coe B
      have hA_dp : (G.induce (A : Set (Fin 13))).edgeFinset.card ≤ dpKop8 A.card := by
        have h := edges_le_dpKop8 (G.induce (A : Set (Fin 13))) (by omega) hnoA
        rw [hcA] at h; convert h
      have hB_dp : (G.induce (B : Set (Fin 13))).edgeFinset.card ≤ dpKop8 B.card := by
        have h := edges_le_dpKop8 (G.induce (B : Set (Fin 13))) (by omega) hnoB
        rw [hcB] at h; convert h
      have harith : ∀ a : ℕ, 1 ≤ a → a ≤ 12 → ¬ (5 ≤ a ∧ 5 ≤ 13 - a) →
          dpKop8 a + dpKop8 (13 - a) ≤ 36 := by
        intro a h1 h2 h3; interval_cases a <;> simp [dpKop8] at h3 ⊢
      have := harith A.card (by omega) (by omega) (by omega)
      have hBeq : B.card = 13 - A.card := by omega
      rw [hBeq] at hB_dp; omega

/-! ### Section 3: `C_8 + U` (`|U| = 5`) Closure -/

private lemma c8_adj_step (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G) (i : Fin 8) :
    G.Adj (f i) (f (i + 1)) := by
  apply f.toHom.map_rel; rw [cycleGraph_adj]; right; simp

private lemma c8_adj_add (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    (i a b : Fin 8) (h : b = a + 1) : G.Adj (f (i + a)) (f (i + b)) := by
  rw [h, ← add_assoc]; exact c8_adj_step G f (i + a)

private lemma c8_insert_one (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    {u : Fin 13} (hu : u ∉ Set.range f) (i : Fin 8)
    (h1 : G.Adj u (f i)) (h2 : G.Adj u (f (i + 1))) : cycleGraph 9 ⊑ G := by
  let l : List (Fin 13) := [u, f (i + 1), f (i + 2), f (i + 3), f (i + 4), f (i + 5), f (i + 6), f (i + 7), f (i + 0)]
  have hfinj : Function.Injective (fun j : Fin 8 => f j) := fun _ _ h => f.injective h
  have hneq : ∀ a b : Fin 8, a ≠ b → f (i + a) ≠ f (i + b) := fun a b h h' =>
    h (add_left_cancel (hfinj h'))
  have hnd : l.Nodup := by
    dsimp only [l]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
             fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
             fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩⟩, ?_⟩
    exact ⟨⟨hneq 1 2 (by decide), hneq 1 3 (by decide), hneq 1 4 (by decide), hneq 1 5 (by decide), hneq 1 6 (by decide), hneq 1 7 (by decide), hneq 1 0 (by decide)⟩,
           ⟨hneq 2 3 (by decide), hneq 2 4 (by decide), hneq 2 5 (by decide), hneq 2 6 (by decide), hneq 2 7 (by decide), hneq 2 0 (by decide)⟩,
           ⟨hneq 3 4 (by decide), hneq 3 5 (by decide), hneq 3 6 (by decide), hneq 3 7 (by decide), hneq 3 0 (by decide)⟩,
           ⟨hneq 4 5 (by decide), hneq 4 6 (by decide), hneq 4 7 (by decide), hneq 4 0 (by decide)⟩,
           ⟨hneq 5 6 (by decide), hneq 5 7 (by decide), hneq 5 0 (by decide)⟩,
           ⟨hneq 6 7 (by decide), hneq 6 0 (by decide)⟩, hneq 7 0 (by decide)⟩
  have hch : l.IsChain G.Adj := by
    dsimp only [l]
    exact List.IsChain.cons_cons h2 (List.IsChain.cons_cons (c8_adj_add G f i 1 2 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 2 3 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 3 4 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 4 5 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 5 6 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 6 7 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 7 0 rfl) (List.isChain_singleton _))))))))
  exact cycle_of_list (by omega) l rfl hnd hch (by
    simp only [l, List.getLast_cons_cons, List.getLast_singleton, List.head_cons, add_zero]
    exact h1.symm)

private lemma c8_insert_two_dist1 (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    {u u' : Fin 13} (hu : u ∉ Set.range f) (hu' : u' ∉ Set.range f) (hneq : u ≠ u')
    (huu' : G.Adj u u') (i : Fin 8) (h1 : G.Adj u (f i)) (h2 : G.Adj u' (f (i + 1))) :
    cycleGraph 10 ⊑ G := by
  let l : List (Fin 13) := [u, u', f (i + 1), f (i + 2), f (i + 3), f (i + 4), f (i + 5), f (i + 6), f (i + 7), f (i + 0)]
  have hfinj : Function.Injective (fun j : Fin 8 => f j) := fun _ _ h => f.injective h
  have hne : ∀ a b : Fin 8, a ≠ b → f (i + a) ≠ f (i + b) := fun a b h h' => add_left_cancel (hfinj h') |> h
  have hnd : l.Nodup := by
    dsimp only [l]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨hneq, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
             fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
             fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩⟩,
            ⟨fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩,
             fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩,
             fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩⟩, ?_⟩
    exact ⟨⟨hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide), hne 1 6 (by decide), hne 1 7 (by decide), hne 1 0 (by decide)⟩,
           ⟨hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide), hne 2 6 (by decide), hne 2 7 (by decide), hne 2 0 (by decide)⟩,
           ⟨hne 3 4 (by decide), hne 3 5 (by decide), hne 3 6 (by decide), hne 3 7 (by decide), hne 3 0 (by decide)⟩,
           ⟨hne 4 5 (by decide), hne 4 6 (by decide), hne 4 7 (by decide), hne 4 0 (by decide)⟩,
           ⟨hne 5 6 (by decide), hne 5 7 (by decide), hne 5 0 (by decide)⟩,
           ⟨hne 6 7 (by decide), hne 6 0 (by decide)⟩, hne 7 0 (by decide)⟩
  have hch : l.IsChain G.Adj := by
    dsimp only [l]
    exact List.IsChain.cons_cons huu' (List.IsChain.cons_cons h2 (List.IsChain.cons_cons (c8_adj_add G f i 1 2 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 2 3 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 3 4 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 4 5 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 5 6 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 6 7 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 7 0 rfl) (List.isChain_singleton _)))))))))
  exact cycle_of_list (by omega) l rfl hnd hch (by
    simp only [l, List.getLast_cons_cons, List.getLast_singleton, List.head_cons, add_zero]
    exact h1.symm)

private lemma c8_insert_two_dist2 (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    {u u' : Fin 13} (hu : u ∉ Set.range f) (hu' : u' ∉ Set.range f) (hneq : u ≠ u')
    (huu' : G.Adj u u') (i : Fin 8) (h1 : G.Adj u (f i)) (h2 : G.Adj u' (f (i + 2))) :
    cycleGraph 9 ⊑ G := by
  let l : List (Fin 13) := [u, u', f (i + 2), f (i + 3), f (i + 4), f (i + 5), f (i + 6), f (i + 7), f (i + 0)]
  have hfinj : Function.Injective (fun j : Fin 8 => f j) := fun _ _ h => f.injective h
  have hne : ∀ a b : Fin 8, a ≠ b → f (i + a) ≠ f (i + b) := fun a b h h' => add_left_cancel (hfinj h') |> h
  have hnd : l.Nodup := by
    dsimp only [l]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨hneq, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
             fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
             fun h => hu ⟨_, h.symm⟩⟩,
            ⟨fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩,
             fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩, fun h => hu' ⟨_, h.symm⟩,
             fun h => hu' ⟨_, h.symm⟩⟩, ?_⟩
    exact ⟨⟨hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide), hne 2 6 (by decide), hne 2 7 (by decide), hne 2 0 (by decide)⟩,
           ⟨hne 3 4 (by decide), hne 3 5 (by decide), hne 3 6 (by decide), hne 3 7 (by decide), hne 3 0 (by decide)⟩,
           ⟨hne 4 5 (by decide), hne 4 6 (by decide), hne 4 7 (by decide), hne 4 0 (by decide)⟩,
           ⟨hne 5 6 (by decide), hne 5 7 (by decide), hne 5 0 (by decide)⟩,
           ⟨hne 6 7 (by decide), hne 6 0 (by decide)⟩, hne 7 0 (by decide)⟩
  have hch : l.IsChain G.Adj := by
    dsimp only [l]
    exact List.IsChain.cons_cons huu' (List.IsChain.cons_cons h2 (List.IsChain.cons_cons (c8_adj_add G f i 2 3 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 3 4 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 4 5 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 5 6 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 6 7 rfl)
      (List.IsChain.cons_cons (c8_adj_add G f i 7 0 rfl) (List.isChain_singleton _))))))))
  exact cycle_of_list (by omega) l rfl hnd hch (by
    simp only [l, List.getLast_cons_cons, List.getLast_singleton, List.head_cons, add_zero]
    exact h1.symm)

private lemma c8_deg_le_4 (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    (hno9G : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ G))
    {u : Fin 13} (hu : u ∉ Set.range f) :
    (Finset.univ.filter (fun i : Fin 8 => G.Adj u (f i))).card ≤ 4 := by
  let S := Finset.univ.filter (fun i : Fin 8 => G.Adj u (f i))
  have hdisj : Disjoint S (S.image (fun i : Fin 8 => i + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj2
    exact hno9G 9 (by omega) (c8_insert_one G f hu i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj1).2)
  have hinj : Function.Injective (fun i : Fin 8 => i + 1) := fun a b h => add_right_cancel h
  have hle : S.card + (S.image (fun i : Fin 8 => i + 1)).card ≤ 8 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  rw [Finset.card_image_of_injective _ hinj] at hle; change S.card ≤ 4; omega

private lemma c8_deg4_classify (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    (hno9G : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ G))
    {u : Fin 13} (hu : u ∉ Set.range f)
    (h4 : (Finset.univ.filter (fun i : Fin 8 => G.Adj u (f i))).card = 4) :
    (∀ i : Fin 8, G.Adj u (f i) ↔ i.val % 2 = 0) ∨
    (∀ i : Fin 8, G.Adj u (f i) ↔ i.val % 2 = 1) := by
  let S := Finset.univ.filter (fun i : Fin 8 => G.Adj u (f i))
  have hno_step : ∀ i : Fin 8, i ∈ S → i + 1 ∉ S := fun i hi hi1 =>
    hno9G 9 (by omega) (c8_insert_one G f hu i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi1).2)
  have hdisj : Disjoint S (S.image (fun i : Fin 8 => i + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj2; exact hno_step i hi hj1
  have hinj : Function.Injective (fun i : Fin 8 => i + 1) := fun a b h => add_right_cancel h
  have hunion : S ∪ S.image (fun i : Fin 8 => i + 1) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, Fintype.card_fin]
    change S.card = 4 at h4; omega
  have hflip : ∀ i : Fin 8, i ∉ S → i + 1 ∈ S := by
    intro i hi
    have hm := hunion ▸ Finset.mem_univ (i + 1)
    rcases Finset.mem_union.mp hm with h | h
    · exact h
    · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
      have : j = i := add_right_cancel hji; subst this; exact False.elim (hi hj)
  have hpar : ∀ i : Fin 8, i ∈ S ↔ (if (0 : Fin 8) ∈ S then i.val % 2 = 0 else i.val % 2 = 1) := by
    intro i; rcases i with ⟨v, hv⟩
    induction v with
    | zero => split_ifs with h0 <;> simp [h0]
    | succ k ih =>
      have hk : k < 8 := by omega
      have hprev := ih hk
      have hstep : (⟨k + 1, hv⟩ : Fin 8) = ⟨k, hk⟩ + 1 := Fin.ext (by simp [Fin.val_add, Fin.val_one']; omega)
      have hval : ((⟨k, hk⟩ : Fin 8) + 1).val = k + 1 := by rw [← hstep]
      rw [hstep]
      by_cases hkm : (⟨k, hk⟩ : Fin 8) ∈ S
      · have hnot : (⟨k, hk⟩ : Fin 8) + 1 ∉ S := hno_step _ hkm
        split_ifs at hprev ⊢ with h0
        · constructor
          · intro h; exact False.elim (hnot h)
          · intro h; rw [hval] at h; have := hprev.mp hkm; omega
        · constructor
          · intro h; exact False.elim (hnot h)
          · intro h; rw [hval] at h; have := hprev.mp hkm; omega
      · have hyes : (⟨k, hk⟩ : Fin 8) + 1 ∈ S := hflip _ hkm
        split_ifs at hprev ⊢ with h0
        · constructor
          · intro _; rw [hval]; have : k % 2 ≠ 0 := fun h => hkm (hprev.mpr h); omega
          · intro _; exact hyes
        · constructor
          · intro _; rw [hval]; have : k % 2 ≠ 1 := fun h => hkm (hprev.mpr h); omega
          · intro _; exact hyes
  by_cases h0 : (0 : Fin 8) ∈ S
  · left; intro i; have := hpar i; rw [if_pos h0] at this; simpa [S] using this
  · right; intro i; have := hpar i; rw [if_neg h0] at this; simpa [S] using this

private lemma fin8_diff_even (p : ℕ) (hp : p = 0 ∨ p = 1) (i j : Fin 8)
    (hi : i.val % 2 ≠ p) (hj : j.val % 2 ≠ p) (hij : i ≠ j) :
    (j - i : Fin 8) = 2 ∨ (j - i : Fin 8) = 4 ∨ (j - i : Fin 8) = 6 := by
  rcases hp with rfl | rfl <;> revert i j hi hj hij <;> decide

private lemma fin8_shift_odd (p : ℕ) (hp : p = 0 ∨ p = 1) (d : Fin 8) (hd : d.val % 2 = 1)
    (a : Fin 8) (ha : a.val % 2 ≠ p) : (a + d).val % 2 = p := by
  rcases hp with rfl | rfl <;> revert d hd a ha <;> decide

private lemma fin8_sub2_same (p : ℕ) (hp : p = 0 ∨ p = 1) (j : Fin 8)
    (hj : j.val % 2 = p) : (j - 2).val % 2 = p := by
  rcases hp with rfl | rfl <;> revert j hj <;> decide

private lemma fin8_sub1_flip (p : ℕ) (hp : p = 0 ∨ p = 1) (j : Fin 8)
    (hj : j.val % 2 ≠ p) : (j - 1).val % 2 = p := by
  rcases hp with rfl | rfl <;> revert j hj <;> decide

private lemma fin8_sub6_eq_add2 (i j : Fin 8) (h : j - i = 6) : i = j + 2 := by
  revert i j h; decide

private lemma exists_avoid_two_pairs {α : Type*} [DecidableEq α] {T : Finset α}
    (hT : 3 ≤ T.card) (k5 k0 u v : α) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ ((x = k5 ∧ y = k0) ∨ (x = k0 ∧ y = k5)) ∧
      ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b, hb, c, hc, hbc⟩ := exists_two_mem (by rw [Finset.card_erase_of_mem ha]; omega : 2 ≤ (T.erase a).card)
  have hbT := (Finset.mem_erase.mp hb).2; have hcT := (Finset.mem_erase.mp hc).2
  have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp hc).1.symm
  by_cases h1 : ¬ ((a = k5 ∧ b = k0) ∨ (a = k0 ∧ b = k5)) ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  · exact ⟨a, ha, b, hbT, hab, h1.1, h1.2⟩
  · by_cases h2 : ¬ ((a = k5 ∧ c = k0) ∨ (a = k0 ∧ c = k5)) ∧ ¬ ((a = u ∧ c = v) ∨ (a = v ∧ c = u))
    · exact ⟨a, ha, c, hcT, hac, h2.1, h2.2⟩
    · refine ⟨b, hbT, c, hcT, hbc, ?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · by_cases h : a = u <;> simp_all
        · by_cases h : a = u <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · by_cases h : a = k5 <;> simp_all
        · by_cases h : a = k5 <;> simp_all

private lemma perm3_of_map {α : Type*} (f : Fin 3 → α) (p : List (Fin 3))
    (hp : p.Perm [0, 1, 2]) : (p.map f).Perm [f 0, f 1, f 2] := hp.map f

private lemma perm6_of_map {α : Type*} (f : Fin 6 → α) (p : List (Fin 6))
    (hp : p.Perm [0, 1, 2, 3, 4, 5]) : (p.map f).Perm [f 0, f 1, f 2, f 3, f 4, f 5] := hp.map f

private lemma perm9_of_map {α : Type*} (f : Fin 9 → α) (p : List (Fin 9))
    (hp : p.Perm [0, 1, 2, 3, 4, 5, 6, 7, 8]) :
    (p.map f).Perm [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] := hp.map f

private lemma c8_deg4_opp_clique (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    (hno9G : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ G))
    {u : Fin 13} (hu : u ∉ Set.range f) {p : ℕ} (hp : p = 0 ∨ p = 1)
    (hpar : ∀ i : Fin 8, G.Adj u (f i) ↔ i.val % 2 = p) :
    ∀ i j : Fin 8, i.val % 2 ≠ p → j.val % 2 ≠ p → i ≠ j → Gᶜ.Adj (f i) (f j) := by
  intro i j hi hj hij
  refine ⟨fun h => hij (f.injective h), ?_⟩
  intro hadj
  have hfinj : Function.Injective (fun t : Fin 8 => f t) := fun _ _ h => f.injective h
  have hdiff : (j - i : Fin 8) = 2 ∨ (j - i : Fin 8) = 4 ∨ (j - i : Fin 8) = 6 :=
    fin8_diff_even p hp i j hi hj hij
  have hcase2 : ∀ a : Fin 8, a.val % 2 ≠ p → G.Adj (f a) (f (a + 2)) → False := by
    intro a ha hch2
    have ha1 : G.Adj u (f (a + 1)) := (hpar (a + 1)).mpr (fin8_shift_odd p hp 1 rfl a ha)
    have ha7 : G.Adj u (f (a + 7)) := (hpar (a + 7)).mpr (fin8_shift_odd p hp 7 rfl a ha)
    have hne : ∀ x y : Fin 8, x ≠ y → f (a + x) ≠ f (a + y) := fun x y h h' => h (add_left_cancel (hfinj h'))
    let l : List (Fin 13) := [u, f (a + 1), f (a + 0), f (a + 2), f (a + 3), f (a + 4), f (a + 5), f (a + 6), f (a + 7)]
    have hnd : l.Nodup := by
      dsimp only [l]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
               fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
               fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩⟩, ?_⟩
      exact ⟨⟨hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide), hne 1 6 (by decide), hne 1 7 (by decide)⟩,
             ⟨hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide), hne 0 6 (by decide), hne 0 7 (by decide)⟩,
             ⟨hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide), hne 2 6 (by decide), hne 2 7 (by decide)⟩,
             ⟨hne 3 4 (by decide), hne 3 5 (by decide), hne 3 6 (by decide), hne 3 7 (by decide)⟩,
             ⟨hne 4 5 (by decide), hne 4 6 (by decide), hne 4 7 (by decide)⟩,
             ⟨hne 5 6 (by decide), hne 5 7 (by decide)⟩, hne 6 7 (by decide)⟩
    have hch : l.IsChain G.Adj := by
      dsimp only [l]
      exact List.IsChain.cons_cons ha1 (List.IsChain.cons_cons (c8_adj_add G f a 0 1 rfl).symm
        (List.IsChain.cons_cons (by simpa using hch2) (List.IsChain.cons_cons (c8_adj_add G f a 2 3 rfl)
        (List.IsChain.cons_cons (c8_adj_add G f a 3 4 rfl)
        (List.IsChain.cons_cons (c8_adj_add G f a 4 5 rfl)
        (List.IsChain.cons_cons (c8_adj_add G f a 5 6 rfl)
        (List.IsChain.cons_cons (c8_adj_add G f a 6 7 rfl) (List.isChain_singleton _))))))))
    exact hno9G 9 (by omega) (cycle_of_list (by omega) l rfl hnd hch ha7.symm)
  have hcase4 : ∀ a : Fin 8, a.val % 2 ≠ p → G.Adj (f a) (f (a + 4)) → False := by
    intro a ha hch4
    have ha7 : G.Adj u (f (a + 7)) := (hpar (a + 7)).mpr (fin8_shift_odd p hp 7 rfl a ha)
    have ha3 : G.Adj u (f (a + 3)) := (hpar (a + 3)).mpr (fin8_shift_odd p hp 3 rfl a ha)
    have hne : ∀ x y : Fin 8, x ≠ y → f (a + x) ≠ f (a + y) := fun x y h h' => h (add_left_cancel (hfinj h'))
    let l : List (Fin 13) := [u, f (a + 7), f (a + 6), f (a + 5), f (a + 4), f (a + 0), f (a + 1), f (a + 2), f (a + 3)]
    have hnd : l.Nodup := by
      dsimp only [l]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
               fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩,
               fun h => hu ⟨_, h.symm⟩, fun h => hu ⟨_, h.symm⟩⟩, ?_⟩
      exact ⟨⟨hne 7 6 (by decide), hne 7 5 (by decide), hne 7 4 (by decide), hne 7 0 (by decide), hne 7 1 (by decide), hne 7 2 (by decide), hne 7 3 (by decide)⟩,
             ⟨hne 6 5 (by decide), hne 6 4 (by decide), hne 6 0 (by decide), hne 6 1 (by decide), hne 6 2 (by decide), hne 6 3 (by decide)⟩,
             ⟨hne 5 4 (by decide), hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide)⟩,
             ⟨hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide)⟩,
             ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)⟩,
             ⟨hne 1 2 (by decide), hne 1 3 (by decide)⟩, hne 2 3 (by decide)⟩
    have hch : l.IsChain G.Adj := by
      dsimp only [l]
      exact List.IsChain.cons_cons ha7 (List.IsChain.cons_cons (c8_adj_add G f a 6 7 rfl).symm
        (List.IsChain.cons_cons (c8_adj_add G f a 5 6 rfl).symm
        (List.IsChain.cons_cons (c8_adj_add G f a 4 5 rfl).symm
        (List.IsChain.cons_cons (by simpa using hch4.symm)
        (List.IsChain.cons_cons (c8_adj_add G f a 0 1 rfl)
        (List.IsChain.cons_cons (c8_adj_add G f a 1 2 rfl)
        (List.IsChain.cons_cons (c8_adj_add G f a 2 3 rfl) (List.isChain_singleton _))))))))
    exact hno9G 9 (by omega) (cycle_of_list (by omega) l rfl hnd hch ha3.symm)
  rcases hdiff with h2 | h4 | h6
  · have : j = i + 2 := by rw [← h2, add_sub_cancel]
    subst this; exact hcase2 i hi hadj
  · have : j = i + 4 := by rw [← h4, add_sub_cancel]
    subst this; exact hcase4 i hi hadj
  · have : i = j + 2 := fin8_sub6_eq_add2 i j h6
    subst this; exact hcase2 j hj hadj.symm

private lemma c8_deg4_adj_zero (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    (hno9G : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ G))
    {u u' : Fin 13} (hu : u ∉ Set.range f) (hu' : u' ∉ Set.range f) (hneq : u ≠ u')
    (huu' : G.Adj u u') {p : ℕ} (hp : p = 0 ∨ p = 1)
    (hpar : ∀ i : Fin 8, G.Adj u (f i) ↔ i.val % 2 = p) :
    ∀ j : Fin 8, Gᶜ.Adj u' (f j) := by
  intro j
  refine ⟨fun h => hu' ⟨j, h.symm⟩, fun hadj => ?_⟩
  by_cases hjp : j.val % 2 = p
  · have hu_j6 : G.Adj u (f (j - 2)) := (hpar (j - 2)).mpr (fin8_sub2_same p hp j hjp)
    have h2 : j - 2 + 2 = j := sub_add_cancel j 2
    exact hno9G 9 (by omega) (c8_insert_two_dist2 G f hu hu' hneq huu' (j - 2) hu_j6 (by rwa [h2]))
  · have hu_j7 : G.Adj u (f (j - 1)) := (hpar (j - 1)).mpr (fin8_sub1_flip p hp j hjp)
    have h1 : j - 1 + 1 = j := sub_add_cancel j 1
    exact hno9G 10 (by omega) (c8_insert_two_dist1 G f hu hu' hneq huu' (j - 1) hu_j7 (by rwa [h1]))

/-! ### Section 4: Helper Closures for `U_4 = ∅`, Opposite-Parity `U_4`, and Same-Parity `U_4` -/

/-- Insert `1` external vertex `w` with `≥ 2` `H`-neighbors into an `H`-clique `K` of size `8` → `C_9`. -/
private lemma clique8_plus_1 {H : SimpleGraph (Fin 13)} [DecidableRel H.Adj] {K : Finset (Fin 13)}
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) (hKc : K.card = 8)
    {w : Fin 13} (hwK : w ∉ K) (hdeg : 2 ≤ (K.filter (H.Adj w)).card) :
    cycleGraph 9 ⊑ H := by
  obtain ⟨k1, hk1, k2, hk2, h12⟩ := exists_two_mem hdeg
  obtain ⟨l, hlen, hnd, hmem, hch, hne, hh, hl⟩ :=
    clique_ham_path hK (Finset.mem_filter.mp hk1).1 (Finset.mem_filter.mp hk2).1 h12
  refine cycle_of_list (by omega) (w :: l) (by simp [hlen, hKc])
    (List.nodup_cons.mpr ⟨fun h => hwK ((hmem w).mp h), hnd⟩)
    (isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne (List.isChain_singleton w) hch
      (by simp [hh]; exact (Finset.mem_filter.mp hk1).2))
    (by rw [List.getLast_cons hne, hl]; simp [(Finset.mem_filter.mp hk2).2.symm])

/-- Insert `2` distinct external vertices `w1, w2` with `≥ 4` `H`-neighbors each into an `H`-clique `K` of size `7` → `C_9`. -/
private lemma clique7_plus_2 {H : SimpleGraph (Fin 13)} [DecidableRel H.Adj] {K : Finset (Fin 13)}
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) (hKc : K.card = 7)
    {w1 w2 : Fin 13} (hw1K : w1 ∉ K) (hw2K : w2 ∉ K) (h12 : w1 ≠ w2)
    (hd1 : 4 ≤ (K.filter (H.Adj w1)).card) (hd2 : 4 ≤ (K.filter (H.Adj w2)).card) :
    cycleGraph 9 ⊑ H := by
  obtain ⟨a1, ha1, b1, hb1, hab1⟩ := exists_two_mem (by omega : 2 ≤ (K.filter (H.Adj w1)).card)
  have ha1K := (Finset.mem_filter.mp ha1).1; have hwa1 := (Finset.mem_filter.mp ha1).2
  have hb1K := (Finset.mem_filter.mp hb1).1; have hwb1 := (Finset.mem_filter.mp hb1).2
  have hd2' : 2 ≤ ((K.filter (H.Adj w2)).erase a1 |>.erase b1).card := by
    have h1 : ((K.filter (H.Adj w2)).erase a1).card ≥ 3 := by
      have := Finset.card_erase_le (s := K.filter (H.Adj w2)) (a := a1)
      by_cases hm : a1 ∈ K.filter (H.Adj w2)
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    by_cases hm : b1 ∈ (K.filter (H.Adj w2)).erase a1
    · rw [Finset.card_erase_of_mem hm]; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  obtain ⟨a2, ha2, b2, hb2, hab2⟩ := exists_two_mem hd2'
  have ha2f := Finset.mem_erase.mp (Finset.mem_erase.mp ha2).2
  have hb2f := Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2
  have ha2K := (Finset.mem_filter.mp ha2f.2).1; have hwa2 := (Finset.mem_filter.mp ha2f.2).2
  have hb2K := (Finset.mem_filter.mp hb2f.2).1; have hwb2 := (Finset.mem_filter.mp hb2f.2).2
  have ha2_ne_b1 : a2 ≠ b1 := (Finset.mem_erase.mp ha2).1
  have ha2_ne_a1 : a2 ≠ a1 := ha2f.1
  have hb2_ne_b1 : b2 ≠ b1 := (Finset.mem_erase.mp hb2).1
  have hb2_ne_a1 : b2 ≠ a1 := hb2f.1
  let R : Finset (Fin 13) := K \ {a1, b1, a2, b2}
  have hRsub : ({a1, b1, a2, b2} : Finset (Fin 13)) ⊆ K := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h4c : ({a1, b1, a2, b2} : Finset (Fin 13)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab1, ha2_ne_a1.symm, hb2_ne_a1.symm]),
        Finset.card_insert_of_notMem (by simp [ha2_ne_b1.symm, hb2_ne_b1.symm]),
        Finset.card_pair hab2]
  have hRc : R.card = 3 := by dsimp only [R]; rw [Finset.card_sdiff_of_subset hRsub, hKc, h4c]
  have eR := R.equivFinOfCardEq hRc
  let r0 := (eR.symm 0).1; let r1 := (eR.symm 1).1; let r2 := (eR.symm 2).1
  have hrK : r0 ∈ K ∧ r1 ∈ K ∧ r2 ∈ K :=
    ⟨(Finset.mem_sdiff.mp (eR.symm 0).2).1, (Finset.mem_sdiff.mp (eR.symm 1).2).1, (Finset.mem_sdiff.mp (eR.symm 2).2).1⟩
  have hrNot4 : ∀ t : Fin 3, (eR.symm t).1 ∉ ({a1, b1, a2, b2} : Finset (Fin 13)) :=
    fun t => (Finset.mem_sdiff.mp (eR.symm t).2).2
  have hrr : r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 := by
    refine ⟨fun h => by have := eR.symm.injective (Subtype.ext h); simp at this,
            fun h => by have := eR.symm.injective (Subtype.ext h); simp at this,
            fun h => by have := eR.symm.injective (Subtype.ext h); simp at this⟩
  let l : List (Fin 13) := [w1, a1, r0, r1, r2, a2, w2, b2, b1]
  have hnd : l.Nodup := by
    dsimp only [l]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    have hn0 := hrNot4 0; have hn1 := hrNot4 1; have hn2 := hrNot4 2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn0 hn1 hn2
    refine ⟨⟨fun h => hw1K (h ▸ ha1K), fun h => hw1K (h ▸ hrK.1), fun h => hw1K (h ▸ hrK.2.1),
             fun h => hw1K (h ▸ hrK.2.2), fun h => hw1K (h ▸ ha2K), h12,
             fun h => hw1K (h ▸ hb2K), fun h => hw1K (h ▸ hb1K)⟩,
            ⟨Ne.symm hn0.1, Ne.symm hn1.1, Ne.symm hn2.1, ha2_ne_a1.symm, fun h => hw2K (h ▸ ha1K), hb2_ne_a1.symm, hab1⟩,
            ⟨hrr.1, hrr.2.1, hn0.2.2.1, fun h => hw2K (h ▸ hrK.1), hn0.2.2.2, hn0.2.1⟩,
            ⟨hrr.2.2, hn1.2.2.1, fun h => hw2K (h ▸ hrK.2.1), hn1.2.2.2, hn1.2.1⟩,
            ⟨hn2.2.2.1, fun h => hw2K (h ▸ hrK.2.2), hn2.2.2.2, hn2.2.1⟩,
            ⟨fun h => hw2K (h ▸ ha2K), hab2, ha2_ne_b1⟩,
            ⟨fun h => hw2K (h ▸ hb2K), fun h => hw2K (h ▸ hb1K)⟩,
            hb2_ne_b1⟩
  have hch : l.IsChain H.Adj := by
    dsimp only [l]
    have hn0 := hrNot4 0; have hn2 := hrNot4 2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn0 hn2
    refine List.IsChain.cons_cons hwa1 (List.IsChain.cons_cons (hK _ ha1K _ hrK.1 (Ne.symm hn0.1))
      (List.IsChain.cons_cons (hK _ hrK.1 _ hrK.2.1 hrr.1)
      (List.IsChain.cons_cons (hK _ hrK.2.1 _ hrK.2.2 hrr.2.2)
      (List.IsChain.cons_cons (hK _ hrK.2.2 _ ha2K hn2.2.2.1)
      (List.IsChain.cons_cons hwa2.symm (List.IsChain.cons_cons hwb2
      (List.IsChain.cons_cons (hK _ hb2K _ hb1K hb2_ne_b1) (List.isChain_singleton _))))))))
  exact cycle_of_list (by omega) l rfl hnd hch hwb1.symm

/-- Shape-5 builder on `K` (`H`-clique of size 5) + `w1, w2, w3` + `e1`:
    `w1 - e1 - w2 - k1 - k2 - k3 - k4 - k5 - w1` with `w3` inserted on an edge of `k1..k5` → `C_9`!
    Requires `|N_K(w_i)| ≥ 2` and NOT all three `N_K(w_i)` equal to the same 2-set. -/
private lemma shape5_K5 {H : SimpleGraph (Fin 13)} [DecidableRel H.Adj] {K : Finset (Fin 13)}
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) (hKc : K.card = 5)
    {e1 w1 w2 w3 : Fin 13}
    (heK : e1 ∉ K) (hw1K : w1 ∉ K) (hw2K : w2 ∉ K) (hw3K : w3 ∉ K)
    (he1w : e1 ≠ w1 ∧ e1 ≠ w2 ∧ e1 ≠ w3) (hww : w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3)
    (hew1 : H.Adj e1 w1) (hew2 : H.Adj e1 w2)
    (hd1 : 2 ≤ (K.filter (H.Adj w1)).card) (hd2 : 2 ≤ (K.filter (H.Adj w2)).card)
    (hd3 : 2 ≤ (K.filter (H.Adj w3)).card)
    (hnotSame2 : ¬ ∃ x y : Fin 13, K.filter (H.Adj w1) = {x, y} ∧ K.filter (H.Adj w2) = {x, y} ∧ K.filter (H.Adj w3) = {x, y}) :
    cycleGraph 9 ⊑ H := by
  let S1 := K.filter (H.Adj w1); let S2 := K.filter (H.Adj w2); let S3 := K.filter (H.Adj w3)
  have hd1' : 2 ≤ S1.card := hd1; have hd2' : 2 ≤ S2.card := hd2; have hd3' : 2 ≤ S3.card := hd3
  -- Pick k1 ∈ S2, k5 ∈ S1 (k1 ≠ k5), and a, b ∈ S3 (a ≠ b) such that {a, b} ≠ {k1, k5}!
  have hex : ∃ k1 ∈ S2, ∃ k5 ∈ S1, ∃ a ∈ S3, ∃ b ∈ S3, k1 ≠ k5 ∧ a ≠ b ∧ ¬ (a = k1 ∧ b = k5) ∧ ¬ (a = k5 ∧ b = k1) := by
    by_contra hall
    have hall' : ∀ k1 ∈ S2, ∀ k5 ∈ S1, ∀ a ∈ S3, ∀ b ∈ S3, k1 ≠ k5 → a ≠ b → (a = k1 ∧ b = k5) ∨ (a = k5 ∧ b = k1) := by
      intro k1 hk1 k5 hk5 a ha b hb h15 hab
      by_contra hnor; push Not at hnor
      exact hall ⟨k1, hk1, k5, hk5, a, ha, b, hb, h15, hab, fun ⟨h1, h2⟩ => hnor.1 h1 h2, fun ⟨h1, h2⟩ => hnor.2 h1 h2⟩
    obtain ⟨a, ha, b, hb, hab⟩ := exists_two_mem hd3
    have hS3_eq : S3 = {a, b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; by_contra hnx; push Not at hnx
        obtain ⟨k5, hk5⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
        have hS2er : 0 < (S2.erase k5).card := by
          by_cases h : k5 ∈ S2; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨k1, hk1⟩ := Finset.card_pos.mp hS2er
        have hk1S := (Finset.mem_erase.mp hk1).2; have h15 := (Finset.mem_erase.mp hk1).1
        have h1 := hall' k1 hk1S k5 hk5 a ha b hb h15 hab
        have h2 := hall' k1 hk1S k5 hk5 a ha x hx h15 (Ne.symm hnx.1)
        rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact hnx.2 (h2b.trans h1b.symm)
        · exact hnx.1 (h2b.trans h1a.symm)
        · exact hnx.1 (h2b.trans h1a.symm)
        · exact hnx.2 (h2b.trans h1b.symm)
      · rintro (rfl | rfl) <;> assumption
    have hS1_sub : S1 ⊆ {a, b} := by
      intro k5 hk5; by_contra h5
      have hS2er : 0 < (S2.erase k5).card := by
        by_cases h : k5 ∈ S2; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
      obtain ⟨k1, hk1⟩ := Finset.card_pos.mp hS2er
      have h1 := hall' k1 (Finset.mem_erase.mp hk1).2 k5 hk5 a ha b hb (Finset.mem_erase.mp hk1).1 hab
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h5
      rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact h5.2 rfl; exact h5.1 rfl
    have hS2_sub : S2 ⊆ {a, b} := by
      intro k1 hk1; by_contra h1
      have hS1er : 0 < (S1.erase k1).card := by
        by_cases h : k1 ∈ S1; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
      obtain ⟨k5, hk5⟩ := Finset.card_pos.mp hS1er
      have h := hall' k1 hk1 k5 (Finset.mem_erase.mp hk5).2 a ha b hb (Finset.mem_erase.mp hk5).1.symm hab
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
      rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact h1.1 rfl; exact h1.2 rfl
    have hS1_eq : S1 = {a, b} := Finset.eq_of_subset_of_card_le hS1_sub (by rw [Finset.card_pair hab]; exact hd1)
    have hS2_eq : S2 = {a, b} := Finset.eq_of_subset_of_card_le hS2_sub (by rw [Finset.card_pair hab]; exact hd2)
    exact hnotSame2 ⟨a, b, hS1_eq, hS2_eq, hS3_eq⟩
  obtain ⟨k1, hk1, k5, hk5, a, ha, b, hb, h15, hab, hnab1, hnab2⟩ := hex
  have hk1K := (Finset.mem_filter.mp hk1).1; have hw2k1 := (Finset.mem_filter.mp hk1).2
  have hk5K := (Finset.mem_filter.mp hk5).1; have hw1k5 := (Finset.mem_filter.mp hk5).2
  have haK := (Finset.mem_filter.mp ha).1; have hw3a := (Finset.mem_filter.mp ha).2
  have hbK := (Finset.mem_filter.mp hb).1; have hw3b := (Finset.mem_filter.mp hb).2
  have hbuild : ∀ (p0 p1 p2 p3 p4 : Fin 13),
      ({p0, p1, p2, p3, p4} : Finset (Fin 13)) ⊆ K →
      [p0, p1, p2, p3, p4].Nodup → p0 = k1 → p4 = k5 →
      ((H.Adj w3 p0 ∧ H.Adj w3 p1) ∨ (H.Adj w3 p1 ∧ H.Adj w3 p2) ∨ (H.Adj w3 p3 ∧ H.Adj w3 p4)) →
      cycleGraph 9 ⊑ H := by
    intro p0 p1 p2 p3 p4 hsub hnd5 hp0 hp4 hadj3
    have hm : p0 ∈ K ∧ p1 ∈ K ∧ p2 ∈ K ∧ p3 ∈ K ∧ p4 ∈ K :=
      ⟨hsub (by simp), hsub (by simp), hsub (by simp), hsub (by simp), hsub (by simp)⟩
    have hneq5 : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd5
      exact ⟨hnd5.1.1, hnd5.1.2.1, hnd5.1.2.2.1, hnd5.1.2.2.2, hnd5.2.1.1, hnd5.2.1.2.1, hnd5.2.1.2.2, hnd5.2.2.1.1, hnd5.2.2.1.2, hnd5.2.2.2⟩
    have hnotin : ∀ x ∈ ([p0, p1, p2, p3, p4] : List (Fin 13)),
        x ≠ e1 ∧ x ≠ w1 ∧ x ≠ w2 ∧ x ≠ w3 := fun x hx => by
      have hxK : x ∈ K := hsub (by simpa using hx)
      exact ⟨fun h => heK (h ▸ hxK), fun h => hw1K (h ▸ hxK), fun h => hw2K (h ▸ hxK), fun h => hw3K (h ▸ hxK)⟩
    have hn0 := hnotin p0 (by simp); have hn1 := hnotin p1 (by simp); have hn2 := hnotin p2 (by simp)
    have hn3 := hnotin p3 (by simp); have hn4 := hnotin p4 (by simp)
    rcases hadj3 with ⟨h30, h31⟩ | ⟨h31, h32⟩ | ⟨h33, h34⟩
    · refine cycle_of_list (by omega) [w1, e1, w2, p0, w3, p1, p2, p3, p4] rfl ?_ ?_ (by rw [hp4]; exact hw1k5.symm)
      · simp [hww.1, hww.2.1, hww.2.2, he1w.1.symm, he1w.2.1, he1w.2.2,
              hn0.1.symm, hn0.2.1.symm, hn0.2.2.1.symm, hn0.2.2.2.symm, hn0.2.2.2,
              hn1.1.symm, hn1.2.1.symm, hn1.2.2.1.symm, hn1.2.2.2.symm,
              hn2.1.symm, hn2.2.1.symm, hn2.2.2.1.symm, hn2.2.2.2.symm,
              hn3.1.symm, hn3.2.1.symm, hn3.2.2.1.symm, hn3.2.2.2.symm,
              hn4.1.symm, hn4.2.1.symm, hn4.2.2.1.symm, hn4.2.2.2.symm,
              hneq5.1, hneq5.2.1, hneq5.2.2.1, hneq5.2.2.2.1, hneq5.2.2.2.2.1,
              hneq5.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.2.2]
      · exact List.IsChain.cons_cons hew1.symm (List.IsChain.cons_cons hew2
          (List.IsChain.cons_cons (hp0 ▸ hw2k1) (List.IsChain.cons_cons h30.symm
          (List.IsChain.cons_cons h31 (List.IsChain.cons_cons (hK _ hm.2.1 _ hm.2.2.1 hneq5.2.2.2.2.1)
          (List.IsChain.cons_cons (hK _ hm.2.2.1 _ hm.2.2.2.1 hneq5.2.2.2.2.2.2.2.1)
          (List.IsChain.cons_cons (hK _ hm.2.2.2.1 _ hm.2.2.2.2 hneq5.2.2.2.2.2.2.2.2.2) (List.isChain_singleton _))))))))
    · refine cycle_of_list (by omega) [w1, e1, w2, p0, p1, w3, p2, p3, p4] rfl ?_ ?_ (by rw [hp4]; exact hw1k5.symm)
      · simp [hww.1, hww.2.1, hww.2.2, he1w.1.symm, he1w.2.1, he1w.2.2,
              hn0.1.symm, hn0.2.1.symm, hn0.2.2.1.symm, hn0.2.2.2.symm, hn0.2.2.2,
              hn1.1.symm, hn1.2.1.symm, hn1.2.2.1.symm, hn1.2.2.2.symm, hn1.2.2.2,
              hn2.1.symm, hn2.2.1.symm, hn2.2.2.1.symm, hn2.2.2.2.symm,
              hn3.1.symm, hn3.2.1.symm, hn3.2.2.1.symm, hn3.2.2.2.symm,
              hn4.1.symm, hn4.2.1.symm, hn4.2.2.1.symm, hn4.2.2.2.symm,
              hneq5.1, hneq5.2.1, hneq5.2.2.1, hneq5.2.2.2.1, hneq5.2.2.2.2.1,
              hneq5.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.2.2]
      · exact List.IsChain.cons_cons hew1.symm (List.IsChain.cons_cons hew2
          (List.IsChain.cons_cons (hp0 ▸ hw2k1) (List.IsChain.cons_cons (hK _ hm.1 _ hm.2.1 hneq5.1)
          (List.IsChain.cons_cons h31.symm (List.IsChain.cons_cons h32
          (List.IsChain.cons_cons (hK _ hm.2.2.1 _ hm.2.2.2.1 hneq5.2.2.2.2.2.2.2.1)
          (List.IsChain.cons_cons (hK _ hm.2.2.2.1 _ hm.2.2.2.2 hneq5.2.2.2.2.2.2.2.2.2) (List.isChain_singleton _))))))))
    · refine cycle_of_list (by omega) [w1, e1, w2, p0, p1, p2, p3, w3, p4] rfl ?_ ?_ (by rw [hp4]; exact hw1k5.symm)
      · simp [hww.1, hww.2.1, hww.2.2, he1w.1.symm, he1w.2.1, he1w.2.2,
              hn0.1.symm, hn0.2.1.symm, hn0.2.2.1.symm, hn0.2.2.2.symm, hn0.2.2.2,
              hn1.1.symm, hn1.2.1.symm, hn1.2.2.1.symm, hn1.2.2.2.symm, hn1.2.2.2,
              hn2.1.symm, hn2.2.1.symm, hn2.2.2.1.symm, hn2.2.2.2.symm, hn2.2.2.2,
              hn3.1.symm, hn3.2.1.symm, hn3.2.2.1.symm, hn3.2.2.2.symm, hn3.2.2.2,
              hn4.1.symm, hn4.2.1.symm, hn4.2.2.1.symm, hn4.2.2.2.symm,
              hneq5.1, hneq5.2.1, hneq5.2.2.1, hneq5.2.2.2.1, hneq5.2.2.2.2.1,
              hneq5.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.2.1, hneq5.2.2.2.2.2.2.2.2.2]
      · exact List.IsChain.cons_cons hew1.symm (List.IsChain.cons_cons hew2
          (List.IsChain.cons_cons (hp0 ▸ hw2k1) (List.IsChain.cons_cons (hK _ hm.1 _ hm.2.1 hneq5.1)
          (List.IsChain.cons_cons (hK _ hm.2.1 _ hm.2.2.1 hneq5.2.2.2.2.1)
          (List.IsChain.cons_cons (hK _ hm.2.2.1 _ hm.2.2.2.1 hneq5.2.2.2.2.2.2.2.1)
          (List.IsChain.cons_cons h33.symm (List.IsChain.cons_cons h34 (List.isChain_singleton _))))))))
  -- Place (a, b) among {k1, ..., k5} depending on overlap with {k1, k5}:
  by_cases ha1 : a = k1
  · subst ha1
    have hb5 : b ≠ k5 := fun h => hnab1 ⟨rfl, h⟩
    let R := K \ {a, b, k5}
    have hRsub : ({a, b, k5} : Finset (Fin 13)) ⊆ K := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hRc : R.card = 2 := by
      dsimp only [R]; rw [Finset.card_sdiff_of_subset hRsub, hKc, Finset.card_insert_of_notMem (by simp [hab, h15]), Finset.card_pair hb5]
    have eR := R.equivFinOfCardEq hRc
    let r0 := (eR.symm 0).1; let r1 := (eR.symm 1).1
    have hr0 := Finset.mem_sdiff.mp (eR.symm 0).2; have hr1 := Finset.mem_sdiff.mp (eR.symm 1).2
    have h01 : r0 ≠ r1 := fun h => by have := eR.symm.injective (Subtype.ext h); simp at this
    refine hbuild a b r0 r1 k5 (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl; exact haK; exact hbK; exact hr0.1; exact hr1.1; exact hk5K)
      ?_ rfl rfl (Or.inl ⟨hw3a, hw3b⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr0 hr1
    dsimp only [r0, r1]
    simp [hab, h15, hb5, h01, Ne.symm hr0.2.1, Ne.symm hr0.2.2.1, hr0.2.2.2, Ne.symm hr1.2.1, Ne.symm hr1.2.2.1, hr1.2.2.2]
  · by_cases hb1 : b = k1
    · subst hb1
      have ha5 : a ≠ k5 := fun h => hnab2 ⟨h, rfl⟩
      let R := K \ {b, a, k5}
      have hRsub : ({b, a, k5} : Finset (Fin 13)) ⊆ K := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hRc : R.card = 2 := by
        dsimp only [R]; rw [Finset.card_sdiff_of_subset hRsub, hKc, Finset.card_insert_of_notMem (by simp [hab.symm, h15]), Finset.card_pair ha5]
      have eR := R.equivFinOfCardEq hRc
      let r0 := (eR.symm 0).1; let r1 := (eR.symm 1).1
      have hr0 := Finset.mem_sdiff.mp (eR.symm 0).2; have hr1 := Finset.mem_sdiff.mp (eR.symm 1).2
      have h01 : r0 ≠ r1 := fun h => by have := eR.symm.injective (Subtype.ext h); simp at this
      refine hbuild b a r0 r1 k5 (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl; exact hbK; exact haK; exact hr0.1; exact hr1.1; exact hk5K)
        ?_ rfl rfl (Or.inl ⟨hw3b, hw3a⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr0 hr1
      dsimp only [r0, r1]
      simp [hab.symm, h15, ha5, h01, Ne.symm hr0.2.1, Ne.symm hr0.2.2.1, hr0.2.2.2, Ne.symm hr1.2.1, Ne.symm hr1.2.2.1, hr1.2.2.2]
    · by_cases ha5 : a = k5
      · subst ha5
        let R := K \ {k1, b, a}
        have hRsub : ({k1, b, a} : Finset (Fin 13)) ⊆ K := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        have hRc : R.card = 2 := by
          dsimp only [R]; rw [Finset.card_sdiff_of_subset hRsub, hKc, Finset.card_insert_of_notMem (by simp [Ne.symm hb1, h15]), Finset.card_pair hab.symm]
        have eR := R.equivFinOfCardEq hRc
        let r0 := (eR.symm 0).1; let r1 := (eR.symm 1).1
        have hr0 := Finset.mem_sdiff.mp (eR.symm 0).2; have hr1 := Finset.mem_sdiff.mp (eR.symm 1).2
        have h01 : r0 ≠ r1 := fun h => by have := eR.symm.injective (Subtype.ext h); simp at this
        refine hbuild k1 r0 r1 b a (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl; exact hk1K; exact hr0.1; exact hr1.1; exact hbK; exact haK)
          ?_ rfl rfl (Or.inr (Or.inr ⟨hw3b, hw3a⟩))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr0 hr1
        dsimp only [r0, r1]
        simp [Ne.symm hb1, h15, hab.symm, h01, Ne.symm hr0.2.1, hr0.2.2.1, hr0.2.2.2, Ne.symm hr1.2.1, hr1.2.2.1, hr1.2.2.2]
      · by_cases hb5 : b = k5
        · subst hb5
          let R := K \ {k1, a, b}
          have hRsub : ({k1, a, b} : Finset (Fin 13)) ⊆ K := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hRc : R.card = 2 := by
            dsimp only [R]; rw [Finset.card_sdiff_of_subset hRsub, hKc, Finset.card_insert_of_notMem (by simp [Ne.symm ha1, h15]), Finset.card_pair hab]
          have eR := R.equivFinOfCardEq hRc
          let r0 := (eR.symm 0).1; let r1 := (eR.symm 1).1
          have hr0 := Finset.mem_sdiff.mp (eR.symm 0).2; have hr1 := Finset.mem_sdiff.mp (eR.symm 1).2
          have h01 : r0 ≠ r1 := fun h => by have := eR.symm.injective (Subtype.ext h); simp at this
          refine hbuild k1 r0 r1 a b (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl; exact hk1K; exact hr0.1; exact hr1.1; exact haK; exact hbK)
            ?_ rfl rfl (Or.inr (Or.inr ⟨hw3a, hw3b⟩))
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr0 hr1
          dsimp only [r0, r1]
          simp [Ne.symm ha1, h15, hab, h01, Ne.symm hr0.2.1, hr0.2.2.1, hr0.2.2.2, Ne.symm hr1.2.1, hr1.2.2.1, hr1.2.2.2]
        · let R := K \ {k1, a, b, k5}
          have hRsub : ({k1, a, b, k5} : Finset (Fin 13)) ⊆ K := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hRc : R.card = 1 := by
            dsimp only [R]; rw [Finset.card_sdiff_of_subset hRsub, hKc,
              Finset.card_insert_of_notMem (by simp [Ne.symm ha1, Ne.symm hb1, h15]),
              Finset.card_insert_of_notMem (by simp [hab, ha5]), Finset.card_pair hb5]
          obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
          have hr0' := Finset.mem_sdiff.mp hr0
          refine hbuild k1 a b r0 k5 (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl; exact hk1K; exact haK; exact hbK; exact hr0'.1; exact hk5K)
            ?_ rfl rfl (Or.inr (Or.inl ⟨hw3a, hw3b⟩))
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr0'
          simp [Ne.symm ha1, Ne.symm hb1, h15, hab, ha5, hb5, Ne.symm hr0'.2.1, Ne.symm hr0'.2.2.1, Ne.symm hr0'.2.2.2.1, hr0'.2.2.2.2]

private lemma linear_forest_K6 {H : SimpleGraph (Fin 13)} [DecidableRel H.Adj]
    {K : Finset (Fin 13)} (hKcard : K.card = 6) {w1 w2 w3 : Fin 13}
    (hd1 : 3 ≤ (K.filter (H.Adj w1)).card) (hd2 : 3 ≤ (K.filter (H.Adj w2)).card)
    (hd3 : 3 ≤ (K.filter (H.Adj w3)).card)
    (hAllEq3 : ¬ ∃ S0 : Finset (Fin 13), S0.card = 3 ∧
      K.filter (H.Adj w1) = S0 ∧ K.filter (H.Adj w2) = S0 ∧ K.filter (H.Adj w3) = S0) :
    ∃ (k0 k1 k2 k3 k4 k5 : Fin 13) (p1 p2 p3 : Fin 13),
      [p1, p2, p3].Perm [w1, w2, w3] ∧ [k0, k1, k2, k3, k4, k5].Nodup ∧
      ({k0, k1, k2, k3, k4, k5} : Finset (Fin 13)) ⊆ K ∧
      ((H.Adj p1 k5 ∧ H.Adj p1 k0 ∧ H.Adj p2 k0 ∧ H.Adj p2 k1 ∧ H.Adj p3 k1 ∧ H.Adj p3 k2) ∨
       (H.Adj p1 k5 ∧ H.Adj p1 k0 ∧ H.Adj p2 k0 ∧ H.Adj p2 k1 ∧ H.Adj p3 k2 ∧ H.Adj p3 k3) ∨
       (H.Adj p1 k5 ∧ H.Adj p1 k0 ∧ H.Adj p2 k1 ∧ H.Adj p2 k2 ∧ H.Adj p3 k3 ∧ H.Adj p3 k4)) := by
  have hperm : ∃ p1 p2 p3 : Fin 13, [p1, p2, p3].Perm [w1, w2, w3] ∧
      (4 ≤ (K.filter (H.Adj p3)).card ∨ ∃ a ∈ K.filter (H.Adj p1), a ∉ K.filter (H.Adj p3)) := by
    by_cases h41 : 4 ≤ (K.filter (H.Adj w1)).card
    · exact ⟨w2, w3, w1, (List.Perm.cons w2 (List.Perm.swap w1 w3 [])).trans (List.Perm.swap w1 w2 [w3]), Or.inl h41⟩
    · by_cases h42 : 4 ≤ (K.filter (H.Adj w2)).card
      · exact ⟨w1, w3, w2, List.Perm.cons w1 (List.Perm.swap w2 w3 []), Or.inl h42⟩
      · by_cases h43 : 4 ≤ (K.filter (H.Adj w3)).card
        · exact ⟨w1, w2, w3, List.Perm.refl _, Or.inl h43⟩
        · have hc1 : (K.filter (H.Adj w1)).card = 3 := by omega
          have hc2 : (K.filter (H.Adj w2)).card = 3 := by omega
          have hc3 : (K.filter (H.Adj w3)).card = 3 := by omega
          by_cases h13 : K.filter (H.Adj w1) = K.filter (H.Adj w3)
          · have h23 : K.filter (H.Adj w2) ≠ K.filter (H.Adj w3) :=
              fun h => hAllEq3 ⟨K.filter (H.Adj w3), hc3, h13, h, rfl⟩
            have hex : ∃ a ∈ K.filter (H.Adj w2), a ∉ K.filter (H.Adj w3) := by
              by_contra hsub; push Not at hsub
              exact h23 (Finset.eq_of_subset_of_card_le hsub (by omega))
            exact ⟨w2, w1, w3, List.Perm.swap _ _ _, Or.inr hex⟩
          · have hex : ∃ a ∈ K.filter (H.Adj w1), a ∉ K.filter (H.Adj w3) := by
              by_contra hsub; push Not at hsub
              exact h13 (Finset.eq_of_subset_of_card_le hsub (by omega))
            exact ⟨w1, w2, w3, List.Perm.refl _, Or.inr hex⟩
  obtain ⟨p1, p2, p3, hpm, hcond⟩ := hperm
  have hdeg3 : ∀ x ∈ ([p1, p2, p3] : List (Fin 13)), 3 ≤ (K.filter (H.Adj x)).card := fun x hx => by
    have h := (hpm.mem_iff).mp hx; simp at h
    rcases h with rfl | rfl | rfl; exact hd1; exact hd2; exact hd3
  let T1 := K.filter (H.Adj p1); let T2 := K.filter (H.Adj p2); let T3 := K.filter (H.Adj p3)
  have hT1c : 3 ≤ T1.card := hdeg3 p1 (by simp)
  have hT2c : 3 ≤ T2.card := hdeg3 p2 (by simp)
  have hT3c : 3 ≤ T3.card := hdeg3 p3 (by simp)
  obtain ⟨k5, hk5, hk5_cond⟩ : ∃ k5 ∈ T1, 4 ≤ T3.card ∨ k5 ∉ T3 := by
    rcases hcond with h4 | ⟨a, ha, ha3⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T1.card); exact ⟨x, hx, Or.inl h4⟩
    · exact ⟨a, ha, Or.inr ha3⟩
  obtain ⟨k0, hk0_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk5]; omega : 0 < (T1.erase k5).card)
  have hk0 := (Finset.mem_erase.mp hk0_er).2; have h05 := (Finset.mem_erase.mp hk0_er).1
  have hT2_er : 2 ≤ (T2.erase k5).card := by
    by_cases h : k5 ∈ T2; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := exists_two_mem hT2_er
  have hu2 := (Finset.mem_erase.mp hu).2; have hu5 := (Finset.mem_erase.mp hu).1
  have hv2 := (Finset.mem_erase.mp hv).2; have hv5 := (Finset.mem_erase.mp hv).1
  have hpad4 : ∀ a0 a1 a2 a3 : Fin 13, a0 ∈ K → a1 ∈ K → a2 ∈ K → a3 ∈ K →
      [a0, a1, a2, a3].Nodup → ∃ a4 a5 : Fin 13, a4 ∈ K ∧ a5 ∈ K ∧ [a0, a1, a2, a3, a4, a5].Nodup := by
    intro a0 a1 a2 a3 h0 h1 h2 h3 hnd4
    let S4 : Finset (Fin 13) := {a0, a1, a2, a3}
    have hS4sub : S4 ⊆ K := by intro x hx; simp [S4] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hS4c : S4.card = 4 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd4
      dsimp only [S4]
      rw [Finset.card_insert_of_notMem (by simp [hnd4.1.1, hnd4.1.2.1, hnd4.1.2.2]),
          Finset.card_insert_of_notMem (by simp [hnd4.2.1.1, hnd4.2.1.2]), Finset.card_pair hnd4.2.2]
    obtain ⟨a4, ha4, a5, ha5, h45⟩ := exists_two_mem (by rw [Finset.card_sdiff_of_subset hS4sub, hKcard, hS4c] : 2 ≤ (K \ S4).card)
    have h4' := Finset.mem_sdiff.mp ha4; have h5' := Finset.mem_sdiff.mp ha5
    refine ⟨a4, a5, h4'.1, h5'.1, ?_⟩
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at h4' h5'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd4 ⊢
    exact ⟨⟨hnd4.1.1, hnd4.1.2.1, hnd4.1.2.2, Ne.symm h4'.2.1, Ne.symm h5'.2.1⟩,
           ⟨hnd4.2.1.1, hnd4.2.1.2, Ne.symm h4'.2.2.1, Ne.symm h5'.2.2.1⟩,
           ⟨hnd4.2.2, Ne.symm h4'.2.2.2.1, Ne.symm h5'.2.2.2.1⟩, ⟨Ne.symm h4'.2.2.2.2, Ne.symm h5'.2.2.2.2⟩, h45⟩
  have hpad5 : ∀ a0 a1 a2 a3 a4 : Fin 13, a0 ∈ K → a1 ∈ K → a2 ∈ K → a3 ∈ K → a4 ∈ K →
      [a0, a1, a2, a3, a4].Nodup → ∃ a5 : Fin 13, a5 ∈ K ∧ [a0, a1, a2, a3, a4, a5].Nodup := by
    intro a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 hnd5
    let S5 : Finset (Fin 13) := {a0, a1, a2, a3, a4}
    have hS5sub : S5 ⊆ K := by intro x hx; simp [S5] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hS5c : S5.card = 5 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd5
      dsimp only [S5]
      rw [Finset.card_insert_of_notMem (by simp [hnd5.1.1, hnd5.1.2.1, hnd5.1.2.2.1, hnd5.1.2.2.2]),
          Finset.card_insert_of_notMem (by simp [hnd5.2.1.1, hnd5.2.1.2.1, hnd5.2.1.2.2]),
          Finset.card_insert_of_notMem (by simp [hnd5.2.2.1.1, hnd5.2.2.1.2]), Finset.card_pair hnd5.2.2.2]
    obtain ⟨a5, ha5⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hS5sub, hKcard, hS5c]; omega : 0 < (K \ S5).card)
    have h5' := Finset.mem_sdiff.mp ha5
    refine ⟨a5, h5'.1, ?_⟩
    simp only [S5, Finset.mem_insert, Finset.mem_singleton, not_or] at h5'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd5 ⊢
    exact ⟨⟨hnd5.1.1, hnd5.1.2.1, hnd5.1.2.2.1, hnd5.1.2.2.2, Ne.symm h5'.2.1⟩,
           ⟨hnd5.2.1.1, hnd5.2.1.2.1, hnd5.2.1.2.2, Ne.symm h5'.2.2.1⟩,
           ⟨hnd5.2.2.1.1, hnd5.2.2.1.2, Ne.symm h5'.2.2.2.1⟩, ⟨hnd5.2.2.2, Ne.symm h5'.2.2.2.2.1⟩, Ne.symm h5'.2.2.2.2.2⟩
  have hP3 : ∀ k1 ∈ T2, k1 ≠ k5 → k1 ≠ k0 → k0 ∈ T2 →
      ∃ (a0 a1 a2 a3 a4 a5 : Fin 13) (q1 q2 q3 : Fin 13),
        [q1, q2, q3].Perm [w1, w2, w3] ∧ [a0, a1, a2, a3, a4, a5].Nodup ∧
        ({a0, a1, a2, a3, a4, a5} : Finset (Fin 13)) ⊆ K ∧
        ((H.Adj q1 a5 ∧ H.Adj q1 a0 ∧ H.Adj q2 a0 ∧ H.Adj q2 a1 ∧ H.Adj q3 a1 ∧ H.Adj q3 a2) ∨
         (H.Adj q1 a5 ∧ H.Adj q1 a0 ∧ H.Adj q2 a0 ∧ H.Adj q2 a1 ∧ H.Adj q3 a2 ∧ H.Adj q3 a3) ∨
         (H.Adj q1 a5 ∧ H.Adj q1 a0 ∧ H.Adj q2 a1 ∧ H.Adj q2 a2 ∧ H.Adj q3 a3 ∧ H.Adj q3 a4)) := by
    intro k1 hk1 hk15 hk10 hk02
    have hT3' : 2 ≤ (T3.erase k0).card := by
      by_cases h : k0 ∈ T3; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
    have hex_x : ∃ x ∈ T3, x ≠ k0 ∧ x ≠ k5 ∧ x ≠ k1 := by
      rcases hk5_cond with h4 | h5n
      · have hpos : 0 < (((T3.erase k0).erase k5).erase k1).card := by
          have h1 : (T3.erase k0).card ≥ 3 := by by_cases h : k0 ∈ T3; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
          have h2 : ((T3.erase k0).erase k5).card ≥ 2 := by by_cases h : k5 ∈ T3.erase k0; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
          by_cases h : k1 ∈ (T3.erase k0).erase k5; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
      · have hpos : 0 < ((T3.erase k0).erase k1).card := by
          by_cases h : k1 ∈ T3.erase k0; rw [Finset.card_erase_of_mem h]; omega; rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hx3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        exact ⟨x, hx3, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, fun h => h5n (h ▸ hx3), (Finset.mem_erase.mp hx).1⟩
    obtain ⟨x, hx3, hx0, hx5, hx1⟩ := hex_x
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0, hx3⟩)]; omega : 0 < ((T3.erase k0).erase x).card)
    have hy3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
    have hy0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    have hyx := (Finset.mem_erase.mp hy).1
    by_cases hy1 : y = k1
    · subst hy1
      obtain ⟨a3, a4, ha3K, ha4K, hnd6⟩ := hpad4 k0 y x k5 (Finset.mem_filter.mp hk0).1 (Finset.mem_filter.mp hk1).1
        (Finset.mem_filter.mp hx3).1 (Finset.mem_filter.mp hk5).1 (by simp [hk10.symm, hx0.symm, h05, hx1.symm, hk15, hx5])
      let f6 : Fin 6 → Fin 13 := ![k0, y, x, k5, a3, a4]
      refine ⟨k0, y, x, a3, a4, k5, p1, p2, p3, hpm,
        (perm6_of_map f6 [0, 1, 2, 4, 5, 3] (by decide)).nodup_iff.mpr hnd6, ?_,
        Or.inl ⟨(Finset.mem_filter.mp hk5).2, (Finset.mem_filter.mp hk0).2, (Finset.mem_filter.mp hk02).2,
                (Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hy3).2, (Finset.mem_filter.mp hx3).2⟩⟩
      intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      exact (Finset.mem_filter.mp hk0).1; exact (Finset.mem_filter.mp hk1).1; exact (Finset.mem_filter.mp hx3).1; exact ha3K; exact ha4K; exact (Finset.mem_filter.mp hk5).1
    · by_cases hy5 : y = k5
      · subst hy5
        obtain ⟨a3, a4, ha3K, ha4K, hnd6⟩ := hpad4 k0 y x k1 (Finset.mem_filter.mp hk0).1 (Finset.mem_filter.mp hk5).1
          (Finset.mem_filter.mp hx3).1 (Finset.mem_filter.mp hk1).1 (by simp [h05, hx0.symm, hk10.symm, hx5.symm, hk15.symm, hx1])
        let f6 : Fin 6 → Fin 13 := ![k0, y, x, k1, a3, a4]
        refine ⟨k0, y, x, a3, a4, k1, p2, p1, p3, (List.Perm.swap _ _ _).trans hpm,
          (perm6_of_map f6 [0, 1, 2, 4, 5, 3] (by decide)).nodup_iff.mpr hnd6, ?_,
          Or.inl ⟨(Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hk02).2, (Finset.mem_filter.mp hk0).2,
                  (Finset.mem_filter.mp hk5).2, (Finset.mem_filter.mp hy3).2, (Finset.mem_filter.mp hx3).2⟩⟩
        intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        exact (Finset.mem_filter.mp hk0).1; exact (Finset.mem_filter.mp hk5).1; exact (Finset.mem_filter.mp hx3).1; exact ha3K; exact ha4K; exact (Finset.mem_filter.mp hk1).1
      · obtain ⟨a4, ha4K, hnd6⟩ := hpad5 k0 k1 x y k5 (Finset.mem_filter.mp hk0).1 (Finset.mem_filter.mp hk1).1
          (Finset.mem_filter.mp hx3).1 (Finset.mem_filter.mp hy3).1 (Finset.mem_filter.mp hk5).1
          (by simp [hk10.symm, hx0.symm, hy0.symm, h05, hx1.symm, Ne.symm hy1, hk15, hyx.symm, hx5, hy5])
        let f6 : Fin 6 → Fin 13 := ![k0, k1, x, y, k5, a4]
        refine ⟨k0, k1, x, y, a4, k5, p1, p2, p3, hpm,
          (perm6_of_map f6 [0, 1, 2, 3, 5, 4] (by decide)).nodup_iff.mpr hnd6, ?_,
          Or.inr (Or.inl ⟨(Finset.mem_filter.mp hk5).2, (Finset.mem_filter.mp hk0).2, (Finset.mem_filter.mp hk02).2,
                          (Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hx3).2, (Finset.mem_filter.mp hy3).2⟩)⟩
        intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        exact (Finset.mem_filter.mp hk0).1; exact (Finset.mem_filter.mp hk1).1; exact (Finset.mem_filter.mp hx3).1; exact (Finset.mem_filter.mp hy3).1; exact ha4K; exact (Finset.mem_filter.mp hk5).1
  by_cases hu0 : u = k0
  · subst hu0; exact hP3 v hv2 hv5 huv.symm hu2
  · by_cases hv0 : v = k0
    · subst hv0; exact hP3 u hu2 hu5 huv hv2
    · obtain ⟨x, hx3, y, hy3, hxy, hne1, hne2⟩ := exists_avoid_two_pairs hT3c k5 k0 u v
      obtain ⟨r0, r1, hr0K, hr1K, hnd6⟩ := hpad4 k0 u v k5 (Finset.mem_filter.mp hk0).1 (Finset.mem_filter.mp hu2).1
        (Finset.mem_filter.mp hv2).1 (Finset.mem_filter.mp hk5).1 (by simp [Ne.symm hu0, Ne.symm hv0, h05, huv, hu5, hv5])
      have hall6 : ∀ z ∈ K, z = k0 ∨ z = u ∨ z = v ∨ z = k5 ∨ z = r0 ∨ z = r1 := by
        intro z hz
        let S6 : Finset (Fin 13) := {k0, u, v, k5, r0, r1}
        have hS6sub : S6 ⊆ K := by
          intro q hq; simp [S6] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
          exact (Finset.mem_filter.mp hk0).1; exact (Finset.mem_filter.mp hu2).1; exact (Finset.mem_filter.mp hv2).1
          exact (Finset.mem_filter.mp hk5).1; exact hr0K; exact hr1K
        have hS6c : S6.card = 6 := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd6
          dsimp only [S6]
          rw [Finset.card_insert_of_notMem (by simp [hnd6.1.1, hnd6.1.2.1, hnd6.1.2.2.1, hnd6.1.2.2.2.1, hnd6.1.2.2.2.2]),
              Finset.card_insert_of_notMem (by simp [hnd6.2.1.1, hnd6.2.1.2.1, hnd6.2.1.2.2.1, hnd6.2.1.2.2.2]),
              Finset.card_insert_of_notMem (by simp [hnd6.2.2.1.1, hnd6.2.2.1.2.1, hnd6.2.2.1.2.2]),
              Finset.card_insert_of_notMem (by simp [hnd6.2.2.2.1.1, hnd6.2.2.2.1.2]), Finset.card_pair hnd6.2.2.2.2]
        have heq : S6 = K := Finset.eq_of_subset_of_card_le hS6sub (by omega)
        have := heq.symm ▸ hz; simpa [S6] using this
      have hK_all : k0 ∈ K ∧ u ∈ K ∧ v ∈ K ∧ k5 ∈ K ∧ r0 ∈ K ∧ r1 ∈ K :=
        ⟨(Finset.mem_filter.mp hk0).1, (Finset.mem_filter.mp hu2).1, (Finset.mem_filter.mp hv2).1,
         (Finset.mem_filter.mp hk5).1, hr0K, hr1K⟩
      let f6 : Fin 6 → Fin 13 := ![k0, u, v, k5, r0, r1]
      let f3 : Fin 3 → Fin 13 := ![p1, p2, p3]
      have hpm231 : [p2, p3, p1].Perm [w1, w2, w3] :=
        (perm3_of_map f3 [1, 2, 0] (by decide)).trans hpm
      have hpm132 : [p1, p3, p2].Perm [w1, w2, w3] :=
        (perm3_of_map f3 [0, 2, 1] (by decide)).trans hpm
      have hnd_p : ∀ p : List (Fin 6), p.Perm [0, 1, 2, 3, 4, 5] → (p.map f6).Nodup :=
        fun p hp => (perm6_of_map f6 p hp).nodup_iff.mpr hnd6
      have hsub_p : ∀ a0 a1 a2 a3 a4 a5 : Fin 13,
          a0 ∈ K → a1 ∈ K → a2 ∈ K → a3 ∈ K → a4 ∈ K → a5 ∈ K →
          ({a0, a1, a2, a3, a4, a5} : Finset (Fin 13)) ⊆ K := by
        intro a0 a1 a2 a3 a4 a5 h0 h1 h2 h3 h4 h5 z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hx_cases := hall6 x (Finset.mem_filter.mp hx3).1
      have hy_cases := hall6 y (Finset.mem_filter.mp hy3).1
      have h_p1_k5 := (Finset.mem_filter.mp hk5).2; have h_p1_k0 := (Finset.mem_filter.mp hk0).2
      have h_p2_u := (Finset.mem_filter.mp hu2).2; have h_p2_v := (Finset.mem_filter.mp hv2).2
      have h_p3_x := (Finset.mem_filter.mp hx3).2; have h_p3_y := (Finset.mem_filter.mp hy3).2
      rcases hx_cases with hx | hx | hx | hx | hx | hx <;>
      rcases hy_cases with hy | hy | hy | hy | hy | hy
      all_goals try exact False.elim (hxy (hx.trans hy.symm))
      all_goals try exact False.elim (hne1 (Or.inl ⟨hx, hy⟩))
      all_goals try exact False.elim (hne1 (Or.inr ⟨hx, hy⟩))
      all_goals try exact False.elim (hne2 (Or.inl ⟨hx, hy⟩))
      all_goals try exact False.elim (hne2 (Or.inr ⟨hx, hy⟩))
      all_goals rw [hx] at h_p3_x; rw [hy] at h_p3_y
      · exact ⟨k0, u, v, r0, r1, k5, p1, p3, p2, hpm132,
          hnd_p [0, 1, 2, 4, 5, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1,
          Or.inl ⟨h_p1_k5, h_p1_k0, h_p3_x, h_p3_y, h_p2_u, h_p2_v⟩⟩
      · exact ⟨k0, v, u, r0, r1, k5, p1, p3, p2, hpm132,
          hnd_p [0, 2, 1, 4, 5, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.2.1 hK_all.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1,
          Or.inl ⟨h_p1_k5, h_p1_k0, h_p3_x, h_p3_y, h_p2_v, h_p2_u⟩⟩
      · exact ⟨k0, r0, u, v, r1, k5, p1, p3, p2, hpm132,
          hnd_p [0, 4, 1, 2, 5, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.2.2.2.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1,
          Or.inr (Or.inl ⟨h_p1_k5, h_p1_k0, h_p3_x, h_p3_y, h_p2_u, h_p2_v⟩)⟩
      · exact ⟨k0, r1, u, v, r0, k5, p1, p3, p2, hpm132,
          hnd_p [0, 5, 1, 2, 4, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.2.2.2.2 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.1,
          Or.inr (Or.inl ⟨h_p1_k5, h_p1_k0, h_p3_x, h_p3_y, h_p2_u, h_p2_v⟩)⟩
      · exact ⟨k0, u, v, r0, r1, k5, p1, p3, p2, hpm132,
          hnd_p [0, 1, 2, 4, 5, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1,
          Or.inl ⟨h_p1_k5, h_p1_k0, h_p3_y, h_p3_x, h_p2_u, h_p2_v⟩⟩
      · exact ⟨k5, u, v, r0, r1, k0, p1, p3, p2, hpm132,
          hnd_p [3, 1, 2, 4, 5, 0] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.2.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.1,
          Or.inl ⟨h_p1_k0, h_p1_k5, h_p3_y, h_p3_x, h_p2_u, h_p2_v⟩⟩
      · exact ⟨u, r0, k5, k0, r1, v, p2, p3, p1, hpm231,
          hnd_p [1, 4, 3, 0, 5, 2] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.1 hK_all.1 hK_all.2.2.2.2.2 hK_all.2.2.1,
          Or.inr (Or.inl ⟨h_p2_v, h_p2_u, h_p3_x, h_p3_y, h_p1_k5, h_p1_k0⟩)⟩
      · exact ⟨u, r1, k5, k0, r0, v, p2, p3, p1, hpm231,
          hnd_p [1, 5, 3, 0, 4, 2] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1 hK_all.1 hK_all.2.2.2.2.1 hK_all.2.2.1,
          Or.inr (Or.inl ⟨h_p2_v, h_p2_u, h_p3_x, h_p3_y, h_p1_k5, h_p1_k0⟩)⟩
      · exact ⟨k0, v, u, r0, r1, k5, p1, p3, p2, hpm132,
          hnd_p [0, 2, 1, 4, 5, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.2.1 hK_all.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1,
          Or.inl ⟨h_p1_k5, h_p1_k0, h_p3_y, h_p3_x, h_p2_v, h_p2_u⟩⟩
      · exact ⟨k5, v, u, r0, r1, k0, p1, p3, p2, hpm132,
          hnd_p [3, 2, 1, 4, 5, 0] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.2.1 hK_all.2.2.1 hK_all.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.1,
          Or.inl ⟨h_p1_k0, h_p1_k5, h_p3_y, h_p3_x, h_p2_v, h_p2_u⟩⟩
      · exact ⟨v, r0, k5, k0, r1, u, p2, p3, p1, hpm231,
          hnd_p [2, 4, 3, 0, 5, 1] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.1 hK_all.1 hK_all.2.2.2.2.2 hK_all.2.1,
          Or.inr (Or.inl ⟨h_p2_u, h_p2_v, h_p3_x, h_p3_y, h_p1_k5, h_p1_k0⟩)⟩
      · exact ⟨v, r1, k5, k0, r0, u, p2, p3, p1, hpm231,
          hnd_p [2, 5, 3, 0, 4, 1] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1 hK_all.1 hK_all.2.2.2.2.1 hK_all.2.1,
          Or.inr (Or.inl ⟨h_p2_u, h_p2_v, h_p3_x, h_p3_y, h_p1_k5, h_p1_k0⟩)⟩
      · exact ⟨k5, u, v, r0, r1, k0, p1, p3, p2, hpm132,
          hnd_p [3, 1, 2, 4, 5, 0] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.2.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.1,
          Or.inl ⟨h_p1_k0, h_p1_k5, h_p3_x, h_p3_y, h_p2_u, h_p2_v⟩⟩
      · exact ⟨k5, v, u, r0, r1, k0, p1, p3, p2, hpm132,
          hnd_p [3, 2, 1, 4, 5, 0] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.2.1 hK_all.2.2.1 hK_all.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.1,
          Or.inl ⟨h_p1_k0, h_p1_k5, h_p3_x, h_p3_y, h_p2_v, h_p2_u⟩⟩
      · exact ⟨k5, r0, u, v, r1, k0, p1, p3, p2, hpm132,
          hnd_p [3, 4, 1, 2, 5, 0] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.2.1 hK_all.2.2.2.2.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.2 hK_all.1,
          Or.inr (Or.inl ⟨h_p1_k0, h_p1_k5, h_p3_x, h_p3_y, h_p2_u, h_p2_v⟩)⟩
      · exact ⟨k5, r1, u, v, r0, k0, p1, p3, p2, hpm132,
          hnd_p [3, 5, 1, 2, 4, 0] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.2.1 hK_all.2.2.2.2.2 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.1,
          Or.inr (Or.inl ⟨h_p1_k0, h_p1_k5, h_p3_x, h_p3_y, h_p2_u, h_p2_v⟩)⟩
      · exact ⟨k0, r0, u, v, r1, k5, p1, p3, p2, hpm132,
          hnd_p [0, 4, 1, 2, 5, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.2.2.2.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1,
          Or.inr (Or.inl ⟨h_p1_k5, h_p1_k0, h_p3_y, h_p3_x, h_p2_u, h_p2_v⟩)⟩
      · exact ⟨u, r0, k5, k0, r1, v, p2, p3, p1, hpm231,
          hnd_p [1, 4, 3, 0, 5, 2] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.1 hK_all.1 hK_all.2.2.2.2.2 hK_all.2.2.1,
          Or.inr (Or.inl ⟨h_p2_v, h_p2_u, h_p3_y, h_p3_x, h_p1_k5, h_p1_k0⟩)⟩
      · exact ⟨v, r0, k5, k0, r1, u, p2, p3, p1, hpm231,
          hnd_p [2, 4, 3, 0, 5, 1] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.1 hK_all.1 hK_all.2.2.2.2.2 hK_all.2.1,
          Or.inr (Or.inl ⟨h_p2_u, h_p2_v, h_p3_y, h_p3_x, h_p1_k5, h_p1_k0⟩)⟩
      · exact ⟨k5, r0, u, v, r1, k0, p1, p3, p2, hpm132,
          hnd_p [3, 4, 1, 2, 5, 0] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.2.1 hK_all.2.2.2.2.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.2 hK_all.1,
          Or.inr (Or.inl ⟨h_p1_k0, h_p1_k5, h_p3_y, h_p3_x, h_p2_u, h_p2_v⟩)⟩
      · exact ⟨k0, u, v, r0, r1, k5, p1, p2, p3, hpm,
          hnd_p [0, 1, 2, 4, 5, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1,
          Or.inr (Or.inr ⟨h_p1_k5, h_p1_k0, h_p2_u, h_p2_v, h_p3_x, h_p3_y⟩)⟩
      · exact ⟨k0, r1, u, v, r0, k5, p1, p3, p2, hpm132,
          hnd_p [0, 5, 1, 2, 4, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.2.2.2.2 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.2.2.2.1,
          Or.inr (Or.inl ⟨h_p1_k5, h_p1_k0, h_p3_y, h_p3_x, h_p2_u, h_p2_v⟩)⟩
      · exact ⟨u, r1, k5, k0, r0, v, p2, p3, p1, hpm231,
          hnd_p [1, 5, 3, 0, 4, 2] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1 hK_all.1 hK_all.2.2.2.2.1 hK_all.2.2.1,
          Or.inr (Or.inl ⟨h_p2_v, h_p2_u, h_p3_y, h_p3_x, h_p1_k5, h_p1_k0⟩)⟩
      · exact ⟨v, r1, k5, k0, r0, u, p2, p3, p1, hpm231,
          hnd_p [2, 5, 3, 0, 4, 1] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.1 hK_all.1 hK_all.2.2.2.2.1 hK_all.2.1,
          Or.inr (Or.inl ⟨h_p2_u, h_p2_v, h_p3_y, h_p3_x, h_p1_k5, h_p1_k0⟩)⟩
      · exact ⟨k5, r1, u, v, r0, k0, p1, p3, p2, hpm132,
          hnd_p [3, 5, 1, 2, 4, 0] (by decide), hsub_p _ _ _ _ _ _ hK_all.2.2.2.1 hK_all.2.2.2.2.2 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.1 hK_all.1,
          Or.inr (Or.inl ⟨h_p1_k0, h_p1_k5, h_p3_y, h_p3_x, h_p2_u, h_p2_v⟩)⟩
      · exact ⟨k0, u, v, r1, r0, k5, p1, p2, p3, hpm,
          hnd_p [0, 1, 2, 5, 4, 3] (by decide), hsub_p _ _ _ _ _ _ hK_all.1 hK_all.2.1 hK_all.2.2.1 hK_all.2.2.2.2.2 hK_all.2.2.2.2.1 hK_all.2.2.2.1,
          Or.inr (Or.inr ⟨h_p1_k5, h_p1_k0, h_p2_u, h_p2_v, h_p3_x, h_p3_y⟩)⟩

private lemma close_same_parity_ua1 {H : SimpleGraph (Fin 13)} [DecidableRel H.Adj]
    {K W Same : Finset (Fin 13)}
    (hKcard : K.card = 5) (hWcard : W.card = 4) (hSame4 : Same.card = 4)
    (hdWK : Disjoint W K) (hdWS : Disjoint W Same) (hdSK : Disjoint Same K)
    (hK_clq : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → H.Adj x y)
    (hW_degSame : ∀ w ∈ W, 1 ≤ (Same.filter (H.Adj w)).card)
    (hW_degK : ∀ w ∈ W, 2 ≤ (K.filter (H.Adj w)).card ∧ 6 ≤ (K.filter (H.Adj w)).card + (Same.filter (H.Adj w)).card) :
    cycleGraph 9 ⊑ H := by
  have eW := W.equivFinOfCardEq hWcard
  let w0 := (eW.symm 0).1; let w1 := (eW.symm 1).1; let w2 := (eW.symm 2).1; let w3 := (eW.symm 3).1
  have hwM : w0 ∈ W ∧ w1 ∈ W ∧ w2 ∈ W ∧ w3 ∈ W := ⟨(eW.symm 0).2, (eW.symm 1).2, (eW.symm 2).2, (eW.symm 3).2⟩
  have hwD : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 :=
    ⟨fun h => by have := eW.symm.injective (Subtype.ext h); simp at this,
     fun h => by have := eW.symm.injective (Subtype.ext h); simp at this,
     fun h => by have := eW.symm.injective (Subtype.ext h); simp at this,
     fun h => by have := eW.symm.injective (Subtype.ext h); simp at this,
     fun h => by have := eW.symm.injective (Subtype.ext h); simp at this,
     fun h => by have := eW.symm.injective (Subtype.ext h); simp at this⟩
  by_cases hSum5 : 5 ≤ ∑ w ∈ W, (Same.filter (H.Adj w)).card
  · have hswap : ∑ w ∈ W, (Same.filter (H.Adj w)).card = ∑ s ∈ Same, (W.filter (H.Adj s)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun w _ => ?_))
      by_cases h : H.Adj w s; rw [if_pos h, if_pos h.symm]; rw [if_neg h, if_neg (fun h' => h h'.symm)]
    have hex_e1 : ∃ e1 ∈ Same, 2 ≤ (W.filter (H.Adj e1)).card := by
      by_contra hall; push Not at hall
      have hle : ∑ s ∈ Same, (W.filter (H.Adj s)).card ≤ 4 := by
        calc _ ≤ ∑ _s ∈ Same, 1 := Finset.sum_le_sum (fun s hs => by have := hall s hs; omega)
          _ = 4 := by simp [hSame4]
      omega
    obtain ⟨e1, he1, he1_2⟩ := hex_e1
    obtain ⟨p1, hp1f, p2, hp2f, hp12⟩ := exists_two_mem he1_2
    have hp1 := (Finset.mem_filter.mp hp1f).1; have he1p1 := (Finset.mem_filter.mp hp1f).2
    have hp2 := (Finset.mem_filter.mp hp2f).1; have he1p2 := (Finset.mem_filter.mp hp2f).2
    obtain ⟨p3, hp3f, p4, hp4f, hp34⟩ := exists_two_mem (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp12.symm, hp2⟩), Finset.card_erase_of_mem hp1, hWcard] :
      2 ≤ ((W.erase p1).erase p2).card)
    have hp3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3f).2).2
    have hp4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp4f).2).2
    have hp3_ne : p3 ≠ p2 ∧ p3 ≠ p1 := ⟨(Finset.mem_erase.mp hp3f).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hp3f).2).1⟩
    have hp4_ne : p4 ≠ p2 ∧ p4 ≠ p1 := ⟨(Finset.mem_erase.mp hp4f).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hp4f).2).1⟩
    by_cases hSame2_3 : ∃ x y : Fin 13, K.filter (H.Adj p1) = {x, y} ∧ K.filter (H.Adj p2) = {x, y} ∧ K.filter (H.Adj p3) = {x, y}
    · by_cases hSame2_4 : ∃ x y : Fin 13, K.filter (H.Adj p1) = {x, y} ∧ K.filter (H.Adj p2) = {x, y} ∧ K.filter (H.Adj p4) = {x, y}
      · obtain ⟨x, y, hx1, hx2, hx3⟩ := hSame2_3
        obtain ⟨x', y', hx1', _, hx4⟩ := hSame2_4
        have hxy_ne : x ≠ y := by
          intro h; subst h; have := (hW_degK p1 hp1).1; rw [hx1] at this; simp at this
        have hSame_all : ∀ p ∈ ({p1, p2, p3, p4} : Finset (Fin 13)), ∀ s ∈ Same, H.Adj p s := by
          intro p hp s hs
          have hpW : p ∈ W := by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption
          have hK2 : (K.filter (H.Adj p)).card ≤ 2 := by
            simp at hp; rcases hp with rfl | rfl | rfl | rfl
            · rw [hx1]; exact Finset.card_le_two
            · rw [hx2]; exact Finset.card_le_two
            · rw [hx3]; exact Finset.card_le_two
            · rw [hx4]; exact Finset.card_le_two
          have hsum6 := (hW_degK p hpW).2
          have hS4 : (Same.filter (H.Adj p)).card = 4 := by
            have := (Finset.card_le_card (Finset.filter_subset (H.Adj p) Same)).trans (le_of_eq hSame4); omega
          have heq : Same.filter (H.Adj p) = Same := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          exact (Finset.mem_filter.mp (heq ▸ hs)).2
        have hxK : x ∈ K := (Finset.mem_filter.mp (hx1.symm ▸ Finset.mem_insert_self x {y})).1
        have hyK : y ∈ K := (Finset.mem_filter.mp (hx1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
        have hp1y : H.Adj p1 y := (Finset.mem_filter.mp (hx1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
        have hp4x : H.Adj p4 x := by
          have hxm : x ∈ K.filter (H.Adj p4) := by rw [hx4, ← hx1', hx1]; simp
          exact (Finset.mem_filter.mp hxm).2
        have eS := Same.equivFinOfCardEq hSame4
        let s0 := (eS.symm 0).1; let s1 := (eS.symm 1).1; let s2 := (eS.symm 2).1
        have hsM : s0 ∈ Same ∧ s1 ∈ Same ∧ s2 ∈ Same := ⟨(eS.symm 0).2, (eS.symm 1).2, (eS.symm 2).2⟩
        have hsD : s0 ≠ s1 ∧ s0 ≠ s2 ∧ s1 ≠ s2 :=
          ⟨fun h => by have := eS.symm.injective (Subtype.ext h); simp at this,
           fun h => by have := eS.symm.injective (Subtype.ext h); simp at this,
           fun h => by have := eS.symm.injective (Subtype.ext h); simp at this⟩
        let l : List (Fin 13) := [p1, s0, p2, s1, p3, s2, p4, x, y]
        have hnd : l.Nodup := by
          have hw_nS : ∀ w ∈ W, ∀ s ∈ Same, w ≠ s := fun w hw s hs h => Finset.disjoint_left.mp hdWS hw (h ▸ hs)
          have hw_nK : ∀ w ∈ W, ∀ k ∈ K, w ≠ k := fun w hw k hk h => Finset.disjoint_left.mp hdWK hw (h ▸ hk)
          have hs_nK : ∀ s ∈ Same, ∀ k ∈ K, s ≠ k := fun s hs k hk h => Finset.disjoint_left.mp hdSK hs (h ▸ hk)
          dsimp only [l]
          simp [hw_nS _ hp1 _ hsM.1, hp12, hw_nS _ hp1 _ hsM.2.1, hp3_ne.2.symm, hw_nS _ hp1 _ hsM.2.2, hp4_ne.2.symm, hw_nK _ hp1 _ hxK, hw_nK _ hp1 _ hyK,
                (hw_nS _ hp2 _ hsM.1).symm, hsD.1, (hw_nS _ hp3 _ hsM.1).symm, hsD.2.1, (hw_nS _ hp4 _ hsM.1).symm, hs_nK _ hsM.1 _ hxK, hs_nK _ hsM.1 _ hyK,
                hw_nS _ hp2 _ hsM.2.1, hp3_ne.1.symm, hw_nS _ hp2 _ hsM.2.2, hp4_ne.1.symm, hw_nK _ hp2 _ hxK, hw_nK _ hp2 _ hyK,
                (hw_nS _ hp3 _ hsM.2.1).symm, hsD.2.2, (hw_nS _ hp4 _ hsM.2.1).symm, hs_nK _ hsM.2.1 _ hxK, hs_nK _ hsM.2.1 _ hyK,
                hw_nS _ hp3 _ hsM.2.2, hp34, hw_nK _ hp3 _ hxK, hw_nK _ hp3 _ hyK,
                (hw_nS _ hp4 _ hsM.2.2).symm, hs_nK _ hsM.2.2 _ hxK, hs_nK _ hsM.2.2 _ hyK,
                hw_nK _ hp4 _ hxK, hw_nK _ hp4 _ hyK, hxy_ne]
        have hch : l.IsChain H.Adj := by
          dsimp only [l]
          exact List.IsChain.cons_cons (hSame_all p1 (by simp) s0 hsM.1)
            (List.IsChain.cons_cons (hSame_all p2 (by simp) s0 hsM.1).symm
            (List.IsChain.cons_cons (hSame_all p2 (by simp) s1 hsM.2.1)
            (List.IsChain.cons_cons (hSame_all p3 (by simp) s1 hsM.2.1).symm
            (List.IsChain.cons_cons (hSame_all p3 (by simp) s2 hsM.2.2)
            (List.IsChain.cons_cons (hSame_all p4 (by simp) s2 hsM.2.2).symm
            (List.IsChain.cons_cons hp4x (List.IsChain.cons_cons (hK_clq _ hxK _ hyK hxy_ne) (List.isChain_singleton _))))))))
        exact cycle_of_list (by omega) l rfl hnd hch hp1y.symm
      · exact shape5_K5 hK_clq hKcard
          (Finset.disjoint_left.mp hdSK he1) (Finset.disjoint_left.mp hdWK hp1) (Finset.disjoint_left.mp hdWK hp2) (Finset.disjoint_left.mp hdWK hp4)
          ⟨fun h => Finset.disjoint_left.mp hdWS hp1 (h ▸ he1), fun h => Finset.disjoint_left.mp hdWS hp2 (h ▸ he1), fun h => Finset.disjoint_left.mp hdWS hp4 (h ▸ he1)⟩
          ⟨hp12, hp4_ne.2.symm, hp4_ne.1.symm⟩ he1p1 he1p2
          (hW_degK p1 hp1).1 (hW_degK p2 hp2).1 (hW_degK p4 hp4).1 hSame2_4
    · exact shape5_K5 hK_clq hKcard
        (Finset.disjoint_left.mp hdSK he1) (Finset.disjoint_left.mp hdWK hp1) (Finset.disjoint_left.mp hdWK hp2) (Finset.disjoint_left.mp hdWK hp3)
        ⟨fun h => Finset.disjoint_left.mp hdWS hp1 (h ▸ he1), fun h => Finset.disjoint_left.mp hdWS hp2 (h ▸ he1), fun h => Finset.disjoint_left.mp hdWS hp3 (h ▸ he1)⟩
        ⟨hp12, hp3_ne.2.symm, hp3_ne.1.symm⟩ he1p1 he1p2
        (hW_degK p1 hp1).1 (hW_degK p2 hp2).1 (hW_degK p3 hp3).1 hSame2_3
  · have hallK : ∀ w ∈ W, ∀ k ∈ K, H.Adj w k := by
      intro w hw k hk
      have hS1 : (Same.filter (H.Adj w)).card = 1 := by
        have hS_ge1 := hW_degSame w hw
        have hsp := Finset.add_sum_erase W (fun x => (Same.filter (H.Adj x)).card) hw
        have hrest : 3 ≤ ∑ x ∈ W.erase w, (Same.filter (H.Adj x)).card := by
          calc 3 = ∑ _x ∈ W.erase w, 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem hw, hWcard]; simp
            _ ≤ _ := Finset.sum_le_sum (fun x hx => hW_degSame x (Finset.mem_erase.mp hx).2)
        omega
      have hsum6 := (hW_degK w hw).2
      have hK5 : (K.filter (H.Adj w)).card = 5 := by
        have := (Finset.card_le_card (Finset.filter_subset (H.Adj w) K)).trans (le_of_eq hKcard); omega
      have heq : K.filter (H.Adj w) = K := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      exact (Finset.mem_filter.mp (heq ▸ hk)).2
    have eK := K.equivFinOfCardEq hKcard
    let k0 := (eK.symm 0).1; let k1 := (eK.symm 1).1; let k2 := (eK.symm 2).1; let k3 := (eK.symm 3).1; let k4 := (eK.symm 4).1
    have hkM : k0 ∈ K ∧ k1 ∈ K ∧ k2 ∈ K ∧ k3 ∈ K ∧ k4 ∈ K :=
      ⟨(eK.symm 0).2, (eK.symm 1).2, (eK.symm 2).2, (eK.symm 3).2, (eK.symm 4).2⟩
    have hkD : k0 ≠ k1 ∧ k0 ≠ k2 ∧ k0 ≠ k3 ∧ k0 ≠ k4 ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k1 ≠ k4 ∧ k2 ≠ k3 ∧ k2 ≠ k4 ∧ k3 ≠ k4 :=
      ⟨fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this,
       fun h => by have := eK.symm.injective (Subtype.ext h); simp at this⟩
    let l : List (Fin 13) := [w0, k0, w1, k1, w2, k2, w3, k3, k4]
    have hnd : l.Nodup := by
      have hw_nK : ∀ w ∈ W, ∀ k ∈ K, w ≠ k := fun w hw k hk h => Finset.disjoint_left.mp hdWK hw (h ▸ hk)
      dsimp only [l]
      simp [hw_nK _ hwM.1 _ hkM.1, hwD.1, hw_nK _ hwM.1 _ hkM.2.1, hwD.2.1, hw_nK _ hwM.1 _ hkM.2.2.1, hwD.2.2.1, hw_nK _ hwM.1 _ hkM.2.2.2.1, hw_nK _ hwM.1 _ hkM.2.2.2.2,
            (hw_nK _ hwM.2.1 _ hkM.1).symm, hkD.1, (hw_nK _ hwM.2.2.1 _ hkM.1).symm, hkD.2.1, (hw_nK _ hwM.2.2.2 _ hkM.1).symm, hkD.2.2.1, hkD.2.2.2.1,
            hw_nK _ hwM.2.1 _ hkM.2.1, hwD.2.2.2.1, hw_nK _ hwM.2.1 _ hkM.2.2.1, hwD.2.2.2.2.1, hw_nK _ hwM.2.1 _ hkM.2.2.2.1, hw_nK _ hwM.2.1 _ hkM.2.2.2.2,
            (hw_nK _ hwM.2.2.1 _ hkM.2.1).symm, hkD.2.2.2.2.1, (hw_nK _ hwM.2.2.2 _ hkM.2.1).symm, hkD.2.2.2.2.2.1, hkD.2.2.2.2.2.2.1,
            hw_nK _ hwM.2.2.1 _ hkM.2.2.1, hwD.2.2.2.2.2, hw_nK _ hwM.2.2.1 _ hkM.2.2.2.1, hw_nK _ hwM.2.2.1 _ hkM.2.2.2.2,
            (hw_nK _ hwM.2.2.2 _ hkM.2.2.1).symm, hkD.2.2.2.2.2.2.2.1, hkD.2.2.2.2.2.2.2.2.1,
            hw_nK _ hwM.2.2.2 _ hkM.2.2.2.1, hw_nK _ hwM.2.2.2 _ hkM.2.2.2.2, hkD.2.2.2.2.2.2.2.2.2]
    have hch : l.IsChain H.Adj := by
      dsimp only [l]
      exact List.IsChain.cons_cons (hallK w0 hwM.1 k0 hkM.1)
        (List.IsChain.cons_cons (hallK w1 hwM.2.1 k0 hkM.1).symm
        (List.IsChain.cons_cons (hallK w1 hwM.2.1 k1 hkM.2.1)
        (List.IsChain.cons_cons (hallK w2 hwM.2.2.1 k1 hkM.2.1).symm
        (List.IsChain.cons_cons (hallK w2 hwM.2.2.1 k2 hkM.2.2.1)
        (List.IsChain.cons_cons (hallK w3 hwM.2.2.2 k2 hkM.2.2.1).symm
        (List.IsChain.cons_cons (hallK w3 hwM.2.2.2 k3 hkM.2.2.2.1)
        (List.IsChain.cons_cons (hK_clq _ hkM.2.2.2.1 _ hkM.2.2.2.2 hkD.2.2.2.2.2.2.2.2.2) (List.isChain_singleton _))))))))
    exact cycle_of_list (by omega) l rfl hnd hch (hallK w0 hwM.1 k4 hkM.2.2.2.2).symm

/-! ### Section 5: Master Theorem `alpha13_h1_main` -/

private lemma close_from_C8
    (hHop : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)),
      Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ,
        (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    (G : SimpleGraph (Fin 13)) (f : Copy (cycleGraph 8) G)
    (hno9G : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ G))
    (hno9Gc : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ Gᶜ)) : False := by
  have hfinj : Function.Injective (fun i : Fin 8 => f i) := fun _ _ h => f.injective h
  let C : Finset (Fin 13) := Finset.univ.image (fun i : Fin 8 => f i)
  let U : Finset (Fin 13) := Finset.univ \ C
  let EvenS : Finset (Fin 13) := (Finset.univ.filter (fun i : Fin 8 => i.val % 2 = 0)).image (fun i : Fin 8 => f i)
  let OddS : Finset (Fin 13) := (Finset.univ.filter (fun i : Fin 8 => i.val % 2 = 1)).image (fun i : Fin 8 => f i)
  have hCcard : C.card = 8 := by dsimp only [C]; rw [Finset.card_image_of_injective _ hfinj]; simp
  have hUcard : U.card = 5 := by dsimp only [U]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCcard]
  have hUnotC : ∀ u ∈ U, u ∉ Set.range f := fun u hu ⟨i, hi⟩ =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hdisjUC : Disjoint U C := Finset.disjoint_sdiff.symm
  have hEcard : EvenS.card = 4 := by
    dsimp only [EvenS]; rw [Finset.card_image_of_injective _ hfinj]; decide
  have hOcard : OddS.card = 4 := by
    dsimp only [OddS]; rw [Finset.card_image_of_injective _ hfinj]; decide
  have hdisjEO : Disjoint EvenS OddS := by
    rw [Finset.disjoint_left]; intro v hvE hvO
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvE
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hvO
    have := hfinj hEq; subst this
    have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2; omega
  have hEO_union : EvenS ∪ OddS = C := by
    ext v; simp only [Finset.mem_union, EvenS, OddS, C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases h : i.val % 2 = 0; exact Or.inl ⟨i, h, rfl⟩; exact Or.inr ⟨i, by omega, rfl⟩
  let U4 : Finset (Fin 13) := U.filter (fun u => (Finset.univ.filter (fun i : Fin 8 => G.Adj u (f i))).card = 4)
  -- Helper: deg_{G^c}(u, C) = 8 - deg_G(u, C)
  have hdegGc_C : ∀ u ∈ U, (C.filter (Gᶜ.Adj u)).card = 8 - (Finset.univ.filter (fun i : Fin 8 => G.Adj u (f i))).card := by
    intro u hu
    have h1 : (C.filter (G.Adj u)).card = (Finset.univ.filter (fun i : Fin 8 => G.Adj u (f i))).card := by
      refine Finset.card_bij (fun x hx => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hx).1))
        (fun x hx => by
          have hs := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx).1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.symm ▸ (Finset.mem_filter.mp hx).2⟩)
        (fun a ha b hb hEq => by
          have hsa := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp ha).1)
          have hsb := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hb).1)
          rw [← hsa.2, ← hsb.2, hEq])
        (fun i hi => ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hi).2⟩, by
          have hs := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : f i ∈ C))
          exact hfinj hs.2⟩)
    have h2 : C.filter (Gᶜ.Adj u) = C \ C.filter (G.Adj u) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hvC, _, hna⟩; exact ⟨hvC, fun h => hna h.2⟩
      · rintro ⟨hvC, hna⟩; exact ⟨hvC, fun h => Finset.disjoint_left.mp hdisjUC hu (h ▸ hvC), fun h => hna ⟨hvC, h⟩⟩
    rw [h2, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hCcard, h1]
  -- Case 1: U4 = ∅ (every u ∈ U has deg_{G^c}(u, C) ≥ 5!)
  by_cases hU4e : U4 = ∅
  · have hdeg5 : ∀ u ∈ U, 5 ≤ (C.filter (Gᶜ.Adj u)).card := by
      intro u hu
      have hle4 := c8_deg_le_4 G f hno9G (hUnotC u hu)
      have hne4 : (Finset.univ.filter (fun i : Fin 8 => G.Adj u (f i))).card ≠ 4 := fun h4 => by
        have hm : u ∈ U4 := Finset.mem_filter.mpr ⟨hu, h4⟩
        rw [hU4e] at hm; exact Finset.notMem_empty u hm
      rw [hdegGc_C u hu]; omega
    by_cases hGcU : ∃ u1 ∈ U, ∃ u2 ∈ U, Gᶜ.Adj u1 u2
    · obtain ⟨u1, hu1, u2, hu2, hadj12⟩ := hGcU
      let F : SimpleGraph (Fin 13) :=
        { Adj := fun a b => ((a ∈ U ∧ b ∈ C) ∨ (a ∈ C ∧ b ∈ U)) ∧ Gᶜ.Adj a b
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩), h2.symm⟩⟩
          loopless := ⟨fun _ ⟨_, h⟩ => h.1 rfl⟩ }
      have hFsub : ∀ a b, F.Adj a b → Gᶜ.Adj a b := fun _ _ h => h.2
      have hFdeg : ∀ x ∈ U, 5 ≤ (C.filter (F.Adj x)).card := by
        intro x hx
        have heq : C.filter (F.Adj x) = C.filter (Gᶜ.Adj x) := by
          ext v; simp only [Finset.mem_filter, F]
          exact ⟨fun ⟨hv, _, h⟩ => ⟨hv, h⟩, fun ⟨hv, h⟩ => ⟨hv, Or.inl ⟨hx, hv⟩, h⟩⟩
        rw [heq]; exact hdeg5 x hx
      obtain ⟨p, hp_path, hp_len⟩ := hHop 13 F U C hdisjUC (fun _ _ h => h.1) 5 hFdeg
        (Or.inr ⟨by rw [hUcard]; omega, by rw [hCcard], by rw [hUcard, hCcard]; omega⟩) u1 hu1 u2 hu2 hadj12.1
      let l := p.support
      have hlen9 : l.length = 9 := by dsimp only [l]; rw [SimpleGraph.Walk.length_support, hp_len]; omega
      have hnd : l.Nodup := hp_path.support_nodup
      have hch : l.IsChain Gᶜ.Adj := by
        have hcF := p.isChain_adj_support
        exact List.IsChain.imp hFsub hcF
      have hne : l ≠ [] := SimpleGraph.Walk.support_ne_nil p
      have hwr : Gᶜ.Adj (l.getLast hne) (l.head hne) := by
        simp only [l, SimpleGraph.Walk.getLast_support, SimpleGraph.Walk.head_support]; exact hadj12.symm
      exact hno9Gc 9 (by omega) (cycle_of_list (by omega) l hlen9 hnd hch hwr)
    · push Not at hGcU
      have hU_clq : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 → G.Adj u1 u2 := fun u1 hu1 u2 hu2 hne => by
        by_contra hna; exact hGcU u1 hu1 u2 hu2 ⟨hne, hna⟩
      by_cases hex2 : ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ ∃ i j : Fin 8, i ≠ j ∧ G.Adj u1 (f i) ∧ G.Adj u2 (f j)
      · obtain ⟨u1, hu1, u2, hu2, hu12, i, j, hij, hu1i, hu2j⟩ := hex2
        obtain ⟨lU, hlU_len, hlU_nd, hlU_mem, hlU_ch, hlU_ne, hlU_h, hlU_l⟩ :=
          clique_ham_path hU_clq hu1 hu2 hu12
        -- Pick the longer arc of C_8 from j to i (length d ≥ 4, so d + 1 ≥ 5 vertices!)
        let d1 : ℕ := (i.val + 8 - j.val) % 8
        have hd1_pos : 1 ≤ d1 ∧ d1 ≤ 7 := by dsimp only [d1]; have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne hij; omega
        have hclose : ∀ (arc : List (Fin 13)), 5 ≤ arc.length → arc.Nodup → (∀ x ∈ arc, x ∈ C) →
            arc.IsChain G.Adj → ∃ (hne : arc ≠ []), arc.head hne = f j ∧ arc.getLast hne = f i → False := by
          intro arc harc_len harc_nd harc_C harc_ch
          by_cases hne : arc ≠ []
          · refine ⟨hne, fun ⟨hh, hl⟩ => ?_⟩
            have hdisj_l : ∀ x ∈ lU, x ∉ arc := fun x hxU hxA =>
              Finset.disjoint_left.mp hdisjUC ((hlU_mem x).mp hxU) (harc_C x hxA)
            have hnd_all : (lU ++ arc).Nodup :=
              List.nodup_append.mpr ⟨hlU_nd, harc_nd, fun a ha b hb h => hdisj_l a ha (h ▸ hb)⟩
            have hch_all : (lU ++ arc).IsChain G.Adj :=
              isChain_append_of_ne_nil hlU_ne hne hlU_ch harc_ch (by rw [hlU_l, hh]; exact hu2j)
            have hne_all : lU ++ arc ≠ [] := List.append_ne_nil_of_left_ne_nil hlU_ne arc
            have hwr_all : G.Adj ((lU ++ arc).getLast hne_all) ((lU ++ arc).head hne_all) := by
              rw [List.getLast_append_of_ne_nil _ hne, List.head_append_of_ne_nil hlU_ne, hl, hlU_h]
              exact hu1i.symm
            exact hno9G (lU ++ arc).length (by rw [List.length_append, hlU_len, hUcard]; omega)
              (cycle_of_list (by rw [List.length_append, hlU_len, hUcard]; omega) (lU ++ arc) rfl hnd_all hch_all hwr_all)
          · push Not at hne; rw [hne] at harc_len; simp at harc_len
        by_cases hge4 : 4 ≤ d1
        · let arc : List (Fin 13) := (List.range (d1 + 1)).map (fun t => f ⟨(j.val + t) % 8, Nat.mod_lt _ (by omega)⟩)
          have hne_a : arc ≠ [] := by dsimp only [arc]; simp
          have hlen_a : arc.length = d1 + 1 := by simp [arc]
          have hnd_a : arc.Nodup := by
            dsimp only [arc]; rw [List.nodup_map_iff_inj_on List.nodup_range]
            intro a ha b hb hEq
            simp only [List.mem_range] at ha hb
            have hm := congrArg Fin.val (hfinj hEq); dsimp at hm; have := j.isLt; omega
          have hC_a : ∀ x ∈ arc, x ∈ C := by
            intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          have hch_a : arc.IsChain G.Adj := by
            rw [List.isChain_iff_getElem]; intro t ht
            simp only [arc, List.length_map, List.length_range] at ht
            simp only [arc, List.getElem_map, List.getElem_range]
            have hs := c8_adj_step G f ⟨(j.val + t) % 8, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨(j.val + t) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) + 1 =
                ⟨(j.val + (t + 1)) % 8, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; simp [Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_assoc]
            rwa [heq] at hs
          obtain ⟨_, hf⟩ := hclose arc (by omega) hnd_a hC_a hch_a
          exact hf ⟨by simp [arc, List.head_eq_getElem, Nat.mod_eq_of_lt j.isLt], by
            rw [List.getLast_eq_getElem]; simp only [arc, List.length_map, List.length_range, Nat.add_sub_cancel,
              List.getElem_map, List.getElem_range]; congr 1; apply Fin.ext; dsimp [d1]; have := i.isLt; have := j.isLt; omega⟩
        · let d2 : ℕ := 8 - d1
          let arc : List (Fin 13) := (List.range (d2 + 1)).map (fun t => f ⟨(j.val + 8 - t) % 8, Nat.mod_lt _ (by omega)⟩)
          have hlen_a : arc.length = d2 + 1 := by simp [arc]
          have hnd_a : arc.Nodup := by
            dsimp only [arc]; rw [List.nodup_map_iff_inj_on List.nodup_range]
            intro a ha b hb hEq
            simp only [List.mem_range] at ha hb
            have hm := congrArg Fin.val (hfinj hEq); dsimp at hm; have := j.isLt; omega
          have hC_a : ∀ x ∈ arc, x ∈ C := by
            intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          have hch_a : arc.IsChain G.Adj := by
            rw [List.isChain_iff_getElem]; intro t ht
            simp only [arc, List.length_map, List.length_range] at ht
            simp only [arc, List.getElem_map, List.getElem_range]
            have hs := (c8_adj_step G f ⟨(j.val + 8 - (t + 1)) % 8, Nat.mod_lt _ (by omega)⟩).symm
            have heq : (⟨(j.val + 8 - (t + 1)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) + 1 =
                ⟨(j.val + 8 - t) % 8, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; simp only [Fin.val_add, Fin.val_one']; have := j.isLt; omega
            rwa [heq] at hs
          obtain ⟨_, hf⟩ := hclose arc (by omega) hnd_a hC_a hch_a
          exact hf ⟨by simp [arc, List.head_eq_getElem, Nat.mod_eq_of_lt j.isLt], by
            rw [List.getLast_eq_getElem]; simp only [arc, List.length_map, List.length_range, Nat.add_sub_cancel,
              List.getElem_map, List.getElem_range]; congr 1; apply Fin.ext; dsimp [d2, d1]; have := i.isLt; have := j.isLt; omega⟩
      · -- At most 3 vertices of C have ANY G-edge to U → K_{5, 5} in G^c!
        push Not at hex2
        let Cbad := C.filter (fun c => ∃ u ∈ U, G.Adj u c)
        have hCbad_le3 : Cbad.card ≤ 3 := by
          by_cases hTwo : ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ (∃ i1 : Fin 8, G.Adj u1 (f i1)) ∧ (∃ i2 : Fin 8, G.Adj u2 (f i2))
          · obtain ⟨u1, hu1, u2, hu2, h12, ⟨i1, hu1i1⟩, ⟨i2, hu2i2⟩⟩ := hTwo
            have hsub : Cbad ⊆ {f i1} := by
              intro c hc
              have hcC := (Finset.mem_filter.mp hc).1
              obtain ⟨u, hu, huc⟩ := (Finset.mem_filter.mp hc).2
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hcC
              have hji1 : j = i1 := by
                by_contra hne
                by_cases hu1eq : u = u1
                · rw [hu1eq] at huc
                  have hi12 : i1 = i2 := by by_contra hne'; exact hex2 u1 hu1 u2 hu2 h12 i1 i2 hne' hu1i1 hu2i2
                  exact hex2 u1 hu1 u2 hu2 h12 j i2 (by rw [← hi12]; exact hne) huc hu2i2
                · exact hex2 u1 hu1 u hu (Ne.symm hu1eq) i1 j (Ne.symm hne) hu1i1 huc
              simp [hji1]
            exact (Finset.card_le_card hsub).trans (by simp)
          · push Not at hTwo
            by_cases hOne : ∃ u0 ∈ U, ∃ i0 : Fin 8, G.Adj u0 (f i0)
            · obtain ⟨u0, hu0, i0, hu0i0⟩ := hOne
              have hsub : Cbad ⊆ C.filter (G.Adj u0) := by
                intro c hc
                have hcC := (Finset.mem_filter.mp hc).1
                obtain ⟨u, hu, huc⟩ := (Finset.mem_filter.mp hc).2
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hcC
                have hueq : u = u0 := by
                  by_contra hne; exact hTwo u0 hu0 u hu (Ne.symm hne) ⟨i0, hu0i0⟩ j huc
                subst hueq; exact Finset.mem_filter.mpr ⟨hcC, huc⟩
              have hle3 : (C.filter (G.Adj u0)).card ≤ 3 := by
                have h5 := hdeg5 u0 hu0
                have hsp := hdegGc_C u0 hu0
                have h1 : (C.filter (Gᶜ.Adj u0)).card + (C.filter (G.Adj u0)).card = 8 := by
                  have hdisj' : Disjoint (C.filter (Gᶜ.Adj u0)) (C.filter (G.Adj u0)) := by
                    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
                  have hun' : C.filter (Gᶜ.Adj u0) ∪ C.filter (G.Adj u0) = C := by
                    ext x; simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.compl_adj]
                    constructor
                    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                    · intro hx; by_cases ha : G.Adj u0 x; exact Or.inr ⟨hx, ha⟩
                      exact Or.inl ⟨hx, fun h => Finset.disjoint_left.mp hdisjUC hu0 (h ▸ hx), ha⟩
                  rw [← Finset.card_union_of_disjoint hdisj', hun', hCcard]
                omega
              exact (Finset.card_le_card hsub).trans hle3
            · push Not at hOne
              have hE : Cbad = ∅ := Finset.filter_eq_empty_iff.mpr (fun c hc => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
                rintro ⟨u, hu, huc⟩; exact hOne u hu i huc)
              rw [hE]; simp
        let Cgood := C \ Cbad
        have hCgood5 : 5 ≤ Cgood.card := by
          dsimp only [Cgood]; rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hCcard]
          change 5 ≤ 8 - Cbad.card; omega
        have hK55 : ∀ u ∈ U, ∀ c ∈ Cgood, Gᶜ.Adj u c := fun u hu c hc =>
          ⟨fun h => Finset.disjoint_left.mp hdisjUC hu (h ▸ (Finset.mem_sdiff.mp hc).1),
           fun hadj => (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hc).1, u, hu, hadj⟩)⟩
        exact hno9Gc 10 (by omega) (bip_C10_of_K55 (Disjoint.mono_right Finset.sdiff_subset hdisjUC)
          (by omega) hCgood5 hK55)
  -- Case 2 & Case 3: U4 ≠ ∅!
  · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hU4e
    -- Partition U4 into U4E (hitting EvenS) and U4O (hitting OddS)!
    let U4E := U4.filter (fun u => ∀ i : Fin 8, G.Adj u (f i) ↔ i.val % 2 = 0)
    let U4O := U4.filter (fun u => ∀ i : Fin 8, G.Adj u (f i) ↔ i.val % 2 = 1)
    have hU4_cov : U4E ∪ U4O = U4 := by
      ext u; simp only [Finset.mem_union, U4E, U4O, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        have huU := (Finset.mem_filter.mp hu).1; have hu4 := (Finset.mem_filter.mp hu).2
        rcases c8_deg4_classify G f hno9G (hUnotC u huU) hu4 with hE | hO
        · exact Or.inl ⟨hu, hE⟩
        · exact Or.inr ⟨hu, hO⟩
    have hdisjEO_U4 : Disjoint U4E U4O := by
      rw [Finset.disjoint_left]; intro u hE hO
      have h1 := ((Finset.mem_filter.mp hE).2 0).mpr rfl
      have h2 := ((Finset.mem_filter.mp hO).2 0).mp h1; simp at h2
    -- Fact: Any u ∈ U4 has NO G-edges to any other u' ∈ U4!
    have hU4_clq : ∀ u ∈ U4, ∀ v ∈ U4, u ≠ v → Gᶜ.Adj u v := by
      intro u hu v hv huv
      refine ⟨huv, fun hadj => ?_⟩
      have huU := (Finset.mem_filter.mp hu).1; have hvU := (Finset.mem_filter.mp hv).1
      have hv4 := (Finset.mem_filter.mp hv).2
      have hzero : ∀ j : Fin 8, Gᶜ.Adj v (f j) := by
        rcases c8_deg4_classify G f hno9G (hUnotC u huU) (Finset.mem_filter.mp hu).2 with hE | hO
        · exact c8_deg4_adj_zero G f hno9G (hUnotC u huU) (hUnotC v hvU) huv hadj (Or.inl rfl) hE
        · exact c8_deg4_adj_zero G f hno9G (hUnotC u huU) (hUnotC v hvU) huv hadj (Or.inr rfl) hO
      have he : Finset.univ.filter (fun i : Fin 8 => G.Adj v (f i)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun j _ => (hzero j).2)
      rw [he] at hv4; simp at hv4
    -- Subcase A: BOTH U4E ≠ ∅ and U4O ≠ ∅ (opposite parities!)
    by_cases hBoth : U4E.Nonempty ∧ U4O.Nonempty
    · obtain ⟨uE, huE⟩ := hBoth.1; obtain ⟨uO, huO⟩ := hBoth.2
      have huE_U4 := (Finset.mem_filter.mp huE).1; have huE_p := (Finset.mem_filter.mp huE).2
      have huO_U4 := (Finset.mem_filter.mp huO).1; have huO_p := (Finset.mem_filter.mp huO).2
      have hOdd_clq : ∀ u ∈ OddS, ∀ v ∈ OddS, u ≠ v → Gᶜ.Adj u v := by
        intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact c8_deg4_opp_clique G f hno9G (hUnotC uE (Finset.mem_filter.mp huE_U4).1) (Or.inl rfl) huE_p i j
          (by have := (Finset.mem_filter.mp hi).2; omega) (by have := (Finset.mem_filter.mp hj).2; omega) (fun h => huv (congrArg f h))
      have hEven_clq : ∀ u ∈ EvenS, ∀ v ∈ EvenS, u ≠ v → Gᶜ.Adj u v := by
        intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact c8_deg4_opp_clique G f hno9G (hUnotC uO (Finset.mem_filter.mp huO_U4).1) (Or.inr rfl) huO_p i j
          (by have := (Finset.mem_filter.mp hi).2; omega) (by have := (Finset.mem_filter.mp hj).2; omega) (fun h => huv (congrArg f h))
      have huE_Odd : ∀ o ∈ OddS, Gᶜ.Adj uE o := fun o ho => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
        exact ⟨fun h => hUnotC uE (Finset.mem_filter.mp huE_U4).1 ⟨i, h.symm⟩, fun h => by
          have := (huE_p i).mp h; have := (Finset.mem_filter.mp hi).2; omega⟩
      have huO_Even : ∀ e ∈ EvenS, Gᶜ.Adj uO e := fun e he => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        exact ⟨fun h => hUnotC uO (Finset.mem_filter.mp huO_U4).1 ⟨i, h.symm⟩, fun h => by
          have := (huO_p i).mp h; have := (Finset.mem_filter.mp hi).2; omega⟩
      have huEO_ne : uE ≠ uO := fun h => Finset.disjoint_left.mp hdisjEO_U4 huE (h ▸ huO)
      have huEO_adj : Gᶜ.Adj uE uO := hU4_clq uE huE_U4 uO huO_U4 huEO_ne
      -- Check if any G^c-edge crosses EvenS × OddS → G^c-C_10!
      by_cases hEO_Gc : ∃ e ∈ EvenS, ∃ o ∈ OddS, Gᶜ.Adj e o
      · obtain ⟨e0, he0, o0, ho0, heo⟩ := hEO_Gc
        obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he0, hEcard]; omega : 0 < (EvenS.erase e0).card)
        obtain ⟨o1, ho1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ho0, hOcard]; omega : 0 < (OddS.erase o0).card)
        obtain ⟨lE, hlE_len, hlE_nd, hlE_mem, hlE_ch, hlE_ne, hlE_h, hlE_l⟩ :=
          clique_ham_path hEven_clq (Finset.mem_erase.mp he1).2 he0 (Finset.mem_erase.mp he1).1
        obtain ⟨lO, hlO_len, hlO_nd, hlO_mem, hlO_ch, hlO_ne, hlO_h, hlO_l⟩ :=
          clique_ham_path hOdd_clq ho0 (Finset.mem_erase.mp ho1).2 (Finset.mem_erase.mp ho1).1.symm
        let l := uE :: uO :: (lE ++ lO)
        have huE_nC : uE ∉ EvenS ∧ uE ∉ OddS :=
          ⟨fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_filter.mp huE_U4).1 (hEO_union ▸ Finset.mem_union_left _ h),
           fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_filter.mp huE_U4).1 (hEO_union ▸ Finset.mem_union_right _ h)⟩
        have huO_nC : uO ∉ EvenS ∧ uO ∉ OddS :=
          ⟨fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_filter.mp huO_U4).1 (hEO_union ▸ Finset.mem_union_left _ h),
           fun h => Finset.disjoint_left.mp hdisjUC (Finset.mem_filter.mp huO_U4).1 (hEO_union ▸ Finset.mem_union_right _ h)⟩
        have hnd : l.Nodup := by
          dsimp only [l]; rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
          refine ⟨by simp [huEO_ne, hlE_mem, hlO_mem, huE_nC.1, huE_nC.2],
                  by simp [hlE_mem, hlO_mem, huO_nC.1, huO_nC.2], hlE_nd, hlO_nd,
                  fun a ha b hb h => Finset.disjoint_left.mp hdisjEO ((hlE_mem a).mp ha) (h ▸ (hlO_mem b).mp hb)⟩
        have hch : l.IsChain Gᶜ.Adj := by
          dsimp only [l]
          have hEO_ch := isChain_append_of_ne_nil hlE_ne hlO_ne hlE_ch hlO_ch (by rw [hlE_l, hlO_h]; exact heo)
          have hne_EO : lE ++ lO ≠ [] := List.append_ne_nil_of_left_ne_nil hlE_ne lO
          have h1 : (uO :: (lE ++ lO)).IsChain Gᶜ.Adj :=
            isChain_append_of_ne_nil (List.cons_ne_nil uO []) hne_EO (List.isChain_singleton uO) hEO_ch
              (by
                show Gᶜ.Adj ([uO].getLast (List.cons_ne_nil uO [])) ((lE ++ lO).head hne_EO)
                rw [List.getLast_singleton, List.head_append_of_ne_nil hlE_ne, hlE_h]
                exact huO_Even _ (Finset.mem_erase.mp he1).2)
          exact List.IsChain.cons_cons huEO_adj h1
        have hwr : Gᶜ.Adj (l.getLast (List.cons_ne_nil _ _)) (l.head (List.cons_ne_nil _ _)) := by
          have hne_EO : lE ++ lO ≠ [] := List.append_ne_nil_of_left_ne_nil hlE_ne lO
          simp only [l, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne_EO,
            List.getLast_append_of_ne_nil _ hlO_ne, hlO_l, List.head_cons]
          exact (huE_Odd _ (Finset.mem_erase.mp ho1).2).symm
        exact hno9Gc 10 (by omega) (cycle_of_list (by omega) l (by simp [l, hlE_len, hlO_len, hEcard, hOcard]) hnd hch hwr)
      · -- EvenS × OddS is 100% G!
        push Not at hEO_Gc
        have hEO_G : ∀ e ∈ EvenS, ∀ o ∈ OddS, G.Adj e o := fun e he o ho => by
          by_contra hna; exact hEO_Gc e he o ho ⟨fun h => Finset.disjoint_left.mp hdisjEO he (h ▸ ho), hna⟩
        -- If any w ∈ U \ U4 exists: either G-nbrs in both EvenS & OddS (G-C_9), or 0 in one side + ≥1 G^c in other (G^c-C_10)!
        by_cases hAllU4 : U4 = U
        · have hsum5 : U4E.card + U4O.card = 5 := by
            rw [← Finset.card_union_of_disjoint hdisjEO_U4, hU4_cov, hAllU4, hUcard]
          have hkill_sym : ∀ (UA UB : Finset (Fin 13)) (Opp : Finset (Fin 13)),
              3 ≤ UA.card → 1 ≤ UB.card → UA.card + UB.card = 5 → Opp.card = 4 →
              Disjoint UA Opp → Disjoint UB Opp → Disjoint UA UB →
              (∀ u ∈ UA, ∀ v ∈ UA, u ≠ v → Gᶜ.Adj u v) →
              (∀ u ∈ UB, ∀ v ∈ UB, u ≠ v → Gᶜ.Adj u v) →
              (∀ u ∈ Opp, ∀ v ∈ Opp, u ≠ v → Gᶜ.Adj u v) →
              (∀ u ∈ UA, ∀ o ∈ Opp, Gᶜ.Adj u o) →
              (∀ u ∈ UA, ∀ v ∈ UB, Gᶜ.Adj u v) → False := by
            intro UA UB Opp hUA3 hUB1 h5 hOpp4 hdAO hdBO hdAB hUA_c hUB_c hOpp_c hAO hAB
            have hK_clq : ∀ x ∈ UA ∪ Opp, ∀ y ∈ UA ∪ Opp, x ≠ y → Gᶜ.Adj x y := by
              intro x hx y hy hxy
              rcases Finset.mem_union.mp hx with hxA | hxO <;> rcases Finset.mem_union.mp hy with hyA | hyO
              · exact hUA_c x hxA y hyA hxy
              · exact hAO x hxA y hyO
              · exact (hAO y hyA x hxO).symm
              · exact hOpp_c x hxO y hyO hxy
            have hKcard : (UA ∪ Opp).card = UA.card + 4 := by rw [Finset.card_union_of_disjoint hdAO, hOpp4]
            by_cases hUA4 : UA.card = 4
            · obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by omega : 0 < UB.card)
              have hb1_nK : b1 ∉ UA ∪ Opp := fun h => by
                rcases Finset.mem_union.mp h with hA | hO
                · exact Finset.disjoint_left.mp hdAB hA hb1
                · exact Finset.disjoint_left.mp hdBO hb1 hO
              have hd : 2 ≤ ((UA ∪ Opp).filter (Gᶜ.Adj b1)).card := by
                have hsub : UA ⊆ (UA ∪ Opp).filter (Gᶜ.Adj b1) := fun a ha =>
                  Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha, (hAB a ha b1 hb1).symm⟩
                have := Finset.card_le_card hsub; omega
              exact hno9Gc 9 (by omega) (clique8_plus_1 hK_clq (by omega) hb1_nK (by convert hd))
            · have hUA3' : UA.card = 3 := by omega
              have hUB2 : UB.card = 2 := by omega
              obtain ⟨b1, hb1, b2, hb2, hb12⟩ := exists_two_mem (by omega : 2 ≤ UB.card)
              obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_mem (by omega : 2 ≤ UA.card)
              obtain ⟨lK, hlK_len, hlK_nd, hlK_mem, hlK_ch, hlK_ne, hlK_h, hlK_l⟩ :=
                clique_ham_path hK_clq (Finset.mem_union_left _ ha1) (Finset.mem_union_left _ ha2) ha12
              have hb1_nK : b1 ∉ UA ∪ Opp := fun h => by
                rcases Finset.mem_union.mp h with hA | hO
                · exact Finset.disjoint_left.mp hdAB hA hb1
                · exact Finset.disjoint_left.mp hdBO hb1 hO
              have hb2_nK : b2 ∉ UA ∪ Opp := fun h => by
                rcases Finset.mem_union.mp h with hA | hO
                · exact Finset.disjoint_left.mp hdAB hA hb2
                · exact Finset.disjoint_left.mp hdBO hb2 hO
              let l := b1 :: b2 :: lK
              have hnd : l.Nodup := by
                dsimp only [l]; rw [List.nodup_cons, List.nodup_cons]
                exact ⟨by simp [hb12, hlK_mem, hb1_nK], by simp [hlK_mem, hb2_nK], hlK_nd⟩
              have hch : l.IsChain Gᶜ.Adj := by
                dsimp only [l]
                exact List.IsChain.cons_cons (hUB_c b1 hb1 b2 hb2 hb12)
                  (isChain_append_of_ne_nil (List.cons_ne_nil b2 []) hlK_ne (List.isChain_singleton b2) hlK_ch
                    (by simp [hlK_h]; exact (hAB a1 ha1 b2 hb2).symm))
              have hwr : Gᶜ.Adj (l.getLast (List.cons_ne_nil _ _)) (l.head (List.cons_ne_nil _ _)) := by
                simp only [l, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hlK_ne, hlK_l, List.head_cons]
                exact hAB a2 ha2 b1 hb1
              exact hno9Gc 9 (by omega) (cycle_of_list (by omega) l (by simp [l, hlK_len, hKcard, hUA3']) hnd hch hwr)
          by_cases hE3 : 3 ≤ U4E.card
          · exact hkill_sym U4E U4O OddS hE3 (Finset.card_pos.mpr hBoth.2) hsum5 hOcard
              (Disjoint.mono (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) (by rw [← hEO_union]; exact Finset.subset_union_right) hdisjUC)
              (Disjoint.mono (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) (by rw [← hEO_union]; exact Finset.subset_union_right) hdisjUC)
              hdisjEO_U4
              (fun u hu v hv => hU4_clq u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
              (fun u hu v hv => hU4_clq u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
              hOdd_clq
              (fun u hu o ho => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
                exact ⟨fun h => hUnotC u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1 ⟨i, h.symm⟩,
                  fun h => by have := ((Finset.mem_filter.mp hu).2 i).mp h; have := (Finset.mem_filter.mp hi).2; omega⟩)
              (fun u hu v hv => hU4_clq u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
                (fun h => Finset.disjoint_left.mp hdisjEO_U4 hu (h ▸ hv)))
          · exact hkill_sym U4O U4E EvenS (by omega) (Finset.card_pos.mpr hBoth.1) (by omega) hEcard
              (Disjoint.mono (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) (by rw [← hEO_union]; exact Finset.subset_union_left) hdisjUC)
              (Disjoint.mono (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) (by rw [← hEO_union]; exact Finset.subset_union_left) hdisjUC)
              hdisjEO_U4.symm
              (fun u hu v hv => hU4_clq u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
              (fun u hu v hv => hU4_clq u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
              hEven_clq
              (fun u hu e he => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
                exact ⟨fun h => hUnotC u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1 ⟨i, h.symm⟩,
                  fun h => by have := ((Finset.mem_filter.mp hu).2 i).mp h; have := (Finset.mem_filter.mp hi).2; omega⟩)
              (fun u hu v hv => hU4_clq u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
                (fun h => Finset.disjoint_left.mp hdisjEO_U4 hv (h ▸ hu)))
        · -- ∃ w ∈ U \ U4: deg_{G^c}(w, C) ≥ 5!
          have hexW : ∃ w ∈ U, w ∉ U4 := by
            by_contra hall; push Not at hall
            exact hAllU4 (Finset.Subset.antisymm (Finset.filter_subset _ _) hall)
          obtain ⟨w, hwU, hwn4⟩ := hexW
          have hw_deg5 : 5 ≤ (C.filter (Gᶜ.Adj w)).card := by
            have hle4 := c8_deg_le_4 G f hno9G (hUnotC w hwU)
            have hne4 : (Finset.univ.filter (fun i : Fin 8 => G.Adj w (f i))).card ≠ 4 :=
              fun h4 => hwn4 (Finset.mem_filter.mpr ⟨hwU, h4⟩)
            rw [hdegGc_C w hwU]; omega
          by_cases hGboth : (∃ e ∈ EvenS, G.Adj w e) ∧ (∃ o ∈ OddS, G.Adj w o)
          · obtain ⟨e0, he0, hwe0⟩ := hGboth.1; obtain ⟨o0, ho0, hwo0⟩ := hGboth.2
            have eE := (EvenS.erase e0).equivFinOfCardEq (by rw [Finset.card_erase_of_mem he0, hEcard])
            have eO := (OddS.erase o0).equivFinOfCardEq (by rw [Finset.card_erase_of_mem ho0, hOcard])
            let e1 := (eE.symm 0).1; let e2 := (eE.symm 1).1; let e3 := (eE.symm 2).1
            let o1 := (eO.symm 0).1; let o2 := (eO.symm 1).1; let o3 := (eO.symm 2).1
            have hE_m : e1 ∈ EvenS ∧ e2 ∈ EvenS ∧ e3 ∈ EvenS :=
              ⟨(Finset.mem_erase.mp (eE.symm 0).2).2, (Finset.mem_erase.mp (eE.symm 1).2).2, (Finset.mem_erase.mp (eE.symm 2).2).2⟩
            have hO_m : o1 ∈ OddS ∧ o2 ∈ OddS ∧ o3 ∈ OddS :=
              ⟨(Finset.mem_erase.mp (eO.symm 0).2).2, (Finset.mem_erase.mp (eO.symm 1).2).2, (Finset.mem_erase.mp (eO.symm 2).2).2⟩
            let l : List (Fin 13) := [w, e0, o1, e1, o2, e2, o3, e3, o0]
            have hnd : l.Nodup := by
              have hwE : ∀ x ∈ EvenS, w ≠ x := fun x hx h => Finset.disjoint_left.mp hdisjUC hwU (h ▸ hEO_union ▸ Finset.mem_union_left _ hx)
              have hwO : ∀ x ∈ OddS, w ≠ x := fun x hx h => Finset.disjoint_left.mp hdisjUC hwU (h ▸ hEO_union ▸ Finset.mem_union_right _ hx)
              have hEO_ne : ∀ x ∈ EvenS, ∀ y ∈ OddS, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hdisjEO hx (h ▸ hy)
              have he_ne0 : e1 ≠ e0 ∧ e2 ≠ e0 ∧ e3 ≠ e0 := ⟨(Finset.mem_erase.mp (eE.symm 0).2).1, (Finset.mem_erase.mp (eE.symm 1).2).1, (Finset.mem_erase.mp (eE.symm 2).2).1⟩
              have ho_ne0 : o1 ≠ o0 ∧ o2 ≠ o0 ∧ o3 ≠ o0 := ⟨(Finset.mem_erase.mp (eO.symm 0).2).1, (Finset.mem_erase.mp (eO.symm 1).2).1, (Finset.mem_erase.mp (eO.symm 2).2).1⟩
              have he_d : e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 := ⟨fun h => by have := eE.symm.injective (Subtype.ext h); simp at this,
                fun h => by have := eE.symm.injective (Subtype.ext h); simp at this, fun h => by have := eE.symm.injective (Subtype.ext h); simp at this⟩
              have ho_d : o1 ≠ o2 ∧ o1 ≠ o3 ∧ o2 ≠ o3 := ⟨fun h => by have := eO.symm.injective (Subtype.ext h); simp at this,
                fun h => by have := eO.symm.injective (Subtype.ext h); simp at this, fun h => by have := eO.symm.injective (Subtype.ext h); simp at this⟩
              dsimp only [l]
              simp [hwE _ he0, hwO _ hO_m.1, hwE _ hE_m.1, hwO _ hO_m.2.1, hwE _ hE_m.2.1, hwO _ hO_m.2.2, hwE _ hE_m.2.2, hwO _ ho0,
                    hEO_ne _ he0 _ hO_m.1, he_ne0.1.symm, hEO_ne _ he0 _ hO_m.2.1, he_ne0.2.1.symm, hEO_ne _ he0 _ hO_m.2.2, he_ne0.2.2.symm, hEO_ne _ he0 _ ho0,
                    (hEO_ne _ hE_m.1 _ hO_m.1).symm, ho_d.1, (hEO_ne _ hE_m.2.1 _ hO_m.1).symm, ho_d.2.1, (hEO_ne _ hE_m.2.2 _ hO_m.1).symm, ho_ne0.1,
                    hEO_ne _ hE_m.1 _ hO_m.2.1, he_d.1, hEO_ne _ hE_m.1 _ hO_m.2.2, he_d.2.1, hEO_ne _ hE_m.1 _ ho0,
                    (hEO_ne _ hE_m.2.1 _ hO_m.2.1).symm, ho_d.2.2, (hEO_ne _ hE_m.2.2 _ hO_m.2.1).symm, ho_ne0.2.1,
                    hEO_ne _ hE_m.2.1 _ hO_m.2.2, he_d.2.2, hEO_ne _ hE_m.2.1 _ ho0,
                    (hEO_ne _ hE_m.2.2 _ hO_m.2.2).symm, ho_ne0.2.2, hEO_ne _ hE_m.2.2 _ ho0]
            have hch : l.IsChain G.Adj := by
              dsimp only [l]
              exact List.IsChain.cons_cons hwe0 (List.IsChain.cons_cons (hEO_G _ he0 _ hO_m.1)
                (List.IsChain.cons_cons (hEO_G _ hE_m.1 _ hO_m.1).symm (List.IsChain.cons_cons (hEO_G _ hE_m.1 _ hO_m.2.1)
                (List.IsChain.cons_cons (hEO_G _ hE_m.2.1 _ hO_m.2.1).symm (List.IsChain.cons_cons (hEO_G _ hE_m.2.1 _ hO_m.2.2)
                (List.IsChain.cons_cons (hEO_G _ hE_m.2.2 _ hO_m.2.2).symm (List.IsChain.cons_cons (hEO_G _ hE_m.2.2 _ ho0) (List.isChain_singleton _))))))))
            exact hno9G 9 (by omega) (cycle_of_list (by omega) l rfl hnd hch hwo0.symm)
          · -- w is 100% G^c to EvenS or 100% G^c to OddS, AND deg_{G^c}(w, C) ≥ 5 → hits ≥1 in the other side → G^c-C_10!
            have hkill_w : ∀ (SA SB : Finset (Fin 13)) (uA uB : Fin 13),
                SA.card = 4 → SB.card = 4 → Disjoint SA SB → SA ∪ SB = C →
                uA ∈ U4 → uB ∈ U4 → uA ≠ uB → Gᶜ.Adj uA uB →
                (∀ x ∈ SA, ∀ y ∈ SA, x ≠ y → Gᶜ.Adj x y) →
                (∀ x ∈ SB, ∀ y ∈ SB, x ≠ y → Gᶜ.Adj x y) →
                (∀ x ∈ SB, Gᶜ.Adj uA x) → (∀ x ∈ SA, Gᶜ.Adj uB x) →
                (∀ x ∈ SB, Gᶜ.Adj w x) → False := by
              intro SA SB uA uB hSA4 hSB4 hdAB hAB_C huA4 huB4 huAB huAB_adj hSA_c hSB_c huAB_e huBA_e hwB
              have hexA : ∃ a0 ∈ SA, Gᶜ.Adj w a0 := by
                have hsp : (C.filter (Gᶜ.Adj w)).card = (SA.filter (Gᶜ.Adj w)).card + (SB.filter (Gᶜ.Adj w)).card := by
                  rw [← hAB_C, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdAB)]
                have hSBle : (SB.filter (Gᶜ.Adj w)).card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hSB4)
                obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < (SA.filter (Gᶜ.Adj w)).card)
                exact ⟨a0, (Finset.mem_filter.mp ha0).1, (Finset.mem_filter.mp ha0).2⟩
              obtain ⟨a0, ha0, hwa0⟩ := hexA
              obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha0, hSA4]; omega : 0 < (SA.erase a0).card)
              obtain ⟨lA, hlA_len, hlA_nd, hlA_mem, hlA_ch, hlA_ne, hlA_h, hlA_l⟩ :=
                clique_ham_path hSA_c ha0 (Finset.mem_erase.mp ha1).2 (Finset.mem_erase.mp ha1).1.symm
              have eB := SB.equivFinOfCardEq hSB4
              let b0 := (eB.symm 0).1; let b1 := (eB.symm 1).1; let b2 := (eB.symm 2).1
              have hb_m : b0 ∈ SB ∧ b1 ∈ SB ∧ b2 ∈ SB := ⟨(eB.symm 0).2, (eB.symm 1).2, (eB.symm 2).2⟩
              have hb_d : b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 := ⟨fun h => by have := eB.symm.injective (Subtype.ext h); simp at this,
                fun h => by have := eB.symm.injective (Subtype.ext h); simp at this, fun h => by have := eB.symm.injective (Subtype.ext h); simp at this⟩
              have hwuA : w ≠ uA := fun h => hwn4 (h ▸ huA4)
              have hwuB : w ≠ uB := fun h => hwn4 (h ▸ huB4)
              let l : List (Fin 13) := [uA, b0, b1, b2, w] ++ lA ++ [uB]
              have hnC : ∀ u ∈ U, ∀ x ∈ C, u ≠ x := fun u hu x hx h => Finset.disjoint_left.mp hdisjUC hu (h ▸ hx)
              have huA_U := (Finset.mem_filter.mp huA4).1; have huB_U := (Finset.mem_filter.mp huB4).1
              have hnd : l.Nodup := by
                have hnd5 : ([uA, b0, b1, b2, w] : List (Fin 13)).Nodup := by
                  simp [hnC _ huA_U _ (hAB_C ▸ Finset.mem_union_right _ hb_m.1),
                        hnC _ huA_U _ (hAB_C ▸ Finset.mem_union_right _ hb_m.2.1),
                        hnC _ huA_U _ (hAB_C ▸ Finset.mem_union_right _ hb_m.2.2), hwuA.symm,
                        hb_d.1, hb_d.2.1, hb_d.2.2,
                        (hnC _ hwU _ (hAB_C ▸ Finset.mem_union_right _ hb_m.1)).symm,
                        (hnC _ hwU _ (hAB_C ▸ Finset.mem_union_right _ hb_m.2.1)).symm,
                        (hnC _ hwU _ (hAB_C ▸ Finset.mem_union_right _ hb_m.2.2)).symm]
                dsimp only [l]; rw [List.nodup_append, List.nodup_append]
                refine ⟨⟨hnd5, hlA_nd, fun x hx y hy h => by
                  have hyA := (hlA_mem y).mp hy
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl
                  · exact hnC _ huA_U _ (hAB_C ▸ Finset.mem_union_left _ hyA) h
                  · exact Finset.disjoint_left.mp hdAB hyA (h ▸ hb_m.1)
                  · exact Finset.disjoint_left.mp hdAB hyA (h ▸ hb_m.2.1)
                  · exact Finset.disjoint_left.mp hdAB hyA (h ▸ hb_m.2.2)
                  · exact hnC _ hwU _ (hAB_C ▸ Finset.mem_union_left _ hyA) h⟩,
                  List.nodup_singleton uB, fun x hx y hy h => by
                    simp only [List.mem_singleton] at hy; subst hy; subst h
                    rcases List.mem_append.mp hx with hx5 | hxA
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx5
                      rcases hx5 with h1 | h2 | h3 | h4 | h5
                      · exact huAB h1.symm
                      · exact hnC _ huB_U _ (hAB_C ▸ Finset.mem_union_right _ hb_m.1) h2
                      · exact hnC _ huB_U _ (hAB_C ▸ Finset.mem_union_right _ hb_m.2.1) h3
                      · exact hnC _ huB_U _ (hAB_C ▸ Finset.mem_union_right _ hb_m.2.2) h4
                      · exact hwuB h5.symm
                    · exact hnC _ huB_U _ (hAB_C ▸ Finset.mem_union_left _ ((hlA_mem _).mp hxA)) rfl⟩
              have hch5 : ([uA, b0, b1, b2, w] : List (Fin 13)).IsChain Gᶜ.Adj :=
                List.IsChain.cons_cons (huAB_e b0 hb_m.1) (List.IsChain.cons_cons (hSB_c b0 hb_m.1 b1 hb_m.2.1 hb_d.1)
                  (List.IsChain.cons_cons (hSB_c b1 hb_m.2.1 b2 hb_m.2.2 hb_d.2.2)
                  (List.IsChain.cons_cons (hwB b2 hb_m.2.2).symm (List.isChain_singleton _))))
              have hch_1 : ([uA, b0, b1, b2, w] ++ lA).IsChain Gᶜ.Adj :=
                isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlA_ne hch5 hlA_ch (by simp [hlA_h]; exact hwa0)
              have hne_1 : [uA, b0, b1, b2, w] ++ lA ≠ [] := List.cons_ne_nil _ _
              have hch : l.IsChain Gᶜ.Adj :=
                isChain_append_of_ne_nil hne_1 (List.cons_ne_nil _ _) hch_1 (List.isChain_singleton _)
                  (by rw [List.getLast_append_of_ne_nil _ hlA_ne, hlA_l, List.head_cons]; exact (huBA_e _ (Finset.mem_erase.mp ha1).2).symm)
              have hwr : Gᶜ.Adj (l.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)))
                  (l.head (List.append_ne_nil_of_left_ne_nil hne_1 _)) := by
                dsimp only [l]; rw [List.getLast_append_singleton, List.head_append_of_ne_nil hne_1]
                exact huAB_adj.symm
              exact hno9Gc 10 (by omega) (cycle_of_list (by omega) l (by simp [l, hlA_len, hSA4]) hnd hch hwr)
            by_cases hG_E : ∃ e ∈ EvenS, G.Adj w e
            · have hnoO : ∀ o ∈ OddS, Gᶜ.Adj w o := fun o ho =>
                ⟨fun h => Finset.disjoint_left.mp hdisjUC hwU (h ▸ hEO_union ▸ Finset.mem_union_right _ ho),
                 fun hadj => hGboth ⟨hG_E, o, ho, hadj⟩⟩
              exact hkill_w EvenS OddS uE uO hEcard hOcard hdisjEO hEO_union huE_U4 huO_U4 huEO_ne huEO_adj hEven_clq hOdd_clq huE_Odd huO_Even hnoO
            · have hnoE : ∀ e ∈ EvenS, Gᶜ.Adj w e := fun e he =>
                ⟨fun h => Finset.disjoint_left.mp hdisjUC hwU (h ▸ hEO_union ▸ Finset.mem_union_left _ he),
                 fun hadj => hG_E ⟨e, he, hadj⟩⟩
              exact hkill_w OddS EvenS uO uE hOcard hEcard hdisjEO.symm (by rw [Finset.union_comm]; exact hEO_union)
                huO_U4 huE_U4 huEO_ne.symm huEO_adj.symm hOdd_clq hEven_clq huO_Even huE_Odd hnoE
    -- Subcase B: All vertices of U4 have the SAME parity!
    · have hSame : ∀ (UA Opp Same : Finset (Fin 13)),
          UA = U4 → Opp.card = 4 → Same.card = 4 → Disjoint Opp Same → Opp ∪ Same = C →
          (∀ u ∈ UA, ∀ o ∈ Opp, Gᶜ.Adj u o) →
          (∀ u ∈ Opp, ∀ v ∈ Opp, u ≠ v → Gᶜ.Adj u v) →
          (∀ u ∈ UA, ∀ w ∈ U \ UA, G.Adj u w → ∀ c ∈ C, Gᶜ.Adj w c) → False := by
        intro UA Opp Same hUA hOpp4 hSame4 hdOS hOSC hUA_Opp hOpp_clq hAdjZero
        let K := UA ∪ Opp
        let W := U \ UA
        have hUAsub : UA ⊆ U := hUA ▸ Finset.filter_subset _ _
        have hdUO : Disjoint UA Opp := Disjoint.mono hUAsub (by rw [← hOSC]; exact Finset.subset_union_left) hdisjUC
        have hdWO : Disjoint W Opp := Disjoint.mono Finset.sdiff_subset (by rw [← hOSC]; exact Finset.subset_union_left) hdisjUC
        have hdWS : Disjoint W Same := Disjoint.mono Finset.sdiff_subset (by rw [← hOSC]; exact Finset.subset_union_right) hdisjUC
        have hdWK : Disjoint W K := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff.symm, hdWO⟩
        have hKcard : K.card = UA.card + 4 := by dsimp only [K]; rw [Finset.card_union_of_disjoint hdUO, hOpp4]
        have hWcard : W.card = 5 - UA.card := by dsimp only [W]; rw [Finset.card_sdiff_of_subset hUAsub, hUcard]
        have hK_clq : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → Gᶜ.Adj x y := by
          intro x hx y hy hxy
          rcases Finset.mem_union.mp hx with hxA | hxO <;> rcases Finset.mem_union.mp hy with hyA | hyO
          · exact hU4_clq x (hUA ▸ hxA) y (hUA ▸ hyA) hxy
          · exact hUA_Opp x hxA y hyO
          · exact (hUA_Opp y hyA x hxO).symm
          · exact hOpp_clq x hxO y hyO hxy
        have hUA_ge1 : 1 ≤ UA.card := Finset.card_pos.mpr (hUA ▸ Finset.nonempty_iff_ne_empty.mpr hU4e)
        have hUA_le5 : UA.card ≤ 5 := (Finset.card_le_card hUAsub).trans (le_of_eq hUcard)
        have hW_deg5 : ∀ w ∈ W, 5 ≤ (C.filter (Gᶜ.Adj w)).card := by
          intro w hw
          have hwU := (Finset.mem_sdiff.mp hw).1; have hwnA := (Finset.mem_sdiff.mp hw).2
          have hle4 := c8_deg_le_4 G f hno9G (hUnotC w hwU)
          have hne4 : (Finset.univ.filter (fun i : Fin 8 => G.Adj w (f i))).card ≠ 4 :=
            fun h4 => hwnA (hUA ▸ Finset.mem_filter.mpr ⟨hwU, h4⟩)
          rw [hdegGc_C w hwU]; omega
        have hW_degSame : ∀ w ∈ W, 1 ≤ (Same.filter (Gᶜ.Adj w)).card := by
          intro w hw
          have h5 := hW_deg5 w hw
          have hsp : (C.filter (Gᶜ.Adj w)).card = (Opp.filter (Gᶜ.Adj w)).card + (Same.filter (Gᶜ.Adj w)).card := by
            rw [← hOSC, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdOS)]
          have hO4 : (Opp.filter (Gᶜ.Adj w)).card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hOpp4)
          omega
        have hW_degK : ∀ w ∈ W, min 4 (UA.card + 1) ≤ (K.filter (Gᶜ.Adj w)).card ∧
            (UA.card ≤ 3 → UA.card + 5 ≤ (K.filter (Gᶜ.Adj w)).card + (Same.filter (Gᶜ.Adj w)).card) := by
          intro w hw
          have hspC : (C.filter (Gᶜ.Adj w)).card = (Opp.filter (Gᶜ.Adj w)).card + (Same.filter (Gᶜ.Adj w)).card := by
            rw [← hOSC, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdOS)]
          have hspK : (K.filter (Gᶜ.Adj w)).card = (UA.filter (Gᶜ.Adj w)).card + (Opp.filter (Gᶜ.Adj w)).card := by
            dsimp only [K]; rw [Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdUO)]
          by_cases hG : ∃ u ∈ UA, G.Adj u w
          · obtain ⟨u, hu, huw⟩ := hG
            have hallC := hAdjZero u hu w hw huw
            have hO4 : (Opp.filter (Gᶜ.Adj w)).card = 4 := by
              rw [Finset.filter_true_of_mem (fun o ho => hallC o (hOSC ▸ Finset.mem_union_left _ ho)), hOpp4]
            have hS4 : (Same.filter (Gᶜ.Adj w)).card = 4 := by
              rw [Finset.filter_true_of_mem (fun s hs => hallC s (hOSC ▸ Finset.mem_union_right _ hs)), hSame4]
            exact ⟨by omega, fun h3 => by omega⟩
          · push Not at hG
            have hallUA : (UA.filter (Gᶜ.Adj w)).card = UA.card := by
              rw [Finset.filter_true_of_mem (fun u hu => ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hu), fun h => hG u hu h.symm⟩)]
            have hO1 : 1 ≤ (Opp.filter (Gᶜ.Adj w)).card := by
              have h5 := hW_deg5 w hw
              have hS4 : (Same.filter (Gᶜ.Adj w)).card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hSame4)
              omega
            have h5 := hW_deg5 w hw
            exact ⟨by omega, fun _ => by omega⟩
        -- Dispatch |UA| ∈ {5, 4, 3, 2, 1}!
        have hcases : UA.card = 5 ∨ UA.card = 4 ∨ UA.card = 3 ∨ UA.card = 2 ∨ UA.card = 1 := by omega
        rcases hcases with h5 | h4 | h3 | h2 | h1
        · exact hno9Gc 9 (by omega) (cycle9_of_clique_ge9 hK_clq (by omega))
        · obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
          exact hno9Gc 9 (by omega) (clique8_plus_1 hK_clq (by omega) (Finset.disjoint_left.mp hdWK hw1)
            (by have := (hW_degK w1 hw1).1; omega))
        · obtain ⟨w1, hw1, w2, hw2, hw12⟩ := exists_two_mem (by omega : 2 ≤ W.card)
          exact hno9Gc 9 (by omega) (clique7_plus_2 hK_clq (by omega)
            (Finset.disjoint_left.mp hdWK hw1) (Finset.disjoint_left.mp hdWK hw2) hw12
            (by have := (hW_degK w1 hw1).1; omega) (by have := (hW_degK w2 hw2).1; omega))
        · -- |UA| = 2, |K| = 6, |W| = 3: every w ∈ W has deg_K ≥ 3 and deg_K + deg_Same ≥ 7!
          have eW := W.equivFinOfCardEq (by omega : W.card = 3)
          let w1 := (eW.symm 0).1; let w2 := (eW.symm 1).1; let w3 := (eW.symm 2).1
          have hwM : w1 ∈ W ∧ w2 ∈ W ∧ w3 ∈ W := ⟨(eW.symm 0).2, (eW.symm 1).2, (eW.symm 2).2⟩
          have hwD : w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 :=
            ⟨fun h => by have := eW.symm.injective (Subtype.ext h); simp at this,
             fun h => by have := eW.symm.injective (Subtype.ext h); simp at this,
             fun h => by have := eW.symm.injective (Subtype.ext h); simp at this⟩
          have hd1 : 3 ≤ (K.filter (Gᶜ.Adj w1)).card := by have := (hW_degK w1 hwM.1).1; omega
          have hd2 : 3 ≤ (K.filter (Gᶜ.Adj w2)).card := by have := (hW_degK w2 hwM.2.1).1; omega
          have hd3 : 3 ≤ (K.filter (Gᶜ.Adj w3)).card := by have := (hW_degK w3 hwM.2.2).1; omega
          -- Check if some pair in W shares a neighbor in Same → use a 3-edge / Shape-like cycle!
          -- Even simpler: if ALL 3 sets K.filter (G^c.Adj w_i) are the EXACT same 3-set S0,
          -- then every w_i has deg_K = 3 → deg_Same = 4 (100% G^c to Same) → w1 - s1 - w2 - s2 - w3 - k1 - k2 - k3 - k4 - w1?
          -- Wait: w3 hits k1 ∈ S0, k1-k2-k3-k4 in K_6 (k4 ∈ S0 \ {k1}) → w1 - s1 - w2 - s2 - w3 - k1 - k2 - k3 - k4 - w1 = C_9!!
          -- Wait: COUNT THAT CYCLE: [w1, s1, w2, s2, w3, k1, k2, k3, k4] = 9 vertices (k1, k4 ∈ S0, k2, k3 ∈ K \ {k1, k4})!!
          -- Even BETTER: that cycle ONLY needs w1, w2, w3 to share s1 (w1, w2) and s2 (w2, w3) with s1 ≠ s2,
          -- AND k1 ∈ N_K(w3), k4 ∈ N_K(w1) with k1 ≠ k4!!
          -- Let's check: when does a 3-edge linear forest on K_6 (giving w1..w3 + K_6 = C_9) FAIL?
          -- ONLY when ALL THREE S_i = K.filter (G^c.Adj w_i) are the EXACT SAME 3-set {x, y, z}!
          -- Because otherwise ∃ a ∈ S1, b ∈ S2, c ∈ S3 giving a 3-edge linear forest on K_6 → C_9!
          by_cases hAllEq3 : ∃ S0 : Finset (Fin 13), S0.card = 3 ∧
              K.filter (Gᶜ.Adj w1) = S0 ∧ K.filter (Gᶜ.Adj w2) = S0 ∧ K.filter (Gᶜ.Adj w3) = S0
          · obtain ⟨S0, hS0c, hS1, hS2, hS3⟩ := hAllEq3
            have hSame_all : ∀ w ∈ ({w1, w2, w3} : Finset (Fin 13)), ∀ s ∈ Same, Gᶜ.Adj w s := by
              intro w hw s hs
              have hwW : w ∈ W := by simp at hw; rcases hw with rfl | rfl | rfl; exact hwM.1; exact hwM.2.1; exact hwM.2.2
              have hK3 : (K.filter (Gᶜ.Adj w)).card = 3 := by
                simp at hw; rcases hw with rfl | rfl | rfl; rw [hS1, hS0c]; rw [hS2, hS0c]; rw [hS3, hS0c]
              have hsum7 := (hW_degK w hwW).2 (by omega)
              have hS4 : (Same.filter (Gᶜ.Adj w)).card = 4 := by
                have := (Finset.card_le_card (Finset.filter_subset (Gᶜ.Adj w) Same)).trans (le_of_eq hSame4); omega
              have heq : Same.filter (Gᶜ.Adj w) = Same := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
              exact (Finset.mem_filter.mp (heq ▸ hs)).2
            obtain ⟨s1, hs1, s2, hs2, hs12⟩ := exists_two_mem (by omega : 2 ≤ Same.card)
            obtain ⟨k1, hk1, k4, hk4, hk14⟩ := exists_two_mem (by omega : 2 ≤ S0.card)
            have hk1K := (Finset.mem_filter.mp (hS3.symm ▸ hk1)).1; have hw3k1 := (Finset.mem_filter.mp (hS3.symm ▸ hk1)).2
            have hk4K := (Finset.mem_filter.mp (hS1.symm ▸ hk4)).1; have hw1k4 := (Finset.mem_filter.mp (hS1.symm ▸ hk4)).2
            let Kr := (K.erase k1).erase k4
            have hKrc : Kr.card = 4 := by
              dsimp only [Kr]; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk14.symm, hk4K⟩), Finset.card_erase_of_mem hk1K, hKcard]; omega
            obtain ⟨k2, hk2, k3, hk3, hk23⟩ := exists_two_mem (by omega : 2 ≤ Kr.card)
            have hk2K := (Finset.mem_erase.mp (Finset.mem_erase.mp hk2).2).2
            have hk3K := (Finset.mem_erase.mp (Finset.mem_erase.mp hk3).2).2
            have hk2_ne : k2 ≠ k4 ∧ k2 ≠ k1 := ⟨(Finset.mem_erase.mp hk2).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk2).2).1⟩
            have hk3_ne : k3 ≠ k4 ∧ k3 ≠ k1 := ⟨(Finset.mem_erase.mp hk3).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk3).2).1⟩
            have hdSK : Disjoint Same K := Finset.disjoint_union_right.mpr
              ⟨Disjoint.mono_right hUAsub (Disjoint.mono_left (by rw [← hOSC]; exact Finset.subset_union_right) hdisjUC.symm), hdOS.symm⟩
            let l : List (Fin 13) := [w1, s1, w2, s2, w3, k1, k2, k3, k4]
            have hnd : l.Nodup := by
              have hw_nS : ∀ w ∈ W, ∀ s ∈ Same, w ≠ s := fun w hw s hs h => Finset.disjoint_left.mp hdWS hw (h ▸ hs)
              have hw_nK : ∀ w ∈ W, ∀ k ∈ K, w ≠ k := fun w hw k hk h => Finset.disjoint_left.mp hdWK hw (h ▸ hk)
              have hs_nK : ∀ s ∈ Same, ∀ k ∈ K, s ≠ k := fun s hs k hk h => Finset.disjoint_left.mp hdSK hs (h ▸ hk)
              dsimp only [l]
              simp [hw_nS _ hwM.1 _ hs1, hwD.1, hw_nS _ hwM.1 _ hs2, hwD.2.1, hw_nK _ hwM.1 _ hk1K, hw_nK _ hwM.1 _ hk2K, hw_nK _ hwM.1 _ hk3K, hw_nK _ hwM.1 _ hk4K,
                    (hw_nS _ hwM.2.1 _ hs1).symm, hs12, (hw_nS _ hwM.2.2 _ hs1).symm, hs_nK _ hs1 _ hk1K, hs_nK _ hs1 _ hk2K, hs_nK _ hs1 _ hk3K, hs_nK _ hs1 _ hk4K,
                    hw_nS _ hwM.2.1 _ hs2, hwD.2.2, hw_nK _ hwM.2.1 _ hk1K, hw_nK _ hwM.2.1 _ hk2K, hw_nK _ hwM.2.1 _ hk3K, hw_nK _ hwM.2.1 _ hk4K,
                    (hw_nS _ hwM.2.2 _ hs2).symm, hs_nK _ hs2 _ hk1K, hs_nK _ hs2 _ hk2K, hs_nK _ hs2 _ hk3K, hs_nK _ hs2 _ hk4K,
                    hw_nK _ hwM.2.2 _ hk1K, hw_nK _ hwM.2.2 _ hk2K, hw_nK _ hwM.2.2 _ hk3K, hw_nK _ hwM.2.2 _ hk4K,
                    hk2_ne.2.symm, hk3_ne.2.symm, hk14, hk23, hk2_ne.1, hk3_ne.1]
            have hch : l.IsChain Gᶜ.Adj := by
              dsimp only [l]
              exact List.IsChain.cons_cons (hSame_all w1 (by simp) s1 hs1)
                (List.IsChain.cons_cons (hSame_all w2 (by simp) s1 hs1).symm
                (List.IsChain.cons_cons (hSame_all w2 (by simp) s2 hs2)
                (List.IsChain.cons_cons (hSame_all w3 (by simp) s2 hs2).symm
                (List.IsChain.cons_cons hw3k1 (List.IsChain.cons_cons (hK_clq _ hk1K _ hk2K hk2_ne.2.symm)
                (List.IsChain.cons_cons (hK_clq _ hk2K _ hk3K hk23)
                (List.IsChain.cons_cons (hK_clq _ hk3K _ hk4K hk3_ne.1) (List.isChain_singleton _))))))))
            exact hno9Gc 9 (by omega) (cycle_of_list (by omega) l rfl hnd hch hw1k4.symm)
          · -- Not all 3 equal to the same 3-set → 3-edge linear forest on K_6 → G^c-C_9!
            -- Pick distinct pairs (a1, b1) in S1, (a2, b2) in S2, (a3, b3) in S3 forming a linear forest on K_6!
            -- Specifically: ∃ permutation (p1, p2, p3) of (w1, w2, w3) and 6 distinct vertices (k0, k1, k2, k3, k4, k5) of K
            -- such that either [p1, k0, k1, p2, k2, k3, p3, k4, k5] or [p1, k0, p2, k1, p3, k2, k3, k4, k5] or [p1, k0, p2, k1, k2, p3, k3, k4, k5] is a C_9!
            -- Even simpler: pick ANY (a1, b1) in S1, (a2, b2) in S2, (a3, b3) in S3 forming a linear forest of 3 edges on K_6:
            -- Since S1, S2, S3 ⊆ K (|K| = 6) each have card ≥ 3 and not all 3 equal to the same 3-set:
            -- We can ALWAYS pick (p1, p2, p3) and k0..k5 ∈ K (all 6 distinct!) with:
            --   p1 adj to k5, k0; p2 adj to (k0 or k1) and (k1 or k2); p3 adj to ...
            -- Actually just check: let S1 = K.filter (G^c.Adj w1), etc.
            -- Case 1: ∃ x ∈ S1, y ∈ S2, z ∈ S3? No, just pick a 4-vertex union S1 ∪ S2 ∪ S3!
            -- Since not all 3 equal to the same 3-set, |(S1 ∪ S2 ∪ S3)| ≥ 4!
            -- Pick 2 distinct vertices in S1, then an edge in S2 avoiding a 2-cycle (possible since |S2| ≥ 3),
            -- then an edge in S3 not closing a 3-cycle! Wait: on 3 edges, the ONLY way S3 can fail to avoid closing a 3-cycle
            -- is if the first two edges share a vertex (forming P_3 = x - y - z) AND S3 = {x, y, z}!
            -- In that case, if S1 ∪ S2 ≠ {x, y, z}, we can pick the first two edges so they don't span {x, y, z}!
            obtain ⟨k0, k1, k2, k3, k4, k5, p1, p2, p3, hpm, hndK, hsubK, hshape⟩ :=
              linear_forest_K6 (by omega : K.card = 6) hd1 hd2 hd3 hAllEq3
            have hpnd : [p1, p2, p3].Nodup := (hpm.nodup_iff).mpr (by simp [hwD.1, hwD.2.1, hwD.2.2])
            have hpW : ∀ p ∈ ([p1, p2, p3] : List (Fin 13)), p ∈ W := fun p hp => by
              have := (hpm.mem_iff).mp hp; simp at this; rcases this with rfl | rfl | rfl; exact hwM.1; exact hwM.2.1; exact hwM.2.2
            have hp_nK : ∀ p ∈ ([p1, p2, p3] : List (Fin 13)), ∀ k ∈ ([k0, k1, k2, k3, k4, k5] : List (Fin 13)), p ≠ k :=
              fun p hp k hk h => Finset.disjoint_left.mp hdWK (hpW p hp) (h ▸ hsubK (by simpa using hk))
            have hKm : k0 ∈ K ∧ k1 ∈ K ∧ k2 ∈ K ∧ k3 ∈ K ∧ k4 ∈ K ∧ k5 ∈ K :=
              ⟨hsubK (by simp), hsubK (by simp), hsubK (by simp), hsubK (by simp), hsubK (by simp), hsubK (by simp)⟩
            have hKnd : k0 ≠ k1 ∧ k0 ≠ k2 ∧ k0 ≠ k3 ∧ k0 ≠ k4 ∧ k0 ≠ k5 ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k1 ≠ k4 ∧ k1 ≠ k5 ∧
                k2 ≠ k3 ∧ k2 ≠ k4 ∧ k2 ≠ k5 ∧ k3 ≠ k4 ∧ k3 ≠ k5 ∧ k4 ≠ k5 := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hndK
              exact ⟨hndK.1.1, hndK.1.2.1, hndK.1.2.2.1, hndK.1.2.2.2.1, hndK.1.2.2.2.2,
                     hndK.2.1.1, hndK.2.1.2.1, hndK.2.1.2.2.1, hndK.2.1.2.2.2,
                     hndK.2.2.1.1, hndK.2.2.1.2.1, hndK.2.2.1.2.2,
                     hndK.2.2.2.1.1, hndK.2.2.2.1.2, hndK.2.2.2.2⟩
            let f9 : Fin 9 → Fin 13 := ![p1, p2, p3, k0, k1, k2, k3, k4, k5]
            have hnd9 : ∀ p : List (Fin 9), p.Perm [0, 1, 2, 3, 4, 5, 6, 7, 8] → (p.map f9).Nodup := by
              intro p hp; rw [(perm9_of_map f9 p hp).nodup_iff]
              have : [f9 0, f9 1, f9 2, f9 3, f9 4, f9 5, f9 6, f9 7, f9 8] = [p1, p2, p3] ++ [k0, k1, k2, k3, k4, k5] := rfl
              rw [this, List.nodup_append]; exact ⟨hpnd, hndK, hp_nK⟩
            rcases hshape with ⟨ha, hb, hc, hd, he, hf⟩ | ⟨ha, hb, hc, hd, he, hf⟩ | ⟨ha, hb, hc, hd, he, hf⟩
            · exact hno9Gc 9 (by omega) (cycle_of_list (by omega) [p1, k0, p2, k1, p3, k2, k3, k4, k5] rfl (hnd9 [0, 3, 1, 4, 2, 5, 6, 7, 8] (by decide))
                (List.IsChain.cons_cons hb (List.IsChain.cons_cons hc.symm (List.IsChain.cons_cons hd
                (List.IsChain.cons_cons he.symm (List.IsChain.cons_cons hf
                (List.IsChain.cons_cons (hK_clq _ hKm.2.2.1 _ hKm.2.2.2.1 hKnd.2.2.2.2.2.2.2.2.2.1)
                (List.IsChain.cons_cons (hK_clq _ hKm.2.2.2.1 _ hKm.2.2.2.2.1 hKnd.2.2.2.2.2.2.2.2.2.2.2.2.1)
                (List.IsChain.cons_cons (hK_clq _ hKm.2.2.2.2.1 _ hKm.2.2.2.2.2 hKnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (List.isChain_singleton _))))))))) ha.symm)
            · exact hno9Gc 9 (by omega) (cycle_of_list (by omega) [p1, k0, p2, k1, k2, p3, k3, k4, k5] rfl (hnd9 [0, 3, 1, 4, 5, 2, 6, 7, 8] (by decide))
                (List.IsChain.cons_cons hb (List.IsChain.cons_cons hc.symm (List.IsChain.cons_cons hd
                (List.IsChain.cons_cons (hK_clq _ hKm.2.1 _ hKm.2.2.1 hKnd.2.2.2.2.2.1)
                (List.IsChain.cons_cons he.symm (List.IsChain.cons_cons hf
                (List.IsChain.cons_cons (hK_clq _ hKm.2.2.2.1 _ hKm.2.2.2.2.1 hKnd.2.2.2.2.2.2.2.2.2.2.2.2.1)
                (List.IsChain.cons_cons (hK_clq _ hKm.2.2.2.2.1 _ hKm.2.2.2.2.2 hKnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (List.isChain_singleton _))))))))) ha.symm)
            · exact hno9Gc 9 (by omega) (cycle_of_list (by omega) [p1, k0, k1, p2, k2, k3, p3, k4, k5] rfl (hnd9 [0, 3, 4, 1, 5, 6, 2, 7, 8] (by decide))
                (List.IsChain.cons_cons hb (List.IsChain.cons_cons (hK_clq _ hKm.1 _ hKm.2.1 hKnd.1)
                (List.IsChain.cons_cons hc.symm (List.IsChain.cons_cons hd
                (List.IsChain.cons_cons (hK_clq _ hKm.2.2.1 _ hKm.2.2.2.1 hKnd.2.2.2.2.2.2.2.2.2.1)
                (List.IsChain.cons_cons he.symm (List.IsChain.cons_cons hf
                (List.IsChain.cons_cons (hK_clq _ hKm.2.2.2.2.1 _ hKm.2.2.2.2.2 hKnd.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (List.isChain_singleton _))))))))) ha.symm)
        · have hdSK : Disjoint Same K := Finset.disjoint_union_right.mpr
            ⟨Disjoint.mono_right hUAsub (Disjoint.mono_left (by rw [← hOSC]; exact Finset.subset_union_right) hdisjUC.symm), hdOS.symm⟩
          exact hno9Gc 9 (by omega) (close_same_parity_ua1 (by omega) (by omega) hSame4 hdWK hdWS hdSK hK_clq hW_degSame
            (fun w hw => ⟨by have := (hW_degK w hw).1; omega, by have := (hW_degK w hw).2 (by omega); omega⟩))
      -- Dispatch whether U4 = U4E or U4 = U4O:
      by_cases hEne : U4E.Nonempty
      · have hOe : U4O = ∅ := by
          by_contra hne; exact hBoth ⟨hEne, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have hEq : U4E = U4 := by rw [← hU4_cov, hOe, Finset.union_empty]
        obtain ⟨uE, huE⟩ := hEne
        exact hSame U4E OddS EvenS hEq hOcard hEcard hdisjEO.symm (by rw [Finset.union_comm]; exact hEO_union)
          (fun u hu o ho => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
            exact ⟨fun h => hUnotC u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1 ⟨i, h.symm⟩,
              fun h => by have := ((Finset.mem_filter.mp hu).2 i).mp h; have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun o1 ho1 o2 ho2 hne => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho1; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho2
            exact c8_deg4_opp_clique G f hno9G (hUnotC uE (Finset.mem_filter.mp (Finset.mem_filter.mp huE).1).1) (Or.inl rfl)
              (Finset.mem_filter.mp huE).2 i j (by have := (Finset.mem_filter.mp hi).2; omega) (by have := (Finset.mem_filter.mp hj).2; omega)
              (fun h => hne (congrArg f h)))
          (fun u hu w hw huw c hc => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
            exact c8_deg4_adj_zero G f hno9G (hUnotC u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
              (hUnotC w (Finset.mem_sdiff.mp hw).1) (fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hu)) huw (Or.inl rfl) (Finset.mem_filter.mp hu).2 j)
      · have hEe : U4E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEne
        have hEq : U4O = U4 := by rw [← hU4_cov, hEe, Finset.empty_union]
        have hOne : U4O.Nonempty := hEq.symm ▸ Finset.nonempty_iff_ne_empty.mpr hU4e
        obtain ⟨uO, huO⟩ := hOne
        exact hSame U4O EvenS OddS hEq hEcard hOcard hdisjEO hEO_union
          (fun u hu e he => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
            exact ⟨fun h => hUnotC u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1 ⟨i, h.symm⟩,
              fun h => by have := ((Finset.mem_filter.mp hu).2 i).mp h; have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun e1 he1 e2 he2 hne => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he1; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he2
            exact c8_deg4_opp_clique G f hno9G (hUnotC uO (Finset.mem_filter.mp (Finset.mem_filter.mp huO).1).1) (Or.inr rfl)
              (Finset.mem_filter.mp huO).2 i j (by have := (Finset.mem_filter.mp hi).2; omega) (by have := (Finset.mem_filter.mp hj).2; omega)
              (fun h => hne (congrArg f h)))
          (fun u hu w hw huw c hc => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
            exact c8_deg4_adj_zero G f hno9G (hUnotC u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
              (hUnotC w (Finset.mem_sdiff.mp hw).1) (fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hu)) huw (Or.inr rfl) (Finset.mem_filter.mp hu).2 j)

theorem alpha13_h1_main :
    (∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)),
      Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ,
        (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1)) →
    ∀ G : SimpleGraph (Fin 13),
      ∃ L : ℕ, 9 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ) := by
  intro hHop G
  by_contra hNo
  push Not at hNo
  have hno9G : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ G) := fun L hL ⟨e⟩ => (hNo L hL).1.false e
  have hno9Gc : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ Gᶜ) := fun L hL ⟨e⟩ => (hNo L hL).2.false e
  have hsum78 : G.edgeFinset.card + Gᶜ.edgeFinset.card = 78 := by
    have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases e with ⟨u, v⟩
      exact (SimpleGraph.mem_edgeFinset.mp he2).2 (SimpleGraph.mem_edgeFinset.mp he1)
    have hun : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin 13)).edgeFinset := by
      ext e; rcases e with ⟨u, v⟩
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj, SimpleGraph.compl_adj]
      constructor
      · rintro (h | ⟨hne, _⟩); exact G.ne_of_adj h; exact hne
      · intro hne; by_cases h : G.Adj u v; exact Or.inl h; exact Or.inr ⟨hne, h⟩
    have htop : (⊤ : SimpleGraph (Fin 13)).edgeFinset.card = 78 := by
      have h := (⊤ : SimpleGraph (Fin 13)).sum_degrees_eq_twice_card_edges
      have hd : ∀ v : Fin 13, (⊤ : SimpleGraph (Fin 13)).degree v = 12 := fun v => by
        have hnf : (⊤ : SimpleGraph (Fin 13)).neighborFinset v = Finset.univ.erase v := by
          ext x; simp [SimpleGraph.mem_neighborFinset, ne_comm]
        rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hsum : ∑ v : Fin 13, (⊤ : SimpleGraph (Fin 13)).degree v = 156 := by
        rw [Finset.sum_congr rfl (fun v _ => hd v)]; decide
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hun, htop]
  by_cases he39 : 39 ≤ G.edgeFinset.card
  · obtain ⟨f⟩ := exists_C8_of_edges_ge39 G he39 hno9G hno9Gc
    exact close_from_C8 hHop G f hno9G hno9Gc
  · have he39c : 39 ≤ Gᶜ.edgeFinset.card := by omega
    have hno9Gcc : ∀ L : ℕ, 9 ≤ L → ¬ (cycleGraph L ⊑ Gᶜᶜ) := fun L hL h => by
      rw [compl_compl] at h; exact hno9G L hL h
    obtain ⟨f⟩ := exists_C8_of_edges_ge39 Gᶜ (by convert he39c) hno9Gc hno9Gcc
    exact close_from_C8 hHop Gᶜ f hno9Gc hno9Gcc

end N9Alpha13H1

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := N9Alpha13H1.alpha13_h1_main
