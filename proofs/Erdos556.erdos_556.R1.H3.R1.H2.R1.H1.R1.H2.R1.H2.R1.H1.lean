import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace GraphLib
open SimpleGraph Finset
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
def HasPath {V : Type*} (G : SimpleGraph V) (u v : V) (L : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length = L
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

namespace GraphLib
open SimpleGraph Finset
theorem hasPath_of_fin_adj_ends {V : Type*} {G : SimpleGraph V} {u v : V} {l : ℕ}
    (q : Fin (l + 1) → V) (hqinj : Function.Injective q)
    (h0 : q 0 = u) (hl : q (Fin.last l) = v)
    (hqadj : ∀ i : Fin l, G.Adj (q i.castSucc) (q i.succ)) :
    HasPath G u v l := by
  rw [← h0, ← hl]
  exact hasPath_of_fin_adj q hqinj hqadj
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
theorem hasPath_surgery_case1 {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (z : Fin (l + 1) → V) (hzinj : Function.Injective z)
    (hzadj : ∀ k : Fin l, G.Adj (z k.castSucc) (z k.succ))
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < l)
    {w1 w2 : V} (hw12 : w1 ≠ w2)
    (hw1 : ∀ k : Fin (l + 1), w1 ≠ z k) (hw2 : ∀ k : Fin (l + 1), w2 ≠ z k)
    (h1 : G.Adj (z ⟨i, by omega⟩) w1) (h2 : G.Adj w1 (z ⟨j, by omega⟩))
    (h3 : G.Adj (z ⟨i + 1, by omega⟩) w2) (h4 : G.Adj w2 (z ⟨j + 1, by omega⟩)) :
    HasPath G (z 0) (z (Fin.last l)) (l + 2) := by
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
theorem card_inter_ge_two {V : Type*} [DecidableEq V] {A B S : Finset V}
    (hA : A ⊆ S) (hB : B ⊆ S) (hsum : S.card + 2 ≤ A.card + B.card) :
    2 ≤ (A ∩ B).card := by
  have hu := Finset.card_union_add_card_inter A B
  have hle : (A ∪ B).card ≤ S.card := Finset.card_le_card (Finset.union_subset hA hB)
  omega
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
  ·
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
  ·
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
  ·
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
  ·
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
  ·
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
    ·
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
    ·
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
  by_contra hno
  have hno_z : ¬ HasPath G (z 0) (z (Fin.last l)) (l + 2) := by rwa [hz0, hzl]
  by_cases hcross : ∃ x0 ∈ X0, ∃ y0 ∈ Y0, G.Adj x0 y0
  ·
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
    ·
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
      ·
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
      ·
        have hs1 : 1 ≤ S.card := by omega
        have ht1 : 1 ≤ T.card := by omega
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
  ·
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
  ·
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
  ·
    have ha4 : 4 ≤ B.X.card := by omega
    have hb4 : 4 ≤ B.Y.card := by omega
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

namespace GraphLib
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected
end GraphLib

namespace GraphLib
open SimpleGraph Finset
def kopFn (n k t : ℕ) : ℕ :=
  (k - t) * (k - t - 1) / 2 + t * (n - (k - t))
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
theorem cycleGraph_of_crossing_chords {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t.castSucc) (f t.succ))
    {i j : ℕ} (hj : j < i) (hi : i ≤ L) (h3 : 3 ≤ L + 2 - (i - j))
    (h0i : G.Adj (f ⟨0, by omega⟩) (f ⟨i, by omega⟩))
    (hLj : G.Adj (f ⟨L, by omega⟩) (f ⟨j, by omega⟩)) :
    cycleGraph (L + 2 - (i - j)) ⊑ G := by
  set C := L + 2 - (i - j)
  have : NeZero C := ⟨by omega⟩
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
  have hint : ∀ i : Fin (len + 1), 0 < i.val → i.val < len → ∀ j : Fin (L + 1), q i ≠ f j := by
    intro i hi0 hilen j heq
    have hj_ne_m : j.val ≠ m := by
      intro hjm; apply hqnom i; rw [heq]; congr 1; exact Fin.ext hjm
    by_cases hjm : j.val < m
    ·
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
    ·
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
def IsVine {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin (L + 1) → V}
    (a b : ℕ) (vs : List (PathBridge G f)) : Prop :=
  vs ≠ [] ∧
  (∀ h : vs ≠ [], (vs.head h).s < a ∧ a < (vs.head h).t) ∧
  (∀ h : vs ≠ [], b < (vs.getLast h).t) ∧
  (∀ r (hr : r + 1 < vs.length),
    vs[r + 1].s < vs[r].t ∧ vs[r].t < vs[r + 1].t)
theorem exists_vine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : IsTwoConnected G)
    {L : ℕ} (f : Fin (L + 1) → V) (hfinj : Function.Injective f)
    (a b : ℕ) (ha0 : 0 < a) (hab : a ≤ b) (hbL : b < L) :
    ∃ vs : List (PathBridge G f), IsVine a b vs := by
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
    set tl := (vs.getLast hne).t
    have htl_pos : 0 < tl := by
      have : 0 < (vs.head hne).t := by omega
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
  ·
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
  ·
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
  ·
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
  ·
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
    ·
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
      ·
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
      ·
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
    ·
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
  by_cases hm1 : vs.length = 1
  ·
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
  ·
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
    ·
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
    ·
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
              ·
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
  by_cases hdone : min n (2 * d) ≤ c
  · exact ⟨c, hdone, hcyc⟩
  · exfalso
    have hL1_lt_n : L + 1 < n := by omega
    have hc_ge : L + 1 ≤ c := by omega
    have hc3 : 3 ≤ c := by omega
    have : NeZero c := ⟨by omega⟩
    obtain ⟨g, hginj, hgadj⟩ := exists_fin_adj_of_cycleGraph hc3 hcyc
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
    have hconnG : G.Connected := by
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      refine SimpleGraph.Connected.mk (fun u w => ?_)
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
theorem isTwoConnected_mono {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    (hle : G ≤ G') (h2c : IsTwoConnected G) : IsTwoConnected G' := by
  refine ⟨h2c.1, fun v => ?_⟩
  have hconn := h2c.2 v
  have : Nonempty ↑{u : V | u ≠ v} := hconn.nonempty
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  obtain ⟨w⟩ := hconn.preconnected x y
  exact ⟨w.map (⟨id, fun h => hle h⟩ : G.induce {u | u ≠ v} →g G'.induce {u | u ≠ v})⟩
theorem exists_path_of_addEdge_cycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    {c : ℕ} (hc3 : 3 ≤ c) (hnoG : ¬ (cycleGraph c ⊑ G))
    (hcyc : cycleGraph c ⊑ addEdge G u v) :
    ∃ f : Fin (c - 1 + 1) → V,
      Function.Injective f ∧ f 0 = u ∧ f (Fin.last (c - 1)) = v ∧
      ∀ i : Fin (c - 1), G.Adj (f i.castSucc) (f i.succ) := by
  have : NeZero c := ⟨by omega⟩
  obtain ⟨g, hginj, hgadj⟩ := exists_fin_adj_of_cycleGraph hc3 hcyc
  have hex_bad : ∃ r : Fin c, ¬ G.Adj (g r) (g (r + 1)) := by
    by_contra hall
    push Not at hall
    exact hnoG (cycleGraph_of_fin_adj hc3 g hginj hall)
  obtain ⟨r, hr_bad⟩ := hex_bad
  have hr_add := hgadj r
  rw [adj_addEdge] at hr_add
  have hr_uv : (g r = u ∧ g (r + 1) = v) ∨ (g r = v ∧ g (r + 1) = u) :=
    (hr_add.resolve_left hr_bad).1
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
  rcases hr_uv with ⟨hru, hrv⟩ | ⟨hrv, hru⟩
  ·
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
  ·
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
theorem card_edgeFinset_induce_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
  rw [card_edgeFinset_induce_eq]
  congr 1; ext e; simp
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
  ·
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
theorem kopylov_circumference {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    {k : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ Fintype.card V)
    (hno : ∀ c, k ≤ c → ¬ (cycleGraph c ⊑ G)) :
    G.edgeFinset.card ≤ max (kopFn (Fintype.card V) k 2) (kopFn (Fintype.card V) k ((k - 1) / 2)) := by
  classical
  set n := Fintype.card V
  suffices hmax : ∀ d : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      IsTwoConnected G →
      (∀ c, k ≤ c → ¬ (cycleGraph c ⊑ G)) →
      n * n - G.edgeFinset.card ≤ d →
      G.edgeFinset.card ≤ max (kopFn n k 2) (kopFn n k ((k - 1) / 2)) by
    exact hmax (n * n - G.edgeFinset.card) G h2c hno le_rfl
  intro d
  induction d with
  | zero =>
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
    by_cases hadd : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ ∀ c, k ≤ c → ¬ (cycleGraph c ⊑ addEdge G u v)
    · obtain ⟨u, v, huv, hnuv, hno'⟩ := hadd
      have hcard_lt : G.edgeFinset.card < (addEdge G u v).edgeFinset.card := by
        rw [card_edgeFinset_addEdge G huv hnuv]; omega
      have hle_max := ih (addEdge G u v) (isTwoConnected_mono (le_addEdge G u v) h2c) hno' (by omega)
      omega
    ·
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
      set a := (k - 1) / 2
      have ha2 : 2 ≤ a := by omega
      have hka_le : k - a ≤ n := by omega
      obtain ⟨H, _, hHge, hHcore, hHout, hHedges, _⟩ :=
        disintegrate_to_core G a (k - a) n Finset.univ (by rw [Finset.card_univ]; exact hka_le)
          (by rw [Finset.card_univ]; omega)
      rw [card_edgeFinset_induce_univ, Finset.card_univ] at hHedges
      change G.edgeFinset.card ≤ (G.induce (H : Set V)).edgeFinset.card + a * (n - H.card) at hHedges
      rcases hHcore with hHcard_eq | hHmindeg
      · have hle_H := card_edgeFinset_induce_le G H
        have h1 : G.edgeFinset.card ≤ kopFn n k a := by
          dsimp only [kopFn]; rw [hHcard_eq] at hle_H hHedges; omega
        exact le_trans h1 (le_max_right _ _)
      ·
        by_cases hHcard_eq : H.card = k - a
        · have hle_H := card_edgeFinset_induce_le G H
          have h1 : G.edgeFinset.card ≤ kopFn n k a := by
            dsimp only [kopFn]; rw [hHcard_eq] at hle_H hHedges; omega
          exact le_trans h1 (le_max_right _ _)
        have hHcard_gt : k - a + 1 ≤ H.card := by omega
        have hHclique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := by
          by_contra hnot
          push Not at hnot
          obtain ⟨u0, hu0, v0, hv0, huv0, hnuv0⟩ := hnot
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
          by_cases h0L : G.Adj (f ⟨0, by omega⟩) (f ⟨L, by omega⟩)
          · exact hno (L + 1) (by omega) (by
              have hcyc := cycleGraph_of_path_chord f hfinj hfadj (a := 0) (b := L) (by omega) le_rfl h0L
              simpa using hcyc)
          ·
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
        set t := H.card
        have ht_lt_k : t < k := by
          by_contra hge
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
          have hex_out : ∃ v0 : V, v0 ∉ H := by
            by_contra hall; push Not at hall
            have := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ H from fun v _ => hall v)
            rw [Finset.card_univ] at this; omega
          obtain ⟨v0, hv0⟩ := hex_out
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
        have hHb_eq_H : Hb = H := by
          by_contra hne
          have hex_diff : ∃ x ∈ Hb, x ∉ H := by
            by_contra hall; push Not at hall
            exact hne (Finset.Subset.antisymm hall hHsubHb)
          obtain ⟨x0, hx0Hb, hx0nH⟩ := hex_diff
          have hx0degH : (G.neighborFinset x0 ∩ H).card ≤ a := hHout x0 (Finset.mem_univ x0) hx0nH
          have hex_nonadj : ∃ y0 ∈ H, ¬ G.Adj x0 y0 := by
            by_contra hall; push Not at hall
            have hsub : H ⊆ G.neighborFinset x0 ∩ H := fun y hy =>
              Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hall y hy), hy⟩
            have := Finset.card_le_card hsub; omega
          obtain ⟨y0, hy0H, hnxy0⟩ := hex_nonadj
          have hxy0_ne : x0 ≠ y0 := fun h => hx0nH (h ▸ hy0H)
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
          ·
            have hN0_on : ∀ w ∈ Hb, G.Adj (f ⟨0, by omega⟩) w → ∃ i : Fin (L + 1), f i = w := by
              intro w hwHb hadj
              by_contra hnoton; push Not at hnoton
              by_cases hwH : w ∈ H
              ·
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
              ·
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

namespace N9Case1L11H1
open SimpleGraph Finset GraphLib
open Classical
private lemma mod_add_cancel {L i u v : ℕ} (hi : i < L) (hu : u < L) (hv : v < L)
    (h : (i + u) % L = (i + v) % L) : u = v := by
  have h1 : (i + u) % L = if i + u < L then i + u else i + u - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (i + v) % L = if i + v < L then i + v else i + v - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h; split_ifs at h <;> omega
private lemma mod_add_step_eq (i t L : ℕ) : ((i + t) % L + 1) % L = (i + (t + 1)) % L := by
  rw [Nat.mod_add_mod, Nat.add_assoc]
private lemma copy_cycleGraph_of_fn {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (xs : Fin m → V) (hinj : Function.Injective xs)
    (hadj : ∀ i : Fin m, G.Adj (xs i) (xs ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph m ⊑ G := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine ⟨⟨⟨xs, ?_⟩, hinj⟩⟩
  intro a b hab; rw [cycleGraph_adj] at hab
  rcases hab with h | h
  · have ha : a = ⟨(b.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      have h1 : a = 1 + b := eq_add_of_sub_eq h
      apply Fin.ext; rw [h1, Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.add_comm]
    rw [ha]; exact (hadj b).symm
  · have hb : b = ⟨(a.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      have h1 : b = 1 + a := eq_add_of_sub_eq h
      apply Fin.ext; rw [h1, Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.add_comm]
    rw [hb]; exact hadj a
private lemma copy_adj_step {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) :
    G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  apply f.toHom.map_rel; rw [cycleGraph_adj]; right
  have h1 : (⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = i + 1 := by
    apply Fin.ext; rw [Fin.val_add, Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
  rw [h1]; simp
private lemma cycle_of_chord_cw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) {a : ℕ} (ha2 : 2 ≤ a) (haL : a < L)
    (hchord : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (a + 1) ⊑ G := by
  let xs : Fin (a + 1) → V := fun t => f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    exact Fin.ext (mod_add_cancel i.isLt (by omega) (by omega) (congrArg Fin.val (f.injective hEq)))
  · intro t; dsimp only [xs]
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
          ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [hta])
      have heq2 : (⟨(i.val + (t.val + 1) % (a + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
        apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      rw [heq1, heq2]; exact hchord.symm
private lemma cycle_of_chord_ccw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a + 2 ≤ L)
    (hchord : G.Adj (f i) (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - a + 1) ⊑ G := by
  have hchord' : G.Adj (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)
      (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp; rw [Nat.mod_add_mod, show i.val + a + (L - a) = i.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact hchord.symm
  exact cycle_of_chord_cw hL f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) hchord'
private lemma cycle_of_ext_cw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) {v : V} (hv : v ∉ Set.range f)
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i)) (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (a + 2) ⊑ G := by
  let xs : Fin (a + 2) → V := fun t =>
    if ht : t.val ≤ a then f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ else v
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq; dsimp only [xs] at hEq
    split_ifs at hEq with c1 c2
    · exact Fin.ext (mod_add_cancel i.isLt (by omega) (by omega) (congrArg Fin.val (f.injective hEq)))
    · exact False.elim (hv ⟨_, hEq⟩)
    · exact False.elim (hv ⟨_, hEq.symm⟩)
    · exact Fin.ext (by omega)
  · intro t; dsimp only [xs]
    by_cases ht : t.val < a
    · have hmod : (t.val + 1) % (a + 2) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hstep := copy_adj_step hL f ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have heq : (⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i.val + (t.val + 1) % (a + 2)) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; rw [hmod, mod_add_step_eq]
      rw [← heq]; exact hstep
    · by_cases hta : t.val = a
      · have hmod : (t.val + 1) % (a + 2) = a + 1 := by rw [hta]; exact Nat.mod_eq_of_lt (by omega)
        rw [dif_pos (by omega), dif_neg (by omega)]
        have heq : (⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [hta])
        rw [heq]; exact h2.symm
      · have ht1 : t.val = a + 1 := by omega
        have hmod : (t.val + 1) % (a + 2) = 0 := by rw [ht1]; exact Nat.mod_self _
        rw [dif_neg (by omega), dif_pos (by omega)]
        have heq : (⟨(i.val + (t.val + 1) % (a + 2)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
          apply Fin.ext; dsimp; rw [hmod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
        rw [heq]; exact h1
private lemma cycle_of_ext_ccw {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) {v : V} (hv : v ∉ Set.range f)
    (i : Fin L) {a : ℕ} (ha1 : 1 ≤ a) (haL : a < L)
    (h1 : G.Adj v (f i)) (h2 : G.Adj v (f ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (L - a + 2) ⊑ G := by
  have h1' : G.Adj v (f ⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩) := by
    have heq : (⟨((i.val + a) % L + (L - a)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp; rw [Nat.mod_add_mod, show i.val + a + (L - a) = i.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [heq]; exact h1
  exact cycle_of_ext_cw hL f hv ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ (by omega) (by omega) h2 h1'
def bipBound11_0 (m : ℕ) : ℕ :=
  match m with
  | 14 => 95
  | 15 => 100
  | 16 => 111
  | 17 => 121
  | 18 => 130
  | 19 => 138
  | 20 => 145
  | 21 => 151
  | 22 => 156
  | _ => 200
def bipBound11_1 (m : ℕ) : ℕ :=
  match m with
  | 14 => 103
  | 15 => 114
  | 16 => 124
  | 17 => 133
  | 18 => 141
  | 19 => 148
  | 20 => 154
  | 21 => 159
  | _ => 200
private lemma rotCopy11_adj (r a b : Fin 11) (hab : (cycleGraph 11).Adj a b) :
    (cycleGraph 11).Adj ⟨(a.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩
                        ⟨(b.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ := by
  have hmk : ∀ x : Fin 11, (⟨(x.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = x + r :=
    fun _ => Fin.ext rfl
  rw [hmk a, hmk b]
  rw [SimpleGraph.cycleGraph_adj] at hab ⊢
  rcases hab with h | h
  · left; rw [add_sub_add_right_eq_sub]; exact h
  · right; rw [add_sub_add_right_eq_sub]; exact h
private def rotCopy11 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (r : Fin 11) : Copy (cycleGraph 11) G :=
  ⟨⟨fun i => f ⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩,
    fun {a b} hab => f.toHom.map_rel' (rotCopy11_adj r a b hab)⟩,
   by
    intro a b hEq
    have hmod := congrArg Fin.val (f.injective hEq)
    have h1 : (r.val + a.val) % 11 = (r.val + b.val) % 11 := by
      rw [Nat.add_comm r.val a.val, Nat.add_comm r.val b.val]; exact hmod
    exact Fin.ext (mod_add_cancel r.isLt a.isLt b.isLt h1)⟩
@[simp] private lemma rotCopy11_apply {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (r i : Fin 11) :
    rotCopy11 f r i = f ⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ := rfl
private lemma range_rotCopy11 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (r : Fin 11) :
    Set.range (rotCopy11 f r) = Set.range f := by
  ext v; constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨(j.val + 11 - r.val) % 11, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [rotCopy11_apply]; congr 1; apply Fin.ext; dsimp
    have := j.isLt; have := r.isLt
    rw [Nat.mod_add_mod, show j.val + 11 - r.val + r.val = j.val + 11 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private lemma card_filter_rotCopy11 {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (r : Fin 11) (v : V) :
    (Finset.univ.filter (fun i : Fin 11 => G.Adj v (rotCopy11 f r i))).card =
      (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card := by
  apply Finset.card_bij (fun i _ => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11))
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ hEq
    have hm := congrArg Fin.val hEq; dsimp at hm
    rw [Nat.add_comm a.val r.val, Nat.add_comm b.val r.val] at hm
    exact Fin.ext (mod_add_cancel r.isLt a.isLt b.isLt hm)
  · intro j hj
    refine ⟨⟨(j.val + 11 - r.val) % 11, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [rotCopy11_apply]
      have h : (⟨((j.val + 11 - r.val) % 11 + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = j := by
        apply Fin.ext; dsimp; have := j.isLt; have := r.isLt
        rw [Nat.mod_add_mod, show j.val + 11 - r.val + r.val = j.val + 11 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h]; exact (Finset.mem_filter.mp hj).2
    · apply Fin.ext; dsimp; have := j.isLt; have := r.isLt
      rw [Nat.mod_add_mod, show j.val + 11 - r.val + r.val = j.val + 11 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private lemma cycle_of_ext_path_cw {V : Type*} {G : SimpleGraph V} {L l a : ℕ}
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
private lemma cycle_of_ext_path_ccw {V : Type*} {G : SimpleGraph V} {L l a : ℕ}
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
private lemma cycle_of_ext_path_same_vtx {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (_hL : 3 ≤ L) (f : Copy (cycleGraph L) G)
    (q : Fin 8 → V) (hqinj : Function.Injective q)
    (hqadj : ∀ t : Fin 7, G.Adj (q t.castSucc) (q t.succ))
    (hqdisj : ∀ t : Fin 8, q t ∉ Set.range f)
    (i : Fin L) (h0 : G.Adj (q 0) (f i)) (h7 : G.Adj (q (Fin.last 7)) (f i)) :
    cycleGraph 9 ⊑ G := by
  let xs : Fin 9 → V := fun t => if h : t.val ≤ 7 then q ⟨t.val, by omega⟩ else f i
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with h1 h2 h2'
    · exact Fin.ext (Fin.mk.inj (hqinj hEq))
    · exact False.elim (hqdisj _ ⟨i, hEq.symm⟩)
    · exact False.elim (hqdisj _ ⟨i, hEq⟩)
    · exact Fin.ext (by omega)
  · intro t; dsimp only [xs]
    by_cases ht7 : t.val < 7
    · have hm : (t.val + 1) % 9 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [show t.val ≤ 7 by omega, ↓reduceDIte, hm, show t.val + 1 ≤ 7 by omega]
      exact hqadj ⟨t.val, ht7⟩
    · by_cases hteq : t.val = 7
      · have hm : (t.val + 1) % 9 = 8 := by rw [hteq]
        simp only [show t.val ≤ 7 by omega, ↓reduceDIte, hm, show ¬ 8 ≤ 7 by omega]
        have heq1 : (⟨t.val, by omega⟩ : Fin 8) = Fin.last 7 := Fin.ext (by simp [hteq])
        rw [heq1]; exact h7
      · have ht8 : t.val = 8 := by have := t.isLt; omega
        have hm : (t.val + 1) % 9 = 0 := by rw [ht8]
        simp only [show ¬ t.val ≤ 7 by omega, ↓reduceDIte, hm, Nat.zero_le]
        exact h0.symm
private lemma cycle9_of_O1_path_and_ext {V : Type*} {G : SimpleGraph V} {l p : ℕ}
    (hlp : l + p = 7) (hl : 1 ≤ l) (hp : 1 ≤ p)
    (f : Copy (cycleGraph 11) G)
    (L : List (Fin 11)) (hLlen : L.length = p + 1) (hLnd : L.Nodup)
    (hLadj : ∀ t : Fin p, G.Adj (f (L.get ⟨t.val, by omega⟩)) (f (L.get ⟨t.val + 1, by omega⟩)))
    (q : Fin (l + 1) → V) (hqinj : Function.Injective q)
    (hqadj : ∀ t : Fin l, G.Adj (q t.castSucc) (q t.succ))
    (hqdisj : ∀ t : Fin (l + 1), q t ∉ Set.range f)
    (h0 : G.Adj (q 0) (f (L.get ⟨0, by omega⟩)))
    (h1 : G.Adj (q (Fin.last l)) (f (L.get ⟨p, by omega⟩))) :
    cycleGraph 9 ⊑ G := by
  let xs : Fin 9 → V := fun t =>
    if h : t.val ≤ l then q ⟨t.val, by omega⟩
    else f (L.get ⟨8 - t.val, by omega⟩)
  refine copy_cycleGraph_of_fn (by omega) xs ?_ ?_
  · intro t1 t2 hEq
    dsimp only [xs] at hEq
    split_ifs at hEq with h1le h2le h2le'
    · exact Fin.ext (Fin.mk.inj (hqinj hEq))
    · exact False.elim (hqdisj _ ⟨_, hEq.symm⟩)
    · exact False.elim (hqdisj _ ⟨_, hEq⟩)
    · have hget := f.injective hEq
      have hidx := (List.nodup_iff_injective_get.mp hLnd) hget
      have hv := congrArg Fin.val hidx; dsimp at hv
      have := t1.isLt; have := t2.isLt; exact Fin.ext (by omega)
  · intro t; dsimp only [xs]
    by_cases ht_lt : t.val < l
    · have hm : (t.val + 1) % 9 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [show t.val ≤ l by omega, ↓reduceDIte, hm, show t.val + 1 ≤ l by omega]
      exact hqadj ⟨t.val, ht_lt⟩
    · by_cases ht_eq : t.val = l
      · have hm : (t.val + 1) % 9 = l + 1 := by rw [ht_eq]; exact Nat.mod_eq_of_lt (by omega)
        simp only [show t.val ≤ l by omega, ↓reduceDIte, hm, show ¬ l + 1 ≤ l by omega]
        have e1 : (⟨t.val, by omega⟩ : Fin (l + 1)) = Fin.last l := Fin.ext (by simp [ht_eq])
        have e2 : (⟨8 - (l + 1), by omega⟩ : Fin L.length) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [e1, e2]; exact h1
      · by_cases ht8 : t.val = 8
        · have hm : (t.val + 1) % 9 = 0 := by rw [ht8]
          simp only [show ¬ t.val ≤ l by omega, ↓reduceDIte, hm, Nat.zero_le]
          have e1 : (⟨8 - t.val, by omega⟩ : Fin L.length) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [e1]; exact h0.symm
        · have ht_lt8 : t.val < 8 := by have := t.isLt; omega
          have hm : (t.val + 1) % 9 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [show ¬ t.val ≤ l by omega, ↓reduceDIte, hm, show ¬ t.val + 1 ≤ l by omega]
          have hs := (hLadj ⟨8 - (t.val + 1), by omega⟩).symm
          have e1 : (⟨8 - (t.val + 1) + 1, by omega⟩ : Fin L.length) = ⟨8 - t.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [e1] at hs; exact hs
private lemma cycle9_of_O1_list {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G)
    (L : List (Fin 11)) (hLlen : L.length = 9) (hLnd : L.Nodup)
    (hLadj : ∀ t : Fin 9, G.Adj (f (L.get ⟨t.val, by omega⟩)) (f (L.get ⟨(t.val + 1) % 9, by omega⟩))) :
    cycleGraph 9 ⊑ G := by
  refine copy_cycleGraph_of_fn (by omega) (fun t : Fin 9 => f (L.get ⟨t.val, by omega⟩)) ?_ hLadj
  intro a b hEq
  have hidx := (List.nodup_iff_injective_get.mp hLnd) (f.injective hEq)
  exact Fin.ext (by simpa using congrArg Fin.val hidx)
private lemma adj_cycle11_step {V : Type*} {G : SimpleGraph V} (f : Copy (cycleGraph 11) G)
    (a b : Fin 11) (h : (a.val + 1) % 11 = b.val ∨ (b.val + 1) % 11 = a.val) :
    G.Adj (f a) (f b) := by
  rcases h with h | h
  · have hb : (⟨(a.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = b := Fin.ext h
    rw [← hb]; exact copy_adj_step (by omega) f a
  · have ha : (⟨(b.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = a := Fin.ext h
    rw [← ha]; exact (copy_adj_step (by omega) f b).symm
private def maskBit11 (m k : ℕ) : Bool := ((m >>> k) &&& 1) == 1
private def maskPop11 (m : ℕ) : ℕ :=
  (List.range 11).countP (fun k => maskBit11 m k)
private def isValidMask11 (m : ℕ) : Bool :=
  (List.range 11).all (fun k => !(maskBit11 m k && maskBit11 m ((k + 4) % 11)))
private def finsetToMask11 (S : Finset (Fin 11)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val
private lemma finsetToMask11_lt (S : Finset (Fin 11)) : finsetToMask11 S < 2048 := by
  have h1 : finsetToMask11 S ≤ ∑ i : Fin 11, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h2 : (∑ i : Fin 11, 2 ^ i.val) = 2047 := by decide
  omega
private lemma maskBit11_eq_testBit (m : ℕ) {k : ℕ} : maskBit11 m k = m.testBit k := by
  unfold maskBit11; rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  cases h : (m / 2 ^ k) % 2 with
  | zero => simp [Nat.and_one_is_mod, h]
  | succ n =>
    have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hn : n = 0 := by omega
    subst hn; simp [Nat.and_one_is_mod, h]
private lemma sum_two_pow_lt {N : ℕ} :
    ∀ m : ℕ, ∑ s ∈ (Finset.univ : Finset (Fin N)).filter (fun s => s.val < m), 2 ^ s.val < 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have hsp : (Finset.univ : Finset (Fin N)).filter (fun s => s.val < m + 1) =
        (Finset.univ : Finset (Fin N)).filter (fun s => s.val < m) ∪
        (Finset.univ : Finset (Fin N)).filter (fun s => s.val = m) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint ((Finset.univ : Finset (Fin N)).filter (fun s => s.val < m))
        ((Finset.univ : Finset (Fin N)).filter (fun s => s.val = m)) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hsp, Finset.sum_union hdisj]
    have h1 := sum_two_pow_lt (N := N) m
    have h2 : ∑ s ∈ (Finset.univ : Finset (Fin N)).filter (fun s => s.val = m), 2 ^ s.val ≤ 2 ^ m := by
      by_cases hm : m < N
      · have hfeq : (Finset.univ : Finset (Fin N)).filter (fun s => s.val = m) = {⟨m, hm⟩} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        rw [hfeq, Finset.sum_singleton]
      · have hfeq : (Finset.univ : Finset (Fin N)).filter (fun s => s.val = m) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr (fun s hs => hm (by have := (Finset.mem_filter.mp hs).2; omega))
        rw [hfeq, Finset.sum_empty]; exact Nat.zero_le _
    rw [Nat.pow_succ]; omega
private lemma sum_two_pow_testBit {N : ℕ} (F : Finset (Fin N)) (t : Fin N) :
    (∑ s ∈ F, 2 ^ s.val).testBit t.val = decide (t ∈ F) := by
  have hdis1 : Disjoint (F.filter (fun s => s.val < t.val)) (F.filter (fun s => t.val < s.val)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsp : ∑ s ∈ F, 2 ^ s.val =
      (∑ s ∈ F.filter (fun s => s.val < t.val), 2 ^ s.val) +
      (if t ∈ F then 2 ^ t.val else 0) +
      (∑ s ∈ F.filter (fun s => t.val < s.val), 2 ^ s.val) := by
    by_cases htF : t ∈ F
    · rw [if_pos htF]
      have hun : F = insert t (F.filter (fun s => s.val < t.val) ∪ F.filter (fun s => t.val < s.val)) := by
        ext s; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hs; by_cases hst : s = t
          · exact Or.inl hst
          · right; have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
            by_cases hlt : s.val < t.val; exact Or.inl ⟨hs, hlt⟩; exact Or.inr ⟨hs, by omega⟩
        · rintro (rfl | ⟨hs, _⟩ | ⟨hs, _⟩) <;> assumption
      have hnt : t ∉ F.filter (fun s => s.val < t.val) ∪ F.filter (fun s => t.val < s.val) := by
        simp only [Finset.mem_union, Finset.mem_filter]; omega
      conv_lhs => rw [hun]
      rw [Finset.sum_insert hnt, Finset.sum_union hdis1]; ring
    · rw [if_neg htF, Nat.add_zero]
      have hun : F = F.filter (fun s => s.val < t.val) ∪ F.filter (fun s => t.val < s.val) := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hs; have hne : s.val ≠ t.val := fun h => htF (Fin.ext h ▸ hs)
          by_cases hlt : s.val < t.val; exact Or.inl ⟨hs, hlt⟩; exact Or.inr ⟨hs, by omega⟩
        · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      conv_lhs => rw [hun]; rw [Finset.sum_union hdis1]
  have hlo : ∑ s ∈ F.filter (fun s => s.val < t.val), 2 ^ s.val < 2 ^ t.val := by
    have hsub2 : F.filter (fun s => s.val < t.val) ⊆ Finset.univ.filter (fun s : Fin N => s.val < t.val) :=
      fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : Fin N => 2 ^ s.val) hsub2 (fun _ _ _ => Nat.zero_le _)
    exact lt_of_le_of_lt hle (sum_two_pow_lt t.val)
  have hhi : 2 ^ (t.val + 1) ∣ ∑ s ∈ F.filter (fun s => t.val < s.val), 2 ^ s.val := by
    apply Finset.dvd_sum; intro s hs
    exact Nat.pow_dvd_pow 2 (by have := (Finset.mem_filter.mp hs).2; omega)
  obtain ⟨q, hq⟩ := hhi
  rw [hsp, hq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases htF : t ∈ F
  · rw [if_pos htF, show (∑ s ∈ F.filter (fun s => s.val < t.val), 2 ^ s.val) + 2 ^ t.val + 2 ^ (t.val + 1) * q =
        (∑ s ∈ F.filter (fun s => s.val < t.val), 2 ^ s.val) + 2 ^ t.val * (1 + 2 * q) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos t.val), Nat.div_eq_of_lt hlo, Nat.zero_add]
    simp [htF]
  · rw [if_neg htF, Nat.add_zero, show 2 ^ (t.val + 1) * q = 2 ^ t.val * (2 * q) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos t.val), Nat.div_eq_of_lt hlo, Nat.zero_add]
    simp [htF]
private lemma finsetToMask11_testBit (S : Finset (Fin 11)) (k : Fin 11) :
    (finsetToMask11 S).testBit k.val = decide (k ∈ S) := sum_two_pow_testBit S k
private lemma maskBit11_finsetToMask11 (S : Finset (Fin 11)) (k : Fin 11) :
    maskBit11 (finsetToMask11 S) k.val = true ↔ k ∈ S := by
  rw [maskBit11_eq_testBit, finsetToMask11_testBit, decide_eq_true_iff]
private lemma maskPop11_finsetToMask11 (S : Finset (Fin 11)) :
    maskPop11 (finsetToMask11 S) = S.card := by
  unfold maskPop11
  have h1 : (List.range 11).countP (fun k => maskBit11 (finsetToMask11 S) k) =
      (Finset.univ.filter (fun k : Fin 11 => maskBit11 (finsetToMask11 S) k.val = true)).card := by
    have hr : (List.range 11).countP (fun k => maskBit11 (finsetToMask11 S) k) =
        ((List.finRange 11).map Fin.val).countP (fun k => maskBit11 (finsetToMask11 S) k) := rfl
    rw [hr, List.countP_map]
    have hnodup : (List.finRange 11).Nodup := List.nodup_finRange 11
    rw [show (Finset.univ.filter (fun k : Fin 11 => maskBit11 (finsetToMask11 S) k.val = true)) =
        ((List.finRange 11).filter (fun k : Fin 11 => maskBit11 (finsetToMask11 S) k.val)).toFinset by
      ext k; simp]
    rw [List.toFinset_card_of_nodup (hnodup.filter _), List.countP_eq_length_filter]; rfl
  rw [h1]; congr 1; ext k; simp [maskBit11_finsetToMask11]
private lemma validMask_of_ext {V : Type*} {G : SimpleGraph V}
    (f : Copy (cycleGraph 11) G) (hno9 : ¬ (cycleGraph 9 ⊑ G))
    {v : V} (hv : v ∉ Set.range f) :
    isValidMask11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) = true := by
  simp only [isValidMask11, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  intro k hk; by_contra hboth
  have hb : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) k = true ∧
            maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) ((k + 4) % 11) = true := by
    cases h1 : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) k <;>
    cases h2 : maskBit11 (finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i)))) ((k + 4) % 11) <;>
    simp_all
  have h1 := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ ⟨k, hk⟩).mp hb.1)).2
  have h2 := (Finset.mem_filter.mp ((maskBit11_finsetToMask11 _ ⟨(k + 4) % 11, Nat.mod_lt _ (by omega)⟩).mp hb.2)).2
  exact hno9 (cycle_of_ext_ccw (by omega) f hv ⟨k, hk⟩ (by omega) (by omega) h1 h2)
private def bitsNToMask (N : ℕ) (xs : List ℕ) (b : ℕ) : ℕ :=
  (List.range N).foldl (fun acc t => if ((b >>> t) &&& 1) == 1 then acc ||| (1 <<< (xs.getD t 0)) else acc) 0
private lemma bitsNToMask_testBit (N : ℕ) (xs : List ℕ) (b k : ℕ) :
    (bitsNToMask N xs b).testBit k =
      (List.range N).any (fun t => (((b >>> t) &&& 1) == 1) && decide (xs.getD t 0 = k)) := by
  unfold bitsNToMask
  have hfold : ∀ (ts : List ℕ) (acc : ℕ),
      (ts.foldl (fun a t => if ((b >>> t) &&& 1) == 1 then a ||| (1 <<< (xs.getD t 0)) else a) acc).testBit k =
      (acc.testBit k || ts.any (fun t => (((b >>> t) &&& 1) == 1) && decide (xs.getD t 0 = k))) := by
    intro ts; induction ts with
    | nil => intro acc; simp
    | cons t tl ih =>
      intro acc; simp only [List.foldl, List.any_cons]; rw [ih]
      by_cases hb : (((b >>> t) &&& 1) == 1) = true
      · rw [if_pos hb, hb, Bool.true_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        cases acc.testBit k <;> cases decide (xs.getD t 0 = k) <;> cases tl.any _ <;> rfl
      · rw [if_neg hb, Bool.eq_false_iff.mpr hb, Bool.false_and, Bool.false_or]
  rw [hfold (List.range N) 0, Nat.zero_testBit, Bool.false_or]
private lemma bitsN_cover (N : ℕ) (xs : List ℕ) (hxs : xs.length = N)
    (hlt : ∀ x ∈ xs, x < 11) (S : Finset (Fin 11))
    (hsub : ∀ i ∈ S, i.val ∈ xs) :
    ∃ b < 2 ^ N, bitsNToMask N xs b = finsetToMask11 S := by
  have hget_lt : ∀ t : Fin N, xs.getD t.val 0 < 11 := fun t => hlt _ (by
    have : xs.getD t.val 0 = xs.get ⟨t.val, by omega⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [this]; exact List.get_mem _ _)
  let F : Finset (Fin N) := Finset.univ.filter (fun t => (⟨xs.getD t.val 0, hget_lt t⟩ : Fin 11) ∈ S)
  let b := ∑ t ∈ F, 2 ^ t.val
  have hb_lt : b < 2 ^ N := by
    have hsubF : F ⊆ Finset.univ.filter (fun s : Fin N => s.val < N) :=
      fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : Fin N => 2 ^ s.val) hsubF (fun _ _ _ => Nat.zero_le _))
      (sum_two_pow_lt N)
  refine ⟨b, hb_lt, ?_⟩
  apply Nat.eq_of_testBit_eq; intro k
  rw [bitsNToMask_testBit]
  have hb_bit : ∀ t : Fin N, (((b >>> t.val) &&& 1) == 1) = decide (t ∈ F) := fun t => by
    change maskBit11 b t.val = decide (t ∈ F)
    rw [maskBit11_eq_testBit b]; exact sum_two_pow_testBit F t
  by_cases hk : k < 11
  · rw [finsetToMask11_testBit S ⟨k, hk⟩]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨t, htN, hbt, heq⟩
      have htf : (⟨t, htN⟩ : Fin N) ∈ F := of_decide_eq_true (by rw [← hb_bit ⟨t, htN⟩]; exact hbt)
      have hm := (Finset.mem_filter.mp htf).2
      exact (Fin.ext heq : (⟨xs.getD t 0, hget_lt ⟨t, htN⟩⟩ : Fin 11) = ⟨k, hk⟩) ▸ hm
    · intro hkS
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp (hsub ⟨k, hk⟩ hkS)
      have hgetd : xs.getD idx.val 0 = k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt]; exact hidx_eq
      refine ⟨idx.val, by omega, ?_, hgetd⟩
      rw [hb_bit ⟨idx.val, by omega⟩, decide_eq_true_iff]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      convert hkS
  · have hR : (finsetToMask11 S).testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show finsetToMask11 S < 2 ^ 11 from finsetToMask11_lt S)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hR, Bool.eq_false_iff]; intro h
    obtain ⟨t, ht, h2⟩ := List.any_eq_true.mp h
    obtain ⟨_, h2b⟩ := Bool.and_eq_true_iff.mp h2
    have heq := of_decide_eq_true h2b
    have hlt_t := hget_lt ⟨t, List.mem_range.mp ht⟩; dsimp only at hlt_t; omega
private def sameAllow0 : List ℕ := [0, 2, 4, 7, 9]
private def sameAllowFor (j : ℕ) : List ℕ :=
  [j, (j + 2) % 11, (j + 4) % 11, (j + 7) % 11, (j + 9) % 11]
private def samePairCompat (m1 m2 : ℕ) : Bool :=
  (List.range 11).all (fun i =>
    !maskBit11 m1 i ||
    (List.range 11).all (fun j =>
      !maskBit11 m2 j ||
      let d := (j + 11 - i) % 11
      decide (d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 7 ∨ d = 9)))
private lemma same_pair_sum_le_4_dec :
    (List.range 5).all (fun idx =>
      let j0 := sameAllow0.getD idx 0
      (List.range 32).all (fun b1 =>
        let m1 := bitsNToMask 5 (sameAllowFor j0) b1
        !isValidMask11 m1 ||
        (List.range 32).all (fun b2 =>
          let m2 := bitsNToMask 5 sameAllow0 b2
          !isValidMask11 m2 || !samePairCompat m1 m2 ||
          decide (maskPop11 m1 + maskPop11 m2 ≤ 4)))) = true := by decide
private lemma same_side_pair_deg_le_4 {V : Type*} {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (f : Copy (cycleGraph 11) G)
    {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f)
    (hdu4 : (Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card ≤ 4)
    (hdv4 : (Finset.univ.filter (fun x : Fin 11 => G.Adj v (f x))).card ≤ 4)
    (hp2 : HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, hv⟩ 2)
    (hp4 : HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, hv⟩ 4)
    (hp6 : HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, hv⟩ 6) :
    (Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card +
    (Finset.univ.filter (fun x : Fin 11 => G.Adj v (f x))).card ≤ 4 := by
  let Su := Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))
  let Sv := Finset.univ.filter (fun x : Fin 11 => G.Adj v (f x))
  change Su.card ≤ 4 at hdu4; change Sv.card ≤ 4 at hdv4
  by_cases hSu0 : Su.card = 0
  · change Su.card + Sv.card ≤ 4; omega
  · by_cases hSv0 : Sv.card = 0
    · change Su.card + Sv.card ≤ 4; omega
    · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < Su.card)
      let f' := rotCopy11 f i0
      have hrf' : Set.range f' = Set.range f := range_rotCopy11 f i0
      have hu' : u ∉ Set.range f' := hrf'.symm ▸ hu
      have hv' : v ∉ Set.range f' := hrf'.symm ▸ hv
      let Su' := Finset.univ.filter (fun x : Fin 11 => G.Adj u (f' x))
      let Sv' := Finset.univ.filter (fun x : Fin 11 => G.Adj v (f' x))
      have hcu : Su'.card = Su.card := card_filter_rotCopy11 f i0 u
      have hcv : Sv'.card = Sv.card := card_filter_rotCopy11 f i0 v
      have h0u : (0 : Fin 11) ∈ Su' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [rotCopy11_apply]
        have : (⟨((0 : Fin 11).val + i0.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i0 := Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt])
        rw [this]; exact (Finset.mem_filter.mp hi0).2
      have hNoDist : ∀ (x y : Fin 11), x ∈ Su' → y ∈ Sv' →
          let d := (y.val + 11 - x.val) % 11
          d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 7 ∨ d = 9 := by
        intro x y hx hy
        have hux := (Finset.mem_filter.mp hx).2
        have hvy := (Finset.mem_filter.mp hy).2
        set d := (y.val + 11 - x.val) % 11
        have hd_lt : d < 11 := Nat.mod_lt _ (by omega)
        have hy_eq : (⟨(x.val + d) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = y := by
          apply Fin.ext; dsimp [d]; have := x.isLt; have := y.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show x.val + (y.val + 11 - x.val) = y.val + 11 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hbad : ∀ l : ℕ, 1 ≤ l → HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, hv⟩ l →
            (1 ≤ d ∧ d < 11) → (l + 2 + d = 9 ∨ l + 2 + (11 - d) = 9) → False := by
          intro l hl hp ⟨hd1, hd11⟩ hlen
          obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath hp
          let q' : Fin (l + 1) → V := fun t => (q t).1
          have hq'0 : G.Adj (q' 0) (f' x) := by
            have : q' 0 = u := congrArg Subtype.val hq0; rw [this]; exact hux
          have hq'l : G.Adj (q' (Fin.last l)) (f' ⟨(x.val + d) % 11, Nat.mod_lt _ (by omega)⟩) := by
            have : q' (Fin.last l) = v := congrArg Subtype.val hql; rw [this, hy_eq]; exact hvy
          rcases hlen with h | h
          · have hc := cycle_of_ext_path_cw (by omega) hl hd1 hd11 f' q' (fun a b hab => hqinj (Subtype.ext hab))
              hqadj (fun t => hrf'.symm ▸ (q t).2) x hq'0 hq'l
            rw [h] at hc; exact h9 hc
          · have hc := cycle_of_ext_path_ccw (by omega) hl hd1 hd11 f' q' (fun a b hab => hqinj (Subtype.ext hab))
              hqadj (fun t => hrf'.symm ▸ (q t).2) x hq'0 hq'l
            rw [h] at hc; exact h9 hc
        by_contra hnot
        have hcases : d = 1 ∨ d = 10 ∨ d = 3 ∨ d = 8 ∨ d = 5 ∨ d = 6 := by omega
        rcases hcases with h | h | h | h | h | h
        · exact hbad 6 (by omega) hp6 (by omega) (Or.inl (by omega))
        · exact hbad 6 (by omega) hp6 (by omega) (Or.inr (by omega))
        · exact hbad 4 (by omega) hp4 (by omega) (Or.inl (by omega))
        · exact hbad 4 (by omega) hp4 (by omega) (Or.inr (by omega))
        · exact hbad 2 (by omega) hp2 (by omega) (Or.inl (by omega))
        · exact hbad 2 (by omega) hp2 (by omega) (Or.inr (by omega))
      obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < Sv'.card)
      have hj0_in : j0.val ∈ sameAllow0 := by
        have h := hNoDist 0 j0 h0u hj0
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt] at h
        unfold sameAllow0; rcases h with h | h | h | h | h <;> simp [h]
      have hSv_sub : ∀ y ∈ Sv', y.val ∈ sameAllow0 := by
        intro y hy; have h := hNoDist 0 y h0u hy
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt] at h
        unfold sameAllow0; rcases h with h | h | h | h | h <;> simp [h]
      have hSu_sub : ∀ x ∈ Su', x.val ∈ sameAllowFor j0.val := by
        intro x hx; have h := hNoDist x j0 hx hj0
        simp only [sameAllowFor, List.mem_cons, List.not_mem_nil, or_false]
        have := x.isLt; have := j0.isLt
        rcases h with h | h | h | h | h
        · left; omega
        · right; right; right; right; omega
        · right; right; right; left; omega
        · right; right; left; omega
        · right; left; omega
      obtain ⟨idx, hidx5, hidx_eq⟩ : ∃ idx < 5, sameAllow0.getD idx 0 = j0.val := by
        unfold sameAllow0 at hj0_in ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj0_in
        rcases hj0_in with h | h | h | h | h
        · exact ⟨0, by omega, h.symm⟩
        · exact ⟨1, by omega, h.symm⟩
        · exact ⟨2, by omega, h.symm⟩
        · exact ⟨3, by omega, h.symm⟩
        · exact ⟨4, by omega, h.symm⟩
      have hlt_for : ∀ x ∈ sameAllowFor j0.val, x < 11 := by
        unfold sameAllowFor; fin_cases j0 <;> decide
      obtain ⟨b1, hb1, hm1⟩ := bitsN_cover 5 (sameAllowFor j0.val) (by unfold sameAllowFor; rfl) hlt_for Su' hSu_sub
      obtain ⟨b2, hb2, hm2⟩ := bitsN_cover 5 sameAllow0 rfl (by decide) Sv' hSv_sub
      have hdec := List.all_eq_true.mp same_pair_sum_le_4_dec idx (List.mem_range.mpr hidx5)
      dsimp only at hdec; rw [hidx_eq] at hdec
      have hdec1 := List.all_eq_true.mp hdec b1 (List.mem_range.mpr hb1)
      rw [hm1] at hdec1
      have hv1 : isValidMask11 (finsetToMask11 Su') = true := validMask_of_ext f' h9 hu'
      simp only [hv1, Bool.not_true, Bool.false_or] at hdec1
      have hdec2 := List.all_eq_true.mp hdec1 b2 (List.mem_range.mpr hb2)
      rw [hm2] at hdec2
      have hv2 : isValidMask11 (finsetToMask11 Sv') = true := validMask_of_ext f' h9 hv'
      have hcomp : samePairCompat (finsetToMask11 Su') (finsetToMask11 Sv') = true := by
        simp only [samePairCompat, List.all_eq_true, List.mem_range]
        intro i hi
        by_cases hbi : maskBit11 (finsetToMask11 Su') i = true
        · simp only [hbi, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range]
          intro j hj
          by_cases hbj : maskBit11 (finsetToMask11 Sv') j = true
          · simp only [hbj, Bool.not_true, Bool.false_or, decide_eq_true_eq]
            exact hNoDist ⟨i, hi⟩ ⟨j, hj⟩ ((maskBit11_finsetToMask11 Su' ⟨i, hi⟩).mp hbi)
              ((maskBit11_finsetToMask11 Sv' ⟨j, hj⟩).mp hbj)
          · simp [hbj]
        · simp [hbi]
      simp only [hv2, hcomp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hdec2
      rw [maskPop11_finsetToMask11, maskPop11_finsetToMask11, hcu, hcv] at hdec2
      exact hdec2
private def allowOfDeg5 (m5 : ℕ) : ℕ :=
  (List.range 11).foldl (fun acc x =>
    if (List.range 11).all (fun y => !maskBit11 m5 y || decide ((x + 11 - y) % 11 ≠ 5 ∧ (x + 11 - y) % 11 ≠ 6))
    then acc ||| (1 <<< x) else acc) 0
private def allLt2048Aux (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => f base
  | d + 1, base => allLt2048Aux f d base && allLt2048Aux f d (base + (1 <<< d))
private lemma of_allLt2048Aux {f : ℕ → Bool} :
    ∀ d base m, allLt2048Aux f d base = true → base ≤ m → m < base + (1 <<< d) → f m = true
  | 0, base, m, h, hge, hlt => by
    have : m = base := by simp only [Nat.shiftLeft_zero] at hlt; omega
    subst this; exact h
  | d + 1, base, m, h, hge, hlt => by
    have hsplit := Bool.and_eq_true_iff.mp h
    have hpow : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
    by_cases hm : m < base + (1 <<< d)
    · exact of_allLt2048Aux d base m hsplit.1 hge hm
    · exact of_allLt2048Aux d (base + (1 <<< d)) m hsplit.2 (by omega) (by omega)
private lemma deg5_allow_is_dist3_dec :
    allLt2048Aux (fun m5 =>
      !(isValidMask11 m5 && decide (maskPop11 m5 = 5)) ||
      let aw := allowOfDeg5 m5
      (List.range 11).all (fun i =>
        !maskBit11 aw i ||
        (List.range 11).all (fun j =>
          !maskBit11 aw j || decide (i = j ∨ (j + 11 - i) % 11 = 3 ∨ (i + 11 - j) % 11 = 3)))) 11 0 = true := by decide
private lemma deg5_nbr_two_at_dist3 {V : Type*} {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (f : Copy (cycleGraph 11) G)
    {v w : V} (hv : v ∉ Set.range f) (hw : w ∉ Set.range f) (hvw : G.Adj v w)
    (hv5 : (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5)
    {x y : Fin 11} (hxy : x ≠ y) (hwx : G.Adj w (f x)) (hwy : G.Adj w (f y)) :
    (y.val + 11 - x.val) % 11 = 3 ∨ (x.val + 11 - y.val) % 11 = 3 := by
  let Sv := Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))
  have hdec := of_allLt2048Aux 11 0 (finsetToMask11 Sv) deg5_allow_is_dist3_dec (Nat.zero_le _) (finsetToMask11_lt Sv)
  have hvv : isValidMask11 (finsetToMask11 Sv) = true := validMask_of_ext f h9 hv
  have hvp : maskPop11 (finsetToMask11 Sv) = 5 := by rw [maskPop11_finsetToMask11]; exact hv5
  simp only [hvv, hvp, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at hdec
  have hbit_aw : ∀ z : Fin 11, G.Adj w (f z) → maskBit11 (allowOfDeg5 (finsetToMask11 Sv)) z.val = true := by
    intro z hwz
    have hno56 : ∀ y : Fin 11, y ∈ Sv → (z.val + 11 - y.val) % 11 ≠ 5 ∧ (z.val + 11 - y.val) % 11 ≠ 6 := by
      intro y hy
      have hvy := (Finset.mem_filter.mp hy).2
      have hq : HasPath (G.induce (Set.range f)ᶜ) ⟨v, hv⟩ ⟨w, hw⟩ 1 :=
        hasPath_of_fin_adj_ends (fun t : Fin 2 => if t = 0 then ⟨v, hv⟩ else ⟨w, hw⟩)
          (by intro a b h; fin_cases a <;> fin_cases b
              · rfl
              · exact False.elim (G.ne_of_adj hvw (congrArg Subtype.val h))
              · exact False.elim (G.ne_of_adj hvw.symm (congrArg Subtype.val h))
              · rfl)
          rfl rfl (by intro t; fin_cases t; exact hvw)
      obtain ⟨q, hqinj, hq0, hq1, hqadj⟩ := exists_fin_of_hasPath hq
      let q' : Fin 2 → V := fun t => (q t).1
      have hq'0 : G.Adj (q' 0) (f y) := by have : q' 0 = v := congrArg Subtype.val hq0; rw [this]; exact hvy
      set d := (z.val + 11 - y.val) % 11
      have hz_eq : (⟨(y.val + d) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = z := by
        apply Fin.ext; dsimp [d]; have := y.isLt; have := z.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show y.val + (z.val + 11 - y.val) = z.val + 11 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hq'1 : G.Adj (q' (Fin.last 1)) (f ⟨(y.val + d) % 11, Nat.mod_lt _ (by omega)⟩) := by
        have : q' (Fin.last 1) = w := congrArg Subtype.val hq1; rw [this, hz_eq]; exact hwz
      constructor
      · intro h5
        have hc := cycle_of_ext_path_ccw (by omega) (by omega : 1 ≤ 1) (by omega) (by omega) f q'
          (fun a b hab => hqinj (Subtype.ext hab)) hqadj (fun t => (q t).2) y hq'0 hq'1
        have : 1 + 2 + (11 - d) = 9 := by omega
        rw [this] at hc; exact h9 hc
      · intro h6
        have hc := cycle_of_ext_path_cw (by omega) (by omega : 1 ≤ 1) (by omega) (by omega) f q'
          (fun a b hab => hqinj (Subtype.ext hab)) hqadj (fun t => (q t).2) y hq'0 hq'1
        have : 1 + 2 + d = 9 := by omega
        rw [this] at hc; exact h9 hc
    have hpred : (List.range 11).all (fun y => !maskBit11 (finsetToMask11 Sv) y ||
        decide ((z.val + 11 - y) % 11 ≠ 5 ∧ (z.val + 11 - y) % 11 ≠ 6)) = true := by
      rw [List.all_eq_true]; intro y hy
      have hy11 := List.mem_range.mp hy
      by_cases hby : maskBit11 (finsetToMask11 Sv) y = true
      · simp only [hby, Bool.not_true, Bool.false_or, decide_eq_true_eq]
        exact hno56 ⟨y, hy11⟩ ((maskBit11_finsetToMask11 Sv ⟨y, hy11⟩).mp hby)
      · simp [hby]
    rw [maskBit11_eq_testBit]; unfold allowOfDeg5
    have hfold_bit : ∀ (xs : List ℕ) (acc : ℕ), z.val ∈ xs →
        (List.foldl (fun a x => if (List.range 11).all (fun y => !maskBit11 (finsetToMask11 Sv) y ||
            decide ((x + 11 - y) % 11 ≠ 5 ∧ (x + 11 - y) % 11 ≠ 6)) then a ||| (1 <<< x) else a) acc xs).testBit z.val = true := by
      intro xs; induction xs with
      | nil => intro _ h; cases h
      | cons a tl ih =>
        intro acc hmem; simp only [List.foldl]
        rcases List.mem_cons.mp hmem with rfl | htl
        · rw [if_pos hpred]
          have hmono : ∀ (ys : List ℕ) (a0 : ℕ), a0.testBit z.val = true →
              (List.foldl (fun a x => if (List.range 11).all (fun y => !maskBit11 (finsetToMask11 Sv) y ||
                decide ((x + 11 - y) % 11 ≠ 5 ∧ (x + 11 - y) % 11 ≠ 6)) then a ||| (1 <<< x) else a) a0 ys).testBit z.val = true := by
            intro ys; induction ys with
            | nil => intro a0 h; exact h
            | cons b bs ihb =>
              intro a0 h; simp only [List.foldl]; apply ihb
              split_ifs; · rw [Nat.testBit_or, h]; rfl
              · exact h
          apply hmono; rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp
        · exact ih _ htl
    exact hfold_bit (List.range 11) 0 (List.mem_range.mpr z.isLt)
  have h1 := List.all_eq_true.mp hdec x.val (List.mem_range.mpr x.isLt)
  simp only [hbit_aw x hwx, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 y.val (List.mem_range.mpr y.isLt)
  simp only [hbit_aw y hwy, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
  rcases h2 with h | h | h
  · exact False.elim (hxy (Fin.ext h))
  · exact Or.inl h
  · exact Or.inr h
private lemma sum_deg_C11_le_two_mul {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (f : Copy (cycleGraph 11) G)
    (T : Finset V) (hT2 : 2 ≤ T.card) (hTdisj : ∀ u ∈ T, u ∉ Set.range f)
    (hdeg4 : ∀ u ∈ T, (Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card ≤ 4)
    (hpaths : ∀ u (hu : u ∈ T), ∀ v (hv : v ∈ T), u ≠ v →
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 2 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 4 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 6) :
    ∑ u ∈ T, (Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card ≤ 2 * T.card := by
  let d : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card
  by_cases hall2 : ∀ u ∈ T, d u ≤ 2
  · calc ∑ u ∈ T, d u ≤ ∑ _u ∈ T, 2 := Finset.sum_le_sum (fun u hu => hall2 u hu)
      _ = 2 * T.card := by simp [Nat.mul_comm]
  · push Not at hall2
    obtain ⟨u0, hu0, hdu0⟩ := hall2
    have hsp := Finset.add_sum_erase T d hu0
    have hrest : ∀ v ∈ T.erase u0, d v ≤ 4 - d u0 := by
      intro v hv
      have hvT := (Finset.mem_erase.mp hv).2
      have hne := (Finset.mem_erase.mp hv).1
      obtain ⟨p2, p4, p6⟩ := hpaths u0 hu0 v hvT hne.symm
      have hp := same_side_pair_deg_le_4 h9 f (hTdisj u0 hu0) (hTdisj v hvT) (hdeg4 u0 hu0) (hdeg4 v hvT) p2 p4 p6
      change d u0 + d v ≤ 4 at hp; omega
    have hsum_rest : ∑ v ∈ T.erase u0, d v ≤ (T.card - 1) * (4 - d u0) := by
      calc ∑ v ∈ T.erase u0, d v ≤ ∑ _v ∈ T.erase u0, (4 - d u0) := Finset.sum_le_sum hrest
        _ = (T.erase u0).card * (4 - d u0) := by simp
        _ = (T.card - 1) * (4 - d u0) := by rw [Finset.card_erase_of_mem hu0]
    have hdu0_le4 := hdeg4 u0 hu0
    change d u0 ≤ 4 at hdu0_le4
    have h34 : d u0 = 3 ∨ d u0 = 4 := by omega
    rcases h34 with h3 | h4
    · rw [h3] at hsum_rest; change ∑ u ∈ T, d u ≤ 2 * T.card; omega
    · rw [h4] at hsum_rest; change ∑ u ∈ T, d u ≤ 2 * T.card; omega
private lemma sum_deg_C11_plus_D5_le_two_mul_add_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (h9 : ¬ (cycleGraph 9 ⊑ G)) (f : Copy (cycleGraph 11) G)
    (D5 T : Finset V) (hT2 : 2 ≤ T.card)
    (hD5 : ∀ v ∈ D5, v ∉ Set.range f ∧ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5)
    (hTdisj : ∀ u ∈ T, u ∉ Set.range f)
    (hdeg4 : ∀ u ∈ T, (Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card ≤ 4)
    (hD5_le1 : ∀ u ∈ T, (D5.filter (G.Adj u)).card ≤ 1)
    (hD5_le2 : ∀ u ∈ T, (D5.filter (G.Adj u)).card = 1 → (Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card ≤ 2)
    (hpaths : ∀ u (hu : u ∈ T), ∀ v (hv : v ∈ T), u ≠ v →
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 2 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 4 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hTdisj u hu⟩ ⟨v, hTdisj v hv⟩ 6) :
    ∑ u ∈ T, ((Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card + (D5.filter (G.Adj u)).card) ≤
      2 * T.card + 1 := by
  let dO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin 11 => G.Adj u (f x))).card
  let dD : V → ℕ := fun u => (D5.filter (G.Adj u)).card
  by_cases hgt2 : ∃ u0 ∈ T, 3 ≤ dO u0
  · obtain ⟨u0, hu0, hdu0⟩ := hgt2
    have hdD0 : dD u0 = 0 := by
      have h1 := hD5_le1 u0 hu0; change dD u0 ≤ 1 at h1
      by_contra hne; have h2 := hD5_le2 u0 hu0 (show (D5.filter (G.Adj u0)).card = 1 from by change dD u0 = 1; omega); change dO u0 ≤ 2 at h2; omega
    have hsp := Finset.add_sum_erase T (fun u => dO u + dD u) hu0
    have hrest : ∀ v ∈ T.erase u0, dO v ≤ 4 - dO u0 := by
      intro v hv
      have hvT := (Finset.mem_erase.mp hv).2; have hne := (Finset.mem_erase.mp hv).1
      obtain ⟨p2, p4, p6⟩ := hpaths u0 hu0 v hvT hne.symm
      have hp := same_side_pair_deg_le_4 h9 f (hTdisj u0 hu0) (hTdisj v hvT) (hdeg4 u0 hu0) (hdeg4 v hvT) p2 p4 p6
      change dO u0 + dO v ≤ 4 at hp; omega
    have hdu0_le4 : dO u0 ≤ 4 := hdeg4 u0 hu0
    have hsum_rest : ∑ v ∈ T.erase u0, (dO v + dD v) ≤ (T.card - 1) * (5 - dO u0) := by
      calc ∑ v ∈ T.erase u0, (dO v + dD v)
          ≤ ∑ _v ∈ T.erase u0, (5 - dO u0) := Finset.sum_le_sum (fun v hv => by
            have := hrest v hv; have := hD5_le1 v (Finset.mem_erase.mp hv).2; change dD v ≤ 1 at this; omega)
        _ = (T.card - 1) * (5 - dO u0) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu0]
    have h34 : dO u0 = 3 ∨ dO u0 = 4 := by omega
    rcases h34 with h3 | h4
    · rw [h3] at hsum_rest; change ∑ u ∈ T, (dO u + dD u) ≤ 2 * T.card + 1; omega
    · rw [h4] at hsum_rest; change ∑ u ∈ T, (dO u + dD u) ≤ 2 * T.card + 1; omega
  · push Not at hgt2
    by_cases hbad : ∃ w1 ∈ T, dD w1 = 1 ∧ dO w1 = 2
    · obtain ⟨w1, hw1, hD1, hO1⟩ := hbad
      obtain ⟨v5, hv5⟩ := Finset.card_pos.mp (show 0 < (D5.filter (G.Adj w1)).card from by change 0 < dD w1; omega)
      have hv5D := (Finset.mem_filter.mp hv5).1
      have hv5adj := (Finset.mem_filter.mp hv5).2.symm
      obtain ⟨x1, hx1, x2, hx2, hxne⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ.filter (fun x : Fin 11 => G.Adj w1 (f x))).card from by change 1 < dO w1; omega)
      have hdist3 := deg5_nbr_two_at_dist3 h9 f (hD5 v5 hv5D).1 (hTdisj w1 hw1) hv5adj (hD5 v5 hv5D).2 hxne
        (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      obtain ⟨i0, hi0_1, hi0_2⟩ : ∃ i0 : Fin 11, G.Adj w1 (f i0) ∧ G.Adj w1 (f ⟨(i0.val + 3) % 11, Nat.mod_lt _ (by omega)⟩) := by
        rcases hdist3 with h | h
        · refine ⟨x1, (Finset.mem_filter.mp hx1).2, ?_⟩
          have heq : (⟨(x1.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = x2 := by
            apply Fin.ext; dsimp; have := x1.isLt; have := x2.isLt; omega
          rw [heq]; exact (Finset.mem_filter.mp hx2).2
        · refine ⟨x2, (Finset.mem_filter.mp hx2).2, ?_⟩
          have heq : (⟨(x2.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = x1 := by
            apply Fin.ext; dsimp; have := x1.isLt; have := x2.isLt; omega
          rw [heq]; exact (Finset.mem_filter.mp hx1).2
      have hrest : ∀ w2 ∈ T.erase w1, dO w2 ≤ 1 := by
        intro w2 hw2
        have hw2T := (Finset.mem_erase.mp hw2).2; have hne := (Finset.mem_erase.mp hw2).1
        obtain ⟨p2, p4, p6⟩ := hpaths w1 hw1 w2 hw2T hne.symm
        let z0 : Fin 11 := ⟨(i0.val + 7) % 11, Nat.mod_lt _ (by omega)⟩
        have hsub : Finset.univ.filter (fun z : Fin 11 => G.Adj w2 (f z)) ⊆ {z0} := by
          intro z hz
          have hw2z := (Finset.mem_filter.mp hz).2
          have hno : ∀ a : Fin 11, G.Adj w1 (f a) →
              let d := (z.val + 11 - a.val) % 11
              d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 7 ∨ d = 9 := by
            intro a ha
            set d := (z.val + 11 - a.val) % 11
            have hz_eq : (⟨(a.val + d) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = z := by
              apply Fin.ext; dsimp [d]; have := a.isLt; have := z.isLt
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show a.val + (z.val + 11 - a.val) = z.val + 11 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hbad : ∀ l : ℕ, 1 ≤ l → HasPath (G.induce (Set.range f)ᶜ) ⟨w1, hTdisj w1 hw1⟩ ⟨w2, hTdisj w2 hw2T⟩ l →
                (1 ≤ d ∧ d < 11) → (l + 2 + d = 9 ∨ l + 2 + (11 - d) = 9) → False := by
              intro l hl hp ⟨hd1, hd11⟩ hlen
              obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath hp
              let q' : Fin (l + 1) → V := fun t => (q t).1
              have hq'0 : G.Adj (q' 0) (f a) := by have : q' 0 = w1 := congrArg Subtype.val hq0; rw [this]; exact ha
              have hq'l : G.Adj (q' (Fin.last l)) (f ⟨(a.val + d) % 11, Nat.mod_lt _ (by omega)⟩) := by
                have : q' (Fin.last l) = w2 := congrArg Subtype.val hql; rw [this, hz_eq]; exact hw2z
              rcases hlen with h | h
              · have hc := cycle_of_ext_path_cw (by omega) hl hd1 hd11 f q' (fun a1 a2 hab => hqinj (Subtype.ext hab))
                  hqadj (fun t => (q t).2) a hq'0 hq'l
                rw [h] at hc; exact h9 hc
              · have hc := cycle_of_ext_path_ccw (by omega) hl hd1 hd11 f q' (fun a1 a2 hab => hqinj (Subtype.ext hab))
                  hqadj (fun t => (q t).2) a hq'0 hq'l
                rw [h] at hc; exact h9 hc
            by_contra hnot
            have hc : d = 1 ∨ d = 10 ∨ d = 3 ∨ d = 8 ∨ d = 5 ∨ d = 6 := by have := Nat.mod_lt (z.val + 11 - a.val) (by omega : 0 < 11); omega
            rcases hc with h | h | h | h | h | h
            · exact hbad 6 (by omega) p6 (by omega) (Or.inl (by omega))
            · exact hbad 6 (by omega) p6 (by omega) (Or.inr (by omega))
            · exact hbad 4 (by omega) p4 (by omega) (Or.inl (by omega))
            · exact hbad 4 (by omega) p4 (by omega) (Or.inr (by omega))
            · exact hbad 2 (by omega) p2 (by omega) (Or.inl (by omega))
            · exact hbad 2 (by omega) p2 (by omega) (Or.inr (by omega))
          have h1 := hno i0 hi0_1
          have h2 := hno ⟨(i0.val + 3) % 11, Nat.mod_lt _ (by omega)⟩ hi0_2
          dsimp only at h1 h2
          simp only [Finset.mem_singleton]
          apply Fin.ext; dsimp [z0]; have := i0.isLt; have := z.isLt; omega
        have := Finset.card_le_card hsub; rwa [Finset.card_singleton] at this
      have hsp := Finset.add_sum_erase T (fun u => dO u + dD u) hw1
      have hsum_rest : ∑ w2 ∈ T.erase w1, (dO w2 + dD w2) ≤ 2 * (T.card - 1) := by
        calc ∑ w2 ∈ T.erase w1, (dO w2 + dD w2)
            ≤ ∑ _w2 ∈ T.erase w1, 2 := Finset.sum_le_sum (fun w2 hw2 => by
              have := hrest w2 hw2; have := hD5_le1 w2 (Finset.mem_erase.mp hw2).2; change dD w2 ≤ 1 at this; omega)
          _ = 2 * (T.card - 1) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw1, Nat.mul_comm]
      change ∑ u ∈ T, (dO u + dD u) ≤ 2 * T.card + 1; omega
    · push Not at hbad
      calc ∑ u ∈ T, (dO u + dD u)
          ≤ ∑ _u ∈ T, 2 := Finset.sum_le_sum (fun u hu => by
            have h1 := hgt2 u hu; have h2 := hD5_le1 u hu; change dD u ≤ 1 at h2
            by_cases hd : dD u = 1
            · have := hbad u hu hd; omega
            · omega)
        _ = 2 * T.card := by simp [Nat.mul_comm]
        _ ≤ 2 * T.card + 1 := by omega
private def oppCompat357 (mA mB : ℕ) : Bool :=
  (List.range 11).all (fun x =>
    !maskBit11 mA x ||
    (List.range 11).all (fun y =>
      !maskBit11 mB y ||
      let d := (x + 11 - y) % 11
      decide (d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 10)))
private def hasValidPair (m : ℕ) : Bool :=
  (List.range 11).any (fun i =>
    maskBit11 m i &&
    (List.range 11).any (fun j =>
      maskBit11 m j && decide (i ≠ j ∧ (j + 11 - i) % 11 ≠ 4 ∧ (i + 11 - j) % 11 ≠ 4)))
private def rotMask11 (m r : ℕ) : ℕ :=
  (List.range 11).foldl (fun acc i => if maskBit11 m ((i + r) % 11) then acc ||| (1 <<< i) else acc) 0
private def oppAllow357 : List ℕ := [1, 3, 5, 6, 8, 10]
private def oppAllowFor357 (x : ℕ) : List ℕ :=
  [(x + 1) % 11, (x + 3) % 11, (x + 5) % 11, (x + 6) % 11, (x + 8) % 11, (x + 10) % 11]
private lemma opp_compat_classify_dec :
    (List.range 6).all (fun idx =>
      let x0 := oppAllow357.getD idx 0
      (List.range 64).all (fun bA =>
        let mA := bitsNToMask 6 oppAllow357 bA
        !hasValidPair mA ||
        (List.range 64).all (fun bB =>
          let mB := bitsNToMask 6 (oppAllowFor357 x0) bB
          !hasValidPair mB || !oppCompat357 mA mB ||
          (List.range 11).any (fun r =>
            let rA := rotMask11 mA r
            let rB := rotMask11 mB r
            (((rA &&& 5) == 5) && ((rA &&& (2047 ^^^ 21)) == 0) && ((rB &&& (2047 ^^^ 1322)) == 0) && hasValidPair rB) ||
            (((rB &&& 5) == 5) && ((rB &&& (2047 ^^^ 21)) == 0) && ((rA &&& (2047 ^^^ 1322)) == 0) && hasValidPair rA))))) = true := by decide
private lemma rotMask11_testBit (m r k : ℕ) (hk : k < 11) :
    (rotMask11 m r).testBit k = maskBit11 m ((k + r) % 11) := by
  unfold rotMask11
  have hfold : ∀ (xs : List ℕ) (acc : ℕ), (∀ x ∈ xs, x < 11) → xs.Nodup →
      (List.foldl (fun a i => if maskBit11 m ((i + r) % 11) then a ||| (1 <<< i) else a) acc xs).testBit k =
      (acc.testBit k || (decide (k ∈ xs) && maskBit11 m ((k + r) % 11))) := by
    intro xs; induction xs with
    | nil => intro acc _ _; simp
    | cons a tl ih =>
      intro acc hlt hnd
      rcases List.nodup_cons.mp hnd with ⟨hant, hnd'⟩
      simp only [List.foldl]
      rw [ih _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hnd']
      by_cases hka : k = a
      · subst hka
        have hnot : decide (k ∈ tl) = false := decide_eq_false hant
        simp only [hnot, Bool.false_and, Bool.or_false, List.mem_cons_self, decide_true, Bool.true_and]
        split_ifs with hb
        · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, hb]; simp
        · simp [hb]
      · have hmem : decide (k ∈ a :: tl) = decide (k ∈ tl) := by simp [hka]
        rw [hmem]
        split_ifs with hb
        · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          simp [Ne.symm hka]
        · rfl
  rw [hfold (List.range 11) 0 (fun x hx => List.mem_range.mp hx) List.nodup_range]
  simp [List.mem_range, hk]
private lemma rotMask11_finsetToMask11 (S : Finset (Fin 11)) (r : Fin 11) :
    rotMask11 (finsetToMask11 S) r.val =
      finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S)) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 11
  · rw [rotMask11_testBit _ _ _ hk, finsetToMask11_testBit _ ⟨k, hk⟩,
      maskBit11_eq_testBit, finsetToMask11_testBit S ⟨(k + r.val) % 11, Nat.mod_lt _ (by omega)⟩]
    simp
  · have hlt2 : finsetToMask11 (Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ S)) < 2 ^ 11 :=
      finsetToMask11_lt _
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) (by omega)))]
    unfold rotMask11
    have hfold : ∀ (xs : List ℕ) (acc : ℕ), (∀ x ∈ xs, x < 11) → acc.testBit k = false →
        (List.foldl (fun a i => if maskBit11 (finsetToMask11 S) ((i + r.val) % 11) then a ||| (1 <<< i) else a) acc xs).testBit k = false := by
      intro xs; induction xs with
      | nil => intro acc _ h; exact h
      | cons a tl ih =>
        intro acc hlt ha; simp only [List.foldl]
        apply ih _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        split_ifs
        · rw [Nat.testBit_or, ha, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          have : a < 11 := hlt a List.mem_cons_self; simp [show a ≠ k by omega]
        · exact ha
    exact hfold (List.range 11) 0 (fun x hx => List.mem_range.mp hx) (Nat.zero_testBit k)
private lemma card_le_9_of_ind4 {G : SimpleGraph (Fin 33)}
    (hAlpha : ∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13)
    (f : Copy (cycleGraph 11) G)
    (S : Finset (Fin 33)) (hSind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) (hSdisj : ∀ u ∈ S, u ∉ Set.range f)
    (a b c d : Fin 11) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnoS : ∀ u ∈ S, ¬ G.Adj u (f a) ∧ ¬ G.Adj u (f b) ∧ ¬ G.Adj u (f c) ∧ ¬ G.Adj u (f d))
    (hnoE : ¬ G.Adj (f a) (f b) ∧ ¬ G.Adj (f a) (f c) ∧ ¬ G.Adj (f a) (f d) ∧
            ¬ G.Adj (f b) (f c) ∧ ¬ G.Adj (f b) (f d) ∧ ¬ G.Adj (f c) (f d)) :
    S.card ≤ 9 := by
  let Q : Finset (Fin 33) := {f a, f b, f c, f d}
  have hQcard : Q.card = 4 := by
    have hne : f a ≠ f b ∧ f a ≠ f c ∧ f a ≠ f d ∧ f b ≠ f c ∧ f b ≠ f d ∧ f c ≠ f d :=
      ⟨fun h => hab (f.injective h), fun h => hac (f.injective h), fun h => had (f.injective h),
       fun h => hbc (f.injective h), fun h => hbd (f.injective h), fun h => hcd (f.injective h)⟩
    simp [Q, hne]
  have hdisj : Disjoint S Q := by
    rw [Finset.disjoint_left]; intro u hu hQ
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl <;> exact hSdisj _ hu ⟨_, rfl⟩
  have hind : ∀ u ∈ S ∪ Q, ∀ v ∈ S ∪ Q, ¬ G.Adj u v := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huS | huQ <;> rcases Finset.mem_union.mp hv with hvS | hvQ
    · exact hSind u huS v hvS hadj
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ
      rcases hvQ with rfl | rfl | rfl | rfl
      · exact (hnoS u huS).1 hadj
      · exact (hnoS u huS).2.1 hadj
      · exact (hnoS u huS).2.2.1 hadj
      · exact (hnoS u huS).2.2.2 hadj
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
      rcases huQ with rfl | rfl | rfl | rfl
      · exact (hnoS v hvS).1 hadj.symm
      · exact (hnoS v hvS).2.1 hadj.symm
      · exact (hnoS v hvS).2.2.1 hadj.symm
      · exact (hnoS v hvS).2.2.2 hadj.symm
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ hvQ
      rcases huQ with rfl | rfl | rfl | rfl <;> rcases hvQ with rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hnoE.1 hadj
      · exact hnoE.2.1 hadj
      · exact hnoE.2.2.1 hadj
      · exact hnoE.1 hadj.symm
      · exact G.loopless.irrefl _ hadj
      · exact hnoE.2.2.2.1 hadj
      · exact hnoE.2.2.2.2.1 hadj
      · exact hnoE.2.1 hadj.symm
      · exact hnoE.2.2.2.1 hadj.symm
      · exact G.loopless.irrefl _ hadj
      · exact hnoE.2.2.2.2.2 hadj
      · exact hnoE.2.2.1 hadj.symm
      · exact hnoE.2.2.2.2.1 hadj.symm
      · exact hnoE.2.2.2.2.2 hadj.symm
      · exact G.loopless.irrefl _ hadj
  have h13 := hAlpha (S ∪ Q) hind
  rw [Finset.card_union_of_disjoint hdisj, hQcard] at h13
  omega
private lemma canon_024_135810_forces_le_9 {G : SimpleGraph (Fin 33)}
    (h9 : ¬ (cycleGraph 9 ⊑ G))
    (hAlpha : ∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13)
    (f : Copy (cycleGraph 11) G)
    (X Y : Finset (Fin 33))
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)
    (hXdisj : ∀ u ∈ X, u ∉ Set.range f) (hYdisj : ∀ v ∈ Y, v ∉ Set.range f)
    (hXYopp : ∀ u (hu : u ∈ X), ∀ v (hv : v ∈ Y),
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hXdisj u hu⟩ ⟨v, hYdisj v hv⟩ 3 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hXdisj u hu⟩ ⟨v, hYdisj v hv⟩ 5)
    (hUA_sub : ∀ u ∈ X, ∀ i : Fin 11, G.Adj u (f i) → i = 0 ∨ i = 2 ∨ i = 4)
    (hUB_sub : ∀ v ∈ Y, ∀ j : Fin 11, G.Adj v (f j) → j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 8 ∨ j = 10)
    (hUA_0 : ∃ u ∈ X, G.Adj u (f 0)) (hUA_2 : ∃ u ∈ X, G.Adj u (f 2))
    (hUB_pair : ∃ j1 j2 : Fin 11, j1 ≠ j2 ∧ (j2.val + 11 - j1.val) % 11 ≠ 4 ∧ (j1.val + 11 - j2.val) % 11 ≠ 4 ∧
      (∃ v ∈ Y, G.Adj v (f j1)) ∧ (∃ v ∈ Y, G.Adj v (f j2))) :
    X.card ≤ 9 ∧ Y.card ≤ 9 := by
  have hnoD3 : ∀ i : Fin 11, ¬ G.Adj (f i) (f ⟨(i.val + 3) % 11, Nat.mod_lt _ (by omega)⟩) := fun i hadj =>
    h9 (cycle_of_chord_ccw (by omega) f i (by omega) (by omega) hadj)
  have hKill : ∀ (x y : Fin 11) (ux : Fin 33) (huxX : ux ∈ X) (vy : Fin 33) (hvyY : vy ∈ Y),
      G.Adj ux (f x) → G.Adj vy (f y) →
      ∀ (p l : ℕ), l + p = 7 → (l = 3 ∨ l = 5) → 1 ≤ p →
      ∀ (L : List (Fin 11)) (hLlen : L.length = p + 1), L.Nodup →
        L.get ⟨0, by omega⟩ = x → L.get ⟨p, by omega⟩ = y →
        (∀ t : Fin p, G.Adj (f (L.get ⟨t.val, by omega⟩)) (f (L.get ⟨t.val + 1, by omega⟩))) →
        False := by
    intro x y ux huxX vy hvyY hux hvy p l hlp hl hp L hLlen hLnd hL0 hLp hLadj
    have hpath : HasPath (G.induce (Set.range f)ᶜ) ⟨ux, hXdisj ux huxX⟩ ⟨vy, hYdisj vy hvyY⟩ l := by
      obtain ⟨p3, p5⟩ := hXYopp ux huxX vy hvyY
      rcases hl with rfl | rfl; exact p3; exact p5
    obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath hpath
    have h0' : G.Adj (q 0).1 (f (L.get ⟨0, by omega⟩)) := by rw [hL0, congrArg Subtype.val hq0]; exact hux
    have h1' : G.Adj (q (Fin.last l)).1 (f (L.get ⟨p, by omega⟩)) := by rw [hLp, congrArg Subtype.val hql]; exact hvy
    exact h9 (cycle9_of_O1_path_and_ext hlp (by omega) hp f L hLlen hLnd hLadj
      (fun t => (q t).1) (fun a b hab => hqinj (Subtype.ext hab)) hqadj (fun t => (q t).2) h0' h1')
  have hStep : ∀ (a b u w : Fin 11), G.Adj (f u) (f w) →
      ((a.val + 1) % 11 = b.val ∨ (b.val + 1) % 11 = a.val ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)) →
      G.Adj (f a) (f b) := by
    intro a b u w huw h
    rcases h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact adj_cycle11_step f a b (Or.inl h)
    · exact adj_cycle11_step f a b (Or.inr h)
    · exact huw
    · exact huw.symm
  obtain ⟨u0, hu0X, hu0⟩ := hUA_0
  obtain ⟨u2, hu2X, hu2⟩ := hUA_2
  have hnoX : ∀ u ∈ X, ∀ a : Fin 11, a ≠ 0 → a ≠ 2 → a ≠ 4 → ¬ G.Adj u (f a) := fun u hu a h0 h2 h4 hadj => by
    rcases hUA_sub u hu a hadj with rfl | rfl | rfl; exact h0 rfl; exact h2 rfl; exact h4 rfl
  have hnoY : ∀ v ∈ Y, ∀ a : Fin 11, a ≠ 1 → a ≠ 3 → a ≠ 5 → a ≠ 8 → a ≠ 10 → ¬ G.Adj v (f a) :=
    fun v hv a h1 h3 h5 h8 h10 hadj => by
      rcases hUB_sub v hv a hadj with rfl | rfl | rfl | rfl | rfl
      · exact h1 rfl
      · exact h3 rfl
      · exact h5 rfl
      · exact h8 rfl
      · exact h10 rfl
  have hY_of_5 : (∃ v ∈ Y, G.Adj v (f 5)) → Y.card ≤ 9 := by
    rintro ⟨v5, hv5Y, hv5⟩
    exact card_le_9_of_ind4 hAlpha f Y hYind hYdisj 0 2 4 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun v hv => ⟨hnoY v hv 0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hnoY v hv 2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hnoY v hv 4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hnoY v hv 6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
      ⟨fun h => hKill 0 5 u0 hu0X v5 hv5Y hu0 hv5 4 3 rfl (Or.inl rfl) (by omega) [0, 2, 3, 4, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 2 h (by decide)),
       fun h => hKill 0 5 u0 hu0X v5 hv5Y hu0 hv5 2 5 rfl (Or.inr rfl) (by omega) [0, 4, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 4 h (by decide)),
       fun h => hKill 0 5 u0 hu0X v5 hv5Y hu0 hv5 2 5 rfl (Or.inr rfl) (by omega) [0, 6, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 6 h (by decide)),
       fun h => hKill 0 5 u0 hu0X v5 hv5Y hu0 hv5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 4, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 4 h (by decide)),
       fun h => hKill 0 5 u0 hu0X v5 hv5Y hu0 hv5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 6, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 6 h (by decide)),
       fun h => hKill 2 5 u2 hu2X v5 hv5Y hu2 hv5 4 3 rfl (Or.inl rfl) (by omega) [2, 3, 4, 6, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 4 6 h (by decide))⟩
  have hY_of_8 : (∃ v ∈ Y, G.Adj v (f 8)) → Y.card ≤ 9 := by
    rintro ⟨v8, hv8Y, hv8⟩
    exact card_le_9_of_ind4 hAlpha f Y hYind hYdisj 0 2 7 9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun v hv => ⟨hnoY v hv 0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hnoY v hv 2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hnoY v hv 7 (by decide) (by decide) (by decide) (by decide) (by decide),
        hnoY v hv 9 (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
      ⟨fun h => hKill 2 8 u2 hu2X v8 hv8Y hu2 hv8 4 3 rfl (Or.inl rfl) (by omega) [2, 0, 10, 9, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 2 h (by decide)),
       fun h => hKill 0 8 u0 hu0X v8 hv8Y hu0 hv8 2 5 rfl (Or.inr rfl) (by omega) [0, 7, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 7 h (by decide)),
       fun h => hKill 0 8 u0 hu0X v8 hv8Y hu0 hv8 2 5 rfl (Or.inr rfl) (by omega) [0, 9, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 9 h (by decide)),
       fun h => hKill 0 8 u0 hu0X v8 hv8Y hu0 hv8 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 7, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 7 h (by decide)),
       fun h => hKill 0 8 u0 hu0X v8 hv8Y hu0 hv8 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 9, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 9 h (by decide)),
       fun h => hKill 0 8 u0 hu0X v8 hv8Y hu0 hv8 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 9, 7, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 7 9 h (by decide))⟩
  obtain ⟨j1, j2, hjne, hd1, hd2, ⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩ := hUB_pair
  have hj1m := hUB_sub v1 hv1Y j1 hv1
  have hj2m := hUB_sub v2 hv2Y j2 hv2
  have h8cases :
      ((∃ v ∈ Y, G.Adj v (f 1)) ∧ (∃ v ∈ Y, G.Adj v (f 3))) ∨
      ((∃ v ∈ Y, G.Adj v (f 3)) ∧ (∃ v ∈ Y, G.Adj v (f 5))) ∨
      ((∃ v ∈ Y, G.Adj v (f 8)) ∧ (∃ v ∈ Y, G.Adj v (f 10))) ∨
      ((∃ v ∈ Y, G.Adj v (f 3)) ∧ (∃ v ∈ Y, G.Adj v (f 8))) ∨
      ((∃ v ∈ Y, G.Adj v (f 5)) ∧ (∃ v ∈ Y, G.Adj v (f 8))) ∨
      ((∃ v ∈ Y, G.Adj v (f 5)) ∧ (∃ v ∈ Y, G.Adj v (f 10))) ∨
      ((∃ v ∈ Y, G.Adj v (f 1)) ∧ (∃ v ∈ Y, G.Adj v (f 5))) ∨
      ((∃ v ∈ Y, G.Adj v (f 1)) ∧ (∃ v ∈ Y, G.Adj v (f 10))) := by
    rcases hj1m with rfl | rfl | rfl | rfl | rfl <;> rcases hj2m with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact False.elim (hjne rfl)
      | exact False.elim (hd1 rfl)
      | exact False.elim (hd2 rfl)
      | exact Or.inl ⟨⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩
      | exact Or.inl ⟨⟨v2, hv2Y, hv2⟩, ⟨v1, hv1Y, hv1⟩⟩
      | exact Or.inr (Or.inl ⟨⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩)
      | exact Or.inr (Or.inl ⟨⟨v2, hv2Y, hv2⟩, ⟨v1, hv1Y, hv1⟩⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨⟨v2, hv2Y, hv2⟩, ⟨v1, hv1Y, hv1⟩⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v2, hv2Y, hv2⟩, ⟨v1, hv1Y, hv1⟩⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v2, hv2Y, hv2⟩, ⟨v1, hv1Y, hv1⟩⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v2, hv2Y, hv2⟩, ⟨v1, hv1Y, hv1⟩⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨v2, hv2Y, hv2⟩, ⟨v1, hv1Y, hv1⟩⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨v1, hv1Y, hv1⟩, ⟨v2, hv2Y, hv2⟩⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨v2, hv2Y, hv2⟩, ⟨v1, hv1Y, hv1⟩⟩))))))
  rcases h8cases with ⟨⟨w1, hw1Y, hw1⟩, ⟨w3, hw3Y, hw3⟩⟩ | ⟨⟨w3, hw3Y, hw3⟩, ⟨w5, hw5Y, hw5⟩⟩ |
    ⟨⟨w8, hw8Y, hw8⟩, ⟨w10, hw10Y, hw10⟩⟩ | ⟨⟨w3, hw3Y, hw3⟩, ⟨w8, hw8Y, hw8⟩⟩ |
    ⟨⟨w5, hw5Y, hw5⟩, ⟨w8, hw8Y, hw8⟩⟩ | ⟨⟨w5, hw5Y, hw5⟩, ⟨w10, hw10Y, hw10⟩⟩ |
    ⟨⟨w1, hw1Y, hw1⟩, ⟨w5, hw5Y, hw5⟩⟩ | ⟨⟨w1, hw1Y, hw1⟩, ⟨w10, hw10Y, hw10⟩⟩
  ·
    constructor
    · have n13 : ¬ G.Adj (f 1) (f 3) := fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 2 5 rfl (Or.inr rfl) (by omega) [0, 1, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 3 h (by decide))
      have n15 : ¬ G.Adj (f 1) (f 5) := fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 5, 4, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 5 h (by decide))
      have n18 : ¬ G.Adj (f 1) (f 8) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 9, 8, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 8 h (by decide))
      have n110 : ¬ G.Adj (f 1) (f 10) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 2 5 rfl (Or.inr rfl) (by omega) [0, 10, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 10 h (by decide))
      have n38 : ¬ G.Adj (f 3) (f 8) := fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 9, 8, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 8 h (by decide))
      have n310 : ¬ G.Adj (f 3) (f 10) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 3, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 10 h (by decide))
      have n58 : ¬ G.Adj (f 5) (f 8) := hnoD3 5
      by_cases h35 : G.Adj (f 3) (f 5)
      · by_cases h810 : G.Adj (f 8) (f 10)
        · exfalso; exact h9 (cycle9_of_O1_list f [0, 10, 8, 7, 6, 5, 3, 2, 1] rfl (by decide) (fun t => by
            fin_cases t; exact adj_cycle11_step f 0 10 (by decide); exact h810.symm; exact adj_cycle11_step f 8 7 (by decide)
            exact adj_cycle11_step f 7 6 (by decide); exact adj_cycle11_step f 6 5 (by decide); exact h35.symm
            exact adj_cycle11_step f 3 2 (by decide); exact adj_cycle11_step f 2 1 (by decide); exact adj_cycle11_step f 1 0 (by decide)))
        · exact card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
              hnoX u hu 8 (by decide) (by decide) (by decide), hnoX u hu 10 (by decide) (by decide) (by decide)⟩)
            ⟨n13, n18, n110, n38, n310, h810⟩
      · exact card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
            hnoX u hu 5 (by decide) (by decide) (by decide), hnoX u hu 8 (by decide) (by decide) (by decide)⟩)
          ⟨n13, n15, n18, h35, n38, n58⟩
    · have n02 : ¬ G.Adj (f 0) (f 2) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 2 5 rfl (Or.inr rfl) (by omega) [0, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 2 h (by decide))
      have n04 : ¬ G.Adj (f 0) (f 4) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 4, 3, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 4 h (by decide))
      have n06 : ¬ G.Adj (f 0) (f 6) := fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 6, 5, 4, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 6 h (by decide))
      have n24 : ¬ G.Adj (f 2) (f 4) := fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 4, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 4 h (by decide))
      have n26 : ¬ G.Adj (f 2) (f 6) := fun h => hKill 2 3 u2 hu2X w3 hw3Y hu2 hw3 4 3 rfl (Or.inl rfl) (by omega) [2, 6, 5, 4, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 6 h (by decide))
      have n29 : ¬ G.Adj (f 2) (f 9) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 9, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 9 h (by decide))
      have n49 : ¬ G.Adj (f 4) (f 9) := fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 9, 4, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 4 9 h (by decide))
      by_cases h46 : G.Adj (f 4) (f 6)
      · by_cases h09 : G.Adj (f 0) (f 9)
        · exfalso; exact h9 (cycle9_of_O1_list f [0, 9, 8, 7, 6, 4, 3, 2, 1] rfl (by decide) (fun t => by
            fin_cases t; exact h09; exact adj_cycle11_step f 9 8 (by decide); exact adj_cycle11_step f 8 7 (by decide)
            exact adj_cycle11_step f 7 6 (by decide); exact h46.symm; exact adj_cycle11_step f 4 3 (by decide)
            exact adj_cycle11_step f 3 2 (by decide); exact adj_cycle11_step f 2 1 (by decide); exact adj_cycle11_step f 1 0 (by decide)))
        · exact card_le_9_of_ind4 hAlpha f Y hYind hYdisj 0 2 4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun v hv => ⟨hnoY v hv 0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hnoY v hv 2 (by decide) (by decide) (by decide) (by decide) (by decide),
              hnoY v hv 4 (by decide) (by decide) (by decide) (by decide) (by decide),
              hnoY v hv 9 (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
            ⟨n02, n04, h09, n24, n29, n49⟩
      · exact card_le_9_of_ind4 hAlpha f Y hYind hYdisj 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun v hv => ⟨hnoY v hv 0 (by decide) (by decide) (by decide) (by decide) (by decide),
            hnoY v hv 2 (by decide) (by decide) (by decide) (by decide) (by decide),
            hnoY v hv 4 (by decide) (by decide) (by decide) (by decide) (by decide),
            hnoY v hv 6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
          ⟨n02, n04, n06, n24, n26, h46⟩
  ·
    refine ⟨card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
        hnoX u hu 5 (by decide) (by decide) (by decide), hnoX u hu 10 (by decide) (by decide) (by decide)⟩)
      ⟨fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 2 5 rfl (Or.inr rfl) (by omega) [0, 1, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 3 h (by decide)),
       fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 5, 4, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 5 h (by decide)),
       fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 1, 2, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 10 h (by decide)),
       fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 3, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 5 h (by decide)),
       fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 2 5 rfl (Or.inr rfl) (by omega) [0, 10, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 10 h (by decide)),
       fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 5, 4, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 5 10 h (by decide))⟩,
      hY_of_5 ⟨w5, hw5Y, hw5⟩⟩
  ·
    refine ⟨card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
        hnoX u hu 6 (by decide) (by decide) (by decide), hnoX u hu 10 (by decide) (by decide) (by decide)⟩)
      ⟨fun h => hKill 2 10 u2 hu2X w10 hw10Y hu2 hw10 4 3 rfl (Or.inl rfl) (by omega) [2, 3, 1, 0, 10] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 3 h (by decide)),
       fun h => hKill 0 8 u0 hu0X w8 hw8Y hu0 hw8 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 6, 7, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 6 h (by decide)),
       fun h => hKill 0 8 u0 hu0X w8 hw8Y hu0 hw8 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 10, 9, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 10 h (by decide)),
       hnoD3 3,
       fun h => hKill 0 10 u0 hu0X w10 hw10Y hu0 hw10 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 3, 10] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 10 h (by decide)),
       fun h => hKill 0 8 u0 hu0X w8 hw8Y hu0 hw8 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 6, 7, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 6 10 h (by decide))⟩,
      hY_of_8 ⟨w8, hw8Y, hw8⟩⟩
  ·
    refine ⟨card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
        hnoX u hu 6 (by decide) (by decide) (by decide), hnoX u hu 10 (by decide) (by decide) (by decide)⟩)
      ⟨fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 2 5 rfl (Or.inr rfl) (by omega) [0, 1, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 3 h (by decide)),
       fun h => hKill 0 8 u0 hu0X w8 hw8Y hu0 hw8 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 6, 7, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 6 h (by decide)),
       fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 1, 2, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 10 h (by decide)),
       hnoD3 3,
       fun h => hKill 0 3 u0 hu0X w3 hw3Y hu0 hw3 2 5 rfl (Or.inr rfl) (by omega) [0, 10, 3] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 10 h (by decide)),
       fun h => hKill 0 8 u0 hu0X w8 hw8Y hu0 hw8 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 6, 7, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 6 10 h (by decide))⟩,
      hY_of_8 ⟨w8, hw8Y, hw8⟩⟩
  ·
    refine ⟨card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
        hnoX u hu 5 (by decide) (by decide) (by decide), hnoX u hu 8 (by decide) (by decide) (by decide)⟩)
      ⟨fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 3, 4, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 3 h (by decide)),
       fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 2 5 rfl (Or.inr rfl) (by omega) [0, 1, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 5 h (by decide)),
       fun h => hKill 0 8 u0 hu0X w8 hw8Y hu0 hw8 2 5 rfl (Or.inr rfl) (by omega) [0, 1, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 8 h (by decide)),
       fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 3, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 5 h (by decide)),
       fun h => hKill 0 8 u0 hu0X w8 hw8Y hu0 hw8 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 3, 8] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 8 h (by decide)),
       hnoD3 5⟩,
      hY_of_5 ⟨w5, hw5Y, hw5⟩⟩
  ·
    refine ⟨card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
        hnoX u hu 5 (by decide) (by decide) (by decide), hnoX u hu 8 (by decide) (by decide) (by decide)⟩)
      ⟨fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 3, 4, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 3 h (by decide)),
       fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 2 5 rfl (Or.inr rfl) (by omega) [0, 1, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 5 h (by decide)),
       fun h => hKill 0 10 u0 hu0X w10 hw10Y hu0 hw10 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 8, 9, 10] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 8 h (by decide)),
       fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 3, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 5 h (by decide)),
       fun h => hKill 2 10 u2 hu2X w10 hw10Y hu2 hw10 4 3 rfl (Or.inl rfl) (by omega) [2, 3, 8, 9, 10] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 8 h (by decide)),
       hnoD3 5⟩,
      hY_of_5 ⟨w5, hw5Y, hw5⟩⟩
  ·
    refine ⟨card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 5 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
        hnoX u hu 5 (by decide) (by decide) (by decide), hnoX u hu 10 (by decide) (by decide) (by decide)⟩)
      ⟨fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 3, 4, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 3 h (by decide)),
       fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 2 5 rfl (Or.inr rfl) (by omega) [0, 1, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 5 h (by decide)),
       fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 2 5 rfl (Or.inr rfl) (by omega) [0, 10, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 10 h (by decide)),
       fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 4 3 rfl (Or.inl rfl) (by omega) [0, 1, 2, 3, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 5 h (by decide)),
       fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 3, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 10 h (by decide)),
       fun h => hKill 0 5 u0 hu0X w5 hw5Y hu0 hw5 2 5 rfl (Or.inr rfl) (by omega) [0, 10, 5] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 5 10 h (by decide))⟩,
      hY_of_5 ⟨w5, hw5Y, hw5⟩⟩
  ·
    constructor
    · have n13 : ¬ G.Adj (f 1) (f 3) := fun h => hKill 2 1 u2 hu2X w1 hw1Y hu2 hw1 2 5 rfl (Or.inr rfl) (by omega) [2, 3, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 3 h (by decide))
      have n15 : ¬ G.Adj (f 1) (f 5) := fun h => hKill 2 1 u2 hu2X w1 hw1Y hu2 hw1 4 3 rfl (Or.inl rfl) (by omega) [2, 3, 4, 5, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 5 h (by decide))
      have n18 : ¬ G.Adj (f 1) (f 8) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 9, 8, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 8 h (by decide))
      have n110 : ¬ G.Adj (f 1) (f 10) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 2 5 rfl (Or.inr rfl) (by omega) [0, 10, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 1 10 h (by decide))
      have n38 : ¬ G.Adj (f 3) (f 8) := fun h => hKill 2 10 u2 hu2X w10 hw10Y hu2 hw10 4 3 rfl (Or.inl rfl) (by omega) [2, 3, 8, 9, 10] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 8 h (by decide))
      have n310 : ¬ G.Adj (f 3) (f 10) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 3, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 3 10 h (by decide))
      have n58 : ¬ G.Adj (f 5) (f 8) := hnoD3 5
      by_cases h35 : G.Adj (f 3) (f 5)
      · by_cases h810 : G.Adj (f 8) (f 10)
        · exfalso; exact h9 (cycle9_of_O1_list f [0, 10, 8, 7, 6, 5, 3, 2, 1] rfl (by decide) (fun t => by
            fin_cases t; exact adj_cycle11_step f 0 10 (by decide); exact h810.symm; exact adj_cycle11_step f 8 7 (by decide)
            exact adj_cycle11_step f 7 6 (by decide); exact adj_cycle11_step f 6 5 (by decide); exact h35.symm
            exact adj_cycle11_step f 3 2 (by decide); exact adj_cycle11_step f 2 1 (by decide); exact adj_cycle11_step f 1 0 (by decide)))
        · exact card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
              hnoX u hu 8 (by decide) (by decide) (by decide), hnoX u hu 10 (by decide) (by decide) (by decide)⟩)
            ⟨n13, n18, n110, n38, n310, h810⟩
      · exact card_le_9_of_ind4 hAlpha f X hXind hXdisj 1 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun u hu => ⟨hnoX u hu 1 (by decide) (by decide) (by decide), hnoX u hu 3 (by decide) (by decide) (by decide),
            hnoX u hu 5 (by decide) (by decide) (by decide), hnoX u hu 8 (by decide) (by decide) (by decide)⟩)
          ⟨n13, n15, n18, h35, n38, n58⟩
    · have n02 : ¬ G.Adj (f 0) (f 2) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 2 5 rfl (Or.inr rfl) (by omega) [0, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 2 h (by decide))
      have n04 : ¬ G.Adj (f 0) (f 4) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 4, 3, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 4 h (by decide))
      have n07 : ¬ G.Adj (f 0) (f 7) := fun h => hKill 0 10 u0 hu0X w10 hw10Y hu0 hw10 4 3 rfl (Or.inl rfl) (by omega) [0, 7, 8, 9, 10] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 7 h (by decide))
      have n09 : ¬ G.Adj (f 0) (f 9) := fun h => hKill 0 10 u0 hu0X w10 hw10Y hu0 hw10 2 5 rfl (Or.inr rfl) (by omega) [0, 9, 10] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 0 9 h (by decide))
      have n27 : ¬ G.Adj (f 2) (f 7) := fun h => hKill 2 10 u2 hu2X w10 hw10Y hu2 hw10 4 3 rfl (Or.inl rfl) (by omega) [2, 7, 8, 9, 10] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 7 h (by decide))
      have n29 : ¬ G.Adj (f 2) (f 9) := fun h => hKill 0 1 u0 hu0X w1 hw1Y hu0 hw1 4 3 rfl (Or.inl rfl) (by omega) [0, 10, 9, 2, 1] rfl (by decide) rfl rfl (fun t => by fin_cases t <;> exact hStep _ _ 2 9 h (by decide))
      have n47 : ¬ G.Adj (f 4) (f 7) := hnoD3 4
      by_cases h24 : G.Adj (f 2) (f 4)
      · by_cases h79 : G.Adj (f 7) (f 9)
        · exfalso; exact h9 (cycle9_of_O1_list f [0, 10, 9, 7, 6, 5, 4, 2, 1] rfl (by decide) (fun t => by
            fin_cases t; exact adj_cycle11_step f 0 10 (by decide); exact adj_cycle11_step f 10 9 (by decide); exact h79.symm
            exact adj_cycle11_step f 7 6 (by decide); exact adj_cycle11_step f 6 5 (by decide); exact adj_cycle11_step f 5 4 (by decide)
            exact h24.symm; exact adj_cycle11_step f 2 1 (by decide); exact adj_cycle11_step f 1 0 (by decide)))
        · exact card_le_9_of_ind4 hAlpha f Y hYind hYdisj 0 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun v hv => ⟨hnoY v hv 0 (by decide) (by decide) (by decide) (by decide) (by decide),
              hnoY v hv 2 (by decide) (by decide) (by decide) (by decide) (by decide),
              hnoY v hv 7 (by decide) (by decide) (by decide) (by decide) (by decide),
              hnoY v hv 9 (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
            ⟨n02, n07, n09, n27, n29, h79⟩
      · exact card_le_9_of_ind4 hAlpha f Y hYind hYdisj 0 2 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun v hv => ⟨hnoY v hv 0 (by decide) (by decide) (by decide) (by decide) (by decide),
            hnoY v hv 2 (by decide) (by decide) (by decide) (by decide) (by decide),
            hnoY v hv 4 (by decide) (by decide) (by decide) (by decide) (by decide),
            hnoY v hv 7 (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
          ⟨n02, n04, n07, h24, n27, n47⟩
private lemma core_cross_C11_ge10 {G : SimpleGraph (Fin 33)}
    (h9 : ¬ (cycleGraph 9 ⊑ G))
    (hAlpha : ∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13)
    (f : Copy (cycleGraph 11) G)
    (X Y : Finset (Fin 33)) (hX4 : 4 ≤ X.card) (hY4 : 4 ≤ Y.card)
    (hge10 : 10 ≤ X.card ∨ 10 ≤ Y.card)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)
    (hXdisj : ∀ u ∈ X, u ∉ Set.range f) (hYdisj : ∀ v ∈ Y, v ∉ Set.range f)
    (hdeg4X : ∀ u ∈ X, (Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))).card ≤ 4)
    (hdeg4Y : ∀ v ∈ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4)
    (hXX : ∀ u (hu : u ∈ X), ∀ v (hv : v ∈ X), u ≠ v →
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hXdisj u hu⟩ ⟨v, hXdisj v hv⟩ 2 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hXdisj u hu⟩ ⟨v, hXdisj v hv⟩ 4 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hXdisj u hu⟩ ⟨v, hXdisj v hv⟩ 6)
    (hYY : ∀ u (hu : u ∈ Y), ∀ v (hv : v ∈ Y), u ≠ v →
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hYdisj u hu⟩ ⟨v, hYdisj v hv⟩ 2 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hYdisj u hu⟩ ⟨v, hYdisj v hv⟩ 4 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hYdisj u hu⟩ ⟨v, hYdisj v hv⟩ 6)
    (hXY : ∀ u (hu : u ∈ X), ∀ v (hv : v ∈ Y),
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hXdisj u hu⟩ ⟨v, hYdisj v hv⟩ 3 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hXdisj u hu⟩ ⟨v, hYdisj v hv⟩ 5 ∧
      HasPath (G.induce (Set.range f)ᶜ) ⟨u, hXdisj u hu⟩ ⟨v, hYdisj v hv⟩ 7) :
    (∑ u ∈ X, (Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))).card) +
    (∑ v ∈ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card) ≤
      X.card + Y.card + max X.card Y.card := by
  have hsumX := sum_deg_C11_le_two_mul h9 f X (by omega) hXdisj hdeg4X hXX
  have hsumY := sum_deg_C11_le_two_mul h9 f Y (by omega) hYdisj hdeg4Y hYY
  by_cases hX1 : ∀ u ∈ X, (Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))).card ≤ 1
  · have h1 : ∑ u ∈ X, (Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))).card ≤ X.card := by
      calc _ ≤ ∑ _u ∈ X, 1 := Finset.sum_le_sum (fun u hu => hX1 u hu)
        _ = X.card := by simp
    omega
  · by_cases hY1 : ∀ v ∈ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 1
    · have h1 : ∑ v ∈ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ Y.card := by
        calc _ ≤ ∑ _v ∈ Y, 1 := Finset.sum_le_sum (fun v hv => hY1 v hv)
          _ = Y.card := by simp
      omega
    · exfalso
      push Not at hX1 hY1
      obtain ⟨uA, huA, hduA⟩ := hX1
      obtain ⟨vB, hvB, hdvB⟩ := hY1
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin 11 => G.Adj vB (f i))).card)
      let f0 := rotCopy11 f y0
      have hrf0 : Set.range f0 = Set.range f := range_rotCopy11 f y0
      have hXdisj0 : ∀ u ∈ X, u ∉ Set.range f0 := fun u hu => hrf0.symm ▸ hXdisj u hu
      have hYdisj0 : ∀ v ∈ Y, v ∉ Set.range f0 := fun v hv => hrf0.symm ▸ hYdisj v hv
      let UA : Finset (Fin 11) := Finset.univ.filter (fun i : Fin 11 => ∃ u ∈ X, G.Adj u (f0 i))
      let UB : Finset (Fin 11) := Finset.univ.filter (fun j : Fin 11 => ∃ v ∈ Y, G.Adj v (f0 j))
      have h0B : (0 : Fin 11) ∈ UB := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vB, hvB, ?_⟩⟩
        rw [rotCopy11_apply]
        have : (⟨((0 : Fin 11).val + y0.val) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = y0 := Fin.ext (by simp [Nat.mod_eq_of_lt y0.isLt])
        rw [this]; exact (Finset.mem_filter.mp hy0).2
      have hOpp : ∀ x ∈ UA, ∀ y ∈ UB,
          let d := (x.val + 11 - y.val) % 11
          d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 10 := by
        intro x hx y hy
        obtain ⟨ux, huxX, hux⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨vy, hvyY, hvy⟩ := (Finset.mem_filter.mp hy).2
        obtain ⟨p3, p5, p7⟩ := hXY ux huxX vy hvyY
        set d := (x.val + 11 - y.val) % 11
        have hd_lt : d < 11 := Nat.mod_lt _ (by omega)
        have hx_eq : (⟨(y.val + d) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = x := by
          apply Fin.ext; dsimp [d]; have := x.isLt; have := y.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show y.val + (x.val + 11 - y.val) = x.val + 11 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hd0 : d = 0
        · exfalso
          have hxy : x = y := by rw [← hx_eq, hd0]; apply Fin.ext; simp [Nat.mod_eq_of_lt y.isLt]
          obtain ⟨q, hqinj, hq0, hq7, hqadj⟩ := exists_fin_of_hasPath p7
          have hq'0 : G.Adj (q 0).1 (f0 y) := by rw [congrArg Subtype.val hq0, ← hxy]; exact hux
          have hq'7 : G.Adj (q (Fin.last 7)).1 (f0 y) := by rw [congrArg Subtype.val hq7]; exact hvy
          exact h9 (cycle_of_ext_path_same_vtx (by omega) f0 (fun t => (q t).1)
            (fun a b hab => hqinj (Subtype.ext hab)) hqadj (fun t => hrf0.symm ▸ (q t).2) y hq'0 hq'7)
        · have hbad : ∀ l : ℕ, 1 ≤ l → HasPath (G.induce (Set.range f)ᶜ) ⟨ux, hXdisj ux huxX⟩ ⟨vy, hYdisj vy hvyY⟩ l →
              (l + 2 + d = 9 ∨ l + 2 + (11 - d) = 9) → False := by
            intro l hl hp hlen
            obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath hp
            let q' : Fin (l + 1) → Fin 33 := fun t => (q ⟨l - t.val, by omega⟩).1
            have hq'inj : Function.Injective q' := fun a b hab => by
              have := Fin.mk.inj (hqinj (Subtype.ext hab)); exact Fin.ext (by omega)
            have hq'adj : ∀ t : Fin l, G.Adj (q' t.castSucc) (q' t.succ) := fun t => by
              have hs := hqadj ⟨l - 1 - t.val, by omega⟩
              have e1 : (⟨l - 1 - t.val, by omega⟩ : Fin l).succ = ⟨l - t.castSucc.val, by omega⟩ := Fin.ext (by dsimp; omega)
              have e2 : (⟨l - 1 - t.val, by omega⟩ : Fin l).castSucc = ⟨l - t.succ.val, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [e1, e2] at hs; exact hs.symm
            have hq'0 : G.Adj (q' 0) (f0 y) := by
              have h0q : q' 0 = vy := by dsimp [q']; convert congrArg Subtype.val hql; apply Fin.ext; simp
              rw [h0q]; exact hvy
            have hq'l : G.Adj (q' (Fin.last l)) (f0 ⟨(y.val + d) % 11, Nat.mod_lt _ (by omega)⟩) := by
              have hlq : q' (Fin.last l) = ux := by dsimp [q']; convert congrArg Subtype.val hq0; simp
              rw [hlq, hx_eq]; exact hux
            rcases hlen with h | h
            · have hc := cycle_of_ext_path_cw (by omega) hl (by omega) hd_lt f0 q' hq'inj hq'adj
                (fun t => hrf0.symm ▸ (q _).2) y hq'0 hq'l
              rw [h] at hc; exact h9 hc
            · have hc := cycle_of_ext_path_ccw (by omega) hl (by omega) hd_lt f0 q' hq'inj hq'adj
                (fun t => hrf0.symm ▸ (q _).2) y hq'0 hq'l
              rw [h] at hc; exact h9 hc
          by_contra hnot
          have hc : d = 2 ∨ d = 9 ∨ d = 4 ∨ d = 7 := by omega
          rcases hc with h | h | h | h
          · exact hbad 5 (by omega) p5 (Or.inl (by omega))
          · exact hbad 5 (by omega) p5 (Or.inr (by omega))
          · exact hbad 3 (by omega) p3 (Or.inl (by omega))
          · exact hbad 3 (by omega) p3 (Or.inr (by omega))
      have hvpA : hasValidPair (finsetToMask11 UA) = true := by
        have hcA : 2 ≤ (Finset.univ.filter (fun i : Fin 11 => G.Adj uA (f0 i))).card := by rw [card_filter_rotCopy11]; omega
        obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun i : Fin 11 => G.Adj uA (f0 i))).card)
        have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2
        have h1U : i1 ∈ UA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨uA, huA, h1⟩⟩
        have h2U : i2 ∈ UA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨uA, huA, h2⟩⟩
        have hno4_1 : (i2.val + 11 - i1.val) % 11 ≠ 4 := fun h4 => by
          have heq : (⟨(i1.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i2 := by apply Fin.ext; dsimp; have := i1.isLt; have := i2.isLt; omega
          exact h9 (cycle_of_ext_ccw (by omega) f0 (hXdisj0 uA huA) i1 (by omega) (by omega) h1 (heq.symm ▸ h2))
        have hno4_2 : (i1.val + 11 - i2.val) % 11 ≠ 4 := fun h4 => by
          have heq : (⟨(i2.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i1 := by apply Fin.ext; dsimp; have := i1.isLt; have := i2.isLt; omega
          exact h9 (cycle_of_ext_ccw (by omega) f0 (hXdisj0 uA huA) i2 (by omega) (by omega) h2 (heq.symm ▸ h1))
        unfold hasValidPair; rw [List.any_eq_true]
        refine ⟨i1.val, List.mem_range.mpr i1.isLt, Bool.and_eq_true_iff.mpr ⟨(maskBit11_finsetToMask11 UA i1).mpr h1U, ?_⟩⟩
        rw [List.any_eq_true]
        exact ⟨i2.val, List.mem_range.mpr i2.isLt, Bool.and_eq_true_iff.mpr ⟨(maskBit11_finsetToMask11 UA i2).mpr h2U, decide_eq_true ⟨fun h => hne (Fin.ext h), hno4_1, hno4_2⟩⟩⟩
      have hvpB : hasValidPair (finsetToMask11 UB) = true := by
        have hcB : 2 ≤ (Finset.univ.filter (fun j : Fin 11 => G.Adj vB (f0 j))).card := by rw [card_filter_rotCopy11]; omega
        obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun j : Fin 11 => G.Adj vB (f0 j))).card)
        have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2
        have h1U : j1 ∈ UB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vB, hvB, h1⟩⟩
        have h2U : j2 ∈ UB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vB, hvB, h2⟩⟩
        have hno4_1 : (j2.val + 11 - j1.val) % 11 ≠ 4 := fun h4 => by
          have heq : (⟨(j1.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = j2 := by apply Fin.ext; dsimp; have := j1.isLt; have := j2.isLt; omega
          exact h9 (cycle_of_ext_ccw (by omega) f0 (hYdisj0 vB hvB) j1 (by omega) (by omega) h1 (heq.symm ▸ h2))
        have hno4_2 : (j1.val + 11 - j2.val) % 11 ≠ 4 := fun h4 => by
          have heq : (⟨(j2.val + 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = j1 := by apply Fin.ext; dsimp; have := j1.isLt; have := j2.isLt; omega
          exact h9 (cycle_of_ext_ccw (by omega) f0 (hYdisj0 vB hvB) j2 (by omega) (by omega) h2 (heq.symm ▸ h1))
        unfold hasValidPair; rw [List.any_eq_true]
        refine ⟨j1.val, List.mem_range.mpr j1.isLt, Bool.and_eq_true_iff.mpr ⟨(maskBit11_finsetToMask11 UB j1).mpr h1U, ?_⟩⟩
        rw [List.any_eq_true]
        exact ⟨j2.val, List.mem_range.mpr j2.isLt, Bool.and_eq_true_iff.mpr ⟨(maskBit11_finsetToMask11 UB j2).mpr h2U, decide_eq_true ⟨fun h => hne (Fin.ext h), hno4_1, hno4_2⟩⟩⟩
      have hUAne : UA.Nonempty := by
        have hcA : 0 < (Finset.univ.filter (fun i : Fin 11 => G.Adj uA (f0 i))).card := by rw [card_filter_rotCopy11]; omega
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hcA
        exact ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨uA, huA, (Finset.mem_filter.mp hx0).2⟩⟩⟩
      obtain ⟨x0, hx0⟩ := hUAne
      have hUA_sub0 : ∀ x ∈ UA, x.val ∈ oppAllow357 := fun x hx => by
        have h := hOpp x hx 0 h0B
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt] at h
        unfold oppAllow357; rcases h with h | h | h | h | h | h <;> simp [h]
      have hUB_sub0 : ∀ y ∈ UB, y.val ∈ oppAllowFor357 x0.val := fun y hy => by
        have h := hOpp x0 hx0 y hy
        simp only [oppAllowFor357, List.mem_cons, List.not_mem_nil, or_false]
        have := x0.isLt; have := y.isLt
        rcases h with h | h | h | h | h | h
        · right; right; right; right; right; omega
        · right; right; right; right; left; omega
        · right; right; right; left; omega
        · right; right; left; omega
        · right; left; omega
        · left; omega
      obtain ⟨idx, hidx6, hidx_eq⟩ : ∃ idx < 6, oppAllow357.getD idx 0 = x0.val := by
        have h := hUA_sub0 x0 hx0; unfold oppAllow357 at h ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h
        · exact ⟨0, by omega, h.symm⟩
        · exact ⟨1, by omega, h.symm⟩
        · exact ⟨2, by omega, h.symm⟩
        · exact ⟨3, by omega, h.symm⟩
        · exact ⟨4, by omega, h.symm⟩
        · exact ⟨5, by omega, h.symm⟩
      have hlt_for : ∀ y ∈ oppAllowFor357 x0.val, y < 11 := by unfold oppAllowFor357; fin_cases x0 <;> decide
      obtain ⟨bA, hbA, hmA⟩ := bitsN_cover 6 oppAllow357 rfl (by decide) UA hUA_sub0
      obtain ⟨bB, hbB, hmB⟩ := bitsN_cover 6 (oppAllowFor357 x0.val) (by unfold oppAllowFor357; rfl) hlt_for UB hUB_sub0
      have hdec := List.all_eq_true.mp opp_compat_classify_dec idx (List.mem_range.mpr hidx6)
      dsimp only at hdec; rw [hidx_eq] at hdec
      have hdecA := List.all_eq_true.mp hdec bA (List.mem_range.mpr hbA)
      rw [hmA] at hdecA; simp only [hvpA, Bool.not_true, Bool.false_or] at hdecA
      have hdecB := List.all_eq_true.mp hdecA bB (List.mem_range.mpr hbB)
      rw [hmB] at hdecB
      have hcomp : oppCompat357 (finsetToMask11 UA) (finsetToMask11 UB) = true := by
        simp only [oppCompat357, List.all_eq_true, List.mem_range]
        intro x hx; by_cases hbx : maskBit11 (finsetToMask11 UA) x = true
        · simp only [hbx, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range]
          intro y hy; by_cases hby : maskBit11 (finsetToMask11 UB) y = true
          · simp only [hby, Bool.not_true, Bool.false_or, decide_eq_true_eq]
            exact hOpp ⟨x, hx⟩ ((maskBit11_finsetToMask11 UA ⟨x, hx⟩).mp hbx)
              ⟨y, hy⟩ ((maskBit11_finsetToMask11 UB ⟨y, hy⟩).mp hby)
          · simp [hby]
        · simp [hbx]
      simp only [hvpB, hcomp, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range] at hdecB
      obtain ⟨r, hr, hrot_ok⟩ := hdecB
      let fr := rotCopy11 f0 ⟨r, hr⟩
      have hrfr : Set.range fr = Set.range f := by rw [range_rotCopy11, hrf0]
      let UAr := Finset.univ.filter (fun i : Fin 11 => (⟨(i.val + r) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ UA)
      let UBr := Finset.univ.filter (fun j : Fin 11 => (⟨(j.val + r) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) ∈ UB)
      have hmAr : rotMask11 (finsetToMask11 UA) r = finsetToMask11 UAr := rotMask11_finsetToMask11 UA ⟨r, hr⟩
      have hmBr : rotMask11 (finsetToMask11 UB) r = finsetToMask11 UBr := rotMask11_finsetToMask11 UB ⟨r, hr⟩
      rw [hmAr, hmBr] at hrot_ok
      have hUAr_iff : ∀ i : Fin 11, i ∈ UAr ↔ ∃ u ∈ X, G.Adj u (fr i) := fun i => by
        simp only [UAr, UA, fr, Finset.mem_filter, Finset.mem_univ, true_and, rotCopy11_apply]
      have hUBr_iff : ∀ j : Fin 11, j ∈ UBr ↔ ∃ v ∈ Y, G.Adj v (fr j) := fun j => by
        simp only [UBr, UB, fr, Finset.mem_filter, Finset.mem_univ, true_and, rotCopy11_apply]
      have h02_mem : ∀ S : Finset (Fin 11), ((finsetToMask11 S &&& 5) == 5) = true → (0 : Fin 11) ∈ S ∧ (2 : Fin 11) ∈ S := by
        intro S h5; have heq := eq_of_beq h5
        have h0 : (finsetToMask11 S).testBit 0 = true := by
          have := congrArg (fun n => n.testBit 0) heq
          rw [Nat.testBit_and, (by decide : (5 : ℕ).testBit 0 = true), Bool.and_true] at this; exact this
        have h2 : (finsetToMask11 S).testBit 2 = true := by
          have := congrArg (fun n => n.testBit 2) heq
          rw [Nat.testBit_and, (by decide : (5 : ℕ).testBit 2 = true), Bool.and_true] at this; exact this
        exact ⟨(maskBit11_finsetToMask11 S 0).mp (by rw [maskBit11_eq_testBit]; exact h0),
               (maskBit11_finsetToMask11 S 2).mp (by rw [maskBit11_eq_testBit]; exact h2)⟩
      have h024_sub : ∀ S : Finset (Fin 11), ((finsetToMask11 S &&& (2047 ^^^ 21)) == 0) = true →
          ∀ i ∈ S, i = 0 ∨ i = 2 ∨ i = 4 := by
        intro S hsub i hi; have heq := eq_of_beq hsub
        have hb := (maskBit11_finsetToMask11 S i).mpr hi; rw [maskBit11_eq_testBit] at hb
        have h0 := congrArg (fun n => n.testBit i.val) heq
        rw [Nat.testBit_and, Nat.zero_testBit, hb, Bool.true_and] at h0
        fin_cases i
        all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact False.elim (by exact absurd h0 (by decide))
      have h135810_sub : ∀ S : Finset (Fin 11), ((finsetToMask11 S &&& (2047 ^^^ 1322)) == 0) = true →
          ∀ j ∈ S, j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 8 ∨ j = 10 := by
        intro S hsub j hj; have heq := eq_of_beq hsub
        have hb := (maskBit11_finsetToMask11 S j).mpr hj; rw [maskBit11_eq_testBit] at hb
        have h0 := congrArg (fun n => n.testBit j.val) heq
        rw [Nat.testBit_and, Nat.zero_testBit, hb, Bool.true_and] at h0
        fin_cases j
        all_goals first
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | exact False.elim (by exact absurd h0 (by decide))
      have hvp_unpack : ∀ S : Finset (Fin 11), hasValidPair (finsetToMask11 S) = true →
          ∃ j1 j2 : Fin 11, j1 ≠ j2 ∧ (j2.val + 11 - j1.val) % 11 ≠ 4 ∧ (j1.val + 11 - j2.val) % 11 ≠ 4 ∧ j1 ∈ S ∧ j2 ∈ S := by
        intro S hvp; unfold hasValidPair at hvp
        obtain ⟨i, hi, h1⟩ := List.any_eq_true.mp hvp
        obtain ⟨hbi, h2⟩ := Bool.and_eq_true_iff.mp h1
        obtain ⟨j, hj, h3⟩ := List.any_eq_true.mp h2
        obtain ⟨hbj, hcond⟩ := Bool.and_eq_true_iff.mp h3
        obtain ⟨hne, hd1, hd2⟩ := of_decide_eq_true hcond
        exact ⟨⟨i, List.mem_range.mp hi⟩, ⟨j, List.mem_range.mp hj⟩, fun h => hne (congrArg Fin.val h), hd1, hd2,
          (maskBit11_finsetToMask11 S ⟨i, List.mem_range.mp hi⟩).mp hbi,
          (maskBit11_finsetToMask11 S ⟨j, List.mem_range.mp hj⟩).mp hbj⟩
      have hpath_cast : ∀ (u v : Fin 33) (hu : u ∉ Set.range f) (hv : v ∉ Set.range f) (l : ℕ),
          HasPath (G.induce (Set.range f)ᶜ) ⟨u, hu⟩ ⟨v, hv⟩ l →
          HasPath (G.induce (Set.range fr)ᶜ) ⟨u, hrfr.symm ▸ hu⟩ ⟨v, hrfr.symm ▸ hv⟩ l := by
        intro u v hu hv l hp
        obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath hp
        exact hasPath_of_fin_adj_ends (fun t => ⟨(q t).1, hrfr.symm ▸ (q t).2⟩)
          (fun a b hab => hqinj (Subtype.ext (congrArg (fun x : ↑(Set.range fr)ᶜ => x.1) hab)))
          (Subtype.ext (congrArg (fun x : ↑(Set.range f)ᶜ => x.1) hq0))
          (Subtype.ext (congrArg (fun x : ↑(Set.range f)ᶜ => x.1) hql)) hqadj
      have hpath_sym : ∀ (u v : Fin 33) (hu : u ∉ Set.range fr) (hv : v ∉ Set.range fr) (l : ℕ),
          HasPath (G.induce (Set.range fr)ᶜ) ⟨u, hu⟩ ⟨v, hv⟩ l →
          HasPath (G.induce (Set.range fr)ᶜ) ⟨v, hv⟩ ⟨u, hu⟩ l := by
        intro u v hu hv l hp
        obtain ⟨q, hqinj, hq0, hql, hqadj⟩ := exists_fin_of_hasPath hp
        exact hasPath_of_fin_adj_ends (fun t => q ⟨l - t.val, by omega⟩)
          (fun a b hab => Fin.ext (by have := Fin.mk.inj (hqinj hab); omega))
          (by convert hql; simp) (by convert hq0; simp)
          (fun t => by
            have hs := hqadj ⟨l - 1 - t.val, by omega⟩
            have e1 : (⟨l - 1 - t.val, by omega⟩ : Fin l).succ = ⟨l - t.castSucc.val, by omega⟩ := Fin.ext (by dsimp; omega)
            have e2 : (⟨l - 1 - t.val, by omega⟩ : Fin l).castSucc = ⟨l - t.succ.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [e1, e2] at hs; exact hs.symm)
      rcases Bool.or_eq_true_iff.mp hrot_ok with h1 | h2
      · obtain ⟨h1a, hvpBr⟩ := Bool.and_eq_true_iff.mp h1
        obtain ⟨h1b, hsubB⟩ := Bool.and_eq_true_iff.mp h1a
        obtain ⟨h02A, hsubA⟩ := Bool.and_eq_true_iff.mp h1b
        obtain ⟨hA0, hA2⟩ := h02_mem UAr h02A
        obtain ⟨j1, j2, hjne, hd1, hd2, hj1, hj2⟩ := hvp_unpack UBr hvpBr
        have h99 := canon_024_135810_forces_le_9 h9 hAlpha fr X Y hXind hYind
          (fun u hu => hrfr.symm ▸ hXdisj u hu) (fun v hv => hrfr.symm ▸ hYdisj v hv)
          (fun u hu v hv => let ⟨p3, p5, _⟩ := hXY u hu v hv; ⟨hpath_cast _ _ _ _ 3 p3, hpath_cast _ _ _ _ 5 p5⟩)
          (fun u hu i hadj => h024_sub UAr hsubA i ((hUAr_iff i).mpr ⟨u, hu, hadj⟩))
          (fun v hv j hadj => h135810_sub UBr hsubB j ((hUBr_iff j).mpr ⟨v, hv, hadj⟩))
          ((hUAr_iff 0).mp hA0) ((hUAr_iff 2).mp hA2)
          ⟨j1, j2, hjne, hd1, hd2, (hUBr_iff j1).mp hj1, (hUBr_iff j2).mp hj2⟩
        omega
      · obtain ⟨h2a, hvpAr⟩ := Bool.and_eq_true_iff.mp h2
        obtain ⟨h2b, hsubA⟩ := Bool.and_eq_true_iff.mp h2a
        obtain ⟨h02B, hsubB⟩ := Bool.and_eq_true_iff.mp h2b
        obtain ⟨hB0, hB2⟩ := h02_mem UBr h02B
        obtain ⟨j1, j2, hjne, hd1, hd2, hj1, hj2⟩ := hvp_unpack UAr hvpAr
        have h99 := canon_024_135810_forces_le_9 h9 hAlpha fr Y X hYind hXind
          (fun v hv => hrfr.symm ▸ hYdisj v hv) (fun u hu => hrfr.symm ▸ hXdisj u hu)
          (fun v hv u hu => let ⟨p3, p5, _⟩ := hXY u hu v hv;
            ⟨hpath_sym _ _ _ _ 3 (hpath_cast _ _ _ _ 3 p3), hpath_sym _ _ _ _ 5 (hpath_cast _ _ _ _ 5 p5)⟩)
          (fun v hv j hadj => h024_sub UBr hsubB j ((hUBr_iff j).mpr ⟨v, hv, hadj⟩))
          (fun u hu i hadj => h135810_sub UAr hsubA i ((hUAr_iff i).mpr ⟨u, hu, hadj⟩))
          ((hUBr_iff 0).mp hB0) ((hUBr_iff 2).mp hB2)
          ⟨j1, j2, hjne, hd1, hd2, (hUAr_iff j1).mp hj1, (hUAr_iff j2).mp hj2⟩
        omega
private def fBip11D5Tbl : List (List ℕ) := [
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
  [40, 54, 68, 77, 86, 96, 105, 115, 124, 134, 143, 154, 166, 178],
  [44, 59, 74, 84, 94, 104, 114, 124, 134, 144, 154, 167, 180, 193],
  [48, 64, 80, 90, 100, 111, 121, 132, 142, 153, 166, 180, 194, 208],
  [52, 69, 86, 97, 108, 119, 130, 141, 152, 163, 178, 193, 208, 223]
]
private def eBase11Tbl : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26],
  [0, 3, 6, 9, 11, 13, 15, 18, 20, 23, 25, 28, 30, 33],
  [0, 4, 8, 11, 13, 16, 18, 22, 24, 28, 30, 34, 36, 40],
  [0, 5, 10, 13, 16, 19, 22, 26, 29, 33, 36, 40, 43, 47],
  [0, 6, 12, 15, 18, 22, 25, 30, 33, 38, 41, 46, 49, 54],
  [0, 7, 14, 18, 22, 26, 30, 34, 38, 43, 47, 52, 56, 61],
  [0, 8, 16, 20, 24, 29, 33, 38, 42, 48, 52, 58, 62, 68],
  [0, 9, 18, 23, 28, 33, 38, 43, 48, 53, 58, 64, 69, 75],
  [0, 10, 20, 25, 30, 36, 41, 47, 52, 58, 63, 70, 75, 82],
  [0, 11, 22, 28, 34, 40, 46, 52, 58, 64, 70, 76, 82, 89],
  [0, 12, 24, 30, 36, 43, 49, 56, 62, 69, 75, 82, 88, 96],
  [0, 13, 26, 33, 40, 47, 54, 61, 68, 75, 82, 89, 96, 103]
]
private def ecCore11Tbl : List (List ℕ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 32, 38, 44, 50, 56, 62, 68, 74, 80, 86],
  [0, 0, 0, 32, 38, 45, 51, 58, 64, 71, 77, 84, 90, 97],
  [0, 0, 0, 38, 45, 52, 59, 66, 73, 80, 87, 94, 101, 108],
  [0, 0, 0, 44, 51, 59, 66, 74, 81, 89, 96, 104, 111, 119],
  [0, 0, 0, 50, 58, 66, 74, 82, 90, 98, 106, 114, 122, 130],
  [0, 0, 0, 56, 64, 73, 81, 90, 98, 107, 115, 124, 132, 141],
  [0, 0, 0, 62, 71, 80, 89, 98, 107, 117, 126, 135, 144, 153],
  [0, 0, 0, 68, 77, 87, 96, 106, 115, 126, 135, 145, 154, 166],
  [0, 0, 0, 74, 84, 94, 104, 114, 124, 135, 145, 155, 167, 180],
  [0, 0, 0, 80, 90, 101, 111, 122, 132, 144, 154, 167, 180, 194],
  [0, 0, 0, 86, 97, 108, 119, 130, 141, 153, 166, 180, 194, 208]
]
private def fBip11D5 (a b : ℕ) : ℕ := (fBip11D5Tbl.getD a []).getD b 0
private def eBase11 (a b : ℕ) : ℕ := (eBase11Tbl.getD a []).getD b 0
private def ecCore11 (a b : ℕ) : ℕ := (ecCore11Tbl.getD a []).getD b 0
private lemma fBip11D5_base :
    ∀ a : Fin 14, ∀ b : Fin 14,
      (a.val ≤ 2 ∨ b.val ≤ 2 ∨ (a.val = 3 ∧ b.val = 3)) →
      a.val * b.val + 4 * (a.val + b.val) ≤ fBip11D5 a.val b.val := by decide
private lemma fBip11D5_peelX :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      fBip11D5 (a.val - 1) b.val + (b.val + 1) / 2 + 4 ≤ fBip11D5 a.val b.val := by decide
private lemma fBip11D5_peelY :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      fBip11D5 a.val (b.val - 1) + (a.val + 1) / 2 + 4 ≤ fBip11D5 a.val b.val := by decide
private lemma fBip11D5_dfly :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      (if a.val = 3 then 3 * b.val + 12 + (2 * b.val + 1)
       else if b.val = 3 then a.val * 3 + (2 * a.val + 1) + 12
       else a.val * b.val + (2 * a.val + 1) + (2 * b.val + 1)) ≤ fBip11D5 a.val b.val := by decide
private lemma fBip11D5_le_bound :
    ∀ a : Fin 14, ∀ b : Fin 14, 14 ≤ a.val + b.val → a.val + b.val ≤ 21 →
      fBip11D5 a.val b.val ≤ bipBound11_1 (a.val + b.val) := by decide
private lemma eBase11_base :
    ∀ a : Fin 14, ∀ b : Fin 14,
      (a.val ≤ 2 ∨ b.val ≤ 2 ∨ (a.val = 3 ∧ b.val = 3)) →
      a.val * b.val ≤ eBase11 a.val b.val := by decide
private lemma eBase11_peelX :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      eBase11 (a.val - 1) b.val + (b.val + 1) / 2 ≤ eBase11 a.val b.val := by decide
private lemma eBase11_peelY :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      eBase11 a.val (b.val - 1) + (a.val + 1) / 2 ≤ eBase11 a.val b.val := by decide
private lemma ecCore11_peelX :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      0 < ecCore11 (a.val - 1) b.val →
      ecCore11 (a.val - 1) b.val + (b.val + 1) / 2 + 4 ≤ ecCore11 a.val b.val := by decide
private lemma ecCore11_peelY :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      0 < ecCore11 a.val (b.val - 1) →
      ecCore11 a.val (b.val - 1) + (a.val + 1) / 2 + 4 ≤ ecCore11 a.val b.val := by decide
private lemma ecCore11_dfly :
    ∀ a : Fin 14, ∀ b : Fin 14,
      3 ≤ a.val → 3 ≤ b.val → ¬ (a.val = 3 ∧ b.val = 3) →
      (if a.val = 3 then 3 * b.val + 12 + 2 * b.val
       else if b.val = 3 then a.val * 3 + 2 * a.val + 12
       else if 10 ≤ a.val ∨ 10 ≤ b.val then a.val * b.val + a.val + b.val + max a.val b.val
       else a.val * b.val + 2 * a.val + 2 * b.val) ≤ ecCore11 a.val b.val := by decide
private lemma k0_tables_le_bound :
    ∀ a : Fin 14, ∀ b : Fin 14, 14 ≤ a.val + b.val → a.val + b.val ≤ 22 →
      eBase11 a.val b.val + 4 * (a.val + b.val) - 16 ≤ bipBound11_0 (a.val + b.val) ∧
      ecCore11 a.val b.val ≤ bipBound11_0 (a.val + b.val) := by decide
private lemma kop7_le_bound :
    ∀ m : Fin 23, 14 ≤ m.val →
      max (kopFn m.val 7 2) (kopFn m.val 7 3) + 4 * m.val ≤ bipBound11_0 m.val := by decide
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
private lemma bip_peel_bound_11_d5 {G : SimpleGraph (Fin 33)}
    (h9 : ¬ (cycleGraph 9 ⊑ G))
    (f : Copy (cycleGraph 11) G) (D5 : Finset (Fin 33))
    (hD5 : ∀ v ∈ D5, v ∉ Set.range f ∧ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5) :
    ∀ m : ℕ, ∀ X Y : Finset (Fin 33),
      X.card + Y.card = m → X.card ≤ 13 → Y.card ≤ 13 → Disjoint X Y →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      (∀ v ∈ X ∪ Y, v ∉ Set.range f) →
      (∀ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4) →
      (∀ v ∈ X ∪ Y, (D5.filter (G.Adj v)).card ≤ 1) →
      (∀ v ∈ X ∪ Y, (D5.filter (G.Adj v)).card = 1 → (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 2) →
      (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card +
        ∑ v ∈ X ∪ Y, ((Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card + (D5.filter (G.Adj v)).card) ≤
      fBip11D5 X.card Y.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X Y hsum hX13 hY13 hdisj hXind hYind hdisjF hdeg4 hD5_1 hD5_2
    let c : Fin 33 → ℕ := fun v => (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card + (D5.filter (G.Adj v)).card
    have hc4 : ∀ v ∈ X ∪ Y, c v ≤ 4 := fun v hv => by
      dsimp only [c]; have h1 := hdeg4 v hv; have h2 := hD5_1 v hv
      by_cases hd : (D5.filter (G.Adj v)).card = 1
      · have h3 := hD5_2 v hv hd; omega
      · omega
    let XY : Finset (Fin 33) := X ∪ Y
    let H := G.induce (XY : Set (Fin 33))
    let Xs : Finset ↑(XY : Set (Fin 33)) := Finset.univ.filter (fun v => v.1 ∈ X)
    let Ys : Finset ↑(XY : Set (Fin 33)) := Finset.univ.filter (fun v => v.1 ∈ Y)
    have hXcard : Xs.card = X.card := by
      have hbij : Xs.image Subtype.val = X := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Xs]
        constructor; · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
        · intro hx; exact ⟨⟨u, Finset.mem_union_left _ hx⟩, hx, rfl⟩
      rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
    have hYcard : Ys.card = Y.card := by
      have hbij : Ys.image Subtype.val = Y := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Ys]
        constructor; · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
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
      have := card_edges_bipartite_le H Xs Ys hdisj_s hcov_s hedge_s; rwa [hXcard, hYcard] at this
    have hcr4_XY : ∑ v ∈ X ∪ Y, c v ≤ 4 * (X.card + Y.card) := by
      calc _ ≤ ∑ _v ∈ X ∪ Y, 4 := Finset.sum_le_sum (fun v hv => hc4 v hv)
        _ = 4 * (X.card + Y.card) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_union_of_disjoint hdisj, Nat.mul_comm]
    have hcr4_X : ∑ v ∈ X, c v ≤ 4 * X.card := by
      calc _ ≤ ∑ _v ∈ X, 4 := Finset.sum_le_sum (fun v hv => hc4 v (Finset.mem_union_left _ hv))
        _ = 4 * X.card := by simp [Nat.mul_comm]
    have hcr4_Y : ∑ v ∈ Y, c v ≤ 4 * Y.card := by
      calc _ ≤ ∑ _v ∈ Y, 4 := Finset.sum_le_sum (fun v hv => hc4 v (Finset.mem_union_right _ hv))
        _ = 4 * Y.card := by simp [Nat.mul_comm]
    by_cases hbase : X.card ≤ 2 ∨ Y.card ≤ 2 ∨ (X.card = 3 ∧ Y.card = 3)
    · have hfb := fBip11D5_base ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ hbase
      change X.card * Y.card + 4 * (X.card + Y.card) ≤ fBip11D5 X.card Y.card at hfb
      change _ + ∑ v ∈ X ∪ Y, c v ≤ _; omega
    · push Not at hbase
      rcases hbase with ⟨hX3, hY3, hnot33⟩
      have hfX := fBip11D5_peelX ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
      have hfY := fBip11D5_peelY ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
      have hfD := fBip11D5_dfly ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
      change fBip11D5 (X.card - 1) Y.card + (Y.card + 1) / 2 + 4 ≤ fBip11D5 X.card Y.card at hfX
      change fBip11D5 X.card (Y.card - 1) + (X.card + 1) / 2 + 4 ≤ fBip11D5 X.card Y.card at hfY
      change (if X.card = 3 then 3 * Y.card + 12 + (2 * Y.card + 1)
              else if Y.card = 3 then X.card * 3 + (2 * X.card + 1) + 12
              else X.card * Y.card + (2 * X.card + 1) + (2 * Y.card + 1)) ≤ fBip11D5 X.card Y.card at hfD
      by_cases hLowX : ∃ x ∈ X, (Y.filter (G.Adj x)).card ≤ (Y.card + 1) / 2
      · obtain ⟨x, hxX, hxdeg⟩ := hLowX
        let X' := X.erase x
        have hX'c : X'.card = X.card - 1 := Finset.card_erase_of_mem hxX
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
          · rintro ⟨⟨_, huX⟩ | huY, hadj⟩; · exact False.elim (hXind x hxX u huX hadj)
            · exact ⟨huY, hadj⟩
          · rintro ⟨huY, hadj⟩; exact ⟨Or.inr huY, hadj⟩
        have hedge_step : (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card =
            (G.induce ((X' ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card + (Y.filter (G.Adj x)).card := by
          rw [hXY_eq, card_edgeFinset_induce_insert G (X' ∪ Y) x hxNotXY', hfilt_eq]
        have hcr_step : ∑ v ∈ X ∪ Y, c v = c x + ∑ v ∈ X' ∪ Y, c v := by rw [hXY_eq, Finset.sum_insert hxNotXY']
        have hih := ih (X'.card + Y.card) (by omega) X' Y rfl (by omega) hY13
          (Disjoint.mono_left (Finset.erase_subset _ _) hdisj)
          (fun u hu v hv => hXind u (Finset.erase_subset _ _ hu) v (Finset.erase_subset _ _ hv)) hYind
          (fun v hv => hdisjF v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
          (fun v hv => hdeg4 v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
          (fun v hv => hD5_1 v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
          (fun v hv => hD5_2 v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
        rw [hX'c] at hih
        have hcx4 := hc4 x (Finset.mem_union_left _ hxX)
        change _ + ∑ v ∈ X ∪ Y, c v ≤ _; rw [hedge_step, hcr_step]; change _ + ∑ v ∈ X' ∪ Y, c v ≤ _ at hih; omega
      · by_cases hLowY : ∃ y ∈ Y, (X.filter (G.Adj y)).card ≤ (X.card + 1) / 2
        · obtain ⟨y, hyY, hydeg⟩ := hLowY
          let Y' := Y.erase y
          have hY'c : Y'.card = Y.card - 1 := Finset.card_erase_of_mem hyY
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
            · rintro ⟨huX | ⟨_, huY⟩, hadj⟩; · exact ⟨huX, hadj⟩
              · exact False.elim (hYind y hyY u huY hadj)
            · rintro ⟨huX, hadj⟩; exact ⟨Or.inl huX, hadj⟩
          have hedge_step : (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card =
              (G.induce ((X ∪ Y' : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card + (X.filter (G.Adj y)).card := by
            rw [hXY_eq, card_edgeFinset_induce_insert G (X ∪ Y') y hyNotXY', hfilt_eq]
          have hcr_step : ∑ v ∈ X ∪ Y, c v = c y + ∑ v ∈ X ∪ Y', c v := by rw [hXY_eq, Finset.sum_insert hyNotXY']
          have hih := ih (X.card + Y'.card) (by omega) X Y' rfl hX13 (by omega)
            (Disjoint.mono_right (Finset.erase_subset _ _) hdisj) hXind
            (fun u hu v hv => hYind u (Finset.erase_subset _ _ hu) v (Finset.erase_subset _ _ hv))
            (fun v hv => hdisjF v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
            (fun v hv => hdeg4 v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
            (fun v hv => hD5_1 v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
            (fun v hv => hD5_2 v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
          rw [hY'c] at hih
          have hcy4 := hc4 y (Finset.mem_union_right _ hyY)
          change _ + ∑ v ∈ X ∪ Y, c v ≤ _; rw [hedge_step, hcr_step]; change _ + ∑ v ∈ X ∪ Y', c v ≤ _ at hih; omega
        · push Not at hLowX hLowY
          have hdegXs : ∀ x ∈ Xs, (Ys.card + 1) / 2 + 1 ≤ H.degree x := by
            intro x hx; have hxX : x.1 ∈ X := (Finset.mem_filter.mp hx).2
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
            intro y hy; have hyY : y.1 ∈ Y := (Finset.mem_filter.mp hy).2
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
          have hcr_split : ∑ v ∈ X ∪ Y, c v = (∑ v ∈ X, c v) + (∑ v ∈ Y, c v) := Finset.sum_union hdisj
          change _ + ∑ v ∈ X ∪ Y, c v ≤ _
          by_cases hXY_le : X.card ≤ Y.card
          · let B : Bipartition H := ⟨Xs, Ys, hdisj_s, hcov_s, hedge_s⟩
            obtain ⟨hXX, _, _, hYY⟩ := asym_dfly_bipanconnected B (by dsimp [B]; omega) (by dsimp [B]; omega) hdegXs hdegYs
            have hsumY : ∑ v ∈ Y, c v ≤ 2 * Y.card + 1 := by
              apply sum_deg_C11_plus_D5_le_two_mul_add_one h9 f D5 Y (by omega) hD5
                (fun v hv => hdisjF v (Finset.mem_union_right _ hv))
                (fun v hv => hdeg4 v (Finset.mem_union_right _ hv))
                (fun v hv => hD5_1 v (Finset.mem_union_right _ hv))
                (fun v hv => hD5_2 v (Finset.mem_union_right _ hv))
              intro u hu v hv huv
              let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_right _ hu⟩
              let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_right _ hv⟩
              have hus : us ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
              have hvs : vs ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
              have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
              refine ⟨hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                      hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                      hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
            by_cases hXeq3 : X.card = 3
            · rw [hcr_split]; rw [hXeq3] at heH_le hcr4_X hfD ⊢; simp only [↓reduceIte] at hfD; omega
            · have hsumX : ∑ v ∈ X, c v ≤ 2 * X.card + 1 := by
                apply sum_deg_C11_plus_D5_le_two_mul_add_one h9 f D5 X (by omega) hD5
                  (fun v hv => hdisjF v (Finset.mem_union_left _ hv))
                  (fun v hv => hdeg4 v (Finset.mem_union_left _ hv))
                  (fun v hv => hD5_1 v (Finset.mem_union_left _ hv))
                  (fun v hv => hD5_2 v (Finset.mem_union_left _ hv))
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
            have hsumX : ∑ v ∈ X, c v ≤ 2 * X.card + 1 := by
              apply sum_deg_C11_plus_D5_le_two_mul_add_one h9 f D5 X (by omega) hD5
                (fun v hv => hdisjF v (Finset.mem_union_left _ hv))
                (fun v hv => hdeg4 v (Finset.mem_union_left _ hv))
                (fun v hv => hD5_1 v (Finset.mem_union_left _ hv))
                (fun v hv => hD5_2 v (Finset.mem_union_left _ hv))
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
            · have hsumY : ∑ v ∈ Y, c v ≤ 2 * Y.card + 1 := by
                apply sum_deg_C11_plus_D5_le_two_mul_add_one h9 f D5 Y (by omega) hD5
                  (fun v hv => hdisjF v (Finset.mem_union_right _ hv))
                  (fun v hv => hdeg4 v (Finset.mem_union_right _ hv))
                  (fun v hv => hD5_1 v (Finset.mem_union_right _ hv))
                  (fun v hv => hD5_2 v (Finset.mem_union_right _ hv))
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
private lemma bip_peel_bound_11_k0 {G : SimpleGraph (Fin 33)}
    (h9 : ¬ (cycleGraph 9 ⊑ G))
    (hAlpha : ∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13)
    (f : Copy (cycleGraph 11) G) :
    ∀ m : ℕ, ∀ X Y : Finset (Fin 33),
      X.card + Y.card = m → X.card ≤ 13 → Y.card ≤ 13 → Disjoint X Y →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      (∀ v ∈ X ∪ Y, v ∉ Set.range f) →
      (∀ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4) →
      (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card ≤ eBase11 X.card Y.card ∨
      (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card +
        ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ ecCore11 X.card Y.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X Y hsum hX13 hY13 hdisj hXind hYind hdisjF hdeg4
    let XY : Finset (Fin 33) := X ∪ Y
    let H := G.induce (XY : Set (Fin 33))
    let Xs : Finset ↑(XY : Set (Fin 33)) := Finset.univ.filter (fun v => v.1 ∈ X)
    let Ys : Finset ↑(XY : Set (Fin 33)) := Finset.univ.filter (fun v => v.1 ∈ Y)
    have hXcard : Xs.card = X.card := by
      have hbij : Xs.image Subtype.val = X := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Xs]
        constructor; · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
        · intro hx; exact ⟨⟨u, Finset.mem_union_left _ hx⟩, hx, rfl⟩
      rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
    have hYcard : Ys.card = Y.card := by
      have hbij : Ys.image Subtype.val = Y := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Ys]
        constructor; · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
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
      have := card_edges_bipartite_le H Xs Ys hdisj_s hcov_s hedge_s; rwa [hXcard, hYcard] at this
    have hcr4_X : ∑ v ∈ X, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4 * X.card := by
      calc _ ≤ ∑ _v ∈ X, 4 := Finset.sum_le_sum (fun v hv => hdeg4 v (Finset.mem_union_left _ hv))
        _ = 4 * X.card := by simp [Nat.mul_comm]
    have hcr4_Y : ∑ v ∈ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4 * Y.card := by
      calc _ ≤ ∑ _v ∈ Y, 4 := Finset.sum_le_sum (fun v hv => hdeg4 v (Finset.mem_union_right _ hv))
        _ = 4 * Y.card := by simp [Nat.mul_comm]
    by_cases hbase : X.card ≤ 2 ∨ Y.card ≤ 2 ∨ (X.card = 3 ∧ Y.card = 3)
    · left
      have hfb := eBase11_base ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ hbase
      change X.card * Y.card ≤ eBase11 X.card Y.card at hfb; omega
    · push Not at hbase
      rcases hbase with ⟨hX3, hY3, hnot33⟩
      have hebX := eBase11_peelX ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
      have hebY := eBase11_peelY ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
      change eBase11 (X.card - 1) Y.card + (Y.card + 1) / 2 ≤ eBase11 X.card Y.card at hebX
      change eBase11 X.card (Y.card - 1) + (X.card + 1) / 2 ≤ eBase11 X.card Y.card at hebY
      by_cases hLowX : ∃ x ∈ X, (Y.filter (G.Adj x)).card ≤ (Y.card + 1) / 2
      · obtain ⟨x, hxX, hxdeg⟩ := hLowX
        let X' := X.erase x
        have hX'c : X'.card = X.card - 1 := Finset.card_erase_of_mem hxX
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
          · rintro ⟨⟨_, huX⟩ | huY, hadj⟩; · exact False.elim (hXind x hxX u huX hadj)
            · exact ⟨huY, hadj⟩
          · rintro ⟨huY, hadj⟩; exact ⟨Or.inr huY, hadj⟩
        have hedge_step : (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card =
            (G.induce ((X' ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card + (Y.filter (G.Adj x)).card := by
          rw [hXY_eq, card_edgeFinset_induce_insert G (X' ∪ Y) x hxNotXY', hfilt_eq]
        have hcr_step : ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card =
            (Finset.univ.filter (fun i : Fin 11 => G.Adj x (f i))).card +
            ∑ v ∈ X' ∪ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card := by
          rw [hXY_eq, Finset.sum_insert hxNotXY']
        have hih := ih (X'.card + Y.card) (by omega) X' Y rfl (by omega) hY13
          (Disjoint.mono_left (Finset.erase_subset _ _) hdisj)
          (fun u hu v hv => hXind u (Finset.erase_subset _ _ hu) v (Finset.erase_subset _ _ hv)) hYind
          (fun v hv => hdisjF v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
          (fun v hv => hdeg4 v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
        rw [hX'c] at hih
        rcases hih with hbase_ih | hcore_ih
        · left; rw [hedge_step]; omega
        · by_cases hpos : 0 < ecCore11 (X.card - 1) Y.card
          · right
            have hecX := ecCore11_peelX ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2) hpos
            change ecCore11 (X.card - 1) Y.card + (Y.card + 1) / 2 + 4 ≤ ecCore11 X.card Y.card at hecX
            have hdx4 := hdeg4 x (Finset.mem_union_left _ hxX)
            rw [hedge_step, hcr_step]; omega
          · left; rw [hedge_step]; omega
      · by_cases hLowY : ∃ y ∈ Y, (X.filter (G.Adj y)).card ≤ (X.card + 1) / 2
        · obtain ⟨y, hyY, hydeg⟩ := hLowY
          let Y' := Y.erase y
          have hY'c : Y'.card = Y.card - 1 := Finset.card_erase_of_mem hyY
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
            · rintro ⟨huX | ⟨_, huY⟩, hadj⟩; · exact ⟨huX, hadj⟩
              · exact False.elim (hYind y hyY u huY hadj)
            · rintro ⟨huX, hadj⟩; exact ⟨Or.inl huX, hadj⟩
          have hedge_step : (G.induce ((X ∪ Y : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card =
              (G.induce ((X ∪ Y' : Finset (Fin 33)) : Set (Fin 33))).edgeFinset.card + (X.filter (G.Adj y)).card := by
            rw [hXY_eq, card_edgeFinset_induce_insert G (X ∪ Y') y hyNotXY', hfilt_eq]
          have hcr_step : ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card =
              (Finset.univ.filter (fun i : Fin 11 => G.Adj y (f i))).card +
              ∑ v ∈ X ∪ Y', (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card := by
            rw [hXY_eq, Finset.sum_insert hyNotXY']
          have hih := ih (X.card + Y'.card) (by omega) X Y' rfl hX13 (by omega)
            (Disjoint.mono_right (Finset.erase_subset _ _) hdisj) hXind
            (fun u hu v hv => hYind u (Finset.erase_subset _ _ hu) v (Finset.erase_subset _ _ hv))
            (fun v hv => hdisjF v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
            (fun v hv => hdeg4 v (by rw [hXY_eq]; exact Finset.mem_insert_of_mem hv))
          rw [hY'c] at hih
          rcases hih with hbase_ih | hcore_ih
          · left; rw [hedge_step]; omega
          · by_cases hpos : 0 < ecCore11 X.card (Y.card - 1)
            · right
              have hecY := ecCore11_peelY ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2) hpos
              change ecCore11 X.card (Y.card - 1) + (X.card + 1) / 2 + 4 ≤ ecCore11 X.card Y.card at hecY
              have hdy4 := hdeg4 y (Finset.mem_union_right _ hyY)
              rw [hedge_step, hcr_step]; omega
            · left; rw [hedge_step]; omega
        · right
          push Not at hLowX hLowY
          have hdegXs : ∀ x ∈ Xs, (Ys.card + 1) / 2 + 1 ≤ H.degree x := by
            intro x hx; have hxX : x.1 ∈ X := (Finset.mem_filter.mp hx).2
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
            intro y hy; have hyY : y.1 ∈ Y := (Finset.mem_filter.mp hy).2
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
          have hcr_split : ∑ v ∈ X ∪ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card =
              (∑ v ∈ X, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card) +
              (∑ v ∈ Y, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card) := Finset.sum_union hdisj
          have hfD := ecCore11_dfly ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega) (fun h => hnot33 h.1 h.2)
          change (if X.card = 3 then 3 * Y.card + 12 + 2 * Y.card
                  else if Y.card = 3 then X.card * 3 + 2 * X.card + 12
                  else if 10 ≤ X.card ∨ 10 ≤ Y.card then X.card * Y.card + X.card + Y.card + max X.card Y.card
                  else X.card * Y.card + 2 * X.card + 2 * Y.card) ≤ ecCore11 X.card Y.card at hfD
          by_cases hXY_le : X.card ≤ Y.card
          · let B : Bipartition H := ⟨Xs, Ys, hdisj_s, hcov_s, hedge_s⟩
            obtain ⟨hXX, hXYp, _, hYY⟩ := asym_dfly_bipanconnected B (by dsimp [B]; omega) (by dsimp [B]; omega) hdegXs hdegYs
            have hpathsY : ∀ u (hu : u ∈ Y), ∀ v (hv : v ∈ Y), u ≠ v →
                HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_right _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 2 ∧
                HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_right _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 4 ∧
                HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_right _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 6 := by
              intro u hu v hv huv
              let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_right _ hu⟩
              let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_right _ hv⟩
              have hus : us ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
              have hvs : vs ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
              have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
              exact ⟨hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                     hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                     hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
            have hsumY := sum_deg_C11_le_two_mul h9 f Y (by omega) (fun v hv => hdisjF v (Finset.mem_union_right _ hv))
              (fun v hv => hdeg4 v (Finset.mem_union_right _ hv)) hpathsY
            by_cases hXeq3 : X.card = 3
            · rw [hcr_split]; rw [hXeq3] at heH_le hcr4_X hfD ⊢; simp only [↓reduceIte] at hfD; omega
            · have hpathsX : ∀ u (hu : u ∈ X), ∀ v (hv : v ∈ X), u ≠ v →
                  HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_left _ hv)⟩ 2 ∧
                  HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_left _ hv)⟩ 4 ∧
                  HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_left _ hv)⟩ 6 := by
                intro u hu v hv huv
                let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_left _ hu⟩
                let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_left _ hv⟩
                have hus : us ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
                have hvs : vs ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
                exact ⟨hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                       hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                       hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
              have hsumX := sum_deg_C11_le_two_mul h9 f X (by omega) (fun v hv => hdisjF v (Finset.mem_union_left _ hv))
                (fun v hv => hdeg4 v (Finset.mem_union_left _ hv)) hpathsX
              simp only [hXeq3, show Y.card ≠ 3 by omega, ↓reduceIte] at hfD
              by_cases hge10 : 10 ≤ X.card ∨ 10 ≤ Y.card
              · rw [if_pos hge10] at hfD
                have hpathsXY : ∀ u (hu : u ∈ X), ∀ v (hv : v ∈ Y),
                    HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 3 ∧
                    HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 5 ∧
                    HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 7 := by
                  intro u hu v hv
                  let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_left _ hu⟩
                  let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_right _ hv⟩
                  have hus : us ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
                  have hvs : vs ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                  exact ⟨hasPath_induce_mono hXY_sub (hXYp us hus vs hvs 3 (by omega) (by dsimp [B]; omega) rfl),
                         hasPath_induce_mono hXY_sub (hXYp us hus vs hvs 5 (by omega) (by dsimp [B]; omega) rfl),
                         hasPath_induce_mono hXY_sub (hXYp us hus vs hvs 7 (by omega) (by dsimp [B]; omega) rfl)⟩
                have h10 := core_cross_C11_ge10 h9 hAlpha f X Y (by omega) (by omega) hge10 hXind hYind
                  (fun u hu => hdisjF u (Finset.mem_union_left _ hu)) (fun v hv => hdisjF v (Finset.mem_union_right _ hv))
                  (fun u hu => hdeg4 u (Finset.mem_union_left _ hu)) (fun v hv => hdeg4 v (Finset.mem_union_right _ hv))
                  hpathsX hpathsY hpathsXY
                rw [hcr_split]; omega
              · rw [if_neg hge10] at hfD; rw [hcr_split]; omega
          · let B : Bipartition H := ⟨Ys, Xs, hdisj_s.symm, by rw [Finset.union_comm]; exact hcov_s,
              fun u v huv => (hedge_s u v huv).symm⟩
            obtain ⟨hYY, hYXp, _, hXX⟩ := asym_dfly_bipanconnected B (by dsimp [B]; omega) (by dsimp [B]; omega) hdegYs hdegXs
            have hpathsX : ∀ u (hu : u ∈ X), ∀ v (hv : v ∈ X), u ≠ v →
                HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_left _ hv)⟩ 2 ∧
                HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_left _ hv)⟩ 4 ∧
                HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_left _ hv)⟩ 6 := by
              intro u hu v hv huv
              let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_left _ hu⟩
              let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_left _ hv⟩
              have hus : us ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
              have hvs : vs ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
              have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
              exact ⟨hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                     hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                     hasPath_induce_mono hXY_sub (hXX us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
            have hsumX := sum_deg_C11_le_two_mul h9 f X (by omega) (fun v hv => hdisjF v (Finset.mem_union_left _ hv))
              (fun v hv => hdeg4 v (Finset.mem_union_left _ hv)) hpathsX
            by_cases hYeq3 : Y.card = 3
            · rw [hcr_split]; rw [hYeq3] at heH_le hcr4_Y hfD ⊢; simp only [show X.card ≠ 3 by omega, ↓reduceIte] at hfD; omega
            · have hpathsY : ∀ u (hu : u ∈ Y), ∀ v (hv : v ∈ Y), u ≠ v →
                  HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_right _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 2 ∧
                  HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_right _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 4 ∧
                  HasPath (G.induce (Set.range f)ᶜ) ⟨u, hdisjF u (Finset.mem_union_right _ hu)⟩ ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ 6 := by
                intro u hu v hv huv
                let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_right _ hu⟩
                let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_right _ hv⟩
                have hus : us ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
                have hvs : vs ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                have hne : us ≠ vs := fun h => huv (congrArg Subtype.val h)
                exact ⟨hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 2 (by omega) (by dsimp [B]; omega) rfl),
                       hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 4 (by omega) (by dsimp [B]; omega) rfl),
                       hasPath_induce_mono hXY_sub (hYY us hus vs hvs hne 6 (by omega) (by dsimp [B]; omega) rfl)⟩
              have hsumY := sum_deg_C11_le_two_mul h9 f Y (by omega) (fun v hv => hdisjF v (Finset.mem_union_right _ hv))
                (fun v hv => hdeg4 v (Finset.mem_union_right _ hv)) hpathsY
              simp only [show X.card ≠ 3 by omega, hYeq3, ↓reduceIte] at hfD
              by_cases hge10 : 10 ≤ X.card ∨ 10 ≤ Y.card
              · rw [if_pos hge10] at hfD
                have hpathsYX : ∀ v (hv : v ∈ Y), ∀ u (hu : u ∈ X),
                    HasPath (G.induce (Set.range f)ᶜ) ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ 3 ∧
                    HasPath (G.induce (Set.range f)ᶜ) ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ 5 ∧
                    HasPath (G.induce (Set.range f)ᶜ) ⟨v, hdisjF v (Finset.mem_union_right _ hv)⟩ ⟨u, hdisjF u (Finset.mem_union_left _ hu)⟩ 7 := by
                  intro v hv u hu
                  let vs : ↑(XY : Set (Fin 33)) := ⟨v, Finset.mem_union_right _ hv⟩
                  let us : ↑(XY : Set (Fin 33)) := ⟨u, Finset.mem_union_left _ hu⟩
                  have hvs : vs ∈ B.X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                  have hus : us ∈ B.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
                  exact ⟨hasPath_induce_mono hXY_sub (hYXp vs hvs us hus 3 (by omega) (by dsimp [B]; omega) rfl),
                         hasPath_induce_mono hXY_sub (hYXp vs hvs us hus 5 (by omega) (by dsimp [B]; omega) rfl),
                         hasPath_induce_mono hXY_sub (hYXp vs hvs us hus 7 (by omega) (by dsimp [B]; omega) rfl)⟩
                have h10 := core_cross_C11_ge10 h9 hAlpha f Y X (by omega) (by omega) (by rcases hge10 with h | h; exact Or.inr h; exact Or.inl h)
                  hYind hXind (fun v hv => hdisjF v (Finset.mem_union_right _ hv)) (fun u hu => hdisjF u (Finset.mem_union_left _ hu))
                  (fun v hv => hdeg4 v (Finset.mem_union_right _ hv)) (fun u hu => hdeg4 u (Finset.mem_union_left _ hu))
                  hpathsY hpathsX hpathsYX
                rw [hcr_split, max_comm Y.card X.card] at *; omega
              · rw [if_neg hge10] at hfD; rw [hcr_split]; omega
private lemma even_of_cycle_in_bipartite {V : Type*} {H : SimpleGraph V} {c : ℕ}
    (hc3 : 3 ≤ c) (hbip : H.IsBipartite) (hcyc : cycleGraph c ⊑ H) : Even c := by
  rcases Nat.even_or_odd c with he | ⟨m, hm⟩
  · exact he
  · exfalso
    obtain ⟨col⟩ := hbip
    obtain ⟨g⟩ := hcyc
    obtain ⟨c2, rfl⟩ : ∃ c2, c = c2 + 2 := ⟨c - 2, by omega⟩
    have halt : ∀ t : ℕ, (col (g ⟨t % (c2 + 2), Nat.mod_lt _ (by omega)⟩)).val = ((col (g 0)).val + t) % 2 := by
      intro t; induction t with
      | zero => simp; exact (Nat.mod_eq_of_lt (col (g 0)).isLt).symm
      | succ t ih =>
        have hadj : H.Adj (g ⟨t % (c2 + 2), Nat.mod_lt _ (by omega)⟩) (g ⟨(t + 1) % (c2 + 2), Nat.mod_lt _ (by omega)⟩) := by
          apply g.toHom.map_rel'
          show (cycleGraph (c2 + 2)).Adj ⟨t % (c2 + 2), _⟩ ⟨(t + 1) % (c2 + 2), _⟩
          have heq : (⟨(t + 1) % (c2 + 2), Nat.mod_lt _ (by omega)⟩ : Fin (c2 + 2)) =
              ⟨t % (c2 + 2), Nat.mod_lt _ (by omega)⟩ + 1 := by
            apply Fin.ext
            change (t + 1) % (c2 + 2) = (t % (c2 + 2) + 1 % (c2 + 2)) % (c2 + 2)
            rw [Nat.mod_eq_of_lt (by omega : 1 < c2 + 2), Nat.mod_add_mod]
          rw [heq, SimpleGraph.cycleGraph_adj]; right; simp
        have hne : (col (g ⟨t % (c2 + 2), Nat.mod_lt _ (by omega)⟩)).val ≠
            (col (g ⟨(t + 1) % (c2 + 2), Nat.mod_lt _ (by omega)⟩)).val :=
          fun h => col.valid hadj (Fin.ext h)
        have := (col (g ⟨t % (c2 + 2), Nat.mod_lt _ (by omega)⟩)).isLt
        have := (col (g ⟨(t + 1) % (c2 + 2), Nat.mod_lt _ (by omega)⟩)).isLt
        omega
    have hc_alt := halt (c2 + 2)
    simp only [Nat.mod_self] at hc_alt
    change (col (g 0)).val = ((col (g 0)).val + (c2 + 2)) % 2 at hc_alt
    have := (col (g 0)).isLt; omega
theorem case1_l11_h1_main :
    ∀ (G : SimpleGraph (Fin 33)),
      ¬ (cycleGraph 9 ⊑ G) →
      (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
      ∀ f : Copy (cycleGraph 11) G,
      ∀ D5 B0 : Finset (Fin 33),
        (∀ v ∈ D5, v ∉ Set.range f ∧ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5) →
        (∀ v ∈ B0, v ∉ Set.range f ∧ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4) →
        (∀ w ∈ B0, (D5.filter (G.Adj w)).card ≤ 1) →
        (∀ w ∈ B0, (D5.filter (G.Adj w)).card = 1 → (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card ≤ 2) →
        (∀ K : ℕ, 8 ≤ K → Even K →
          ∀ g : Copy (cycleGraph K) G, Disjoint (Set.range g) (Set.range f) →
          (∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4) →
          ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4 * K - 16) →
        14 ≤ B0.card → B0.card ≤ (if D5 = ∅ then 22 else 21) →
        (3 ≤ B0.card ∧ ∀ v : (B0 : Set (Fin 33)), ((G.induce (B0 : Set (Fin 33))).induce {u | u ≠ v}).Connected) →
        (G.induce (B0 : Set (Fin 33))).IsBipartite →
        (G.induce (B0 : Set (Fin 33))).edgeFinset.card +
          ∑ v ∈ B0, ((Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card + (D5.filter (G.Adj v)).card) ≤
          if D5 = ∅ then bipBound11_0 B0.card else bipBound11_1 B0.card := by
  intro G h9 hAlpha f D5 B0 hD5 hB0 hD5_1 hD5_2 hCrossEven hB14 hBmax h2c hBip
  obtain ⟨col⟩ := hBip
  let X : Finset (Fin 33) := B0.filter (fun v => if h : v ∈ B0 then col ⟨v, h⟩ = 0 else False)
  let Y : Finset (Fin 33) := B0.filter (fun v => if h : v ∈ B0 then col ⟨v, h⟩ = 1 else False)
  have hdXY : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2; have h1 := (Finset.mem_filter.mp hvY).2
    have hvB : v ∈ B0 := (Finset.mem_filter.mp hvX).1
    simp only [hvB, ↓reduceDIte] at h0 h1; exact absurd (h0.symm.trans h1) (by decide)
  have hXY_eq : X ∪ Y = B0 := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, X, Y]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hvB
      have hc : col ⟨v, hvB⟩ = 0 ∨ col ⟨v, hvB⟩ = 1 := by
        have := (col ⟨v, hvB⟩).isLt; rcases col ⟨v, hvB⟩ with ⟨val, hval⟩
        have : val = 0 ∨ val = 1 := by omega
        rcases this with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      rcases hc with h0 | h1; · exact Or.inl ⟨hvB, by simp [hvB, h0]⟩
      · exact Or.inr ⟨hvB, by simp [hvB, h1]⟩
  have hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huB := (Finset.mem_filter.mp hu).1; have hvB := (Finset.mem_filter.mp hv).1
    have h0u := (Finset.mem_filter.mp hu).2; have h0v := (Finset.mem_filter.mp hv).2
    simp only [huB, ↓reduceDIte] at h0u; simp only [hvB, ↓reduceDIte] at h0v
    exact col.valid (show (G.induce (B0 : Set (Fin 33))).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from huv) (h0u.trans h0v.symm)
  have hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huB := (Finset.mem_filter.mp hu).1; have hvB := (Finset.mem_filter.mp hv).1
    have h1u := (Finset.mem_filter.mp hu).2; have h1v := (Finset.mem_filter.mp hv).2
    simp only [huB, ↓reduceDIte] at h1u; simp only [hvB, ↓reduceDIte] at h1v
    exact col.valid (show (G.induce (B0 : Set (Fin 33))).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from huv) (h1u.trans h1v.symm)
  have hX13 : X.card ≤ 13 := hAlpha X hXind
  have hY13 : Y.card ≤ 13 := hAlpha Y hYind
  have hcard_sum : X.card + Y.card = B0.card := by rw [← Finset.card_union_of_disjoint hdXY, hXY_eq]
  split_ifs with hD5e
  · subst hD5e
    simp only [Finset.filter_empty, Finset.card_empty, Nat.add_zero]
    rw [if_pos rfl] at hBmax
    by_cases hC8 : ∃ K : ℕ, 8 ≤ K ∧ cycleGraph K ⊑ G.induce (B0 : Set (Fin 33))
    · obtain ⟨K, hK8, hcyc⟩ := hC8
      have hKeven : Even K := even_of_cycle_in_bipartite (by omega) ⟨col⟩ hcyc
      obtain ⟨g0⟩ := hcyc
      let g : Copy (cycleGraph K) G :=
        ⟨⟨fun a => (g0 a).1, fun {_ _} hab => g0.toHom.map_rel' hab⟩, fun _ _ h => g0.injective (Subtype.ext h)⟩
      have hg_disj : Disjoint (Set.range g) (Set.range f) := by
        rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ hf; exact (hB0 (g0 a).1 (g0 a).2).1 hf
      have hg_deg4 : ∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4 :=
        fun a => (hB0 (g0 a).1 (g0 a).2).2
      have hcr_g := hCrossEven K hK8 hKeven g hg_disj hg_deg4
      have hginj : Function.Injective (fun a : Fin K => g a) := fun a b h => g.injective h
      let S_g : Finset (Fin 33) := Finset.univ.image (fun a => g a)
      have hSg_sub : S_g ⊆ B0 := by
        intro v hv; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv; exact (g0 a).2
      have hSg_card : S_g.card = K := by
        dsimp only [S_g]; rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
      have hSg_sum : ∑ v ∈ S_g, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card =
          ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card :=
        Finset.sum_image (fun a _ b _ h => hginj h)
      have hcr_B0 : ∑ v ∈ B0, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4 * B0.card - 16 := by
        have hsp := Finset.sum_sdiff hSg_sub (f := fun v => (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card)
        have hrest : ∑ v ∈ B0 \ S_g, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4 * (B0.card - K) := by
          calc _ ≤ ∑ _v ∈ B0 \ S_g, 4 := Finset.sum_le_sum (fun v hv => (hB0 v (Finset.mem_sdiff.mp hv).1).2)
            _ = 4 * (B0 \ S_g).card := by simp [Nat.mul_comm]
            _ = 4 * (B0.card - K) := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSg_sub, hSg_card]
        have hK_le : K ≤ B0.card := by rw [← hSg_card]; exact Finset.card_le_card hSg_sub
        omega
      have hpeel := bip_peel_bound_11_k0 h9 hAlpha f B0.card X Y hcard_sum hX13 hY13 hdXY hXind hYind
        (fun v hv => (hB0 v (hXY_eq ▸ hv)).1) (fun v hv => (hB0 v (hXY_eq ▸ hv)).2)
      rw [hXY_eq] at hpeel
      have hnum := k0_tables_le_bound ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only at hnum; rw [hcard_sum] at hnum
      rcases hpeel with h1 | h2; · omega
      · exact le_trans h2 hnum.2
    · push Not at hC8
      have hno7 : ∀ c : ℕ, 7 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B0 : Set (Fin 33))) := by
        intro c hc7 hcyc
        by_cases hc8 : 8 ≤ c; · exact (hC8 c hc8).false hcyc.some
        · have hc7eq : c = 7 := by omega
          subst hc7eq
          have ⟨r, hr⟩ := even_of_cycle_in_bipartite (by omega) ⟨col⟩ hcyc; omega
      have hcardB : Fintype.card (B0 : Set (Fin 33)) = B0.card := Fintype.card_coe B0
      have h2c' : IsTwoConnected (G.induce (B0 : Set (Fin 33))) := ⟨by rw [hcardB]; exact h2c.1, h2c.2⟩
      have hkop := kopylov_circumference (G.induce (B0 : Set (Fin 33))) h2c' (by omega : 5 ≤ 7) (by rw [hcardB]; omega) hno7
      rw [hcardB] at hkop
      have hcr4 : ∑ v ∈ B0, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4 * B0.card := by
        calc _ ≤ ∑ _v ∈ B0, 4 := Finset.sum_le_sum (fun v hv => (hB0 v hv).2)
          _ = 4 * B0.card := by simp [Nat.mul_comm]
      have hnum := kop7_le_bound ⟨B0.card, by omega⟩ (by dsimp; omega)
      dsimp only at hnum; exact le_trans (Nat.add_le_add hkop hcr4) hnum
  · rw [if_neg hD5e] at hBmax
    have hpeel := bip_peel_bound_11_d5 h9 f D5 hD5 B0.card X Y hcard_sum hX13 hY13 hdXY hXind hYind
      (fun v hv => (hB0 v (hXY_eq ▸ hv)).1) (fun v hv => (hB0 v (hXY_eq ▸ hv)).2)
      (fun v hv => hD5_1 v (hXY_eq ▸ hv)) (fun v hv => hD5_2 v (hXY_eq ▸ hv))
    rw [hXY_eq] at hpeel
    have hnum := fBip11D5_le_bound ⟨X.card, by omega⟩ ⟨Y.card, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at hnum; rw [hcard_sum] at hnum
    exact le_trans hpeel hnum
end N9Case1L11H1


theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := N9Case1L11H1.case1_l11_h1_main
