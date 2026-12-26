import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected
def IsTwoConnectedOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTwoConnected (G.induce (S : Set V))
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
  ·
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
    ·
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
    have hn2 : 2 ≤ Fintype.card V := by omega
    classical
    rcases exists_split_or_twoConn G hn2 with
      ⟨A, B, hcov, hinter, hA1, hAlt, hB1, hBlt, hno⟩ |
      ⟨A, B, c, hcov, hinter, hA2, hAlt, hB2, hBlt, hno⟩ |
      ⟨h2, hadj_all⟩ | h2conn
    ·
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
    ·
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
    ·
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
    ·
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

namespace GraphLib
open SimpleGraph Finset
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
theorem forbidden_shift_sum_le {L r : ℕ} (hr : 3 ≤ r) (hrL : r + 1 ≤ L)
    (A B : Finset ℕ) (hAsub : A ⊆ Finset.range L) (hBsub : B ⊆ Finset.range L)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAind : ∀ x ∈ A, x + 1 ∉ A) (hBind : ∀ y ∈ B, y + 1 ∉ B)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, ¬ (2 ≤ Int.natAbs ((x : ℤ) - y) ∧ Int.natAbs ((x : ℤ) - y) ≤ r)) :
    A.card + B.card ≤ L - r + 2 := by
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
  by_cases hc1 : q0 = p0
  ·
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
  have hp0_lt_q0 : p0 < q0 := by omega
  let Ppre := P.filter (fun x => x < q0)
  have hPpre_ne : Ppre.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0P, hp0_lt_q0⟩⟩
  set a := Ppre.max' hPpre_ne
  have ha_mem : a ∈ Ppre := Finset.max'_mem Ppre hPpre_ne
  have haP : a ∈ P := (Finset.mem_filter.mp ha_mem).1
  have ha_lt : a < q0 := (Finset.mem_filter.mp ha_mem).2
  by_cases hc2 : q0 = a + 1
  ·
    by_cases htail_ok : a + r + 1 ≤ L
    ·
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
    ·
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
  ·
    have hgap : a + r + 1 ≤ q0 := by
      have h1 := (hPQ_forb a haP q0 hq0Q).1 (by omega)
      omega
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
theorem hasPath_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} {L : ℕ} (hp : HasPath (G.induce S) u v L) :
    HasPath G u.val v.val L := by
  obtain ⟨f, hfinj, hf0, hflast, hfadj⟩ := exists_fin_of_hasPath hp
  rw [← hf0, ← hflast]
  exact hasPath_of_fin_adj (fun i => (f i).val) (Subtype.val_injective.comp hfinj) hfadj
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
    have hLmax : HasPath G u v (n - 1) := by
      have := ore_hamilton_connected G (by omega) (fun x y _ _ => by
        have hx := hdeg x; have hy := hdeg y; omega) u v huv
      rwa [hcard] at this
    by_cases hn4 : n = 4
    · intro L hL2_le hL_le
      have hcases : L = 2 ∨ L = 3 := by omega
      rcases hcases with rfl | rfl
      · exact hL2
      · exact hL3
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
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, hk⟩ := heven
    have hk3 : 3 ≤ k := by omega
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
      classical
      by_cases hLeven : Even L
      ·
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
        ·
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
        ·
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
      ·
        have hLodd : Odd L := Nat.not_even_iff_odd.mp hLeven
        obtain ⟨a, haL⟩ := hLodd
        have ha2 : 2 ≤ a := by omega
        let S : Finset V := R.filter (fun z => (NP z).card = a + 1)
        by_cases hSempty : S = ∅
        ·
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
          ·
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
            have hle2 : (G.neighborFinset a' ∩ R).card ≤ 2 := by
              have hsub : G.neighborFinset a' ∩ R ⊆ R.erase a' := by
                intro w hw; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
                exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ha', hRcard] at hc; omega
            omega
          ·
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
        ·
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
          ·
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
            ·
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
            ·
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

namespace GraphLib
open SimpleGraph Finset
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
      ·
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
theorem no_ext_dist3 {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL4 : 4 ≤ L) (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t) (f (t + 1)))
    {v : V} (hv : ∀ t : Fin L, v ≠ f t)
    (hno : ¬ (cycleGraph (L - 1) ⊑ G))
    (i : Fin L) (h1 : G.Adj v (f i)) (h2 : G.Adj v (f (i + 3))) : False := by
  have : NeZero (L - 1) := ⟨by omega⟩
  let q : Fin (L - 1) → V := fun t =>
    if h0 : t.val = 0 then v else f (i + 3 + ⟨t.val - 1, by have := t.isLt; omega⟩)
  apply hno
  apply cycleGraph_of_fin_adj (by omega) q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab with ha0 hb0 hb0'
    · exact Fin.ext (by omega)
    · exact absurd hab (hv _)
    · exact absurd hab.symm (hv _)
    · have h1' := add_left_cancel (hfinj hab)
      have := Fin.mk.inj h1'; exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ L - 1) t
    dsimp only [q]
    by_cases ht0 : t.val = 0
    · have ht1 : (t + 1).val = 1 := by rw [hmod, if_pos (by omega), ht0]
      rw [dif_pos ht0, dif_neg (by omega)]
      have hidx0 : (⟨(t + 1).val - 1, by omega⟩ : Fin L) = 0 := Fin.ext (by dsimp; omega)
      rw [hidx0, add_zero]; exact h2
    · by_cases htl : t.val + 1 < L - 1
      · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos htl]
        rw [dif_neg ht0, dif_neg (by omega)]
        have hstep : i + 3 + ⟨(t + 1).val - 1, by omega⟩ = (i + 3 + ⟨t.val - 1, by omega⟩) + 1 := by
          rw [add_assoc (i + 3)]; congr 1
          have hmL := fin_val_add_one (by omega : 2 ≤ L) (⟨t.val - 1, by omega⟩ : Fin L)
          apply Fin.ext; rw [hmL, if_pos (by dsimp; omega)]; dsimp; omega
        rw [hstep]; exact hfadj _
      · have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg htl]
        rw [dif_neg ht0, dif_pos ht1]
        have hsum : i + 3 + ⟨t.val - 1, by omega⟩ = i := by
          rw [add_assoc]
          have h3 : (3 : Fin L) + ⟨t.val - 1, by omega⟩ = 0 := by
            have h3v : (3 : Fin L).val = 3 := by
              show 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
            apply Fin.ext
            rw [Fin.val_add, h3v, Fin.val_zero]; dsimp
            have : 3 + (t.val - 1) = L := by omega
            rw [this, Nat.mod_self]
          rw [h3, add_zero]
        rw [hsum]; exact h1.symm
theorem no_ext_path_shift {V : Type*} {G : SimpleGraph V} {L p : ℕ} [NeZero L]
    (hL4 : 4 ≤ L) (hp1 : 1 ≤ p) (hpL : p + 3 < L)
    (f : Fin L → V) (hfinj : Function.Injective f)
    (hfadj : ∀ t : Fin L, G.Adj (f t) (f (t + 1)))
    (r : Fin (p + 1) → V) (hrinj : Function.Injective r)
    (hradj : ∀ k : Fin p, G.Adj (r k.castSucc) (r k.succ))
    (hdisj : ∀ k : Fin (p + 1), ∀ t : Fin L, r k ≠ f t)
    (hno : ¬ (cycleGraph (L - 1) ⊑ G))
    (i : Fin L)
    (h1 : G.Adj (r 0) (f i))
    (h2 : G.Adj (r (Fin.last p)) (f (i + ⟨p + 3, hpL⟩))) : False := by
  have : NeZero (L - 1) := ⟨by omega⟩
  let q : Fin (L - 1) → V := fun t =>
    if h : t.val ≤ p then r ⟨t.val, by omega⟩
    else f (i + ⟨p + 3, hpL⟩ + ⟨t.val - (p + 1), by have := t.isLt; omega⟩)
  apply hno
  apply cycleGraph_of_fin_adj (by omega) q
  · intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp only [q] at hab
    split_ifs at hab with ha1 hb1 hb1'
    · exact Fin.ext (Fin.mk.inj (hrinj hab))
    · exact absurd hab (hdisj _ _)
    · exact absurd hab.symm (hdisj _ _)
    · have h1' := add_left_cancel (hfinj hab)
      have := Fin.mk.inj h1'; exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hmod := fin_val_add_one (by omega : 2 ≤ L - 1) t
    dsimp only [q]
    by_cases h1' : t.val + 1 ≤ p
    · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have heq1 : (⟨t.val, by omega⟩ : Fin (p + 1)) = (⟨t.val, by omega⟩ : Fin p).castSucc := rfl
      have heq2 : (⟨(t + 1).val, by omega⟩ : Fin (p + 1)) = (⟨t.val, by omega⟩ : Fin p).succ :=
        Fin.ext (by simp [Fin.succ, ht1])
      rw [heq1, heq2]; exact hradj ⟨t.val, by omega⟩
    · by_cases h2' : t.val = p
      · have ht1 : (t + 1).val = p + 1 := by rw [hmod, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have heq1 : (⟨t.val, by omega⟩ : Fin (p + 1)) = Fin.last p := Fin.ext (by simp [Fin.last, h2'])
        have heq2 : (⟨(t + 1).val - (p + 1), by omega⟩ : Fin L) = 0 := Fin.ext (by dsimp; omega)
        rw [heq1, heq2, add_zero]; exact h2
      · by_cases h3' : t.val + 1 < L - 1
        · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos h3']
          rw [dif_neg (by omega), dif_neg (by omega)]
          have hstep : i + ⟨p + 3, hpL⟩ + ⟨(t + 1).val - (p + 1), by omega⟩ =
              (i + ⟨p + 3, hpL⟩ + ⟨t.val - (p + 1), by omega⟩) + 1 := by
            rw [add_assoc (i + ⟨p + 3, hpL⟩)]; congr 1
            have hmL := fin_val_add_one (by omega : 2 ≤ L) (⟨t.val - (p + 1), by omega⟩ : Fin L)
            apply Fin.ext; rw [hmL, if_pos (by dsimp; omega)]; dsimp; omega
          rw [hstep]; exact hfadj _
        · have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg h3']
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hsum : i + ⟨p + 3, hpL⟩ + ⟨t.val - (p + 1), by omega⟩ = i := by
            rw [add_assoc]
            have h0 : (⟨p + 3, hpL⟩ : Fin L) + ⟨t.val - (p + 1), by omega⟩ = 0 := by
              apply Fin.ext; rw [Fin.val_add, Fin.val_zero]; dsimp
              have : p + 3 + (t.val - (p + 1)) = L := by omega
              rw [this, Nat.mod_self]
            rw [h0, add_zero]
          have h0r : (⟨(t + 1).val, by omega⟩ : Fin (p + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [hsum, h0r]; exact h1.symm
theorem bollobas_cycle_pred :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = m →
      m * m < 4 * G.edgeFinset.card →
      ∀ L : ℕ, 4 ≤ L → cycleGraph L ⊑ G → cycleGraph (L - 1) ⊑ G := by
  intro m
  induction m with
  | zero =>
    intro V _ _ G _ hcard hedges L hL4 hcyc
    have : NeZero L := ⟨by omega⟩
    obtain ⟨f, hfinj, _⟩ := exists_fin_adj_of_cycleGraph (by omega) hcyc
    have := Fintype.card_le_of_injective f hfinj
    simp [hcard] at this; omega
  | succ m ih =>
    intro V _ _ G _ hcard hedges L hL4 hcyc
    classical
    have : NeZero L := ⟨by omega⟩
    obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ L) hcyc
    have hL_le : L ≤ m + 1 := by
      have := Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_fin] at this; omega
    by_cases hHam : L = m + 1
    · by_contra hno
      subst hHam
      have hle := bondy_no_pred_cycle_edges G hcard hL4 hcyc hno
      omega
    have hL_lt : L < m + 1 := by omega
    let Cset : Finset V := Finset.univ.image f
    have hCcard : Cset.card = L := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    let R : Finset V := Finset.univ \ Cset
    set r := R.card
    have hr_eq : r = m + 1 - L := by
      dsimp only [r, R]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hCcard]
    have hr_pos : 1 ≤ r := by omega
    by_cases hlow : ∃ v ∈ R, G.degree v ≤ (m + 1) / 2
    · obtain ⟨v, hvR, hdegv⟩ := hlow
      let S' : Finset V := Finset.univ.erase v
      let G' := G.induce (S' : Set V)
      have hcard' : Fintype.card (S' : Set V) = m := by
        have hcs : Fintype.card (S' : Set V) = S'.card := Fintype.card_coe S'
        rw [hcs]
        dsimp only [S']
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        omega
      have hedges' : m * m < 4 * G'.edgeFinset.card := by
        have her := card_edgeFinset_induce_erase G Finset.univ (Finset.mem_univ v)
        rw [card_edgeFinset_induce_univ, Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree] at her
        change G.edgeFinset.card = G'.edgeFinset.card + G.degree v at her
        set q := (m + 1) / 2
        have hpar : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
        rcases hpar with hev | hodd
        · have hq : m + 1 = 2 * q := by omega
          have h1 : q * q < G.edgeFinset.card := by nlinarith
          have h2 : q * q + 1 ≤ G.edgeFinset.card := by omega
          nlinarith
        · have hq : m + 1 = 2 * q + 1 := by omega
          have h1 : q * q + q < G.edgeFinset.card := by nlinarith
          have h2 : q * q + q + 1 ≤ G.edgeFinset.card := by omega
          nlinarith
      have hvnC : v ∉ Cset := (Finset.mem_sdiff.mp hvR).2
      have hcyc' : cycleGraph L ⊑ G' := by
        refine cycleGraph_of_fin_adj (by omega)
          (fun t => ⟨f t, Finset.mem_erase.mpr ⟨fun h => hvnC (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ t)),
            Finset.mem_univ _⟩⟩) ?_ ?_
        · intro a b hab; exact hfinj (congrArg Subtype.val hab)
        · intro t; exact hfadj t
      have hpred' := ih G' hcard' hedges' L hL4 hcyc'
      have : NeZero (L - 1) := ⟨by omega⟩
      obtain ⟨g, hginj, hgadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ L - 1) hpred'
      exact cycleGraph_of_fin_adj (by omega) (fun t => (g t).1) (Subtype.val_injective.comp hginj) hgadj
    push Not at hlow
    by_contra hno
    let A : V → Finset (Fin L) := fun v => Finset.univ.filter (fun t => G.Adj v (f t))
    have hA_card : ∀ v, (A v).card = (G.neighborFinset v ∩ Cset).card := by
      intro v
      refine Finset.card_bij (fun t _ => f t) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ht.2,
          Finset.mem_image_of_mem f (Finset.mem_univ t)⟩
      · intro t1 _ t2 _ h; exact hfinj h
      · intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image] at hw
        obtain ⟨hadj, t, _, rfl⟩ := hw
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hadj⟩, rfl⟩
    have hdeg_split : ∀ v, G.degree v = (G.neighborFinset v ∩ Cset).card + (G.neighborFinset v ∩ R).card := by
      intro v
      have hu : (G.neighborFinset v ∩ Cset) ∪ (G.neighborFinset v ∩ R) = G.neighborFinset v := by
        ext w; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hwC : w ∈ Cset
          · exact Or.inl ⟨h, hwC⟩
          · exact Or.inr ⟨h, hwC⟩
      have hd : Disjoint (G.neighborFinset v ∩ Cset) (G.neighborFinset v ∩ R) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      calc G.degree v = (G.neighborFinset v).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
        _ = ((G.neighborFinset v ∩ Cset) ∪ (G.neighborFinset v ∩ R)).card := congrArg Finset.card hu.symm
        _ = (G.neighborFinset v ∩ Cset).card + (G.neighborFinset v ∩ R).card := Finset.card_union_of_disjoint hd
    have hA_no3 : ∀ v ∈ R, ∀ t : Fin L, ¬ (t ∈ A v ∧ t + 3 ∈ A v) := by
      intro v hvR t ⟨h1, h2⟩
      rw [Finset.mem_filter] at h1 h2
      have hv : ∀ s : Fin L, v ≠ f s := fun s h =>
        (Finset.mem_sdiff.mp hvR).2 (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ s))
      exact no_ext_dist3 hL4 f hfinj hfadj hv hno t h1.2 h2.2
    have hA_le : ∀ v ∈ R, (A v).card ≤ L / 2 := by
      intro v hvR
      let Ash := (A v).image (· + 3)
      have hcard_sh : Ash.card = (A v).card :=
        Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)
      have hdisj : Disjoint (A v) Ash := by
        rw [Finset.disjoint_right]
        intro x hxAsh hxA
        rw [Finset.mem_image] at hxAsh
        obtain ⟨t, htA, rfl⟩ := hxAsh
        exact hA_no3 v hvR t ⟨htA, hxA⟩
      have hle : (A v ∪ Ash).card ≤ L := by
        have := Finset.card_le_card (Finset.subset_univ (A v ∪ Ash))
        rwa [Finset.card_univ, Fintype.card_fin] at this
      rw [Finset.card_union_of_disjoint hdisj, hcard_sh] at hle; omega
    let H := G.induce (R : Set V)
    have hcardH : Fintype.card (R : Set V) = r := Fintype.card_coe R
    have hdegH_eq : ∀ v : (R : Set V), H.degree v = (G.neighborFinset v.1 ∩ R).card := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw, w.2⟩
      · intro w1 _ w2 _ h; exact Subtype.ext h
      · intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact ⟨⟨w, hw.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1, rfl⟩
    have hdegH_ge : ∀ v : (R : Set V), (m + 1) / 2 + 1 - L / 2 ≤ H.degree v := by
      intro v
      have h1 := hlow v.1 v.2
      have h2 := hA_le v.1 v.2
      have h3 := hA_card v.1
      have h4 := hdeg_split v.1
      rw [hdegH_eq v]; omega
    have hdegH_lt : ∀ v : (R : Set V), H.degree v ≤ r - 1 := by
      intro v
      have hlt := H.degree_lt_card_verts v
      rw [hcardH] at hlt; omega
    have hr3 : 3 ≤ r := by
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have h1 := hdegH_ge ⟨v0, hv0⟩
      have h2 := hdegH_lt ⟨v0, hv0⟩
      omega
    have hdegH_half : ∀ v : (R : Set V), (r + 1) / 2 ≤ H.degree v := by
      intro v; have := hdegH_ge v; omega
    have hdegH_2 : ∀ v : (R : Set V), r + 1 ≤ 2 * H.degree v := by
      intro v; have := hdegH_ge v; omega
    have hH_ham : cycleGraph r ⊑ H := by
      rw [← hcardH]
      apply dirac_hamiltonian H (by omega)
      intro v; have := hdegH_2 v; omega
    have hH_edges : r * r < 4 * H.edgeFinset.card := by
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H
      have hlb : ∑ _v : (R : Set V), (r + 1) ≤ ∑ v : (R : Set V), (2 * H.degree v) :=
        Finset.sum_le_sum (fun v _ => hdegH_2 v)
      rw [Finset.sum_const, Finset.card_univ, hcardH, smul_eq_mul, ← Finset.mul_sum, hsum] at hlb
      nlinarith
    by_cases hLr : L - 1 ≤ r
    · have hcycH := bondy_pancyclic r H hcardH hr3 hH_ham hH_edges (L - 1) (by omega) hLr
      have : NeZero (L - 1) := ⟨by omega⟩
      obtain ⟨g, hginj, hgadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ L - 1) hcycH
      exact hno (cycleGraph_of_fin_adj (by omega) (fun t => (g t).1) (Subtype.val_injective.comp hginj) hgadj)
    have hr_le : r ≤ L - 2 := by omega
    have hL5 : 5 ≤ L := by omega
    have hA_ge : ∀ v ∈ R, (m + 1) / 2 + 1 - (r - 1) ≤ (A v).card := by
      intro v hvR
      have h1 := hlow v hvR
      have h2 := hdegH_lt ⟨v, hvR⟩
      rw [hdegH_eq ⟨v, hvR⟩] at h2
      have h3 := hA_card v
      have h4 := hdeg_split v
      dsimp only at h2
      omega
    have hA_ne : ∀ v ∈ R, (A v).Nonempty := fun v hvR =>
      Finset.card_pos.mp (by have := hA_ge v hvR; omega)
    have hpath_forb : ∀ (u w : (R : Set V)) (p : ℕ) (hp1 : 1 ≤ p) (hpL : p + 3 < L),
        HasPath H u w p → ∀ i : Fin L, ¬ (i ∈ A u.1 ∧ i + ⟨p + 3, hpL⟩ ∈ A w.1) := by
      intro u w p hp1 hpL hp i ⟨hiu, hiw⟩
      obtain ⟨rpath, hrinj, hr0, hrl, hradj⟩ := exists_fin_of_hasPath hp
      rw [Finset.mem_filter] at hiu hiw
      apply no_ext_path_shift hL4 hp1 hpL f hfinj hfadj
        (fun k => (rpath k).1) (Subtype.val_injective.comp hrinj) hradj
        (fun k t h => (Finset.mem_sdiff.mp (rpath k).2).2 (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ t)))
        hno i (by rw [congrArg Subtype.val hr0]; exact hiu.2)
        (by rw [congrArg Subtype.val hrl]; exact hiw.2)
    by_cases hWill : ∀ v : (R : Set V), (r + 1) / 2 + 1 ≤ H.degree v
    ·
      have hr4 : 4 ≤ r := by
        obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        have h1 := hWill ⟨u0, hu0⟩; have h2 := hdegH_lt ⟨u0, hu0⟩; omega
      have hpan := williamson_panconnected r H hcardH hr4 hWill
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      let u : (R : Set V) := ⟨u0, hu0⟩
      have hdu : 1 ≤ (H.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hWill u; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset u).card)
      have huw : H.Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      have huw_ne : u ≠ w := H.ne_of_adj huw
      have hpath_all : ∀ p : ℕ, 1 ≤ p → p ≤ r - 1 → HasPath H u w p := by
        intro p hp1 hpr
        by_cases hp1_eq : p = 1
        · subst hp1_eq
          refine hasPath_of_fin_adj (![u, w]) ?_ ?_
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
            · exact absurd hab huw_ne
            · exact absurd hab.symm huw_ne
          · intro i; fin_cases i; exact huw
        · exact hpan u w huw_ne p (by omega) hpr
      set pmax := min (r - 1) (L - 4)
      have hpmax1 : 1 ≤ pmax := by omega
      let B0 : Finset (Fin L) := (A u.1).image (· + ⟨4, by omega⟩)
      have hB0_card : B0.card = (A u.1).card :=
        Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)
      have hB0_ne : B0.Nonempty := (hA_ne u.1 u.2).image _
      let U : Finset (Fin L) := Finset.univ.filter
        (fun y => ∃ s : ℕ, s < pmax ∧ y - ⟨s % L, Nat.mod_lt s (by omega)⟩ ∈ B0)
      have hdisj_Uw : Disjoint U (A w.1) := by
        rw [Finset.disjoint_left]
        intro y hyU hyw
        rw [Finset.mem_filter] at hyU
        obtain ⟨_, s, hs, hyB0⟩ := hyU
        rw [Finset.mem_image] at hyB0
        obtain ⟨i, hiA, hiEq⟩ := hyB0
        have hp_le : s + 1 ≤ r - 1 := by omega
        have hpL : (s + 1) + 3 < L := by omega
        have hy_eq : y = i + ⟨(s + 1) + 3, hpL⟩ := by
          have h1 := eq_add_of_sub_eq hiEq.symm
          rw [h1, add_assoc]; congr 1
          have hmod_s : (⟨s % L, Nat.mod_lt s (by omega)⟩ : Fin L) = ⟨s, by omega⟩ :=
            Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
          rw [hmod_s]
          apply Fin.ext
          rw [Fin.val_add]; dsimp
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact hpath_forb u w (s + 1) (by omega) hpL (hpath_all (s + 1) (by omega) hp_le) i
          ⟨hiA, hy_eq ▸ hyw⟩
      have hU_ge : min L (B0.card + pmax - 1) ≤ U.card :=
        card_shift_union_ge (by omega : 2 ≤ L) B0 hB0_ne pmax hpmax1
      have hsum_le : U.card + (A w.1).card ≤ L := by
        rw [← Finset.card_union_of_disjoint hdisj_Uw]
        have := Finset.card_le_card (Finset.subset_univ (U ∪ A w.1))
        rwa [Finset.card_univ, Fintype.card_fin] at this
      have hAu_ge := hA_ge u.1 u.2
      have hAw_ge := hA_ge w.1 w.2
      omega
    ·
      push Not at hWill
      obtain ⟨v, hv_deg⟩ := hWill
      have hdeg_v_lo := hdegH_ge v
      have hdeg_v_eq : H.degree v = (r + 1) / 2 := by omega
      have hAv_eq : (A v.1).card = L / 2 := by
        have h1 := hlow v.1 v.2; have h2 := hA_le v.1 v.2
        have h3 := hA_card v.1; have h4 := hdeg_split v.1
        rw [hdegH_eq v] at hdeg_v_eq; omega
      have hL_even : L % 2 = 0 := by
        have h1 := hlow v.1 v.2; have h2 := hdegH_eq v; omega
      have hL6 : 6 ≤ L := by omega
      have hAv_iff : ∀ t : Fin L, t ∈ A v.1 ↔ t + 3 ∉ A v.1 := by
        let Ash := (A v.1).image (· + 3)
        have hcard_sh : Ash.card = (A v.1).card :=
          Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)
        have hdisj : Disjoint (A v.1) Ash := by
          rw [Finset.disjoint_right]; intro x hxAsh hxA
          rw [Finset.mem_image] at hxAsh; obtain ⟨t, htA, rfl⟩ := hxAsh
          exact hA_no3 v.1 v.2 t ⟨htA, hxA⟩
        have huniv : A v.1 ∪ Ash = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_union_of_disjoint hdisj, hcard_sh, Fintype.card_fin]; omega
        intro t
        constructor
        · intro ht ht3; exact hA_no3 v.1 v.2 t ⟨ht, ht3⟩
        · intro ht3
          have hmem : t + 3 ∈ A v.1 ∪ Ash := by rw [huniv]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd h ht3
          · rw [Finset.mem_image] at h
            obtain ⟨t', ht'A, ht'eq⟩ := h
            have : t' = t := add_right_cancel ht'eq
            exact this ▸ ht'A
      have hdv_pos : 0 < (H.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdv_pos
      have hvw : H.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      have hvw_ne : v ≠ w := H.ne_of_adj hvw
      have hcn_pos : 0 < (H.neighborFinset v ∩ H.neighborFinset w).card := by
        have hu := Finset.card_union_add_card_inter (H.neighborFinset v) (H.neighborFinset w)
        have hle : (H.neighborFinset v ∪ H.neighborFinset w).card ≤ r := by
          have := Finset.card_le_card (Finset.subset_univ (H.neighborFinset v ∪ H.neighborFinset w))
          rwa [Finset.card_univ, hcardH] at this
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hu
        have hdw := hdegH_half w; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcn_pos
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz
      have hzv_ne : z ≠ v := (H.ne_of_adj hz.1).symm
      have hzw_ne : z ≠ w := (H.ne_of_adj hz.2).symm
      have hp1_vw : HasPath H w v 1 := by
        refine hasPath_of_fin_adj (![w, v]) ?_ ?_
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
          · exact absurd hab hvw_ne.symm
          · exact absurd hab hvw_ne
        · intro i; fin_cases i; exact hvw.symm
      have hp2_vw : HasPath H v w 2 := by
        refine hasPath_of_fin_adj (![v, z, w]) ?_ ?_
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
          · exact absurd hab hzv_ne.symm
          · exact absurd hab hvw_ne
          · exact absurd hab hzv_ne
          · exact absurd hab hzw_ne
          · exact absurd hab hvw_ne.symm
          · exact absurd hab hzw_ne.symm
        · intro i; fin_cases i
          · exact hz.1
          · exact hz.2.symm
      obtain ⟨x, hxAw⟩ := hA_ne w.1 w.2
      have h4_out : x + 4 ∉ A v.1 := by
        intro h4
        have heq : (⟨1 + 3, by omega⟩ : Fin L) = 4 := by
          apply Fin.ext; dsimp; show 4 = 4 % L; exact (Nat.mod_eq_of_lt (by omega)).symm
        exact hpath_forb w v 1 le_rfl (by omega) hp1_vw x ⟨hxAw, by rw [heq]; exact h4⟩
      have hx1_in : x + 1 ∈ A v.1 := by
        rw [hAv_iff]
        have : x + 1 + 3 = x + 4 := by
          rw [add_assoc]; congr 1
          apply Fin.ext; rw [Fin.val_add]
          have h1v : (1 : Fin L).val = 1 := by show 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
          have h3v : (3 : Fin L).val = 3 := by show 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
          have h4v : (4 : Fin L).val = 4 := by show 4 % L = 4; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, h3v, h4v, Nat.mod_eq_of_lt (by omega)]
        rw [this]; exact h4_out
      have h5_out : x - 5 ∉ A v.1 := by
        intro h5
        have heq : (x - 5) + ⟨2 + 3, by omega⟩ = x := by
          have h5e : (⟨2 + 3, by omega⟩ : Fin L) = 5 := by
            apply Fin.ext; dsimp; show 5 = 5 % L; exact (Nat.mod_eq_of_lt (by omega)).symm
          rw [h5e]; abel
        exact hpath_forb v w 2 (by omega) (by omega) hp2_vw (x - 5) ⟨h5, by rw [heq]; exact hxAw⟩
      have hx2_in : x - 2 ∈ A v.1 := by
        by_contra hnot
        have hnot3 : (x - 5) + 3 ∉ A v.1 := by
          have : (x - 5) + 3 = x - 2 := by
            have h5eq : (5 : Fin L) = 2 + 3 := by
              apply Fin.ext; rw [Fin.val_add]
              have h2v : (2 : Fin L).val = 2 := by show 2 % L = 2; exact Nat.mod_eq_of_lt (by omega)
              have h3v : (3 : Fin L).val = 3 := by show 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
              have h5v : (5 : Fin L).val = 5 := by show 5 % L = 5; exact Nat.mod_eq_of_lt (by omega)
              rw [h2v, h3v, h5v, Nat.mod_eq_of_lt (by omega)]
            rw [h5eq]; abel
          rw [this]; exact hnot
        exact h5_out ((hAv_iff (x - 5)).mpr hnot3)
      have hsum : (x - 2) + 3 = x + 1 := by
        have h3eq : (3 : Fin L) = 2 + 1 := by
          apply Fin.ext; rw [Fin.val_add]
          have h1v : (1 : Fin L).val = 1 := by show 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
          have h2v : (2 : Fin L).val = 2 := by show 2 % L = 2; exact Nat.mod_eq_of_lt (by omega)
          have h3v : (3 : Fin L).val = 3 := by show 3 % L = 3; exact Nat.mod_eq_of_lt (by omega)
          rw [h1v, h2v, h3v, Nat.mod_eq_of_lt (by omega)]
        rw [h3eq]; abel
      exact hA_no3 v.1 v.2 (x - 2) ⟨hx2_in, hsum ▸ hx1_in⟩
theorem bollobas_weakly_pancyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedges : Fintype.card V * Fintype.card V < 4 * G.edgeFinset.card)
    {L0 : ℕ} (hcyc : cycleGraph L0 ⊑ G) :
    ∀ c : ℕ, 3 ≤ c → c ≤ L0 → cycleGraph c ⊑ G := by
  intro c hc3 hcL0
  suffices ∀ d : ℕ, ∀ L : ℕ, c ≤ L → L - c ≤ d → cycleGraph L ⊑ G → cycleGraph c ⊑ G by
    exact this (L0 - c) L0 hcL0 le_rfl hcyc
  intro d
  induction d with
  | zero =>
    intro L h1 h2 hL
    have : L = c := by omega
    exact this ▸ hL
  | succ d ih =>
    intro L h1 h2 hL
    by_cases hEq : L = c
    · exact hEq ▸ hL
    · have hL4 : 4 ≤ L := by omega
      have hpred := bollobas_cycle_pred (Fintype.card V) G rfl hedges L hL4 hL
      exact ih (L - 1) (by omega) (by omega) hpred
theorem bollobas_kopylov_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    {k : ℕ} (hk5 : 5 ≤ k) (hkn : k ≤ Fintype.card V)
    (hno : ¬ (cycleGraph k ⊑ G)) :
    G.edgeFinset.card ≤
      max (Fintype.card V * Fintype.card V / 4)
        (max (kopFn (Fintype.card V) k 2) (kopFn (Fintype.card V) k ((k - 1) / 2))) := by
  by_cases hdense : Fintype.card V * Fintype.card V < 4 * G.edgeFinset.card
  · have hno_ge : ∀ c, k ≤ c → ¬ (cycleGraph c ⊑ G) := fun c hck hc =>
      hno (bollobas_weakly_pancyclic G hdense hc k (by omega) hck)
    exact le_trans (kopylov_circumference G h2c hk5 hkn hno_ge) (le_max_right _ _)
  · exact le_trans (by omega : G.edgeFinset.card ≤ Fintype.card V * Fintype.card V / 4) (le_max_left _ _)
theorem bondy_no_pred_cycle_nonbip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn4 : 4 ≤ n)
    (hnb : ¬ G.IsBipartite)
    (hc : cycleGraph n ⊑ G)
    (hno : ¬ (cycleGraph (n - 1) ⊑ G)) :
    4 * G.edgeFinset.card < n * n := by
  have hle := bondy_no_pred_cycle_edges G hcard hn4 hc hno
  by_contra hge
  have heq : 4 * G.edgeFinset.card = n * n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, hfinj, hfadj⟩ := exists_fin_adj_of_cycleGraph (by omega : 3 ≤ n) hc
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  have hforb : ∀ i j : Fin n, ¬ (G.Adj (f i) (f j) ∧ G.Adj (f (i + 1)) (f (j + 2))) := by
    intro i j ⟨h1, h2⟩
    have : NeZero (n - 1) := ⟨by omega⟩
    let g : Fin n → V := fun t => f (t + i)
    have hginj : Function.Injective g := fun a b hab => add_right_cancel (hfinj hab)
    have hgadj : ∀ t : Fin n, G.Adj (g t) (g (t + 1)) := fun t => by
      dsimp only [g]
      have hti : t + 1 + i = (t + i) + 1 := by abel
      rw [hti]; exact hfadj (t + i)
    set d := (j - i).val
    have hd_lt : d < n := (j - i).isLt
    have h1' : G.Adj (g 0) (g ⟨d, hd_lt⟩) := by
      dsimp only [g, d]; rw [zero_add]
      have : (⟨(j - i).val, hd_lt⟩ : Fin n) + i = j := by
        have hmk : (⟨(j - i).val, hd_lt⟩ : Fin n) = j - i := Fin.ext rfl
        rw [hmk, sub_add_cancel]
      rw [this]; exact h1
    have h2' : G.Adj (g 1) (g (⟨d, hd_lt⟩ + 2)) := by
      dsimp only [g, d]; convert h2 using 2
      · rw [add_comm]
      · have : (⟨(j - i).val, hd_lt⟩ : Fin n) = j - i := Fin.ext rfl
        rw [this]; abel
    have hskip : ∀ s : Fin n, ¬ G.Adj (g (s - 1)) (g (s + 1)) := by
      intro s hs
      apply hno
      let q : Fin (n - 1) → V := fun t => g (s + 1 + ⟨t.val, by have := t.isLt; omega⟩)
      apply cycleGraph_of_fin_adj (by omega) q
      · intro a b hab; exact Fin.ext (Fin.mk.inj (add_left_cancel (hginj hab)))
      · intro t; have ht := t.isLt; have hmod := fin_val_add_one (by omega : 2 ≤ n - 1) t
        dsimp only [q]
        by_cases hlt : t.val + 1 < n - 1
        · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos hlt]
          have hstep : s + 1 + ⟨(t + 1).val, by omega⟩ = (s + 1 + ⟨t.val, by omega⟩) + 1 := by
            rw [add_assoc (s + 1)]; congr 1
            have hm := fin_val_add_one (by omega : 2 ≤ n) (⟨t.val, by omega⟩ : Fin n)
            apply Fin.ext; rw [hm, if_pos (by dsimp; omega)]; dsimp; omega
          rw [hstep]; exact hgadj _
        · have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg hlt]
          have hlast : s + 1 + ⟨t.val, by omega⟩ = s - 1 := by
            rw [add_assoc]
            have hsum : (1 : Fin n) + ⟨t.val, by omega⟩ = -1 := by
              rw [eq_neg_iff_add_eq_zero, add_assoc, add_comm (⟨t.val, by omega⟩ : Fin n) 1, ← add_assoc]
              have h2v : ((1 : Fin n) + 1).val = 2 := by
                have h1v : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
                have hm := fin_val_add_one (by omega : 2 ≤ n) (1 : Fin n)
                rw [hm, if_pos (by omega), h1v]
              apply Fin.ext; rw [Fin.val_add, h2v, Fin.val_zero]; dsimp
              have : 2 + t.val = n := by omega
              rw [this, Nat.mod_self]
            rw [hsum]; abel
          have h0 : (⟨(t + 1).val, by omega⟩ : Fin n) = 0 := Fin.ext (by dsimp; omega)
          rw [hlast, h0, add_zero]; exact hs
    have hd0 : d ≠ 0 := fun h => by
      have : (⟨d, hd_lt⟩ : Fin n) = 0 := Fin.ext h
      rw [this] at h1'; exact G.ne_of_adj h1' rfl
    have h1v : (1 : Fin n).val = 1 := by show 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    have h2v : (2 : Fin n).val = 2 := by show 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
    have h3v : (3 : Fin n).val = 3 := by show 3 % n = 3; exact Nat.mod_eq_of_lt (by omega)
    have h2m1 : (2 : Fin n) - 1 = 1 := by
      rw [sub_eq_iff_eq_add]; apply Fin.ext; rw [Fin.val_add, h1v, h2v, Nat.mod_eq_of_lt (by omega)]
    have h2p1 : (2 : Fin n) + 1 = 3 := by
      apply Fin.ext; rw [Fin.val_add, h1v, h2v, h3v, Nat.mod_eq_of_lt (by omega)]
    have hd1 : d ≠ 1 := fun h => by
      have heq : (⟨d, hd_lt⟩ : Fin n) + 2 = 3 := by
        apply Fin.ext; rw [Fin.val_add, h2v, h3v]; dsimp; rw [h, Nat.mod_eq_of_lt (by omega)]
      rw [heq] at h2'
      exact hskip 2 (by rw [h2m1, h2p1]; exact h2')
    have hd_nm1 : d ≠ n - 1 := fun h => by
      have heq : (⟨d, hd_lt⟩ : Fin n) + 2 = 1 := by
        apply Fin.ext; rw [Fin.val_add, h1v, h2v]; dsimp; rw [h]
        have : n - 1 + 2 = n + 1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [heq] at h2'; exact G.ne_of_adj h2' rfl
    have hd_nm2 : d ≠ n - 2 := fun h => by
      have heq : (⟨d, hd_lt⟩ : Fin n) = (-1 : Fin n) - 1 := by
        apply add_right_cancel (b := (2 : Fin n))
        have hL : (⟨d, hd_lt⟩ : Fin n) + 2 = 0 := by
          apply Fin.ext; rw [Fin.val_add, h2v, Fin.val_zero]; dsimp; rw [h]
          have : n - 2 + 2 = n := by omega
          rw [this, Nat.mod_self]
        have hR : ((-1 : Fin n) - 1) + 2 = 0 := by
          have : (2 : Fin n) = 1 + 1 := by
            apply Fin.ext; rw [Fin.val_add, h1v, h2v, Nat.mod_eq_of_lt (by omega)]
          rw [this]; abel
        rw [hL, hR]
      rw [heq] at h1'
      have h0eq : ((-1 : Fin n) + 1) = 0 := by abel
      exact hskip (-1) (by rw [h0eq]; exact h1'.symm)
    apply hno
    let q : Fin (n - 1) → V := fun t =>
      if h0 : t.val = 0 then g 0
      else if h1 : t.val ≤ d then g ⟨d + 1 - t.val, by omega⟩
      else g ⟨t.val + 1, by have := t.isLt; omega⟩
    apply cycleGraph_of_fin_adj (by omega) q
    · intro a b hab; have ha := a.isLt; have hb := b.isLt; dsimp only [q] at hab
      split_ifs at hab
      all_goals try exact Fin.ext (by omega)
      all_goals try (have h0v := congrArg Fin.val (hginj hab); rw [Fin.val_zero] at h0v; dsimp at h0v; omega)
      all_goals (have := Fin.mk.inj (hginj hab); exact Fin.ext (by omega))
    · intro t; have ht := t.isLt; have hmod := fin_val_add_one (by omega : 2 ≤ n - 1) t
      dsimp only [q]
      by_cases ht0 : t.val = 0
      · have ht1 : (t + 1).val = 1 := by rw [hmod, if_pos (by omega), ht0]
        rw [dif_pos ht0, dif_neg (by omega), dif_pos (by omega)]
        have : (⟨d + 1 - (t + 1).val, by omega⟩ : Fin n) = ⟨d, hd_lt⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact h1'
      · by_cases ht1d : t.val + 1 ≤ d
        · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos (by omega)]
          rw [dif_neg ht0, dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hstep : (⟨d + 1 - t.val, by omega⟩ : Fin n) = (⟨d + 1 - (t + 1).val, by omega⟩ : Fin n) + 1 := by
            have hm := fin_val_add_one (by omega : 2 ≤ n) (⟨d + 1 - (t + 1).val, by omega⟩ : Fin n)
            apply Fin.ext; rw [hm, if_pos (by dsimp; omega)]; dsimp; omega
          rw [hstep]; exact (hgadj _).symm
        · by_cases htd : t.val = d
          · have ht1 : (t + 1).val = d + 1 := by rw [hmod, if_pos (by omega)]; omega
            rw [dif_neg ht0, dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)]
            have heq1 : (⟨d + 1 - t.val, by omega⟩ : Fin n) = 1 := by
              apply Fin.ext; rw [Fin.val_one']; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
            have heq2 : (⟨(t + 1).val + 1, by omega⟩ : Fin n) = ⟨d, hd_lt⟩ + 2 := by
              apply Fin.ext; dsimp; rw [ht1, Fin.val_add, h2v]; dsimp
              rw [Nat.mod_eq_of_lt (by omega)]
            rw [heq1, heq2]; exact h2'
          · by_cases htl : t.val + 1 < n - 1
            · have ht1 : (t + 1).val = t.val + 1 := by rw [hmod, if_pos htl]
              rw [dif_neg ht0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
              have hstep : (⟨(t + 1).val + 1, by omega⟩ : Fin n) = (⟨t.val + 1, by omega⟩ : Fin n) + 1 := by
                have hm := fin_val_add_one (by omega : 2 ≤ n) (⟨t.val + 1, by omega⟩ : Fin n)
                apply Fin.ext; rw [hm, if_pos (by dsimp; omega)]; dsimp; omega
              rw [hstep]; exact hgadj _
            · have ht1 : (t + 1).val = 0 := by rw [hmod, if_neg htl]
              rw [dif_neg ht0, dif_neg (by omega), dif_pos ht1]
              have hstep : (0 : Fin n) = (⟨t.val + 1, by omega⟩ : Fin n) + 1 := by
                have hm := fin_val_add_one (by omega : 2 ≤ n) (⟨t.val + 1, by omega⟩ : Fin n)
                apply Fin.ext; rw [hm, if_neg (by dsimp; omega), Fin.val_zero]
              rw [hstep]; exact hgadj _
  let N : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => G.Adj (f i) (f j))
  have hN_card : ∀ i : Fin n, (N i).card = G.degree (f i) := by
    intro i; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter] at hj; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hj.2
    · intro j1 _ j2 _ h; exact hfinj h
    · intro w hw; obtain ⟨j, rfl⟩ := hbij.2 w
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩, rfl⟩
  have hpair_le : ∀ i : Fin n, (N i).card + (N (i + 1)).card ≤ n := by
    intro i
    let Nsh := (N (i + 1)).image (fun j => j - 2)
    have hcard_sh : Nsh.card = (N (i + 1)).card :=
      Finset.card_image_of_injective _ (fun a b h => sub_left_injective h)
    have hdisj : Disjoint (N i) Nsh := by
      rw [Finset.disjoint_right]; intro x hxNsh hxNi
      rw [Finset.mem_image] at hxNsh; obtain ⟨j, hj, rfl⟩ := hxNsh
      rw [Finset.mem_filter] at hj hxNi
      exact hforb i (j - 2) ⟨hxNi.2, by simpa [sub_add_cancel] using hj.2⟩
    have hle' := Finset.card_le_card (Finset.subset_univ (N i ∪ Nsh))
    rw [Finset.card_union_of_disjoint hdisj, hcard_sh, Finset.card_univ, Fintype.card_fin] at hle'
    exact hle'
  have hsum_all : ∑ i : Fin n, ((N i).card + (N (i + 1)).card) = n * n := by
    have h1 : ∑ i : Fin n, (N i).card = 2 * G.edgeFinset.card := by
      simp_rw [hN_card]
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
      exact Fintype.sum_bijective f hbij _ _ (fun _ => rfl)
    have h2 : ∑ i : Fin n, (N (i + 1)).card = ∑ i : Fin n, (N i).card := by
      exact Fintype.sum_bijective (· + 1)
        ⟨fun a b h => add_right_cancel h, fun b => ⟨b - 1, sub_add_cancel b 1⟩⟩ _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, h2, h1]; omega
  have hpair_eq : ∀ i : Fin n, (N i).card + (N (i + 1)).card = n := by
    intro i
    by_contra hne
    have hlt : (N i).card + (N (i + 1)).card < n := lt_of_le_of_ne (hpair_le i) hne
    have hsum_lt : ∑ j : Fin n, ((N j).card + (N (j + 1)).card) < ∑ _j : Fin n, n :=
      Finset.sum_lt_sum (fun j _ => hpair_le j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    omega
  have hiff : ∀ i s : Fin n, G.Adj (f i) (f (i + s)) ↔ ¬ G.Adj (f (i + 1)) (f (i + 1 + (s + 1))) := by
    intro i s
    let Nsh := (N (i + 1)).image (fun j => j - 2)
    have hcard_sh : Nsh.card = (N (i + 1)).card :=
      Finset.card_image_of_injective _ (fun a b h => sub_left_injective h)
    have hdisj : Disjoint (N i) Nsh := by
      rw [Finset.disjoint_right]; intro x hxNsh hxNi
      rw [Finset.mem_image] at hxNsh; obtain ⟨j, hj, rfl⟩ := hxNsh
      rw [Finset.mem_filter] at hj hxNi
      exact hforb i (j - 2) ⟨hxNi.2, by simpa [sub_add_cancel] using hj.2⟩
    have huniv : N i ∪ Nsh = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, hcard_sh, Fintype.card_fin]; exact hpair_eq i
    have h11 : (1 : Fin n) + 1 = 2 := by
      apply Fin.ext; rw [Fin.val_add]
      have h1v : (1 : Fin n).val = 1 := by show 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      have h2v : (2 : Fin n).val = 2 := by show 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
      rw [h1v, h2v, Nat.mod_eq_of_lt (by omega)]
    have h2 : i + 1 + (s + 1) = (i + s) + 2 := by rw [← h11]; abel
    rw [h2]
    constructor
    · intro h1 h2'; exact hforb i (i + s) ⟨h1, h2'⟩
    · intro hnot
      have hmem : i + s ∈ N i ∪ Nsh := by rw [huniv]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.mem_filter.mp h).2
      · rw [Finset.mem_image] at h
        obtain ⟨j, hj, hjeq⟩ := h
        have hj_eq : j = (i + s) + 2 := eq_add_of_sub_eq hjeq
        exact absurd (hj_eq ▸ (Finset.mem_filter.mp hj).2) hnot
  have hparity : ∀ k : ℕ, ∀ i : Fin n,
      (k % 2 = 1 → G.Adj (f i) (f (i + ⟨k % n, Nat.mod_lt k (by omega)⟩))) ∧
      (k % 2 = 0 → ¬ G.Adj (f i) (f (i + ⟨k % n, Nat.mod_lt k (by omega)⟩))) := by
    intro k
    induction k with
    | zero =>
      intro i
      refine ⟨fun h => by omega, fun _ h => ?_⟩
      have h0 : (⟨0 % n, Nat.mod_lt 0 (by omega)⟩ : Fin n) = 0 := Fin.ext (by simp)
      rw [h0, add_zero] at h; exact G.ne_of_adj h rfl
    | succ k ih =>
      intro i
      have hstep := hiff (i - 1) ⟨k % n, Nat.mod_lt k (by omega)⟩
      have hi1 : (i - 1) + 1 = i := sub_add_cancel i 1
      have hcast : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (by omega)⟩ : Fin n) =
          ⟨k % n, Nat.mod_lt k (by omega)⟩ + 1 := by
        have hm := fin_val_add_one (by omega : 2 ≤ n) ⟨k % n, Nat.mod_lt k (by omega)⟩
        apply Fin.ext
        by_cases hlt : k % n + 1 < n
        · rw [hm, if_pos hlt]; dsimp
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt]
        · rw [hm, if_neg hlt]; dsimp
          have heq' : k % n + 1 = n := by have := Nat.mod_lt k (by omega : 0 < n); omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), heq', Nat.mod_self]
      rw [hi1, ← hcast] at hstep
      obtain ⟨ihO, ihE⟩ := ih (i - 1)
      constructor
      · intro hodd
        have hnot := ihE (by omega)
        by_contra hnot'
        exact hnot (hstep.mpr hnot')
      · intro hev
        exact hstep.mp (ihO (by omega))
  have hn_even : n % 2 = 0 := by
    by_contra hodd
    have hadj := (hparity n 0).1 (by omega)
    have h0 : (⟨n % n, Nat.mod_lt n (by omega)⟩ : Fin n) = 0 := Fin.ext (by simp)
    rw [h0, add_zero] at hadj
    exact G.ne_of_adj hadj rfl
  apply hnb
  let e : V ≃ Fin n := (Equiv.ofBijective f hbij).symm
  refine ⟨fun v => if (e v).val % 2 = 0 then (0 : Fin 2) else 1, ?_⟩
  intro u v huv hcol
  have hu : f (e u) = u := Equiv.ofBijective_apply_symm_apply f hbij u
  have hv : f (e v) = v := Equiv.ofBijective_apply_symm_apply f hbij v
  rw [← hu, ← hv] at huv
  have hdiff : e v = e u + ⟨(e v - e u).val % n, Nat.mod_lt _ (by omega)⟩ := by
    have hmk : (⟨(e v - e u).val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = e v - e u :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (e v - e u).isLt)
    rw [hmk]; abel
  rw [hdiff] at huv
  have hpar_same : (e u).val % 2 = (e v).val % 2 := by
    split_ifs at hcol with h1 h2 h2'
    · omega
    · simp at hcol
    · simp at hcol
    · omega
  have hdiff_even : (e v - e u).val % 2 = 0 := by
    have hv_lt := (e v).isLt; have hu_lt := (e u).isLt
    rw [Fin.val_sub]
    by_cases hle' : (e u).val ≤ (e v).val
    · have : (n - (e u).val + (e v).val) % n = (e v).val - (e u).val := by
        have h1 : n - (e u).val + (e v).val = n + ((e v).val - (e u).val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
    · have : (n - (e u).val + (e v).val) % n = n - (e u).val + (e v).val :=
        Nat.mod_eq_of_lt (by omega)
      rw [this]; omega
  exact (hparity (e v - e u).val (e u)).2 hdiff_even huv
end GraphLib

namespace N9BlockDP
open SimpleGraph Finset GraphLib
open Classical
def copy_induce_lift_dp {V : Type*} {G : SimpleGraph V} {B : Finset V} {c : ℕ}
    (f : Copy (cycleGraph c) (G.induce (B : Set V))) : Copy (cycleGraph c) G :=
  ⟨⟨fun i => (f i).1, fun h => f.toHom.map_rel' h⟩, fun _ _ h => f.injective (Subtype.ext h)⟩
private lemma induce_edges_le_choose {V : Type*} [Fintype V] [DecidableEq V]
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
theorem edge_le_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    G.edgeFinset.card ≤ Fintype.card V * Fintype.card V / 4 := by
  obtain ⟨col⟩ := hbip
  let A : Finset V := Finset.univ.filter (fun v => col v = 0)
  let B : Finset V := Finset.univ.filter (fun v => col v = 1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h0 : col v = 0 := (Finset.mem_filter.mp hvA).2
    have h1 : col v = 1 := (Finset.mem_filter.mp hvB).2
    rw [h0] at h1; exact Fin.zero_ne_one h1
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    have := x.isLt; by_cases h : x.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  have hunion : A ∪ B = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    exact hfin2 (col v)
  have hAB_card : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have h2e := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hdegA : ∀ v ∈ A, G.degree v ≤ B.card := by
    intro v hvA
    have hv0 : col v = 0 := (Finset.mem_filter.mp hvA).2
    have hsub : G.neighborFinset v ⊆ B := by
      intro w hw
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      have hne : col v ≠ col w := col.valid hadj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
      rcases hfin2 (col w) with h0 | h1
      · rw [hv0, h0] at hne; exact False.elim (hne rfl)
      · exact h1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hdegB : ∀ v ∈ B, G.degree v ≤ A.card := by
    intro v hvB
    have hv1 : col v = 1 := (Finset.mem_filter.mp hvB).2
    have hsub : G.neighborFinset v ⊆ A := by
      intro w hw
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      have hne : col v ≠ col w := col.valid hadj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
      rcases hfin2 (col w) with h0 | h1
      · exact h0
      · rw [hv1, h1] at hne; exact False.elim (hne rfl)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hsum : ∑ v : V, G.degree v ≤ 2 * (A.card * B.card) := by
    have : (∑ v : V, G.degree v) = ∑ v ∈ A ∪ B, G.degree v := by rw [hunion]
    rw [this, Finset.sum_union hdisj]
    have h1 : ∑ v ∈ A, G.degree v ≤ ∑ _v ∈ A, B.card := Finset.sum_le_sum hdegA
    have h2 : ∑ v ∈ B, G.degree v ≤ ∑ _v ∈ B, A.card := Finset.sum_le_sum hdegB
    simp only [Finset.sum_const, smul_eq_mul] at h1 h2
    have hcomm : B.card * A.card = A.card * B.card := Nat.mul_comm _ _
    omega
  have h4ab : 4 * (A.card * B.card) ≤ Fintype.card V * Fintype.card V := by
    rw [← hAB_card]
    have hsq := sq_nonneg ((A.card : ℤ) - (B.card : ℤ))
    have hZ : (4 : ℤ) * ((A.card : ℤ) * (B.card : ℤ)) ≤
        ((A.card : ℤ) + (B.card : ℤ)) * ((A.card : ℤ) + (B.card : ℤ)) := by nlinarith
    exact_mod_cast hZ
  omega
theorem block_sum_le_dp {V : Type*}
    (b dp : ℕ → ℕ) (N : ℕ)
    (hdp_step : ∀ n ≤ N, ∀ m, 2 ≤ m → m ≤ n → b m + dp (n + 1 - m) ≤ dp n)
    (val : Finset V → ℕ) :
    ∀ (Bs : List (Finset V)) (s : ℕ),
      s + 1 ≤ N →
      (Bs.map (fun B => B.card - 1)).sum ≤ s →
      (∀ B ∈ Bs, 2 ≤ B.card ∧ val B ≤ b B.card) →
      (Bs.map val).sum ≤ dp (s + 1) := by
  intro Bs
  induction Bs with
  | nil =>
    intro s _ _ _; simp
  | cons B rest ih =>
    intro s hsN hsum hall
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have hB := hall B (by simp)
    have hrest : ∀ B' ∈ rest, 2 ≤ B'.card ∧ val B' ≤ b B'.card :=
      fun B' hmem => hall B' (by simp [hmem])
    have hs' : (rest.map (fun B' => B'.card - 1)).sum ≤ s - (B.card - 1) := by omega
    have hih := ih (s - (B.card - 1)) (by omega) hs' hrest
    have hstep := hdp_step (s + 1) hsN B.card hB.1 (by omega)
    have heq : (s + 1) + 1 - B.card = (s - (B.card - 1)) + 1 := by omega
    rw [heq] at hstep
    omega
theorem block_sum_peel_one {V : Type*}
    (b dp : ℕ → ℕ) (N : ℕ)
    (hdp_step : ∀ n ≤ N, ∀ m, 2 ≤ m → m ≤ n → b m + dp (n + 1 - m) ≤ dp n)
    (val : Finset V → ℕ)
    (Bs : List (Finset V)) (n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hsum : (Bs.map (fun B => B.card - 1)).sum ≤ n - 1)
    (B0 : Finset V) (hB0 : B0 ∈ Bs)
    (hall : ∀ B ∈ Bs, 2 ≤ B.card ∧ val B ≤ b B.card) :
    (Bs.map val).sum ≤ val B0 + dp (n + 1 - B0.card) := by
  obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.mp hB0
  have hB0_card : 2 ≤ B0.card := (hall B0 (by simp)).1
  have hsum_split : (B0.card - 1) + ((l1 ++ l2).map (fun B => B.card - 1)).sum ≤ n - 1 := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum ⊢
    omega
  have hrest_all : ∀ B ∈ l1 ++ l2, 2 ≤ B.card ∧ val B ≤ b B.card := by
    intro B hB
    apply hall B
    simp only [List.mem_append, List.mem_cons] at hB ⊢
    rcases hB with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  have hih := block_sum_le_dp b dp N hdp_step val (l1 ++ l2) (n - B0.card) (by omega)
    (by omega) hrest_all
  have hval_split : ((l1 ++ B0 :: l2).map val).sum = val B0 + ((l1 ++ l2).map val).sum := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  rw [hval_split]
  have heq : n - B0.card + 1 = n + 1 - B0.card := by omega
  rw [heq] at hih
  omega
theorem block_edges_le_kop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} (hB : IsBlock G B)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ∀ c, k ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set V))) :
    (G.induce (B : Set V)).edgeFinset.card ≤
      if B.card < k then B.card * (B.card - 1) / 2
      else max (kopFn B.card k 2) (kopFn B.card k ((k - 1) / 2)) := by
  by_cases hlt : B.card < k
  · simp only [hlt, ↓reduceIte]
    exact induce_edges_le_choose G B
  · simp only [hlt, ↓reduceIte]
    rcases hB with ⟨h2, _⟩ | h2c
    · omega
    · have hcard : Fintype.card (B : Set V) = B.card := Fintype.card_coe B
      have hkop := kopylov_circumference (G.induce (B : Set V)) h2c hk5 (by omega) hno
      rw [hcard] at hkop
      exact hkop
theorem block_edges_le_boll {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} (hB : IsBlock G B)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hno : ¬ (cycleGraph k ⊑ G.induce (B : Set V))) :
    (G.induce (B : Set V)).edgeFinset.card ≤
      if B.card < k then B.card * (B.card - 1) / 2
      else max (B.card * B.card / 4) (max (kopFn B.card k 2) (kopFn B.card k ((k - 1) / 2))) := by
  by_cases hlt : B.card < k
  · simp only [hlt, ↓reduceIte]
    exact induce_edges_le_choose G B
  · simp only [hlt, ↓reduceIte]
    rcases hB with ⟨h2, _⟩ | h2c
    · omega
    · have hcard : Fintype.card (B : Set V) = B.card := Fintype.card_coe B
      have hbk := bollobas_kopylov_bound (G.induce (B : Set V)) h2c hk5 (by omega) hno
      rw [hcard] at hbk
      exact hbk
def bKop (k m : ℕ) : ℕ :=
  if m < k then m * (m - 1) / 2
  else max (kopFn m k 2) (kopFn m k ((k - 1) / 2))
def bBoll (k m : ℕ) : ℕ :=
  if m < k then m * (m - 1) / 2
  else max (m * m / 4) (max (kopFn m k 2) (kopFn m k ((k - 1) / 2)))
def bKop9C9 (m : ℕ) : ℕ := min (bBoll 9 m) (bKop 10 m)
def bBollK11 (m : ℕ) : ℕ := min (bBoll 9 m) (bKop 11 m)
def bBollK13 (m : ℕ) : ℕ := min (bBoll 9 m) (bKop 13 m)
def dpKop5 (n : ℕ) : ℕ :=
  ([0, 0, 1, 3, 6, 10, 11, 13, 16, 20, 21, 23, 26, 30, 31, 33, 36, 40,
    41, 43, 46, 50, 51, 53, 56, 60, 61, 63, 66, 70, 71, 73, 76, 80][n]?).getD 0
def dpKop9C9 (n : ℕ) : ℕ :=
  ([0, 0, 1, 3, 6, 10, 15, 21, 28, 29, 31, 34, 38, 43, 49, 56, 57, 59,
    63, 67, 71, 77, 84, 85, 87, 91, 95, 99, 105, 112, 113, 115, 119, 123][n]?).getD 0
def dpBoll9 (n : ℕ) : ℕ :=
  ([0, 0, 1, 3, 6, 10, 15, 21, 28, 29, 31, 34, 38, 43, 49, 56, 64, 72,
    81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272][n]?).getD 0
def dpBollK11 (n : ℕ) : ℕ :=
  ([0, 0, 1, 3, 6, 10, 15, 21, 28, 29, 31, 34, 38, 43, 49, 56, 64, 70,
    75, 80, 85, 90, 95, 100, 105, 110, 115, 120, 125, 130, 135, 140, 145, 150][n]?).getD 0
def dpBollK13 (n : ℕ) : ℕ :=
  ([0, 0, 1, 3, 6, 10, 15, 21, 28, 29, 31, 34, 38, 43, 49, 56, 64, 72,
    81, 90, 99, 105, 111, 117, 123, 129, 135, 141, 147, 153, 159, 165, 171, 177][n]?).getD 0
private lemma dpKop5_step :
    ∀ n : Fin 34, ∀ m : Fin 34, 2 ≤ m.val → m.val ≤ n.val →
      bKop 6 m.val + dpKop5 (n.val + 1 - m.val) ≤ dpKop5 n.val := by decide
private lemma dpKop9C9_step :
    ∀ n : Fin 34, ∀ m : Fin 34, 2 ≤ m.val → m.val ≤ n.val →
      bKop9C9 m.val + dpKop9C9 (n.val + 1 - m.val) ≤ dpKop9C9 n.val := by decide
private lemma dpBoll9_step :
    ∀ n : Fin 34, ∀ m : Fin 34, 2 ≤ m.val → m.val ≤ n.val →
      bBoll 9 m.val + dpBoll9 (n.val + 1 - m.val) ≤ dpBoll9 n.val := by decide
private lemma dpBollK11_step :
    ∀ n : Fin 34, ∀ m : Fin 34, 2 ≤ m.val → m.val ≤ n.val →
      bBollK11 m.val + dpBollK11 (n.val + 1 - m.val) ≤ dpBollK11 n.val := by decide
private lemma dpBollK13_step :
    ∀ n : Fin 34, ∀ m : Fin 34, 2 ≤ m.val → m.val ≤ n.val →
      bBollK13 m.val + dpBollK13 (n.val + 1 - m.val) ≤ dpBollK13 n.val := by decide
private lemma bip_le_bKop9C9 : ∀ m : Fin 14, m.val * m.val / 4 ≤ bKop9C9 m.val := by decide
private lemma bip_le_bBollK11 : ∀ m : Fin 17, m.val * m.val / 4 ≤ bBollK11 m.val := by decide
private lemma bip_le_bBollK13 : ∀ m : Fin 20, m.val * m.val / 4 ≤ bBollK13 m.val := by decide
theorem edges_le_dpKop5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn33 : Fintype.card V ≤ 33)
    (hno6 : ∀ c, 6 ≤ c → ¬ (cycleGraph c ⊑ G)) :
    G.edgeFinset.card ≤ dpKop5 (Fintype.card V) := by
  by_cases h0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [this]; simp
  · obtain ⟨Bs, hBs, hsum, hedges, _⟩ := block_cut_decomp (Fintype.card V) G rfl (by omega)
    rw [hedges]
    have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n → bKop 6 m + dpKop5 (n + 1 - m) ≤ dpKop5 n :=
      fun n hn m hm1 hmn => dpKop5_step ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
    have hres := block_sum_le_dp (bKop 6) dpKop5 33 hstep
      (fun B => (G.induce (B : Set V)).edgeFinset.card) Bs (Fintype.card V - 1) (by omega) hsum (by
        intro B hB
        refine ⟨card_ge_two_of_isBlock (hBs B hB), ?_⟩
        exact block_edges_le_kop G (hBs B hB) (by omega) (fun c hc hsub => hno6 c hc ⟨copy_induce_lift_dp hsub.some⟩))
    have heq : Fintype.card V - 1 + 1 = Fintype.card V := by omega
    rw [heq] at hres; exact hres
theorem edges_le_dpKop9C9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn33 : Fintype.card V ≤ 33)
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hno10 : ∀ c, 10 ≤ c → ¬ (cycleGraph c ⊑ G)) :
    G.edgeFinset.card ≤ dpKop9C9 (Fintype.card V) := by
  by_cases h0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [this]; simp
  · obtain ⟨Bs, hBs, hsum, hedges, _⟩ := block_cut_decomp (Fintype.card V) G rfl (by omega)
    rw [hedges]
    have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n → bKop9C9 m + dpKop9C9 (n + 1 - m) ≤ dpKop9C9 n :=
      fun n hn m hm1 hmn => dpKop9C9_step ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
    have hres := block_sum_le_dp bKop9C9 dpKop9C9 33 hstep
      (fun B => (G.induce (B : Set V)).edgeFinset.card) Bs (Fintype.card V - 1) (by omega) hsum (by
        intro B hB
        refine ⟨card_ge_two_of_isBlock (hBs B hB), ?_⟩
        exact le_min
          (block_edges_le_boll G (hBs B hB) (by omega) (fun hsub => hno9 ⟨copy_induce_lift_dp hsub.some⟩))
          (block_edges_le_kop G (hBs B hB) (by omega) (fun c hc hsub => hno10 c hc ⟨copy_induce_lift_dp hsub.some⟩)))
    have heq : Fintype.card V - 1 + 1 = Fintype.card V := by omega
    rw [heq] at hres; exact hres
theorem edges_le_dpBoll9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn33 : Fintype.card V ≤ 33)
    (hno9 : ¬ (cycleGraph 9 ⊑ G)) :
    G.edgeFinset.card ≤ dpBoll9 (Fintype.card V) := by
  by_cases h0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [this]; simp
  · obtain ⟨Bs, hBs, hsum, hedges, _⟩ := block_cut_decomp (Fintype.card V) G rfl (by omega)
    rw [hedges]
    have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n → bBoll 9 m + dpBoll9 (n + 1 - m) ≤ dpBoll9 n :=
      fun n hn m hm1 hmn => dpBoll9_step ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
    have hres := block_sum_le_dp (bBoll 9) dpBoll9 33 hstep
      (fun B => (G.induce (B : Set V)).edgeFinset.card) Bs (Fintype.card V - 1) (by omega) hsum (by
        intro B hB
        refine ⟨card_ge_two_of_isBlock (hBs B hB), ?_⟩
        exact block_edges_le_boll G (hBs B hB) (by omega) (fun hsub => hno9 ⟨copy_induce_lift_dp hsub.some⟩))
    have heq : Fintype.card V - 1 + 1 = Fintype.card V := by omega
    rw [heq] at hres; exact hres
theorem edges_le_block_plus_dpBoll9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn1 : 1 ≤ Fintype.card V) (hn33 : Fintype.card V ≤ 33)
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (Bs : List (Finset V))
    (hBs : ∀ B ∈ Bs, IsBlock G B)
    (hsum : (Bs.map (fun B => B.card - 1)).sum ≤ Fintype.card V - 1)
    (hedges : G.edgeFinset.card = (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum)
    (B0 : Finset V) (hB0 : B0 ∈ Bs) :
    G.edgeFinset.card ≤
      (G.induce (B0 : Set V)).edgeFinset.card + dpBoll9 (Fintype.card V + 1 - B0.card) := by
  rw [hedges]
  have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n → bBoll 9 m + dpBoll9 (n + 1 - m) ≤ dpBoll9 n :=
    fun n hn m hm1 hmn => dpBoll9_step ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
  exact block_sum_peel_one (bBoll 9) dpBoll9 33 hstep
    (fun B => (G.induce (B : Set V)).edgeFinset.card) Bs (Fintype.card V) hn1 hn33 hsum B0 hB0 (by
      intro B hB
      refine ⟨card_ge_two_of_isBlock (hBs B hB), ?_⟩
      exact block_edges_le_boll G (hBs B hB) (by omega) (fun hsub => hno9 ⟨copy_induce_lift_dp hsub.some⟩))
theorem edges_le_dpKop9C9_of_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn1 : 1 ≤ Fintype.card V) (hn33 : Fintype.card V ≤ 33)
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (Bs : List (Finset V))
    (hBs : ∀ B ∈ Bs, IsBlock G B)
    (hsum : (Bs.map (fun B => B.card - 1)).sum ≤ Fintype.card V - 1)
    (hedges : G.edgeFinset.card = (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum)
    (hblk : ∀ B ∈ Bs,
      ((G.induce (B : Set V)).IsBipartite ∧ B.card ≤ 13) ∨
      (∀ c, 10 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set V)))) :
    G.edgeFinset.card ≤ dpKop9C9 (Fintype.card V) := by
  rw [hedges]
  have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n → bKop9C9 m + dpKop9C9 (n + 1 - m) ≤ dpKop9C9 n :=
    fun n hn m hm1 hmn => dpKop9C9_step ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
  have hres := block_sum_le_dp bKop9C9 dpKop9C9 33 hstep
    (fun B => (G.induce (B : Set V)).edgeFinset.card) Bs (Fintype.card V - 1) (by omega) hsum (by
      intro B hB
      refine ⟨card_ge_two_of_isBlock (hBs B hB), ?_⟩
      rcases hblk B hB with ⟨hbip, hle13⟩ | hno10
      · have h1 := edge_le_of_isBipartite (G.induce (B : Set V)) hbip
        have hcard : Fintype.card (B : Set V) = B.card := Fintype.card_coe B; rw [hcard] at h1
        exact le_trans h1 (bip_le_bKop9C9 ⟨B.card, by omega⟩)
      · exact le_min
          (block_edges_le_boll G (hBs B hB) (by omega) (fun hsub => hno9 ⟨copy_induce_lift_dp hsub.some⟩))
          (block_edges_le_kop G (hBs B hB) (by omega) hno10))
  have heq : Fintype.card V - 1 + 1 = Fintype.card V := by omega
  rw [heq] at hres; exact hres
theorem edges_le_dpBollK11_of_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn1 : 1 ≤ Fintype.card V) (hn33 : Fintype.card V ≤ 33)
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (Bs : List (Finset V))
    (hBs : ∀ B ∈ Bs, IsBlock G B)
    (hsum : (Bs.map (fun B => B.card - 1)).sum ≤ Fintype.card V - 1)
    (hedges : G.edgeFinset.card = (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum)
    (hblk : ∀ B ∈ Bs,
      ((G.induce (B : Set V)).IsBipartite ∧ B.card ≤ 16) ∨
      (∀ c, 11 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set V)))) :
    G.edgeFinset.card ≤ dpBollK11 (Fintype.card V) := by
  rw [hedges]
  have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n → bBollK11 m + dpBollK11 (n + 1 - m) ≤ dpBollK11 n :=
    fun n hn m hm1 hmn => dpBollK11_step ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
  have hres := block_sum_le_dp bBollK11 dpBollK11 33 hstep
    (fun B => (G.induce (B : Set V)).edgeFinset.card) Bs (Fintype.card V - 1) (by omega) hsum (by
      intro B hB
      refine ⟨card_ge_two_of_isBlock (hBs B hB), ?_⟩
      rcases hblk B hB with ⟨hbip, hle16⟩ | hno11
      · have h1 := edge_le_of_isBipartite (G.induce (B : Set V)) hbip
        have hcard : Fintype.card (B : Set V) = B.card := Fintype.card_coe B; rw [hcard] at h1
        exact le_trans h1 (bip_le_bBollK11 ⟨B.card, by omega⟩)
      · exact le_min
          (block_edges_le_boll G (hBs B hB) (by omega) (fun hsub => hno9 ⟨copy_induce_lift_dp hsub.some⟩))
          (block_edges_le_kop G (hBs B hB) (by omega) hno11))
  have heq : Fintype.card V - 1 + 1 = Fintype.card V := by omega
  rw [heq] at hres; exact hres
theorem edges_le_dpBollK13_of_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn1 : 1 ≤ Fintype.card V) (hn33 : Fintype.card V ≤ 33)
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (Bs : List (Finset V))
    (hBs : ∀ B ∈ Bs, IsBlock G B)
    (hsum : (Bs.map (fun B => B.card - 1)).sum ≤ Fintype.card V - 1)
    (hedges : G.edgeFinset.card = (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum)
    (hblk : ∀ B ∈ Bs,
      ((G.induce (B : Set V)).IsBipartite ∧ B.card ≤ 19) ∨
      (∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set V)))) :
    G.edgeFinset.card ≤ dpBollK13 (Fintype.card V) := by
  rw [hedges]
  have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n → bBollK13 m + dpBollK13 (n + 1 - m) ≤ dpBollK13 n :=
    fun n hn m hm1 hmn => dpBollK13_step ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
  have hres := block_sum_le_dp bBollK13 dpBollK13 33 hstep
    (fun B => (G.induce (B : Set V)).edgeFinset.card) Bs (Fintype.card V - 1) (by omega) hsum (by
      intro B hB
      refine ⟨card_ge_two_of_isBlock (hBs B hB), ?_⟩
      rcases hblk B hB with ⟨hbip, hle19⟩ | hno13
      · have h1 := edge_le_of_isBipartite (G.induce (B : Set V)) hbip
        have hcard : Fintype.card (B : Set V) = B.card := Fintype.card_coe B; rw [hcard] at h1
        exact le_trans h1 (bip_le_bBollK13 ⟨B.card, by omega⟩)
      · exact le_min
          (block_edges_le_boll G (hBs B hB) (by omega) (fun hsub => hno9 ⟨copy_induce_lift_dp hsub.some⟩))
          (block_edges_le_kop G (hBs B hB) (by omega) hno13))
  have heq : Fintype.card V - 1 + 1 = Fintype.card V := by omega
  rw [heq] at hres; exact hres
lemma cycle_in_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V)
    (hcov : A ∪ B = Finset.univ)
    (hinter : (A ∩ B).card ≤ 1)
    (hno : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y)
    {c : ℕ} (hc3 : 3 ≤ c) (f : Copy (cycleGraph c) G) :
    (∀ i : Fin c, f i ∈ A) ∨ (∀ i : Fin c, f i ∈ B) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨i0, hi0notA⟩, ⟨j0, hj0notB⟩⟩ := hnot
  have hmemAB : ∀ v : V, v ∈ A ∨ v ∈ B := fun v => by
    have : v ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ v
    exact Finset.mem_union.mp this
  have hi0B : f i0 ∈ B := (hmemAB (f i0)).resolve_left hi0notA
  have hj0A : f j0 ∈ A := (hmemAB (f j0)).resolve_right hj0notB
  have hstep_adj : ∀ k : Fin c, G.Adj (f k) (f ⟨(k.val + 1) % c, Nat.mod_lt _ (by omega)⟩) := by
    intro k
    apply f.toHom.map_rel'
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 3 := ⟨c - 3, by omega⟩
    show (cycleGraph (m + 3)).Adj k ⟨(k.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩
    rw [SimpleGraph.cycleGraph_adj]
    right
    apply Fin.ext
    simp only [Fin.val_sub, Fin.val_one' (m + 3)]
    have h1lt : 1 < m + 3 := by omega
    rw [Nat.mod_eq_of_lt h1lt]
    by_cases hl : k.val + 1 = m + 3
    · rw [hl, Nat.mod_self, Nat.add_zero]
      have : m + 3 - k.val = 1 := by omega
      rw [this, Nat.mod_eq_of_lt h1lt]
    · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < m + 3)]
      have hsum : m + 3 - k.val + (k.val + 1) = 1 + (m + 3) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
  have hhit : ∀ (a b : Fin c), f a ∉ A → f b ∉ B →
      ∃ s : ℕ, 1 ≤ s ∧ s < (b.val + c - a.val) % c ∧
        f ⟨(a.val + s) % c, Nat.mod_lt _ (by omega)⟩ ∈ A ∩ B := by
    intro a b haNotA hbNotB
    set d := (b.val + c - a.val) % c
    have hd_lt : d < c := Nat.mod_lt _ (by omega)
    have hab_ne : a ≠ b := fun h => by rw [h] at haNotA; exact haNotA ((hmemAB (f b)).resolve_right hbNotB)
    have hd_pos : 1 ≤ d := by
      by_contra h0; apply hab_ne; apply Fin.ext
      have hmod : (b.val + c - a.val) % c = 0 := by dsimp [d] at *; omega
      by_cases hle : a.val ≤ b.val
      · have : b.val + c - a.val = (b.val - a.val) + c := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hb_eq : b = ⟨(a.val + d) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : a.val + (b.val + c - a.val) = b.val + c),
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hexA : ∃ s : ℕ, s ≤ d ∧ f ⟨(a.val + s) % c, Nat.mod_lt _ (by omega)⟩ ∈ A :=
      ⟨d, le_rfl, hb_eq ▸ (hmemAB (f b)).resolve_right hbNotB⟩
    let s := Nat.find hexA
    have hs_spec := Nat.find_spec hexA
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      have h1 := hs_spec.2
      have : (⟨(a.val + s) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = a :=
        Fin.ext (by dsimp; rw [hs0, Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
      rw [this] at h1; exact haNotA h1
    have hprev_notA : f ⟨(a.val + (s - 1)) % c, Nat.mod_lt _ (by omega)⟩ ∉ A := fun hA =>
      Nat.find_min hexA (by omega : s - 1 < s) ⟨by omega, hA⟩
    have hprev_B : f ⟨(a.val + (s - 1)) % c, Nat.mod_lt _ (by omega)⟩ ∈ B :=
      (hmemAB _).resolve_left hprev_notA
    have hadj := hstep_adj ⟨(a.val + (s - 1)) % c, Nat.mod_lt _ (by omega)⟩
    have hnext_eq : (⟨((a.val + (s - 1)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
        ⟨(a.val + s) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]; congr 1; omega
    rw [hnext_eq] at hadj
    have hs_B : f ⟨(a.val + s) % c, Nat.mod_lt _ (by omega)⟩ ∈ B := by
      by_contra hnotB
      exact hno _ hs_spec.2 _ hprev_B hnotB hprev_notA hadj.symm
    have hs_lt : s < d := by
      by_contra hge
      have hsd : s = d := by omega
      have h1 := hs_B
      have : (⟨(a.val + s) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = b := by
        apply Fin.ext; dsimp; rw [hsd]; exact (congrArg Fin.val hb_eq).symm
      rw [this] at h1; exact hbNotB h1
    exact ⟨s, hs_pos, hs_lt, Finset.mem_inter.mpr ⟨hs_spec.2, hs_B⟩⟩
  have hhit2 : ∃ s : ℕ, 1 ≤ s ∧ s < (i0.val + c - j0.val) % c ∧
      f ⟨(j0.val + s) % c, Nat.mod_lt _ (by omega)⟩ ∈ A ∩ B := by
    have hno_sym : ∀ x ∈ B, ∀ y ∈ A, x ∉ A → y ∉ B → ¬ G.Adj x y :=
      fun x hx y hy h1 h2 hadj => hno y hy x hx h2 h1 hadj.symm
    set d := (i0.val + c - j0.val) % c
    have hd_lt : d < c := Nat.mod_lt _ (by omega)
    have hne : j0 ≠ i0 := fun h => by rw [h] at hj0notB; exact hj0notB hi0B
    have hd_pos : 1 ≤ d := by
      by_contra h0; apply hne; apply Fin.ext
      have hmod : (i0.val + c - j0.val) % c = 0 := by dsimp [d] at *; omega
      by_cases hle : j0.val ≤ i0.val
      · have : i0.val + c - j0.val = (i0.val - j0.val) + c := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hi_eq : i0 = ⟨(j0.val + d) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : j0.val + (i0.val + c - j0.val) = i0.val + c),
          Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    have hexB : ∃ s : ℕ, s ≤ d ∧ f ⟨(j0.val + s) % c, Nat.mod_lt _ (by omega)⟩ ∈ B :=
      ⟨d, le_rfl, hi_eq ▸ hi0B⟩
    let s := Nat.find hexB
    have hs_spec := Nat.find_spec hexB
    have hs_pos : 1 ≤ s := by
      by_contra h0; have hs0 : s = 0 := by omega
      have h1 := hs_spec.2
      have : (⟨(j0.val + s) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = j0 :=
        Fin.ext (by dsimp; rw [hs0, Nat.add_zero, Nat.mod_eq_of_lt j0.isLt])
      rw [this] at h1; exact hj0notB h1
    have hprev_notB : f ⟨(j0.val + (s - 1)) % c, Nat.mod_lt _ (by omega)⟩ ∉ B := fun hB =>
      Nat.find_min hexB (by omega : s - 1 < s) ⟨by omega, hB⟩
    have hprev_A : f ⟨(j0.val + (s - 1)) % c, Nat.mod_lt _ (by omega)⟩ ∈ A :=
      (hmemAB _).resolve_right hprev_notB
    have hadj := hstep_adj ⟨(j0.val + (s - 1)) % c, Nat.mod_lt _ (by omega)⟩
    have hnext_eq : (⟨((j0.val + (s - 1)) % c + 1) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) =
        ⟨(j0.val + s) % c, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp; rw [Nat.mod_add_mod]; congr 1; omega
    rw [hnext_eq] at hadj
    have hs_A : f ⟨(j0.val + s) % c, Nat.mod_lt _ (by omega)⟩ ∈ A := by
      by_contra hnotA
      exact hno_sym _ hs_spec.2 _ hprev_A hnotA hprev_notB hadj.symm
    have hs_lt : s < d := by
      by_contra hge; have hsd : s = d := by omega
      have h1 := hs_A
      have : (⟨(j0.val + s) % c, Nat.mod_lt _ (by omega)⟩ : Fin c) = i0 := by
        apply Fin.ext; dsimp; rw [hsd]; exact (congrArg Fin.val hi_eq).symm
      rw [this] at h1; exact hi0notA h1
    exact ⟨s, hs_pos, hs_lt, Finset.mem_inter.mpr ⟨hs_A, hs_spec.2⟩⟩
  obtain ⟨s1, hs1_1, hs1_lt, hmem1⟩ := hhit i0 j0 hi0notA hj0notB
  obtain ⟨s2, hs2_1, hs2_lt, hmem2⟩ := hhit2
  let idx1 : Fin c := ⟨(i0.val + s1) % c, Nat.mod_lt _ (by omega)⟩
  let idx2 : Fin c := ⟨(j0.val + s2) % c, Nat.mod_lt _ (by omega)⟩
  have hne_idx : idx1 ≠ idx2 := by
    intro hEq
    have hv := congrArg Fin.val hEq
    dsimp [idx1, idx2] at hv
    set d1 := (j0.val + c - i0.val) % c
    set d2 := (i0.val + c - j0.val) % c
    have hd1_lt : d1 < c := Nat.mod_lt _ (by omega)
    have hd2_lt : d2 < c := Nat.mod_lt _ (by omega)
    have hj_eq : j0.val = (i0.val + d1) % c := by
      dsimp [d1]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (by omega : i0.val + (j0.val + c - i0.val) = j0.val + c),
          Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt]
    have hd12 : d1 + d2 = c := by
      dsimp [d1, d2]
      by_cases hle : i0.val < j0.val
      · have h1 : (j0.val + c - i0.val) % c = j0.val - i0.val := by
          have : j0.val + c - i0.val = (j0.val - i0.val) + c := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i0.val + c - j0.val) % c = i0.val + c - j0.val := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]; omega
      · have hne : i0.val ≠ j0.val := fun h => hi0notA (Fin.ext h ▸ hj0A)
        have h1 : (j0.val + c - i0.val) % c = j0.val + c - i0.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (i0.val + c - j0.val) % c = i0.val - j0.val := by
          have : i0.val + c - j0.val = (i0.val - j0.val) + c := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]; omega
    rw [hj_eq, Nat.mod_add_mod, Nat.add_assoc] at hv
    have hcancel : ∀ {x y : ℕ}, x < c → y < c → (i0.val + x) % c = (i0.val + y) % c → x = y := by
      intro x y hx hy hmod
      have hsub : ∀ z, z < c → ¬ (i0.val + z < c) → (i0.val + z) % c = i0.val + z - c := by
        intro z hz hge
        have : (i0.val + z - c + c) % c = i0.val + z - c := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [show i0.val + z - c + c = i0.val + z by omega] at this; exact this
      by_cases h1 : i0.val + x < c
      · by_cases h2 : i0.val + y < c
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
        · rw [Nat.mod_eq_of_lt h1, hsub y hy h2] at hmod; omega
      · by_cases h2 : i0.val + y < c
        · rw [hsub x hx h1, Nat.mod_eq_of_lt h2] at hmod; omega
        · rw [hsub x hx h1, hsub y hy h2] at hmod; omega
    have := hcancel (by omega : s1 < c) (by omega : d1 + s2 < c) hv
    omega
  have hne_v : f idx1 ≠ f idx2 := fun h => hne_idx (f.injective h)
  have hpair : ({f idx1, f idx2} : Finset V) ⊆ A ∩ B := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hmem1
    · exact hmem2
  have h2 : 2 ≤ (A ∩ B).card := by
    have := Finset.card_le_card hpair
    rw [Finset.card_pair hne_v] at this; exact this
  omega
theorem block_cut_decomp_cycles :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 1 ≤ n →
      ∃ Bs : List (Finset V),
        (∀ B ∈ Bs, IsBlock G B) ∧
        (Bs.map (fun B => B.card - 1)).sum ≤ n - 1 ∧
        G.edgeFinset.card =
          (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum ∧
        ((∀ B ∈ Bs, (G.induce (B : Set V)).IsBipartite) → G.IsBipartite) ∧
        (∀ c : ℕ, 3 ≤ c → cycleGraph c ⊑ G → ∃ B ∈ Bs, cycleGraph c ⊑ G.induce (B : Set V)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn
    by_cases hn1 : n = 1
    · refine ⟨[], by simp, by simp, ?_, ?_, ?_⟩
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
      · intro c hc3 ⟨f⟩
        have hle := Fintype.card_le_of_injective f f.injective
        rw [Fintype.card_fin, hcard] at hle; omega
    have hn2 : 2 ≤ Fintype.card V := by omega
    classical
    rcases exists_split_or_twoConn G hn2 with
      ⟨A, B, hcov, hinter, hA1, hAlt, hB1, hBlt, hno⟩ |
      ⟨A, B, c0, hcov, hinter, hA2, hAlt, hB2, hBlt, hno⟩ |
      ⟨h2, hadj_all⟩ | h2conn
    ·
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B : Set V)} = B.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B.card = n := by
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hinter
        have := Finset.card_union_of_disjoint hdisj
        rw [hcov, Finset.card_univ, hcard] at this; omega
      obtain ⟨BsA, hblkA, hvA, heA, hbipA, hcycA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA hA1
      obtain ⟨BsB, hblkB, hvB, heB, hbipB, hcycB⟩ := ih B.card (by omega) (G.induce (B : Set V)) hcardB hB1
      let liftA : Finset {v : V // v ∈ (A : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset {v : V // v ∈ (B : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_, ?_⟩
      · intro S hS; rw [List.mem_append, List.mem_map, List.mem_map] at hS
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
          congr 1; apply List.map_congr_left; intro S _; exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _; exact (card_edgeFinset_induce_map G B S).symm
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
      · intro c hc3 ⟨f⟩
        rcases cycle_in_split G A B hcov (by rw [hinter]; simp) (fun x hx y hy _ _ => hno x hx y hy) hc3 f with hA | hB
        · let fA : Copy (cycleGraph c) (G.induce (A : Set V)) :=
            ⟨⟨fun i => ⟨f i, hA i⟩, fun h => f.toHom.map_rel' h⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩
          obtain ⟨S0, hS0, ⟨g⟩⟩ := hcycA c hc3 ⟨fA⟩
          refine ⟨liftA S0, List.mem_append_left _ (List.mem_map_of_mem hS0),
            ⟨⟨⟨fun i => ⟨(g i).1.1, Finset.mem_map.mpr ⟨(g i).1, (g i).2, rfl⟩⟩, fun h => g.toHom.map_rel' h⟩,
              fun _ _ h => g.injective (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))⟩⟩⟩
        · let fB : Copy (cycleGraph c) (G.induce (B : Set V)) :=
            ⟨⟨fun i => ⟨f i, hB i⟩, fun h => f.toHom.map_rel' h⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩
          obtain ⟨S0, hS0, ⟨g⟩⟩ := hcycB c hc3 ⟨fB⟩
          refine ⟨liftB S0, List.mem_append_right _ (List.mem_map_of_mem hS0),
            ⟨⟨⟨fun i => ⟨(g i).1.1, Finset.mem_map.mpr ⟨(g i).1, (g i).2, rfl⟩⟩, fun h => g.toHom.map_rel' h⟩,
              fun _ _ h => g.injective (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))⟩⟩⟩
    ·
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B : Set V)} = B.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B.card = n + 1 := by
        have hiu := Finset.card_union_add_card_inter A B
        rw [hcov, hinter, Finset.card_univ, hcard, Finset.card_singleton] at hiu; omega
      have hno' : ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬ G.Adj x y := by
        intro x hxA y hyB hxnotB hynotA
        have hxc : x ≠ c0 := fun h => hxnotB (by rw [h]; exact (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c0)).2)
        have hyc : y ≠ c0 := fun h => hynotA (by rw [h]; exact (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c0)).1)
        exact hno x hxA y hyB hxc hyc
      obtain ⟨BsA, hblkA, hvA, heA, hbipA, hcycA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA (by omega)
      obtain ⟨BsB, hblkB, hvB, heB, hbipB, hcycB⟩ := ih B.card (by omega) (G.induce (B : Set V)) hcardB (by omega)
      let liftA : Finset {v : V // v ∈ (A : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset {v : V // v ∈ (B : Set V)} → Finset V :=
        fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_, ?_⟩
      · intro S hS; rw [List.mem_append, List.mem_map, List.mem_map] at hS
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
          congr 1; apply List.map_congr_left; intro S _; exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _; exact (card_edgeFinset_induce_map G B S).symm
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
      · intro c hc3 ⟨f⟩
        rcases cycle_in_split G A B hcov (by rw [hinter]; simp) hno' hc3 f with hA | hB
        · let fA : Copy (cycleGraph c) (G.induce (A : Set V)) :=
            ⟨⟨fun i => ⟨f i, hA i⟩, fun h => f.toHom.map_rel' h⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩
          obtain ⟨S0, hS0, ⟨g⟩⟩ := hcycA c hc3 ⟨fA⟩
          refine ⟨liftA S0, List.mem_append_left _ (List.mem_map_of_mem hS0),
            ⟨⟨⟨fun i => ⟨(g i).1.1, Finset.mem_map.mpr ⟨(g i).1, (g i).2, rfl⟩⟩, fun h => g.toHom.map_rel' h⟩,
              fun _ _ h => g.injective (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))⟩⟩⟩
        · let fB : Copy (cycleGraph c) (G.induce (B : Set V)) :=
            ⟨⟨fun i => ⟨f i, hB i⟩, fun h => f.toHom.map_rel' h⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩
          obtain ⟨S0, hS0, ⟨g⟩⟩ := hcycB c hc3 ⟨fB⟩
          refine ⟨liftB S0, List.mem_append_right _ (List.mem_map_of_mem hS0),
            ⟨⟨⟨fun i => ⟨(g i).1.1, Finset.mem_map.mpr ⟨(g i).1, (g i).2, rfl⟩⟩, fun h => g.toHom.map_rel' h⟩,
              fun _ _ h => g.injective (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))⟩⟩⟩
    ·
      refine ⟨[Finset.univ], ?_, ?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        left
        have h1 : 1 < (Finset.univ : Finset V).card := by simp [h2]
        obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp h1
        exact ⟨by simp [h2], u, Finset.mem_univ u, v, Finset.mem_univ v, huv, hadj_all u v huv⟩
      · simp [hcard]
      · simp only [List.map_singleton, List.sum_singleton]
        apply Finset.card_bij (fun e _ => e.map (fun v => (⟨v, Finset.mem_univ v⟩ : ↑((Finset.univ : Finset V) : Set V))))
        · intro e he; induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
        · intro e₁ _ e₂ _ heq; apply Sym2.map.injective (fun a b h => congrArg Subtype.val h) heq
        · intro e he; induction e using Sym2.ind with
          | _ x y =>
            refine ⟨s(x.val, y.val), ?_, by simp⟩
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
      · intro hall
        obtain ⟨col⟩ := hall Finset.univ (List.mem_singleton_self _)
        refine ⟨SimpleGraph.Coloring.mk (fun x => col ⟨x, Finset.mem_univ x⟩) ?_⟩
        intro x y hadj; exact col.valid hadj
      · intro c hc3 ⟨f⟩
        refine ⟨Finset.univ, List.mem_singleton_self _,
          ⟨⟨⟨fun i => ⟨f i, Finset.mem_univ _⟩, fun h => f.toHom.map_rel' h⟩,
            fun _ _ h => f.injective (congrArg Subtype.val h)⟩⟩⟩
    ·
      refine ⟨[Finset.univ], ?_, ?_, ?_, ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        right
        refine ⟨by simp [h2conn.1], ?_⟩
        intro z
        have hconnz := h2conn.2 z.val
        let iso : (G.induce {u : V | u ≠ z.val}) →g ((G.induce ((Finset.univ : Finset V) : Set V)).induce {u | u ≠ z}) :=
          ⟨fun x => ⟨⟨x.1, Finset.mem_univ _⟩, fun h => x.2 (congrArg Subtype.val h)⟩, fun hadj => hadj⟩
        have : Nonempty ↑{u : ↑((Finset.univ : Finset V) : Set V) | u ≠ z} := by
          have : Nonempty ↑{u : V | u ≠ z.val} := hconnz.nonempty
          obtain ⟨x⟩ := this; exact ⟨iso x⟩
        refine ⟨fun a b => ?_⟩
        have ha : a.1.1 ≠ z.val := fun h => a.2 (Subtype.ext h)
        have hb : b.1.1 ≠ z.val := fun h => b.2 (Subtype.ext h)
        obtain ⟨w⟩ := hconnz.preconnected ⟨a.1.1, ha⟩ ⟨b.1.1, hb⟩
        exact ⟨w.map iso⟩
      · simp [hcard]
      · simp only [List.map_singleton, List.sum_singleton]
        apply Finset.card_bij (fun e _ => e.map (fun v => (⟨v, Finset.mem_univ v⟩ : ↑((Finset.univ : Finset V) : Set V))))
        · intro e he; induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
        · intro e₁ _ e₂ _ heq; apply Sym2.map.injective (fun a b h => congrArg Subtype.val h) heq
        · intro e he; induction e using Sym2.ind with
          | _ x y =>
            refine ⟨s(x.val, y.val), ?_, by simp⟩
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he
      · intro hall
        obtain ⟨col⟩ := hall Finset.univ (List.mem_singleton_self _)
        refine ⟨SimpleGraph.Coloring.mk (fun x => col ⟨x, Finset.mem_univ x⟩) ?_⟩
        intro x y hadj; exact col.valid hadj
      · intro c hc3 ⟨f⟩
        refine ⟨Finset.univ, List.mem_singleton_self _,
          ⟨⟨⟨fun i => ⟨f i, Finset.mem_univ _⟩, fun h => f.toHom.map_rel' h⟩,
            fun _ _ h => f.injective (congrArg Subtype.val h)⟩⟩⟩
end N9BlockDP

namespace N9Case0H2
open SimpleGraph Finset GraphLib N9BlockDP
open Classical
private theorem kopylov_core_ge8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    (hn33 : Fintype.card V = 33)
    (hno : ∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G))
    (K : Finset V) (hK8 : 8 ≤ K.card) (hKcore : ∀ v ∈ K, 7 ≤ (G.neighborFinset v ∩ K).card) :
    G.edgeFinset.card ≤ 153 := by
  classical
  set n := Fintype.card V
  let k : ℕ := 13
  have hk5 : 5 ≤ k := by omega
  have hkn : k ≤ n := by omega
  suffices hmax : ∀ d : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      IsTwoConnected G →
      (∀ c, k ≤ c → ¬ (cycleGraph c ⊑ G)) →
      (∀ v ∈ K, 7 ≤ (G.neighborFinset v ∩ K).card) →
      n * n - G.edgeFinset.card ≤ d →
      G.edgeFinset.card ≤ 153 by
    exact hmax (n * n - G.edgeFinset.card) G h2c hno hKcore le_rfl
  intro d
  induction d with
  | zero =>
    intro G _ h2c hno _ hdist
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
    intro G _ h2c hno hKcore' hdist
    by_cases hadd : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ ∀ c, k ≤ c → ¬ (cycleGraph c ⊑ addEdge G u v)
    · obtain ⟨u, v, huv, hnuv, hno'⟩ := hadd
      have hcard_lt : G.edgeFinset.card < (addEdge G u v).edgeFinset.card := by
        rw [card_edgeFinset_addEdge G huv hnuv]; omega
      have hKcore_add : ∀ w ∈ K, 7 ≤ ((addEdge G u v).neighborFinset w ∩ K).card := by
        intro w hw
        have hsub : G.neighborFinset w ∩ K ⊆ (addEdge G u v).neighborFinset w ∩ K := by
          intro z hz
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
          exact ⟨le_addEdge G u v hz.1, hz.2⟩
        exact le_trans (hKcore' w hw) (Finset.card_le_card hsub)
      have hle_max := ih (addEdge G u v) (isTwoConnected_mono (le_addEdge G u v) h2c) hno' hKcore_add (by omega)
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
      obtain ⟨H, _, hHge, hHcore, hHout, hHedges, hHmax⟩ :=
        disintegrate_to_core G a (k - a) n Finset.univ (by rw [Finset.card_univ]; exact hka_le)
          (by rw [Finset.card_univ]; omega)
      have hKsubH : K ⊆ H := hHmax K (Finset.subset_univ K) (fun v hv => by
        have := hKcore' v hv; dsimp [a, k] at *; omega)
      have hHge8 : 8 ≤ H.card := le_trans hK8 (Finset.card_le_card hKsubH)
      rw [card_edgeFinset_induce_univ, Finset.card_univ] at hHedges
      change G.edgeFinset.card ≤ (G.induce (H : Set V)).edgeFinset.card + a * (n - H.card) at hHedges
      rcases hHcore with hHcard_eq | hHmindeg
      · dsimp [a, k] at hHcard_eq; omega
      · have hHcard_gt : k - a + 1 ≤ H.card := by dsimp [a, k]; omega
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
        have hb5 : b ≤ 5 := by dsimp [k, a] at *; omega
        have hkop_le153 : kopFn n k b ≤ 153 := by
          have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
          rcases hb_cases with hb | hb | hb | hb <;>
            (rw [hb, hn33]; dsimp only [kopFn, k]; omega)
        exact le_trans hkop_b hkop_le153
private lemma k7_at_most_one_missing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (hH7 : H.card = 7)
    (he20 : 20 ≤ (G.induce (H : Set V)).edgeFinset.card)
    {u1 v1 u2 v2 : V} (hu1 : u1 ∈ H) (hv1 : v1 ∈ H) (hu2 : u2 ∈ H) (hv2 : v2 ∈ H)
    (hne1 : u1 ≠ v1) (hne2 : u2 ≠ v2)
    (hn1 : ¬ G.Adj u1 v1) (hn2 : ¬ G.Adj u2 v2) :
    (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
  by_contra hnot
  let e1 : Sym2 (H : Set V) := s(⟨u1, hu1⟩, ⟨v1, hv1⟩)
  let e2 : Sym2 (H : Set V) := s(⟨u2, hu2⟩, ⟨v2, hv2⟩)
  have he12 : e1 ≠ e2 := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
    · exact hnot (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
  have hdisj : Disjoint (G.induce (H : Set V)).edgeFinset ({e1, e2} : Finset (Sym2 (H : Set V))) := by
    rw [Finset.disjoint_right]
    intro e he hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hn1 (SimpleGraph.mem_edgeFinset.mp hmem)
    · exact hn2 (SimpleGraph.mem_edgeFinset.mp hmem)
  have hsub : (G.induce (H : Set V)).edgeFinset ∪ ({e1, e2} : Finset (Sym2 (H : Set V))) ⊆
      (⊤ : SimpleGraph (H : Set V)).edgeFinset := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with hg | rfl | rfl
    · induction e using Sym2.ind with
      | _ x y => exact SimpleGraph.mem_edgeFinset.mpr ((G.induce (H : Set V)).ne_of_adj (SimpleGraph.mem_edgeFinset.mp hg))
    · exact SimpleGraph.mem_edgeFinset.mpr (fun h => hne1 (congrArg Subtype.val h))
    · exact SimpleGraph.mem_edgeFinset.mpr (fun h => hne2 (congrArg Subtype.val h))
  have htop_card : (⊤ : SimpleGraph (H : Set V)).edgeFinset.card = 21 := by
    have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (H : Set V))
    have hcardH : Fintype.card (H : Set V) = 7 := (Fintype.card_coe H).trans hH7
    have hdeg : ∀ v : (H : Set V), (⊤ : SimpleGraph (H : Set V)).degree v = 6 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne : (⊤ : SimpleGraph (H : Set V)).neighborFinset v = Finset.univ.erase v := by
        ext w; simp [ne_comm]
      rw [hne, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardH]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, hcardH, smul_eq_mul] at h2
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair he12, htop_card] at hle
  omega
private lemma k7_paths_len5_len6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (hH7 : H.card = 7)
    (he20 : 20 ≤ (G.induce (H : Set V)).edgeFinset.card)
    {a b : V} (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) :
    (∃ p : Fin 7 → V, Function.Injective p ∧ p 0 = a ∧ p (Fin.last 6) = b ∧
      (∀ t : Fin 7, p t ∈ H) ∧ (∀ t : Fin 6, G.Adj (p t.castSucc) (p t.succ))) ∧
    (∃ q : Fin 6 → V, Function.Injective q ∧ q 0 = a ∧ q (Fin.last 5) = b ∧
      (∀ t : Fin 6, q t ∈ H) ∧ (∀ t : Fin 5, G.Adj (q t.castSucc) (q t.succ))) := by
  let R : Finset V := (H.erase a).erase b
  have hRcard : R.card = 5 := by
    have hb_in : b ∈ H.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha, hH7]
  let e : Fin 5 ≃ (R : Set V) := (Fintype.equivFinOfCardEq ((Fintype.card_coe R).trans hRcard)).symm
  let x : Fin 5 → V := fun i => (e i).1
  have hxH : ∀ i : Fin 5, x i ∈ H := fun i =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (e i).2).2).2
  have hxne_a : ∀ i : Fin 5, x i ≠ a := fun i =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (e i).2).2).1
  have hxne_b : ∀ i : Fin 5, x i ≠ b := fun i =>
    (Finset.mem_erase.mp (e i).2).1
  have hxinj : Function.Injective x := fun i j h => e.injective (Subtype.ext h)
  let v : Fin 7 → V := fun i =>
    match i.val with
    | 0 => a | 1 => x 0 | 2 => x 1 | 3 => x 2 | 4 => x 3 | 5 => x 4 | _ => b
  have hvH : ∀ i : Fin 7, v i ∈ H := by
    intro i; fin_cases i <;> first | exact ha | exact hb | exact hxH _
  have hvinj : Function.Injective v := by
    intro i j hEq
    fin_cases i <;> fin_cases j <;> dsimp [v] at hEq
    all_goals first
      | rfl
      | exact False.elim (hab hEq)
      | exact False.elim (hab hEq.symm)
      | exact False.elim (hxne_a _ hEq)
      | exact False.elim (hxne_a _ hEq.symm)
      | exact False.elim (hxne_b _ hEq)
      | exact False.elim (hxne_b _ hEq.symm)
      | (have := hxinj hEq; contradiction)
  have hchoose_path : ∀ (m : ℕ) (idx1 idx2 : Fin (m + 1) → Fin 7),
      Function.Injective idx1 → Function.Injective idx2 →
      idx1 0 = 0 → idx1 (Fin.last m) = 6 → idx2 0 = 0 → idx2 (Fin.last m) = 6 →
      (∀ t1 t2 : Fin m, ¬ ((idx1 t1.castSucc = idx2 t2.castSucc ∧ idx1 t1.succ = idx2 t2.succ) ∨
                           (idx1 t1.castSucc = idx2 t2.succ ∧ idx1 t1.succ = idx2 t2.castSucc))) →
      ∃ p : Fin (m + 1) → V, Function.Injective p ∧ p 0 = a ∧ p (Fin.last m) = b ∧
        (∀ t : Fin (m + 1), p t ∈ H) ∧ (∀ t : Fin m, G.Adj (p t.castSucc) (p t.succ)) := by
    intro m idx1 idx2 hi1 hi2 h10 h1l h20 h2l hdisj_e
    by_cases hall1 : ∀ t : Fin m, G.Adj (v (idx1 t.castSucc)) (v (idx1 t.succ))
    · refine ⟨fun t => v (idx1 t), hvinj.comp hi1, by simp [h10, v], by simp [h1l, v],
              fun t => hvH _, hall1⟩
    · push Not at hall1
      obtain ⟨t1, hnot1⟩ := hall1
      refine ⟨fun t => v (idx2 t), hvinj.comp hi2, by simp [h20, v], by simp [h2l, v],
              fun t => hvH _, fun t2 => ?_⟩
      by_contra hnot2
      have hne1 : v (idx1 t1.castSucc) ≠ v (idx1 t1.succ) := fun h =>
        (by have := congrArg Fin.val (hi1 (hvinj h)); simp at this : False)
      have hne2 : v (idx2 t2.castSucc) ≠ v (idx2 t2.succ) := fun h =>
        (by have := congrArg Fin.val (hi2 (hvinj h)); simp at this : False)
      rcases k7_at_most_one_missing G H hH7 he20 (hvH _) (hvH _) (hvH _) (hvH _) hne1 hne2 hnot1 hnot2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hdisj_e t1 t2 (Or.inl ⟨hvinj e1, hvinj e2⟩)
      · exact hdisj_e t1 t2 (Or.inr ⟨hvinj e1, hvinj e2⟩)
  constructor
  · let p1 : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
    let p2 : Fin 7 → Fin 7 := ![0, 3, 5, 2, 4, 1, 6]
    exact hchoose_path 6 p1 p2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · let q1 : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 6]
    let q2 : Fin 6 → Fin 7 := ![0, 2, 4, 1, 5, 6]
    exact hchoose_path 5 q1 q2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma cycle9_of_path6_edge {V : Type*} {G : SimpleGraph V} {H : Finset V}
    (p : Fin 7 → V) (hpinj : Function.Injective p) (hpH : ∀ t, p t ∈ H)
    (hpadj : ∀ t : Fin 6, G.Adj (p t.castSucc) (p t.succ))
    {u v : V} (huH : u ∉ H) (hvH : v ∉ H) (huv : G.Adj u v)
    (hua : G.Adj u (p 0)) (hvb : G.Adj v (p (Fin.last 6))) :
    cycleGraph 9 ⊑ G := by
  let q : Fin 9 → V := fun i =>
    if h : i.val < 7 then p ⟨i.val, h⟩
    else if i.val = 7 then v
    else u
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hqinj : Function.Injective q := by
    intro i j hEq
    dsimp only [q] at hEq
    split_ifs at hEq with hi7 hj7 hj7' hi7e hj7e hj7e'
    · exact Fin.ext (Fin.mk.inj (hpinj hEq))
    · exact False.elim (hvH (hEq ▸ hpH _))
    · exact False.elim (huH (hEq ▸ hpH _))
    · exact False.elim (hvH (hEq.symm ▸ hpH _))
    · exact Fin.ext (by omega)
    · exact False.elim (hne_uv hEq.symm)
    · exact False.elim (huH (hEq.symm ▸ hpH _))
    · exact False.elim (hne_uv hEq)
    · exact Fin.ext (by omega)
  have hqadj : ∀ i : Fin 9, G.Adj (q i) (q (i + 1)) := by
    intro i; fin_cases i <;> dsimp [q]
    · exact hpadj 0
    · exact hpadj 1
    · exact hpadj 2
    · exact hpadj 3
    · exact hpadj 4
    · exact hpadj 5
    · exact hvb.symm
    · exact huv.symm
    · exact hua
  exact cycleGraph_of_fin_adj (by omega) q hqinj hqadj
private lemma cycle9_of_path5_two_edges {V : Type*} {G : SimpleGraph V} {H : Finset V}
    (p : Fin 6 → V) (hpinj : Function.Injective p) (hpH : ∀ t, p t ∈ H)
    (hpadj : ∀ t : Fin 5, G.Adj (p t.castSucc) (p t.succ))
    {u1 w u2 : V} (hu1H : u1 ∉ H) (hwH : w ∉ H) (hu2H : u2 ∉ H)
    (hu12 : u1 ≠ u2) (h1w : G.Adj u1 w) (h2w : G.Adj u2 w)
    (h1a : G.Adj u1 (p 0)) (h2b : G.Adj u2 (p (Fin.last 5))) :
    cycleGraph 9 ⊑ G := by
  let q : Fin 9 → V := fun i =>
    if h : i.val < 6 then p ⟨i.val, h⟩
    else if i.val = 6 then u2
    else if i.val = 7 then w
    else u1
  have hne1w : u1 ≠ w := G.ne_of_adj h1w
  have hne2w : u2 ≠ w := G.ne_of_adj h2w
  have hqinj : Function.Injective q := by
    intro i j hEq
    dsimp only [q] at hEq
    split_ifs at hEq
    all_goals first
      | exact Fin.ext (by omega)
      | exact Fin.ext (Fin.mk.inj (hpinj hEq))
      | exact False.elim (hu1H (hEq ▸ hpH _))
      | exact False.elim (hu1H (hEq.symm ▸ hpH _))
      | exact False.elim (hu2H (hEq ▸ hpH _))
      | exact False.elim (hu2H (hEq.symm ▸ hpH _))
      | exact False.elim (hwH (hEq ▸ hpH _))
      | exact False.elim (hwH (hEq.symm ▸ hpH _))
      | exact False.elim (hu12 hEq)
      | exact False.elim (hu12 hEq.symm)
      | exact False.elim (hne1w hEq)
      | exact False.elim (hne1w hEq.symm)
      | exact False.elim (hne2w hEq)
      | exact False.elim (hne2w hEq.symm)
  have hqadj : ∀ i : Fin 9, G.Adj (q i) (q (i + 1)) := by
    intro i; fin_cases i <;> dsimp [q]
    · exact hpadj 0
    · exact hpadj 1
    · exact hpadj 2
    · exact hpadj 3
    · exact hpadj 4
    · exact h2b.symm
    · exact h2w
    · exact h1w.symm
    · exact h1a
  exact cycleGraph_of_fin_adj (by omega) q hqinj hqadj
private def sav15 (b : ℕ) : ℕ :=
  match b with | 0 => 0 | 1 => 5 | 2 => 9 | 3 => 12 | 4 => 14 | _ => 15
private lemma sav15_step (b : ℕ) : min 6 (1 + b) + sav15 (b + 1) ≤ 6 + sav15 b := by
  match b with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | n + 5 => simp [sav15]
private lemma card_edgeFinset_erase_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) (hx : x ∈ S) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.induce ((S.erase x) : Set V)).edgeFinset.card + (G.neighborFinset x ∩ S.erase x).card := by
  rw [card_edgeFinset_induce_eq, card_edgeFinset_induce_eq]
  let E_all := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
  let E_no := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S.erase x)
  let E_x := G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∈ S) ∧ x ∈ e)
  have hdisj : Disjoint E_no E_x := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_erase.mp ((Finset.mem_filter.mp h1).2 x (Finset.mem_filter.mp h2).2.2)).1 rfl
  have hunion : E_no ∪ E_x = E_all := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter, E_no, E_x, E_all]
    constructor
    · rintro (⟨he, h1⟩ | ⟨he, h1, _⟩)
      · exact ⟨he, fun v hv => (Finset.mem_erase.mp (h1 v hv)).2⟩
      · exact ⟨he, h1⟩
    · rintro ⟨he, h1⟩
      by_cases hxe : x ∈ e
      · exact Or.inr ⟨he, h1, hxe⟩
      · exact Or.inl ⟨he, fun v hv => Finset.mem_erase.mpr ⟨fun h => hxe (h ▸ hv), h1 v hv⟩⟩
  have hEx_card : E_x.card = (G.neighborFinset x ∩ S.erase x).card := by
    symm
    apply Finset.card_bij (fun y _ => s(x, y))
    · intro y hy
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase] at hy
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hy.1, ?_, Sym2.mem_mk_left x y⟩
      intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hx
      · exact hy.2.2
    · intro y1 _ y2 _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      obtain ⟨heG, heS, hxe⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u w =>
        have hadj : G.Adj u w := SimpleGraph.mem_edgeFinset.mp heG
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · refine ⟨w, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj,
            Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, heS w (Sym2.mem_mk_right _ _)⟩⟩, rfl⟩
        · refine ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm,
            Finset.mem_erase.mpr ⟨G.ne_of_adj hadj, heS u (Sym2.mem_mk_left _ _)⟩⟩, Sym2.eq_swap⟩
  change E_all.card = E_no.card + (G.neighborFinset x ∩ S.erase x).card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hEx_card]
private lemma disintegrate_6_or_core8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ d : ℕ, ∀ S : Finset V, 7 ≤ S.card → S.card - 7 ≤ d →
      (∃ K : Finset V, 8 ≤ K.card ∧ ∀ v ∈ K, 7 ≤ (G.neighborFinset v ∩ K).card) ∨
      (∃ H : Finset V, H ⊆ S ∧ H.card = 7 ∧
        (G.induce (S : Set V)).edgeFinset.card ≤ (G.induce (H : Set V)).edgeFinset.card + 6 * (S.card - 7) ∧
        (∀ B : Finset V, B ⊆ S \ H →
          (∀ v ∈ B, (G.neighborFinset v ∩ (S \ B)).card ≤ 1) →
          (G.induce (S : Set V)).edgeFinset.card + sav15 B.card ≤
            (G.induce (H : Set V)).edgeFinset.card + 6 * (S.card - 7))) := by
  intro d
  induction d with
  | zero =>
    intro S h7 hle
    have hS7 : S.card = 7 := by omega
    right
    refine ⟨S, Finset.Subset.rfl, hS7, by omega, fun B hB _ => ?_⟩
    have hBe : B = ∅ := by
      have : S \ S = ∅ := Finset.sdiff_self S
      rw [this] at hB; exact Finset.subset_empty.mp hB
    rw [hBe]; simp [sav15]
  | succ d ih =>
    intro S h7 hle
    by_cases hS7 : S.card = 7
    · right
      refine ⟨S, Finset.Subset.rfl, hS7, by omega, fun B hB _ => ?_⟩
      have hBe : B = ∅ := by rw [Finset.sdiff_self] at hB; exact Finset.subset_empty.mp hB
      rw [hBe]; simp [sav15]
    · by_cases hcore : ∀ v ∈ S, 7 ≤ (G.neighborFinset v ∩ S).card
      · exact Or.inl ⟨S, by omega, hcore⟩
      · push Not at hcore
        obtain ⟨x, hxS, hdegx⟩ := hcore
        let S' := S.erase x
        have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem hxS
        rcases ih S' (by omega) (by omega) with hK | ⟨H, hHS', hH7, heS', hsavS'⟩
        · exact Or.inl hK
        · right
          have hHS : H ⊆ S := hHS'.trans (Finset.erase_subset x S)
          have heq : (G.induce (S : Set V)).edgeFinset.card =
              (G.induce (S' : Set V)).edgeFinset.card + (G.neighborFinset x ∩ S').card :=
            card_edgeFinset_erase_eq G S x hxS
          have hdx' : (G.neighborFinset x ∩ S').card ≤ 6 := by
            have hsub : G.neighborFinset x ∩ S' ⊆ G.neighborFinset x ∩ S :=
              Finset.inter_subset_inter_left (Finset.erase_subset x S)
            have := Finset.card_le_card hsub; omega
          refine ⟨H, hHS, hH7, by omega, fun B hB hBdeg => ?_⟩
          let B' := B.erase x
          have hB'sub : B' ⊆ S' \ H := by
            intro v hv
            have hv' := Finset.mem_erase.mp hv
            have hvs := Finset.mem_sdiff.mp (hB hv'.2)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv'.1, hvs.1⟩, hvs.2⟩
          have hB'deg : ∀ v ∈ B', (G.neighborFinset v ∩ (S' \ B')).card ≤ 1 := by
            intro v hv
            have hvB : v ∈ B := (Finset.mem_erase.mp hv).2
            have hsub : G.neighborFinset v ∩ (S' \ B') ⊆ G.neighborFinset v ∩ (S \ B) := by
              intro w hw
              rw [Finset.mem_inter, Finset.mem_sdiff] at hw ⊢
              refine ⟨hw.1, (Finset.mem_erase.mp hw.2.1).2, fun hwB => hw.2.2 ?_⟩
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw.2.1).1, hwB⟩
            exact le_trans (Finset.card_le_card hsub) (hBdeg v hvB)
          have hih := hsavS' B' hB'sub hB'deg
          by_cases hxB : x ∈ B
          · have hBcard : B.card = B'.card + 1 := by
              have hcer : B'.card = B.card - 1 := Finset.card_erase_of_mem hxB
              have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, hxB⟩
              omega
            have hdxB : (G.neighborFinset x ∩ S').card ≤ min 6 (1 + B'.card) := by
              refine le_min hdx' ?_
              have hsub : G.neighborFinset x ∩ S' ⊆ (G.neighborFinset x ∩ (S \ B)) ∪ B' := by
                intro w hw
                rw [Finset.mem_inter, Finset.mem_erase] at hw
                rw [Finset.mem_union]
                by_cases hwB : w ∈ B
                · exact Or.inr (Finset.mem_erase.mpr ⟨hw.2.1, hwB⟩)
                · exact Or.inl (Finset.mem_inter.mpr ⟨hw.1, Finset.mem_sdiff.mpr ⟨hw.2.2, hwB⟩⟩)
              have h1 := Finset.card_le_card hsub
              have h2 := Finset.card_union_le (G.neighborFinset x ∩ (S \ B)) B'
              have h3 := hBdeg x hxB
              omega
            have hstep := sav15_step B'.card
            rw [hBcard]; omega
          · have hB'eq : B' = B := Finset.erase_eq_of_notMem hxB
            rw [hB'eq] at hih; omega
private theorem full_2conn_33_le_175
    (G : SimpleGraph (Fin 33)) [DecidableRel G.Adj]
    (h2c : IsTwoConnected G)
    (hno9 : ¬ (cycleGraph 9 ⊑ G))
    (hno13 : ∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G))
    (hAlpha : ∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) :
    G.edgeFinset.card ≤ 175 := by
  rcases disintegrate_6_or_core8 G 33 Finset.univ (by simp) (by simp) with
    ⟨K, hK8, hKcore⟩ | ⟨H, _, hH7, heH, hsav⟩
  · have := kopylov_core_ge8 G h2c (Fintype.card_fin 33) hno13 K hK8 hKcore; omega
  · rw [card_edgeFinset_induce_univ, Finset.card_univ, Fintype.card_fin] at heH hsav
    by_cases he19 : (G.induce (H : Set (Fin 33))).edgeFinset.card ≤ 19
    · omega
    · have he20 : 20 ≤ (G.induce (H : Set (Fin 33))).edgeFinset.card := by omega
      let A : Finset (Fin 33) := (Finset.univ \ H).filter (fun x => 2 ≤ (G.neighborFinset x ∩ H).card)
      let B : Finset (Fin 33) := (Finset.univ \ H) \ A
      have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
        intro u hu v hv huv
        have huH : u ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
        have hvH : v ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hdu : 2 ≤ (G.neighborFinset u ∩ H).card := (Finset.mem_filter.mp hu).2
        have hdv : 2 ≤ (G.neighborFinset v ∩ H).card := (Finset.mem_filter.mp hv).2
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ H).card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset v ∩ H).erase a).card by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset v ∩ H) (a := a); omega)
        have hba : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        have ha' := Finset.mem_inter.mp ha
        have hb' := Finset.mem_inter.mp (Finset.mem_erase.mp hb).2
        obtain ⟨⟨p, hpinj, hp0, hpl, hpH, hpadj⟩, _⟩ := k7_paths_len5_len6 G H hH7 he20 ha'.2 hb'.2 hba
        exact hno9 (cycle9_of_path6_edge p hpinj hpH hpadj huH hvH huv
          (hp0.symm ▸ (SimpleGraph.mem_neighborFinset G u a).mp ha'.1)
          (hpl.symm ▸ (SimpleGraph.mem_neighborFinset G v b).mp hb'.1))
      have hA_le13 : A.card ≤ 13 := hAlpha A hA_indep
      have hB_ge13 : 13 ≤ B.card := by
        have hAsub : A ⊆ Finset.univ \ H := Finset.filter_subset _ _
        have hUcard : (Finset.univ \ H).card = 26 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, Fintype.card_fin, hH7]
        rw [Finset.card_sdiff_of_subset hAsub, hUcard]; omega
      have hB_deg : ∀ v ∈ B, (G.neighborFinset v ∩ (Finset.univ \ B)).card ≤ 1 := by
        intro v hv
        have hvS := Finset.mem_sdiff.mp hv
        have hvH : v ∉ H := (Finset.mem_sdiff.mp hvS.1).2
        have hdvH : (G.neighborFinset v ∩ H).card ≤ 1 := by
          by_contra h2; exact hvS.2 (Finset.mem_filter.mpr ⟨hvS.1, by omega⟩)
        have hUB : Finset.univ \ B = H ∪ A := by
          ext w; simp only [B, A, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [hUB]
        by_contra hge2
        obtain ⟨w1, hw1, w2, hw2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v ∩ (H ∪ A)).card)
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union] at hw1 hw2
        rcases hw1.2 with h1H | h1A <;> rcases hw2.2 with h2H | h2A
        · have hpair : ({w1, w2} : Finset (Fin 33)) ⊆ G.neighborFinset v ∩ H := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw1.1, h1H⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw2.1, h2H⟩
          have := Finset.card_le_card hpair; rw [Finset.card_pair hne12] at this; omega
        ·
          have hw2H : w2 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2A).1).2
          have hdw2 : 2 ≤ (G.neighborFinset w2 ∩ H).card := (Finset.mem_filter.mp h2A).2
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset w2 ∩ H).erase w1).card by
            have := Finset.pred_card_le_card_erase (s := G.neighborFinset w2 ∩ H) (a := w1); omega)
          have hne_b : w1 ≠ b := (Finset.mem_erase.mp hb).1.symm
          have hb' := Finset.mem_inter.mp (Finset.mem_erase.mp hb).2
          obtain ⟨⟨p, hpinj, hp0, hpl, hpH, hpadj⟩, _⟩ := k7_paths_len5_len6 G H hH7 he20 h1H hb'.2 hne_b
          exact hno9 (cycle9_of_path6_edge p hpinj hpH hpadj hvH hw2H hw2.1
            (hp0.symm ▸ hw1.1) (hpl.symm ▸ (SimpleGraph.mem_neighborFinset G w2 b).mp hb'.1))
        ·
          have hw1H : w1 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1A).1).2
          have hdw1 : 2 ≤ (G.neighborFinset w1 ∩ H).card := (Finset.mem_filter.mp h1A).2
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset w1 ∩ H).erase w2).card by
            have := Finset.pred_card_le_card_erase (s := G.neighborFinset w1 ∩ H) (a := w2); omega)
          have hne_b : w2 ≠ b := (Finset.mem_erase.mp hb).1.symm
          have hb' := Finset.mem_inter.mp (Finset.mem_erase.mp hb).2
          obtain ⟨⟨p, hpinj, hp0, hpl, hpH, hpadj⟩, _⟩ := k7_paths_len5_len6 G H hH7 he20 h2H hb'.2 hne_b
          exact hno9 (cycle9_of_path6_edge p hpinj hpH hpadj hvH hw1H hw1.1
            (hp0.symm ▸ hw2.1) (hpl.symm ▸ (SimpleGraph.mem_neighborFinset G w1 b).mp hb'.1))
        ·
          have hw1H : w1 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1A).1).2
          have hw2H : w2 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2A).1).2
          have hdw1 : 2 ≤ (G.neighborFinset w1 ∩ H).card := (Finset.mem_filter.mp h1A).2
          have hdw2 : 2 ≤ (G.neighborFinset w2 ∩ H).card := (Finset.mem_filter.mp h2A).2
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w1 ∩ H).card)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset w2 ∩ H).erase a).card by
            have := Finset.pred_card_le_card_erase (s := G.neighborFinset w2 ∩ H) (a := a); omega)
          have hne_ab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          have ha' := Finset.mem_inter.mp ha
          have hb' := Finset.mem_inter.mp (Finset.mem_erase.mp hb).2
          obtain ⟨_, ⟨p, hpinj, hp0, hpl, hpH, hpadj⟩⟩ := k7_paths_len5_len6 G H hH7 he20 ha'.2 hb'.2 hne_ab
          exact hno9 (cycle9_of_path5_two_edges p hpinj hpH hpadj hw1H hvH hw2H hne12
            hw1.1.symm hw2.1.symm
            (hp0.symm ▸ (SimpleGraph.mem_neighborFinset G w1 a).mp ha'.1)
            (hpl.symm ▸ (SimpleGraph.mem_neighborFinset G w2 b).mp hb'.1))
      have hres := hsav B (Finset.sdiff_subset) hB_deg
      have hsav15 : sav15 B.card = 15 := by
        obtain ⟨k, hk⟩ : ∃ k, B.card = k + 5 := ⟨B.card - 5, by omega⟩
        rw [hk]; simp [sav15]
      have hHe21 : (G.induce (H : Set (Fin 33))).edgeFinset.card ≤ 21 := by
        have h := card_edgeFinset_induce_le G H; rw [hH7] at h; omega
      rw [hsav15] at hres; omega
private lemma attach_of_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B' : Finset V)
    (hcov : A ∪ B' = Finset.univ) (hinter : (A ∩ B').card ≤ 1)
    (hno : ∀ x ∈ A, ∀ y ∈ B', x ∉ B' → y ∉ A → ¬ G.Adj x y)
    (S : Finset V) (hSA : S ⊆ A)
    (hIH : ∀ (u v : (A : Set V)) (hu : u.1 ∉ S) (hv : v.1 ∉ S),
      ((G.induce (A : Set V)).induce {w : (A : Set V) | w.1 ∉ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
      ∀ x ∈ S, ∀ y ∈ S, G.Adj u.1 x → G.Adj v.1 y → x = y) :
    ∀ u v : V, (hu : u ∉ S) → (hv : v ∉ S) →
      (G.induce (S : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
      ∀ x ∈ S, ∀ y ∈ S, G.Adj u x → G.Adj v y → x = y := by
  intro u v hu hv hreach x hxS y hyS hux hvy
  have hmemAB : ∀ w : V, w ∈ A ∨ w ∈ B' := fun w => Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ w)
  have hB'_only_inter : ∀ w : V, w ∉ A → ∀ z ∈ S, G.Adj w z → z ∈ A ∩ B' := by
    intro w hwA z hzS hwz
    have hwB' : w ∈ B' := (hmemAB w).resolve_left hwA
    have hzA : z ∈ A := hSA hzS
    by_contra hnot
    have hznotB' : z ∉ B' := fun h => hnot (Finset.mem_inter.mpr ⟨hzA, h⟩)
    exact hno z hzA w hwB' hznotB' hwA hwz.symm
  by_cases huA : u ∈ A
  · by_cases hvA : v ∈ A
    ·
      obtain ⟨wk⟩ := hreach
      by_cases hstay : ∀ z ∈ wk.support, z.1 ∈ A
      ·
        let liftW : ∀ {a b : ↑(S : Set V)ᶜ} (w : (G.induce (S : Set V)ᶜ).Walk a b)
            (hst : ∀ z ∈ w.support, z.1 ∈ A),
            ((G.induce (A : Set V)).induce {t : (A : Set V) | t.1 ∉ S}).Reachable
              ⟨⟨a.1, hst a (by simp)⟩, a.2⟩ ⟨⟨b.1, hst b (by simp)⟩, b.2⟩ := by
          intro a b w hst
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p q r hpq w' ih =>
            have hpA : p.1 ∈ A := hst p (by simp)
            have hqA : q.1 ∈ A := hst q (by simp)
            have hst' : ∀ z ∈ w'.support, z.1 ∈ A := fun z hz => hst z (by simp [hz])
            exact (SimpleGraph.Adj.reachable (show ((G.induce (A : Set V)).induce {t : (A : Set V) | t.1 ∉ S}).Adj
              ⟨⟨p.1, hpA⟩, p.2⟩ ⟨⟨q.1, hqA⟩, q.2⟩ from hpq)).trans (ih hst')
        exact hIH ⟨u, huA⟩ ⟨v, hvA⟩ hu hv (liftW wk hstay) x hxS y hyS hux hvy
      ·
        push Not at hstay
        obtain ⟨z0, hz0sup, hz0notA⟩ := hstay
        have hstep_to_inter : ∀ {a b : ↑(S : Set V)ᶜ} (w : (G.induce (S : Set V)ᶜ).Walk a b)
            (haA : a.1 ∈ A), (∃ z ∈ w.support, z.1 ∉ A) →
            ∃ (c : V) (hcI : c ∈ A ∩ B') (hcS : c ∉ S),
              ((G.induce (A : Set V)).induce {t : (A : Set V) | t.1 ∉ S}).Reachable
                ⟨⟨a.1, haA⟩, a.2⟩ ⟨⟨c, (Finset.mem_inter.mp hcI).1⟩, hcS⟩ := by
          intro a b w haA hex
          induction w with
          | nil =>
            obtain ⟨z, hz, hznotA⟩ := hex
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            rw [hz] at hznotA; exact False.elim (hznotA haA)
          | @cons p q r hpq w' ih =>
            by_cases hqA : q.1 ∈ A
            · have hex' : ∃ z ∈ w'.support, z.1 ∉ A := by
                obtain ⟨z, hz, hzn⟩ := hex
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hzw
                · exact False.elim (hzn haA)
                · exact ⟨z, hzw, hzn⟩
              obtain ⟨c, hcI, hcS, hrc⟩ := ih hqA hex'
              exact ⟨c, hcI, hcS, (SimpleGraph.Adj.reachable (show ((G.induce (A : Set V)).induce _).Adj
                ⟨⟨p.1, haA⟩, p.2⟩ ⟨⟨q.1, hqA⟩, q.2⟩ from hpq)).trans hrc⟩
            ·
              have hpB' : p.1 ∈ B' := by
                by_contra hnot
                exact hno p.1 haA q.1 ((hmemAB q.1).resolve_left hqA) hnot hqA hpq
              exact ⟨p.1, Finset.mem_inter.mpr ⟨haA, hpB'⟩, p.2, SimpleGraph.Reachable.refl _⟩
        obtain ⟨c1, hc1I, hc1S, hr1⟩ := hstep_to_inter wk huA ⟨z0, hz0sup, hz0notA⟩
        obtain ⟨c2, hc2I, hc2S, hr2⟩ := hstep_to_inter wk.reverse hvA ⟨z0, by simpa [SimpleGraph.Walk.support_reverse] using hz0sup, hz0notA⟩
        have hc12 : c1 = c2 := Finset.card_le_one.mp hinter c1 hc1I c2 hc2I
        subst hc12
        exact hIH ⟨u, huA⟩ ⟨v, hvA⟩ hu hv (hr1.trans hr2.symm) x hxS y hyS hux hvy
    ·
      have hyI : y ∈ A ∩ B' := hB'_only_inter v hvA y hyS hvy
      obtain ⟨wk⟩ := hreach
      have hstep_to_inter : ∀ {a b : ↑(S : Set V)ᶜ} (w : (G.induce (S : Set V)ᶜ).Walk a b),
          a.1 ∈ A → b.1 ∉ A → ∃ c ∈ A ∩ B', c ∉ S := by
        intro a b w haA hbnotA
        induction w with
        | nil => exact False.elim (hbnotA haA)
        | @cons p q r hpq w' ih =>
          by_cases hqA : q.1 ∈ A
          · exact ih hqA hbnotA
          · have hpB' : p.1 ∈ B' := by
              by_contra hnot; exact hno p.1 haA q.1 ((hmemAB q.1).resolve_left hqA) hnot hqA hpq
            exact ⟨p.1, Finset.mem_inter.mpr ⟨haA, hpB'⟩, p.2⟩
      obtain ⟨c, hcI, hcS⟩ := hstep_to_inter wk huA hvA
      have : c = y := Finset.card_le_one.mp hinter c hcI y hyI
      exact False.elim (hcS (this ▸ hyS))
  · by_cases hvA : v ∈ A
    ·
      have hxI : x ∈ A ∩ B' := hB'_only_inter u huA x hxS hux
      obtain ⟨wk⟩ := hreach.symm
      have hstep_to_inter : ∀ {a b : ↑(S : Set V)ᶜ} (w : (G.induce (S : Set V)ᶜ).Walk a b),
          a.1 ∈ A → b.1 ∉ A → ∃ c ∈ A ∩ B', c ∉ S := by
        intro a b w haA hbnotA
        induction w with
        | nil => exact False.elim (hbnotA haA)
        | @cons p q r hpq w' ih =>
          by_cases hqA : q.1 ∈ A
          · exact ih hqA hbnotA
          · have hpB' : p.1 ∈ B' := by
              by_contra hnot; exact hno p.1 haA q.1 ((hmemAB q.1).resolve_left hqA) hnot hqA hpq
            exact ⟨p.1, Finset.mem_inter.mpr ⟨haA, hpB'⟩, p.2⟩
      obtain ⟨c, hcI, hcS⟩ := hstep_to_inter wk hvA huA
      have : c = x := Finset.card_le_one.mp hinter c hcI x hxI
      exact False.elim (hcS (this ▸ hxS))
    ·
      exact Finset.card_le_one.mp hinter x (hB'_only_inter u huA x hxS hux) y (hB'_only_inter v hvA y hyS hvy)
private theorem block_cut_decomp_attach :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 1 ≤ n →
      ∃ Bs : List (Finset V),
        (∀ B ∈ Bs, IsBlock G B) ∧
        (Bs.map (fun B => B.card - 1)).sum ≤ n - 1 ∧
        G.edgeFinset.card =
          (Bs.map (fun (B : Finset V) => (G.induce (B : Set V)).edgeFinset.card)).sum ∧
        (∀ B ∈ Bs, ∀ u v : V, (hu : u ∉ B) → (hv : v ∉ B) →
          (G.induce (B : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
          ∀ x ∈ B, ∀ y ∈ B, G.Adj u x → G.Adj v y → x = y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn
    by_cases hn1 : n = 1
    · refine ⟨[], by simp, by simp, ?_, by simp⟩
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hempty : G.edgeFinset = ∅ := by
        ext e; induction e using Sym2.ind with
        | _ x y => simp only [mem_edgeFinset, mem_edgeSet, Finset.notMem_empty, iff_false]
                   intro h; exact G.ne_of_adj h (Subsingleton.elim x y)
      simp [hempty]
    have hn2 : 2 ≤ Fintype.card V := by omega
    classical
    rcases exists_split_or_twoConn G hn2 with
      ⟨A, B', hcov, hinter, hA1, hAlt, hB1, hBlt, hno⟩ |
      ⟨A, B', c0, hcov, hinter, hA2, hAlt, hB2, hBlt, hno⟩ |
      ⟨h2, hadj_all⟩ | h2conn
    ·
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B' : Set V)} = B'.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B'.card = n := by
        have hdisj : Disjoint A B' := Finset.disjoint_iff_inter_eq_empty.mpr hinter
        have := Finset.card_union_of_disjoint hdisj
        rw [hcov, Finset.card_univ, hcard] at this; omega
      obtain ⟨BsA, hblkA, hvA, heA, hattA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA hA1
      obtain ⟨BsB, hblkB, hvB, heB, hattB⟩ := ih B'.card (by omega) (G.induce (B' : Set V)) hcardB hB1
      let liftA : Finset (A : Set V) → Finset V := fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset (B' : Set V) → Finset V := fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_⟩
      · intro S hS; rw [List.mem_append, List.mem_map, List.mem_map] at hS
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
          congr 1; apply List.map_congr_left; intro S _; exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B' : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _; exact (card_edgeFinset_induce_map G B' S).symm
        rw [h1, h2, ← heA, ← heB]
        exact card_edgeFinset_split G A B' hcov (by rw [hinter]; simp) (fun x hx y hy _ _ => hno x hx y hy)
      · intro S hS; rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · refine attach_of_split G A B' hcov (by rw [hinter]; simp) (fun x hx y hy _ _ => hno x hx y hy)
            (liftA S0) (fun v hv => by obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hv; exact z.2) ?_
          intro u v hu hv hreach x hx y hy hux hvy
          have hu0 : u ∉ S0 := fun h => hu (Finset.mem_map.mpr ⟨u, h, rfl⟩)
          have hv0 : v ∉ S0 := fun h => hv (Finset.mem_map.mpr ⟨v, h, rfl⟩)
          obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
          obtain ⟨w⟩ := hreach
          let emb : ((G.induce (A : Set V)).induce {t : (A : Set V) | t.1 ∉ liftA S0}) →g
                    ((G.induce (A : Set V)).induce (S0 : Set (A : Set V))ᶜ) :=
            ⟨fun t => ⟨t.1, fun h => t.2 (Finset.mem_map.mpr ⟨t.1, h, rfl⟩)⟩, fun h => h⟩
          exact congrArg Subtype.val (hattA S0 hS0 u v hu0 hv0 ⟨w.map emb⟩ x0 hx0 y0 hy0 hux hvy)
        · refine attach_of_split G B' A (by rw [Finset.union_comm, hcov]) (by rw [Finset.inter_comm, hinter]; simp)
            (fun x hx y hy _ _ hadj => hno y hy x hx hadj.symm)
            (liftB S0) (fun v hv => by obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hv; exact z.2) ?_
          intro u v hu hv hreach x hx y hy hux hvy
          have hu0 : u ∉ S0 := fun h => hu (Finset.mem_map.mpr ⟨u, h, rfl⟩)
          have hv0 : v ∉ S0 := fun h => hv (Finset.mem_map.mpr ⟨v, h, rfl⟩)
          obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
          obtain ⟨w⟩ := hreach
          let emb : ((G.induce (B' : Set V)).induce {t : (B' : Set V) | t.1 ∉ liftB S0}) →g
                    ((G.induce (B' : Set V)).induce (S0 : Set (B' : Set V))ᶜ) :=
            ⟨fun t => ⟨t.1, fun h => t.2 (Finset.mem_map.mpr ⟨t.1, h, rfl⟩)⟩, fun h => h⟩
          exact congrArg Subtype.val (hattB S0 hS0 u v hu0 hv0 ⟨w.map emb⟩ x0 hx0 y0 hy0 hux hvy)
    ·
      have hcardA : Fintype.card {v : V // v ∈ (A : Set V)} = A.card := by simp [Fintype.card_coe]
      have hcardB : Fintype.card {v : V // v ∈ (B' : Set V)} = B'.card := by simp [Fintype.card_coe]
      have hsumAB : A.card + B'.card = n + 1 := by
        have hiu := Finset.card_union_add_card_inter A B'
        rw [hcov, hinter, Finset.card_univ, hcard, Finset.card_singleton] at hiu; omega
      have hno' : ∀ x ∈ A, ∀ y ∈ B', x ∉ B' → y ∉ A → ¬ G.Adj x y := by
        intro x hxA y hyB hxnotB hynotA
        have hxc : x ≠ c0 := fun h => hxnotB (by rw [h]; exact (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c0)).2)
        have hyc : y ≠ c0 := fun h => hynotA (by rw [h]; exact (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c0)).1)
        exact hno x hxA y hyB hxc hyc
      obtain ⟨BsA, hblkA, hvA, heA, hattA⟩ := ih A.card (by omega) (G.induce (A : Set V)) hcardA (by omega)
      obtain ⟨BsB, hblkB, hvB, heB, hattB⟩ := ih B'.card (by omega) (G.induce (B' : Set V)) hcardB (by omega)
      let liftA : Finset (A : Set V) → Finset V := fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      let liftB : Finset (B' : Set V) → Finset V := fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨BsA.map liftA ++ BsB.map liftB, ?_, ?_, ?_, ?_⟩
      · intro S hS; rw [List.mem_append, List.mem_map, List.mem_map] at hS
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
          congr 1; apply List.map_congr_left; intro S _; exact (card_edgeFinset_induce_map G A S).symm
        have h2 : (BsB.map ((fun (S : Finset V) => (G.induce (S : Set V)).edgeFinset.card) ∘ liftB)).sum =
            (BsB.map (fun (S : Finset _) => ((G.induce (B' : Set V)).induce (S : Set _)).edgeFinset.card)).sum := by
          congr 1; apply List.map_congr_left; intro S _; exact (card_edgeFinset_induce_map G B' S).symm
        rw [h1, h2, ← heA, ← heB]
        exact card_edgeFinset_split G A B' hcov (by rw [hinter]; simp) hno'
      · intro S hS; rw [List.mem_append, List.mem_map, List.mem_map] at hS
        rcases hS with ⟨S0, hS0, rfl⟩ | ⟨S0, hS0, rfl⟩
        · refine attach_of_split G A B' hcov (by rw [hinter]; simp) hno'
            (liftA S0) (fun v hv => by obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hv; exact z.2) ?_
          intro u v hu hv hreach x hx y hy hux hvy
          have hu0 : u ∉ S0 := fun h => hu (Finset.mem_map.mpr ⟨u, h, rfl⟩)
          have hv0 : v ∉ S0 := fun h => hv (Finset.mem_map.mpr ⟨v, h, rfl⟩)
          obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
          obtain ⟨w⟩ := hreach
          let emb : ((G.induce (A : Set V)).induce {t : (A : Set V) | t.1 ∉ liftA S0}) →g
                    ((G.induce (A : Set V)).induce (S0 : Set (A : Set V))ᶜ) :=
            ⟨fun t => ⟨t.1, fun h => t.2 (Finset.mem_map.mpr ⟨t.1, h, rfl⟩)⟩, fun h => h⟩
          exact congrArg Subtype.val (hattA S0 hS0 u v hu0 hv0 ⟨w.map emb⟩ x0 hx0 y0 hy0 hux hvy)
        · refine attach_of_split G B' A (by rw [Finset.union_comm, hcov]) (by rw [Finset.inter_comm, hinter]; simp)
            (fun x hx y hy h1 h2 hadj => hno' y hy x hx h2 h1 hadj.symm)
            (liftB S0) (fun v hv => by obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hv; exact z.2) ?_
          intro u v hu hv hreach x hx y hy hux hvy
          have hu0 : u ∉ S0 := fun h => hu (Finset.mem_map.mpr ⟨u, h, rfl⟩)
          have hv0 : v ∉ S0 := fun h => hv (Finset.mem_map.mpr ⟨v, h, rfl⟩)
          obtain ⟨x0, hx0, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨y0, hy0, rfl⟩ := Finset.mem_map.mp hy
          obtain ⟨w⟩ := hreach
          let emb : ((G.induce (B' : Set V)).induce {t : (B' : Set V) | t.1 ∉ liftB S0}) →g
                    ((G.induce (B' : Set V)).induce (S0 : Set (B' : Set V))ᶜ) :=
            ⟨fun t => ⟨t.1, fun h => t.2 (Finset.mem_map.mpr ⟨t.1, h, rfl⟩)⟩, fun h => h⟩
          exact congrArg Subtype.val (hattB S0 hS0 u v hu0 hv0 ⟨w.map emb⟩ x0 hx0 y0 hy0 hux hvy)
    ·
      refine ⟨[Finset.univ], ?_, by simp [hcard], ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        left
        obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp (by simp [h2] : 1 < (Finset.univ : Finset V).card)
        exact ⟨by simp [h2], u, Finset.mem_univ u, v, Finset.mem_univ v, huv, hadj_all u v huv⟩
      · simp only [List.map_singleton, List.sum_singleton, card_edgeFinset_induce_univ]
      · intro B hB u _ hu; simp only [List.mem_singleton] at hB; subst hB; exact False.elim (hu (Finset.mem_univ u))
    ·
      refine ⟨[Finset.univ], ?_, by simp [hcard], ?_, ?_⟩
      · intro B hB; simp only [List.mem_singleton] at hB; subst hB
        right
        refine ⟨by simp [h2conn.1], fun z => ?_⟩
        have hconnz := h2conn.2 z.val
        let iso : (G.induce {u : V | u ≠ z.val}) →g ((G.induce ((Finset.univ : Finset V) : Set V)).induce {u | u ≠ z}) :=
          ⟨fun x => ⟨⟨x.1, Finset.mem_univ _⟩, fun h => x.2 (congrArg Subtype.val h)⟩, fun hadj => hadj⟩
        have : Nonempty ↑{u : ↑((Finset.univ : Finset V) : Set V) | u ≠ z} := by
          obtain ⟨x⟩ := hconnz.nonempty; exact ⟨iso x⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨w⟩ := hconnz.preconnected ⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩ ⟨b.1.1, fun h => b.2 (Subtype.ext h)⟩
        exact ⟨w.map iso⟩
      · simp only [List.map_singleton, List.sum_singleton, card_edgeFinset_induce_univ]
      · intro B hB u _ hu; simp only [List.mem_singleton] at hB; subst hB; exact False.elim (hu (Finset.mem_univ u))
private def dpBollK13_m32 (n : ℕ) : ℕ :=
  ([0, 0, 1, 3, 6, 10, 15, 21, 28, 29, 31, 34, 38, 43, 49, 56, 64, 72,
    81, 90, 99, 105, 111, 117, 123, 129, 135, 141, 147, 153, 159, 165, 171, 172][n]?).getD 0
private lemma dpBollK13_m32_step :
    ∀ n : Fin 34, ∀ m : Fin 33, 2 ≤ m.val → m.val ≤ n.val →
      bBollK13 m.val + dpBollK13_m32 (n.val + 1 - m.val) ≤ dpBollK13_m32 n.val := by decide
private lemma bip20_24_arith :
    ∀ m : Fin 25, 20 ≤ m.val → m.val * m.val / 4 + dpBollK13 (34 - m.val) ≤ 175 := by decide
private lemma bip_le_bBollK13_19 : ∀ m : Fin 20, m.val * m.val / 4 ≤ bBollK13 m.val := by decide
private lemma deg_sum_eq_two_edges (G : SimpleGraph (Fin 33)) :
    ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card = 2 * G.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
theorem case0_h2_main :
    ∀ G : SimpleGraph (Fin 33),
      (∀ c : ℕ, 9 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G)) →
      (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
      (∀ B : Finset (Fin 33),
        (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce (B : Set (Fin 33))).induce {u | u ≠ v}).Connected) →
        ¬ (G.induce (B : Set (Fin 33))).IsBipartite →
        ∀ c : ℕ, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set (Fin 33)))) →
      ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card ≤ 350 := by
  intro G hnoOdd hAlpha hNonbip13
  rw [deg_sum_eq_two_edges]
  suffices hE : G.edgeFinset.card ≤ 175 by omega
  have hno9 : ¬ (cycleGraph 9 ⊑ G) := hnoOdd 9 (by omega) ⟨4, by omega⟩
  obtain ⟨Bs, hBs, hsum, hedges, hattach⟩ := block_cut_decomp_attach 33 G (Fintype.card_fin 33) (by omega)
  have hnonbip_le : ∀ B ∈ Bs, ¬ (G.induce (B : Set (Fin 33))).IsBipartite →
      (G.induce (B : Set (Fin 33))).edgeFinset.card ≤ bBollK13 B.card := by
    intro B hB hnb
    have hno13B : ∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B : Set (Fin 33))) := by
      rcases hBs B hB with ⟨h2, _⟩ | h2c
      · intro c hc ⟨f⟩
        have := Fintype.card_le_of_injective f f.injective
        have hcB : Fintype.card (B : Set (Fin 33)) = B.card := Fintype.card_coe B
        rw [Fintype.card_fin, hcB] at this; omega
      · exact hNonbip13 B ⟨by simpa [Fintype.card_coe] using h2c.1, h2c.2⟩ hnb
    exact le_min
      (block_edges_le_boll G (hBs B hB) (by omega) (fun ⟨f⟩ => hno9 ⟨copy_induce_lift_dp f⟩))
      (block_edges_le_kop G (hBs B hB) (by omega) hno13B)
  by_cases hBip20 : ∃ B0 ∈ Bs, 20 ≤ B0.card ∧ (G.induce (B0 : Set (Fin 33))).IsBipartite
  · obtain ⟨B0, hB0mem, hB0_20, ⟨col⟩⟩ := hBip20
    let X : Finset (Fin 33) := B0.filter (fun v => ∃ hv : v ∈ B0, col ⟨v, hv⟩ = 0)
    let Y : Finset (Fin 33) := B0.filter (fun v => ∃ hv : v ∈ B0, col ⟨v, hv⟩ = 1)
    have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z => by
      have := z.isLt; by_cases h : z.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    have hdisjXY : Disjoint X Y := by
      rw [Finset.disjoint_left]; intro v hvX hvY
      obtain ⟨_, _, h0⟩ := Finset.mem_filter.mp hvX
      obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hvY
      rw [h0] at h1; exact Fin.zero_ne_one h1
    have hunionXY : X ∪ Y = B0 := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, X, Y]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; rcases hfin2 (col ⟨v, hv⟩) with h0 | h1
        · exact Or.inl ⟨hv, hv, h0⟩
        · exact Or.inr ⟨hv, hv, h1⟩
    have hXY_card : X.card + Y.card = B0.card := by
      rw [← Finset.card_union_of_disjoint hdisjXY, hunionXY]
    have hX_ind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨huB, _, hu0⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvB, _, hv0⟩ := Finset.mem_filter.mp hv
      have hne := col.valid (show (G.induce (B0 : Set (Fin 33))).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from hadj)
      rw [hu0, hv0] at hne; exact hne rfl
    have hY_ind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨huB, _, hu1⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvB, _, hv1⟩ := Finset.mem_filter.mp hv
      have hne := col.valid (show (G.induce (B0 : Set (Fin 33))).Adj ⟨u, huB⟩ ⟨v, hvB⟩ from hadj)
      rw [hu1, hv1] at hne; exact hne rfl
    have hX13 : X.card ≤ 13 := hAlpha X hX_ind
    have hY13 : Y.card ≤ 13 := hAlpha Y hY_ind
    have hB0_le26 : B0.card ≤ 26 := by omega
    by_cases hB0_24 : B0.card ≤ 24
    ·
      obtain ⟨l1, l2, hBs_eq⟩ := List.mem_iff_append.mp hB0mem
      have hsum_rest : ((l1 ++ l2).map (fun B => B.card - 1)).sum ≤ 33 - B0.card := by
        rw [hBs_eq] at hsum
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum ⊢; omega
      have hrest_all : ∀ B ∈ l1 ++ l2, 2 ≤ B.card ∧ (G.induce (B : Set (Fin 33))).edgeFinset.card ≤ bBollK13 B.card := by
        intro B hB
        have hBmem : B ∈ Bs := by
          rw [hBs_eq]; simp only [List.mem_append, List.mem_cons] at hB ⊢
          rcases hB with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
        refine ⟨card_ge_two_of_isBlock (hBs B hBmem), ?_⟩
        by_cases hbip : (G.induce (B : Set (Fin 33))).IsBipartite
        · have hBsize : B.card - 1 ≤ ((l1 ++ l2).map (fun C => C.card - 1)).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hB)
          have hB19 : B.card ≤ 19 := by omega
          have heB := edge_le_of_isBipartite (G.induce (B : Set (Fin 33))) hbip
          have hcB : Fintype.card (B : Set (Fin 33)) = B.card := Fintype.card_coe B
          rw [hcB] at heB
          exact le_trans heB (bip_le_bBollK13_19 ⟨B.card, by omega⟩)
        · exact hnonbip_le B hBmem hbip
      have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n → bBollK13 m + dpBollK13 (n + 1 - m) ≤ dpBollK13 n := by
        intro n hn m hm1 hmn
        have hdec : ∀ a : Fin 34, ∀ b : Fin 34, 2 ≤ b.val → b.val ≤ a.val →
            bBollK13 b.val + dpBollK13 (a.val + 1 - b.val) ≤ dpBollK13 a.val := by decide
        exact hdec ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
      have hih := block_sum_le_dp bBollK13 dpBollK13 33 hstep
        (fun B => (G.induce (B : Set (Fin 33))).edgeFinset.card) (l1 ++ l2) (33 - B0.card)
        (by omega) hsum_rest hrest_all
      have heB0 := edge_le_of_isBipartite (G.induce (B0 : Set (Fin 33))) ⟨col⟩
      have hcB0 : Fintype.card (B0 : Set (Fin 33)) = B0.card := Fintype.card_coe B0
      rw [hcB0] at heB0
      have hsplit : G.edgeFinset.card = (G.induce (B0 : Set (Fin 33))).edgeFinset.card +
          ((l1 ++ l2).map (fun (B : Finset (Fin 33)) => (G.induce (B : Set (Fin 33))).edgeFinset.card)).sum := by
        rw [hedges, hBs_eq]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
      have harith := bip20_24_arith ⟨B0.card, by omega⟩ hB0_20
      dsimp at harith
      have heq34 : 33 - B0.card + 1 = 34 - B0.card := by omega
      rw [heq34] at hih
      omega
    ·
      have hX_adj_of_13 : ∀ (Z : Finset (Fin 33)), Z.card = 13 → (∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) →
          ∀ v ∉ Z, ∃ z ∈ Z, G.Adj v z := by
        intro Z hZ13 hZind v hvZ
        by_contra hnone; push Not at hnone
        have h14 : (insert v Z).card ≤ 13 := hAlpha (insert v Z) (by
          intro a ha b hb hadj
          simp only [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact G.loopless.irrefl _ hadj
          · exact hnone b hb hadj
          · exact hnone a ha hadj.symm
          · exact hZind a ha b hb hadj)
        rw [Finset.card_insert_of_notMem hvZ, hZ13] at h14; omega
      by_cases hB0_26 : B0.card = 26
      · have hXeq13 : X.card = 13 := by omega
        have hYeq13 : Y.card = 13 := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ B0).card by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB0_26]; omega)
        have hvB0 : v ∉ B0 := (Finset.mem_sdiff.mp hv).2
        obtain ⟨x, hxX, hvx⟩ := hX_adj_of_13 X hXeq13 hX_ind v (fun h => hvB0 (hunionXY ▸ Finset.mem_union_left Y h))
        obtain ⟨y, hyY, hvy⟩ := hX_adj_of_13 Y hYeq13 hY_ind v (fun h => hvB0 (hunionXY ▸ Finset.mem_union_right X h))
        have hxy := hattach B0 hB0mem v v hvB0 hvB0 (SimpleGraph.Reachable.refl _)
          x (hunionXY ▸ Finset.mem_union_left Y hxX) y (hunionXY ▸ Finset.mem_union_right X hyY) hvx hvy
        exact False.elim (Finset.disjoint_left.mp hdisjXY hxX (hxy ▸ hyY))
      ·
        have hB0_25 : B0.card = 25 := by omega
        have hPQ : ∃ P Q : Finset (Fin 33), Disjoint P Q ∧ P ∪ Q = B0 ∧ P.card = 13 ∧ Q.card = 12 ∧
            (∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v) ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v) := by
          by_cases hXeq : X.card = 13
          · exact ⟨X, Y, hdisjXY, hunionXY, hXeq, by omega, hX_ind, hY_ind⟩
          · exact ⟨Y, X, hdisjXY.symm, by rw [Finset.union_comm, hunionXY], by omega, by omega, hY_ind, hX_ind⟩
        obtain ⟨P, Q, hdisjPQ, hunionPQ, hP13, hQ12, hPind, hQind⟩ := hPQ
        let R : Finset (Fin 33) := Finset.univ \ B0
        have hRcard : R.card = 8 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB0_25]
        have hR_to_P : ∀ v ∈ R, ∃ x ∈ P, G.Adj v x := fun v hv =>
          hX_adj_of_13 P hP13 hPind v (fun h => (Finset.mem_sdiff.mp hv).2 (hunionPQ ▸ Finset.mem_union_left Q h))
        have hR_no_Q : ∀ v ∈ R, ∀ y ∈ Q, ¬ G.Adj v y := by
          intro v hv y hyQ hvy
          have hvB0 : v ∉ B0 := (Finset.mem_sdiff.mp hv).2
          obtain ⟨x, hxP, hvx⟩ := hR_to_P v hv
          have hxy := hattach B0 hB0mem v v hvB0 hvB0 (SimpleGraph.Reachable.refl _)
            x (hunionPQ ▸ Finset.mem_union_left Q hxP) y (hunionPQ ▸ Finset.mem_union_right P hyQ) hvx hvy
          exact Finset.disjoint_left.mp hdisjPQ hxP (hxy ▸ hyQ)
        have hR_clique : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → G.Adj u v := by
          intro u hu v hv huv
          by_contra hnot
          have huQ : u ∉ Q := fun h => (Finset.mem_sdiff.mp hu).2 (hunionPQ ▸ Finset.mem_union_right P h)
          have hvQ : v ∉ Q := fun h => (Finset.mem_sdiff.mp hv).2 (hunionPQ ▸ Finset.mem_union_right P h)
          have h14 : (insert u (insert v Q)).card ≤ 13 := hAlpha (insert u (insert v Q)) (by
            intro a ha b hb hadj
            simp only [Finset.mem_insert] at ha hb
            rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
            · rw [ha, hb] at hadj; exact G.loopless.irrefl _ hadj
            · rw [ha, hb] at hadj; exact hnot hadj
            · rw [ha] at hadj; exact hR_no_Q u hu b hb hadj
            · rw [ha, hb] at hadj; exact hnot hadj.symm
            · rw [ha, hb] at hadj; exact G.loopless.irrefl _ hadj
            · rw [ha] at hadj; exact hR_no_Q v hv b hb hadj
            · rw [hb] at hadj; exact hR_no_Q u hu a ha hadj.symm
            · rw [hb] at hadj; exact hR_no_Q v hv a ha hadj.symm
            · exact hQind a ha b hb hadj)
          rw [Finset.card_insert_of_notMem (by simp [huv, huQ]), Finset.card_insert_of_notMem hvQ, hQ12] at h14
          omega
        obtain ⟨u0, hu0R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        obtain ⟨x0, hx0P, hu0x0⟩ := hR_to_P u0 hu0R
        have hall_x0 : ∀ v ∈ R, G.Adj v x0 := by
          intro v hvR
          by_cases hvu : v = u0
          · rwa [hvu]
          · obtain ⟨x, hxP, hvx⟩ := hR_to_P v hvR
            have hvB0 : v ∉ B0 := (Finset.mem_sdiff.mp hvR).2
            have huB0 : u0 ∉ B0 := (Finset.mem_sdiff.mp hu0R).2
            have hreach : (G.induce (B0 : Set (Fin 33))ᶜ).Reachable ⟨v, hvB0⟩ ⟨u0, huB0⟩ :=
              SimpleGraph.Adj.reachable (hR_clique v hvR u0 hu0R hvu)
            have hxeq := hattach B0 hB0mem v u0 hvB0 huB0 hreach
              x (hunionPQ ▸ Finset.mem_union_left Q hxP) x0 (hunionPQ ▸ Finset.mem_union_left Q hx0P) hvx hu0x0
            rwa [← hxeq]
        let K9 : Finset (Fin 33) := insert x0 R
        have hx0R : x0 ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (hunionPQ ▸ Finset.mem_union_left Q hx0P)
        have hK9card : K9.card = 9 := by rw [Finset.card_insert_of_notMem hx0R, hRcard]
        let e9 : Fin 9 ≃ (K9 : Set (Fin 33)) := (Fintype.equivFinOfCardEq ((Fintype.card_coe K9).trans hK9card)).symm
        have hC9 : cycleGraph 9 ⊑ G := by
          refine cycleGraph_of_fin_adj (by omega) (fun i => (e9 i).1)
            (fun _ _ h => e9.injective (Subtype.ext h)) (fun i => ?_)
          have hne : (e9 i).1 ≠ (e9 (i + 1)).1 := fun h => by
            have := e9.injective (Subtype.ext h)
            have hv := congrArg Fin.val this; simp [Fin.val_add] at hv; omega
          have h1 := Finset.mem_insert.mp (e9 i).2
          have h2 := Finset.mem_insert.mp (e9 (i + 1)).2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact False.elim (hne (h1.trans h2.symm))
          · rw [h1]; exact (hall_x0 _ h2).symm
          · rw [h2]; exact hall_x0 _ h1
          · exact hR_clique _ h1 _ h2 hne
        exact False.elim (hno9 hC9)
  ·
    push Not at hBip20
    by_cases h33 : ∃ B0 ∈ Bs, B0.card = 33
    ·
      obtain ⟨B0, hB0mem, hB0_33⟩ := h33
      have hB0_univ : B0 = Finset.univ := Finset.eq_univ_of_card B0 (by rw [hB0_33, Fintype.card_fin])
      have hB0_nb : ¬ (G.induce (B0 : Set (Fin 33))).IsBipartite := hBip20 B0 hB0mem (by omega)
      have h2cB0 : IsTwoConnected (G.induce (B0 : Set (Fin 33))) := by
        rcases hBs B0 hB0mem with ⟨h2, _⟩ | h2c
        · omega
        · exact h2c
      have hno13B0 : ∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce (B0 : Set (Fin 33))) :=
        hNonbip13 B0 ⟨by omega, h2cB0.2⟩ hB0_nb
      have h2cG : IsTwoConnected G := by
        refine ⟨by simp, fun v => ?_⟩
        have hconn := h2cB0.2 ⟨v, hB0_univ ▸ Finset.mem_univ v⟩
        let emb : ((G.induce (B0 : Set (Fin 33))).induce {u | u ≠ ⟨v, hB0_univ ▸ Finset.mem_univ v⟩}) →g
                  (G.induce {u | u ≠ v}) :=
          ⟨fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩, fun hadj => hadj⟩
        have : Nonempty ↑{u : Fin 33 | u ≠ v} := by obtain ⟨x⟩ := hconn.nonempty; exact ⟨emb x⟩
        refine ⟨fun a b => ?_⟩
        have ha : (⟨a.1, hB0_univ ▸ Finset.mem_univ a.1⟩ : (B0 : Set (Fin 33))) ≠ ⟨v, hB0_univ ▸ Finset.mem_univ v⟩ :=
          fun h => a.2 (congrArg Subtype.val h)
        have hb : (⟨b.1, hB0_univ ▸ Finset.mem_univ b.1⟩ : (B0 : Set (Fin 33))) ≠ ⟨v, hB0_univ ▸ Finset.mem_univ v⟩ :=
          fun h => b.2 (congrArg Subtype.val h)
        obtain ⟨w⟩ := hconn.preconnected ⟨⟨a.1, _⟩, ha⟩ ⟨⟨b.1, _⟩, hb⟩
        exact ⟨w.map emb⟩
      have hno13G : ∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G) := by
        intro c hc ⟨f⟩
        exact hno13B0 c hc ⟨⟨⟨fun i => ⟨f i, hB0_univ ▸ Finset.mem_univ _⟩, fun h => f.toHom.map_rel' h⟩,
          fun _ _ h => f.injective (Subtype.mk.inj h)⟩⟩
      exact full_2conn_33_le_175 G h2cG hno9 hno13G hAlpha
    ·
      push Not at h33
      rw [hedges]
      have hstep : ∀ n ≤ 33, ∀ m, 2 ≤ m → m ≤ n →
          (if m ≤ 32 then bBollK13 m else 0) + dpBollK13_m32 (n + 1 - m) ≤ dpBollK13_m32 n := by
        intro n hn m hm1 hmn
        by_cases hm32 : m ≤ 32
        · simp only [hm32, ↓reduceIte]
          exact dpBollK13_m32_step ⟨n, by omega⟩ ⟨m, by omega⟩ hm1 hmn
        · have hm33 : m = 33 := by omega
          have hn33 : n = 33 := by omega
          subst hm33; subst hn33; simp [dpBollK13_m32]
      have hres := block_sum_le_dp (fun m => if m ≤ 32 then bBollK13 m else 0) dpBollK13_m32 33 hstep
        (fun B => (G.induce (B : Set (Fin 33))).edgeFinset.card) Bs 32 (by omega) hsum (by
          intro B hB
          have hBle32 : B.card ≤ 32 := by
            have hle33 : B.card ≤ 33 := by have := Finset.card_le_univ B; simpa using this
            have hne33 := h33 B hB; omega
          refine ⟨card_ge_two_of_isBlock (hBs B hB), ?_⟩
          simp only [hBle32, ↓reduceIte]
          by_cases hbip : (G.induce (B : Set (Fin 33))).IsBipartite
          · have hB19 : B.card ≤ 19 := by by_contra hge; exact hBip20 B hB (by omega) hbip
            have heB := edge_le_of_isBipartite (G.induce (B : Set (Fin 33))) hbip
            have hcB : Fintype.card (B : Set (Fin 33)) = B.card := Fintype.card_coe B
            rw [hcB] at heB
            exact le_trans heB (bip_le_bBollK13_19 ⟨B.card, by omega⟩)
          · exact hnonbip_le B hB hbip)
      have h172 : dpBollK13_m32 (32 + 1) = 172 := rfl
      omega
end N9Case0H2


theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := N9Case0H2.case0_h2_main
