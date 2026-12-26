import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H1_R1


namespace N9Alpha13H3

open SimpleGraph Finset
open scoped Classical

/- ### Part 1: List-Based Cycle, Clique, and Bipartite Helpers -/

/-- Construct `cycleGraph L ⊑ G` from an injective cyclic sequence `f : Fin L → V` (`3 ≤ L`). -/
private lemma cycle_of_fin_seq {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (f : Fin L → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin L, G.Adj (f i) (f (i + 1))) :
    cycleGraph L ⊑ G := by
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

/-- Extract an injective cyclic sequence `f : Fin L → V` from `cycleGraph L ⊑ G` (`3 ≤ L`). -/
private lemma fin_seq_of_cycle {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (hC : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ i : Fin L, G.Adj (f i) (f (i + 1)) := by
  obtain ⟨emb⟩ := hC
  refine ⟨emb.toHom, emb.injective', ?_⟩
  intro i
  apply emb.toHom.map_rel
  show (cycleGraph L).Adj i (i + 1)
  have h1 : (i + 1 : Fin L) - i = 1 := add_sub_cancel_left i 1
  cases L with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => exact Or.inr h1

/-- Construct `cycleGraph L ⊑ G` from a `Nodup` list `l` of length `L ≥ 3` forming a `G`-chain
whose last element is `G`-adjacent to its head. -/
lemma cycle_of_list {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL3 : 3 ≤ L)
    (l : List V) (hlen : l.length = L) (hnodup : l.Nodup)
    (hchain : l.IsChain G.Adj)
    (hwrap : G.Adj (l.getLast (by intro h; simp [h] at hlen; omega))
                   (l.head (by intro h; simp [h] at hlen; omega))) :
    cycleGraph L ⊑ G := by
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

/-- `IsChain` for appending two nonempty lists: requires both chains and the junction edge. -/
lemma isChain_append_of_ne_nil {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) (hc1 : l1.IsChain R) (hc2 : l2.IsChain R)
    (hj : R (l1.getLast h1) (l2.head h2)) : (l1 ++ l2).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hc1, hc2, fun a ha b hb => ?_⟩
  rw [List.getLast?_eq_some_getLast h1] at ha
  rw [List.head?_eq_some_head h2] at hb
  rw [← Option.some.inj ha, ← Option.some.inj hb]; exact hj

/-- Any `Nodup` list inside a `G`-clique forms a `G`-chain. -/
private lemma isChain_of_clique {V : Type*} {G : SimpleGraph V} {A : Finset V}
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    {l : List V} (hnodup : l.Nodup) (hmem : ∀ x ∈ l, x ∈ A) : l.IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hne : l[i] ≠ l[i + 1] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
  exact hA _ (hmem _ (List.getElem_mem _)) _ (hmem _ (List.getElem_mem _)) hne

/-- Extract an injective `Fin r → α` into any `S : Finset α` with `r ≤ S.card`. -/
private lemma finset_choose_seq {α : Type*} (S : Finset α) {r : ℕ} (hr : r ≤ S.card) :
    ∃ f : Fin r → α, Function.Injective f ∧ ∀ i : Fin r, f i ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
  let e : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  exact ⟨fun i => (e i).val, fun a b hab => e.injective (Subtype.ext hab), fun i => hTS (e i).property⟩

/-- Extract a `Nodup` list of length `r` inside any `S : Finset α` with `r ≤ S.card`. -/
private lemma finset_choose_list {α : Type*} (S : Finset α) {r : ℕ} (hr : r ≤ S.card) :
    ∃ l : List α, l.length = r ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ S := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
  exact ⟨T.toList, by rw [Finset.length_toList, hTcard], T.nodup_toList, fun x hx => hTS (Finset.mem_toList.mp hx)⟩

/-- Pick two distinct elements from a `Finset` of cardinality at least `2`. -/
lemma exists_two_mem {α : Type*} {S : Finset α} (hS : 2 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h1 : 0 < (S.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h1
  exact ⟨u, hu, v, Finset.mem_of_mem_erase hv, (Finset.mem_erase.mp hv).1.symm⟩

/-- A `G`-clique in a `C_n`-free graph (`3 ≤ n`) has cardinality at most `n - 1`. -/
private lemma clique_card_le {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn3 : 3 ≤ n)
    (hfree : ¬ (cycleGraph n ⊑ G)) {A : Finset V}
    (hcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) : A.card ≤ n - 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨l, hlen, hnodup, hmem⟩ := finset_choose_list A (by omega : n ≤ A.card)
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  have hwrap : G.Adj (l.getLast hne) (l.head hne) := by
    apply hcl _ (hmem _ (List.getLast_mem hne)) _ (hmem _ (List.head_mem hne))
    intro h
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at h
    have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
  exact hfree (cycle_of_list hn3 l hlen hnodup (isChain_of_clique hcl hnodup hmem) hwrap)

/-- Inside a `G`-clique `A`, build a `Nodup` `G`-chain of length `r` (`2 ≤ r ≤ A.card`)
starting at `u ∈ A` and ending at `v ∈ A` (`u ≠ v`). -/
private lemma clique_path_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    {r : ℕ} (hr2 : 2 ≤ r) (hrA : r ≤ A.card) :
    ∃ l : List V, l.length = r ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ A) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = u ∧ l.getLast hne = v := by
  have hrem : r - 2 ≤ (A \ {u, v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)),
      Finset.card_pair huv]; omega
  obtain ⟨mid, hmlen, hmnodup, hmmem⟩ := finset_choose_list (A \ {u, v}) hrem
  let l := u :: mid ++ [v]
  have hlen : l.length = r := by simp [l, hmlen]; omega
  have hnodup : l.Nodup := by
    rw [show l = u :: (mid ++ [v]) from rfl, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hmnodup, List.nodup_singleton v, fun a ha b hb => ?_⟩
    · intro h; rcases List.mem_append.mp h with hu' | hv'
      · exact (Finset.mem_sdiff.mp (hmmem u hu')).2 (Finset.mem_insert_self _ _)
      · exact huv (List.mem_singleton.mp hv')
    · rw [List.mem_singleton.mp hb]; intro h
      exact (Finset.mem_sdiff.mp (hmmem a ha)).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hmem : ∀ x ∈ l, x ∈ A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · rcases List.mem_append.mp hx' with hx1 | hx2
      · exact (Finset.mem_sdiff.mp (hmmem x hx1)).1
      · rw [List.mem_singleton.mp hx2]; exact hv
  have hne : l ≠ [] := List.cons_ne_nil _ _
  refine ⟨l, hlen, hnodup, hmem, isChain_of_clique hA hnodup hmem, hne, rfl, ?_⟩
  simp [l]

/-- Interleave two lists of equal length: `[a0, a1, ...]` and `[b0, b1, ...]` ↦ `[a0, b0, a1, b1, ...]`. -/
private def interleaveList {α : Type*} : List α → List α → List α
  | a :: as, b :: bs => a :: b :: interleaveList as bs
  | _, _ => []

private lemma interleaveList_length {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → (interleaveList l1 l2).length = 2 * l1.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [interleaveList, List.length_cons] at h ⊢
    have := interleaveList_length as bs (by omega); omega

private lemma mem_interleaveList {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → ∀ x, x ∈ interleaveList l1 l2 ↔ x ∈ l1 ∨ x ∈ l2
  | [], [], _, x => by simp [interleaveList]
  | a :: as, b :: bs, h, x => by
    simp only [List.length_cons] at h
    simp only [interleaveList, List.mem_cons, mem_interleaveList as bs (by omega)]
    tauto

private lemma nodup_interleaveList {α : Type*} : ∀ (l1 l2 : List α),
    l1.length = l2.length → l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) →
    (interleaveList l1 l2).Nodup
  | [], [], _, _, _, _ => List.nodup_nil
  | a :: as, b :: bs, h, h1, h2, hdisj => by
    simp only [List.length_cons] at h
    rw [List.nodup_cons] at h1 h2
    simp only [interleaveList, List.nodup_cons, List.mem_cons, mem_interleaveList as bs (by omega), not_or]
    refine ⟨⟨fun hab => hdisj a (List.mem_cons_self) (hab ▸ List.mem_cons_self), h1.1,
        fun h => hdisj a List.mem_cons_self (List.mem_cons_of_mem b h)⟩,
      ⟨fun h => hdisj b (List.mem_cons_of_mem a h) List.mem_cons_self, h2.1⟩,
      nodup_interleaveList as bs (by omega) h1.2 h2.2
        (fun x hx hx' => hdisj x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b hx'))⟩

private lemma isChain_interleaveList {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : ∀ (l1 l2 : List V),
    l1.length = l2.length → (∀ x ∈ l1, x ∈ A) → (∀ x ∈ l2, x ∈ B) →
    (interleaveList l1 l2).IsChain G.Adj
  | [], [], _, _, _ => List.isChain_nil
  | [a], [b], _, h1, h2 => by
    simp only [interleaveList, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact hAB a (h1 a List.mem_cons_self) b (h2 b List.mem_cons_self)
  | a1 :: a2 :: as, b1 :: b2 :: bs, h, h1, h2 => by
    simp only [List.length_cons] at h
    rw [interleaveList, List.isChain_cons_cons]
    refine ⟨hAB a1 (h1 a1 List.mem_cons_self) b1 (h2 b1 List.mem_cons_self), ?_⟩
    rw [interleaveList, List.isChain_cons_cons]
    refine ⟨(hAB a2 (h1 a2 (List.mem_cons_of_mem _ List.mem_cons_self)) b1 (h2 b1 List.mem_cons_self)).symm, ?_⟩
    exact isChain_interleaveList hAB (a2 :: as) (b2 :: bs) (by simp; omega)
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx))

private lemma getLast_interleaveList {α : Type*} : ∀ (l1 l2 : List α) (_ : l1.length = l2.length)
    (_ : l1 ≠ []) (hne2 : l2 ≠ []) (hne : interleaveList l1 l2 ≠ []),
    (interleaveList l1 l2).getLast hne = l2.getLast hne2
  | [a], [b], _, _, _, _ => rfl
  | a1 :: a2 :: as, b1 :: b2 :: bs, hl, _, _, _ => by
    simp only [List.length_cons] at hl
    have hne' : interleaveList (a2 :: as) (b2 :: bs) ≠ [] := by simp [interleaveList]
    have hstep := getLast_interleaveList (a2 :: as) (b2 :: bs) (by simp; omega)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hne'
    simpa only [interleaveList, List.getLast_cons hne', List.getLast_cons (List.cons_ne_nil _ _)] using hstep

/-- Build an alternating `G`-path of order `2 * m` (`m ≥ 1`) inside complete bipartite `(A, B)`
starting at `a0 ∈ A` and ending at `b0 ∈ B` (`m ≤ A.card, m ≤ B.card`). -/
private lemma bip_alt_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {a0 b0 : V} (ha0 : a0 ∈ A) (hb0 : b0 ∈ B)
    {m : ℕ} (hm1 : 1 ≤ m) (hAm : m ≤ A.card) (hBm : m ≤ B.card) :
    ∃ l : List V, l.length = 2 * m ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ A ∨ x ∈ B) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = a0 ∧ l.getLast hne = b0 := by
  have hAer : m - 1 ≤ (A.erase a0).card := by rw [Finset.card_erase_of_mem ha0]; omega
  have hBer : m - 1 ≤ (B.erase b0).card := by rw [Finset.card_erase_of_mem hb0]; omega
  obtain ⟨la', hla'_len, hla'_nd, hla'_mem⟩ := finset_choose_list (A.erase a0) hAer
  obtain ⟨lb', hlb'_len, hlb'_nd, hlb'_mem⟩ := finset_choose_list (B.erase b0) hBer
  let la := a0 :: la'
  let lb := lb' ++ [b0]
  have hla_len : la.length = m := by simp [la, hla'_len]; omega
  have hlb_len : lb.length = m := by simp [lb, hlb'_len]; omega
  have hla_nd : la.Nodup := List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (hla'_mem a0 h)).1 rfl, hla'_nd⟩
  have hlb_nd : lb.Nodup := by
    rw [List.nodup_append]
    refine ⟨hlb'_nd, List.nodup_singleton b0, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]; exact (Finset.mem_erase.mp (hlb'_mem x hx)).1
  have hla_A : ∀ x ∈ la, x ∈ A := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | h
    · exact ha0
    · exact Finset.mem_of_mem_erase (hla'_mem x h)
  have hlb_B : ∀ x ∈ lb, x ∈ B := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact Finset.mem_of_mem_erase (hlb'_mem x h)
    · rw [List.mem_singleton.mp h]; exact hb0
  let l := interleaveList la lb
  have hlen : l.length = 2 * m := by rw [interleaveList_length la lb (by omega), hla_len]
  have hne : l ≠ [] := by intro h; simp [h] at hlen; omega
  have hnd : l.Nodup := nodup_interleaveList la lb (by omega) hla_nd hlb_nd
    (fun x hx1 hx2 => Finset.disjoint_left.mp hdisj (hla_A x hx1) (hlb_B x hx2))
  have hmem : ∀ x ∈ l, x ∈ A ∨ x ∈ B := fun x hx =>
    ((mem_interleaveList la lb (by omega) x).mp hx).imp (hla_A x) (hlb_B x)
  have hch : l.IsChain G.Adj := isChain_interleaveList hAB la lb (by omega) hla_A hlb_B
  have hne_lb : lb ≠ [] := List.append_ne_nil_of_right_ne_nil lb' (List.cons_ne_nil b0 [])
  have hhead : l.head hne = a0 := by
    cases hlb : lb with
    | nil => exact False.elim (hne_lb hlb)
    | cons b bs => simp [l, la, hlb, interleaveList]
  have hlast : l.getLast hne = b0 := by
    rw [getLast_interleaveList la lb (by omega) (List.cons_ne_nil _ _) hne_lb hne]
    simp [lb]
  exact ⟨l, hlen, hnd, hmem, hch, hne, hhead, hlast⟩

/-- Version A: two vertex-disjoint cross-edges between disjoint `G`-cliques `A, B`
with `A.card + B.card ≥ n` (`5 ≤ n`) produce `cycleGraph n ⊑ G`. -/
private lemma two_clique_join_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn5 : 5 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ A) (hu2 : u2 ∈ A) (hu12 : u1 ≠ u2)
    (hv1 : v1 ∈ B) (hv2 : v2 ∈ B) (hv12 : v1 ≠ v2)
    (he1 : G.Adj u1 v1) (he2 : G.Adj u2 v2)
    (hsum : n ≤ A.card + B.card) : cycleGraph n ⊑ G := by
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1 (Finset.singleton_subset_iff.mpr hu2))
    rw [Finset.card_pair hu12] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1 (Finset.singleton_subset_iff.mpr hv2))
    rw [Finset.card_pair hv12] at this; exact this
  set r1 := min A.card (n - 2)
  set r2 := n - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1 hu2 hu12 (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hv2 hv1 hv12.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  refine cycle_of_list (by omega) (la ++ lb) (by simp [hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    exact ⟨hla_nd, hlb_nd, fun a ha b hb heq => Finset.disjoint_left.mp hdisj (hla_A a ha) (heq ▸ hlb_B b hb)⟩
  · exact isChain_append_of_ne_nil hla_ne hlb_ne hla_ch hlb_ch (by rw [hla_l, hlb_h]; exact he2)
  · rw [List.getLast_append_of_ne_nil _ hlb_ne, List.head_append_of_ne_nil hla_ne, hlb_l, hla_h]
    exact he1.symm

/-- Version B: two distinct external vertices `z1, z2 ∉ A ∪ B`, each having at least `2`
`G`-neighbours in `A` and `2` in `B` (disjoint `G`-cliques with `A.card + B.card + 2 ≥ n`, `6 ≤ n`),
produce `cycleGraph n ⊑ G`. -/
private lemma two_clique_join_two_bridges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn6 : 6 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {z1 z2 : V} (hz12 : z1 ≠ z2)
    (hz1A : z1 ∉ A) (hz1B : z1 ∉ B) (hz2A : z2 ∉ A) (hz2B : z2 ∉ B)
    (h1A : 2 ≤ (A.filter (G.Adj z1)).card) (h1B : 2 ≤ (B.filter (G.Adj z1)).card)
    (h2A : 2 ≤ (A.filter (G.Adj z2)).card) (h2B : 2 ≤ (B.filter (G.Adj z2)).card)
    (hsum : n ≤ A.card + B.card + 2) : cycleGraph n ⊑ G := by
  obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj z1)).card)
  have hu1A : u1 ∈ A := (Finset.mem_filter.mp hu1f).1
  have hz1u1 : G.Adj z1 u1 := (Finset.mem_filter.mp hu1f).2
  have h2Aer : 0 < ((A.filter (G.Adj z2)).erase u1).card := by
    have := Finset.pred_card_le_card_erase (a := u1) (s := A.filter (G.Adj z2)); omega
  obtain ⟨u2, hu2f⟩ := Finset.card_pos.mp h2Aer
  have hu12 : u1 ≠ u2 := (Finset.mem_erase.mp hu2f).1.symm
  have hu2A : u2 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2f)).1
  have hz2u2 : G.Adj z2 u2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu2f)).2
  obtain ⟨v1, hv1f⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (G.Adj z1)).card)
  have hv1B : v1 ∈ B := (Finset.mem_filter.mp hv1f).1
  have hz1v1 : G.Adj z1 v1 := (Finset.mem_filter.mp hv1f).2
  have h2Ber : 0 < ((B.filter (G.Adj z2)).erase v1).card := by
    have := Finset.pred_card_le_card_erase (a := v1) (s := B.filter (G.Adj z2)); omega
  obtain ⟨v2, hv2f⟩ := Finset.card_pos.mp h2Ber
  have hv12 : v1 ≠ v2 := (Finset.mem_erase.mp hv2f).1.symm
  have hv2B : v2 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2f)).1
  have hz2v2 : G.Adj z2 v2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2f)).2
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1A (Finset.singleton_subset_iff.mpr hu2A))
    rw [Finset.card_pair hu12] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1B (Finset.singleton_subset_iff.mpr hv2B))
    rw [Finset.card_pair hv12] at this; exact this
  set r1 := min A.card (n - 4)
  set r2 := n - 2 - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1A hu2A hu12 (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hv2B hv1B hv12.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  let l := (z1 :: la) ++ (z2 :: lb)
  refine cycle_of_list (by omega) l (by simp [l, hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h => hz1A (hla_A z1 h), hla_nd⟩,
      List.nodup_cons.mpr ⟨fun h => hz2B (hlb_B z2 h), hlb_nd⟩, fun a ha b hb heq => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact hz12 heq
    · exact hz1B (heq ▸ hlb_B b hb')
    · exact hz2A (heq ▸ hla_A a ha')
    · exact Finset.disjoint_left.mp hdisj (hla_A a ha') (heq ▸ hlb_B b hb')
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_ ?_ ?_
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hla_ne (List.isChain_singleton z1) hla_ch
        (by simp [hla_h]; exact hz1u1)
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlb_ne (List.isChain_singleton z2) hlb_ch
        (by simp [hlb_h]; exact hz2v2)
    · rw [List.getLast_cons hla_ne, hla_l, List.head_cons]; exact hz2u2.symm
  · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hlb_ne, hlb_l,
      List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]; exact hz1v1.symm

/-- Version C: one external bridge `z ∉ A ∪ B` (`≥ 2` `G`-neighbours in `A` and `2` in `B`)
plus one cross-edge `a0 b0` (`a0 ∈ A, b0 ∈ B`) with `A.card + B.card + 1 ≥ n` (`5 ≤ n`)
produces `cycleGraph n ⊑ G`. -/
private lemma two_clique_join_bridge_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn5 : 5 ≤ n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v)
    {z a0 b0 : V} (hzA : z ∉ A) (hzB : z ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hab : G.Adj a0 b0)
    (hzA2 : 2 ≤ (A.filter (G.Adj z)).card) (hzB2 : 2 ≤ (B.filter (G.Adj z)).card)
    (hsum : n ≤ A.card + B.card + 1) : cycleGraph n ⊑ G := by
  have hAer : 0 < ((A.filter (G.Adj z)).erase a0).card := by
    have := Finset.pred_card_le_card_erase (a := a0) (s := A.filter (G.Adj z)); omega
  obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp hAer
  have hu1_ne : u1 ≠ a0 := (Finset.mem_erase.mp hu1f).1
  have hu1A : u1 ∈ A := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1f)).1
  have hzu1 : G.Adj z u1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu1f)).2
  have hBer : 0 < ((B.filter (G.Adj z)).erase b0).card := by
    have := Finset.pred_card_le_card_erase (a := b0) (s := B.filter (G.Adj z)); omega
  obtain ⟨v1, hv1f⟩ := Finset.card_pos.mp hBer
  have hv1_ne : v1 ≠ b0 := (Finset.mem_erase.mp hv1f).1
  have hv1B : v1 ∈ B := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1f)).1
  have hzv1 : G.Adj z v1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1f)).2
  have hA2 : 2 ≤ A.card := by
    have := Finset.card_le_card (Finset.insert_subset hu1A (Finset.singleton_subset_iff.mpr ha0))
    rw [Finset.card_pair hu1_ne] at this; exact this
  have hB2 : 2 ≤ B.card := by
    have := Finset.card_le_card (Finset.insert_subset hv1B (Finset.singleton_subset_iff.mpr hb0))
    rw [Finset.card_pair hv1_ne] at this; exact this
  set r1 := min A.card (n - 3)
  set r2 := n - 1 - r1
  obtain ⟨la, hla_len, hla_nd, hla_A, hla_ch, hla_ne, hla_h, hla_l⟩ :=
    clique_path_list hA hu1A ha0 hu1_ne (by omega : 2 ≤ r1) (min_le_left _ _)
  obtain ⟨lb, hlb_len, hlb_nd, hlb_B, hlb_ch, hlb_ne, hlb_h, hlb_l⟩ :=
    clique_path_list hB hb0 hv1B hv1_ne.symm (by omega : 2 ≤ r2) (by omega : r2 ≤ B.card)
  let l := (z :: la) ++ lb
  refine cycle_of_list (by omega) l (by simp [l, hla_len, hlb_len]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h => hzA (hla_A z h), hla_nd⟩, hlb_nd, fun a ha b hb heq => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hzB (heq ▸ hlb_B b hb)
    · exact Finset.disjoint_left.mp hdisj (hla_A a ha') (heq ▸ hlb_B b hb)
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) hlb_ne ?_ hlb_ch ?_
    · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hla_ne (List.isChain_singleton z) hla_ch
        (by simp [hla_h]; exact hzu1)
    · rw [List.getLast_cons hla_ne, hla_l, hlb_h]; exact hab
  · rw [List.getLast_append_of_ne_nil _ hlb_ne, hlb_l, List.head_append_of_ne_nil (List.cons_ne_nil _ _),
      List.head_cons]; exact hzv1.symm

/-- In a complete bipartite `G`-subgraph `(A, B)`, a single external vertex `z ∉ A ∪ B`
adjacent to `a0 ∈ A` and `b0 ∈ B` with `k ≤ A.card, k ≤ B.card` (`2 ≤ k`) closes a `G`-`C_{2k+1}`. -/
private lemma bip_triangle_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk2 : 2 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {z a0 b0 : V} (hzA : z ∉ A) (hzB : z ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B) (hza : G.Adj z a0) (hzb : G.Adj z b0)
    (hAk : k ≤ A.card) (hBk : k ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  obtain ⟨lab, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list hdisj hAB ha0 hb0 (by omega : 1 ≤ k) hAk hBk
  refine cycle_of_list (by omega) (z :: lab) (by simp [hlen]) ?_ ?_ ?_
  · exact List.nodup_cons.mpr ⟨fun h => (hmem z h).elim hzA hzB, hnd⟩
  · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne (List.isChain_singleton z) hch
      (by simp [hhead]; exact hza)
  · rw [List.getLast_cons hne, hlast]; simp [hzb.symm]

/-- In a complete bipartite `G`-subgraph `(A, B)`, a 3-vertex path `z1 - z2 - z3` outside `A ∪ B`
with `G.Adj z3 a0` and `G.Adj z1 b0` (`a0 ∈ A, b0 ∈ B`) and `k - 1 ≤ A.card, k - 1 ≤ B.card` (`3 ≤ k`)
closes a `G`-`C_{2k+1}`. -/
private lemma bip_path3_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {z1 z2 z3 a0 b0 : V} (hz12 : z1 ≠ z2) (hz13 : z1 ≠ z3) (hz23 : z2 ≠ z3)
    (hz1A : z1 ∉ A) (hz1B : z1 ∉ B) (hz2A : z2 ∉ A) (hz2B : z2 ∉ B)
    (hz3A : z3 ∉ A) (hz3B : z3 ∉ B)
    (ha0 : a0 ∈ A) (hb0 : b0 ∈ B)
    (h12 : G.Adj z1 z2) (h23 : G.Adj z2 z3) (h3a : G.Adj z3 a0) (h1b : G.Adj z1 b0)
    (hAk : k - 1 ≤ A.card) (hBk : k - 1 ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  obtain ⟨lab, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list hdisj hAB ha0 hb0 (by omega : 1 ≤ k - 1) hAk hBk
  refine cycle_of_list (by omega) ([z1, z2, z3] ++ lab) (by simp [hlen]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨by simp [hz12, hz13, hz23], hnd, fun a ha b hb heq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (hmem b hb).elim (fun h => hz1A (heq ▸ h)) (fun h => hz1B (heq ▸ h))
    · exact (hmem b hb).elim (fun h => hz2A (heq ▸ h)) (fun h => hz2B (heq ▸ h))
    · exact (hmem b hb).elim (fun h => hz3A (heq ▸ h)) (fun h => hz3B (heq ▸ h))
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne ?_ hch ?_
    · simp [List.isChain_cons_cons, h12, h23]
    · simp [hhead, h3a]
  · rw [List.getLast_append_of_ne_nil _ hne, hlast]; simp [h1b.symm]

/-- In a complete bipartite `G`-subgraph `(A, B)`, an edge `x y` (`x, y ∉ B`) with distinct
`b1, b2 ∈ B` (`G.Adj x b1, G.Adj y b2`) and `k - 1 ≤ (A \ {x, y}).card, k ≤ B.card` (`3 ≤ k`)
closes a `G`-`C_{2k+1}`. -/
private lemma bip_edge_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {x y b1 b2 : V} (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B)
    (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb12 : b1 ≠ b2)
    (hxy_adj : G.Adj x y) (hxb1 : G.Adj x b1) (hyb2 : G.Adj y b2)
    (hAk : k - 1 ≤ (A \ {x, y}).card) (hBk : k ≤ B.card) : cycleGraph (2 * k + 1) ⊑ G := by
  let A' := A \ {x, y}
  have hA'k : k - 1 ≤ A'.card := hAk
  have hdisj' : Disjoint B A' := Finset.disjoint_of_subset_right (Finset.sdiff_subset) hdisj.symm
  have hAB' : ∀ b ∈ B, ∀ a ∈ A', G.Adj b a := fun b hb a ha =>
    (hAB a (Finset.mem_sdiff.mp ha).1 b hb).symm
  have hB1 : k - 1 ≤ (B.erase b1).card := by rw [Finset.card_erase_of_mem hb1]; omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
  have hb2_er : b2 ∈ B.erase b1 := Finset.mem_erase.mpr ⟨hb12.symm, hb2⟩
  -- Build alternating list of order `2*(k - 1)` from `b2 ∈ B.erase b1` to `a0 ∈ A'`, then append `[b1]`!
  obtain ⟨lba, hlen, hnd, hmem, hch, hne, hhead, hlast⟩ :=
    bip_alt_list (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj')
      (fun b hb a ha => hAB' b (Finset.mem_of_mem_erase hb) a ha) hb2_er ha0 (by omega : 1 ≤ k - 1) hB1 hAk
  have hb1_not : b1 ∉ lba := fun h => by
    rcases hmem b1 h with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · exact Finset.disjoint_left.mp hdisj' hb1 h2
  have hx_not : x ∉ lba := fun h => by
    rcases hmem x h with h1 | h2
    · exact hxB (Finset.mem_of_mem_erase h1)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self _ _)
  have hy_not : y ∉ lba := fun h => by
    rcases hmem y h with h1 | h2
    · exact hyB (Finset.mem_of_mem_erase h1)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let l := [x, y] ++ (lba ++ [b1])
  refine cycle_of_list (by omega) l (by simp [l, hlen]; omega) ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨by simp [hxy], ?_, fun a ha b hb heq => ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton b1, fun u hu v hv heq => hb1_not ((List.mem_singleton.mp hv ▸ heq) ▸ hu)⟩
    · subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases List.mem_append.mp hb with hb' | hb'
      · rcases ha with rfl | rfl; exact hx_not hb'; exact hy_not hb'
      · rw [List.mem_singleton.mp hb'] at ha
        rcases ha with rfl | rfl; exact hxB hb1; exact hyB hb1
  · refine isChain_append_of_ne_nil (List.cons_ne_nil _ _)
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) ?_ ?_ ?_
    · simp [List.isChain_cons_cons, hxy_adj]
    · exact isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch (List.isChain_singleton b1)
        (by rw [hlast]; simp [(hAB' b1 hb1 a0 ha0).symm])
    · rw [List.head_append_of_ne_nil hne, hhead]; simp [hyb2]
  · rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_singleton, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons]
    exact hxb1.symm

/- ### Part 2: 2-Colour `K_{3k+1}` Structure and Odd-Cycle Ramsey Bound -/

/-- The 4-Line Jewel (Lemma 2.3(1)): if neither `G` nor `Gᶜ` contains `C_{2k+1}` or `C_{2k+2}`
(`k ≥ 3`), then neither contains any cycle of length `L ≥ 2*k + 1`. -/
private lemma four_line_jewel {N k : ℕ} (hk3 : 3 ≤ k) (G : SimpleGraph (Fin N))
    (hG1 : ¬ (cycleGraph (2 * k + 1) ⊑ G)) (hG2 : ¬ (cycleGraph (2 * k + 2) ⊑ G))
    (hC1 : ¬ (cycleGraph (2 * k + 1) ⊑ Gᶜ)) (hC2 : ¬ (cycleGraph (2 * k + 2) ⊑ Gᶜ)) :
    ∀ L : ℕ, 2 * k + 1 ≤ L → ¬ (cycleGraph L ⊑ G) ∧ ¬ (cycleGraph L ⊑ Gᶜ) := by
  have hstep : ∀ (H : SimpleGraph (Fin N)) (L : ℕ), 2 * k + 3 ≤ L →
      (cycleGraph L ⊑ H) → ¬ (cycleGraph (L - 1) ⊑ H) → ¬ (cycleGraph (L - 2) ⊑ H) →
      cycleGraph (2 * k + 1) ⊑ Hᶜ := by
    intro H L hL hCL hno1 hno2
    have : NeZero L := ⟨by omega⟩
    obtain ⟨f, hfinj, hfadj⟩ := fin_seq_of_cycle (by omega) hCL
    have hno_step2 : ∀ i : Fin L, ¬ H.Adj (f i) (f (i + 2)) := by
      intro i hadj
      apply hno1
      have : NeZero (L - 1) := ⟨by omega⟩
      let g : Fin (L - 1) → Fin N := fun t =>
        f (i + if t.val = 0 then (0 : Fin L) else ⟨t.val + 1, by omega⟩)
      have hginj : Function.Injective g := fun a b hab => by
        have h1 := add_left_cancel (hfinj hab)
        have h2 := congrArg Fin.val h1
        have haL := a.isLt; have hbL := b.isLt
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
        · exact Fin.ext (by omega)
        · simp [ha, hb] at h2
        · simp [ha, hb] at h2
        · simp [ha, hb] at h2; exact Fin.ext (by omega)
      refine cycle_of_fin_seq (by omega) g hginj (fun t => ?_)
      have htL := t.isLt
      by_cases ht0 : t.val = 0
      · have ht1 : (t + 1 : Fin (L - 1)).val = 1 := by
          simp [Fin.val_add, ht0, Nat.mod_eq_of_lt (by omega : 1 < L - 1)]
        dsimp only [g]; rw [if_pos ht0, if_neg (by omega), add_zero]
        have heq : (⟨(t + 1 : Fin (L - 1)).val + 1, by omega⟩ : Fin L) = 2 := by
          ext; simp [ht1, Nat.mod_eq_of_lt (by omega : 2 < L)]
        rw [heq]; exact hadj
      · by_cases htlast : t.val = L - 2
        · have ht1 : (t + 1 : Fin (L - 1)).val = 0 := by
            simp [Fin.val_add, htlast, Nat.mod_eq_of_lt (by omega : 1 < L - 1), show L - 2 + 1 = L - 1 by omega]
          dsimp only [g]; rw [if_neg ht0, if_pos ht1, add_zero]
          have hwrap : (i + ⟨t.val + 1, by omega⟩ : Fin L) + 1 = i := by
            rw [add_assoc]
            have h0 : (⟨t.val + 1, by omega⟩ : Fin L) + 1 = 0 := by
              ext; simp [Fin.val_add, htlast, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 2 + 1 + 1 = L by omega]
            rw [h0, add_zero]
          simpa [hwrap] using hfadj (i + ⟨t.val + 1, by omega⟩)
        · have ht1 : (t + 1 : Fin (L - 1)).val = t.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L - 1), Nat.mod_eq_of_lt (by omega : t.val + 1 < L - 1)]
          dsimp only [g]; rw [if_neg ht0, if_neg (by omega)]
          have heq : (i + ⟨t.val + 1, by omega⟩ : Fin L) + 1 = i + ⟨(t + 1 : Fin (L - 1)).val + 1, by omega⟩ := by
            rw [add_assoc]; congr 1; ext
            simp [Fin.val_add, ht1, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : t.val + 1 + 1 < L)]
          simpa [heq] using hfadj (i + ⟨t.val + 1, by omega⟩)
    have hno_step3 : ∀ i : Fin L, ¬ H.Adj (f i) (f (i + 3)) := by
      intro i hadj
      apply hno2
      have : NeZero (L - 2) := ⟨by omega⟩
      let g : Fin (L - 2) → Fin N := fun t =>
        f (i + if t.val = 0 then (0 : Fin L) else ⟨t.val + 2, by omega⟩)
      have hginj : Function.Injective g := fun a b hab => by
        have h1 := add_left_cancel (hfinj hab)
        have h2 := congrArg Fin.val h1
        have haL := a.isLt; have hbL := b.isLt
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
        · exact Fin.ext (by omega)
        · simp [ha, hb] at h2
        · simp [ha, hb] at h2
        · simp [ha, hb] at h2; exact Fin.ext (by omega)
      refine cycle_of_fin_seq (by omega) g hginj (fun t => ?_)
      have htL := t.isLt
      by_cases ht0 : t.val = 0
      · have ht1 : (t + 1 : Fin (L - 2)).val = 1 := by
          simp [Fin.val_add, ht0, Nat.mod_eq_of_lt (by omega : 1 < L - 2)]
        dsimp only [g]; rw [if_pos ht0, if_neg (by omega), add_zero]
        have heq : (⟨(t + 1 : Fin (L - 2)).val + 2, by omega⟩ : Fin L) = 3 := by
          ext; simp [ht1, Nat.mod_eq_of_lt (by omega : 3 < L)]
        rw [heq]; exact hadj
      · by_cases htlast : t.val = L - 3
        · have ht1 : (t + 1 : Fin (L - 2)).val = 0 := by
            simp [Fin.val_add, htlast, Nat.mod_eq_of_lt (by omega : 1 < L - 2), show L - 3 + 1 = L - 2 by omega]
          dsimp only [g]; rw [if_neg ht0, if_pos ht1, add_zero]
          have hwrap : (i + ⟨t.val + 2, by omega⟩ : Fin L) + 1 = i := by
            rw [add_assoc]
            have h0 : (⟨t.val + 2, by omega⟩ : Fin L) + 1 = 0 := by
              ext; simp [Fin.val_add, htlast, Nat.mod_eq_of_lt (by omega : 1 < L), show L - 3 + 2 + 1 = L by omega]
            rw [h0, add_zero]
          simpa [hwrap] using hfadj (i + ⟨t.val + 2, by omega⟩)
        · have ht1 : (t + 1 : Fin (L - 2)).val = t.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L - 2), Nat.mod_eq_of_lt (by omega : t.val + 1 < L - 2)]
          dsimp only [g]; rw [if_neg ht0, if_neg (by omega)]
          have heq : (i + ⟨t.val + 2, by omega⟩ : Fin L) + 1 = i + ⟨(t + 1 : Fin (L - 2)).val + 2, by omega⟩ := by
            rw [add_assoc]; congr 1; ext
            simp [Fin.val_add, ht1, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : t.val + 2 + 1 < L)]
          simpa [heq] using hfadj (i + ⟨t.val + 2, by omega⟩)
    -- Build `C_{2k+1}` in `Hᶜ`: `0, 2, 4, ..., 2k+2, 2k-1, 2k-3, ..., 3`!
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    let idx : Fin (2 * k + 1) → Fin L := fun t =>
      if h : t.val ≤ k + 1 then ⟨2 * t.val, by omega⟩
      else ⟨4 * k + 3 - 2 * t.val, by omega⟩
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      have hval := congrArg Fin.val hab; dsimp only [idx] at hval
      have haL := a.isLt; have hbL := b.isLt
      by_cases ha : a.val ≤ k + 1 <;> by_cases hb : b.val ≤ k + 1
      · rw [dif_pos ha, dif_pos hb] at hval; dsimp at hval; exact Fin.ext (by omega)
      · rw [dif_pos ha, dif_neg hb] at hval; dsimp at hval; omega
      · rw [dif_neg ha, dif_pos hb] at hval; dsimp at hval; omega
      · rw [dif_neg ha, dif_neg hb] at hval; dsimp at hval; exact Fin.ext (by omega)
    refine cycle_of_fin_seq (by omega) (fun t => f (idx t)) (hfinj.comp hidx_inj) (fun t => ?_)
    have htL := t.isLt
    have hne_f : f (idx t) ≠ f (idx (t + 1)) := fun h => by
      have h0 := hidx_inj (hfinj h)
      have h1 : (1 : Fin (2 * k + 1)) = 0 := by
        have := add_left_cancel (a := t) (b := 0) (c := 1) (by rw [add_zero]; exact h0)
        exact this.symm
      have hv := congrArg Fin.val h1; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)] at hv
    refine ⟨hne_f, ?_⟩
    by_cases ht_last : t.val = 2 * k
    · have ht1 : (t + 1 : Fin (2 * k + 1)).val = 0 := by
        simp [Fin.val_add, ht_last, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
      have h1 : idx t = 3 := by
        dsimp only [idx]; rw [dif_neg (by omega)]; ext; simp [ht_last, Nat.mod_eq_of_lt (by omega : 3 < L)]; omega
      have h2 : idx (t + 1) = 0 := by
        dsimp only [idx]; rw [dif_pos (by omega)]; ext; simp [ht1]
      rw [h1, h2]; exact fun hadj => hno_step3 0 (by simpa using hadj.symm)
    · have ht1 : (t + 1 : Fin (2 * k + 1)).val = t.val + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1), Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * k + 1)]
      by_cases hlt : t.val < k + 1
      · have heq : idx (t + 1) = idx t + 2 := by
          dsimp only [idx]; rw [dif_pos (by omega), dif_pos (by omega)]; ext
          simp [Fin.val_add, ht1, Nat.mod_eq_of_lt (by omega : 2 < L), Nat.mod_eq_of_lt (by omega : 2 * t.val + 2 < L)]; omega
        rw [heq]; exact hno_step2 (idx t)
      · by_cases hmid : t.val = k + 1
        · have heq : idx t = idx (t + 1) + 3 := by
            dsimp only [idx]; rw [dif_pos (by omega), dif_neg (by omega)]; ext
            simp [Fin.val_add, ht1, hmid, Nat.mod_eq_of_lt (by omega : 3 < L),
              show 4 * k + 3 - 2 * (k + 1 + 1) + 3 = 2 * (k + 1) by omega,
              Nat.mod_eq_of_lt (by omega : 2 * (k + 1) < L)]
          rw [heq]; exact fun hadj => hno_step3 (idx (t + 1)) hadj.symm
        · have heq : idx t = idx (t + 1) + 2 := by
            dsimp only [idx]; rw [dif_neg (by omega), dif_neg (by omega)]; ext
            simp [Fin.val_add, ht1, Nat.mod_eq_of_lt (by omega : 2 < L),
              show 4 * k + 3 - 2 * (t.val + 1) + 2 = 4 * k + 3 - 2 * t.val by omega,
              Nat.mod_eq_of_lt (by omega : 4 * k + 3 - 2 * t.val < L)]
          rw [heq]; exact fun hadj => hno_step2 (idx (t + 1)) hadj.symm
  intro L hL
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases h1 : L = 2 * k + 1
    · subst h1; exact ⟨hG1, hC1⟩
    · by_cases h2 : L = 2 * k + 2
      · subst h2; exact ⟨hG2, hC2⟩
      · have hL3 : 2 * k + 3 ≤ L := by omega
        have ⟨hG_m1, hC_m1⟩ := ih (L - 1) (by omega) (by omega)
        have ⟨hG_m2, hC_m2⟩ := ih (L - 2) (by omega) (by omega)
        refine ⟨fun hGL => hC1 (hstep G L hL3 hGL hG_m1 hG_m2), fun hCL => hG1 ?_⟩
        have hcc := hstep Gᶜ L hL3 hCL hC_m1 hC_m2
        rwa [compl_compl] at hcc

/-- Nikiforov-Schelp (2008) Lemma 14 (5-line elementary proof):
if `G` on `Fin (2*m)` (`m ≥ 4`) contains the Hamiltonian cycle `i — i + 1` and neither `G`
nor `Gᶜ` contains `C_{2m-1}`, then `G` has NO same-parity chords (hence is bipartite on evens/odds). -/
private lemma ns_lemma14 {m : ℕ} [NeZero (2 * m)] (hm4 : 4 ≤ m) (G : SimpleGraph (Fin (2 * m)))
    (hcyc : ∀ i : Fin (2 * m), G.Adj i (i + 1))
    (hG : ¬ (cycleGraph (2 * m - 1) ⊑ G)) (hC : ¬ (cycleGraph (2 * m - 1) ⊑ Gᶜ)) :
    ∀ u v : Fin (2 * m), u ≠ v → u.val % 2 = v.val % 2 → ¬ G.Adj u v := by
  have : NeZero (2 * m - 1) := ⟨by omega⟩
  -- Step 1: every step-2 chord `i — i + 2` is absent from `G`
  have hno2 : ∀ i : Fin (2 * m), ¬ G.Adj i (i + 2) := by
    intro i hadj
    apply hG
    let g : Fin (2 * m - 1) → Fin (2 * m) := fun t =>
      i + if t.val = 0 then (0 : Fin (2 * m)) else ⟨t.val + 1, by omega⟩
    have hginj : Function.Injective g := fun a b hab => by
      have h1 := congrArg Fin.val (add_left_cancel hab)
      have haL := a.isLt; have hbL := b.isLt
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (by omega)
      · simp [ha, hb] at h1
      · simp [ha, hb] at h1
      · simp [ha, hb] at h1; exact Fin.ext (by omega)
    refine cycle_of_fin_seq (by omega) g hginj (fun t => ?_)
    have htL := t.isLt
    by_cases ht0 : t.val = 0
    · have ht1 : (t + 1 : Fin (2 * m - 1)).val = 1 := by
        simp [Fin.val_add, ht0, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1)]
      dsimp only [g]; rw [if_pos ht0, if_neg (by omega), add_zero]
      have heq : (⟨(t + 1 : Fin (2 * m - 1)).val + 1, by omega⟩ : Fin (2 * m)) = 2 := by
        ext; simp [ht1, Nat.mod_eq_of_lt (by omega : 2 < 2 * m)]
      rw [heq]; exact hadj
    · by_cases htlast : t.val = 2 * m - 2
      · have ht1 : (t + 1 : Fin (2 * m - 1)).val = 0 := by
          simp [Fin.val_add, htlast, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1), show 2 * m - 2 + 1 = 2 * m - 1 by omega]
        dsimp only [g]; rw [if_neg ht0, if_pos ht1, add_zero]
        have hwrap : (i + ⟨t.val + 1, by omega⟩ : Fin (2 * m)) + 1 = i := by
          rw [add_assoc]
          have h0 : (⟨t.val + 1, by omega⟩ : Fin (2 * m)) + 1 = 0 := by
            ext; simp [Fin.val_add, htlast, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show 2 * m - 2 + 1 + 1 = 2 * m by omega]
          rw [h0, add_zero]
        simpa [hwrap] using hcyc (i + ⟨t.val + 1, by omega⟩)
      · have ht1 : (t + 1 : Fin (2 * m - 1)).val = t.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1), Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * m - 1)]
        dsimp only [g]; rw [if_neg ht0, if_neg (by omega)]
        have heq : (i + ⟨t.val + 1, by omega⟩ : Fin (2 * m)) + 1 = i + ⟨(t + 1 : Fin (2 * m - 1)).val + 1, by omega⟩ := by
          rw [add_assoc]; congr 1; ext
          simp [Fin.val_add, ht1, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Nat.mod_eq_of_lt (by omega : t.val + 1 + 1 < 2 * m)]
        simpa [heq] using hcyc (i + ⟨t.val + 1, by omega⟩)
  -- Step 2: suppose `G.Adj u v` with `u ≠ v` and `u.val % 2 = v.val % 2`
  intro u v huv hpar hadj_uv
  set d := (v - u).val
  have hd_pos : 0 < d := by
    by_contra h0; push Not at h0
    exact huv (sub_eq_zero.mp (Fin.ext (by omega : (v - u).val = 0))).symm
  have hd_lt : d < 2 * m := (v - u).isLt
  have hd_even : d % 2 = 0 := by
    have hsum : u + (v - u) = v := add_sub_cancel u v
    have hv := congrArg Fin.val hsum
    rw [Fin.val_add] at hv
    have h2 : (u.val + d) % (2 * m) % 2 = (u.val + d) % 2 := Nat.mod_mod_of_dvd _ ⟨m, rfl⟩
    have : v.val % 2 = (u.val + d) % 2 := by rw [← hv]; exact h2
    omega
  set r := d / 2
  have hd_eq : d = 2 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have hrm : r ≤ m - 1 := by omega
  let w : Fin (2 * m) → Fin (2 * m) := fun x => u + x
  have hw_inj : Function.Injective w := fun a b h => add_left_cancel h
  have hw_cyc : ∀ x : Fin (2 * m), G.Adj (w x) (w (x + 1)) := fun x => by
    dsimp only [w]; rw [← add_assoc]; exact hcyc (u + x)
  have hw_no2 : ∀ x : Fin (2 * m), ¬ G.Adj (w x) (w (x + 2)) := fun x => by
    dsimp only [w]; rw [← add_assoc]; exact hno2 (u + x)
  have hw_0_2r : G.Adj (w 0) (w ⟨2 * r, by omega⟩) := by
    have h1 : w 0 = u := add_zero u
    have h2 : w ⟨2 * r, by omega⟩ = v := by
      have : (⟨2 * r, by omega⟩ : Fin (2 * m)) = v - u := Fin.ext (by dsimp; omega)
      dsimp only [w]; rw [this]; exact add_sub_cancel u v
    rw [h1, h2]; exact hadj_uv
  have hr2 : 2 ≤ r := by
    by_contra h1; have hreq : r = 1 := by omega
    apply hw_no2 0
    have heq : (0 : Fin (2 * m)) + 2 = ⟨2 * r, by omega⟩ := by
      ext; simp [hreq, Nat.mod_eq_of_lt (by omega : 2 < 2 * m)]
    rw [heq]; exact hw_0_2r
  have hrm2 : r ≤ m - 2 := by
    by_contra h1; have hreq : r = m - 1 := by omega
    apply hw_no2 ⟨2 * r, by omega⟩
    have heq : (⟨2 * r, by omega⟩ : Fin (2 * m)) + 2 = 0 := by
      ext; simp [Fin.val_add, hreq, Nat.mod_eq_of_lt (by omega : 2 < 2 * m), show 2 * (m - 1) + 2 = 2 * m by omega]
    rw [heq]; exact hw_0_2r.symm
  -- Subclaim A: `¬ G.Adj (w ⟨2*r + 2, _⟩) (w 1)`
  have hA : ¬ G.Adj (w ⟨2 * r + 2, by omega⟩) (w ⟨1, by omega⟩) := by
    intro hadjA
    apply hG
    let g : Fin (2 * m - 1) → Fin (2 * m) := fun t =>
      if t.val = 0 then (0 : Fin (2 * m))
      else if h1 : t.val ≤ 2 * r then ⟨2 * r + 1 - t.val, by omega⟩
      else ⟨t.val + 1, by omega⟩
    have hginj : Function.Injective g := fun a b hab => by
      have hv := congrArg Fin.val hab; dsimp only [g] at hv
      have haL := a.isLt; have hbL := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [if_pos ha0, if_neg hb0] at hv
        by_cases hb1 : b.val ≤ 2 * r
        · rw [dif_pos hb1] at hv; simp at hv; omega
        · rw [dif_neg hb1] at hv; simp at hv
      · rw [if_neg ha0, if_pos hb0] at hv
        by_cases ha1 : a.val ≤ 2 * r
        · rw [dif_pos ha1] at hv; simp at hv; omega
        · rw [dif_neg ha1] at hv; simp at hv
      · rw [if_neg ha0, if_neg hb0] at hv
        by_cases ha1 : a.val ≤ 2 * r <;> by_cases hb1 : b.val ≤ 2 * r
        · rw [dif_pos ha1, dif_pos hb1] at hv; dsimp at hv; exact Fin.ext (by omega)
        · rw [dif_pos ha1, dif_neg hb1] at hv; dsimp at hv; omega
        · rw [dif_neg ha1, dif_pos hb1] at hv; dsimp at hv; omega
        · rw [dif_neg ha1, dif_neg hb1] at hv; dsimp at hv; exact Fin.ext (by omega)
    refine cycle_of_fin_seq (by omega) (w ∘ g) (hw_inj.comp hginj) (fun t => ?_)
    have htL := t.isLt
    by_cases ht0 : t.val = 0
    · have ht1 : (t + 1 : Fin (2 * m - 1)).val = 1 := by
        simp [Fin.val_add, ht0, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1)]
      have h0 : g t = 0 := by dsimp only [g]; rw [if_pos ht0]
      have h1 : g (t + 1) = ⟨2 * r, by omega⟩ := by
        dsimp only [g]; rw [if_neg (by omega), dif_pos (by omega)]; ext; dsimp; omega
      change G.Adj (w (g t)) (w (g (t + 1))); rw [h0, h1]; exact hw_0_2r
    · by_cases ht_last : t.val = 2 * m - 2
      · have ht1 : (t + 1 : Fin (2 * m - 1)).val = 0 := by
          simp [Fin.val_add, ht_last, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1), show 2 * m - 2 + 1 = 2 * m - 1 by omega]
        have h0 : g t = ⟨2 * m - 1, by omega⟩ := by
          dsimp only [g]; rw [if_neg ht0, dif_neg (by omega)]; ext; dsimp; omega
        have h1 : g (t + 1) = 0 := by dsimp only [g]; rw [if_pos ht1]
        have hwrap : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) + 1 = 0 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m), show 2 * m - 1 + 1 = 2 * m by omega]
        change G.Adj (w (g t)) (w (g (t + 1))); rw [h0, h1, ← hwrap]; exact hw_cyc _
      · have ht1 : (t + 1 : Fin (2 * m - 1)).val = t.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1), Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * m - 1)]
        by_cases hlt : t.val < 2 * r
        · have heq : g t = g (t + 1) + 1 := by
            dsimp only [g]; rw [if_neg ht0, dif_pos (by omega), if_neg (by omega), dif_pos (by omega)]
            ext; dsimp; rw [Fin.val_add]; dsimp
            rw [ht1, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
              show 2 * r + 1 - (t.val + 1) + 1 = 2 * r + 1 - t.val by omega,
              Nat.mod_eq_of_lt (by omega : 2 * r + 1 - t.val < 2 * m)]
          change G.Adj (w (g t)) (w (g (t + 1))); rw [heq]; exact (hw_cyc _).symm
        · by_cases heq2r : t.val = 2 * r
          · have h0 : g t = ⟨1, by omega⟩ := by
              dsimp only [g]; rw [if_neg ht0, dif_pos (by omega)]; ext; dsimp; omega
            have h1 : g (t + 1) = ⟨2 * r + 2, by omega⟩ := by
              dsimp only [g]; rw [if_neg (by omega), dif_neg (by omega)]; ext; dsimp; omega
            change G.Adj (w (g t)) (w (g (t + 1))); rw [h0, h1]; exact hadjA.symm
          · have heq : g (t + 1) = g t + 1 := by
              dsimp only [g]; rw [if_neg ht0, dif_neg (by omega), if_neg (by omega), dif_neg (by omega)]
              ext; simp [Fin.val_add, ht1, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
                Nat.mod_eq_of_lt (by omega : t.val + 1 + 1 < 2 * m)]
            change G.Adj (w (g t)) (w (g (t + 1))); rw [heq]; exact hw_cyc _
  -- Subclaim B: `¬ G.Adj (w ⟨2*r - 2, _⟩) (w ⟨2*m - 1, _⟩)`
  have hB : ¬ G.Adj (w ⟨2 * r - 2, by omega⟩) (w ⟨2 * m - 1, by omega⟩) := by
    intro hadjB
    apply hG
    let g : Fin (2 * m - 1) → Fin (2 * m) := fun t =>
      if t.val = 0 then (0 : Fin (2 * m))
      else if h1 : t.val ≤ 2 * m - 2 * r then ⟨2 * r + t.val - 1, by omega⟩
      else ⟨2 * m - 1 - t.val, by omega⟩
    have hginj : Function.Injective g := fun a b hab => by
      have hv := congrArg Fin.val hab; dsimp only [g] at hv
      have haL := a.isLt; have hbL := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [if_pos ha0, if_neg hb0] at hv
        by_cases hb1 : b.val ≤ 2 * m - 2 * r
        · rw [dif_pos hb1] at hv; simp at hv; omega
        · rw [dif_neg hb1] at hv; simp at hv; omega
      · rw [if_neg ha0, if_pos hb0] at hv
        by_cases ha1 : a.val ≤ 2 * m - 2 * r
        · rw [dif_pos ha1] at hv; simp at hv; omega
        · rw [dif_neg ha1] at hv; simp at hv; omega
      · rw [if_neg ha0, if_neg hb0] at hv
        by_cases ha1 : a.val ≤ 2 * m - 2 * r <;> by_cases hb1 : b.val ≤ 2 * m - 2 * r
        · rw [dif_pos ha1, dif_pos hb1] at hv; dsimp at hv; exact Fin.ext (by omega)
        · rw [dif_pos ha1, dif_neg hb1] at hv; dsimp at hv; omega
        · rw [dif_neg ha1, dif_pos hb1] at hv; dsimp at hv; omega
        · rw [dif_neg ha1, dif_neg hb1] at hv; dsimp at hv; exact Fin.ext (by omega)
    refine cycle_of_fin_seq (by omega) (w ∘ g) (hw_inj.comp hginj) (fun t => ?_)
    have htL := t.isLt
    by_cases ht0 : t.val = 0
    · have ht1 : (t + 1 : Fin (2 * m - 1)).val = 1 := by
        simp [Fin.val_add, ht0, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1)]
      have h0 : g t = 0 := by dsimp only [g]; rw [if_pos ht0]
      have h1 : g (t + 1) = ⟨2 * r, by omega⟩ := by
        dsimp only [g]; rw [if_neg (by omega), dif_pos (by omega)]; ext; dsimp; omega
      change G.Adj (w (g t)) (w (g (t + 1))); rw [h0, h1]; exact hw_0_2r
    · by_cases ht_last : t.val = 2 * m - 2
      · have ht1 : (t + 1 : Fin (2 * m - 1)).val = 0 := by
          simp [Fin.val_add, ht_last, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1), show 2 * m - 2 + 1 = 2 * m - 1 by omega]
        have h0 : g t = ⟨1, by omega⟩ := by
          dsimp only [g]; rw [if_neg ht0, dif_neg (by omega)]; ext; dsimp; omega
        have h1 : g (t + 1) = 0 := by dsimp only [g]; rw [if_pos ht1]
        have h01 : (0 : Fin (2 * m)) + 1 = ⟨1, by omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
        change G.Adj (w (g t)) (w (g (t + 1))); rw [h0, h1, ← h01]; exact (hw_cyc 0).symm
      · have ht1 : (t + 1 : Fin (2 * m - 1)).val = t.val + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1), Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * m - 1)]
        by_cases hlt : t.val < 2 * m - 2 * r
        · have heq : g (t + 1) = g t + 1 := by
            dsimp only [g]; rw [if_neg ht0, dif_pos (by omega), if_neg (by omega), dif_pos (by omega)]
            ext
            show 2 * r + (t + 1 : Fin (2 * m - 1)).val - 1 = ((2 * r + t.val - 1) + (1 : Fin (2 * m)).val) % (2 * m)
            rw [ht1, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
              show 2 * r + t.val - 1 + 1 = 2 * r + (t.val + 1) - 1 by omega,
              Nat.mod_eq_of_lt (by omega : 2 * r + (t.val + 1) - 1 < 2 * m)]
          change G.Adj (w (g t)) (w (g (t + 1))); rw [heq]; exact hw_cyc _
        · by_cases hmid : t.val = 2 * m - 2 * r
          · have h0 : g t = ⟨2 * m - 1, by omega⟩ := by
              dsimp only [g]; rw [if_neg ht0, dif_pos (by omega)]; ext; dsimp; omega
            have h1 : g (t + 1) = ⟨2 * r - 2, by omega⟩ := by
              dsimp only [g]; rw [if_neg (by omega), dif_neg (by omega)]; ext; dsimp; omega
            change G.Adj (w (g t)) (w (g (t + 1))); rw [h0, h1]; exact hadjB.symm
          · have heq : g t = g (t + 1) + 1 := by
              dsimp only [g]; rw [if_neg ht0, dif_neg (by omega), if_neg (by omega), dif_neg (by omega)]
              ext; dsimp; rw [Fin.val_add]; dsimp
              rw [ht1, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
                show 2 * m - 1 - (t.val + 1) + 1 = 2 * m - 1 - t.val by omega,
                Nat.mod_eq_of_lt (by omega : 2 * m - 1 - t.val < 2 * m)]
            change G.Adj (w (g t)) (w (g (t + 1))); rw [heq]; exact (hw_cyc _).symm
  -- Subclaim C: explicit `C_{2m-1}` in `Gᶜ` omitting ONLY `w (2*r)`!
  apply hC
  let g : Fin (2 * m - 1) → Fin (2 * m) := fun t =>
    if h : t.val < m - 1 then ⟨(2 * r + 2 + 2 * t.val) % (2 * m), Nat.mod_lt _ (by omega)⟩
    else ⟨2 * m - 1 - 2 * (t.val - (m - 1)), by omega⟩
  have hginj : Function.Injective g := fun a b hab => by
    have hv := congrArg Fin.val hab; dsimp only [g] at hv
    have haL := a.isLt; have hbL := b.isLt
    by_cases ha : a.val < m - 1 <;> by_cases hb : b.val < m - 1
    · rw [dif_pos ha, dif_pos hb] at hv; dsimp at hv
      by_cases h1 : 2 * r + 2 + 2 * a.val < 2 * m <;> by_cases h2 : 2 * r + 2 + 2 * b.val < 2 * m
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by omega)
    · rw [dif_pos ha, dif_neg hb] at hv; dsimp at hv
      have hev : (2 * r + 2 + 2 * a.val) % (2 * m) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]; omega
      omega
    · rw [dif_neg ha, dif_pos hb] at hv; dsimp at hv
      have hev : (2 * r + 2 + 2 * b.val) % (2 * m) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]; omega
      omega
    · rw [dif_neg ha, dif_neg hb] at hv; dsimp at hv; exact Fin.ext (by omega)
  refine cycle_of_fin_seq (by omega) (w ∘ g) (hw_inj.comp hginj) (fun t => ?_)
  have htL := t.isLt
  have hne : w (g t) ≠ w (g (t + 1)) := fun h => by
    have h0 := hginj (hw_inj h)
    have h1 : (1 : Fin (2 * m - 1)) = 0 := by
      have := add_left_cancel (a := t) (b := 0) (c := 1) (by rw [add_zero]; exact h0)
      exact this.symm
    have hv := congrArg Fin.val h1; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1)] at hv
  refine ⟨hne, ?_⟩
  by_cases ht_last : t.val = 2 * m - 2
  · have ht1 : (t + 1 : Fin (2 * m - 1)).val = 0 := by
      simp [Fin.val_add, ht_last, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1), show 2 * m - 2 + 1 = 2 * m - 1 by omega]
    have h0 : g t = ⟨1, by omega⟩ := by
      dsimp only [g]; rw [dif_neg (by omega)]; ext; dsimp; omega
    have h1 : g (t + 1) = ⟨2 * r + 2, by omega⟩ := by
      dsimp only [g]; rw [dif_pos (by omega)]; ext; dsimp; rw [ht1]; simp [Nat.mod_eq_of_lt (by omega : 2 * r + 2 < 2 * m)]
    change ¬ G.Adj (w (g t)) (w (g (t + 1))); rw [h0, h1]; exact fun h => hA h.symm
  · have ht1 : (t + 1 : Fin (2 * m - 1)).val = t.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m - 1), Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * m - 1)]
    by_cases hlt : t.val + 1 < m - 1
    · have heq : g (t + 1) = g t + 2 := by
        dsimp only [g]; rw [dif_pos (by omega), dif_pos (by omega)]; ext
        simp [Fin.val_add, ht1, Nat.mod_eq_of_lt (by omega : 2 < 2 * m), Nat.mod_add_mod,
          show 2 * r + 2 + 2 * (t.val + 1) = 2 * r + 2 + 2 * t.val + 2 by omega]
      change ¬ G.Adj (w (g t)) (w (g (t + 1))); rw [heq]; exact hw_no2 _
    · by_cases hmid : t.val = m - 2
      · have h0 : g t = ⟨2 * r - 2, by omega⟩ := by
          dsimp only [g]; rw [dif_pos (by omega)]; ext; dsimp
          rw [hmid, show 2 * r + 2 + 2 * (m - 2) = 2 * m + (2 * r - 2) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 2 * r - 2 < 2 * m)]
        have h1 : g (t + 1) = ⟨2 * m - 1, by omega⟩ := by
          dsimp only [g]; rw [dif_neg (by omega)]; ext; dsimp; omega
        change ¬ G.Adj (w (g t)) (w (g (t + 1))); rw [h0, h1]; exact hB
      · have heq : g t = g (t + 1) + 2 := by
          dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega)]; ext
          simp [Fin.val_add, ht1, Nat.mod_eq_of_lt (by omega : 2 < 2 * m),
            show 2 * m - 1 - 2 * (t.val + 1 - (m - 1)) + 2 = 2 * m - 1 - 2 * (t.val - (m - 1)) by omega,
            Nat.mod_eq_of_lt (by omega : 2 * m - 1 - 2 * (t.val - (m - 1)) < 2 * m)]
        change ¬ G.Adj (w (g t)) (w (g (t + 1))); rw [heq]; exact fun h => hw_no2 _ h.symm

/-- Lemma 2.1 (Bipartite-to-Clean Upgrade). -/
private lemma lemma_2_1 {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {S A1 A2 : Finset V} (hdisj : Disjoint A1 A2) (hun : A1 ∪ A2 = S)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (_hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (_hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hRbip1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ R.Adj u v)
    (hRbip2 : ∀ u ∈ A2, ∀ v ∈ A2, ¬ R.Adj u v)
    (hS : 2 * k + 2 ≤ S.card) :
    ∃ c ∈ S, ∃ C1 C2 : Finset V, C1 ⊆ A1 ∧ C2 ⊆ A2 ∧ Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
      C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
      (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C1, ∀ v ∈ C2, R.Adj u v) := by
  have hA1_sub : A1 ⊆ S := hun ▸ Finset.subset_union_left
  have hA2_sub : A2 ⊆ S := hun ▸ Finset.subset_union_right
  have hA1_B : ∀ u ∈ A1, ∀ v ∈ A1, u ≠ v → B.Adj u v := fun u hu v hv hne =>
    (hcov u (hA1_sub hu) v (hA1_sub hv) hne).resolve_left (hRbip1 u hu v hv)
  have hA2_B : ∀ u ∈ A2, ∀ v ∈ A2, u ≠ v → B.Adj u v := fun u hu v hv hne =>
    (hcov u (hA2_sub hu) v (hA2_sub hv) hne).resolve_left (hRbip2 u hu v hv)
  have hA1_le : A1.card ≤ 2 * k := clique_card_le (by omega) hnoB hA1_B
  have hA2_le : A2.card ≤ 2 * k := clique_card_le (by omega) hnoB hA2_B
  have hsum : 2 * k + 1 ≤ A1.card + A2.card := by
    have := Finset.card_union_of_disjoint hdisj; rw [hun] at this; omega
  have hno_match : ∀ u1 ∈ A1, ∀ u2 ∈ A1, ∀ v1 ∈ A2, ∀ v2 ∈ A2,
      u1 ≠ u2 → v1 ≠ v2 → B.Adj u1 v1 → B.Adj u2 v2 → False := fun u1 hu1 u2 hu2 v1 hv1 v2 hv2 hu12 hv12 he1 he2 =>
    hnoB (two_clique_join_edges (by omega) hdisj hA1_B hA2_B hu1 hu2 hu12 hv1 hv2 hv12 he1 he2 hsum)
  have hex_c : ∃ c ∈ S, ∀ u ∈ A1.erase c, ∀ v ∈ A2.erase c, ¬ B.Adj u v := by
    by_cases hex : ∃ u ∈ A1, ∃ v ∈ A2, B.Adj u v
    · obtain ⟨u0, hu0, v0, hv0, huv0⟩ := hex
      by_cases hex_u : ∃ v1 ∈ A2, v1 ≠ v0 ∧ B.Adj u0 v1
      · obtain ⟨v1, hv1, hv10, huv1⟩ := hex_u
        refine ⟨u0, hA1_sub hu0, fun u hu v hv hB => ?_⟩
        have hu_ne : u ≠ u0 := (Finset.mem_erase.mp hu).1
        have huA : u ∈ A1 := Finset.mem_of_mem_erase hu
        have hvA : v ∈ A2 := Finset.mem_of_mem_erase hv
        by_cases hv_eq : v = v0
        · exact hno_match u0 hu0 u huA v1 hv1 v hvA hu_ne.symm (hv_eq ▸ hv10) huv1 hB
        · exact hno_match u0 hu0 u huA v0 hv0 v hvA hu_ne.symm (Ne.symm hv_eq) huv0 hB
      · push Not at hex_u
        refine ⟨v0, hA2_sub hv0, fun u hu v hv hB => ?_⟩
        have hv_ne : v ≠ v0 := (Finset.mem_erase.mp hv).1
        have huA : u ∈ A1 := Finset.mem_of_mem_erase hu
        have hvA : v ∈ A2 := Finset.mem_of_mem_erase hv
        by_cases hu_eq : u = u0
        · exact hex_u v hvA hv_ne (hu_eq ▸ hB)
        · exact hno_match u0 hu0 u huA v0 hv0 v hvA (Ne.symm hu_eq) hv_ne.symm huv0 hB
    · push Not at hex
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨c, hc, fun u hu v hv => hex u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)⟩
  obtain ⟨c, hcS, hclean⟩ := hex_c
  refine ⟨c, hcS, A1.erase c, A2.erase c, Finset.erase_subset _ _, Finset.erase_subset _ _,
    hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
    ?_, (Finset.card_erase_le).trans hA1_le, (Finset.card_erase_le).trans hA2_le,
    fun u hu v hv hne => hA1_B u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
    fun u hu v hv hne => hA2_B u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne,
    fun u hu v hv => ?_⟩
  · ext x; simp only [Finset.mem_union, Finset.mem_erase, ← hun]; tauto
  · have huS : u ∈ S := hA1_sub (Finset.mem_of_mem_erase hu)
    have hvS : v ∈ S := hA2_sub (Finset.mem_of_mem_erase hv)
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hu) (h ▸ Finset.mem_of_mem_erase hv)
    exact (hcov u huS v hvS huv).resolve_right (hclean u hu v hv)

/-- Lemma 2.2 (Bipartite Absorption Lemma). -/
private lemma lemma_2_2 {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    {S A0 B0 : Finset V} (hA0_sub : A0 ⊆ S) (hB0_sub : B0 ⊆ S) (hdisj0 : Disjoint A0 B0)
    (hA0_k : k + 1 ≤ A0.card) (hB0_k : k ≤ B0.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hA0_B : ∀ u ∈ A0, ∀ v ∈ A0, u ≠ v → B.Adj u v)
    (hB0_B : ∀ u ∈ B0, ∀ v ∈ B0, u ≠ v → B.Adj u v)
    (hAB_R : ∀ a ∈ A0, ∀ b ∈ B0, R.Adj a b)
    (hS : 2 * k + 2 ≤ S.card) :
    ∃ c ∈ S, ∃ C1 C2 : Finset V, Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
      C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
      (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ C1, ∀ v ∈ C2, R.Adj u v) := by
  set Rest := S \ (A0 ∪ B0)
  have hno_bothR : ∀ v ∈ Rest, ¬ ((∃ a ∈ A0, R.Adj v a) ∧ (∃ b ∈ B0, R.Adj v b)) := by
    rintro v hv ⟨⟨a0, ha0, hva⟩, ⟨b0, hb0, hvb⟩⟩
    have hvnot := (Finset.mem_sdiff.mp hv).2
    have hvA : v ∉ A0 := fun h => hvnot (Finset.mem_union_left _ h)
    have hvB : v ∉ B0 := fun h => hvnot (Finset.mem_union_right _ h)
    exact hnoR (bip_triangle_cycle (by omega) hdisj0 hAB_R hvA hvB ha0 hb0 hva hvb (by omega) hB0_k)
  let Bad := Rest.filter (fun v => 2 ≤ (A0.filter (B.Adj v)).card ∧ 2 ≤ (B0.filter (B.Adj v)).card)
  have hBad_le : Bad.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := exists_two_mem (by omega : 2 ≤ Bad.card)
    have hz1R := (Finset.mem_filter.mp hz1).1
    have hz2R := (Finset.mem_filter.mp hz2).1
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    have hz1A : z1 ∉ A0 := fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_union_left _ h)
    have hz1B : z1 ∉ B0 := fun h => (Finset.mem_sdiff.mp hz1R).2 (Finset.mem_union_right _ h)
    have hz2A : z2 ∉ A0 := fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_union_left _ h)
    have hz2B : z2 ∉ B0 := fun h => (Finset.mem_sdiff.mp hz2R).2 (Finset.mem_union_right _ h)
    exact hnoB (two_clique_join_two_bridges (by omega) hdisj0 hA0_B hB0_B hz12
      hz1A hz1B hz2A hz2B h1.1 h1.2 h2.1 h2.2 (by omega))
  let RestGood := Rest \ Bad
  let RestA := RestGood.filter (fun v => ∀ a ∈ A0, ¬ R.Adj v a)
  let RestB := RestGood.filter (fun v => ∀ b ∈ B0, ¬ R.Adj v b)
  have hRA_RB_disj : Disjoint RestA RestB := by
    refine Finset.disjoint_left.mpr (fun v hvA hvB => ?_)
    have hvG := (Finset.mem_filter.mp hvA).1
    have hvR := (Finset.mem_sdiff.mp hvG).1
    have hvS := (Finset.mem_sdiff.mp hvR).1
    have hvnot := (Finset.mem_sdiff.mp hvR).2
    have hnoA := (Finset.mem_filter.mp hvA).2
    have hnoB' := (Finset.mem_filter.mp hvB).2
    have hBA : A0.filter (B.Adj v) = A0 := by
      ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha
      exact (hcov v hvS a (hA0_sub ha) (fun h => hvnot (Finset.mem_union_left _ (h ▸ ha)))).resolve_left (hnoA a ha)
    have hBB : B0.filter (B.Adj v) = B0 := by
      ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb
      exact (hcov v hvS b (hB0_sub hb) (fun h => hvnot (Finset.mem_union_right _ (h ▸ hb)))).resolve_left (hnoB' b hb)
    exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvR, by rw [hBA]; omega, by rw [hBB]; omega⟩)
  have hRA_RB_un : RestA ∪ RestB = RestGood := by
    ext v; simp only [Finset.mem_union, RestA, RestB, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hnb := hno_bothR v (Finset.mem_sdiff.mp hv).1
      by_cases hA : ∀ a ∈ A0, ¬ R.Adj v a
      · exact Or.inl ⟨hv, hA⟩
      · push Not at hA
        exact Or.inr ⟨hv, fun b hb hvb => hnb ⟨hA, ⟨b, hb, hvb⟩⟩⟩
  let Atil := A0 ∪ RestA
  let Btil := B0 ∪ RestB
  have hAtil_Btil_disj : Disjoint Atil Btil := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj0, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hRA_RB_disj⟩⟩
    · refine Finset.disjoint_right.mpr (fun v hv hvA0 => ?_)
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).2 (Finset.mem_union_left _ hvA0)
    · refine Finset.disjoint_left.mpr (fun v hv hvB0 => ?_)
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).2 (Finset.mem_union_right _ hvB0)
  have hAtil_Btil_un : Atil ∪ Btil = S \ Bad := by
    ext v
    have hBad_sub : Bad ⊆ Rest := Finset.filter_subset _ _
    simp only [Atil, Btil, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hv | hv) | (hv | hv))
      · exact ⟨hA0_sub hv, fun hb => (Finset.mem_sdiff.mp (hBad_sub hb)).2 (Finset.mem_union_left _ hv)⟩
      · have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
        exact ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩
      · exact ⟨hB0_sub hv, fun hb => (Finset.mem_sdiff.mp (hBad_sub hb)).2 (Finset.mem_union_right _ hv)⟩
      · have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
        exact ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩
    · rintro ⟨hvS, hvnotBad⟩
      by_cases hv0 : v ∈ A0 ∪ B0
      · rcases Finset.mem_union.mp hv0 with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · have hvG : v ∈ RestGood := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvS, hv0⟩, hvnotBad⟩
        rw [← hRA_RB_un] at hvG
        rcases Finset.mem_union.mp hvG with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  have hdegR_Atil : ∀ v ∈ Atil, k - 1 ≤ (B0.filter (R.Adj v)).card := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv0 | hvR
    · have : B0.filter (R.Adj v) = B0 := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb; exact hAB_R v hv0 b hb
      rw [this]; omega
    · have hvG := (Finset.mem_filter.mp hvR).1
      have hnoA := (Finset.mem_filter.mp hvR).2
      have hvRest := (Finset.mem_sdiff.mp hvG).1
      have hvS := (Finset.mem_sdiff.mp hvRest).1
      have hvnot := (Finset.mem_sdiff.mp hvRest).2
      have hBA : A0.filter (B.Adj v) = A0 := by
        ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha
        exact (hcov v hvS a (hA0_sub ha) (fun h => hvnot (Finset.mem_union_left _ (h ▸ ha)))).resolve_left (hnoA a ha)
      have hBB_le : (B0.filter (B.Adj v)).card ≤ 1 := by
        by_contra hge; push Not at hge
        exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvRest, by rw [hBA]; omega, by omega⟩)
      have hB0_sub_un : B0 ⊆ B0.filter (R.Adj v) ∪ B0.filter (B.Adj v) := by
        intro b hb
        have hne : v ≠ b := fun h => hvnot (Finset.mem_union_right _ (h ▸ hb))
        rcases hcov v hvS b (hB0_sub hb) hne with hR | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hB⟩)
      have hle := (Finset.card_le_card hB0_sub_un).trans (Finset.card_union_le _ _)
      omega
  have hdegR_Btil : ∀ v ∈ Btil, k ≤ (A0.filter (R.Adj v)).card := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv0 | hvR
    · have : A0.filter (R.Adj v) = A0 := by
        ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha; exact (hAB_R a ha v hv0).symm
      rw [this]; omega
    · have hvG := (Finset.mem_filter.mp hvR).1
      have hnoB' := (Finset.mem_filter.mp hvR).2
      have hvRest := (Finset.mem_sdiff.mp hvG).1
      have hvS := (Finset.mem_sdiff.mp hvRest).1
      have hvnot := (Finset.mem_sdiff.mp hvRest).2
      have hBB : B0.filter (B.Adj v) = B0 := by
        ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hb
        exact (hcov v hvS b (hB0_sub hb) (fun h => hvnot (Finset.mem_union_right _ (h ▸ hb)))).resolve_left (hnoB' b hb)
      have hBA_le : (A0.filter (B.Adj v)).card ≤ 1 := by
        by_contra hge; push Not at hge
        exact (Finset.mem_sdiff.mp hvG).2 (Finset.mem_filter.mpr ⟨hvRest, by omega, by rw [hBB]; omega⟩)
      have hA0_sub_un : A0 ⊆ A0.filter (R.Adj v) ∪ A0.filter (B.Adj v) := by
        intro a ha
        have hne : v ≠ a := fun h => hvnot (Finset.mem_union_left _ (h ▸ ha))
        rcases hcov v hvS a (hA0_sub ha) hne with hR | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hR⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hB⟩)
      have hle := (Finset.card_le_card hA0_sub_un).trans (Finset.card_union_le _ _)
      omega
  have hAtil_noR : ∀ x ∈ Atil, ∀ y ∈ Atil, ¬ R.Adj x y := by
    intro x hx y hy hxy
    have hx_ne_y : x ≠ y := R.ne_of_adj hxy
    have hxB : x ∉ B0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj hx (Finset.mem_union_left _ h)
    have hyB : y ∉ B0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj hy (Finset.mem_union_left _ h)
    have hx1 := hdegR_Atil x hx
    have hy1 := hdegR_Atil y hy
    obtain ⟨b1, hb1f⟩ := Finset.card_pos.mp (by omega : 0 < (B0.filter (R.Adj x)).card)
    have hb1B : b1 ∈ B0 := (Finset.mem_filter.mp hb1f).1
    have hxb1 : R.Adj x b1 := (Finset.mem_filter.mp hb1f).2
    have hyer : 0 < ((B0.filter (R.Adj y)).erase b1).card := by
      have := Finset.pred_card_le_card_erase (a := b1) (s := B0.filter (R.Adj y)); omega
    obtain ⟨b2, hb2f⟩ := Finset.card_pos.mp hyer
    have hb12 : b1 ≠ b2 := (Finset.mem_erase.mp hb2f).1.symm
    have hb2B : b2 ∈ B0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).1
    have hyb2 : R.Adj y b2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).2
    have hArem : k - 1 ≤ (A0 \ {x, y}).card := by
      have h1 : A0.card ≤ (A0 \ {x, y}).card + ({x, y} : Finset V).card := by
        have hsub : A0 ⊆ (A0 \ {x, y}) ∪ {x, y} := by
          intro a ha; by_cases h : a ∈ ({x, y} : Finset V)
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hx_ne_y
      omega
    exact hnoR (bip_edge_cycle hk3 hdisj0 hAB_R hx_ne_y hxB hyB hb1B hb2B hb12 hxy hxb1 hyb2 hArem hB0_k)
  have hBtil_noR : ∀ x ∈ Btil, ∀ y ∈ Btil, ¬ R.Adj x y := by
    intro x hx y hy hxy
    have hx_ne_y : x ≠ y := R.ne_of_adj hxy
    have hxA : x ∉ A0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj (Finset.mem_union_left _ h) hx
    have hyA : y ∉ A0 := fun h => Finset.disjoint_left.mp hAtil_Btil_disj (Finset.mem_union_left _ h) hy
    have hx1 := hdegR_Btil x hx
    have hy1 := hdegR_Btil y hy
    obtain ⟨a1, ha1f⟩ := Finset.card_pos.mp (by omega : 0 < (A0.filter (R.Adj x)).card)
    have ha1A : a1 ∈ A0 := (Finset.mem_filter.mp ha1f).1
    have hxa1 : R.Adj x a1 := (Finset.mem_filter.mp ha1f).2
    have hyer : 0 < ((A0.filter (R.Adj y)).erase a1).card := by
      have := Finset.pred_card_le_card_erase (a := a1) (s := A0.filter (R.Adj y)); omega
    obtain ⟨a2, ha2f⟩ := Finset.card_pos.mp hyer
    have ha12 : a1 ≠ a2 := (Finset.mem_erase.mp ha2f).1.symm
    have ha2A : a2 ∈ A0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).1
    have hya2 : R.Adj y a2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).2
    have hnot_both_B0 : ¬ (x ∈ B0 ∧ y ∈ B0) := fun ⟨h1, h2⟩ =>
      hdisjRB x (hB0_sub h1) y (hB0_sub h2) ⟨hxy, hB0_B x h1 y h2 hx_ne_y⟩
    have hBrem : k - 1 ≤ (B0 \ {x, y}).card := by
      by_cases hx0 : x ∈ B0
      · have hy0 : y ∉ B0 := fun h => hnot_both_B0 ⟨hx0, h⟩
        have heq : B0 \ {x, y} = B0.erase x := by
          ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
          constructor
          · rintro ⟨hb, h⟩; exact ⟨fun h' => h (Or.inl h'), hb⟩
          · rintro ⟨hne, hb⟩; exact ⟨hb, fun h => h.elim hne (fun h' => hy0 (h' ▸ hb))⟩
        rw [heq, Finset.card_erase_of_mem hx0]; omega
      · by_cases hy0 : y ∈ B0
        · have heq : B0 \ {x, y} = B0.erase y := by
            ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨hb, h⟩; exact ⟨fun h' => h (Or.inr h'), hb⟩
            · rintro ⟨hne, hb⟩; exact ⟨hb, fun h => h.elim (fun h' => hx0 (h' ▸ hb)) hne⟩
          rw [heq, Finset.card_erase_of_mem hy0]; omega
        · have heq : B0 \ {x, y} = B0 := by
            ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
            intro hb h; rcases h with rfl | rfl; exact hx0 hb; exact hy0 hb
          rw [heq]; omega
    exact hnoR (bip_edge_cycle hk3 hdisj0.symm (fun b hb a ha => (hAB_R a ha b hb).symm)
      hx_ne_y hxA hyA ha1A ha2A ha12 hxy hxa1 hya2 hBrem (by omega))
  by_cases hBad0 : Bad.card = 0
  · have hBe : Bad = ∅ := Finset.card_eq_zero.mp hBad0
    have hun' : Atil ∪ Btil = S := by rw [hAtil_Btil_un, hBe, Finset.sdiff_empty]
    obtain ⟨c, hc, C1, C2, _, _, hd, hun, h1, h2, hB1, hB2, hR⟩ :=
      lemma_2_1 hk3 hAtil_Btil_disj hun' hcov hdisjRB hnoR hnoB hAtil_noR hBtil_noR hS
    exact ⟨c, hc, C1, C2, hd, hun, h1, h2, hB1, hB2, hR⟩
  · have hBad1 : Bad.card = 1 := by omega
    obtain ⟨v0, hv0eq⟩ := Finset.card_eq_one.mp hBad1
    have hv0Bad : v0 ∈ Bad := hv0eq ▸ Finset.mem_singleton_self v0
    have hv0Rest := (Finset.mem_filter.mp hv0Bad).1
    have hv0S : v0 ∈ S := (Finset.mem_sdiff.mp hv0Rest).1
    have hv0_deg := (Finset.mem_filter.mp hv0Bad).2
    have hun' : Atil ∪ Btil = S.erase v0 := by
      rw [hAtil_Btil_un, hv0eq, Finset.sdiff_singleton_eq_erase]
    have hAtil_sub : Atil ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun' ▸ Finset.mem_union_left _ hx)
    have hBtil_sub : Btil ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun' ▸ Finset.mem_union_right _ hx)
    have hAtil_B : ∀ u ∈ Atil, ∀ v ∈ Atil, u ≠ v → B.Adj u v := fun u hu v hv hne =>
      (hcov u (hAtil_sub hu) v (hAtil_sub hv) hne).resolve_left (hAtil_noR u hu v hv)
    have hBtil_B : ∀ u ∈ Btil, ∀ v ∈ Btil, u ≠ v → B.Adj u v := fun u hu v hv hne =>
      (hcov u (hBtil_sub hu) v (hBtil_sub hv) hne).resolve_left (hBtil_noR u hu v hv)
    have hv0_notA : v0 ∉ Atil := fun h => (Finset.mem_erase.mp (hun' ▸ Finset.mem_union_left _ h)).1 rfl
    have hv0_notB : v0 ∉ Btil := fun h => (Finset.mem_erase.mp (hun' ▸ Finset.mem_union_right _ h)).1 rfl
    have hv0_degA : 2 ≤ (Atil.filter (B.Adj v0)).card :=
      hv0_deg.1.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    have hv0_degB : 2 ≤ (Btil.filter (B.Adj v0)).card :=
      hv0_deg.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    have hsum_ab : 2 * k + 1 ≤ Atil.card + Btil.card + 1 := by
      have := Finset.card_union_of_disjoint hAtil_Btil_disj
      rw [hun', Finset.card_erase_of_mem hv0S] at this; omega
    refine ⟨v0, hv0S, Atil, Btil, hAtil_Btil_disj, hun',
      clique_card_le (by omega) hnoB hAtil_B, clique_card_le (by omega) hnoB hBtil_B,
      hAtil_B, hBtil_B, fun a ha b hb => ?_⟩
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hAtil_Btil_disj ha (h ▸ hb)
    exact (hcov a (hAtil_sub ha) b (hBtil_sub hb) hab_ne).resolve_right (fun hB =>
      hnoB (two_clique_join_bridge_edge (by omega) hAtil_Btil_disj hAtil_B hBtil_B
        hv0_notA hv0_notB ha hb hB hv0_degA hv0_degB hsum_ab))

/-- Full `K_{3k+1}` Bipartite-Structure Theorem (`k3k1_clean_bip`). -/
private lemma k3k1_clean_bip
    (hH1 : ∀ k : ℕ, k = 4 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ))
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk4 : k = 4)
    {S : Finset V} (hS : 3 * k + 1 ≤ S.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B)) :
    ∃ c ∈ S, ∃ C1 C2 : Finset V, Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
      C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
      (((∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → B.Adj u v) ∧
        (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → B.Adj u v) ∧
        (∀ u ∈ C1, ∀ v ∈ C2, R.Adj u v)) ∨
       ((∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → R.Adj u v) ∧
        (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → R.Adj u v) ∧
        (∀ u ∈ C1, ∀ v ∈ C2, B.Adj u v))) := by
  obtain ⟨φ, hφ_inj, hφ_S⟩ := finset_choose_seq S hS
  let GR : SimpleGraph (Fin (3 * k + 1)) := R.comap φ
  have hGR_no1 : ¬ (cycleGraph (2 * k + 1) ⊑ GR) := fun ⟨emb⟩ =>
    hnoR ⟨⟨⟨φ ∘ emb.toHom, fun h => emb.toHom.map_rel h⟩, hφ_inj.comp emb.injective'⟩⟩
  have hGRc_no1 : ¬ (cycleGraph (2 * k + 1) ⊑ GRᶜ) := fun ⟨emb⟩ => by
    apply hnoB
    refine ⟨⟨⟨φ ∘ emb.toHom, ?_⟩, hφ_inj.comp emb.injective'⟩⟩
    intro a b hab
    have ⟨hne, hno⟩ := emb.toHom.map_rel hab
    exact (hcov _ (hφ_S _) _ (hφ_S _) (fun h => hne (hφ_inj h))).resolve_left hno
  have hex_C2k2 : (cycleGraph (2 * k + 2) ⊑ GR) ∨ (cycleGraph (2 * k + 2) ⊑ GRᶜ) := by
    by_contra hno
    have hno1 : ¬ (cycleGraph (2 * k + 2) ⊑ GR) := fun h => hno (Or.inl h)
    have hno2 : ¬ (cycleGraph (2 * k + 2) ⊑ GRᶜ) := fun h => hno (Or.inr h)
    obtain ⟨L, hL, hCL⟩ := hH1 k hk4 GR
    have ⟨h1, h2⟩ := four_line_jewel (by omega) GR hGR_no1 hno1 hGRc_no1 hno2 L hL
    exact hCL.elim h1 h2
  have hfrom_C2k2 : ∀ (P Q : SimpleGraph V),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → P.Adj u v ∨ Q.Adj u v) →
      (∀ u ∈ S, ∀ v ∈ S, ¬ (P.Adj u v ∧ Q.Adj u v)) →
      ¬ (cycleGraph (2 * k + 1) ⊑ P) → ¬ (cycleGraph (2 * k + 1) ⊑ Q) →
      (∃ f : Fin (2 * (k + 1)) → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
        ∀ i : Fin (2 * (k + 1)), P.Adj (f i) (f (i + 1))) →
      ∃ c ∈ S, ∃ C1 C2 : Finset V, Disjoint C1 C2 ∧ C1 ∪ C2 = S.erase c ∧
        C1.card ≤ 2 * k ∧ C2.card ≤ 2 * k ∧
        (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → Q.Adj u v) ∧
        (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → Q.Adj u v) ∧
        (∀ u ∈ C1, ∀ v ∈ C2, P.Adj u v) := by
    intro P Q hcov' hdisj' hnoP hnoQ ⟨f, hfinj, hfS, hfadj⟩
    have : NeZero (2 * (k + 1)) := ⟨by omega⟩
    let GP : SimpleGraph (Fin (2 * (k + 1))) := P.comap f
    have hGP_cyc : ∀ i : Fin (2 * (k + 1)), GP.Adj i (i + 1) := hfadj
    have hGP_no : ¬ (cycleGraph (2 * (k + 1) - 1) ⊑ GP) := fun ⟨emb⟩ =>
      hnoP ⟨⟨⟨f ∘ emb.toHom, fun h => emb.toHom.map_rel h⟩, hfinj.comp emb.injective'⟩⟩
    have hGPc_no : ¬ (cycleGraph (2 * (k + 1) - 1) ⊑ GPᶜ) := fun ⟨emb⟩ => by
      apply hnoQ
      refine ⟨⟨⟨f ∘ emb.toHom, ?_⟩, hfinj.comp emb.injective'⟩⟩
      intro a b hab
      have ⟨hne, hno⟩ := emb.toHom.map_rel hab
      exact (hcov' _ (hfS _) _ (hfS _) (fun h => hne (hfinj h))).resolve_left hno
    have hbip := ns_lemma14 (by omega : 4 ≤ k + 1) GP hGP_cyc hGP_no hGPc_no
    let E0 : Finset V := (Finset.univ.filter (fun i : Fin (2 * (k + 1)) => i.val % 2 = 0)).image f
    let O0 : Finset V := (Finset.univ.filter (fun i : Fin (2 * (k + 1)) => i.val % 2 = 1)).image f
    let T0 : Finset V := E0 ∪ O0
    have hdisjEO : Disjoint E0 O0 := by
      refine Finset.disjoint_left.mpr (fun v hvE hvO => ?_)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvE
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hvO
      have := hfinj heq; subst this
      have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2; omega
    have hT0_sub : T0 ⊆ S := by
      refine Finset.union_subset ?_ ?_ <;> (intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hfS i)
    have hE0_card : E0.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hfinj]
      have heq : (Finset.univ.filter (fun i : Fin (2 * (k + 1)) => i.val % 2 = 0)) =
          Finset.univ.image (fun j : Fin (k + 1) => (⟨2 * j.val, by omega⟩ : Fin (2 * (k + 1)))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; refine ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, rfl⟩; dsimp; omega
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      simp
    have hO0_card : O0.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hfinj]
      have heq : (Finset.univ.filter (fun i : Fin (2 * (k + 1)) => i.val % 2 = 1)) =
          Finset.univ.image (fun j : Fin (k + 1) => (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (k + 1)))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; refine ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, rfl⟩; dsimp; omega
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      simp
    have hT0_card : T0.card = 2 * k + 2 := by rw [Finset.card_union_of_disjoint hdisjEO, hE0_card, hO0_card]; omega
    have hE0_noP : ∀ u ∈ E0, ∀ v ∈ E0, ¬ P.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h => P.ne_of_adj hadj (congrArg f h)
      exact hbip i j hij (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hadj
    have hO0_noP : ∀ u ∈ O0, ∀ v ∈ O0, ¬ P.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h => P.ne_of_adj hadj (congrArg f h)
      exact hbip i j hij (by rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hadj
    obtain ⟨c0, hc0, C10, C20, hC10_E, hC20_O, hd0, hun0, _, _, hC10_Q, hC20_Q, hC10_C20_P⟩ :=
      lemma_2_1 (by omega) hdisjEO rfl
        (fun u hu v hv => hcov' u (hT0_sub hu) v (hT0_sub hv))
        (fun u hu v hv => hdisj' u (hT0_sub hu) v (hT0_sub hv))
        hnoP hnoQ hE0_noP hO0_noP (by rw [hT0_card])
    have hC10_le : C10.card ≤ k + 1 := (Finset.card_le_card hC10_E).trans (le_of_eq hE0_card)
    have hC20_le : C20.card ≤ k + 1 := (Finset.card_le_card hC20_O).trans (le_of_eq hO0_card)
    have hsum0 : C10.card + C20.card = 2 * k + 1 := by
      have := Finset.card_union_of_disjoint hd0; rw [hun0, Finset.card_erase_of_mem hc0, hT0_card] at this; omega
    have hC10_sub : C10 ⊆ S := fun x hx => hT0_sub (Finset.mem_of_mem_erase (hun0 ▸ Finset.mem_union_left _ hx))
    have hC20_sub : C20 ⊆ S := fun x hx => hT0_sub (Finset.mem_of_mem_erase (hun0 ▸ Finset.mem_union_right _ hx))
    by_cases hbig : k + 1 ≤ C10.card ∧ k ≤ C20.card
    · exact lemma_2_2 (by omega) hC10_sub hC20_sub hd0 hbig.1 hbig.2 hcov' hdisj' hnoP hnoQ hC10_Q hC20_Q hC10_C20_P (by omega)
    · have hbig2 : k + 1 ≤ C20.card ∧ k ≤ C10.card := by omega
      exact lemma_2_2 (by omega) hC20_sub hC10_sub hd0.symm hbig2.1 hbig2.2 hcov' hdisj' hnoP hnoQ
        hC20_Q hC10_Q (fun b hb a ha => (hC10_C20_P a ha b hb).symm) (by omega)
  have : NeZero (2 * (k + 1)) := ⟨by omega⟩
  have h2eq : 2 * k + 2 = 2 * (k + 1) := by omega
  rcases hex_C2k2 with hR2 | hB2
  · rw [h2eq] at hR2
    obtain ⟨f, hfinj, hfadj⟩ := fin_seq_of_cycle (by omega) hR2
    obtain ⟨c, hc, C1, C2, hd, hun, h1, h2, hQ1, hQ2, hP⟩ :=
      hfrom_C2k2 R B hcov hdisjRB hnoR hnoB ⟨φ ∘ f, hφ_inj.comp hfinj, fun i => hφ_S (f i), hfadj⟩
    exact ⟨c, hc, C1, C2, hd, hun, h1, h2, Or.inl ⟨hQ1, hQ2, hP⟩⟩
  · rw [h2eq] at hB2
    obtain ⟨f, hfinj, hfadj⟩ := fin_seq_of_cycle (by omega) hB2
    have hBadj : ∀ i : Fin (2 * (k + 1)), B.Adj (φ (f i)) (φ (f (i + 1))) := fun i => by
      have ⟨hne, hno⟩ := hfadj i
      exact (hcov _ (hφ_S _) _ (hφ_S _) (fun h => hne (hφ_inj h))).resolve_left hno
    obtain ⟨c, hc, C1, C2, hd, hun, h1, h2, hQ1, hQ2, hP⟩ :=
      hfrom_C2k2 B R (fun u hu v hv hne => (hcov u hu v hv hne).symm)
        (fun u hu v hv h => hdisjRB u hu v hv h.symm) hnoB hnoR
        ⟨φ ∘ f, hφ_inj.comp hfinj, fun i => hφ_S (f i), hBadj⟩
    exact ⟨c, hc, C1, C2, hd, hun, h1, h2, Or.inr ⟨hQ1, hQ2, hP⟩⟩

/-- Corollary: `R(C_{2k+1}, C_{2k+1}) ≤ 4*k + 1` for all `k ≥ 5`! -/
private lemma ramsey_odd_cycle
    (hH1 : ∀ k : ℕ, k = 4 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ))
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk4 : k = 4)
    {S : Finset V} (hS : 4 * k + 1 ≤ S.card)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B)) : False := by
  obtain ⟨c, hcS, C1, C2, hd, hun, h1, h2, hcol⟩ :=
    k3k1_clean_bip hH1 hk4 (by omega) hcov hdisjRB hnoR hnoB
  have hsum : C1.card + C2.card ≥ 4 * k := by
    have := Finset.card_union_of_disjoint hd; rw [hun, Finset.card_erase_of_mem hcS] at this; omega
  have hC1_eq : C1.card = 2 * k := by omega
  have hC2_eq : C2.card = 2 * k := by omega
  have hC1_sub : C1 ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun ▸ Finset.mem_union_left _ hx)
  have hC2_sub : C2 ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun ▸ Finset.mem_union_right _ hx)
  have hc1 : c ∉ C1 := fun h => (Finset.mem_erase.mp (hun ▸ Finset.mem_union_left _ h)).1 rfl
  have hc2 : c ∉ C2 := fun h => (Finset.mem_erase.mp (hun ▸ Finset.mem_union_right _ h)).1 rfl
  have hkill : ∀ (P Q : SimpleGraph V),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → P.Adj u v ∨ Q.Adj u v) →
      ¬ (cycleGraph (2 * k + 1) ⊑ P) → ¬ (cycleGraph (2 * k + 1) ⊑ Q) →
      (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → Q.Adj u v) →
      (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → Q.Adj u v) →
      (∀ u ∈ C1, ∀ v ∈ C2, P.Adj u v) → False := by
    intro P Q hcov' hnoP hnoQ hQ1 hQ2 hP
    have hno_2Q : ∀ (C : Finset V), C ⊆ S → c ∉ C → C.card = 2 * k →
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v → Q.Adj u v) → (C.filter (Q.Adj c)).card ≤ 1 := by
      intro C hCS hcC hCc hCQ
      by_contra hgt; push Not at hgt
      obtain ⟨u1, hu1f, u2, hu2f, hu12⟩ := exists_two_mem (by omega : 2 ≤ (C.filter (Q.Adj c)).card)
      have hu1C := (Finset.mem_filter.mp hu1f).1; have hcu1 := (Finset.mem_filter.mp hu1f).2
      have hu2C := (Finset.mem_filter.mp hu2f).1; have hcu2 := (Finset.mem_filter.mp hu2f).2
      obtain ⟨lc, hlen, hnd, hmem, hch, hne, hh, hl⟩ :=
        clique_path_list hCQ hu1C hu2C hu12 (by omega : 2 ≤ 2 * k) (by omega)
      apply hnoQ
      refine cycle_of_list (by omega) (c :: lc) (by simp [hlen])
        (List.nodup_cons.mpr ⟨fun h => hcC (hmem c h), hnd⟩)
        (isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne (List.isChain_singleton c) hch (by simp [hh]; exact hcu1))
        (by rw [List.getLast_cons hne, hl]; simp [hcu2.symm])
    have hq1 := hno_2Q C1 hC1_sub hc1 hC1_eq hQ1
    have hq2 := hno_2Q C2 hC2_sub hc2 hC2_eq hQ2
    have hex1 : ∃ a0 ∈ C1, P.Adj c a0 := by
      have hpos : 0 < (C1 \ C1.filter (Q.Adj c)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hpos
      have ha0C := (Finset.mem_sdiff.mp ha0).1
      have hnoQ0 : ¬ Q.Adj c a0 := fun h => (Finset.mem_sdiff.mp ha0).2 (Finset.mem_filter.mpr ⟨ha0C, h⟩)
      exact ⟨a0, ha0C, (hcov' c hcS a0 (hC1_sub ha0C) (fun h => hc1 (h ▸ ha0C))).resolve_right hnoQ0⟩
    have hex2 : ∃ b0 ∈ C2, P.Adj c b0 := by
      have hpos : 0 < (C2 \ C2.filter (Q.Adj c)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hpos
      have hb0C := (Finset.mem_sdiff.mp hb0).1
      have hnoQ0 : ¬ Q.Adj c b0 := fun h => (Finset.mem_sdiff.mp hb0).2 (Finset.mem_filter.mpr ⟨hb0C, h⟩)
      exact ⟨b0, hb0C, (hcov' c hcS b0 (hC2_sub hb0C) (fun h => hc2 (h ▸ hb0C))).resolve_right hnoQ0⟩
    obtain ⟨a0, ha0, hca0⟩ := hex1
    obtain ⟨b0, hb0, hcb0⟩ := hex2
    exact hnoP (bip_triangle_cycle (by omega) hd hP hc1 hc2 ha0 hb0 hca0 hcb0 (by omega) (by omega))
  rcases hcol with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hkill R B hcov hnoR hnoB h1 h2 h3
  · exact hkill B R (fun u hu v hv hne => (hcov u hu v hv hne).symm) hnoB hnoR h1 h2 h3

/- ### Part 3: Lemmas 1.1–1.4 and Universal Lemmas A & B -/

/-- Monotonicity of the `H2` hop-spanning condition in `nu` (`2 ≤ nu ≤ nu_max`). -/
lemma hop_mono {nu_max nu w d : ℕ}
    (h3 : 3 ≤ nu_max) (h2d : w + 2 ≤ 2 * d)
    (hhop : w + 2 + (nu_max - 1) * nu_max < (nu_max - 1) * (d + 2) + nu_max)
    (hnu2 : 2 ≤ nu) (hnule : nu ≤ nu_max) :
    (nu = 2 ∧ w + 1 ≤ 2 * d) ∨
    (3 ≤ nu ∧ w + 2 ≤ 2 * d ∧ w + 2 + (nu - 1) * nu < (nu - 1) * (d + 2) + nu) := by
  by_cases h2 : nu = 2
  · left; exact ⟨h2, by omega⟩
  · right
    refine ⟨by omega, h2d, ?_⟩
    by_cases hmax : nu_max = 3
    · have : nu = 3 := by omega
      subst this; subst hmax; exact hhop
    · -- Concave quadratic on `[3, nu_max]` in `ℤ`!
      have h2dZ : (w : ℤ) + 2 ≤ 2 * (d : ℤ) := by exact_mod_cast h2d
      have hhopZ : (w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ) <
          ((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) := by
        have := Int.ofNat_lt.mpr hhop
        push_cast [Nat.cast_sub (by omega : 1 ≤ nu_max)] at this; linarith
      have hnu3Z : (3 : ℤ) ≤ (nu : ℤ) := by exact_mod_cast (by omega : 3 ≤ nu)
      have hleZ : (nu : ℤ) ≤ (nu_max : ℤ) := by exact_mod_cast hnule
      have hgt3Z : (0 : ℤ) < (nu_max : ℤ) - 3 := by
        have : 3 < nu_max := by omega
        have := Int.ofNat_lt.mpr this; linarith
      have hQ3 : (0 : ℤ) < (3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3) := by linarith
      have hQm : (0 : ℤ) < ((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
          ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ)) := by linarith
      have hident : ((nu_max : ℤ) - 3) * (((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
            ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ))) =
          ((nu_max : ℤ) - (nu : ℤ)) * ((3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3)) +
          ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
            ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) +
          ((nu_max : ℤ) - 3) * ((nu : ℤ) - 3) * ((nu_max : ℤ) - (nu : ℤ)) := by ring
      have hpos : (0 : ℤ) < ((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
          ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ)) := by
        have hp1 : 0 ≤ ((nu_max : ℤ) - (nu : ℤ)) * ((3 - 1) * ((d : ℤ) + 2) + 3 - ((w : ℤ) + 2 + (3 - 1) * 3)) :=
          mul_nonneg (by linarith) (le_of_lt hQ3)
        have hp2 : 0 ≤ ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
            ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) :=
          mul_nonneg (by linarith) (le_of_lt hQm)
        have hp3 : 0 ≤ ((nu_max : ℤ) - 3) * ((nu : ℤ) - 3) * ((nu_max : ℤ) - (nu : ℤ)) :=
          mul_nonneg (mul_nonneg (le_of_lt hgt3Z) (by linarith)) (by linarith)
        have hpos_mul : 0 < ((nu_max : ℤ) - 3) * (((nu : ℤ) - 1) * ((d : ℤ) + 2) + (nu : ℤ) -
            ((w : ℤ) + 2 + ((nu : ℤ) - 1) * (nu : ℤ))) := by
          by_cases h3eq : (nu : ℤ) = 3
          · rw [h3eq]; nlinarith
          · have hgt : 0 < (nu : ℤ) - 3 := by omega
            have : 0 < ((nu : ℤ) - 3) * (((nu_max : ℤ) - 1) * ((d : ℤ) + 2) + (nu_max : ℤ) -
                ((w : ℤ) + 2 + ((nu_max : ℤ) - 1) * (nu_max : ℤ))) := mul_pos hgt hQm
            linarith
        nlinarith
      have hltZ : ((w + 2 + (nu - 1) * nu : ℕ) : ℤ) < (((nu - 1) * (d + 2) + nu : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ nu)]; linarith
      exact Int.ofNat_lt.mp hltZ

/-- Convenience wrapper for `H2` (`hop_spanning_ok`): returns a `Nodup` `G`-chain `l : List (Fin N)`
of length `2 * X.card - 1` inside `X ∪ W` from `x1` to `x2`! -/
lemma hop_path
    (hH2 : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)), Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ, (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    {N : ℕ} {G : SimpleGraph (Fin N)} {X W : Finset (Fin N)} (hdisj : Disjoint X W)
    {d : ℕ} (hdeg : ∀ x ∈ X, d ≤ (W.filter (G.Adj x)).card)
    (hhop : (X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
      (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
        W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card))
    {x1 x2 : Fin N} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X) (hx12 : x1 ≠ x2) :
    ∃ l : List (Fin N), l.length = 2 * X.card - 1 ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ X ∪ W) ∧ l.IsChain G.Adj ∧
      ∃ hne : l ≠ [], l.head hne = x1 ∧ l.getLast hne = x2 := by
  let F : SimpleGraph (Fin N) :=
    { Adj := fun u v => ((u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩), h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ => G.loopless.irrefl _ h⟩ }
  have hFdeg : ∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card := by
    intro x hx
    have heq : W.filter (F.Adj x) = W.filter (G.Adj x) := by
      ext w; simp only [Finset.mem_filter, F]
      exact ⟨fun ⟨hw, _, hg⟩ => ⟨hw, hg⟩, fun ⟨hw, hg⟩ => ⟨hw, Or.inl ⟨hx, hw⟩, hg⟩⟩
    rw [heq]; exact hdeg x hx
  obtain ⟨p, hp_path, hp_len⟩ := hH2 N F X W hdisj (fun _ _ h => h.1) d hFdeg hhop x1 hx1 x2 hx2 hx12
  have hX2 : 2 ≤ X.card := by rcases hhop with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega
  have hlen : p.support.length = 2 * X.card - 1 := by rw [Walk.length_support, hp_len]; omega
  have hne : p.support ≠ [] := Walk.support_ne_nil p
  have hsub : ∀ v ∈ p.support, v ∈ X ∪ W := by
    intro v hv
    by_cases hv1 : v = x1
    · exact hv1 ▸ Finset.mem_union_left _ hx1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hch := p.isChain_adj_support
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : p.support[0] = x1 := by rw [← List.head_eq_getElem hne]; exact Walk.head_support p
        exact False.elim (hv1 h0)
      · have hadj := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
        have h1 : (F.Adj (p.support[i - 1]'(by omega)) (p.support[i]'hi)) := by
          simpa [show i - 1 + 1 = i by omega] using hadj
        rcases h1.1 with ⟨_, hw⟩ | ⟨_, hx⟩
        · exact Finset.mem_union_right _ hw
        · exact Finset.mem_union_left _ hx
  have hchG : p.support.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    exact (List.isChain_iff_getElem.mp p.isChain_adj_support i hi).2
  exact ⟨p.support, hlen, hp_path.support_nodup, hsub, hchG, hne, Walk.head_support p, Walk.getLast_support p⟩

/-- Lemma 1.1 (2-Clique Refinement of `1`-Cleanly Bipartite-Structured Sets):
for `S` of size `3*k + 2 ≤ s ≤ 4*k` (`k ≥ 5`), 2-coloured in `C_{2k+1}`-free `(R, B)`,
up to swapping `R, B`, `S` partitions into two `R`-cliques `A_f ⊔ B_f` with `|A_f| ≤ |B_f| ≤ 2*k`
and `b0 ∈ S` such that `(A_f.erase b0) × (B_f.erase b0)` is 100% `B`, with
`(|B_f| = 2*k → b0 ∈ B_f)` and `(|A_f| = |B_f| → |B_f| < 2*k → b0 ∈ A_f)`. -/
lemma lemma_1_1
    (hH1 : ∀ k : ℕ, k = 4 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ))
    {V : Type*} [DecidableEq V] {R B : SimpleGraph V} {k : ℕ} (hk4 : k = 4)
    {S : Finset V} (hSlo : 3 * k + 2 ≤ S.card) (hShi : S.card ≤ 4 * k)
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v)
    (hdisjRB : ∀ u ∈ S, ∀ v ∈ S, ¬ (R.Adj u v ∧ B.Adj u v))
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R)) (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B)) :
    (∃ A_f B_f : Finset V, ∃ b0 ∈ S,
      Disjoint A_f B_f ∧ A_f ∪ B_f = S ∧ A_f.card ≤ B_f.card ∧ B_f.card ≤ 2 * k ∧
      (B_f.card = 2 * k → b0 ∈ B_f) ∧
      (A_f.card = B_f.card → B_f.card < 2 * k → b0 ∈ A_f) ∧
      (∀ u ∈ A_f, ∀ v ∈ A_f, u ≠ v → R.Adj u v) ∧
      (∀ u ∈ B_f, ∀ v ∈ B_f, u ≠ v → R.Adj u v) ∧
      (∀ u ∈ A_f.erase b0, ∀ v ∈ B_f.erase b0, B.Adj u v)) ∨
    (∃ A_f B_f : Finset V, ∃ b0 ∈ S,
      Disjoint A_f B_f ∧ A_f ∪ B_f = S ∧ A_f.card ≤ B_f.card ∧ B_f.card ≤ 2 * k ∧
      (B_f.card = 2 * k → b0 ∈ B_f) ∧
      (A_f.card = B_f.card → B_f.card < 2 * k → b0 ∈ A_f) ∧
      (∀ u ∈ A_f, ∀ v ∈ A_f, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ B_f, ∀ v ∈ B_f, u ≠ v → B.Adj u v) ∧
      (∀ u ∈ A_f.erase b0, ∀ v ∈ B_f.erase b0, R.Adj u v)) := by
  -- Helper for one colour orientation: `C1, C2` are `Q`-cliques, `C1 × C2` is `P`
  have hone : ∀ (P Q : SimpleGraph V),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → P.Adj u v ∨ Q.Adj u v) →
      ¬ (cycleGraph (2 * k + 1) ⊑ P) → ¬ (cycleGraph (2 * k + 1) ⊑ Q) →
      ∀ c ∈ S, ∀ C1 C2 : Finset V, Disjoint C1 C2 → C1 ∪ C2 = S.erase c →
        C1.card ≤ 2 * k → C2.card ≤ 2 * k →
        (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → Q.Adj u v) →
        (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → Q.Adj u v) →
        (∀ u ∈ C1, ∀ v ∈ C2, P.Adj u v) →
        ∃ A_f B_f : Finset V, ∃ b0 ∈ S,
          Disjoint A_f B_f ∧ A_f ∪ B_f = S ∧ A_f.card ≤ B_f.card ∧ B_f.card ≤ 2 * k ∧
          (B_f.card = 2 * k → b0 ∈ B_f) ∧
          (A_f.card = B_f.card → B_f.card < 2 * k → b0 ∈ A_f) ∧
          (∀ u ∈ A_f, ∀ v ∈ A_f, u ≠ v → Q.Adj u v) ∧
          (∀ u ∈ B_f, ∀ v ∈ B_f, u ≠ v → Q.Adj u v) ∧
          (∀ u ∈ A_f.erase b0, ∀ v ∈ B_f.erase b0, P.Adj u v) := by
    intro P Q hcov' hnoP hnoQ c hcS C1 C2 hd hun h1le h2le hQ1 hQ2 hP
    have hsum : C1.card + C2.card = S.card - 1 := by
      have := Finset.card_union_of_disjoint hd; rw [hun, Finset.card_erase_of_mem hcS] at this; omega
    have hC1_ge : k + 1 ≤ C1.card := by omega
    have hC2_ge : k + 1 ≤ C2.card := by omega
    have hc1 : c ∉ C1 := fun h => (Finset.mem_erase.mp (hun ▸ Finset.mem_union_left _ h)).1 rfl
    have hc2 : c ∉ C2 := fun h => (Finset.mem_erase.mp (hun ▸ Finset.mem_union_right _ h)).1 rfl
    have hC1_sub : C1 ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun ▸ Finset.mem_union_left _ hx)
    have hC2_sub : C2 ⊆ S := fun x hx => Finset.mem_of_mem_erase (hun ▸ Finset.mem_union_right _ hx)
    -- `c` cannot have `P`-neighbours in BOTH `C1` and `C2`!
    have hside : (∀ u ∈ C1, Q.Adj c u) ∨ (∀ v ∈ C2, Q.Adj c v) := by
      by_cases h1 : ∃ u ∈ C1, P.Adj c u
      · obtain ⟨a0, ha0, hca0⟩ := h1
        right; intro v hv
        refine (hcov' c hcS v (hC2_sub hv) (fun h => hc2 (h ▸ hv))).resolve_left (fun hcv => ?_)
        exact hnoP (bip_triangle_cycle (by omega) hd hP hc1 hc2 ha0 hv hca0 hcv (by omega) (by omega))
      · push Not at h1
        left; intro u hu
        exact (hcov' c hcS u (hC1_sub hu) (fun h => hc1 (h ▸ hu))).resolve_left (h1 u hu)
    -- Merge `c` into the `Q`-clique side, then normalize `(A_f, B_f, b0)`!
    have hraw : ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = S ∧
        (∀ u ∈ X, ∀ v ∈ X, u ≠ v → Q.Adj u v) ∧
        (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → Q.Adj u v) ∧
        (∀ u ∈ X.erase c, ∀ v ∈ Y.erase c, P.Adj u v) := by
      rcases hside with h1 | h2
      · refine ⟨insert c C1, C2, Finset.disjoint_insert_left.mpr ⟨hc2, hd⟩, ?_, ?_, hQ2, ?_⟩
        · rw [Finset.insert_union, hun, Finset.insert_erase hcS]
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact False.elim (huv rfl)
          · exact h1 v hv'
          · exact (h1 u hu').symm
          · exact hQ1 u hu' v hv' huv
        · intro u hu v hv
          have hu' : u ∈ C1 := by rwa [Finset.erase_insert hc1] at hu
          exact hP u hu' v (Finset.mem_of_mem_erase hv)
      · refine ⟨C1, insert c C2, Finset.disjoint_insert_right.mpr ⟨hc1, hd⟩, ?_, hQ1, ?_, ?_⟩
        · rw [Finset.union_insert, hun, Finset.insert_erase hcS]
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact False.elim (huv rfl)
          · exact h2 v hv'
          · exact (h2 u hu').symm
          · exact hQ2 u hu' v hv' huv
        · intro u hu v hv
          have hv' : v ∈ C2 := by rwa [Finset.erase_insert hc2] at hv
          exact hP u (Finset.mem_of_mem_erase hu) v hv'
    obtain ⟨X, Y, hdXY, hunXY, hQX, hQY, hPXY⟩ := hraw
    -- Order `(A_f, B_f)` so `A_f.card ≤ B_f.card` (and if equal and `< 2*k`, put `c ∈ A_f`)!
    have hnorm : ∃ A_f B_f : Finset V, Disjoint A_f B_f ∧ A_f ∪ B_f = S ∧
        A_f.card ≤ B_f.card ∧ B_f.card ≤ 2 * k ∧
        (A_f.card = B_f.card → c ∈ A_f) ∧
        (∀ u ∈ A_f, ∀ v ∈ A_f, u ≠ v → Q.Adj u v) ∧
        (∀ u ∈ B_f, ∀ v ∈ B_f, u ≠ v → Q.Adj u v) ∧
        (∀ u ∈ A_f.erase c, ∀ v ∈ B_f.erase c, P.Adj u v) := by
      have hXle := clique_card_le (by omega) hnoQ hQX
      have hYle := clique_card_le (by omega) hnoQ hQY
      by_cases hlt : X.card < Y.card
      · exact ⟨X, Y, hdXY, hunXY, by omega, hYle, fun h => by omega, hQX, hQY, hPXY⟩
      · by_cases hgt : Y.card < X.card
        · exact ⟨Y, X, hdXY.symm, Finset.union_comm X Y ▸ hunXY, by omega, hXle, fun h => by omega,
            hQY, hQX, fun u hu v hv => (hPXY v hv u hu).symm⟩
        · have heq : X.card = Y.card := by omega
          by_cases hcX : c ∈ X
          · exact ⟨X, Y, hdXY, hunXY, by omega, hYle, fun _ => hcX, hQX, hQY, hPXY⟩
          · have hcY : c ∈ Y := by
              have := hunXY ▸ hcS; rcases Finset.mem_union.mp this with h | h; exact False.elim (hcX h); exact h
            exact ⟨Y, X, hdXY.symm, Finset.union_comm X Y ▸ hunXY, by omega, hXle, fun _ => hcY,
              hQY, hQX, fun u hu v hv => (hPXY v hv u hu).symm⟩
    obtain ⟨A_f, B_f, hdAB, hunAB, hABle, hBle, hce, hQA, hQB, hPAB⟩ := hnorm
    -- If `B_f.card = 2*k` and `c ∉ B_f`, swap `b0` to the unique `Q`-neighbour of `c` in `B_f` (or any vertex of `B_f`)!
    by_cases hswap : B_f.card = 2 * k ∧ c ∉ B_f
    · have hB_sub : B_f ⊆ S := hunAB ▸ Finset.subset_union_right
      have hA_sub : A_f ⊆ S := hunAB ▸ Finset.subset_union_left
      have hq_le1 : (B_f.filter (Q.Adj c)).card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨u1, hu1f, u2, hu2f, hu12⟩ := exists_two_mem (by omega : 2 ≤ (B_f.filter (Q.Adj c)).card)
        have hu1B := (Finset.mem_filter.mp hu1f).1; have hcu1 := (Finset.mem_filter.mp hu1f).2
        have hu2B := (Finset.mem_filter.mp hu2f).1; have hcu2 := (Finset.mem_filter.mp hu2f).2
        obtain ⟨lb, hlen, hnd, hmem, hch, hne, hh, hl⟩ :=
          clique_path_list hQB hu1B hu2B hu12 (by omega : 2 ≤ 2 * k) (by omega)
        exact hnoQ (cycle_of_list (by omega) (c :: lb) (by simp [hlen])
          (List.nodup_cons.mpr ⟨fun h => hswap.2 (hmem c h), hnd⟩)
          (isChain_append_of_ne_nil (List.cons_ne_nil _ _) hne (List.isChain_singleton c) hch (by simp [hh]; exact hcu1))
          (by rw [List.getLast_cons hne, hl]; simp [hcu2.symm]))
      have hex_bstar : ∃ bstar ∈ B_f, ∀ v ∈ B_f.erase bstar, P.Adj c v := by
        by_cases hpos : (B_f.filter (Q.Adj c)).card = 1
        · obtain ⟨bstar, hbeq⟩ := Finset.card_eq_one.mp hpos
          have hb_mem : bstar ∈ B_f.filter (Q.Adj c) := hbeq ▸ Finset.mem_singleton_self bstar
          refine ⟨bstar, (Finset.mem_filter.mp hb_mem).1, fun v hv => ?_⟩
          have hvB := Finset.mem_of_mem_erase hv
          have hv_ne : v ≠ bstar := (Finset.mem_erase.mp hv).1
          have hnoQv : ¬ Q.Adj c v := fun h =>
            hv_ne (Finset.mem_singleton.mp (hbeq ▸ Finset.mem_filter.mpr ⟨hvB, h⟩))
          exact (hcov' c hcS v (hB_sub hvB) (fun h => hswap.2 (h ▸ hvB))).resolve_right hnoQv
        · have h0 : (B_f.filter (Q.Adj c)) = ∅ := Finset.card_eq_zero.mp (by omega)
          obtain ⟨bstar, hbstar⟩ := Finset.card_pos.mp (by omega : 0 < B_f.card)
          refine ⟨bstar, hbstar, fun v hv => ?_⟩
          have hvB := Finset.mem_of_mem_erase hv
          have hnoQv : ¬ Q.Adj c v := fun h =>
            Finset.notMem_empty v (h0 ▸ Finset.mem_filter.mpr ⟨hvB, h⟩)
          exact (hcov' c hcS v (hB_sub hvB) (fun h => hswap.2 (h ▸ hvB))).resolve_right hnoQv
      obtain ⟨bstar, hbstarB, hcP⟩ := hex_bstar
      refine ⟨A_f, B_f, bstar, hB_sub hbstarB, hdAB, hunAB, hABle, hBle,
        fun _ => hbstarB, fun _ hlt => by omega, hQA, hQB, fun u hu v hv => ?_⟩
      have huA := Finset.mem_of_mem_erase hu
      have hvB := Finset.mem_of_mem_erase hv
      by_cases huc : u = c
      · exact huc ▸ hcP v hv
      · exact hPAB u (Finset.mem_erase.mpr ⟨huc, huA⟩) v (Finset.mem_erase.mpr ⟨fun h => hswap.2 (h ▸ hvB), hvB⟩)
    · refine ⟨A_f, B_f, c, hcS, hdAB, hunAB, hABle, hBle,
        fun h2k => by by_contra hnc; exact hswap ⟨h2k, hnc⟩, fun heq _ => hce heq, hQA, hQB, hPAB⟩
  obtain ⟨c, hcS, C1, C2, hd, hun, h1, h2, hcol⟩ :=
    k3k1_clean_bip hH1 hk4 (by omega) hcov hdisjRB hnoR hnoB
  rcases hcol with ⟨hB1, hB2, hR⟩ | ⟨hR1, hR2, hB⟩
  · exact Or.inr (hone R B hcov hnoR hnoB c hcS C1 C2 hd hun h1 h2 hB1 hB2 hR)
  · exact Or.inl (hone B R (fun u hu v hv hne => (hcov u hu v hv hne).symm) hnoB hnoR c hcS C1 C2 hd hun h1 h2 hR1 hR2 hB)

/-- Lemma 1.2(1) (Universal Red-Joiner Lemma):
if `A` is an `R`-clique of size `2*k - d` (`0 ≤ d ≤ k - 1`, `k ≥ 4`) in a `C_{2k+1}`-free graph `R`,
then `J_A := {x ∈ O | d + 2 ≤ (A.filter (R.Adj x)).card}` has size `|J_A| ≤ d`! -/
lemma lemma_1_2 {V : Type*} [DecidableEq V] {R : SimpleGraph V} {k d : ℕ} (hk4 : 4 ≤ k) (hd : d ≤ k - 1)
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R))
    {A O : Finset V} (hdisj : Disjoint A O) (hAcard : A.card = 2 * k - d)
    (hAcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → R.Adj u v) :
    (O.filter (fun x => d + 2 ≤ (A.filter (R.Adj x)).card)).card ≤ d := by
  by_contra hgt; push Not at hgt
  obtain ⟨xs, hxs_inj, hxs_mem⟩ := finset_choose_seq
    (O.filter (fun x => d + 2 ≤ (A.filter (R.Adj x)).card)) (by omega : d + 1 ≤ _)
  have hxs_notA : ∀ i : Fin (d + 1), xs i ∉ A := fun i h =>
    Finset.disjoint_left.mp hdisj h (Finset.mem_filter.mp (hxs_mem i)).1
  have hxs_deg : ∀ i : Fin (d + 1), d + 2 ≤ (A.filter (R.Adj (xs i))).card := fun i =>
    (Finset.mem_filter.mp (hxs_mem i)).2
  -- Inductive path-merging on `t ≤ d + 1`:
  -- maintain a list of nonempty `R`-chains `P` covering `A` + `{xs 0, ..., xs (t-1)}`,
  -- with internal `A`-vertices `IntA` and `k2 = (P.filter (2 ≤ ·.length)).length` satisfying `IntA.card + k2 = t`!
  have hind : ∀ t : ℕ, t ≤ d + 1 →
      ∃ (P : List (List V)) (IntA : Finset V),
        P ≠ [] ∧
        (∀ p ∈ P, ∃ hne : p ≠ [], p.IsChain R.Adj ∧ p.head hne ∈ A ∧ p.getLast hne ∈ A) ∧
        P.flatten.Nodup ∧
        P.flatten.length = A.card + t ∧
        (∀ a ∈ A, a ∈ P.flatten) ∧
        (∀ i : Fin (d + 1), t ≤ i.val → xs i ∉ P.flatten) ∧
        (∀ a ∈ A, a ∉ IntA → ∃ p ∈ P, ∃ hne : p ≠ [], a = p.head hne ∨ a = p.getLast hne) ∧
        IntA.card + (P.filter (fun p => decide (2 ≤ p.length))).length = t ∧
        (1 ≤ t → 1 ≤ (P.filter (fun p => decide (2 ≤ p.length))).length) := by
    intro t ht
    induction t with
    | zero =>
      let P0 : List (List V) := A.toList.map (fun a => [a])
      have hflat : P0.flatten = A.toList := by
        dsimp only [P0]
        induction A.toList with
        | nil => rfl
        | cons x xs ih => simp [ih]
      refine ⟨P0, ∅, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by omega⟩
      · intro h; have h1 : P0.length = 0 := congrArg List.length h
        rw [List.length_map, Finset.length_toList] at h1; omega
      · intro p hp; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        exact ⟨List.cons_ne_nil _ _, List.isChain_singleton a, Finset.mem_toList.mp ha, Finset.mem_toList.mp ha⟩
      · rw [hflat]; exact A.nodup_toList
      · rw [hflat, Finset.length_toList, Nat.add_zero]
      · intro a ha; rw [hflat]; exact Finset.mem_toList.mpr ha
      · intro i _ hmem; rw [hflat] at hmem; exact hxs_notA i (Finset.mem_toList.mp hmem)
      · intro a ha _; exact ⟨[a], List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩, List.cons_ne_nil _ _, Or.inl rfl⟩
      · have hfilt : P0.filter (fun p => decide (2 ≤ p.length)) = [] := by
          rw [List.filter_eq_nil_iff]; intro p hp; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp; simp
        rw [hfilt]; simp
    | succ t ih =>
      obtain ⟨P, IntA, hPne, hPprop, hflat_nd, hflat_len, hA_in, hxs_out, hEnds, hInv, hk2_pos⟩ := ih (by omega)
      let xt := xs ⟨t, ht⟩
      have hxt_out : xt ∉ P.flatten := hxs_out ⟨t, ht⟩ (le_refl t)
      let Cand := (A.filter (R.Adj xt)) \ IntA
      have hex_pair : ∃ u v : V, u ∈ Cand ∧ v ∈ Cand ∧ ∃ i1 i2 : Fin P.length, i1 ≠ i2 ∧
          (∃ h1 : P[i1.val] ≠ [], u = (P[i1.val]).head h1 ∨ u = (P[i1.val]).getLast h1) ∧
          (∃ h2 : P[i2.val] ≠ [], v = (P[i2.val]).head h2 ∨ v = (P[i2.val]).getLast h2) := by
        have hfind : ∀ x ∈ Cand, ∃ idx : Fin P.length,
            ∃ hne : P[idx.val] ≠ [], x = (P[idx.val]).head hne ∨ x = (P[idx.val]).getLast hne := by
          intro x hx
          have hxA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
          have hxnotI := (Finset.mem_sdiff.mp hx).2
          obtain ⟨p, hpP, hne, hend⟩ := hEnds x hxA hxnotI
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpP
          exact ⟨⟨i, hi⟩, hne, hend⟩
        by_cases ht0 : t = 0
        · -- At `t = 0`, `IntA = ∅` and every path in `P` has length `1`, so any 2 distinct vertices in `Cand` lie in distinct paths!
          have hInt0 : IntA.card = 0 := by omega
          have hCand2 : 2 ≤ Cand.card := by
            have h1 : (A.filter (R.Adj xt)).card ≤ Cand.card + IntA.card := by
              have hsub : A.filter (R.Adj xt) ⊆ Cand ∪ IntA := by
                intro a ha; by_cases h : a ∈ IntA
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 : d + 2 ≤ (A.filter (R.Adj xt)).card := hxs_deg ⟨t, ht⟩; omega
          obtain ⟨u, hu, v, hv, huv⟩ := exists_two_mem hCand2
          obtain ⟨i1, hne1, he1⟩ := hfind u hu
          obtain ⟨i2, hne2, he2⟩ := hfind v hv
          have hi12 : i1 ≠ i2 := by
            intro heq; subst heq
            have hk20 : (P.filter (fun p => decide (2 ≤ p.length))).length = 0 := by omega
            have hfilte : P.filter (fun p => decide (2 ≤ p.length)) = [] := List.eq_nil_of_length_eq_zero hk20
            have hnot2 : ¬ 2 ≤ (P[i1.val]).length := by
              have := (List.filter_eq_nil_iff.mp hfilte) P[i1.val] (List.getElem_mem _)
              simpa using this
            have hlen1 : (P[i1.val]).length = 1 := by
              have := List.length_pos_iff.mpr hne1; omega
            have hhl : (P[i1.val]).head hne1 = (P[i1.val]).getLast hne1 := by
              rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
            rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
            · exact huv (h1.trans h2.symm)
            · exact huv (h1.trans (hhl.trans h2.symm))
            · exact huv (h1.trans (hhl.symm.trans h2.symm))
            · exact huv (h1.trans h2.symm)
          exact ⟨u, v, hu, hv, i1, i2, hi12, ⟨hne1, he1⟩, ⟨hne2, he2⟩⟩
        · have hInt_le : IntA.card ≤ d - 1 := by have := hk2_pos (by omega); omega
          have hCand3 : 3 ≤ Cand.card := by
            have h1 : (A.filter (R.Adj xt)).card ≤ Cand.card + IntA.card := by
              have hsub : A.filter (R.Adj xt) ⊆ Cand ∪ IntA := by
                intro a ha; by_cases h : a ∈ IntA
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 : d + 2 ≤ (A.filter (R.Adj xt)).card := hxs_deg ⟨t, ht⟩; omega
          obtain ⟨cseq, hcseq_inj, hcseq_mem⟩ := finset_choose_seq Cand hCand3
          obtain ⟨idx0, hne0, he0⟩ := hfind (cseq 0) (hcseq_mem 0)
          obtain ⟨idx1, hne1, he1⟩ := hfind (cseq 1) (hcseq_mem 1)
          obtain ⟨idx2, hne2, he2⟩ := hfind (cseq 2) (hcseq_mem 2)
          by_cases h01 : idx0 ≠ idx1
          · exact ⟨cseq 0, cseq 1, hcseq_mem 0, hcseq_mem 1, idx0, idx1, h01, ⟨hne0, he0⟩, ⟨hne1, he1⟩⟩
          · push Not at h01
            by_cases h02 : idx0 ≠ idx2
            · exact ⟨cseq 0, cseq 2, hcseq_mem 0, hcseq_mem 2, idx0, idx2, h02, ⟨hne0, he0⟩, ⟨hne2, he2⟩⟩
            · push Not at h02; exfalso
              have hc01 : cseq 0 ≠ cseq 1 := fun h => by have := hcseq_inj h; contradiction
              have hc02 : cseq 0 ≠ cseq 2 := fun h => by have := hcseq_inj h; contradiction
              have hc12 : cseq 1 ≠ cseq 2 := fun h => by have := hcseq_inj h; contradiction
              subst h01; subst h02
              rcases he0 with h0 | h0 <;> rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
              all_goals first | exact hc01 (h0.trans h1.symm) | exact hc02 (h0.trans h2.symm) | exact hc12 (h1.trans h2.symm)
      obtain ⟨u, v, huCand, hvCand, i1, i2, hi12, ⟨h1ne, hu_end⟩, ⟨h2ne, hv_end⟩⟩ := hex_pair
      let p1 := P[i1.val]
      let p2 := P[i2.val]
      have hu_adj : R.Adj xt u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huCand).1).2
      have hv_adj : R.Adj xt v := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvCand).1).2
      -- Orient `p1` so `u` is its `getLast`, and `p2` so `v` is its `head`!
      let q1 : List V := if u = p1.getLast h1ne then p1 else p1.reverse
      let q2 : List V := if v = p2.head h2ne then p2 else p2.reverse
      have hq1_ne : q1 ≠ [] := by dsimp only [q1]; split_ifs; exact h1ne; exact List.reverse_ne_nil_iff.mpr h1ne
      have hq2_ne : q2 ≠ [] := by dsimp only [q2]; split_ifs; exact h2ne; exact List.reverse_ne_nil_iff.mpr h2ne
      have hq1_last : q1.getLast hq1_ne = u := by
        dsimp only [q1]; split_ifs with h
        · exact h.symm
        · rw [List.getLast_reverse]; exact (hu_end.resolve_right h).symm
      have hq2_head : q2.head hq2_ne = v := by
        dsimp only [q2]; split_ifs with h
        · exact h.symm
        · rw [List.head_reverse]; exact (hv_end.resolve_left h).symm
      have hp1_prop := hPprop p1 (List.getElem_mem _)
      have hp2_prop := hPprop p2 (List.getElem_mem _)
      have hq1_ch : q1.IsChain R.Adj := by
        dsimp only [q1]; split_ifs
        · exact hp1_prop.2.1
        · exact (List.isChain_reverse.mpr (by simpa [SimpleGraph.adj_comm] using hp1_prop.2.1))
      have hq2_ch : q2.IsChain R.Adj := by
        dsimp only [q2]; split_ifs
        · exact hp2_prop.2.1
        · exact (List.isChain_reverse.mpr (by simpa [SimpleGraph.adj_comm] using hp2_prop.2.1))
      have hq1_headA : q1.head hq1_ne ∈ A := by
        dsimp only [q1]; split_ifs
        · exact hp1_prop.2.2.1
        · rw [List.head_reverse]; exact hp1_prop.2.2.2
      have hq2_lastA : q2.getLast hq2_ne ∈ A := by
        dsimp only [q2]; split_ifs
        · exact hp2_prop.2.2.2
        · rw [List.getLast_reverse]; exact hp2_prop.2.2.1
      let merged : List V := q1 ++ (xt :: q2)
      have hmerged_ne : merged ≠ [] := List.append_ne_nil_of_left_ne_nil hq1_ne _
      have hmerged_ch : merged.IsChain R.Adj := by
        refine isChain_append_of_ne_nil hq1_ne (List.cons_ne_nil _ _) hq1_ch ?_ ?_
        · exact isChain_append_of_ne_nil (List.cons_ne_nil _ _) hq2_ne (List.isChain_singleton xt) hq2_ch
            (by rw [List.getLast_singleton, hq2_head]; exact hv_adj)
        · rw [hq1_last, List.head_cons]; exact hu_adj.symm
      have hmerged_head : merged.head hmerged_ne = q1.head hq1_ne := List.head_append_of_ne_nil hq1_ne
      have hmerged_last : merged.getLast hmerged_ne = q2.getLast hq2_ne := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hq2_ne]
      have hmerged_len2 : 2 ≤ merged.length := by
        have h1l : 1 ≤ q1.length := List.length_pos_iff.mpr hq1_ne
        have h2l : 1 ≤ q2.length := List.length_pos_iff.mpr hq2_ne
        simp [merged]; omega
      -- Remove indices `i1, i2` from `P` via `finRange` filter!
      let keepIdx : List (Fin P.length) := (List.finRange P.length).filter (fun j => decide (j ≠ i1 ∧ j ≠ i2))
      let Prest : List (List V) := keepIdx.map (fun j => P[j.val])
      let P' : List (List V) := merged :: Prest
      -- Show `P` is a permutation of `p1 :: p2 :: Prest` (so `flatten` and `filter` track cleanly!)
      have hP_perm : P.Perm (p1 :: p2 :: Prest) := by
        have hfin_eq : P = (List.finRange P.length).map (fun j => P[j.val]) := by
          apply List.ext_getElem (by simp)
          intro k hk1 hk2; simp
        have hperm_idx : (List.finRange P.length).Perm (i1 :: i2 :: keepIdx) := by
          rw [List.perm_iff_count]
          intro j
          have hnod_fin : (List.finRange P.length).Nodup := List.nodup_finRange _
          have hnod_keep : keepIdx.Nodup := hnod_fin.filter _
          have hc_fin : (List.finRange P.length).count j = 1 :=
            List.count_eq_one_of_mem hnod_fin (List.mem_finRange j)
          rw [hc_fin]
          by_cases hj1 : j = i1
          · subst hj1
            have hnotk : j ∉ keepIdx := by simp [keepIdx]
            rw [List.count_cons_self, List.count_cons_of_ne hi12.symm, List.count_eq_zero.mpr hnotk]
          · by_cases hj2 : j = i2
            · subst hj2
              have hnotk : j ∉ keepIdx := by simp [keepIdx]
              rw [List.count_cons_of_ne (Ne.symm hj1), List.count_cons_self, List.count_eq_zero.mpr hnotk]
            · have hink : j ∈ keepIdx := by simp [keepIdx, hj1, hj2]
              rw [List.count_cons_of_ne (Ne.symm hj1), List.count_cons_of_ne (Ne.symm hj2), List.count_eq_one_of_mem hnod_keep hink]
        rw [hfin_eq]; exact hperm_idx.map (fun j => P[j.val])
      have hq1_perm : q1.Perm p1 := by dsimp only [q1]; split_ifs; exact List.Perm.refl _; exact List.reverse_perm _
      have hq2_perm : q2.Perm p2 := by dsimp only [q2]; split_ifs; exact List.Perm.refl _; exact List.reverse_perm _
      have hflat_perm : P'.flatten.Perm (xt :: P.flatten) := by
        have h1 : P.flatten.Perm (p1 ++ p2 ++ Prest.flatten) := by
          simpa [List.flatten_cons, List.append_assoc] using hP_perm.flatten
        have h2 : P'.flatten.Perm (xt :: (q1 ++ q2 ++ Prest.flatten)) := by
          have ha : P'.flatten = (q1 ++ (xt :: q2)) ++ Prest.flatten := rfl
          rw [ha]
          have h3 : (q1 ++ (xt :: q2)).Perm (xt :: (q1 ++ q2)) := List.perm_middle
          exact (h3.append_right Prest.flatten)
        have h4 : (q1 ++ q2 ++ Prest.flatten).Perm (p1 ++ p2 ++ Prest.flatten) :=
          ((hq1_perm.append hq2_perm).append_right Prest.flatten)
        exact h2.trans ((h4.trans h1.symm).cons xt)
      let Int1 : Finset V := if 2 ≤ p1.length then insert u IntA else IntA
      let IntA' : Finset V := if 2 ≤ p2.length then insert v Int1 else Int1
      have hu_notI : u ∉ IntA := (Finset.mem_sdiff.mp huCand).2
      have hv_notI : v ∉ IntA := (Finset.mem_sdiff.mp hvCand).2
      have huv_ne : u ≠ v := fun h => by
        have h1 : u ∈ p1 := by rw [← hq1_last]; exact hq1_perm.subset (List.getLast_mem hq1_ne)
        have h2 : v ∈ p2 := by rw [← hq2_head]; exact hq2_perm.subset (List.head_mem hq2_ne)
        have hnd2 : (p1 ++ p2 ++ Prest.flatten).Nodup :=
          (List.Perm.nodup_iff (by simpa [List.flatten_cons, List.append_assoc] using hP_perm.flatten)).mp hflat_nd
        have hnd12 : (p1 ++ p2).Nodup := (List.nodup_append.mp hnd2).1
        exact (List.nodup_append.mp hnd12).2.2 u h1 v h2 h
      have hInt1_card : Int1.card = IntA.card + if 2 ≤ p1.length then 1 else 0 := by
        dsimp only [Int1]; by_cases h1 : 2 ≤ p1.length
        · rw [if_pos h1, if_pos h1, Finset.card_insert_of_notMem hu_notI]
        · rw [if_neg h1, if_neg h1]; omega
      have hv_notI1 : v ∉ Int1 := by
        dsimp only [Int1]; by_cases h1 : 2 ≤ p1.length
        · rw [if_pos h1]; simp [huv_ne.symm, hv_notI]
        · rw [if_neg h1]; exact hv_notI
      have hInt'_card : IntA'.card = IntA.card + (if 2 ≤ p1.length then 1 else 0) + (if 2 ≤ p2.length then 1 else 0) := by
        dsimp only [IntA']; by_cases h2 : 2 ≤ p2.length
        · rw [if_pos h2, if_pos h2, Finset.card_insert_of_notMem hv_notI1, hInt1_card]
        · rw [if_neg h2, if_neg h2, hInt1_card]; omega
      have hk2_eq : (P.filter (fun p => decide (2 ≤ p.length))).length =
          (if 2 ≤ p1.length then 1 else 0) + (if 2 ≤ p2.length then 1 else 0) +
          (Prest.filter (fun p => decide (2 ≤ p.length))).length := by
        have hfp := (hP_perm.filter (fun p => decide (2 ≤ p.length))).length_eq
        rw [hfp]; simp only [List.filter_cons]
        by_cases h1 : 2 ≤ p1.length <;> by_cases h2 : 2 ≤ p2.length <;>
          simp [h1, h2] <;> omega
      have hk2'_eq : (P'.filter (fun p => decide (2 ≤ p.length))).length =
          1 + (Prest.filter (fun p => decide (2 ≤ p.length))).length := by
        simp [P', hmerged_len2]; omega
      refine ⟨P', IntA', List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hmerged_ne, hmerged_ch, hmerged_head.symm ▸ hq1_headA, hmerged_last.symm ▸ hq2_lastA⟩
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp'
          exact hPprop _ (List.getElem_mem _)
      · exact hflat_perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hxt_out, hflat_nd⟩)
      · rw [hflat_perm.length_eq, List.length_cons, hflat_len]; omega
      · intro a ha; exact hflat_perm.symm.subset (List.mem_cons_of_mem xt (hA_in a ha))
      · intro i hi hmem
        rcases List.mem_cons.mp (hflat_perm.subset hmem) with heq | hmem'
        · have := hxs_inj heq; have hval := congrArg Fin.val this; dsimp at hval; omega
        · exact hxs_out i (by omega) hmem'
      · intro a ha ha_notI'
        have ha_notI : a ∉ IntA := fun h => ha_notI' (by
          dsimp only [IntA', Int1]
          split_ifs <;> simp [h])
        obtain ⟨p, hpP, hne, hend⟩ := hEnds a ha ha_notI
        have hpmem : p ∈ p1 :: p2 :: Prest := hP_perm.subset hpP
        rcases List.mem_cons.mp hpmem with rfl | hpmem2
        · -- `a` is an endpoint of `p1` (so of `q1`); if `a = u` and `2 ≤ p1.length` then `a ∈ IntA'`, contradiction!
          have ha_q1 : a = q1.head hq1_ne ∨ a = q1.getLast hq1_ne := by
            dsimp only [q1]; split_ifs
            · exact hend
            · rw [List.head_reverse, List.getLast_reverse]; exact hend.symm
          rcases ha_q1 with hhead | hlast
          · exact ⟨merged, List.mem_cons_self, hmerged_ne, Or.inl (hmerged_head.symm ▸ hhead)⟩
          · have hau : a = u := hlast.trans hq1_last
            by_cases hlen2 : 2 ≤ p1.length
            · exfalso; apply ha_notI'
              dsimp only [IntA', Int1]; rw [if_pos hlen2]; split_ifs <;> simp [hau]
            · have hp1_1 : q1.length = 1 := by
                have := hq1_perm.length_eq
                have := List.length_pos_iff.mpr hq1_ne; omega
              have hhl : q1.head hq1_ne = q1.getLast hq1_ne := by
                rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
              exact ⟨merged, List.mem_cons_self, hmerged_ne, Or.inl (by rw [hmerged_head, hhl]; exact hlast)⟩
        · rcases List.mem_cons.mp hpmem2 with rfl | hp_rest
          · have ha_q2 : a = q2.head hq2_ne ∨ a = q2.getLast hq2_ne := by
              dsimp only [q2]; split_ifs
              · exact hend
              · rw [List.head_reverse, List.getLast_reverse]; exact hend.symm
            rcases ha_q2 with hhead | hlast
            · have hav : a = v := hhead.trans hq2_head
              by_cases hlen2 : 2 ≤ p2.length
              · exfalso; apply ha_notI'
                dsimp only [IntA']; rw [if_pos hlen2]; simp [hav]
              · have hp2_1 : q2.length = 1 := by
                  have := hq2_perm.length_eq
                  have := List.length_pos_iff.mpr hq2_ne; omega
                have hhl : q2.head hq2_ne = q2.getLast hq2_ne := by
                  rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
                exact ⟨merged, List.mem_cons_self, hmerged_ne, Or.inr (by rw [hmerged_last, ← hhl]; exact hhead)⟩
            · exact ⟨merged, List.mem_cons_self, hmerged_ne, Or.inr (hmerged_last.symm ▸ hlast)⟩
          · exact ⟨p, List.mem_cons_of_mem merged hp_rest, hne, hend⟩
      · omega
      · intro _; omega
  -- Apply `hind (d + 1)` and close `P.flatten` into a Red `C_{2k+1}`!
  obtain ⟨P, _, hPne, hPprop, hflat_nd, hflat_len, _, _, _, _, _⟩ := hind (d + 1) (le_refl _)
  have hflat_ch : ∀ Q : List (List V), (∀ p ∈ Q, ∃ hne : p ≠ [], p.IsChain R.Adj ∧ p.head hne ∈ A ∧ p.getLast hne ∈ A) →
      Q.flatten.Nodup → Q.flatten.IsChain R.Adj := by
    intro Q
    induction Q with
    | nil => intro _ _; exact List.isChain_nil
    | cons p Q ihQ =>
      intro hQp hQnd
      rw [List.flatten_cons] at hQnd ⊢
      obtain ⟨hpne, hpch, _, hplast⟩ := hQp p List.mem_cons_self
      by_cases hQf : Q.flatten = []
      · rw [hQf, List.append_nil]; exact hpch
      · have hQch := ihQ (fun q hq => hQp q (List.mem_cons_of_mem p hq)) (List.nodup_append.mp hQnd).2.1
        have hQf_headA : Q.flatten.head hQf ∈ A := by
          cases Q with
          | nil => simp at hQf
          | cons q Q' =>
            obtain ⟨hqne, _, hqhead, _⟩ := hQp q (List.mem_cons_of_mem p List.mem_cons_self)
            have h1 : (q :: Q').flatten.head hQf = (q ++ Q'.flatten).head (by simpa using hQf) := rfl
            rw [h1, List.head_append_of_ne_nil hqne]; exact hqhead
        refine isChain_append_of_ne_nil hpne hQf hpch hQch ?_
        apply hAcl _ hplast _ hQf_headA
        exact (List.nodup_append.mp hQnd).2.2 _ (List.getLast_mem hpne) _ (List.head_mem hQf)
  have hne_flat : P.flatten ≠ [] := by intro h; simp [h, hAcard] at hflat_len
  have hhead_flatA : P.flatten.head hne_flat ∈ A := by
    cases P with
    | nil => exact False.elim (hPne rfl)
    | cons p P' =>
      obtain ⟨hpne, _, hphead, _⟩ := hPprop p List.mem_cons_self
      have h1 : (p :: P').flatten.head hne_flat = (p ++ P'.flatten).head (by simpa using hne_flat) := rfl
      rw [h1, List.head_append_of_ne_nil hpne]; exact hphead
  have hlast_flatA : P.flatten.getLast hne_flat ∈ A := by
    have hrev : ∀ Q : List (List V), (hneQ : Q.flatten ≠ []) →
        (∀ p ∈ Q, ∃ hne : p ≠ [], p.IsChain R.Adj ∧ p.head hne ∈ A ∧ p.getLast hne ∈ A) →
        Q.flatten.getLast hneQ ∈ A := by
      intro Q; induction Q with
      | nil => intro h; exact False.elim (h rfl)
      | cons p Q ihQ =>
        intro hneQ hQp
        by_cases hQf : Q.flatten = []
        · obtain ⟨hpne, _, _, hplast⟩ := hQp p List.mem_cons_self
          have heq : (p :: Q).flatten = p := by simp [hQf]
          simpa [heq] using hplast
        · have h1 : (p :: Q).flatten.getLast hneQ = (p ++ Q.flatten).getLast (by simpa using hneQ) := rfl
          rw [h1, List.getLast_append_of_ne_nil _ hQf]
          exact ihQ hQf (fun q hq => hQp q (List.mem_cons_of_mem p hq))
    exact hrev P hne_flat hPprop
  have hwrap : R.Adj (P.flatten.getLast hne_flat) (P.flatten.head hne_flat) := by
    apply hAcl _ hlast_flatA _ hhead_flatA
    intro h
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at h
    have := (List.Nodup.getElem_inj_iff hflat_nd).mp h; omega
  exact hnoR (cycle_of_list (by omega) P.flatten (by omega) hflat_nd (hflat_ch P hPprop hflat_nd) hwrap)

/-- Lemma 1.3 (Blue Cross-Exclusion & Blue Rule):
for disjoint `R`-cliques `A⁻, B⁻ ⊆ S` with `|A⁻|, |B⁻| ≥ k + 1` and `A⁻ × B⁻` 100% Blue:
1. No `x ∉ A⁻ ∪ B⁻` has Blue neighbours in BOTH `A⁻` and `B⁻`.
2. If `x, x' ∉ A⁻ ∪ B⁻` are Blue-adjacent, they cannot have distinct Blue neighbours in `A⁻` (or `B⁻`). -/
lemma lemma_1_3 {V : Type*} [DecidableEq V] {B : SimpleGraph V} {k : ℕ} (hk4 : 4 ≤ k)
    (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    {A B_ : Finset V} (hdisj : Disjoint A B_)
    (hAk : k + 1 ≤ A.card) (hBk : k + 1 ≤ B_.card)
    (hAB : ∀ a ∈ A, ∀ b ∈ B_, B.Adj a b) :
    (∀ x, x ∉ A → x ∉ B_ → ¬ ((∃ a ∈ A, B.Adj x a) ∧ (∃ b ∈ B_, B.Adj x b))) ∧
    (∀ x x', x ≠ x' → x ∉ A → x ∉ B_ → x' ∉ A → x' ∉ B_ → B.Adj x x' →
      ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → B.Adj x a1 → B.Adj x' a2 → False) := by
  constructor
  · rintro x hxA hxB ⟨⟨a0, ha0, hxa⟩, ⟨b0, hb0, hxb⟩⟩
    exact hnoB (bip_triangle_cycle (by omega) hdisj hAB hxA hxB ha0 hb0 hxa hxb (by omega) (by omega))
  · intro x x' hxx' hxA hxB hx'A hx'B hBxx' a1 ha1 a2 ha2 ha12 hxa1 hx'a2
    have hBrem : k - 1 ≤ (B_ \ {x, x'}).card := by
      have heq : B_ \ {x, x'} = B_ := by
        ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        intro hb h; rcases h with rfl | rfl; exact hxB hb; exact hx'B hb
      rw [heq]; omega
    exact hnoB (bip_edge_cycle (by omega) hdisj.symm (fun b hb a ha => (hAB a ha b hb).symm)
      hxx' hxA hx'A ha1 ha2 ha12 hBxx' hxa1 hx'a2 hBrem (by omega))

/-- Lemma 1.4 (Two-Sided Hop-Spanning Master Lemma, `ALPHA_TIGHTENING_PROOF.md`). -/
private lemma lemma_1_4
    (hH1 : ∀ k : ℕ, k = 4 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ))
    (hH2 : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)), Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ, (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    {N k : ℕ} (hk4 : k = 4)
    {R B G : SimpleGraph (Fin N)}
    (hcov : ∀ u v : Fin N, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisjRB : ∀ u v : Fin N, ¬ (R.Adj u v ∧ B.Adj u v))
    (_hdisjRG : ∀ u v : Fin N, ¬ (R.Adj u v ∧ G.Adj u v))
    (_hdisjBG : ∀ u v : Fin N, ¬ (B.Adj u v ∧ G.Adj u v))
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R))
    (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hnoG : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {A_ B_ O' : Finset (Fin N)}
    (hAB_disj : Disjoint A_ B_) (hAO'_disj : Disjoint A_ O') (hBO'_disj : Disjoint B_ O')
    (hAk : k + 1 ≤ A_.card) (hBk : k + 1 ≤ B_.card)
    (hAB_B : ∀ a ∈ A_, ∀ b ∈ B_, B.Adj a b)
    (hO'card : 4 * k + 1 ≤ O'.card)
    {dA dB : ℕ} (_hdA1 : 1 ≤ dA) (_hdB1 : 1 ≤ dB)
    (hdegA_X : ∀ x ∈ O', (∀ a ∈ A_, ¬ B.Adj x a) → dA ≤ (A_.filter (G.Adj x)).card)
    (hdegA_E : ∀ e ∈ O', (A_.filter (B.Adj e)).card = 1 → dA - 1 ≤ (A_.filter (G.Adj e)).card)
    (hdegB_Y : ∀ y ∈ O', (∀ b ∈ B_, ¬ B.Adj y b) → dB ≤ (B_.filter (G.Adj y)).card)
    (hdegB_E : ∀ e ∈ O', (B_.filter (B.Adj e)).card = 1 → dB - 1 ≤ (B_.filter (G.Adj e)).card)
    (hhopA_2d : A_.card + 2 ≤ 2 * (dA - 1))
    (hhopA_k : A_.card + 2 + k * (k + 1) < k * ((dA - 1) + 2) + (k + 1))
    (hhopB_2d : B_.card + 2 ≤ 2 * (dB - 1))
    (hhopB_k : B_.card + 2 + k * (k + 1) < k * ((dB - 1) + 2) + (k + 1)) : False := by
  have ⟨hL13_1, hL13_2⟩ := lemma_1_3 (by omega) hnoB hAB_disj hAk hBk hAB_B
  have ⟨_, hL13_2B⟩ := lemma_1_3 (by omega) hnoB hAB_disj.symm hBk hAk (fun b hb a ha => (hAB_B a ha b hb).symm)
  let X := O'.filter (fun v => ∀ a ∈ A_, ¬ B.Adj v a)
  let Y := O'.filter (fun v => ∀ b ∈ B_, ¬ B.Adj v b)
  let Z := X ∩ Y
  let X1 := X \ Y
  let Y1 := Y \ X
  let EX := X1.filter (fun x => (B_.filter (B.Adj x)).card = 1)
  let EY := Y1.filter (fun y => (A_.filter (B.Adj y)).card = 1)
  have hXY_un : X ∪ Y = O' := by
    ext v; simp only [Finset.mem_union, X, Y, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      by_cases hA : ∀ a ∈ A_, ¬ B.Adj v a
      · exact Or.inl ⟨hv, hA⟩
      · push Not at hA
        exact Or.inr ⟨hv, fun b hb hvb => hL13_1 v (Finset.disjoint_right.mp hAO'_disj hv)
          (Finset.disjoint_right.mp hBO'_disj hv) ⟨hA, ⟨b, hb, hvb⟩⟩⟩
  -- Rule 1: `(k + 1)`-set Green-independence rule on `A_` and `B_`!
  have hGind_A : ∀ P : Finset (Fin N), P ⊆ O' → k + 1 ≤ P.card →
      (∀ p ∈ P, dA - 1 ≤ (A_.filter (G.Adj p)).card) → ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v := by
    intro P hPO hPk hPdeg u hu v hv huv
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hrem : k - 1 ≤ (P \ {u, v}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)),
        Finset.card_pair huv_ne]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let Q := insert u (insert v T)
    have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
    have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hQcard : Q.card = k + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, huT]), Finset.card_insert_of_notMem hvT, hTcard]; omega
    have hQsub : Q ⊆ P := Finset.insert_subset hu (Finset.insert_subset hv (hTsub.trans Finset.sdiff_subset))
    obtain ⟨l, hlen, hnd, _, hch, hne, hh, hl⟩ := hop_path hH2
      (Finset.disjoint_of_subset_left (hQsub.trans hPO) hAO'_disj.symm)
      (fun x hx => hPdeg x (hQsub hx))
      (Or.inr ⟨by omega, hhopA_2d, by simpa [hQcard] using hhopA_k⟩)
      (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) huv_ne
    exact hnoG (cycle_of_list (by omega) l (by omega) hnd hch (by rw [hl, hh]; exact huv.symm))
  have hGind_B : ∀ P : Finset (Fin N), P ⊆ O' → k + 1 ≤ P.card →
      (∀ p ∈ P, dB - 1 ≤ (B_.filter (G.Adj p)).card) → ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v := by
    intro P hPO hPk hPdeg u hu v hv huv
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hrem : k - 1 ≤ (P \ {u, v}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)),
        Finset.card_pair huv_ne]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let Q := insert u (insert v T)
    have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
    have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hQcard : Q.card = k + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, huT]), Finset.card_insert_of_notMem hvT, hTcard]; omega
    have hQsub : Q ⊆ P := Finset.insert_subset hu (Finset.insert_subset hv (hTsub.trans Finset.sdiff_subset))
    obtain ⟨l, hlen, hnd, _, hch, hne, hh, hl⟩ := hop_path hH2
      (Finset.disjoint_of_subset_left (hQsub.trans hPO) hBO'_disj.symm)
      (fun x hx => hPdeg x (hQsub hx))
      (Or.inr ⟨by omega, hhopB_2d, by simpa [hQcard] using hhopB_k⟩)
      (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) huv_ne
    exact hnoG (cycle_of_list (by omega) l (by omega) hnd hch (by rw [hl, hh]; exact huv.symm))
  -- Helper: finish whenever `O'` is Green-independent (`|O'| ≥ 4*k + 1` contradicts `ramsey_odd_cycle`)!
  have hkill_O' : (∀ u ∈ O', ∀ v ∈ O', ¬ G.Adj u v) → False := fun hO'G =>
    ramsey_odd_cycle hH1 hk4 hO'card
      (fun u hu v hv hne => (hcov u v hne).imp_right (fun h => h.resolve_right (hO'G u hu v hv)))
      (fun u _ v _ => hdisjRB u v) hnoR hnoB
  -- Rule 2: Clique rule on `X1` and `Y1`!
  have hEX_ge : (∀ u ∈ X1, ∀ v ∈ X1, ¬ G.Adj u v) → X1.card ≤ EX.card + 2 * k := by
    intro hX1G
    let DX := X1.filter (fun x => 2 ≤ (B_.filter (B.Adj x)).card)
    have hDX_R : ∀ u ∈ DX, ∀ v ∈ DX, u ≠ v → R.Adj u v := by
      intro u hu v hv huv
      have huX1 := (Finset.mem_filter.mp hu).1; have hvX1 := (Finset.mem_filter.mp hv).1
      have huO := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huX1).1).1
      have hvO := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvX1).1).1
      refine ((hcov u v huv).imp_right (fun h => h.resolve_right (hX1G u huX1 v hvX1))).resolve_right (fun hBuv => ?_)
      have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
      obtain ⟨b1, hb1f⟩ := Finset.card_pos.mp (by omega : 0 < (B_.filter (B.Adj u)).card)
      have hb1B := (Finset.mem_filter.mp hb1f).1; have hub1 := (Finset.mem_filter.mp hb1f).2
      have h2er : 0 < ((B_.filter (B.Adj v)).erase b1).card := by
        have := Finset.pred_card_le_card_erase (a := b1) (s := B_.filter (B.Adj v)); omega
      obtain ⟨b2, hb2f⟩ := Finset.card_pos.mp h2er
      exact hL13_2B u v huv (Finset.disjoint_right.mp hBO'_disj huO) (Finset.disjoint_right.mp hAO'_disj huO)
        (Finset.disjoint_right.mp hBO'_disj hvO) (Finset.disjoint_right.mp hAO'_disj hvO)
        hBuv b1 hb1B b2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).1
        (Finset.mem_erase.mp hb2f).1.symm hub1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).2
    have hDX_le : DX.card ≤ 2 * k := clique_card_le (by omega) hnoR hDX_R
    have hsub : X1 ⊆ EX ∪ DX := by
      intro x hx
      have hxX := (Finset.mem_sdiff.mp hx).1; have hxnotY := (Finset.mem_sdiff.mp hx).2
      have hxO := (Finset.mem_filter.mp hxX).1
      have hpos : 1 ≤ (B_.filter (B.Adj x)).card := by
        have hnot : ¬ (∀ b ∈ B_, ¬ B.Adj x b) := fun h => hxnotY (Finset.mem_filter.mpr ⟨hxO, h⟩)
        push Not at hnot; obtain ⟨b, hb, hxb⟩ := hnot
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hxb⟩⟩
      by_cases h1 : (B_.filter (B.Adj x)).card = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hEY_ge : (∀ u ∈ Y1, ∀ v ∈ Y1, ¬ G.Adj u v) → Y1.card ≤ EY.card + 2 * k := by
    intro hY1G
    let DY := Y1.filter (fun y => 2 ≤ (A_.filter (B.Adj y)).card)
    have hDY_R : ∀ u ∈ DY, ∀ v ∈ DY, u ≠ v → R.Adj u v := by
      intro u hu v hv huv
      have huY1 := (Finset.mem_filter.mp hu).1; have hvY1 := (Finset.mem_filter.mp hv).1
      have huO := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huY1).1).1
      have hvO := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvY1).1).1
      refine ((hcov u v huv).imp_right (fun h => h.resolve_right (hY1G u huY1 v hvY1))).resolve_right (fun hBuv => ?_)
      have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
      obtain ⟨a1, ha1f⟩ := Finset.card_pos.mp (by omega : 0 < (A_.filter (B.Adj u)).card)
      have ha1A := (Finset.mem_filter.mp ha1f).1; have hua1 := (Finset.mem_filter.mp ha1f).2
      have h2er : 0 < ((A_.filter (B.Adj v)).erase a1).card := by
        have := Finset.pred_card_le_card_erase (a := a1) (s := A_.filter (B.Adj v)); omega
      obtain ⟨a2, ha2f⟩ := Finset.card_pos.mp h2er
      exact hL13_2 u v huv (Finset.disjoint_right.mp hAO'_disj huO) (Finset.disjoint_right.mp hBO'_disj huO)
        (Finset.disjoint_right.mp hAO'_disj hvO) (Finset.disjoint_right.mp hBO'_disj hvO)
        hBuv a1 ha1A a2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).1
        (Finset.mem_erase.mp ha2f).1.symm hua1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).2
    have hDY_le : DY.card ≤ 2 * k := clique_card_le (by omega) hnoR hDY_R
    have hsub : Y1 ⊆ EY ∪ DY := by
      intro y hy
      have hyY := (Finset.mem_sdiff.mp hy).1; have hynotX := (Finset.mem_sdiff.mp hy).2
      have hyO := (Finset.mem_filter.mp hyY).1
      have hpos : 1 ≤ (A_.filter (B.Adj y)).card := by
        have hnot : ¬ (∀ a ∈ A_, ¬ B.Adj y a) := fun h => hynotX (Finset.mem_filter.mpr ⟨hyO, h⟩)
        push Not at hnot; obtain ⟨a, ha, hya⟩ := hnot
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hya⟩⟩
      by_cases h1 : (A_.filter (B.Adj y)).card = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, by omega⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hX_deg : ∀ x ∈ X, dA - 1 ≤ (A_.filter (G.Adj x)).card := fun x hx =>
    (Nat.sub_le dA 1).trans (hdegA_X x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  have hY_deg : ∀ y ∈ Y, dB - 1 ≤ (B_.filter (G.Adj y)).card := fun y hy =>
    (Nat.sub_le dB 1).trans (hdegB_Y y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
  have hX_sub : X ⊆ O' := Finset.filter_subset _ _
  have hY_sub : Y ⊆ O' := Finset.filter_subset _ _
  -- Split on Case I (`Z.Nonempty`) vs Case II (`Z = ∅`)!
  by_cases hZ : Z.Nonempty
  · obtain ⟨z, hz⟩ := hZ
    have hzX : z ∈ X := (Finset.mem_inter.mp hz).1
    have hzY : z ∈ Y := (Finset.mem_inter.mp hz).2
    -- `E_G(X1, Y1) = ∅`: any `xy ∈ E_G(X1, Y1)` closes via `z` using `k - 2` other vertices of `O'`!
    have hno_cross : ∀ x ∈ X1, ∀ y ∈ Y1, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hxX := (Finset.mem_sdiff.mp hx).1; have hxnotY := (Finset.mem_sdiff.mp hx).2
      have hyY := (Finset.mem_sdiff.mp hy).1; have hynotX := (Finset.mem_sdiff.mp hy).2
      have hxz : x ≠ z := fun h => hxnotY (h ▸ hzY)
      have hyz : y ≠ z := fun h => hynotX (h ▸ hzX)
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      have hrem : k - 2 ≤ (O' \ {x, y, z}).card := by
        have h1 : O'.card ≤ (O' \ {x, y, z}).card + ({x, y, z} : Finset (Fin N)).card := by
          have hsub : O' ⊆ (O' \ {x, y, z}) ∪ {x, y, z} := by
            intro v hv; by_cases h : v ∈ ({x, y, z} : Finset (Fin N))
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h2 : ({x, y, z} : Finset (Fin N)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
      let TX := T.filter (fun v => v ∈ X)
      let TY := T \ TX
      have hTY_sub_Y : TY ⊆ Y := by
        intro v hv
        have hvO : v ∈ O' := (Finset.mem_sdiff.mp (hTsub (Finset.mem_sdiff.mp hv).1)).1
        have hvnotX : v ∉ X := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩)
        rcases Finset.mem_union.mp (hXY_un.symm ▸ hvO) with h | h
        · exact False.elim (hvnotX h)
        · exact h
      have hTX_TY_disj : Disjoint TX TY := Finset.disjoint_sdiff
      have hTX_TY_card : TX.card + TY.card = k - 2 := by
        have hsub : TX ⊆ T := Finset.filter_subset (fun v => v ∈ X) T
        have h1 : TY.card = T.card - TX.card := Finset.card_sdiff_of_subset hsub
        have h2 := Finset.card_le_card hsub; omega
      let PX := insert x (insert z TX)
      let PY := insert z (insert y TY)
      have hxTX : x ∉ TX := fun h => (Finset.mem_sdiff.mp (hTsub (Finset.mem_filter.mp h).1)).2 (by simp)
      have hzTX : z ∉ TX := fun h => (Finset.mem_sdiff.mp (hTsub (Finset.mem_filter.mp h).1)).2 (by simp)
      have hzTY : z ∉ TY := fun h => (Finset.mem_sdiff.mp (hTsub (Finset.mem_sdiff.mp h).1)).2 (by simp)
      have hyTY : y ∉ TY := fun h => (Finset.mem_sdiff.mp (hTsub (Finset.mem_sdiff.mp h).1)).2 (by simp)
      have hPX_card : PX.card = TX.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hxz, hxTX]), Finset.card_insert_of_notMem hzTX]
      have hPY_card : PY.card = TY.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hyz.symm, hzTY]), Finset.card_insert_of_notMem hyTY]
      have hPX_sub : PX ⊆ X := Finset.insert_subset hxX (Finset.insert_subset hzX (fun v hv => (Finset.mem_filter.mp hv).2))
      have hPY_sub : PY ⊆ Y := Finset.insert_subset hzY (Finset.insert_subset hyY hTY_sub_Y)
      obtain ⟨l1, hl1_len, hl1_nd, hl1_mem, hl1_ch, hl1_ne, hl1_h, hl1_l⟩ := hop_path hH2
        (Finset.disjoint_of_subset_left (hPX_sub.trans hX_sub) hAO'_disj.symm)
        (fun v hv => hX_deg v (hPX_sub hv))
        (hop_mono (by omega : 3 ≤ k + 1) hhopA_2d hhopA_k (by omega) (by omega))
        (Finset.mem_insert_self x _) (Finset.mem_insert_of_mem (Finset.mem_insert_self z _)) hxz
      obtain ⟨l2, hl2_len, hl2_nd, hl2_mem, hl2_ch, hl2_ne, hl2_h, hl2_l⟩ := hop_path hH2
        (Finset.disjoint_of_subset_left (hPY_sub.trans hY_sub) hBO'_disj.symm)
        (fun v hv => hY_deg v (hPY_sub hv))
        (hop_mono (by omega : 3 ≤ k + 1) hhopB_2d hhopB_k (by omega) (by omega))
        (Finset.mem_insert_self z _) (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)) hyz.symm
      -- Splice `l1` (`x -> z`) and `l2.tail` (`after z -> y`)!
      cases hl2eq : l2 with
      | nil => exact False.elim (hl2_ne hl2eq)
      | cons z' l2t =>
        have hz'eq : z' = z := by simpa [hl2eq] using hl2_h
        subst z'
        have hl2t_ne : l2t ≠ [] := by intro h; simp [hl2eq, h, hPY_card] at hl2_len; omega
        have hl2t_nd : l2t.Nodup := (List.nodup_cons.mp (hl2eq ▸ hl2_nd)).2
        have hz_not_l2t : z ∉ l2t := (List.nodup_cons.mp (hl2eq ▸ hl2_nd)).1
        have hl2t_ch : l2t.IsChain G.Adj := (List.isChain_cons.mp (hl2eq ▸ hl2_ch)).2
        have hz_adj_head : G.Adj z (l2t.head hl2t_ne) := by
          have h1 := (List.isChain_cons.mp (hl2eq ▸ hl2_ch)).1
          exact h1 (l2t.head hl2t_ne) (List.head?_eq_some_head hl2t_ne)
        have hl2t_last : l2t.getLast hl2t_ne = y := by
          simpa [hl2eq, List.getLast_cons hl2t_ne] using hl2_l
        have hdisj_l1_l2t : ∀ a ∈ l1, ∀ b ∈ l2t, a ≠ b := by
          intro a ha b hb heq; subst heq
          have ha1 := hl1_mem a ha
          have hb2 := hl2_mem a (hl2eq ▸ List.mem_cons_of_mem z hb)
          rcases Finset.mem_union.mp ha1 with haPX | haA <;> rcases Finset.mem_union.mp hb2 with hbPY | hbB
          · rcases Finset.mem_insert.mp haPX with rfl | ha'
            · rcases Finset.mem_insert.mp hbPY with h | hb'
              · exact hxz h
              · rcases Finset.mem_insert.mp hb' with h | h
                · exact hxy_ne h
                · exact (Finset.mem_sdiff.mp (hTsub (Finset.mem_sdiff.mp h).1)).2 (by simp)
            · rcases Finset.mem_insert.mp ha' with rfl | haTX
              · exact hz_not_l2t hb
              · rcases Finset.mem_insert.mp hbPY with rfl | hb'
                · exact hzTX haTX
                · rcases Finset.mem_insert.mp hb' with rfl | hbTY
                  · exact (Finset.mem_sdiff.mp (hTsub (Finset.mem_filter.mp haTX).1)).2 (by simp)
                  · exact Finset.disjoint_left.mp hTX_TY_disj haTX hbTY
          · exact Finset.disjoint_left.mp hBO'_disj hbB (hX_sub (hPX_sub haPX))
          · exact Finset.disjoint_left.mp hAO'_disj haA (hY_sub (hPY_sub hbPY))
          · exact Finset.disjoint_left.mp hAB_disj haA hbB
        have hl2t_len : l2t.length = 2 * PY.card - 2 := by
          have : (z :: l2t).length = 2 * PY.card - 1 := hl2eq ▸ hl2_len
          simp at this; omega
        refine hnoG (cycle_of_list (by omega) (l1 ++ l2t) (by simp [hl1_len, hl2t_len]; omega) ?_ ?_ ?_)
        · rw [List.nodup_append]; exact ⟨hl1_nd, hl2t_nd, hdisj_l1_l2t⟩
        · exact isChain_append_of_ne_nil hl1_ne hl2t_ne hl1_ch hl2t_ch (by rw [hl1_l]; exact hz_adj_head)
        · rw [List.getLast_append_of_ne_nil _ hl2t_ne, List.head_append_of_ne_nil hl1_ne, hl2t_last, hl1_h]
          exact hxy.symm
    -- Now either both `|X|, |Y| ≥ k + 1`, or one is `≤ k` and we use `E_Y` or `E_X`!
    have hfin_XY : (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) → False := by
      intro hXG hYG
      apply hkill_O'
      intro u hu v hv
      have hu' := Finset.mem_union.mp (hXY_un.symm ▸ hu)
      have hv' := Finset.mem_union.mp (hXY_un.symm ▸ hv)
      rcases hu' with huX | huY <;> rcases hv' with hvX | hvY
      · exact hXG u huX v hvX
      · by_cases hvX : v ∈ X
        · exact hXG u huX v hvX
        · by_cases huY : u ∈ Y
          · exact hYG u huY v hvY
          · exact hno_cross u (Finset.mem_sdiff.mpr ⟨huX, huY⟩) v (Finset.mem_sdiff.mpr ⟨hvY, hvX⟩)
      · by_cases huX : u ∈ X
        · exact hXG u huX v hvX
        · by_cases hvY : v ∈ Y
          · exact hYG u huY v hvY
          · exact fun h => hno_cross v (Finset.mem_sdiff.mpr ⟨hvX, hvY⟩) u (Finset.mem_sdiff.mpr ⟨huY, huX⟩) h.symm
      · exact hYG u huY v hvY
    by_cases hXk : k + 1 ≤ X.card
    · by_cases hYk : k + 1 ≤ Y.card
      · exact hfin_XY (hGind_A X hX_sub hXk hX_deg) (hGind_B Y hY_sub hYk hY_deg)
      · have hX1_card : 3 * k + 1 ≤ X1.card := by
          have : O'.card ≤ X1.card + Y.card := by
            have hsub : O' ⊆ X1 ∪ Y := by
              intro v hv; rcases Finset.mem_union.mp (hXY_un.symm ▸ hv) with hX | hY
              · by_cases h : v ∈ Y; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX, h⟩)
              · exact Finset.mem_union_right _ hY
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
        have hXG := hGind_A X hX_sub hXk hX_deg
        have hEX_card : k + 1 ≤ EX.card := by
          have := hEX_ge (fun u hu v hv => hXG u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1); omega
        have hYEX_G : ∀ u ∈ Y ∪ EX, ∀ v ∈ Y ∪ EX, ¬ G.Adj u v := by
          refine hGind_B (Y ∪ EX) (Finset.union_subset hY_sub (fun v hv => hX_sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1))
            (hEX_card.trans (Finset.card_le_card Finset.subset_union_right)) (fun p hp => ?_)
          rcases Finset.mem_union.mp hp with hpY | hpE
          · exact hY_deg p hpY
          · exact hdegB_E p (hX_sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpE).1).1) (Finset.mem_filter.mp hpE).2
        exact hfin_XY hXG (fun u hu v hv => hYEX_G u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv))
    · have hY1_card : 3 * k + 1 ≤ Y1.card := by
        have : O'.card ≤ X.card + Y1.card := by
          have hsub : O' ⊆ X ∪ Y1 := by
            intro v hv; rcases Finset.mem_union.mp (hXY_un.symm ▸ hv) with hX | hY
            · exact Finset.mem_union_left _ hX
            · by_cases h : v ∈ X; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hY, h⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        omega
      have hYk : k + 1 ≤ Y.card := (by omega : k + 1 ≤ Y1.card).trans (Finset.card_le_card Finset.sdiff_subset)
      have hYG := hGind_B Y hY_sub hYk hY_deg
      have hEY_card : k + 1 ≤ EY.card := by
        have := hEY_ge (fun u hu v hv => hYG u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1); omega
      have hXEY_G : ∀ u ∈ X ∪ EY, ∀ v ∈ X ∪ EY, ¬ G.Adj u v := by
        refine hGind_A (X ∪ EY) (Finset.union_subset hX_sub (fun v hv => hY_sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1))
          (hEY_card.trans (Finset.card_le_card Finset.subset_union_right)) (fun p hp => ?_)
        rcases Finset.mem_union.mp hp with hpX | hpE
        · exact hX_deg p hpX
        · exact hdegA_E p (hY_sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpE).1).1) (Finset.mem_filter.mp hpE).2
      exact hfin_XY (fun u hu v hv => hXEY_G u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)) hYG
  · -- Case II (`Z = ∅`): `O' = X1 ⊔ Y1`, WLOG `|X1| ≥ 2*k + 1`!
    have hZempty : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hZ)
    have hX1_eq : X1 = X := Finset.sdiff_eq_self_of_disjoint hZempty
    have hY1_eq : Y1 = Y := Finset.sdiff_eq_self_of_disjoint hZempty.symm
    have hXY_card : X1.card + Y1.card = O'.card := by
      rw [hX1_eq, hY1_eq, ← Finset.card_union_of_disjoint hZempty, hXY_un]
    -- Helper for the symmetric `2*k + 1 ≤ big.card` branch
    have hcase2 : ∀ (A0 B0 Big Small EBig : Finset (Fin N)) (d0 d1 : ℕ),
        Disjoint A0 B0 → Disjoint A0 O' → Disjoint B0 O' →
        Disjoint Big Small → Big ∪ Small = O' → 2 * k + 1 ≤ Big.card →
        EBig ⊆ Big → Big.card ≤ EBig.card + 2 * k →
        (∀ x ∈ Big, d0 - 1 ≤ (A0.filter (G.Adj x)).card) →
        (∀ y ∈ Small ∪ EBig, d1 - 1 ≤ (B0.filter (G.Adj y)).card) →
        (A0.card + 2 ≤ 2 * (d0 - 1) ∧ A0.card + 2 + k * (k + 1) < k * ((d0 - 1) + 2) + (k + 1)) →
        (B0.card + 2 ≤ 2 * (d1 - 1) ∧ B0.card + 2 + k * (k + 1) < k * ((d1 - 1) + 2) + (k + 1)) →
        (∀ u ∈ Big, ∀ v ∈ Big, ¬ G.Adj u v) → False := by
      intro A0 B0 Big Small EBig d0 d1 hAB0 hAO0 hBO0 hBSdisj hBSun hBig2k hEsub hEge hdeg0 hdeg1 hhop0 hhop1 hBigG
      have hBig_sub : Big ⊆ O' := hBSun ▸ Finset.subset_union_left
      have hSmall_sub : Small ⊆ O' := hBSun ▸ Finset.subset_union_right
      let Ystar := Small ∪ EBig
      have hYstar_sub : Ystar ⊆ O' := Finset.union_subset hSmall_sub (hEsub.trans hBig_sub)
      have hYstar_card : k + 1 ≤ Ystar.card := by
        by_contra hlt; push Not at hlt
        have hlt' : (Small ∪ EBig).card < k + 1 := hlt
        have hSm_le : Small.card ≤ k := (Finset.card_le_card (Finset.subset_union_left (s₁ := Small) (s₂ := EBig))).trans (by omega)
        have hE_le : EBig.card ≤ k := (Finset.card_le_card (Finset.subset_union_right (s₁ := Small) (s₂ := EBig))).trans (by omega)
        have hsum := Finset.card_union_of_disjoint hBSdisj; rw [hBSun] at hsum; omega
      -- `Ystar` is Green-independent (hence `Small` is Green-independent)!
      have hYstar_G : ∀ u ∈ Ystar, ∀ v ∈ Ystar, ¬ G.Adj u v := by
        intro u hu v hv huv
        have huv_ne : u ≠ v := G.ne_of_adj huv
        have hrem : k - 1 ≤ (Ystar \ {u, v}).card := by
          rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)),
            Finset.card_pair huv_ne]; omega
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
        let Q := insert u (insert v T)
        have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
        have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hQcard : Q.card = k + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [huv_ne, huT]), Finset.card_insert_of_notMem hvT, hTcard]; omega
        have hQsub : Q ⊆ Ystar := Finset.insert_subset hu (Finset.insert_subset hv (hTsub.trans Finset.sdiff_subset))
        obtain ⟨l, hlen, hnd, _, hch, hne, hh, hl⟩ := hop_path hH2
          (Finset.disjoint_of_subset_left (hQsub.trans hYstar_sub) hBO0.symm)
          (fun x hx => hdeg1 x (hQsub hx))
          (Or.inr ⟨by omega, hhop1.1, by simpa [hQcard] using hhop1.2⟩)
          (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) huv_ne
        exact hnoG (cycle_of_list (by omega) l (by omega) hnd hch (by rw [hl, hh]; exact huv.symm))
      -- No Green edge between `Big` and `Small`!
      have hno_BS : ∀ x ∈ Big, ∀ y ∈ Small, ¬ G.Adj x y := by
        intro x hx y hy hxy
        by_cases hxE : x ∈ EBig
        · exact hYstar_G x (Finset.mem_union_right _ hxE) y (Finset.mem_union_left _ hy) hxy
        · -- Pick `w ∈ EBig` (so `w ≠ x`), build length `2k - 2` path from `x` to `w` on `(Big, A0)` and close via `b1 ∈ B0`!
          obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by omega : 0 < EBig.card)
          have hwx : w ≠ x := fun h => hxE (h ▸ hwE)
          have hwBig : w ∈ Big := hEsub hwE
          have hrem : k - 2 ≤ (Big \ {x, w}).card := by
            rw [Finset.card_sdiff_of_subset (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hwBig)),
              Finset.card_pair hwx.symm]; omega
          obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
          let Q := insert x (insert w T)
          have hxT : x ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
          have hwT : w ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hQcard : Q.card = k := by
            rw [Finset.card_insert_of_notMem (by simp [hwx.symm, hxT]), Finset.card_insert_of_notMem hwT, hTcard]; omega
          have hQsub : Q ⊆ Big := Finset.insert_subset hx (Finset.insert_subset hwBig (hTsub.trans Finset.sdiff_subset))
          obtain ⟨l, hlen, hnd, hmem, hch, hne, hh, hl⟩ := hop_path hH2
            (Finset.disjoint_of_subset_left (hQsub.trans hBig_sub) hAO0.symm)
            (fun v hv => hdeg0 v (hQsub hv))
            (hop_mono (by omega : 3 ≤ k + 1) hhop0.1 hhop0.2 (by rw [hQcard]; omega) (by rw [hQcard]; omega))
            (Finset.mem_insert_self x _) (Finset.mem_insert_of_mem (Finset.mem_insert_self w _)) hwx.symm
          -- Common Green neighbour `b1 ∈ B0` of `w` and `y`!
          have hcomm : 0 < ((B0.filter (G.Adj w)) ∩ (B0.filter (G.Adj y))).card := by
            have h1 := hdeg1 w (Finset.mem_union_right _ hwE)
            have h2 := hdeg1 y (Finset.mem_union_left _ hy)
            have hu := Finset.card_union_add_card_inter (B0.filter (G.Adj w)) (B0.filter (G.Adj y))
            have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj w) B0) (Finset.filter_subset (G.Adj y) B0))
            omega
          obtain ⟨b1, hb1⟩ := Finset.card_pos.mp hcomm
          have hb1B0 : b1 ∈ B0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).1
          have hwb1 : G.Adj w b1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).2
          have hyb1 : G.Adj y b1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).2).2
          have hb1_ne_y : b1 ≠ y := fun h => Finset.disjoint_left.mp hBO0 hb1B0 (h ▸ hSmall_sub hy)
          refine hnoG (cycle_of_list (by omega) (l ++ [b1, y]) (by simp [hlen]; omega) ?_ ?_ ?_)
          · rw [List.nodup_append]
            refine ⟨hnd, by simp [hb1_ne_y], fun a ha b hb heq => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · rcases Finset.mem_union.mp (hmem a ha) with haQ | haA
              · exact Finset.disjoint_left.mp hBO0 hb1B0 (heq ▸ hBig_sub (hQsub haQ))
              · exact Finset.disjoint_left.mp hAB0 haA (heq ▸ hb1B0)
            · rcases Finset.mem_union.mp (hmem a ha) with haQ | haA
              · exact Finset.disjoint_left.mp hBSdisj (hQsub haQ) (heq ▸ hy)
              · exact Finset.disjoint_left.mp hAO0 haA (heq ▸ hSmall_sub hy)
          · refine isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch (by simp [List.isChain_cons_cons, hyb1.symm]) ?_
            rw [hl, List.head_cons]; exact hwb1
          · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head_append_of_ne_nil hne, hh]
            simp [hxy.symm]
      apply hkill_O'; intro u hu v hv
      rcases Finset.mem_union.mp (hBSun.symm ▸ hu) with huB | huS <;>
        rcases Finset.mem_union.mp (hBSun.symm ▸ hv) with hvB | hvS
      · exact hBigG u huB v hvB
      · exact hno_BS u huB v hvS
      · exact fun h => hno_BS v hvB u huS h.symm
      · exact hYstar_G u (Finset.mem_union_left _ huS) v (Finset.mem_union_left _ hvS)
    by_cases hbigX : 2 * k + 1 ≤ X1.card
    · have hX1G : ∀ u ∈ X1, ∀ v ∈ X1, ¬ G.Adj u v :=
        hGind_A X1 (hX1_eq ▸ hX_sub) (by omega) (fun p hp => hX_deg p (hX1_eq ▸ hp))
      exact hcase2 A_ B_ X1 Y1 EX dA dB hAB_disj hAO'_disj hBO'_disj
        (hX1_eq ▸ hY1_eq ▸ hZempty) (by rw [hX1_eq, hY1_eq, hXY_un]) hbigX
        (Finset.filter_subset _ _) (hEX_ge hX1G) (fun x hx => hX_deg x (hX1_eq ▸ hx))
        (fun y hy => by
          rcases Finset.mem_union.mp hy with hY | hE
          · exact hY_deg y (hY1_eq ▸ hY)
          · exact hdegB_E y (hX_sub (hX1_eq ▸ (Finset.mem_filter.mp hE).1)) (Finset.mem_filter.mp hE).2)
        ⟨hhopA_2d, hhopA_k⟩ ⟨hhopB_2d, hhopB_k⟩ hX1G
    · have hbigY : 2 * k + 1 ≤ Y1.card := by omega
      have hY1G : ∀ u ∈ Y1, ∀ v ∈ Y1, ¬ G.Adj u v :=
        hGind_B Y1 (hY1_eq ▸ hY_sub) (by omega) (fun p hp => hY_deg p (hY1_eq ▸ hp))
      exact hcase2 B_ A_ Y1 X1 EY dB dA hAB_disj.symm hBO'_disj hAO'_disj
        (hX1_eq ▸ hY1_eq ▸ hZempty.symm) (by rw [hX1_eq, hY1_eq, Finset.union_comm, hXY_un]) hbigY
        (Finset.filter_subset _ _) (hEY_ge hY1G) (fun y hy => hY_deg y (hY1_eq ▸ hy))
        (fun x hx => by
          rcases Finset.mem_union.mp hx with hX | hE
          · exact hX_deg x (hX1_eq ▸ hX)
          · exact hdegA_E x (hY_sub (hY1_eq ▸ (Finset.mem_filter.mp hE).1)) (Finset.mem_filter.mp hE).2)
        ⟨hhopB_2d, hhopB_k⟩ ⟨hhopA_2d, hhopA_k⟩ hY1G

/-- Universal Lemma A + B combined: in any `C_{2k+1}`-free 3-colouring of `K_{8k+1}` (`k ≥ 5`),
every colour class has independence number at most `4*k - 2`! -/

lemma univ_lemma_A
    (hH1 : ∀ k : ℕ, k = 4 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ))
    (hH2 : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)), Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ, (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    {k : ℕ} (hk4 : k = 4)
    {R B G : SimpleGraph (Fin (8 * k + 1))}
    (hcov : ∀ u v : Fin (8 * k + 1), u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisjRB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v))
    (hdisjRG : ∀ u v, ¬ (R.Adj u v ∧ G.Adj u v))
    (hdisjBG : ∀ u v, ¬ (B.Adj u v ∧ G.Adj u v))
    (hnoR : ¬ (cycleGraph (2 * k + 1) ⊑ R))
    (hnoB : ¬ (cycleGraph (2 * k + 1) ⊑ B))
    (hnoG : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    {S : Finset (Fin (8 * k + 1))} (hSG : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    S.card ≤ 4 * k - 1 := by
  by_contra hgt; push Not at hgt
  -- First rule out `S.card ≥ 4*k + 1` via `ramsey_odd_cycle`!
  have hSle : S.card ≤ 4 * k := by
    by_contra h41; push Not at h41
    exact ramsey_odd_cycle hH1 hk4 h41
      (fun u hu v hv hne => (hcov u v hne).imp_right (fun h => h.resolve_right (hSG u hu v hv)))
      (fun u _ v _ => hdisjRB u v) hnoR hnoB
  -- Helper for one colour orientation of `lemma_1_1` (`A_f, B_f` are `P`-cliques, `A⁻ × B⁻` is `Q`)
  have hkill : ∀ (P Q : SimpleGraph (Fin (8 * k + 1))),
      (∀ u v, u ≠ v → P.Adj u v ∨ Q.Adj u v ∨ G.Adj u v) →
      (∀ u v, ¬ (P.Adj u v ∧ Q.Adj u v)) →
      (∀ u v, ¬ (P.Adj u v ∧ G.Adj u v)) →
      (∀ u v, ¬ (Q.Adj u v ∧ G.Adj u v)) →
      ¬ (cycleGraph (2 * k + 1) ⊑ P) → ¬ (cycleGraph (2 * k + 1) ⊑ Q) →
      ∀ (A_f B_f : Finset (Fin (8 * k + 1))) (b0 : Fin (8 * k + 1)),
        b0 ∈ S → Disjoint A_f B_f → A_f ∪ B_f = S → A_f.card ≤ B_f.card → B_f.card ≤ 2 * k →
        (B_f.card = 2 * k → b0 ∈ B_f) →
        (∀ u ∈ A_f, ∀ v ∈ A_f, u ≠ v → P.Adj u v) →
        (∀ u ∈ B_f, ∀ v ∈ B_f, u ≠ v → P.Adj u v) →
        (∀ u ∈ A_f.erase b0, ∀ v ∈ B_f.erase b0, Q.Adj u v) → False := by
    intro P Q hcov' hdPQ hdPG hdQG hnoP hnoQ A_f B_f b0 _ hdAB hunAB hABle hBle hb0B hPA hPB hQAB
    have hsum : A_f.card + B_f.card = S.card := by rw [← Finset.card_union_of_disjoint hdAB, hunAB]
    have hBf_eq : B_f.card = 2 * k := by omega
    have hb0_inB : b0 ∈ B_f := hb0B hBf_eq
    have hb0_notA : b0 ∉ A_f := Finset.disjoint_right.mp hdAB hb0_inB
    let A_ := A_f
    let B_ := B_f.erase b0
    have hA_eq : A_f.erase b0 = A_ := Finset.erase_eq_of_notMem hb0_notA
    have hAB_Q : ∀ a ∈ A_, ∀ b ∈ B_, Q.Adj a b := fun a ha b hb => hQAB a (hA_eq.symm ▸ ha) b hb
    have hB_card : B_.card = 2 * k - 1 := by rw [Finset.card_erase_of_mem hb0_inB, hBf_eq]
    let O := Finset.univ \ S
    have hO_card : O.card = 8 * k + 1 - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hB_O_disj : Disjoint B_f O := Finset.disjoint_of_subset_left (hunAB ▸ Finset.subset_union_right) Finset.disjoint_sdiff
    have hA_O_disj : Disjoint A_f O := Finset.disjoint_of_subset_left (hunAB ▸ Finset.subset_union_left) Finset.disjoint_sdiff
    -- On `B_f` (`size 2*k`, `d = 0`), Lemma 1.2(1) gives `r_{B_f}(v) ≤ 1` for ALL `v ∈ O`!
    have hJB : (O.filter (fun x => 0 + 2 ≤ (B_f.filter (P.Adj x)).card)).card ≤ 0 :=
      lemma_1_2 (by omega) (by omega) hnoP hB_O_disj (by omega) hPB
    have hPB_le1 : ∀ v ∈ O, (B_.filter (P.Adj v)).card ≤ 1 := by
      intro v hv
      have hle : (B_.filter (P.Adj v)).card ≤ (B_f.filter (P.Adj v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      by_contra h2; push Not at h2
      have hpos : 0 < (O.filter (fun x => 0 + 2 ≤ (B_f.filter (P.Adj x)).card)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, by omega⟩⟩
      omega
    -- Split on `S.card = 4*k` (`Lemma A`, `A_ = K_{2k}`) vs `S.card = 4*k - 1` (`Lemma B`, `A_ = K_{2k-1}`)!
    have h4k : S.card = 4 * k := by omega
    have hAf_eq : A_f.card = 2 * k := by omega
    have hA_card : A_.card = 2 * k := hAf_eq
    have hJA : (O.filter (fun x => 0 + 2 ≤ (A_f.filter (P.Adj x)).card)).card ≤ 0 :=
      lemma_1_2 (by omega) (by omega) hnoP hA_O_disj (by omega) hPA
    have hPA_le1 : ∀ v ∈ O, (A_.filter (P.Adj v)).card ≤ 1 := by
      intro v hv; by_contra h2; push Not at h2
      change 1 < (A_f.filter (P.Adj v)).card at h2
      have hpos : 0 < (O.filter (fun x => 0 + 2 ≤ (A_f.filter (P.Adj x)).card)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, by omega⟩⟩
      omega
    refine lemma_1_4 hH1 hH2 hk4 hcov' hdPQ hdPG hdQG hnoP hnoQ hnoG
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdAB) hA_O_disj
      (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hB_O_disj)
      (by rw [hA_card]; omega) (by rw [hB_card]; omega) hAB_Q (by rw [hO_card]; omega)
      (dA := 2 * k - 1) (dB := 2 * k - 2) (by omega) (by omega)
      ?_ ?_ ?_ ?_ (by rw [hA_card]; omega) ?_ (by rw [hB_card]; omega) ?_
    · intro x hx hnoQ'
      have hsub : A_ ⊆ A_.filter (P.Adj x) ∪ A_.filter (G.Adj x) := by
        intro a ha; have hne : x ≠ a := fun h => Finset.disjoint_left.mp hA_O_disj (h ▸ ha) hx
        rcases (hcov' x a hne) with hP | hQ | hG
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hP⟩)
        · exact False.elim (hnoQ' a ha hQ)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hG⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); have hpa := hPA_le1 x hx
      rw [hA_card] at hle; dsimp only [A_] at hle hpa; omega
    · intro e he hQ1
      have hsub : A_ ⊆ A_.filter (P.Adj e) ∪ A_.filter (Q.Adj e) ∪ A_.filter (G.Adj e) := by
        intro a ha; have hne : e ≠ a := fun h => Finset.disjoint_left.mp hA_O_disj (h ▸ ha) he
        rcases (hcov' e a hne) with hP | hQ | hG
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hP⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hQ⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hG⟩)
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hpa := hPA_le1 e he; rw [hA_card] at hle; dsimp only [A_] at hle hpa; omega
    · intro y hy hnoQ'
      have hsub : B_ ⊆ B_.filter (P.Adj y) ∪ B_.filter (G.Adj y) := by
        intro b hb; have hne : y ≠ b := fun h => Finset.disjoint_left.mp hB_O_disj (Finset.mem_of_mem_erase (h ▸ hb)) hy
        rcases (hcov' y b hne) with hP | hQ | hG
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hP⟩)
        · exact False.elim (hnoQ' b hb hQ)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hG⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); have hpb := hPB_le1 y hy
      rw [hB_card] at hle; dsimp only [B_] at hle hpb; omega
    · intro e he hQ1
      have hsub : B_ ⊆ B_.filter (P.Adj e) ∪ B_.filter (Q.Adj e) ∪ B_.filter (G.Adj e) := by
        intro b hb; have hne : e ≠ b := fun h => Finset.disjoint_left.mp hB_O_disj (Finset.mem_of_mem_erase (h ▸ hb)) he
        rcases (hcov' e b hne) with hP | hQ | hG
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hP⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hQ⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hG⟩)
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hpb := hPB_le1 e he; rw [hB_card] at hle; dsimp only [B_] at hle hpb; omega
    · rw [hA_card]; subst hk4; omega
    · rw [hB_card]; subst hk4; omega
  rcases lemma_1_1 hH1 hk4 (by omega) hSle
      (fun u hu v hv hne => (hcov u v hne).imp_right (fun h => h.resolve_right (hSG u hu v hv)))
      (fun u _ v _ => hdisjRB u v) hnoR hnoB with
    ⟨A_f, B_f, b0, hb0, hd, hun, hAB, hB, hb2k, _, h1, h2, h3⟩ |
    ⟨A_f, B_f, b0, hb0, hd, hun, hAB, hB, hb2k, _, h1, h2, h3⟩
  · exact hkill R B hcov hdisjRB hdisjRG hdisjBG hnoR hnoB A_f B_f b0 hb0 hd hun hAB hB hb2k h1 h2 h3
  · exact hkill B R (fun u v hne => by rcases hcov u v hne with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      (fun u v h => hdisjRB u v h.symm) hdisjBG hdisjRG hnoB hnoR A_f B_f b0 hb0 hd hun hAB hB hb2k h1 h2 h3

set_option maxHeartbeats 1200000 in
/-- Downward step for `k = 4, s ∈ {14, 15}` when `B_f.card = 8` (`(7, 8)` or `(6, 8)`). -/
lemma downward_step_bf8
    (hH1 : ∀ k : ℕ, k = 4 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ))
    (hH2 : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)), Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ, (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    {k s : ℕ} (hk4 : k = 4) (hslo : 14 ≤ s) (hshi : s ≤ 15)
    {P Q G : SimpleGraph (Fin (8 * k + 1))}
    (hcov' : ∀ u v : Fin (8 * k + 1), u ≠ v → P.Adj u v ∨ Q.Adj u v ∨ G.Adj u v)
    (hdPQ : ∀ u v, ¬ (P.Adj u v ∧ Q.Adj u v))
    (hdPG : ∀ u v, ¬ (P.Adj u v ∧ G.Adj u v))
    (_hdQG : ∀ u v, ¬ (Q.Adj u v ∧ G.Adj u v))
    (hnoP : ¬ (cycleGraph (2 * k + 1) ⊑ P))
    (hnoQ : ¬ (cycleGraph (2 * k + 1) ⊑ Q))
    (hnoG : ¬ (cycleGraph (2 * k + 1) ⊑ G))
    (hHB_Q : ∀ T : Finset (Fin (8 * k + 1)), (∀ u ∈ T, ∀ v ∈ T, ¬ Q.Adj u v) → T.card ≤ s)
    (hHB_G : ∀ T : Finset (Fin (8 * k + 1)), (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) → T.card ≤ s)
    {S : Finset (Fin (8 * k + 1))} (hScard : S.card = s)
    (hSG : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    {A_f B_f : Finset (Fin (8 * k + 1))} {b0 : Fin (8 * k + 1)}
    (hb0S : b0 ∈ S) (hdAB : Disjoint A_f B_f) (hunAB : A_f ∪ B_f = S)
    (hABle : A_f.card ≤ B_f.card) (hBle : B_f.card ≤ 2 * k)
    (hbf_eq : B_f.card = 2 * k)
    (hb0_2k : B_f.card = 2 * k → b0 ∈ B_f)
    (hb0_eq : A_f.card = B_f.card → B_f.card < 2 * k → b0 ∈ A_f)
    (hPA : ∀ u ∈ A_f, ∀ v ∈ A_f, u ≠ v → P.Adj u v)
    (hPB : ∀ u ∈ B_f, ∀ v ∈ B_f, u ≠ v → P.Adj u v)
    (hQAB : ∀ u ∈ A_f.erase b0, ∀ v ∈ B_f.erase b0, Q.Adj u v) : False := by
  set af := A_f.card
  set bf := B_f.card
  have hsum_f : af + bf = s := by rw [← Finset.card_union_of_disjoint hdAB, hunAB, hScard]
  set d1 := 2 * k - af
  set d2 := 2 * k - bf
  set eA : ℕ := if b0 ∈ A_f then 1 else 0
  set eB : ℕ := if b0 ∈ B_f then 1 else 0
  have he_sum : eA + eB = 1 := by
    have hb0_un : b0 ∈ A_f ∪ B_f := hunAB ▸ hb0S
    rcases Finset.mem_union.mp hb0_un with hA | hB
    · have hnotB : b0 ∉ B_f := Finset.disjoint_left.mp hdAB hA
      simp [eA, eB, hA, hnotB]
    · have hnotA : b0 ∉ A_f := Finset.disjoint_right.mp hdAB hB
      simp [eA, eB, hB, hnotA]
  have heA_2k : bf = 2 * k → eA = 0 := fun h => by
    have hB : b0 ∈ B_f := hb0_2k h
    have hnotA : b0 ∉ A_f := Finset.disjoint_right.mp hdAB hB
    simp [eA, hnotA]
  have heB_eq : af = bf → eB = 0 := fun h => by
    have hlt : bf < 2 * k := by omega
    have hA : b0 ∈ A_f := hb0_eq h hlt
    have hnotB : b0 ∉ B_f := Finset.disjoint_left.mp hdAB hA
    simp [eB, hnotB]
  let A_ := A_f.erase b0
  let B_ := B_f.erase b0
  set am := A_.card
  set bm := B_.card
  have ham_eq : am = af - eA := by
    dsimp only [am, A_, eA]; split_ifs with h
    · exact Finset.card_erase_of_mem h
    · rw [Finset.erase_eq_of_notMem h]; omega
  have hbm_eq : bm = bf - eB := by
    dsimp only [bm, B_, eB]; split_ifs with h
    · exact Finset.card_erase_of_mem h
    · rw [Finset.erase_eq_of_notMem h]; omega
  have ham_ge : k + 2 ≤ am := by
    by_cases h2k : bf = 2 * k
    · have := heA_2k h2k; omega
    · omega
  have hbm_ge : k + 2 ≤ bm := by omega
  have hdAB_ : Disjoint A_ B_ := hdAB.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have ⟨hL13_1, hL13_2A⟩ := lemma_1_3 (by omega) hnoQ hdAB_ (by omega) (by omega) hQAB
  have ⟨_, hL13_2B⟩ := lemma_1_3 (by omega) hnoQ hdAB_.symm (by omega) (by omega) (fun b hb a ha => (hQAB a ha b hb).symm)
  let O := Finset.univ \ S
  have hO_card : O.card = 8 * k + 1 - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
  have hS_O_disj : Disjoint S O := Finset.disjoint_sdiff
  have hAf_O_disj : Disjoint A_f O := Finset.disjoint_of_subset_left (hunAB ▸ Finset.subset_union_left) hS_O_disj
  have hBf_O_disj : Disjoint B_f O := Finset.disjoint_of_subset_left (hunAB ▸ Finset.subset_union_right) hS_O_disj
  have hA_O_disj : Disjoint A_ O := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hAf_O_disj
  have hB_O_disj : Disjoint B_ O := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hBf_O_disj
  let JBf := O.filter (fun v => d2 + 2 ≤ (B_f.filter (P.Adj v)).card)
  let JAf := O.filter (fun v => d1 + 2 ≤ (A_f.filter (P.Adj v)).card)
  have hJBf_le : JBf.card ≤ d2 := lemma_1_2 (by omega) (by omega) hnoP hBf_O_disj (by omega) hPB
  have hJAf_le : JAf.card ≤ d1 := lemma_1_2 (by omega) (by omega) hnoP hAf_O_disj (by omega) hPA
  let O1 := O \ JBf
  have hO1_sub : O1 ⊆ O := Finset.sdiff_subset
  have hO1_card : 8 * k + 1 - s - d2 ≤ O1.card := by
    have hsub : JBf ⊆ O := Finset.filter_subset _ _
    change 8 * k + 1 - s - d2 ≤ (O \ JBf).card
    rw [Finset.card_sdiff_of_subset hsub]; omega
  let Pi := O1.filter (fun v => (B_.filter (Q.Adj v)).card ≤ 1)
  let D := O1.filter (fun v => 2 ≤ (B_.filter (Q.Adj v)).card)
  have hPiD_disj : Disjoint Pi D := by
    refine Finset.disjoint_left.mpr (fun v h1 h2 => ?_)
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
  have hPiD_un : Pi ∪ D = O1 := by
    ext v; simp only [Finset.mem_union, Pi, D, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; by_cases h : (B_.filter (Q.Adj v)).card ≤ 1
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, by omega⟩
  have hPi_sub : Pi ⊆ O1 := Finset.filter_subset _ _
  have hD_sub : D ⊆ O1 := Finset.filter_subset _ _
  have hPiD_card : Pi.card + D.card = O1.card := by rw [← Finset.card_union_of_disjoint hPiD_disj, hPiD_un]
  -- Step 2: Claim 2.1 — hop-spanning on `(k + 1, bm, g)` where `g = bm - d2 - 2`!
  set g := bm - d2 - 2
  have hPi_gdeg : ∀ v ∈ Pi, g ≤ (B_.filter (G.Adj v)).card := by
    intro v hv
    have hvO1 := (Finset.mem_filter.mp hv).1
    have hvO := hO1_sub hvO1
    have hvQ1 := (Finset.mem_filter.mp hv).2
    have hvP_le : (B_.filter (P.Adj v)).card ≤ d2 + 1 := by
      have hle : (B_.filter (P.Adj v)).card ≤ (B_f.filter (P.Adj v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      by_contra hgt; push Not at hgt
      exact (Finset.mem_sdiff.mp hvO1).2 (Finset.mem_filter.mpr ⟨hvO, by omega⟩)
    have hsub : B_ ⊆ B_.filter (P.Adj v) ∪ B_.filter (Q.Adj v) ∪ B_.filter (G.Adj v) := by
      intro b hb; have hne : v ≠ b := fun h => Finset.disjoint_left.mp hB_O_disj (h ▸ hb) hvO
      rcases hcov' v b hne with hP | hQ | hG
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hP⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hQ⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hG⟩)
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hclaim_2d : bm + 2 ≤ 2 * g := by
    by_cases heq : af = bf
    · have h0 := heB_eq heq; omega
    · omega
  have hclaim_k : bm + 2 + k * (k + 1) < k * (g + 2) + (k + 1) := by
    have h0 := heA_2k hbf_eq
    have hbm7 : bm = 7 := by omega
    have hg5 : g = 5 := by omega
    simp only [hk4, hbm7, hg5]; omega
  -- `A_ ∪ D` is `Q`-independent (by Lemma 1.3(2)), so `|A_ ∪ D| ≤ s` by `hHB_Q`!
  have hAD_Qind : ∀ u ∈ A_ ∪ D, ∀ v ∈ A_ ∪ D, ¬ Q.Adj u v := by
    have hA_noQ : ∀ u ∈ A_, ∀ v ∈ A_, ¬ Q.Adj u v := fun u hu v hv hQ =>
      hdPQ u v ⟨hPA u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) (Q.ne_of_adj hQ), hQ⟩
    have hAD_noQ : ∀ a ∈ A_, ∀ d ∈ D, ¬ Q.Adj a d := by
      intro a ha d hd hQad
      have hdO := hO1_sub (Finset.mem_filter.mp hd).1
      have h2 := (Finset.mem_filter.mp hd).2
      obtain ⟨b, hbf⟩ := Finset.card_pos.mp (by omega : 0 < (B_.filter (Q.Adj d)).card)
      exact hL13_1 d (Finset.disjoint_right.mp hA_O_disj hdO) (Finset.disjoint_right.mp hB_O_disj hdO)
        ⟨⟨a, ha, hQad.symm⟩, ⟨b, (Finset.mem_filter.mp hbf).1, (Finset.mem_filter.mp hbf).2⟩⟩
    have hD_noQ : ∀ d1 ∈ D, ∀ d2 ∈ D, ¬ Q.Adj d1 d2 := by
      intro u hu v hv hQuv
      have huO := hO1_sub (Finset.mem_filter.mp hu).1; have hvO := hO1_sub (Finset.mem_filter.mp hv).1
      have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
      obtain ⟨b1, hb1f⟩ := Finset.card_pos.mp (by omega : 0 < (B_.filter (Q.Adj u)).card)
      have hb1B := (Finset.mem_filter.mp hb1f).1; have hub1 := (Finset.mem_filter.mp hb1f).2
      have h2er : 0 < ((B_.filter (Q.Adj v)).erase b1).card := by
        have := Finset.pred_card_le_card_erase (a := b1) (s := B_.filter (Q.Adj v)); omega
      obtain ⟨b2, hb2f⟩ := Finset.card_pos.mp h2er
      exact hL13_2B u v (Q.ne_of_adj hQuv) (Finset.disjoint_right.mp hB_O_disj huO) (Finset.disjoint_right.mp hA_O_disj huO)
        (Finset.disjoint_right.mp hB_O_disj hvO) (Finset.disjoint_right.mp hA_O_disj hvO)
        hQuv b1 hb1B b2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).1
        (Finset.mem_erase.mp hb2f).1.symm hub1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2f)).2
    intro u hu v hv
    rcases Finset.mem_union.mp hu with huA | huD <;> rcases Finset.mem_union.mp hv with hvA | hvD
    · exact hA_noQ u huA v hvA
    · exact hAD_noQ u huA v hvD
    · exact fun h => hAD_noQ v hvA u huD h.symm
    · exact hD_noQ u huD v hvD
  have hAD_disj : Disjoint A_ D := Finset.disjoint_of_subset_right (hD_sub.trans hO1_sub) hA_O_disj
  have hAD_card : (A_ ∪ D).card = am + D.card := Finset.card_union_of_disjoint hAD_disj
  have hAD_le_s : am + D.card ≤ s := by rw [← hAD_card]; exact hHB_Q (A_ ∪ D) hAD_Qind
  have hPi_ge : 2 * k + 2 ≤ Pi.card := by have := heA_2k hbf_eq; omega
  -- `Pi` is Green-independent (since `|Pi| ≥ 2*k + 2 ≥ k + 1` and `(k + 1, bm, g)` is hop-spanning)!
  have hPi_Gind : ∀ u ∈ Pi, ∀ v ∈ Pi, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hrem : k - 1 ≤ (Pi \ {u, v}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)),
        Finset.card_pair huv_ne]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let X := insert u (insert v T)
    have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
    have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hXcard : X.card = k + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, huT]), Finset.card_insert_of_notMem hvT, hTcard]; omega
    have hXsub : X ⊆ Pi := Finset.insert_subset hu (Finset.insert_subset hv (hTsub.trans Finset.sdiff_subset))
    obtain ⟨l, hlen, hnd, _, hch, hne, hh, hl⟩ := hop_path hH2
      (Finset.disjoint_of_subset_left (hXsub.trans (hPi_sub.trans hO1_sub)) hB_O_disj.symm)
      (fun x hx => hPi_gdeg x (hXsub hx))
      (Or.inr ⟨by omega, hclaim_2d, by simpa [hXcard] using hclaim_k⟩)
      (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) huv_ne
    exact hnoG (cycle_of_list (by omega) l (by omega) hnd hch (by rw [hl, hh]; exact huv.symm))
  have hPi_le_s : Pi.card ≤ s := hHB_G Pi hPi_Gind
  -- Split into Step 3 (Subcase (ii): `|A_ ∪ D| ≥ 3*k + 1`) and Step 4 (Subcase (i): `|A_ ∪ D| ≤ 3*k`)!
  by_cases hsub2 : 3 * k + 1 ≤ (A_ ∪ D).card
  · -- STEP 3: Subcase (ii) — apply `k3k1_clean_bip` to `W = A_ ∪ D` in `(P, G)`!
    let W := A_ ∪ D
    obtain ⟨c, hcW, C1, C2, hdC, hunC, hC1le, hC2le, hcolW⟩ :=
      k3k1_clean_bip hH1 hk4 hsub2
        (fun u hu v hv hne => by
          rcases hcov' u v hne with hP | hQ | hG
          · exact Or.inl hP
          · exact False.elim (hAD_Qind u hu v hv hQ)
          · exact Or.inr hG)
        (fun u _ v _ => hdPG u v) hnoP hnoG
    -- `C1, C2` MUST be `P`-cliques with `C1 × C2` 100% `G` (since `A_.erase c` is a `P`-clique of size `≥ k + 1 ≥ 6 > 2`)!
    have hC_PG : (∀ u ∈ C1, ∀ v ∈ C1, u ≠ v → P.Adj u v) ∧
        (∀ u ∈ C2, ∀ v ∈ C2, u ≠ v → P.Adj u v) ∧ (∀ u ∈ C1, ∀ v ∈ C2, G.Adj u v) := by
      rcases hcolW with ⟨hG1, hG2, hP12⟩ | hgood
      · exfalso
        -- `A_.erase c ⊆ C1 ∪ C2` has size `≥ k + 1 ≥ 6`, so either `|(A_.erase c) ∩ C1| ≥ 2` or `|(A_.erase c) ∩ C2| ≥ 2`!
        have hsubA : A_.erase c ⊆ (A_.erase c ∩ C1) ∪ (A_.erase c ∩ C2) := by
          intro a ha
          have haW : a ∈ W.erase c := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_union_left _ (Finset.mem_of_mem_erase ha)⟩
          rcases Finset.mem_union.mp (hunC.symm ▸ haW) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha, h2⟩)
        have hAer : k + 1 ≤ (A_.erase c).card := by
          have := Finset.pred_card_le_card_erase (a := c) (s := A_); omega
        have hsum2 := (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
        have hcontra : ∀ (C : Finset (Fin (8 * k + 1))), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) →
            2 ≤ (A_.erase c ∩ C).card → False := by
          intro C hGC h2
          obtain ⟨u, hu, v, hv, huv⟩ := exists_two_mem h2
          exact hdPG u v ⟨hPA u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_inter.mp hu).1))
            v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_inter.mp hv).1)) huv,
            hGC u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv⟩
        by_cases h1 : 2 ≤ (A_.erase c ∩ C1).card
        · exact hcontra C1 hG1 h1
        · exact hcontra C2 hG2 (by omega)
      · exact hgood
    -- Since `C1 × C2` is 100% `G` and `A_.erase c` is a `P`-clique, `A_.erase c` lies ENTIRELY in `C1` or `C2`!
    have hA_in_one : A_.erase c ⊆ C1 ∨ A_.erase c ⊆ C2 := by
      by_contra hboth; push Not at hboth
      obtain ⟨a1, ha1, ha1n1⟩ := Finset.not_subset.mp hboth.1
      obtain ⟨a2, ha2, ha2n2⟩ := Finset.not_subset.mp hboth.2
      have ha1W : a1 ∈ W.erase c := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha1).1, Finset.mem_union_left _ (Finset.mem_of_mem_erase ha1)⟩
      have ha2W : a2 ∈ W.erase c := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha2).1, Finset.mem_union_left _ (Finset.mem_of_mem_erase ha2)⟩
      have ha1C2 : a1 ∈ C2 := (Finset.mem_union.mp (hunC.symm ▸ ha1W)).resolve_left ha1n1
      have ha2C1 : a2 ∈ C1 := (Finset.mem_union.mp (hunC.symm ▸ ha2W)).resolve_right ha2n2
      have hne : a2 ≠ a1 := fun h => Finset.disjoint_left.mp hdC ha2C1 (h ▸ ha1C2)
      exact hdPG a2 a1 ⟨hPA a2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha2))
        a1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha1)) hne, hC_PG.2.2 a2 ha2C1 a1 ha1C2⟩
    -- WLOG `A_.erase c ⊆ C` and `Dstar := C' ⊆ D`!
    have hsub2_kill : ∀ (C Dstar : Finset (Fin (8 * k + 1))),
        Disjoint C Dstar → C ∪ Dstar = W.erase c → C.card ≤ 2 * k →
        A_.erase c ⊆ C →
        (∀ u ∈ Dstar, ∀ v ∈ Dstar, u ≠ v → P.Adj u v) →
        (∀ u ∈ C, ∀ v ∈ Dstar, G.Adj u v) → False := by
      intro C Dstar hdCD hunCD hCle hAC hDP hCG
      have hAer_card : am - 1 ≤ (A_.erase c).card := Finset.pred_card_le_card_erase
      have hDstar_sub_D : Dstar ⊆ D := by
        intro d hd
        have hdW : d ∈ W.erase c := hunCD ▸ Finset.mem_union_right _ hd
        have hdne : d ≠ c := (Finset.mem_erase.mp hdW).1
        rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hdW) with hdA | hdD
        · exact False.elim (Finset.disjoint_left.mp hdCD (hAC (Finset.mem_erase.mpr ⟨hdne, hdA⟩)) hd)
        · exact hdD
      have hDstar_k : k ≤ Dstar.card := by
        have := Finset.card_union_of_disjoint hdCD; rw [hunCD, Finset.card_erase_of_mem hcW] at this; omega
      have hDrem_le : (D \ Dstar).card ≤ 2 * k - am + 1 := by
        by_cases hcA : c ∈ A_
        · have hsub : D \ Dstar ⊆ C \ A_.erase c := by
            intro d hd
            have hdD := (Finset.mem_sdiff.mp hd).1; have hdn := (Finset.mem_sdiff.mp hd).2
            have hdne : d ≠ c := fun h => Finset.disjoint_left.mp hAD_disj (h ▸ hcA) hdD
            have hdW : d ∈ W.erase c := Finset.mem_erase.mpr ⟨hdne, Finset.mem_union_right _ hdD⟩
            have hdC : d ∈ C := (Finset.mem_union.mp (hunCD.symm ▸ hdW)).resolve_right hdn
            exact Finset.mem_sdiff.mpr ⟨hdC, fun h => Finset.disjoint_left.mp hAD_disj (Finset.mem_of_mem_erase h) hdD⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset hAC, Finset.card_erase_of_mem hcA] at hle; omega
        · have hsub : D \ Dstar ⊆ insert c (C \ A_) := by
            intro d hd
            have hdD := (Finset.mem_sdiff.mp hd).1; have hdn := (Finset.mem_sdiff.mp hd).2
            by_cases hdc : d = c
            · rw [hdc]; exact Finset.mem_insert_self c _
            · have hdW : d ∈ W.erase c := Finset.mem_erase.mpr ⟨hdc, Finset.mem_union_right _ hdD⟩
              have hdC : d ∈ C := (Finset.mem_union.mp (hunCD.symm ▸ hdW)).resolve_right hdn
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hdC, fun h => Finset.disjoint_left.mp hAD_disj h hdD⟩)
          have hAC' : A_ ⊆ C := by rwa [Finset.erase_eq_of_notMem hcA] at hAC
          have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          rw [Finset.card_sdiff_of_subset hAC'] at hle; omega
      have hPiDstar_gt : s < (Pi ∪ Dstar).card := by
        have hdPD : Disjoint Pi Dstar := Finset.disjoint_of_subset_right hDstar_sub_D hPiD_disj
        rw [Finset.card_union_of_disjoint hdPD]
        have hDs : D.card = Dstar.card + (D \ Dstar).card := by
          have := Finset.card_sdiff_of_subset hDstar_sub_D
          have := Finset.card_le_card hDstar_sub_D; omega
        omega
      -- Show `E_G(Pi, Dstar) = ∅`, so `Pi ∪ Dstar` is Green-independent of size `> s`, contradicting `hHB_G`!
      have hno_PiDstar : ∀ pi ∈ Pi, ∀ d ∈ Dstar, ¬ G.Adj pi d := by
        intro pi hpi d hd hGpid
        have hdisj_ADs : Disjoint (A_.erase c) Dstar :=
          Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (Finset.disjoint_of_subset_right hDstar_sub_D hAD_disj)
        have hG_ADs : ∀ a ∈ A_.erase c, ∀ d' ∈ Dstar, G.Adj a d' := fun a ha d' hd' => hCG a (hAC ha) d' hd'
        have hpi_notA : pi ∉ A_.erase c := fun h =>
          Finset.disjoint_left.mp hA_O_disj (Finset.mem_of_mem_erase h) (hO1_sub (hPi_sub hpi))
        have hpi_notDs : pi ∉ Dstar := fun h => Finset.disjoint_left.mp hPiD_disj hpi (hDstar_sub_D h)
        by_cases hga : ∃ a1 ∈ A_.erase c, G.Adj pi a1
        · obtain ⟨a1, ha1, hpia1⟩ := hga
          exact hnoG (bip_triangle_cycle (by omega) hdisj_ADs hG_ADs hpi_notA hpi_notDs ha1 hd hpia1 hGpid (by omega) hDstar_k)
        · -- Find a bridge `w ∈ Pi \ {pi}` with `∃ a1 ∈ A_.erase c, G.Adj w a1`!
          push Not at hga
          let DY := Pi.filter (fun v => 2 ≤ (A_.filter (Q.Adj v)).card)
          -- `B_ ∪ DY` is `Q`-independent, so `|DY| ≤ s - bm`!
          have hBDY_Qind : ∀ u ∈ B_ ∪ DY, ∀ v ∈ B_ ∪ DY, ¬ Q.Adj u v := by
            have hB_noQ : ∀ u ∈ B_, ∀ v ∈ B_, ¬ Q.Adj u v := fun u hu v hv hQ =>
              hdPQ u v ⟨hPB u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) (Q.ne_of_adj hQ), hQ⟩
            have hBDY_noQ : ∀ b ∈ B_, ∀ y ∈ DY, ¬ Q.Adj b y := by
              intro b hb y hy hQby
              have hyO := hO1_sub (hPi_sub (Finset.mem_filter.mp hy).1)
              have h2 := (Finset.mem_filter.mp hy).2
              obtain ⟨a, haf⟩ := Finset.card_pos.mp (by omega : 0 < (A_.filter (Q.Adj y)).card)
              exact hL13_1 y (Finset.disjoint_right.mp hA_O_disj hyO) (Finset.disjoint_right.mp hB_O_disj hyO)
                ⟨⟨a, (Finset.mem_filter.mp haf).1, (Finset.mem_filter.mp haf).2⟩, ⟨b, hb, hQby.symm⟩⟩
            have hDY_noQ : ∀ u ∈ DY, ∀ v ∈ DY, ¬ Q.Adj u v := by
              intro u hu v hv hQuv
              have huO := hO1_sub (hPi_sub (Finset.mem_filter.mp hu).1)
              have hvO := hO1_sub (hPi_sub (Finset.mem_filter.mp hv).1)
              have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
              obtain ⟨a1, ha1f⟩ := Finset.card_pos.mp (by omega : 0 < (A_.filter (Q.Adj u)).card)
              have ha1A := (Finset.mem_filter.mp ha1f).1; have hua1 := (Finset.mem_filter.mp ha1f).2
              have h2er : 0 < ((A_.filter (Q.Adj v)).erase a1).card := by
                have := Finset.pred_card_le_card_erase (a := a1) (s := A_.filter (Q.Adj v)); omega
              obtain ⟨a2, ha2f⟩ := Finset.card_pos.mp h2er
              exact hL13_2A u v (Q.ne_of_adj hQuv) (Finset.disjoint_right.mp hA_O_disj huO) (Finset.disjoint_right.mp hB_O_disj huO)
                (Finset.disjoint_right.mp hA_O_disj hvO) (Finset.disjoint_right.mp hB_O_disj hvO)
                hQuv a1 ha1A a2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).1
                (Finset.mem_erase.mp ha2f).1.symm hua1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2f)).2
            intro u hu v hv
            rcases Finset.mem_union.mp hu with huB | huD <;> rcases Finset.mem_union.mp hv with hvB | hvD
            · exact hB_noQ u huB v hvB
            · exact hBDY_noQ u huB v hvD
            · exact fun h => hBDY_noQ v hvB u huD h.symm
            · exact hDY_noQ u huD v hvD
          have hDY_le : DY.card ≤ s - bm := by
            have hdBDY : Disjoint B_ DY := Finset.disjoint_of_subset_right ((Finset.filter_subset _ _).trans (hPi_sub.trans hO1_sub)) hB_O_disj
            have := hHB_Q (B_ ∪ DY) hBDY_Qind
            rw [Finset.card_union_of_disjoint hdBDY] at this; omega
          have hbad_sub : Pi.filter (fun v => ∀ a ∈ A_.erase c, ¬ G.Adj v a) ⊆ DY ∪ JAf := by
            intro v hv
            have hvPi := (Finset.mem_filter.mp hv).1
            have hvnoG := (Finset.mem_filter.mp hv).2
            have hvO := hO1_sub (hPi_sub hvPi)
            by_cases hq2 : 2 ≤ (A_.filter (Q.Adj v)).card
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvPi, hq2⟩)
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvO, ?_⟩)
              have hsubA : A_.erase c ⊆ (A_.erase c).filter (P.Adj v) ∪ (A_.erase c).filter (Q.Adj v) := by
                intro a ha
                have hne : v ≠ a := fun h => Finset.disjoint_left.mp hA_O_disj (Finset.mem_of_mem_erase (h ▸ ha)) hvO
                rcases hcov' v a hne with hP | hQ | hG
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hP⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hQ⟩)
                · exact False.elim (hvnoG a ha hG)
              have hle1 := (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
              have hleP : ((A_.erase c).filter (P.Adj v)).card ≤ (A_f.filter (P.Adj v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
              have hleQ : ((A_.erase c).filter (Q.Adj v)).card ≤ (A_.filter (Q.Adj v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
              omega
          have hgood_pos : 0 < (Pi.erase pi \ (DY ∪ JAf)).card := by
            have hpi_bad : pi ∈ DY ∪ JAf := hbad_sub (Finset.mem_filter.mpr ⟨hpi, hga⟩)
            have h1 : Pi.card ≤ (Pi.erase pi \ (DY ∪ JAf)).card + (DY ∪ JAf).card := by
              have hsub : Pi ⊆ (Pi.erase pi \ (DY ∪ JAf)) ∪ (DY ∪ JAf) := by
                intro v hv; by_cases h : v ∈ DY ∪ JAf
                · exact Finset.mem_union_right _ h
                · have hne : v ≠ pi := fun heq => h (heq ▸ hpi_bad)
                  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hv⟩, h⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 := Finset.card_union_le DY JAf
            have := heA_2k hbf_eq
            omega
          obtain ⟨w, hw_sdiff⟩ := Finset.card_pos.mp hgood_pos
          have hw_ne_pi : w ≠ pi := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw_sdiff).1).1
          have hwPi : w ∈ Pi := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw_sdiff).1
          have hw_notbad : w ∉ DY ∪ JAf := (Finset.mem_sdiff.mp hw_sdiff).2
          have hex_wa : ∃ a1 ∈ A_.erase c, G.Adj w a1 := by
            by_contra hno; push Not at hno
            exact hw_notbad (hbad_sub (Finset.mem_filter.mpr ⟨hwPi, hno⟩))
          obtain ⟨a1, ha1, hwa1⟩ := hex_wa
          -- Common Green neighbour `b1 ∈ B_` of `pi` and `w`!
          have hcomm : 0 < ((B_.filter (G.Adj pi)) ∩ (B_.filter (G.Adj w))).card := by
            have h1 := hPi_gdeg pi hpi; have h2 := hPi_gdeg w hwPi
            have hu := Finset.card_union_add_card_inter (B_.filter (G.Adj pi)) (B_.filter (G.Adj w))
            have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (G.Adj pi) B_) (Finset.filter_subset (G.Adj w) B_))
            omega
          obtain ⟨b1, hb1⟩ := Finset.card_pos.mp hcomm
          have hb1B : b1 ∈ B_ := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).1
          have hpib1 : G.Adj pi b1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).2
          have hwb1 : G.Adj w b1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).2).2
          have hpi_ne_b1 : pi ≠ b1 := G.ne_of_adj hpib1
          have hb1_ne_w : b1 ≠ w := (G.ne_of_adj hwb1).symm
          have hb1_notA : b1 ∉ A_.erase c := fun h => Finset.disjoint_left.mp hdAB_ (Finset.mem_of_mem_erase h) hb1B
          have hb1_notDs : b1 ∉ Dstar := fun h => Finset.disjoint_left.mp hB_O_disj hb1B (hO1_sub (hD_sub (hDstar_sub_D h)))
          have hw_notA : w ∉ A_.erase c := fun h => Finset.disjoint_left.mp hA_O_disj (Finset.mem_of_mem_erase h) (hO1_sub (hPi_sub hwPi))
          have hw_notDs : w ∉ Dstar := fun h => Finset.disjoint_left.mp hPiD_disj hwPi (hDstar_sub_D h)
          exact hnoG (bip_path3_cycle (by omega) hdisj_ADs hG_ADs hpi_ne_b1 hw_ne_pi.symm hb1_ne_w
            hpi_notA hpi_notDs hb1_notA hb1_notDs hw_notA hw_notDs ha1 hd hpib1 hwb1.symm hwa1 hGpid (by omega) (by omega))
      have hPiDstar_Gind : ∀ u ∈ Pi ∪ Dstar, ∀ v ∈ Pi ∪ Dstar, ¬ G.Adj u v := by
        intro u hu v hv
        rcases Finset.mem_union.mp hu with huP | huD <;> rcases Finset.mem_union.mp hv with hvP | hvD
        · exact hPi_Gind u huP v hvP
        · exact hno_PiDstar u huP v hvD
        · exact fun h => hno_PiDstar v hvP u huD h.symm
        · exact fun hG => hdPG u v ⟨hDP u huD v hvD (G.ne_of_adj hG), hG⟩
      have := hHB_G (Pi ∪ Dstar) hPiDstar_Gind; omega
    rcases hA_in_one with h1 | h2
    · exact hsub2_kill C1 C2 hdC hunC hC1le h1 hC_PG.2.1 hC_PG.2.2
    · exact hsub2_kill C2 C1 hdC.symm (Finset.union_comm C1 C2 ▸ hunC) hC2le h2 hC_PG.1 (fun u hu v hv => (hC_PG.2.2 v hv u hu).symm)
  · -- STEP 4: Subcase (i) — `|A_ ∪ D| ≤ 3*k` (The One-Edge Killer)!
    push Not at hsub2
    have hD_le : D.card ≤ 3 * k - am := by omega
    have hPi_ge3k : 3 * k + 1 - eA ≤ Pi.card := by omega
    set t := s - Pi.card
    have ht_le : t ≤ s - 3 * k - 1 + eA := by omega
    -- Key slack identity: `t + 2 + d1 + 1 ≤ am`!
    have hslack : t + 2 + (d1 + 1) ≤ am := by
      by_cases h2k : bf = 2 * k
      · have := heA_2k h2k; omega
      · omega
    let Npi : Fin (8 * k + 1) → Finset (Fin (8 * k + 1)) := fun v => Pi.filter (G.Adj v)
    let I0 : Finset (Fin (8 * k + 1)) := (Finset.univ \ Pi).filter (fun v => Npi v = ∅)
    -- Property `(alpha_0)`: `alpha_G(I0) ≤ t` (in particular `|I0 ∩ S| ≤ t`)!
    have halpha0 : ∀ T : Finset (Fin (8 * k + 1)), T ⊆ I0 → (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) → T.card ≤ t := by
      intro T hTI hTG
      have hdTP : Disjoint T Pi := Finset.disjoint_of_subset_left (hTI.trans (Finset.filter_subset _ _)) Finset.sdiff_disjoint
      have hTP_G : ∀ u ∈ T ∪ Pi, ∀ v ∈ T ∪ Pi, ¬ G.Adj u v := by
        intro u hu v hv
        rcases Finset.mem_union.mp hu with huT | huP <;> rcases Finset.mem_union.mp hv with hvT | hvP
        · exact hTG u huT v hvT
        · intro hG; have h0 := (Finset.mem_filter.mp (hTI huT)).2
          exact Finset.notMem_empty v (h0 ▸ Finset.mem_filter.mpr ⟨hvP, hG⟩)
        · intro hG; have h0 := (Finset.mem_filter.mp (hTI hvT)).2
          exact Finset.notMem_empty u (h0 ▸ Finset.mem_filter.mpr ⟨huP, hG.symm⟩)
        · exact hPi_Gind u huP v hvP
      have := hHB_G (T ∪ Pi) hTP_G
      rw [Finset.card_union_of_disjoint hdTP] at this; omega
    have hI0S_le : (I0 ∩ S).card ≤ t :=
      halpha0 (I0 ∩ S) Finset.inter_subset_left (fun u hu v hv => hSG u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2)
    -- Property `(delta)`: for every `pi ∈ Pi`, at most `t + 1` vertices `x ∈ S` have `Npi x ⊆ {pi}`!
    have hdelta : ∀ pi ∈ Pi, (S.filter (fun x => Npi x ⊆ {pi})).card ≤ t + 1 := by
      intro pi hpi
      let X := S.filter (fun x => Npi x ⊆ {pi})
      have hdXP : Disjoint X (Pi.erase pi) :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right ((Finset.erase_subset _ _).trans (hPi_sub.trans hO1_sub)) hS_O_disj)
      have hXP_G : ∀ u ∈ X ∪ Pi.erase pi, ∀ v ∈ X ∪ Pi.erase pi, ¬ G.Adj u v := by
        intro u hu v hv
        rcases Finset.mem_union.mp hu with huX | huP <;> rcases Finset.mem_union.mp hv with hvX | hvP
        · exact hSG u (Finset.mem_filter.mp huX).1 v (Finset.mem_filter.mp hvX).1
        · intro hG
          have hsub := (Finset.mem_filter.mp huX).2
          have hv_mem : v ∈ Npi u := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hvP, hG⟩
          exact (Finset.mem_erase.mp hvP).1 (Finset.mem_singleton.mp (hsub hv_mem))
        · intro hG
          have hsub := (Finset.mem_filter.mp hvX).2
          have hu_mem : u ∈ Npi v := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase huP, hG.symm⟩
          exact (Finset.mem_erase.mp huP).1 (Finset.mem_singleton.mp (hsub hu_mem))
        · exact hPi_Gind u (Finset.mem_of_mem_erase huP) v (Finset.mem_of_mem_erase hvP)
      have := hHB_G (X ∪ Pi.erase pi) hXP_G
      rw [Finset.card_union_of_disjoint hdXP, Finset.card_erase_of_mem hpi] at this
      change X.card ≤ t + 1; omega
    -- Property `(beta)` on `A_`: if `d ∈ D` is Green-adjacent to `pi ∈ Pi` and `a ∈ A_`, then `Npi a ⊆ {pi}`!
    have hbeta : ∀ d ∈ D, ∀ pi ∈ Pi, ∀ a ∈ A_, G.Adj d pi → G.Adj d a → Npi a ⊆ {pi} := by
      intro d hd pi hpi a ha hdpi hda w hw
      have hwPi := (Finset.mem_filter.mp hw).1; have haw := (Finset.mem_filter.mp hw).2
      rw [Finset.mem_singleton]; by_contra hwne
      have hrem : k - 2 ≤ (Pi \ {pi, w}).card := by
        rw [Finset.card_sdiff_of_subset (Finset.insert_subset hpi (Finset.singleton_subset_iff.mpr hwPi)),
          Finset.card_pair (Ne.symm hwne)]; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
      let X := insert pi (insert w T)
      have hpiT : pi ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
      have hwT : w ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hXcard : X.card = k := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hwne, hpiT]), Finset.card_insert_of_notMem hwT, hTcard]; omega
      have hXsub : X ⊆ Pi := Finset.insert_subset hpi (Finset.insert_subset hwPi (hTsub.trans Finset.sdiff_subset))
      obtain ⟨l, hlen, hnd, hmem, hch, hne, hh, hl⟩ := hop_path hH2
        (Finset.disjoint_of_subset_left (hXsub.trans (hPi_sub.trans hO1_sub)) hB_O_disj.symm)
        (fun x hx => hPi_gdeg x (hXsub hx))
        (hop_mono (by omega : 3 ≤ k + 1) hclaim_2d hclaim_k (by omega) (by omega))
        (Finset.mem_insert_self pi _) (Finset.mem_insert_of_mem (Finset.mem_insert_self w _)) (Ne.symm hwne)
      have had_ne : a ≠ d := fun h => Finset.disjoint_left.mp hAD_disj ha (h ▸ hd)
      refine hnoG (cycle_of_list (by omega) (l ++ [a, d]) (by simp [hlen]; omega) ?_ ?_ ?_)
      · rw [List.nodup_append]
        refine ⟨hnd, by simp [had_ne], fun u hu v hv heq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · rcases Finset.mem_union.mp (hmem u hu) with huX | huB
          · exact Finset.disjoint_left.mp hA_O_disj (heq ▸ ha) (hO1_sub (hPi_sub (hXsub huX)))
          · exact Finset.disjoint_left.mp hdAB_ (heq ▸ ha) huB
        · rcases Finset.mem_union.mp (hmem u hu) with huX | huB
          · exact Finset.disjoint_left.mp hPiD_disj (hXsub huX) (heq ▸ hd)
          · exact Finset.disjoint_left.mp hB_O_disj huB (hO1_sub (hD_sub (heq ▸ hd)))
      · refine isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch (by simp [List.isChain_cons_cons, hda.symm]) ?_
        rw [hl, List.head_cons]; exact haw.symm
      · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head_append_of_ne_nil hne, hh]
        simp [hdpi]
    -- Step 4.2: `D \ I0 ⊆ JAf`!
    have hD1_sub : D \ I0 ⊆ JAf := by
      intro d hd_sdiff
      have hdD := (Finset.mem_sdiff.mp hd_sdiff).1
      have hd_notI0 := (Finset.mem_sdiff.mp hd_sdiff).2
      have hdO := hO1_sub (hD_sub hdD)
      have hd_notPi : d ∉ Pi := Finset.disjoint_right.mp hPiD_disj hdD
      have hNne : (Npi d).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h0
        exact hd_notI0 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hd_notPi⟩, h0⟩)
      obtain ⟨pi, hpi_N⟩ := hNne
      have hpiPi := (Finset.mem_filter.mp hpi_N).1; have hdpi := (Finset.mem_filter.mp hpi_N).2
      have hg_le : (A_.filter (G.Adj d)).card ≤ t + 1 := by
        have hsub : A_.filter (G.Adj d) ⊆ S.filter (fun x => Npi x ⊆ {pi}) := by
          intro a ha
          have haA := (Finset.mem_filter.mp ha).1; have hda := (Finset.mem_filter.mp ha).2
          exact Finset.mem_filter.mpr ⟨hunAB ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase haA),
            hbeta d hdD pi hpiPi a haA hdpi hda⟩
        exact (Finset.card_le_card hsub).trans (hdelta pi hpiPi)
      refine Finset.mem_filter.mpr ⟨hdO, ?_⟩
      have hsubA : A_ ⊆ A_.filter (P.Adj d) ∪ A_.filter (G.Adj d) := by
        intro a ha
        have hne : d ≠ a := fun h => Finset.disjoint_left.mp hA_O_disj (h ▸ ha) hdO
        rcases hcov' d a hne with hP | hQ | hG
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hP⟩)
        · exact False.elim (hAD_Qind d (Finset.mem_union_right _ hdD) a (Finset.mem_union_left _ ha) hQ)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hG⟩)
      have hle1 := (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
      have hle2 : (A_.filter (P.Adj d)).card ≤ (A_f.filter (P.Adj d)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      omega
    -- Step 4.3: `D0 := D \ JAf ⊆ D ∩ I0` has size `≥ t + 3`, so contains a Green edge `u1 u2`!
    let D0 := D \ JAf
    have hD0_sub_I0 : D0 ⊆ I0 := by
      intro d hd
      by_contra hnot; exact (Finset.mem_sdiff.mp hd).2 (hD1_sub (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hd).1, hnot⟩))
    have hD0_ge : t + 1 ≤ D0.card := by
      have h1 : D.card ≤ D0.card + JAf.card := by
        have hsub : D ⊆ D0 ∪ JAf := by
          intro d hd; by_cases h : d ∈ JAf
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := heA_2k hbf_eq; omega
    have hex_edge : ∃ u1 ∈ D0, ∃ u2 ∈ D0, G.Adj u1 u2 := by
      by_contra hno; push Not at hno
      have := halpha0 D0 hD0_sub_I0 hno; omega
    obtain ⟨u1, hu1D0, u2, hu2D0, hGu12⟩ := hex_edge
    have hu12 : u1 ≠ u2 := G.ne_of_adj hGu12
    -- Step 4.4: One-Edge Contradiction on `A1 := A_.filter (G.Adj u1)` and `A2 := A_.filter (G.Adj u2)`!
    let A1 := A_.filter (G.Adj u1)
    let A2 := A_.filter (G.Adj u2)
    have hAi_ge : ∀ u ∈ D0, t + 2 ≤ (A_.filter (G.Adj u)).card := by
      intro u hu
      have huD := (Finset.mem_sdiff.mp hu).1; have hunJA := (Finset.mem_sdiff.mp hu).2
      have huO := hO1_sub (hD_sub huD)
      have hP_le : (A_.filter (P.Adj u)).card ≤ d1 + 1 := by
        have hle : (A_.filter (P.Adj u)).card ≤ (A_f.filter (P.Adj u)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        by_contra hgt; push Not at hgt
        exact hunJA (Finset.mem_filter.mpr ⟨huO, by omega⟩)
      have hsubA : A_ ⊆ A_.filter (P.Adj u) ∪ A_.filter (G.Adj u) := by
        intro a ha
        have hne : u ≠ a := fun h => Finset.disjoint_left.mp hA_O_disj (h ▸ ha) huO
        rcases hcov' u a hne with hP | hQ | hG
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hP⟩)
        · exact False.elim (hAD_Qind u (Finset.mem_union_right _ huD) a (Finset.mem_union_left _ ha) hQ)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hG⟩)
      have hle := (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
      omega
    have hA1_ge : t + 2 ≤ A1.card := hAi_ge u1 hu1D0
    have hA2_ge : t + 2 ≤ A2.card := hAi_ge u2 hu2D0
    -- No distinct `Pi`-neighbours across `(A1, A2)` for distinct `a1 ∈ A1, a2 ∈ A2`!
    have hno_dist : ∀ a1 ∈ A1, ∀ a2 ∈ A2, a1 ≠ a2 → ∀ w ∈ Npi a1, ∀ w' ∈ Npi a2, w ≠ w' → False := by
      intro a1 ha1 a2 ha2 ha12 w hw w' hw' hww'
      have ha1A := (Finset.mem_filter.mp ha1).1; have hu1a1 := (Finset.mem_filter.mp ha1).2
      have ha2A := (Finset.mem_filter.mp ha2).1; have hu2a2 := (Finset.mem_filter.mp ha2).2
      have hwPi := (Finset.mem_filter.mp hw).1; have ha1w := (Finset.mem_filter.mp hw).2
      have hw'Pi := (Finset.mem_filter.mp hw').1; have ha2w' := (Finset.mem_filter.mp hw').2
      have hrem : k - 3 ≤ (Pi \ {w, w'}).card := by
        rw [Finset.card_sdiff_of_subset (Finset.insert_subset hwPi (Finset.singleton_subset_iff.mpr hw'Pi)),
          Finset.card_pair hww']; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
      let X := insert w (insert w' T)
      have hwT : w ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
      have hw'T : w' ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hXcard : X.card = k - 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hww', hwT]), Finset.card_insert_of_notMem hw'T, hTcard]; omega
      have hXsub : X ⊆ Pi := Finset.insert_subset hwPi (Finset.insert_subset hw'Pi (hTsub.trans Finset.sdiff_subset))
      obtain ⟨l, hlen, hnd, hmem, hch, hne, hh, hl⟩ := hop_path hH2
        (Finset.disjoint_of_subset_left (hXsub.trans (hPi_sub.trans hO1_sub)) hB_O_disj.symm)
        (fun x hx => hPi_gdeg x (hXsub hx))
        (hop_mono (by omega : 3 ≤ k + 1) hclaim_2d hclaim_k (by omega) (by omega))
        (Finset.mem_insert_self w _) (Finset.mem_insert_of_mem (Finset.mem_insert_self w' _)) hww'
      have hu1D := (Finset.mem_sdiff.mp hu1D0).1; have hu2D := (Finset.mem_sdiff.mp hu2D0).1
      have ha2_ne_u2 : a2 ≠ u2 := fun h => Finset.disjoint_left.mp hAD_disj ha2A (h ▸ hu2D)
      have ha2_ne_u1 : a2 ≠ u1 := fun h => Finset.disjoint_left.mp hAD_disj ha2A (h ▸ hu1D)
      have ha1_ne_u2 : a1 ≠ u2 := fun h => Finset.disjoint_left.mp hAD_disj ha1A (h ▸ hu2D)
      have ha1_ne_u1 : a1 ≠ u1 := fun h => Finset.disjoint_left.mp hAD_disj ha1A (h ▸ hu1D)
      refine hnoG (cycle_of_list (by omega) (l ++ [a2, u2, u1, a1]) (by simp [hlen]; omega) ?_ ?_ ?_)
      · rw [List.nodup_append]
        refine ⟨hnd, by simp [ha2_ne_u2, ha2_ne_u1, ha12.symm, hu12.symm, ha1_ne_u2.symm, ha1_ne_u1.symm],
          fun u hu v hv heq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rcases Finset.mem_union.mp (hmem u hu) with huX | huB
          · exact Finset.disjoint_left.mp hA_O_disj (heq ▸ ha2A) (hO1_sub (hPi_sub (hXsub huX)))
          · exact Finset.disjoint_left.mp hdAB_ (heq ▸ ha2A) huB
        · rcases Finset.mem_union.mp (hmem u hu) with huX | huB
          · exact Finset.disjoint_left.mp hPiD_disj (hXsub huX) (heq ▸ hu2D)
          · exact Finset.disjoint_left.mp hB_O_disj huB (hO1_sub (hD_sub (heq ▸ hu2D)))
        · rcases Finset.mem_union.mp (hmem u hu) with huX | huB
          · exact Finset.disjoint_left.mp hPiD_disj (hXsub huX) (heq ▸ hu1D)
          · exact Finset.disjoint_left.mp hB_O_disj huB (hO1_sub (hD_sub (heq ▸ hu1D)))
        · rcases Finset.mem_union.mp (hmem u hu) with huX | huB
          · exact Finset.disjoint_left.mp hA_O_disj (heq ▸ ha1A) (hO1_sub (hPi_sub (hXsub huX)))
          · exact Finset.disjoint_left.mp hdAB_ (heq ▸ ha1A) huB
      · refine isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch
          (by simp [List.isChain_cons_cons, hu2a2.symm, hGu12.symm, hu1a1]) ?_
        rw [hl, List.head_cons]; exact ha2w'.symm
      · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head_append_of_ne_nil hne, hh]
        simp [ha1w]
    -- Pick `a1 ∈ A1` with `Npi a1` nonempty (since `|A1| ≥ t + 2 > t ≥ |I0 ∩ S|`)!
    have hex_a1 : ∃ a1 ∈ A1, (Npi a1).Nonempty := by
      by_contra hno; push Not at hno
      have hsub : A1 ⊆ I0 ∩ S := by
        intro a ha
        have haA := (Finset.mem_filter.mp ha).1
        have haS : a ∈ S := hunAB ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase haA)
        have hanP : a ∉ Pi := fun h => Finset.disjoint_left.mp hS_O_disj haS (hO1_sub (hPi_sub h))
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hanP⟩,
          hno a ha⟩, haS⟩
      have := Finset.card_le_card hsub; omega
    obtain ⟨a1, ha1, hNa1_ne⟩ := hex_a1
    by_cases hNa1_2 : 2 ≤ (Npi a1).card
    · -- Every `a2 ∈ A2.erase a1` has `Npi a2 = ∅`, contradicting `|I0 ∩ S| ≤ t`!
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := exists_two_mem hNa1_2
      have hsub : A2.erase a1 ⊆ I0 ∩ S := by
        intro a2 ha2e
        have ha2ne : a2 ≠ a1 := (Finset.mem_erase.mp ha2e).1
        have ha2 := Finset.mem_of_mem_erase ha2e
        have ha2S : a2 ∈ S := hunAB ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha2).1)
        have hanP : a2 ∉ Pi := fun h => Finset.disjoint_left.mp hS_O_disj ha2S (hO1_sub (hPi_sub h))
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a2, hanP⟩, ?_⟩, ha2S⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w' hw'
        by_cases h1 : w' = w1
        · exact hno_dist a1 ha1 a2 ha2 ha2ne.symm w2 hw2 w' hw' (h1 ▸ hw12.symm)
        · exact hno_dist a1 ha1 a2 ha2 ha2ne.symm w1 hw1 w' hw' (Ne.symm h1)
      have h1 := Finset.card_le_card hsub
      have h2 : A2.card - 1 ≤ (A2.erase a1).card := Finset.pred_card_le_card_erase
      omega
    · -- `Npi a1 = {pi1}`, so every `a ∈ insert a1 A2 ⊆ S` has `Npi a ⊆ {pi1}`, contradicting `hdelta`!
      have h1card : (Npi a1).card = 1 := by
        have := Finset.card_pos.mpr hNa1_ne; omega
      obtain ⟨pi1, hpi1_eq⟩ := Finset.card_eq_one.mp h1card
      have hpi1_mem : pi1 ∈ Npi a1 := hpi1_eq ▸ Finset.mem_singleton_self pi1
      have hpi1_Pi : pi1 ∈ Pi := (Finset.mem_filter.mp hpi1_mem).1
      have hsub : A2 ⊆ S.filter (fun x => Npi x ⊆ {pi1}) := by
        intro a2 ha2
        have ha2S : a2 ∈ S := hunAB ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha2).1)
        refine Finset.mem_filter.mpr ⟨ha2S, fun w' hw' => ?_⟩
        by_cases heq : a2 = a1
        · subst heq; rwa [hpi1_eq] at hw'
        · rw [Finset.mem_singleton]; by_contra hwne
          exact hno_dist a1 ha1 a2 ha2 (Ne.symm heq) pi1 hpi1_mem w' hw' (Ne.symm hwne)
      have h1 := (Finset.card_le_card hsub).trans (hdelta pi1 hpi1_Pi)
      omega

end N9Alpha13H3

/-!
# Final Subcase `s = 14, (7, 7)` and Master Theorem for `n = 9`, `H1.R1.H1.R1.H3`

Completes `Alpha13` (`α(c i) ≤ 13` in any `C_9`-free 3-edge-colouring of `K_33`) by closing the
sole extra subcase `s = 14, (a_f, b_f) = (7, 7)` alongside `univ_lemma_A` and `downward_step_bf8`.
-/

namespace N9Alpha13H3

open SimpleGraph Finset
open scoped Classical

/-! ### Helper Lemmas on a 6-Element Finset (`lemma_A6`, `lemma_B6`) -/

/-- Lemma A6: given 4 subsets `S1, S2, S3, S4` (size `≥ 4`) and `T` (size `≥ 3`) of a 6-set `W`,
there exist 3 distinct `a1, a2, a3 ∈ W` with `a3 ∈ T ∩ S1` and either
`(a1 ∈ S2 ∩ S3 ∧ a2 ∈ S3 ∩ S4)` or `(a1 ∈ S3 ∩ S2 ∧ a2 ∈ S2 ∩ S4)`. -/
private lemma lemma_A6 {α : Type*} [DecidableEq α] {W S1 S2 S3 S4 T : Finset α}
    (hW : W.card = 6)
    (h1sub : S1 ⊆ W) (h2sub : S2 ⊆ W) (h3sub : S3 ⊆ W) (h4sub : S4 ⊆ W) (hTsub : T ⊆ W)
    (h1c : 4 ≤ S1.card) (h2c : 4 ≤ S2.card) (h3c : 4 ≤ S3.card) (h4c : 4 ≤ S4.card) (hTc : 3 ≤ T.card) :
    ∃ a1 a2 a3 : α, a1 ∈ W ∧ a2 ∈ W ∧ a3 ∈ W ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      a3 ∈ T ∧ a3 ∈ S1 ∧
      ((a1 ∈ S2 ∧ a1 ∈ S3 ∧ a2 ∈ S3 ∧ a2 ∈ S4) ∨
       (a1 ∈ S3 ∧ a1 ∈ S2 ∧ a2 ∈ S2 ∧ a2 ∈ S4)) := by
  have hTS1 : 0 < (T ∩ S1).card := by
    have hu := Finset.card_union_add_card_inter T S1
    have hle := (Finset.card_le_card (Finset.union_subset hTsub h1sub)).trans (le_of_eq hW)
    omega
  obtain ⟨a3, ha3⟩ := Finset.card_pos.mp hTS1
  have ha3T := (Finset.mem_inter.mp ha3).1
  have ha3S1 := (Finset.mem_inter.mp ha3).2
  have ha3W : a3 ∈ W := hTsub ha3T
  let W' := W.erase a3
  have hW'c : W'.card = 5 := by rw [Finset.card_erase_of_mem ha3W, hW]
  have hsubW' : ∀ S : Finset α, S ⊆ W → 4 ≤ S.card → 3 ≤ (S ∩ W').card := by
    intro S hSW hSc
    have heq : S ∩ W' = S.erase a3 := by
      ext x; simp only [W', Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hxS, hne, _⟩ => ⟨hne, hxS⟩, fun ⟨hne, hxS⟩ => ⟨hxS, hne, hSW hxS⟩⟩
    rw [heq]; have := Finset.pred_card_le_card_erase (a := a3) (s := S); omega
  let A := S2 ∩ W'; let B := S3 ∩ W'; let C := S4 ∩ W'
  have hAc : 3 ≤ A.card := hsubW' S2 h2sub h2c
  have hBc : 3 ≤ B.card := hsubW' S3 h3sub h3c
  have hCc : 3 ≤ C.card := hsubW' S4 h4sub h4c
  have hAB_pos : 0 < (A ∩ B).card := by
    have hu := Finset.card_union_add_card_inter A B
    have hle : (A ∪ B).card ≤ 5 :=
      (Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right : A ⊆ W') (Finset.inter_subset_right : B ⊆ W'))).trans (le_of_eq hW'c)
    omega
  have hBC_pos : 0 < (B ∩ C).card := by
    have hu := Finset.card_union_add_card_inter B C
    have hle : (B ∪ C).card ≤ 5 :=
      (Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right : B ⊆ W') (Finset.inter_subset_right : C ⊆ W'))).trans (le_of_eq hW'c)
    omega
  by_cases hex : ∃ a1 ∈ A ∩ B, ∃ a2 ∈ B ∩ C, a1 ≠ a2
  · obtain ⟨a1, ha1, a2, ha2, h12⟩ := hex
    have h1A := (Finset.mem_inter.mp ha1).1; have h1B := (Finset.mem_inter.mp ha1).2
    have h2B := (Finset.mem_inter.mp ha2).1; have h2C := (Finset.mem_inter.mp ha2).2
    have h1W' := (Finset.mem_inter.mp h1A).2; have h2W' := (Finset.mem_inter.mp h2B).2
    exact ⟨a1, a2, a3, Finset.mem_of_mem_erase h1W', Finset.mem_of_mem_erase h2W', ha3W,
      h12, (Finset.mem_erase.mp h1W').1, (Finset.mem_erase.mp h2W').1, ha3T, ha3S1,
      Or.inl ⟨(Finset.mem_inter.mp h1A).1, (Finset.mem_inter.mp h1B).1,
              (Finset.mem_inter.mp h2B).1, (Finset.mem_inter.mp h2C).1⟩⟩
  · push Not at hex
    obtain ⟨x, hxAB⟩ := Finset.card_pos.mp hAB_pos
    obtain ⟨y, hyBC⟩ := Finset.card_pos.mp hBC_pos
    have hxy : x = y := hex x hxAB y hyBC
    subst hxy
    have hAB_eq : A ∩ B = {x} := by
      ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz => hex z hz x hyBC, fun hz => hz ▸ hxAB⟩
    have hBC_eq : B ∩ C = {x} := by
      ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz => (hex x hxAB z hz).symm, fun hz => hz ▸ hyBC⟩
    have hAB_un : A ∪ B = W' := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) ?_
      have hu := Finset.card_union_add_card_inter A B
      rw [hAB_eq, Finset.card_singleton] at hu; omega
    have hBC_un : B ∪ C = W' := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) ?_
      have hu := Finset.card_union_add_card_inter B C
      rw [hBC_eq, Finset.card_singleton] at hu; omega
    have hA_eq_C : A = C := by
      ext z; constructor
      · intro hzA
        by_cases hzx : z = x
        · exact hzx ▸ (Finset.mem_inter.mp hyBC).2
        · have hzW' : z ∈ W' := (Finset.mem_inter.mp hzA).2
          have hznB : z ∉ B := fun hzB => hzx (Finset.mem_singleton.mp (hAB_eq ▸ Finset.mem_inter.mpr ⟨hzA, hzB⟩))
          exact (Finset.mem_union.mp (hBC_un.symm ▸ hzW')).resolve_left hznB
      · intro hzC
        by_cases hzx : z = x
        · exact hzx ▸ (Finset.mem_inter.mp hxAB).1
        · have hzW' : z ∈ W' := (Finset.mem_inter.mp hzC).2
          have hznB : z ∉ B := fun hzB => hzx (Finset.mem_singleton.mp (hBC_eq ▸ Finset.mem_inter.mpr ⟨hzB, hzC⟩))
          exact (Finset.mem_union.mp (hAB_un.symm ▸ hzW')).resolve_right hznB
    have hAC_er : 0 < (A.erase x).card := by
      have := Finset.pred_card_le_card_erase (a := x) (s := A); omega
    obtain ⟨a2, ha2e⟩ := Finset.card_pos.mp hAC_er
    have ha2A := Finset.mem_of_mem_erase ha2e
    have ha2C : a2 ∈ C := hA_eq_C ▸ ha2A
    have hxA := (Finset.mem_inter.mp hxAB).1; have hxB := (Finset.mem_inter.mp hxAB).2
    have hxW' := (Finset.mem_inter.mp hxA).2; have ha2W' := (Finset.mem_inter.mp ha2A).2
    exact ⟨x, a2, a3, Finset.mem_of_mem_erase hxW', Finset.mem_of_mem_erase ha2W', ha3W,
      (Finset.mem_erase.mp ha2e).1.symm, (Finset.mem_erase.mp hxW').1, (Finset.mem_erase.mp ha2W').1,
      ha3T, ha3S1, Or.inr ⟨(Finset.mem_inter.mp hxB).1, (Finset.mem_inter.mp hxA).1,
        (Finset.mem_inter.mp ha2A).1, (Finset.mem_inter.mp ha2C).1⟩⟩

/-- Helper for `lemma_B6`: pick 2 distinct elements from `Finset.univ \ {j, k}` on `Fin 4`. -/
private lemma fin4_other_two {j k : Fin 4} (hjk : j ≠ k) :
    ∃ r s : Fin 4, r ≠ j ∧ r ≠ k ∧ s ≠ j ∧ s ≠ k ∧ r ≠ s := by
  let R : Finset (Fin 4) := Finset.univ \ {j, k}
  have hRc : R.card = 2 := by
    dsimp only [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hjk]
  obtain ⟨r, hr, s, hs, hrs⟩ := exists_two_mem (by omega : 2 ≤ R.card)
  have hr' := (Finset.mem_sdiff.mp hr).2; have hs' := (Finset.mem_sdiff.mp hs).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr' hs'
  exact ⟨r, s, hr'.1, hr'.2, hs'.1, hs'.2, hrs⟩

/-- Lemma B6: given `S : Fin 4 → Finset α` (`|S i| ≥ 4`) and `T` (`|T| ≥ 3`) inside a 6-set `W`,
either there exist 4 distinct indices `q1, q2, q3, q4 : Fin 4` and 4 distinct `a1, a2, a3, a4 ∈ W`
with `a4 ∈ T ∩ S q1`, `a1 ∈ S q2 ∩ S q3`, `a2 ∈ S q3 ∩ S q4`, `a3 ∈ S q4 ∩ T`,
OR there exist `u1 ≠ u2 ∈ W` with `u1, u2 ∈ T`, `T.card = 3`, and `∀ i, S i = W \ {u1, u2}`. -/
private lemma lemma_B6 {α : Type*} [DecidableEq α] {W T : Finset α} {S : Fin 4 → Finset α}
    (hW : W.card = 6) (hTsub : T ⊆ W) (hTc : 3 ≤ T.card)
    (hSsub : ∀ i : Fin 4, S i ⊆ W) (hSc : ∀ i : Fin 4, 4 ≤ (S i).card) :
    (∃ q1 q2 q3 q4 : Fin 4,
      [q1, q2, q3, q4].Nodup ∧
      ∃ a1 a2 a3 a4 : α, a1 ∈ W ∧ a2 ∈ W ∧ a3 ∈ W ∧ a4 ∈ W ∧
        [a1, a2, a3, a4].Nodup ∧
        a4 ∈ T ∧ a4 ∈ S q1 ∧ a1 ∈ S q2 ∧ a1 ∈ S q3 ∧ a2 ∈ S q3 ∧ a2 ∈ S q4 ∧ a3 ∈ S q4 ∧ a3 ∈ T) ∨
    (∃ u1 u2 : α, u1 ∈ W ∧ u2 ∈ W ∧ u1 ≠ u2 ∧ u1 ∈ T ∧ u2 ∈ T ∧ T.card = 3 ∧
      ∀ i : Fin 4, S i = W \ {u1, u2}) := by
  have hTS_pos : ∀ i : Fin 4, 0 < (T ∩ S i).card := fun i => by
    have hu := Finset.card_union_add_card_inter T (S i)
    have hle := (Finset.card_le_card (Finset.union_subset hTsub (hSsub i))).trans (le_of_eq hW)
    have := hSc i; omega
  have hmk : ∀ (q1 q2 q3 q4 : Fin 4), [q1, q2, q3, q4].Nodup →
      ∀ (a3 a4 : α), a3 ∈ T → a4 ∈ T → a3 ≠ a4 → a4 ∈ S q1 → a3 ∈ S q4 →
      ∀ (a1 a2 : α), a1 ∈ (W.erase a4).erase a3 → a2 ∈ (W.erase a4).erase a3 → a1 ≠ a2 →
      a1 ∈ S q2 → a1 ∈ S q3 → a2 ∈ S q3 → a2 ∈ S q4 →
      ∃ q1' q2' q3' q4' : Fin 4, [q1', q2', q3', q4'].Nodup ∧
        ∃ a1' a2' a3' a4' : α, a1' ∈ W ∧ a2' ∈ W ∧ a3' ∈ W ∧ a4' ∈ W ∧
          [a1', a2', a3', a4'].Nodup ∧
          a4' ∈ T ∧ a4' ∈ S q1' ∧ a1' ∈ S q2' ∧ a1' ∈ S q3' ∧ a2' ∈ S q3' ∧ a2' ∈ S q4' ∧ a3' ∈ S q4' ∧ a3' ∈ T := by
    intro q1 q2 q3 q4 hndq a3 a4 ha3T ha4T h34 ha4q1 ha3q4 a1 a2 ha1W2 ha2W2 h12 ha1q2 ha1q3 ha2q3 ha2q4
    have h13 : a1 ≠ a3 := (Finset.mem_erase.mp ha1W2).1
    have h14 : a1 ≠ a4 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha1W2).2).1
    have h1W : a1 ∈ W := (Finset.mem_erase.mp (Finset.mem_erase.mp ha1W2).2).2
    have h23 : a2 ≠ a3 := (Finset.mem_erase.mp ha2W2).1
    have h24 : a2 ≠ a4 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2W2).2).1
    have h2W : a2 ∈ W := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2W2).2).2
    exact ⟨q1, q2, q3, q4, hndq, a1, a2, a3, a4, h1W, h2W, hTsub ha3T, hTsub ha4T,
      by simp [h12, h13, h14, h23, h24, h34], ha4T, ha4q1, ha1q2, ha1q3, ha2q3, ha2q4, ha3q4, ha3T⟩
  by_cases hsplit : ∃ x ∈ T, ∃ j k : Fin 4, x ∈ S j ∧ x ∉ S k
  · left
    obtain ⟨x, hxT, j, k, hxj, hxnk⟩ := hsplit
    have hjk : j ≠ k := fun h => hxnk (h ▸ hxj)
    obtain ⟨y, hyTk⟩ := Finset.card_pos.mp (hTS_pos k)
    have hyT := (Finset.mem_inter.mp hyTk).1; have hyk := (Finset.mem_inter.mp hyTk).2
    have hyx : y ≠ x := fun h => hxnk (h ▸ hyk)
    obtain ⟨r, s, hrj, hrk, hsj, hsk, hrs⟩ := fin4_other_two hjk
    let W2 := (W.erase x).erase y
    have hW2c : W2.card = 4 := by
      dsimp only [W2]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hTsub hyT⟩), Finset.card_erase_of_mem (hTsub hxT), hW]
    let Ak := S k ∩ W2; let Ar := S r ∩ W2; let As := S s ∩ W2
    have hAk_c : 3 ≤ Ak.card := by
      have heq : Ak = (S k).erase y := by
        ext z; simp only [Ak, W2, Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨hz, hzy, _, _⟩ => ⟨hzy, hz⟩,
          fun ⟨hzy, hz⟩ => ⟨hz, hzy, fun hzx => hxnk (hzx ▸ hz), hSsub k hz⟩⟩
      rw [heq]; have := Finset.pred_card_le_card_erase (a := y) (s := S k); have := hSc k; omega
    have hsubW2 : ∀ i : Fin 4, 2 ≤ (S i ∩ W2).card := fun i => by
      have heq : S i ∩ W2 = ((S i).erase x).erase y := by
        ext z; simp only [W2, Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨hz, hzy, hzx, _⟩ => ⟨hzy, hzx, hz⟩, fun ⟨hzy, hzx, hz⟩ => ⟨hz, hzy, hzx, hSsub i hz⟩⟩
      rw [heq]
      have h1 := Finset.pred_card_le_card_erase (a := x) (s := S i)
      have h2 := Finset.pred_card_le_card_erase (a := y) (s := (S i).erase x)
      have := hSc i; omega
    have hAr_c : 2 ≤ Ar.card := hsubW2 r
    have hAs_c : 2 ≤ As.card := hsubW2 s
    have hArk_pos : 0 < (Ar ∩ Ak).card := by
      have hu := Finset.card_union_add_card_inter Ar Ak
      have hle : (Ar ∪ Ak).card ≤ 4 :=
        (Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right : Ar ⊆ W2) (Finset.inter_subset_right : Ak ⊆ W2))).trans (le_of_eq hW2c)
      omega
    have hAsk_pos : 0 < (As ∩ Ak).card := by
      have hu := Finset.card_union_add_card_inter As Ak
      have hle : (As ∪ Ak).card ≤ 4 :=
        (Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right : As ⊆ W2) (Finset.inter_subset_right : Ak ⊆ W2))).trans (le_of_eq hW2c)
      omega
    by_cases hArs_ne : (Ar ∩ As).Nonempty
    · by_cases hex1 : ∃ a1 ∈ Ar ∩ As, ∃ a2 ∈ As ∩ Ak, a1 ≠ a2
      · obtain ⟨a1, h1, a2, h2, h12⟩ := hex1
        exact hmk j r s k (by simp [hrj.symm, hsj.symm, hjk, hrs, hrk, hsk]) y x hyT hxT hyx hxj hyk a1 a2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).2 h12
          (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
          (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).1 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
      · by_cases hex2 : ∃ a1 ∈ As ∩ Ar, ∃ a2 ∈ Ar ∩ Ak, a1 ≠ a2
        · obtain ⟨a1, h1, a2, h2, h12⟩ := hex2
          exact hmk j s r k (by simp [hsj.symm, hrj.symm, hjk, hrs.symm, hsk, hrk]) y x hyT hxT hyx hxj hyk a1 a2
            (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).2 h12
            (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
            (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).1 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1
        · exfalso; push Not at hex1 hex2
          obtain ⟨z, hzrs⟩ := hArs_ne
          obtain ⟨z1, hzsk⟩ := Finset.card_pos.mp hAsk_pos
          obtain ⟨z2, hzrk⟩ := Finset.card_pos.mp hArk_pos
          have hz_eq1 : z = z1 := hex1 z hzrs z1 hzsk
          have hz_eq2 : z = z2 := hex2 z (Finset.inter_comm Ar As ▸ hzrs) z2 hzrk
          subst hz_eq1; subst hz_eq2
          have hArk_eq : Ar ∩ Ak = {z} := by
            ext w; simp only [Finset.mem_singleton]
            exact ⟨fun hw => (hex2 z (Finset.inter_comm Ar As ▸ hzrs) w hw).symm, fun hw => hw ▸ hzrk⟩
          have hAsk_eq : As ∩ Ak = {z} := by
            ext w; simp only [Finset.mem_singleton]
            exact ⟨fun hw => (hex1 z hzrs w hw).symm, fun hw => hw ▸ hzsk⟩
          have hArk_un : Ar ∪ Ak = W2 := by
            refine Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) ?_
            have hu := Finset.card_union_add_card_inter Ar Ak; rw [hArk_eq, Finset.card_singleton] at hu; omega
          have hAsk_un : As ∪ Ak = W2 := by
            refine Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) ?_
            have hu := Finset.card_union_add_card_inter As Ak; rw [hAsk_eq, Finset.card_singleton] at hu; omega
          have hAr_eq_As : Ar = As := by
            ext w; constructor
            · intro hwr
              by_cases hwz : w = z; exact hwz ▸ (Finset.mem_inter.mp hzrs).2
              have hwnk : w ∉ Ak := fun hwk => hwz (Finset.mem_singleton.mp (hArk_eq ▸ Finset.mem_inter.mpr ⟨hwr, hwk⟩))
              exact (Finset.mem_union.mp (hAsk_un.symm ▸ (Finset.mem_inter.mp hwr).2)).resolve_right hwnk
            · intro hws
              by_cases hwz : w = z; exact hwz ▸ (Finset.mem_inter.mp hzrs).1
              have hwnk : w ∉ Ak := fun hwk => hwz (Finset.mem_singleton.mp (hAsk_eq ▸ Finset.mem_inter.mpr ⟨hws, hwk⟩))
              exact (Finset.mem_union.mp (hArk_un.symm ▸ (Finset.mem_inter.mp hws).2)).resolve_right hwnk
          have hArs_eq : Ar ∩ As = {z} := by
            ext w; simp only [Finset.mem_singleton]
            exact ⟨fun hw => hex1 w hw z hzsk, fun hw => hw ▸ hzrs⟩
          rw [hAr_eq_As, Finset.inter_self] at hArs_eq
          have := congrArg Finset.card hArs_eq; rw [Finset.card_singleton] at this; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hArs_ne
      have hAr2 : Ar.card = 2 := by
        have hu := Finset.card_union_add_card_inter Ar As
        have hle : (Ar ∪ As).card ≤ 4 :=
          (Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right : Ar ⊆ W2) (Finset.inter_subset_right : As ⊆ W2))).trans (le_of_eq hW2c)
        rw [hArs_ne, Finset.card_empty] at hu; omega
      have hyr : y ∈ S r := by
        by_contra hny
        have heq : Ar = (S r).erase x := by
          ext z; simp only [Ar, W2, Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hz, _, hzx, _⟩ => ⟨hzx, hz⟩,
            fun ⟨hzx, hz⟩ => ⟨hz, fun hzy => hny (hzy ▸ hz), hzx, hSsub r hz⟩⟩
        rw [heq] at hAr2
        have := Finset.pred_card_le_card_erase (a := x) (s := S r); have := hSc r; omega
      obtain ⟨a1, h1⟩ := Finset.card_pos.mp hAsk_pos
      obtain ⟨a2, h2⟩ := Finset.card_pos.mp hArk_pos
      have h12 : a1 ≠ a2 := fun h => by
        have hm : a2 ∈ Ar ∩ As := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h2).1, h ▸ (Finset.mem_inter.mp h1).1⟩
        rw [hArs_ne] at hm; exact Finset.notMem_empty _ hm
      exact hmk j s k r (by simp [hsj.symm, hjk, hrj.symm, hsk, hrs.symm, hrk.symm]) y x hyT hxT hyx hxj hyr a1 a2
        (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).2 h12
        (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
        (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1 (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).1
  · push Not at hsplit
    let CT := T.filter (fun x => ∀ i : Fin 4, x ∈ S i)
    have hTi_eq : ∀ i : Fin 4, T ∩ S i = CT := fun i => by
      ext x; simp only [CT, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨hxT, hxi⟩ => ⟨hxT, fun k => hsplit x hxT i k hxi⟩, fun ⟨hxT, hall⟩ => ⟨hxT, hall i⟩⟩
    have hCT_pos : 1 ≤ CT.card := by rw [← hTi_eq 0]; exact hTS_pos 0
    by_cases hCT1 : CT.card = 1
    · right
      have hTc3 : T.card = 3 := by
        have hu := Finset.card_union_add_card_inter T (S 0)
        have hle := (Finset.card_le_card (Finset.union_subset hTsub (hSsub 0))).trans (le_of_eq hW)
        rw [hTi_eq 0, hCT1] at hu; have := hSc 0; omega
      have hdiff2 : (T \ CT).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hTc3, hCT1]
      obtain ⟨u1, hu1, u2, hu2, h12⟩ := exists_two_mem (by omega : 2 ≤ (T \ CT).card)
      have hTdiff_eq : T \ CT = {u1, u2} :=
        (Finset.eq_of_subset_of_card_le (Finset.insert_subset hu1 (Finset.singleton_subset_iff.mpr hu2))
          (by rw [Finset.card_pair h12, hdiff2])).symm
      have hu1T := (Finset.mem_sdiff.mp hu1).1; have hu2T := (Finset.mem_sdiff.mp hu2).1
      refine ⟨u1, u2, hTsub hu1T, hTsub hu2T, h12, hu1T, hu2T, hTc3, fun i => ?_⟩
      have hsub : S i ⊆ W \ {u1, u2} := by
        intro z hzi
        refine Finset.mem_sdiff.mpr ⟨hSsub i hzi, fun hz12 => ?_⟩
        have hzTC : z ∈ T \ CT := hTdiff_eq.symm ▸ hz12
        exact (Finset.mem_sdiff.mp hzTC).2 (hTi_eq i ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hzTC).1, hzi⟩)
      have hW2c : (W \ {u1, u2}).card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.insert_subset (hTsub hu1T) (Finset.singleton_subset_iff.mpr (hTsub hu2T))),
            hW, Finset.card_pair h12]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hW2c]; exact hSc i)
    · left
      obtain ⟨a4, ha4C, a3, ha3C, h43⟩ := exists_two_mem (by omega : 2 ≤ CT.card)
      have ha4T := (Finset.mem_filter.mp ha4C).1; have ha4S := (Finset.mem_filter.mp ha4C).2
      have ha3T := (Finset.mem_filter.mp ha3C).1; have ha3S := (Finset.mem_filter.mp ha3C).2
      let W2 := (W.erase a4).erase a3
      have hW2c : W2.card = 4 := by
        dsimp only [W2]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h43.symm, hTsub ha3T⟩), Finset.card_erase_of_mem (hTsub ha4T), hW]
      have hsubW2 : ∀ i : Fin 4, 2 ≤ (S i ∩ W2).card := fun i => by
        have heq : S i ∩ W2 = ((S i).erase a4).erase a3 := by
          ext z; simp only [W2, Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hz, h3, h4, _⟩ => ⟨h3, h4, hz⟩, fun ⟨h3, h4, hz⟩ => ⟨hz, h3, h4, hSsub i hz⟩⟩
        rw [heq]
        have h1 := Finset.pred_card_le_card_erase (a := a4) (s := S i)
        have h2 := Finset.pred_card_le_card_erase (a := a3) (s := (S i).erase a4)
        have := hSc i; omega
      have hex_t3 : ∃ t3 ∈ T, t3 ≠ a4 ∧ t3 ≠ a3 := by
        have hpos : 0 < ((T.erase a4).erase a3).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h43.symm, ha3T⟩), Finset.card_erase_of_mem ha4T]; omega
        obtain ⟨t3, ht3⟩ := Finset.card_pos.mp hpos
        exact ⟨t3, (Finset.mem_erase.mp (Finset.mem_erase.mp ht3).2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp ht3).2).1, (Finset.mem_erase.mp ht3).1⟩
      obtain ⟨t3, ht3T, ht34, ht33⟩ := hex_t3
      have ht3W2 : t3 ∈ W2 := Finset.mem_erase.mpr ⟨ht33, Finset.mem_erase.mpr ⟨ht34, hTsub ht3T⟩⟩
      let U3 := W2.erase t3
      have hU3c : U3.card = 3 := by dsimp only [U3]; rw [Finset.card_erase_of_mem ht3W2, hW2c]
      by_cases ht3C : t3 ∈ CT
      · have ht3S := (Finset.mem_filter.mp ht3C).2
        have heach : ∀ i : Fin 4, ∃ y ∈ U3, y ∈ S i := fun i => by
          have hpos : 0 < ((S i ∩ W2).erase t3).card := by
            have := Finset.pred_card_le_card_erase (a := t3) (s := S i ∩ W2); have := hsubW2 i; omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          exact ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2⟩,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1⟩
        choose f hfU hfS using heach
        have hcol : ∃ q2 q3 : Fin 4, q2 ≠ q3 ∧ f q2 = f q3 := by
          by_contra hinj; push Not at hinj
          have hcard : (Finset.univ.image f).card = 4 := by
            rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact hinj a b hne h)]; simp
          have hle : (Finset.univ.image f).card ≤ U3.card := Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hfU i))
          omega
        obtain ⟨q2, q3, h23, hfeq⟩ := hcol
        obtain ⟨q1, q4, h12, h13, h42, h43q, h14⟩ := fin4_other_two h23
        exact hmk q1 q2 q3 q4 (by simp [h12, h13, h14, h23, h42.symm, h43q.symm]) a3 a4 ha3T ha4T h43.symm (ha4S q1) (ha3S q4)
          (f q2) t3 (Finset.mem_of_mem_erase (hfU q2)) ht3W2 (Finset.mem_erase.mp (hfU q2)).1
          (hfS q2) (hfeq ▸ hfS q3) (ht3S q3) (ht3S q4)
      · have ht3nS : ∀ i : Fin 4, t3 ∉ S i := fun i hi => ht3C (hTi_eq i ▸ Finset.mem_inter.mpr ⟨ht3T, hi⟩)
        have hsubU3 : ∀ i : Fin 4, S i ∩ W2 ⊆ U3 := fun i z hz =>
          Finset.mem_erase.mpr ⟨fun hzt => ht3nS i (hzt ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩
        have hinter_pos : ∀ i j : Fin 4, 0 < ((S i ∩ W2) ∩ (S j ∩ W2)).card := fun i j => by
          have hu := Finset.card_union_add_card_inter (S i ∩ W2) (S j ∩ W2)
          have hle := (Finset.card_le_card (Finset.union_subset (hsubU3 i) (hsubU3 j))).trans (le_of_eq hU3c)
          have := hsubW2 i; have := hsubW2 j; omega
        by_cases h3big : ∃ q3 : Fin 4, (S q3 ∩ W2).card = 3
        · obtain ⟨q3, hq3c⟩ := h3big
          have hq3U : S q3 ∩ W2 = U3 := Finset.eq_of_subset_of_card_le (hsubU3 q3) (by omega)
          have hq2_ex : ∃ q2 : Fin 4, q2 ≠ q3 := by
            by_cases h : (0 : Fin 4) = q3; exact ⟨1, by omega⟩; exact ⟨0, h⟩
          obtain ⟨q2, h23⟩ := hq2_ex
          obtain ⟨q1, q4, h12, h13, h42, h43q, h14⟩ := fin4_other_two h23
          obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (by have := hsubW2 q4; omega : 0 < (S q4 ∩ W2).card)
          have hpos1 : 0 < ((S q2 ∩ W2).erase a2).card := by
            have := Finset.pred_card_le_card_erase (a := a2) (s := S q2 ∩ W2); have := hsubW2 q2; omega
          obtain ⟨a1, ha1e⟩ := Finset.card_pos.mp hpos1
          have ha1 := Finset.mem_of_mem_erase ha1e
          have ha1q3 : a1 ∈ S q3 ∩ W2 := hq3U.symm ▸ hsubU3 q2 ha1
          have ha2q3 : a2 ∈ S q3 ∩ W2 := hq3U.symm ▸ hsubU3 q4 ha2
          exact hmk q1 q2 q3 q4 (by simp [h12, h13, h14, h23, h42.symm, h43q.symm]) a3 a4 ha3T ha4T h43.symm (ha4S q1) (ha3S q4)
            a1 a2 (Finset.mem_inter.mp ha1).2 (Finset.mem_inter.mp ha2).2 (Finset.mem_erase.mp ha1e).1
            (Finset.mem_inter.mp ha1).1 (Finset.mem_inter.mp ha1q3).1 (Finset.mem_inter.mp ha2q3).1 (Finset.mem_inter.mp ha2).1
        · push Not at h3big
          have hall2 : ∀ i : Fin 4, (S i ∩ W2).card = 2 := fun i => by
            have hle := (Finset.card_le_card (hsubU3 i)).trans (le_of_eq hU3c)
            have := hsubW2 i; have := h3big i; omega
          have hmiss : ∀ i : Fin 4, ∃ m ∈ U3, m ∉ S i ∩ W2 := fun i => by
            have hpos : 0 < (U3 \ (S i ∩ W2)).card := by
              rw [Finset.card_sdiff_of_subset (hsubU3 i), hU3c, hall2 i]; omega
            obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
            exact ⟨m, (Finset.mem_sdiff.mp hm).1, (Finset.mem_sdiff.mp hm).2⟩
          choose m hmU hmnS using hmiss
          have hcol : ∃ q2 q3 : Fin 4, q2 ≠ q3 ∧ m q2 = m q3 := by
            by_contra hinj; push Not at hinj
            have hcard : (Finset.univ.image m).card = 4 := by
              rw [Finset.card_image_of_injective _ (fun a b h => by by_contra hne; exact hinj a b hne h)]; simp
            have hle : (Finset.univ.image m).card ≤ U3.card := Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hmU i))
            omega
          obtain ⟨q2, q3, h23, hmeq⟩ := hcol
          have hS23_eq : S q2 ∩ W2 = S q3 ∩ W2 := by
            have heq : ∀ i : Fin 4, S i ∩ W2 = U3.erase (m i) := fun i =>
              Finset.eq_of_subset_of_card_le
                (fun z hz => Finset.mem_erase.mpr ⟨fun h => hmnS i (h ▸ hz), hsubU3 i hz⟩)
                (by rw [Finset.card_erase_of_mem (hmU i), hU3c, hall2 i])
            rw [heq q2, heq q3, hmeq]
          obtain ⟨q1, q4, h12, h13, h42, h43q, h14⟩ := fin4_other_two h23
          obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (hinter_pos q3 q4)
          have ha2q3 := (Finset.mem_inter.mp ha2).1; have ha2q4 := (Finset.mem_inter.mp ha2).2
          have hpos1 : 0 < ((S q3 ∩ W2).erase a2).card := by
            rw [Finset.card_erase_of_mem ha2q3, hall2 q3]; omega
          obtain ⟨a1, ha1e⟩ := Finset.card_pos.mp hpos1
          have ha1q3 := Finset.mem_of_mem_erase ha1e
          have ha1q2 : a1 ∈ S q2 ∩ W2 := hS23_eq.symm ▸ ha1q3
          exact hmk q1 q2 q3 q4 (by simp [h12, h13, h14, h23, h42.symm, h43q.symm]) a3 a4 ha3T ha4T h43.symm (ha4S q1) (ha3S q4)
            a1 a2 (Finset.mem_inter.mp ha1q3).2 (Finset.mem_inter.mp ha2q3).2 (Finset.mem_erase.mp ha1e).1
            (Finset.mem_inter.mp ha1q2).1 (Finset.mem_inter.mp ha1q3).1 (Finset.mem_inter.mp ha2q3).1 (Finset.mem_inter.mp ha2q4).1

/-! ### Sole Extra Subcase `s = 14, (7, 7)` for `n = 9` -/

set_option maxHeartbeats 1200000 in
/-- Closes the `(7, 7)` split at `s = 14` on `Fin 33` (`k = 4`, `n = 9`). -/
private lemma case_s14_77
    (hH2 : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)), Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ, (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    {P Q G : SimpleGraph (Fin 33)}
    (hcov : ∀ u v : Fin 33, u ≠ v → P.Adj u v ∨ Q.Adj u v ∨ G.Adj u v)
    (hdPQ : ∀ u v, ¬ (P.Adj u v ∧ Q.Adj u v))
    (_hdPG : ∀ u v, ¬ (P.Adj u v ∧ G.Adj u v))
    (_hdQG : ∀ u v, ¬ (Q.Adj u v ∧ G.Adj u v))
    (hnoP : ¬ (cycleGraph 9 ⊑ P))
    (hnoQ : ¬ (cycleGraph 9 ⊑ Q))
    (hnoG : ¬ (cycleGraph 9 ⊑ G))
    (hHB_Q : ∀ T : Finset (Fin 33), (∀ u ∈ T, ∀ v ∈ T, ¬ Q.Adj u v) → T.card ≤ 14)
    (hHB_G : ∀ T : Finset (Fin 33), (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) → T.card ≤ 14)
    {S A_f B_f : Finset (Fin 33)} {b0 : Fin 33}
    (hScard : S.card = 14)
    (hdAB : Disjoint A_f B_f) (hunAB : A_f ∪ B_f = S)
    (hAf7 : A_f.card = 7) (hBf7 : B_f.card = 7) (hb0A : b0 ∈ A_f)
    (hPA : ∀ u ∈ A_f, ∀ v ∈ A_f, u ≠ v → P.Adj u v)
    (hPB : ∀ u ∈ B_f, ∀ v ∈ B_f, u ≠ v → P.Adj u v)
    (hQAB : ∀ u ∈ A_f.erase b0, ∀ v ∈ B_f.erase b0, Q.Adj u v) : False := by
  have hb0nB : b0 ∉ B_f := Finset.disjoint_left.mp hdAB hb0A
  let A_ := A_f.erase b0
  let B_ := B_f
  have hB_er : B_f.erase b0 = B_ := Finset.erase_eq_of_notMem hb0nB
  have hA6 : A_.card = 6 := by dsimp only [A_]; rw [Finset.card_erase_of_mem hb0A, hAf7]
  have hB7 : B_.card = 7 := hBf7
  have hAB_Q : ∀ a ∈ A_, ∀ b ∈ B_, Q.Adj a b := fun a ha b hb => hQAB a ha b (hB_er.symm ▸ hb)
  have hdAB_ : Disjoint A_ B_ := hdAB.mono_left (Finset.erase_subset _ _)
  have ⟨hL13_1, hL13_2A⟩ := lemma_1_3 (k := 4) (by omega) hnoQ hdAB_ (by omega) (by omega) hAB_Q
  have ⟨_, hL13_2B⟩ := lemma_1_3 (k := 4) (by omega) hnoQ hdAB_.symm (by omega) (by omega) (fun b hb a ha => (hAB_Q a ha b hb).symm)
  let O := Finset.univ \ S
  have hO19 : O.card = 19 := by
    dsimp only [O]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
  have hSO_disj : Disjoint S O := Finset.disjoint_sdiff
  have hAfO_disj : Disjoint A_f O := Finset.disjoint_of_subset_left (hunAB ▸ Finset.subset_union_left) hSO_disj
  have hBfO_disj : Disjoint B_f O := Finset.disjoint_of_subset_left (hunAB ▸ Finset.subset_union_right) hSO_disj
  have hAO_disj : Disjoint A_ O := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hAfO_disj
  let JAf := O.filter (fun v => 1 + 2 ≤ (A_f.filter (P.Adj v)).card)
  let JBf := O.filter (fun v => 1 + 2 ≤ (B_f.filter (P.Adj v)).card)
  have hJAf_le : JAf.card ≤ 1 := lemma_1_2 (k := 4) (d := 1) (by omega) (by omega) hnoP hAfO_disj (by omega) hPA
  have hJBf_le : JBf.card ≤ 1 := lemma_1_2 (k := 4) (d := 1) (by omega) (by omega) hnoP hBfO_disj (by omega) hPB
  let O' := O \ (JAf ∪ JBf)
  have hO'_sub : O' ⊆ O := Finset.sdiff_subset
  have hO'_ge17 : 17 ≤ O'.card := by
    have hsub : JAf ∪ JBf ⊆ O := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hu := Finset.card_union_le JAf JBf
    dsimp only [O']; rw [Finset.card_sdiff_of_subset hsub]; omega
  have hPAf_le2 : ∀ v ∈ O', (A_f.filter (P.Adj v)).card ≤ 2 := fun v hv => by
    by_contra h3; push Not at h3
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, by omega⟩))
  have hPBf_le2 : ∀ v ∈ O', (B_f.filter (P.Adj v)).card ≤ 2 := fun v hv => by
    by_contra h3; push Not at h3
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, by omega⟩))
  have hPA_le2 : ∀ v ∈ O', (A_.filter (P.Adj v)).card ≤ 2 := fun v hv =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (hPAf_le2 v hv)
  have hAO'_disj : Disjoint A_ O' := hAO_disj.mono_right hO'_sub
  have hBO'_disj : Disjoint B_ O' := hBfO_disj.mono_right hO'_sub
  -- Partition `O' = X ∪ Y` via `hL13_1`:
  let X := O'.filter (fun v => ∀ a ∈ A_, ¬ Q.Adj v a)
  let Y := O'.filter (fun v => ∀ b ∈ B_, ¬ Q.Adj v b)
  let Z := X ∩ Y
  let X1 := X \ Y
  let Y1 := Y \ X
  have hXsub : X ⊆ O' := Finset.filter_subset _ _
  have hYsub : Y ⊆ O' := Finset.filter_subset _ _
  have hX1sub : X1 ⊆ X := Finset.sdiff_subset
  have hY1sub : Y1 ⊆ Y := Finset.sdiff_subset
  have hXY_un : X ∪ Y = O' := by
    ext v; simp only [Finset.mem_union, X, Y, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      by_cases hA : ∀ a ∈ A_, ¬ Q.Adj v a
      · exact Or.inl ⟨hv, hA⟩
      · push Not at hA
        exact Or.inr ⟨hv, fun b hb hvb => hL13_1 v (Finset.disjoint_right.mp hAO'_disj hv)
          (Finset.disjoint_right.mp hBO'_disj hv) ⟨hA, ⟨b, hb, hvb⟩⟩⟩
  have hX_gdeg : ∀ x ∈ X, 4 ≤ (A_.filter (G.Adj x)).card := fun x hx => by
    have hxO' := (Finset.mem_filter.mp hx).1; have hnoQx := (Finset.mem_filter.mp hx).2
    have hsub : A_ ⊆ A_.filter (P.Adj x) ∪ A_.filter (G.Adj x) := by
      intro a ha; have hne : x ≠ a := fun h => Finset.disjoint_left.mp hAO'_disj (h ▸ ha) hxO'
      rcases hcov x a hne with hP | hQ | hG
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hP⟩)
      · exact False.elim (hnoQx a ha hQ)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hG⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hpa := hPA_le2 x hxO'; omega
  have hY_gdeg : ∀ y ∈ Y, 5 ≤ (B_.filter (G.Adj y)).card := fun y hy => by
    have hyO' := (Finset.mem_filter.mp hy).1; have hnoQy := (Finset.mem_filter.mp hy).2
    have hsub : B_ ⊆ B_.filter (P.Adj y) ∪ B_.filter (G.Adj y) := by
      intro b hb; have hne : y ≠ b := fun h => Finset.disjoint_left.mp hBO'_disj (h ▸ hb) hyO'
      rcases hcov y b hne with hP | hQ | hG
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hP⟩)
      · exact False.elim (hnoQy b hb hQ)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hG⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hpb := hPBf_le2 y hyO'; dsimp only [B_] at hle hB7 ⊢; omega
  -- `DX, EX` in `X1`, `DY, EY` in `Y1`:
  let DX := X1.filter (fun x => 2 ≤ (B_.filter (Q.Adj x)).card)
  let EX := X1 \ DX
  let DY := Y1.filter (fun y => 2 ≤ (A_.filter (Q.Adj y)).card)
  let EY := Y1 \ DY
  have hEX_gdeg : ∀ x ∈ EX, 4 ≤ (B_.filter (G.Adj x)).card := fun x hx => by
    have hxX1 := (Finset.mem_sdiff.mp hx).1; have hnxD := (Finset.mem_sdiff.mp hx).2
    have hxO' := hXsub (hX1sub hxX1)
    have hQle1 : (B_.filter (Q.Adj x)).card ≤ 1 := by
      by_contra h2; push Not at h2; exact hnxD (Finset.mem_filter.mpr ⟨hxX1, by omega⟩)
    have hsub : B_ ⊆ B_.filter (P.Adj x) ∪ B_.filter (Q.Adj x) ∪ B_.filter (G.Adj x) := by
      intro b hb; have hne : x ≠ b := fun h => Finset.disjoint_left.mp hBO'_disj (h ▸ hb) hxO'
      rcases hcov x b hne with hP | hQ | hG
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hP⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hQ⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hG⟩)
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hpb := hPBf_le2 x hxO'; dsimp only [B_] at hle hB7 hQle1 ⊢; omega
  have hEY_Q1 : ∀ y ∈ EY, (A_.filter (Q.Adj y)).card = 1 := fun y hy => by
    have hyY1 := (Finset.mem_sdiff.mp hy).1; have hnyD := (Finset.mem_sdiff.mp hy).2
    have hyO' := hYsub (hY1sub hyY1)
    have hQle1 : (A_.filter (Q.Adj y)).card ≤ 1 := by
      by_contra h2; push Not at h2; exact hnyD (Finset.mem_filter.mpr ⟨hyY1, by omega⟩)
    have hQpos : 0 < (A_.filter (Q.Adj y)).card := by
      have hynX := (Finset.mem_sdiff.mp hyY1).2
      by_contra h0; push Not at h0
      have hnoA : ∀ a ∈ A_, ¬ Q.Adj y a := fun a ha hya => by
        have := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hya⟩⟩; omega
      exact hynX (Finset.mem_filter.mpr ⟨hyO', hnoA⟩)
    omega
  have hEY_gdeg : ∀ y ∈ EY, 3 ≤ (A_.filter (G.Adj y)).card := fun y hy => by
    have hyO' := hYsub (hY1sub (Finset.mem_sdiff.mp hy).1)
    have hQ1 := hEY_Q1 y hy
    have hsub : A_ ⊆ A_.filter (P.Adj y) ∪ A_.filter (Q.Adj y) ∪ A_.filter (G.Adj y) := by
      intro a ha; have hne : y ≠ a := fun h => Finset.disjoint_left.mp hAO'_disj (h ▸ ha) hyO'
      rcases hcov y a hne with hP | hQ | hG
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hP⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hQ⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hG⟩)
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hpa := hPA_le2 y hyO'; omega
  -- `DX.card ≤ 8` (since `A_ ∪ DX` is `Q`-indep) and `DY.card ≤ 7` (since `B_ ∪ DY` is `Q`-indep):
  have hDX_le8 : DX.card ≤ 8 := by
    have hdisj : Disjoint A_ DX := hAO'_disj.mono_right ((Finset.filter_subset _ _).trans (hX1sub.trans hXsub))
    have hQind : ∀ u ∈ A_ ∪ DX, ∀ v ∈ A_ ∪ DX, ¬ Q.Adj u v := by
      intro u hu v hv hQ
      rcases Finset.mem_union.mp hu with huA | huD <;> rcases Finset.mem_union.mp hv with hvA | hvD
      · exact hdPQ u v ⟨hPA u (Finset.mem_of_mem_erase huA) v (Finset.mem_of_mem_erase hvA) (Q.ne_of_adj hQ), hQ⟩
      · exact (Finset.mem_filter.mp (hX1sub (Finset.mem_filter.mp hvD).1)).2 u huA hQ.symm
      · exact (Finset.mem_filter.mp (hX1sub (Finset.mem_filter.mp huD).1)).2 v hvA hQ
      · have huO' := hXsub (hX1sub (Finset.mem_filter.mp huD).1)
        have hvO' := hXsub (hX1sub (Finset.mem_filter.mp hvD).1)
        have h1 := (Finset.mem_filter.mp huD).2; have h2 := (Finset.mem_filter.mp hvD).2
        obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by omega : 0 < (B_.filter (Q.Adj u)).card)
        have h2er : 0 < ((B_.filter (Q.Adj v)).erase b1).card := by
          have := Finset.pred_card_le_card_erase (a := b1) (s := B_.filter (Q.Adj v)); omega
        obtain ⟨b2, hb2⟩ := Finset.card_pos.mp h2er
        exact hL13_2B u v (Q.ne_of_adj hQ)
          (Finset.disjoint_right.mp hBO'_disj huO') (Finset.disjoint_right.mp hAO'_disj huO')
          (Finset.disjoint_right.mp hBO'_disj hvO') (Finset.disjoint_right.mp hAO'_disj hvO')
          hQ b1 (Finset.mem_filter.mp hb1).1 b2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2)).1
          (Finset.mem_erase.mp hb2).1.symm (Finset.mem_filter.mp hb1).2
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb2)).2
    have := hHB_Q (A_ ∪ DX) hQind; rw [Finset.card_union_of_disjoint hdisj, hA6] at this; omega
  have hDY_le7 : DY.card ≤ 7 := by
    have hdisj : Disjoint B_ DY := hBO'_disj.mono_right ((Finset.filter_subset _ _).trans (hY1sub.trans hYsub))
    have hQind : ∀ u ∈ B_ ∪ DY, ∀ v ∈ B_ ∪ DY, ¬ Q.Adj u v := by
      intro u hu v hv hQ
      rcases Finset.mem_union.mp hu with huB | huD <;> rcases Finset.mem_union.mp hv with hvB | hvD
      · exact hdPQ u v ⟨hPB u huB v hvB (Q.ne_of_adj hQ), hQ⟩
      · exact (Finset.mem_filter.mp (hY1sub (Finset.mem_filter.mp hvD).1)).2 u huB hQ.symm
      · exact (Finset.mem_filter.mp (hY1sub (Finset.mem_filter.mp huD).1)).2 v hvB hQ
      · have huO' := hYsub (hY1sub (Finset.mem_filter.mp huD).1)
        have hvO' := hYsub (hY1sub (Finset.mem_filter.mp hvD).1)
        have h1 := (Finset.mem_filter.mp huD).2; have h2 := (Finset.mem_filter.mp hvD).2
        obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (A_.filter (Q.Adj u)).card)
        have h2er : 0 < ((A_.filter (Q.Adj v)).erase a1).card := by
          have := Finset.pred_card_le_card_erase (a := a1) (s := A_.filter (Q.Adj v)); omega
        obtain ⟨a2, ha2⟩ := Finset.card_pos.mp h2er
        exact hL13_2A u v (Q.ne_of_adj hQ)
          (Finset.disjoint_right.mp hAO'_disj huO') (Finset.disjoint_right.mp hBO'_disj huO')
          (Finset.disjoint_right.mp hAO'_disj hvO') (Finset.disjoint_right.mp hBO'_disj hvO')
          hQ a1 (Finset.mem_filter.mp ha1).1 a2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2)).1
          (Finset.mem_erase.mp ha2).1.symm (Finset.mem_filter.mp ha1).2
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha2)).2
    have := hHB_Q (B_ ∪ DY) hQind; rw [Finset.card_union_of_disjoint hdisj, hB7] at this; omega
  have hEX_card : EX.card = X1.card - DX.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hEY_card : EY.card = Y1.card - DY.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  -- Hop-spanning helpers on `A_` (`(nu, 6, 4)` for `2 ≤ nu ≤ 5`) and `B_` (`(nu, 7, 5)` for `2 ≤ nu ≤ 5`):
  have hhopA : ∀ {P : Finset (Fin 33)}, P ⊆ X → 2 ≤ P.card → P.card ≤ 5 →
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ∃ l : List (Fin 33), l.length = 2 * P.card - 1 ∧ l.Nodup ∧
          (∀ w ∈ l, w ∈ P ∪ A_) ∧ l.IsChain G.Adj ∧
          ∃ hne : l ≠ [], l.head hne = u ∧ l.getLast hne = v := by
    intro P hPX h2 h5 u hu v hv huv
    exact hop_path hH2 (hAO'_disj.mono_right (hPX.trans hXsub)).symm
      (fun x hx => hX_gdeg x (hPX hx))
      (hop_mono (nu_max := 5) (w := A_.card) (d := 4) (by omega) (by rw [hA6]) (by rw [hA6]; omega) h2 h5)
      hu hv huv
  have hhopB : ∀ {P : Finset (Fin 33)}, P ⊆ Y → 2 ≤ P.card → P.card ≤ 5 →
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ∃ l : List (Fin 33), l.length = 2 * P.card - 1 ∧ l.Nodup ∧
          (∀ w ∈ l, w ∈ P ∪ B_) ∧ l.IsChain G.Adj ∧
          ∃ hne : l ≠ [], l.head hne = u ∧ l.getLast hne = v := by
    intro P hPY h2 h5 u hu v hv huv
    exact hop_path hH2 (hBO'_disj.mono_right (hPY.trans hYsub)).symm
      (fun y hy => hY_gdeg y (hPY hy))
      (hop_mono (nu_max := 5) (w := B_.card) (d := 5) (by omega) (by rw [hB7]; omega) (by rw [hB7]; omega) h2 h5)
      hu hv huv
  -- Step 1: Show `E_G(X1, Y1) = ∅`!
  have hno_X1Y1 : ∀ x ∈ X1, ∀ y ∈ Y1, ¬ G.Adj x y := by
    intro x hxX1 y hyY1 hGxy
    have hxy : x ≠ y := G.ne_of_adj hGxy
    have hxX := hX1sub hxX1; have hyY := hY1sub hyY1
    have hxO' := hXsub hxX; have hyO' := hYsub hyY
    by_cases hZne : Z.Nonempty
    · obtain ⟨z, hzZ⟩ := hZne
      have hzX := (Finset.mem_inter.mp hzZ).1; have hzY := (Finset.mem_inter.mp hzZ).2
      have hzO' := hXsub hzX
      have hxz : x ≠ z := fun h => (Finset.mem_sdiff.mp hxX1).2 (h ▸ hzY)
      have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp hyY1).2 (h ▸ hzX)
      let Rem := ((O'.erase x).erase y).erase z
      have hRem2 : 2 ≤ Rem.card := by
        dsimp only [Rem]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, hzO'⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyO'⟩), Finset.card_erase_of_mem hxO']; omega
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := exists_two_mem hRem2
      have hv1_ne : v1 ≠ z ∧ v1 ≠ y ∧ v1 ≠ x ∧ v1 ∈ O' :=
        ⟨(Finset.mem_erase.mp hv1).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hv1).2).1,
         (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv1).2).2).1,
         (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv1).2).2).2⟩
      have hv2_ne : v2 ≠ z ∧ v2 ≠ y ∧ v2 ≠ x ∧ v2 ∈ O' :=
        ⟨(Finset.mem_erase.mp hv2).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hv2).2).1,
         (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv2).2).2).1,
         (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv2).2).2).2⟩
      let V2 : Finset (Fin 33) := {v1, v2}
      let XA := V2.filter (· ∈ X)
      let YB := V2 \ XA
      let P1 := insert x (insert z XA)
      let P2 := insert y (insert z YB)
      have hP1X : P1 ⊆ X := by
        intro w hw; simp only [P1, Finset.mem_insert] at hw
        rcases hw with rfl | rfl | hw; exact hxX; exact hzX; exact (Finset.mem_filter.mp hw).2
      have hP2Y : P2 ⊆ Y := by
        intro w hw; simp only [P2, Finset.mem_insert] at hw
        rcases hw with rfl | rfl | hw; exact hyY; exact hzY
        have hwV := (Finset.mem_sdiff.mp hw).1
        have hwO' : w ∈ O' := by simp only [V2, Finset.mem_insert, Finset.mem_singleton] at hwV; rcases hwV with rfl | rfl; exact hv1_ne.2.2.2; exact hv2_ne.2.2.2
        have hwnX : w ∉ X := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨hwV, h⟩)
        exact (Finset.mem_union.mp (hXY_un.symm ▸ hwO')).resolve_left hwnX
      have hP1c : P1.card = 2 + XA.card := by
        have hzx_n : z ∉ XA := fun h => by
          have := (Finset.mem_filter.mp h).1; simp [V2, hv1_ne.1.symm, hv2_ne.1.symm] at this
        have hxx_n : x ∉ insert z XA := by
          simp only [Finset.mem_insert, not_or]; refine ⟨hxz, fun h => ?_⟩
          have := (Finset.mem_filter.mp h).1; simp [V2, hv1_ne.2.2.1.symm, hv2_ne.2.2.1.symm] at this
        dsimp only [P1]; rw [Finset.card_insert_of_notMem hxx_n, Finset.card_insert_of_notMem hzx_n]; omega
      have hP2c : P2.card = 2 + YB.card := by
        have hzy_n : z ∉ YB := fun h => by
          have := (Finset.mem_sdiff.mp h).1; simp [V2, hv1_ne.1.symm, hv2_ne.1.symm] at this
        have hyy_n : y ∉ insert z YB := by
          simp only [Finset.mem_insert, not_or]; refine ⟨hyz, fun h => ?_⟩
          have := (Finset.mem_sdiff.mp h).1; simp [V2, hv1_ne.2.1.symm, hv2_ne.2.1.symm] at this
        dsimp only [P2]; rw [Finset.card_insert_of_notMem hyy_n, Finset.card_insert_of_notMem hzy_n]; omega
      have hsumV2 : XA.card + YB.card = 2 := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        exact Finset.card_pair hv12
      obtain ⟨l1, hl1_len, hl1_nd, hl1_mem, hl1_ch, hl1_ne, hl1_h, hl1_l⟩ :=
        hhopA hP1X (by omega) (by omega) x (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hxz
      obtain ⟨l2, hl2_len, hl2_nd, hl2_mem, hl2_ch, hl2_ne, hl2_h, hl2_l⟩ :=
        hhopB hP2Y (by omega) (by omega) z (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) y (Finset.mem_insert_self _ _) hyz.symm
      cases l2 with
      | nil => exact False.elim (hl2_ne rfl)
      | cons z0 l2t =>
        simp only [List.head_cons] at hl2_h; subst z0
        have hl2t_ne : l2t ≠ [] := by intro h; subst h; simp at hl2_len; omega
        have hl2t_nd : l2t.Nodup := (List.nodup_cons.mp hl2_nd).2
        have hz_not_l2t : z ∉ l2t := (List.nodup_cons.mp hl2_nd).1
        have hl2t_ch : l2t.IsChain G.Adj := hl2_ch.tail
        have hz_hd : G.Adj z (l2t.head hl2t_ne) := by
          cases l2t with
          | nil => exact False.elim (hl2t_ne rfl)
          | cons a rest => exact (List.isChain_cons_cons.mp hl2_ch).1
        have hP12_inter : ∀ w ∈ P1, ∀ w' ∈ P2, w = w' → w = z := by
          intro w hw1 w' hw2 heq; subst heq
          simp only [P1, P2, Finset.mem_insert] at hw1 hw2
          rcases hw1 with rfl | rfl | hw1 <;> rcases hw2 with h | h | hw2
          · exact False.elim (hxy h)
          · exact h
          · have := (Finset.mem_sdiff.mp hw2).1; simp [V2, hv1_ne.2.2.1.symm, hv2_ne.2.2.1.symm] at this
          · rfl
          · rfl
          · rfl
          · have := (Finset.mem_filter.mp hw1).1; rw [h] at this; simp [V2, hv1_ne.2.1.symm, hv2_ne.2.1.symm] at this
          · exact h
          · exact False.elim (Finset.disjoint_left.mp Finset.disjoint_sdiff hw1 hw2)
        refine hnoG (cycle_of_list (by omega) (l1 ++ l2t) (by simp at hl2_len; simp [hl1_len]; omega) ?_ ?_ ?_)
        · rw [List.nodup_append]
          refine ⟨hl1_nd, hl2t_nd, fun u hu v hv heq => ?_⟩
          subst heq
          have hu2 : u ∈ P2 ∪ B_ := hl2_mem u (List.mem_cons_of_mem z hv)
          rcases Finset.mem_union.mp (hl1_mem u hu) with huP1 | huA <;> rcases Finset.mem_union.mp hu2 with huP2 | huB
          · exact hz_not_l2t ((hP12_inter u huP1 u huP2 rfl) ▸ hv)
          · exact Finset.disjoint_left.mp hBO'_disj huB (hXsub (hP1X huP1))
          · exact Finset.disjoint_left.mp hAO'_disj huA (hYsub (hP2Y huP2))
          · exact Finset.disjoint_left.mp hdAB_ huA huB
        · exact isChain_append_of_ne_nil hl1_ne hl2t_ne hl1_ch hl2t_ch (by rw [hl1_l]; exact hz_hd)
        · rw [List.getLast_append_of_ne_nil _ hl2t_ne, List.head_append_of_ne_nil hl1_ne, hl1_h]
          have hlast : l2t.getLast hl2t_ne = y := by simpa [List.getLast_cons hl2t_ne] using hl2_l
          rw [hlast]; exact hGxy.symm
    · -- `Z = ∅`: `X1 = X, Y1 = Y, X1.card + Y1.card ≥ 17`!
      rw [Finset.not_nonempty_iff_eq_empty] at hZne
      have hdXY : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr hZne
      have hX1_eq : X1 = X := Finset.sdiff_eq_self_of_disjoint hdXY
      have hY1_eq : Y1 = Y := Finset.sdiff_eq_self_of_disjoint hdXY.symm
      have hsumXY : X1.card + Y1.card ≥ 17 := by
        rw [hX1_eq, hY1_eq, ← Finset.card_union_of_disjoint hdXY, hXY_un]; exact hO'_ge17
      by_cases hb1 : 4 ≤ Y1.card ∧ ∃ e ∈ EY, e ≠ y
      · obtain ⟨hY4, e, heEY, hey⟩ := hb1
        have heY1 := (Finset.mem_sdiff.mp heEY).1; have heY := hY1sub heY1
        have hcomm : 0 < (A_.filter (G.Adj x) ∩ A_.filter (G.Adj e)).card := by
          have h1 := hX_gdeg x hxX; have h2 := hEY_gdeg e heEY
          have hu := Finset.card_union_add_card_inter (A_.filter (G.Adj x)) (A_.filter (G.Adj e))
          have hle : (A_.filter (G.Adj x) ∪ A_.filter (G.Adj e)).card ≤ 6 :=
            (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (le_of_eq hA6)
          omega
        obtain ⟨a1, ha1⟩ := Finset.card_pos.mp hcomm
        have ha1A := (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).1).1
        have hxa1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).1).2
        have hea1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).2).2
        have hrem : 2 ≤ ((Y1.erase y).erase e).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hey, heY1⟩), Finset.card_erase_of_mem hyY1]; omega
        obtain ⟨y2, hy2, y3, hy3, hy23⟩ := exists_two_mem hrem
        let Q4 : Finset (Fin 33) := {e, y, y2, y3}
        have hQ4c : Q4.card = 4 := by
          have h2ne := Finset.mem_erase.mp hy2; have h2ne' := Finset.mem_erase.mp h2ne.2
          have h3ne := Finset.mem_erase.mp hy3; have h3ne' := Finset.mem_erase.mp h3ne.2
          dsimp only [Q4]
          rw [Finset.card_insert_of_notMem (by simp [hey, h2ne.1.symm, h3ne.1.symm]),
              Finset.card_insert_of_notMem (by simp [h2ne'.1.symm, h3ne'.1.symm]), Finset.card_pair hy23]
        have hQ4Y : Q4 ⊆ Y := by
          intro w hw; simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact heY
          · exact hyY
          · exact hY1sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy2))
          · exact hY1sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy3))
        obtain ⟨l, hlen, hnd, hmem, hch, hne, hh, hl⟩ :=
          hhopB hQ4Y (by omega) (by omega) e (by simp [Q4]) y (by simp [Q4]) hey
        have hxa1_ne : x ≠ a1 := fun h => Finset.disjoint_left.mp hAO'_disj (h ▸ ha1A) hxO'
        refine hnoG (cycle_of_list (by omega) (l ++ [x, a1]) (by simp [hlen, hQ4c]) ?_ ?_ ?_)
        · rw [List.nodup_append]
          refine ⟨hnd, by simp [hxa1_ne], fun u hu v hv heq => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst heq
          rcases hv with rfl | rfl
          · rcases Finset.mem_union.mp (hmem u hu) with huQ | huB
            · exact Finset.disjoint_left.mp hdXY hxX (hQ4Y huQ)
            · exact Finset.disjoint_left.mp hBO'_disj huB hxO'
          · rcases Finset.mem_union.mp (hmem u hu) with huQ | huB
            · exact Finset.disjoint_left.mp hAO'_disj ha1A (hYsub (hQ4Y huQ))
            · exact Finset.disjoint_left.mp hdAB_ ha1A huB
        · exact isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch
            (by simp [List.isChain_cons_cons, hxa1]) (by rw [hl, List.head_cons]; exact hGxy.symm)
        · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head_append_of_ne_nil hne, hh]
          simp [hea1.symm]
      · by_cases hb2 : 4 ≤ X1.card ∧ ∃ w ∈ EX, w ≠ x
        · obtain ⟨hX4, w, hwEX, hwx⟩ := hb2
          have hwX1 := (Finset.mem_sdiff.mp hwEX).1; have hwX := hX1sub hwX1
          have hcomm : 0 < (B_.filter (G.Adj y) ∩ B_.filter (G.Adj w)).card := by
            have h1 := hY_gdeg y hyY; have h2 := hEX_gdeg w hwEX
            have hu := Finset.card_union_add_card_inter (B_.filter (G.Adj y)) (B_.filter (G.Adj w))
            have hle : (B_.filter (G.Adj y) ∪ B_.filter (G.Adj w)).card ≤ 7 :=
              (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (le_of_eq hB7)
            omega
          obtain ⟨b1, hb1⟩ := Finset.card_pos.mp hcomm
          have hb1B := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).1
          have hyb1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).2
          have hwb1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).2).2
          have hrem : 2 ≤ ((X1.erase x).erase w).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwx, hwX1⟩), Finset.card_erase_of_mem hxX1]; omega
          obtain ⟨x2, hx2, x3, hx3, hx23⟩ := exists_two_mem hrem
          let Q4 : Finset (Fin 33) := {w, x, x2, x3}
          have hQ4c : Q4.card = 4 := by
            have h2ne := Finset.mem_erase.mp hx2; have h2ne' := Finset.mem_erase.mp h2ne.2
            have h3ne := Finset.mem_erase.mp hx3; have h3ne' := Finset.mem_erase.mp h3ne.2
            dsimp only [Q4]
            rw [Finset.card_insert_of_notMem (by simp [hwx, h2ne.1.symm, h3ne.1.symm]),
                Finset.card_insert_of_notMem (by simp [h2ne'.1.symm, h3ne'.1.symm]), Finset.card_pair hx23]
          have hQ4X : Q4 ⊆ X := by
            intro u hu; simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact hwX
            · exact hxX
            · exact hX1sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2))
            · exact hX1sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3))
          obtain ⟨l, hlen, hnd, hmem, hch, hne, hh, hl⟩ :=
            hhopA hQ4X (by omega) (by omega) w (by simp [Q4]) x (by simp [Q4]) hwx
          have hyb1_ne : y ≠ b1 := fun h => Finset.disjoint_left.mp hBO'_disj (h ▸ hb1B) hyO'
          refine hnoG (cycle_of_list (by omega) (l ++ [y, b1]) (by simp [hlen, hQ4c]) ?_ ?_ ?_)
          · rw [List.nodup_append]
            refine ⟨hnd, by simp [hyb1_ne], fun u hu v hv heq => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst heq
            rcases hv with rfl | rfl
            · rcases Finset.mem_union.mp (hmem u hu) with huQ | huA
              · exact Finset.disjoint_left.mp hdXY (hQ4X huQ) hyY
              · exact Finset.disjoint_left.mp hAO'_disj huA hyO'
            · rcases Finset.mem_union.mp (hmem u hu) with huQ | huA
              · exact Finset.disjoint_left.mp hBO'_disj hb1B (hXsub (hQ4X huQ))
              · exact Finset.disjoint_left.mp hdAB_ huA hb1B
          · exact isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch
              (by simp [List.isChain_cons_cons, hyb1]) (by rw [hl, List.head_cons]; exact hGxy)
          · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head_append_of_ne_nil hne, hh]
            simp [hwb1.symm]
        · -- Case (b3): `|X1| = 9, |Y1| = 8, EX = {x}, EY = {y}`!
          have hY4 : 4 ≤ Y1.card := by
            by_contra hlt; push Not at hlt
            obtain ⟨w1, hw1, w2, hw2, h12⟩ := exists_two_mem (by omega : 2 ≤ EX.card)
            by_cases h1 : w1 = x
            · exact hb2 ⟨by omega, w2, hw2, fun h => h12 (h1.trans h.symm)⟩
            · exact hb2 ⟨by omega, w1, hw1, h1⟩
          have hX4 : 4 ≤ X1.card := by
            by_contra hlt; push Not at hlt
            obtain ⟨e1, he1, e2, he2, h12⟩ := exists_two_mem (by omega : 2 ≤ EY.card)
            by_cases h1 : e1 = y
            · exact hb1 ⟨by omega, e2, he2, fun h => h12 (h1.trans h.symm)⟩
            · exact hb1 ⟨by omega, e1, he1, h1⟩
          have hEY_le1 : EY.card ≤ 1 := by
            by_contra h2; push Not at h2
            obtain ⟨e1, he1, e2, he2, h12⟩ := exists_two_mem (by omega : 2 ≤ EY.card)
            by_cases h1 : e1 = y
            · exact hb1 ⟨hY4, e2, he2, fun h => h12 (h1.trans h.symm)⟩
            · exact hb1 ⟨hY4, e1, he1, h1⟩
          have hEX_le1 : EX.card ≤ 1 := by
            by_contra h2; push Not at h2
            obtain ⟨w1, hw1, w2, hw2, h12⟩ := exists_two_mem (by omega : 2 ≤ EX.card)
            by_cases h1 : w1 = x
            · exact hb2 ⟨hX4, w2, hw2, fun h => h12 (h1.trans h.symm)⟩
            · exact hb2 ⟨hX4, w1, hw1, h1⟩
          have hX9 : X1.card = 9 := by omega
          have hY8 : Y1.card = 8 := by omega
          have hEX1 : EX.card = 1 := by omega
          have hxEX : x ∈ EX := by
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < EX.card)
            by_cases hwx : w = x; exact hwx ▸ hw
            exact False.elim (hb2 ⟨by omega, w, hw, hwx⟩)
          have hY_er : 3 ≤ (Y1.erase y).card := by rw [Finset.card_erase_of_mem hyY1, hY8]; omega
          obtain ⟨y1, hy1e⟩ := Finset.card_pos.mp (by omega : 0 < (Y1.erase y).card)
          have hy1Y1 := Finset.mem_of_mem_erase hy1e; have hy1ne := (Finset.mem_erase.mp hy1e).1
          have hcomm : 0 < (B_.filter (G.Adj x) ∩ B_.filter (G.Adj y1)).card := by
            have h1 := hEX_gdeg x hxEX; have h2 := hY_gdeg y1 (hY1sub hy1Y1)
            have hu := Finset.card_union_add_card_inter (B_.filter (G.Adj x)) (B_.filter (G.Adj y1))
            have hle : (B_.filter (G.Adj x) ∪ B_.filter (G.Adj y1)).card ≤ 7 :=
              (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (le_of_eq hB7)
            omega
          obtain ⟨b1, hb1⟩ := Finset.card_pos.mp hcomm
          have hb1B := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).1
          have hxb1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).2
          have hy1b1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).2).2
          let B' := B_.erase b1
          have hB'6 : B'.card = 6 := by dsimp only [B']; rw [Finset.card_erase_of_mem hb1B, hB7]
          have hrem : 2 ≤ ((Y1.erase y).erase y1).card := by
            rw [Finset.card_erase_of_mem hy1e, Finset.card_erase_of_mem hyY1, hY8]; omega
          obtain ⟨y2, hy2, y3, hy3, hy23⟩ := exists_two_mem hrem
          let Q4 : Finset (Fin 33) := {y1, y, y2, y3}
          have hQ4c : Q4.card = 4 := by
            have h2ne := Finset.mem_erase.mp hy2; have h2ne' := Finset.mem_erase.mp h2ne.2
            have h3ne := Finset.mem_erase.mp hy3; have h3ne' := Finset.mem_erase.mp h3ne.2
            dsimp only [Q4]
            rw [Finset.card_insert_of_notMem (by simp [hy1ne, h2ne.1.symm, h3ne.1.symm]),
                Finset.card_insert_of_notMem (by simp [h2ne'.1.symm, h3ne'.1.symm]), Finset.card_pair hy23]
          have hQ4Y : Q4 ⊆ Y := by
            intro u hu; simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact hY1sub hy1Y1
            · exact hyY
            · exact hY1sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy2))
            · exact hY1sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy3))
          have hQ4_g4 : ∀ u ∈ Q4, 4 ≤ (B'.filter (G.Adj u)).card := fun u hu => by
            have heq : B'.filter (G.Adj u) = (B_.filter (G.Adj u)).erase b1 := by
              ext b; simp only [B', Finset.mem_filter, Finset.mem_erase]; tauto
            rw [heq]; have := Finset.pred_card_le_card_erase (a := b1) (s := B_.filter (G.Adj u))
            have := hY_gdeg u (hQ4Y hu); omega
          obtain ⟨l, hlen, hnd, hmem, hch, hne, hh, hl⟩ := hop_path hH2
            ((hBO'_disj.mono (Finset.erase_subset _ _) (hQ4Y.trans hYsub)).symm) hQ4_g4
            (Or.inr ⟨by rw [hQ4c]; omega, by rw [hB'6], by rw [hQ4c, hB'6]; omega⟩)
            (by simp [Q4]) (by simp [Q4]) hy1ne
          have hxb1_ne : x ≠ b1 := fun h => Finset.disjoint_left.mp hBO'_disj (h ▸ hb1B) hxO'
          refine hnoG (cycle_of_list (by omega) (l ++ [x, b1]) (by simp [hlen, hQ4c]) ?_ ?_ ?_)
          · rw [List.nodup_append]
            refine ⟨hnd, by simp [hxb1_ne], fun u hu v hv heq => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst heq
            rcases hv with rfl | rfl
            · rcases Finset.mem_union.mp (hmem u hu) with huQ | huB'
              · exact Finset.disjoint_left.mp hdXY hxX (hQ4Y huQ)
              · exact Finset.disjoint_left.mp hBO'_disj (Finset.mem_of_mem_erase huB') hxO'
            · rcases Finset.mem_union.mp (hmem u hu) with huQ | huB'
              · exact Finset.disjoint_left.mp hBO'_disj hb1B (hYsub (hQ4Y huQ))
              · exact (Finset.mem_erase.mp huB').1 rfl
          · exact isChain_append_of_ne_nil hne (List.cons_ne_nil _ _) hch
              (by simp [List.isChain_cons_cons, hxb1]) (by rw [hl, List.head_cons]; exact hGxy.symm)
          · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head_append_of_ne_nil hne, hh]
            simp [hy1b1.symm]
  -- Step 2: Green-independence on `X` (if `|X| ≥ 5`) and `Y` (if `|Y| ≥ 5`):
  have hX_Gind : 5 ≤ X.card → ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := fun hX5 u hu v hv huv => by
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hrem : 3 ≤ (X \ {u, v}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)), Finset.card_pair huv_ne]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let Q5 := insert u (insert v T)
    have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
    have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hQ5c : Q5.card = 5 := by rw [Finset.card_insert_of_notMem (by simp [huv_ne, huT]), Finset.card_insert_of_notMem hvT, hTcard]
    have hQ5X : Q5 ⊆ X := Finset.insert_subset hu (Finset.insert_subset hv (hTsub.trans Finset.sdiff_subset))
    obtain ⟨l, hlen, hnd, _, hch, hne, hh, hl⟩ :=
      hhopA hQ5X (by omega) (by omega) u (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) huv_ne
    exact hnoG (cycle_of_list (by omega) l (by omega) hnd hch (by rw [hl, hh]; exact huv.symm))
  have hY_Gind : 5 ≤ Y.card → ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := fun hY5 u hu v hv huv => by
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hrem : 3 ≤ (Y \ {u, v}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)), Finset.card_pair huv_ne]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let Q5 := insert u (insert v T)
    have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
    have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hQ5c : Q5.card = 5 := by rw [Finset.card_insert_of_notMem (by simp [huv_ne, huT]), Finset.card_insert_of_notMem hvT, hTcard]
    have hQ5Y : Q5 ⊆ Y := Finset.insert_subset hu (Finset.insert_subset hv (hTsub.trans Finset.sdiff_subset))
    obtain ⟨l, hlen, hnd, _, hch, hne, hh, hl⟩ :=
      hhopB hQ5Y (by omega) (by omega) u (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) huv_ne
    exact hnoG (cycle_of_list (by omega) l (by omega) hnd hch (by rw [hl, hh]; exact huv.symm))
  -- If BOTH `|X| ≥ 5` and `|Y| ≥ 5`, then `O' = X ∪ Y` is Green-independent of size `≥ 17 > 14`!
  by_cases hBoth5 : 5 ≤ X.card ∧ 5 ≤ Y.card
  · have hO'_Gind : ∀ u ∈ O', ∀ v ∈ O', ¬ G.Adj u v := by
      intro u hu v hv
      rcases Finset.mem_union.mp (hXY_un.symm ▸ hu) with huX | huY <;> rcases Finset.mem_union.mp (hXY_un.symm ▸ hv) with hvX | hvY
      · exact hX_Gind hBoth5.1 u huX v hvX
      · by_cases huY' : u ∈ Y
        · exact hY_Gind hBoth5.2 u huY' v hvY
        · by_cases hvX' : v ∈ X
          · exact hX_Gind hBoth5.1 u huX v hvX'
          · exact hno_X1Y1 u (Finset.mem_sdiff.mpr ⟨huX, huY'⟩) v (Finset.mem_sdiff.mpr ⟨hvY, hvX'⟩)
      · by_cases hvY' : v ∈ Y
        · exact hY_Gind hBoth5.2 u huY v hvY'
        · by_cases huX' : u ∈ X
          · exact hX_Gind hBoth5.1 u huX' v hvX
          · exact fun h => hno_X1Y1 v (Finset.mem_sdiff.mpr ⟨hvX, hvY'⟩) u (Finset.mem_sdiff.mpr ⟨huY, huX'⟩) h.symm
      · exact hY_Gind hBoth5.2 u huY v hvY
    have := hHB_G O' hO'_Gind; omega
  -- Helper for Case I (`Z ≠ ∅`) and Case II (`Z = ∅`) when one side `U` has card `≤ 4`!
  have hkill_small : ∀ (U V U1 V1 : Finset (Fin 33)) (W W_other : Finset (Fin 33)),
      U ∪ V = O' → U1 = U \ V → V1 = V \ U → U.card ≤ 4 →
      (∀ u ∈ U1, ∀ v ∈ V1, ¬ G.Adj u v) →
      (5 ≤ V.card → ∀ u ∈ V, ∀ v ∈ V, ¬ G.Adj u v) →
      Disjoint W O' → Disjoint W_other O' → Disjoint W W_other →
      W.card = 6 → 6 ≤ W_other.card → W_other.card ≤ 7 →
      (∀ u ∈ U, 4 ≤ (W.filter (G.Adj u)).card) →
      (∀ z ∈ U ∩ V, ∀ e ∈ V1, 0 < (W_other.filter (G.Adj z) ∩ W_other.filter (G.Adj e)).card → True) →
      (∃ e ∈ V1, 3 ≤ (W.filter (G.Adj e)).card ∧
        (∀ z ∈ U ∩ V, 0 < (W_other.filter (G.Adj z) ∩ W_other.filter (G.Adj e)).card) ∧
        (∀ u1 u2 : Fin 33, u1 ∈ W → u2 ∈ W → u1 ≠ u2 → u1 ∈ W.filter (G.Adj e) → u2 ∈ W.filter (G.Adj e) →
          (W.filter (G.Adj e)).card = 3 → (∀ u ∈ U, W.filter (G.Adj u) = W \ {u1, u2}) → False)) → False := by
    intro U V U1 V1 W W_other hUV hU1eq hV1eq hUle4 hnoUV hVG hdWO hdW2O hdWW2 hW6 _ _ hUg _ ⟨e, heV1, heW3, heComm, hExcep⟩
    have hV1c : V1.card = O'.card - U.card := by
      rw [hV1eq, show V \ U = O' \ U by ext z; simp [← hUV]; tauto,
          Finset.card_sdiff_of_subset (by rw [← hUV]; exact Finset.subset_union_left)]
    have hVge5 : 5 ≤ V.card := by
      have := Finset.card_le_card (hV1eq ▸ Finset.sdiff_subset : V1 ⊆ V); omega
    have hV_ind : ∀ u ∈ V, ∀ v ∈ V, ¬ G.Adj u v := hVG hVge5
    have hVle14 : V.card ≤ 14 := hHB_G V hV_ind
    have hU1c : U1.card = O'.card - V.card := by
      rw [hU1eq, show U \ V = O' \ V by ext z; simp [← hUV]; tauto,
          Finset.card_sdiff_of_subset (by rw [← hUV]; exact Finset.subset_union_right)]
    have hU_sub_O' : U ⊆ O' := hUV ▸ Finset.subset_union_left
    have hV_sub_O' : V ⊆ O' := hUV ▸ Finset.subset_union_right
    have heO' : e ∈ O' := hV_sub_O' (hV1eq ▸ Finset.sdiff_subset $ heV1)
    have henU : e ∉ U := (Finset.mem_sdiff.mp (hV1eq ▸ heV1)).2
    have hU_Gclq : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v := by
      intro u hu v hv huv; by_contra hna
      by_cases huV : u ∈ V
      · by_cases hvV : v ∈ V
        · exact False.elim (by
            have h2 : 2 ≤ (U ∩ V).card := Finset.one_lt_card.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, huV⟩, v, Finset.mem_inter.mpr ⟨hv, hvV⟩, huv⟩
            have hu' := Finset.card_union_add_card_inter U V; rw [hUV] at hu'; omega)
        · have hvU1 : v ∈ U1 := hU1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hv, hvV⟩
          have h1 : (U ∩ V).card = 1 := by
            have hu' := Finset.card_union_add_card_inter U V; rw [hUV] at hu'
            have hpos := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, huV⟩⟩; omega
          have hUV_eq : U ∩ V = {u} := (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hu, huV⟩)) (by rw [Finset.card_singleton]; omega)).symm
          have hV14 : V.card = 14 := by have hu' := Finset.card_union_add_card_inter U V; rw [hUV] at hu'; omega
          have hT_ind : ∀ a ∈ insert v V, ∀ b ∈ insert v V, ¬ G.Adj a b := by
            intro a ha b hb
            rcases Finset.mem_insert.mp ha with haeq | haV <;> rcases Finset.mem_insert.mp hb with hbeq | hbV
            · rw [haeq, hbeq]; exact G.loopless.irrefl _
            · rw [haeq]; by_cases hbU : b ∈ U
              · have : b = u := Finset.mem_singleton.mp (hUV_eq ▸ Finset.mem_inter.mpr ⟨hbU, hbV⟩)
                exact this ▸ fun h => hna h.symm
              · exact hnoUV v hvU1 b (hV1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hbV, hbU⟩)
            · rw [hbeq]; by_cases haU : a ∈ U
              · have : a = u := Finset.mem_singleton.mp (hUV_eq ▸ Finset.mem_inter.mpr ⟨haU, haV⟩)
                exact this ▸ hna
              · exact fun h => hnoUV v hvU1 a (hV1eq.symm ▸ Finset.mem_sdiff.mpr ⟨haV, haU⟩) h.symm
            · exact hV_ind a haV b hbV
          have := hHB_G (insert v V) hT_ind; rw [Finset.card_insert_of_notMem hvV, hV14] at this; omega
      · by_cases hvV : v ∈ V
        · have huU1 : u ∈ U1 := hU1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hu, huV⟩
          have h1 : (U ∩ V).card = 1 := by
            have hu' := Finset.card_union_add_card_inter U V; rw [hUV] at hu'
            have hpos := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hvV⟩⟩; omega
          have hUV_eq : U ∩ V = {v} := (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv, hvV⟩)) (by rw [Finset.card_singleton]; omega)).symm
          have hV14 : V.card = 14 := by have hu' := Finset.card_union_add_card_inter U V; rw [hUV] at hu'; omega
          have hT_ind : ∀ a ∈ insert u V, ∀ b ∈ insert u V, ¬ G.Adj a b := by
            intro a ha b hb
            rcases Finset.mem_insert.mp ha with haeq | haV <;> rcases Finset.mem_insert.mp hb with hbeq | hbV
            · rw [haeq, hbeq]; exact G.loopless.irrefl _
            · rw [haeq]; by_cases hbU : b ∈ U
              · have : b = v := Finset.mem_singleton.mp (hUV_eq ▸ Finset.mem_inter.mpr ⟨hbU, hbV⟩)
                exact this ▸ hna
              · exact hnoUV u huU1 b (hV1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hbV, hbU⟩)
            · rw [hbeq]; by_cases haU : a ∈ U
              · have : a = v := Finset.mem_singleton.mp (hUV_eq ▸ Finset.mem_inter.mpr ⟨haU, haV⟩)
                exact this ▸ fun h => hna h.symm
              · exact fun h => hnoUV u huU1 a (hV1eq.symm ▸ Finset.mem_sdiff.mpr ⟨haV, haU⟩) h.symm
            · exact hV_ind a haV b hbV
          have := hHB_G (insert u V) hT_ind; rw [Finset.card_insert_of_notMem huV, hV14] at this; omega
        · have huU1 : u ∈ U1 := hU1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hu, huV⟩
          have hvU1 : v ∈ U1 := hU1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hv, hvV⟩
          have huV1 : u ∉ V1 := fun h => huV (hV1eq ▸ Finset.sdiff_subset $ h)
          have hvV1 : v ∉ V1 := fun h => hvV (hV1eq ▸ Finset.sdiff_subset $ h)
          have hT_ind : ∀ a ∈ insert u (insert v V1), ∀ b ∈ insert u (insert v V1), ¬ G.Adj a b := by
            intro a ha b hb
            simp only [Finset.mem_insert] at ha hb
            rcases ha with haeq | haeq | ha1 <;> rcases hb with hbeq | hbeq | hb1
            · rw [haeq, hbeq]; exact G.loopless.irrefl _
            · rw [haeq, hbeq]; exact hna
            · rw [haeq]; exact hnoUV u huU1 b hb1
            · rw [haeq, hbeq]; exact fun h => hna h.symm
            · rw [haeq, hbeq]; exact G.loopless.irrefl _
            · rw [haeq]; exact hnoUV v hvU1 b hb1
            · rw [hbeq]; exact fun h => hnoUV u huU1 a ha1 h.symm
            · rw [hbeq]; exact fun h => hnoUV v hvU1 a ha1 h.symm
            · exact hV_ind a (hV1eq ▸ Finset.sdiff_subset $ ha1) b (hV1eq ▸ Finset.sdiff_subset $ hb1)
          have := hHB_G (insert u (insert v V1)) hT_ind
          rw [Finset.card_insert_of_notMem (by simp [huv, huV1]), Finset.card_insert_of_notMem hvV1] at this; omega
    by_cases hUVne : (U ∩ V).Nonempty
    · -- Case I: `U ∩ V = {z}`, `|U| = 4`, `U = {x1, x2, x3, z}` is a Green `K_4`!
      obtain ⟨z, hzUV⟩ := hUVne
      have hUVc : (U ∩ V).card = 1 := by
        have hu := Finset.card_union_add_card_inter U V; rw [hUV] at hu
        have hpos := Finset.card_pos.mpr ⟨z, hzUV⟩; omega
      have hU4 : U.card = 4 := by have hu := Finset.card_union_add_card_inter U V; rw [hUV] at hu; omega
      have hzU := (Finset.mem_inter.mp hzUV).1
      have eU := (U.erase z).equivFinOfCardEq (by rw [Finset.card_erase_of_mem hzU, hU4])
      let x1 := (eU.symm 0).1; let x2 := (eU.symm 1).1; let x3 := (eU.symm 2).1
      have hxM : x1 ∈ U ∧ x2 ∈ U ∧ x3 ∈ U :=
        ⟨Finset.mem_of_mem_erase (eU.symm 0).2, Finset.mem_of_mem_erase (eU.symm 1).2, Finset.mem_of_mem_erase (eU.symm 2).2⟩
      have hxnz : x1 ≠ z ∧ x2 ≠ z ∧ x3 ≠ z :=
        ⟨(Finset.mem_erase.mp (eU.symm 0).2).1, (Finset.mem_erase.mp (eU.symm 1).2).1, (Finset.mem_erase.mp (eU.symm 2).2).1⟩
      have hxD : x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 :=
        ⟨fun h => by have := eU.symm.injective (Subtype.ext h); simp at this,
         fun h => by have := eU.symm.injective (Subtype.ext h); simp at this,
         fun h => by have := eU.symm.injective (Subtype.ext h); simp at this⟩
      obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (heComm z hzUV)
      have hb1W2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).1
      have hzb1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).2
      have heb1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).2).2
      obtain ⟨a1, a2, a3, ha1W, ha2W, ha3W, h12, h13, h23, ha3e, ha3x1, hA6⟩ :=
        lemma_A6 hW6 (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (hUg x1 hxM.1) (hUg x2 hxM.2.1) (hUg x3 hxM.2.2) (hUg z hzU) heW3
      have hbuild : ∀ (p2 p3 : Fin 33), p2 ∈ U → p3 ∈ U → x1 ≠ p2 → x1 ≠ p3 → p2 ≠ p3 → p2 ≠ z → p3 ≠ z →
          G.Adj p2 a1 → G.Adj p3 a1 → G.Adj p3 a2 → G.Adj z a2 → False := by
        intro p2 p3 hp2U hp3U h1p2 h1p3 hp23 hp2z hp3z hp2a1 hp3a1 hp3a2 hza2
        let l : List (Fin 33) := [x1, p2, a1, p3, a2, z, b1, e, a3]
        have hnW : ∀ u ∈ O', ∀ w ∈ W, u ≠ w := fun u hu w hw h => Finset.disjoint_left.mp hdWO (h ▸ hw) hu
        have hnW2 : ∀ u ∈ O', ∀ w ∈ W_other, u ≠ w := fun u hu w hw h => Finset.disjoint_left.mp hdW2O (h ▸ hw) hu
        have hWW2 : ∀ w ∈ W, ∀ w' ∈ W_other, w ≠ w' := fun w hw w' hw' h => Finset.disjoint_left.mp hdWW2 hw (h ▸ hw')
        have hne_e : ∀ u ∈ U, u ≠ e := fun u hu h => henU (h ▸ hu)
        have hnd : l.Nodup := by
          dsimp only [l]
          simp [h1p2, hnW _ (hU_sub_O' hxM.1) _ ha1W, h1p3, hnW _ (hU_sub_O' hxM.1) _ ha2W, hxnz.1,
                hnW2 _ (hU_sub_O' hxM.1) _ hb1W2, hne_e _ hxM.1, hnW _ (hU_sub_O' hxM.1) _ ha3W,
                hnW _ (hU_sub_O' hp2U) _ ha1W, hp23, hnW _ (hU_sub_O' hp2U) _ ha2W, hp2z,
                hnW2 _ (hU_sub_O' hp2U) _ hb1W2, hne_e _ hp2U, hnW _ (hU_sub_O' hp2U) _ ha3W,
                (hnW _ (hU_sub_O' hp3U) _ ha1W).symm, h12, (hnW _ (hU_sub_O' hzU) _ ha1W).symm,
                hWW2 _ ha1W _ hb1W2, (hnW _ heO' _ ha1W).symm, h13,
                hnW _ (hU_sub_O' hp3U) _ ha2W, hp3z, hnW2 _ (hU_sub_O' hp3U) _ hb1W2, hne_e _ hp3U, hnW _ (hU_sub_O' hp3U) _ ha3W,
                (hnW _ (hU_sub_O' hzU) _ ha2W).symm, hWW2 _ ha2W _ hb1W2, (hnW _ heO' _ ha2W).symm, h23,
                hnW2 _ (hU_sub_O' hzU) _ hb1W2, hne_e _ hzU, hnW _ (hU_sub_O' hzU) _ ha3W,
                (hnW2 _ heO' _ hb1W2).symm, (hWW2 _ ha3W _ hb1W2).symm, hnW _ heO' _ ha3W]
        have hch : l.IsChain G.Adj := by
          dsimp only [l]
          exact List.IsChain.cons_cons (hU_Gclq x1 hxM.1 p2 hp2U h1p2)
            (List.IsChain.cons_cons hp2a1 (List.IsChain.cons_cons hp3a1.symm
            (List.IsChain.cons_cons hp3a2 (List.IsChain.cons_cons hza2.symm
            (List.IsChain.cons_cons hzb1 (List.IsChain.cons_cons heb1.symm
            (List.IsChain.cons_cons (Finset.mem_filter.mp ha3e).2 (List.isChain_singleton _))))))))
        exact hnoG (cycle_of_list (by omega) l rfl hnd hch (Finset.mem_filter.mp ha3x1).2.symm)
      rcases hA6 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact hbuild x2 x3 hxM.2.1 hxM.2.2 hxD.1 hxD.2.1 hxD.2.2 hxnz.2.1 hxnz.2.2
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h3).2 (Finset.mem_filter.mp h4).2
      · exact hbuild x3 x2 hxM.2.2 hxM.2.1 hxD.2.1 hxD.1 hxD.2.2.symm hxnz.2.2 hxnz.2.1
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h3).2 (Finset.mem_filter.mp h4).2
    · -- Case II: `U ∩ V = ∅`! Then `|U| = 4`, `U = {x0, x1, x2, x3}` is a Green `K_4`!
      rw [Finset.not_nonempty_iff_eq_empty] at hUVne
      have hdUV : Disjoint U V := Finset.disjoint_iff_inter_eq_empty.mpr hUVne
      have hU4 : U.card = 4 := by
        have hu := Finset.card_union_of_disjoint hdUV; rw [hUV] at hu
        have hVle13 : V.card ≤ 13 := by
          by_contra h14; push Not at h14
          obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
          have hu0nV : u0 ∉ V := Finset.disjoint_left.mp hdUV hu0
          have hT_ind : ∀ a ∈ insert u0 V, ∀ b ∈ insert u0 V, ¬ G.Adj a b := by
            intro a ha b hb
            rcases Finset.mem_insert.mp ha with haeq | haV <;> rcases Finset.mem_insert.mp hb with hbeq | hbV
            · rw [haeq, hbeq]; exact G.loopless.irrefl _
            · rw [haeq]; exact hnoUV u0 (hU1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hu0, hu0nV⟩) b
                (hV1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hbV, Finset.disjoint_right.mp hdUV hbV⟩)
            · rw [hbeq]; exact fun h => hnoUV u0 (hU1eq.symm ▸ Finset.mem_sdiff.mpr ⟨hu0, hu0nV⟩) a
                (hV1eq.symm ▸ Finset.mem_sdiff.mpr ⟨haV, Finset.disjoint_right.mp hdUV haV⟩) h.symm
            · exact hV_ind a haV b hbV
          have := hHB_G (insert u0 V) hT_ind; rw [Finset.card_insert_of_notMem hu0nV] at this; omega
        omega
      have eU := U.equivFinOfCardEq hU4
      let xf : Fin 4 → Fin 33 := fun i => (eU.symm i).1
      have hxfU : ∀ i : Fin 4, xf i ∈ U := fun i => (eU.symm i).2
      have hxf_inj : Function.Injective xf := fun i j h => eU.symm.injective (Subtype.ext h)
      rcases lemma_B6 hW6 (Finset.filter_subset _ _) heW3 (fun i => Finset.filter_subset _ _) (fun i => hUg (xf i) (hxfU i)) with
        ⟨q1, q2, q3, q4, hndq, a1, a2, a3, a4, ha1W, ha2W, ha3W, ha4W, hnda, ha4e, ha4q1, ha1q2, ha1q3, ha2q3, ha2q4, ha3q4, ha3e⟩ |
        ⟨u1, u2, hu1W, hu2W, hu12, hu1e, hu2e, he3, hallEq⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hndq hnda
        let p1 := xf q1; let p2 := xf q2; let p3 := xf q3; let p4 := xf q4
        have hp12 : p1 ≠ p2 := fun h => hndq.1.1 (hxf_inj h)
        have hp13 : p1 ≠ p3 := fun h => hndq.1.2.1 (hxf_inj h)
        have hp14 : p1 ≠ p4 := fun h => hndq.1.2.2 (hxf_inj h)
        have hp23 : p2 ≠ p3 := fun h => hndq.2.1.1 (hxf_inj h)
        have hp24 : p2 ≠ p4 := fun h => hndq.2.1.2 (hxf_inj h)
        have hp34 : p3 ≠ p4 := fun h => hndq.2.2 (hxf_inj h)
        let l : List (Fin 33) := [p1, p2, a1, p3, a2, p4, a3, e, a4]
        have hnW : ∀ u ∈ O', ∀ w ∈ W, u ≠ w := fun u hu w hw h => Finset.disjoint_left.mp hdWO (h ▸ hw) hu
        have hne_e : ∀ u ∈ U, u ≠ e := fun u hu h => henU (h ▸ hu)
        have hnd : l.Nodup := by
          dsimp only [l, p1, p2, p3, p4]
          dsimp only [p1, p2, p3, p4] at hp12 hp13 hp14 hp23 hp24 hp34
          simp [hp12, hp13, hp14, hp23, hp24, hp34,
                hnW _ (hU_sub_O' (hxfU q1)) _ ha1W, hnW _ (hU_sub_O' (hxfU q1)) _ ha2W,
                hnW _ (hU_sub_O' (hxfU q1)) _ ha3W, hne_e _ (hxfU q1), hnW _ (hU_sub_O' (hxfU q1)) _ ha4W,
                hnW _ (hU_sub_O' (hxfU q2)) _ ha1W, hnW _ (hU_sub_O' (hxfU q2)) _ ha2W,
                hnW _ (hU_sub_O' (hxfU q2)) _ ha3W, hne_e _ (hxfU q2), hnW _ (hU_sub_O' (hxfU q2)) _ ha4W,
                (hnW _ (hU_sub_O' (hxfU q3)) _ ha1W).symm, hnda.1.1, (hnW _ (hU_sub_O' (hxfU q4)) _ ha1W).symm,
                hnda.1.2.1, (hnW _ heO' _ ha1W).symm, hnda.1.2.2,
                hnW _ (hU_sub_O' (hxfU q3)) _ ha2W, hnW _ (hU_sub_O' (hxfU q3)) _ ha3W, hne_e _ (hxfU q3),
                hnW _ (hU_sub_O' (hxfU q3)) _ ha4W,
                (hnW _ (hU_sub_O' (hxfU q4)) _ ha2W).symm, hnda.2.1.1, (hnW _ heO' _ ha2W).symm, hnda.2.1.2,
                hnW _ (hU_sub_O' (hxfU q4)) _ ha3W, hne_e _ (hxfU q4), hnW _ (hU_sub_O' (hxfU q4)) _ ha4W,
                (hnW _ heO' _ ha3W).symm, hnda.2.2, hnW _ heO' _ ha4W]
        have hch : l.IsChain G.Adj := by
          dsimp only [l]
          exact List.IsChain.cons_cons (hU_Gclq p1 (hxfU q1) p2 (hxfU q2) hp12)
            (List.IsChain.cons_cons (Finset.mem_filter.mp ha1q2).2
            (List.IsChain.cons_cons (Finset.mem_filter.mp ha1q3).2.symm
            (List.IsChain.cons_cons (Finset.mem_filter.mp ha2q3).2
            (List.IsChain.cons_cons (Finset.mem_filter.mp ha2q4).2.symm
            (List.IsChain.cons_cons (Finset.mem_filter.mp ha3q4).2
            (List.IsChain.cons_cons (Finset.mem_filter.mp ha3e).2.symm
            (List.IsChain.cons_cons (Finset.mem_filter.mp ha4e).2 (List.isChain_singleton _))))))))
        exact hnoG (cycle_of_list (by omega) l rfl hnd hch (Finset.mem_filter.mp ha4q1).2.symm)
      · exact hExcep u1 u2 hu1W hu2W hu12 hu1e hu2e he3 (fun u hu => by
          have := hallEq (eU ⟨u, hu⟩)
          simpa [xf] using this)
  -- Dispatch `X.card ≤ 4` vs `Y.card ≤ 4`!
  by_cases hX4 : X.card ≤ 4
  · have hY1_13 : 13 ≤ Y1.card := by
      have : Y1 = O' \ X := by ext z; simp only [Y1, Finset.mem_sdiff, ← hXY_un, Finset.mem_union]; tauto
      rw [this, Finset.card_sdiff_of_subset hXsub]; omega
    have hEY_pos : 0 < EY.card := by omega
    obtain ⟨e, heEY⟩ := Finset.card_pos.mp hEY_pos
    have heY1 := (Finset.mem_sdiff.mp heEY).1; have heY := hY1sub heY1; have heO' := hYsub heY
    refine hkill_small X Y X1 Y1 A_ B_ hXY_un rfl rfl hX4 hno_X1Y1 hY_Gind hAO'_disj hBO'_disj hdAB_ hA6 (by omega) (by omega)
      hX_gdeg (fun _ _ _ _ _ => trivial) ⟨e, heY1, hEY_gdeg e heEY, fun z hzZ => ?_, fun u1 u2 hu1A hu2A hu12 hu1e hu2e he3 hallEq => ?_⟩
    · have h1 := hY_gdeg z (Finset.mem_inter.mp hzZ).2; have h2 := hY_gdeg e heY
      have hu := Finset.card_union_add_card_inter (B_.filter (G.Adj z)) (B_.filter (G.Adj e))
      have hle : (B_.filter (G.Adj z) ∪ B_.filter (G.Adj e)).card ≤ 7 :=
        (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (le_of_eq hB7)
      omega
    · -- Exception on `A_` (`|A_| = 6`): build a `P`-`C_9` in `A_f ∪ {x0, e}`!
      obtain ⟨x0, hx0X⟩ := Finset.card_pos.mp (by
        have hY14 : Y.card ≤ 14 := hHB_G Y (hY_Gind (by have := Finset.card_le_card hY1sub; omega))
        have hu := Finset.card_union_add_card_inter X Y; rw [hXY_un] at hu; omega : 0 < X.card)
      have hx0O' := hXsub hx0X; have hx0_noQ := (Finset.mem_filter.mp hx0X).2
      have hx0_eq := hallEq x0 hx0X
      have hx0_P : ∀ u ∈ ({u1, u2} : Finset (Fin 33)), P.Adj x0 u := fun u hu => by
        have huA : u ∈ A_ := by simp at hu; rcases hu with rfl | rfl; exact hu1A; exact hu2A
        have hne : x0 ≠ u := fun h => Finset.disjoint_left.mp hAO'_disj (h ▸ huA) hx0O'
        have hnoG' : ¬ G.Adj x0 u := fun hG => by
          have hm : u ∈ A_ \ {u1, u2} := hx0_eq ▸ Finset.mem_filter.mpr ⟨huA, hG⟩
          exact (Finset.mem_sdiff.mp hm).2 hu
        rcases hcov x0 u hne with hP | hQ | hG
        · exact hP
        · exact False.elim (hx0_noQ u huA hQ)
        · exact False.elim (hnoG' hG)
      let Te := A_.filter (G.Adj e)
      have hRem_card : (A_ \ Te).card = 3 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hA6, he3]
      have hu0_ex : ∃ u0 ∈ Te, u0 ≠ u1 ∧ u0 ≠ u2 := by
        have hpos : 0 < ((Te.erase u1).erase u2).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2e⟩), Finset.card_erase_of_mem hu1e, he3]; omega
        obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hpos
        exact ⟨u0, (Finset.mem_erase.mp (Finset.mem_erase.mp hu0).2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hu0).2).1, (Finset.mem_erase.mp hu0).1⟩
      obtain ⟨u0, hu0Te, hu01, hu02⟩ := hu0_ex
      have hu0A := (Finset.mem_filter.mp hu0Te).1
      -- In `A_ \ Te` (size 3), every vertex is non-Green to `e`, and `|A_.filter (Q.Adj e)| = 1`, so `≥ 2` are `P`-adj to `e`!
      let Pe := (A_ \ Te).filter (P.Adj e)
      have hPe2 : 2 ≤ Pe.card := by
        have hsub : A_ \ Te ⊆ Pe ∪ A_.filter (Q.Adj e) := by
          intro a ha
          have haA := (Finset.mem_sdiff.mp ha).1; have hanG := (Finset.mem_sdiff.mp ha).2
          have hne : e ≠ a := fun h => Finset.disjoint_left.mp hAO'_disj (h ▸ haA) heO'
          rcases hcov e a hne with hP | hQ | hG
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hP⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, hQ⟩)
          · exact False.elim (hanG (Finset.mem_filter.mpr ⟨haA, hG⟩))
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hQ1 := hEY_Q1 e heEY; omega
      obtain ⟨r1, hr1Pe, r2, hr2Pe, hr12⟩ := exists_two_mem hPe2
      have hr1R := (Finset.mem_filter.mp hr1Pe).1; have her1 := (Finset.mem_filter.mp hr1Pe).2
      have hr2R := (Finset.mem_filter.mp hr2Pe).1; have her2 := (Finset.mem_filter.mp hr2Pe).2
      have hr3_ex : ∃ r3 ∈ A_ \ Te, r3 ≠ r1 ∧ r3 ≠ r2 := by
        have hpos : 0 < (((A_ \ Te).erase r1).erase r2).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, hr2R⟩), Finset.card_erase_of_mem hr1R, hRem_card]; omega
        obtain ⟨r3, hr3⟩ := Finset.card_pos.mp hpos
        exact ⟨r3, (Finset.mem_erase.mp (Finset.mem_erase.mp hr3).2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hr3).2).1, (Finset.mem_erase.mp hr3).1⟩
      obtain ⟨r3, hr3R, hr31, hr32⟩ := hr3_ex
      have hr1A := (Finset.mem_sdiff.mp hr1R).1; have hr2A := (Finset.mem_sdiff.mp hr2R).1; have hr3A := (Finset.mem_sdiff.mp hr3R).1
      have hne_Te : ∀ r ∈ A_ \ Te, ∀ u ∈ Te, r ≠ u := fun r hr u hu h => (Finset.mem_sdiff.mp hr).2 (h ▸ hu)
      have hnAf : ∀ v ∈ O', ∀ a ∈ A_f, v ≠ a := fun v hv a ha h => Finset.disjoint_left.mp hAfO_disj (h ▸ ha) (hO'_sub hv)
      have hne_b0 : ∀ a ∈ A_, a ≠ b0 := fun a ha => (Finset.mem_erase.mp ha).1
      have hx0e : x0 ≠ e := fun h => (Finset.mem_sdiff.mp heY1).2 (h ▸ hx0X)
      let l : List (Fin 33) := [u1, x0, u2, u0, b0, r3, r1, e, r2]
      have hnd : l.Nodup := by
        dsimp only [l]
        simp [(hnAf _ hx0O' _ (Finset.mem_of_mem_erase hu1A)).symm, hu12, hu01.symm, hne_b0 _ hu1A,
              (hne_Te _ hr3R _ hu1e).symm, (hne_Te _ hr1R _ hu1e).symm, (hnAf _ heO' _ (Finset.mem_of_mem_erase hu1A)).symm, (hne_Te _ hr2R _ hu1e).symm,
              hnAf _ hx0O' _ (Finset.mem_of_mem_erase hu2A), hnAf _ hx0O' _ (Finset.mem_of_mem_erase hu0A), hnAf _ hx0O' _ hb0A,
              hnAf _ hx0O' _ (Finset.mem_of_mem_erase hr3A), hnAf _ hx0O' _ (Finset.mem_of_mem_erase hr1A), hx0e, hnAf _ hx0O' _ (Finset.mem_of_mem_erase hr2A),
              hu02.symm, hne_b0 _ hu2A, (hne_Te _ hr3R _ hu2e).symm, (hne_Te _ hr1R _ hu2e).symm, (hnAf _ heO' _ (Finset.mem_of_mem_erase hu2A)).symm, (hne_Te _ hr2R _ hu2e).symm,
              hne_b0 _ hu0A, (hne_Te _ hr3R _ hu0Te).symm, (hne_Te _ hr1R _ hu0Te).symm, (hnAf _ heO' _ (Finset.mem_of_mem_erase hu0A)).symm, (hne_Te _ hr2R _ hu0Te).symm,
              (hne_b0 _ hr3A).symm, (hne_b0 _ hr1A).symm, (hnAf _ heO' _ hb0A).symm, (hne_b0 _ hr2A).symm,
              hr31, (hnAf _ heO' _ (Finset.mem_of_mem_erase hr3A)).symm, hr32,
              (hnAf _ heO' _ (Finset.mem_of_mem_erase hr1A)).symm, hr12, hnAf _ heO' _ (Finset.mem_of_mem_erase hr2A)]
      have hch : l.IsChain P.Adj := by
        dsimp only [l]
        exact List.IsChain.cons_cons (hx0_P u1 (by simp)).symm
          (List.IsChain.cons_cons (hx0_P u2 (by simp))
          (List.IsChain.cons_cons (hPA _ (Finset.mem_of_mem_erase hu2A) _ (Finset.mem_of_mem_erase hu0A) hu02.symm)
          (List.IsChain.cons_cons (hPA _ (Finset.mem_of_mem_erase hu0A) _ hb0A (hne_b0 _ hu0A))
          (List.IsChain.cons_cons (hPA _ hb0A _ (Finset.mem_of_mem_erase hr3A) (hne_b0 _ hr3A).symm)
          (List.IsChain.cons_cons (hPA _ (Finset.mem_of_mem_erase hr3A) _ (Finset.mem_of_mem_erase hr1A) hr31)
          (List.IsChain.cons_cons her1.symm (List.IsChain.cons_cons her2 (List.isChain_singleton _))))))))
      exact hnoP (cycle_of_list (by omega) l rfl hnd hch
        (hPA _ (Finset.mem_of_mem_erase hr2A) _ (Finset.mem_of_mem_erase hu1A) (hne_Te _ hr2R _ hu1e)))
  · -- Symmetric case: `Y.card ≤ 4`! Drop 1 element `b_drop` from `B_` to get a 6-set `B'` with `|B'.filter (G.Adj e)| ≥ 4`!
    have hY4 : Y.card ≤ 4 := by omega
    have hX1_13 : 13 ≤ X1.card := by
      have : X1 = O' \ Y := by ext z; simp only [X1, Finset.mem_sdiff, ← hXY_un, Finset.mem_union]; tauto
      rw [this, Finset.card_sdiff_of_subset hYsub]; omega
    have hEX_pos : 0 < EX.card := by omega
    obtain ⟨e, heEX⟩ := Finset.card_pos.mp hEX_pos
    have heX1 := (Finset.mem_sdiff.mp heEX).1; have heX := hX1sub heX1
    have hb_drop_ex : ∃ b_drop ∈ B_, 4 ≤ ((B_.erase b_drop).filter (G.Adj e)).card := by
      by_cases hall : B_.filter (G.Adj e) = B_
      · obtain ⟨b0', hb0'⟩ := Finset.card_pos.mp (by omega : 0 < B_.card)
        refine ⟨b0', hb0', ?_⟩
        have heq : (B_.erase b0').filter (G.Adj e) = B_.erase b0' := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase, and_iff_left_iff_imp]
          exact fun ⟨_, hb⟩ => (Finset.mem_filter.mp (hall.symm ▸ hb)).2
        rw [heq, Finset.card_erase_of_mem hb0', hB7]; omega
      · have hpos : 0 < (B_ \ B_.filter (G.Adj e)).card := by
          by_contra h0; push Not at h0
          have hsub : B_ ⊆ B_.filter (G.Adj e) := fun b hb => by
            by_contra hnot; have := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, hnot⟩⟩; omega
          exact hall (Finset.Subset.antisymm (Finset.filter_subset _ _) hsub)
        obtain ⟨b0', hb0'⟩ := Finset.card_pos.mp hpos
        refine ⟨b0', (Finset.mem_sdiff.mp hb0').1, ?_⟩
        have heq : (B_.erase b0').filter (G.Adj e) = B_.filter (G.Adj e) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hb⟩, hG⟩ => ⟨hb, hG⟩, fun ⟨hb, hG⟩ => ⟨⟨fun h => (Finset.mem_sdiff.mp hb0').2 (Finset.mem_filter.mpr ⟨h ▸ hb, h ▸ hG⟩), hb⟩, hG⟩⟩
        rw [heq]; exact hEX_gdeg e heEX
    obtain ⟨b_drop, hb_drop, heB'4⟩ := hb_drop_ex
    let B' := B_.erase b_drop
    have hB'6 : B'.card = 6 := by dsimp only [B']; rw [Finset.card_erase_of_mem hb_drop, hB7]
    have hY_B'4 : ∀ y ∈ Y, 4 ≤ (B'.filter (G.Adj y)).card := fun y hy => by
      have heq : B'.filter (G.Adj y) = (B_.filter (G.Adj y)).erase b_drop := by
        ext b; simp only [B', Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq]; have := Finset.pred_card_le_card_erase (a := b_drop) (s := B_.filter (G.Adj y))
      have := hY_gdeg y hy; omega
    have heB'4' : 4 ≤ (B'.filter (G.Adj e)).card := heB'4
    refine hkill_small Y X Y1 X1 B' A_ (Finset.union_comm X Y ▸ hXY_un) rfl rfl hY4
      (fun y hy x hx h => hno_X1Y1 x hx y hy h.symm) hX_Gind
      (hBO'_disj.mono_left (Finset.erase_subset _ _)) hAO'_disj
      (hdAB_.symm.mono_left (Finset.erase_subset _ _)) hB'6 (by omega) (by omega)
      hY_B'4 (fun _ _ _ _ _ => trivial)
      ⟨e, heX1, by omega, fun z hzZ => ?_, fun _ _ _ _ _ _ _ he3 _ => by omega⟩
    · have h1 := hX_gdeg z (Finset.mem_inter.mp hzZ).2; have h2 := hX_gdeg e heX
      have hu := Finset.card_union_add_card_inter (A_.filter (G.Adj z)) (A_.filter (G.Adj e))
      have hle : (A_.filter (G.Adj z) ∪ A_.filter (G.Adj e)).card ≤ 6 :=
        (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (le_of_eq hA6)
      omega

/-! ### Complete Downward Step & Master Theorem `alpha13_h3_main` (`n = 9`) -/

private lemma downward_step_k4
    (hH1 : ∀ k : ℕ, k = 4 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ))
    (hH2 : ∀ (m : ℕ) (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
      (X W : Finset (Fin m)), Disjoint X W →
      (∀ u v : Fin m, F.Adj u v → (u ∈ X ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ X)) →
      ∀ d : ℕ, (∀ x ∈ X, d ≤ (W.filter (F.Adj x)).card) →
        ((X.card = 2 ∧ W.card + 1 ≤ 2 * d) ∨
         (3 ≤ X.card ∧ W.card + 2 ≤ 2 * d ∧
          W.card + 2 + (X.card - 1) * X.card < (X.card - 1) * (d + 2) + X.card)) →
        ∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 →
          ∃ p : F.Walk x1 x2, p.IsPath ∧ p.length = 2 * (X.card - 1))
    {s : ℕ} (hslo : 14 ≤ s) (hshi : s ≤ 15)
    {R B G : SimpleGraph (Fin 33)}
    (hcov : ∀ u v : Fin 33, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ G.Adj u v)
    (hdisjRB : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v))
    (hdisjRG : ∀ u v, ¬ (R.Adj u v ∧ G.Adj u v))
    (hdisjBG : ∀ u v, ¬ (B.Adj u v ∧ G.Adj u v))
    (hnoR : ¬ (cycleGraph 9 ⊑ R))
    (hnoB : ¬ (cycleGraph 9 ⊑ B))
    (hnoG : ¬ (cycleGraph 9 ⊑ G))
    (hHB_R : ∀ T : Finset (Fin 33), (∀ u ∈ T, ∀ v ∈ T, ¬ R.Adj u v) → T.card ≤ s)
    (hHB_B : ∀ T : Finset (Fin 33), (∀ u ∈ T, ∀ v ∈ T, ¬ B.Adj u v) → T.card ≤ s)
    (hHB_G : ∀ T : Finset (Fin 33), (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) → T.card ≤ s)
    {S : Finset (Fin 33)} (hScard : S.card = s)
    (hSG : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) : False := by
  have hkill : ∀ (P Q : SimpleGraph (Fin 33)),
      (∀ u v, u ≠ v → P.Adj u v ∨ Q.Adj u v ∨ G.Adj u v) →
      (∀ u v, ¬ (P.Adj u v ∧ Q.Adj u v)) →
      (∀ u v, ¬ (P.Adj u v ∧ G.Adj u v)) →
      (∀ u v, ¬ (Q.Adj u v ∧ G.Adj u v)) →
      ¬ (cycleGraph 9 ⊑ P) → ¬ (cycleGraph 9 ⊑ Q) →
      (∀ T : Finset (Fin 33), (∀ u ∈ T, ∀ v ∈ T, ¬ Q.Adj u v) → T.card ≤ s) →
      ∀ (A_f B_f : Finset (Fin 33)) (b0 : Fin 33),
        b0 ∈ S → Disjoint A_f B_f → A_f ∪ B_f = S → A_f.card ≤ B_f.card → B_f.card ≤ 8 →
        (B_f.card = 8 → b0 ∈ B_f) →
        (A_f.card = B_f.card → B_f.card < 8 → b0 ∈ A_f) →
        (∀ u ∈ A_f, ∀ v ∈ A_f, u ≠ v → P.Adj u v) →
        (∀ u ∈ B_f, ∀ v ∈ B_f, u ≠ v → P.Adj u v) →
        (∀ u ∈ A_f.erase b0, ∀ v ∈ B_f.erase b0, Q.Adj u v) → False := by
    intro P Q hcov' hdPQ hdPG hdQG hnoP hnoQ hHB_Q A_f B_f b0 hb0S hdAB hunAB hABle hBle hb0_8 hb0_eq hPA hPB hQAB
    by_cases hbf8 : B_f.card = 8
    · exact downward_step_bf8 hH1 hH2 (k := 4) rfl hslo hshi hcov' hdPQ hdPG hdQG hnoP hnoQ hnoG
        hHB_Q hHB_G hScard hSG hb0S hdAB hunAB hABle hBle hbf8 hb0_8 hb0_eq hPA hPB hQAB
    · have hsum : A_f.card + B_f.card = s := by rw [← Finset.card_union_of_disjoint hdAB, hunAB, hScard]
      have hs14 : s = 14 := by omega
      have hAf7 : A_f.card = 7 := by omega
      have hBf7 : B_f.card = 7 := by omega
      have hb0A : b0 ∈ A_f := hb0_eq (by omega) (by omega)
      exact case_s14_77 hH2 hcov' hdPQ hdPG hdQG hnoP hnoQ hnoG
        (fun T hT => by have := hHB_Q T hT; omega) (fun T hT => by have := hHB_G T hT; omega)
        (by omega) hdAB hunAB hAf7 hBf7 hb0A hPA hPB hQAB
  rcases lemma_1_1 hH1 (k := 4) rfl (by omega) (by omega)
      (fun u hu v hv hne => (hcov u v hne).imp_right (fun h => h.resolve_right (hSG u hu v hv)))
      (fun u _ v _ => hdisjRB u v) hnoR hnoB with
    ⟨A_f, B_f, b0, hb0, hd, hun, hAB, hB, hb8, hbeq, h1, h2, h3⟩ |
    ⟨A_f, B_f, b0, hb0, hd, hun, hAB, hB, hb8, hbeq, h1, h2, h3⟩
  · exact hkill R B hcov hdisjRB hdisjRG hdisjBG hnoR hnoB hHB_B A_f B_f b0 hb0 hd hun hAB hB hb8 hbeq h1 h2 h3
  · exact hkill B R (fun u v hne => by rcases hcov u v hne with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      (fun u v h => hdisjRB u v h.symm) hdisjBG hdisjRG hnoB hnoR hHB_R A_f B_f b0 hb0 hd hun hAB hB hb8 hbeq h1 h2 h3

/-- Master theorem (`H3`): `Alpha13` (`α(c i) ≤ 13` on `Fin 33`) from `H1` and `H2`. -/
theorem alpha13_h3_main :
    (∀ G : SimpleGraph (Fin 13),
      ∃ L : ℕ, 9 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ)) →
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
    ∀ c : Fin 3 → SimpleGraph (Fin 33),
      (⊤ : SimpleGraph (Fin 33)) = ⨆ i, c i →
      (∀ j1 j2 : Fin 3, j1 ≠ j2 → Disjoint (c j1) (c j2)) →
      (∀ i, ¬ (cycleGraph 9 ⊑ c i)) →
      ∀ i, ∀ S : Finset (Fin 33),
        (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) → S.card ≤ 13 := by
  intro hH1 hH2 c hc1 hc2 hno i S hSind
  have hH1' : ∀ k : ℕ, k = 4 → ∀ G : SimpleGraph (Fin (3 * k + 1)),
      ∃ L : ℕ, 2 * k + 1 ≤ L ∧ (cycleGraph L ⊑ G ∨ cycleGraph L ⊑ Gᶜ) := by
    intro k hk; subst hk; exact hH1
  have hcov : ∀ u v : Fin 33, u ≠ v → (c 0).Adj u v ∨ (c 1).Adj u v ∨ (c 2).Adj u v := by
    intro u v huv
    have htop : (⊤ : SimpleGraph (Fin 33)).Adj u v := huv
    rw [hc1] at htop
    obtain ⟨j, hj⟩ := SimpleGraph.iSup_adj.mp htop
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  have hdisj : ∀ j1 j2 : Fin 3, j1 ≠ j2 → ∀ u v, ¬ ((c j1).Adj u v ∧ (c j2).Adj u v) := by
    intro j1 j2 hne u v ⟨h1, h2⟩
    have hd := hc2 j1 j2 hne
    have hbot : (c j1 ⊓ c j2).Adj u v := ⟨h1, h2⟩
    rw [disjoint_iff.mp hd] at hbot; exact hbot
  -- Step 1: `α(c j) ≤ 15` for all `j : Fin 3` via `univ_lemma_A`!
  have h15 : ∀ j : Fin 3, ∀ T : Finset (Fin 33), (∀ u ∈ T, ∀ v ∈ T, ¬ (c j).Adj u v) → T.card ≤ 15 := by
    intro j T hTind
    fin_cases j
    · exact univ_lemma_A hH1' hH2 (k := 4) rfl
        (fun u v hne => by rcases hcov u v hne with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
        (hdisj 1 2 (by decide)) (hdisj 1 0 (by decide)) (hdisj 2 0 (by decide))
        (hno 1) (hno 2) (hno 0) hTind
    · exact univ_lemma_A hH1' hH2 (k := 4) rfl
        (fun u v hne => by rcases hcov u v hne with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        (hdisj 0 2 (by decide)) (hdisj 0 1 (by decide)) (hdisj 2 1 (by decide))
        (hno 0) (hno 2) (hno 1) hTind
    · exact univ_lemma_A hH1' hH2 (k := 4) rfl hcov
        (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 1 2 (by decide))
        (hno 0) (hno 1) (hno 2) hTind
  -- Step 2: `α(c j) ≤ 14` for all `j : Fin 3` via `downward_step_k4` at `s = 15`!
  have h14 : ∀ j : Fin 3, ∀ T : Finset (Fin 33), (∀ u ∈ T, ∀ v ∈ T, ¬ (c j).Adj u v) → T.card ≤ 14 := by
    intro j T hTind
    have hle := h15 j T hTind
    by_contra hgt; push Not at hgt
    have heq : T.card = 15 := by omega
    fin_cases j
    · exact downward_step_k4 hH1' hH2 (by omega) (by omega)
        (fun u v hne => by rcases hcov u v hne with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
        (hdisj 1 2 (by decide)) (hdisj 1 0 (by decide)) (hdisj 2 0 (by decide))
        (hno 1) (hno 2) (hno 0) (h15 1) (h15 2) (h15 0) heq hTind
    · exact downward_step_k4 hH1' hH2 (by omega) (by omega)
        (fun u v hne => by rcases hcov u v hne with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        (hdisj 0 2 (by decide)) (hdisj 0 1 (by decide)) (hdisj 2 1 (by decide))
        (hno 0) (hno 2) (hno 1) (h15 0) (h15 2) (h15 1) heq hTind
    · exact downward_step_k4 hH1' hH2 (by omega) (by omega) hcov
        (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 1 2 (by decide))
        (hno 0) (hno 1) (hno 2) (h15 0) (h15 1) (h15 2) heq hTind
  -- Step 3: `α(c i) ≤ 13` via `downward_step_k4` at `s = 14`!
  have hle := h14 i S hSind
  by_contra hgt; push Not at hgt
  have heq : S.card = 14 := by omega
  fin_cases i
  · exact downward_step_k4 hH1' hH2 (by omega) (by omega)
      (fun u v hne => by rcases hcov u v hne with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      (hdisj 1 2 (by decide)) (hdisj 1 0 (by decide)) (hdisj 2 0 (by decide))
      (hno 1) (hno 2) (hno 0) (h14 1) (h14 2) (h14 0) heq hSind
  · exact downward_step_k4 hH1' hH2 (by omega) (by omega)
      (fun u v hne => by rcases hcov u v hne with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      (hdisj 0 2 (by decide)) (hdisj 0 1 (by decide)) (hdisj 2 1 (by decide))
      (hno 0) (hno 2) (hno 1) (h14 0) (h14 2) (h14 1) heq hSind
  · exact downward_step_k4 hH1' hH2 (by omega) (by omega) hcov
      (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 1 2 (by decide))
      (hno 0) (hno 1) (hno 2) (h14 0) (h14 1) (h14 2) heq hSind

end N9Alpha13H3

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := fun h1 h2 c hc => N9Alpha13H3.alpha13_h3_main h1 h2 c hc.1 hc.2
