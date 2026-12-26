import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1` (Sharp O-O v3 `4, 8, 11, 14` + Sharp `P_2` `d >= 6, 8` Oracle)
-/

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

/-! ### Part 1: Universal 2-Cross-Edge Cycle & 4-Clique Bound (`4 * e(O1, O2) <= L1 * L2`) -/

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

/-! ### Part 2: Generalized Zig-Zag Detour Chain -/

/-- General inductive zig-zag chain on `(O1, O2)` for arbitrary strictly increasing `a : Fin (2*q+1) → ℕ`
(on `O1`, `< L1`) and `c : Fin (2*q+1) → ℕ` (on `O2`, `< L2`) with `f1 (a i) ~ f2 (c i)`.
Starts at `f1 (a 0)` and ends at `f2 (c (2*q))` (empty when `q = 0`), with length
`∑ j ∈ Finset.range q, (a (2*j+1) - a (2*j) + (c (2*j+2) - c (2*j+1))) + 2 * q`. -/
private lemma exists_zigzag_even {V : Type*} {G : SimpleGraph V}
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 2 ≤ L1) (hL2 : 2 ≤ L2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1))) :
    ∀ (q : ℕ) (a c : Fin (2 * q + 1) → ℕ),
      StrictMono a → StrictMono c →
      (ha : ∀ i, a i < L1) → (hc : ∀ i, c i < L2) →
      (∀ i, G.Adj (f1 ⟨a i, ha i⟩) (f2 ⟨c i, hc i⟩)) →
      ∃ dl : List V,
        dl.length = (∑ j : Fin q,
          (a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩ +
           (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩))) + 2 * q ∧
        dl.Nodup ∧ dl.IsChain G.Adj ∧
        (∀ hne : dl ≠ [], dl.head hne = f1 ⟨a ⟨0, by omega⟩, ha _⟩ ∧
          dl.getLast hne = f2 ⟨c ⟨2 * q, by omega⟩, hc _⟩) ∧
        (∀ w ∈ dl,
          (∃ (u : ℕ) (hu : u < L1), a ⟨0, by omega⟩ ≤ u ∧ u < a ⟨2 * q, by omega⟩ ∧ w = f1 ⟨u, hu⟩) ∨
          (∃ (u : ℕ) (hu : u < L2), c ⟨0, by omega⟩ < u ∧ u ≤ c ⟨2 * q, by omega⟩ ∧ w = f2 ⟨u, hu⟩)) := by
  intro q
  induction q with
  | zero =>
    intro a c _ _ _ _ _
    exact ⟨[], by simp, List.nodup_nil, List.isChain_nil, fun h => absurd rfl h, fun _ h => by simp at h⟩
  | succ q ih =>
    intro a c hma hmc ha hc hadj
    let a' : Fin (2 * q + 1) → ℕ := fun i => a ⟨i.val, by omega⟩
    let c' : Fin (2 * q + 1) → ℕ := fun i => c ⟨i.val, by omega⟩
    have hma' : StrictMono a' := fun i j hij => hma (Fin.mk_lt_mk.mpr hij)
    have hmc' : StrictMono c' := fun i j hij => hmc (Fin.mk_lt_mk.mpr hij)
    obtain ⟨dl0, hlen0, hnd0, hch0, hend0, hmem0⟩ :=
      ih a' c' hma' hmc' (fun i => ha _) (fun i => hc _) (fun i => hadj _)
    let a0 := a ⟨2 * q, by omega⟩
    let a1 := a ⟨2 * q + 1, by omega⟩
    let a2 := a ⟨2 * q + 2, by omega⟩
    let c0 := c ⟨2 * q, by omega⟩
    let c1 := c ⟨2 * q + 1, by omega⟩
    let c2 := c ⟨2 * q + 2, by omega⟩
    have ha01 : a0 < a1 := hma (Fin.mk_lt_mk.mpr (by omega))
    have ha12 : a1 < a2 := hma (Fin.mk_lt_mk.mpr (by omega))
    have hc01 : c0 < c1 := hmc (Fin.mk_lt_mk.mpr (by omega))
    have hc12 : c1 < c2 := hmc (Fin.mk_lt_mk.mpr (by omega))
    have ha0_ge : a ⟨0, by omega⟩ ≤ a0 := by
      by_cases hq0 : q = 0
      · subst hq0; exact le_refl _
      · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
    have hc0_ge : c ⟨0, by omega⟩ ≤ c0 := by
      by_cases hq0 : q = 0
      · subst hq0; exact le_refl _
      · exact le_of_lt (hmc (Fin.mk_lt_mk.mpr (by omega)))
    have ha2_lt : a2 < L1 := ha ⟨2 * q + 2, by omega⟩
    have hc2_lt : c2 < L2 := hc ⟨2 * q + 2, by omega⟩
    let seg1 : List V := fwdArc f1 a0 (a1 - a0 + 1)
    let seg2 : List V := fwdArc f2 c1 (c2 - c1 + 1)
    have hseg1_len : seg1.length = a1 - a0 + 1 := fwdArc_len _ _ _
    have hseg2_len : seg2.length = c2 - c1 + 1 := fwdArc_len _ _ _
    have hseg1_ne : seg1 ≠ [] := by intro h; simp [h] at hseg1_len
    have hseg2_ne : seg2 ≠ [] := by intro h; simp [h] at hseg2_len
    have hseg1_nd : seg1.Nodup := fwdArc_nodup f1 hf1 _ _ (by omega)
    have hseg2_nd : seg2.Nodup := fwdArc_nodup f2 hf2 _ _ (by omega)
    have hseg1_ch : seg1.IsChain G.Adj := fwdArc_chain hL1 f1 hcyc1 _ _
    have hseg2_ch : seg2.IsChain G.Adj := fwdArc_chain hL2 f2 hcyc2 _ _
    have hseg1_head : seg1.head hseg1_ne = f1 ⟨a0, by omega⟩ := by
      rw [fwdArc_head _ _ _ hseg1_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hseg1_last : seg1.getLast hseg1_ne = f1 ⟨a1, by omega⟩ := by
      rw [fwdArc_last _ _ _ hseg1_ne]; congr 1; apply Fin.ext
      change (a0 + (a1 - a0 + 1 - 1)) % L1 = a1
      rw [show a0 + (a1 - a0 + 1 - 1) = a1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hseg2_head : seg2.head hseg2_ne = f2 ⟨c1, by omega⟩ := by
      rw [fwdArc_head _ _ _ hseg2_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hseg2_last : seg2.getLast hseg2_ne = f2 ⟨c2, by omega⟩ := by
      rw [fwdArc_last _ _ _ hseg2_ne]; congr 1; apply Fin.ext
      change (c1 + (c2 - c1 + 1 - 1)) % L2 = c2
      rw [show c1 + (c2 - c1 + 1 - 1) = c2 by omega, Nat.mod_eq_of_lt (by omega)]
    have hseg12_ch : (seg1 ++ seg2).IsChain G.Adj := by
      apply isChain_append seg1 seg2 hseg1_ch hseg2_ch
      intro _ _; rw [hseg1_last, hseg2_head]; exact hadj ⟨2 * q + 1, by omega⟩
    have hseg1_mem : ∀ w ∈ seg1, ∃ (u : ℕ) (hu : u < L1), a0 ≤ u ∧ u ≤ a1 ∧ w = f1 ⟨u, hu⟩ := by
      intro w hw; simp only [seg1, fwdArc, List.mem_map, List.mem_range] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨a0 + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hseg2_mem : ∀ w ∈ seg2, ∃ (u : ℕ) (hu : u < L2), c1 ≤ u ∧ u ≤ c2 ∧ w = f2 ⟨u, hu⟩ := by
      intro w hw; simp only [seg2, fwdArc, List.mem_map, List.mem_range] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      refine ⟨c1 + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hseg12_nd : (seg1 ++ seg2).Nodup := by
      rw [List.nodup_append]; refine ⟨hseg1_nd, hseg2_nd, ?_⟩
      intro x hx y hy heq; subst heq
      obtain ⟨u1, hu1, _, _, rfl⟩ := hseg1_mem x hx
      obtain ⟨u2, hu2, _, _, h2⟩ := hseg2_mem _ hy
      exact hdisj _ _ h2
    let dl := dl0 ++ (seg1 ++ seg2)
    refine ⟨dl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [dl, List.length_append, hlen0, hseg1_len, hseg2_len, Fin.val_castSucc, Fin.val_last,
        a', c', a0, a1, c1, c2]
      omega
    · rw [List.nodup_append]; refine ⟨hnd0, hseg12_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hmem0 x hx with ⟨u0, hu0, _, hu0_lt, rfl⟩ | ⟨u0, hu0, _, hu0_le, rfl⟩
      · rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨u1, hu1, hu1_ge, _, h1⟩ := hseg1_mem _ hy1
          have hfv : u0 = u1 := congrArg Fin.val (hf1 h1)
          dsimp only [a', a0] at hu0_lt hu1_ge; omega
        · obtain ⟨u2, hu2, _, _, h2⟩ := hseg2_mem _ hy2
          exact hdisj _ _ h2
      · rcases List.mem_append.mp hy with hy1 | hy2
        · obtain ⟨u1, hu1, _, _, h1⟩ := hseg1_mem _ hy1
          exact (hdisj _ _ h1.symm).elim
        · obtain ⟨u2, hu2, hu2_ge, _, h2⟩ := hseg2_mem _ hy2
          have hfv : u0 = u2 := congrArg Fin.val (hf2 h2)
          dsimp only [c', c0, c1] at hu0_le hu2_ge hc01; omega
    · apply isChain_append dl0 (seg1 ++ seg2) hch0 hseg12_ch
      intro hne0 _
      rw [(hend0 hne0).2, List.head_append_of_ne_nil hseg1_ne, hseg1_head]
      exact (hadj ⟨2 * q, by omega⟩).symm
    · intro hne; constructor
      · by_cases h0 : dl0 = []
        · have hq0 : q = 0 := by
            have := congrArg List.length h0; simp only [List.length_nil, hlen0] at this; omega
          have ha0_eq : a0 = a ⟨0, by omega⟩ := by dsimp only [a0]; congr 1; exact Fin.ext (by simp [hq0])
          simp only [dl, h0, List.nil_append, List.head_append_of_ne_nil hseg1_ne, hseg1_head]
          congr 1; exact Fin.ext ha0_eq
        · simp only [dl, List.head_append_of_ne_nil h0, (hend0 h0).1]; rfl
      · have hne12 : seg1 ++ seg2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hseg2_ne
        simp only [dl, List.getLast_append_of_ne_nil _ hne12, List.getLast_append_of_ne_nil _ hseg2_ne, hseg2_last]
        congr 1
    · have ha2_eq : ∀ h, a ⟨2 * (q + 1), h⟩ = a2 := fun h => congrArg a (Fin.ext (by dsimp only; omega))
      have hc2_eq : ∀ h, c ⟨2 * (q + 1), h⟩ = c2 := fun h => congrArg c (Fin.ext (by dsimp only; omega))
      intro w hw
      simp only [ha2_eq, hc2_eq]
      rcases List.mem_append.mp hw with hw0 | hw12
      · rcases hmem0 w hw0 with ⟨u, hu, h1, h2, rfl⟩ | ⟨u, hu, h1, h2, rfl⟩
        · left; exact ⟨u, hu, h1, by dsimp only [a', a0, a1, a2] at h2 ha01 ha12 ⊢; omega, rfl⟩
        · right; exact ⟨u, hu, h1, by dsimp only [c', c0, c1, c2] at h2 hc01 hc12 ⊢; omega, rfl⟩
      · rcases List.mem_append.mp hw12 with hw1 | hw2
        · obtain ⟨u, hu, h1, h2, rfl⟩ := hseg1_mem w hw1
          left; exact ⟨u, hu, by dsimp only [a0] at ha0_ge h1; omega, by dsimp only [a1, a2] at ha12 h2; omega, rfl⟩
        · obtain ⟨u, hu, h1, h2, rfl⟩ := hseg2_mem w hw2
          right; exact ⟨u, hu, by dsimp only [c0, c1] at hc0_ge hc01 h1; omega, by dsimp only [c2] at h2; omega, rfl⟩

private lemma sum_zigzag_eq : ∀ (q : ℕ) (b : Fin (2 * q + 1) → ℕ), StrictMono b →
    ∑ j : Fin q, (b ⟨2 * j.val + 1, by omega⟩ - b ⟨2 * j.val, by omega⟩ +
      (b ⟨2 * j.val + 2, by omega⟩ - b ⟨2 * j.val + 1, by omega⟩)) =
    b ⟨2 * q, by omega⟩ - b ⟨0, by omega⟩ := by
  intro q
  induction q with
  | zero => intro b _; simp
  | succ t ih =>
    intro b hmono
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i => b ⟨i.val, by omega⟩) (fun i j hij => hmono (Fin.mk_lt_mk.mpr hij))
    have h0 : b ⟨0, by omega⟩ ≤ b ⟨2 * t, by omega⟩ := by
      by_cases ht : t = 0
      · subst ht; exact le_refl _
      · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have h1 : b ⟨2 * t, by omega⟩ < b ⟨2 * t + 1, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h2 : b ⟨2 * t + 1, by omega⟩ < b ⟨2 * t + 2, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h2t : b ⟨2 * (t + 1), by omega⟩ = b ⟨2 * t + 2, by omega⟩ := congrArg b (Fin.ext (by dsimp only; omega))
    simp only [Fin.val_castSucc, Fin.val_last] at hih ⊢; rw [h2t]; omega

/-! ### Part 3: Sharp Equal-Length O-O Bound (`e(O1, O2) <= 4 * L`) -/

/-- Exact 1-pivot cycle for `L1 = L2 = L` with odd number `2*q + 1 = 2*r - 3` of rungs in `(2*r, L)`. -/
private lemma eq_detour_odd {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r < L)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (b : Fin (2 * (r - 2) + 1) → ℕ) (hmono : StrictMono b)
    (hlo : 2 * r < b ⟨0, by omega⟩) (hhi : ∀ i, b i < L)
    (hadj : ∀ i, G.Adj (f1 ⟨b i, hhi i⟩) (f2 ⟨b i, hhi i⟩)) : False := by
  let q := r - 2
  have h2q : 2 * q + 1 = 2 * r - 3 := by dsimp only [q]; omega
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q b b hmono hmono hhi hhi hadj
  have hdl_sum : dl.length = b ⟨2 * q, by omega⟩ - b ⟨0, by omega⟩ + 2 * q := by
    rw [hdl_len, sum_zigzag_eq q b hmono]
  let b0 := b ⟨0, by omega⟩
  let b2q := b ⟨2 * q, by omega⟩
  have hb0_le : b0 ≤ b2q := by
    by_cases hq0 : q = 0
    · exact le_of_eq (congrArg b (Fin.ext (by simp [hq0])))
    · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
  have hb2q_lt : b2q < L := hhi ⟨2 * q, by omega⟩
  let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (b0 - 2 * r + 1)
  let Pend : List V := fwdArc f1 b2q (L - b2q)
  let vs := (P0 ++ dl) ++ Pend
  have hP0_len : P0.length = b0 - 2 * r + 2 := by simp [P0, fwdArc_len]
  have hPend_len : Pend.length = L - b2q := fwdArc_len _ _ _
  have hvs_len : vs.length = L - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl_sum, hPend_len]
    dsimp only [b0, b2q, q] at hb0_le hb2q_lt hlo ⊢; omega
  have hP0_arc_ne : fwdArc f2 (2 * r) (b0 - 2 * r + 1) ≠ [] := by intro h; have := congrArg List.length h; simp [fwdArc_len] at this
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; rw [hPend_len, List.length_nil] at this; omega
  have hP0_mem : ∀ w ∈ P0, w = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L), 2 * r ≤ u ∧ u ≤ b0 ∧ w = f2 ⟨u, hu⟩ := by
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inl rfl
    · right; simp only [fwdArc, List.mem_map, List.mem_range] at hw'
      obtain ⟨s, hs, rfl⟩ := hw'; refine ⟨2 * r + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L), b2q ≤ u ∧ u < L ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, fwdArc, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw; refine ⟨b2q + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by omega)⟩
    intro hmem; simp only [fwdArc, List.mem_map] at hmem; obtain ⟨_, _, h⟩ := hmem; exact hdisj _ _ h.symm
  have hP0_ch : P0.IsChain G.Adj := by
    have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (b0 - 2 * r + 1) := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
    rw [show (⟨(2 * r) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨2 * r, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact hpiv
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨b0, by omega⟩ := by
    simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
    congr 1; apply Fin.ext; change (2 * r + (b0 - 2 * r + 1 - 1)) % L = b0
    rw [show 2 * r + (b0 - 2 * r + 1 - 1) = b0 by omega, Nat.mod_eq_of_lt (by omega)]
  have hPend_head : Pend.head hPend_ne = f1 ⟨b2q, by omega⟩ := by
    rw [fwdArc_head _ _ _ hPend_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hPend_last : Pend.getLast hPend_ne = f1 ⟨L - 1, by omega⟩ := by
    rw [fwdArc_last _ _ _ hPend_ne]; congr 1; apply Fin.ext
    change (b2q + (L - b2q - 1)) % L = L - 1
    rw [show b2q + (L - b2q - 1) = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, fwdArc_nodup f1 hf1 _ _ (by omega), ?_⟩
    · rw [List.nodup_append]; refine ⟨hP0_nd, hdl_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hP0_mem x hx with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
      · rcases hdl_mem _ hy with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨u2, hu2, _, _, h⟩
        · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hy with ⟨u2, hu2, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
        · exact hdisj _ _ h.symm
        · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [b0] at hu1_le; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup_ge, _, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hx0 | hxdl
      · rcases hP0_mem _ hx0 with h | ⟨_, _, _, _, h⟩
        · have hfv : up = 0 := congrArg Fin.val (hf1 h); dsimp only [b0, b2q] at hup_ge hb0_le hlo; omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hxdl with ⟨u, hu, _, hu_lt, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h); dsimp only [b2q] at hup_ge; omega
        · exact hdisj _ _ h
  have hch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hne; rw [hP0_last, (hdl_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
    · exact fwdArc_chain (by omega) f1 hcyc1 _ _
    · intro _ _
      rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by have := congrArg List.length hdl0; simp [hdl_sum] at this; omega
        have hb_eq : b2q = b0 := by dsimp only [b0, b2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        have hf : f1 ⟨b2q, by omega⟩ = f1 ⟨b0, by omega⟩ := by congr 1; exact Fin.ext hb_eq
        rw [hf]; exact (hadj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hadj ⟨2 * q, by omega⟩).symm
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := by intro h; have := congrArg List.length h; rw [hvs_len] at this; simp at this; omega
    have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
    have hne_p0dl : P0 ++ dl ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
    have hlast : vs.getLast hne = f1 ⟨L - 1, by omega⟩ := by
      simp only [vs, List.getLast_append_of_ne_nil _ hPend_ne, hPend_last]
    have hhead : vs.head hne = f1 ⟨0, by omega⟩ := by
      simp only [vs, List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0, P0, List.head_cons]
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne, hlast, hhead]
    have hstep : (⟨L - 1, by omega⟩ : Fin L) + 1 = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega)]; simp; omega
    rw [← hstep]; exact hcyc1 _
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rw [hvs_len] at hcyc; exact hno hcyc

/-- Unified even-rung 1-end & 2-end cycle for `L1 = L2 = L`:
Given `0 <= x <= r - 3`, `q >= 1`, `2*x + 2*q = 2*r - 4`, and `2*q` rungs `2*r <= w 0 < ... < w (2*q - 1) < L`,
plus `f1 x ~ f2 x`, constructs a simple `C_{L - 2}`! (Covers BOTH `w 0 > 2*r` and `w 0 = 2*r`!) -/
private lemma eq_detour_even_left {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {r x q : ℕ} (hr_lo : 3 ≤ r) (hr_hi : 2 * r < L)
    (_hx_hi : x ≤ r - 3) (hq_pos : 1 ≤ q) (hbal : 2 * x + 2 * q = 2 * r - 4)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (hx_adj : G.Adj (f1 ⟨x, by omega⟩) (f2 ⟨x, by omega⟩))
    (w : Fin (2 * q) → ℕ) (hmono : StrictMono w)
    (hlo : 2 * r ≤ w ⟨0, by omega⟩) (hhi : ∀ i, w i < L)
    (hadj : ∀ i, G.Adj (f1 ⟨w i, hhi i⟩) (f2 ⟨w i, hhi i⟩)) : False := by
  let q1 := q - 1
  let b : Fin (2 * q1 + 1) → ℕ := fun i => w ⟨i.val, by omega⟩
  have hmb : StrictMono b := fun i j hij => hmono (Fin.mk_lt_mk.mpr hij)
  obtain ⟨dl0, hdl0_len, hdl0_nd, hdl0_ch, hdl0_end, hdl0_mem⟩ :=
    exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q1 b b hmb hmb
      (fun i => hhi _) (fun i => hhi _) (fun i => hadj _)
  have hdl0_sum : dl0.length = b ⟨2 * q1, by omega⟩ - b ⟨0, by omega⟩ + 2 * q1 := by
    rw [hdl0_len, sum_zigzag_eq q1 b hmb]
  let w0 := w ⟨0, by omega⟩
  let wp := w ⟨2 * q1, by omega⟩
  let wl := w ⟨2 * q - 1, by omega⟩
  have hw0_le_wp : w0 ≤ wp := by
    by_cases hq1 : q1 = 0
    · exact le_of_eq (congrArg w (Fin.ext (by simp [hq1])))
    · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
  have hwp_lt_wl : wp < wl := hmono (Fin.mk_lt_mk.mpr (by omega))
  have hwl_lt : wl < L := hhi ⟨2 * q - 1, by omega⟩
  -- Build: P0 = O1(0) :: O2(2r..w0), dl = dl0 ++ O1(wp..wl),
  --        P2 = O2(wl..L-1, 0..x), P1 = (O1(1..x)).reverse (empty if x = 0!)
  let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (w0 - 2 * r + 1)
  let segL : List V := fwdArc f1 wp (wl - wp + 1)
  let P2 : List V := fwdArc f2 wl (L - wl + x + 1)
  let P1 : List V := (fwdArc f1 1 x).reverse
  let vs := ((P0 ++ dl0) ++ (segL ++ P2)) ++ P1
  have hP0_len : P0.length = w0 - 2 * r + 2 := by simp [P0, fwdArc_len]
  have hsegL_len : segL.length = wl - wp + 1 := fwdArc_len _ _ _
  have hP2_len : P2.length = L - wl + x + 1 := fwdArc_len _ _ _
  have hP1_len : P1.length = x := by simp [P1, fwdArc_len]
  have hvs_len : vs.length = L - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl0_sum, hsegL_len, hP2_len, hP1_len]
    change w0 - 2 * r + 2 + (wp - w0 + 2 * q1) + (wl - wp + 1 + (L - wl + x + 1)) + x = L - 2
    dsimp only [w0, wp, wl, q1] at hlo hw0_le_wp hwp_lt_wl hwl_lt ⊢; omega
  have hP0_arc_ne : fwdArc f2 (2 * r) (w0 - 2 * r + 1) ≠ [] := by
    intro h; have := congrArg List.length h; rw [fwdArc_len, List.length_nil] at this; omega
  have hsegL_ne : segL ≠ [] := by intro h; have := congrArg List.length h; rw [hsegL_len, List.length_nil] at this; omega
  have hP2_ne : P2 ≠ [] := by intro h; have := congrArg List.length h; rw [hP2_len, List.length_nil] at this; omega
  -- Membership characterizations
  have hP0_mem : ∀ v ∈ P0, v = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L), 2 * r ≤ u ∧ u ≤ w0 ∧ v = f2 ⟨u, hu⟩ := by
    intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
    · exact Or.inl rfl
    · right; simp only [fwdArc, List.mem_map, List.mem_range] at hv'
      obtain ⟨s, hs, rfl⟩ := hv'; refine ⟨2 * r + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hsegL_mem : ∀ v ∈ segL, ∃ (u : ℕ) (hu : u < L), wp ≤ u ∧ u ≤ wl ∧ v = f1 ⟨u, hu⟩ := by
    intro v hv; simp only [segL, fwdArc, List.mem_map, List.mem_range] at hv
    obtain ⟨s, hs, rfl⟩ := hv; refine ⟨wp + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP2_mem : ∀ v ∈ P2, ∃ (u : ℕ) (hu : u < L), (wl ≤ u ∨ u ≤ x) ∧ v = f2 ⟨u, hu⟩ := by
    intro v hv; simp only [P2, fwdArc, List.mem_map, List.mem_range] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    by_cases hlt : wl + s < L
    · refine ⟨wl + s, hlt, Or.inl (by omega), ?_⟩; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlt)
    · refine ⟨wl + s - L, by omega, Or.inr (by omega), ?_⟩
      congr 1; apply Fin.ext; change (wl + s) % L = wl + s - L
      conv_lhs => rw [show wl + s = L + (wl + s - L) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hP1_mem : ∀ v ∈ P1, ∃ (u : ℕ) (hu : u < L), 1 ≤ u ∧ u ≤ x ∧ v = f1 ⟨u, hu⟩ := by
    intro v hv; simp only [P1, List.mem_reverse, fwdArc, List.mem_map, List.mem_range] at hv
    obtain ⟨s, hs, rfl⟩ := hv; refine ⟨1 + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  -- Nodup
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by omega)⟩
    intro h; simp only [fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hdisj _ _ heq.symm
  have hP0dl_nd : (P0 ++ dl0).Nodup := by
    rw [List.nodup_append]; refine ⟨hP0_nd, hdl0_nd, ?_⟩
    intro a ha b' hb' heq; subst heq
    rcases hP0_mem a ha with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
    · rcases hdl0_mem _ hb' with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨u2, hu2, _, _, h⟩
      · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); dsimp only [b] at hu2_ge; omega
      · exact hdisj _ _ h
    · rcases hdl0_mem _ hb' with ⟨u2, hu2, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
      · exact hdisj _ _ h.symm
      · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [b, w0] at hu1_le hu2_gt; omega
  have hsegP2_nd : (segL ++ P2).Nodup := by
    rw [List.nodup_append]; refine ⟨fwdArc_nodup f1 hf1 _ _ (by omega), fwdArc_nodup f2 hf2 _ _ (by omega), ?_⟩
    intro a ha b' hb' heq; subst heq
    obtain ⟨_, _, _, _, rfl⟩ := hsegL_mem a ha; obtain ⟨_, _, _, h⟩ := hP2_mem _ hb'; exact hdisj _ _ h
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, List.nodup_reverse.mpr (fwdArc_nodup f1 hf1 _ _ (by omega)), ?_⟩
    · rw [List.nodup_append]; refine ⟨hP0dl_nd, hsegP2_nd, ?_⟩
      intro a ha b' hb' heq; subst heq
      rcases List.mem_append.mp ha with ha0 | hadl
      · rcases hP0_mem a ha0 with rfl | ⟨u1, hu1, hu1_ge, hu1_le, rfl⟩
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hsegL_mem _ hb1
            have hfv : 0 = u2 := congrArg Fin.val (hf1 h); dsimp only [w0, wp] at hu2_ge hw0_le_wp hlo; omega
          · obtain ⟨_, _, _, h⟩ := hP2_mem _ hb2; exact hdisj _ _ h
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨_, _, _, _, h⟩ := hsegL_mem _ hb1; exact hdisj _ _ h.symm
          · obtain ⟨u2, hu2, hu2_c, h⟩ := hP2_mem _ hb2
            have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [w0, wp, wl] at hu1_le hw0_le_wp hwp_lt_wl hu2_c
            rcases hu2_c with hge | hle <;> omega
      · rcases hdl0_mem a hadl with ⟨u1, hu1, _, hu1_lt, rfl⟩ | ⟨u1, hu1, hu1_gt, hu1_le, rfl⟩
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hsegL_mem _ hb1
            have hfv : u1 = u2 := congrArg Fin.val (hf1 h); dsimp only [b, wp] at hu1_lt hu2_ge; omega
          · obtain ⟨_, _, _, h⟩ := hP2_mem _ hb2; exact hdisj _ _ h
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨_, _, _, _, h⟩ := hsegL_mem _ hb1; exact hdisj _ _ h.symm
          · obtain ⟨u2, hu2, hu2_c, h⟩ := hP2_mem _ hb2
            have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [b, w0, wp, wl] at hu1_gt hu1_le hlo hwp_lt_wl hu2_c
            rcases hu2_c with hge | hle <;> omega
    · intro a ha b' hb' heq; subst heq
      obtain ⟨u2, hu2, hu2_lo, hu2_hi, rfl⟩ := hP1_mem _ hb'
      rcases List.mem_append.mp ha with ha1 | ha2
      · rcases List.mem_append.mp ha1 with ha0 | hadl
        · rcases hP0_mem _ ha0 with h | ⟨_, _, _, _, h⟩
          · have hfv : u2 = 0 := congrArg Fin.val (hf1 h); omega
          · exact hdisj _ _ h
        · rcases hdl0_mem _ hadl with ⟨u1, hu1, hu1_ge, _, h⟩ | ⟨_, _, _, _, h⟩
          · have hfv : u2 = u1 := congrArg Fin.val (hf1 h); dsimp only [b, w0] at hu1_ge hlo; omega
          · exact hdisj _ _ h
      · rcases List.mem_append.mp ha2 with haS | haP2
        · obtain ⟨u1, hu1, hu1_ge, _, h⟩ := hsegL_mem _ haS
          have hfv : u2 = u1 := congrArg Fin.val (hf1 h); dsimp only [w0, wp] at hu1_ge hw0_le_wp hlo; omega
        · obtain ⟨_, _, _, h⟩ := hP2_mem _ haP2; exact hdisj _ _ h
  -- Endpoints & IsChain
  have hP0_ch : P0.IsChain G.Adj := by
    have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (w0 - 2 * r + 1) := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
    rw [show (⟨(2 * r) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨2 * r, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact hpiv
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨w0, by omega⟩ := by
    simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
    congr 1; apply Fin.ext; change (2 * r + (w0 - 2 * r + 1 - 1)) % L = w0
    rw [show 2 * r + (w0 - 2 * r + 1 - 1) = w0 by omega, Nat.mod_eq_of_lt (by omega)]
  have hsegL_head : segL.head hsegL_ne = f1 ⟨wp, by omega⟩ := by
    rw [fwdArc_head _ _ _ hsegL_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hsegL_last : segL.getLast hsegL_ne = f1 ⟨wl, by omega⟩ := by
    rw [fwdArc_last _ _ _ hsegL_ne]; congr 1; apply Fin.ext
    change (wp + (wl - wp + 1 - 1)) % L = wl
    rw [show wp + (wl - wp + 1 - 1) = wl by omega, Nat.mod_eq_of_lt (by omega)]
  have hP2_head : P2.head hP2_ne = f2 ⟨wl, by omega⟩ := by
    rw [fwdArc_head _ _ _ hP2_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP2_last : P2.getLast hP2_ne = f2 ⟨x, by omega⟩ := by
    rw [fwdArc_last _ _ _ hP2_ne]; congr 1; apply Fin.ext
    change (wl + (L - wl + x + 1 - 1)) % L = x
    rw [show wl + (L - wl + x + 1 - 1) = L + x by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsegP2_ch : (segL ++ P2).IsChain G.Adj := by
    apply isChain_append segL P2 (fwdArc_chain (by omega) f1 hcyc1 _ _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ _; rw [hsegL_last, hP2_head]; exact hadj ⟨2 * q - 1, by omega⟩
  have hP0dl_ch : (P0 ++ dl0).IsChain G.Adj := by
    apply isChain_append P0 dl0 hP0_ch hdl0_ch
    intro _ hne; rw [hP0_last, (hdl0_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
  have hbody_ch : ((P0 ++ dl0) ++ (segL ++ P2)).IsChain G.Adj := by
    apply isChain_append (P0 ++ dl0) (segL ++ P2) hP0dl_ch hsegP2_ch
    intro _ _
    rw [List.head_append_of_ne_nil hsegL_ne, hsegL_head]
    by_cases hdl0_e : dl0 = []
    · have hq1_0 : q1 = 0 := by have := congrArg List.length hdl0_e; simp [hdl0_sum] at this; omega
      have hwp_eq : wp = w0 := by dsimp only [w0, wp]; congr 1; exact Fin.ext (by simp [hq1_0])
      simp only [hdl0_e, List.append_nil, hP0_last]
      rw [show f1 ⟨wp, by omega⟩ = f1 ⟨w0, by omega⟩ from congrArg f1 (Fin.ext hwp_eq)]
      exact (hadj ⟨0, by omega⟩).symm
    · rw [List.getLast_append_of_ne_nil _ hdl0_e, (hdl0_end hdl0_e).2]
      exact (hadj ⟨2 * q1, by omega⟩).symm
  have hch : vs.IsChain G.Adj := by
    apply isChain_append ((P0 ++ dl0) ++ (segL ++ P2)) P1 hbody_ch
      (isChain_reverse_symm (fwdArc_chain (by omega) f1 hcyc1 _ _))
    intro _ hP1_ne
    have hx_pos : 1 ≤ x := by by_contra h0; exact hP1_ne (by simp [P1, fwdArc, show x = 0 by omega])
    have hne_sp : segL ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP2_ne
    rw [List.getLast_append_of_ne_nil _ hne_sp, List.getLast_append_of_ne_nil _ hP2_ne, hP2_last]
    have hP1_head : P1.head hP1_ne = f1 ⟨x, by omega⟩ := by
      have hne' : fwdArc f1 1 x ≠ [] := by intro h; simp [P1, h] at hP1_ne
      simp only [P1, List.head_reverse, fwdArc_last _ _ _ hne']
      congr 1; apply Fin.ext; change (1 + (x - 1)) % L = x
      rw [show 1 + (x - 1) = x by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hP1_head]; exact hx_adj.symm
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne_vs : vs ≠ [] := by intro h; have := congrArg List.length h; rw [hvs_len] at this; simp at this; omega
    rw [← List.getLast_eq_getElem hne_vs, ← List.head_eq_getElem_zero hne_vs]
    have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
    have hne_p0dl : P0 ++ dl0 ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
    have hne_body : (P0 ++ dl0) ++ (segL ++ P2) ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0dl _
    have hhead : vs.head hne_vs = f1 ⟨0, by omega⟩ := by
      simp only [vs, List.head_append_of_ne_nil hne_body,
        List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0, P0, List.head_cons]
    rw [hhead]
    by_cases hx0 : x = 0
    · have hP1_nil : P1 = [] := by simp [P1, fwdArc, hx0]
      have hne_sp : segL ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP2_ne
      simp only [vs, hP1_nil, List.append_nil, List.getLast_append_of_ne_nil _ hne_sp,
        List.getLast_append_of_ne_nil _ hP2_ne, hP2_last]
      have h0eq : (⟨x, by omega⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext hx0
      rw [h0eq]; exact (hx_adj.symm |> fun h => by rwa [h0eq] at h)
    · have hP1_ne : P1 ≠ [] := by intro h; have := congrArg List.length h; rw [hP1_len, List.length_nil] at this; omega
      have hne' : fwdArc f1 1 x ≠ [] := by intro h; simp [P1, h] at hP1_ne
      simp only [vs, List.getLast_append_of_ne_nil _ hP1_ne, P1, List.getLast_reverse, fwdArc_head _ _ _ hne']
      have h1 : (⟨1 % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ + 1 := by
        apply Fin.ext; rw [fin_val_add_one (by omega), if_pos (by dsimp only; omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]; exact (hcyc1 _).symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rw [hvs_len] at hcyc; exact hno hcyc

/-- Single-vertex detour cycle of length `L - 4 + 2 = L - 2` on `C_L`. -/
private lemma single_detour_gap4 {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 9 ≤ L)
    {f : Fin L → V} (hf : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (v : V) (hv : ∀ i, f i ≠ v) (a : Fin L)
    (h1 : G.Adj v (f a)) (h2 : G.Adj v (f (a + ⟨4, by omega⟩))) :
    cycleGraph (L - 2) ⊑ G := by
  let A := fwdArc f (a.val + 4) (L - 3)
  let vs := v :: A
  have hA_len : A.length = L - 3 := fwdArc_len _ _ _
  have hvs_len : vs.length = L - 2 := by simp [vs, hA_len]; omega
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; rw [hA_len, List.length_nil] at this; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f hf _ _ (by omega)⟩
    intro h; simp only [A, fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hv _ heq
  have hA_head : A.head hA_ne = f (a + ⟨4, by omega⟩) := by
    rw [fwdArc_head _ _ _ hA_ne]; congr 1
  have hA_last : A.getLast hA_ne = f a := by
    rw [fwdArc_last _ _ _ hA_ne]; congr 1; apply Fin.ext
    change (a.val + 4 + (L - 3 - 1)) % L = a.val
    rw [show a.val + 4 + (L - 3 - 1) = L + a.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
  have hch : vs.IsChain G.Adj := by
    have : vs = [v] ++ A := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f hcyc _ _)
    intro _ _; simp only [List.getLast_singleton]; rw [hA_head]; exact h2
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := List.cons_ne_nil _ _
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne]
    simp only [vs, List.getLast_cons hA_ne, List.head_cons, hA_last]; exact h1.symm
  have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rwa [hvs_len] at hc

/-- Exact 1-pivot exclusion for `L1 = L2 = L`: if `f1 0 ~ f2 (2*r)` (`2 <= r <= (L - 1) / 2`),
then `|{i : Fin L | f1 i ~ f2 i}| <= 2 * r - 1`. -/
private lemma one_pivot_equal_norm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (_hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r < L)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩)) :
    ((Finset.range L).filter (fun v => ∃ hv : v < L, G.Adj (f1 ⟨v, hv⟩) (f2 ⟨v, hv⟩))).card ≤
      2 * r - 1 := by
  let D0 := (Finset.range L).filter (fun v => ∃ hv : v < L, G.Adj (f1 ⟨v, hv⟩) (f2 ⟨v, hv⟩))
  -- 1. r - 2 and r + 2 are forbidden in D0!
  have hforb_m : r - 2 ∉ D0 := by
    intro hmem
    have hadj : G.Adj (f1 ⟨r - 2, by omega⟩) (f2 ⟨r - 2, by omega⟩) := (Finset.mem_filter.mp hmem).2.2
    by_cases hr2 : r = 2
    · subst hr2
      exact hno (single_detour_gap4 (by omega) hf2 hcyc2 (f1 ⟨0, by omega⟩)
        (fun j h => hdisj _ _ h.symm) ⟨0, by omega⟩ hadj (by simpa using hpiv))
    · have ha : (⟨0, by omega⟩ : Fin L) ≠ ⟨r - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have hb : (⟨2 * r, by omega⟩ : Fin L) ≠ ⟨r - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h1 : ((⟨r - 2, by omega⟩ : Fin L) - ⟨0, by omega⟩).val = r - 2 := by
        rw [Fin.val_sub]; simp [Nat.mod_eq_of_lt (by omega : r - 2 < L)]
      have h2 : ((⟨r - 2, by omega⟩ : Fin L) - ⟨2 * r, by omega⟩).val = L - r - 2 := by
        rw [Fin.val_sub]; dsimp only
        rw [show L - 2 * r + (r - 2) = L - r - 2 by omega, Nat.mod_eq_of_lt (by omega)]
      have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb hpiv hadj
        (Or.inl h1.symm) (Or.inl h2.symm)
      rw [show r - 2 + (L - r - 2) + 2 = L - 2 by omega] at hc; exact hno hc
  have hforb_p : r + 2 ∉ D0 := by
    intro hmem
    have hadj : G.Adj (f1 ⟨r + 2, by omega⟩) (f2 ⟨r + 2, by omega⟩) := (Finset.mem_filter.mp hmem).2.2
    by_cases hr2 : r = 2
    · subst hr2
      exact hno (single_detour_gap4 (by omega) hf1 hcyc1 (f2 ⟨4, by omega⟩)
        (fun i h => hdisj _ _ h) ⟨0, by omega⟩ hpiv.symm (by simpa using hadj.symm))
    · have ha : (⟨0, by omega⟩ : Fin L) ≠ ⟨r + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
      have hb : (⟨2 * r, by omega⟩ : Fin L) ≠ ⟨r + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h1 : ((⟨0, by omega⟩ : Fin L) - ⟨r + 2, by omega⟩).val = L - r - 2 := by
        rw [Fin.val_sub]; dsimp only
        rw [show L - (r + 2) + 0 = L - r - 2 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2 : ((⟨2 * r, by omega⟩ : Fin L) - ⟨r + 2, by omega⟩).val = r - 2 := by
        rw [Fin.val_sub]; dsimp only
        rw [show L - (r + 2) + 2 * r = L + (r - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb hpiv hadj
        (Or.inr h1.symm) (Or.inr h2.symm)
      rw [show L - r - 2 + (r - 2) + 2 = L - 2 by omega] at hc; exact hno hc
  -- 2. Partition D0 into Core = {r-1, r, r+1} and Rest = A ∪ B' ∪ Spost
  let A := D0.filter (fun v => v + 3 ≤ r)
  let B' := D0.filter (fun v => r + 3 ≤ v ∧ v ≤ 2 * r)
  let Spost := D0.filter (fun v => 2 * r < v)
  let Core := Finset.Icc (r - 1) (r + 1)
  have hsub : D0 ⊆ Core ∪ (A ∪ (B' ∪ Spost)) := by
    intro v hv
    have hvL : v < L := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    by_cases h1 : v + 3 ≤ r
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h1⟩))
    · by_cases h2 : v = r - 2
      · subst h2; exact absurd hv hforb_m
      · by_cases h3 : v ≤ r + 1
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
        · by_cases h4 : v = r + 2
          · subst h4; exact absurd hv hforb_p
          · by_cases h5 : v ≤ 2 * r
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, by omega, h5⟩)))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, by omega⟩)))
  have hCore_card : Core.card = 3 := by simp [Core]; omega
  have hD0_le : D0.card ≤ 3 + A.card + B'.card + Spost.card := by
    calc D0.card ≤ (Core ∪ (A ∪ (B' ∪ Spost))).card := Finset.card_le_card hsub
      _ ≤ Core.card + (A ∪ (B' ∪ Spost)).card := Finset.card_union_le _ _
      _ ≤ Core.card + (A.card + (B' ∪ Spost).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Core.card + (A.card + (B'.card + Spost.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = 3 + A.card + B'.card + Spost.card := by omega
  -- 3. Bound Spost.card <= 2 * r - 4
  have hSpost_le : Spost.card ≤ 2 * r - 4 := by
    by_contra hgt; push Not at hgt
    let eS := Spost.orderEmbOfFin rfl
    let b : Fin (2 * (r - 2) + 1) → ℕ := fun i => eS ⟨i.val, by omega⟩
    have hmb : StrictMono b := fun i j hij => eS.strictMono (Fin.mk_lt_mk.mpr hij)
    have hbm : ∀ i, b i ∈ Spost := fun i => Finset.orderEmbOfFin_mem Spost rfl _
    exact eq_detour_odd hL hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi hpiv b hmb
      (Finset.mem_filter.mp (hbm ⟨0, by omega⟩)).2
      (fun i => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hbm i)).1).1)
      (fun i => (Finset.mem_filter.mp (Finset.mem_filter.mp (hbm i)).1).2.2)
  -- If r = 2, A = B' = Spost = ∅!
  by_cases hr2 : r = 2
  · have hA0 : A.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v _ => by omega))
    have hB0 : B'.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v _ => by omega))
    have hS0 : Spost.card = 0 := by omega
    change D0.card ≤ 2 * r - 1; omega
  have hr3 : 3 ≤ r := by omega
  -- 4. 1-end left exclusion: if x ∈ A and 2*(r - 2 - x) <= Spost.card, False!
  have hleft_forb : ∀ x ∈ A, Spost.card < 2 * (r - 2 - x) := by
    intro x hx
    have hx_le : x ≤ r - 3 := by have := (Finset.mem_filter.mp hx).2; omega
    have hx_adj : G.Adj (f1 ⟨x, by omega⟩) (f2 ⟨x, by omega⟩) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
    by_contra hge; push Not at hge
    let q := r - 2 - x
    let eS := Spost.orderEmbOfFin rfl
    let w : Fin (2 * q) → ℕ := fun i => eS ⟨i.val, by omega⟩
    have hmw : StrictMono w := fun i j hij => eS.strictMono (Fin.mk_lt_mk.mpr hij)
    have hwm : ∀ i, w i ∈ Spost := fun i => Finset.orderEmbOfFin_mem Spost rfl _
    exact eq_detour_even_left hL hf1 hf2 hdisj hcyc1 hcyc2 hno hr3 hr_hi hx_le (by dsimp only [q]; omega)
      (by dsimp only [q]; omega) hpiv hx_adj w hmw
      (le_of_lt (Finset.mem_filter.mp (hwm ⟨0, by omega⟩)).2)
      (fun i => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hwm i)).1).1)
      (fun i => (Finset.mem_filter.mp (Finset.mem_filter.mp (hwm i)).1).2.2)
  -- 5. 1-end right exclusion by involution g1(i) = f2(2r - i), g2(j) = f1(2r - j)!
  have hright_forb : ∀ y ∈ B', Spost.card < 2 * (r - 2 - (2 * r - y)) := by
    intro y hy
    have hy_lo : r + 3 ≤ y := (Finset.mem_filter.mp hy).2.1
    have hy_hi : y ≤ 2 * r := (Finset.mem_filter.mp hy).2.2
    have hy_adj : G.Adj (f1 ⟨y, by omega⟩) (f2 ⟨y, by omega⟩) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.2
    by_contra hge; push Not at hge
    let g1 : Fin L → V := fun i => f2 (⟨2 * r, by omega⟩ - i)
    let g2 : Fin L → V := fun j => f1 (⟨2 * r, by omega⟩ - j)
    have hg1 : Function.Injective g1 := fun a b h => sub_right_inj.mp (hf2 h)
    have hg2 : Function.Injective g2 := fun a b h => sub_right_inj.mp (hf1 h)
    have hgdisj : ∀ i j, g1 i ≠ g2 j := fun i j h => hdisj _ _ h.symm
    have hg1_cyc : ∀ i : Fin L, G.Adj (g1 i) (g1 (i + 1)) := by
      intro i; simp only [g1]
      rw [show (⟨2 * r, by omega⟩ : Fin L) - i = (⟨2 * r, by omega⟩ - (i + 1)) + 1 by abel]
      exact (hcyc2 _).symm
    have hg2_cyc : ∀ j : Fin L, G.Adj (g2 j) (g2 (j + 1)) := by
      intro j; simp only [g2]
      rw [show (⟨2 * r, by omega⟩ : Fin L) - j = (⟨2 * r, by omega⟩ - (j + 1)) + 1 by abel]
      exact (hcyc1 _).symm
    have hgpiv : G.Adj (g1 ⟨0, by omega⟩) (g2 ⟨2 * r, by omega⟩) := by
      simp only [g1, g2, show (⟨2 * r, by omega⟩ : Fin L) - ⟨0, by omega⟩ = ⟨2 * r, by omega⟩ from
        Fin.ext (by rw [Fin.val_sub]; simp [Nat.mod_eq_of_lt (by omega : 2 * r < L)]),
        sub_self]
      exact hpiv.symm
    let x := 2 * r - y
    have hgx_adj : G.Adj (g1 ⟨x, by omega⟩) (g2 ⟨x, by omega⟩) := by
      have hsub : (⟨2 * r, by omega⟩ : Fin L) - ⟨x, by omega⟩ = ⟨y, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_sub]; dsimp only [x]
        rw [show L - (2 * r - y) + 2 * r = L + y by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [g1, g2, hsub]; exact hy_adj.symm
    let Spost' := Spost.image (fun v => L + 2 * r - v)
    have hSpost'_card : Spost'.card = Spost.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      dsimp only at hab
      have ha1 := (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).2
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      omega
    let q := r - 2 - x
    let eS := Spost'.orderEmbOfFin rfl
    let w : Fin (2 * q) → ℕ := fun i => eS ⟨i.val, by omega⟩
    have hmw : StrictMono w := fun i j hij => eS.strictMono (Fin.mk_lt_mk.mpr hij)
    have hwm : ∀ i, w i ∈ Spost' := fun i => Finset.orderEmbOfFin_mem Spost' rfl _
    have hw_prop : ∀ i, 2 * r < w i ∧ w i < L ∧ G.Adj (g1 ⟨w i, by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (hwm i)
        have hv1 := (Finset.mem_filter.mp hv).2
        have hv2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        omega⟩) (g2 ⟨w i, by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (hwm i)
        have hv1 := (Finset.mem_filter.mp hv).2
        have hv2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        omega⟩) := by
      intro i
      obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (hwm i)
      have hv1 := (Finset.mem_filter.mp hv).2
      have hv2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      have hvadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
      refine ⟨by omega, by omega, ?_⟩
      have hsub : (⟨2 * r, by omega⟩ : Fin L) - ⟨w i, by omega⟩ = ⟨v, hv2⟩ := by
        apply Fin.ext; rw [Fin.val_sub]; dsimp only
        rw [show L - w i + 2 * r = v by omega, Nat.mod_eq_of_lt hv2]
      simp only [g1, g2, hsub]; exact hvadj.symm
    exact eq_detour_even_left hL hg1 hg2 hgdisj hg1_cyc hg2_cyc hno hr3 hr_hi (by dsimp only [x]; omega)
      (by dsimp only [q, x]; omega) (by dsimp only [q, x]; omega) hgpiv hgx_adj w hmw
      (le_of_lt (hw_prop ⟨0, by omega⟩).1) (fun i => (hw_prop i).2.1) (fun i => (hw_prop i).2.2)
  -- 6. Combine! Let h = Spost.card / 2!
  let h := Spost.card / 2
  have hA_sub : A ⊆ Finset.range (r - 2 - h) := by
    intro x hx; rw [Finset.mem_range]
    have h1 := hleft_forb x hx
    have h2 := (Finset.mem_filter.mp hx).2
    dsimp only [h] at *; omega
  have hB_sub : B'.image (fun y => 2 * r - y) ⊆ Finset.range (r - 2 - h) := by
    intro b hb; rw [Finset.mem_range]
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have h1 := hright_forb y hy
    have h2 := (Finset.mem_filter.mp hy).2
    dsimp only [h] at *; omega
  have hB_img_card : (B'.image (fun y => 2 * r - y)).card = B'.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    dsimp only at hab
    have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2; omega
  have hA_le : A.card ≤ r - 2 - h := le_trans (Finset.card_le_card hA_sub) (by simp)
  have hB_le : B'.card ≤ r - 2 - h := by
    rw [← hB_img_card]; exact le_trans (Finset.card_le_card hB_sub) (by simp)
  change D0.card ≤ 2 * r - 1
  by_cases hev : Spost.card % 2 = 0
  · dsimp only [h] at hA_le hB_le; omega
  · -- Spost.card = 2*h + 1 (odd)! If A.card + B'.card + Spost.card >= 2*r - 3, equality holds everywhere!
    by_contra hgt
    have hA_eq : A.card = r - 2 - h := by dsimp only [h] at hA_le hB_le; omega
    have hB_eq : B'.card = r - 2 - h := by dsimp only [h] at hA_le hB_le; omega
    have hr_gt_h : h + 3 ≤ r := by dsimp only [h] at hA_eq; omega
    have hA_full : A = Finset.range (r - 2 - h) :=
      Finset.eq_of_subset_of_card_le hA_sub (by rw [Finset.card_range, hA_eq])
    have hB_full : B'.image (fun y => 2 * r - y) = Finset.range (r - 2 - h) :=
      Finset.eq_of_subset_of_card_le hB_sub (by rw [Finset.card_range, hB_img_card, hB_eq])
    -- Hence x = r - 3 - h ∈ A AND 2*r ∈ B' (since 0 ∈ B'.image (2*r - ·))!
    have hx_in : r - 3 - h ∈ A := by rw [hA_full, Finset.mem_range]; omega
    have h0_in : 0 ∈ B'.image (fun y => 2 * r - y) := by rw [hB_full, Finset.mem_range]; omega
    obtain ⟨y0, hy0, hy0_eq⟩ := Finset.mem_image.mp h0_in
    have hy0_val : y0 = 2 * r := by have := (Finset.mem_filter.mp hy0).2; omega
    have h2r_adj : G.Adj (f1 ⟨2 * r, by omega⟩) (f2 ⟨2 * r, by omega⟩) := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0).1).2.2
      rwa [show (⟨y0, by omega⟩ : Fin L) = ⟨2 * r, by omega⟩ from Fin.ext hy0_val] at this
    have hx_adj : G.Adj (f1 ⟨r - 3 - h, by omega⟩) (f2 ⟨r - 3 - h, by omega⟩) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx_in).1).2.2
    -- Apply eq_detour_even_left with x = r - 3 - h, q = h + 1, and w = (2*r) :: Spost!
    let eS := Spost.orderEmbOfFin rfl
    let w : Fin (2 * (h + 1)) → ℕ := fun i =>
      if hi0 : i.val = 0 then 2 * r else eS ⟨i.val - 1, by dsimp only [h]; omega⟩
    have hmw : StrictMono w := by
      intro i j hij
      dsimp only [w]
      split_ifs with h1 h2 h2
      · omega
      · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Spost rfl _)).2
      · omega
      · exact eS.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hwhi : ∀ i, w i < L := by
      intro i; dsimp only [w]; split_ifs with h1
      · omega
      · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.orderEmbOfFin_mem Spost rfl _)).1).1
    have hwadj : ∀ i, G.Adj (f1 ⟨w i, hwhi i⟩) (f2 ⟨w i, hwhi i⟩) := by
      intro i; dsimp only [w]; split_ifs with h1
      · exact h2r_adj
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.orderEmbOfFin_mem Spost rfl _)).1).2.2
    exact eq_detour_even_left hL hf1 hf2 hdisj hcyc1 hcyc2 hno hr3 hr_hi (by omega) (by omega)
      (by omega) hpiv hx_adj w hmw (by simp [w]) hwhi hwadj

/-- Shift-invariant 1-pivot exclusion for `L1 = L2 = L`: for `2 <= r <= (L - 1) / 2`,
if `t1 = t2 + 2*r` and `D(t1)` is nonempty, then `|D(t2)| <= 2 * r - 1`. -/
private lemma one_pivot_equal_dir {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {t1 t2 : Fin L} {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r < L)
    (ht_eq : t1 = t2 + ⟨2 * r, hr_hi⟩)
    (h1ne : ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t1 + v)))).Nonempty) :
    ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t2 + v)))).card ≤
      2 * r - 1 := by
  obtain ⟨v1, hv1⟩ := h1ne
  have hv1_adj : G.Adj (f1 v1) (f2 (t1 + v1)) := (Finset.mem_filter.mp hv1).2
  let g1 : Fin L → V := fun i => f1 (v1 + i)
  let g2 : Fin L → V := fun j => f2 (t2 + v1 + j)
  have hg1 : Function.Injective g1 := fun a b h => add_left_cancel (hf1 h)
  have hg2 : Function.Injective g2 := fun a b h => add_left_cancel (hf2 h)
  have hgdisj : ∀ i j, g1 i ≠ g2 j := fun i j => hdisj _ _
  have hg1_cyc : ∀ i : Fin L, G.Adj (g1 i) (g1 (i + 1)) := fun i => by
    simp only [g1, ← add_assoc]; exact hcyc1 _
  have hg2_cyc : ∀ j : Fin L, G.Adj (g2 j) (g2 (j + 1)) := fun j => by
    simp only [g2, ← add_assoc]; exact hcyc2 _
  have hgpiv : G.Adj (g1 ⟨0, by omega⟩) (g2 ⟨2 * r, hr_hi⟩) := by
    have h1 : v1 + (⟨0, by omega⟩ : Fin L) = v1 := by
      have : (⟨0, by omega⟩ : Fin L) = 0 := Fin.ext rfl
      rw [this, add_zero]
    have h2 : t2 + v1 + ⟨2 * r, hr_hi⟩ = t1 + v1 := by rw [ht_eq]; abel
    simp only [g1, g2, h1, h2]; exact hv1_adj
  have hcard : ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t2 + v)))).card =
      ((Finset.range L).filter (fun v => ∃ hv : v < L, G.Adj (g1 ⟨v, hv⟩) (g2 ⟨v, hv⟩))).card := by
    refine Finset.card_bij (fun v _ => (v - v1).val) ?_ ?_ ?_
    · intro v hv
      have hadj := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (v - v1).isLt, (v - v1).isLt, ?_⟩
      simp only [g1, g2, Fin.eta, add_sub_cancel, show t2 + v1 + (v - v1) = t2 + v by abel]
      exact hadj
    · intro a _ b _ hab; exact sub_left_inj.mp (Fin.ext hab)
    · intro u hu
      have huL := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hadj := (Finset.mem_filter.mp hu).2.2
      refine ⟨v1 + ⟨u, huL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa only [g1, g2, add_assoc] using hadj
  rw [hcard]
  exact one_pivot_equal_norm hL hodd hg1 hg2 hgdisj hg1_cyc hg2_cyc hno hr_lo hr_hi hgpiv

/-- Reverse direction for `L1 = L2 = L`: if `t1 = t2 + 2*r` and `D(t2)` is nonempty, `|D(t1)| <= 2 * r - 1`. -/
private lemma one_pivot_equal_rev {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G))
    {t1 t2 : Fin L} {r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : 2 * r < L)
    (ht_eq : t1 = t2 + ⟨2 * r, hr_hi⟩)
    (h2ne : ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t2 + v)))).Nonempty) :
    ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t1 + v)))).card ≤
      2 * r - 1 := by
  -- Swap f1 and f2: f1(v) ~ f2(t + v) <=> f2(u) ~ f1((-t) + u)!
  have hswap : ∀ t : Fin L,
      ((Finset.univ : Finset (Fin L)).filter (fun v => G.Adj (f1 v) (f2 (t + v)))).card =
      ((Finset.univ : Finset (Fin L)).filter (fun u => G.Adj (f2 u) (f1 ((-t) + u)))).card := by
    intro t
    refine Finset.card_bij (fun v _ => t + v) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [show (-t) + (t + v) = v by abel]; exact (Finset.mem_filter.mp hv).2.symm
    · intro a _ b _ hab; exact add_left_cancel hab
    · intro u hu
      refine ⟨(-t) + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      rw [show t + ((-t) + u) = u by abel]; exact (Finset.mem_filter.mp hu).2.symm
  rw [hswap t1]
  have h2ne' : ((Finset.univ : Finset (Fin L)).filter (fun u => G.Adj (f2 u) (f1 ((-t2) + u)))).Nonempty := by
    rw [← Finset.card_pos, ← hswap t2]; exact Finset.card_pos.mpr h2ne
  have ht' : -t2 = (-t1) + ⟨2 * r, hr_hi⟩ := by rw [ht_eq]; abel
  exact one_pivot_equal_dir hL hodd hf2 hf1 (fun i j h => hdisj j i h.symm) hcyc2 hcyc1 hno
    hr_lo hr_hi ht' h2ne'

/-- Shared greedy peak packing on `Fin L2`: given parameters `k0, T, C` and radius function `R : ℕ → ℕ`
satisfying exclusion and local cluster density `<= C`, proves `∑ i, x i <= C * L2`. -/
private lemma greedy_peak_pack {L2 : ℕ} [NeZero L2] (hL2 : 13 ≤ L2)
    (k0 T C : ℕ) (hk0 : 1 ≤ k0) (h2k0 : 2 * k0 + 1 < L2) (hT_pos : 1 ≤ T) (hT_le : T - 1 ≤ C)
    (R : ℕ → ℕ) (x : Fin L2 → ℕ)
    (hR_mono : ∀ a b, a ≤ b → R a ≤ R b)
    (hR_hi : ∀ i, R (x i) ≤ (L2 - 1) / 2)
    (hpivot : ∀ i j : Fin L2, ∀ r : ℕ,
      k0 + 1 ≤ r → r ≤ R (x i) → ((i - j).val = r ∨ (j - i).val = r) → x j = 0)
    (hpair_ex : ∀ i j : Fin L2, ((i - j).val = k0 + 1 ∨ (j - i).val = k0 + 1) → T ≤ x i → x j = 0)
    (hclust : ∀ p : Fin L2, T ≤ x p → x p + k0 * max (x p) (2 * (T - 1)) ≤ C * (R (x p) + 1)) :
    ∑ i : Fin L2, x i ≤ C * L2 := by
  have hceil_floor : ∀ A B : ℕ, (A + 1) / 2 + B / 2 ≤ max A B := by intro A B; omega
  have hgreedy : ∀ (m : ℕ) (S : Finset (Fin L2)), S.card ≤ m →
      ∃ (P : Finset (Fin L2)),
        (∀ p ∈ P, p ∈ S ∧ T ≤ x p) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          max (R (x p)) (R (x q)) + 1 ≤ min (p - q).val (q - p).val) ∧
        (∀ v ∈ S, (∃ p ∈ P, min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p) ∨
          (x v < T ∧ ∀ p ∈ P, R (x p) + 1 ≤ min (p - v).val (v - p).val ∨ x v = 0)) := by
    intro m
    induction m with
    | zero =>
      intro S hS; have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst h0
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro S hS
      let heavy := S.filter (fun v => T ≤ x v)
      by_cases hne : heavy.Nonempty
      · obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image heavy x hne
        have hpS : p ∈ S := (Finset.mem_filter.mp hp_mem).1
        have hpT : T ≤ x p := (Finset.mem_filter.mp hp_mem).2
        let Cl := S.filter (fun v => min (p - v).val (v - p).val ≤ k0)
        let S' := S \ Cl
        have hpCl : p ∈ Cl := Finset.mem_filter.mpr ⟨hpS, by simp⟩
        have hS'_lt : S'.card ≤ m := by
          have hsub : S' ⊆ S.erase p := fun v hv =>
            Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ hpCl), (Finset.mem_sdiff.mp hv).1⟩
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hpS] at this; omega
        obtain ⟨P', hP'_mem, hP'_sep, hP'_cov⟩ := ih S' hS'_lt
        have hp_sep_S' : ∀ v ∈ S', 0 < x v → R (x p) + 1 ≤ min (p - v).val (v - p).val := by
          intro v hvS' hxv_pos
          have hvNotCl : ¬ min (p - v).val (v - p).val ≤ k0 := fun h =>
            (Finset.mem_sdiff.mp hvS').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvS').1, h⟩)
          by_contra hlt; push Not at hlt
          let r := min (p - v).val (v - p).val
          have hdir : (p - v).val = r ∨ (v - p).val = r := (min_choice _ _).imp Eq.symm Eq.symm
          have hxz := hpivot p v r (by omega) (by omega) hdir
          omega
        refine ⟨insert p P', ?_, ?_, ?_⟩
        · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hpS, hpT⟩
          · exact ⟨(Finset.mem_sdiff.mp (hP'_mem q hq').1).1, (hP'_mem q hq').2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with hap | ha' <;>
          rcases Finset.mem_insert.mp hb with hbp | hb'
          · exact absurd (hap.trans hbp.symm) hab
          · rw [hap]
            have hbS' := (hP'_mem b hb').1
            have hb_le : x b ≤ x p := hp_max b (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbS').1, (hP'_mem b hb').2⟩)
            rw [max_eq_left (hR_mono _ _ hb_le)]
            exact hp_sep_S' b hbS' (by have := (hP'_mem b hb').2; omega)
          · rw [hbp]
            have haS' := (hP'_mem a ha').1
            have ha_le : x a ≤ x p := hp_max a (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haS').1, (hP'_mem a ha').2⟩)
            rw [max_eq_right (hR_mono _ _ ha_le), min_comm]
            exact hp_sep_S' a haS' (by have := (hP'_mem a ha').2; omega)
          · exact hP'_sep a ha' b hb' hab
        · intro v hvS
          by_cases hvCl : min (p - v).val (v - p).val ≤ k0
          · left
            have hxv_le : x v ≤ x p := by
              by_cases hvT : T ≤ x v
              · exact hp_max v (Finset.mem_filter.mpr ⟨hvS, hvT⟩)
              · omega
            exact ⟨p, Finset.mem_insert_self _ _, hvCl, hxv_le⟩
          · have hvS' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hvS, fun h => hvCl (Finset.mem_filter.mp h).2⟩
            rcases hP'_cov v hvS' with ⟨q, hqP', hq_dist, hq_le⟩ | ⟨hxv_lt, hxv_far⟩
            · left; exact ⟨q, Finset.mem_insert_of_mem hqP', hq_dist, hq_le⟩
            · right; refine ⟨hxv_lt, fun q hq => ?_⟩
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · by_cases h0 : x v = 0
                · exact Or.inr h0
                · exact Or.inl (hp_sep_S' v hvS' (by omega))
              · exact hxv_far q hq'
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro v hvS; right
        have hlt : x v < T := by
          by_contra hge; push Not at hge; exact hne ⟨v, Finset.mem_filter.mpr ⟨hvS, hge⟩⟩
        exact ⟨hlt, by simp⟩
  obtain ⟨P, hP_mem, hP_sep, hP_cov⟩ := hgreedy L2 Finset.univ (by simp)
  let I : Fin L2 → Finset (Fin L2) := fun p => Finset.univ.filter (fun v => min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p)
  let J : Fin L2 → Finset (Fin L2) := fun p =>
    (Finset.range (R (x p) + 1)).image (fun s =>
      p - ⟨R (x p) / 2, by have := hR_hi p; omega⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)
  let U : Finset (Fin L2) := Finset.univ.filter (fun v => (∀ p ∈ P, v ∉ I p) ∧ 0 < x v)
  have hJ_card : ∀ p ∈ P, (J p).card = R (x p) + 1 := by
    intro p _
    have hRlt : R (x p) + 1 ≤ L2 := by have := hR_hi p; omega
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hv := congrArg Fin.val (add_left_cancel hab)
      simp only [Nat.mod_eq_of_lt (by omega : a < L2), Nat.mod_eq_of_lt (by omega : b < L2)] at hv
      exact hv
  have hJ_side : ∀ p ∈ P, ∀ z ∈ J p,
      (p - z).val ≤ R (x p) / 2 ∨ (z - p).val ≤ (R (x p) + 1) / 2 := by
    intro p _ z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hs' := Finset.mem_range.mp hs
    have hRlt : R (x p) < L2 := by have := hR_hi p; omega
    let f2 := R (x p) / 2
    have hsm : (⟨s % L2, Nat.mod_lt s (by omega)⟩ : Fin L2) = ⟨s, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hsm]
    by_cases hle : s ≤ f2
    · left
      have hsub : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2 - s, by omega⟩ := by
        have h1 : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2, by omega⟩ - ⟨s, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show s + (f2 - s) = f2 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
    · right
      have hsub : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s - f2, by omega⟩ := by
        have h1 : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s, by omega⟩ - ⟨f2, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show f2 + (s - f2) = s by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
  have htri : ∀ a b c : Fin L2, (a - b).val ≤ (a - c).val + (c - b).val := by
    intro a b c; rw [show a - b = (a - c) + (c - b) by abel, Fin.val_add]; exact Nat.mod_le _ _
  have hJ_disj : (P : Set (Fin L2)).PairwiseDisjoint J := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzp hzq
    have hsep := hP_sep p hp q hq hpq
    rcases hJ_side p hp z hzp with hpL | hpR <;> rcases hJ_side q hq z hzq with hqL | hqR
    · by_cases hle : (p - z).val ≤ (q - z).val
      · have h1 : (q - p).val ≤ (q - z).val := by
          rw [show q - p = (q - z) - (p - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x q) / 2 := le_trans (min_le_right _ _) (le_trans h1 hqL)
        omega
      · have h1 : (p - q).val ≤ (p - z).val := by
          rw [show p - q = (p - z) - (q - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) (le_trans h1 hpL)
        omega
    · have h1 := htri p q z; have h2 := hceil_floor (R (x q)) (R (x p))
      have : min (p - q).val (q - p).val ≤ max (R (x p)) (R (x q)) := by
        have := min_le_left (p - q).val (q - p).val; omega
      omega
    · have h1 := htri q p z; have h2 := hceil_floor (R (x p)) (R (x q))
      have : min (p - q).val (q - p).val ≤ max (R (x p)) (R (x q)) := by
        have := min_le_right (p - q).val (q - p).val; omega
      omega
    · by_cases hle : (z - p).val ≤ (z - q).val
      · have h1 : (p - q).val ≤ (z - q).val := by
          rw [show p - q = (z - q) - (z - p) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x q) + 1) / 2 := le_trans (min_le_left _ _) (le_trans h1 hqR)
        omega
      · have h1 : (q - p).val ≤ (z - p).val := by
          rw [show q - p = (z - p) - (z - q) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) (le_trans h1 hpR)
        omega
  have hUJ_disj : Disjoint U (P.biUnion J) := by
    rw [Finset.disjoint_left]; intro v hvU hvJ
    obtain ⟨p, hpP, hvJp⟩ := Finset.mem_biUnion.mp hvJ
    have hv_notI := (Finset.mem_filter.mp hvU).2.1
    have hv_pos := (Finset.mem_filter.mp hvU).2.2
    rcases hP_cov v (Finset.mem_univ v) with ⟨q, hqP, hq_dist, hq_le⟩ | ⟨_, hfar⟩
    · exact hv_notI q hqP (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hq_dist, hq_le⟩)
    · rcases hfar p hpP with hdist | h0
      · rcases hJ_side p hpP v hvJp with hL | hR
        · have : min (p - v).val (v - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) hL; omega
        · have : min (p - v).val (v - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) hR; omega
      · omega
  have hpack : U.card + ∑ p ∈ P, (R (x p) + 1) ≤ L2 := by
    have h1 := Finset.card_le_univ (U ∪ P.biUnion J)
    rw [Finset.card_union_of_disjoint hUJ_disj, Finset.card_biUnion hJ_disj, Fintype.card_fin] at h1
    have h2 : ∑ p ∈ P, (J p).card = ∑ p ∈ P, (R (x p) + 1) := Finset.sum_congr rfl hJ_card
    omega
  have hcl_bound : ∀ p ∈ P, ∑ v ∈ I p, x v ≤ C * (R (x p) + 1) := by
    intro p hpP
    have hpT : T ≤ x p := (hP_mem p hpP).2
    let M := x p
    let leftV : ℕ → Fin L2 := fun j => p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩
    let rightV : ℕ → Fin L2 := fun j => p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩
    have hI_sub : I p ⊆ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)) := by
      intro v hv
      have hv_d := (Finset.mem_filter.mp hv).2.1
      by_cases hvp : v = p
      · exact hvp ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases le_total (p - v).val (v - p).val with hL | hR
        · rw [min_eq_left hL] at hv_d
          have hpos : 1 ≤ (p - v).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (p - v).val = 0; omega))).symm
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨k0 - (p - v).val, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [leftV]
          have h1 : (⟨(k0 - (k0 - (p - v).val)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = p - v := by
            apply Fin.ext; change (k0 - (k0 - (p - v).val)) % L2 = (p - v).val
            rw [show k0 - (k0 - (p - v).val) = (p - v).val by omega, Nat.mod_eq_of_lt (p - v).isLt]
          rw [h1]; abel
        · rw [min_eq_right hR] at hv_d
          have hpos : 1 ≤ (v - p).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (v - p).val = 0; omega)))
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(v - p).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [rightV]
          have h1 : (⟨((v - p).val - 1 + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = v - p := by
            apply Fin.ext; change ((v - p).val - 1 + 1) % L2 = (v - p).val
            rw [show (v - p).val - 1 + 1 = (v - p).val by omega, Nat.mod_eq_of_lt (v - p).isLt]
          rw [h1]; abel
    let fcap : Fin L2 → ℕ := fun v => min (x v) M
    have hsum_I : ∑ v ∈ I p, x v ≤ M + ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j)) := by
      have h1 : ∑ v ∈ I p, x v = ∑ v ∈ I p, fcap v :=
        Finset.sum_congr rfl (fun v hv => by have hle : x v ≤ M := (Finset.mem_filter.mp hv).2.2; simp [fcap, hle])
      rw [h1]
      have h2 := Finset.sum_le_sum_of_subset (f := fcap) hI_sub
      have h3 : ∑ v ∈ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)), fcap v ≤
          fcap p + ∑ v ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV), fcap v := by
        by_cases hmem : p ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)
        · rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.sum_insert hmem]
      have h4 := sum_union_le_nat ((Finset.range k0).image leftV) ((Finset.range k0).image rightV) fcap
      have h5 := Finset.sum_image_le_of_nonneg (s := Finset.range k0) (g := leftV) (f := fcap) (fun _ _ => Nat.zero_le _)
      have h6 := Finset.sum_image_le_of_nonneg (s := Finset.range k0) (g := rightV) (f := fcap) (fun _ _ => Nat.zero_le _)
      rw [Finset.sum_add_distrib]
      have hfp : fcap p = M := by simp [fcap, M]
      omega
    have hpair_le : ∀ j ∈ Finset.range k0, fcap (leftV j) + fcap (rightV j) ≤ max M (2 * (T - 1)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hdist : (rightV j - leftV j).val = k0 + 1 := by
        have hsub : rightV j - leftV j = ⟨k0 + 1, by omega⟩ := by
          simp only [rightV, leftV]
          rw [show p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ - (p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩) =
              ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ + ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩ by abel]
          apply Fin.ext; rw [Fin.val_add]; simp only
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < L2), Nat.mod_eq_of_lt (by omega : k0 - j < L2),
              show j + 1 + (k0 - j) = k0 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
      by_cases hL : T ≤ x (leftV j)
      · have hR0 : x (rightV j) = 0 := hpair_ex (leftV j) (rightV j) (Or.inr hdist) hL
        simp only [fcap, hR0, Nat.zero_min, add_zero]; omega
      · by_cases hR : T ≤ x (rightV j)
        · have hL0 : x (leftV j) = 0 := hpair_ex (rightV j) (leftV j) (Or.inl hdist) hR
          simp only [fcap, hL0, Nat.zero_min, zero_add]; omega
        · simp only [fcap]; omega
    have hsum_pairs : ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j)) ≤ k0 * max M (2 * (T - 1)) := by
      calc ∑ j ∈ Finset.range k0, (fcap (leftV j) + fcap (rightV j))
          ≤ ∑ _j ∈ Finset.range k0, max M (2 * (T - 1)) := Finset.sum_le_sum hpair_le
        _ = k0 * max M (2 * (T - 1)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_trans (le_trans hsum_I (Nat.add_le_add_left hsum_pairs M)) (hclust p hpT)
  have hU_le : ∑ v ∈ U, x v ≤ U.card * C := by
    calc ∑ v ∈ U, x v ≤ ∑ _v ∈ U, C := Finset.sum_le_sum (fun v hv => by
          have hv_notI := (Finset.mem_filter.mp hv).2.1
          rcases hP_cov v (Finset.mem_univ v) with ⟨q, hqP, hq_d, hq_le⟩ | ⟨hlt, _⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hq_d, hq_le⟩) (hv_notI q hqP)
          · omega)
      _ = U.card * C := by rw [Finset.sum_const, smul_eq_mul]
  have hcov_all : (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v) ⊆ U ∪ P.biUnion I := by
    intro v hv
    by_cases hI : ∃ p ∈ P, v ∈ I p
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr hI)
    · push Not at hI
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hI, (Finset.mem_filter.mp hv).2⟩)
  have htot : ∑ v : Fin L2, x v = ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> omega
  have htot_le : ∑ v : Fin L2, x v ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := by
    rw [htot]
    calc ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v
        ≤ ∑ v ∈ U ∪ P.biUnion I, x v := Finset.sum_le_sum_of_subset hcov_all
      _ ≤ (∑ v ∈ U, x v) + ∑ v ∈ P.biUnion I, x v := sum_union_le_nat _ _ _
      _ ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := Nat.add_le_add_left (sum_biUnion_le_nat P I x) _
  have hP_sum : ∑ p ∈ P, ∑ v ∈ I p, x v ≤ C * ∑ p ∈ P, (R (x p) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hcl_bound
  calc ∑ v : Fin L2, x v
      ≤ U.card * C + C * ∑ p ∈ P, (R (x p) + 1) := by omega
    _ = C * (U.card + ∑ p ∈ P, (R (x p) + 1)) := by ring
    _ ≤ C * L2 := Nat.mul_le_mul_left _ hpack

/-- **Sharp Equal-Length O-O Bound:** For disjoint odd cycles `O1, O2` of equal length `L >= 13`
in a `C_{L - 2}`-free graph `G`: `e(O1, O2) <= 4 * L`. -/
theorem equal_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L × Fin L => G.Adj (f1 p.1) (f2 p.2))).card ≤ 4 * L := by
  let D : Fin L → Finset (Fin L) := fun t =>
    Finset.univ.filter (fun v => G.Adj (f1 v) (f2 (t + v)))
  have hcard_eq : (Finset.univ.filter (fun p : Fin L × Fin L => G.Adj (f1 p.1) (f2 p.2))).card =
      ∑ t : Fin L, (D t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro p1 _ p2 _ h
      have h1 : p1.1 = p2.1 := congrArg Sigma.snd h
      have h2 : p1.2 - p1.1 = p2.2 - p2.1 := congrArg Sigma.fst h
      rw [h1] at h2; exact Prod.ext h1 (sub_left_inj.mp h2)
    · intro s hs
      have hadj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
      exact ⟨(s.2, s.1 + s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, by ext <;> simp⟩
  let x : Fin L → ℕ := fun i => (D (i + i)).card
  have hsum_bij : ∑ t : Fin L, (D t).card = ∑ i : Fin L, x i := by
    symm; exact Fintype.sum_bijective (fun i : Fin L => i + i) (doubling_bijective hodd) _ _ (fun _ => rfl)
  rw [hcard_eq, hsum_bij]
  have hx_le : ∀ i, x i ≤ L := fun i => le_trans (Finset.card_filter_le _ _) (by simp)
  have hpiv : ∀ i j : Fin L, ∀ r : ℕ, 2 ≤ r → r ≤ (L - 1) / 2 →
      ((i - j).val = r ∨ (j - i).val = r) → 2 * r ≤ x i → x j = 0 := by
    intro i j r hr_lo hr_hi hdir hxi
    by_contra hxj
    have hxj_ne : (D (j + j)).Nonempty := Finset.card_pos.mp (by change 0 < x j; omega)
    have h2r_lt : 2 * r < L := by rcases hodd with ⟨m, rfl⟩; omega
    have hr_lt : r < L := by omega
    rcases hdir with hij | hji
    · have hij' : i = j + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hij)
      have ht_eq : i + i = (j + j) + ⟨2 * r, h2r_lt⟩ := by
        rw [hij']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_equal_rev hL hodd hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo h2r_lt ht_eq hxj_ne
      change x i ≤ 2 * r - 1 at hbd; omega
    · have hji' : j = i + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hji)
      have ht_eq : j + j = (i + i) + ⟨2 * r, h2r_lt⟩ := by
        rw [hji']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_equal_dir hL hodd hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo h2r_lt ht_eq hxj_ne
      change x i ≤ 2 * r - 1 at hbd; omega
  refine greedy_peak_pack hL 1 4 4 (by omega) (by omega) (by omega) (by omega)
    (fun M => min ((L - 1) / 2) (M / 2)) x (fun a b hab => by omega) (fun i => by omega)
    (fun i j r hlo hhi hdir => hpiv i j r hlo (le_trans hhi (min_le_left _ _)) hdir (by omega))
    (fun i j hdir hxi => hpiv i j 2 (by omega) (by omega) hdir hxi) ?_
  intro p hpT
  have hpL := hx_le p
  rcases hodd with ⟨m, rfl⟩
  omega

/-! ### Part 4: Pair-Refined Greedy Peak Packing & Unified Gap-`2*s` O-O Bounds -/

/-- Pair-refined greedy peak packing on `Fin L2`: improves the cluster bound by charging
only `Big` (`>= T`) vertices within `<= k0` of `p` plus `Small` (`< T`) vertices inside `J p`,
using `x(leftV j) >= T -> x(rightV j) = 0`. -/
private lemma greedy_peak_pack_sharp {L2 : ℕ} [NeZero L2] (hL2 : 5 ≤ L2)
    (k0 T C : ℕ) (hk0 : 1 ≤ k0) (hT : 1 ≤ T) (hT_le : T ≤ C + 1) (hk0_lt : 2 * k0 + 1 < L2)
    (R : ℕ → ℕ) (x : Fin L2 → ℕ)
    (hR_mono : ∀ a b, a ≤ b → R a ≤ R b)
    (hR_hi : ∀ i, R (x i) ≤ (L2 - 1) / 2)
    (hpiv : ∀ i j : Fin L2, ∀ r : ℕ, k0 + 1 ≤ r → r ≤ R (x i) →
      ((i - j).val = r ∨ (j - i).val = r) → x j = 0)
    (hpair_ex : ∀ i j : Fin L2, ((i - j).val = k0 + 1 ∨ (j - i).val = k0 + 1) →
      T ≤ x i → x j = 0)
    (hclust : ∀ p : Fin L2, T ≤ x p →
      x p + ∑ j ∈ Finset.range k0,
        max (x p) ((if k0 - j ≤ R (x p) / 2 then T - 1 else 0) +
                   (if j + 1 ≤ (R (x p) + 1) / 2 then T - 1 else 0)) ≤
      C * (R (x p) + 1)) :
    ∑ i : Fin L2, x i ≤ C * L2 := by
  have hceil_floor : ∀ a b : ℕ, a / 2 + (b + 1) / 2 ≤ max a b := by intro a b; omega
  have hgreedy : ∀ (n : ℕ) (S : Finset (Fin L2)), S.card ≤ n →
      ∃ P : Finset (Fin L2),
        (∀ p ∈ P, p ∈ S ∧ T ≤ x p) ∧
        (∀ a ∈ P, ∀ b ∈ P, a ≠ b → max (R (x a)) (R (x b)) < min (a - b).val (b - a).val) ∧
        (∀ v ∈ S, (∃ p ∈ P, min (p - v).val (v - p).val ≤ k0 ∧ x v ≤ x p) ∨
                  (x v < T ∧ ∀ p ∈ P, R (x p) < min (p - v).val (v - p).val ∨ x v = 0)) := by
    intro n; induction n with
    | zero =>
      intro S hS; have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe; exact ⟨∅, by simp, by simp, by simp⟩
    | succ n ih =>
      intro S hS
      let Big := S.filter (fun v => T ≤ x v)
      by_cases hne : Big.Nonempty
      · obtain ⟨p, hpBig, hp_max⟩ := Finset.exists_max_image Big x hne
        have hpS : p ∈ S := (Finset.mem_filter.mp hpBig).1
        have hpT : T ≤ x p := (Finset.mem_filter.mp hpBig).2
        let Cl := S.filter (fun v => min (p - v).val (v - p).val ≤ k0)
        have hpCl : p ∈ Cl := Finset.mem_filter.mpr ⟨hpS, by simp⟩
        let S' := S \ Cl
        have hS'_card : S'.card ≤ n := by
          have hsub : Cl ⊆ S := Finset.filter_subset _ _
          have h1 := Finset.card_sdiff_add_card_eq_card hsub
          have hpos : 0 < Cl.card := Finset.card_pos.mpr ⟨p, hpCl⟩
          dsimp only [S']; omega
        obtain ⟨P', hP'_mem, hP'_sep, hP'_cov⟩ := ih S' hS'_card
        have hp_not_P' : p ∉ P' := fun h => (Finset.mem_sdiff.mp (hP'_mem p h).1).2 hpCl
        have hp_sep_S' : ∀ v ∈ S', 0 < x v → R (x p) < min (p - v).val (v - p).val := by
          intro v hvS' hxv
          have hv_gt : k0 < min (p - v).val (v - p).val := by
            by_contra hle; exact (Finset.mem_sdiff.mp hvS').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvS').1, by omega⟩)
          by_contra hle; push Not at hle
          rcases le_total (p - v).val (v - p).val with h1 | h2
          · rw [min_eq_left h1] at hv_gt hle
            exact absurd (hpiv p v (p - v).val (by omega) hle (Or.inl rfl)) (by omega)
          · rw [min_eq_right h2] at hv_gt hle
            exact absurd (hpiv p v (v - p).val (by omega) hle (Or.inr rfl)) (by omega)
        refine ⟨insert p P', ?_, ?_, ?_⟩
        · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hpS, hpT⟩
          · exact ⟨(Finset.mem_sdiff.mp (hP'_mem q hq').1).1, (hP'_mem q hq').2⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with hap | ha' <;> rcases Finset.mem_insert.mp hb with hbp | hb'
          · exact absurd (hap.trans hbp.symm) hab
          · rw [hap]
            have hbS' := (hP'_mem b hb').1
            have hb_le : x b ≤ x p := hp_max b (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbS').1, (hP'_mem b hb').2⟩)
            rw [max_eq_left (hR_mono _ _ hb_le)]
            exact hp_sep_S' b hbS' (by have := (hP'_mem b hb').2; omega)
          · rw [hbp]
            have haS' := (hP'_mem a ha').1
            have ha_le : x a ≤ x p := hp_max a (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haS').1, (hP'_mem a ha').2⟩)
            rw [max_eq_right (hR_mono _ _ ha_le), min_comm]
            exact hp_sep_S' a haS' (by have := (hP'_mem a ha').2; omega)
          · exact hP'_sep a ha' b hb' hab
        · intro v hvS
          by_cases hvCl : min (p - v).val (v - p).val ≤ k0
          · left
            have hxv_le : x v ≤ x p := by
              by_cases hvT : T ≤ x v
              · exact hp_max v (Finset.mem_filter.mpr ⟨hvS, hvT⟩)
              · omega
            exact ⟨p, Finset.mem_insert_self _ _, hvCl, hxv_le⟩
          · have hvS' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hvS, fun h => hvCl (Finset.mem_filter.mp h).2⟩
            rcases hP'_cov v hvS' with ⟨q, hqP', hq_dist, hq_le⟩ | ⟨hxv_lt, hxv_far⟩
            · left; exact ⟨q, Finset.mem_insert_of_mem hqP', hq_dist, hq_le⟩
            · right; refine ⟨hxv_lt, fun q hq => ?_⟩
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · by_cases h0 : x v = 0
                · exact Or.inr h0
                · exact Or.inl (hp_sep_S' v hvS' (by omega))
              · exact hxv_far q hq'
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro v hvS; right
        have hlt : x v < T := by
          by_contra hge; push Not at hge; exact hne ⟨v, Finset.mem_filter.mpr ⟨hvS, hge⟩⟩
        exact ⟨hlt, by simp⟩
  obtain ⟨P, hP_mem, hP_sep, hP_cov⟩ := hgreedy L2 Finset.univ (by simp)
  let J : Fin L2 → Finset (Fin L2) := fun p =>
    (Finset.range (R (x p) + 1)).image (fun s =>
      p - ⟨R (x p) / 2, by have := hR_hi p; omega⟩ + ⟨s % L2, Nat.mod_lt s (by omega)⟩)
  let I : Fin L2 → Finset (Fin L2) := fun p =>
    (Finset.univ.filter (fun v => min (p - v).val (v - p).val ≤ k0 ∧ T ≤ x v ∧ x v ≤ x p)) ∪
    ((J p).filter (fun v => 0 < x v ∧ x v < T))
  let U : Finset (Fin L2) := Finset.univ.filter (fun v => (∀ p ∈ P, v ∉ J p) ∧ 0 < x v ∧ x v < T)
  have hJ_card : ∀ p ∈ P, (J p).card = R (x p) + 1 := by
    intro p _
    have hRlt : R (x p) + 1 ≤ L2 := by have := hR_hi p; omega
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have hv := congrArg Fin.val (add_left_cancel hab)
      simp only [Nat.mod_eq_of_lt (by omega : a < L2), Nat.mod_eq_of_lt (by omega : b < L2)] at hv
      exact hv
  have hJ_side : ∀ p ∈ P, ∀ z ∈ J p,
      (p - z).val ≤ R (x p) / 2 ∨ (z - p).val ≤ (R (x p) + 1) / 2 := by
    intro p _ z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hs' := Finset.mem_range.mp hs
    have hRlt : R (x p) < L2 := by have := hR_hi p; omega
    let f2 := R (x p) / 2
    have hsm : (⟨s % L2, Nat.mod_lt s (by omega)⟩ : Fin L2) = ⟨s, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hsm]
    by_cases hle : s ≤ f2
    · left
      have hsub : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2 - s, by omega⟩ := by
        have h1 : p - (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) = ⟨f2, by omega⟩ - ⟨s, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show s + (f2 - s) = f2 by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
    · right
      have hsub : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s - f2, by omega⟩ := by
        have h1 : (p - ⟨f2, by omega⟩ + ⟨s, by omega⟩) - p = ⟨s, by omega⟩ - ⟨f2, by omega⟩ := by abel
        rw [h1]; symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show f2 + (s - f2) = s by omega]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; simp only; omega
  have htri : ∀ a b c : Fin L2, (a - b).val ≤ (a - c).val + (c - b).val := by
    intro a b c; rw [show a - b = (a - c) + (c - b) by abel, Fin.val_add]; exact Nat.mod_le _ _
  have hJ_disj : (P : Set (Fin L2)).PairwiseDisjoint J := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzp hzq
    have hsep := hP_sep p hp q hq hpq
    rcases hJ_side p hp z hzp with hpL | hpR <;> rcases hJ_side q hq z hzq with hqL | hqR
    · by_cases hle : (p - z).val ≤ (q - z).val
      · have h1 : (q - p).val ≤ (q - z).val := by
          rw [show q - p = (q - z) - (p - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x q) / 2 := le_trans (min_le_right _ _) (le_trans h1 hqL)
        omega
      · have h1 : (p - q).val ≤ (p - z).val := by
          rw [show p - q = (p - z) - (q - z) by abel, Fin.val_sub]
          have := (p - z).isLt; have := (q - z).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ R (x p) / 2 := le_trans (min_le_left _ _) (le_trans h1 hpL)
        omega
    · have h1 := htri p q z; have h2 := hceil_floor (R (x p)) (R (x q))
      have : min (p - q).val (q - p).val ≤ (p - q).val := min_le_left _ _; omega
    · have h1 := htri q p z; have h2 := hceil_floor (R (x q)) (R (x p))
      have : min (p - q).val (q - p).val ≤ (q - p).val := min_le_right _ _; omega
    · by_cases hle : (z - p).val ≤ (z - q).val
      · have h1 : (p - q).val ≤ (z - q).val := by
          rw [show p - q = (z - q) - (z - p) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x q) + 1) / 2 := le_trans (min_le_left _ _) (le_trans h1 hqR)
        omega
      · have h1 : (q - p).val ≤ (z - p).val := by
          rw [show q - p = (z - p) - (z - q) by abel, Fin.val_sub]
          have := (z - p).isLt; have := (z - q).isLt
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have : min (p - q).val (q - p).val ≤ (R (x p) + 1) / 2 := le_trans (min_le_right _ _) (le_trans h1 hpR)
        omega
  have hUJ_disj : Disjoint U (P.biUnion J) := by
    rw [Finset.disjoint_left]; intro v hvU hvJ
    obtain ⟨p, hpP, hvJp⟩ := Finset.mem_biUnion.mp hvJ
    exact (Finset.mem_filter.mp hvU).2.1 p hpP hvJp
  have hpack : U.card + ∑ p ∈ P, (R (x p) + 1) ≤ L2 := by
    have h1 := Finset.card_le_univ (U ∪ P.biUnion J)
    rw [Finset.card_union_of_disjoint hUJ_disj, Finset.card_biUnion hJ_disj, Fintype.card_fin] at h1
    have h2 : ∑ p ∈ P, (J p).card = ∑ p ∈ P, (R (x p) + 1) := Finset.sum_congr rfl hJ_card
    omega
  have hcl_bound : ∀ p ∈ P, ∑ v ∈ I p, x v ≤ C * (R (x p) + 1) := by
    intro p hpP
    have hpT : T ≤ x p := (hP_mem p hpP).2
    let M := x p
    let leftV : ℕ → Fin L2 := fun j => p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩
    let rightV : ℕ → Fin L2 := fun j => p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩
    have hI_dist : ∀ v ∈ I p, min (p - v).val (v - p).val ≤ k0 := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact (Finset.mem_filter.mp hv1).2.1
      · have hvJ := (Finset.mem_filter.mp hv2).1
        have hvpos := (Finset.mem_filter.mp hv2).2.1
        by_contra hgt; push Not at hgt
        rcases hJ_side p hpP v hvJ with hL | hR
        · have hle : (p - v).val ≤ R (x p) := by omega
          have hge : k0 + 1 ≤ (p - v).val := by omega
          exact absurd (hpiv p v (p - v).val hge hle (Or.inl rfl)) (by omega)
        · have hle : (v - p).val ≤ R (x p) := by omega
          have hge : k0 + 1 ≤ (v - p).val := by omega
          exact absurd (hpiv p v (v - p).val hge hle (Or.inr rfl)) (by omega)
    have hI_sub : I p ⊆ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)) := by
      intro v hv
      have hv_d := hI_dist v hv
      by_cases hvp : v = p
      · exact hvp ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases le_total (p - v).val (v - p).val with hL | hR
        · rw [min_eq_left hL] at hv_d
          have hpos : 1 ≤ (p - v).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (p - v).val = 0; omega))).symm
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨k0 - (p - v).val, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [leftV]
          have h1 : (⟨(k0 - (k0 - (p - v).val)) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = p - v := by
            apply Fin.ext; change (k0 - (k0 - (p - v).val)) % L2 = (p - v).val
            rw [show k0 - (k0 - (p - v).val) = (p - v).val by omega, Nat.mod_eq_of_lt (p - v).isLt]
          rw [h1]; abel
        · rw [min_eq_right hR] at hv_d
          have hpos : 1 ≤ (v - p).val := by
            by_contra h0; exact hvp (sub_eq_zero.mp (Fin.ext (by change (v - p).val = 0; omega)))
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(v - p).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [rightV]
          have h1 : (⟨((v - p).val - 1 + 1) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = v - p := by
            apply Fin.ext; change ((v - p).val - 1 + 1) % L2 = (v - p).val
            rw [show (v - p).val - 1 + 1 = (v - p).val by omega, Nat.mod_eq_of_lt (v - p).isLt]
          rw [h1]; abel
    let gI : Fin L2 → ℕ := fun v => if v ∈ I p then x v else 0
    have hsum_I : ∑ v ∈ I p, x v ≤ M + ∑ j ∈ Finset.range k0, (gI (leftV j) + gI (rightV j)) := by
      have h1 : ∑ v ∈ I p, x v = ∑ v ∈ I p, gI v :=
        Finset.sum_congr rfl (fun v hv => by simp [gI, hv])
      rw [h1]
      have h2 := Finset.sum_le_sum_of_subset (f := gI) hI_sub
      have h3 : ∑ v ∈ insert p (((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)), gI v ≤
          gI p + ∑ v ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV), gI v := by
        by_cases hmem : p ∈ ((Finset.range k0).image leftV) ∪ ((Finset.range k0).image rightV)
        · rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.sum_insert hmem]
      have h4 := sum_union_le_nat ((Finset.range k0).image leftV) ((Finset.range k0).image rightV) gI
      have h5 := Finset.sum_image_le_of_nonneg (s := Finset.range k0) (g := leftV) (f := gI) (fun _ _ => Nat.zero_le _)
      have h6 := Finset.sum_image_le_of_nonneg (s := Finset.range k0) (g := rightV) (f := gI) (fun _ _ => Nat.zero_le _)
      rw [Finset.sum_add_distrib]
      have hgp : gI p ≤ M := by simp only [gI]; split_ifs <;> omega
      omega
    have hpair_le : ∀ j ∈ Finset.range k0,
        gI (leftV j) + gI (rightV j) ≤
          max M ((if k0 - j ≤ R (x p) / 2 then T - 1 else 0) +
                 (if j + 1 ≤ (R (x p) + 1) / 2 then T - 1 else 0)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hdist : (rightV j - leftV j).val = k0 + 1 := by
        have hsub : rightV j - leftV j = ⟨k0 + 1, by omega⟩ := by
          simp only [rightV, leftV]
          rw [show p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ - (p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩) =
              ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ + ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩ by abel]
          apply Fin.ext; rw [Fin.val_add]; simp only
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < L2), Nat.mod_eq_of_lt (by omega : k0 - j < L2),
              show j + 1 + (k0 - j) = k0 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
      have hL_val : (p - leftV j).val = k0 - j := by
        simp only [leftV]; rw [show p - (p - ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩) =
          ⟨(k0 - j) % L2, Nat.mod_lt _ (by omega)⟩ by abel]
        exact Nat.mod_eq_of_lt (by omega)
      have hR_val : (rightV j - p).val = j + 1 := by
        simp only [rightV]; rw [show (p + ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩) - p =
          ⟨(j + 1) % L2, Nat.mod_lt _ (by omega)⟩ by abel]
        exact Nat.mod_eq_of_lt (by omega)
      have hg_le_M : ∀ v, gI v ≤ M := by
        intro v; simp only [gI]; split_ifs with hv
        · rcases Finset.mem_union.mp hv with h1 | h2
          · exact (Finset.mem_filter.mp h1).2.2.2
          · have := (Finset.mem_filter.mp h2).2.2; omega
        · omega
      by_cases hL : T ≤ x (leftV j)
      · have hR0 : x (rightV j) = 0 := hpair_ex (leftV j) (rightV j) (Or.inr hdist) hL
        have hgR0 : gI (rightV j) = 0 := by simp [gI, hR0]
        have := hg_le_M (leftV j); omega
      · by_cases hR : T ≤ x (rightV j)
        · have hL0 : x (leftV j) = 0 := hpair_ex (rightV j) (leftV j) (Or.inl hdist) hR
          have hgL0 : gI (leftV j) = 0 := by simp [gI, hL0]
          have := hg_le_M (rightV j); omega
        · have hgL_sm : gI (leftV j) ≤ if k0 - j ≤ R (x p) / 2 then T - 1 else 0 := by
            simp only [gI]; split_ifs with hv hle
            · omega
            · exfalso
              rcases Finset.mem_union.mp hv with h1 | h2
              · exact hL (Finset.mem_filter.mp h1).2.2.1
              · have hvJ := (Finset.mem_filter.mp h2).1
                rcases hJ_side p hpP (leftV j) hvJ with hsideL | hsideR
                · rw [hL_val] at hsideL; exact hle hsideL
                · have hsum : (leftV j - p).val + (p - leftV j).val = L2 := by
                    have h1 : (leftV j - p).val = L2 - (p - leftV j).val := by
                      rw [show leftV j - p = 0 - (p - leftV j) by abel, Fin.val_sub]
                      rw [Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt (by rw [hL_val]; omega)]
                    omega
                  have := hR_hi p; rw [hL_val] at hsum; omega
            · omega
            · omega
          have hgR_sm : gI (rightV j) ≤ if j + 1 ≤ (R (x p) + 1) / 2 then T - 1 else 0 := by
            simp only [gI]; split_ifs with hv hle
            · omega
            · exfalso
              rcases Finset.mem_union.mp hv with h1 | h2
              · exact hR (Finset.mem_filter.mp h1).2.2.1
              · have hvJ := (Finset.mem_filter.mp h2).1
                rcases hJ_side p hpP (rightV j) hvJ with hsideL | hsideR
                · have hsum : (p - rightV j).val + (rightV j - p).val = L2 := by
                    have h1 : (p - rightV j).val = L2 - (rightV j - p).val := by
                      rw [show p - rightV j = 0 - (rightV j - p) by abel, Fin.val_sub]
                      rw [Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt (by rw [hR_val]; omega)]
                    omega
                  have := hR_hi p; rw [hR_val] at hsum; omega
                · rw [hR_val] at hsideR; exact hle hsideR
            · omega
            · omega
          omega
    have hsum_pairs := Finset.sum_le_sum hpair_le
    exact le_trans (le_trans hsum_I (Nat.add_le_add_left hsum_pairs M)) (hclust p hpT)
  have hU_le : ∑ v ∈ U, x v ≤ U.card * C := by
    calc ∑ v ∈ U, x v ≤ ∑ _v ∈ U, C := Finset.sum_le_sum (fun v hv => by
          have := (Finset.mem_filter.mp hv).2.2.2; omega)
      _ = U.card * C := by rw [Finset.sum_const, smul_eq_mul]
  have hcov_all : (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v) ⊆ U ∪ P.biUnion I := by
    intro v hv
    have hvpos : 0 < x v := (Finset.mem_filter.mp hv).2
    by_cases hvT : T ≤ x v
    · apply Finset.mem_union_right
      rcases hP_cov v (Finset.mem_univ v) with ⟨p, hpP, hd, hle⟩ | ⟨hlt, _⟩
      · exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd, hvT, hle⟩)⟩
      · omega
    · by_cases hJ : ∃ p ∈ P, v ∈ J p
      · obtain ⟨p, hpP, hvJ⟩ := hJ
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hvJ, hvpos, by omega⟩)⟩)
      · push Not at hJ
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hJ, hvpos, by omega⟩)
  have htot : ∑ v : Fin L2, x v = ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun v _ => ?_); split_ifs <;> omega
  have htot_le : ∑ v : Fin L2, x v ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := by
    rw [htot]
    calc ∑ v ∈ (Finset.univ : Finset (Fin L2)).filter (fun v => 0 < x v), x v
        ≤ ∑ v ∈ U ∪ P.biUnion I, x v := Finset.sum_le_sum_of_subset hcov_all
      _ ≤ (∑ v ∈ U, x v) + ∑ v ∈ P.biUnion I, x v := sum_union_le_nat _ _ _
      _ ≤ (∑ v ∈ U, x v) + ∑ p ∈ P, ∑ v ∈ I p, x v := Nat.add_le_add_left (sum_biUnion_le_nat P I x) _
  have hP_sum : ∑ p ∈ P, ∑ v ∈ I p, x v ≤ C * ∑ p ∈ P, (R (x p) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hcl_bound
  calc ∑ v : Fin L2, x v
      ≤ U.card * C + C * ∑ p ∈ P, (R (x p) + 1) := by omega
    _ = C * (U.card + ∑ p ∈ P, (R (x p) + 1)) := by ring
    _ ≤ C * L2 := Nat.mul_le_mul_left _ hpack

/-- Unified zig-zag sum for piecewise-shifted `c i = a i` (`i < m`) / `c i = a i + 2*s` (`i >= m`). -/
private lemma sum_zigzag_gap2s (s : ℕ) : ∀ (q m : ℕ) (a : Fin (2 * q + 1) → ℕ),
    StrictMono a → m ≤ 2 * q + 1 →
    let c : Fin (2 * q + 1) → ℕ := fun i => if i.val < m then a i else a i + 2 * s
    (∑ j : Fin q, ((a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩) +
                   (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩))) + 2 * q =
      a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩ + 2 * q +
        if m = 2 * q + 1 ∨ m % 2 = 1 ∨ m = 0 then 0 else 2 * s := by
  intro q; induction q with
  | zero =>
    intro m a _ hm c
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.mul_zero, Nat.sub_self, Nat.add_zero]
    have : m = 1 ∨ m % 2 = 1 ∨ m = 0 := by omega
    simp [this]
  | succ t ih =>
    intro m a hmono hm c
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    let a' : Fin (2 * t + 1) → ℕ := fun i => a ⟨i.val, by omega⟩
    have hmono' : StrictMono a' := fun i j hij => hmono (Fin.mk_lt_mk.mpr hij)
    let m' := min m (2 * t + 1)
    have hih := ih m' a' hmono' (min_le_right _ _)
    have hsum_eq :
        ∑ j : Fin t, ((a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩) +
                      (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩)) =
        ∑ j : Fin t, ((a' ⟨2 * j.val + 1, by omega⟩ - a' ⟨2 * j.val, by omega⟩) +
                      ((if (⟨2 * j.val + 2, by omega⟩ : Fin (2 * t + 1)).val < m' then a' ⟨2 * j.val + 2, by omega⟩
                        else a' ⟨2 * j.val + 2, by omega⟩ + 2 * s) -
                       (if (⟨2 * j.val + 1, by omega⟩ : Fin (2 * t + 1)).val < m' then a' ⟨2 * j.val + 1, by omega⟩
                        else a' ⟨2 * j.val + 1, by omega⟩ + 2 * s))) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj := j.isLt
      have h1 : (2 * j.val + 2 < m) ↔ (2 * j.val + 2 < m') := by dsimp only [m']; omega
      have h2 : (2 * j.val + 1 < m) ↔ (2 * j.val + 1 < m') := by dsimp only [m']; omega
      simp only [c, a', h1, h2]
    rw [hsum_eq]
    have h0 : a ⟨0, by omega⟩ ≤ a ⟨2 * t, by omega⟩ := by
      by_cases ht : t = 0
      · subst ht; exact le_refl _
      · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have h1 : a ⟨2 * t, by omega⟩ < a ⟨2 * t + 1, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h2 : a ⟨2 * t + 1, by omega⟩ < a ⟨2 * t + 2, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h2t : a ⟨2 * (t + 1), by omega⟩ = a ⟨2 * t + 2, by omega⟩ := congrArg a (Fin.ext (by dsimp only; omega))
    simp only [c, a', m'] at hih ⊢
    rw [h2t]
    split_ifs at hih ⊢ <;> omega

/-- Reverse-role zig-zag sum: `O2` arcs on `(2j, 2j+1)`, `O1` arcs on `(2j+1, 2j+2)`. -/
private lemma sum_zigzag_gap2s_rev (s : ℕ) : ∀ (q m : ℕ) (a : Fin (2 * q + 1) → ℕ),
    StrictMono a → m ≤ 2 * q + 1 → m % 2 = 0 →
    let c : Fin (2 * q + 1) → ℕ := fun i => if i.val < m then a i else a i + 2 * s
    (∑ j : Fin q, ((c ⟨2 * j.val + 1, by omega⟩ - c ⟨2 * j.val, by omega⟩) +
                   (a ⟨2 * j.val + 2, by omega⟩ - a ⟨2 * j.val + 1, by omega⟩))) + 2 * q =
      a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩ + 2 * q := by
  intro q; induction q with
  | zero => intro m a _ _ _ c; simp
  | succ t ih =>
    intro m a hmono hm hmev c
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    let a' : Fin (2 * t + 1) → ℕ := fun i => a ⟨i.val, by omega⟩
    have hmono' : StrictMono a' := fun i j hij => hmono (Fin.mk_lt_mk.mpr hij)
    have hih := ih (min m (2 * t)) a' hmono' (by omega) (by omega)
    have hsum_eq :
        ∑ j : Fin t, ((c ⟨2 * j.val + 1, by omega⟩ - c ⟨2 * j.val, by omega⟩) +
                      (a ⟨2 * j.val + 2, by omega⟩ - a ⟨2 * j.val + 1, by omega⟩)) =
        ∑ j : Fin t, (((if (⟨2 * j.val + 1, by omega⟩ : Fin (2 * t + 1)).val < min m (2 * t)
                        then a' ⟨2 * j.val + 1, by omega⟩ else a' ⟨2 * j.val + 1, by omega⟩ + 2 * s) -
                       (if (⟨2 * j.val, by omega⟩ : Fin (2 * t + 1)).val < min m (2 * t)
                        then a' ⟨2 * j.val, by omega⟩ else a' ⟨2 * j.val, by omega⟩ + 2 * s)) +
                      (a' ⟨2 * j.val + 2, by omega⟩ - a' ⟨2 * j.val + 1, by omega⟩)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj := j.isLt
      have ha1 : (2 * j.val + 1 < m) ↔ (2 * j.val + 1 < min m (2 * t)) := by omega
      have ha0 : (2 * j.val < m) ↔ (2 * j.val < min m (2 * t)) := by omega
      simp only [c, a', ha1, ha0]
    rw [hsum_eq]
    have h0 : a ⟨0, by omega⟩ ≤ a ⟨2 * t, by omega⟩ := by
      by_cases ht : t = 0
      · subst ht; exact le_refl _
      · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have h1' : a ⟨2 * t, by omega⟩ < a ⟨2 * t + 1, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h2' : a ⟨2 * t + 1, by omega⟩ < a ⟨2 * t + 2, by omega⟩ := hmono (Fin.mk_lt_mk.mpr (by omega))
    have h2t : a ⟨2 * (t + 1), by omega⟩ = a ⟨2 * t + 2, by omega⟩ := congrArg a (Fin.ext (by dsimp only; omega))
    simp only [c, a'] at hih ⊢
    rw [h2t]
    split_ifs <;> omega

/-- Unified `Post` zig-zag cycle for `L2 = L1 + 2*s` (`s >= 1`), forbidding `C_{L1 - 2}`. -/
private lemma gap2s_detour_post {V : Type*} {G : SimpleGraph V}
    {L1 s : ℕ} [NeZero L1] [NeZero (L1 + 2 * s)] (hL1 : 13 ≤ L1) (hs : 1 ≤ s)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2 * s) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2 * s), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {r q m : ℕ} (hr_lo : s + 2 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (hm_le : m ≤ 2 * q + 1)
    (hbal : if m = 2 * q + 1 ∨ m % 2 = 1 then 2 * q + 1 = 2 * r - 3 else 2 * q + 1 = 2 * r - 3 - 2 * s)
    (hbal_ok : m = 2 * q + 1 ∨ m % 2 = 1 ∨ 2 * s + 4 ≤ 2 * r)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (a : Fin (2 * q + 1) → ℕ) (hma : StrictMono a)
    (hlo : 2 * r < a ⟨0, by omega⟩) (hhi : ∀ i, a i < L1)
    (hadj : ∀ i, G.Adj (f1 ⟨a i, hhi i⟩) (f2 ⟨if i.val < m then a i else a i + 2 * s, by
      have := hhi i; split_ifs <;> omega⟩)) : False := by
  let L2 := L1 + 2 * s
  let c : Fin (2 * q + 1) → ℕ := fun i => if i.val < m then a i else a i + 2 * s
  have hmc : StrictMono c := by
    intro i j hij; dsimp only [c]; have := hma hij; split_ifs <;> omega
  have hchi : ∀ i, c i < L2 := by intro i; dsimp only [c, L2]; have := hhi i; split_ifs <;> omega
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q a c hma hmc hhi hchi hadj
  have hdl_sum : dl.length = a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩ + 2 * q +
      if m = 2 * q + 1 ∨ m % 2 = 1 ∨ m = 0 then 0 else 2 * s := by
    rw [hdl_len]; simpa only [c] using sum_zigzag_gap2s s q m a hma hm_le
  let a0 := a ⟨0, by omega⟩
  let c0 := c ⟨0, by omega⟩
  let a2q := a ⟨2 * q, by omega⟩
  have ha0_le : a0 ≤ a2q := by
    by_cases hq0 : q = 0
    · exact le_of_eq (congrArg a (Fin.ext (by simp [hq0])))
    · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
  have ha2q_lt : a2q < L1 := hhi ⟨2 * q, by omega⟩
  have hc0_gt : 2 * r < c0 := by dsimp only [c0, c, a0] at hlo ⊢; split_ifs <;> omega
  have hc0_eq : c0 = if 0 < m then a0 else a0 + 2 * s := rfl
  let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (c0 - 2 * r + 1)
  let Pend : List V := fwdArc f1 a2q (L1 - a2q)
  let vs := (P0 ++ dl) ++ Pend
  have hP0_len : P0.length = c0 - 2 * r + 2 := by simp [P0, fwdArc_len]
  have hPend_len : Pend.length = L1 - a2q := fwdArc_len _ _ _
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, List.length_append, hP0_len, hdl_sum, hPend_len]
    dsimp only [a0, c0, a2q, c] at ha0_le ha2q_lt hlo ⊢
    split_ifs at hbal ⊢ <;> omega
  have hP0_arc_ne : fwdArc f2 (2 * r) (c0 - 2 * r + 1) ≠ [] := by
    intro h; have := congrArg List.length h; simp [fwdArc_len] at this
  have hPend_ne : Pend ≠ [] := by
    intro h; have := congrArg List.length h; rw [hPend_len, List.length_nil] at this; omega
  have hP0_mem : ∀ w ∈ P0, w = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L2), 2 * r ≤ u ∧ u ≤ c0 ∧ w = f2 ⟨u, hu⟩ := by
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inl rfl
    · right; simp only [fwdArc, List.mem_map, List.mem_range] at hw'
      obtain ⟨t, ht, rfl⟩ := hw'; refine ⟨2 * r + t, by have := hchi ⟨0, by omega⟩; dsimp only [c0] at ht ⊢; omega,
        by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by have := hchi ⟨0, by omega⟩; dsimp only [c0] at ht ⊢; omega))
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L1), a2q ≤ u ∧ u < L1 ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, fwdArc, List.mem_map, List.mem_range] at hw
    obtain ⟨t, ht, rfl⟩ := hw; refine ⟨a2q + t, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by have := hchi ⟨0, by omega⟩; dsimp only [c0]; omega)⟩
    intro hmem; simp only [fwdArc, List.mem_map] at hmem; obtain ⟨_, _, h⟩ := hmem; exact hdisj _ _ h.symm
  have hP0_ch : P0.IsChain G.Adj := by
    have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (c0 - 2 * r + 1) := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
    rw [show (⟨(2 * r) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = ⟨2 * r, by omega⟩ from
      Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact hpiv
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨c0, hchi ⟨0, by omega⟩⟩ := by
    simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
    congr 1; apply Fin.ext; change (2 * r + (c0 - 2 * r + 1 - 1)) % L2 = c0
    have := hchi ⟨0, by omega⟩; dsimp only [c0] at hc0_eq ⊢
    rw [show 2 * r + (c0 - 2 * r + 1 - 1) = c0 by dsimp only [c0, c] at hlo ⊢; split_ifs <;> omega,
        Nat.mod_eq_of_lt this]
  have hPend_head : Pend.head hPend_ne = f1 ⟨a2q, ha2q_lt⟩ := by
    rw [fwdArc_head _ _ _ hPend_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt ha2q_lt)
  have hPend_last : Pend.getLast hPend_ne = f1 ⟨L1 - 1, by omega⟩ := by
    rw [fwdArc_last _ _ _ hPend_ne]; congr 1; apply Fin.ext
    change (a2q + (L1 - a2q - 1)) % L1 = L1 - 1
    rw [show a2q + (L1 - a2q - 1) = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hP0dl_nd : (P0 ++ dl).Nodup := by
    rw [List.nodup_append]; refine ⟨hP0_nd, hdl_nd, ?_⟩
    intro u hu v hv heq; subst heq
    rcases hP0_mem u hu with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
    · rcases hdl_mem _ hv with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨_, _, _, _, h⟩
      · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); omega
      · exact hdisj _ _ h
    · rcases hdl_mem _ hv with ⟨_, _, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
      · exact hdisj _ _ h.symm
      · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [c0] at hu1_le; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨hP0dl_nd, fwdArc_nodup f1 hf1 _ _ (by omega), ?_⟩
    intro u hu v hv heq; subst heq
    obtain ⟨u2, hu2, hu2_ge, _, rfl⟩ := hPend_mem _ hv
    rcases List.mem_append.mp hu with hu0 | hudl
    · rcases hP0_mem _ hu0 with h | ⟨_, _, _, _, h⟩
      · have hfv : u2 = 0 := congrArg Fin.val (hf1 h); dsimp only [a0, a2q] at ha0_le hu2_ge hlo; omega
      · exact hdisj _ _ h
    · rcases hdl_mem _ hudl with ⟨u1, hu1, _, hu1_lt, h⟩ | ⟨_, _, _, _, h⟩
      · have hfv : u2 = u1 := congrArg Fin.val (hf1 h); dsimp only [a2q] at hu2_ge hu1_lt; omega
      · exact hdisj _ _ h
  have hP0dl_ch : (P0 ++ dl).IsChain G.Adj := by
    apply isChain_append P0 dl hP0_ch hdl_ch
    intro _ hne; rw [hP0_last, (hdl_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
  have hch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend hP0dl_ch (fwdArc_chain (by omega) f1 hcyc1 _ _)
    intro _ _; rw [hPend_head]
    by_cases hdl_e : dl = []
    · have hq0 : q = 0 := by
        have := congrArg List.length hdl_e; rw [hdl_sum, List.length_nil] at this; omega
      have ha_eq : a2q = a0 := by dsimp only [a0, a2q]; congr 1; exact Fin.ext (by simp [hq0])
      simp only [hdl_e, List.append_nil, hP0_last]
      rw [show f1 ⟨a2q, ha2q_lt⟩ = f1 ⟨a0, hhi ⟨0, by omega⟩⟩ from congrArg f1 (Fin.ext ha_eq)]
      exact (hadj ⟨0, by omega⟩).symm
    · rw [List.getLast_append_of_ne_nil _ hdl_e, (hdl_end hdl_e).2]
      exact (hadj ⟨2 * q, by omega⟩).symm
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne_vs : vs ≠ [] := List.append_ne_nil_of_right_ne_nil _ hPend_ne
    have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
    have hne_p0dl : P0 ++ dl ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
    rw [← List.getLast_eq_getElem hne_vs, ← List.head_eq_getElem_zero hne_vs]
    rw [List.getLast_append_of_ne_nil _ hPend_ne, hPend_last,
        List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0]
    simp only [P0, List.head_cons]
    have h1 : (⟨0, by omega⟩ : Fin L1) = ⟨L1 - 1, by omega⟩ + 1 := by
      apply Fin.ext; symm; rw [fin_val_add_one (by omega)]; simp only; split_ifs <;> omega
    rw [h1]; exact hcyc1 _
  have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rw [hvs_len] at hc; exact hno hc

/-- Unified LEFT detour cycle for `L2 = L1 + 2*s` (`s >= 1`). -/
private lemma gap2s_detour_left {V : Type*} {G : SimpleGraph V}
    {L1 s : ℕ} [NeZero L1] [NeZero (L1 + 2 * s)] (hL1 : 13 ≤ L1) (hs : 1 ≤ s)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2 * s) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2 * s), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {r x cx q m : ℕ} (hr_hi : 2 * r < L1)
    (hx_pos : 0 < x) (hx_lt : x < 2 * r) (hcx_lt : cx < 2 * r)
    (hm_le : m ≤ 2 * q) (hm_ev : m % 2 = 0)
    (hbal : x + cx + 2 * s + 2 * q + 4 = 2 * r)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (hx_adj : G.Adj (f1 ⟨x, by omega⟩) (f2 ⟨cx, by omega⟩))
    (w : Fin (2 * q) → ℕ) (hmw : StrictMono w)
    (hlo : ∀ i, 2 * r < w i) (hhi : ∀ i, w i < L1)
    (hadj : ∀ i, G.Adj (f1 ⟨w i, hhi i⟩) (f2 ⟨if i.val < m then w i else w i + 2 * s, by
      have := hhi i; split_ifs <;> omega⟩)) : False := by
  let L2 := L1 + 2 * s
  by_cases hq0 : q = 0
  · subst hq0
    have ha : (⟨0, by omega⟩ : Fin L1) ≠ ⟨x, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hb : (⟨2 * r, by omega⟩ : Fin L2) ≠ ⟨cx, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have h1 : ((⟨x, by omega⟩ : Fin L1) - ⟨0, by omega⟩).val = x := by
      rw [Fin.val_sub]; simp [Nat.mod_eq_of_lt (by omega : x < L1)]
    have h2 : ((⟨cx, by omega⟩ : Fin L2) - ⟨2 * r, by omega⟩).val = L2 - 2 * r + cx := by
      rw [Fin.val_sub]; dsimp only [L2]
      rw [Nat.mod_eq_of_lt (by omega : L1 + 2 * s - 2 * r + cx < L1 + 2 * s)]
    have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb hpiv hx_adj
      (Or.inl h1.symm) (Or.inl h2.symm)
    rw [show x + (L2 - 2 * r + cx) + 2 = L1 - 2 by dsimp only [L2]; omega] at hc
    exact hno hc
  · have hq1_pos : 1 ≤ q := by omega
    let q1 := q - 1
    have h2q : 2 * q1 + 2 = 2 * q := by dsimp only [q1]; omega
    let c : Fin (2 * q) → ℕ := fun i => if i.val < m then w i else w i + 2 * s
    have hmc : StrictMono c := by
      intro i j hij; dsimp only [c]; have := hmw hij; split_ifs <;> omega
    have hchi : ∀ i, c i < L2 := by intro i; dsimp only [c, L2]; have := hhi i; split_ifs <;> omega
    let a' : Fin (2 * q1 + 1) → ℕ := fun i => w ⟨i.val, by omega⟩
    let c' : Fin (2 * q1 + 1) → ℕ := fun i => c ⟨i.val, by omega⟩
    have hma' : StrictMono a' := fun i j hij => hmw (Fin.mk_lt_mk.mpr hij)
    have hmc' : StrictMono c' := fun i j hij => hmc (Fin.mk_lt_mk.mpr hij)
    obtain ⟨dl0, hdl0_len, hdl0_nd, hdl0_ch, hdl0_end, hdl0_mem⟩ :=
      exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q1 a' c' hma' hmc'
        (fun i => hhi ⟨i.val, by omega⟩) (fun i => hchi ⟨i.val, by omega⟩) (fun i => hadj ⟨i.val, by omega⟩)
    let m' := min m (2 * q1 + 1)
    have hdl0_sum : dl0.length = w ⟨2 * q1, by omega⟩ - w ⟨0, by omega⟩ + 2 * q1 +
        if m' = 2 * q1 + 1 ∨ m' % 2 = 1 ∨ m' = 0 then 0 else 2 * s := by
      rw [hdl0_len]
      have h1 := sum_zigzag_gap2s s q1 m' a' hma' (min_le_right _ _)
      have hcongr :
          (∑ j : Fin q1, ((a' ⟨2 * j.val + 1, by omega⟩ - a' ⟨2 * j.val, by omega⟩) +
                          (c' ⟨2 * j.val + 2, by omega⟩ - c' ⟨2 * j.val + 1, by omega⟩))) + 2 * q1 =
          (∑ j : Fin q1, ((a' ⟨2 * j.val + 1, by omega⟩ - a' ⟨2 * j.val, by omega⟩) +
                          ((if (⟨2 * j.val + 2, by omega⟩ : Fin (2 * q1 + 1)).val < m' then a' ⟨2 * j.val + 2, by omega⟩
                            else a' ⟨2 * j.val + 2, by omega⟩ + 2 * s) -
                           (if (⟨2 * j.val + 1, by omega⟩ : Fin (2 * q1 + 1)).val < m' then a' ⟨2 * j.val + 1, by omega⟩
                            else a' ⟨2 * j.val + 1, by omega⟩ + 2 * s)))) + 2 * q1 := by
        congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj := j.isLt
        have ha1 : (2 * j.val + 2 < m) ↔ (2 * j.val + 2 < m') := by dsimp only [m']; omega
        have ha2 : (2 * j.val + 1 < m) ↔ (2 * j.val + 1 < m') := by dsimp only [m']; omega
        simp only [c', c, a', ha1, ha2]
      exact hcongr.trans h1
    let w0 := w ⟨0, by omega⟩
    let c0 := c ⟨0, by omega⟩
    let wp := w ⟨2 * q1, by omega⟩
    let wl := w ⟨2 * q - 1, by omega⟩
    let cl := c ⟨2 * q - 1, by omega⟩
    have hw0_gt : 2 * r < w0 := hlo ⟨0, by omega⟩
    have hc0_gt : 2 * r < c0 := by dsimp only [c0, c, w0] at hw0_gt ⊢; split_ifs <;> omega
    have hw0_le_wp : w0 ≤ wp := by
      by_cases h0 : q1 = 0
      · exact le_of_eq (congrArg w (Fin.ext (by simp [h0])))
      · exact le_of_lt (hmw (Fin.mk_lt_mk.mpr (by omega)))
    have hwp_lt_wl : wp < wl := hmw (Fin.mk_lt_mk.mpr (by omega))
    have hwl_lt : wl < L1 := hhi ⟨2 * q - 1, by omega⟩
    have hcl_lt : cl < L2 := hchi ⟨2 * q - 1, by omega⟩
    have hc0_le_cl : c0 < cl := hmc (Fin.mk_lt_mk.mpr (by omega))
    let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (c0 - 2 * r + 1)
    let segL : List V := fwdArc f1 wp (wl - wp + 1)
    let P2 : List V := fwdArc f2 cl (L2 - cl + cx + 1)
    let P1 : List V := (fwdArc f1 1 x).reverse
    let vs := ((P0 ++ dl0) ++ (segL ++ P2)) ++ P1
    have hP0_len : P0.length = c0 - 2 * r + 2 := by simp [P0, fwdArc_len]
    have hsegL_len : segL.length = wl - wp + 1 := fwdArc_len _ _ _
    have hP2_len : P2.length = L2 - cl + cx + 1 := fwdArc_len _ _ _
    have hP1_len : P1.length = x := by simp [P1, fwdArc_len]
    have hvs_len : vs.length = L1 - 2 := by
      simp only [vs, List.length_append, hP0_len, hdl0_sum, hsegL_len, hP2_len, hP1_len]
      dsimp only [w0, c0, wp, wl, cl, c, m', L2] at hw0_gt hw0_le_wp hwp_lt_wl hwl_lt hcl_lt ⊢
      split_ifs <;> omega
    have hP0_arc_ne : fwdArc f2 (2 * r) (c0 - 2 * r + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [fwdArc_len] at this
    have hsegL_ne : segL ≠ [] := by intro h; have := congrArg List.length h; rw [hsegL_len, List.length_nil] at this; omega
    have hP2_ne : P2 ≠ [] := by intro h; have := congrArg List.length h; rw [hP2_len, List.length_nil] at this; omega
    have hP1_ne : P1 ≠ [] := by intro h; have := congrArg List.length h; rw [hP1_len, List.length_nil] at this; omega
    have hP0_mem : ∀ v ∈ P0, v = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L2), 2 * r ≤ u ∧ u ≤ c0 ∧ v = f2 ⟨u, hu⟩ := by
      intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl rfl
      · right; simp only [fwdArc, List.mem_map, List.mem_range] at hv'
        obtain ⟨t, ht, rfl⟩ := hv'
        refine ⟨2 * r + t, by have := hchi ⟨0, by omega⟩; dsimp only [c0] at ht ⊢; omega, by omega, by omega, ?_⟩
        congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by have := hchi ⟨0, by omega⟩; dsimp only [c0] at ht ⊢; omega))
    have hsegL_mem : ∀ v ∈ segL, ∃ (u : ℕ) (hu : u < L1), wp ≤ u ∧ u ≤ wl ∧ v = f1 ⟨u, hu⟩ := by
      intro v hv; simp only [segL, fwdArc, List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv; refine ⟨wp + t, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hP2_mem : ∀ v ∈ P2, ∃ (u : ℕ) (hu : u < L2), (cl ≤ u ∨ u ≤ cx) ∧ v = f2 ⟨u, hu⟩ := by
      intro v hv; simp only [P2, fwdArc, List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      by_cases hlt : cl + t < L2
      · exact ⟨cl + t, hlt, Or.inl (by omega), congrArg f2 (Fin.ext (Nat.mod_eq_of_lt hlt))⟩
      · refine ⟨cl + t - L2, by omega, Or.inr (by omega), ?_⟩
        congr 1; apply Fin.ext; change (cl + t) % L2 = cl + t - L2
        conv_lhs => rw [show cl + t = L2 + (cl + t - L2) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hP1_mem : ∀ v ∈ P1, ∃ (u : ℕ) (hu : u < L1), 1 ≤ u ∧ u ≤ x ∧ v = f1 ⟨u, hu⟩ := by
      intro v hv; simp only [P1, List.mem_reverse, fwdArc, List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv; refine ⟨1 + t, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hP0_nd : P0.Nodup := by
      rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by have := hchi ⟨0, by omega⟩; dsimp only [c0]; omega)⟩
      intro h; simp only [fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hdisj _ _ heq.symm
    have hP0dl_nd : (P0 ++ dl0).Nodup := by
      rw [List.nodup_append]; refine ⟨hP0_nd, hdl0_nd, ?_⟩
      intro a ha b' hb' heq; subst heq
      rcases hP0_mem a ha with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
      · rcases hdl0_mem _ hb' with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); dsimp only [a', w0] at hu2_ge hw0_gt; omega
        · exact hdisj _ _ h
      · rcases hdl0_mem _ hb' with ⟨_, _, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
        · exact hdisj _ _ h.symm
        · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [c', c0] at hu1_le hu2_gt; omega
    have hsegP2_nd : (segL ++ P2).Nodup := by
      rw [List.nodup_append]
      refine ⟨fwdArc_nodup f1 hf1 _ _ (by omega), fwdArc_nodup f2 hf2 _ _ (by dsimp only [cl, c, L2] at hcl_lt ⊢; have := hlo ⟨2 * q - 1, by omega⟩; split_ifs <;> omega), ?_⟩
      intro a ha b' hb' heq; subst heq
      obtain ⟨_, _, _, _, rfl⟩ := hsegL_mem a ha; obtain ⟨_, _, _, h⟩ := hP2_mem _ hb'; exact hdisj _ _ h
    have hnd : vs.Nodup := by
      rw [List.nodup_append]; refine ⟨?_, List.nodup_reverse.mpr (fwdArc_nodup f1 hf1 _ _ (by omega)), ?_⟩
      · rw [List.nodup_append]; refine ⟨hP0dl_nd, hsegP2_nd, ?_⟩
        intro a ha b' hb' heq; subst heq
        rcases List.mem_append.mp ha with ha0 | hadl
        · rcases hP0_mem a ha0 with rfl | ⟨u1, hu1, hu1_ge, hu1_le, rfl⟩
          · rcases List.mem_append.mp hb' with hb1 | hb2
            · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hsegL_mem _ hb1
              have hfv : 0 = u2 := congrArg Fin.val (hf1 h); omega
            · obtain ⟨_, _, _, h⟩ := hP2_mem _ hb2; exact hdisj _ _ h
          · rcases List.mem_append.mp hb' with hb1 | hb2
            · obtain ⟨_, _, _, _, h⟩ := hsegL_mem _ hb1; exact hdisj _ _ h.symm
            · obtain ⟨u2, hu2, hu2_c, h⟩ := hP2_mem _ hb2
              have hfv : u1 = u2 := congrArg Fin.val (hf2 h)
              rcases hu2_c with hge | hle <;> omega
        · rcases hdl0_mem a hadl with ⟨u1, hu1, _, hu1_lt, rfl⟩ | ⟨u1, hu1, hu1_gt, hu1_le, rfl⟩
          · rcases List.mem_append.mp hb' with hb1 | hb2
            · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hsegL_mem _ hb1
              have hfv : u1 = u2 := congrArg Fin.val (hf1 h); dsimp only [a', wp] at hu1_lt hu2_ge; omega
            · obtain ⟨_, _, _, h⟩ := hP2_mem _ hb2; exact hdisj _ _ h
          · rcases List.mem_append.mp hb' with hb1 | hb2
            · obtain ⟨_, _, _, _, h⟩ := hsegL_mem _ hb1; exact hdisj _ _ h.symm
            · obtain ⟨u2, hu2, hu2_c, h⟩ := hP2_mem _ hb2
              have hfv : u1 = u2 := congrArg Fin.val (hf2 h)
              have hc_lt_cl : c' ⟨2 * q1, by omega⟩ < cl := hmc (Fin.mk_lt_mk.mpr (by omega))
              dsimp only [c', c0, c] at hu1_gt hu1_le hc_lt_cl hw0_gt
              rcases hu2_c with hge | hle <;> split_ifs at hu1_gt <;> omega
      · intro a ha b' hb' heq; subst heq
        obtain ⟨u2, hu2, hu2_lo, hu2_hi, rfl⟩ := hP1_mem _ hb'
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_append.mp ha1 with ha0 | hadl
          · rcases hP0_mem _ ha0 with h | ⟨_, _, _, _, h⟩
            · have hfv : u2 = 0 := congrArg Fin.val (hf1 h); omega
            · exact hdisj _ _ h
          · rcases hdl0_mem _ hadl with ⟨u1, hu1, hu1_ge, _, h⟩ | ⟨_, _, _, _, h⟩
            · have hfv : u2 = u1 := congrArg Fin.val (hf1 h); dsimp only [a', w0] at hu1_ge hw0_gt; omega
            · exact hdisj _ _ h
        · rcases List.mem_append.mp ha2 with haS | haP2
          · obtain ⟨u1, hu1, hu1_ge, _, h⟩ := hsegL_mem _ haS
            have hfv : u2 = u1 := congrArg Fin.val (hf1 h); omega
          · obtain ⟨_, _, _, h⟩ := hP2_mem _ haP2; exact hdisj _ _ h
    have hP0_ch : P0.IsChain G.Adj := by
      have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (c0 - 2 * r + 1) := rfl
      rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
      intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
      rw [show (⟨(2 * r) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2) = ⟨2 * r, by omega⟩ from
        Fin.ext (Nat.mod_eq_of_lt (by omega))]
      exact hpiv
    have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨c0, hchi ⟨0, by omega⟩⟩ := by
      simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
      congr 1; apply Fin.ext; change (2 * r + (c0 - 2 * r + 1 - 1)) % L2 = c0
      have := hchi ⟨0, by omega⟩
      rw [show 2 * r + (c0 - 2 * r + 1 - 1) = c0 by dsimp only [c0, c, w0] at hw0_gt ⊢; split_ifs <;> omega,
          Nat.mod_eq_of_lt this]
    have hsegL_head : segL.head hsegL_ne = f1 ⟨wp, hhi ⟨2 * q1, by omega⟩⟩ := by
      rw [fwdArc_head _ _ _ hsegL_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (hhi ⟨2 * q1, by omega⟩))
    have hsegL_last : segL.getLast hsegL_ne = f1 ⟨wl, hwl_lt⟩ := by
      rw [fwdArc_last _ _ _ hsegL_ne]; congr 1; apply Fin.ext
      change (wp + (wl - wp + 1 - 1)) % L1 = wl
      rw [show wp + (wl - wp + 1 - 1) = wl by omega, Nat.mod_eq_of_lt hwl_lt]
    have hP2_head : P2.head hP2_ne = f2 ⟨cl, hcl_lt⟩ := by
      rw [fwdArc_head _ _ _ hP2_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hcl_lt)
    have hP2_last : P2.getLast hP2_ne = f2 ⟨cx, by omega⟩ := by
      rw [fwdArc_last _ _ _ hP2_ne]; congr 1; apply Fin.ext
      change (cl + (L2 - cl + cx + 1 - 1)) % L2 = cx
      rw [show cl + (L2 - cl + cx + 1 - 1) = L2 + cx by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hsegP2_ch : (segL ++ P2).IsChain G.Adj := by
      apply isChain_append segL P2 (fwdArc_chain (by omega) f1 hcyc1 _ _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
      intro _ _; rw [hsegL_last, hP2_head]; exact hadj ⟨2 * q - 1, by omega⟩
    have hP0dl_ch : (P0 ++ dl0).IsChain G.Adj := by
      apply isChain_append P0 dl0 hP0_ch hdl0_ch
      intro _ hne; rw [hP0_last, (hdl0_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
    have hbody_ch : ((P0 ++ dl0) ++ (segL ++ P2)).IsChain G.Adj := by
      apply isChain_append (P0 ++ dl0) (segL ++ P2) hP0dl_ch hsegP2_ch
      intro _ _; rw [List.head_append_of_ne_nil hsegL_ne, hsegL_head]
      by_cases hdl0_e : dl0 = []
      · have hq1_0 : q1 = 0 := by have := congrArg List.length hdl0_e; simp [hdl0_sum] at this; omega
        have hwp_eq : wp = w0 := by dsimp only [w0, wp]; congr 1; exact Fin.ext (by simp [hq1_0])
        simp only [hdl0_e, List.append_nil, hP0_last]
        rw [show f1 ⟨wp, hhi ⟨2 * q1, by omega⟩⟩ = f1 ⟨w0, hhi ⟨0, by omega⟩⟩ from congrArg f1 (Fin.ext hwp_eq)]
        exact (hadj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0_e, (hdl0_end hdl0_e).2]
        exact (hadj ⟨2 * q1, by omega⟩).symm
    have hch : vs.IsChain G.Adj := by
      apply isChain_append ((P0 ++ dl0) ++ (segL ++ P2)) P1 hbody_ch
        (isChain_reverse_symm (fwdArc_chain (by omega) f1 hcyc1 _ _))
      intro _ _
      have hne_sp : segL ++ P2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP2_ne
      rw [List.getLast_append_of_ne_nil _ hne_sp, List.getLast_append_of_ne_nil _ hP2_ne, hP2_last]
      have hne' : fwdArc f1 1 x ≠ [] := by intro h; simp [P1, h] at hP1_ne
      have hP1_head : P1.head hP1_ne = f1 ⟨x, by omega⟩ := by
        simp only [P1, List.head_reverse, fwdArc_last _ _ _ hne']
        congr 1; apply Fin.ext; change (1 + (x - 1)) % L1 = x
        rw [show 1 + (x - 1) = x by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hP1_head]; exact hx_adj.symm
    have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
      have hne_vs : vs ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP1_ne
      have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
      have hne_p0dl : P0 ++ dl0 ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
      have hne_body : (P0 ++ dl0) ++ (segL ++ P2) ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0dl _
      rw [← List.getLast_eq_getElem hne_vs, ← List.head_eq_getElem_zero hne_vs]
      rw [List.head_append_of_ne_nil hne_body, List.head_append_of_ne_nil hne_p0dl,
          List.head_append_of_ne_nil hne_p0, List.getLast_append_of_ne_nil _ hP1_ne]
      have hne' : fwdArc f1 1 x ≠ [] := by intro h; simp [P1, h] at hP1_ne
      simp only [P0, List.head_cons, P1, List.getLast_reverse, fwdArc_head _ _ _ hne']
      have h1 : (⟨1 % L1, Nat.mod_lt _ (by omega)⟩ : Fin L1) = ⟨0, by omega⟩ + 1 := by
        apply Fin.ext; rw [fin_val_add_one (by omega), if_pos (by dsimp only; omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]; exact (hcyc1 _).symm
    have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
    rw [hvs_len] at hc; exact hno hc

/-- Unified RIGHT detour cycle for `L2 = L1 + 2*s` (`s >= 1`). -/
private lemma gap2s_detour_right {V : Type*} {G : SimpleGraph V}
    {L1 s : ℕ} [NeZero L1] [NeZero (L1 + 2 * s)] (hL1 : 13 ≤ L1) (hs : 1 ≤ s)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2 * s) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2 * s), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {r y cy q m : ℕ} (hr_hi : 2 * r < L1)
    (hy_pos : 0 < y) (hy_lt : y < 2 * r) (hcy_lt : cy < 2 * r)
    (hm_le : m ≤ 2 * q) (hm_ev : m % 2 = 0)
    (hbal : y + cy = 2 * r + 4 + 2 * q)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (hy_adj : G.Adj (f1 ⟨y, by omega⟩) (f2 ⟨cy, by omega⟩))
    (w : Fin (2 * q) → ℕ) (hmw : StrictMono w)
    (hlo : ∀ i, 2 * r < w i) (hhi : ∀ i, w i < L1)
    (hadj : ∀ i, G.Adj (f1 ⟨w i, hhi i⟩) (f2 ⟨if i.val < m then w i else w i + 2 * s, by
      have := hhi i; split_ifs <;> omega⟩)) : False := by
  let L2 := L1 + 2 * s
  by_cases hq0 : q = 0
  · subst hq0
    have ha : (⟨0, by omega⟩ : Fin L1) ≠ ⟨y, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hb : (⟨2 * r, by omega⟩ : Fin L2) ≠ ⟨cy, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have h1 : ((⟨0, by omega⟩ : Fin L1) - ⟨y, by omega⟩).val = L1 - y := by
      rw [Fin.val_sub]; dsimp only
      rw [show L1 - y + 0 = L1 - y by omega, Nat.mod_eq_of_lt (by omega)]
    have h2 : ((⟨2 * r, by omega⟩ : Fin L2) - ⟨cy, by omega⟩).val = 2 * r - cy := by
      rw [Fin.val_sub]; dsimp only [L2]
      rw [Nat.mod_eq_sub_mod (by omega), show L1 + 2 * s - cy + 2 * r - (L1 + 2 * s) = 2 * r - cy by omega,
          Nat.mod_eq_of_lt (by omega)]
    have hc := two_cross_edge_cycle (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 ha hb hpiv hy_adj
      (Or.inr h1.symm) (Or.inr h2.symm)
    rw [show (L1 - y) + (2 * r - cy) + 2 = L1 - 2 by omega] at hc
    exact hno hc
  · have hq1_pos : 1 ≤ q := by omega
    let q1 := q - 1
    let c : Fin (2 * q) → ℕ := fun i => if i.val < m then w i else w i + 2 * s
    have hmc : StrictMono c := by
      intro i j hij; dsimp only [c]; have := hmw hij; split_ifs <;> omega
    have hchi : ∀ i, c i < L2 := by intro i; dsimp only [c, L2]; have := hhi i; split_ifs <;> omega
    let c' : Fin (2 * q1 + 1) → ℕ := fun i => c ⟨i.val, by omega⟩
    let a' : Fin (2 * q1 + 1) → ℕ := fun i => w ⟨i.val, by omega⟩
    have hmc' : StrictMono c' := fun i j hij => hmc (Fin.mk_lt_mk.mpr hij)
    have hma' : StrictMono a' := fun i j hij => hmw (Fin.mk_lt_mk.mpr hij)
    obtain ⟨dl0, hdl0_len, hdl0_nd, hdl0_ch, hdl0_end, hdl0_mem⟩ :=
      exists_zigzag_even (by omega) (by omega) hf2 hf1 (fun j i => (hdisj i j).symm) hcyc2 hcyc1 q1 c' a' hmc' hma'
        (fun i => hchi ⟨i.val, by omega⟩) (fun i => hhi ⟨i.val, by omega⟩) (fun i => (hadj ⟨i.val, by omega⟩).symm)
    let m' := min m (2 * q1)
    have hdl0_sum : dl0.length = w ⟨2 * q1, by omega⟩ - w ⟨0, by omega⟩ + 2 * q1 := by
      rw [hdl0_len]
      have h1 := sum_zigzag_gap2s_rev s q1 m' a' hma' (by omega) (by omega)
      have hcongr :
          (∑ j : Fin q1, ((c' ⟨2 * j.val + 1, by omega⟩ - c' ⟨2 * j.val, by omega⟩) +
                          (a' ⟨2 * j.val + 2, by omega⟩ - a' ⟨2 * j.val + 1, by omega⟩))) + 2 * q1 =
          (∑ j : Fin q1, (((if (⟨2 * j.val + 1, by omega⟩ : Fin (2 * q1 + 1)).val < m'
                           then a' ⟨2 * j.val + 1, by omega⟩ else a' ⟨2 * j.val + 1, by omega⟩ + 2 * s) -
                          (if (⟨2 * j.val, by omega⟩ : Fin (2 * q1 + 1)).val < m'
                           then a' ⟨2 * j.val, by omega⟩ else a' ⟨2 * j.val, by omega⟩ + 2 * s)) +
                         (a' ⟨2 * j.val + 2, by omega⟩ - a' ⟨2 * j.val + 1, by omega⟩))) + 2 * q1 := by
        congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj := j.isLt
        have ha1 : (2 * j.val + 1 < m) ↔ (2 * j.val + 1 < m') := by dsimp only [m']; omega
        have ha0 : (2 * j.val < m) ↔ (2 * j.val < m') := by dsimp only [m']; omega
        simp only [c', c, a', ha1, ha0]
      exact hcongr.trans h1
    let w0 := w ⟨0, by omega⟩
    let c0 := c ⟨0, by omega⟩
    let wp := w ⟨2 * q1, by omega⟩
    let cp := c ⟨2 * q1, by omega⟩
    let wl := w ⟨2 * q - 1, by omega⟩
    let cl := c ⟨2 * q - 1, by omega⟩
    have hw0_gt : 2 * r < w0 := hlo ⟨0, by omega⟩
    have hw0_le_wp : w0 ≤ wp := by
      by_cases h0 : q1 = 0
      · exact le_of_eq (congrArg w (Fin.ext (by simp [h0])))
      · exact le_of_lt (hmw (Fin.mk_lt_mk.mpr (by omega)))
    have hwp_lt_wl : wp < wl := hmw (Fin.mk_lt_mk.mpr (by omega))
    have hcp_lt_cl : cp < cl := hmc (Fin.mk_lt_mk.mpr (by omega))
    have hwl_lt : wl < L1 := hhi ⟨2 * q - 1, by omega⟩
    have hcl_lt : cl < L2 := hchi ⟨2 * q - 1, by omega⟩
    have hcl_cp : cl - cp = wl - wp := by
      dsimp only [cl, cp, wl, wp, c]; split_ifs <;> omega
    let P2rev : List V := (fwdArc f2 cy (2 * r - cy + 1)).reverse
    let P1mid : List V := fwdArc f1 y (w0 - y + 1)
    let P0 : List V := f1 ⟨0, by omega⟩ :: (P2rev ++ P1mid)
    let segR : List V := fwdArc f2 cp (cl - cp + 1)
    let Pend : List V := fwdArc f1 wl (L1 - wl)
    let vs := ((P0 ++ dl0) ++ (segR ++ Pend))
    have hP2rev_len : P2rev.length = 2 * r - cy + 1 := by simp [P2rev, fwdArc_len]
    have hP1mid_len : P1mid.length = w0 - y + 1 := fwdArc_len _ _ _
    have hP0_len : P0.length = (2 * r - cy + 1) + (w0 - y + 1) + 1 := by
      simp [P0, List.length_append, hP2rev_len, hP1mid_len]
    have hsegR_len : segR.length = cl - cp + 1 := fwdArc_len _ _ _
    have hPend_len : Pend.length = L1 - wl := fwdArc_len _ _ _
    have hvs_len : vs.length = L1 - 2 := by
      simp only [vs, List.length_append, hP0_len, hdl0_sum, hsegR_len, hPend_len]
      dsimp only [w0, wp, wl] at hw0_gt hw0_le_wp hwp_lt_wl hwl_lt hcl_cp ⊢; omega
    have hP2rev_ne : P2rev ≠ [] := by intro h; have := congrArg List.length h; rw [hP2rev_len, List.length_nil] at this; omega
    have hP1mid_ne : P1mid ≠ [] := by intro h; have := congrArg List.length h; rw [hP1mid_len, List.length_nil] at this; omega
    have hsegR_ne : segR ≠ [] := by intro h; have := congrArg List.length h; rw [hsegR_len, List.length_nil] at this; omega
    have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; rw [hPend_len, List.length_nil] at this; omega
    have hP2rev_mem : ∀ v ∈ P2rev, ∃ (u : ℕ) (hu : u < L2), cy ≤ u ∧ u ≤ 2 * r ∧ v = f2 ⟨u, hu⟩ := by
      intro v hv; simp only [P2rev, List.mem_reverse, fwdArc, List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv; refine ⟨cy + t, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hP1mid_mem : ∀ v ∈ P1mid, ∃ (u : ℕ) (hu : u < L1), y ≤ u ∧ u ≤ w0 ∧ v = f1 ⟨u, hu⟩ := by
      intro v hv; simp only [P1mid, fwdArc, List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv; refine ⟨y + t, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hP0_mem : ∀ v ∈ P0, v = f1 ⟨0, by omega⟩ ∨
        (∃ (u : ℕ) (hu : u < L2), cy ≤ u ∧ u ≤ 2 * r ∧ v = f2 ⟨u, hu⟩) ∨
        (∃ (u : ℕ) (hu : u < L1), y ≤ u ∧ u ≤ w0 ∧ v = f1 ⟨u, hu⟩) := by
      intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
      · exact Or.inl rfl
      · rcases List.mem_append.mp hv' with h1 | h2
        · exact Or.inr (Or.inl (hP2rev_mem v h1))
        · exact Or.inr (Or.inr (hP1mid_mem v h2))
    have hsegR_mem : ∀ v ∈ segR, ∃ (u : ℕ) (hu : u < L2), cp ≤ u ∧ u ≤ cl ∧ v = f2 ⟨u, hu⟩ := by
      intro v hv; simp only [segR, fwdArc, List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv; refine ⟨cp + t, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hPend_mem : ∀ v ∈ Pend, ∃ (u : ℕ) (hu : u < L1), wl ≤ u ∧ u < L1 ∧ v = f1 ⟨u, hu⟩ := by
      intro v hv; simp only [Pend, fwdArc, List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv; refine ⟨wl + t, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hP0_nd : P0.Nodup := by
      rw [List.nodup_cons]; refine ⟨?_, ?_⟩
      · intro h; rcases List.mem_append.mp h with h1 | h2
        · obtain ⟨_, _, _, _, heq⟩ := hP2rev_mem _ h1; exact hdisj _ _ heq
        · obtain ⟨u, _, hu_ge, _, heq⟩ := hP1mid_mem _ h2
          have hfv : 0 = u := congrArg Fin.val (hf1 heq); omega
      · rw [List.nodup_append]
        refine ⟨List.nodup_reverse.mpr (fwdArc_nodup f2 hf2 _ _ (by omega)),
                fwdArc_nodup f1 hf1 _ _ (by omega), ?_⟩
        intro a ha b' hb' heq; subst heq
        obtain ⟨_, _, _, _, rfl⟩ := hP2rev_mem a ha; obtain ⟨_, _, _, _, h⟩ := hP1mid_mem _ hb'
        exact hdisj _ _ h.symm
    have hP0dl_nd : (P0 ++ dl0).Nodup := by
      rw [List.nodup_append]; refine ⟨hP0_nd, hdl0_nd, ?_⟩
      intro a ha b' hb' heq; subst heq
      rcases hP0_mem a ha with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩ | ⟨u1, hu1, _, hu1_le, rfl⟩
      · rcases hdl0_mem _ hb' with ⟨_, _, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
        · exact hdisj _ _ h
        · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); dsimp only [a', w0] at hu2_gt hw0_gt; omega
      · rcases hdl0_mem _ hb' with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : u1 = u2 := congrArg Fin.val (hf2 h)
          dsimp only [c', c, w0] at hu2_ge hw0_gt; split_ifs at hu2_ge <;> omega
        · exact hdisj _ _ h.symm
      · rcases hdl0_mem _ hb' with ⟨_, _, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
        · exact hdisj _ _ h
        · have hfv : u1 = u2 := congrArg Fin.val (hf1 h); dsimp only [a', w0] at hu1_le hu2_gt; omega
    have hsegPend_nd : (segR ++ Pend).Nodup := by
      rw [List.nodup_append]; refine ⟨fwdArc_nodup f2 hf2 _ _ (by omega), fwdArc_nodup f1 hf1 _ _ (by omega), ?_⟩
      intro a ha b' hb' heq; subst heq
      obtain ⟨_, _, _, _, rfl⟩ := hsegR_mem a ha; obtain ⟨_, _, _, _, h⟩ := hPend_mem _ hb'; exact hdisj _ _ h.symm
    have hnd : vs.Nodup := by
      rw [List.nodup_append]; refine ⟨hP0dl_nd, hsegPend_nd, ?_⟩
      intro a ha b' hb' heq; subst heq
      rcases List.mem_append.mp ha with ha0 | hadl
      · rcases hP0_mem a ha0 with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩ | ⟨u1, hu1, _, hu1_le, rfl⟩
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨_, _, _, _, h⟩ := hsegR_mem _ hb1; exact hdisj _ _ h
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hPend_mem _ hb2
            have hfv : 0 = u2 := congrArg Fin.val (hf1 h); omega
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hsegR_mem _ hb1
            have hfv : u1 = u2 := congrArg Fin.val (hf2 h)
            dsimp only [cp, c, wp] at hu2_ge hw0_gt hw0_le_wp; split_ifs at hu2_ge <;> omega
          · obtain ⟨_, _, _, _, h⟩ := hPend_mem _ hb2; exact hdisj _ _ h.symm
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨_, _, _, _, h⟩ := hsegR_mem _ hb1; exact hdisj _ _ h
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hPend_mem _ hb2
            have hfv : u1 = u2 := congrArg Fin.val (hf1 h); omega
      · rcases hdl0_mem a hadl with ⟨u1, hu1, _, hu1_lt, rfl⟩ | ⟨u1, hu1, _, hu1_le, rfl⟩
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hsegR_mem _ hb1
            have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [c', cp] at hu1_lt hu2_ge; omega
          · obtain ⟨_, _, _, _, h⟩ := hPend_mem _ hb2; exact hdisj _ _ h.symm
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨_, _, _, _, h⟩ := hsegR_mem _ hb1; exact hdisj _ _ h
          · obtain ⟨u2, hu2, hu2_ge, _, h⟩ := hPend_mem _ hb2
            have hfv : u1 = u2 := congrArg Fin.val (hf1 h); dsimp only [a', wp] at hu1_le hwp_lt_wl; omega
    have hP2rev_head : P2rev.head hP2rev_ne = f2 ⟨2 * r, by omega⟩ := by
      have hne' : fwdArc f2 cy (2 * r - cy + 1) ≠ [] := by intro h; simp [P2rev, h] at hP2rev_ne
      simp only [P2rev, List.head_reverse, fwdArc_last _ _ _ hne']
      congr 1; apply Fin.ext; change (cy + (2 * r - cy + 1 - 1)) % L2 = 2 * r
      rw [show cy + (2 * r - cy + 1 - 1) = 2 * r by omega, Nat.mod_eq_of_lt (by omega)]
    have hP2rev_last : P2rev.getLast hP2rev_ne = f2 ⟨cy, by omega⟩ := by
      have hne' : fwdArc f2 cy (2 * r - cy + 1) ≠ [] := by intro h; simp [P2rev, h] at hP2rev_ne
      simp only [P2rev, List.getLast_reverse, fwdArc_head _ _ _ hne']
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hP1mid_head : P1mid.head hP1mid_ne = f1 ⟨y, by omega⟩ := by
      rw [fwdArc_head _ _ _ hP1mid_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hP1mid_last : P1mid.getLast hP1mid_ne = f1 ⟨w0, hhi ⟨0, by omega⟩⟩ := by
      rw [fwdArc_last _ _ _ hP1mid_ne]; congr 1; apply Fin.ext
      change (y + (w0 - y + 1 - 1)) % L1 = w0
      rw [show y + (w0 - y + 1 - 1) = w0 by omega, Nat.mod_eq_of_lt (hhi ⟨0, by omega⟩)]
    have hP0_ch : P0.IsChain G.Adj := by
      have h1 : (P2rev ++ P1mid).IsChain G.Adj := by
        apply isChain_append P2rev P1mid (isChain_reverse_symm (fwdArc_chain (by omega) f2 hcyc2 _ _))
          (fwdArc_chain (by omega) f1 hcyc1 _ _)
        intro _ _; rw [hP2rev_last, hP1mid_head]; exact hy_adj.symm
      have : P0 = [f1 ⟨0, by omega⟩] ++ (P2rev ++ P1mid) := rfl
      rw [this]; apply isChain_append _ _ (List.isChain_singleton _) h1
      intro _ _; simp only [List.getLast_singleton, List.head_append_of_ne_nil hP2rev_ne, hP2rev_head]
      exact hpiv
    have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f1 ⟨w0, hhi ⟨0, by omega⟩⟩ := by
      have hne12 : P2rev ++ P1mid ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP1mid_ne
      simp only [P0, List.getLast_cons hne12, List.getLast_append_of_ne_nil _ hP1mid_ne, hP1mid_last]
    have hsegR_head : segR.head hsegR_ne = f2 ⟨cp, hchi ⟨2 * q1, by omega⟩⟩ := by
      rw [fwdArc_head _ _ _ hsegR_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (hchi ⟨2 * q1, by omega⟩))
    have hsegR_last : segR.getLast hsegR_ne = f2 ⟨cl, hcl_lt⟩ := by
      rw [fwdArc_last _ _ _ hsegR_ne]; congr 1; apply Fin.ext
      change (cp + (cl - cp + 1 - 1)) % L2 = cl
      rw [show cp + (cl - cp + 1 - 1) = cl by omega, Nat.mod_eq_of_lt hcl_lt]
    have hPend_head : Pend.head hPend_ne = f1 ⟨wl, hwl_lt⟩ := by
      rw [fwdArc_head _ _ _ hPend_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hwl_lt)
    have hPend_last : Pend.getLast hPend_ne = f1 ⟨L1 - 1, by omega⟩ := by
      rw [fwdArc_last _ _ _ hPend_ne]; congr 1; apply Fin.ext
      change (wl + (L1 - wl - 1)) % L1 = L1 - 1
      rw [show wl + (L1 - wl - 1) = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hsegPend_ch : (segR ++ Pend).IsChain G.Adj := by
      apply isChain_append segR Pend (fwdArc_chain (by omega) f2 hcyc2 _ _) (fwdArc_chain (by omega) f1 hcyc1 _ _)
      intro _ _; rw [hsegR_last, hPend_head]; exact (hadj ⟨2 * q - 1, by omega⟩).symm
    have hP0dl_ch : (P0 ++ dl0).IsChain G.Adj := by
      apply isChain_append P0 dl0 hP0_ch hdl0_ch
      intro _ hne; rw [hP0_last, (hdl0_end hne).1]; exact hadj ⟨0, by omega⟩
    have hch : vs.IsChain G.Adj := by
      apply isChain_append (P0 ++ dl0) (segR ++ Pend) hP0dl_ch hsegPend_ch
      intro _ _; rw [List.head_append_of_ne_nil hsegR_ne, hsegR_head]
      by_cases hdl0_e : dl0 = []
      · have hq1_0 : q1 = 0 := by have := congrArg List.length hdl0_e; rw [hdl0_sum, List.length_nil] at this; omega
        have hcp_eq : cp = c0 := by dsimp only [c0, cp]; congr 1; exact Fin.ext (by simp [hq1_0])
        simp only [hdl0_e, List.append_nil, hP0_last]
        rw [show f2 ⟨cp, hchi ⟨2 * q1, by omega⟩⟩ = f2 ⟨c0, hchi ⟨0, by omega⟩⟩ from congrArg f2 (Fin.ext hcp_eq)]
        exact hadj ⟨0, by omega⟩
      · rw [List.getLast_append_of_ne_nil _ hdl0_e, (hdl0_end hdl0_e).2]
        exact hadj ⟨2 * q1, by omega⟩
    have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
      have hne_sp : segR ++ Pend ≠ [] := List.append_ne_nil_of_right_ne_nil _ hPend_ne
      have hne_vs : vs ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne_sp
      have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
      have hne_p0dl : P0 ++ dl0 ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
      rw [← List.getLast_eq_getElem hne_vs, ← List.head_eq_getElem_zero hne_vs]
      rw [List.getLast_append_of_ne_nil _ hne_sp, List.getLast_append_of_ne_nil _ hPend_ne, hPend_last,
          List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0]
      simp only [P0, List.head_cons]
      have h1 : (⟨0, by omega⟩ : Fin L1) = ⟨L1 - 1, by omega⟩ + 1 := by
        apply Fin.ext; symm; rw [fin_val_add_one (by omega)]; simp only; split_ifs <;> omega
      rw [h1]; exact hcyc1 _
    have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
    rw [hvs_len] at hc; exact hno hc

/-- Helper: pick `2*q` elements from `PostA < PostB` with an EVEN count from `PostA`. -/
private lemma pick_even_split {PostA PostB : Finset ℕ}
    (hlt : ∀ a ∈ PostA, ∀ b ∈ PostB, a < b)
    {q : ℕ} (hq : q ≤ PostA.card / 2 + PostB.card / 2) :
    ∃ (qA qB : ℕ) (w : Fin (2 * q) → ℕ),
      qA + qB = q ∧ StrictMono w ∧
      (∀ i : Fin (2 * q), if i.val < 2 * qA then w i ∈ PostA else w i ∈ PostB) := by
  let qA := min q (PostA.card / 2)
  let qB := q - qA
  have hqA_le : 2 * qA ≤ PostA.card := by dsimp only [qA]; omega
  have hqB_le : 2 * qB ≤ PostB.card := by dsimp only [qA, qB]; omega
  let eA := PostA.orderEmbOfFin rfl
  let eB := PostB.orderEmbOfFin rfl
  let w : Fin (2 * q) → ℕ := fun i =>
    if hi : i.val < 2 * qA then eA ⟨i.val, by omega⟩
    else eB ⟨i.val - 2 * qA, by omega⟩
  refine ⟨qA, qB, w, by dsimp only [qA, qB]; omega, ?_, ?_⟩
  · intro i j hij
    dsimp only [w]
    split_ifs with h1 h2 h2
    · exact eA.strictMono (Fin.mk_lt_mk.mpr hij)
    · exact hlt _ (Finset.orderEmbOfFin_mem PostA rfl _) _ (Finset.orderEmbOfFin_mem PostB rfl _)
    · omega
    · exact eB.strictMono (Fin.mk_lt_mk.mpr (by omega))
  · intro i; dsimp only [w]; split_ifs with hi
    · exact Finset.orderEmbOfFin_mem PostA rfl _
    · exact Finset.orderEmbOfFin_mem PostB rfl _

/-- Left-interval count for `pA = 0` in `gap2s_ico_arith`. -/
private lemma gap2s_ico_left0 (s r cut h : ℕ) (hs : 1 ≤ s) (hr : s + 2 ≤ r) :
    (min cut (r - s - 1) - max 1 (r - s - 2 - h)) +
    (if 2 * s + 2 ≤ r then (r - 2 * s - 1) - max (max 1 cut) (r - 2 * s - 2 - h) else 0) ≥
    if r - s - 1 < cut then min (r - s - 2) (h + 1)
    else if 2 * s + 2 ≤ r then min (r - 2 * s - 2) (h + 1 - s)
    else 0 := by
  by_cases hc : r - s - 1 < cut
  · rw [if_pos hc]
    have h1 : min cut (r - s - 1) = r - s - 1 := min_eq_right (by omega)
    rw [h1]; omega
  · rw [if_neg hc]
    by_cases h2s : 2 * s + 2 ≤ r
    · rw [if_pos h2s, if_pos h2s]
      have h1 : min cut (r - s - 1) = cut := min_eq_left (by omega)
      rw [h1]
      by_cases hc1 : cut ≤ 1
      · have hm : max 1 cut = 1 := max_eq_left hc1
        rw [hm]; omega
      · have hm : max 1 cut = cut := max_eq_right (by omega)
        rw [hm]
        by_cases hA : 1 ≤ r - s - 2 - h
        · rw [max_eq_right hA]
          by_cases hB : cut ≤ r - 2 * s - 2 - h
          · rw [max_eq_right hB]; omega
          · rw [max_eq_left (by omega)]; omega
        · rw [max_eq_left (by omega)]
          by_cases hB : cut ≤ r - 2 * s - 2 - h
          · rw [max_eq_right hB]; omega
          · rw [max_eq_left (by omega)]; omega
    · rw [if_neg h2s, if_neg h2s]; omega

/-- Right-interval count for `pA = 0` in `gap2s_ico_arith`. -/
private lemma gap2s_ico_right0 (s r cut h : ℕ) (hs : 1 ≤ s) (hr : s + 2 ≤ r) :
    (min cut (min (2 * r) (r + 3 + h)) - (r + 2)) +
    (min (2 * r - 2 * s) (r + 3 - s + h) - max cut (r + 2 - s)) ≥
    if cut ≤ r + 2 - s then min (r - 2 - s) (h + 1)
    else min (r - 2 - s) (h + 1) - s := by
  by_cases hc1 : cut ≤ r + 2 - s
  · rw [if_pos hc1, max_eq_right hc1]; omega
  · rw [if_neg hc1, max_eq_left (by omega : r + 2 - s ≤ cut)]
    by_cases hc2 : cut ≤ r + 2
    · omega
    · by_cases hcap : 2 * r ≤ r + 3 + h
      · rw [min_eq_left hcap, min_eq_left (by omega : 2 * r - 2 * s ≤ r + 3 - s + h)]
        by_cases hc3 : cut ≤ 2 * r
        · rw [min_eq_left hc3]; omega
        · rw [min_eq_right (by omega)]; omega
      · rw [min_eq_right (by omega : r + 3 + h ≤ 2 * r)]
        by_cases hcap2 : 2 * r - 2 * s ≤ r + 3 - s + h
        · rw [min_eq_left hcap2]
          by_cases hc3 : cut ≤ r + 3 + h
          · rw [min_eq_left hc3]; omega
          · rw [min_eq_right (by omega)]; omega
        · rw [min_eq_right (by omega : r + 3 - s + h ≤ 2 * r - 2 * s)]
          by_cases hc3 : cut ≤ r + 3 + h
          · rw [min_eq_left hc3]; omega
          · rw [min_eq_right (by omega)]; omega

/-- Pure `ℕ` arithmetic core of `gap2s_counting_bound` (zero `Finset`s in context!). -/
private lemma gap2s_ico_arith (s r cut pA pB : ℕ) (hs : 1 ≤ s) (hr : s + 2 ≤ r)
    (hpA_cut : 0 < pA → 2 * r + 2 ≤ cut)
    (hp_sum : pA + pB ≤ 2 * r - 4)
    (hp_B : pB ≤ 2 * r - 4 - 2 * s)
    (hp_mix : 2 ≤ pA → 1 ≤ pB → 3 ≤ 2 * r - 3 - 2 * s → pA + pB ≤ 2 * r - 4 - 2 * s + pA % 2) :
    let h := pA / 2 + pB / 2
    pA + pB ≤
      (min cut (r - s - 1) - max 1 (r - s - 2 - h)) +
      (if 2 * s + 2 ≤ r then (r - 2 * s - 1) - max (max 1 cut) (r - 2 * s - 2 - h) else 0) +
      (min cut (min (2 * r) (r + 3 + h)) - (r + 2)) +
      (min (2 * r - 2 * s) (r + 3 - s + h) - max cut (r + 2 - s)) + s := by
  dsimp only
  by_cases hpA0 : pA = 0
  · subst hpA0
    simp only [Nat.zero_div, zero_add]
    have hL := gap2s_ico_left0 s r cut (pB / 2) hs hr
    have hR := gap2s_ico_right0 s r cut (pB / 2) hs hr
    rw [add_assoc ((min cut (r - s - 1) - max 1 (r - s - 2 - pB / 2)) +
      (if 2 * s + 2 ≤ r then (r - 2 * s - 1) - max (max 1 cut) (r - 2 * s - 2 - pB / 2) else 0))]
    generalize ((min cut (r - s - 1) - max 1 (r - s - 2 - pB / 2)) +
      (if 2 * s + 2 ≤ r then (r - 2 * s - 1) - max (max 1 cut) (r - 2 * s - 2 - pB / 2) else 0)) = Lval at hL ⊢
    generalize ((min cut (min (2 * r) (r + 3 + pB / 2)) - (r + 2)) +
      (min (2 * r - 2 * s) (r + 3 - s + pB / 2) - max cut (r + 2 - s))) = Rval at hR ⊢
    split_ifs at hL hR <;> omega
  · have hcut_hi := hpA_cut (by omega)
    rw [min_eq_right (by omega : r - s - 1 ≤ cut), min_eq_right (by omega : min (2 * r) (r + 3 + (pA / 2 + pB / 2)) ≤ cut)]
    have h1 : (r - s - 1) - max 1 (r - s - 2 - (pA / 2 + pB / 2)) ≥ min (r - s - 2) (pA / 2 + pB / 2 + 1) := by omega
    have h3 : min (2 * r) (r + 3 + (pA / 2 + pB / 2)) - (r + 2) ≥ min (r - 2) (pA / 2 + pB / 2 + 1) := by omega
    generalize ((r - s - 1) - max 1 (r - s - 2 - (pA / 2 + pB / 2))) = t1 at h1 ⊢
    generalize (if 2 * s + 2 ≤ r then (r - 2 * s - 1) - max (max 1 cut) (r - 2 * s - 2 - (pA / 2 + pB / 2)) else 0) = t2
    generalize (min (2 * r) (r + 3 + (pA / 2 + pB / 2)) - (r + 2)) = t3 at h3 ⊢
    generalize (min (2 * r - 2 * s) (r + 3 - s + (pA / 2 + pB / 2)) - max cut (r + 2 - s)) = t4
    by_cases hpA2 : 2 ≤ pA ∧ 1 ≤ pB ∧ 3 ≤ 2 * r - 3 - 2 * s
    · have hp_m := hp_mix hpA2.1 hpA2.2.1 hpA2.2.2
      omega
    · omega

/-- Pure arithmetic lemma for the forbidden count inside `[0, 2*r]` for gap `2*s`:
`Mid.card + pA + pB <= 2 * r + s + 1`. -/
private lemma gap2s_counting_bound {s r cut pA pB : ℕ} (hs : 1 ≤ s) (hr : s + 2 ≤ r)
    (hpA_cut : 0 < pA → 2 * r + 2 ≤ cut)
    (hp_sum : pA + pB ≤ 2 * r - 4)
    (hp_B : pB ≤ 2 * r - 4 - 2 * s)
    (hp_mix : 2 ≤ pA → 1 ≤ pB → 3 ≤ 2 * r - 3 - 2 * s → pA + pB ≤ 2 * r - 4 - 2 * s + pA % 2)
    (Mid : Finset ℕ) (hMid_sub : ∀ x ∈ Mid, x ≤ 2 * r)
    (hforb : ∀ x ∈ Mid, 0 < x → x < 2 * r → (if x < cut then x else x + 2 * s) < 2 * r →
      let h := pA / 2 + pB / 2
      let tL := if x < cut then r - s - 2 else r - 2 * s - 2
      let tR := if x < cut then r + 2 else r + 2 - s
      ¬ (x ≤ tL ∧ tL - x ≤ h ∧ (x < cut → s + 2 ≤ r) ∧ (¬ x < cut → 2 * s + 2 ≤ r)) ∧
      ¬ (tR ≤ x ∧ x - tR ≤ h)) :
    Mid.card + pA + pB ≤ 2 * r + s + 1 := by
  let h := pA / 2 + pB / 2
  let All := Finset.range (2 * r + 1)
  let Forb := All.filter (fun x =>
    0 < x ∧ x < 2 * r ∧ (if x < cut then x else x + 2 * s) < 2 * r ∧
    ((x ≤ (if x < cut then r - s - 2 else r - 2 * s - 2) ∧
      (if x < cut then r - s - 2 else r - 2 * s - 2) - x ≤ h ∧
      (x < cut → s + 2 ≤ r) ∧ (¬ x < cut → 2 * s + 2 ≤ r)) ∨
     ((if x < cut then r + 2 else r + 2 - s) ≤ x ∧
      x - (if x < cut then r + 2 else r + 2 - s) ≤ h)))
  have hdisj : Disjoint Mid Forb := by
    rw [Finset.disjoint_left]; intro x hxM hxF
    have hf := (Finset.mem_filter.mp hxF).2
    have := hforb x hxM hf.1 hf.2.1 hf.2.2.1
    rcases hf.2.2.2 with hL | hR
    · exact this.1 hL
    · exact this.2 hR
  have hMid_All : Mid ⊆ All := fun x hx => Finset.mem_range.mpr (by have := hMid_sub x hx; omega)
  have hForb_All : Forb ⊆ All := Finset.filter_subset _ _
  have hsum_le : Mid.card + Forb.card ≤ 2 * r + 1 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    have h2 : Mid ∪ Forb ⊆ All := Finset.union_subset hMid_All hForb_All
    have h3 := Finset.card_le_card h2
    rw [Finset.card_range] at h3; omega
  let FL := Forb.filter (fun x => x ≤ r - s - 2)
  let FR := Forb.filter (fun x => r + 2 - s ≤ x)
  have hFLR_disj : Disjoint FL FR := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hx2).2; omega
  have hFLR_le : FL.card + FR.card ≤ Forb.card := by
    rw [← Finset.card_union_of_disjoint hFLR_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  let I1 := Finset.Ico (max 1 (r - s - 2 - h)) (min cut (r - s - 1))
  let I2 := if 2 * s + 2 ≤ r then Finset.Ico (max (max 1 cut) (r - 2 * s - 2 - h)) (r - 2 * s - 1) else ∅
  have hI1_sub : I1 ⊆ FL := by
    intro x hx; have hx' := Finset.mem_Ico.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by omega, by omega, by rw [if_pos (by omega)]; omega, Or.inl ?_⟩, by omega⟩
    rw [if_pos (by omega)]; exact ⟨by omega, by omega, fun _ => hr, fun hn => absurd (by omega) hn⟩
  have hI2_sub : I2 ⊆ FL := by
    intro x hx; dsimp only [I2] at hx; split_ifs at hx with hr2s
    · have hx' := Finset.mem_Ico.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by omega, by omega, by rw [if_neg (by omega)]; omega, Or.inl ?_⟩, by omega⟩
      rw [if_neg (by omega)]; exact ⟨by omega, by omega, fun hlt => absurd hlt (by omega), fun _ => hr2s⟩
    · simp at hx
  have hI12_disj : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_Ico.mp hx1).2; dsimp only [I2] at hx2; split_ifs at hx2 with hr2s
    · have h2 := (Finset.mem_Ico.mp hx2).1; omega
    · simp at hx2
  have hFL_ge : I1.card + I2.card ≤ FL.card := by
    rw [← Finset.card_union_of_disjoint hI12_disj]
    exact Finset.card_le_card (Finset.union_subset hI1_sub hI2_sub)
  let J1 := Finset.Ico (r + 2) (min cut (min (2 * r) (r + 3 + h)))
  let J2 := Finset.Ico (max cut (r + 2 - s)) (min (2 * r - 2 * s) (r + 3 - s + h))
  have hJ1_sub : J1 ⊆ FR := by
    intro x hx; have hx' := Finset.mem_Ico.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by omega, by omega, by rw [if_pos (by omega)]; omega, Or.inr ?_⟩, by omega⟩
    rw [if_pos (by omega)]; exact ⟨by omega, by omega⟩
  have hJ2_sub : J2 ⊆ FR := by
    intro x hx; have hx' := Finset.mem_Ico.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by omega, by omega, by rw [if_neg (by omega)]; omega, Or.inr ?_⟩, by omega⟩
    rw [if_neg (by omega)]; exact ⟨by omega, by omega⟩
  have hJ12_disj : Disjoint J1 J2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_Ico.mp hx1).2; have h2 := (Finset.mem_Ico.mp hx2).1; omega
  have hFR_ge : J1.card + J2.card ≤ FR.card := by
    rw [← Finset.card_union_of_disjoint hJ12_disj]
    exact Finset.card_le_card (Finset.union_subset hJ1_sub hJ2_sub)
  have hI1c : I1.card = min cut (r - s - 1) - max 1 (r - s - 2 - h) := Nat.card_Ico _ _
  have hI2c : I2.card = if 2 * s + 2 ≤ r then (r - 2 * s - 1) - max (max 1 cut) (r - 2 * s - 2 - h) else 0 := by
    dsimp only [I2]; split_ifs <;> simp [Nat.card_Ico]
  have hJ1c : J1.card = min cut (min (2 * r) (r + 3 + h)) - (r + 2) := Nat.card_Ico _ _
  have hJ2c : J2.card = min (2 * r - 2 * s) (r + 3 - s + h) - max cut (r + 2 - s) := Nat.card_Ico _ _
  have harith := gap2s_ico_arith s r cut pA pB hs hr hpA_cut hp_sum hp_B hp_mix
  dsimp only [h] at hI1c hI2c hJ1c hJ2c
  linarith

/-- Sharp 1-pivot exclusion for `L2 = L1 + 2*s` (`s >= 1`), forward direction:
if `t2 = t1 + 2*r` (`s + 2 <= r`, `2*r <= L1 - 3`) and `D(t2)` is nonempty,
then `D(t1).card <= 2 * r + s + 1`. -/
private lemma one_pivot_gap2s_dir {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 s : ℕ} [NeZero L1] [NeZero (L1 + 2 * s)] (hL1 : 13 ≤ L1) (hs : 1 ≤ s)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2 * s) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2 * s), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {r : ℕ} (hr_lo : s + 2 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    {t1 t2 : Fin (L1 + 2 * s)} (ht_eq : t2 = t1 + ⟨2 * r, by omega⟩)
    (h2ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).card ≤
      2 * r + s + 1 := by
  let L2 := L1 + 2 * s
  obtain ⟨v1, hv1_mem⟩ := h2ne
  have hv1 : v1 < L1 := Finset.mem_range.mp (Finset.mem_filter.mp hv1_mem).1
  have hpiv0 : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t2 + ⟨v1, by omega⟩)) := (Finset.mem_filter.mp hv1_mem).2.2
  let g1 : Fin L1 → V := fun i => f1 (⟨v1, hv1⟩ + i)
  let g2 : Fin L2 → V := fun j => f2 (t1 + ⟨v1, by omega⟩ + j)
  have hg1 : Function.Injective g1 := fun a b h => add_left_cancel (hf1 h)
  have hg2 : Function.Injective g2 := fun a b h => add_left_cancel (hf2 h)
  have hgdisj : ∀ i j, g1 i ≠ g2 j := fun i j => hdisj _ _
  have hg1_cyc : ∀ i : Fin L1, G.Adj (g1 i) (g1 (i + 1)) := fun i => by
    simp only [g1, ← add_assoc]; exact hcyc1 _
  have hg2_cyc : ∀ j : Fin L2, G.Adj (g2 j) (g2 (j + 1)) := fun j => by
    simp only [g2, ← add_assoc]; exact hcyc2 _
  have hgpiv : G.Adj (g1 ⟨0, by omega⟩) (g2 ⟨2 * r, by omega⟩) := by
    have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨0, by omega⟩ = ⟨v1, hv1⟩ := add_zero _
    have h2 : t1 + ⟨v1, by omega⟩ + ⟨2 * r, by omega⟩ = t2 + ⟨v1, by omega⟩ := by rw [ht_eq]; abel
    simp only [g1, g2, h1, h2]; exact hpiv0
  let cut := L1 - v1
  let D := (Finset.range L1).filter (fun i => ∃ hi : i < L1,
    G.Adj (g1 ⟨i, hi⟩) (g2 ⟨if i < cut then i else i + 2 * s, by split_ifs <;> omega⟩))
  have hcard : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).card = D.card := by
    refine Finset.card_bij (fun v _ => if v1 ≤ v then v - v1 else L1 + v - v1) ?_ ?_ ?_
    · intro v hv
      have hvL := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      by_cases hge : v1 ≤ v
      · simp only [if_pos hge]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [if_pos (by dsimp only [cut]; omega : v - v1 < cut)]
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨v - v1, by omega⟩ = ⟨v, hvL⟩ := by
          apply Fin.ext; rw [Fin.val_add]; simp only [show v1 + (v - v1) = v by omega, Nat.mod_eq_of_lt hvL]
        have h2 : t1 + ⟨v1, by omega⟩ + ⟨v - v1, by omega⟩ = t1 + ⟨v, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only [L2]
          rw [show v1 + (v - v1) = v by omega, Nat.mod_eq_of_lt (by omega : v < L1 + 2 * s)]
        simp only [g1, g2, h1, h2]; exact hadj
      · simp only [if_neg hge]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [if_neg (by dsimp only [cut]; omega : ¬ L1 + v - v1 < cut)]
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨L1 + v - v1, by omega⟩ = ⟨v, hvL⟩ := by
          apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (L1 + v - v1) = L1 + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hvL]
        have h2 : t1 + ⟨v1, by omega⟩ + ⟨L1 + v - v1 + 2 * s, by omega⟩ = t1 + ⟨v, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; dsimp only [L2]
          rw [show v1 + (L1 + v - v1 + 2 * s) = (L1 + 2 * s) + v by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : v < L1 + 2 * s)]
        simp only [g1, g2, h1, h2]; exact hadj
    · intro a ha b hb hab
      have haL := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbL := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      split_ifs at hab <;> omega
    · intro i hi
      have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hadj := (Finset.mem_filter.mp hi).2.2
      by_cases hlt : i < cut
      · simp only [if_pos hlt] at hadj
        refine ⟨v1 + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [cut] at hlt; omega),
          by dsimp only [cut] at hlt; omega, ?_⟩, by simp⟩
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨i, hiL⟩ = ⟨v1 + i, by dsimp only [cut] at hlt; omega⟩ :=
          Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega))
        have h2 : t1 + ⟨v1, by omega⟩ + ⟨i, by omega⟩ = t1 + ⟨v1 + i, by dsimp only [cut] at hlt; omega⟩ := by
          rw [add_assoc]; congr 1
          exact Fin.ext (by rw [Fin.val_add]; dsimp only; exact Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega))
        simpa only [g1, g2, h1, h2] using hadj
      · simp only [if_neg hlt] at hadj
        refine ⟨v1 + i - L1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [cut] at hlt; omega),
          by dsimp only [cut] at hlt; omega, ?_⟩, by rw [if_neg (by dsimp only [cut] at hlt; omega)]; omega⟩
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨i, hiL⟩ = ⟨v1 + i - L1, by dsimp only [cut] at hlt; omega⟩ := by
          apply Fin.ext; rw [Fin.val_add]; change (v1 + i) % L1 = v1 + i - L1
          conv_lhs => rw [show v1 + i = L1 + (v1 + i - L1) by dsimp only [cut] at hlt; omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega)]
        have h2 : t1 + ⟨v1, by omega⟩ + ⟨i + 2 * s, by omega⟩ = t1 + ⟨v1 + i - L1, by dsimp only [cut] at hlt; omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (v1 + (i + 2 * s)) % L2 = v1 + i - L1
          conv_lhs => rw [show v1 + (i + 2 * s) = L2 + (v1 + i - L1) by dsimp only [cut, L2] at hlt ⊢; omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [cut, L2] at hlt ⊢; omega)]
        simpa only [g1, g2, h1, h2] using hadj
  rw [hcard]
  let Mid := D.filter (fun i => i ≤ 2 * r)
  let Post := D.filter (fun i => 2 * r < i)
  let PostA := Post.filter (fun i => i < cut)
  let PostB := Post.filter (fun i => cut ≤ i)
  have hD_split : D.card = Mid.card + PostA.card + PostB.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := D) (p := fun i => i ≤ 2 * r)
    have h2 : D.filter (fun i => ¬ i ≤ 2 * r) = Post := by
      ext i; simp only [Post, Finset.mem_filter]; constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
    have h3 := Finset.card_filter_add_card_filter_not (s := Post) (p := fun i => i < cut)
    have h4 : Post.filter (fun i => ¬ i < cut) = PostB := by
      ext i; simp only [PostB, Finset.mem_filter]; constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
    rw [h2] at h1; rw [h4] at h3; dsimp only [Mid, PostA, PostB] at *; omega
  have hPost_lt : ∀ a ∈ PostA, ∀ b ∈ PostB, a < b := by
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2; omega
  have hpA_cut : 0 < PostA.card → 2 * r + 2 ≤ cut := by
    intro hpos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have ha1 := (Finset.mem_filter.mp ha).1
    have ha_gt := (Finset.mem_filter.mp ha1).2
    have ha_lt := (Finset.mem_filter.mp ha).2
    omega
  -- Helper to extract rung adjacency from PostA / PostB
  have hPostA_adj : ∀ a ∈ PostA, ∃ ha : a < L1, 2 * r < a ∧ a < cut ∧ G.Adj (g1 ⟨a, ha⟩) (g2 ⟨a, by omega⟩) := by
    intro a ha
    have haP := (Finset.mem_filter.mp ha).1
    have ha_lt := (Finset.mem_filter.mp ha).2
    have haD := (Finset.mem_filter.mp haP).1
    have ha_gt := (Finset.mem_filter.mp haP).2
    have haL := Finset.mem_range.mp (Finset.mem_filter.mp haD).1
    have hadj := (Finset.mem_filter.mp haD).2.2
    simp only [if_pos ha_lt] at hadj
    exact ⟨haL, ha_gt, ha_lt, hadj⟩
  have hPostB_adj : ∀ b ∈ PostB, ∃ hb : b < L1, 2 * r < b ∧ cut ≤ b ∧ G.Adj (g1 ⟨b, hb⟩) (g2 ⟨b + 2 * s, by omega⟩) := by
    intro b hb
    have hbP := (Finset.mem_filter.mp hb).1
    have hb_ge := (Finset.mem_filter.mp hb).2
    have hbD := (Finset.mem_filter.mp hbP).1
    have hb_gt := (Finset.mem_filter.mp hbP).2
    have hbL := Finset.mem_range.mp (Finset.mem_filter.mp hbD).1
    have hadj := (Finset.mem_filter.mp hbD).2.2
    simp only [if_neg (by omega : ¬ b < cut)] at hadj
    exact ⟨hbL, hb_gt, hb_ge, hadj⟩
  -- 1. Post bounds from gap2s_detour_post
  have hpick_post : ∀ (q m : ℕ), m ≤ 2 * q + 1 → m ≤ PostA.card → 2 * q + 1 - m ≤ PostB.card →
      (if m = 2 * q + 1 ∨ m % 2 = 1 then 2 * q + 1 = 2 * r - 3 else 2 * q + 1 = 2 * r - 3 - 2 * s) →
      (m = 2 * q + 1 ∨ m % 2 = 1 ∨ 2 * s + 4 ≤ 2 * r) → False := by
    intro q m hm hmA hmB hbal hbal_ok
    let eA := PostA.orderEmbOfFin rfl
    let eB := PostB.orderEmbOfFin rfl
    let a : Fin (2 * q + 1) → ℕ := fun i =>
      if hi : i.val < m then eA ⟨i.val, by omega⟩ else eB ⟨i.val - m, by omega⟩
    have hma : StrictMono a := by
      intro i j hij; dsimp only [a]; split_ifs with h1 h2 h2
      · exact eA.strictMono (Fin.mk_lt_mk.mpr hij)
      · exact hPost_lt _ (Finset.orderEmbOfFin_mem PostA rfl _) _ (Finset.orderEmbOfFin_mem PostB rfl _)
      · omega
      · exact eB.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hlo : 2 * r < a ⟨0, by omega⟩ := by
      dsimp only [a]; split_ifs with h0
      · exact (hPostA_adj _ (Finset.orderEmbOfFin_mem PostA rfl _)).2.1
      · exact (hPostB_adj _ (Finset.orderEmbOfFin_mem PostB rfl _)).2.1
    have hhi : ∀ i, a i < L1 := by
      intro i; dsimp only [a]; split_ifs with hi
      · exact (hPostA_adj _ (Finset.orderEmbOfFin_mem PostA rfl _)).1
      · exact (hPostB_adj _ (Finset.orderEmbOfFin_mem PostB rfl _)).1
    have hadj : ∀ i, G.Adj (g1 ⟨a i, hhi i⟩) (g2 ⟨if i.val < m then a i else a i + 2 * s, by
        have := hhi i; split_ifs <;> omega⟩) := by
      intro i; dsimp only [a]; split_ifs with hi
      · exact (hPostA_adj _ (Finset.orderEmbOfFin_mem PostA rfl _)).2.2.2
      · exact (hPostB_adj _ (Finset.orderEmbOfFin_mem PostB rfl _)).2.2.2
    exact gap2s_detour_post hL1 hs hg1 hg2 hgdisj hg1_cyc hg2_cyc hno hr_lo hr_hi hm hbal hbal_ok hgpiv a hma hlo hhi hadj
  have hp_B_uncond : PostB.card ≤ 2 * r - 4 - 2 * s := by
    by_contra hgt
    have h2s : 2 * s + 4 ≤ 2 * r := by omega
    exact hpick_post (r - 2 - s) 0 (by omega) (by omega) (by omega)
      (by rw [if_neg (by omega)]; omega) (Or.inr (Or.inr h2s))
  have hp_mix : 2 ≤ PostA.card → 1 ≤ PostB.card → 3 ≤ 2 * r - 3 - 2 * s →
      PostA.card + PostB.card ≤ 2 * r - 4 - 2 * s + PostA.card % 2 := by
    intro hA2 hB1 hr2s; by_contra hgt
    have h2s : 2 * s + 4 ≤ 2 * r := by omega
    let N := 2 * r - 3 - 2 * s
    let m0 := min PostA.card (N - 1)
    have hm0_ge : 2 ≤ m0 := by dsimp only [m0, N]; omega
    by_cases hm0ev : m0 % 2 = 0
    · have hnot : ¬ (m0 = 2 * (r - 2 - s) + 1 ∨ m0 % 2 = 1) := by dsimp only [m0, N] at hm0ev ⊢; omega
      exact hpick_post (r - 2 - s) m0 (by dsimp only [m0, N]; omega) (by dsimp only [m0]; omega)
        (by dsimp only [m0, N]; omega)
        (by rw [if_neg hnot]; omega)
        (Or.inr (Or.inr h2s))
    · have hnot : ¬ (m0 - 1 = 2 * (r - 2 - s) + 1 ∨ (m0 - 1) % 2 = 1) := by dsimp only [m0, N] at hm0ev ⊢; omega
      have hA_odd : PostA.card % 2 = 1 := by dsimp only [m0, N] at hm0ev; omega
      exact hpick_post (r - 2 - s) (m0 - 1) (by dsimp only [m0, N]; omega) (by dsimp only [m0]; omega)
        (by dsimp only [m0, N] at hm0ev ⊢; omega)
        (by rw [if_neg hnot]; omega)
        (Or.inr (Or.inr h2s))
  have hp_sum : PostA.card + PostB.card ≤ 2 * r - 4 := by
    by_contra hgt
    by_cases hA0 : PostA.card = 0
    · omega
    · by_cases hAfull : 2 * r - 3 ≤ PostA.card
      · exact hpick_post (r - 2) (2 * r - 3) (by omega) hAfull (by omega)
          (by rw [if_pos (Or.inl (by omega))]; omega) (Or.inl (by omega))
      · by_cases hoddA : PostA.card % 2 = 1
        · exact hpick_post (r - 2) PostA.card (by omega) (le_refl _) (by omega)
            (by rw [if_pos (Or.inr hoddA)]; omega) (Or.inr (Or.inl hoddA))
        · have hA2 : 2 ≤ PostA.card := by omega
          by_cases hB0 : PostB.card = 0
          · omega
          · by_cases hr2s : 3 ≤ 2 * r - 3 - 2 * s
            · have := hp_mix hA2 (by omega) hr2s; omega
            · omega
  -- 2. Mid forbidden windows via gap2s_detour_left & gap2s_detour_right
  have hforb : ∀ x ∈ Mid, 0 < x → x < 2 * r → (if x < cut then x else x + 2 * s) < 2 * r →
      let h := PostA.card / 2 + PostB.card / 2
      let tL := if x < cut then r - s - 2 else r - 2 * s - 2
      let tR := if x < cut then r + 2 else r + 2 - s
      ¬ (x ≤ tL ∧ tL - x ≤ h ∧ (x < cut → s + 2 ≤ r) ∧ (¬ x < cut → 2 * s + 2 ≤ r)) ∧
      ¬ (tR ≤ x ∧ x - tR ≤ h) := by
    intro x hxM hx_pos hx_lt hcx_lt h tL tR
    have hxD := (Finset.mem_filter.mp hxM).1
    have hx_adj := (Finset.mem_filter.mp hxD).2.2
    let cx := if x < cut then x else x + 2 * s
    refine ⟨?_, ?_⟩
    · rintro ⟨hle, hq_le, _, h2s_ok⟩
      let q := tL - x
      obtain ⟨qA, qB, w, hqAB, hmw, hw_mem⟩ := pick_even_split hPost_lt (q := q) hq_le
      have hlo : ∀ i, 2 * r < w i := fun i => by
        have hm := hw_mem i; split_ifs at hm
        · exact (hPostA_adj _ hm).2.1
        · exact (hPostB_adj _ hm).2.1
      have hhi : ∀ i, w i < L1 := fun i => by
        have hm := hw_mem i; split_ifs at hm
        · exact (hPostA_adj _ hm).1
        · exact (hPostB_adj _ hm).1
      have hadj : ∀ i, G.Adj (g1 ⟨w i, hhi i⟩) (g2 ⟨if i.val < 2 * qA then w i else w i + 2 * s, by
          have := hhi i; split_ifs <;> omega⟩) := fun i => by
        have hm := hw_mem i; split_ifs at hm ⊢
        · exact (hPostA_adj _ hm).2.2.2
        · exact (hPostB_adj _ hm).2.2.2
      have hbal : x + cx + 2 * s + 2 * q + 4 = 2 * r := by
        dsimp only [cx, q, tL] at hle h2s_ok ⊢; split_ifs at hle ⊢ <;> omega
      exact gap2s_detour_left hL1 hs hg1 hg2 hgdisj hg1_cyc hg2_cyc hno (by omega) hx_pos hx_lt hcx_lt
        (by omega) (by omega) hbal hgpiv hx_adj w hmw hlo hhi hadj
    · rintro ⟨hge, hq_le⟩
      let q := x - tR
      obtain ⟨qA, qB, w, hqAB, hmw, hw_mem⟩ := pick_even_split hPost_lt (q := q) hq_le
      have hlo : ∀ i, 2 * r < w i := fun i => by
        have hm := hw_mem i; split_ifs at hm
        · exact (hPostA_adj _ hm).2.1
        · exact (hPostB_adj _ hm).2.1
      have hhi : ∀ i, w i < L1 := fun i => by
        have hm := hw_mem i; split_ifs at hm
        · exact (hPostA_adj _ hm).1
        · exact (hPostB_adj _ hm).1
      have hadj : ∀ i, G.Adj (g1 ⟨w i, hhi i⟩) (g2 ⟨if i.val < 2 * qA then w i else w i + 2 * s, by
          have := hhi i; split_ifs <;> omega⟩) := fun i => by
        have hm := hw_mem i; split_ifs at hm ⊢
        · exact (hPostA_adj _ hm).2.2.2
        · exact (hPostB_adj _ hm).2.2.2
      have hbal : x + cx = 2 * r + 4 + 2 * q := by
        dsimp only [cx, q, tR] at hge ⊢; split_ifs at hge ⊢ <;> omega
      exact gap2s_detour_right hL1 hs hg1 hg2 hgdisj hg1_cyc hg2_cyc hno (by omega) hx_pos hx_lt hcx_lt
        (by omega) (by omega) hbal hgpiv hx_adj w hmw hlo hhi hadj
  have hMid_sub : ∀ x ∈ Mid, x ≤ 2 * r := fun x hx => (Finset.mem_filter.mp hx).2
  have hcnt := gap2s_counting_bound hs hr_lo hpA_cut hp_sum hp_B_uncond hp_mix Mid hMid_sub hforb
  omega

/-- Reverse-direction 1-pivot exclusion for `L2 = L1 + 2*s` (`s >= 1`). -/
private lemma one_pivot_gap2s_rev {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 s : ℕ} [NeZero L1] [NeZero (L1 + 2 * s)] (hL1 : 13 ≤ L1) (hs : 1 ≤ s)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2 * s) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2 * s), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {r : ℕ} (hr_lo : s + 2 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    {t1 t2 : Fin (L1 + 2 * s)} (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h2ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).card ≤
      2 * r + s + 1 := by
  let L2 := L1 + 2 * s
  let r1 : Fin L1 → V := fun i => f1 (⟨L1 - 1, by omega⟩ - i)
  let r2 : Fin L2 → V := fun j => f2 (⟨L2 - 1, by omega⟩ - j)
  have hr1_inj : Function.Injective r1 := fun a b h => by
    have h1 := hf1 h; exact sub_right_injective h1
  have hr2_inj : Function.Injective r2 := fun a b h => by
    have h1 := hf2 h; exact sub_right_injective h1
  have hr_disj : ∀ i j, r1 i ≠ r2 j := fun i j => hdisj _ _
  have hr1_cyc : ∀ i : Fin L1, G.Adj (r1 i) (r1 (i + 1)) := by
    intro i; simp only [r1]
    rw [show (⟨L1 - 1, by omega⟩ : Fin L1) - i = (⟨L1 - 1, by omega⟩ - (i + 1)) + 1 by abel]
    exact (hcyc1 _).symm
  have hr2_cyc : ∀ j : Fin L2, G.Adj (r2 j) (r2 (j + 1)) := by
    intro j; simp only [r2]
    rw [show (⟨L2 - 1, by omega⟩ : Fin L2) - j = (⟨L2 - 1, by omega⟩ - (j + 1)) + 1 by abel]
    exact (hcyc2 _).symm
  let deltaF : Fin L2 := ⟨2 * s, by dsimp only [L2]; omega⟩
  let t1' : Fin L2 := deltaF - t1
  let t2' : Fin L2 := deltaF - t2
  have ht'_eq : t2' = t1' + ⟨2 * r, by dsimp only [L2]; omega⟩ := by simp only [t1', t2', ht_eq]; abel
  have hrev_bij : ∀ (t : Fin L2),
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))).card =
      ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 ((deltaF - t) + ⟨v, by omega⟩)))).card := by
    intro t
    refine Finset.card_bij (fun v _ => L1 - 1 - v) ?_ ?_ ?_
    · intro v hv
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨L1 - 1 - v, by omega⟩ = ⟨v, hvL1⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show (L1 - 1 - v) + v = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2' : (⟨L2 - 1, by omega⟩ : Fin L2) - ((deltaF - t) + ⟨L1 - 1 - v, by omega⟩) = t + ⟨v, by omega⟩ := by
        have : (⟨L2 - 1, by omega⟩ : Fin L2) = deltaF + ⟨L1 - 1 - v, by omega⟩ + ⟨v, by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF, L2]
          rw [Nat.mod_eq_of_lt (by omega : 2 * s + (L1 - 1 - v) < L1 + 2 * s),
              Nat.mod_eq_of_lt (by omega : 2 * s + (L1 - 1 - v) + v < L1 + 2 * s)]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2']; exact hadj
    · intro a ha b hb hab
      have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
    · intro v' hv'
      have hv'L := Finset.mem_range.mp (Finset.mem_filter.mp hv').1
      have hadj := (Finset.mem_filter.mp hv').2.2
      refine ⟨L1 - 1 - v', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
      have h1' : (⟨L1 - 1, by omega⟩ : Fin L1) - ⟨v', hv'L⟩ = ⟨L1 - 1 - v', by omega⟩ := by
        symm; apply eq_sub_of_add_eq'; apply Fin.ext; rw [Fin.val_add]; simp only
        rw [show v' + (L1 - 1 - v') = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have h2' : (⟨L2 - 1, by omega⟩ : Fin L2) - ((deltaF - t) + ⟨v', by omega⟩) = t + ⟨L1 - 1 - v', by omega⟩ := by
        have : (⟨L2 - 1, by omega⟩ : Fin L2) = deltaF + ⟨v', by omega⟩ + ⟨L1 - 1 - v', by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF, L2]
          rw [Nat.mod_eq_of_lt (by omega : 2 * s + v' < L1 + 2 * s),
              Nat.mod_eq_of_lt (by omega : 2 * s + v' + (L1 - 1 - v') < L1 + 2 * s)]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2'] at hadj; exact hadj
  rw [hrev_bij t1]
  have h2ne' : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 (t2' + ⟨v, by omega⟩)))).Nonempty := by
    rw [← Finset.card_pos, ← hrev_bij t2]; exact Finset.card_pos.mpr h2ne
  exact one_pivot_gap2s_dir hL1 hs hr1_inj hr2_inj hr_disj hr1_cyc hr2_cyc hno hr_lo hr_hi ht'_eq h2ne'


private lemma zero_charge_pack {L1 s C : ℕ} [NeZero (L1 + 2 * s)]
    (hL1 : 13 ≤ L1) (hs : 1 ≤ s) (hC_ge : 3 * s + 5 ≤ C)
    (x : Fin (L1 + 2 * s) → ℕ)
    (hx_le : ∀ i, x i ≤ L1)
    (hpiv : ∀ i j : Fin (L1 + 2 * s), ∀ r : ℕ, s + 2 ≤ r → 2 * r ≤ L1 - 3 →
      ((i - j).val = r ∨ (j - i).val = r) → 2 * r + s + 2 ≤ x i → x j = 0) :
    ∑ i : Fin (L1 + 2 * s), x i ≤ C * (L1 + 2 * s) := by
  let P : Finset (Fin (L1 + 2 * s)) := Finset.univ.filter (fun p => C + 1 ≤ x p)
  let Z : Finset (Fin (L1 + 2 * s)) := Finset.univ.filter (fun z => x z = 0)
  let E : Finset (Fin (L1 + 2 * s) × Fin (L1 + 2 * s)) :=
    (P ×ˢ Z).filter (fun pz => s + 2 ≤ (pz.2 - pz.1).val ∧ (pz.2 - pz.1).val ≤ (x pz.1 - s - 2) / 2)
  have hout : ∀ p ∈ P, (x p - s - 2) / 2 - (s + 1) ≤ (Z.filter (fun z => s + 2 ≤ (z - p).val ∧ (z - p).val ≤ (x p - s - 2) / 2)).card := by
    intro p hp
    have hxp : C + 1 ≤ x p := (Finset.mem_filter.mp hp).2
    have hxpL : x p ≤ L1 := hx_le p
    let R := (x p - s - 2) / 2
    let I := Finset.Icc (s + 2) R
    have hI_card : I.card = R - (s + 1) := by simp only [I, Nat.card_Icc]; omega
    rw [← hI_card]
    let shift : ℕ → Fin (L1 + 2 * s) := fun r => p + ⟨r % (L1 + 2 * s), Nat.mod_lt r (by omega)⟩
    refine Finset.card_le_card_of_injOn shift ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, I, Finset.mem_Icc] at hr
      have hr_lt : r < L1 + 2 * s := by omega
      have hdiff : (shift r - p).val = r := by
        dsimp only [shift]; rw [add_sub_cancel_left]; exact Nat.mod_eq_of_lt hr_lt
      have hxz : x (shift r) = 0 :=
        hpiv p (shift r) r hr.1 (by omega) (Or.inr hdiff) (by omega)
      simp only [Finset.mem_coe, Finset.mem_filter, Z, Finset.mem_univ, true_and]
      exact ⟨hxz, by omega, by omega⟩
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_coe, I, Finset.mem_Icc] at hr1 hr2
      have h1 : (⟨r1 % (L1 + 2 * s), Nat.mod_lt r1 (by omega)⟩ : Fin (L1 + 2 * s)) = ⟨r2 % (L1 + 2 * s), Nat.mod_lt r2 (by omega)⟩ :=
        add_left_cancel heq
      have hv := congrArg Fin.val h1
      dsimp only at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact hv
  have hindeg : ∀ z ∈ Z, (P.filter (fun p => s + 2 ≤ (z - p).val ∧ (z - p).val ≤ (x p - s - 2) / 2)).card ≤ s + 2 := by
    intro z _
    set S := P.filter (fun p => s + 2 ≤ (z - p).val ∧ (z - p).val ≤ (x p - s - 2) / 2)
    by_cases hSe : S = ∅
    · rw [hSe, Finset.card_empty]; omega
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      let img := S.image (fun p => (z - p).val)
      have himg_card : img.card = S.card := by
        refine Finset.card_image_of_injOn (fun p1 _ p2 _ h => ?_)
        have hz : z - p1 = z - p2 := Fin.ext h
        have h1 : p1 = z - (z - p1) := by abel
        have h2 : p2 = z - (z - p2) := by abel
        rw [h1, h2, hz]
      let m0 := img.min' (hSne.image _)
      have hm0_mem : m0 ∈ img := Finset.min'_mem img _
      obtain ⟨p0, hp0S, hp0_eq⟩ := Finset.mem_image.mp hm0_mem
      have hsub : img ⊆ Finset.Icc m0 (m0 + s + 1) := by
        intro v hv
        obtain ⟨p1, hp1S, rfl⟩ := Finset.mem_image.mp hv
        have hle : m0 ≤ (z - p1).val := Finset.min'_le img _ (Finset.mem_image.mpr ⟨p1, hp1S, rfl⟩)
        refine Finset.mem_Icc.mpr ⟨hle, ?_⟩
        by_contra hgt
        have hgt' : m0 + s + 2 ≤ (z - p1).val := by omega
        have hp0P : p0 ∈ P := (Finset.mem_filter.mp hp0S).1
        have hp1P : p1 ∈ P := (Finset.mem_filter.mp hp1S).1
        have hp0_bd := (Finset.mem_filter.mp hp0S).2
        have hp1_bd := (Finset.mem_filter.mp hp1S).2
        have hp0_pos : C + 1 ≤ x p0 := (Finset.mem_filter.mp hp0P).2
        have hp1_L : x p1 ≤ L1 := hx_le p1
        let d := (z - p1).val - (z - p0).val
        have hd_lt : d < L1 + 2 * s := by omega
        have hd_val : (p0 - p1).val = d := by
          have hsub_add : (z - p0) + ⟨d, hd_lt⟩ = z - p1 := by
            apply Fin.ext; rw [Fin.val_add]; dsimp only
            rw [Nat.mod_eq_of_lt (by omega : (z - p0).val + d < L1 + 2 * s)]; omega
          have heq : p0 - p1 = ⟨d, hd_lt⟩ := by
            have h1 : p0 - p1 = (z - p1) - (z - p0) := by abel
            rw [h1, ← hsub_add, add_sub_cancel_left]
          rw [heq]
        have hxp0_zero : x p0 = 0 :=
          hpiv p1 p0 d (by omega) (by omega) (Or.inr hd_val) (by omega)
        omega
      rw [← himg_card]
      exact le_trans (Finset.card_le_card hsub) (by simp only [Nat.card_Icc]; omega)
  have hE_out : E.card = ∑ p ∈ P, (Z.filter (fun z => s + 2 ≤ (z - p).val ∧ (z - p).val ≤ (x p - s - 2) / 2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun p _ => (Finset.card_filter _ _).symm)
  have hE_in : E.card = ∑ z ∈ Z, (P.filter (fun p => s + 2 ≤ (z - p).val ∧ (z - p).val ≤ (x p - s - 2) / 2)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun z _ => (Finset.card_filter _ _).symm)
  have hE_le : E.card ≤ (s + 2) * Z.card := by
    rw [hE_in]
    calc ∑ z ∈ Z, (P.filter (fun p => s + 2 ≤ (z - p).val ∧ (z - p).val ≤ (x p - s - 2) / 2)).card
        ≤ ∑ _z ∈ Z, (s + 2) := Finset.sum_le_sum (fun z hz => hindeg z hz)
      _ = (s + 2) * Z.card := by simp [mul_comm]
  have hP_sum : (s + 2) * ∑ p ∈ P, (x p - C) ≤ C * E.card := by
    rw [hE_out, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hxp : C + 1 ≤ x p := (Finset.mem_filter.mp hp).2
    have ho := hout p hp
    have h2 : (x p - C) ≤ 2 * ((x p - s - 2) / 2 - (s + 1)) := by omega
    have hC2 : 2 * (s + 2) ≤ C := by omega
    calc (s + 2) * (x p - C)
        ≤ (s + 2) * (2 * ((x p - s - 2) / 2 - (s + 1))) := Nat.mul_le_mul_left _ h2
      _ = (2 * (s + 2)) * ((x p - s - 2) / 2 - (s + 1)) := by ring
      _ ≤ C * (Z.filter (fun z => s + 2 ≤ (z - p).val ∧ (z - p).val ≤ (x p - s - 2) / 2)).card := Nat.mul_le_mul hC2 ho
  have hP_le_CZ : ∑ p ∈ P, (x p - C) ≤ C * Z.card := by
    have h1 : (s + 2) * ∑ p ∈ P, (x p - C) ≤ (s + 2) * (C * Z.card) := by
      calc (s + 2) * ∑ p ∈ P, (x p - C)
          ≤ C * E.card := hP_sum
        _ ≤ C * ((s + 2) * Z.card) := Nat.mul_le_mul_left C hE_le
        _ = (s + 2) * (C * Z.card) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < s + 2)
  have hdisjPZ : Disjoint P Z := by
    rw [Finset.disjoint_left]; intro i hiP hiZ
    have := (Finset.mem_filter.mp hiP).2; have := (Finset.mem_filter.mp hiZ).2; omega
  let M := (Finset.univ : Finset (Fin (L1 + 2 * s))) \ (P ∪ Z)
  have hcov : (P ∪ Z) ∪ M = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hdisjM : Disjoint (P ∪ Z) M := Finset.disjoint_sdiff
  have hsum_all : ∑ i : Fin (L1 + 2 * s), x i = (∑ p ∈ P, x p) + (∑ z ∈ Z, x z) + ∑ m ∈ M, x m := by
    rw [← hcov, Finset.sum_union hdisjM, Finset.sum_union hdisjPZ]
  have hZ0 : ∑ z ∈ Z, x z = 0 := Finset.sum_eq_zero (fun z hz => (Finset.mem_filter.mp hz).2)
  have hMle : ∑ m ∈ M, x m ≤ C * M.card := by
    calc ∑ m ∈ M, x m ≤ ∑ _m ∈ M, C := Finset.sum_le_sum (fun m hm => by
          have hmP : m ∉ P := fun hp => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ hp)
          have hnot : ¬ (C + 1 ≤ x m) := fun h => hmP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega)
      _ = C * M.card := by simp [mul_comm]
  have hP_split : ∑ p ∈ P, x p = (∑ p ∈ P, (x p - C)) + C * P.card := by
    have : ∑ p ∈ P, x p = ∑ p ∈ P, ((x p - C) + C) :=
      Finset.sum_congr rfl (fun p hp => (Nat.sub_add_cancel (by have := (Finset.mem_filter.mp hp).2; omega)).symm)
    rw [this, Finset.sum_add_distrib]; simp [mul_comm]
  have hcard_all : P.card + Z.card + M.card = L1 + 2 * s := by
    have := Finset.card_union_of_disjoint hdisjM
    rw [hcov, Finset.card_union_of_disjoint hdisjPZ, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  rw [hsum_all, hZ0, hP_split, add_zero]
  have hdist : C * Z.card + C * P.card + C * M.card = C * (L1 + 2 * s) := by
    calc C * Z.card + C * P.card + C * M.card = C * (P.card + Z.card + M.card) := by ring
      _ = C * (L1 + 2 * s) := congrArg (C * ·) hcard_all
  omega

/-- Unified sharp O-O bound for `L2 = L1 + 2*s` (`s >= 1`). -/
private lemma gap2s_oo_bound_core {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 s C : ℕ} [NeZero L1] [NeZero (L1 + 2 * s)]
    (hL1 : 13 ≤ L1) (hodd1 : Odd L1) (hs : 1 ≤ s) (hs_lt : 2 * s + 5 < L1 + 2 * s)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2 * s) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2 * s), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    (hC_ge : 3 * s + 5 ≤ C) :
    (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 2 * s) => G.Adj (f1 p.1) (f2 p.2))).card ≤
      C * (L1 + 2 * s) := by
  have hodd2 : Odd (L1 + 2 * s) := by rcases hodd1 with ⟨m, rfl⟩; exact ⟨m + s, by omega⟩
  let D : Fin (L1 + 2 * s) → Finset ℕ := fun t =>
    (Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))
  have hcard_eq : (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 2 * s) => G.Adj (f1 p.1) (f2 p.2))).card =
      ∑ t : Fin (L1 + 2 * s), (D t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2 - ⟨p.1.val, by have := p.1.isLt; omega⟩, p.1.val⟩) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.1.isLt, p.1.isLt, ?_⟩⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro p1 _ p2 _ heq
      have h1 : p1.1.val = p2.1.val := congrArg Sigma.snd heq
      have h2 : p1.2 - ⟨p1.1.val, by have := p1.1.isLt; omega⟩ = p2.2 - ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        congrArg Sigma.fst heq
      have hidx : (⟨p1.1.val, by have := p1.1.isLt; omega⟩ : Fin (L1 + 2 * s)) = ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        Fin.ext h1
      rw [hidx] at h2; exact Prod.ext (Fin.ext h1) (sub_left_inj.mp h2)
    · intro st hst
      obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hst
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      exact ⟨(⟨st.2, hvL1⟩, st.1 + ⟨st.2, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, by ext <;> simp⟩
  let x : Fin (L1 + 2 * s) → ℕ := fun i => (D (i + i)).card
  have hsum_bij : ∑ t : Fin (L1 + 2 * s), (D t).card = ∑ i : Fin (L1 + 2 * s), x i := by
    symm; exact Fintype.sum_bijective (fun i : Fin (L1 + 2 * s) => i + i) (doubling_bijective hodd2) _ _ (fun _ => rfl)
  rw [hcard_eq, hsum_bij]
  have hx_le : ∀ i, x i ≤ L1 := fun i => le_trans (Finset.card_filter_le _ _) (by simp)
  have hpiv : ∀ i j : Fin (L1 + 2 * s), ∀ r : ℕ, s + 2 ≤ r → 2 * r ≤ L1 - 3 →
      ((i - j).val = r ∨ (j - i).val = r) → 2 * r + s + 2 ≤ x i → x j = 0 := by
    intro i j r hr_lo hr_hi hdir hxi
    by_contra hxj
    have hxj_ne : (D (j + j)).Nonempty := Finset.card_pos.mp (by change 0 < x j; omega)
    have h2r_lt : 2 * r < L1 + 2 * s := by omega
    have hr_lt : r < L1 + 2 * s := by omega
    rcases hdir with hij | hji
    · have hij' : i = j + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hij)
      have ht_eq : i + i = (j + j) + ⟨2 * r, h2r_lt⟩ := by
        rw [hij']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_gap2s_rev hL1 hs hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi ht_eq hxj_ne
      change x i ≤ 2 * r + s + 1 at hbd; omega
    · have hji' : j = i + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hji)
      have ht_eq : j + j = (i + i) + ⟨2 * r, h2r_lt⟩ := by
        rw [hji']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_gap2s_dir hL1 hs hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi ht_eq hxj_ne
      change x i ≤ 2 * r + s + 1 at hbd; omega
  exact zero_charge_pack hL1 hs hC_ge x hx_le hpiv

/-- Sharp Gap-2 O-O v3 Bound (`8 * (L1 + 2)`). -/
theorem gap2_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1) (hodd1 : Odd L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 2) => G.Adj (f1 p.1) (f2 p.2))).card ≤ 8 * (L1 + 2) :=
  gap2s_oo_bound_core (s := 1) (C := 8) hL1 hodd1 (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 hno (by omega)

/-- Sharp Gap-4 O-O v3 Bound (`11 * (L1 + 4)`). -/
theorem gap4_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 4)] (hL1 : 13 ≤ L1) (hodd1 : Odd L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 4) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 4), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 4) => G.Adj (f1 p.1) (f2 p.2))).card ≤ 11 * (L1 + 4) :=
  gap2s_oo_bound_core (s := 2) (C := 11) hL1 hodd1 (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 hno (by omega)

/-- Sharp Gap-6 O-O v3 Bound (`14 * (L1 + 6)`). -/
theorem gap6_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 6)] (hL1 : 13 ≤ L1) (hodd1 : Odd L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 6) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 6), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 6) => G.Adj (f1 p.1) (f2 p.2))).card ≤ 14 * (L1 + 6) :=
  gap2s_oo_bound_core (s := 3) (C := 14) hL1 hodd1 (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 hno (by omega)

end OddSharpOO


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


private def b2n (b : Bool) : ℕ := if b then 1 else 0


private lemma b2n_true : b2n true = 1 := rfl
private lemma b2n_false : b2n false = 0 := rfl

private def p2d6Phi (s : ℕ) : ℤ :=
  match s with
  | 12 => 2 | 16 => 3 | 24 => 6 | 33 => 4 | 35 => 4 | 38 => 1 | 67 => 1 | 70 => 5
  | 76 => 5 | 97 => 4 | 98 => 1 | 99 => 8 | 100 => 1 | 102 => 8 | 131 => 1 | 132 => 2
  | 134 => 5 | 136 => 2 | 140 => 9 | 144 => 3 | 152 => 9 | 193 => 1 | 194 => 5 | 195 => 8
  | 196 => 5 | 198 => 12 | 200 => 5 | 204 => 12 | 260 => 2 | 262 => 5 | 264 => 6 | 268 => 9
  | 272 => 6 | 280 => 13 | 384 => 2 | 386 => 5 | 388 => 9 | 390 => 12 | 392 => 9 | 396 => 16
  | 400 => 9 | 408 => 16 | 512 => 3 | 516 => 3 | 520 => 6 | 524 => 9 | 528 => 10 | 536 => 13
  | 768 => 6 | 772 => 9 | 776 => 13 | 780 => 16 | 784 => 13 | 792 => 20
  | _ => 0

private def p2d6State (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool) : ℕ :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 + 16 * b2n a4 + 32 * b2n b0 + 64 * b2n b1 + 128 * b2n b2 + 256 * b2n b3 + 512 * b2n b4

private def p2d6StepCheck : Bool :=
  (List.range 32).all fun hi => (List.range 32).all fun lo =>
    let s := 32 * hi + lo
    [false, true].all fun aW =>
      [false, true].all fun bW =>
        !(!(((s / 1) % 2 == 1) && ((s / 4) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 128) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 256) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 256) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 256) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 4) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 8) % 2 == 1) && aW) &&
      !(((s / 256) % 2 == 1) && bW) &&
      !(((s / 4) % 2 == 1) && aW) &&
      !(((s / 128) % 2 == 1) && bW) &&
      !(((s / 2) % 2 == 1) && aW) &&
      !(((s / 64) % 2 == 1) && bW) &&
      !(((s / 4) % 2 == 1) && bW) &&
      !(((s / 128) % 2 == 1) && aW) &&
      !(((s / 2) % 2 == 1) && bW) &&
      !(((s / 64) % 2 == 1) && aW) &&
      !(((s / 1) % 2 == 1) && bW) &&
      !(((s / 32) % 2 == 1) && aW)) ||
        decide (7 * ((b2n aW : ℤ) + (b2n bW : ℤ)) - 4 ≤
          p2d6Phi (((s / 2) % 16) + 16 * b2n aW + 32 * (((s / 64) % 16) + 16 * b2n bW)) - p2d6Phi s)

private lemma p2d6StepCheck_ok : p2d6StepCheck = true := by decide

private lemma p2d6_step_le (s : ℕ) (hs : s < 1024) (aW bW : Bool)
    (hvalid : (!(((s / 1) % 2 == 1) && ((s / 4) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 128) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 256) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 256) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 32) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 256) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 4) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 8) % 2 == 1) && aW) &&
      !(((s / 256) % 2 == 1) && bW) &&
      !(((s / 4) % 2 == 1) && aW) &&
      !(((s / 128) % 2 == 1) && bW) &&
      !(((s / 2) % 2 == 1) && aW) &&
      !(((s / 64) % 2 == 1) && bW) &&
      !(((s / 4) % 2 == 1) && bW) &&
      !(((s / 128) % 2 == 1) && aW) &&
      !(((s / 2) % 2 == 1) && bW) &&
      !(((s / 64) % 2 == 1) && aW) &&
      !(((s / 1) % 2 == 1) && bW) &&
      !(((s / 32) % 2 == 1) && aW)) = true) :
    7 * ((b2n aW : ℤ) + (b2n bW : ℤ)) - 4 ≤
      p2d6Phi (((s / 2) % 16) + 16 * b2n aW + 32 * (((s / 64) % 16) + 16 * b2n bW)) - p2d6Phi s := by
  have h := p2d6StepCheck_ok
  unfold p2d6StepCheck at h
  simp only [List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  have h1 := h (s / 32) (by omega) (s % 32) (by omega) aW (by cases aW <;> simp) bW (by cases bW <;> simp)
  rw [show 32 * (s / 32) + s % 32 = s by omega] at h1
  rcases h1 with hbad | hok
  · rw [hvalid] at hbad; exact absurd hbad (by decide)
  · exact hok

theorem thm_p2_d6_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L) (hL_odd : Odd L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4 : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (hno6 : ¬ (cycleGraph (L - 6) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    7 * (A.card + B.card) ≤ 4 * L := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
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
      (s = 4 ∨ s = 6 ∨ s = 8) → ∀ z : ZMod L, ¬ (G.Adj z0 (f (toFin z)) ∧ G.Adj z0 (f (toFin (z + (s : ZMod L))))) := by
    intro z0 hzU hzo s hs z ⟨h1, h2⟩
    rw [htoFin_add] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hzo (toFin z) s (by omega) (by omega) h1 h2
    rcases hs with rfl | rfl | rfl
    · rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno2 hcyc
    · rw [show L - 6 + 2 = L - 4 by omega] at hcyc; exact hno4 hcyc
    · rw [show L - 8 + 2 = L - 6 by omega] at hcyc; exact hno6 hcyc
  have hno_cross : ∀ (s : ℕ), (s = 6 ∨ s = 8 ∨ s = 10) → ∀ z : ZMod L,
      ¬ (G.Adj u (f (toFin z)) ∧ G.Adj v (f (toFin (z + (s : ZMod L))))) ∧
      ¬ (G.Adj v (f (toFin z)) ∧ G.Adj u (f (toFin (z + (s : ZMod L))))) := by
    intro s hs z
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u w v huU hwU hvU huv huw hwv
        hu_out hw_out hv_out hadj_uw hadj_wv (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4 hcyc
      · rw [show L - 10 + 4 = L - 6 by omega] at hcyc; exact hno6 hcyc
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v w u hvU hwU huU huv.symm hwv.symm huw.symm
        hv_out hw_out hu_out hadj_wv.symm hadj_uw.symm (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4 hcyc
      · rw [show L - 10 + 4 = L - 6 by omega] at hcyc; exact hno6 hcyc
  have hstep : ∀ t : ZMod L,
      7 * ((b2n (aB (t + 5)) : ℤ) + (b2n (bB (t + 5)) : ℤ)) - 4 ≤
        p2d6Phi (p2d6State (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (aB (t + 5)) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4)) (bB (t + 5))) -
        p2d6Phi (p2d6State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4))) := by
    intro t
    have ha_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3 ∨ d = 4) → !(aB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [aB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj u (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
      have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl | rfl
      · exact hno_self u huU hu_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 6 (Or.inr (Or.inl rfl)) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 8 (Or.inr (Or.inr (rfl))) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hb_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3 ∨ d = 4) → !(bB x && bB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [bB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
      have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl | rfl
      · exact hno_self v hvU hv_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 6 (Or.inr (Or.inl rfl)) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 8 (Or.inr (Or.inr (rfl))) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hab_step : ∀ (x : ZMod L) (d : ℕ), (d = 3 ∨ d = 4 ∨ d = 5) →
        !(aB x && bB (x + (d : ZMod L))) = true ∧ !(bB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      constructor
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj u (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr (Or.inl rfl)) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 10 (Or.inr (Or.inr (rfl))) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr (Or.inl rfl)) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 10 (Or.inr (Or.inr (rfl))) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
    set s := p2d6State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4))
    have ha0_le : b2n (aB t) ≤ 1 := by cases aB t <;> decide
    have ha1_le : b2n (aB (t + 1)) ≤ 1 := by cases aB (t + 1) <;> decide
    have ha2_le : b2n (aB (t + 2)) ≤ 1 := by cases aB (t + 2) <;> decide
    have ha3_le : b2n (aB (t + 3)) ≤ 1 := by cases aB (t + 3) <;> decide
    have ha4_le : b2n (aB (t + 4)) ≤ 1 := by cases aB (t + 4) <;> decide
    have hb0_le : b2n (bB t) ≤ 1 := by cases bB t <;> decide
    have hb1_le : b2n (bB (t + 1)) ≤ 1 := by cases bB (t + 1) <;> decide
    have hb2_le : b2n (bB (t + 2)) ≤ 1 := by cases bB (t + 2) <;> decide
    have hb3_le : b2n (bB (t + 3)) ≤ 1 := by cases bB (t + 3) <;> decide
    have hb4_le : b2n (bB (t + 4)) ≤ 1 := by cases bB (t + 4) <;> decide
    have hs_lt : s < 1024 := by dsimp only [s, p2d6State]; omega
    have hns_eq : ((s / 2) % 16) + 16 * b2n (aB (t + 5)) + 32 * (((s / 64) % 16) + 16 * b2n (bB (t + 5))) =
        p2d6State (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (aB (t + 5)) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4)) (bB (t + 5)) := by
      dsimp only [s, p2d6State]; omega
    rw [← hns_eq]
    refine p2d6_step_le s hs_lt (aB (t + 5)) (bB (t + 5)) ?_
    have hba0 : ((s / 1) % 2 == 1) = aB t := by dsimp only [s, p2d6State]; cases h : aB t <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba1 : ((s / 2) % 2 == 1) = aB (t + 1) := by dsimp only [s, p2d6State]; cases h : aB (t + 1) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba2 : ((s / 4) % 2 == 1) = aB (t + 2) := by dsimp only [s, p2d6State]; cases h : aB (t + 2) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba3 : ((s / 8) % 2 == 1) = aB (t + 3) := by dsimp only [s, p2d6State]; cases h : aB (t + 3) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba4 : ((s / 16) % 2 == 1) = aB (t + 4) := by dsimp only [s, p2d6State]; cases h : aB (t + 4) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb0 : ((s / 32) % 2 == 1) = bB t := by dsimp only [s, p2d6State]; cases h : bB t <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb1 : ((s / 64) % 2 == 1) = bB (t + 1) := by dsimp only [s, p2d6State]; cases h : bB (t + 1) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb2 : ((s / 128) % 2 == 1) = bB (t + 2) := by dsimp only [s, p2d6State]; cases h : bB (t + 2) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb3 : ((s / 256) % 2 == 1) = bB (t + 3) := by dsimp only [s, p2d6State]; cases h : bB (t + 3) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb4 : ((s / 512) % 2 == 1) = bB (t + 4) := by dsimp only [s, p2d6State]; cases h : bB (t + 4) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have c1 : (!(aB t && aB (t + 2))) = true := by simpa using ha_step t 2 (Or.inl rfl)
    have c2 : (!(bB t && bB (t + 2))) = true := by simpa using hb_step t 2 (Or.inl rfl)
    have c3 : (!(aB t && aB (t + 3))) = true := by simpa using ha_step t 3 (Or.inr (Or.inl rfl))
    have c4 : (!(bB t && bB (t + 3))) = true := by simpa using hb_step t 3 (Or.inr (Or.inl rfl))
    have c5 : (!(aB t && bB (t + 3))) = true := by simpa using (hab_step t 3 (Or.inl rfl)).1
    have c6 : (!(bB t && aB (t + 3))) = true := by simpa using (hab_step t 3 (Or.inl rfl)).2
    have c7 : (!(aB t && aB (t + 4))) = true := by simpa using ha_step t 4 (Or.inr (Or.inr rfl))
    have c8 : (!(bB t && bB (t + 4))) = true := by simpa using hb_step t 4 (Or.inr (Or.inr rfl))
    have c9 : (!(aB t && bB (t + 4))) = true := by simpa using (hab_step t 4 (Or.inr (Or.inl rfl))).1
    have c10 : (!(bB t && aB (t + 4))) = true := by simpa using (hab_step t 4 (Or.inr (Or.inl rfl))).2
    have c11 : (!(aB (t + 1) && aB (t + 3))) = true := by have h := ha_step (t + 1) 2 (Or.inl rfl); rw [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h; simpa using h
    have c12 : (!(bB (t + 1) && bB (t + 3))) = true := by have h := hb_step (t + 1) 2 (Or.inl rfl); rw [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h; simpa using h
    have c13 : (!(aB (t + 1) && aB (t + 4))) = true := by have h := ha_step (t + 1) 3 (Or.inr (Or.inl rfl)); rw [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c14 : (!(bB (t + 1) && bB (t + 4))) = true := by have h := hb_step (t + 1) 3 (Or.inr (Or.inl rfl)); rw [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c15 : (!(aB (t + 1) && bB (t + 4))) = true := by have h := (hab_step (t + 1) 3 (Or.inl rfl)).1; rw [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c16 : (!(bB (t + 1) && aB (t + 4))) = true := by have h := (hab_step (t + 1) 3 (Or.inl rfl)).2; rw [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c17 : (!(aB (t + 2) && aB (t + 4))) = true := by have h := ha_step (t + 2) 2 (Or.inl rfl); rw [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c18 : (!(bB (t + 2) && bB (t + 4))) = true := by have h := hb_step (t + 2) 2 (Or.inl rfl); rw [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c19 : (!(aB (t + 3) && aB (t + 5))) = true := by have h := ha_step (t + 3) 2 (Or.inl rfl); rw [show t + 3 + ((2 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c20 : (!(bB (t + 3) && bB (t + 5))) = true := by have h := hb_step (t + 3) 2 (Or.inl rfl); rw [show t + 3 + ((2 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c21 : (!(aB (t + 2) && aB (t + 5))) = true := by have h := ha_step (t + 2) 3 (Or.inr (Or.inl rfl)); rw [show t + 2 + ((3 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c22 : (!(bB (t + 2) && bB (t + 5))) = true := by have h := hb_step (t + 2) 3 (Or.inr (Or.inl rfl)); rw [show t + 2 + ((3 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c23 : (!(aB (t + 1) && aB (t + 5))) = true := by have h := ha_step (t + 1) 4 (Or.inr (Or.inr rfl)); rw [show t + 1 + ((4 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c24 : (!(bB (t + 1) && bB (t + 5))) = true := by have h := hb_step (t + 1) 4 (Or.inr (Or.inr rfl)); rw [show t + 1 + ((4 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c25 : (!(aB (t + 2) && bB (t + 5))) = true := by have h := (hab_step (t + 2) 3 (Or.inl rfl)).1; rw [show t + 2 + ((3 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c26 : (!(bB (t + 2) && aB (t + 5))) = true := by have h := (hab_step (t + 2) 3 (Or.inl rfl)).2; rw [show t + 2 + ((3 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c27 : (!(aB (t + 1) && bB (t + 5))) = true := by have h := (hab_step (t + 1) 4 (Or.inr (Or.inl rfl))).1; rw [show t + 1 + ((4 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c28 : (!(bB (t + 1) && aB (t + 5))) = true := by have h := (hab_step (t + 1) 4 (Or.inr (Or.inl rfl))).2; rw [show t + 1 + ((4 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c29 : (!(aB t && bB (t + 5))) = true := by simpa using (hab_step t 5 (Or.inr (Or.inr rfl))).1
    have c30 : (!(bB t && aB (t + 5))) = true := by simpa using (hab_step t 5 (Or.inr (Or.inr rfl))).2
    rw [hba0, hba1, hba2, hba3, hba4, hbb0, hbb1, hbb2, hbb3, hbb4]
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30]; rfl
  let Φ : ZMod L → ℤ := fun t => p2d6Phi (p2d6State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4)))
  have hsum_le : ∑ t : ZMod L, (7 * ((b2n (aB (t + 5)) : ℤ) + (b2n (bB (t + 5)) : ℤ)) - 4) ≤
      ∑ t : ZMod L, (Φ (t + 1) - Φ t) := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    have h := hstep t
    dsimp only [Φ]
    have e1 : t + 1 + 1 = t + 2 := by ring
    have e2 : t + 1 + 2 = t + 3 := by ring
    have e3 : t + 1 + 3 = t + 4 := by ring
    have e4 : t + 1 + 4 = t + 5 := by ring
    rw [e1, e2, e3, e4]; exact h
  have htele : ∑ t : ZMod L, (Φ (t + 1) - Φ t) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t : ZMod L, Φ (t + 1) = ∑ t : ZMod L, Φ t :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  have hsum_card : ∀ (z0 : V), (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 5)))))) : ℤ)) =
      (((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card : ℤ) := by
    intro z0
    have hshift : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 5)))))) : ℤ)) =
        ∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ) :=
      Fintype.sum_equiv (Equiv.addRight (5 : ZMod L)) _ _ (fun _ => rfl)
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


private def p2d8Phi (s : ℕ) : ℤ :=
  match s with
  | 24 => 1 | 32 => 1 | 48 => 2 | 65 => 1 | 67 => 1 | 134 => 1 | 140 => 1 | 193 => 1
  | 195 => 2 | 198 => 2 | 262 => 1 | 268 => 2 | 280 => 2 | 386 => 1 | 387 => 2 | 388 => 1
  | 390 => 3 | 392 => 1 | 396 => 3 | 518 => 1 | 520 => 1 | 524 => 2 | 528 => 1 | 536 => 3
  | 544 => 1 | 560 => 3 | 770 => 1 | 772 => 2 | 774 => 3 | 776 => 2 | 780 => 4 | 784 => 2
  | 792 => 4 | 1032 => 1 | 1036 => 2 | 1040 => 2 | 1048 => 3 | 1056 => 2 | 1072 => 4 | 1536 => 1
  | 1540 => 2 | 1544 => 3 | 1548 => 4 | 1552 => 3 | 1560 => 5 | 1568 => 3 | 1584 => 5 | 2048 => 1
  | 2056 => 1 | 2064 => 2 | 2072 => 3 | 2080 => 3 | 2096 => 4 | 3072 => 2 | 3080 => 3 | 3088 => 4
  | 3096 => 5 | 3104 => 4 | 3120 => 6
  | _ => 0

private def p2d8State (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 + 16 * b2n a4 + 32 * b2n a5 + 64 * b2n b0 + 128 * b2n b1 + 256 * b2n b2 + 512 * b2n b3 + 1024 * b2n b4 + 2048 * b2n b5

private def p2d8StepCheck : Bool :=
  (List.range 64).all fun hi => (List.range 64).all fun lo =>
    let s := 64 * hi + lo
    [false, true].all fun aW =>
      [false, true].all fun bW =>
        !(!(((s / 1) % 2 == 1) && ((s / 4) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 256) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 4) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 256) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 4) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 256) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 4) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 256) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 8) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 512) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 16) % 2 == 1) && aW) &&
      !(((s / 1024) % 2 == 1) && bW) &&
      !(((s / 8) % 2 == 1) && aW) &&
      !(((s / 512) % 2 == 1) && bW) &&
      !(((s / 4) % 2 == 1) && aW) &&
      !(((s / 256) % 2 == 1) && bW) &&
      !(((s / 2) % 2 == 1) && aW) &&
      !(((s / 128) % 2 == 1) && bW) &&
      !(((s / 8) % 2 == 1) && bW) &&
      !(((s / 512) % 2 == 1) && aW) &&
      !(((s / 4) % 2 == 1) && bW) &&
      !(((s / 256) % 2 == 1) && aW) &&
      !(((s / 2) % 2 == 1) && bW) &&
      !(((s / 128) % 2 == 1) && aW) &&
      !(((s / 1) % 2 == 1) && bW) &&
      !(((s / 64) % 2 == 1) && aW)) ||
        decide (2 * ((b2n aW : ℤ) + (b2n bW : ℤ)) - 1 ≤
          p2d8Phi (((s / 2) % 32) + 32 * b2n aW + 64 * (((s / 128) % 32) + 32 * b2n bW)) - p2d8Phi s)

set_option maxHeartbeats 800000 in
private lemma p2d8StepCheck_ok : p2d8StepCheck = true := by decide

private lemma p2d8_step_le (s : ℕ) (hs : s < 4096) (aW bW : Bool)
    (hvalid : (!(((s / 1) % 2 == 1) && ((s / 4) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 256) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 1) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 64) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 8) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 512) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 2) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 128) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 4) % 2 == 1) && ((s / 16) % 2 == 1)) &&
      !(((s / 256) % 2 == 1) && ((s / 1024) % 2 == 1)) &&
      !(((s / 4) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 256) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 4) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 256) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 8) % 2 == 1) && ((s / 32) % 2 == 1)) &&
      !(((s / 512) % 2 == 1) && ((s / 2048) % 2 == 1)) &&
      !(((s / 16) % 2 == 1) && aW) &&
      !(((s / 1024) % 2 == 1) && bW) &&
      !(((s / 8) % 2 == 1) && aW) &&
      !(((s / 512) % 2 == 1) && bW) &&
      !(((s / 4) % 2 == 1) && aW) &&
      !(((s / 256) % 2 == 1) && bW) &&
      !(((s / 2) % 2 == 1) && aW) &&
      !(((s / 128) % 2 == 1) && bW) &&
      !(((s / 8) % 2 == 1) && bW) &&
      !(((s / 512) % 2 == 1) && aW) &&
      !(((s / 4) % 2 == 1) && bW) &&
      !(((s / 256) % 2 == 1) && aW) &&
      !(((s / 2) % 2 == 1) && bW) &&
      !(((s / 128) % 2 == 1) && aW) &&
      !(((s / 1) % 2 == 1) && bW) &&
      !(((s / 64) % 2 == 1) && aW)) = true) :
    2 * ((b2n aW : ℤ) + (b2n bW : ℤ)) - 1 ≤
      p2d8Phi (((s / 2) % 32) + 32 * b2n aW + 64 * (((s / 128) % 32) + 32 * b2n bW)) - p2d8Phi s := by
  have h := p2d8StepCheck_ok
  unfold p2d8StepCheck at h
  simp only [List.all_eq_true, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  have h1 := h (s / 64) (by omega) (s % 64) (by omega) aW (by cases aW <;> simp) bW (by cases bW <;> simp)
  rw [show 64 * (s / 64) + s % 64 = s by omega] at h1
  rcases h1 with hbad | hok
  · rw [hvalid] at hbad; exact absurd hbad (by decide)
  · exact hok

set_option maxHeartbeats 800000 in
theorem thm_p2_d8_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 15 ≤ L) (hL_odd : Odd L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4 : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (hno6 : ¬ (cycleGraph (L - 6) ⊑ G.induce U))
    (hno8 : ¬ (cycleGraph (L - 8) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    2 * (A.card + B.card) ≤ 1 * L := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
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
      (s = 4 ∨ s = 6 ∨ s = 8 ∨ s = 10) → ∀ z : ZMod L, ¬ (G.Adj z0 (f (toFin z)) ∧ G.Adj z0 (f (toFin (z + (s : ZMod L))))) := by
    intro z0 hzU hzo s hs z ⟨h1, h2⟩
    rw [htoFin_add] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hzo (toFin z) s (by omega) (by omega) h1 h2
    rcases hs with rfl | rfl | rfl | rfl
    · rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno2 hcyc
    · rw [show L - 6 + 2 = L - 4 by omega] at hcyc; exact hno4 hcyc
    · rw [show L - 8 + 2 = L - 6 by omega] at hcyc; exact hno6 hcyc
    · rw [show L - 10 + 2 = L - 8 by omega] at hcyc; exact hno8 hcyc
  have hno_cross : ∀ (s : ℕ), (s = 6 ∨ s = 8 ∨ s = 10 ∨ s = 12) → ∀ z : ZMod L,
      ¬ (G.Adj u (f (toFin z)) ∧ G.Adj v (f (toFin (z + (s : ZMod L))))) ∧
      ¬ (G.Adj v (f (toFin z)) ∧ G.Adj u (f (toFin (z + (s : ZMod L))))) := by
    intro s hs z
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u w v huU hwU hvU huv huw hwv
        hu_out hw_out hv_out hadj_uw hadj_wv (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl | rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4 hcyc
      · rw [show L - 10 + 4 = L - 6 by omega] at hcyc; exact hno6 hcyc
      · rw [show L - 12 + 4 = L - 8 by omega] at hcyc; exact hno8 hcyc
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v w u hvU hwU huU huv.symm hwv.symm huw.symm
        hv_out hw_out hu_out hadj_wv.symm hadj_uw.symm (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl | rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4 hcyc
      · rw [show L - 10 + 4 = L - 6 by omega] at hcyc; exact hno6 hcyc
      · rw [show L - 12 + 4 = L - 8 by omega] at hcyc; exact hno8 hcyc
  have hstep : ∀ t : ZMod L,
      2 * ((b2n (aB (t + 6)) : ℤ) + (b2n (bB (t + 6)) : ℤ)) - 1 ≤
        p2d8Phi (p2d8State (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (aB (t + 5)) (aB (t + 6)) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4)) (bB (t + 5)) (bB (t + 6))) -
        p2d8Phi (p2d8State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (aB (t + 5)) (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4)) (bB (t + 5))) := by
    intro t
    have ha_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) → !(aB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [aB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj u (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
      have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl | rfl | rfl
      · exact hno_self u huU hu_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 6 (Or.inr (Or.inl rfl)) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 8 (Or.inr (Or.inr (Or.inl rfl))) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 10 (Or.inr (Or.inr (Or.inr (rfl)))) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hb_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) → !(bB x && bB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [bB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
      have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl | rfl | rfl
      · exact hno_self v hvU hv_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 6 (Or.inr (Or.inl rfl)) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 8 (Or.inr (Or.inr (Or.inl rfl))) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 10 (Or.inr (Or.inr (Or.inr (rfl)))) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hab_step : ∀ (x : ZMod L) (d : ℕ), (d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) →
        !(aB x && bB (x + (d : ZMod L))) = true ∧ !(bB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      constructor
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj u (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl | rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr (Or.inl rfl)) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 10 (Or.inr (Or.inr (Or.inl rfl))) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 12 (Or.inr (Or.inr (Or.inr (rfl)))) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl | rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr (Or.inl rfl)) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 10 (Or.inr (Or.inr (Or.inl rfl))) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 12 (Or.inr (Or.inr (Or.inr (rfl)))) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
    set s := p2d8State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (aB (t + 5)) (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4)) (bB (t + 5))
    have ha0_le : b2n (aB t) ≤ 1 := by cases aB t <;> decide
    have ha1_le : b2n (aB (t + 1)) ≤ 1 := by cases aB (t + 1) <;> decide
    have ha2_le : b2n (aB (t + 2)) ≤ 1 := by cases aB (t + 2) <;> decide
    have ha3_le : b2n (aB (t + 3)) ≤ 1 := by cases aB (t + 3) <;> decide
    have ha4_le : b2n (aB (t + 4)) ≤ 1 := by cases aB (t + 4) <;> decide
    have ha5_le : b2n (aB (t + 5)) ≤ 1 := by cases aB (t + 5) <;> decide
    have hb0_le : b2n (bB t) ≤ 1 := by cases bB t <;> decide
    have hb1_le : b2n (bB (t + 1)) ≤ 1 := by cases bB (t + 1) <;> decide
    have hb2_le : b2n (bB (t + 2)) ≤ 1 := by cases bB (t + 2) <;> decide
    have hb3_le : b2n (bB (t + 3)) ≤ 1 := by cases bB (t + 3) <;> decide
    have hb4_le : b2n (bB (t + 4)) ≤ 1 := by cases bB (t + 4) <;> decide
    have hb5_le : b2n (bB (t + 5)) ≤ 1 := by cases bB (t + 5) <;> decide
    have hs_lt : s < 4096 := by dsimp only [s, p2d8State]; omega
    have hns_eq : ((s / 2) % 32) + 32 * b2n (aB (t + 6)) + 64 * (((s / 128) % 32) + 32 * b2n (bB (t + 6))) =
        p2d8State (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (aB (t + 5)) (aB (t + 6)) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4)) (bB (t + 5)) (bB (t + 6)) := by
      dsimp only [s, p2d8State]; omega
    rw [← hns_eq]
    refine p2d8_step_le s hs_lt (aB (t + 6)) (bB (t + 6)) ?_
    have hba0 : ((s / 1) % 2 == 1) = aB t := by dsimp only [s, p2d8State]; cases h : aB t <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba1 : ((s / 2) % 2 == 1) = aB (t + 1) := by dsimp only [s, p2d8State]; cases h : aB (t + 1) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba2 : ((s / 4) % 2 == 1) = aB (t + 2) := by dsimp only [s, p2d8State]; cases h : aB (t + 2) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba3 : ((s / 8) % 2 == 1) = aB (t + 3) := by dsimp only [s, p2d8State]; cases h : aB (t + 3) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba4 : ((s / 16) % 2 == 1) = aB (t + 4) := by dsimp only [s, p2d8State]; cases h : aB (t + 4) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hba5 : ((s / 32) % 2 == 1) = aB (t + 5) := by dsimp only [s, p2d8State]; cases h : aB (t + 5) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb0 : ((s / 64) % 2 == 1) = bB t := by dsimp only [s, p2d8State]; cases h : bB t <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb1 : ((s / 128) % 2 == 1) = bB (t + 1) := by dsimp only [s, p2d8State]; cases h : bB (t + 1) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb2 : ((s / 256) % 2 == 1) = bB (t + 2) := by dsimp only [s, p2d8State]; cases h : bB (t + 2) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb3 : ((s / 512) % 2 == 1) = bB (t + 3) := by dsimp only [s, p2d8State]; cases h : bB (t + 3) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb4 : ((s / 1024) % 2 == 1) = bB (t + 4) := by dsimp only [s, p2d8State]; cases h : bB (t + 4) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have hbb5 : ((s / 2048) % 2 == 1) = bB (t + 5) := by dsimp only [s, p2d8State]; cases h : bB (t + 5) <;> simp only [h, b2n_true, b2n_false, beq_iff_eq, beq_eq_false_iff_ne] <;> omega
    have c1 : (!(aB t && aB (t + 2))) = true := by simpa using ha_step t 2 (Or.inl rfl)
    have c2 : (!(bB t && bB (t + 2))) = true := by simpa using hb_step t 2 (Or.inl rfl)
    have c3 : (!(aB t && aB (t + 3))) = true := by simpa using ha_step t 3 (Or.inr (Or.inl rfl))
    have c4 : (!(bB t && bB (t + 3))) = true := by simpa using hb_step t 3 (Or.inr (Or.inl rfl))
    have c5 : (!(aB t && bB (t + 3))) = true := by simpa using (hab_step t 3 (Or.inl rfl)).1
    have c6 : (!(bB t && aB (t + 3))) = true := by simpa using (hab_step t 3 (Or.inl rfl)).2
    have c7 : (!(aB t && aB (t + 4))) = true := by simpa using ha_step t 4 (Or.inr (Or.inr (Or.inl rfl)))
    have c8 : (!(bB t && bB (t + 4))) = true := by simpa using hb_step t 4 (Or.inr (Or.inr (Or.inl rfl)))
    have c9 : (!(aB t && bB (t + 4))) = true := by simpa using (hab_step t 4 (Or.inr (Or.inl rfl))).1
    have c10 : (!(bB t && aB (t + 4))) = true := by simpa using (hab_step t 4 (Or.inr (Or.inl rfl))).2
    have c11 : (!(aB t && aB (t + 5))) = true := by simpa using ha_step t 5 (Or.inr (Or.inr (Or.inr rfl)))
    have c12 : (!(bB t && bB (t + 5))) = true := by simpa using hb_step t 5 (Or.inr (Or.inr (Or.inr rfl)))
    have c13 : (!(aB t && bB (t + 5))) = true := by simpa using (hab_step t 5 (Or.inr (Or.inr (Or.inl rfl)))).1
    have c14 : (!(bB t && aB (t + 5))) = true := by simpa using (hab_step t 5 (Or.inr (Or.inr (Or.inl rfl)))).2
    have c15 : (!(aB (t + 1) && aB (t + 3))) = true := by have h := ha_step (t + 1) 2 (Or.inl rfl); rw [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h; simpa using h
    have c16 : (!(bB (t + 1) && bB (t + 3))) = true := by have h := hb_step (t + 1) 2 (Or.inl rfl); rw [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h; simpa using h
    have c17 : (!(aB (t + 1) && aB (t + 4))) = true := by have h := ha_step (t + 1) 3 (Or.inr (Or.inl rfl)); rw [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c18 : (!(bB (t + 1) && bB (t + 4))) = true := by have h := hb_step (t + 1) 3 (Or.inr (Or.inl rfl)); rw [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c19 : (!(aB (t + 1) && bB (t + 4))) = true := by have h := (hab_step (t + 1) 3 (Or.inl rfl)).1; rw [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c20 : (!(bB (t + 1) && aB (t + 4))) = true := by have h := (hab_step (t + 1) 3 (Or.inl rfl)).2; rw [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c21 : (!(aB (t + 1) && aB (t + 5))) = true := by have h := ha_step (t + 1) 4 (Or.inr (Or.inr (Or.inl rfl))); rw [show t + 1 + ((4 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c22 : (!(bB (t + 1) && bB (t + 5))) = true := by have h := hb_step (t + 1) 4 (Or.inr (Or.inr (Or.inl rfl))); rw [show t + 1 + ((4 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c23 : (!(aB (t + 1) && bB (t + 5))) = true := by have h := (hab_step (t + 1) 4 (Or.inr (Or.inl rfl))).1; rw [show t + 1 + ((4 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c24 : (!(bB (t + 1) && aB (t + 5))) = true := by have h := (hab_step (t + 1) 4 (Or.inr (Or.inl rfl))).2; rw [show t + 1 + ((4 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c25 : (!(aB (t + 2) && aB (t + 4))) = true := by have h := ha_step (t + 2) 2 (Or.inl rfl); rw [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c26 : (!(bB (t + 2) && bB (t + 4))) = true := by have h := hb_step (t + 2) 2 (Or.inl rfl); rw [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h; simpa using h
    have c27 : (!(aB (t + 2) && aB (t + 5))) = true := by have h := ha_step (t + 2) 3 (Or.inr (Or.inl rfl)); rw [show t + 2 + ((3 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c28 : (!(bB (t + 2) && bB (t + 5))) = true := by have h := hb_step (t + 2) 3 (Or.inr (Or.inl rfl)); rw [show t + 2 + ((3 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c29 : (!(aB (t + 2) && bB (t + 5))) = true := by have h := (hab_step (t + 2) 3 (Or.inl rfl)).1; rw [show t + 2 + ((3 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c30 : (!(bB (t + 2) && aB (t + 5))) = true := by have h := (hab_step (t + 2) 3 (Or.inl rfl)).2; rw [show t + 2 + ((3 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c31 : (!(aB (t + 3) && aB (t + 5))) = true := by have h := ha_step (t + 3) 2 (Or.inl rfl); rw [show t + 3 + ((2 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c32 : (!(bB (t + 3) && bB (t + 5))) = true := by have h := hb_step (t + 3) 2 (Or.inl rfl); rw [show t + 3 + ((2 : ℕ) : ZMod L) = t + 5 by push_cast; ring] at h; simpa using h
    have c33 : (!(aB (t + 4) && aB (t + 6))) = true := by have h := ha_step (t + 4) 2 (Or.inl rfl); rw [show t + 4 + ((2 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c34 : (!(bB (t + 4) && bB (t + 6))) = true := by have h := hb_step (t + 4) 2 (Or.inl rfl); rw [show t + 4 + ((2 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c35 : (!(aB (t + 3) && aB (t + 6))) = true := by have h := ha_step (t + 3) 3 (Or.inr (Or.inl rfl)); rw [show t + 3 + ((3 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c36 : (!(bB (t + 3) && bB (t + 6))) = true := by have h := hb_step (t + 3) 3 (Or.inr (Or.inl rfl)); rw [show t + 3 + ((3 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c37 : (!(aB (t + 2) && aB (t + 6))) = true := by have h := ha_step (t + 2) 4 (Or.inr (Or.inr (Or.inl rfl))); rw [show t + 2 + ((4 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c38 : (!(bB (t + 2) && bB (t + 6))) = true := by have h := hb_step (t + 2) 4 (Or.inr (Or.inr (Or.inl rfl))); rw [show t + 2 + ((4 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c39 : (!(aB (t + 1) && aB (t + 6))) = true := by have h := ha_step (t + 1) 5 (Or.inr (Or.inr (Or.inr rfl))); rw [show t + 1 + ((5 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c40 : (!(bB (t + 1) && bB (t + 6))) = true := by have h := hb_step (t + 1) 5 (Or.inr (Or.inr (Or.inr rfl))); rw [show t + 1 + ((5 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c41 : (!(aB (t + 3) && bB (t + 6))) = true := by have h := (hab_step (t + 3) 3 (Or.inl rfl)).1; rw [show t + 3 + ((3 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c42 : (!(bB (t + 3) && aB (t + 6))) = true := by have h := (hab_step (t + 3) 3 (Or.inl rfl)).2; rw [show t + 3 + ((3 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c43 : (!(aB (t + 2) && bB (t + 6))) = true := by have h := (hab_step (t + 2) 4 (Or.inr (Or.inl rfl))).1; rw [show t + 2 + ((4 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c44 : (!(bB (t + 2) && aB (t + 6))) = true := by have h := (hab_step (t + 2) 4 (Or.inr (Or.inl rfl))).2; rw [show t + 2 + ((4 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c45 : (!(aB (t + 1) && bB (t + 6))) = true := by have h := (hab_step (t + 1) 5 (Or.inr (Or.inr (Or.inl rfl)))).1; rw [show t + 1 + ((5 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c46 : (!(bB (t + 1) && aB (t + 6))) = true := by have h := (hab_step (t + 1) 5 (Or.inr (Or.inr (Or.inl rfl)))).2; rw [show t + 1 + ((5 : ℕ) : ZMod L) = t + 6 by push_cast; ring] at h; simpa using h
    have c47 : (!(aB t && bB (t + 6))) = true := by simpa using (hab_step t 6 (Or.inr (Or.inr (Or.inr rfl)))).1
    have c48 : (!(bB t && aB (t + 6))) = true := by simpa using (hab_step t 6 (Or.inr (Or.inr (Or.inr rfl)))).2
    rw [hba0, hba1, hba2, hba3, hba4, hba5, hbb0, hbb1, hbb2, hbb3, hbb4, hbb5]
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48]; rfl
  let Φ : ZMod L → ℤ := fun t => p2d8Phi (p2d8State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4)) (aB (t + 5)) (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4)) (bB (t + 5)))
  have hsum_le : ∑ t : ZMod L, (2 * ((b2n (aB (t + 6)) : ℤ) + (b2n (bB (t + 6)) : ℤ)) - 1) ≤
      ∑ t : ZMod L, (Φ (t + 1) - Φ t) := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    have h := hstep t
    dsimp only [Φ]
    have e1 : t + 1 + 1 = t + 2 := by ring
    have e2 : t + 1 + 2 = t + 3 := by ring
    have e3 : t + 1 + 3 = t + 4 := by ring
    have e4 : t + 1 + 4 = t + 5 := by ring
    have e5 : t + 1 + 5 = t + 6 := by ring
    rw [e1, e2, e3, e4, e5]; exact h
  have htele : ∑ t : ZMod L, (Φ (t + 1) - Φ t) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t : ZMod L, Φ (t + 1) = ∑ t : ZMod L, Φ t :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  have hsum_card : ∀ (z0 : V), (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 6)))))) : ℤ)) =
      (((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card : ℤ) := by
    intro z0
    have hshift : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 6)))))) : ℤ)) =
        ∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ) :=
      Fintype.sum_equiv (Equiv.addRight (6 : ZMod L)) _ _ (fun _ => rfl)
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

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro m L1 L2 _ _ G _ f1 f2 hL1 hL12 hL2_hi ho1 ho2 hd hf1 hf2 hno
    dsimp only
    refine ⟨fun heq => ?_, fun hg2 => ?_, fun hg4 => ?_, fun hg6 => ?_, ?_⟩
    · subst heq
      exact OddSharpOO.equal_oo_bound hL1 ho1 f1.injective f2.injective hd hf1 hf2 hno
    · subst hg2
      exact OddSharpOO.gap2_oo_bound hL1 ho1 f1.injective f2.injective hd hf1 hf2 hno
    · subst hg4
      exact OddSharpOO.gap4_oo_bound hL1 ho1 f1.injective f2.injective hd hf1 hf2 hno
    · subst hg6
      exact OddSharpOO.gap6_oo_bound hL1 ho1 f1.injective f2.injective hd hf1 hf2 hno
    · exact OddSharpOO.four_clique_oo_bound hL1 hL12 hL2_hi ho1 ho2 f1.injective f2.injective hd hf1 hf2 hno
  · intro m L _ G _ U f hL ho hfU hcyc hno2 hno4 hno6 u w v huU hwU hvU huv huw hwv huo hwo hvo huwA hwvA
    dsimp only
    refine ⟨?_, fun hno8 => ?_⟩
    · exact OddCycleLibC1.thm_p2_d6_bound (by omega) ho f hfU hcyc hno2 hno4 hno6 u w v huU hwU hvU huv huw hwv huo hwo hvo huwA hwvA
    · simpa using OddCycleLibC1.thm_p2_d8_bound (by omega) ho f hfU hcyc hno2 hno4 hno6 hno8 u w v huU hwU hvU huv huw hwv huo hwo hvo huwA hwvA
