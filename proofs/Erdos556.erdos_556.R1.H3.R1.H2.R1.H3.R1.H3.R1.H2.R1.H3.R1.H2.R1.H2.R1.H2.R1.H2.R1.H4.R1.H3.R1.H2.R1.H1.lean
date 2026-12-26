import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2.R1.H1` (`EdgeCapProp`: `e(C1) + e(C2) + cr(C1, C2)` for `11 <= n <= 39` odd)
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


/-! ### Sharp Small-`L` Equal-Length O-O Bounds (`L ∈ {13, 15, 17, 19, 21}`) -/

private def eqOOCap (v : ℕ) : ℕ :=
  if v = 0 then 0 else if v = 1 then 3 else 2 * v + 1

private def eqOORemBound (cap_c0 : ℕ) (z : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | pos, fuel + 1 =>
    if z pos then eqOORemBound cap_c0 z (pos + 1) fuel
    else cap_c0 + eqOORemBound cap_c0 (fun k => z k || k == pos + 2) (pos + 1) fuel

private def eqOOKills (L pos v k : ℕ) : Bool :=
  (List.range (v - 1)).any (fun j =>
    let r := j + 2
    k == (pos + r) % L || k == (pos + L - r) % L)

private def eqOOHasConf (L pos v : ℕ) (nz : ℕ → Bool) : Bool :=
  (List.range (v - 1)).any (fun j =>
    let r := j + 2
    nz ((pos + r) % L) || nz ((pos + L - r) % L))

private def btEqOO (L target c0 : ℕ) : ℕ → ℕ → (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool
  | _, 0, _, _, cur => decide (cur ≤ target)
  | pos, fuel + 1, z, nz, cur =>
    if cur + eqOORemBound (eqOOCap c0) z pos (fuel + 1) ≤ target then true
    else if z pos then btEqOO L target c0 (pos + 1) fuel z nz cur
    else
      (List.range (c0 + 1)).all (fun v =>
        if v == 0 then btEqOO L target c0 (pos + 1) fuel z nz cur
        else if v == 1 then
          btEqOO L target c0 (pos + 1) fuel z (fun k => nz k || k == pos) (cur + 3)
        else if eqOOHasConf L pos v nz then true
        else
          btEqOO L target c0 (pos + 1) fuel
            (fun k => z k || eqOOKills L pos v k)
            (fun k => nz k || k == pos)
            (cur + eqOOCap v))

private def checkEqOOSmall (L target c0_min : ℕ) : Bool :=
  (List.range ((L - 1) / 2 + 1 - c0_min)).all (fun i =>
    let c0 := c0_min + i
    btEqOO L target c0 1 (L - 1) (eqOOKills L 0 c0) (fun k => k == 0) (eqOOCap c0))

private lemma eqOORemBound_sound {L : ℕ} [NeZero L] (hL : 5 ≤ L)
    (x : Fin L → ℕ) (cap_c0 : ℕ)
    (hmax : ∀ i : Fin L, x i ≤ cap_c0)
    (hpair : ∀ i : Fin L, x i + x (i + ⟨2, by omega⟩) ≤ cap_c0) :
    ∀ (fuel pos : ℕ) (z : ℕ → Bool), pos + fuel = L →
      ∑ k ∈ (Finset.Ico pos (pos + fuel)).filter (fun k => !z k),
        (if hk : k < L then x ⟨k, hk⟩ else 0) ≤
      eqOORemBound cap_c0 z pos fuel := by
  intro fuel; induction fuel with
  | zero => intro pos z _; simp [eqOORemBound]
  | succ fuel ih =>
    intro pos z hlen
    dsimp only [eqOORemBound]
    have hpos_lt : pos < L := by omega
    have hIco : Finset.Ico pos (pos + (fuel + 1)) = insert pos (Finset.Ico (pos + 1) (pos + 1 + fuel)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_mem : pos ∉ Finset.Ico (pos + 1) (pos + 1 + fuel) := by
      simp only [Finset.mem_Ico]; omega
    by_cases hz : z pos = true
    · rw [if_pos hz]
      have hfilt : (Finset.Ico pos (pos + (fuel + 1))).filter (fun k => !z k) =
          (Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !z k) := by
        rw [hIco, Finset.filter_insert]; simp [hz]
      rw [hfilt]; exact ih (pos + 1) z (by omega)
    · have hzf : z pos = false := Bool.eq_false_iff.mpr hz
      rw [if_neg hz]
      have hfilt1 : (Finset.Ico pos (pos + (fuel + 1))).filter (fun k => !z k) =
          insert pos ((Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !z k)) := by
        rw [hIco, Finset.filter_insert]; simp [hzf]
      have hpos_not_f : pos ∉ (Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !z k) := by
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfilt1, Finset.sum_insert hpos_not_f, dif_pos hpos_lt]
      have hih := ih (pos + 1) (fun k => z k || k == pos + 2) (by omega)
      by_cases hp2 : pos + 2 < L ∧ z (pos + 2) = false
      · have hp2_mem : pos + 2 ∈ (Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !z k) := by
          simp only [Finset.mem_filter, Finset.mem_Ico, hp2.2, Bool.not_false, and_true]; omega
        have hsplit2 : (Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !z k) =
            insert (pos + 2) ((Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !(z k || k == pos + 2))) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Ico, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
          constructor
          · rintro ⟨⟨h1, h2⟩, hzk⟩
            by_cases hk2 : k = pos + 2
            · exact Or.inl hk2
            · exact Or.inr ⟨⟨h1, h2⟩, hzk, hk2⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hzk, _⟩)
            · exact ⟨⟨by omega, by omega⟩, hp2.2⟩
            · exact ⟨⟨h1, h2⟩, hzk⟩
        have hp2_not : pos + 2 ∉ (Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !(z k || k == pos + 2)) := by
          simp
        rw [hsplit2, Finset.sum_insert hp2_not, dif_pos hp2.1]
        have hadd_eq : (⟨pos, hpos_lt⟩ : Fin L) + ⟨2, by omega⟩ = ⟨pos + 2, hp2.1⟩ := by
          apply Fin.ext; rw [Fin.val_add]; exact Nat.mod_eq_of_lt hp2.1
        have hp := hpair ⟨pos, hpos_lt⟩; rw [hadd_eq] at hp
        omega
      · have heq_f : (Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !z k) =
            (Finset.Ico (pos + 1) (pos + 1 + fuel)).filter (fun k => !(z k || k == pos + 2)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
          constructor
          · rintro ⟨⟨h1, h2⟩, hzk⟩
            refine ⟨⟨h1, h2⟩, hzk, fun hk2 => hp2 ⟨by omega, hk2 ▸ hzk⟩⟩
          · rintro ⟨h12, hzk, _⟩; exact ⟨h12, hzk⟩
        rw [heq_f]
        have hm := hmax ⟨pos, hpos_lt⟩
        omega

private lemma btEqOO_sound {L target c0 : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    (x : Fin L → ℕ) (hx_le : ∀ i, x i ≤ L)
    (hpiv : ∀ i j : Fin L, ∀ r : ℕ, 2 ≤ r → r ≤ (L - 1) / 2 →
      ((i - j).val = r ∨ (j - i).val = r) → 2 * r ≤ x i → x j = 0)
    (hc0_lo : 3 ≤ c0) (hc0_hi : c0 ≤ (L - 1) / 2)
    (hmax : ∀ i : Fin L, x i ≤ eqOOCap c0)
    (hb0 : 2 * c0 ≤ x ⟨0, by omega⟩)
    (hbt : btEqOO L target c0 1 (L - 1) (eqOOKills L 0 c0) (fun k => k == 0) (eqOOCap c0) = true) :
    ∑ i : Fin L, x i ≤ target := by
  have hLodd : L % 2 = 1 := by rcases hodd with ⟨m, rfl⟩; omega
  have hcap_ge7 : 7 ≤ eqOOCap c0 := by unfold eqOOCap; split_ifs <;> omega
  have hpair : ∀ i : Fin L, x i + x (i + ⟨2, by omega⟩) ≤ eqOOCap c0 := by
    intro i
    by_cases h1 : 4 ≤ x i
    · have h0 := hpiv i (i + ⟨2, by omega⟩) 2 (le_refl 2) (by omega)
        (Or.inr (by rw [add_sub_cancel_left])) h1
      have := hmax i; omega
    · by_cases h2 : 4 ≤ x (i + ⟨2, by omega⟩)
      · have h0 := hpiv (i + ⟨2, by omega⟩) i 2 (le_refl 2) (by omega)
          (Or.inl (by rw [add_sub_cancel_left])) h2
        have := hmax (i + ⟨2, by omega⟩); omega
      · omega
  have hkills : ∀ (pos v : ℕ) (hpos : pos < L) (hv1 : 2 ≤ v) (hv2 : v ≤ (L - 1) / 2),
      2 * v ≤ x ⟨pos, hpos⟩ →
      ∀ (k : ℕ) (hk : k < L), eqOOKills L pos v k = true → x ⟨k, hk⟩ = 0 := by
    intro pos v hpos hv1 hv2 hxv k hk heq
    unfold eqOOKills at heq
    rw [List.any_eq_true] at heq
    obtain ⟨j, hj, hdisj⟩ := heq
    rw [List.mem_range] at hj
    set r := j + 2
    have hr1 : 2 ≤ r := by omega
    have hr2 : r ≤ v := by omega
    have hr_lt : r < L := by omega
    simp only [Bool.or_eq_true, beq_iff_eq] at hdisj
    rcases hdisj with hk1 | hk2
    · have hsub : ((⟨k, hk⟩ : Fin L) - ⟨pos, hpos⟩).val = r := by
        have hkeq : (⟨k, hk⟩ : Fin L) = ⟨pos, hpos⟩ + ⟨r, hr_lt⟩ := by
          apply Fin.ext; rw [Fin.val_add]; exact hk1
        rw [hkeq, add_sub_cancel_left]
      exact hpiv ⟨pos, hpos⟩ ⟨k, hk⟩ r hr1 (le_trans hr2 hv2) (Or.inr hsub) (by omega)
    · have hsub : ((⟨pos, hpos⟩ : Fin L) - ⟨k, hk⟩).val = r := by
        have hkeq : (⟨k, hk⟩ : Fin L) + ⟨r, hr_lt⟩ = ⟨pos, hpos⟩ := by
          apply Fin.ext; rw [Fin.val_add]; dsimp only
          rw [hk2, Nat.mod_add_mod, show pos + L - r + r = pos + L by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hpos
        rw [← hkeq, add_sub_cancel_left]
      exact hpiv ⟨pos, hpos⟩ ⟨k, hk⟩ r hr1 (le_trans hr2 hv2) (Or.inl hsub) (by omega)
  have hmain : ∀ (fuel pos : ℕ) (z nz : ℕ → Bool) (cur : ℕ),
      pos + fuel = L →
      (∑ k ∈ Finset.range pos, if hk : k < L then x ⟨k, hk⟩ else 0) ≤ cur →
      (∀ k (hk : k < L), z k = true → x ⟨k, hk⟩ = 0) →
      (∀ k (hk : k < L), nz k = true → 0 < x ⟨k, hk⟩) →
      btEqOO L target c0 pos fuel z nz cur = true →
      ∑ k ∈ Finset.range L, (if hk : k < L then x ⟨k, hk⟩ else 0) ≤ target := by
    intro fuel; induction fuel with
    | zero =>
      intro pos z nz cur hlen hcur _ _ hbt'
      have hpe : pos = L := by omega
      subst hpe
      dsimp only [btEqOO] at hbt'
      have hle := of_decide_eq_true hbt'
      omega
    | succ fuel ih =>
      intro pos z nz cur hlen hcur hz_ok hnz_ok hbt'
      have hpos_lt : pos < L := by omega
      unfold btEqOO at hbt'
      by_cases hpr : cur + eqOORemBound (eqOOCap c0) z pos (fuel + 1) ≤ target
      · have hsplit : ∑ k ∈ Finset.range L, (if hk : k < L then x ⟨k, hk⟩ else 0) =
            (∑ k ∈ Finset.range pos, if hk : k < L then x ⟨k, hk⟩ else 0) +
            ∑ k ∈ Finset.Ico pos (pos + (fuel + 1)), (if hk : k < L then x ⟨k, hk⟩ else 0) := by
          rw [show pos + (fuel + 1) = L by omega]
          exact (Finset.sum_range_add_sum_Ico _ (by omega)).symm
        have hrem_eq : ∑ k ∈ Finset.Ico pos (pos + (fuel + 1)), (if hk : k < L then x ⟨k, hk⟩ else 0) =
            ∑ k ∈ (Finset.Ico pos (pos + (fuel + 1))).filter (fun k => !z k), (if hk : k < L then x ⟨k, hk⟩ else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hnot => ?_)
          have hlt : k < L := by have := Finset.mem_Ico.mp hk; omega
          have hzk : z k = true := by
            by_contra hzf; exact hnot (Finset.mem_filter.mpr ⟨hk, by simp [Bool.eq_false_iff.mpr hzf]⟩)
          rw [dif_pos hlt]; exact hz_ok k hlt hzk
        have hrb := eqOORemBound_sound (by omega) x (eqOOCap c0) hmax hpair (fuel + 1) pos z hlen
        omega
      · rw [if_neg hpr] at hbt'
        have hsum_step : ∑ k ∈ Finset.range (pos + 1), (if hk : k < L then x ⟨k, hk⟩ else 0) =
            (∑ k ∈ Finset.range pos, if hk : k < L then x ⟨k, hk⟩ else 0) + x ⟨pos, hpos_lt⟩ := by
          rw [Finset.sum_range_succ, dif_pos hpos_lt]
        by_cases hzp : z pos = true
        · rw [if_pos hzp] at hbt'
          have hx0 : x ⟨pos, hpos_lt⟩ = 0 := hz_ok pos hpos_lt hzp
          exact ih (pos + 1) z nz cur (by omega) (by rw [hsum_step, hx0]; omega) hz_ok hnz_ok hbt'
        · rw [if_neg hzp] at hbt'
          let v : ℕ := if x ⟨pos, hpos_lt⟩ = 0 then 0 else if x ⟨pos, hpos_lt⟩ ≤ 3 then 1 else min ((L - 1) / 2) (x ⟨pos, hpos_lt⟩ / 2)
          have hv_le : v ≤ c0 := by
            have hm := hmax ⟨pos, hpos_lt⟩
            unfold eqOOCap at hm
            dsimp only [v]; split_ifs at hm ⊢ <;> omega
          have hxv_cap : x ⟨pos, hpos_lt⟩ ≤ eqOOCap v := by
            have hxl := hx_le ⟨pos, hpos_lt⟩
            by_cases hx0 : x ⟨pos, hpos_lt⟩ = 0
            · omega
            · by_cases hx3 : x ⟨pos, hpos_lt⟩ ≤ 3
              · have hv1 : v = 1 := by simp only [v, if_neg hx0, if_pos hx3]
                have hc1 : eqOOCap 1 = 3 := rfl
                rw [hv1, hc1]; exact hx3
              · have hmin : min ((L - 1) / 2) (x ⟨pos, hpos_lt⟩ / 2) = x ⟨pos, hpos_lt⟩ / 2 :=
                  min_eq_right (by omega)
                have hvm : v = x ⟨pos, hpos_lt⟩ / 2 := by simp only [v, if_neg hx0, if_neg hx3, hmin]
                rw [hvm]; unfold eqOOCap
                rw [if_neg (by omega), if_neg (by omega)]; omega
          have hv_ok := List.all_eq_true.mp hbt' v (List.mem_range.mpr (by omega))
          by_cases hv0 : v = 0
          · have hbe : (v == 0) = true := beq_iff_eq.mpr hv0
            rw [if_pos hbe] at hv_ok
            have hx0 : x ⟨pos, hpos_lt⟩ = 0 := by
              have hc0 : eqOOCap 0 = 0 := rfl
              rw [hv0, hc0] at hxv_cap; omega
            exact ih (pos + 1) z nz cur (by omega) (by rw [hsum_step, hx0, Nat.add_zero]; exact hcur) hz_ok hnz_ok hv_ok
          · have hbe0 : (v == 0) = false := beq_eq_false_iff_ne.mpr hv0
            rw [if_neg (by simp [hbe0])] at hv_ok
            have hx_pos : 0 < x ⟨pos, hpos_lt⟩ := by
              by_contra h0; push Not at h0
              have : x ⟨pos, hpos_lt⟩ = 0 := by omega
              exact hv0 (by dsimp only [v]; rw [if_pos this])
            by_cases hv1 : v = 1
            · have hbe1 : (v == 1) = true := beq_iff_eq.mpr hv1
              rw [if_pos hbe1] at hv_ok
              have hx3 : x ⟨pos, hpos_lt⟩ ≤ 3 := by
                have hc1 : eqOOCap 1 = 3 := rfl
                rw [hv1, hc1] at hxv_cap; exact hxv_cap
              exact ih (pos + 1) z (fun k => nz k || k == pos) (cur + 3) (by omega) (by rw [hsum_step]; exact Nat.add_le_add hcur hx3) hz_ok
                (fun k hk hnk => by
                  simp only [Bool.or_eq_true, beq_iff_eq] at hnk
                  rcases hnk with h1 | rfl; exact hnz_ok k hk h1; exact hx_pos) hv_ok
            · have hbe1 : (v == 1) = false := beq_eq_false_iff_ne.mpr hv1
              rw [if_neg (by simp [hbe1])] at hv_ok
              have hv2 : 2 ≤ v := by omega
              have h2v : 2 * v ≤ x ⟨pos, hpos_lt⟩ := by
                dsimp only [v] at hv0 hv1 ⊢; split_ifs at hv0 hv1 ⊢ <;> omega
              have hno_conf : eqOOHasConf L pos v nz = false := by
                by_contra hcf
                have hct : eqOOHasConf L pos v nz = true := Bool.eq_true_of_not_eq_false hcf
                unfold eqOOHasConf at hct
                rw [List.any_eq_true] at hct
                obtain ⟨j, hj, hdisj⟩ := hct
                rw [List.mem_range] at hj
                simp only [Bool.or_eq_true] at hdisj
                rcases hdisj with h1 | h2
                · have hpos1 := hnz_ok ((pos + (j + 2)) % L) (Nat.mod_lt _ (by omega)) h1
                  have hk1 : eqOOKills L pos v ((pos + (j + 2)) % L) = true := by
                    unfold eqOOKills; rw [List.any_eq_true]
                    exact ⟨j, List.mem_range.mpr hj, by simp⟩
                  have hz1 := hkills pos v hpos_lt hv2 (by omega) h2v _ (Nat.mod_lt _ (by omega)) hk1
                  omega
                · have hpos2 := hnz_ok ((pos + L - (j + 2)) % L) (Nat.mod_lt _ (by omega)) h2
                  have hk2 : eqOOKills L pos v ((pos + L - (j + 2)) % L) = true := by
                    unfold eqOOKills; rw [List.any_eq_true]
                    exact ⟨j, List.mem_range.mpr hj, by simp⟩
                  have hz2 := hkills pos v hpos_lt hv2 (by omega) h2v _ (Nat.mod_lt _ (by omega)) hk2
                  omega
              rw [if_neg (by simp [hno_conf])] at hv_ok
              exact ih (pos + 1) (fun k => z k || eqOOKills L pos v k) (fun k => nz k || k == pos) (cur + eqOOCap v)
                (by omega) (by rw [hsum_step]; omega)
                (fun k hk hzk => by
                  simp only [Bool.or_eq_true] at hzk
                  rcases hzk with h1 | h2
                  · exact hz_ok k hk h1
                  · exact hkills pos v hpos_lt hv2 (by omega) h2v k hk h2)
                (fun k hk hnk => by
                  simp only [Bool.or_eq_true, beq_iff_eq] at hnk
                  rcases hnk with h1 | rfl; exact hnz_ok k hk h1; exact hx_pos) hv_ok
  have hsum_eq : ∑ i : Fin L, x i = ∑ k ∈ Finset.range L, (if hk : k < L then x ⟨k, hk⟩ else 0) := by
    refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
      (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by rw [dif_pos i.isLt])
  rw [hsum_eq]
  refine hmain (L - 1) 1 (eqOOKills L 0 c0) (fun k => k == 0) (eqOOCap c0) (by omega) ?_ ?_ ?_ hbt
  · rw [Finset.sum_range_one, dif_pos (by omega)]; exact hmax ⟨0, by omega⟩
  · intro k hk hzk; exact hkills 0 c0 (by omega) (by omega) hc0_hi hb0 k hk hzk
  · intro k hk hnk; simp only [beq_iff_eq] at hnk; subst hnk; omega

private lemma eq_oo_pack_small {L target c0_min : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    (hc0 : c0_min = 3 ∨ c0_min = 4)
    (hlo : if c0_min = 3 then 3 * L ≤ target else (7 * L) / 2 ≤ target)
    (hchk : checkEqOOSmall L target c0_min = true)
    (x : Fin L → ℕ) (hx_le : ∀ i, x i ≤ L)
    (hpiv : ∀ i j : Fin L, ∀ r : ℕ, 2 ≤ r → r ≤ (L - 1) / 2 →
      ((i - j).val = r ∨ (j - i).val = r) → 2 * r ≤ x i → x j = 0) :
    ∑ i : Fin L, x i ≤ target := by
  obtain ⟨p0, _, hp0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L)) x Finset.univ_nonempty
  by_cases hsmall : x p0 < 2 * c0_min
  · have hpair : ∀ i : Fin L, x i + x (i + ⟨2, by omega⟩) ≤ if c0_min = 3 then 6 else 7 := by
      intro i
      have h1 : x i ≤ 2 * c0_min - 1 := by have := hp0_max i (Finset.mem_univ _); omega
      have h2 : x (i + ⟨2, by omega⟩) ≤ 2 * c0_min - 1 := by have := hp0_max (i + ⟨2, by omega⟩) (Finset.mem_univ _); omega
      by_cases ha : 4 ≤ x i
      · have h0 := hpiv i (i + ⟨2, by omega⟩) 2 (le_refl 2) (by omega) (Or.inr (by rw [add_sub_cancel_left])) ha
        split_ifs at hc0 ⊢ <;> omega
      · by_cases hb : 4 ≤ x (i + ⟨2, by omega⟩)
        · have h0 := hpiv (i + ⟨2, by omega⟩) i 2 (le_refl 2) (by omega) (Or.inl (by rw [add_sub_cancel_left])) hb
          split_ifs at hc0 ⊢ <;> omega
        · split_ifs at hc0 ⊢ <;> omega
    have hsum_shift : ∑ i : Fin L, x (i + ⟨2, by omega⟩) = ∑ i : Fin L, x i :=
      Fintype.sum_bijective (· + ⟨2, by omega⟩) (Equiv.addRight (⟨2, by omega⟩ : Fin L)).bijective _ _ (fun _ => rfl)
    have h2sum : 2 * ∑ i : Fin L, x i ≤ L * (if c0_min = 3 then 6 else 7) := by
      calc 2 * ∑ i : Fin L, x i = ∑ i : Fin L, (x i + x (i + ⟨2, by omega⟩)) := by
            rw [Finset.sum_add_distrib, hsum_shift]; omega
        _ ≤ ∑ _i : Fin L, (if c0_min = 3 then 6 else 7) := Finset.sum_le_sum (fun i _ => hpair i)
        _ = L * (if c0_min = 3 then 6 else 7) := by simp
    split_ifs at hlo h2sum <;> omega
  · let x' : Fin L → ℕ := fun i => x (p0 + i)
    have hsum_rot : ∑ i : Fin L, x i = ∑ i : Fin L, x' i := by
      symm; exact Fintype.sum_bijective (p0 + ·) (Equiv.addLeft p0).bijective _ _ (fun _ => rfl)
    rw [hsum_rot]
    let c0 : ℕ := min ((L - 1) / 2) (x p0 / 2)
    have hc0_lo : c0_min ≤ c0 := by dsimp only [c0]; rcases hodd with ⟨m, rfl⟩; omega
    have hc0_hi : c0 ≤ (L - 1) / 2 := min_le_left _ _
    have hmax' : ∀ i : Fin L, x' i ≤ eqOOCap c0 := by
      intro i
      have h1 := hp0_max (p0 + i) (Finset.mem_univ _)
      have h2 := hx_le p0
      dsimp only [x', c0, eqOOCap]; rcases hodd with ⟨m, rfl⟩; split_ifs <;> omega
    have hb0' : 2 * c0 ≤ x' ⟨0, by omega⟩ := by
      have h0 : p0 + ⟨0, by omega⟩ = p0 := by apply Fin.ext; simp
      change 2 * c0 ≤ x (p0 + ⟨0, by omega⟩); rw [h0]; dsimp only [c0]; omega
    have hpiv' : ∀ i j : Fin L, ∀ r : ℕ, 2 ≤ r → r ≤ (L - 1) / 2 →
        ((i - j).val = r ∨ (j - i).val = r) → 2 * r ≤ x' i → x' j = 0 := by
      intro i j r hr1 hr2 hdir hxi
      refine hpiv (p0 + i) (p0 + j) r hr1 hr2 ?_ hxi
      simpa only [add_sub_add_left_eq_sub] using hdir
    unfold checkEqOOSmall at hchk
    have hbt := List.all_eq_true.mp hchk (c0 - c0_min) (List.mem_range.mpr (by omega))
    dsimp only at hbt
    rw [show c0_min + (c0 - c0_min) = c0 by omega] at hbt
    exact btEqOO_sound hL hodd x' (fun i => hx_le (p0 + i)) hpiv' (by omega) hc0_hi hmax' hb0' hbt

private lemma chk_eqoo_13 : checkEqOOSmall 13 40 3 = true := by decide +kernel
private lemma chk_eqoo_15 : checkEqOOSmall 15 52 4 = true := by decide +kernel
private lemma chk_eqoo_17 : checkEqOOSmall 17 59 4 = true := by decide +kernel
private lemma chk_eqoo_19 : checkEqOOSmall 19 68 4 = true := by decide +kernel
private lemma chk_eqoo_21 : checkEqOOSmall 21 76 4 = true := by decide +kernel

/-- **Sharp Equal-Length O-O Bound for Small Odd `L` (`13..21` + `4 * L` for `>= 23`).** -/
theorem equal_oo_bound_small {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : ℕ} [NeZero L] (hL : 13 ≤ L) (hodd : Odd L)
    {f1 f2 : Fin L → V} (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L × Fin L => G.Adj (f1 p.1) (f2 p.2))).card ≤
      if L = 13 then 40 else if L = 15 then 52 else if L = 17 then 59
      else if L = 19 then 68 else if L = 21 then 76 else 4 * L := by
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
  split_ifs with h13 h15 h17 h19 h21
  · subst h13; rw [hcard_eq, hsum_bij]
    exact eq_oo_pack_small (by omega) hodd (Or.inl rfl) (by decide) chk_eqoo_13 x hx_le hpiv
  · subst h15; rw [hcard_eq, hsum_bij]
    exact eq_oo_pack_small (by omega) hodd (Or.inr rfl) (by decide) chk_eqoo_15 x hx_le hpiv
  · subst h17; rw [hcard_eq, hsum_bij]
    exact eq_oo_pack_small (by omega) hodd (Or.inr rfl) (by decide) chk_eqoo_17 x hx_le hpiv
  · subst h19; rw [hcard_eq, hsum_bij]
    exact eq_oo_pack_small (by omega) hodd (Or.inr rfl) (by decide) chk_eqoo_19 x hx_le hpiv
  · subst h21; rw [hcard_eq, hsum_bij]
    exact eq_oo_pack_small (by omega) hodd (Or.inr rfl) (by decide) chk_eqoo_21 x hx_le hpiv
  · exact equal_oo_bound hL hodd hf1 hf2 hdisj hcyc1 hcyc2 hno

end OddSharpOO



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

/-! ### Section 6: Exact Sharp Bound `e(O) <= 26` for `n = 11, L = 13` -/

private lemma c11_of_zmod13_list {V : Type*} {G : SimpleGraph V} {U : Set V}
    (fz : ZMod 13 ↪ V) (hmem : ∀ z, fz z ∈ U) (hadj : ∀ z, G.Adj (fz z) (fz (z + 1)))
    (hno : ¬ (cycleGraph 11 ⊑ G.induce U))
    (E : List (ZMod 13 × ZMod 13)) (hE : ∀ p ∈ E, G.Adj (fz p.1) (fz p.2))
    (vs : List (ZMod 13))
    (hchk : vs.length = 11 ∧ vs.Nodup ∧
      (vs.zip (vs.rotate 1)).all (fun p =>
        decide (p.2 = p.1 + 1) || decide (p.1 = p.2 + 1) ||
        E.any (fun e => (decide (e.1 = p.1) && decide (e.2 = p.2)) ||
                        (decide (e.1 = p.2) && decide (e.2 = p.1))))) :
    False := by
  rcases hchk with ⟨hlen, hnd, hall⟩
  have hedge : ∀ (a b : ZMod 13), (a, b) ∈ vs.zip (vs.rotate 1) → G.Adj (fz a) (fz b) := by
    intro a b hmem_zip
    have hb := List.all_eq_true.mp hall (a, b) hmem_zip
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hb
    rcases hb with (h1 | h2) | ⟨e, heE, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [h1]; exact hadj a
    · rw [h2]; exact (hadj b).symm
    · exact hE e heE
    · exact (hE e heE).symm
  have hrot_len : (vs.rotate 1).length = 11 := by rw [List.length_rotate, hlen]
  have hzip_mem : ∀ (i : ℕ) (hi : i < 11),
      (vs[i]'(by omega), (vs.rotate 1)[i]'(by omega)) ∈ vs.zip (vs.rotate 1) := by
    intro i hi
    have hzi : i < (vs.zip (vs.rotate 1)).length := by rw [List.length_zip, hlen, hrot_len]; omega
    have hget := List.getElem_mem hzi
    rwa [List.getElem_zip] at hget
  have hrot_get : ∀ (i : ℕ) (hi : i < 11),
      (vs.rotate 1)[i]'(by omega) = vs[(i + 1) % 11]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) := by
    intro i hi
    rw [List.getElem_rotate]
    congr 1; simp [hlen]
  let ws : List V := vs.map fz
  have hws_len : ws.length = 11 := by simp [ws, hlen]
  have hws_nd : ws.Nodup := List.Nodup.map fz.injective hnd
  have hws_mem : ∀ x ∈ ws, x ∈ U := by
    intro x hx; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; exact hmem z
  have hws_ch : ∀ (i : ℕ) (hi : i + 1 < ws.length), G.Adj ws[i] ws[i + 1] := by
    intro i hi
    simp only [ws, List.getElem_map]
    have h1 := hedge _ _ (hzip_mem i (by omega))
    rw [hrot_get i (by omega)] at h1
    have hidx : vs[(i + 1) % 11]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = vs[i + 1]'(by omega) := by
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    rwa [hidx] at h1
  have hws_wrap : G.Adj ws[ws.length - 1] ws[0] := by
    simp only [ws, List.getElem_map, hws_len]
    have h1 := hedge _ _ (hzip_mem 10 (by omega))
    rw [hrot_get 10 (by omega)] at h1
    exact h1
  have hcyc := cycleGraph_of_nodup_list ws (by omega) hws_nd hws_mem hws_ch hws_wrap
  rw [hws_len] at hcyc
  exact hno hcyc

private lemma hasChZ_13_eq {V : Type*} {G : SimpleGraph V} (fz : ZMod 13 ↪ V) (s : ZMod 13) (g : ℕ) :
    hasChZ G fz 7 s g = G.Adj (fz (7 * (s - (g : ZMod 13)))) (fz (7 * (s - (g : ZMod 13)) + (g : ZMod 13))) := rfl

private lemma c13_shift_u0_rules {V : Type*} {G : SimpleGraph V} {U : Set V}
    (fz : ZMod 13 ↪ V) (hmem : ∀ z, fz z ∈ U) (hadj : ∀ z, G.Adj (fz z) (fz (z + 1)))
    (hno : ¬ (cycleGraph 11 ⊑ G.induce U)) :
    (∀ j : ZMod 13,
      hasChZ G fz 7 (4 * j) 4 → hasChZ G fz 7 (4 * j) 6 → hasChZ G fz 7 (4 * j) 8 →
      (¬ hasChZ G fz 7 (4 * (j + 5)) 4 ∧ ¬ hasChZ G fz 7 (4 * (j + 5)) 6 ∧ ¬ hasChZ G fz 7 (4 * (j + 5)) 8) ∧
      (¬ hasChZ G fz 7 (4 * (j - 5)) 4 ∧ ¬ hasChZ G fz 7 (4 * (j - 5)) 6 ∧ ¬ hasChZ G fz 7 (4 * (j - 5)) 8) ∧
      (¬ hasChZ G fz 7 (4 * (j + 4)) 8 ∧ ¬ (hasChZ G fz 7 (4 * (j + 4)) 4 ∧ hasChZ G fz 7 (4 * (j + 4)) 6)) ∧
      (¬ hasChZ G fz 7 (4 * (j - 4)) 8 ∧ ¬ (hasChZ G fz 7 (4 * (j - 4)) 4 ∧ hasChZ G fz 7 (4 * (j - 4)) 6))) ∧
    (∀ j : ZMod 13,
      (hasChZ G fz 7 (4 * j) 8 ∧ (hasChZ G fz 7 (4 * j) 4 ∨ hasChZ G fz 7 (4 * j) 6)) →
      ¬ ((hasChZ G fz 7 (4 * (j + 5)) 4 ∧ hasChZ G fz 7 (4 * (j + 5)) 6) ∨
         (hasChZ G fz 7 (4 * (j + 5)) 4 ∧ hasChZ G fz 7 (4 * (j + 5)) 8) ∨
         (hasChZ G fz 7 (4 * (j + 5)) 6 ∧ hasChZ G fz 7 (4 * (j + 5)) 8))) ∧
    (∀ j : ZMod 13,
      (hasChZ G fz 7 (4 * j) 4 ∧ hasChZ G fz 7 (4 * j) 6) →
      ¬ (hasChZ G fz 7 (4 * (j + 5)) 8 ∧ (hasChZ G fz 7 (4 * (j + 5)) 4 ∨ hasChZ G fz 7 (4 * (j + 5)) 6))) := by
  -- Helper: prove at j = 0 for any shifted/reflected embedding fz'
  have hbase : ∀ (g : ZMod 13 ↪ V), (∀ z, g z ∈ U) → (∀ z, G.Adj (g z) (g (z + 1))) →
      (hasChZ G g 7 0 4 → hasChZ G g 7 0 6 → hasChZ G g 7 0 8 →
        (¬ hasChZ G g 7 7 4 ∧ ¬ hasChZ G g 7 7 6 ∧ ¬ hasChZ G g 7 7 8) ∧
        (¬ hasChZ G g 7 3 8 ∧ ¬ (hasChZ G g 7 3 4 ∧ hasChZ G g 7 3 6))) ∧
      ((hasChZ G g 7 0 8 ∧ (hasChZ G g 7 0 4 ∨ hasChZ G g 7 0 6)) →
        ¬ ((hasChZ G g 7 7 4 ∧ hasChZ G g 7 7 6) ∨
           (hasChZ G g 7 7 4 ∧ hasChZ G g 7 7 8) ∨
           (hasChZ G g 7 7 6 ∧ hasChZ G g 7 7 8))) ∧
      ((hasChZ G g 7 0 4 ∧ hasChZ G g 7 0 6) →
        ¬ (hasChZ G g 7 7 8 ∧ (hasChZ G g 7 7 4 ∨ hasChZ G g 7 7 6))) := by
    intro g hgmem hgadj
    have h04 : hasChZ G g 7 0 4 ↔ G.Adj (g 11) (g 2) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (0 - ((4 : ℕ) : ZMod 13)) = 11 by decide,
          show (11 : ZMod 13) + ((4 : ℕ) : ZMod 13) = 2 by decide]
    have h06 : hasChZ G g 7 0 6 ↔ G.Adj (g 10) (g 3) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (0 - ((6 : ℕ) : ZMod 13)) = 10 by decide,
          show (10 : ZMod 13) + ((6 : ℕ) : ZMod 13) = 3 by decide]
    have h08 : hasChZ G g 7 0 8 ↔ G.Adj (g 9) (g 4) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (0 - ((8 : ℕ) : ZMod 13)) = 9 by decide,
          show (9 : ZMod 13) + ((8 : ℕ) : ZMod 13) = 4 by decide]
    have h74 : hasChZ G g 7 7 4 ↔ G.Adj (g 8) (g 12) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (7 - ((4 : ℕ) : ZMod 13)) = 8 by decide,
          show (8 : ZMod 13) + ((4 : ℕ) : ZMod 13) = 12 by decide]
    have h76 : hasChZ G g 7 7 6 ↔ G.Adj (g 7) (g 0) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (7 - ((6 : ℕ) : ZMod 13)) = 7 by decide,
          show (7 : ZMod 13) + ((6 : ℕ) : ZMod 13) = 0 by decide]
    have h78 : hasChZ G g 7 7 8 ↔ G.Adj (g 6) (g 1) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (7 - ((8 : ℕ) : ZMod 13)) = 6 by decide,
          show (6 : ZMod 13) + ((8 : ℕ) : ZMod 13) = 1 by decide]
    have h34 : hasChZ G g 7 3 4 ↔ G.Adj (g 6) (g 10) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (3 - ((4 : ℕ) : ZMod 13)) = 6 by decide,
          show (6 : ZMod 13) + ((4 : ℕ) : ZMod 13) = 10 by decide]
    have h36 : hasChZ G g 7 3 6 ↔ G.Adj (g 5) (g 11) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (3 - ((6 : ℕ) : ZMod 13)) = 5 by decide,
          show (5 : ZMod 13) + ((6 : ℕ) : ZMod 13) = 11 by decide]
    have h38 : hasChZ G g 7 3 8 ↔ G.Adj (g 4) (g 12) := by
      simp only [hasChZ_13_eq]
      rw [show (7 : ZMod 13) * (3 - ((8 : ℕ) : ZMod 13)) = 4 by decide,
          show (4 : ZMod 13) + ((8 : ℕ) : ZMod 13) = 12 by decide]
    refine ⟨?_, ?_, ?_⟩
    · intro a4 a6 a8
      rw [h04] at a4; rw [h06] at a6; rw [h08] at a8
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro h; rw [h74] at h
        exact c11_of_zmod13_list g hgmem hgadj hno [(11,2),(10,3),(9,4),(8,12)]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption)
          [2, 11, 12, 8, 7, 6, 5, 4, 9, 10, 3] (by decide)
      · intro h; rw [h76] at h
        exact c11_of_zmod13_list g hgmem hgadj hno [(11,2),(10,3),(9,4),(7,0)]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption)
          [0, 12, 11, 2, 3, 10, 9, 4, 5, 6, 7] (by decide)
      · intro h; rw [h78] at h
        exact c11_of_zmod13_list g hgmem hgadj hno [(10,3),(9,4),(6,1)]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> assumption)
          [0, 12, 11, 10, 3, 4, 9, 8, 7, 6, 1] (by decide)
      · intro h; rw [h38] at h
        exact c11_of_zmod13_list g hgmem hgadj hno [(11,2),(10,3),(4,12)]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> assumption)
          [2, 11, 12, 4, 5, 6, 7, 8, 9, 10, 3] (by decide)
      · intro ⟨h1, h2⟩; rw [h34] at h1; rw [h36] at h2
        exact c11_of_zmod13_list g hgmem hgadj hno [(9,4),(6,10),(5,11)]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> assumption)
          [0, 12, 11, 5, 6, 10, 9, 4, 3, 2, 1] (by decide)
    · intro ⟨a8, a46⟩ h2
      rw [h08] at a8
      rcases h2 with ⟨b4, b6⟩ | ⟨b4, b8⟩ | ⟨b6, b8⟩
      · rw [h74] at b4; rw [h76] at b6
        exact c11_of_zmod13_list g hgmem hgadj hno [(9,4),(8,12),(7,0)]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> assumption)
          [0, 7, 8, 12, 11, 10, 9, 4, 3, 2, 1] (by decide)
      · rw [h78] at b8
        rcases a46 with a4 | a6
        · rw [h04] at a4
          exact c11_of_zmod13_list g hgmem hgadj hno [(11,2),(9,4),(6,1)]
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl <;> assumption)
            [0, 12, 11, 2, 3, 4, 9, 8, 7, 6, 1] (by decide)
        · rw [h06] at a6
          exact c11_of_zmod13_list g hgmem hgadj hno [(10,3),(9,4),(6,1)]
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl <;> assumption)
            [0, 12, 11, 10, 3, 4, 9, 8, 7, 6, 1] (by decide)
      · rw [h76] at b6; rw [h78] at b8
        exact c11_of_zmod13_list g hgmem hgadj hno [(9,4),(7,0),(6,1)]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> assumption)
          [0, 12, 11, 10, 9, 4, 3, 2, 1, 6, 7] (by decide)
    · intro ⟨a4, a6⟩ ⟨b8, _⟩
      rw [h04] at a4; rw [h06] at a6; rw [h78] at b8
      exact c11_of_zmod13_list g hgmem hgadj hno [(11,2),(10,3),(6,1)]
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> assumption)
        [0, 12, 11, 2, 3, 10, 9, 8, 7, 6, 1] (by decide)
  -- Translate by 2*j (shifts s by 4*j) and reflect by 2*j - z (maps s to 4*j - s)
  have hshift : ∀ (j : ZMod 13),
      let g : ZMod 13 ↪ V := ⟨fun z => fz (z + 2 * j), fun a b h => add_right_cancel (fz.injective h)⟩
      ∀ s g0, hasChZ G g 7 s g0 ↔ hasChZ G fz 7 (s + 4 * j) g0 := by
    intro j g s g0
    show G.Adj (fz (7 * (s - (g0 : ZMod 13)) + 2 * j)) (fz (7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13) + 2 * j)) ↔
      G.Adj (fz (7 * (s + 4 * j - (g0 : ZMod 13)))) (fz (7 * (s + 4 * j - (g0 : ZMod 13)) + (g0 : ZMod 13)))
    have h1 : 7 * (s - (g0 : ZMod 13)) + 2 * j = 7 * (s + 4 * j - (g0 : ZMod 13)) := by
      have : (2 : ZMod 13) = 7 * 4 := by decide
      linear_combination (congrArg (· * j) this)
    have h2 : 7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13) + 2 * j = 7 * (s + 4 * j - (g0 : ZMod 13)) + (g0 : ZMod 13) := by
      linear_combination h1
    rw [h1, h2]
  have hrefl : ∀ (j : ZMod 13),
      let g : ZMod 13 ↪ V := ⟨fun z => fz (2 * j - z), fun a b h => by
        have h' := fz.injective h; linear_combination -h'⟩
      ∀ s g0, hasChZ G g 7 s g0 ↔ hasChZ G fz 7 (4 * j - s) g0 := by
    intro j g s g0
    show G.Adj (fz (2 * j - 7 * (s - (g0 : ZMod 13)))) (fz (2 * j - (7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13)))) ↔
      G.Adj (fz (7 * (4 * j - s - (g0 : ZMod 13)))) (fz (7 * (4 * j - s - (g0 : ZMod 13)) + (g0 : ZMod 13)))
    have h1 : 2 * j - (7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13)) = 7 * (4 * j - s - (g0 : ZMod 13)) := by
      have hc1 : (2 : ZMod 13) = 7 * 4 := by decide
      have hc2 : (1 : ZMod 13) = 7 * 2 := by decide
      linear_combination (congrArg (· * j) hc1) - (congrArg (· * (g0 : ZMod 13)) hc2)
    have h2 : 2 * j - 7 * (s - (g0 : ZMod 13)) = 7 * (4 * j - s - (g0 : ZMod 13)) + (g0 : ZMod 13) := by
      linear_combination h1
    rw [h1, h2, SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro j h4 h6 h8
    let g1 : ZMod 13 ↪ V := ⟨fun z => fz (z + 2 * j), fun a b h => add_right_cancel (fz.injective h)⟩
    let g2 : ZMod 13 ↪ V := ⟨fun z => fz (2 * j - z), fun a b h => by have := fz.injective h; linear_combination -this⟩
    have hg1a : ∀ z, G.Adj (g1 z) (g1 (z + 1)) := fun z => by
      show G.Adj (fz (z + 2 * j)) (fz (z + 1 + 2 * j))
      rw [show z + 1 + 2 * j = (z + 2 * j) + 1 by ring]; exact hadj _
    have hg2a : ∀ z, G.Adj (g2 z) (g2 (z + 1)) := fun z => by
      show G.Adj (fz (2 * j - z)) (fz (2 * j - (z + 1)))
      have : 2 * j - z = (2 * j - (z + 1)) + 1 := by ring
      rw [this]; exact (hadj _).symm
    have r1 := (hbase g1 (fun z => hmem _) hg1a).1
      ((hshift j 0 4).mpr (by simpa using h4))
      ((hshift j 0 6).mpr (by simpa using h6))
      ((hshift j 0 8).mpr (by simpa using h8))
    have r2 := (hbase g2 (fun z => hmem _) hg2a).1
      ((hrefl j 0 4).mpr (by simpa using h4))
      ((hrefl j 0 6).mpr (by simpa using h6))
      ((hrefl j 0 8).mpr (by simpa using h8))
    have e7p : (7 : ZMod 13) + 4 * j = 4 * (j + 5) := by
      have : (7 : ZMod 13) = 4 * 5 := by decide
      linear_combination this
    have e7m : 4 * j - (7 : ZMod 13) = 4 * (j - 5) := by
      have : (7 : ZMod 13) = 4 * 5 := by decide
      linear_combination -this
    have e3p : (3 : ZMod 13) + 4 * j = 4 * (j + 4) := by
      have : (3 : ZMod 13) = 4 * 4 := by decide
      linear_combination this
    have e3m : 4 * j - (3 : ZMod 13) = 4 * (j - 4) := by
      have : (3 : ZMod 13) = 4 * 4 := by decide
      linear_combination -this
    refine ⟨⟨fun h => r1.1.1 ((hshift j 7 4).mpr (e7p.symm ▸ h)),
             fun h => r1.1.2.1 ((hshift j 7 6).mpr (e7p.symm ▸ h)),
             fun h => r1.1.2.2 ((hshift j 7 8).mpr (e7p.symm ▸ h))⟩,
            ⟨fun h => r2.1.1 ((hrefl j 7 4).mpr (e7m.symm ▸ h)),
             fun h => r2.1.2.1 ((hrefl j 7 6).mpr (e7m.symm ▸ h)),
             fun h => r2.1.2.2 ((hrefl j 7 8).mpr (e7m.symm ▸ h))⟩,
            ⟨fun h => r1.2.1 ((hshift j 3 8).mpr (e3p.symm ▸ h)),
             fun ⟨ha, hb⟩ => r1.2.2 ⟨(hshift j 3 4).mpr (e3p.symm ▸ ha), (hshift j 3 6).mpr (e3p.symm ▸ hb)⟩⟩,
            ⟨fun h => r2.2.1 ((hrefl j 3 8).mpr (e3m.symm ▸ h)),
             fun ⟨ha, hb⟩ => r2.2.2 ⟨(hrefl j 3 4).mpr (e3m.symm ▸ ha), (hrefl j 3 6).mpr (e3m.symm ▸ hb)⟩⟩⟩
  · intro j h1 h2
    let g1 : ZMod 13 ↪ V := ⟨fun z => fz (z + 2 * j), fun a b h => add_right_cancel (fz.injective h)⟩
    have hg1a : ∀ z, G.Adj (g1 z) (g1 (z + 1)) := fun z => by
      show G.Adj (fz (z + 2 * j)) (fz (z + 1 + 2 * j))
      rw [show z + 1 + 2 * j = (z + 2 * j) + 1 by ring]; exact hadj _
    have e7p : (7 : ZMod 13) + 4 * j = 4 * (j + 5) := by
      have : (7 : ZMod 13) = 4 * 5 := by decide
      linear_combination this
    refine (hbase g1 (fun z => hmem _) hg1a).2.1
      ⟨(hshift j 0 8).mpr (by simpa using h1.1),
       h1.2.imp (fun h => (hshift j 0 4).mpr (by simpa using h)) (fun h => (hshift j 0 6).mpr (by simpa using h))⟩ ?_
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨(hshift j 7 4).mpr (e7p.symm ▸ a), (hshift j 7 6).mpr (e7p.symm ▸ b)⟩
    · exact Or.inr (Or.inl ⟨(hshift j 7 4).mpr (e7p.symm ▸ a), (hshift j 7 8).mpr (e7p.symm ▸ b)⟩)
    · exact Or.inr (Or.inr ⟨(hshift j 7 6).mpr (e7p.symm ▸ a), (hshift j 7 8).mpr (e7p.symm ▸ b)⟩)
  · intro j h1 h2
    let g1 : ZMod 13 ↪ V := ⟨fun z => fz (z + 2 * j), fun a b h => add_right_cancel (fz.injective h)⟩
    have hg1a : ∀ z, G.Adj (g1 z) (g1 (z + 1)) := fun z => by
      show G.Adj (fz (z + 2 * j)) (fz (z + 1 + 2 * j))
      rw [show z + 1 + 2 * j = (z + 2 * j) + 1 by ring]; exact hadj _
    have e7p : (7 : ZMod 13) + 4 * j = 4 * (j + 5) := by
      have : (7 : ZMod 13) = 4 * 5 := by decide
      linear_combination this
    exact (hbase g1 (fun z => hmem _) hg1a).2.2
      ⟨(hshift j 0 4).mpr (by simpa using h1.1), (hshift j 0 6).mpr (by simpa using h1.2)⟩
      ⟨(hshift j 7 8).mpr (e7p.symm ▸ h2.1),
       h2.2.imp (fun h => (hshift j 7 4).mpr (e7p.symm ▸ h)) (fun h => (hshift j 7 6).mpr (e7p.symm ▸ h))⟩

private def pop3 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | _ => 3

private def b0 : Nat → Bool | 1 | 3 | 5 | 7 => true | _ => false
private def b1 : Nat → Bool | 2 | 3 | 6 | 7 => true | _ => false
private def b2 : Nat → Bool | 4 | 5 | 6 | 7 => true | _ => false

private def adj13Ok (m1 m2 : Nat) : Bool :=
  (m1 == 0) || (m2 == 0) || (m1 == 1 && m2 == 4) || (m1 == 4 && m2 == 1)

private def nextMasks13 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7]
  | 1 => [0, 4]
  | 4 => [0, 1]
  | _ => [0]

private def forb13Ok (j m : Nat) : Bool :=
  match j with
  | 0 | 2 | 6 | 8 => !(b0 m)
  | 3 | 5 => !(b2 m)
  | _ => true

private def charge13 (um u0 up : Nat) : Nat :=
  let neg := (if u0 >= 2 then 1 else 0) + (if u0 == 3 then 1 else 0)
  let pos := u0 + (if um >= 2 then 1 else 0) + (if up == 3 then 1 else 0)
  pos - neg

private def pair13Bad (j m : Nat) (arr : List Nat) : Bool :=
  if j == 5 then (b1 (arr.getD 3 0) && b1 m) || (b2 (arr.getD 3 0) && b0 m)
  else if j == 9 then (b2 (arr.getD 8 0) && b0 m) || (b0 (arr.getD 3 0) && b2 m)
  else if j == 12 then (b2 (arr.getD 3 0) && b0 m) || (b0 (arr.getD 8 0) && b2 m)
  else false

private def d245Ok (j m : Nat) (arr : List Nat) : Bool :=
  let cm := pop3 m
  let ok2 := if j >= 2 then
      let p2 := pop3 (arr.getD 1 0)
      !((p2 == 3 && cm >= 2) || (cm == 3 && p2 >= 2))
    else true
  let ok4 := if j >= 4 then
      let p4 := pop3 (arr.getD 3 0)
      !((p4 == 3 && cm >= 2) || (cm == 3 && p4 >= 2))
    else true
  let ok5 := if j >= 5 then
      let m5 := arr.getD 4 0
      let p5 := pop3 m5
      !((p5 == 3 && m != 0) || (cm == 3 && m5 != 0) ||
        (p5 >= 2 && cm >= 2 && !(m5 == 3 && m == 3)))
    else true
  ok2 && ok4 && ok5

private def final13Ok (arr : List Nat) (lost : Nat) : Bool :=
  let atJ (i : Nat) : Nat := arr.getD (12 - i) 0
  if !adj13Ok (atJ 12) (atJ 0) then false
  else
    let l2 := lost + (1 - charge13 (pop3 (atJ 11)) (pop3 (atJ 12)) (pop3 (atJ 0)))
                   + (1 - charge13 (pop3 (atJ 12)) (pop3 (atJ 0)) (pop3 (atJ 1)))
    if l2 >= 2 then false
    else
      (List.range 13).all fun i =>
        let mi := atJ i
        let ci := pop3 mi
        let m2 := atJ ((i + 2) % 13)
        let m4 := atJ ((i + 4) % 13)
        let m5 := atJ ((i + 5) % 13)
        (ci != 3 || (pop3 m2 <= 1 && pop3 m4 <= 1 && m5 == 0)) &&
        (pop3 m2 != 3 || ci <= 1) &&
        (pop3 m4 != 3 || ci <= 1) &&
        (pop3 m5 != 3 || mi == 0) &&
        (!(ci >= 2 && pop3 m5 >= 2) || (mi == 3 && m5 == 3))

private def bt13 : Nat → List Nat → Nat → Bool
  | 0, arr, lost => !(final13Ok arr lost)
  | rem + 1, arr, lost =>
    let j := 13 - (rem + 1)
    let cands := if j == 0 then [0, 2, 4, 6] else nextMasks13 (arr.getD 0 0)
    cands.all fun m =>
      if !forb13Ok j m then true
      else if !d245Ok j m arr then true
      else if pair13Bad j m arr then true
      else
        let nlost := if j >= 2 then
            lost + (1 - charge13 (pop3 (arr.getD 1 0)) (pop3 (arr.getD 0 0)) (pop3 m))
          else lost
        if nlost >= 2 then true
        else bt13 rem (m :: arr) nlost

private lemma bt13_check_0 : bt13 12 [0] 0 = true := by decide
private lemma bt13_check_2 : bt13 12 [2] 0 = true := by decide
private lemma bt13_check_4 : bt13 12 [4] 0 = true := by decide
private lemma bt13_check_6 : bt13 12 [6] 0 = true := by decide

private lemma bt13_check : bt13 13 [] 0 = true := by
  change (bt13 12 [0] 0 && (bt13 12 [2] 0 && (bt13 12 [4] 0 && (bt13 12 [6] 0 && true)))) = true
  rw [bt13_check_0, bt13_check_2, bt13_check_4, bt13_check_6]; rfl

private def pref13 (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => f k :: pref13 f k

private lemma pref13_getD (f : Nat → Nat) : ∀ (k i : Nat), i < k → (pref13 f k).getD i 0 = f (k - 1 - i) := by
  intro k; induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro i hi
    cases i with
    | zero => simp [pref13]
    | succ i =>
      simp only [pref13, List.getD_cons_succ]
      rw [ih i (by omega)]
      congr 1; omega

private lemma mem_nextMasks13 (m1 m2 : Nat) (h1 : m1 < 8) (h2 : m2 < 8) (ha : adj13Ok m1 m2 = true) :
    m2 ∈ nextMasks13 m1 := by
  interval_cases m1 <;> interval_cases m2 <;> first | decide | exact absurd ha (by decide)

private lemma bt13_sound (f : Nat → Nat)
    (hf8 : ∀ j < 13, f j < 8)
    (hforb : ∀ j < 13, forb13Ok j (f j) = true)
    (hadj : ∀ j < 13, adj13Ok (f j) (f ((j + 1) % 13)) = true)
    (hd2 : ∀ j < 13, pop3 (f j) = 3 → pop3 (f ((j + 2) % 13)) ≤ 1 ∧ pop3 (f ((j + 11) % 13)) ≤ 1)
    (hd4 : ∀ j < 13, pop3 (f j) = 3 → pop3 (f ((j + 4) % 13)) ≤ 1 ∧ pop3 (f ((j + 9) % 13)) ≤ 1)
    (hd5 : ∀ j < 13, pop3 (f j) = 3 → f ((j + 5) % 13) = 0 ∧ f ((j + 8) % 13) = 0)
    (h25 : ∀ j < 13, 2 ≤ pop3 (f j) → 2 ≤ pop3 (f ((j + 5) % 13)) → f j = 3 ∧ f ((j + 5) % 13) = 3)
    (hp1 : ¬ (b2 (f 0) = true ∧ b0 (f 9) = true))
    (hp2 : ¬ (b2 (f 8) = true ∧ b0 (f 12) = true))
    (hp3 : ¬ (b0 (f 3) = true ∧ b2 (f 12) = true))
    (hp4 : ¬ (b0 (f 5) = true ∧ b2 (f 9) = true))
    (hp5 : ¬ (b1 (f 1) = true ∧ b1 (f 5) = true))
    (hp6 : ¬ (b2 (f 1) = true ∧ b0 (f 5) = true))
    (hlost_le : (∑ j ∈ Finset.range 13,
      (1 - charge13 (pop3 (f ((j + 12) % 13))) (pop3 (f j)) (pop3 (f ((j + 1) % 13))))) ≤ 1) :
    False := by
  let lossAt (i : Nat) : Nat :=
    1 - charge13 (pop3 (f ((i + 12) % 13))) (pop3 (f i)) (pop3 (f ((i + 1) % 13)))
  let lostPref (k : Nat) : Nat :=
    if k ≤ 2 then 0 else ∑ i ∈ Finset.Ico 1 (k - 1), lossAt i
  have hlostPref_le : ∀ k, k ≤ 13 → lostPref k ≤ 1 := by
    intro k hk
    dsimp only [lostPref]
    split_ifs with h2
    · omega
    · have hsub : Finset.Ico 1 (k - 1) ⊆ Finset.range 13 := by
        intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
      exact le_trans (Finset.sum_le_sum_of_subset hsub) hlost_le
  have hmain : ∀ (rem : Nat), rem ≤ 13 →
      bt13 rem (pref13 f (13 - rem)) (lostPref (13 - rem)) = true → False := by
    intro rem; induction rem with
    | zero =>
      intro _ hbt
      simp only [bt13, Bool.not_eq_true'] at hbt
      have hfin : final13Ok (pref13 f 13) (lostPref 13) = true := by
        have hget : ∀ i < 13, (pref13 f 13).getD (12 - i) 0 = f i := fun i hi => by
          rw [pref13_getD f 13 (12 - i) (by omega)]; congr 1; omega
        unfold final13Ok
        have ha12 : adj13Ok ((pref13 f 13).getD (12 - 12) 0) ((pref13 f 13).getD (12 - 0) 0) = true := by
          rw [hget 12 (by omega), hget 0 (by omega)]; exact hadj 12 (by omega)
        simp only [ha12, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hl2_eq : lostPref 13 +
            (1 - charge13 (pop3 ((pref13 f 13).getD (12 - 11) 0)) (pop3 ((pref13 f 13).getD (12 - 12) 0)) (pop3 ((pref13 f 13).getD (12 - 0) 0))) +
            (1 - charge13 (pop3 ((pref13 f 13).getD (12 - 12) 0)) (pop3 ((pref13 f 13).getD (12 - 0) 0)) (pop3 ((pref13 f 13).getD (12 - 1) 0))) =
            ∑ j ∈ Finset.range 13, lossAt j := by
          rw [hget 11 (by omega), hget 12 (by omega), hget 0 (by omega), hget 1 (by omega)]
          have hs : ∑ j ∈ Finset.range 13, lossAt j = lossAt 0 + (∑ i ∈ Finset.Ico 1 12, lossAt i) + lossAt 12 := by
            have h1 : Finset.range 13 = insert 0 (Finset.Ico 1 13) := by decide
            have h2 : Finset.Ico 1 13 = insert 12 (Finset.Ico 1 12) := by decide
            rw [h1, Finset.sum_insert (by decide), h2, Finset.sum_insert (by decide)]
            omega
          simp only [lostPref, show ¬ (13 ≤ 2) by omega, ↓reduceIte]
          change (∑ i ∈ Finset.Ico 1 12, lossAt i) + lossAt 12 + lossAt 0 = ∑ j ∈ Finset.range 13, lossAt j
          omega
        have hl2_lt : ¬ (lostPref 13 +
            (1 - charge13 (pop3 ((pref13 f 13).getD (12 - 11) 0)) (pop3 ((pref13 f 13).getD (12 - 12) 0)) (pop3 ((pref13 f 13).getD (12 - 0) 0))) +
            (1 - charge13 (pop3 ((pref13 f 13).getD (12 - 12) 0)) (pop3 ((pref13 f 13).getD (12 - 0) 0)) (pop3 ((pref13 f 13).getD (12 - 1) 0))) ≥ 2) := by
          rw [hl2_eq]
          change ¬ (∑ j ∈ Finset.range 13,
            (1 - charge13 (pop3 (f ((j + 12) % 13))) (pop3 (f j)) (pop3 (f ((j + 1) % 13)))) ≥ 2)
          omega
        simp only [hl2_lt, ↓reduceIte]
        rw [List.all_eq_true]
        intro i hi
        have hi13 : i < 13 := List.mem_range.mp hi
        simp only [hget i hi13, hget ((i + 2) % 13) (Nat.mod_lt _ (by omega)),
          hget ((i + 4) % 13) (Nat.mod_lt _ (by omega)), hget ((i + 5) % 13) (Nat.mod_lt _ (by omega)),
          Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, decide_eq_true_eq, Bool.not_eq_true']
        have h2 := hd2 i hi13
        have h2b := hd2 ((i + 2) % 13) (Nat.mod_lt _ (by omega))
        have h4 := hd4 i hi13
        have h4b := hd4 ((i + 4) % 13) (Nat.mod_lt _ (by omega))
        have h5 := hd5 i hi13
        have h5b := hd5 ((i + 5) % 13) (Nat.mod_lt _ (by omega))
        have h25i := h25 i hi13
        have hm2 : ((i + 2) % 13 + 11) % 13 = i := by omega
        have hm4 : ((i + 4) % 13 + 9) % 13 = i := by omega
        have hm5 : ((i + 5) % 13 + 8) % 13 = i := by omega
        rw [hm2] at h2b; rw [hm4] at h4b; rw [hm5] at h5b
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · by_cases h : pop3 (f i) = 3
          · exact Or.inr ⟨⟨(h2 h).1, (h4 h).1⟩, (h5 h).1⟩
          · exact Or.inl h
        · by_cases h : pop3 (f ((i + 2) % 13)) = 3
          · exact Or.inr (h2b h).2
          · exact Or.inl h
        · by_cases h : pop3 (f ((i + 4) % 13)) = 3
          · exact Or.inr (h4b h).2
          · exact Or.inl h
        · by_cases h : pop3 (f ((i + 5) % 13)) = 3
          · exact Or.inr (h5b h).2
          · exact Or.inl h
        · by_cases h : 2 ≤ pop3 (f i) ∧ 2 ≤ pop3 (f ((i + 5) % 13))
          · exact Or.inr (h25i h.1 h.2)
          · exact Or.inl (by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              by_cases h1 : 2 ≤ pop3 (f i)
              · exact Or.inr (fun h2 => h ⟨h1, h2⟩)
              · exact Or.inl h1)
      rw [hfin] at hbt; exact Bool.noConfusion hbt
    | succ rem ih =>
      intro hrem hbt
      let j := 13 - (rem + 1)
      have hj13 : j < 13 := by omega
      have hmem_cands : f j ∈ (if j == 0 then [0, 2, 4, 6] else nextMasks13 ((pref13 f j).getD 0 0)) := by
        by_cases hj0 : j = 0
        · rw [hj0]; simp only [beq_self_eq_true, ↓reduceIte]
          have h0 := hf8 0 (by omega); have hf0 := hforb 0 (by omega)
          revert h0 hf0; generalize f 0 = x; intro h0 hf0
          interval_cases x <;> first | decide | (exfalso; revert hf0; decide)
        · simp only [beq_iff_eq, hj0, ↓reduceIte]
          have hg0 : (pref13 f j).getD 0 0 = f (j - 1) := pref13_getD f j 0 (by omega)
          rw [hg0]
          have ha := hadj (j - 1) (by omega)
          have hm : (j - 1 + 1) % 13 = j := by omega
          rw [hm] at ha
          exact mem_nextMasks13 (f (j - 1)) (f j) (hf8 (j - 1) (by omega)) (hf8 j hj13) ha
      have hbt' := (List.all_eq_true.mp hbt) (f j) hmem_cands
      dsimp only at hbt'
      have hfj_forb : (!forb13Ok j (f j)) = false := by simp [hforb j hj13]
      have hfj_d245 : (!d245Ok j (f j) (pref13 f j)) = false := by
        suffices h : d245Ok j (f j) (pref13 f j) = true by simp [h]
        unfold d245Ok
        simp only [Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · split_ifs with h2
          · rw [pref13_getD f j 1 (by omega)]
            have hsub : j - 1 - 1 = j - 2 := by omega
            rw [hsub]
            have hA := hd2 (j - 2) (by omega)
            have hB := hd2 j hj13
            have hm1 : (j - 2 + 2) % 13 = j := by omega
            have hm2 : (j + 11) % 13 = j - 2 := by omega
            rw [hm1] at hA; rw [hm2] at hB
            simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not]
            exact ⟨by by_cases h : pop3 (f (j - 2)) = 3
                      · exact Or.inr (by have := (hA h).1; omega)
                      · exact Or.inl h,
                   by by_cases h : pop3 (f j) = 3
                      · exact Or.inr (by have := (hB h).2; omega)
                      · exact Or.inl h⟩
          · rfl
        · split_ifs with h4
          · rw [pref13_getD f j 3 (by omega)]
            have hsub : j - 1 - 3 = j - 4 := by omega
            rw [hsub]
            have hA := hd4 (j - 4) (by omega)
            have hB := hd4 j hj13
            have hm1 : (j - 4 + 4) % 13 = j := by omega
            have hm2 : (j + 9) % 13 = j - 4 := by omega
            rw [hm1] at hA; rw [hm2] at hB
            simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not]
            exact ⟨by by_cases h : pop3 (f (j - 4)) = 3
                      · exact Or.inr (by have := (hA h).1; omega)
                      · exact Or.inl h,
                   by by_cases h : pop3 (f j) = 3
                      · exact Or.inr (by have := (hB h).2; omega)
                      · exact Or.inl h⟩
          · rfl
        · split_ifs with h5
          · rw [pref13_getD f j 4 (by omega)]
            have hsub : j - 1 - 4 = j - 5 := by omega
            rw [hsub]
            have hA := hd5 (j - 5) (by omega)
            have hB := hd5 j hj13
            have hC := h25 (j - 5) (by omega)
            have hm1 : (j - 5 + 5) % 13 = j := by omega
            have hm2 : (j + 8) % 13 = j - 5 := by omega
            rw [hm1] at hA hC; rw [hm2] at hB
            simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases h : pop3 (f (j - 5)) = 3
              · exact Or.inr (hA h).1
              · exact Or.inl h
            · by_cases h : pop3 (f j) = 3
              · exact Or.inr (hB h).2
              · exact Or.inl h
            · by_cases h : 2 ≤ pop3 (f (j - 5)) ∧ 2 ≤ pop3 (f j)
              · exact Or.inr (by have := hC h.1 h.2; simp [this])
              · exact Or.inl (by by_cases h1 : 2 ≤ pop3 (f (j - 5)); exact Or.inr (by omega); exact Or.inl h1)
          · rfl
      have hfj_pair : pair13Bad j (f j) (pref13 f j) = false := by
        have hbool : ∀ a b : Bool, ¬ (a = true ∧ b = true) → (a && b) = false := by
          intro a b h; cases a <;> cases b <;> simp_all
        by_cases hj5 : j = 5
        · simp only [pair13Bad, hj5, beq_self_eq_true, ↓reduceIte]
          rw [pref13_getD f 5 3 (by omega), show 5 - 1 - 3 = 1 by omega]
          rw [Bool.or_eq_false_iff]; exact ⟨hbool _ _ hp5, hbool _ _ hp6⟩
        · by_cases hj9 : j = 9
          · simp only [pair13Bad, hj9, beq_self_eq_true, show (9 == 5) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rw [pref13_getD f 9 8 (by omega), show 9 - 1 - 8 = 0 by omega,
                pref13_getD f 9 3 (by omega), show 9 - 1 - 3 = 5 by omega]
            rw [Bool.or_eq_false_iff]; exact ⟨hbool _ _ hp1, hbool _ _ hp4⟩
          · by_cases hj12 : j = 12
            · simp only [pair13Bad, hj12, beq_self_eq_true, show (12 == 5) = false by decide,
                show (12 == 9) = false by decide, Bool.false_eq_true, ↓reduceIte]
              rw [pref13_getD f 12 3 (by omega), show 12 - 1 - 3 = 8 by omega,
                  pref13_getD f 12 8 (by omega), show 12 - 1 - 8 = 3 by omega]
              rw [Bool.or_eq_false_iff]; exact ⟨hbool _ _ hp2, hbool _ _ hp3⟩
            · simp only [pair13Bad, beq_iff_eq, hj5, hj9, hj12, ↓reduceIte]
      have hnlost_eq :
          (if j ≥ 2 then lostPref j +
              (1 - charge13 (pop3 ((pref13 f j).getD 1 0)) (pop3 ((pref13 f j).getD 0 0)) (pop3 (f j)))
            else lostPref j) = lostPref (j + 1) := by
        by_cases hj2 : j ≥ 2
        · rw [if_pos hj2, pref13_getD f j 1 (by omega), pref13_getD f j 0 (by omega)]
          have hs1 : j - 1 - 1 = (j - 1 + 12) % 13 := by omega
          have hs2 : j = (j - 1 + 1) % 13 := by omega
          rw [hs1, show j - 1 - 0 = j - 1 by omega]
          have hterm : 1 - charge13 (pop3 (f ((j - 1 + 12) % 13))) (pop3 (f (j - 1))) (pop3 (f j)) =
              lossAt (j - 1) := by dsimp only [lossAt]; rw [← hs2]
          rw [hterm]
          dsimp only [lostPref]
          by_cases hj2eq : j = 2
          · rw [hj2eq]; simp only [show 2 ≤ 2 by omega, ↓reduceIte, show ¬ (2 + 1 ≤ 2) by omega,
              show 2 + 1 - 1 = 2 by omega, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, zero_add]
          · rw [if_neg (by omega), if_neg (by omega)]
            have hico : Finset.Ico 1 j = insert (j - 1) (Finset.Ico 1 (j - 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [show j + 1 - 1 = j by omega, hico, Finset.sum_insert (by simp)]
            omega
        · rw [if_neg hj2]
          dsimp only [lostPref]
          rw [if_pos (by omega), if_pos (by omega)]
      have hnlost_lt : ¬ (lostPref (j + 1) ≥ 2) := by
        have := hlostPref_le (j + 1) (by omega); omega
      change (if !forb13Ok j (f j) then true
        else if !d245Ok j (f j) (pref13 f j) then true
        else if pair13Bad j (f j) (pref13 f j) then true
        else
          let nlost := if j ≥ 2 then
              lostPref j + (1 - charge13 (pop3 ((pref13 f j).getD 1 0)) (pop3 ((pref13 f j).getD 0 0)) (pop3 (f j)))
            else lostPref j
          if nlost ≥ 2 then true
          else bt13 rem (f j :: pref13 f j) nlost) = true at hbt'
      simp only [hfj_forb, hfj_d245, hfj_pair, Bool.false_eq_true, ↓reduceIte, hnlost_eq, hnlost_lt] at hbt'
      have hstep : 13 - rem = j + 1 := by omega
      have hpref_cons : f j :: pref13 f j = pref13 f (13 - rem) := by rw [hstep]; rfl
      rw [hpref_cons, ← hstep] at hbt'
      exact ih (by omega) hbt'
  exact hmain 13 (le_refl 13) bt13_check

/-- Exact sharp bound `e(O) <= 26` (`Eord.card <= 52`) on `C_13` avoiding `C_11`. -/
private lemma c13_rot_props {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} (g : ZMod 13 ↪ V) (hgmem : ∀ z, g z ∈ U) (hgadj : ∀ z, G.Adj (g z) (g (z + 1)))
    (hno : ¬ (cycleGraph 11 ⊑ G.induce U)) :
    let m : ZMod 13 → ℕ := fun j =>
      (if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
      (if hasChZ G g 7 (4 * j) 6 then 2 else 0) +
      (if hasChZ G g 7 (4 * j) 8 then 4 else 0)
    let u : ZMod 13 → ℕ := fun j =>
      (if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
      (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
      (if hasChZ G g 7 (4 * j) 8 then 1 else 0)
    (∀ j, u j ≤ 3) ∧
    (∀ j, adj13Ok (m j) (m (j + 1)) = true) ∧
    (∀ j, 2 ≤ u j → u (j + 1) = 0 ∧ u (j - 1) = 0) ∧
    (∀ j, u j = 3 → u (j + 2) ≤ 1 ∧ u (j - 2) ≤ 1) ∧
    (∀ j, u j = 3 → u (j + 4) ≤ 1 ∧ u (j - 4) ≤ 1) ∧
    (∀ j, u j = 3 → u (j + 5) = 0 ∧ u (j - 5) = 0) ∧
    (∀ j, 2 ≤ u j → 2 ≤ u (j + 5) → m j = 3 ∧ m (j + 5) = 3) := by
  intro m u
  have h2inv : (2 : ZMod 13) * 7 = 1 := by decide
  have hrules := c13_shift_u0_rules g hgmem hgadj hno
  have hcr : ∀ (j : ZMod 13) (g1 g2 : ℕ),
      (g1 = 4 ∨ g1 = 6 ∨ g1 = 8) → (g2 = 4 ∨ g2 = 6 ∨ g2 = 8) →
      (g2 = g1 ∨ g2 = g1 + 2 ∨ g1 = g2 + 2) →
      hasChZ G g 7 (4 * j) g1 → hasChZ G g 7 (4 * (j + 1)) g2 → False := by
    intro j g1 g2 hg1 hg2 hrel h1 h2
    have heq : 4 * (j + 1) = 4 * j + 4 := by ring
    rw [heq] at h2
    exact d1_cross_zmod (by omega) g hgmem hgadj hno 7 h2inv (4 * j) g1 g2
      (by omega) (by omega) (by omega) (by omega) hrel h1 h2
  have hadj_m : ∀ j, adj13Ok (m j) (m (j + 1)) = true := by
    intro j
    have h44 := hcr j 4 4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    have h46 := hcr j 4 6 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    have h64 := hcr j 6 4 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
    have h66 := hcr j 6 6 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
    have h68 := hcr j 6 8 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    have h86 := hcr j 8 6 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    have h88 := hcr j 8 8 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    dsimp only [m, adj13Ok]
    by_cases a4 : hasChZ G g 7 (4 * j) 4 <;>
    by_cases a6 : hasChZ G g 7 (4 * j) 6 <;>
    by_cases a8 : hasChZ G g 7 (4 * j) 8 <;>
    by_cases b4 : hasChZ G g 7 (4 * (j + 1)) 4 <;>
    by_cases b6 : hasChZ G g 7 (4 * (j + 1)) 6 <;>
    by_cases b8 : hasChZ G g 7 (4 * (j + 1)) 8 <;>
    simp only [a4, a6, a8, b4, b6, b8, ↓reduceIte] <;>
    first
      | rfl
      | (exfalso; exact h44 a4 b4)
      | (exfalso; exact h46 a4 b6)
      | (exfalso; exact h64 a6 b4)
      | (exfalso; exact h66 a6 b6)
      | (exfalso; exact h68 a6 b8)
      | (exfalso; exact h86 a8 b6)
      | (exfalso; exact h88 a8 b8)
  have hu1 : ∀ j, 2 ≤ u j → u (j + 1) = 0 ∧ u (j - 1) = 0 := by
    intro j hj2
    constructor
    · have ha := hadj_m j
      dsimp only [m, u, adj13Ok] at ha hj2 ⊢
      by_cases a4 : hasChZ G g 7 (4 * j) 4 <;> by_cases a6 : hasChZ G g 7 (4 * j) 6 <;>
      by_cases a8 : hasChZ G g 7 (4 * j) 8 <;> by_cases b4 : hasChZ G g 7 (4 * (j + 1)) 4 <;>
      by_cases b6 : hasChZ G g 7 (4 * (j + 1)) 6 <;> by_cases b8 : hasChZ G g 7 (4 * (j + 1)) 8 <;>
      simp only [a4, a6, a8, b4, b6, b8, ↓reduceIte] at ha hj2 ⊢ <;>
      (try omega) <;> (try exact absurd ha (by decide))
    · have ha := hadj_m (j - 1)
      rw [sub_add_cancel] at ha
      dsimp only [m, u, adj13Ok] at ha hj2 ⊢
      by_cases a4 : hasChZ G g 7 (4 * (j - 1)) 4 <;> by_cases a6 : hasChZ G g 7 (4 * (j - 1)) 6 <;>
      by_cases a8 : hasChZ G g 7 (4 * (j - 1)) 8 <;> by_cases b4 : hasChZ G g 7 (4 * j) 4 <;>
      by_cases b6 : hasChZ G g 7 (4 * j) 6 <;> by_cases b8 : hasChZ G g 7 (4 * j) 8 <;>
      simp only [a4, a6, a8, b4, b6, b8, ↓reduceIte] at ha hj2 ⊢ <;>
      (try omega) <;> (try exact absurd ha (by decide))
  have hu2 : ∀ j, u j = 3 → u (j + 2) ≤ 1 ∧ u (j - 2) ≤ 1 := by
    have hfwd : ∀ (g' : ZMod 13 ↪ V), (∀ z, g' z ∈ U) → (∀ z, G.Adj (g' z) (g' (z + 1))) →
        ∀ j : ZMod 13, hasChZ G g' 7 (4 * j) 4 → hasChZ G g' 7 (4 * j) 6 → hasChZ G g' 7 (4 * j) 8 →
        (if hasChZ G g' 7 (4 * (j + 2)) 4 then 1 else 0) +
        (if hasChZ G g' 7 (4 * (j + 2)) 6 then 1 else 0) +
        (if hasChZ G g' 7 (4 * (j + 2)) 8 then 1 else 0) ≤ 1 := by
      intro g' hgm hga j h4 h6 h8
      have h4ch : ∀ ga gb, (ga = 4 ∨ ga = 6) → (gb = 6 ∨ gb = 8) → ga < gb →
          hasChZ G g' 7 (4 * (j + 2)) ga → hasChZ G g' 7 (4 * (j + 2)) gb → False := by
        intro ga gb hga1 hgb1 hlt ha hb
        have hs8 : 4 * (j + 2) = 4 * j + 8 := by ring
        rcases hga1 with rfl | rfl <;> rcases hgb1 with rfl | rfl
        · -- j has (4,8), j+2 has (4,6): reflect g' so -(4*(j+2)) + 8 = -(4*j)!
          let gr : ZMod 13 ↪ V := ⟨fun z => g' (-z), fun a b h => neg_inj.mp (g'.injective h)⟩
          have hgra : ∀ z, G.Adj (gr z) (gr (z + 1)) := fun z => by
            show G.Adj (g' (-z)) (g' (-(z + 1)))
            have : -z = -(z + 1) + 1 := by ring
            rw [this]; exact (hga _).symm
          have href : ∀ s g0, hasChZ G gr 7 s g0 ↔ hasChZ G g' 7 (-s) g0 := by
            intro s g0; show G.Adj (g' (-(7 * (s - (g0 : ZMod 13))))) (g' (-(7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13)))) ↔
              G.Adj (g' (7 * (-s - (g0 : ZMod 13)))) (g' (7 * (-s - (g0 : ZMod 13)) + (g0 : ZMod 13)))
            have h1 : -(7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13)) = 7 * (-s - (g0 : ZMod 13)) := by
              have hc : (1 : ZMod 13) = 7 * 2 := by decide
              linear_combination -(congrArg (· * (g0 : ZMod 13)) hc)
            have h2 : -(7 * (s - (g0 : ZMod 13))) = 7 * (-s - (g0 : ZMod 13)) + (g0 : ZMod 13) := by linear_combination h1
            rw [h1, h2, SimpleGraph.adj_comm]
          have hr1 : hasChZ G gr 7 (-(4 * (j + 2))) 4 := (href _ 4).mpr (by simpa using ha)
          have hr2 : hasChZ G gr 7 (-(4 * (j + 2))) 6 := (href _ 6).mpr (by simpa using hb)
          have hneg : -(-(4 * (j + 2)) + 8) = 4 * j := by ring
          have hr3 : hasChZ G gr 7 (-(4 * (j + 2)) + 8) 4 := (href _ 4).mpr (hneg.symm ▸ h4)
          have hr4 : hasChZ G gr 7 (-(4 * (j + 2)) + 8) 8 := (href _ 8).mpr (hneg.symm ▸ h8)
          exact d1_4ch_zmod (by omega) gr (fun z => hgm _) hgra hno 7 h2inv (-(4 * (j + 2))) 4 4
            (by omega) (by omega) (Or.inl rfl) hr1 hr2 hr3 hr4
        · rw [hs8] at ha hb
          exact d1_4ch_zmod (by omega) g' hgm hga hno 7 h2inv (4 * j) 4 4
            (by omega) (by omega) (Or.inl rfl) h4 h6 ha hb
        · omega
        · let gr : ZMod 13 ↪ V := ⟨fun z => g' (-z), fun a b h => neg_inj.mp (g'.injective h)⟩
          have hgra : ∀ z, G.Adj (gr z) (gr (z + 1)) := fun z => by
            show G.Adj (g' (-z)) (g' (-(z + 1)))
            have : -z = -(z + 1) + 1 := by ring
            rw [this]; exact (hga _).symm
          have href : ∀ s g0, hasChZ G gr 7 s g0 ↔ hasChZ G g' 7 (-s) g0 := by
            intro s g0; show G.Adj (g' (-(7 * (s - (g0 : ZMod 13))))) (g' (-(7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13)))) ↔
              G.Adj (g' (7 * (-s - (g0 : ZMod 13)))) (g' (7 * (-s - (g0 : ZMod 13)) + (g0 : ZMod 13)))
            have h1 : -(7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13)) = 7 * (-s - (g0 : ZMod 13)) := by
              have hc : (1 : ZMod 13) = 7 * 2 := by decide
              linear_combination -(congrArg (· * (g0 : ZMod 13)) hc)
            have h2 : -(7 * (s - (g0 : ZMod 13))) = 7 * (-s - (g0 : ZMod 13)) + (g0 : ZMod 13) := by linear_combination h1
            rw [h1, h2, SimpleGraph.adj_comm]
          have hr1 : hasChZ G gr 7 (-(4 * (j + 2))) 6 := (href _ 6).mpr (by simpa using ha)
          have hr2 : hasChZ G gr 7 (-(4 * (j + 2))) 8 := (href _ 8).mpr (by simpa using hb)
          have hneg : -(-(4 * (j + 2)) + 8) = 4 * j := by ring
          have hr3 : hasChZ G gr 7 (-(4 * (j + 2)) + 8) 4 := (href _ 4).mpr (hneg.symm ▸ h4)
          have hr4 : hasChZ G gr 7 (-(4 * (j + 2)) + 8) 8 := (href _ 8).mpr (hneg.symm ▸ h8)
          exact d1_4ch_zmod (by omega) gr (fun z => hgm _) hgra hno 7 h2inv (-(4 * (j + 2))) 4 6
            (by omega) (by omega) (Or.inr rfl) hr1 hr2 hr3 hr4
      by_contra hgt
      push Not at hgt
      by_cases b4 : hasChZ G g' 7 (4 * (j + 2)) 4 <;>
      by_cases b6 : hasChZ G g' 7 (4 * (j + 2)) 6 <;>
      by_cases b8 : hasChZ G g' 7 (4 * (j + 2)) 8 <;>
      simp only [b4, b6, b8, ↓reduceIte] at hgt
      · exact h4ch 4 6 (Or.inl rfl) (Or.inl rfl) (by omega) b4 b6
      · exact h4ch 4 6 (Or.inl rfl) (Or.inl rfl) (by omega) b4 b6
      · exact h4ch 4 8 (Or.inl rfl) (Or.inr rfl) (by omega) b4 b8
      · omega
      · exact h4ch 6 8 (Or.inr rfl) (Or.inr rfl) (by omega) b6 b8
      · omega
      · omega
      · omega
    intro j hj3
    have h4 : hasChZ G g 7 (4 * j) 4 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    have h6 : hasChZ G g 7 (4 * j) 6 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    have h8 : hasChZ G g 7 (4 * j) 8 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    refine ⟨hfwd g hgmem hgadj j h4 h6 h8, ?_⟩
    let gr : ZMod 13 ↪ V := ⟨fun z => g (-z), fun a b h => neg_inj.mp (g.injective h)⟩
    have hgra : ∀ z, G.Adj (gr z) (gr (z + 1)) := fun z => by
      show G.Adj (g (-z)) (g (-(z + 1)))
      have : -z = -(z + 1) + 1 := by ring
      rw [this]; exact (hgadj _).symm
    have href : ∀ s g0, hasChZ G gr 7 s g0 ↔ hasChZ G g 7 (-s) g0 := by
      intro s g0
      show G.Adj (g (-(7 * (s - (g0 : ZMod 13))))) (g (-(7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13)))) ↔
        G.Adj (g (7 * (-s - (g0 : ZMod 13)))) (g (7 * (-s - (g0 : ZMod 13)) + (g0 : ZMod 13)))
      have h1 : -(7 * (s - (g0 : ZMod 13)) + (g0 : ZMod 13)) = 7 * (-s - (g0 : ZMod 13)) := by
        have hc : (1 : ZMod 13) = 7 * 2 := by decide
        linear_combination -(congrArg (· * (g0 : ZMod 13)) hc)
      have h2 : -(7 * (s - (g0 : ZMod 13))) = 7 * (-s - (g0 : ZMod 13)) + (g0 : ZMod 13) := by linear_combination h1
      rw [h1, h2, SimpleGraph.adj_comm]
    have hr := hfwd gr (fun z => hgmem _) hgra (-j)
      ((href _ 4).mpr (by rw [show -(4 * -j) = 4 * j by ring]; exact h4))
      ((href _ 6).mpr (by rw [show -(4 * -j) = 4 * j by ring]; exact h6))
      ((href _ 8).mpr (by rw [show -(4 * -j) = 4 * j by ring]; exact h8))
    have he4 : -(4 * (-j + 2)) = 4 * (j - 2) := by ring
    simpa only [href, he4] using hr
  refine ⟨fun j => by dsimp only [u]; split_ifs <;> omega, hadj_m, hu1, hu2, ?_, ?_, ?_⟩
  · intro j hj3
    have h4 : hasChZ G g 7 (4 * j) 4 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    have h6 : hasChZ G g 7 (4 * j) 6 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    have h8 : hasChZ G g 7 (4 * j) 8 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    have r := hrules.1 j h4 h6 h8
    refine ⟨?_, ?_⟩
    · dsimp only [u]; simp only [r.2.2.1.1, ↓reduceIte]
      by_cases a4 : hasChZ G g 7 (4 * (j + 4)) 4 <;> by_cases a6 : hasChZ G g 7 (4 * (j + 4)) 6
      · exact absurd ⟨a4, a6⟩ r.2.2.1.2
      · simp [a4, a6]
      · simp [a4, a6]
      · simp [a4, a6]
    · dsimp only [u]; simp only [r.2.2.2.1, ↓reduceIte]
      by_cases a4 : hasChZ G g 7 (4 * (j - 4)) 4 <;> by_cases a6 : hasChZ G g 7 (4 * (j - 4)) 6
      · exact absurd ⟨a4, a6⟩ r.2.2.2.2
      · simp [a4, a6]
      · simp [a4, a6]
      · simp [a4, a6]
  · intro j hj3
    have h4 : hasChZ G g 7 (4 * j) 4 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    have h6 : hasChZ G g 7 (4 * j) 6 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    have h8 : hasChZ G g 7 (4 * j) 8 := by dsimp only [u] at hj3; by_contra h; simp [h] at hj3; split_ifs at hj3 <;> omega
    have r := hrules.1 j h4 h6 h8
    exact ⟨by dsimp only [u]; simp [r.1.1, r.1.2.1, r.1.2.2],
           by dsimp only [u]; simp [r.2.1.1, r.2.1.2.1, r.2.1.2.2]⟩
  · intro j hj2 h52
    dsimp only [m, u] at hj2 h52 ⊢
    by_cases a4 : hasChZ G g 7 (4 * j) 4 <;> by_cases a6 : hasChZ G g 7 (4 * j) 6 <;>
    by_cases a8 : hasChZ G g 7 (4 * j) 8 <;>
    by_cases b4 : hasChZ G g 7 (4 * (j + 5)) 4 <;> by_cases b6 : hasChZ G g 7 (4 * (j + 5)) 6 <;>
    by_cases b8 : hasChZ G g 7 (4 * (j + 5)) 8 <;>
    simp only [a4, a6, a8, b4, b6, b8, ↓reduceIte] at hj2 h52 ⊢ <;>
    first
      | omega
      | exact ⟨by decide, by decide⟩
      | exact False.elim (hrules.2.1 j ⟨a8, Or.inl a4⟩ (Or.inl ⟨b4, b6⟩))
      | exact False.elim (hrules.2.1 j ⟨a8, Or.inl a4⟩ (Or.inr (Or.inl ⟨b4, b8⟩)))
      | exact False.elim (hrules.2.1 j ⟨a8, Or.inl a4⟩ (Or.inr (Or.inr ⟨b6, b8⟩)))
      | exact False.elim (hrules.2.1 j ⟨a8, Or.inr a6⟩ (Or.inl ⟨b4, b6⟩))
      | exact False.elim (hrules.2.1 j ⟨a8, Or.inr a6⟩ (Or.inr (Or.inl ⟨b4, b8⟩)))
      | exact False.elim (hrules.2.1 j ⟨a8, Or.inr a6⟩ (Or.inr (Or.inr ⟨b6, b8⟩)))
      | exact False.elim (hrules.2.2 j ⟨a4, a6⟩ ⟨b8, Or.inl b4⟩)
      | exact False.elim (hrules.2.2 j ⟨a4, a6⟩ ⟨b8, Or.inr b6⟩)
-- Case split on S2.card <= 1 vs S2.card = 2!

private lemma c13_sum_le12 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} (g : ZMod 13 ↪ V) (hgm : ∀ z, g z ∈ U) (hga : ∀ z, G.Adj (g z) (g (z + 1)))
    (hno : ¬ (cycleGraph 11 ⊑ G.induce U)) :
    ∑ j : ZMod 13,
      ((if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
       (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
       (if hasChZ G g 7 (4 * j) 8 then 1 else 0)) ≤ 12 := by
  have hp := c13_rot_props g hgm hga hno
  set m : ZMod 13 → ℕ := fun j =>
    (if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
    (if hasChZ G g 7 (4 * j) 6 then 2 else 0) +
    (if hasChZ G g 7 (4 * j) 8 then 4 else 0)
  set u : ZMod 13 → ℕ := fun j =>
    (if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
    (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
    (if hasChZ G g 7 (4 * j) 8 then 1 else 0)
  have hsum_le13 : ∑ j : ZMod 13, u j ≤ 13 :=
    local_discharging_zmod u hp.1 hp.2.2.1 hp.2.2.2.1
  have hsum_ne13 : ∑ j : ZMod 13, u j ≠ 13 := by
    intro h13
    -- Define charge c j <= 1 with ∑ c j = ∑ u j = 13, so c j = 1 for all j!
    let c : ZMod 13 → ℤ := fun j =>
      (u j : ℤ) - (if 2 ≤ u j then 1 else 0) - (if u j = 3 then 1 else 0) +
      (if 2 ≤ u (j - 1) then 1 else 0) + (if u (j + 1) = 3 then 1 else 0)
    have hc_sum : ∑ j : ZMod 13, c j = 13 := by
      have hs1 : ∑ j : ZMod 13, (if 2 ≤ u (j - 1) then (1 : ℤ) else 0) =
          ∑ j : ZMod 13, (if 2 ≤ u j then (1 : ℤ) else 0) :=
        Fintype.sum_equiv (Equiv.subRight (1 : ZMod 13)) _ _ (fun _ => rfl)
      have hs2 : ∑ j : ZMod 13, (if u (j + 1) = 3 then (1 : ℤ) else 0) =
          ∑ j : ZMod 13, (if u j = 3 then (1 : ℤ) else 0) :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod 13)) _ _ (fun _ => rfl)
      have huZ : (∑ j : ZMod 13, (u j : ℤ)) = 13 := by exact_mod_cast h13
      simp only [c, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2]
      linarith
    have hc_le1 : ∀ j : ZMod 13, c j ≤ 1 := by
      intro j
      have h3 := hp.1 j
      by_cases h3e : u j = 3
      · have hnb := hp.2.2.1 j (by omega); simp only [c, h3e, hnb.1, hnb.2]; norm_num
      · by_cases h2e : u j = 2
        · have hnb := hp.2.2.1 j (by omega); simp only [c, h2e, hnb.1, hnb.2]; norm_num
        · by_cases h1e : u j = 1
          · have hm : ¬ (2 ≤ u (j - 1)) := fun h => by
              have := (hp.2.2.1 (j - 1) h).1; rw [sub_add_cancel] at this; omega
            have hp3 : u (j + 1) ≠ 3 := fun h => by
              have := (hp.2.2.1 (j + 1) (by omega)).2; rw [add_sub_cancel_right] at this; omega
            simp only [c, h1e, hm, hp3]; norm_num
          · have h0e : u j = 0 := by omega
            by_cases hp3 : u (j + 1) = 3
            · have hm1 : u (j - 1) ≤ 1 := by
                have := (hp.2.2.2.1 (j + 1) hp3).2
                rw [show j + 1 - 2 = j - 1 by ring] at this; exact this
              have hm : ¬ (2 ≤ u (j - 1)) := by omega
              simp only [c, h0e, hp3, hm]; norm_num
            · simp only [c, h0e, hp3]; split_ifs <;> norm_num
    have hc_eq1 : ∀ j : ZMod 13, c j = 1 := by
      intro j
      by_contra hne
      have hlt : c j < 1 := lt_of_le_of_ne (hc_le1 j) hne
      have hsum_lt : ∑ i : ZMod 13, c i < ∑ _i : ZMod 13, (1 : ℤ) :=
        Finset.sum_lt_sum (fun i _ => hc_le1 i) ⟨j, Finset.mem_univ j, hlt⟩
      simp [ZMod.card] at hsum_lt; omega
    -- Can there be any j0 with u j0 = 3?
    by_cases hex3 : ∃ j0 : ZMod 13, u j0 = 3
    · obtain ⟨j0, hj0⟩ := hex3
      have h4p := (hp.2.2.2.2.1 j0 hj0).1
      have h4m := (hp.2.2.2.2.1 j0 hj0).2
      have h5p := (hp.2.2.2.2.2.1 j0 hj0).1
      have h5m := (hp.2.2.2.2.2.1 j0 hj0).2
      -- c(j0 + 5) = 1 with u(j0 + 5) = 0 and u(j0 + 4) <= 1 forces u(j0 + 6) = 3!
      have hc5 := hc_eq1 (j0 + 5)
      simp only [c, h5p, show j0 + 5 - 1 = j0 + 4 by ring, show j0 + 5 + 1 = j0 + 6 by ring,
        show ¬ (2 ≤ u (j0 + 4)) by omega] at hc5
      have hu6 : u (j0 + 6) = 3 := by by_contra h; simp [h] at hc5
      have hu7 : u (j0 + 7) = 0 := by
        have := (hp.2.2.1 (j0 + 6) (by omega)).1
        rwa [show j0 + 6 + 1 = j0 + 7 by ring] at this
      -- Now c(j0 - 5) = c(j0 + 8) = 1 contradicts u(j0 + 8) = 0, u(j0 + 7) = 0, u(j0 + 9) = u(j0 - 4) <= 1!
      have hc8 := hc_eq1 (j0 - 5)
      have h8m1 : j0 - 5 - 1 = j0 + 7 := by
        have : (7 : ZMod 13) = -6 := by decide
        linear_combination -this
      have h8p1 : j0 - 5 + 1 = j0 - 4 := by ring
      simp only [c, h5m, h8m1, h8p1, hu7, show ¬ (2 ≤ (0 : ℕ)) by omega,
        show u (j0 - 4) ≠ 3 by omega] at hc8
      norm_num at hc8
    · push Not at hex3
      -- No j has u j = 3! Can any j have u j = 2?
      by_cases hex2 : ∃ j0 : ZMod 13, u j0 = 2
      · obtain ⟨j0, hj0⟩ := hex2
        -- If u j = 2 then u(j - 1) = 0, so c(j - 1) = 1 with u j != 3 forces u(j - 2) = 2!
        have hstep2 : ∀ j : ZMod 13, u j = 2 → u (j - 2) = 2 := by
          intro j hj
          have hm1 := (hp.2.2.1 j (by omega)).2
          have hcm1 := hc_eq1 (j - 1)
          have hne3 := hex3 j
          have hle3 := hp.1 (j - 2)
          have hne3' := hex3 (j - 2)
          simp only [c, hm1, sub_add_cancel, show j - 1 - 1 = j - 2 by ring, hne3] at hcm1
          by_contra hne2
          have : ¬ (2 ≤ u (j - 2)) := by omega
          simp [this] at hcm1
        have h1 := hstep2 j0 hj0
        have h2 := hstep2 (j0 - 2) h1
        have h3 := hstep2 (j0 - 2 - 2) h2
        have h4 := hstep2 (j0 - 2 - 2 - 2) h3
        have h5 := hstep2 (j0 - 2 - 2 - 2 - 2) h4
        have h6 := hstep2 (j0 - 2 - 2 - 2 - 2 - 2) h5
        have heq1 : j0 - 2 - 2 - 2 - 2 - 2 - 2 = j0 + 1 := by
          have : (-12 : ZMod 13) = 1 := by decide
          linear_combination this
        rw [heq1] at h6
        have h0 := (hp.2.2.1 j0 (by omega)).1
        omega
      · push Not at hex2
        -- Every j has u j <= 1; since ∑ u j = 13, every j has u j = 1!
        have hu_le1 : ∀ j : ZMod 13, u j ≤ 1 := fun j => by
          have := hp.1 j; have := hex3 j; have := hex2 j; omega
        have hu_eq1 : ∀ j : ZMod 13, u j = 1 := by
          intro j; by_contra hne
          have hlt : u j < 1 := by have := hu_le1 j; omega
          have hlt_sum : ∑ i : ZMod 13, u i < ∑ _i : ZMod 13, (1 : ℕ) :=
            Finset.sum_lt_sum (fun i _ => hu_le1 i) ⟨j, Finset.mem_univ j, hlt⟩
          simp [ZMod.card] at hlt_sum; omega
        -- With u j = 1 for all j, adj13Ok forces m(j) ∈ {1, 4} and m(j+1) ≠ m(j)!
        have halt : ∀ j : ZMod 13, (m j = 1 ∧ m (j + 1) = 4) ∨ (m j = 4 ∧ m (j + 1) = 1) := by
          intro j
          have ha := hp.2.1 j
          have h1 := hu_eq1 j; have h2 := hu_eq1 (j + 1)
          dsimp only [m, u, adj13Ok] at ha h1 h2 ⊢
          by_cases a4 : hasChZ G g 7 (4 * j) 4 <;> by_cases a6 : hasChZ G g 7 (4 * j) 6 <;>
          by_cases a8 : hasChZ G g 7 (4 * j) 8 <;>
          by_cases b4 : hasChZ G g 7 (4 * (j + 1)) 4 <;> by_cases b6 : hasChZ G g 7 (4 * (j + 1)) 6 <;>
          by_cases b8 : hasChZ G g 7 (4 * (j + 1)) 8 <;>
          simp only [a4, a6, a8, b4, b6, b8, ↓reduceIte] at ha h1 h2 ⊢ <;>
          (try omega) <;> (try exact absurd ha (by decide)) <;> simp
        have hstep_eq : ∀ j : ZMod 13, m (j + 2) = m j := fun j => by
          rcases halt j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases halt (j + 1) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
            rw [show j + 1 + 1 = j + 2 by ring] at h4 <;> omega
        have hm0 : m 2 = m 0 := by simpa using hstep_eq 0
        have hm2 : m 4 = m 2 := by rw [show (4 : ZMod 13) = 2 + 2 by decide]; exact hstep_eq 2
        have hm4 : m 6 = m 4 := by rw [show (6 : ZMod 13) = 4 + 2 by decide]; exact hstep_eq 4
        have hm6 : m 8 = m 6 := by rw [show (8 : ZMod 13) = 6 + 2 by decide]; exact hstep_eq 6
        have hm8 : m 10 = m 8 := by rw [show (10 : ZMod 13) = 8 + 2 by decide]; exact hstep_eq 8
        have hm10 : m 12 = m 10 := by rw [show (12 : ZMod 13) = 10 + 2 by decide]; exact hstep_eq 10
        have hm12 : m 1 = m 12 := by rw [show (1 : ZMod 13) = 12 + 2 by decide]; exact hstep_eq 12
        rcases halt 0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp at h1 <;> omega
  change ∑ j : ZMod 13, u j ≤ 12
  omega

private lemma c13_sum_le11_of_02_13 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} (g : ZMod 13 ↪ V) (hgm : ∀ z, g z ∈ U) (hga : ∀ z, G.Adj (g z) (g (z + 1)))
    (hno : ¬ (cycleGraph 11 ⊑ G.induce U))
    (he02 : G.Adj (g 0) (g 2)) (he13 : G.Adj (g 1) (g 3)) :
    ∑ j : ZMod 13,
      ((if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
       (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
       (if hasChZ G g 7 (4 * j) 8 then 1 else 0)) ≤ 11 := by
  have hp := c13_rot_props g hgm hga hno
  set m : ZMod 13 → ℕ := fun j =>
    (if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
    (if hasChZ G g 7 (4 * j) 6 then 2 else 0) +
    (if hasChZ G g 7 (4 * j) 8 then 4 else 0)
  set u : ZMod 13 → ℕ := fun j =>
    (if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
    (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
    (if hasChZ G g 7 (4 * j) 8 then 1 else 0)
  change ∑ j : ZMod 13, u j ≤ 11
  by_contra hgt11
  push Not at hgt11
  -- Part B: 6 single-chord prohibitions
  have hch_eq : ∀ (j : ZMod 13) (k : ℕ) (a b : ZMod 13),
      7 * (4 * j - (k : ZMod 13)) = a → a + (k : ZMod 13) = b →
      (hasChZ G g 7 (4 * j) k ↔ G.Adj (g a) (g b)) := fun j k a b ha hb => by
    simp only [hasChZ_13_eq, ha, hb]
  have hnf04 : ¬ hasChZ G g 7 (4 * 0) 4 := fun h => by
    rw [hch_eq 0 4 11 2 (by decide) (by decide)] at h
    exact c11_of_zmod13_list g hgm hga hno [(1,3),(11,2)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)
      [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 2] (by decide)
  have hnf24 : ¬ hasChZ G g 7 (4 * 2) 4 := fun h => by
    rw [hch_eq 2 4 2 6 (by decide) (by decide)] at h
    exact c11_of_zmod13_list g hgm hga hno [(1,3),(2,6)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)
      [0, 12, 11, 10, 9, 8, 7, 6, 2, 3, 1] (by decide)
  have hnf64 : ¬ hasChZ G g 7 (4 * 6) 4 := fun h => by
    rw [hch_eq 6 4 10 1 (by decide) (by decide)] at h
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(10,1)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)
      [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1] (by decide)
  have hnf84 : ¬ hasChZ G g 7 (4 * 8) 4 := fun h => by
    rw [hch_eq 8 4 1 5 (by decide) (by decide)] at h
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(1,5)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption)
      [0, 12, 11, 10, 9, 8, 7, 6, 5, 1, 2] (by decide)
  have hnf38 : ¬ hasChZ G g 7 (4 * 3) 8 := fun h => by
    rw [hch_eq 3 8 2 10 (by decide) (by decide)] at h
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(1,3),(2,10)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      [0, 2, 10, 9, 8, 7, 6, 5, 4, 3, 1] (by decide)
  have hnf58 : ¬ hasChZ G g 7 (4 * 5) 8 := fun h => by
    rw [hch_eq 5 8 6 1 (by decide) (by decide)] at h
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(1,3),(6,1)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      [0, 12, 11, 10, 9, 8, 7, 6, 1, 3, 2] (by decide)
  -- Part C: 6 two-chord prohibitions
  have hpr1 : ¬ (hasChZ G g 7 (4 * 0) 8 ∧ hasChZ G g 7 (4 * 9) 4) := fun ⟨h1, h2⟩ => by
    rw [hch_eq 0 8 9 4 (by decide) (by decide)] at h1
    rw [hch_eq 9 4 3 7 (by decide) (by decide)] at h2
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(9,4),(3,7)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      [0, 12, 11, 10, 9, 4, 5, 6, 7, 3, 2] (by decide)
  have hpr2 : ¬ (hasChZ G g 7 (4 * 8) 8 ∧ hasChZ G g 7 (4 * 12) 4) := fun ⟨h1, h2⟩ => by
    rw [hch_eq 8 8 12 7 (by decide) (by decide)] at h1
    rw [hch_eq 12 4 9 0 (by decide) (by decide)] at h2
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(12,7),(9,0)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      [0, 9, 10, 11, 12, 7, 6, 5, 4, 3, 2] (by decide)
  have hpr3 : ¬ (hasChZ G g 7 (4 * 3) 4 ∧ hasChZ G g 7 (4 * 12) 8) := fun ⟨h1, h2⟩ => by
    rw [hch_eq 3 4 4 8 (by decide) (by decide)] at h1
    rw [hch_eq 12 8 7 2 (by decide) (by decide)] at h2
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(4,8),(7,2)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      [0, 12, 11, 10, 9, 8, 4, 5, 6, 7, 2] (by decide)
  have hpr4 : ¬ (hasChZ G g 7 (4 * 5) 4 ∧ hasChZ G g 7 (4 * 9) 8) := fun ⟨h1, h2⟩ => by
    rw [hch_eq 5 4 8 12 (by decide) (by decide)] at h1
    rw [hch_eq 9 8 1 9 (by decide) (by decide)] at h2
    exact c11_of_zmod13_list g hgm hga hno [(1,3),(8,12),(1,9)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      [1, 9, 10, 11, 12, 8, 7, 6, 5, 4, 3] (by decide)
  have hpr5 : ¬ (hasChZ G g 7 (4 * 1) 6 ∧ hasChZ G g 7 (4 * 5) 6) := fun ⟨h1, h2⟩ => by
    rw [hch_eq 1 6 12 5 (by decide) (by decide)] at h1
    rw [hch_eq 5 6 7 0 (by decide) (by decide)] at h2
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(12,5),(7,0)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      [0, 7, 8, 9, 10, 11, 12, 5, 4, 3, 2] (by decide)
  have hpr6 : ¬ (hasChZ G g 7 (4 * 1) 8 ∧ hasChZ G g 7 (4 * 5) 4) := fun ⟨h1, h2⟩ => by
    rw [hch_eq 1 8 11 6 (by decide) (by decide)] at h1
    rw [hch_eq 5 4 8 12 (by decide) (by decide)] at h2
    exact c11_of_zmod13_list g hgm hga hno [(0,2),(11,6),(8,12)]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption)
      [0, 12, 8, 9, 10, 11, 6, 5, 4, 3, 2] (by decide)
  -- Connect m / u on ZMod 13 to fn : ℕ → ℕ and invoke bt13_sound!
  let fn : ℕ → ℕ := fun j => m (j : ZMod 13)
  have hpop_eq : ∀ j : ZMod 13, pop3 (m j) = u j := fun j => by
    dsimp only [m, u, pop3]
    by_cases a4 : hasChZ G g 7 (4 * j) 4 <;> by_cases a6 : hasChZ G g 7 (4 * j) 6 <;>
    by_cases a8 : hasChZ G g 7 (4 * j) 8 <;> simp [a4, a6, a8]
  have hbit0 : ∀ j : ZMod 13, b0 (m j) = true ↔ hasChZ G g 7 (4 * j) 4 := fun j => by
    dsimp only [m]; by_cases a4 : hasChZ G g 7 (4 * j) 4 <;>
    by_cases a6 : hasChZ G g 7 (4 * j) 6 <;> by_cases a8 : hasChZ G g 7 (4 * j) 8 <;> simp [a4, a6, a8, b0]
  have hbit1 : ∀ j : ZMod 13, b1 (m j) = true ↔ hasChZ G g 7 (4 * j) 6 := fun j => by
    dsimp only [m]; by_cases a4 : hasChZ G g 7 (4 * j) 4 <;>
    by_cases a6 : hasChZ G g 7 (4 * j) 6 <;> by_cases a8 : hasChZ G g 7 (4 * j) 8 <;> simp [a4, a6, a8, b1]
  have hbit2 : ∀ j : ZMod 13, b2 (m j) = true ↔ hasChZ G g 7 (4 * j) 8 := fun j => by
    dsimp only [m]; by_cases a4 : hasChZ G g 7 (4 * j) 4 <;>
    by_cases a6 : hasChZ G g 7 (4 * j) 6 <;> by_cases a8 : hasChZ G g 7 (4 * j) 8 <;> simp [a4, a6, a8, b2]
  have hch_eq_c : ∀ j : ZMod 13,
      (charge13 (u (j - 1)) (u j) (u (j + 1)) : ℤ) =
      (u j : ℤ) - (if 2 ≤ u j then 1 else 0) - (if u j = 3 then 1 else 0) +
      (if 2 ≤ u (j - 1) then 1 else 0) + (if u (j + 1) = 3 then 1 else 0) ∧
      charge13 (u (j - 1)) (u j) (u (j + 1)) ≤ 1 := by
    intro j
    have h3 := hp.1 j
    by_cases h3e : u j = 3
    · have hnb := hp.2.2.1 j (by omega); simp only [charge13, h3e, hnb.1, hnb.2]; norm_num
    · by_cases h2e : u j = 2
      · have hnb := hp.2.2.1 j (by omega); simp only [charge13, h2e, hnb.1, hnb.2]; norm_num
      · by_cases h1e : u j = 1
        · have hm : ¬ (2 ≤ u (j - 1)) := fun h => by
            have := (hp.2.2.1 (j - 1) h).1; rw [sub_add_cancel] at this; omega
          have hp3 : u (j + 1) ≠ 3 := fun h => by
            have := (hp.2.2.1 (j + 1) (by omega)).2; rw [add_sub_cancel_right] at this; omega
          have hp3b : (u (j + 1) == 3) = false := beq_false_of_ne hp3
          simp only [charge13, h1e, hm, hp3, hp3b, show ¬ (1 ≥ 2) by omega,
            show (1 : ℕ) ≠ 3 by omega, ↓reduceIte]; norm_num
        · have h0e : u j = 0 := by omega
          by_cases hp3 : u (j + 1) = 3
          · have hm1 : u (j - 1) ≤ 1 := by
              have := (hp.2.2.2.1 (j + 1) hp3).2
              rw [show j + 1 - 2 = j - 1 by ring] at this; exact this
            have hm : ¬ (2 ≤ u (j - 1)) := by omega
            simp only [charge13, h0e, hp3, hm, show ¬ (0 ≥ 2) by omega,
              show (0 : ℕ) ≠ 3 by omega, ↓reduceIte]; norm_num
          · have hp3b : (u (j + 1) == 3) = false := beq_false_of_ne hp3
            by_cases hm : 2 ≤ u (j - 1)
            · simp only [charge13, h0e, hp3, hp3b, hm, show ¬ (0 ≥ 2) by omega,
                show (0 : ℕ) ≠ 3 by omega, ↓reduceIte]; norm_num
            · simp only [charge13, h0e, hp3, hp3b, hm, show ¬ (0 ≥ 2) by omega,
                show (0 : ℕ) ≠ 3 by omega, ↓reduceIte]; norm_num
  have hsum_ch : ∑ j : ZMod 13, charge13 (u (j - 1)) (u j) (u (j + 1)) = ∑ j : ZMod 13, u j := by
    have hZ : (∑ j : ZMod 13, (charge13 (u (j - 1)) (u j) (u (j + 1)) : ℤ)) = ∑ j : ZMod 13, (u j : ℤ) := by
      have hs1 : ∑ j : ZMod 13, (if 2 ≤ u (j - 1) then (1 : ℤ) else 0) =
          ∑ j : ZMod 13, (if 2 ≤ u j then (1 : ℤ) else 0) :=
        Fintype.sum_equiv (Equiv.subRight (1 : ZMod 13)) _ _ (fun _ => rfl)
      have hs2 : ∑ j : ZMod 13, (if u (j + 1) = 3 then (1 : ℤ) else 0) =
          ∑ j : ZMod 13, (if u j = 3 then (1 : ℤ) else 0) :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod 13)) _ _ (fun _ => rfl)
      calc ∑ j : ZMod 13, (charge13 (u (j - 1)) (u j) (u (j + 1)) : ℤ)
          = ∑ j : ZMod 13, ((u j : ℤ) - (if 2 ≤ u j then 1 else 0) - (if u j = 3 then 1 else 0) +
              (if 2 ≤ u (j - 1) then 1 else 0) + (if u (j + 1) = 3 then 1 else 0)) :=
            Finset.sum_congr rfl (fun j _ => (hch_eq_c j).1)
        _ = ∑ j : ZMod 13, (u j : ℤ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2]; ring
    exact_mod_cast hZ
  have hsum_loss : ∑ j : ZMod 13, (1 - charge13 (u (j - 1)) (u j) (u (j + 1))) ≤ 1 := by
    have hadd : (∑ j : ZMod 13, (1 - charge13 (u (j - 1)) (u j) (u (j + 1)))) +
        ∑ j : ZMod 13, charge13 (u (j - 1)) (u j) (u (j + 1)) = 13 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : ZMod 13, (1 - charge13 (u (j - 1)) (u j) (u (j + 1))) +
          charge13 (u (j - 1)) (u j) (u (j + 1)) = 1 := fun j => by
        have := (hch_eq_c j).2; omega
      simp only [h1, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    omega
  have hcast_mod : ∀ (j k : ℕ), (((j + k) % 13 : ℕ) : ZMod 13) = (j : ZMod 13) + (k : ZMod 13) := by
    intro j k; rw [ZMod.natCast_mod, Nat.cast_add]
  have hcast_sub : ∀ (j k : ℕ), k ≤ 13 → (((j + (13 - k)) % 13 : ℕ) : ZMod 13) = (j : ZMod 13) - (k : ZMod 13) := by
    intro j k hk
    rw [ZMod.natCast_mod, Nat.cast_add]
    have h13z : ((13 - k : ℕ) : ZMod 13) = -(k : ZMod 13) := by
      have : ((13 - k : ℕ) : ZMod 13) + (k : ZMod 13) = 0 := by
        rw [← Nat.cast_add, show 13 - k + k = 13 by omega]; decide
      linear_combination this
    rw [h13z, sub_eq_add_neg]
  apply bt13_sound fn
  · intro j _; dsimp only [fn, m]; split_ifs <;> omega
  · intro j _
    dsimp only [fn]
    have hj_cases : j = 0 ∨ j = 2 ∨ j = 6 ∨ j = 8 ∨ j = 3 ∨ j = 5 ∨
        (j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 3 ∧ j ≠ 5) := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h2, h6, h8, h3, h5⟩
    · dsimp only [forb13Ok]; simp [← Bool.not_eq_true, hbit0]; simpa using hnf04
    · dsimp only [forb13Ok]; simp [← Bool.not_eq_true, hbit0, hnf24]
    · dsimp only [forb13Ok]; simp [← Bool.not_eq_true, hbit0, hnf64]
    · dsimp only [forb13Ok]; simp [← Bool.not_eq_true, hbit0, hnf84]
    · dsimp only [forb13Ok]; simp [← Bool.not_eq_true, hbit2, hnf38]
    · dsimp only [forb13Ok]; simp [← Bool.not_eq_true, hbit2, hnf58]
    · unfold forb13Ok; split <;> first | rfl | omega
  · intro j _; dsimp only [fn]; rw [hcast_mod j 1]; exact hp.2.1 (j : ZMod 13)
  · intro j _ h3; dsimp only [fn] at h3 ⊢
    rw [hpop_eq] at h3
    rw [hcast_mod j 2, hcast_sub j 2 (by omega), hpop_eq, hpop_eq]
    exact hp.2.2.2.1 (j : ZMod 13) h3
  · intro j _ h3; dsimp only [fn] at h3 ⊢
    rw [hpop_eq] at h3
    rw [hcast_mod j 4, hcast_sub j 4 (by omega), hpop_eq, hpop_eq]
    exact hp.2.2.2.2.1 (j : ZMod 13) h3
  · intro j _ h3; dsimp only [fn] at h3 ⊢
    rw [hpop_eq] at h3
    rw [hcast_mod j 5, hcast_sub j 5 (by omega), Nat.cast_ofNat]
    have r := hp.2.2.2.2.2.1 (j : ZMod 13) h3
    constructor
    · have h0 := r.1; dsimp only [m, u] at h0 ⊢; split_ifs at h0 ⊢ <;> omega
    · have h0 := r.2; dsimp only [m, u] at h0 ⊢; split_ifs at h0 ⊢ <;> omega
  · intro j _ h2a h2b; dsimp only [fn] at h2a h2b ⊢
    rw [hcast_mod j 5] at h2b ⊢; rw [hpop_eq] at h2a h2b
    exact hp.2.2.2.2.2.2 (j : ZMod 13) h2a h2b
  · dsimp only [fn]; rw [hbit2, hbit0]; exact hpr1
  · dsimp only [fn]; rw [hbit2, hbit0]; exact hpr2
  · dsimp only [fn]; rw [hbit0, hbit2]; exact hpr3
  · dsimp only [fn]; rw [hbit0, hbit2]; exact hpr4
  · dsimp only [fn]; rw [hbit1, hbit1]; exact hpr5
  · dsimp only [fn]; rw [hbit2, hbit0]; exact hpr6
  · have heq_sum : (∑ j ∈ Finset.range 13,
        (1 - charge13 (pop3 (fn ((j + 12) % 13))) (pop3 (fn j)) (pop3 (fn ((j + 1) % 13))))) =
        ∑ j : ZMod 13, (1 - charge13 (u (j - 1)) (u j) (u (j + 1))) := by
      refine Finset.sum_bij (fun j _ => (j : ZMod 13)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
      · intro z _
        exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
      · intro j _
        dsimp only [fn]
        rw [hcast_sub j 1 (by omega), hcast_mod j 1, Nat.cast_one, hpop_eq, hpop_eq, hpop_eq]
    rw [heq_sum]; exact hsum_loss

theorem thm_eO_11_13 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 13 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 11 ⊑ G.induce U)) :
    ((Finset.univ : Finset (Fin 13 × Fin 13)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤ 52 := by
  let fz : ZMod 13 ↪ V := finToZModEmb f
  have hfz_mem : ∀ z, fz z ∈ U := fun z => hmem _
  have hfz_adj : ∀ z, G.Adj (fz z) (fz (z + 1)) := finToZModEmb_adj (by omega) f hadj
  have h2inv : (2 : ZMod 13) * 7 = 1 := by decide
  -- Partition ordered edges on Fin 13 via Eeven = E_cyc ∪ E_g2 ∪ E_mid
  let Eord := (Finset.univ : Finset (Fin 13 × Fin 13)).filter (fun p => G.Adj (f p.1) (f p.2))
  let Eeven := Eord.filter (fun p => (p.2 - p.1).val % 2 = 0)
  have hEord_eq : Eord.card = 2 * Eeven.card := by
    let Eodd := Eord.filter (fun p => ¬ (p.2 - p.1).val % 2 = 0)
    have hsplit : Eord.card = Eeven.card + Eodd.card :=
      (Finset.card_filter_add_card_filter_not (s := Eord) (p := fun p : Fin 13 × Fin 13 => (p.2 - p.1).val % 2 = 0)).symm
    have hbij_eo : Eodd.card = Eeven.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Eodd, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hne : p.1 ≠ p.2 := fun h => G.loopless.irrefl (f p.2) (by have h' := hp.1; rwa [h] at h')
        have hpos1 : 0 < (p.2 - p.1).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
        have hpos2 : 0 < (p.1 - p.2).val := by
          by_contra h0; exact hne (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega)))
        have hadd : ((p.2 - p.1) + (p.1 - p.2)).val = ((p.2 - p.1).val + (p.1 - p.2).val) % 13 := Fin.val_add _ _
        have h0 : (p.2 - p.1) + (p.1 - p.2) = 0 := by abel
        rw [h0, fin_val_zero] at hadd
        have hlt1 := (p.2 - p.1).isLt; have hlt2 := (p.1 - p.2).isLt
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
        have hadd : ((p.2 - p.1) + (p.1 - p.2)).val = ((p.2 - p.1).val + (p.1 - p.2).val) % 13 := Fin.val_add _ _
        have h0 : (p.2 - p.1) + (p.1 - p.2) = 0 := by abel
        rw [h0, fin_val_zero] at hadd
        have hlt1 := (p.2 - p.1).isLt; have hlt2 := (p.1 - p.2).isLt
        dsimp only
        omega
    omega
  -- Count E_cyc (gap 12), E_g2 (gap 2), and E_mid (even gaps 4, 6, 8)
  let E_cyc := Eeven.filter (fun p => (p.2 - p.1).val = 12)
  let E_g2 := Eeven.filter (fun p => (p.2 - p.1).val = 2)
  let E_mid := Eeven.filter (fun p => (p.2 - p.1).val = 4 ∨ (p.2 - p.1).val = 6 ∨ (p.2 - p.1).val = 8)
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
    by_cases h10 : (p.2 - p.1).val = 10
    · exfalso
      have h2eq : p.2 = p.1 + ⟨10, by omega⟩ := eq_add_of_sub_eq' (Fin.ext (by simpa using h10))
      have hadj10 : G.Adj (f p.1) (f (p.1 + ⟨10, by omega⟩)) := by rwa [← h2eq]
      exact hno (odd_cycle_of_even_chord (by omega) f hmem hadj p.1 10 (by omega) (by omega) hadj10)
    · have hcases : (p.2 - p.1).val = 12 ∨ (p.2 - p.1).val = 2 ∨
          (p.2 - p.1).val = 4 ∨ (p.2 - p.1).val = 6 ∨ (p.2 - p.1).val = 8 := by omega
      rcases hcases with h | h | h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, Or.inl h⟩)
      · exact Or.inr (Or.inr ⟨hp, Or.inr (Or.inl h)⟩)
      · exact Or.inr (Or.inr ⟨hp, Or.inr (Or.inr h)⟩)
  have hEcyc_le : E_cyc.card ≤ 13 := by
    have hinj : Set.InjOn Prod.fst (E_cyc : Set (Fin 13 × Fin 13)) := by
      intro a ha b hb hfst
      simp only [Finset.mem_coe, E_cyc, Finset.mem_filter] at ha hb
      have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
      rw [hfst] at hd; exact Prod.ext hfst (sub_left_inj.mp hd)
    calc E_cyc.card ≤ (Finset.univ : Finset (Fin 13)).card :=
          Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
      _ = 13 := Fintype.card_fin 13
  let S2 := (Finset.univ : Finset (Fin 13)).filter (fun x => G.Adj (f x) (f (x + 2)))
  have hEg2_eq : E_g2.card ≤ S2.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, E_g2, Eeven, Eord, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h2eq : p.2 = p.1 + 2 := eq_add_of_sub_eq' (Fin.ext (by rw [hp.2]; decide))
      rw [← h2eq]; exact hp.1.1
    · intro a ha b hb hfst
      simp only [Finset.mem_coe, E_g2, Finset.mem_filter] at ha hb
      have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
      rw [hfst] at hd; exact Prod.ext hfst (sub_left_inj.mp hd)
  have hS2_le2 : S2.card ≤ 2 := card_gap2_le_two (by omega) f hmem hadj hno
  -- Helper: for ANY rotated embedding g : ZMod 13 ↪ V of fz, E_mid.card <= ∑ j : ZMod 13, u_g j
  have hEmid_le_rot : ∀ (c : ZMod 13),
      let g : ZMod 13 ↪ V := ⟨fun z => fz (z + c), fun a b h => add_right_cancel (fz.injective h)⟩
      E_mid.card ≤ ∑ j : ZMod 13,
        ((if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
         (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
         (if hasChZ G g 7 (4 * j) 8 then 1 else 0)) := by
    intro c g
    have hsum_s : (∑ j : ZMod 13,
        ((if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
         (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
         (if hasChZ G g 7 (4 * j) 8 then 1 else 0))) =
        ((Finset.univ : Finset (ZMod 13)).filter (fun s => hasChZ G g 7 s 4)).card +
        ((Finset.univ : Finset (ZMod 13)).filter (fun s => hasChZ G g 7 s 6)).card +
        ((Finset.univ : Finset (ZMod 13)).filter (fun s => hasChZ G g 7 s 8)).card := by
      have hbij : Function.Bijective (fun j : ZMod 13 => (4 : ZMod 13) * j) := by
        refine ⟨fun a b h => ?_, fun y => ⟨10 * y, by
          have : (4 : ZMod 13) * 10 = 1 := by decide
          calc (4 : ZMod 13) * (10 * y) = (4 * 10) * y := by ring
            _ = y := by rw [this, one_mul]⟩⟩
        have h40 : (10 : ZMod 13) * 4 = 1 := by decide
        calc a = 1 * a := (one_mul a).symm
          _ = (10 * 4) * a := by rw [h40]
          _ = 10 * (4 * a) := by ring
          _ = 10 * (4 * b) := by dsimp only at h; rw [h]
          _ = (10 * 4) * b := by ring
          _ = b := by rw [h40, one_mul]
      have heq_sum := Fintype.sum_equiv (Equiv.ofBijective _ hbij)
        (fun j => (if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
                  (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
                  (if hasChZ G g 7 (4 * j) 8 then 1 else 0))
        (fun s => (if hasChZ G g 7 s 4 then 1 else 0) +
                  (if hasChZ G g 7 s 6 then 1 else 0) +
                  (if hasChZ G g 7 s 8 then 1 else 0)) (fun _ => rfl)
      rw [heq_sum]
      simp only [Finset.sum_add_distrib, Finset.card_filter]
    rw [hsum_s]
    have hgap : ∀ k : ℕ, (k = 4 ∨ k = 6 ∨ k = 8) →
        (E_mid.filter (fun p => (p.2 - p.1).val = k)).card ≤
          ((Finset.univ : Finset (ZMod 13)).filter (fun s => hasChZ G g 7 s k)).card := by
      intro k hk
      let toZ : Fin 13 × Fin 13 → ZMod 13 := fun p => (p.1.val : ZMod 13) + (p.2.val : ZMod 13) - 2 * c
      refine Finset.card_le_card_of_injOn toZ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, E_mid, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h2 : (p.2.val : ZMod 13) = (p.1.val : ZMod 13) + (k : ZMod 13) := by
          have hv : p.2.val = (p.1.val + (p.2 - p.1).val) % 13 := by
            have := Fin.val_add p.1 (p.2 - p.1); rwa [add_sub_cancel] at this
          rw [hv, hp.2, ZMod.natCast_mod, Nat.cast_add]
        have hst : (7 : ZMod 13) * (toZ p - (k : ZMod 13)) + c = (p.1.val : ZMod 13) := by
          dsimp only [toZ]
          calc (7 : ZMod 13) * ((p.1.val : ZMod 13) + (p.2.val : ZMod 13) - 2 * c - (k : ZMod 13)) + c
              = (7 : ZMod 13) * ((p.1.val : ZMod 13) + ((p.1.val : ZMod 13) + (k : ZMod 13)) - 2 * c - (k : ZMod 13)) + c := by rw [h2]
            _ = ((2 : ZMod 13) * 7) * (p.1.val : ZMod 13) - ((2 : ZMod 13) * 7 - 1) * c := by ring
            _ = (p.1.val : ZMod 13) := by rw [h2inv]; ring
        show G.Adj (fz (7 * (toZ p - (k : ZMod 13)) + c)) (fz (7 * (toZ p - (k : ZMod 13)) + (k : ZMod 13) + c))
        rw [show 7 * (toZ p - (k : ZMod 13)) + (k : ZMod 13) + c = (7 * (toZ p - (k : ZMod 13)) + c) + (k : ZMod 13) by ring,
            hst, ← h2]
        have hp1 : (⟨(p.1.val : ZMod 13).val, ZMod.val_lt _⟩ : Fin 13) = p.1 :=
          Fin.ext (ZMod.val_natCast_of_lt p.1.isLt)
        have hp2 : (⟨(p.2.val : ZMod 13).val, ZMod.val_lt _⟩ : Fin 13) = p.2 :=
          Fin.ext (ZMod.val_natCast_of_lt p.2.isLt)
        show G.Adj (f ⟨(p.1.val : ZMod 13).val, ZMod.val_lt _⟩) (f ⟨(p.2.val : ZMod 13).val, ZMod.val_lt _⟩)
        rw [hp1, hp2]; exact hp.1.1.1
      · intro a ha b hb heq
        simp only [Finset.mem_coe, E_mid, Eeven, Eord, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha2 : (a.2.val : ZMod 13) = (a.1.val : ZMod 13) + (k : ZMod 13) := by
          have hv : a.2.val = (a.1.val + (a.2 - a.1).val) % 13 := by
            have := Fin.val_add a.1 (a.2 - a.1); rwa [add_sub_cancel] at this
          rw [hv, ha.2, ZMod.natCast_mod, Nat.cast_add]
        have hb2 : (b.2.val : ZMod 13) = (b.1.val : ZMod 13) + (k : ZMod 13) := by
          have hv : b.2.val = (b.1.val + (b.2 - b.1).val) % 13 := by
            have := Fin.val_add b.1 (b.2 - b.1); rwa [add_sub_cancel] at this
          rw [hv, hb.2, ZMod.natCast_mod, Nat.cast_add]
        have h2eq : (2 : ZMod 13) * (a.1.val : ZMod 13) = (2 : ZMod 13) * (b.1.val : ZMod 13) := by
          dsimp only [toZ] at heq; rw [ha2, hb2] at heq; linear_combination heq
        have ha1z : (a.1.val : ZMod 13) = (b.1.val : ZMod 13) := by
          calc (a.1.val : ZMod 13) = ((2 : ZMod 13) * 7) * (a.1.val : ZMod 13) := by rw [h2inv, one_mul]
            _ = 7 * ((2 : ZMod 13) * (a.1.val : ZMod 13)) := by ring
            _ = 7 * ((2 : ZMod 13) * (b.1.val : ZMod 13)) := by rw [h2eq]
            _ = ((2 : ZMod 13) * 7) * (b.1.val : ZMod 13) := by ring
            _ = (b.1.val : ZMod 13) := by rw [h2inv, one_mul]
        have h1 : a.1 = b.1 := by
          have := congrArg ZMod.val ha1z
          rw [ZMod.val_natCast_of_lt a.1.isLt, ZMod.val_natCast_of_lt b.1.isLt] at this
          exact Fin.ext this
        have hd : a.2 - a.1 = b.2 - b.1 := Fin.ext (ha.2.trans hb.2.symm)
        rw [h1] at hd; exact Prod.ext h1 (sub_left_inj.mp hd)
    have hsub : E_mid ⊆ (E_mid.filter (fun p => (p.2 - p.1).val = 4)) ∪
        ((E_mid.filter (fun p => (p.2 - p.1).val = 6)) ∪ (E_mid.filter (fun p => (p.2 - p.1).val = 8))) := by
      intro p hp
      have hm := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hm with h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    have h4 := hgap 4 (Or.inl rfl)
    have h6 := hgap 6 (Or.inr (Or.inl rfl))
    have h8 := hgap 8 (Or.inr (Or.inr rfl))
    have hu1 := Finset.card_le_card hsub
    have hu2 := Finset.card_union_le (E_mid.filter (fun p => (p.2 - p.1).val = 4))
      ((E_mid.filter (fun p => (p.2 - p.1).val = 6)) ∪ (E_mid.filter (fun p => (p.2 - p.1).val = 8)))
    have hu3 := Finset.card_union_le (E_mid.filter (fun p => (p.2 - p.1).val = 6))
      (E_mid.filter (fun p => (p.2 - p.1).val = 8))
    omega
  -- Common structural properties of any rotated embedding g : ZMod 13 ↪ V
  have hEeven_le26 : Eeven.card ≤ 26 := by
    have hcov_card : Eeven.card ≤ E_cyc.card + E_g2.card + E_mid.card := by
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le E_cyc (E_g2 ∪ E_mid)
      have h3 := Finset.card_union_le E_g2 E_mid
      omega
    by_cases hS2_le1 : S2.card ≤ 1
    · have hmid_le := hEmid_le_rot 0
      dsimp only at hmid_le
      let g0 : ZMod 13 ↪ V := ⟨fun z => fz (z + 0), fun a b h => add_right_cancel (fz.injective h)⟩
      have hg0m : ∀ z, g0 z ∈ U := fun z => hfz_mem _
      have hg0a : ∀ z, G.Adj (g0 z) (g0 (z + 1)) := fun z => by
        show G.Adj (fz (z + 0)) (fz (z + 1 + 0))
        rw [show z + 1 + 0 = (z + 0) + 1 by ring]; exact hfz_adj _
      have hle12 := c13_sum_le12 g0 hg0m hg0a hno
      change E_mid.card ≤ ∑ j : ZMod 13,
        ((if hasChZ G g0 7 (4 * j) 4 then 1 else 0) +
         (if hasChZ G g0 7 (4 * j) 6 then 1 else 0) +
         (if hasChZ G g0 7 (4 * j) 8 then 1 else 0)) at hmid_le
      omega
    · -- Case S2.card = 2: find two adjacent gap-2 chords x and x + 1, rotate by x!
      have hS2_eq2 : S2.card = 2 := by omega
      obtain ⟨x, hxS, y, hyS, hxy⟩ : ∃ x ∈ S2, ∃ y ∈ S2, x ≠ y := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
        have h1 : 0 < (S2.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp h1
        exact ⟨x, hx, y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1.symm⟩
      have hclose : (y - x).val = 1 ∨ (y - x).val = 12 := by
        have hpos : 0 < (y - x).val := by
          by_contra h0; exact hxy (sub_eq_zero.mp (Fin.ext (by rw [fin_val_zero]; omega))).symm
        have hlt := (y - x).isLt
        by_contra hbad
        exact hno (gap2_pair_cycle (by omega) f hmem hadj x y (by omega) (by omega)
          (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hyS).2)
      -- Pick start c : ZMod 13 such that G.Adj (fz c) (fz (c + 2)) and G.Adj (fz (c + 1)) (fz (c + 3))
      obtain ⟨c, hc0, hc1⟩ : ∃ c : ZMod 13, G.Adj (fz c) (fz (c + 2)) ∧ G.Adj (fz (c + 1)) (fz (c + 3)) := by
        have hmem_z : ∀ a : Fin 13, G.Adj (f a) (f (a + 2)) → G.Adj (fz (a.val : ZMod 13)) (fz ((a.val : ZMod 13) + 2)) := by
          intro a ha
          show G.Adj (f ⟨(a.val : ZMod 13).val, ZMod.val_lt _⟩) (f ⟨((a.val : ZMod 13) + 2).val, ZMod.val_lt _⟩)
          have h1 : (⟨(a.val : ZMod 13).val, ZMod.val_lt _⟩ : Fin 13) = a := Fin.ext (ZMod.val_natCast_of_lt a.isLt)
          have h2 : (⟨((a.val : ZMod 13) + 2).val, ZMod.val_lt _⟩ : Fin 13) = a + 2 := by
            apply Fin.ext
            show ((a.val : ZMod 13) + 2).val = (a + 2).val
            rw [ZMod.val_add, ZMod.val_natCast_of_lt a.isLt, show (2 : ZMod 13).val = 2 by decide]; simp [Fin.val_add]
          rwa [h1, h2]
        rcases hclose with h1 | h12
        · have hyx : y = x + 1 := eq_add_of_sub_eq' (Fin.ext (by rw [h1]; decide))
          refine ⟨(x.val : ZMod 13), hmem_z x (Finset.mem_filter.mp hxS).2, ?_⟩
          have hzy : (y.val : ZMod 13) = (x.val : ZMod 13) + 1 := by
            rw [hyx, Fin.val_add]; simp [ZMod.natCast_mod]
          have h := hmem_z y (Finset.mem_filter.mp hyS).2
          rw [hzy, add_assoc, show (1 : ZMod 13) + 2 = 3 by decide] at h; exact h
        · have hxy1 : x = y + 1 := by
            have : (x - y).val = 1 := by
              have hadd : ((y - x) + (x - y)).val = ((y - x).val + (x - y).val) % 13 := Fin.val_add _ _
              have h0 : (y - x) + (x - y) = 0 := by abel
              rw [h0, fin_val_zero, h12] at hadd; have := (x - y).isLt; omega
            exact eq_add_of_sub_eq' (Fin.ext (by rw [this]; decide))
          refine ⟨(y.val : ZMod 13), hmem_z y (Finset.mem_filter.mp hyS).2, ?_⟩
          have hzx : (x.val : ZMod 13) = (y.val : ZMod 13) + 1 := by
            rw [hxy1, Fin.val_add]; simp [ZMod.natCast_mod]
          have h := hmem_z x (Finset.mem_filter.mp hxS).2
          rw [hzx, add_assoc, show (1 : ZMod 13) + 2 = 3 by decide] at h; exact h
      -- Work in rotated embedding g z = fz (z + c), where (0,2) and (1,3) are edges!
      let g : ZMod 13 ↪ V := ⟨fun z => fz (z + c), fun a b h => add_right_cancel (fz.injective h)⟩
      have hgm : ∀ z, g z ∈ U := fun z => hfz_mem _
      have hga : ∀ z, G.Adj (g z) (g (z + 1)) := fun z => by
        show G.Adj (fz (z + c)) (fz (z + 1 + c))
        rw [show z + 1 + c = (z + c) + 1 by ring]; exact hfz_adj _
      have he02 : G.Adj (g 0) (g 2) := by
        show G.Adj (fz (0 + c)) (fz (2 + c))
        rw [zero_add, add_comm]; exact hc0
      have he13 : G.Adj (g 1) (g 3) := by
        show G.Adj (fz (1 + c)) (fz (3 + c))
        rw [show (1 : ZMod 13) + c = c + 1 by ring, show (3 : ZMod 13) + c = c + 3 by ring]; exact hc1
      have hmid_le := hEmid_le_rot c
      dsimp only at hmid_le
      have hle11 := c13_sum_le11_of_02_13 g hgm hga hno he02 he13
      change E_mid.card ≤ ∑ j : ZMod 13,
        ((if hasChZ G g 7 (4 * j) 4 then 1 else 0) +
         (if hasChZ G g 7 (4 * j) 6 then 1 else 0) +
         (if hasChZ G g 7 (4 * j) 8 then 1 else 0)) at hmid_le
      omega
  change Eord.card ≤ 52
  omega

end OddCycleLibD1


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

namespace OddProofSAH1

open SimpleGraph Finset

private def eOVal (k L : ℕ) : ℕ :=
  if k = 5 ∧ L = 13 then 26 else L + 2 + ((k - 2) / 3) * L + ((k - 2) % 3) * ((L - 1) / 2)

private def c12Val (L1 L2 : ℕ) : ℕ :=
  if L2 ≤ 2 * L1 - 7 then
    min (L1 * L2 / 4)
      (if L2 = L1 then
        if L1 = 13 then 40 else if L1 = 15 then 52 else if L1 = 17 then 59
        else if L1 = 19 then 68 else if L1 = 21 then 76 else 4 * L1
       else if L2 = L1 + 2 then 8 * L2 else if L2 = L1 + 4 then 11 * L2 else if L2 = L1 + 6 then 14 * L2 else L1 * L2)
  else L1 * L2

private lemma copy_univ_iff {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    SimpleGraph.cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ SimpleGraph.cycleGraph L ⊑ G := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => ⟨c x, Set.mem_univ _⟩, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

private lemma eO_cycle_bound {m L : ℕ} [NeZero L]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (U : Set (Fin m)) (k : ℕ) (hk : 5 ≤ k) (hL_odd : Odd L) (hL_gt : 2 * k + 1 < L)
    (f : Fin L ↪ Fin m) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno_all : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U)) :
    (G.induce (univ.image f : Set (Fin m))).edgeFinset.card ≤ eOVal k L := by
  unfold eOVal
  have h2 := OddEdgeSplit.twice_induce_image_edges_eq_pairs G f
  split_ifs with h513
  · rcases h513 with ⟨rfl, rfl⟩
    have hno11 : ¬ (cycleGraph 11 ⊑ G.induce U) := hno_all 11 ⟨5, rfl⟩ (by omega) (by omega)
    have h1 := OddCycleLibD1.thm_eO_11_13 f hmem hadj hno11
    omega
  · have h1 := OddCycleLibD1.thm_d1_chord_exact_n ⟨k, rfl⟩ (by omega) hL_odd hL_gt f hmem hadj hno_all
    have hk2 : (2 * k + 1 - 5) / 2 = k - 2 := by omega
    rw [hk2] at h1
    omega

theorem solve_sa_h1 : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro n m hn hn39 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  dsimp only
  rcases hodd with ⟨k, rfl⟩
  have hk : 5 ≤ k := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv]
  have hno_univ : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce Set.univ) :=
    fun L' ho hlo hlt hc => hm1 L' hlo hlt ho (copy_univ_iff.mp hc)
  have hno_pred1 : ¬ (cycleGraph (L1 - 2) ⊑ G) :=
    hm1 (L1 - 2) (by omega) (by omega) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 1, by omega⟩)
  let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
  have hf2_mem : ∀ j : Fin L2, f2 j ∈ U1 := fun j ⟨i, hi⟩ => hd i j hi
  have hno_U1 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) :=
    fun L' ho hlo hlt hc => hm2 L' hlo hlt ho hc
  have he1 := eO_cycle_bound G Set.univ k hk ho1 (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_univ
  have he2 := eO_cycle_bound G U1 k hk ho2 (by omega) f2 hf2_mem hf2 hno_U1
  have hcr_min : (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ c12Val L1 L2 := by
    unfold c12Val
    by_cases hguard : L2 ≤ 2 * L1 - 7
    · rw [if_pos hguard]
      have h4c : 4 * (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ L1 * L2 :=
        OddSharpOO.four_clique_oo_bound (by omega) hL12 hguard ho1 ho2 f1.injective f2.injective hd hf1 hf2 hno_pred1
      have hcr_b4 : (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ L1 * L2 / 4 := by omega
      refine le_min hcr_b4 ?_
      by_cases heq : L2 = L1
      · rw [if_pos heq]; subst heq
        exact OddSharpOO.equal_oo_bound_small (by omega) ho1 f1.injective f2.injective hd hf1 hf2 hno_pred1
      · rw [if_neg heq]
        by_cases h2 : L2 = L1 + 2
        · rw [if_pos h2]; subst h2
          exact OddSharpOO.gap2_oo_bound (by omega) ho1 f1.injective f2.injective hd hf1 hf2 hno_pred1
        · rw [if_neg h2]
          by_cases h4 : L2 = L1 + 4
          · rw [if_pos h4]; subst h4
            exact OddSharpOO.gap4_oo_bound (by omega) ho1 f1.injective f2.injective hd hf1 hf2 hno_pred1
          · rw [if_neg h4]
            by_cases h6 : L2 = L1 + 6
            · rw [if_pos h6]; subst h6
              exact OddSharpOO.gap6_oo_bound (by omega) ho1 f1.injective f2.injective hd hf1 hf2 hno_pred1
            · rw [if_neg h6]; exact le_trans hcr_b4 (Nat.div_le_self _ _)
    · rw [if_neg hguard]
      exact le_trans (Finset.card_filter_le _ _) (by simp [Fintype.card_prod])
  exact ⟨he1, he2, hcr_min⟩

end OddProofSAH1

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := OddProofSAH1.solve_sa_h1
