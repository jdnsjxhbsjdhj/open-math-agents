import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1

/-!
# Leaf Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2`

Complete purely algebraic proof of Case `r_o = 3` for ALL odd `11 <= n <= 175` (`83` odd orders):
combines:
1. Universal 4-clique O-O bound (`4 * e(O_i, O_j) <= L_i * L_j`, zero additive constant),
2. Sharp equal-length O-O bound (`e(O_i, O_j) <= 4 * L_j`, via exact 1-pivot `<= 2*r - 1`),
3. Sharp gap-2 O-O bound (`e(O_i, O_j) <= 12 * L_j`, via sharp 1-pivot `<= 4*r - 4`),
4. Tightened Theorem D1 (`3 * ord(O_i, O_i) <= L_i^2 + L_i + 6`),
5. Theorem C1 (`+25`) + `external_deg_bound` on all 3 cycles,
across a 21-cell exhaustive convex partition proved by exact `quad_le_endpoints` + `nlinarith`.
-/


/-!
# Sharp Cross-Cycle O-O Bounds (`OddSharpOO`)

Proves three sharp cross-cycle bounds for disjoint odd cycles `O1` (length `L1 >= 13`) and `O2`
(length `L2 >= L1`) in a `C_{L1 - 2}`-free graph `G`:
1. `four_clique_oo_bound`: `4 * e(O1, O2) <= L1 * L2` for ALL odd `13 <= L1 <= L2 <= 2 * L1 - 7`
   (universal 4-point parallelogram clique in the 2-cross-edge conflict Cayley graph).
2. `equal_oo_bound`: `e(O1, O2) <= 4 * L` for ALL odd `13 <= L` (`L1 = L2 = L`), via the exact
   1-pivot bound `|D(t2)| <= 2 * r - 1` (`2 <= r <= (L - 1) / 2`) + greedy peak packing.
3. `gap2_oo_bound`: `e(O1, O2) <= 12 * L2` for ALL odd `13 <= L1`, `L2 = L1 + 2`, via the sharp
   1-pivot bound `|D(t2)| <= 4 * r - 4` (`3 <= r <= (L1 - 3) / 2`) + greedy peak packing.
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

/-! ### Part 4: Sharp Gap-2 O-O Bound (`e(O1, O2) <= 12 * L2` when `L2 = L1 + 2`) -/

/-- Unified zig-zag cycle for `L2 = L1 + 2` with `m` rungs in `P_A` (`c i = a i`) followed by
`2*q + 1 - m` rungs in `P_B` (`c i = a i + 2`), all in `(2*r, L1)`.
Total length is `L1 - 2*r + 2*q + 2` if `m = 2*q + 1` or `m` is odd, and `L1 - 2*r + 2*q + 4` if `m` is even! -/
private lemma gap2_detour_post {V : Type*} {G : SimpleGraph V}
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {r q m : ℕ} (hr_lo : 3 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (hm_le : m ≤ 2 * q + 1)
    (hbal : if m = 2 * q + 1 ∨ m % 2 = 1 then 2 * q + 1 = 2 * r - 3 else 2 * q + 1 = 2 * r - 5)
    (hpiv : G.Adj (f1 ⟨0, by omega⟩) (f2 ⟨2 * r, by omega⟩))
    (a : Fin (2 * q + 1) → ℕ) (hma : StrictMono a)
    (hlo : 2 * r < a ⟨0, by omega⟩) (hhi : ∀ i, a i < L1)
    (hadj : ∀ i, G.Adj (f1 ⟨a i, hhi i⟩) (f2 ⟨if i.val < m then a i else a i + 2, by
      have := hhi i; split_ifs <;> omega⟩)) : False := by
  let c : Fin (2 * q + 1) → ℕ := fun i => if i.val < m then a i else a i + 2
  have hmc : StrictMono c := by
    intro i j hij; dsimp only [c]
    have hlt := hma hij
    split_ifs <;> omega
  have hc_lt : ∀ i, c i < L1 + 2 := fun i => by dsimp only [c]; have := hhi i; split_ifs <;> omega
  obtain ⟨dl, hdl_len, hdl_nd, hdl_ch, hdl_end, hdl_mem⟩ :=
    exists_zigzag_even (by omega) (by omega) hf1 hf2 hdisj hcyc1 hcyc2 q a c hma hmc hhi hc_lt hadj
  -- Compute exact telescoping sum for dl.length + (c 0 - 2*r)!
  have hsum_step : ∀ j : Fin q,
      a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩ +
      (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩) =
      (a ⟨2 * j.val + 2, by omega⟩ - a ⟨2 * j.val, by omega⟩) +
      (if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 2 else 0) := by
    intro j; dsimp only [c]
    have h1 := hma (show (⟨2 * j.val, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h2 := hma (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    split_ifs <;> omega
  have hsum_a : ∑ j : Fin q, (a ⟨2 * j.val + 2, by omega⟩ - a ⟨2 * j.val, by omega⟩) =
      a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩ := by
    have h1 := sum_zigzag_eq q a hma
    rw [← h1]
    apply Finset.sum_congr rfl; intro j _
    have h01 := hma (show (⟨2 * j.val, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    have h12 := hma (show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * q + 1)) < ⟨2 * j.val + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  have hsum_jump : (∑ j : Fin q, if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 2 else 0) +
      (if 0 < m then 0 else 2) = if m = 2 * q + 1 ∨ m % 2 = 1 then 0 else 2 := by
    by_cases hcase : m = 2 * q + 1 ∨ m % 2 = 1
    · rw [if_pos hcase]
      have hm_pos : 0 < m := by rcases hcase with rfl | h <;> omega
      rw [if_pos hm_pos, add_zero]
      apply Finset.sum_eq_zero; intro j _; split_ifs with h
      · rcases hcase with rfl | hodd <;> omega
      · rfl
    · rw [if_neg hcase]
      by_cases hm0 : m = 0
      · subst hm0; rw [if_neg (by omega)]
        have h0 : ∑ j : Fin q, (if 2 * j.val + 1 < 0 ∧ 0 ≤ 2 * j.val + 2 then 2 else 0) = 0 :=
          Finset.sum_eq_zero (fun j _ => by simp)
        omega
      · rw [if_pos (by omega), add_zero]
        have hm_ev : m % 2 = 0 ∧ 2 ≤ m ∧ m ≤ 2 * q := by omega
        let j0 : Fin q := ⟨m / 2 - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · simp only [j0]; split_ifs <;> omega
        · intro j _ hne; split_ifs with h
          · exact absurd (Fin.ext (by dsimp only [j0]; omega)) hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ j0) h
  have hdl_exact : dl.length + (c ⟨0, by omega⟩ - 2 * r) =
      (a ⟨2 * q, by omega⟩ - 2 * r) + 2 * q + (if m = 2 * q + 1 ∨ m % 2 = 1 then 0 else 2) := by
    have hrew : (∑ j : Fin q, (a ⟨2 * j.val + 1, by omega⟩ - a ⟨2 * j.val, by omega⟩ +
        (c ⟨2 * j.val + 2, by omega⟩ - c ⟨2 * j.val + 1, by omega⟩))) =
        (a ⟨2 * q, by omega⟩ - a ⟨0, by omega⟩) +
        ∑ j : Fin q, (if 2 * j.val + 1 < m ∧ m ≤ 2 * j.val + 2 then 2 else 0) := by
      rw [← hsum_a, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => hsum_step j)
    have hc0 : c ⟨0, by omega⟩ - 2 * r = (a ⟨0, by omega⟩ - 2 * r) + (if 0 < m then 0 else 2) := by
      dsimp only [c]; split_ifs <;> omega
    have ha0_le : a ⟨0, by omega⟩ ≤ a ⟨2 * q, by omega⟩ := by
      by_cases hq0 : q = 0
      · exact le_of_eq (congrArg a (Fin.ext (by simp [hq0])))
      · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
    rw [hdl_len, hrew, hc0]; omega
  let a0 := a ⟨0, by omega⟩
  let a2q := a ⟨2 * q, by omega⟩
  let c0 := c ⟨0, by omega⟩
  let c2q := c ⟨2 * q, by omega⟩
  have ha0_le : a0 ≤ a2q := by
    by_cases hq0 : q = 0
    · exact le_of_eq (congrArg a (Fin.ext (by simp [hq0])))
    · exact le_of_lt (hma (Fin.mk_lt_mk.mpr (by omega)))
  have hc0_gt : 2 * r < c0 := by dsimp only [c0, c]; split_ifs <;> omega
  have ha2q_lt : a2q < L1 := hhi ⟨2 * q, by omega⟩
  have hc0_lt : c0 < L1 + 2 := hc_lt ⟨0, by omega⟩
  let P0 : List V := f1 ⟨0, by omega⟩ :: fwdArc f2 (2 * r) (c0 - 2 * r + 1)
  let Pend : List V := fwdArc f1 a2q (L1 - a2q)
  let vs := (P0 ++ dl) ++ Pend
  have hP0_len : P0.length = c0 - 2 * r + 2 := by simp [P0, fwdArc_len]
  have hPend_len : Pend.length = L1 - a2q := fwdArc_len _ _ _
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, List.length_append, hP0_len, hPend_len]
    dsimp only [a0, a2q, c0] at ha0_le ha2q_lt hc0_gt hc0_lt ⊢
    split_ifs at hbal hdl_exact <;> omega
  have hP0_arc_ne : fwdArc f2 (2 * r) (c0 - 2 * r + 1) ≠ [] := by
    intro h; have := congrArg List.length h; rw [fwdArc_len, List.length_nil] at this; omega
  have hPend_ne : Pend ≠ [] := by intro h; have := congrArg List.length h; rw [hPend_len, List.length_nil] at this; omega
  have hP0_mem : ∀ w ∈ P0, w = f1 ⟨0, by omega⟩ ∨ ∃ (u : ℕ) (hu : u < L1 + 2), 2 * r ≤ u ∧ u ≤ c0 ∧ w = f2 ⟨u, hu⟩ := by
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inl rfl
    · right; simp only [fwdArc, List.mem_map, List.mem_range] at hw'
      obtain ⟨s, hs, rfl⟩ := hw'; refine ⟨2 * r + s, by omega, by omega, by omega, ?_⟩
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hPend_mem : ∀ w ∈ Pend, ∃ (u : ℕ) (hu : u < L1), a2q ≤ u ∧ u < L1 ∧ w = f1 ⟨u, hu⟩ := by
    intro w hw; simp only [Pend, fwdArc, List.mem_map, List.mem_range] at hw
    obtain ⟨s, hs, rfl⟩ := hw; refine ⟨a2q + s, by omega, by omega, by omega, ?_⟩
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hP0_nd : P0.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f2 hf2 _ _ (by omega)⟩
    intro h; simp only [fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hdisj _ _ heq.symm
  have hnd : vs.Nodup := by
    rw [List.nodup_append]; refine ⟨?_, fwdArc_nodup f1 hf1 _ _ (by omega), ?_⟩
    · rw [List.nodup_append]; refine ⟨hP0_nd, hdl_nd, ?_⟩
      intro x hx y hy heq; subst heq
      rcases hP0_mem x hx with rfl | ⟨u1, hu1, _, hu1_le, rfl⟩
      · rcases hdl_mem _ hy with ⟨u2, hu2, hu2_ge, _, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : 0 = u2 := congrArg Fin.val (hf1 h); omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hy with ⟨_, _, _, _, h⟩ | ⟨u2, hu2, hu2_gt, _, h⟩
        · exact hdisj _ _ h.symm
        · have hfv : u1 = u2 := congrArg Fin.val (hf2 h); dsimp only [c0] at hu1_le; omega
    · intro x hx y hy heq; subst heq
      obtain ⟨up, hup, hup_ge, _, rfl⟩ := hPend_mem _ hy
      rcases List.mem_append.mp hx with hx0 | hxdl
      · rcases hP0_mem _ hx0 with h | ⟨_, _, _, _, h⟩
        · have hfv : up = 0 := congrArg Fin.val (hf1 h); dsimp only [a0, a2q] at hup_ge ha0_le hlo; omega
        · exact hdisj _ _ h
      · rcases hdl_mem _ hxdl with ⟨u, hu, _, hu_lt, h⟩ | ⟨_, _, _, _, h⟩
        · have hfv : up = u := congrArg Fin.val (hf1 h); dsimp only [a2q] at hup_ge; omega
        · exact hdisj _ _ h
  have hP0_ch : P0.IsChain G.Adj := by
    have : P0 = [f1 ⟨0, by omega⟩] ++ fwdArc f2 (2 * r) (c0 - 2 * r + 1) := rfl
    rw [this]; apply isChain_append _ _ (List.isChain_singleton _) (fwdArc_chain (by omega) f2 hcyc2 _ _)
    intro _ hne; simp only [List.getLast_singleton, fwdArc_head _ _ _ hne]
    rw [show (⟨(2 * r) % (L1 + 2), Nat.mod_lt _ (by omega)⟩ : Fin (L1 + 2)) = ⟨2 * r, by omega⟩ from
      Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact hpiv
  have hP0_last : P0.getLast (List.cons_ne_nil _ _) = f2 ⟨c0, hc0_lt⟩ := by
    simp only [P0, List.getLast_cons hP0_arc_ne, fwdArc_last _ _ _ hP0_arc_ne]
    congr 1; apply Fin.ext; change (2 * r + (c0 - 2 * r + 1 - 1)) % (L1 + 2) = c0
    rw [show 2 * r + (c0 - 2 * r + 1 - 1) = c0 by omega, Nat.mod_eq_of_lt hc0_lt]
  have hPend_head : Pend.head hPend_ne = f1 ⟨a2q, ha2q_lt⟩ := by
    rw [fwdArc_head _ _ _ hPend_ne]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt ha2q_lt)
  have hPend_last : Pend.getLast hPend_ne = f1 ⟨L1 - 1, by omega⟩ := by
    rw [fwdArc_last _ _ _ hPend_ne]; congr 1; apply Fin.ext
    change (a2q + (L1 - a2q - 1)) % L1 = L1 - 1
    rw [show a2q + (L1 - a2q - 1) = L1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hch : vs.IsChain G.Adj := by
    apply isChain_append (P0 ++ dl) Pend
    · apply isChain_append P0 dl hP0_ch hdl_ch
      intro _ hne; rw [hP0_last, (hdl_end hne).1]; exact (hadj ⟨0, by omega⟩).symm
    · exact fwdArc_chain (by omega) f1 hcyc1 _ _
    · intro _ _; rw [hPend_head]
      by_cases hdl0 : dl = []
      · have hq0 : q = 0 := by have := congrArg List.length hdl0; simp [hdl_len] at this; omega
        have ha_eq : a2q = a0 := by dsimp only [a0, a2q]; congr 1; exact Fin.ext (by simp [hq0])
        simp only [hdl0, List.append_nil, hP0_last]
        rw [show f1 ⟨a2q, ha2q_lt⟩ = f1 ⟨a0, by omega⟩ from congrArg f1 (Fin.ext ha_eq)]
        exact (hadj ⟨0, by omega⟩).symm
      · rw [List.getLast_append_of_ne_nil _ hdl0, (hdl_end hdl0).2]
        exact (hadj ⟨2 * q, by omega⟩).symm
  have hwrap : G.Adj (vs[vs.length - 1]'(by omega)) (vs[0]'(by omega)) := by
    have hne : vs ≠ [] := by intro h; have := congrArg List.length h; rw [hvs_len] at this; simp at this; omega
    have hne_p0 : P0 ≠ [] := List.cons_ne_nil _ _
    have hne_p0dl : P0 ++ dl ≠ [] := List.append_ne_nil_of_left_ne_nil hne_p0 _
    have hlast : vs.getLast hne = f1 ⟨L1 - 1, by omega⟩ := by
      simp only [vs, List.getLast_append_of_ne_nil _ hPend_ne, hPend_last]
    have hhead : vs.head hne = f1 ⟨0, by omega⟩ := by
      simp only [vs, List.head_append_of_ne_nil hne_p0dl, List.head_append_of_ne_nil hne_p0, P0, List.head_cons]
    rw [← List.getLast_eq_getElem hne, ← List.head_eq_getElem_zero hne, hlast, hhead]
    have hstep : (⟨L1 - 1, by omega⟩ : Fin L1) + 1 = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega)]; simp; omega
    rw [← hstep]; exact hcyc1 _
  have hc := cycleGraph_of_nodup_list vs (by omega) hnd hch hwrap
  rw [hvs_len] at hc; exact hno hc

/-- Single-vertex detour cycle of length `L2 - 6 + 2 = L2 - 4 = L1 - 2` on `C_{L1+2}`. -/
private lemma single_detour_gap6 {V : Type*} {G : SimpleGraph V}
    {L : ℕ} [NeZero L] (hL : 11 ≤ L)
    {f : Fin L → V} (hf : Function.Injective f)
    (hcyc : ∀ i : Fin L, G.Adj (f i) (f (i + 1)))
    (v : V) (hv : ∀ i, f i ≠ v) (a : Fin L)
    (h1 : G.Adj v (f a)) (h2 : G.Adj v (f (a + ⟨6, by omega⟩))) :
    cycleGraph (L - 4) ⊑ G := by
  let A := fwdArc f (a.val + 6) (L - 5)
  let vs := v :: A
  have hA_len : A.length = L - 5 := fwdArc_len _ _ _
  have hvs_len : vs.length = L - 4 := by simp [vs, hA_len]; omega
  have hA_ne : A ≠ [] := by intro h; have := congrArg List.length h; rw [hA_len, List.length_nil] at this; omega
  have hnd : vs.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, fwdArc_nodup f hf _ _ (by omega)⟩
    intro h; simp only [A, fwdArc, List.mem_map] at h; obtain ⟨_, _, heq⟩ := h; exact hv _ heq
  have hA_head : A.head hA_ne = f (a + ⟨6, by omega⟩) := by
    rw [fwdArc_head _ _ _ hA_ne]; congr 1
  have hA_last : A.getLast hA_ne = f a := by
    rw [fwdArc_last _ _ _ hA_ne]; congr 1; apply Fin.ext
    change (a.val + 6 + (L - 5 - 1)) % L = a.val
    rw [show a.val + 6 + (L - 5 - 1) = L + a.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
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

/-- Sharp 1-pivot exclusion for `L2 = L1 + 2`: `|D(t2)| <= 4 * r - 4` for `3 <= r <= (L1 - 3) / 2`. -/
private lemma one_pivot_gap2_dir {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin (L1 + 2)} {r : ℕ} (hr_lo : 3 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h1ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card ≤
      4 * r - 4 := by
  obtain ⟨v1, hv1_m⟩ := h1ne
  have hv1 : v1 < L1 := Finset.mem_range.mp (Finset.mem_filter.mp hv1_m).1
  have hv1_adj : G.Adj (f1 ⟨v1, hv1⟩) (f2 (t1 + ⟨v1, by omega⟩)) := (Finset.mem_filter.mp hv1_m).2.2
  -- Shift f1 by v1 and f2 by t2 + v1!
  let g1 : Fin L1 → V := fun i => f1 (⟨v1, hv1⟩ + i)
  let g2 : Fin (L1 + 2) → V := fun j => f2 (t2 + ⟨v1, by omega⟩ + j)
  have hg1 : Function.Injective g1 := fun a b h => add_left_cancel (hf1 h)
  have hg2 : Function.Injective g2 := fun a b h => add_left_cancel (hf2 h)
  have hgdisj : ∀ i j, g1 i ≠ g2 j := fun i j => hdisj _ _
  have hg1_cyc : ∀ i : Fin L1, G.Adj (g1 i) (g1 (i + 1)) := fun i => by
    simp only [g1, ← add_assoc]; exact hcyc1 _
  have hg2_cyc : ∀ j : Fin (L1 + 2), G.Adj (g2 j) (g2 (j + 1)) := fun j => by
    simp only [g2, ← add_assoc]; exact hcyc2 _
  have hgpiv : G.Adj (g1 ⟨0, by omega⟩) (g2 ⟨2 * r, by omega⟩) := by
    have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨0, by omega⟩ = ⟨v1, hv1⟩ := Fin.ext (by rw [Fin.val_add]; simp [Nat.mod_eq_of_lt hv1])
    have h2 : t2 + ⟨v1, by omega⟩ + ⟨2 * r, by omega⟩ = t1 + ⟨v1, by omega⟩ := by rw [ht_eq]; abel
    simp only [g1, g2, h1, h2]; exact hv1_adj
  let cut := L1 - v1
  let D := (Finset.range L1).filter (fun i =>
    ∃ hi : i < L1, G.Adj (g1 ⟨i, hi⟩) (g2 ⟨if i < cut then i else i + 2, by split_ifs <;> omega⟩))
  have hcard : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).card =
      D.card := by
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
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨v - v1, by omega⟩ = t2 + ⟨v, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (v - v1) = v by omega, Nat.mod_eq_of_lt (by omega : v < L1 + 2)]
        simp only [g1, g2, h1, h2]; exact hadj
      · simp only [if_neg hge]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [if_neg (by dsimp only [cut]; omega : ¬ L1 + v - v1 < cut)]
        have h1 : (⟨v1, hv1⟩ : Fin L1) + ⟨L1 + v - v1, by omega⟩ = ⟨v, hvL⟩ := by
          apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (L1 + v - v1) = L1 + v by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hvL]
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨L1 + v - v1 + 2, by omega⟩ = t2 + ⟨v, by omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]
          simp only [show v1 + (L1 + v - v1 + 2) = (L1 + 2) + v by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : v < L1 + 2)]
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
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨i, by omega⟩ = t2 + ⟨v1 + i, by dsimp only [cut] at hlt; omega⟩ := by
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
        have h2 : t2 + ⟨v1, by omega⟩ + ⟨i + 2, by omega⟩ = t2 + ⟨v1 + i - L1, by dsimp only [cut] at hlt; omega⟩ := by
          rw [add_assoc]; congr 1; apply Fin.ext; rw [Fin.val_add]; change (v1 + (i + 2)) % (L1 + 2) = v1 + i - L1
          conv_lhs => rw [show v1 + (i + 2) = (L1 + 2) + (v1 + i - L1) by dsimp only [cut] at hlt; omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [cut] at hlt; omega)]
        simpa only [g1, g2, h1, h2] using hadj
  rw [hcard]
  let Mid := D.filter (fun i => i ≤ 2 * r)
  let Post := D.filter (fun i => 2 * r < i)
  have hD_split : D.card = Mid.card + Post.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := D) (p := fun i => i ≤ 2 * r)
    have h2 : D.filter (fun i => ¬ i ≤ 2 * r) = Post := by
      ext i; simp only [Post, Finset.mem_filter]; constructor <;> (rintro ⟨hi, h⟩; exact ⟨hi, by omega⟩)
    rw [← h2]; exact h1.symm
  -- 1. Mid.card <= 2 * r (at least one forbidden element in [0, 2*r]!)
  have hMid_le : Mid.card ≤ 2 * r := by
    have hforb : ∃ u ≤ 2 * r, u ∉ Mid := by
      by_cases hcut : r - 3 < cut
      · refine ⟨r - 3, by omega, fun hmem => ?_⟩
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2
        simp only [if_pos hcut] at hadj
        by_cases hr3 : r = 3
        · subst hr3
          have hc := single_detour_gap6 (by omega) hg2 hg2_cyc (g1 ⟨0, by omega⟩)
            (fun j h => hgdisj _ _ h.symm) ⟨0, by omega⟩ hadj (by simpa using hgpiv)
          rw [show L1 + 2 - 4 = L1 - 2 by omega] at hc; exact hno hc
        · have ha : (⟨0, by omega⟩ : Fin L1) ≠ ⟨r - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hb : (⟨2 * r, by omega⟩ : Fin (L1 + 2)) ≠ ⟨r - 3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have h1 : ((⟨r - 3, by omega⟩ : Fin L1) - ⟨0, by omega⟩).val = r - 3 := by
            rw [Fin.val_sub]; simp [Nat.mod_eq_of_lt (by omega : r - 3 < L1)]
          have h2 : ((⟨r - 3, by omega⟩ : Fin (L1 + 2)) - ⟨2 * r, by omega⟩).val = L1 - r - 1 := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 + 2 - 2 * r + (r - 3) = L1 - r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have hc := two_cross_edge_cycle (by omega) (by omega) hg1 hg2 hgdisj hg1_cyc hg2_cyc ha hb hgpiv hadj
            (Or.inl h1.symm) (Or.inl h2.symm)
          rw [show r - 3 + (L1 - r - 1) + 2 = L1 - 2 by omega] at hc; exact hno hc
      · refine ⟨r + 1, by omega, fun hmem => ?_⟩
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2.2
        simp only [if_neg (by omega : ¬ r + 1 < cut)] at hadj
        by_cases hr3 : r = 3
        · subst hr3
          exact hno (single_detour_gap4 (by omega) hg1 hg1_cyc (g2 ⟨6, by omega⟩)
            (fun i h => hgdisj _ _ h) ⟨0, by omega⟩ hgpiv.symm (by simpa using hadj.symm))
        · have ha : (⟨0, by omega⟩ : Fin L1) ≠ ⟨r + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
          have hb : (⟨2 * r, by omega⟩ : Fin (L1 + 2)) ≠ ⟨r + 3, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have h1 : ((⟨0, by omega⟩ : Fin L1) - ⟨r + 1, by omega⟩).val = L1 - r - 1 := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 - (r + 1) + 0 = L1 - r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have h2 : ((⟨2 * r, by omega⟩ : Fin (L1 + 2)) - ⟨r + 3, by omega⟩).val = r - 3 := by
            rw [Fin.val_sub]; dsimp only
            rw [show L1 + 2 - (r + 3) + 2 * r = (L1 + 2) + (r - 3) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hc := two_cross_edge_cycle (by omega) (by omega) hg1 hg2 hgdisj hg1_cyc hg2_cyc ha hb hgpiv hadj
            (Or.inr h1.symm) (Or.inr h2.symm)
          rw [show L1 - r - 1 + (r - 3) + 2 = L1 - 2 by omega] at hc; exact hno hc
    obtain ⟨u, hu_le, hu_not⟩ := hforb
    have hsub : Mid ⊆ (Finset.range (2 * r + 1)).erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ hx), Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
    omega
  -- 2. Post.card <= 2 * r - 4!
  have hPost_le : Post.card ≤ 2 * r - 4 := by
    by_contra hgt; push Not at hgt
    let PA := Post.filter (fun i => i < cut)
    let PB := Post.filter (fun i => ¬ i < cut)
    have hPAB : PA.card + PB.card = Post.card := Finset.card_filter_add_card_filter_not _
    let eA := PA.orderEmbOfFin rfl
    let eB := PB.orderEmbOfFin rfl
    have hbuild : ∀ (q m : ℕ), m ≤ PA.card → (2 * q + 1 - m) ≤ PB.card → m ≤ 2 * q + 1 →
        (if m = 2 * q + 1 ∨ m % 2 = 1 then 2 * q + 1 = 2 * r - 3 else 2 * q + 1 = 2 * r - 5) → False := by
      intro q m hmA hmB hm_le hbal
      let a : Fin (2 * q + 1) → ℕ := fun i =>
        if hi : i.val < m then eA ⟨i.val, by omega⟩ else eB ⟨i.val - m, by omega⟩
      have hma : StrictMono a := by
        intro i j hij; dsimp only [a]
        split_ifs with h1 h2 h2
        · exact eA.strictMono (Fin.mk_lt_mk.mpr hij)
        · have hA1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl ⟨i.val, by omega⟩)).2
          have hB2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl ⟨j.val - m, by omega⟩)).2
          change eA ⟨i.val, by omega⟩ < eB ⟨j.val - m, by omega⟩
          dsimp only [eA, eB]; omega
        · omega
        · exact eB.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hlo : 2 * r < a ⟨0, by omega⟩ := by
        dsimp only [a]; split_ifs with h1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl _)).1).2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl _)).1).2
      have hhi : ∀ i, a i < L1 := by
        intro i; dsimp only [a]; split_ifs with h1
        · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PA rfl _)).1).1).1
        · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem PB rfl _)).1).1).1
      have hadj : ∀ i, G.Adj (g1 ⟨a i, hhi i⟩) (g2 ⟨if i.val < m then a i else a i + 2, by
          have := hhi i; split_ifs <;> omega⟩) := by
        intro i; dsimp only [a]; split_ifs with h1
        · have hm := Finset.orderEmbOfFin_mem PA rfl ⟨i.val, by omega⟩
          have hlt := (Finset.mem_filter.mp hm).2
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.2
          simpa only [if_pos hlt] using ha
        · have hm := Finset.orderEmbOfFin_mem PB rfl ⟨i.val - m, by omega⟩
          have hnlt := (Finset.mem_filter.mp hm).2
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.2
          simpa only [if_neg hnlt] using ha
      exact gap2_detour_post hL1 hg1 hg2 hgdisj hg1_cyc hg2_cyc hno hr_lo hr_hi hm_le hbal hgpiv a hma hlo hhi hadj
    by_cases hA_big : 2 * r - 3 ≤ PA.card
    · exact hbuild (r - 2) (2 * r - 3) hA_big (by omega) (by omega) (by rw [if_pos (Or.inl (by omega))]; omega)
    · by_cases hB_big : 2 * r - 5 ≤ PB.card
      · exact hbuild (r - 3) 0 (by omega) (by omega) (by omega) (by rw [if_neg (by omega)]; omega)
      · by_cases hA_odd : PA.card % 2 = 1
        · exact hbuild (r - 2) PA.card (le_refl _) (by omega) (by omega) (by rw [if_pos (Or.inr hA_odd)]; omega)
        · -- PA.card is even, PA.card <= 2*r - 4, PB.card <= 2*r - 6, PA + PB >= 2*r - 3 => r >= 4 and PB >= 1!
          let m := min PA.card (2 * r - 6)
          have hm_ev : m % 2 = 0 := by
            dsimp only [m]; rcases min_choice PA.card (2 * r - 6) with h | h <;> rw [h] <;> omega
          exact hbuild (r - 3) m (min_le_left _ _) (by dsimp only [m]; omega) (by dsimp only [m]; omega)
            (by rw [if_neg (by dsimp only [m] at *; omega)]; omega)
  omega

/-- Reverse direction for `L2 = L1 + 2`: `|D(t1)| <= 4 * r - 4` when `D(t2)` is nonempty. -/
private lemma one_pivot_gap2_rev {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G))
    {t1 t2 : Fin (L1 + 2)} {r : ℕ} (hr_lo : 3 ≤ r) (hr_hi : 2 * r ≤ L1 - 3)
    (ht_eq : t1 = t2 + ⟨2 * r, by omega⟩)
    (h2ne : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t2 + ⟨v, by omega⟩)))).Nonempty) :
    ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t1 + ⟨v, by omega⟩)))).card ≤
      4 * r - 4 := by
  let r1 : Fin L1 → V := fun i => f1 (⟨L1 - 1, by omega⟩ - i)
  let r2 : Fin (L1 + 2) → V := fun j => f2 (⟨L1 + 1, by omega⟩ - j)
  have hr1_inj : Function.Injective r1 := fun a b h => sub_right_inj.mp (hf1 h)
  have hr2_inj : Function.Injective r2 := fun a b h => sub_right_inj.mp (hf2 h)
  have hr_disj : ∀ i j, r1 i ≠ r2 j := fun i j => hdisj _ _
  have hr1_cyc : ∀ i : Fin L1, G.Adj (r1 i) (r1 (i + 1)) := by
    intro i; simp only [r1]
    rw [show (⟨L1 - 1, by omega⟩ : Fin L1) - i = (⟨L1 - 1, by omega⟩ - (i + 1)) + 1 by abel]
    exact (hcyc1 _).symm
  have hr2_cyc : ∀ j : Fin (L1 + 2), G.Adj (r2 j) (r2 (j + 1)) := by
    intro j; simp only [r2]
    rw [show (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) - j = (⟨L1 + 1, by omega⟩ - (j + 1)) + 1 by abel]
    exact (hcyc2 _).symm
  let deltaF : Fin (L1 + 2) := ⟨2, by omega⟩
  let t1' : Fin (L1 + 2) := deltaF - t1
  let t2' : Fin (L1 + 2) := deltaF - t2
  have ht'_eq : t2' = t1' + ⟨2 * r, by omega⟩ := by simp only [t1', t2', ht_eq]; abel
  have hrev_bij : ∀ (t : Fin (L1 + 2)),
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
      have h2' : (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) - ((deltaF - t) + ⟨L1 - 1 - v, by omega⟩) = t + ⟨v, by omega⟩ := by
        have : (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) = deltaF + ⟨L1 - 1 - v, by omega⟩ + ⟨v, by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt (by omega : 2 + (L1 - 1 - v) < L1 + 2),
              Nat.mod_eq_of_lt (by omega : 2 + (L1 - 1 - v) + v < L1 + 2)]; omega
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
      have h2' : (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) - ((deltaF - t) + ⟨v', by omega⟩) = t + ⟨L1 - 1 - v', by omega⟩ := by
        have : (⟨L1 + 1, by omega⟩ : Fin (L1 + 2)) = deltaF + ⟨v', by omega⟩ + ⟨L1 - 1 - v', by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, Fin.val_add]; simp only [deltaF]
          rw [Nat.mod_eq_of_lt (by omega : 2 + v' < L1 + 2),
              Nat.mod_eq_of_lt (by omega : 2 + v' + (L1 - 1 - v') < L1 + 2)]; omega
        rw [this]; abel
      simp only [r1, r2, h1', h2'] at hadj; exact hadj
  rw [hrev_bij t1]
  have h2ne' : ((Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (r1 ⟨v, hv⟩) (r2 (t2' + ⟨v, by omega⟩)))).Nonempty := by
    rw [← Finset.card_pos, ← hrev_bij t2]; exact Finset.card_pos.mpr h2ne
  exact one_pivot_gap2_dir hL1 hr1_inj hr2_inj hr_disj hr1_cyc hr2_cyc hno hr_lo hr_hi ht'_eq h2ne'

/-- **Sharp Gap-2 O-O Bound:** For disjoint odd cycles `O1` (length `L1 >= 13`) and `O2` (length `L1 + 2`)
in a `C_{L1 - 2}`-free graph `G`: `e(O1, O2) <= 12 * (L1 + 2)`. -/
theorem gap2_oo_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 : ℕ} [NeZero L1] [NeZero (L1 + 2)] (hL1 : 13 ≤ L1) (hodd1 : Odd L1)
    {f1 : Fin L1 → V} {f2 : Fin (L1 + 2) → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin (L1 + 2), G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 2) => G.Adj (f1 p.1) (f2 p.2))).card ≤
      12 * (L1 + 2) := by
  have hodd2 : Odd (L1 + 2) := by rcases hodd1 with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
  let D : Fin (L1 + 2) → Finset ℕ := fun t =>
    (Finset.range L1).filter (fun v => ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (t + ⟨v, by omega⟩)))
  have hcard_eq : (Finset.univ.filter (fun p : Fin L1 × Fin (L1 + 2) => G.Adj (f1 p.1) (f2 p.2))).card =
      ∑ t : Fin (L1 + 2), (D t).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2 - ⟨p.1.val, by have := p.1.isLt; omega⟩, p.1.val⟩) ?_ ?_ ?_
    · intro p hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.1.isLt, p.1.isLt, ?_⟩⟩
      simpa using (Finset.mem_filter.mp hp).2
    · intro p1 _ p2 _ heq
      have h1 : p1.1.val = p2.1.val := congrArg Sigma.snd heq
      have h2 : p1.2 - ⟨p1.1.val, by have := p1.1.isLt; omega⟩ = p2.2 - ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        congrArg Sigma.fst heq
      have hidx : (⟨p1.1.val, by have := p1.1.isLt; omega⟩ : Fin (L1 + 2)) = ⟨p2.1.val, by have := p2.1.isLt; omega⟩ :=
        Fin.ext h1
      rw [hidx] at h2; exact Prod.ext (Fin.ext h1) (sub_left_inj.mp h2)
    · intro s hs
      obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hs
      have hvL1 := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hadj := (Finset.mem_filter.mp hv).2.2
      exact ⟨(⟨s.2, hvL1⟩, s.1 + ⟨s.2, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, by ext <;> simp⟩
  let x : Fin (L1 + 2) → ℕ := fun i => (D (i + i)).card
  have hsum_bij : ∑ t : Fin (L1 + 2), (D t).card = ∑ i : Fin (L1 + 2), x i := by
    symm; exact Fintype.sum_bijective (fun i : Fin (L1 + 2) => i + i) (doubling_bijective hodd2) _ _ (fun _ => rfl)
  rw [hcard_eq, hsum_bij]
  have hx_le : ∀ i, x i ≤ L1 := fun i => le_trans (Finset.card_filter_le _ _) (by simp)
  have hpiv : ∀ i j : Fin (L1 + 2), ∀ r : ℕ, 3 ≤ r → 2 * r ≤ L1 - 3 →
      ((i - j).val = r ∨ (j - i).val = r) → 4 * r - 3 ≤ x i → x j = 0 := by
    intro i j r hr_lo hr_hi hdir hxi
    by_contra hxj
    have hxj_ne : (D (j + j)).Nonempty := Finset.card_pos.mp (by change 0 < x j; omega)
    have h2r_lt : 2 * r < L1 + 2 := by omega
    have hr_lt : r < L1 + 2 := by omega
    rcases hdir with hij | hji
    · have hij' : i = j + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hij)
      have ht_eq : i + i = (j + j) + ⟨2 * r, h2r_lt⟩ := by
        rw [hij']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_gap2_rev hL1 hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi ht_eq hxj_ne
      change x i ≤ 4 * r - 4 at hbd; omega
    · have hji' : j = i + ⟨r, hr_lt⟩ := eq_add_of_sub_eq' (Fin.ext hji)
      have ht_eq : j + j = (i + i) + ⟨2 * r, h2r_lt⟩ := by
        rw [hji']; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_add]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hbd := one_pivot_gap2_dir hL1 hf1 hf2 hdisj hcyc1 hcyc2 hno hr_lo hr_hi ht_eq hxj_ne
      change x i ≤ 4 * r - 4 at hbd; omega
  refine greedy_peak_pack (by omega) 2 9 12 (by omega) (by omega) (by omega) (by omega)
    (fun M => (M + 3) / 4) x (fun a b hab => by omega)
    (fun i => by have := hx_le i; omega)
    (fun i j r hlo hhi hdir => hpiv i j r hlo (by have := hx_le i; omega) hdir (by omega))
    (fun i j hdir hxi => hpiv i j 3 (by omega) (by omega) hdir (by omega)) ?_
  intro p hpT
  -- x p + 2 * max (x p) 16 <= 12 * ((x p + 3) / 4 + 1) for ALL x p >= 9!
  omega

end OddSharpOO

namespace OddH2R1H4H2Proof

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

/-- Main Theorem D1: for any odd cycle `O` of odd length `L >= 13` in `G[U]`,
if `¬ (cycleGraph (L - 2) ⊑ G.induce U)`, then
`3 * |{(x, y) : G.Adj (f x) (f y)}| <= L^2 + 6 * L` (equivalently `6 * e(O) <= L^2 + 6 * L`). -/
theorem thm_d1_chord_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L]
    (hL_odd : Odd L) (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U)) :
    3 * ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card ≤
      L * L + L + 6 := by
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
  -- Bound Eeven by L (cycle edges) + 2 (gap 2) + sum over M = (L - 7)/2 even gaps in [4, L - 5]
  rcases hL_odd with ⟨m, hmL⟩
  let M := m - 3
  let F : ℕ → ℕ := fun t => ((Finset.univ : Finset (ZMod L)).filter (fun s => hasChZ G fz inv2 s (4 + 2 * t))).card
  have hEeven_le : Eeven.card ≤ L + 2 + ∑ t ∈ Finset.range M, F t := by
    let E_cyc := Eeven.filter (fun p => (p.2 - p.1).val = L - 1)
    let E_g2 := Eeven.filter (fun p => (p.2 - p.1).val = 2)
    let E_mid := Eeven.filter (fun p => 4 ≤ (p.2 - p.1).val ∧ (p.2 - p.1).val ≤ L - 5)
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
      -- Gap L - 3 is impossible (single chord yields C_{L - 2}!)
      have hneL3 : (p.2 - p.1).val ≠ L - 3 := by
        intro hL3
        have hp2 : p.2 = ⟨(p.1.val + (L - 3)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
          apply Fin.ext
          have hadd := Fin.val_add p.1 (p.2 - p.1)
          rw [add_sub_cancel, hL3] at hadd
          exact hadd
        have hch : G.Adj (f p.1) (f ⟨(p.1.val + (L - 3)) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
          rwa [← hp2]
        have hcyc := odd_cycle_of_even_chord (by omega) f hmem hadj p.1 (L - 3) (by omega) (le_refl _) hch
        rw [show L - 3 + 1 = L - 2 by omega] at hcyc; exact hno hcyc
      by_cases hL1 : (p.2 - p.1).val = L - 1
      · left; exact ⟨hp, hL1⟩
      · by_cases h2 : (p.2 - p.1).val = 2
        · right; left; exact ⟨hp, h2⟩
        · right; right; exact ⟨hp, by omega, by omega⟩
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
  have hsum_M : 2 * (∑ t ∈ Finset.range M, F t) ≤ 2 * (q * L) + r * (L - 1) := by
    have hM_eq : M = 3 * q + r := (Nat.div_add_mod M 3).symm
    have hhr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hhr with hr0 | hr1 | hr2
    · rw [show M = 3 * q by omega, hr0]; have := hsum_range q (by omega); omega
    · rw [show M = 3 * q + 1 by omega, hr1, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_F (3 * q) (by omega); omega
    · rw [show M = (3 * q + 1) + 1 by omega, hr2, Finset.sum_range_succ, Finset.sum_range_succ]
      have := hsum_range q (by omega); have := hsingle_F (3 * q) (by omega)
      have := hsingle_F (3 * q + 1) (by omega); omega
  have hqr : 3 * q + r = M := Nat.div_add_mod M 3
  have hr_lt : r < 3 := Nat.mod_lt M (by omega)
  have h6M : 6 * q + 2 * r + 7 = L := by omega
  have hrL : r * (L - 1) + r = r * L := by
    calc r * (L - 1) + r = r * (L - 1 + 1) := by ring
      _ = r * L := by rw [show L - 1 + 1 = L by omega]
  change 3 * Eord.card ≤ L * L + L + 6
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 <;> nlinarith


lemma cycArc_adj {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (f : Fin L ↪ V) (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (a len i : ℕ)
    (_hi : i + 1 < len) :
    G.Adj (f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩)
          (f ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
  have hnext : (⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) + 1 =
      ⟨(a + (i + 1)) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
    simp [Nat.add_assoc]
  rw [← hnext]
  exact hadj _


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
private lemma start_block_charging_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A' : Finset (ZMod L))
    (hno3 : ∀ x ∈ A', x + 3 ∉ A') (hno4 : ∀ x ∈ A', x + 4 ∉ A')
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A'.card ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := by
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
  have hlocal : ∀ s ∈ S, 5 * (blk s).card ≤ 3 * (Qblk s).card := by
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
      have hQ5 : 5 ≤ (Qblk s).card := by
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring
            · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
          simpa using hT
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
        · exact absurd rfl hq12
        · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl
            · simpa using (hmem_add s hs_in).1
            · simpa using (hmem_add (s + 1) hs1).1
            · simpa using (hmem_add (s + 2) hs2).1
            · convert (hmem_add s hs_in).2.2 using 1; norm_num
            · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring)
          simpa using hT
      omega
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
      omega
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
      omega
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
      omega
  have hQsub : S.biUnion Qblk ⊆ A' ∪ A'.image (· + q1) ∪ A'.image (· + q2) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨s, _, hzs⟩ := hz
    simp only [Qblk, Finset.mem_union, Finset.mem_image] at hzs ⊢
    rcases hzs with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mp h0).1)
    · exact Or.inl (Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩)
    · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
  calc 5 * A'.card ≤ 5 * (S.biUnion blk).card := Nat.mul_le_mul_left 5 (Finset.card_le_card hcover)
    _ ≤ 5 * ∑ s ∈ S, (blk s).card := Nat.mul_le_mul_left 5 Finset.card_biUnion_le
    _ = ∑ s ∈ S, 5 * (blk s).card := Finset.mul_sum _ _ _
    _ ≤ ∑ s ∈ S, 3 * (Qblk s).card := Finset.sum_le_sum hlocal
    _ = 3 * ∑ s ∈ S, (Qblk s).card := (Finset.mul_sum _ _ _).symm
    _ = 3 * (S.biUnion Qblk).card := by rw [Finset.card_biUnion hQdisj]
    _ ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := Nat.mul_le_mul_left 3 (Finset.card_le_card hQsub)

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
    (hH3 : (A.filter (fun x => x + 3 ∈ A)).card ≤ 2)
    (hcr : ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A →
      ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    5 * A.card + 3 * B.card ≤ 3 * L + 25 := by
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
  -- Combine start_block_charging_zmod on A' = A \ H3(A) with (ka, kb)!
  let A' := A.filter (fun x => x + 3 ∉ A)
  have hA'_card : A.card ≤ A'.card + 2 := by
    have hsp := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x + 3 ∈ A)
    dsimp only [A']
    omega
  have hA'_no3 : ∀ x ∈ A', x + 3 ∉ A' := fun x hx hx3 =>
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx3).1
  have hA'_no4 : ∀ x ∈ A', x + 4 ∉ A' := fun x hx hx4 =>
    hA_no4 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx4).1
  have hfinish : ∀ (ka kb : ℕ), (ka = 1 ∨ ka = 5) → (kb = 2 ∨ kb = 4) →
      (Sk ka \ Sk 3).card ≤ 1 → (Sk kb \ Sk 3).card ≤ 1 →
      5 * A.card + 3 * B.card ≤ 3 * L + 25 := by
    intro ka kb hka hkb haka hakb
    let AP := A.image (fun x => x - (ka : ZMod L)) ∪
              A.image (fun x => x - (kb : ZMod L)) ∪
              A.image (fun x => x - (3 : ZMod L))
    have hB_AP : (B ∩ AP).card ≤ 5 := by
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
        _ ≤ 5 := by omega
    have hB_plus_AP : B.card + AP.card ≤ L + 5 := by
      have hu := Finset.card_union_add_card_inter B AP
      have hleL : (B ∪ AP).card ≤ L := by
        have := Finset.card_le_univ (B ∪ AP); simpa [ZMod.card] using this
      omega
    have h5A'_le : 5 * A'.card ≤ 3 * AP.card := by
      have hshift_card : ∀ (m0 q1 q2 : ZMod L),
          (q1 = 1 ∨ q1 = 2) → (q2 = 2 ∨ q2 = 3) → q1 ≠ q2 →
          (∀ x ∈ A', x - m0 ∈ AP ∧ x + q1 - m0 ∈ AP ∧ x + q2 - m0 ∈ AP) →
          5 * A'.card ≤ 3 * AP.card := by
        intro m0 q1 q2 hq1 hq2 hq12 hmem_sh
        let Qset := A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)
        have h1 : 5 * A'.card ≤ 3 * Qset.card := start_block_charging_zmod hL A' hA'_no3 hA'_no4 q1 q2 hq1 hq2 hq12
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
        omega
      have hne_z : ∀ a b : ℕ, a < b → b < 5 → (a : ZMod L) ≠ (b : ZMod L) := by
        intro a b hab hb h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hA'_sub : ∀ x ∈ A', x ∈ A := fun x hx => (Finset.mem_filter.mp hx).1
      rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
      · apply hshift_card 3 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 4 1 3 (Or.inl rfl) (Or.inr rfl) (by simpa using hne_z 1 3 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 5 2 3 (Or.inr rfl) (Or.inr rfl) (by simpa using hne_z 2 3 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩
      · apply hshift_card 5 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega))
        intro x hx; have hxA := hA'_sub x hx
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)⟩
    omega
  rcases ha15 with (h1e | h5e) | ⟨ha1_le, _⟩ <;> rcases ha24 with ha2_le | ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) (by simp [h1e]) ha2_le
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp [h1e]) ha4_le
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp [h5e]) ha2_le
  · exact hfinish 5 4 (Or.inr rfl) (Or.inr rfl) (by simp [h5e]) ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) ha1_le ha2_le
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) ha1_le ha4_le

/-- Main Theorem C1 (zero-exhaustion): `8 * min(d(u, O), d(v, O)) <= 3 * L + 25` for all `L >= 13`. -/
theorem thm_c1_pair_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 25 := by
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
  -- Either |H3(Az)| <= 2 or |H3(Bz)| <= 2!
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  by_cases hBemp : H3B = ∅
  · have hB0 : H3B.card ≤ 2 := by simp [hBemp]
    have h1 := thm_c1_asym_zmod hL_ge Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out) hB0
      (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA2 : H3A.card ≤ 2 := by
      let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
      have hT_card : T.card = H3A.card := by
        apply Finset.card_image_of_injOn
        intro a _ b _ hab; have := (ZMod.val_injective L) hab; linear_combination this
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
      by_contra hgt2
      push Not at hgt2
      let e := T.orderEmbOfFin rfl
      have m0 : e ⟨0, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨0, by omega⟩
      have m1 : e ⟨1, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨1, by omega⟩
      have m2 : e ⟨2, by omega⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨2, by omega⟩
      have s01 : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (by show 0 < 1; omega)
      have s12 : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ := e.strictMono (by show 1 < 2; omega)
      have h05 := hT_sub _ m0; have h15 := hT_sub _ m1; have h25 := hT_sub _ m2
      have n01 := hT_no_adj _ m0 _ m1 s01
      have n12 := hT_no_adj _ m1 _ m2 s12
      have n02 := hT_no_adj _ m0 _ m2 (lt_trans s01 s12)
      omega
    have h1 := thm_c1_asym_zmod hL_ge Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out) hA2
      (hcr_gen u v huU hvU huv hu_out hv_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega


/- ### Section 6: Graph Edge Partition, Helper Bounds & 12-Cell Closure -/

private lemma copy_induce_to_top {V : Type*} {G : SimpleGraph V} {A : Set V} {L : ℕ}
    (hc : cycleGraph L ⊑ G.induce A) : cycleGraph L ⊑ G := by
  obtain ⟨f⟩ := hc
  refine ⟨⟨⟨fun x => (f x).val, fun hadj => f.toHom.map_rel' hadj⟩, ?_⟩⟩
  intro x y hxy
  exact f.injective (Subtype.ext hxy)

private lemma sum_ext_deg_c1 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {k d L : ℕ} [NeZero L]
    (hk : 5 ≤ k) (hd_even : d % 2 = 0) (hd_ge : 2 ≤ d) (hL_eq : L = 2 * k + 1 + d)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (VR : Finset V) (hVR_U : ∀ v ∈ VR, v ∈ U) (hVR_out : ∀ v ∈ VR, ∀ j, f j ≠ v) :
    8 * ∑ v ∈ VR, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card ≤
      VR.card * (3 * L + 25) + L := by
  let deg : V → ℕ := fun v => ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card
  change 8 * ∑ v ∈ VR, deg v ≤ VR.card * (3 * L + 25) + L
  by_cases hemp : VR = ∅
  · simp [hemp]
  · have hne : VR.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨vmax, hvmax_in, hvmax_ge⟩ := Finset.exists_max_image VR deg hne
    have hnoL2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U) :=
      hno (L - 2) ⟨(L - 3) / 2, by omega⟩ (by omega) (by omega)
    have hmax_deg : 2 * deg vmax ≤ L - 1 :=
      (external_deg_bound hk hd_even hd_ge hL_eq f hmem hadj hno vmax
        (hVR_U vmax hvmax_in) (hVR_out vmax hvmax_in)).1
    have hother : ∀ v ∈ VR.erase vmax, 8 * deg v ≤ 3 * L + 25 := by
      intro v hv
      have hv_ne : v ≠ vmax := (Finset.mem_erase.mp hv).1
      have hv_in : v ∈ VR := (Finset.mem_erase.mp hv).2
      have hpair := thm_c1_pair_bound (by omega) f hmem hadj hnoL2 v vmax
        (hVR_U v hv_in) (hVR_U vmax hvmax_in) hv_ne (hVR_out v hv_in) (hVR_out vmax hvmax_in)
      have hle : deg v ≤ deg vmax := hvmax_ge v hv_in
      have hmin : min (deg v) (deg vmax) = deg v := min_eq_left hle
      simpa only [deg, hmin] using hpair
    have hsplit : ∑ v ∈ VR, deg v = deg vmax + ∑ v ∈ VR.erase vmax, deg v :=
      (Finset.add_sum_erase VR deg hvmax_in).symm
    have hsum_er : 8 * ∑ v ∈ VR.erase vmax, deg v ≤ (VR.card - 1) * (3 * L + 25) := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ VR.erase vmax, 8 * deg v
          ≤ ∑ _v ∈ VR.erase vmax, (3 * L + 25) := Finset.sum_le_sum hother
        _ = (VR.erase vmax).card * (3 * L + 25) := by simp
        _ = (VR.card - 1) * (3 * L + 25) := by rw [Finset.card_erase_of_mem hvmax_in]
    have hpos : 1 ≤ VR.card := Finset.card_pos.mpr hne
    have hmul : (VR.card - 1) * (3 * L + 25) + (3 * L + 25) = VR.card * (3 * L + 25) := by
      have : VR.card - 1 + 1 = VR.card := by omega
      calc (VR.card - 1) * (3 * L + 25) + (3 * L + 25) = (VR.card - 1 + 1) * (3 * L + 25) := by ring
        _ = VR.card * (3 * L + 25) := by rw [this]
    omega

private lemma sum_ext_deg_div {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {k d L : ℕ} [NeZero L]
    (hk : 5 ≤ k) (hd_even : d % 2 = 0) (hd_ge : 2 ≤ d) (hL_eq : L = 2 * k + 1 + d)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (VR : Finset V) (hVR_U : ∀ v ∈ VR, v ∈ U) (hVR_out : ∀ v ∈ VR, ∀ j, f j ≠ v) :
    (d + 6) * ∑ v ∈ VR, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card ≤
      VR.card * (4 * L) := by
  rw [Finset.mul_sum]
  calc ∑ v ∈ VR, (d + 6) * ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card
      ≤ ∑ _v ∈ VR, 4 * L := by
        apply Finset.sum_le_sum
        intro v hv
        exact (external_deg_bound hk hd_even hd_ge hL_eq f hmem hadj hno v (hVR_U v hv) (hVR_out v hv)).2
    _ = VR.card * (4 * L) := by simp

private lemma ordered_adj_partition4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (V1 V2 V3 VR : Finset V)
    (hd12 : Disjoint V1 V2) (hd13 : Disjoint V1 V3) (hd1R : Disjoint V1 VR)
    (hd23 : Disjoint V2 V3) (hd2R : Disjoint V2 VR) (hd3R : Disjoint V3 VR)
    (hcov : ∀ v : V, v ∈ V1 ∨ v ∈ V2 ∨ v ∈ V3 ∨ v ∈ VR) :
    let ord : Finset V → Finset V → ℕ := fun A B => ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card
    2 * G.edgeFinset.card =
      ord V1 V1 + ord V2 V2 + ord V3 V3 + ord VR VR +
      2 * (ord V1 V2 + ord V1 V3 + ord V2 V3 + ord VR V1 + ord VR V2 + ord VR V3) := by
  intro ord
  have h2e : 2 * G.edgeFinset.card = ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ u : V, G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
      intro u
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [← hsum, Finset.sum_congr rfl (fun u _ => hdeg u)]
  have hord_sum : ∀ A B : Finset V, ord A B = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
    intro A B; simp only [ord, Finset.card_filter, Finset.sum_product]
  have hord_symm : ∀ A B : Finset V, ord A B = ord B A := by
    intro A B; rw [hord_sum, hord_sum, Finset.sum_comm]
    congr 1; ext v; congr 1; ext u; simp [SimpleGraph.adj_comm]
  have huniv : (Finset.univ : Finset V) = V1 ∪ (V2 ∪ (V3 ∪ VR)) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_union, true_iff]; exact hcov v
  have hd_u1 : Disjoint V1 (V2 ∪ (V3 ∪ VR)) :=
    Finset.disjoint_union_right.mpr ⟨hd12, Finset.disjoint_union_right.mpr ⟨hd13, hd1R⟩⟩
  have hd_u2 : Disjoint V2 (V3 ∪ VR) := Finset.disjoint_union_right.mpr ⟨hd23, hd2R⟩
  have hsplit_sum : ∀ g : V → ℕ,
      ∑ x : V, g x = (∑ x ∈ V1, g x) + (∑ x ∈ V2, g x) + (∑ x ∈ V3, g x) + (∑ x ∈ VR, g x) := by
    intro g; conv_lhs => rw [huniv]
    rw [Finset.sum_union hd_u1, Finset.sum_union hd_u2, Finset.sum_union hd3R]; omega
  rw [h2e, hsplit_sum]
  have hinner : ∀ A : Finset V,
      ∑ u ∈ A, ∑ v : V, (if G.Adj u v then 1 else 0) = ord A V1 + ord A V2 + ord A V3 + ord A VR := by
    intro A
    have h1 : ∀ u ∈ A, ∑ v : V, (if G.Adj u v then 1 else 0) =
        (∑ v ∈ V1, if G.Adj u v then 1 else 0) + (∑ v ∈ V2, if G.Adj u v then 1 else 0) +
        (∑ v ∈ V3, if G.Adj u v then 1 else 0) + (∑ v ∈ VR, if G.Adj u v then 1 else 0) :=
      fun u _ => hsplit_sum (fun v => if G.Adj u v then 1 else 0)
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [hord_sum]
  rw [hinner V1, hinner V2, hinner V3, hinner VR]
  rw [hord_symm V2 V1, hord_symm V3 V1, hord_symm V3 V2, hord_symm V1 VR, hord_symm V2 VR, hord_symm V3 VR]
  omega

private lemma quad_le_endpoints (a b c x lo hi : ℤ) (ha : 0 ≤ a) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h1 : a * lo * lo + b * lo + c < 0) (h2 : a * hi * hi + b * hi + c < 0) :
    a * x * x + b * x + c < 0 := by
  have hmul : 0 ≤ a * ((x - lo) * (hi - x)) := mul_nonneg ha (mul_nonneg (by omega) (by omega))
  by_cases heq : lo = hi
  · subst heq; rw [show x = lo by omega]; exact h1
  · have hpos : 0 < hi - lo := by omega
    have hcomb : (hi - x) * (a * lo * lo + b * lo + c) + (x - lo) * (a * hi * hi + b * hi + c) < 0 := by
      nlinarith
    have hid : (hi - lo) * (a * x * x + b * x + c) =
        (hi - x) * (a * lo * lo + b * lo + c) + (x - lo) * (a * hi * hi + b * hi + c)
        - (hi - lo) * (a * ((x - lo) * (hi - x))) := by ring
    nlinarith



private lemma cell_C0 (k d1 d2 d3 R : ℤ) (hk_lo : 5 ≤ k) (hk_hi : k ≤ 6)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 6 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    2 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 3 * (L1 * L2) + 3 * (L1 * L3) + 3 * (L2 * L3) + 6 * (R * L1) + 6 * (R * L2) + 6 * (R * L3) + 6 * R * (R - 1) + 12 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 2 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 1 * (2 * (d1 * d1 + d2 * d2 + d3 * d3) + 3 * (d1 * d2) + 3 * (d1 * d3) + 3 * (d2 * d3)) ≤ 2 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 1 * (8 * d1 + 8 * d2 + 8 * d3) ≤ 8 * S := by omega
  have hkd : 1 * ((8 * d1 + 8 * d2 + 8 * d3) * k) ≤ 8 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 1 * (6 * d1 + 6 * d2 + 6 * d3) ≤ 6 * S := by omega
  have hRd : 1 * (R * (6 * d1 + 6 * d2 + 6 * d3)) ≤ 6 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 1 * (12 * d1 + 12 * d2 + 12 * d3) ≤ 12 * S := by omega
  suffices hSR : 6 * R * R + (24 * k + 12 + 6 * S) * R +
      (2 * S * S + (8 * k + 12) * S + (-44 * k * k + 32 * k + 57)) < 0 by
    have hexp : 1 * (2 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 3 * ((2 * k + 1 + d1) * (2 * k + 1 + d2)) + 3 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 3 * ((2 * k + 1 + d2) * (2 * k + 1 + d3)) + 6 * (R * (2 * k + 1 + d1)) + 6 * (R * (2 * k + 1 + d2)) + 6 * (R * (2 * k + 1 + d3)) + 6 * R * (R - 1) + 12 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 2 * (8 * k + 1) * (8 * k)) =
        6 * R * R + (24 * k + 12) * R + 1 * (R * (6 * d1 + 6 * d2 + 6 * d3)) +
        1 * (2 * (d1 * d1 + d2 * d2 + d3 * d3) + 3 * (d1 * d2) + 3 * (d1 * d3) + 3 * (d2 * d3)) + 1 * ((8 * d1 + 8 * d2 + 8 * d3) * k) +
        1 * (12 * d1 + 12 * d2 + 12 * d3) + (-44 * k * k + 32 * k + 57) := by ring
    have hSR' : (24 * k + 12 + 6 * S) * R = (24 * k + 12) * R + 6 * (S * R) := by ring
    have hKS' : (8 * k + 12) * S = 8 * (k * S) + 12 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 6 (24 * k + 12 + 6 * S)
    (2 * S * S + (8 * k + 12) * S + (-44 * k * k + 32 * k + 57))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 2 (8 * k + 12) (-44 * k * k + 32 * k + 57)
      S 6 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -44 * k * k + 80 * k + 201 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 5)]
    · suffices hk : -20 * k * k + 24 * k + 41 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 5)]
  · suffices hrm : 2 * S * S + (-28 * k + 12) * S + (28 * k * k + -40 * k + 57) < 0 by
      have hid2 : 6 * (2 * k - 2 - S) * (2 * k - 2 - S) + (24 * k + 12 + 6 * S) * (2 * k - 2 - S) +
          (2 * S * S + (8 * k + 12) * S + (-44 * k * k + 32 * k + 57)) =
          2 * S * S + (-28 * k + 12) * S + (28 * k * k + -40 * k + 57) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 2 (-28 * k + 12) (28 * k * k + -40 * k + 57)
      S 6 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : 28 * k * k + -208 * k + 201 < 0 by linarith only [hk]
      exact quad_le_endpoints 28 (-208) 201 k 5 6 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -20 * k * k + 24 * k + 41 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 5)]

private lemma cell_C1a (k d1 d2 d3 R : ℤ) (hk_lo : 7 ≤ k) (_hk_hi : k ≤ 11)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 0) (hd3 : d3 = d1 + 0)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    1 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 24 * L2 + 24 * L3 + 24 * L3 + 3 * (R * L1) + 3 * (R * L2) + 3 * (R * L3) + 3 * R * (R - 1) + 6 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 1 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 2 := by omega
  have hR_hi : R ≤ 2 * k - 2 - X := by omega
  suffices h9 : 27 * R * R + (108 * k + 27 * X + 54) * R +
      (3 * X * X + (-18 * k + 243) * X + (-360 * k * k + 1278 * k + 864)) < 0 by
    have hid : 9 * (1 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 0)) + (2 * k + 1 + (d1 + 0)) + 6 + (2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 0)) + (2 * k + 1 + (d1 + 0)) + 6) + 24 * (2 * k + 1 + (d1 + 0)) + 24 * (2 * k + 1 + (d1 + 0)) + 24 * (2 * k + 1 + (d1 + 0)) + 3 * (R * (2 * k + 1 + d1)) + 3 * (R * (2 * k + 1 + (d1 + 0))) + 3 * (R * (2 * k + 1 + (d1 + 0))) + 3 * R * (R - 1) + 6 * k * (2 * k - 2 - d1 - (d1 + 0) - (d1 + 0) - R) - 1 * (8 * k + 1) * (8 * k)) =
        27 * R * R + (108 * k + 27 * X + 54) * R +
        (3 * X * X + (-18 * k + 243) * X + (-360 * k * k + 1278 * k + 864)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 27 (108 * k + 27 * X + 54)
    (3 * X * X + (-18 * k + 243) * X + (-360 * k * k + 1278 * k + 864))
    R 0 (2 * k - 2 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 3 (-18 * k + 243) (-360 * k * k + 1278 * k + 864)
      X 6 (2 * k - 2) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -360 * k * k + 1170 * k + 2430 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
    · suffices hk : -384 * k * k + 1776 * k + 390 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
  · suffices hrm : 3 * X * X + (-180 * k + 243) * X + (-36 * k * k + 954 * k + 864) < 0 by
      have hid2 : 27 * (2 * k - 2 - X) * (2 * k - 2 - X) + (108 * k + 27 * X + 54) * (2 * k - 2 - X) +
          (3 * X * X + (-18 * k + 243) * X + (-360 * k * k + 1278 * k + 864)) =
          3 * X * X + (-180 * k + 243) * X + (-36 * k * k + 954 * k + 864) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 3 (-180 * k + 243) (-36 * k * k + 954 * k + 864)
      X 6 (2 * k - 2) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -36 * k * k + -126 * k + 2430 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
    · suffices hk : -384 * k * k + 1776 * k + 390 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]

private lemma cell_C1b (k d1 d2 d3 R : ℤ) (hk_lo : 12 ≤ k) (_hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 0) (hd3 : d3 = d1 + 0)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    4 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 96 * L2 + 96 * L3 + 96 * L3 + 3 * (R * (3 * L1 + 25) + L1) + 3 * (R * (3 * L2 + 25) + L2) + 3 * (R * (3 * L3 + 25) + L3) + 12 * R * (R - 1) + 24 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 4 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 2 := by omega
  have hR_hi : R ≤ 2 * k - 2 - X := by omega
  suffices h9 : 108 * R * R + (270 * k + 81 * X + 2160) * R +
      (12 * X * X + (-72 * k + 999) * X + (-1440 * k * k + 5274 * k + 3537)) < 0 by
    have hid : 9 * (4 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 0)) + (2 * k + 1 + (d1 + 0)) + 6 + (2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 0)) + (2 * k + 1 + (d1 + 0)) + 6) + 96 * (2 * k + 1 + (d1 + 0)) + 96 * (2 * k + 1 + (d1 + 0)) + 96 * (2 * k + 1 + (d1 + 0)) + 3 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 3 * (R * (3 * (2 * k + 1 + (d1 + 0)) + 25) + (2 * k + 1 + (d1 + 0))) + 3 * (R * (3 * (2 * k + 1 + (d1 + 0)) + 25) + (2 * k + 1 + (d1 + 0))) + 12 * R * (R - 1) + 24 * k * (2 * k - 2 - d1 - (d1 + 0) - (d1 + 0) - R) - 4 * (8 * k + 1) * (8 * k)) =
        108 * R * R + (270 * k + 81 * X + 2160) * R +
        (12 * X * X + (-72 * k + 999) * X + (-1440 * k * k + 5274 * k + 3537)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 108 (270 * k + 81 * X + 2160)
    (12 * X * X + (-72 * k + 999) * X + (-1440 * k * k + 5274 * k + 3537))
    R 0 (2 * k - 2 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 12 (-72 * k + 999) (-1440 * k * k + 5274 * k + 3537)
      X 6 (2 * k - 2) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -1440 * k * k + 4842 * k + 9963 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]
    · suffices hk : -1536 * k * k + 7320 * k + 1587 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]
  · suffices hrm : 39 * X * X + (-612 * k + -891) * X + (-468 * k * k + 8190 * k + -351) < 0 by
      have hid2 : 108 * (2 * k - 2 - X) * (2 * k - 2 - X) + (270 * k + 81 * X + 2160) * (2 * k - 2 - X) +
          (12 * X * X + (-72 * k + 999) * X + (-1440 * k * k + 5274 * k + 3537)) =
          39 * X * X + (-612 * k + -891) * X + (-468 * k * k + 8190 * k + -351) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 39 (-612 * k + -891) (-468 * k * k + 8190 * k + -351)
      X 6 (2 * k - 2) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -468 * k * k + 4518 * k + -4293 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]
    · suffices hk : -1536 * k * k + 7320 * k + 1587 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]

private lemma cell_C2a (k d1 d2 d3 R : ℤ) (hk_lo : 7 ≤ k) (hk_hi : k ≤ 11)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 0) (hd3 : d3 = d1 + 2)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    10 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 240 * L2 + 15 * (L1 * L3) + 15 * (L2 * L3) + 30 * (R * L1) + 30 * (R * L2) + 24 * (R * L3) + 30 * R * (R - 1) + 60 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 10 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 4 := by omega
  have hR_hi : R ≤ 2 * k - 4 - X := by omega
  suffices h9 : 270 * R * R + (972 * k + 252 * X + 918) * R +
      (60 * X * X + (180 * k + 1470) * X + (-2520 * k * k + 5940 * k + 6030)) < 0 by
    have hid : 9 * (10 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 0)) + (2 * k + 1 + (d1 + 0)) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6) + 240 * (2 * k + 1 + (d1 + 0)) + 15 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 2))) + 15 * ((2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 2))) + 30 * (R * (2 * k + 1 + d1)) + 30 * (R * (2 * k + 1 + (d1 + 0))) + 24 * (R * (2 * k + 1 + (d1 + 2))) + 30 * R * (R - 1) + 60 * k * (2 * k - 2 - d1 - (d1 + 0) - (d1 + 2) - R) - 10 * (8 * k + 1) * (8 * k)) =
        270 * R * R + (972 * k + 252 * X + 918) * R +
        (60 * X * X + (180 * k + 1470) * X + (-2520 * k * k + 5940 * k + 6030)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 270 (972 * k + 252 * X + 918)
    (60 * X * X + (180 * k + 1470) * X + (-2520 * k * k + 5940 * k + 6030))
    R 0 (2 * k - 4 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 60 (180 * k + 1470) (-2520 * k * k + 5940 * k + 6030)
      X 6 (2 * k - 4) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -2520 * k * k + 7020 * k + 17010 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
    · suffices hk : -1920 * k * k + 7200 * k + 1110 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
  · suffices hrm : 78 * X * X + (-1368 * k + 1704) * X + (504 * k * k + -432 * k + 6678) < 0 by
      have hid2 : 270 * (2 * k - 4 - X) * (2 * k - 4 - X) + (972 * k + 252 * X + 918) * (2 * k - 4 - X) +
          (60 * X * X + (180 * k + 1470) * X + (-2520 * k * k + 5940 * k + 6030)) =
          78 * X * X + (-1368 * k + 1704) * X + (504 * k * k + -432 * k + 6678) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 78 (-1368 * k + 1704) (504 * k * k + -432 * k + 6678)
      X 6 (2 * k - 4) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : 504 * k * k + -8640 * k + 19710 < 0 by linarith only [hk]
      exact quad_le_endpoints 504 (-8640) 19710 k 7 11 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -1920 * k * k + 7200 * k + 1110 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]

private lemma cell_C2b (k d1 d2 d3 R : ℤ) (hk_lo : 12 ≤ k) (_hk_hi : k ≤ 22)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 0) (hd3 : d3 = d1 + 2)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    20 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 480 * L2 + 30 * (L1 * L3) + 30 * (L2 * L3) + 15 * (R * (3 * L1 + 25) + L1) + 15 * (R * (3 * L2 + 25) + L2) + 48 * (R * L3) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 20 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 4 := by omega
  have hR_hi : R ≤ 2 * k - 4 - X := by omega
  suffices h9 : 540 * R * R + (1404 * k + 414 * X + 8316) * R +
      (120 * X * X + (360 * k + 3030) * X + (-5040 * k * k + 12420 * k + 12330)) < 0 by
    have hid : 9 * (20 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 0)) + (2 * k + 1 + (d1 + 0)) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6) + 480 * (2 * k + 1 + (d1 + 0)) + 30 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 2))) + 30 * ((2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 2))) + 15 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 15 * (R * (3 * (2 * k + 1 + (d1 + 0)) + 25) + (2 * k + 1 + (d1 + 0))) + 48 * (R * (2 * k + 1 + (d1 + 2))) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - (d1 + 0) - (d1 + 2) - R) - 20 * (8 * k + 1) * (8 * k)) =
        540 * R * R + (1404 * k + 414 * X + 8316) * R +
        (120 * X * X + (360 * k + 3030) * X + (-5040 * k * k + 12420 * k + 12330)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 540 (1404 * k + 414 * X + 8316)
    (120 * X * X + (360 * k + 3030) * X + (-5040 * k * k + 12420 * k + 12330))
    R 0 (2 * k - 4 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 120 (360 * k + 3030) (-5040 * k * k + 12420 * k + 12330)
      X 6 (2 * k - 4) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -5040 * k * k + 14580 * k + 34830 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]
    · suffices hk : -3840 * k * k + 15120 * k + 2130 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]
  · suffices hrm : 246 * X * X + (-2376 * k + -2622) * X + (-72 * k * k + 14796 * k + -12294) < 0 by
      have hid2 : 540 * (2 * k - 4 - X) * (2 * k - 4 - X) + (1404 * k + 414 * X + 8316) * (2 * k - 4 - X) +
          (120 * X * X + (360 * k + 3030) * X + (-5040 * k * k + 12420 * k + 12330)) =
          246 * X * X + (-2376 * k + -2622) * X + (-72 * k * k + 14796 * k + -12294) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 246 (-2376 * k + -2622) (-72 * k * k + 14796 * k + -12294)
      X 6 (2 * k - 4) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -72 * k * k + 540 * k + -19170 < 0 by linarith only [hk]
      nlinarith only [sq_nonneg ((-144) * k + 540)]
    · suffices hk : -3840 * k * k + 15120 * k + 2130 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]

private lemma cell_C2c (k d1 d2 d3 R : ℤ) (hk_lo : 23 ≤ k) (_hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 0) (hd3 : d3 = d1 + 2)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    20 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 480 * L2 + 1440 * L3 + 1440 * L3 + 15 * (R * (3 * L1 + 25) + L1) + 15 * (R * (3 * L2 + 25) + L2) + 48 * (R * L3) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 20 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 4 := by omega
  have hR_hi : R ≤ 2 * k - 4 - X := by omega
  suffices h9 : 540 * R * R + (1404 * k + 414 * X + 8316) * R +
      (60 * X * X + (-360 * k + 10950) * X + (-7200 * k * k + 59940 * k + 88470)) < 0 by
    have hid : 9 * (20 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 0)) * (2 * k + 1 + (d1 + 0)) + (2 * k + 1 + (d1 + 0)) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6) + 480 * (2 * k + 1 + (d1 + 0)) + 1440 * (2 * k + 1 + (d1 + 2)) + 1440 * (2 * k + 1 + (d1 + 2)) + 15 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 15 * (R * (3 * (2 * k + 1 + (d1 + 0)) + 25) + (2 * k + 1 + (d1 + 0))) + 48 * (R * (2 * k + 1 + (d1 + 2))) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - (d1 + 0) - (d1 + 2) - R) - 20 * (8 * k + 1) * (8 * k)) =
        540 * R * R + (1404 * k + 414 * X + 8316) * R +
        (60 * X * X + (-360 * k + 10950) * X + (-7200 * k * k + 59940 * k + 88470)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 540 (1404 * k + 414 * X + 8316)
    (60 * X * X + (-360 * k + 10950) * X + (-7200 * k * k + 59940 * k + 88470))
    R 0 (2 * k - 4 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 60 (-360 * k + 10950) (-7200 * k * k + 59940 * k + 88470)
      X 6 (2 * k - 4) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -7200 * k * k + 57780 * k + 156330 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -7680 * k * k + 82320 * k + 45630 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
  · suffices hrm : 186 * X * X + (-3096 * k + 5298) * X + (-2232 * k * k + 62316 * k + 63846) < 0 by
      have hid2 : 540 * (2 * k - 4 - X) * (2 * k - 4 - X) + (1404 * k + 414 * X + 8316) * (2 * k - 4 - X) +
          (60 * X * X + (-360 * k + 10950) * X + (-7200 * k * k + 59940 * k + 88470)) =
          186 * X * X + (-3096 * k + 5298) * X + (-2232 * k * k + 62316 * k + 63846) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 186 (-3096 * k + 5298) (-2232 * k * k + 62316 * k + 63846)
      X 6 (2 * k - 4) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -2232 * k * k + 43740 * k + 102330 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -7680 * k * k + 82320 * k + 45630 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]

private lemma cell_C3a (k d1 d2 d3 R : ℤ) (hk_lo : 7 ≤ k) (hk_hi : k ≤ 22)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 2) (hd3 : d3 = d1 + 2)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    10 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 15 * (L1 * L2) + 15 * (L1 * L3) + 240 * L3 + 30 * (R * L1) + 24 * (R * L2) + 24 * (R * L3) + 30 * R * (R - 1) + 60 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 10 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 6 := by omega
  have hR_hi : R ≤ 2 * k - 6 - X := by omega
  suffices h9 : 270 * R * R + (864 * k + 234 * X + 1296) * R +
      (60 * X * X + (180 * k + 1590) * X + (-2520 * k * k + 5580 * k + 11250)) < 0 by
    have hid : 9 * (10 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6) + 15 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 2))) + 15 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 2))) + 240 * (2 * k + 1 + (d1 + 2)) + 30 * (R * (2 * k + 1 + d1)) + 24 * (R * (2 * k + 1 + (d1 + 2))) + 24 * (R * (2 * k + 1 + (d1 + 2))) + 30 * R * (R - 1) + 60 * k * (2 * k - 2 - d1 - (d1 + 2) - (d1 + 2) - R) - 10 * (8 * k + 1) * (8 * k)) =
        270 * R * R + (864 * k + 234 * X + 1296) * R +
        (60 * X * X + (180 * k + 1590) * X + (-2520 * k * k + 5580 * k + 11250)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 270 (864 * k + 234 * X + 1296)
    (60 * X * X + (180 * k + 1590) * X + (-2520 * k * k + 5580 * k + 11250))
    R 0 (2 * k - 6 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 60 (180 * k + 1590) (-2520 * k * k + 5580 * k + 11250)
      X 6 (2 * k - 6) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -2520 * k * k + 6660 * k + 22950 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
    · suffices hk : -1920 * k * k + 6240 * k + 3870 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
  · suffices hrm : 96 * X * X + (-1296 * k + 2130) * X + (288 * k * k + -3492 * k + 13194) < 0 by
      have hid2 : 270 * (2 * k - 6 - X) * (2 * k - 6 - X) + (864 * k + 234 * X + 1296) * (2 * k - 6 - X) +
          (60 * X * X + (180 * k + 1590) * X + (-2520 * k * k + 5580 * k + 11250)) =
          96 * X * X + (-1296 * k + 2130) * X + (288 * k * k + -3492 * k + 13194) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 96 (-1296 * k + 2130) (288 * k * k + -3492 * k + 13194)
      X 6 (2 * k - 6) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : 288 * k * k + -11268 * k + 29430 < 0 by linarith only [hk]
      exact quad_le_endpoints 288 (-11268) 29430 k 7 22 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -1920 * k * k + 6240 * k + 3870 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]

private lemma cell_C3b (k d1 d2 d3 R : ℤ) (hk_lo : 23 ≤ k) (_hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 2) (hd3 : d3 = d1 + 2)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    20 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 1440 * L2 + 1440 * L3 + 480 * L3 + 15 * (R * (3 * L1 + 25) + L1) + 48 * (R * L2) + 48 * (R * L3) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 20 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 6 := by omega
  have hR_hi : R ≤ 2 * k - 6 - X := by omega
  suffices h9 : 540 * R * R + (1458 * k + 423 * X + 5832) * R +
      (60 * X * X + (-360 * k + 11145) * X + (-7200 * k * k + 58950 * k + 98775)) < 0 by
    have hid : 9 * (20 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6) + 1440 * (2 * k + 1 + (d1 + 2)) + 1440 * (2 * k + 1 + (d1 + 2)) + 480 * (2 * k + 1 + (d1 + 2)) + 15 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 48 * (R * (2 * k + 1 + (d1 + 2))) + 48 * (R * (2 * k + 1 + (d1 + 2))) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - (d1 + 2) - (d1 + 2) - R) - 20 * (8 * k + 1) * (8 * k)) =
        540 * R * R + (1458 * k + 423 * X + 5832) * R +
        (60 * X * X + (-360 * k + 11145) * X + (-7200 * k * k + 58950 * k + 98775)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 540 (1458 * k + 423 * X + 5832)
    (60 * X * X + (-360 * k + 11145) * X + (-7200 * k * k + 58950 * k + 98775))
    R 0 (2 * k - 6 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 60 (-360 * k + 11145) (-7200 * k * k + 58950 * k + 98775)
      X 6 (2 * k - 6) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -7200 * k * k + 56790 * k + 167805 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -7680 * k * k + 81960 * k + 34065 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
  · suffices hrm : 177 * X * X + (-3132 * k + 9255) * X + (-2124 * k * k + 48906 * k + 83223) < 0 by
      have hid2 : 540 * (2 * k - 6 - X) * (2 * k - 6 - X) + (1458 * k + 423 * X + 5832) * (2 * k - 6 - X) +
          (60 * X * X + (-360 * k + 11145) * X + (-7200 * k * k + 58950 * k + 98775)) =
          177 * X * X + (-3132 * k + 9255) * X + (-2124 * k * k + 48906 * k + 83223) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 177 (-3132 * k + 9255) (-2124 * k * k + 48906 * k + 83223)
      X 6 (2 * k - 6) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -2124 * k * k + 30114 * k + 145125 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -7680 * k * k + 81960 * k + 34065 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]

private lemma cell_C4a (k d1 d2 d3 R : ℤ) (hk_lo : 7 ≤ k) (hk_hi : k ≤ 11)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 2) (hd3 : d3 = d1 + 4)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    10 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 15 * (L1 * L2) + 15 * (L1 * L3) + 15 * (L2 * L3) + 30 * (R * L1) + 24 * (R * L2) + 20 * (R * L3) + 30 * R * (R - 1) + 60 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 10 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 8 := by omega
  have hR_hi : R ≤ 2 * k - 8 - X := by omega
  suffices h9 : 270 * R * R + (792 * k + 222 * X + 1548) * R +
      (75 * X * X + (360 * k + 1440) * X + (-1980 * k * k + 3600 * k + 8685)) < 0 by
    have hid : 9 * (10 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6 + (2 * k + 1 + (d1 + 4)) * (2 * k + 1 + (d1 + 4)) + (2 * k + 1 + (d1 + 4)) + 6) + 15 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 2))) + 15 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 4))) + 15 * ((2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 4))) + 30 * (R * (2 * k + 1 + d1)) + 24 * (R * (2 * k + 1 + (d1 + 2))) + 20 * (R * (2 * k + 1 + (d1 + 4))) + 30 * R * (R - 1) + 60 * k * (2 * k - 2 - d1 - (d1 + 2) - (d1 + 4) - R) - 10 * (8 * k + 1) * (8 * k)) =
        270 * R * R + (792 * k + 222 * X + 1548) * R +
        (75 * X * X + (360 * k + 1440) * X + (-1980 * k * k + 3600 * k + 8685)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 270 (792 * k + 222 * X + 1548)
    (75 * X * X + (360 * k + 1440) * X + (-1980 * k * k + 3600 * k + 8685))
    R 0 (2 * k - 8 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 75 (360 * k + 1440) (-1980 * k * k + 3600 * k + 8685)
      X 6 (2 * k - 8) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -1980 * k * k + 5760 * k + 20025 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
    · suffices hk : -960 * k * k + 1200 * k + 1965 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
  · suffices hrm : 123 * X * X + (-1068 * k + 2436) * X + (684 * k * k + -8280 * k + 13581) < 0 by
      have hid2 : 270 * (2 * k - 8 - X) * (2 * k - 8 - X) + (792 * k + 222 * X + 1548) * (2 * k - 8 - X) +
          (75 * X * X + (360 * k + 1440) * X + (-1980 * k * k + 3600 * k + 8685)) =
          123 * X * X + (-1068 * k + 2436) * X + (684 * k * k + -8280 * k + 13581) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 123 (-1068 * k + 2436) (684 * k * k + -8280 * k + 13581)
      X 6 (2 * k - 8) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : 684 * k * k + -14688 * k + 32625 < 0 by linarith only [hk]
      exact quad_le_endpoints 684 (-14688) 32625 k 7 11 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -960 * k * k + 1200 * k + 1965 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]

private lemma cell_C4b (k d1 d2 d3 R : ℤ) (hk_lo : 12 ≤ k) (hk_hi : k ≤ 22)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 2) (hd3 : d3 = d1 + 4)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    20 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 30 * (L1 * L2) + 30 * (L1 * L3) + 30 * (L2 * L3) + 15 * (R * (3 * L1 + 25) + L1) + 48 * (R * L2) + 40 * (R * L3) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 20 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 8 := by omega
  have hR_hi : R ≤ 2 * k - 8 - X := by omega
  suffices h9 : 540 * R * R + (1314 * k + 399 * X + 6336) * R +
      (150 * X * X + (720 * k + 2925) * X + (-3960 * k * k + 7470 * k + 17505)) < 0 by
    have hid : 9 * (20 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6 + (2 * k + 1 + (d1 + 4)) * (2 * k + 1 + (d1 + 4)) + (2 * k + 1 + (d1 + 4)) + 6) + 30 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 2))) + 30 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 4))) + 30 * ((2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 4))) + 15 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 48 * (R * (2 * k + 1 + (d1 + 2))) + 40 * (R * (2 * k + 1 + (d1 + 4))) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - (d1 + 2) - (d1 + 4) - R) - 20 * (8 * k + 1) * (8 * k)) =
        540 * R * R + (1314 * k + 399 * X + 6336) * R +
        (150 * X * X + (720 * k + 2925) * X + (-3960 * k * k + 7470 * k + 17505)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 540 (1314 * k + 399 * X + 6336)
    (150 * X * X + (720 * k + 2925) * X + (-3960 * k * k + 7470 * k + 17505))
    R 0 (2 * k - 8 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 150 (720 * k + 2925) (-3960 * k * k + 7470 * k + 17505)
      X 6 (2 * k - 8) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -3960 * k * k + 11790 * k + 40455 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]
    · suffices hk : -1920 * k * k + 2760 * k + 3705 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]
  · suffices hrm : 291 * X * X + (-1956 * k + 2037) * X + (828 * k * k + -7650 * k + 1377) < 0 by
      have hid2 : 540 * (2 * k - 8 - X) * (2 * k - 8 - X) + (1314 * k + 399 * X + 6336) * (2 * k - 8 - X) +
          (150 * X * X + (720 * k + 2925) * X + (-3960 * k * k + 7470 * k + 17505)) =
          291 * X * X + (-1956 * k + 2037) * X + (828 * k * k + -7650 * k + 1377) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 291 (-1956 * k + 2037) (828 * k * k + -7650 * k + 1377)
      X 6 (2 * k - 8) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : 828 * k * k + -19386 * k + 24075 < 0 by linarith only [hk]
      exact quad_le_endpoints 828 (-19386) 24075 k 12 22 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -1920 * k * k + 2760 * k + 3705 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 12)]

private lemma cell_C4c (k d1 d2 d3 R : ℤ) (hk_lo : 23 ≤ k) (_hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (hd2 : d2 = d1 + 2) (hd3 : d3 = d1 + 4)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    20 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 1440 * L2 + 30 * (L1 * L3) + 1440 * L3 + 15 * (R * (3 * L1 + 25) + L1) + 48 * (R * L2) + 40 * (R * L3) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 20 * (8 * k + 1) * (8 * k) := by
  dsimp only; subst hd2; subst hd3
  set X : ℤ := 3 * d1 with hX_def
  have hX_lo : 6 ≤ X := by omega
  have hX_hi : X ≤ 2 * k - 8 := by omega
  have hR_hi : R ≤ 2 * k - 8 - X := by omega
  suffices h9 : 540 * R * R + (1314 * k + 399 * X + 6336) * R +
      (90 * X * X + (0 * k + 10485) * X + (-6120 * k * k + 52830 * k + 116325)) < 0 by
    have hid : 9 * (20 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + (d1 + 2)) * (2 * k + 1 + (d1 + 2)) + (2 * k + 1 + (d1 + 2)) + 6 + (2 * k + 1 + (d1 + 4)) * (2 * k + 1 + (d1 + 4)) + (2 * k + 1 + (d1 + 4)) + 6) + 1440 * (2 * k + 1 + (d1 + 2)) + 30 * ((2 * k + 1 + d1) * (2 * k + 1 + (d1 + 4))) + 1440 * (2 * k + 1 + (d1 + 4)) + 15 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 48 * (R * (2 * k + 1 + (d1 + 2))) + 40 * (R * (2 * k + 1 + (d1 + 4))) + 60 * R * (R - 1) + 120 * k * (2 * k - 2 - d1 - (d1 + 2) - (d1 + 4) - R) - 20 * (8 * k + 1) * (8 * k)) =
        540 * R * R + (1314 * k + 399 * X + 6336) * R +
        (90 * X * X + (0 * k + 10485) * X + (-6120 * k * k + 52830 * k + 116325)) := by
      rw [hX_def]; ring
    linarith only [hid, h9]
  refine quad_le_endpoints 540 (1314 * k + 399 * X + 6336)
    (90 * X * X + (0 * k + 10485) * X + (-6120 * k * k + 52830 * k + 116325))
    R 0 (2 * k - 8 - X) (by omega) hR hR_hi ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 90 (0 * k + 10485) (-6120 * k * k + 52830 * k + 116325)
      X 6 (2 * k - 8) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -6120 * k * k + 52830 * k + 182475 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -5760 * k * k + 70920 * k + 38205 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
  · suffices hrm : 231 * X * X + (-2676 * k + 9597) * X + (-1332 * k * k + 37710 * k + 100197) < 0 by
      have hid2 : 540 * (2 * k - 8 - X) * (2 * k - 8 - X) + (1314 * k + 399 * X + 6336) * (2 * k - 8 - X) +
          (90 * X * X + (0 * k + 10485) * X + (-6120 * k * k + 52830 * k + 116325)) =
          231 * X * X + (-2676 * k + 9597) * X + (-1332 * k * k + 37710 * k + 100197) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 231 (-2676 * k + 9597) (-1332 * k * k + 37710 * k + 100197)
      X 6 (2 * k - 8) (by omega) hX_lo hX_hi ?_ ?_
    · suffices hk : -1332 * k * k + 21654 * k + 166095 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -5760 * k * k + 70920 * k + 38205 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]

private lemma cell_C5a (k d1 d2 d3 R : ℤ) (hk_lo : 7 ≤ k) (hk_hi : k ≤ 12)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 10 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    2 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 48 * L2 + 3 * (L1 * L3) + 3 * (L2 * L3) + 6 * (R * L1) + 6 * (R * L2) + 4 * (R * L3) + 6 * R * (R - 1) + 12 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 2 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 6 * (2 * (d1 * d1 + d2 * d2 + d3 * d3) + 3 * (d1 * d3) + 3 * (d2 * d3)) ≤ 12 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 6 * (2 * d1 + 2 * d2 + 8 * d3) ≤ 48 * S := by omega
  have hkd : 6 * ((2 * d1 + 2 * d2 + 8 * d3) * k) ≤ 48 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 6 * (6 * d1 + 6 * d2 + 4 * d3) ≤ 32 * S := by omega
  have hRd : 6 * (R * (6 * d1 + 6 * d2 + 4 * d3)) ≤ 32 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 6 * (9 * d1 + 57 * d2 + 12 * d3) ≤ 207 * S := by omega
  suffices hSR : 36 * R * R + (120 * k + 60 + 32 * S) * R +
      (12 * S * S + (48 * k + 207) * S + (-336 * k * k + 696 * k + 612)) < 0 by
    have hexp : 6 * (2 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 48 * (2 * k + 1 + d2) + 3 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 3 * ((2 * k + 1 + d2) * (2 * k + 1 + d3)) + 6 * (R * (2 * k + 1 + d1)) + 6 * (R * (2 * k + 1 + d2)) + 4 * (R * (2 * k + 1 + d3)) + 6 * R * (R - 1) + 12 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 2 * (8 * k + 1) * (8 * k)) =
        36 * R * R + (120 * k + 60) * R + 6 * (R * (6 * d1 + 6 * d2 + 4 * d3)) +
        6 * (2 * (d1 * d1 + d2 * d2 + d3 * d3) + 3 * (d1 * d3) + 3 * (d2 * d3)) + 6 * ((2 * d1 + 2 * d2 + 8 * d3) * k) +
        6 * (9 * d1 + 57 * d2 + 12 * d3) + (-336 * k * k + 696 * k + 612) := by ring
    have hSR' : (120 * k + 60 + 32 * S) * R = (120 * k + 60) * R + 32 * (S * R) := by ring
    have hKS' : (48 * k + 207) * S = 48 * (k * S) + 207 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 36 (120 * k + 60 + 32 * S)
    (12 * S * S + (48 * k + 207) * S + (-336 * k * k + 696 * k + 612))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 12 (48 * k + 207) (-336 * k * k + 696 * k + 612)
      S 10 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -336 * k * k + 1176 * k + 3882 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
    · suffices hk : -192 * k * k + 918 * k + 246 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]
  · suffices hrm : 16 * S * S + (-152 * k + 227) * S + (48 * k * k + 288 * k + 636) < 0 by
      have hid2 : 36 * (2 * k - 2 - S) * (2 * k - 2 - S) + (120 * k + 60 + 32 * S) * (2 * k - 2 - S) +
          (12 * S * S + (48 * k + 207) * S + (-336 * k * k + 696 * k + 612)) =
          16 * S * S + (-152 * k + 227) * S + (48 * k * k + 288 * k + 636) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 16 (-152 * k + 227) (48 * k * k + 288 * k + 636)
      S 10 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : 48 * k * k + -1232 * k + 4506 < 0 by linarith only [hk]
      exact quad_le_endpoints 48 (-1232) 4506 k 7 12 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -192 * k * k + 918 * k + 246 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 7)]

private lemma cell_C5b (k d1 d2 d3 R : ℤ) (hk_lo : 13 ≤ k) (_hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 10 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    4 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 96 * L2 + 6 * (L1 * L3) + 6 * (L2 * L3) + 3 * (R * (3 * L1 + 25) + L1) + 3 * (R * (3 * L2 + 25) + L2) + 8 * (R * L3) + 12 * R * (R - 1) + 24 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 4 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 6 * (4 * (d1 * d1 + d2 * d2 + d3 * d3) + 6 * (d1 * d3) + 6 * (d2 * d3)) ≤ 24 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 6 * (4 * d1 + 4 * d2 + 16 * d3) ≤ 96 * S := by omega
  have hkd : 6 * ((4 * d1 + 4 * d2 + 16 * d3) * k) ≤ 96 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 6 * (9 * d1 + 9 * d2 + 8 * d3) ≤ 52 * S := by omega
  have hRd : 6 * (R * (9 * d1 + 9 * d2 + 8 * d3)) ≤ 52 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 6 * (21 * d1 + 117 * d2 + 24 * d3) ≤ 423 * S := by omega
  suffices hSR : 72 * R * R + (168 * k + 984 + 52 * S) * R +
      (24 * S * S + (96 * k + 423) * S + (-672 * k * k + 1464 * k + 1260)) < 0 by
    have hexp : 6 * (4 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 96 * (2 * k + 1 + d2) + 6 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 6 * ((2 * k + 1 + d2) * (2 * k + 1 + d3)) + 3 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 3 * (R * (3 * (2 * k + 1 + d2) + 25) + (2 * k + 1 + d2)) + 8 * (R * (2 * k + 1 + d3)) + 12 * R * (R - 1) + 24 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 4 * (8 * k + 1) * (8 * k)) =
        72 * R * R + (168 * k + 984) * R + 6 * (R * (9 * d1 + 9 * d2 + 8 * d3)) +
        6 * (4 * (d1 * d1 + d2 * d2 + d3 * d3) + 6 * (d1 * d3) + 6 * (d2 * d3)) + 6 * ((4 * d1 + 4 * d2 + 16 * d3) * k) +
        6 * (21 * d1 + 117 * d2 + 24 * d3) + (-672 * k * k + 1464 * k + 1260) := by ring
    have hSR' : (168 * k + 984 + 52 * S) * R = (168 * k + 984) * R + 52 * (S * R) := by ring
    have hKS' : (96 * k + 423) * S = 96 * (k * S) + 423 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 72 (168 * k + 984 + 52 * S)
    (24 * S * S + (96 * k + 423) * S + (-672 * k * k + 1464 * k + 1260))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 24 (96 * k + 423) (-672 * k * k + 1464 * k + 1260)
      S 10 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -672 * k * k + 2424 * k + 7890 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]
    · suffices hk : -384 * k * k + 1926 * k + 510 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]
  · suffices hrm : 44 * S * S + (-256 * k + -377) * S + (-48 * k * k + 2520 * k + -420) < 0 by
      have hid2 : 72 * (2 * k - 2 - S) * (2 * k - 2 - S) + (168 * k + 984 + 52 * S) * (2 * k - 2 - S) +
          (24 * S * S + (96 * k + 423) * S + (-672 * k * k + 1464 * k + 1260)) =
          44 * S * S + (-256 * k + -377) * S + (-48 * k * k + 2520 * k + -420) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 44 (-256 * k + -377) (-48 * k * k + 2520 * k + -420)
      S 10 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -48 * k * k + -40 * k + 210 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]
    · suffices hk : -384 * k * k + 1926 * k + 510 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]

private lemma cell_C6a (k d1 d2 d3 R : ℤ) (hk_lo : 8 ≤ k) (hk_hi : k ≤ 12)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 14 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    2 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 3 * (L1 * L2) + 3 * (L1 * L3) + 48 * L3 + 6 * (R * L1) + 4 * (R * L2) + 4 * (R * L3) + 6 * R * (R - 1) + 12 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 2 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 3 * (2 * (d1 * d1 + d2 * d2 + d3 * d3) + 3 * (d1 * d2) + 3 * (d1 * d3)) ≤ 6 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 3 * (8 * d1 + 2 * d2 + 2 * d3) ≤ 12 * S := by omega
  have hkd : 3 * ((8 * d1 + 2 * d2 + 2 * d3) * k) ≤ 12 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 3 * (6 * d1 + 4 * d2 + 4 * d3) ≤ 14 * S := by omega
  have hRd : 3 * (R * (6 * d1 + 4 * d2 + 4 * d3)) ≤ 14 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 3 * (12 * d1 + 9 * d2 + 57 * d3) ≤ 171 * S := by omega
  suffices hSR : 18 * R * R + (48 * k + 24 + 14 * S) * R +
      (6 * S * S + (12 * k + 171) * S + (-168 * k * k + 348 * k + 306)) < 0 by
    have hexp : 3 * (2 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 3 * ((2 * k + 1 + d1) * (2 * k + 1 + d2)) + 3 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 48 * (2 * k + 1 + d3) + 6 * (R * (2 * k + 1 + d1)) + 4 * (R * (2 * k + 1 + d2)) + 4 * (R * (2 * k + 1 + d3)) + 6 * R * (R - 1) + 12 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 2 * (8 * k + 1) * (8 * k)) =
        18 * R * R + (48 * k + 24) * R + 3 * (R * (6 * d1 + 4 * d2 + 4 * d3)) +
        3 * (2 * (d1 * d1 + d2 * d2 + d3 * d3) + 3 * (d1 * d2) + 3 * (d1 * d3)) + 3 * ((8 * d1 + 2 * d2 + 2 * d3) * k) +
        3 * (12 * d1 + 9 * d2 + 57 * d3) + (-168 * k * k + 348 * k + 306) := by ring
    have hSR' : (48 * k + 24 + 14 * S) * R = (48 * k + 24) * R + 14 * (S * R) := by ring
    have hKS' : (12 * k + 171) * S = 12 * (k * S) + 171 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 18 (48 * k + 24 + 14 * S)
    (6 * S * S + (12 * k + 171) * S + (-168 * k * k + 348 * k + 306))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 6 (12 * k + 171) (-168 * k * k + 348 * k + 306)
      S 14 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -168 * k * k + 516 * k + 3876 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 8)]
    · suffices hk : -120 * k * k + 618 * k + -12 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 8)]
  · suffices hrm : 10 * S * S + (-80 * k + 191) * S + (0 * k * k + 156 * k + 330) < 0 by
      have hid2 : 18 * (2 * k - 2 - S) * (2 * k - 2 - S) + (48 * k + 24 + 14 * S) * (2 * k - 2 - S) +
          (6 * S * S + (12 * k + 171) * S + (-168 * k * k + 348 * k + 306)) =
          10 * S * S + (-80 * k + 191) * S + (0 * k * k + 156 * k + 330) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 10 (-80 * k + 191) (0 * k * k + 156 * k + 330)
      S 14 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : 0 * k * k + -964 * k + 4964 < 0 by linarith only [hk]
      exact quad_le_endpoints 0 (-964) 4964 k 8 12 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -120 * k * k + 618 * k + -12 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 8)]

private lemma cell_C6b (k d1 d2 d3 R : ℤ) (hk_lo : 13 ≤ k) (_hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 14 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    4 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 6 * (L1 * L2) + 6 * (L1 * L3) + 96 * L3 + 3 * (R * (3 * L1 + 25) + L1) + 8 * (R * L2) + 8 * (R * L3) + 12 * R * (R - 1) + 24 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 4 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 3 * (4 * (d1 * d1 + d2 * d2 + d3 * d3) + 6 * (d1 * d2) + 6 * (d1 * d3)) ≤ 12 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 3 * (16 * d1 + 4 * d2 + 4 * d3) ≤ 24 * S := by omega
  have hkd : 3 * ((16 * d1 + 4 * d2 + 4 * d3) * k) ≤ 24 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 3 * (9 * d1 + 8 * d2 + 8 * d3) ≤ 25 * S := by omega
  have hRd : 3 * (R * (9 * d1 + 8 * d2 + 8 * d3)) ≤ 25 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 3 * (27 * d1 + 18 * d2 + 114 * d3) ≤ 342 * S := by omega
  suffices hSR : 36 * R * R + (78 * k + 264 + 25 * S) * R +
      (12 * S * S + (24 * k + 342) * S + (-336 * k * k + 714 * k + 621)) < 0 by
    have hexp : 3 * (4 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 6 * ((2 * k + 1 + d1) * (2 * k + 1 + d2)) + 6 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 96 * (2 * k + 1 + d3) + 3 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 8 * (R * (2 * k + 1 + d2)) + 8 * (R * (2 * k + 1 + d3)) + 12 * R * (R - 1) + 24 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 4 * (8 * k + 1) * (8 * k)) =
        36 * R * R + (78 * k + 264) * R + 3 * (R * (9 * d1 + 8 * d2 + 8 * d3)) +
        3 * (4 * (d1 * d1 + d2 * d2 + d3 * d3) + 6 * (d1 * d2) + 6 * (d1 * d3)) + 3 * ((16 * d1 + 4 * d2 + 4 * d3) * k) +
        3 * (27 * d1 + 18 * d2 + 114 * d3) + (-336 * k * k + 714 * k + 621) := by ring
    have hSR' : (78 * k + 264 + 25 * S) * R = (78 * k + 264) * R + 25 * (S * R) := by ring
    have hKS' : (24 * k + 342) * S = 24 * (k * S) + 342 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 36 (78 * k + 264 + 25 * S)
    (12 * S * S + (24 * k + 342) * S + (-336 * k * k + 714 * k + 621))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 12 (24 * k + 342) (-336 * k * k + 714 * k + 621)
      S 14 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -336 * k * k + 1050 * k + 7761 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]
    · suffices hk : -240 * k * k + 1254 * k + -15 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]
  · suffices hrm : 23 * S * S + (-148 * k + 172) * S + (-36 * k * k + 798 * k + 237) < 0 by
      have hid2 : 36 * (2 * k - 2 - S) * (2 * k - 2 - S) + (78 * k + 264 + 25 * S) * (2 * k - 2 - S) +
          (12 * S * S + (24 * k + 342) * S + (-336 * k * k + 714 * k + 621)) =
          23 * S * S + (-148 * k + 172) * S + (-36 * k * k + 798 * k + 237) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 23 (-148 * k + 172) (-36 * k * k + 798 * k + 237)
      S 14 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -36 * k * k + -1274 * k + 7153 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]
    · suffices hk : -240 * k * k + 1254 * k + -15 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]

private lemma cell_C7a (k d1 d2 d3 R : ℤ) (hk_lo : 8 ≤ k) (hk_hi : k ≤ 22)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 14 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    70 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 105 * (L1 * L2) + 105 * (L1 * L3) + 105 * (L2 * L3) + 210 * (R * L1) + 168 * (R * L2) + 120 * (R * L3) + 210 * R * (R - 1) + 420 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 70 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 1 * (70 * (d1 * d1 + d2 * d2 + d3 * d3) + 105 * (d1 * d2) + 105 * (d1 * d3) + 105 * (d2 * d3)) ≤ 70 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 1 * (280 * d1 + 280 * d2 + 280 * d3) ≤ 280 * S := by omega
  have hkd : 1 * ((280 * d1 + 280 * d2 + 280 * d3) * k) ≤ 280 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 1 * (210 * d1 + 168 * d2 + 120 * d3) ≤ 166 * S := by omega
  have hRd : 1 * (R * (210 * d1 + 168 * d2 + 120 * d3)) ≤ 166 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 1 * (420 * d1 + 420 * d2 + 420 * d3) ≤ 420 * S := by omega
  suffices hSR : 210 * R * R + (576 * k + 288 + 166 * S) * R +
      (70 * S * S + (280 * k + 420) * S + (-1540 * k * k + 1120 * k + 1995)) < 0 by
    have hexp : 1 * (70 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 105 * ((2 * k + 1 + d1) * (2 * k + 1 + d2)) + 105 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 105 * ((2 * k + 1 + d2) * (2 * k + 1 + d3)) + 210 * (R * (2 * k + 1 + d1)) + 168 * (R * (2 * k + 1 + d2)) + 120 * (R * (2 * k + 1 + d3)) + 210 * R * (R - 1) + 420 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 70 * (8 * k + 1) * (8 * k)) =
        210 * R * R + (576 * k + 288) * R + 1 * (R * (210 * d1 + 168 * d2 + 120 * d3)) +
        1 * (70 * (d1 * d1 + d2 * d2 + d3 * d3) + 105 * (d1 * d2) + 105 * (d1 * d3) + 105 * (d2 * d3)) + 1 * ((280 * d1 + 280 * d2 + 280 * d3) * k) +
        1 * (420 * d1 + 420 * d2 + 420 * d3) + (-1540 * k * k + 1120 * k + 1995) := by ring
    have hSR' : (576 * k + 288 + 166 * S) * R = (576 * k + 288) * R + 166 * (S * R) := by ring
    have hKS' : (280 * k + 420) * S = 280 * (k * S) + 420 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 210 (576 * k + 288 + 166 * S)
    (70 * S * S + (280 * k + 420) * S + (-1540 * k * k + 1120 * k + 1995))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 70 (280 * k + 420) (-1540 * k * k + 1120 * k + 1995)
      S 14 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -1540 * k * k + 5040 * k + 21595 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 8)]
    · suffices hk : -700 * k * k + 840 * k + 1435 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 8)]
  · suffices hrm : 114 * S * S + (-804 * k + 640) * S + (452 * k * k + -1136 * k + 2259) < 0 by
      have hid2 : 210 * (2 * k - 2 - S) * (2 * k - 2 - S) + (576 * k + 288 + 166 * S) * (2 * k - 2 - S) +
          (70 * S * S + (280 * k + 420) * S + (-1540 * k * k + 1120 * k + 1995)) =
          114 * S * S + (-804 * k + 640) * S + (452 * k * k + -1136 * k + 2259) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 114 (-804 * k + 640) (452 * k * k + -1136 * k + 2259)
      S 14 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : 452 * k * k + -12392 * k + 33563 < 0 by linarith only [hk]
      exact quad_le_endpoints 452 (-12392) 33563 k 8 22 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -700 * k * k + 840 * k + 1435 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 8)]

private lemma cell_C7b (k d1 d2 d3 R : ℤ) (hk_lo : 23 ≤ k) (_hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 14 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    140 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 10080 * L2 + 210 * (L1 * L3) + 210 * (L2 * L3) + 105 * (R * (3 * L1 + 25) + L1) + 336 * (R * L2) + 240 * (R * L3) + 420 * R * (R - 1) + 840 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 140 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 1 * (140 * (d1 * d1 + d2 * d2 + d3 * d3) + 210 * (d1 * d3) + 210 * (d2 * d3)) ≤ 140 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 1 * (140 * d1 + 140 * d2 + 560 * d3) ≤ 560 * S := by omega
  have hkd : 1 * ((140 * d1 + 140 * d2 + 560 * d3) * k) ≤ 560 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 1 * (315 * d1 + 336 * d2 + 240 * d3) ≤ 297 * S := by omega
  have hRd : 1 * (R * (315 * d1 + 336 * d2 + 240 * d3)) ≤ 297 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 1 * (735 * d1 + 10710 * d2 + 840 * d3) ≤ 5775 * S := by omega
  suffices hSR : 420 * R * R + (942 * k + 3096 + 297 * S) * R +
      (140 * S * S + (560 * k + 5775) * S + (-3920 * k * k + 21770 * k + 13965)) < 0 by
    have hexp : 1 * (140 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 10080 * (2 * k + 1 + d2) + 210 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 210 * ((2 * k + 1 + d2) * (2 * k + 1 + d3)) + 105 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 336 * (R * (2 * k + 1 + d2)) + 240 * (R * (2 * k + 1 + d3)) + 420 * R * (R - 1) + 840 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 140 * (8 * k + 1) * (8 * k)) =
        420 * R * R + (942 * k + 3096) * R + 1 * (R * (315 * d1 + 336 * d2 + 240 * d3)) +
        1 * (140 * (d1 * d1 + d2 * d2 + d3 * d3) + 210 * (d1 * d3) + 210 * (d2 * d3)) + 1 * ((140 * d1 + 140 * d2 + 560 * d3) * k) +
        1 * (735 * d1 + 10710 * d2 + 840 * d3) + (-3920 * k * k + 21770 * k + 13965) := by ring
    have hSR' : (942 * k + 3096 + 297 * S) * R = (942 * k + 3096) * R + 297 * (S * R) := by ring
    have hKS' : (560 * k + 5775) * S = 560 * (k * S) + 5775 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 420 (942 * k + 3096 + 297 * S)
    (140 * S * S + (560 * k + 5775) * S + (-3920 * k * k + 21770 * k + 13965))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 140 (560 * k + 5775) (-3920 * k * k + 21770 * k + 13965)
      S 14 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -3920 * k * k + 29610 * k + 122255 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -2240 * k * k + 31080 * k + 2975 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
  · suffices hrm : 263 * S * S + (-1468 * k + 3765) * S + (-356 * k * k + 22718 * k + 9453) < 0 by
      have hid2 : 420 * (2 * k - 2 - S) * (2 * k - 2 - S) + (942 * k + 3096 + 297 * S) * (2 * k - 2 - S) +
          (140 * S * S + (560 * k + 5775) * S + (-3920 * k * k + 21770 * k + 13965)) =
          263 * S * S + (-1468 * k + 3765) * S + (-356 * k * k + 22718 * k + 9453) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 263 (-1468 * k + 3765) (-356 * k * k + 22718 * k + 9453)
      S 14 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -356 * k * k + 2166 * k + 113711 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -2240 * k * k + 31080 * k + 2975 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]

private lemma cell_C8a (k d1 d2 d3 R : ℤ) (hk_lo : 9 ≤ k) (hk_hi : k ≤ 22)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 16 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    14 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 21 * (L1 * L2) + 21 * (L1 * L3) + 21 * (L2 * L3) + 42 * (R * L1) + 28 * (R * L2) + 24 * (R * L3) + 42 * R * (R - 1) + 84 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 14 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 3 * (14 * (d1 * d1 + d2 * d2 + d3 * d3) + 21 * (d1 * d2) + 21 * (d1 * d3) + 21 * (d2 * d3)) ≤ 42 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 3 * (56 * d1 + 56 * d2 + 56 * d3) ≤ 168 * S := by omega
  have hkd : 3 * ((56 * d1 + 56 * d2 + 56 * d3) * k) ≤ 168 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 3 * (42 * d1 + 28 * d2 + 24 * d3) ≤ 94 * S := by omega
  have hRd : 3 * (R * (42 * d1 + 28 * d2 + 24 * d3)) ≤ 94 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 3 * (84 * d1 + 84 * d2 + 84 * d3) ≤ 252 * S := by omega
  suffices hSR : 126 * R * R + (312 * k + 156 + 94 * S) * R +
      (42 * S * S + (168 * k + 252) * S + (-924 * k * k + 672 * k + 1197)) < 0 by
    have hexp : 3 * (14 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 21 * ((2 * k + 1 + d1) * (2 * k + 1 + d2)) + 21 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 21 * ((2 * k + 1 + d2) * (2 * k + 1 + d3)) + 42 * (R * (2 * k + 1 + d1)) + 28 * (R * (2 * k + 1 + d2)) + 24 * (R * (2 * k + 1 + d3)) + 42 * R * (R - 1) + 84 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 14 * (8 * k + 1) * (8 * k)) =
        126 * R * R + (312 * k + 156) * R + 3 * (R * (42 * d1 + 28 * d2 + 24 * d3)) +
        3 * (14 * (d1 * d1 + d2 * d2 + d3 * d3) + 21 * (d1 * d2) + 21 * (d1 * d3) + 21 * (d2 * d3)) + 3 * ((56 * d1 + 56 * d2 + 56 * d3) * k) +
        3 * (84 * d1 + 84 * d2 + 84 * d3) + (-924 * k * k + 672 * k + 1197) := by ring
    have hSR' : (312 * k + 156 + 94 * S) * R = (312 * k + 156) * R + 94 * (S * R) := by ring
    have hKS' : (168 * k + 252) * S = 168 * (k * S) + 252 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 126 (312 * k + 156 + 94 * S)
    (42 * S * S + (168 * k + 252) * S + (-924 * k * k + 672 * k + 1197))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 42 (168 * k + 252) (-924 * k * k + 672 * k + 1197)
      S 16 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -924 * k * k + 3360 * k + 15981 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 9)]
    · suffices hk : -420 * k * k + 504 * k + 861 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 9)]
  · suffices hrm : 74 * S * S + (-460 * k + 412) * S + (204 * k * k + -648 * k + 1389) < 0 by
      have hid2 : 126 * (2 * k - 2 - S) * (2 * k - 2 - S) + (312 * k + 156 + 94 * S) * (2 * k - 2 - S) +
          (42 * S * S + (168 * k + 252) * S + (-924 * k * k + 672 * k + 1197)) =
          74 * S * S + (-460 * k + 412) * S + (204 * k * k + -648 * k + 1389) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 74 (-460 * k + 412) (204 * k * k + -648 * k + 1389)
      S 16 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : 204 * k * k + -8008 * k + 26925 < 0 by linarith only [hk]
      exact quad_le_endpoints 204 (-8008) 26925 k 9 22 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -420 * k * k + 504 * k + 861 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 9)]

private lemma cell_C8b (k d1 d2 d3 R : ℤ) (hk_lo : 23 ≤ k) (_hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 16 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    28 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 42 * (L1 * L2) + 42 * (L1 * L3) + 2016 * L3 + 21 * (R * (3 * L1 + 25) + L1) + 56 * (R * L2) + 48 * (R * L3) + 84 * R * (R - 1) + 168 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 28 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 3 * (28 * (d1 * d1 + d2 * d2 + d3 * d3) + 42 * (d1 * d2) + 42 * (d1 * d3)) ≤ 84 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 3 * (112 * d1 + 28 * d2 + 28 * d3) ≤ 168 * S := by omega
  have hkd : 3 * ((112 * d1 + 28 * d2 + 28 * d3) * k) ≤ 168 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 3 * (63 * d1 + 56 * d2 + 48 * d3) ≤ 167 * S := by omega
  have hRd : 3 * (R * (63 * d1 + 56 * d2 + 48 * d3)) ≤ 167 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 3 * (189 * d1 + 126 * d2 + 2142 * d3) ≤ 6426 * S := by omega
  suffices hSR : 252 * R * R + (498 * k + 1824 + 167 * S) * R +
      (84 * S * S + (168 * k + 6426) * S + (-2352 * k * k + 13062 * k + 8379)) < 0 by
    have hexp : 3 * (28 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 42 * ((2 * k + 1 + d1) * (2 * k + 1 + d2)) + 42 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 2016 * (2 * k + 1 + d3) + 21 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 56 * (R * (2 * k + 1 + d2)) + 48 * (R * (2 * k + 1 + d3)) + 84 * R * (R - 1) + 168 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 28 * (8 * k + 1) * (8 * k)) =
        252 * R * R + (498 * k + 1824) * R + 3 * (R * (63 * d1 + 56 * d2 + 48 * d3)) +
        3 * (28 * (d1 * d1 + d2 * d2 + d3 * d3) + 42 * (d1 * d2) + 42 * (d1 * d3)) + 3 * ((112 * d1 + 28 * d2 + 28 * d3) * k) +
        3 * (189 * d1 + 126 * d2 + 2142 * d3) + (-2352 * k * k + 13062 * k + 8379) := by ring
    have hSR' : (498 * k + 1824 + 167 * S) * R = (498 * k + 1824) * R + 167 * (S * R) := by ring
    have hKS' : (168 * k + 6426) * S = 168 * (k * S) + 6426 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 252 (498 * k + 1824 + 167 * S)
    (84 * S * S + (168 * k + 6426) * S + (-2352 * k * k + 13062 * k + 8379))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 84 (168 * k + 6426) (-2352 * k * k + 13062 * k + 8379)
      S 16 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -2352 * k * k + 15750 * k + 132699 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -1680 * k * k + 24906 * k + -4137 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
  · suffices hrm : 169 * S * S + (-1004 * k + 5276) * S + (-348 * k * k + 13698 * k + 5739) < 0 by
      have hid2 : 252 * (2 * k - 2 - S) * (2 * k - 2 - S) + (498 * k + 1824 + 167 * S) * (2 * k - 2 - S) +
          (84 * S * S + (168 * k + 6426) * S + (-2352 * k * k + 13062 * k + 8379)) =
          169 * S * S + (-1004 * k + 5276) * S + (-348 * k * k + 13698 * k + 5739) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 169 (-1004 * k + 5276) (-348 * k * k + 13698 * k + 5739)
      S 16 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -348 * k * k + -2366 * k + 133419 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]
    · suffices hk : -1680 * k * k + 24906 * k + -4137 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 23)]

private lemma cell_C9a (k d1 d2 d3 R : ℤ) (hk_lo : 10 ≤ k) (hk_hi : k ≤ 12)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 18 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    2 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 3 * (L1 * L2) + 3 * (L1 * L3) + 3 * (L2 * L3) + 6 * (R * L1) + 4 * (R * L2) + 3 * (R * L3) + 6 * R * (R - 1) + 12 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 2 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 3 * (2 * (d1 * d1 + d2 * d2 + d3 * d3) + 3 * (d1 * d2) + 3 * (d1 * d3) + 3 * (d2 * d3)) ≤ 6 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 3 * (8 * d1 + 8 * d2 + 8 * d3) ≤ 24 * S := by omega
  have hkd : 3 * ((8 * d1 + 8 * d2 + 8 * d3) * k) ≤ 24 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 3 * (6 * d1 + 4 * d2 + 3 * d3) ≤ 13 * S := by omega
  have hRd : 3 * (R * (6 * d1 + 4 * d2 + 3 * d3)) ≤ 13 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 3 * (12 * d1 + 12 * d2 + 12 * d3) ≤ 36 * S := by omega
  suffices hSR : 18 * R * R + (42 * k + 21 + 13 * S) * R +
      (6 * S * S + (24 * k + 36) * S + (-132 * k * k + 96 * k + 171)) < 0 by
    have hexp : 3 * (2 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 3 * ((2 * k + 1 + d1) * (2 * k + 1 + d2)) + 3 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 3 * ((2 * k + 1 + d2) * (2 * k + 1 + d3)) + 6 * (R * (2 * k + 1 + d1)) + 4 * (R * (2 * k + 1 + d2)) + 3 * (R * (2 * k + 1 + d3)) + 6 * R * (R - 1) + 12 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 2 * (8 * k + 1) * (8 * k)) =
        18 * R * R + (42 * k + 21) * R + 3 * (R * (6 * d1 + 4 * d2 + 3 * d3)) +
        3 * (2 * (d1 * d1 + d2 * d2 + d3 * d3) + 3 * (d1 * d2) + 3 * (d1 * d3) + 3 * (d2 * d3)) + 3 * ((8 * d1 + 8 * d2 + 8 * d3) * k) +
        3 * (12 * d1 + 12 * d2 + 12 * d3) + (-132 * k * k + 96 * k + 171) := by ring
    have hSR' : (42 * k + 21 + 13 * S) * R = (42 * k + 21) * R + 13 * (S * R) := by ring
    have hKS' : (24 * k + 36) * S = 24 * (k * S) + 36 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 18 (42 * k + 21 + 13 * S)
    (6 * S * S + (24 * k + 36) * S + (-132 * k * k + 96 * k + 171))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 6 (24 * k + 36) (-132 * k * k + 96 * k + 171)
      S 18 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -132 * k * k + 528 * k + 2763 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 10)]
    · suffices hk : -60 * k * k + 72 * k + 123 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 10)]
  · suffices hrm : 11 * S * S + (-64 * k + 61) * S + (24 * k * k + -90 * k + 201) < 0 by
      have hid2 : 18 * (2 * k - 2 - S) * (2 * k - 2 - S) + (42 * k + 21 + 13 * S) * (2 * k - 2 - S) +
          (6 * S * S + (24 * k + 36) * S + (-132 * k * k + 96 * k + 171)) =
          11 * S * S + (-64 * k + 61) * S + (24 * k * k + -90 * k + 201) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 11 (-64 * k + 61) (24 * k * k + -90 * k + 201)
      S 18 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : 24 * k * k + -1242 * k + 4863 < 0 by linarith only [hk]
      exact quad_le_endpoints 24 (-1242) 4863 k 10 12 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -60 * k * k + 72 * k + 123 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 10)]

private lemma cell_C9b (k d1 d2 d3 R : ℤ) (hk_lo : 13 ≤ k) (hk_hi : k ≤ 87)
    (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) (hS_lo : 18 ≤ d1 + d2 + d3)
    (hR : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2) :
    let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
    4 * (L1 * L1 + L1 + 6 + L2 * L2 + L2 + 6 + L3 * L3 + L3 + 6) + 6 * (L1 * L2) + 6 * (L1 * L3) + 6 * (L2 * L3) + 3 * (R * (3 * L1 + 25) + L1) + 8 * (R * L2) + 6 * (R * L3) + 12 * R * (R - 1) + 24 * k * (2 * k - 2 - d1 - d2 - d3 - R) < 4 * (8 * k + 1) * (8 * k) := by
  dsimp only
  set S : ℤ := d1 + d2 + d3 with hS_def
  have hS_hi : S ≤ 2 * k - 2 := by omega
  have hq : 3 * (4 * (d1 * d1 + d2 * d2 + d3 * d3) + 6 * (d1 * d2) + 6 * (d1 * d3) + 6 * (d2 * d3)) ≤ 12 * (S * S) := by nlinarith only [hd1, h12, h23, hS_def]
  have hkd0 : 3 * (16 * d1 + 16 * d2 + 16 * d3) ≤ 48 * S := by omega
  have hkd : 3 * ((16 * d1 + 16 * d2 + 16 * d3) * k) ≤ 48 * (k * S) := by nlinarith only [hk_lo, hkd0]
  have hRd0 : 3 * (9 * d1 + 8 * d2 + 6 * d3) ≤ 23 * S := by omega
  have hRd : 3 * (R * (9 * d1 + 8 * d2 + 6 * d3)) ≤ 23 * (S * R) := by nlinarith only [hR, hRd0]
  have hld : 3 * (27 * d1 + 24 * d2 + 24 * d3) ≤ 75 * S := by omega
  suffices hSR : 36 * R * R + (66 * k + 258 + 23 * S) * R +
      (12 * S * S + (48 * k + 75) * S + (-264 * k * k + 210 * k + 351)) < 0 by
    have hexp : 3 * (4 * ((2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6 + (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6 + (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6) + 6 * ((2 * k + 1 + d1) * (2 * k + 1 + d2)) + 6 * ((2 * k + 1 + d1) * (2 * k + 1 + d3)) + 6 * ((2 * k + 1 + d2) * (2 * k + 1 + d3)) + 3 * (R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1)) + 8 * (R * (2 * k + 1 + d2)) + 6 * (R * (2 * k + 1 + d3)) + 12 * R * (R - 1) + 24 * k * (2 * k - 2 - d1 - d2 - d3 - R) - 4 * (8 * k + 1) * (8 * k)) =
        36 * R * R + (66 * k + 258) * R + 3 * (R * (9 * d1 + 8 * d2 + 6 * d3)) +
        3 * (4 * (d1 * d1 + d2 * d2 + d3 * d3) + 6 * (d1 * d2) + 6 * (d1 * d3) + 6 * (d2 * d3)) + 3 * ((16 * d1 + 16 * d2 + 16 * d3) * k) +
        3 * (27 * d1 + 24 * d2 + 24 * d3) + (-264 * k * k + 210 * k + 351) := by ring
    have hSR' : (66 * k + 258 + 23 * S) * R = (66 * k + 258) * R + 23 * (S * R) := by ring
    have hKS' : (48 * k + 75) * S = 48 * (k * S) + 75 * S := by ring
    linarith only [hexp, hSR', hKS', hq, hkd, hRd, hld, hSR]
  refine quad_le_endpoints 36 (66 * k + 258 + 23 * S)
    (12 * S * S + (48 * k + 75) * S + (-264 * k * k + 210 * k + 351))
    R 0 (2 * k - 2 - S) (by omega) hR (by omega) ?_ ?_
  · simp only [mul_zero, zero_add]
    refine quad_le_endpoints 12 (48 * k + 75) (-264 * k * k + 210 * k + 351)
      S 18 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : -264 * k * k + 1074 * k + 5589 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]
    · suffices hk : -120 * k * k + 168 * k + 249 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]
  · suffices hrm : 25 * S * S + (-116 * k + -85) * S + (12 * k * k + 306 * k + -21) < 0 by
      have hid2 : 36 * (2 * k - 2 - S) * (2 * k - 2 - S) + (66 * k + 258 + 23 * S) * (2 * k - 2 - S) +
          (12 * S * S + (48 * k + 75) * S + (-264 * k * k + 210 * k + 351)) =
          25 * S * S + (-116 * k + -85) * S + (12 * k * k + 306 * k + -21) := by ring
      linarith only [hid2, hrm]
    refine quad_le_endpoints 25 (-116 * k + -85) (12 * k * k + 306 * k + -21)
      S 18 (2 * k - 2) (by omega) hS_lo hS_hi ?_ ?_
    · suffices hk : 12 * k * k + -1782 * k + 6549 < 0 by linarith only [hk]
      exact quad_le_endpoints 12 (-1782) 6549 k 13 87 (by omega) hk_lo hk_hi (by norm_num) (by norm_num)
    · suffices hk : -120 * k * k + 168 * k + 249 < 0 by linarith only [hk]
      nlinarith only [hk_lo, sq_nonneg (k - 13)]

private lemma equal_oo_bound_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 13 ≤ L1) (hodd1 : Odd L1) (heq : L2 = L1)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 4 * L2 := by
  subst heq
  exact OddSharpOO.equal_oo_bound hL1 hodd1 hf1 hf2 hdisj hcyc1 hcyc2 hno

private lemma gap2_oo_bound_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2] (hL1 : 13 ≤ L1) (hodd1 : Odd L1) (heq : L2 = L1 + 2)
    {f1 : Fin L1 → V} {f2 : Fin L2 → V}
    (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hcyc1 : ∀ i : Fin L1, G.Adj (f1 i) (f1 (i + 1)))
    (hcyc2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hno : ¬ (cycleGraph (L1 - 2) ⊑ G)) :
    (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card ≤ 12 * L2 := by
  subst heq
  exact OddSharpOO.gap2_oo_bound hL1 hodd1 hf1 hf2 hdisj hcyc1 hcyc2 hno

/-- Master 21-cell algebraic dispatcher for `r_o = 3` (`5 <= k <= 87`, i.e., `11 <= n <= 175`). -/
private lemma r3_small_master (k d1 d2 d3 R eG o11 o22 o33 oRR o12 o13 o23 oR1 oR2 oR3 : ℤ)
    (hk_lo : 5 ≤ k) (hk_hi : k ≤ 87) (hd1 : 2 ≤ d1) (h12 : d1 ≤ d2) (h23 : d2 ≤ d3)
    (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0) (he3 : d3 % 2 = 0)
    (hR0 : 0 ≤ R) (hsum : d1 + d2 + d3 + R ≤ 2 * k - 2)
    (hpart : 2 * eG = o11 + o22 + o33 + oRR + 2 * (o12 + o13 + o23 + oR1 + oR2 + oR3))
    (hD1 : 3 * o11 ≤ (2 * k + 1 + d1) * (2 * k + 1 + d1) + (2 * k + 1 + d1) + 6)
    (hD2 : 3 * o22 ≤ (2 * k + 1 + d2) * (2 * k + 1 + d2) + (2 * k + 1 + d2) + 6)
    (hD3 : 3 * o33 ≤ (2 * k + 1 + d3) * (2 * k + 1 + d3) + (2 * k + 1 + d3) + 6)
    (hRR : oRR ≤ R * (R - 1))
    (h12Q : 4 * o12 ≤ (2 * k + 1 + d1) * (2 * k + 1 + d2))
    (h13Q : 4 * o13 ≤ (2 * k + 1 + d1) * (2 * k + 1 + d3))
    (h23Q : 4 * o23 ≤ (2 * k + 1 + d2) * (2 * k + 1 + d3))
    (h12E0 : d2 = d1 → o12 ≤ 4 * (2 * k + 1 + d2))
    (h13E0 : d3 = d1 → o13 ≤ 4 * (2 * k + 1 + d3))
    (h23E0 : d3 = d2 → o23 ≤ 4 * (2 * k + 1 + d3))
    (h12E2 : d2 = d1 + 2 → o12 ≤ 12 * (2 * k + 1 + d2))
    (h13E2 : d3 = d1 + 2 → o13 ≤ 12 * (2 * k + 1 + d3))
    (h23E2 : d3 = d2 + 2 → o23 ≤ 12 * (2 * k + 1 + d3))
    (hR1C : 8 * oR1 ≤ R * (3 * (2 * k + 1 + d1) + 25) + (2 * k + 1 + d1))
    (hR2C : 8 * oR2 ≤ R * (3 * (2 * k + 1 + d2) + 25) + (2 * k + 1 + d2))
    (hR3C : 8 * oR3 ≤ R * (3 * (2 * k + 1 + d3) + 25) + (2 * k + 1 + d3))
    (hR1E : (d1 + 6) * oR1 ≤ R * (4 * (2 * k + 1 + d1)))
    (hR2E : (d2 + 6) * oR2 ≤ R * (4 * (2 * k + 1 + d2)))
    (hR3E : (d3 + 6) * oR3 ≤ R * (4 * (2 * k + 1 + d3)))
    (hR1_nn : 0 ≤ oR1) (hR2_nn : 0 ≤ oR2) (hR3_nn : 0 ≤ oR3) :
    6 * (eG + k * (2 * k - 2 - d1 - d2 - d3 - R)) < (8 * k + 1) * (8 * k) := by
  let L1 := 2 * k + 1 + d1; let L2 := 2 * k + 1 + d2; let L3 := 2 * k + 1 + d3
  have hR1_cut : ∀ c : ℤ, c ≤ d1 → (c + 6) * oR1 ≤ 4 * (R * L1) := fun c hc => by
    have : (c + 6) * oR1 ≤ (d1 + 6) * oR1 := mul_le_mul_of_nonneg_right (by omega) hR1_nn
    linarith
  have hR2_cut : ∀ c : ℤ, c ≤ d2 → (c + 6) * oR2 ≤ 4 * (R * L2) := fun c hc => by
    have : (c + 6) * oR2 ≤ (d2 + 6) * oR2 := mul_le_mul_of_nonneg_right (by omega) hR2_nn
    linarith
  have hR3_cut : ∀ c : ℤ, c ≤ d3 → (c + 6) * oR3 ≤ 4 * (R * L3) := fun c hc => by
    have : (c + 6) * oR3 ≤ (d3 + 6) * oR3 := mul_le_mul_of_nonneg_right (by omega) hR3_nn
    linarith
  by_cases hk6 : k ≤ 6
  · have h1 := hR1_cut 2 (by omega); have h2 := hR2_cut 2 (by omega); have h3 := hR3_cut 2 (by omega)
    have hc := cell_C0 k d1 d2 d3 R hk_lo hk6 hd1 h12 h23 (by omega) hR0 hsum
    linarith
  have hk7 : 7 ≤ k := by omega
  by_cases h12_0 : d2 = d1
  · have hg12 := h12E0 h12_0
    by_cases h23_0 : d3 = d2
    · have hg13 := h13E0 (by omega); have hg23 := h23E0 h23_0
      by_cases hk11 : k ≤ 11
      · have h1 := hR1_cut 2 (by omega); have h2 := hR2_cut 2 (by omega); have h3 := hR3_cut 2 (by omega)
        have hc := cell_C1a k d1 d2 d3 R hk7 hk11 hd1 (by omega) (by omega) hR0 hsum
        linarith
      · have hc := cell_C1b k d1 d2 d3 R (by omega) hk_hi hd1 (by omega) (by omega) hR0 hsum
        linarith
    · by_cases h23_2 : d3 = d2 + 2
      · have h3 := hR3_cut 4 (by omega)
        by_cases hk11 : k ≤ 11
        · have h1 := hR1_cut 2 (by omega); have h2 := hR2_cut 2 (by omega)
          have hc := cell_C2a k d1 d2 d3 R hk7 hk11 hd1 (by omega) (by omega) hR0 hsum
          linarith
        · by_cases hk22 : k ≤ 22
          · have hc := cell_C2b k d1 d2 d3 R (by omega) hk22 hd1 (by omega) (by omega) hR0 hsum
            linarith
          · have hg13 := h13E2 (by omega); have hg23 := h23E2 h23_2
            have hc := cell_C2c k d1 d2 d3 R (by omega) hk_hi hd1 (by omega) (by omega) hR0 hsum
            linarith
      · have h3 := hR3_cut 6 (by omega)
        by_cases hk12 : k ≤ 12
        · have h1 := hR1_cut 2 (by omega); have h2 := hR2_cut 2 (by omega)
          have hc := cell_C5a k d1 d2 d3 R hk7 hk12 hd1 h12 h23 (by omega) hR0 hsum
          linarith
        · have hc := cell_C5b k d1 d2 d3 R (by omega) hk_hi hd1 h12 h23 (by omega) hR0 hsum
          linarith
  · by_cases h12_2 : d2 = d1 + 2
    · have h2 := hR2_cut 4 (by omega)
      by_cases h23_0 : d3 = d2
      · have hg23 := h23E0 h23_0; have h3 := hR3_cut 4 (by omega)
        by_cases hk22 : k ≤ 22
        · have h1 := hR1_cut 2 (by omega)
          have hc := cell_C3a k d1 d2 d3 R hk7 hk22 hd1 (by omega) (by omega) hR0 hsum
          linarith
        · have hg12 := h12E2 h12_2; have hg13 := h13E2 (by omega)
          have hc := cell_C3b k d1 d2 d3 R (by omega) hk_hi hd1 (by omega) (by omega) hR0 hsum
          linarith
      · by_cases h23_2 : d3 = d2 + 2
        · have h3 := hR3_cut 6 (by omega)
          by_cases hk11 : k ≤ 11
          · have h1 := hR1_cut 2 (by omega)
            have hc := cell_C4a k d1 d2 d3 R hk7 hk11 hd1 (by omega) (by omega) hR0 hsum
            linarith
          · by_cases hk22 : k ≤ 22
            · have hc := cell_C4b k d1 d2 d3 R (by omega) hk22 hd1 (by omega) (by omega) hR0 hsum
              linarith
            · have hg12 := h12E2 h12_2; have hg23 := h23E2 h23_2
              have hc := cell_C4c k d1 d2 d3 R (by omega) hk_hi hd1 (by omega) (by omega) hR0 hsum
              linarith
        · have h3 := hR3_cut 8 (by omega)
          have hk8 : 8 ≤ k := by omega
          by_cases hk22 : k ≤ 22
          · have h1 := hR1_cut 2 (by omega)
            have hc := cell_C7a k d1 d2 d3 R hk8 hk22 hd1 h12 h23 (by omega) hR0 hsum
            linarith
          · have hg12 := h12E2 h12_2
            have hc := cell_C7b k d1 d2 d3 R (by omega) hk_hi hd1 h12 h23 (by omega) hR0 hsum
            linarith
    · have h2 := hR2_cut 6 (by omega)
      by_cases h23_0 : d3 = d2
      · have hg23 := h23E0 h23_0; have h3 := hR3_cut 6 (by omega)
        have hk8 : 8 ≤ k := by omega
        by_cases hk12 : k ≤ 12
        · have h1 := hR1_cut 2 (by omega)
          have hc := cell_C6a k d1 d2 d3 R hk8 hk12 hd1 h12 h23 (by omega) hR0 hsum
          linarith
        · have hc := cell_C6b k d1 d2 d3 R (by omega) hk_hi hd1 h12 h23 (by omega) hR0 hsum
          linarith
      · by_cases h23_2 : d3 = d2 + 2
        · have h3 := hR3_cut 8 (by omega)
          have hk9 : 9 ≤ k := by omega
          by_cases hk22 : k ≤ 22
          · have h1 := hR1_cut 2 (by omega)
            have hc := cell_C8a k d1 d2 d3 R hk9 hk22 hd1 h12 h23 (by omega) hR0 hsum
            linarith
          · have hg23 := h23E2 h23_2
            have hc := cell_C8b k d1 d2 d3 R (by omega) hk_hi hd1 h12 h23 (by omega) hR0 hsum
            linarith
        · have h3 := hR3_cut 10 (by omega)
          have hk10 : 10 ≤ k := by omega
          by_cases hk12 : k ≤ 12
          · have h1 := hR1_cut 2 (by omega)
            have hc := cell_C9a k d1 d2 d3 R hk10 hk12 hd1 h12 h23 (by omega) hR0 hsum
            linarith
          · have hc := cell_C9b k d1 d2 d3 R (by omega) hk_hi hd1 h12 h23 (by omega) hR0 hsum
            linarith

private lemma r3_small_nat_to_int (n m k L1 L2 L3 R eG o11 o22 o33 oRR o12 o13 o23 oR1 oR2 oR3 : ℕ)
    (hnk : n = 2 * k + 1) (hk_lo : 5 ≤ k) (hk_hi : k ≤ 87) (hm_hi : m ≤ 4 * n - 3)
    (hL1_ge : n + 2 ≤ L1) (hL12 : L1 ≤ L2) (hL23 : L2 ≤ L3)
    (hL1_odd : Odd L1) (hL2_odd : Odd L2) (hL3_odd : Odd L3)
    (hcard_sum : L1 + L2 + L3 + R = m) :
    2 * eG = o11 + o22 + o33 + oRR + 2 * (o12 + o13 + o23 + oR1 + oR2 + oR3) →
    3 * o11 ≤ L1 * L1 + L1 + 6 →
    3 * o22 ≤ L2 * L2 + L2 + 6 →
    3 * o33 ≤ L3 * L3 + L3 + 6 →
    oRR ≤ R * (R - 1) →
    4 * o12 ≤ L1 * L2 →
    4 * o13 ≤ L1 * L3 →
    4 * o23 ≤ L2 * L3 →
    (L2 = L1 → o12 ≤ 4 * L2) →
    (L3 = L1 → o13 ≤ 4 * L3) →
    (L3 = L2 → o23 ≤ 4 * L3) →
    (L2 = L1 + 2 → o12 ≤ 12 * L2) →
    (L3 = L1 + 2 → o13 ≤ 12 * L3) →
    (L3 = L2 + 2 → o23 ≤ 12 * L3) →
    8 * oR1 ≤ R * (3 * L1 + 25) + L1 →
    8 * oR2 ≤ R * (3 * L2 + 25) + L2 →
    8 * oR3 ≤ R * (3 * L3 + 25) + L3 →
    (L1 - (2 * k + 1) + 6) * oR1 ≤ R * (4 * L1) →
    (L2 - (2 * k + 1) + 6) * oR2 ≤ R * (4 * L2) →
    (L3 - (2 * k + 1) + 6) * oR3 ≤ R * (4 * L3) →
    6 * (eG + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4) := by
  subst hnk
  obtain ⟨d1, rfl⟩ : ∃ d1, L1 = 2 * k + 1 + d1 := ⟨L1 - (2 * k + 1), by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d2, L2 = 2 * k + 1 + d2 := ⟨L2 - (2 * k + 1), by omega⟩
  obtain ⟨d3, rfl⟩ : ∃ d3, L3 = 2 * k + 1 + d3 := ⟨L3 - (2 * k + 1), by omega⟩
  have hd1_ev : d1 % 2 = 0 := by rcases hL1_odd with ⟨a, ha⟩; omega
  have hd2_ev : d2 % 2 = 0 := by rcases hL2_odd with ⟨a, ha⟩; omega
  have hd3_ev : d3 % 2 = 0 := by rcases hL3_odd with ⟨a, ha⟩; omega
  have hsub1 : 2 * k + 1 + d1 - (2 * k + 1) = d1 := by omega
  have hsub2 : 2 * k + 1 + d2 - (2 * k + 1) = d2 := by omega
  have hsub3 : 2 * k + 1 + d3 - (2 * k + 1) = d3 := by omega
  have h1_div : (2 * k + 1 - 1) / 2 = k := by omega
  have h2_rem : 4 * (2 * k + 1) - 3 - m = 2 * k - 2 - d1 - d2 - d3 - R := by omega
  have h3_n : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by omega
  have h4_n : 4 * (2 * k + 1) - 4 = 8 * k := by omega
  have hd1_lo : (2 : ℤ) ≤ (d1 : ℤ) := by omega
  have hd12_z : (d1 : ℤ) ≤ (d2 : ℤ) := by omega
  have hd23_z : (d2 : ℤ) ≤ (d3 : ℤ) := by omega
  have hR0_z : (0 : ℤ) ≤ (R : ℤ) := by omega
  have hsum_z : (d1 : ℤ) + (d2 : ℤ) + (d3 : ℤ) + (R : ℤ) ≤ 2 * (k : ℤ) - 2 := by omega
  have hsub_z : ((2 * k - 2 - d1 - d2 - d3 - R : ℕ) : ℤ) =
      2 * (k : ℤ) - 2 - (d1 : ℤ) - (d2 : ℤ) - (d3 : ℤ) - (R : ℤ) := by omega
  have hR1_nn : (0 : ℤ) ≤ (oR1 : ℤ) := Nat.cast_nonneg oR1
  have hR2_nn : (0 : ℤ) ≤ (oR2 : ℤ) := Nat.cast_nonneg oR2
  have hR3_nn : (0 : ℤ) ≤ (oR3 : ℤ) := Nat.cast_nonneg oR3
  rw [hsub1, hsub2, hsub3, h1_div, h2_rem, h3_n, h4_n]
  clear hsub1 hsub2 hsub3 h1_div h2_rem h3_n h4_n hL1_odd hL2_odd hL3_odd hcard_sum hm_hi hL1_ge hL12 hL23
  intro hpart hD1 hD2 hD3 hRR h12Q h13Q h23Q h12E0 h13E0 h23E0 h12E2 h13E2 h23E2
    hR1C hR2C hR3C hR1E hR2E hR3E
  have hRR_z : (oRR : ℤ) ≤ (R : ℤ) * ((R : ℤ) - 1) := by
    cases R with
    | zero => simp at hRR; omega
    | succ t => have hz : (oRR : ℤ) ≤ (((t + 1) * t : ℕ) : ℤ) := Nat.cast_le.mpr hRR
                push_cast at hz ⊢; linarith
  have h12E0_z : (d2 : ℤ) = (d1 : ℤ) → (o12 : ℤ) ≤ 4 * (2 * (k : ℤ) + 1 + (d2 : ℤ)) := by
    intro h; have h1 := h12E0 (congrArg (2 * k + 1 + ·) (Int.ofNat.inj h)); zify at h1; exact h1
  have h13E0_z : (d3 : ℤ) = (d1 : ℤ) → (o13 : ℤ) ≤ 4 * (2 * (k : ℤ) + 1 + (d3 : ℤ)) := by
    intro h; have h1 := h13E0 (congrArg (2 * k + 1 + ·) (Int.ofNat.inj h)); zify at h1; exact h1
  have h23E0_z : (d3 : ℤ) = (d2 : ℤ) → (o23 : ℤ) ≤ 4 * (2 * (k : ℤ) + 1 + (d3 : ℤ)) := by
    intro h; have h1 := h23E0 (congrArg (2 * k + 1 + ·) (Int.ofNat.inj h)); zify at h1; exact h1
  have h12E2_z : (d2 : ℤ) = (d1 : ℤ) + 2 → (o12 : ℤ) ≤ 12 * (2 * (k : ℤ) + 1 + (d2 : ℤ)) := by
    intro h
    have hd : d2 = d1 + 2 := Int.ofNat.inj (by simpa [Nat.cast_add] using h)
    have h1 := h12E2 (by rw [hd]; ring); zify at h1; exact h1
  have h13E2_z : (d3 : ℤ) = (d1 : ℤ) + 2 → (o13 : ℤ) ≤ 12 * (2 * (k : ℤ) + 1 + (d3 : ℤ)) := by
    intro h
    have hd : d3 = d1 + 2 := Int.ofNat.inj (by simpa [Nat.cast_add] using h)
    have h1 := h13E2 (by rw [hd]; ring); zify at h1; exact h1
  have h23E2_z : (d3 : ℤ) = (d2 : ℤ) + 2 → (o23 : ℤ) ≤ 12 * (2 * (k : ℤ) + 1 + (d3 : ℤ)) := by
    intro h
    have hd : d3 = d2 + 2 := Int.ofNat.inj (by simpa [Nat.cast_add] using h)
    have h1 := h23E2 (by rw [hd]; ring); zify at h1; exact h1
  zify at hk_lo hk_hi hd1_ev hd2_ev hd3_ev hpart hD1 hD2 hD3 h12Q h13Q h23Q hR1C hR2C hR3C hR1E hR2E hR3E ⊢
  rw [hsub_z]
  exact r3_small_master (k : ℤ) (d1 : ℤ) (d2 : ℤ) (d3 : ℤ) (R : ℤ) (eG : ℤ) (o11 : ℤ) (o22 : ℤ) (o33 : ℤ) (oRR : ℤ) (o12 : ℤ) (o13 : ℤ) (o23 : ℤ) (oR1 : ℤ) (oR2 : ℤ) (oR3 : ℤ) hk_lo hk_hi hd1_lo hd12_z hd23_z hd1_ev hd2_ev hd3_ev hR0_z hsum_z hpart hD1 hD2 hD3 hRR_z h12Q h13Q h23Q h12E0_z h13E0_z h23E0_z h12E2_z h13E2_z h23E2_z hR1C hR2C hR3C hR1E hR2E hR3E hR1_nn hR2_nn hR3_nn

end OddH2R1H4H2Proof

open SimpleGraph Finset OddH2R1H4H2Proof

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro n m hn hn175 hodd hm_lo hm_hi G hdec _hind hno L1 L2 L3 hne1 hne2 hne3 f1 f2 f3
    hL1_ge hL12 hL23 hL1_odd hL2_odd hL3_odd hdisj12 hdisj13 hdisj23
    hf1_adj hf2_adj hf3_adj hmin1 hmin2 hmin3
  rcases hodd with ⟨k, hnk⟩
  have hk_lo : 5 ≤ k := by omega
  have hk_hi : k ≤ 87 := by omega
  let V1 : Finset (Fin m) := Finset.univ.image f1
  let V2 : Finset (Fin m) := Finset.univ.image f2
  let V3 : Finset (Fin m) := Finset.univ.image f3
  let VR : Finset (Fin m) := Finset.univ \ (V1 ∪ V2 ∪ V3)
  have hcard1 : V1.card = L1 := by rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hcard2 : V2.card = L2 := by rw [Finset.card_image_of_injective _ f2.injective, Finset.card_univ, Fintype.card_fin]
  have hcard3 : V3.card = L3 := by rw [Finset.card_image_of_injective _ f3.injective, Finset.card_univ, Fintype.card_fin]
  have hd12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [V1, V2, Finset.mem_image] at hv1 hv2
    obtain ⟨i, _, rfl⟩ := hv1; obtain ⟨j, _, heq⟩ := hv2; exact hdisj12 i j heq.symm
  have hd13 : Disjoint V1 V3 := by
    rw [Finset.disjoint_left]; intro v hv1 hv3
    simp only [V1, V3, Finset.mem_image] at hv1 hv3
    obtain ⟨i, _, rfl⟩ := hv1; obtain ⟨j, _, heq⟩ := hv3; exact hdisj13 i j heq.symm
  have hd23 : Disjoint V2 V3 := by
    rw [Finset.disjoint_left]; intro v hv2 hv3
    simp only [V2, V3, Finset.mem_image] at hv2 hv3
    obtain ⟨i, _, rfl⟩ := hv2; obtain ⟨j, _, heq⟩ := hv3; exact hdisj23 i j heq.symm
  have hd1R : Disjoint V1 VR := Finset.disjoint_left.mpr (fun v hv1 hvR =>
    (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hv1)))
  have hd2R : Disjoint V2 VR := Finset.disjoint_left.mpr (fun v hv2 hvR =>
    (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hv2)))
  have hd3R : Disjoint V3 VR := Finset.disjoint_left.mpr (fun v hv3 hvR =>
    (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ hv3))
  have hcov : ∀ v : Fin m, v ∈ V1 ∨ v ∈ V2 ∨ v ∈ V3 ∨ v ∈ VR := by
    intro v
    by_cases h1 : v ∈ V1
    · exact Or.inl h1
    · by_cases h2 : v ∈ V2
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : v ∈ V3
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [h1, h2, h3]⟩)))
  have hcard_sum : L1 + L2 + L3 + VR.card = m := by
    have huniv : (Finset.univ : Finset (Fin m)) = V1 ∪ (V2 ∪ (V3 ∪ VR)) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, true_iff]; exact hcov v
    have hdu1 : Disjoint V1 (V2 ∪ (V3 ∪ VR)) :=
      Finset.disjoint_union_right.mpr ⟨hd12, Finset.disjoint_union_right.mpr ⟨hd13, hd1R⟩⟩
    have hdu2 : Disjoint V2 (V3 ∪ VR) := Finset.disjoint_union_right.mpr ⟨hd23, hd2R⟩
    have hc := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdu1,
        Finset.card_union_of_disjoint hdu2, Finset.card_union_of_disjoint hd3R,
        hcard1, hcard2, hcard3] at hc
    omega
  let U0 : Set (Fin m) := Set.univ
  let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
  let U2 : Set (Fin m) := {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2}
  have hno_U0 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce U0) := by
    intro L' ho hlo hhi hc; exact hmin1 L' (by omega) hhi ho (copy_induce_to_top hc)
  have hno_U1 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) := by
    intro L' ho hlo hhi hc; exact hmin2 L' (by omega) hhi ho hc
  have hno_U2 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L3 → ¬ (cycleGraph L' ⊑ G.induce U2) := by
    intro L' ho hlo hhi hc; exact hmin3 L' (by omega) hhi ho hc
  have hno_L1m2_top : ¬ (cycleGraph (L1 - 2) ⊑ G) := by
    rcases hL1_odd with ⟨a, ha⟩; exact hmin1 (L1 - 2) (by omega) (by omega) ⟨a - 1, by omega⟩
  have hno_L1m2 : ¬ (cycleGraph (L1 - 2) ⊑ G.induce U0) := fun hc => hno_L1m2_top (copy_induce_to_top hc)
  have hno_L2m2 : ¬ (cycleGraph (L2 - 2) ⊑ G.induce U1) := by
    rcases hL2_odd with ⟨a, ha⟩; exact hno_U1 (L2 - 2) ⟨a - 1, by omega⟩ (by omega) (by omega)
  have hno_L3m2 : ¬ (cycleGraph (L3 - 2) ⊑ G.induce U2) := by
    rcases hL3_odd with ⟨a, ha⟩; exact hno_U2 (L3 - 2) ⟨a - 1, by omega⟩ (by omega) (by omega)
  have hf2_U1 : ∀ j, f2 j ∈ U1 := fun j ⟨i, h⟩ => hdisj12 i j h
  have hf3_U2 : ∀ j, f3 j ∈ U2 := fun j => ⟨fun ⟨i, h⟩ => hdisj13 i j h, fun ⟨i, h⟩ => hdisj23 i j h⟩
  have hVR_out1 : ∀ v ∈ VR, ∀ j, f1 j ≠ v := fun v hv j h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)))
  have hVR_out2 : ∀ v ∈ VR, ∀ j, f2 j ≠ v := fun v hv j h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)))
  have hVR_out3 : ∀ v ∈ VR, ∀ j, f3 j ≠ v := fun v hv j h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩))
  have hVR_U1 : ∀ v ∈ VR, v ∈ U1 := fun v hv ⟨i, h⟩ => hVR_out1 v hv i h
  have hVR_U2 : ∀ v ∈ VR, v ∈ U2 := fun v hv => ⟨fun ⟨i, h⟩ => hVR_out1 v hv i h, fun ⟨i, h⟩ => hVR_out2 v hv i h⟩
  let ord : Finset (Fin m) → Finset (Fin m) → ℕ :=
    fun A B => ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card
  have hord_emb : ∀ {La Lb : ℕ} (fa : Fin La ↪ Fin m) (fb : Fin Lb ↪ Fin m),
      ord (Finset.univ.image fa) (Finset.univ.image fb) =
        ((Finset.univ : Finset (Fin La × Fin Lb)).filter (fun p => G.Adj (fa p.1) (fb p.2))).card := by
    intro La Lb fa fb; symm
    refine Finset.card_bij (fun p _ => (fa p.1, fb p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, hp⟩
    · intro a _ b _ h; exact Prod.ext (fa.injective (congrArg Prod.fst h)) (fb.injective (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hadj⟩ := hq
      refine ⟨(i, j), ?_, Prod.ext hi hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rwa [hi, hj]
  have hord_VR_emb : ∀ {L : ℕ} (fa : Fin L ↪ Fin m),
      ord VR (Finset.univ.image fa) =
        ∑ v ∈ VR, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (fa x))).card := by
    intro L fa
    have h1 : ord VR (Finset.univ.image fa) =
        ∑ v ∈ VR, ((Finset.univ.image fa).filter (fun w => G.Adj v w)).card := by
      simp only [ord, Finset.card_filter, Finset.sum_product]
    rw [h1]; apply Finset.sum_congr rfl; intro v _; symm
    refine Finset.card_bij (fun x _ => fa x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨⟨x, rfl⟩, hx⟩
    · intro a _ b _ h; exact fa.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨⟨x, rfl⟩, hadj⟩ := hw; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  -- Induced subgraph G1 on Fin m \ V1 for O2-O3 bounds
  let U1f : Finset (Fin m) := Finset.univ.filter (fun v => v ∉ V1)
  have hf2_U1f : ∀ j, f2 j ∈ U1f := fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
    simp only [V1, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨i, hi⟩ := h; exact hdisj12 i j hi⟩
  have hf3_U1f : ∀ j, f3 j ∈ U1f := fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
    simp only [V1, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨i, hi⟩ := h; exact hdisj13 i j hi⟩
  let G1 : SimpleGraph (↑U1f) := G.induce (U1f : Set (Fin m))
  let g2 : Fin L2 → ↑U1f := fun j => ⟨f2 j, hf2_U1f j⟩
  let g3 : Fin L3 → ↑U1f := fun j => ⟨f3 j, hf3_U1f j⟩
  have hno_G1 : ¬ (cycleGraph (L2 - 2) ⊑ G1) := by
    intro ⟨c⟩; apply hno_L2m2
    refine ⟨⟨⟨fun x => ⟨(c x).val, fun ⟨i, hi⟩ => ?_⟩, fun hadj => c.toHom.map_rel' hadj⟩, ?_⟩⟩
    · exact (Finset.mem_filter.mp (c x).2).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    · intro a b hab; exact c.injective (Subtype.ext (congrArg (Subtype.val : ↑U1 → Fin m) hab))
  -- 1. Intra-cycle bounds (Theorem D1)
  have hD1 : 3 * ord V1 V1 ≤ L1 * L1 + L1 + 6 := by
    rw [hord_emb]; exact thm_d1_chord_bound hL1_odd (by omega) f1 (fun _ => Set.mem_univ _) hf1_adj hno_L1m2
  have hD2 : 3 * ord V2 V2 ≤ L2 * L2 + L2 + 6 := by
    rw [hord_emb]; exact thm_d1_chord_bound hL2_odd (by omega) f2 hf2_U1 hf2_adj hno_L2m2
  have hD3 : 3 * ord V3 V3 ≤ L3 * L3 + L3 + 6 := by
    rw [hord_emb]; exact thm_d1_chord_bound hL3_odd (by omega) f3 hf3_U2 hf3_adj hno_L3m2
  -- 2. Universal 4-clique O-O bounds (`4 * o_ij <= L_i * L_j`)
  have h12Q : 4 * ord V1 V2 ≤ L1 * L2 := by
    rw [hord_emb]
    exact OddSharpOO.four_clique_oo_bound (by omega) hL12 (by omega) hL1_odd hL2_odd
      f1.injective f2.injective hdisj12 hf1_adj hf2_adj hno_L1m2_top
  have h13Q : 4 * ord V1 V3 ≤ L1 * L3 := by
    rw [hord_emb]
    exact OddSharpOO.four_clique_oo_bound (by omega) (le_trans hL12 hL23) (by omega) hL1_odd hL3_odd
      f1.injective f3.injective hdisj13 hf1_adj hf3_adj hno_L1m2_top
  have h23Q : 4 * ord V2 V3 ≤ L2 * L3 := by
    rw [hord_emb]
    exact @OddSharpOO.four_clique_oo_bound (↑U1f) _ G1 _ L2 L3 hne2 hne3
      (by omega) hL23 (by omega) hL2_odd hL3_odd g2 g3
      (fun a b h => f2.injective (congrArg Subtype.val h))
      (fun a b h => f3.injective (congrArg Subtype.val h))
      (fun i j h => hdisj23 i j (congrArg Subtype.val h))
      (fun j => hf2_adj j) (fun j => hf3_adj j) hno_G1
  -- 3. Equal-length O-O bounds (`o_ij <= 4 * L_j`)
  have h12E0 : L2 = L1 → ord V1 V2 ≤ 4 * L2 := by
    intro heq; rw [hord_emb]
    exact equal_oo_bound_eq (by omega) hL1_odd heq f1.injective f2.injective hdisj12 hf1_adj hf2_adj hno_L1m2_top
  have h13E0 : L3 = L1 → ord V1 V3 ≤ 4 * L3 := by
    intro heq; rw [hord_emb]
    exact equal_oo_bound_eq (by omega) hL1_odd heq f1.injective f3.injective hdisj13 hf1_adj hf3_adj hno_L1m2_top
  have h23E0 : L3 = L2 → ord V2 V3 ≤ 4 * L3 := by
    intro heq; rw [hord_emb]
    exact @equal_oo_bound_eq (↑U1f) _ G1 _ L2 L3 hne2 hne3 (by omega) hL2_odd heq g2 g3
      (fun a b h => f2.injective (congrArg Subtype.val h))
      (fun a b h => f3.injective (congrArg Subtype.val h))
      (fun i j h => hdisj23 i j (congrArg Subtype.val h))
      (fun j => hf2_adj j) (fun j => hf3_adj j) hno_G1
  -- 4. Gap-2 O-O bounds (`o_ij <= 12 * L_j`)
  have h12E2 : L2 = L1 + 2 → ord V1 V2 ≤ 12 * L2 := by
    intro heq; rw [hord_emb]
    exact gap2_oo_bound_eq (by omega) hL1_odd heq f1.injective f2.injective hdisj12 hf1_adj hf2_adj hno_L1m2_top
  have h13E2 : L3 = L1 + 2 → ord V1 V3 ≤ 12 * L3 := by
    intro heq; rw [hord_emb]
    exact gap2_oo_bound_eq (by omega) hL1_odd heq f1.injective f3.injective hdisj13 hf1_adj hf3_adj hno_L1m2_top
  have h23E2 : L3 = L2 + 2 → ord V2 V3 ≤ 12 * L3 := by
    intro heq; rw [hord_emb]
    exact @gap2_oo_bound_eq (↑U1f) _ G1 _ L2 L3 hne2 hne3 (by omega) hL2_odd heq g2 g3
      (fun a b h => f2.injective (congrArg Subtype.val h))
      (fun a b h => f3.injective (congrArg Subtype.val h))
      (fun i j h => hdisj23 i j (congrArg Subtype.val h))
      (fun j => hf2_adj j) (fun j => hf3_adj j) hno_G1
  -- 5. External R-to-O_i bounds (Theorem C1 + external_deg_bound on ALL 3 cycles!)
  have hR1C : 8 * ord VR V1 ≤ VR.card * (3 * L1 + 25) + L1 := by
    rw [hord_VR_emb]; rcases hL1_odd with ⟨a, ha⟩
    exact sum_ext_deg_c1 (k := k) (d := L1 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f1 (fun _ => Set.mem_univ _) hf1_adj hno_U0 VR (fun _ _ => Set.mem_univ _) hVR_out1
  have hR2C : 8 * ord VR V2 ≤ VR.card * (3 * L2 + 25) + L2 := by
    rw [hord_VR_emb]; rcases hL2_odd with ⟨a, ha⟩
    exact sum_ext_deg_c1 (k := k) (d := L2 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f2 hf2_U1 hf2_adj hno_U1 VR hVR_U1 hVR_out2
  have hR3C : 8 * ord VR V3 ≤ VR.card * (3 * L3 + 25) + L3 := by
    rw [hord_VR_emb]; rcases hL3_odd with ⟨a, ha⟩
    exact sum_ext_deg_c1 (k := k) (d := L3 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f3 hf3_U2 hf3_adj hno_U2 VR hVR_U2 hVR_out3
  have hR1E : (L1 - (2 * k + 1) + 6) * ord VR V1 ≤ VR.card * (4 * L1) := by
    rw [hord_VR_emb]; rcases hL1_odd with ⟨a, ha⟩
    exact sum_ext_deg_div (k := k) (d := L1 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f1 (fun _ => Set.mem_univ _) hf1_adj hno_U0 VR (fun _ _ => Set.mem_univ _) hVR_out1
  have hR2E : (L2 - (2 * k + 1) + 6) * ord VR V2 ≤ VR.card * (4 * L2) := by
    rw [hord_VR_emb]; rcases hL2_odd with ⟨a, ha⟩
    exact sum_ext_deg_div (k := k) (d := L2 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f2 hf2_U1 hf2_adj hno_U1 VR hVR_U1 hVR_out2
  have hR3E : (L3 - (2 * k + 1) + 6) * ord VR V3 ≤ VR.card * (4 * L3) := by
    rw [hord_VR_emb]; rcases hL3_odd with ⟨a, ha⟩
    exact sum_ext_deg_div (k := k) (d := L3 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f3 hf3_U2 hf3_adj hno_U2 VR hVR_U2 hVR_out3
  -- 6. Trivial bound on R
  have hRR : ord VR VR ≤ VR.card * (VR.card - 1) := by
    have hsub : (VR ×ˢ VR).filter (fun p => G.Adj p.1 p.2) ⊆ (VR ×ˢ VR).filter (fun p => p.1 ≠ p.2) := by
      intro p hp; simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, fun h => G.loopless.irrefl p.2 (by have h' := hp.2; rwa [h] at h')⟩
    have hdiag : ((VR ×ˢ VR).filter (fun p => p.1 = p.2)).card = VR.card := by
      symm; refine Finset.card_bij (fun v _ => (v, v)) ?_ ?_ ?_
      · intro v hv; simp [hv]
      · intro a _ b _ h; exact congrArg Prod.fst h
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
    have hsp := Finset.card_filter_add_card_filter_not (s := VR ×ˢ VR) (p := fun p : Fin m × Fin m => p.1 = p.2)
    rw [Finset.card_product, hdiag] at hsp
    change VR.card + ((VR ×ˢ VR).filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).card = VR.card * VR.card at hsp
    have hle := Finset.card_le_card hsub
    have hmul : VR.card * (VR.card - 1) + VR.card = VR.card * VR.card := by
      cases hc : VR.card with
      | zero => simp
      | succ t => simp; ring
    dsimp only [ord]; omega
  -- 7. Dispatch to r3_small_nat_to_int!
  have hpart := ordered_adj_partition4 G V1 V2 V3 VR hd12 hd13 hd1R hd23 hd2R hd3R hcov
  change 2 * G.edgeFinset.card =
    ord V1 V1 + ord V2 V2 + ord V3 V3 + ord VR VR +
    2 * (ord V1 V2 + ord V1 V3 + ord V2 V3 + ord VR V1 + ord VR V2 + ord VR V3) at hpart
  exact r3_small_nat_to_int n m k L1 L2 L3 VR.card G.edgeFinset.card
    (ord V1 V1) (ord V2 V2) (ord V3 V3) (ord VR VR)
    (ord V1 V2) (ord V1 V3) (ord V2 V3) (ord VR V1) (ord VR V2) (ord VR V3)
    hnk hk_lo hk_hi hm_hi hL1_ge hL12 hL23 hL1_odd hL2_odd hL3_odd hcard_sum hpart
    hD1 hD2 hD3 hRR h12Q h13Q h23Q h12E0 h13E0 h23E0 h12E2 h13E2 h23E2
    hR1C hR2C hR3C hR1E hR2E hR3E
