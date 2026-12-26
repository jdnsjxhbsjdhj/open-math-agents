import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2.R1.H3` (Regime `2B-SubA` for `11 <= n <= 23` odd)
-/

namespace OddP2D6D8

open SimpleGraph Finset

private def b2n (b : Bool) : ℕ := if b then 1 else 0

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


lemma single_detour_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L n : ℕ} [NeZero L] (hL : 5 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph n ⊑ G.induce U))
    {v : V} (hvU : v ∈ U) (hv_out : ∀ j, f j ≠ v)
    (x : Fin L) (s : ℕ) (hs_lo : 2 ≤ s) (hs_hi : s ≤ L - 1)
    (h1 : G.Adj v (f x))
    (h2 : G.Adj v (f (x + ⟨s % L, Nat.mod_lt _ (NeZero.pos L)⟩)))
    (hn : n = L - s + 2 := by omega) : False := by
  have h2' : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    convert h2 using 2; apply Fin.ext; simp [Fin.val_add]
  have hc := single_vertex_detour_cycle hL f hmem hadj v hvU hv_out x s hs_lo hs_hi h1 h2'
  exact hno (hn ▸ hc)

lemma p2_detour_cycle_neg {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L n : ℕ} [NeZero L] (hL : 9 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph n ⊑ G.induce U))
    {u w v : V} (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v)
    (x : Fin L) (s : ℕ) (hs_lo : 2 ≤ s) (hs_hi : s ≤ L - 1)
    (h1 : G.Adj u (f x))
    (h2 : G.Adj v (f (x + ⟨s % L, Nat.mod_lt _ (NeZero.pos L)⟩)))
    (hn : n = L - s + 4 := by omega) : False := by
  have h2' : G.Adj v (f ⟨(x.val + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by
    convert h2 using 2; apply Fin.ext; simp [Fin.val_add]
  have hc := p2_detour_cycle hL f hmem hadj u w v huU hwU hvU huv huw hwv hu_out hw_out hv_out hadj_uw hadj_wv x s hs_lo hs_hi h1 h2'
  exact hno (hn ▸ hc)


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

private lemma p2d6StepCheck_ok : p2d6StepCheck = true := by decide +kernel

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
private lemma p2d8StepCheck_ok : p2d8StepCheck = true := by decide +kernel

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


end OddP2D6D8

/-!
# Sharp `P_2 (d >= 4)` Odd-Parity Automaton + `P_2 + P_4 (d = 2)` Automaton + Cauchy-Schwarz Peeling
-/

namespace OddP2P4

open SimpleGraph Finset

private def b2n (b : Bool) : ℕ := if b then 1 else 0
private lemma b2n_true : b2n true = 1 := rfl
private lemma b2n_false : b2n false = 0 := rfl

private lemma dbl_bijective {L : ℕ} [NeZero L] (hodd : Odd L) :
    Function.Bijective (fun t : Fin L => t + t) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y hxy
  have hval : (2 * x.val) % L = (2 * y.val) % L := by
    have h1 := congrArg Fin.val hxy
    simp only [Fin.val_add] at h1
    simpa [two_mul] using h1
  rcases hodd with ⟨m, rfl⟩
  have hxlt := x.isLt; have hylt := y.isLt
  have hmod : ∀ n : ℕ, n < 2 * (2 * m + 1) → n % (2 * m + 1) = if n < 2 * m + 1 then n else n - (2 * m + 1) := fun n hn => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod (2 * x.val) (by omega), hmod (2 * y.val) (by omega)] at hval
  split_ifs at hval <;> exact Fin.ext (by omega)

private lemma fin_add_nat {L : ℕ} [NeZero L] (a b : ℕ) (h : a + b < L) :
    (Fin.ofNat L a : Fin L) + Fin.ofNat L b = Fin.ofNat L (a + b) := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : a < L),
    Nat.mod_eq_of_lt (by omega : b < L), Nat.mod_eq_of_lt h]

private lemma fin_dbl_add {L : ℕ} [NeZero L] (t : Fin L) (r : ℕ) (h2r : 2 * r < L) :
    (t + Fin.ofNat L r) + (t + Fin.ofNat L r) = (t + t) + ⟨(2 * r) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : r < L), Nat.mod_eq_of_lt h2r]
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega

private lemma not_bnot_and {p q : Prop} [Decidable p] [Decidable q]
    (h : ¬ (!(decide p && decide q)) = true) : p ∧ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] at h
  exact ⟨hp, hq⟩

/-- `P_4` detour cycle of length `L + 6 - r` when `u ~ f(i)` and `v ~ f(i + r)` (`r = 8` or `r = 10`). -/
private lemma p4_detour_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 15 ≤ L) (r : ℕ) (hr_lo : 8 ≤ r) (hr_hi : r + 2 ≤ L)
    (f : Fin L ↪ V) (hfU : ∀ j, f j ∈ U) (hcyc : ∀ j : Fin L, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L + 6 - r) ⊑ G.induce U))
    {u w1 w2 w3 v : V}
    (huU : u ∈ U) (hw1U : w1 ∈ U) (hw2U : w2 ∈ U) (hw3U : w3 ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu3 : u ≠ w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h1v : w1 ≠ v)
    (h23 : w2 ≠ w3) (h2v : w2 ≠ v) (h3v : w3 ≠ v)
    (huO : ∀ j, f j ≠ u) (hw1O : ∀ j, f j ≠ w1) (hw2O : ∀ j, f j ≠ w2)
    (hw3O : ∀ j, f j ≠ w3) (hvO : ∀ j, f j ≠ v)
    (he1 : G.Adj u w1) (he2 : G.Adj w1 w2) (he3 : G.Adj w2 w3) (he4 : G.Adj w3 v)
    (i : Fin L) (hui : G.Adj u (f i)) (hvj : G.Adj v (f (i + ⟨r % L, Nat.mod_lt r (NeZero.pos L)⟩))) :
    False := by
  let N := L + 6 - r
  haveI : NeZero N := ⟨by omega⟩
  let g : Fin N → U := fun t =>
    if h1 : t.val ≤ L - r then
      ⟨f (i + ⟨(r + t.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩), hfU _⟩
    else if t.val = L - r + 1 then ⟨u, huU⟩
    else if t.val = L - r + 2 then ⟨w1, hw1U⟩
    else if t.val = L - r + 3 then ⟨w2, hw2U⟩
    else if t.val = L - r + 4 then ⟨w3, hw3U⟩
    else ⟨v, hvU⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    dsimp only [g] at hval
    by_cases ha : a.val ≤ L - r <;> by_cases hb : b.val ≤ L - r
    · rw [dif_pos ha, dif_pos hb] at hval
      have heq := f.injective hval
      have hsub : (⟨(r + a.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) =
          ⟨(r + b.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := add_left_cancel heq
      have hv := congrArg Fin.val hsub; dsimp only at hv
      by_cases haL : a.val = L - r <;> by_cases hbL : b.val = L - r
      · exact Fin.ext (by omega)
      · rw [show r + a.val = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : r + b.val < L)] at hv; omega
      · rw [show r + b.val = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : r + a.val < L)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : r + a.val < L), Nat.mod_eq_of_lt (by omega : r + b.val < L)] at hv
        exact Fin.ext (by omega)
    · rw [dif_pos ha, dif_neg hb] at hval
      split_ifs at hval
      · exact False.elim (huO _ hval)
      · exact False.elim (hw1O _ hval)
      · exact False.elim (hw2O _ hval)
      · exact False.elim (hw3O _ hval)
      · exact False.elim (hvO _ hval)
    · rw [dif_neg ha, dif_pos hb] at hval
      split_ifs at hval
      · exact False.elim (huO _ hval.symm)
      · exact False.elim (hw1O _ hval.symm)
      · exact False.elim (hw2O _ hval.symm)
      · exact False.elim (hw3O _ hval.symm)
      · exact False.elim (hvO _ hval.symm)
    · rw [dif_neg ha, dif_neg hb] at hval
      have ha_r : a.val = L - r + 1 ∨ a.val = L - r + 2 ∨ a.val = L - r + 3 ∨ a.val = L - r + 4 ∨ a.val = L - r + 5 := by omega
      have hb_r : b.val = L - r + 1 ∨ b.val = L - r + 2 ∨ b.val = L - r + 3 ∨ b.val = L - r + 4 ∨ b.val = L - r + 5 := by omega
      rcases ha_r with ha1 | ha1 | ha1 | ha1 | ha1 <;> rcases hb_r with hb1 | hb1 | hb1 | hb1 | hb1
      all_goals try (exact Fin.ext (by omega))
      all_goals simp only [ha1, hb1, show ¬ (L - r + 1 = L - r + 2) by omega, show ¬ (L - r + 1 = L - r + 3) by omega,
        show ¬ (L - r + 1 = L - r + 4) by omega, show ¬ (L - r + 1 = L - r + 5) by omega,
        show ¬ (L - r + 2 = L - r + 1) by omega, show ¬ (L - r + 2 = L - r + 3) by omega,
        show ¬ (L - r + 2 = L - r + 4) by omega, show ¬ (L - r + 2 = L - r + 5) by omega,
        show ¬ (L - r + 3 = L - r + 1) by omega, show ¬ (L - r + 3 = L - r + 2) by omega,
        show ¬ (L - r + 3 = L - r + 4) by omega, show ¬ (L - r + 3 = L - r + 5) by omega,
        show ¬ (L - r + 4 = L - r + 1) by omega, show ¬ (L - r + 4 = L - r + 2) by omega,
        show ¬ (L - r + 4 = L - r + 3) by omega, show ¬ (L - r + 4 = L - r + 5) by omega,
        show ¬ (L - r + 5 = L - r + 1) by omega, show ¬ (L - r + 5 = L - r + 2) by omega,
        show ¬ (L - r + 5 = L - r + 3) by omega, show ¬ (L - r + 5 = L - r + 4) by omega,
        ↓reduceIte] at hval
      all_goals first
        | exact False.elim (hu1 hval) | exact False.elim (hu1 hval.symm)
        | exact False.elim (hu2 hval) | exact False.elim (hu2 hval.symm)
        | exact False.elim (hu3 hval) | exact False.elim (hu3 hval.symm)
        | exact False.elim (huv hval) | exact False.elim (huv hval.symm)
        | exact False.elim (h12 hval) | exact False.elim (h12 hval.symm)
        | exact False.elim (h13 hval) | exact False.elim (h13 hval.symm)
        | exact False.elim (h1v hval) | exact False.elim (h1v hval.symm)
        | exact False.elim (h23 hval) | exact False.elim (h23 hval.symm)
        | exact False.elim (h2v hval) | exact False.elim (h2v hval.symm)
        | exact False.elim (h3v hval) | exact False.elim (h3v hval.symm)
  have hadj : ∀ t : Fin N, (G.induce U).Adj (g t) (g (t + 1)) := by
    intro t
    change G.Adj (g t).val (g (t + 1)).val
    have htv := t.isLt
    have h1N : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < N)
    by_cases h1 : t.val < L - r
    · have ht1 : (t + 1).val = t.val + 1 := by
        rw [Fin.val_add, h1N]; exact Nat.mod_eq_of_lt (by omega)
      dsimp only [g]; rw [dif_pos (by omega), dif_pos (by omega)]
      have hidx : i + ⟨(r + (t + 1).val) % L, Nat.mod_lt _ (NeZero.pos L)⟩ =
          (i + ⟨(r + t.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩) + 1 := by
        have h1L : (1 : Fin L).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < L)
        rw [ht1]; apply Fin.ext; rw [Fin.val_add, Fin.val_add, Fin.val_add]; dsimp only; rw [h1L]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1
      rw [hidx]; exact hcyc _
    · have ht_cases : t.val = L - r ∨ t.val = L - r + 1 ∨ t.val = L - r + 2 ∨ t.val = L - r + 3 ∨ t.val = L - r + 4 ∨ t.val = L - r + 5 := by omega
      rcases ht_cases with ht8 | ht7 | ht6 | ht5 | ht4 | ht3
      · have ht1 : (t + 1).val = L - r + 1 := by
          rw [Fin.val_add, h1N, ht8]; exact Nat.mod_eq_of_lt (by omega)
        dsimp only [g]; rw [dif_pos (by omega), dif_neg (by omega), if_pos ht1]
        have hidx : i + ⟨(r + t.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩ = i := by
          apply Fin.ext; rw [Fin.val_add]; simp only [ht8]
          rw [show r + (L - r) = L by omega, Nat.mod_self, add_zero, Nat.mod_eq_of_lt i.isLt]
        rw [hidx]; exact G.symm.symm _ _ hui
      · have ht1 : (t + 1).val = L - r + 2 := by
          rw [Fin.val_add, h1N, ht7]; exact Nat.mod_eq_of_lt (by omega)
        dsimp only [g]; rw [dif_neg (by omega), if_pos ht7, dif_neg (by omega), if_neg (by omega), if_pos ht1]
        exact he1
      · have ht1 : (t + 1).val = L - r + 3 := by
          rw [Fin.val_add, h1N, ht6]; exact Nat.mod_eq_of_lt (by omega)
        dsimp only [g]; rw [dif_neg (by omega), if_neg (by omega), if_pos ht6,
          dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ht1]
        exact he2
      · have ht1 : (t + 1).val = L - r + 4 := by
          rw [Fin.val_add, h1N, ht5]; exact Nat.mod_eq_of_lt (by omega)
        dsimp only [g]; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ht5,
          dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ht1]
        exact he3
      · have ht1 : (t + 1).val = L - r + 5 := by
          rw [Fin.val_add, h1N, ht4]; exact Nat.mod_eq_of_lt (by omega)
        dsimp only [g]; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ht4,
          dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact he4
      · have ht1 : (t + 1).val = 0 := by
          rw [Fin.val_add, h1N, ht3]
          rw [show L - r + 5 + 1 = N by omega, Nat.mod_self]
        dsimp only [g]; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          dif_pos (by omega)]
        simp only [ht1, add_zero]; exact hvj
  have hcopy : ∀ (M : ℕ) (hM : 3 ≤ M) (g' : Fin M → ↑U), Function.Injective g' →
      (∀ t : Fin M, (G.induce U).Adj (g' t) (g' (t + ⟨1, by omega⟩))) → cycleGraph M ⊑ G.induce U := by
    intro M hM g' hg' hadj'
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
    have h1eq : (1 : Fin (k + 2)) = ⟨1, by omega⟩ := Fin.ext (by change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega))
    refine ⟨⟨g', fun {a b} hab => ?_⟩, hg'⟩
    rw [cycleGraph_adj] at hab
    rcases hab with h1 | h1
    · have hab_eq : a = b + ⟨1, by omega⟩ := by
        have h2 := eq_add_of_sub_eq h1; rw [add_comm (1 : Fin (k + 2)) b, h1eq] at h2; exact h2
      rw [hab_eq]; exact (G.induce U).symm.symm _ _ (hadj' b)
    · have hba_eq : b = a + ⟨1, by omega⟩ := by
        have h2 := eq_add_of_sub_eq h1; rw [add_comm (1 : Fin (k + 2)) a, h1eq] at h2; exact h2
      rw [hba_eq]; exact hadj' a
  have h1N' : (1 : Fin N) = ⟨1, by omega⟩ := Fin.ext (by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega))
  exact hno (hcopy N (by omega) g hginj (fun t => by rw [← h1N']; exact hadj t))

private lemma p4_detour_no8 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 15 ≤ L)
    (f : Fin L ↪ V) (hfU : ∀ j, f j ∈ U) (hcyc : ∀ j : Fin L, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    {u w1 w2 w3 v : V}
    (huU : u ∈ U) (hw1U : w1 ∈ U) (hw2U : w2 ∈ U) (hw3U : w3 ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu3 : u ≠ w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h1v : w1 ≠ v)
    (h23 : w2 ≠ w3) (h2v : w2 ≠ v) (h3v : w3 ≠ v)
    (huO : ∀ j, f j ≠ u) (hw1O : ∀ j, f j ≠ w1) (hw2O : ∀ j, f j ≠ w2)
    (hw3O : ∀ j, f j ≠ w3) (hvO : ∀ j, f j ≠ v)
    (he1 : G.Adj u w1) (he2 : G.Adj w1 w2) (he3 : G.Adj w2 w3) (he4 : G.Adj w3 v)
    (i : Fin L) (hui : G.Adj u (f i)) (hvj : G.Adj v (f (i + ⟨8 % L, Nat.mod_lt 8 (NeZero.pos L)⟩))) :
    False := by
  have hno' : ¬ (cycleGraph (L + 6 - 8) ⊑ G.induce U) := by rwa [show L + 6 - 8 = L - 2 by omega]
  exact p4_detour_cycle hL 8 (by omega) (by omega) f hfU hcyc hno'
    huU hw1U hw2U hw3U hvU huv hu1 hu2 hu3 h12 h13 h1v h23 h2v h3v huO hw1O hw2O hw3O hvO he1 he2 he3 he4 i hui hvj

private lemma p4_detour_no10 {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 15 ≤ L)
    (f : Fin L ↪ V) (hfU : ∀ j, f j ∈ U) (hcyc : ∀ j : Fin L, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    {u w1 w2 w3 v : V}
    (huU : u ∈ U) (hw1U : w1 ∈ U) (hw2U : w2 ∈ U) (hw3U : w3 ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu3 : u ≠ w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h1v : w1 ≠ v)
    (h23 : w2 ≠ w3) (h2v : w2 ≠ v) (h3v : w3 ≠ v)
    (huO : ∀ j, f j ≠ u) (hw1O : ∀ j, f j ≠ w1) (hw2O : ∀ j, f j ≠ w2)
    (hw3O : ∀ j, f j ≠ w3) (hvO : ∀ j, f j ≠ v)
    (he1 : G.Adj u w1) (he2 : G.Adj w1 w2) (he3 : G.Adj w2 w3) (he4 : G.Adj w3 v)
    (i : Fin L) (hui : G.Adj u (f i)) (hvj : G.Adj v (f (i + ⟨10 % L, Nat.mod_lt 10 (NeZero.pos L)⟩))) :
    False := by
  have hno' : ¬ (cycleGraph (L + 6 - 10) ⊑ G.induce U) := by rwa [show L + 6 - 10 = L - 4 by omega]
  exact p4_detour_cycle hL 10 (by omega) (by omega) f hfU hcyc hno'
    huU hw1U hw2U hw3U hvU huv hu1 hu2 hu3 h12 h13 h1v h23 h2v h3v huO hw1O hw2O hw3O hvO he1 he2 he3 he4 i hui hvj

-- =========================================================================
-- PART 1: P_2 (d >= 4) ODD-PARITY AUTOMATON: 3*(du + dv) + 1 <= 2*L
-- =========================================================================

private def p2d4Pot : Array ℕ := #[
  8, 8, 8, 8, 8, 0, 8, 0, 7, 0, 0, 0, 6, 0, 0, 0,
  8, 6, 8, 6, 8, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  8, 8, 8, 7, 8, 0, 5, 0, 7, 0, 0, 0, 5, 0, 0, 0,
  8, 6, 7, 4, 7, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  8, 8, 8, 7, 6, 0, 5, 0, 6, 0, 0, 0, 3, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  8, 7, 5, 4, 5, 0, 2, 0, 5, 0, 0, 0, 2, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  7, 0, 7, 0, 6, 0, 5, 0, 4, 0, 0, 0, 3, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  6, 0, 5, 0, 3, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private def p2d4Col : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

private def p2d4Valid (s : ℕ) : Bool :=
  let a0 := (s >>> 0) &&& 1; let a1 := (s >>> 1) &&& 1; let a2 := (s >>> 2) &&& 1; let a3 := (s >>> 3) &&& 1
  let b0 := (s >>> 4) &&& 1; let b1 := (s >>> 5) &&& 1; let b2 := (s >>> 6) &&& 1; let b3 := (s >>> 7) &&& 1
  (a0 &&& a2 == 0) && (a1 &&& a3 == 0) && (b0 &&& b2 == 0) && (b1 &&& b3 == 0) &&
  (a0 &&& a3 == 0) && (b0 &&& b3 == 0) && (a0 &&& b3 == 0) && (b0 &&& a3 == 0)

private def p2d4StepCheck : Bool :=
  (List.range 16).all fun hi =>
    (List.range 16).all fun lo =>
      let s := hi * 16 + lo
      if !p2d4Valid s then true
      else
        let a0 := (s >>> 0) &&& 1; let a1 := (s >>> 1) &&& 1; let a2 := (s >>> 2) &&& 1; let a3 := (s >>> 3) &&& 1
        let b0 := (s >>> 4) &&& 1; let b1 := (s >>> 5) &&& 1; let b2 := (s >>> 6) &&& 1; let b3 := (s >>> 7) &&& 1
        let ps := p2d4Pot.getD s 0
        let cs := p2d4Col.getD s 0
        [0, 1].all fun an =>
          [0, 1].all fun bn =>
            let ok := (a2 &&& an == 0) && (a1 &&& an == 0) && (b1 &&& an == 0) && (b0 &&& an == 0) &&
                      (b2 &&& bn == 0) && (b1 &&& bn == 0) && (a1 &&& bn == 0) && (a0 &&& bn == 0)
            if !ok then true
            else
              let ns := a1 + 2 * a2 + 4 * a3 + 8 * an + 16 * b1 + 32 * b2 + 64 * b3 + 128 * bn
              let pns := p2d4Pot.getD ns 0
              let cns := p2d4Col.getD ns 0
              let pen := if cs == cns then 1 else 0
              decide (3 * (an + bn) + pns + pen ≤ 2 + ps)

private lemma b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

private lemma bit4_extract (x0 x1 x2 x3 y0 y1 y2 y3 : Bool) :
    let z := b2n x0 + 2 * b2n x1 + 4 * b2n x2 + 8 * b2n x3 + 16 * b2n y0 + 32 * b2n y1 + 64 * b2n y2 + 128 * b2n y3
    z < 256 ∧
    ((z >>> 0) &&& 1 = b2n x0) ∧ ((z >>> 1) &&& 1 = b2n x1) ∧ ((z >>> 2) &&& 1 = b2n x2) ∧ ((z >>> 3) &&& 1 = b2n x3) ∧
    ((z >>> 4) &&& 1 = b2n y0) ∧ ((z >>> 5) &&& 1 = b2n y1) ∧ ((z >>> 6) &&& 1 = b2n y2) ∧ ((z >>> 7) &&& 1 = b2n y3) := by
  have h0 := b2n_le_one x0; have h1 := b2n_le_one x1; have h2 := b2n_le_one x2; have h3 := b2n_le_one x3
  have h4 := b2n_le_one y0; have h5 := b2n_le_one y1; have h6 := b2n_le_one y2; have h7 := b2n_le_one y3
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma p2d4StepCheck_ok : p2d4StepCheck = true := by decide +kernel

private lemma p2d4_step_ineq (a0 a1 a2 a3 b0 b1 b2 b3 an bn : Bool)
    (ha02 : !(a0 && a2)) (ha13 : !(a1 && a3)) (hb02 : !(b0 && b2)) (hb13 : !(b1 && b3))
    (ha03 : !(a0 && a3)) (hb03 : !(b0 && b3)) (hab03 : !(a0 && b3)) (hba03 : !(b0 && a3))
    (ha2n : !(a2 && an)) (ha1n : !(a1 && an)) (hb1n : !(b1 && an)) (hb0n : !(b0 && an))
    (hb2n : !(b2 && bn)) (hb1bn : !(b1 && bn)) (ha1bn : !(a1 && bn)) (ha0bn : !(a0 && bn)) :
    let s := b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 + 16 * b2n b0 + 32 * b2n b1 + 64 * b2n b2 + 128 * b2n b3
    let ns := b2n a1 + 2 * b2n a2 + 4 * b2n a3 + 8 * b2n an + 16 * b2n b1 + 32 * b2n b2 + 64 * b2n b3 + 128 * b2n bn
    3 * (b2n an + b2n bn) + p2d4Pot.getD ns 0 + (if p2d4Col.getD s 0 == p2d4Col.getD ns 0 then 1 else 0) ≤
      2 + p2d4Pot.getD s 0 := by
  intro s ns
  obtain ⟨hs_lt, h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b⟩ := bit4_extract a0 a1 a2 a3 b0 b1 b2 b3
  have h1 := List.all_eq_true.mp p2d4StepCheck_ok (s / 16) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (s % 16) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hs_div : s / 16 * 16 + s % 16 = s := by omega
  simp only [hs_div] at h2
  have hand : ∀ x y : Bool, (!(x && y)) = true → (b2n x &&& b2n y == 0) = true := by intro x y h; cases x <;> cases y <;> simp [b2n] at h ⊢
  have hval : p2d4Valid s = true := by
    unfold p2d4Valid; dsimp only; rw [h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨hand _ _ ha02, hand _ _ ha13⟩, hand _ _ hb02⟩, hand _ _ hb13⟩, hand _ _ ha03⟩, hand _ _ hb03⟩, hand _ _ hab03⟩, hand _ _ hba03⟩
  rw [hval] at h2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have han_m : b2n an ∈ ([0, 1] : List ℕ) := by cases an <;> simp [b2n]
  have hbn_m : b2n bn ∈ ([0, 1] : List ℕ) := by cases bn <;> simp [b2n]
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 (b2n an) han_m) (b2n bn) hbn_m
  rw [h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b] at h3
  have hok : (((b2n a2 &&& b2n an == 0) && (b2n a1 &&& b2n an == 0) && (b2n b1 &&& b2n an == 0) && (b2n b0 &&& b2n an == 0) &&
              (b2n b2 &&& b2n bn == 0) && (b2n b1 &&& b2n bn == 0) && (b2n a1 &&& b2n bn == 0) && (b2n a0 &&& b2n bn == 0))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨hand _ _ ha2n, hand _ _ ha1n⟩, hand _ _ hb1n⟩, hand _ _ hb0n⟩, hand _ _ hb2n⟩, hand _ _ hb1bn⟩, hand _ _ ha1bn⟩, hand _ _ ha0bn⟩
  rw [hok] at h3; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h3
  exact h3

private lemma odd_walk_same_color {L : ℕ} [NeZero L] (hodd : Odd L) (c : Fin L → ℕ)
    (h01 : ∀ t, c t = 0 ∨ c t = 1) :
    ∃ t : Fin L, c t = c (t + 1) := by
  by_contra h
  push_neg at h
  have hflip : ∀ t : Fin L, c (t + 1) = 1 - c t := by
    intro t; have h1 := h t; rcases h01 t with ht | ht <;> rcases h01 (t + 1) with ht1 | ht1 <;> omega
  have hind : ∀ n : ℕ, c ⟨n % L, Nat.mod_lt n (NeZero.pos L)⟩ = if n % 2 = 0 then c 0 else 1 - c 0 := by
    intro n; induction n with
    | zero => simp [Fin.ext_iff]
    | succ n ih =>
      have hsucc : (⟨(n + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩ : Fin L) = ⟨n % L, Nat.mod_lt _ (NeZero.pos L)⟩ + 1 := by
        apply Fin.ext; rw [Fin.val_add]; simp only [Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
      rw [hsucc, hflip, ih]
      rcases h01 0 with h0 | h0 <;> split_ifs <;> omega
  have hL := hind L
  have hL0 : (⟨L % L, Nat.mod_lt L (NeZero.pos L)⟩ : Fin L) = 0 := by apply Fin.ext; simp
  rw [hL0] at hL
  have hLodd : L % 2 = 1 := Nat.odd_iff.mp hodd
  rw [if_neg (by omega : L % 2 ≠ 0)] at hL
  rcases h01 0 with h0 | h0 <;> omega

private lemma p2d4Col_val_01 : (List.range 16).all (fun hi => (List.range 16).all (fun lo =>
    let v := p2d4Col.getD (hi * 16 + lo) 0; decide (v = 0 ∨ v = 1))) = true := by decide +kernel

/-- **Sharp Odd-Parity `P_2 (d >= 4)` Bound (`3 * (du + dv) + 1 <= 2 * L`):**
For ANY odd `L >= 15` (`C_{L-2}` and `C_{L-4}`-free), any `u ≠ v` joined by a `P_2` outside `C_L`
satisfy `3 * (du + dv) + 1 <= 2 * L` (giving `min <= 8` at `27`, `10` at `33`, `12` at `39`). -/
theorem thm_p2_d4_odd_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 15 ≤ L) (hodd : Odd L)
    (f : Fin L ↪ V) (hfU : ∀ j, f j ∈ U) (hcyc : ∀ j : Fin L, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4 : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (huO : ∀ j, f j ≠ u) (hwO : ∀ j, f j ≠ w) (hvO : ∀ j, f j ≠ v)
    (hadj1 : G.Adj u w) (hadj2 : G.Adj w v) :
    3 * (((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card +
         ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card) + 1 ≤ 2 * L := by
  let a : Fin L → Bool := fun t => decide (G.Adj u (f (t + t)))
  let b : Fin L → Bool := fun t => decide (G.Adj v (f (t + t)))
  have hcard_a : ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card = ∑ t : Fin L, b2n (a t) := by
    rw [Fintype.sum_bijective (fun t : Fin L => t + t) (dbl_bijective hodd) (fun t => b2n (a t)) (fun x => b2n (decide (G.Adj u (f x)))) (fun _ => rfl)]
    rw [Finset.card_filter]; refine Finset.sum_congr rfl (fun x _ => ?_); by_cases h : G.Adj u (f x) <;> simp [b2n, h]
  have hcard_b : ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card = ∑ t : Fin L, b2n (b t) := by
    rw [Fintype.sum_bijective (fun t : Fin L => t + t) (dbl_bijective hodd) (fun t => b2n (b t)) (fun x => b2n (decide (G.Adj v (f x)))) (fun _ => rfl)]
    rw [Finset.card_filter]; refine Finset.sum_congr rfl (fun x _ => ?_); by_cases h : G.Adj v (f x) <;> simp [b2n, h]
  have hno_s : ∀ (x : V) (hxU : x ∈ U) (hxO : ∀ j, f j ≠ x) (r : ℕ) (hr : r = 2 ∨ r = 3),
      ∀ t : Fin L, (!(decide (G.Adj x (f (t + t))) && decide (G.Adj x (f ((t + Fin.ofNat L r) + (t + Fin.ofNat L r)))))) = true := by
    intro x hxU hxO r hr t
    by_contra h
    replace h := not_bnot_and h
    have hidx : (t + Fin.ofNat L r) + (t + Fin.ofNat L r) =
        (t + t) + ⟨(2 * r) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : r < L), Nat.mod_eq_of_lt (by omega : 2 * r < L)]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
    rw [hidx] at h
    rcases hr with rfl | rfl
    · exact OddP2D6D8.single_detour_cycle (by omega) f hfU hcyc hno2 hxU hxO (t + t) 4 (by omega) (by omega) h.1 (by simpa using h.2)
    · exact OddP2D6D8.single_detour_cycle (by omega) f hfU hcyc hno4 hxU hxO (t + t) 6 (by omega) (by omega) h.1 (by simpa using h.2)
  have hno_p2 : ∀ (x y : V) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y) (hxw : x ≠ w) (hwy : w ≠ y)
      (hxO : ∀ j, f j ≠ x) (hyO : ∀ j, f j ≠ y) (hxwA : G.Adj x w) (hwyA : G.Adj w y) (r : ℕ) (hr : r = 3 ∨ r = 4),
      ∀ t : Fin L, (!(decide (G.Adj x (f (t + t))) && decide (G.Adj y (f ((t + Fin.ofNat L r) + (t + Fin.ofNat L r)))))) = true := by
    intro x y hxU hyU hxy hxw hwy hxO hyO hxwA hwyA r hr t
    by_contra h
    replace h := not_bnot_and h
    have hidx : (t + Fin.ofNat L r) + (t + Fin.ofNat L r) =
        (t + t) + ⟨(2 * r) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : r < L), Nat.mod_eq_of_lt (by omega : 2 * r < L)]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
    rw [hidx] at h
    rcases hr with rfl | rfl
    · exact OddP2D6D8.p2_detour_cycle_neg (by omega) f hfU hcyc hno2 hxU hwU hyU hxy hxw hwy hxO hwO hyO hxwA hwyA (t + t) 6 (by omega) (by omega) h.1 (by simpa using h.2)
    · exact OddP2D6D8.p2_detour_cycle_neg (by omega) f hfU hcyc hno4 hxU hwU hyU hxy hxw hwy hxO hwO hyO hxwA hwyA (t + t) 8 (by omega) (by omega) h.1 (by simpa using h.2)
  let st : Fin L → ℕ := fun t =>
    b2n (a t) + 2 * b2n (a (t + 1)) + 4 * b2n (a (t + 2)) + 8 * b2n (a (t + 3)) +
    16 * b2n (b t) + 32 * b2n (b (t + 1)) + 64 * b2n (b (t + 2)) + 128 * b2n (b (t + 3))
  have hstep : ∀ t : Fin L,
      3 * (b2n (a (t + 4)) + b2n (b (t + 4))) + p2d4Pot.getD (st (t + 1)) 0 +
        (if p2d4Col.getD (st t) 0 == p2d4Col.getD (st (t + 1)) 0 then 1 else 0) ≤
      2 + p2d4Pot.getD (st t) 0 := by
    intro t
    have h11 : (1 : Fin L) + 1 = 2 := fin_add_nat 1 1 (by omega)
    have h12 : (1 : Fin L) + 2 = 3 := fin_add_nat 1 2 (by omega)
    have h13 : (1 : Fin L) + 3 = 4 := fin_add_nat 1 3 (by omega)
    have h22 : (2 : Fin L) + 2 = 4 := fin_add_nat 2 2 (by omega)
    have hst1 : st (t + 1) =
        b2n (a (t + 1)) + 2 * b2n (a (t + 2)) + 4 * b2n (a (t + 3)) + 8 * b2n (a (t + 4)) +
        16 * b2n (b (t + 1)) + 32 * b2n (b (t + 2)) + 64 * b2n (b (t + 3)) + 128 * b2n (b (t + 4)) := by
      dsimp only [st]; simp only [add_assoc, h11, h12, h13]
    rw [hst1]
    have ha2 : ∀ s : Fin L, (!(a s && a (s + 2))) = true := fun s => hno_s u huU huO 2 (Or.inl rfl) s
    have hb2 : ∀ s : Fin L, (!(b s && b (s + 2))) = true := fun s => hno_s v hvU hvO 2 (Or.inl rfl) s
    have ha3 : ∀ s : Fin L, (!(a s && a (s + 3))) = true := fun s => hno_s u huU huO 3 (Or.inr rfl) s
    have hb3 : ∀ s : Fin L, (!(b s && b (s + 3))) = true := fun s => hno_s v hvU hvO 3 (Or.inr rfl) s
    have hab3 : ∀ s : Fin L, (!(a s && b (s + 3))) = true := fun s => hno_p2 u v huU hvU huv huw hwv huO hvO hadj1 hadj2 3 (Or.inl rfl) s
    have hba3 : ∀ s : Fin L, (!(b s && a (s + 3))) = true := fun s => hno_p2 v u hvU huU huv.symm hwv.symm huw.symm hvO huO (G.symm.symm _ _ hadj2) (G.symm.symm _ _ hadj1) 3 (Or.inl rfl) s
    have hab4 : ∀ s : Fin L, (!(a s && b (s + 4))) = true := fun s => hno_p2 u v huU hvU huv huw hwv huO hvO hadj1 hadj2 4 (Or.inr rfl) s
    have hba4 : ∀ s : Fin L, (!(b s && a (s + 4))) = true := fun s => hno_p2 v u hvU huU huv.symm hwv.symm huw.symm hvO huO (G.symm.symm _ _ hadj2) (G.symm.symm _ _ hadj1) 4 (Or.inr rfl) s
    refine p2d4_step_ineq (a t) (a (t + 1)) (a (t + 2)) (a (t + 3)) (b t) (b (t + 1)) (b (t + 2)) (b (t + 3)) (a (t + 4)) (b (t + 4))
      (ha2 t) (by simpa only [add_assoc, h12] using ha2 (t + 1))
      (hb2 t) (by simpa only [add_assoc, h12] using hb2 (t + 1))
      (ha3 t) (hb3 t) (hab3 t) (hba3 t)
      (by simpa only [add_assoc, h22] using ha2 (t + 2))
      (by simpa only [add_assoc, h13] using ha3 (t + 1))
      (by simpa only [add_assoc, h13] using hba3 (t + 1))
      (hba4 t)
      (by simpa only [add_assoc, h22] using hb2 (t + 2))
      (by simpa only [add_assoc, h13] using hb3 (t + 1))
      (by simpa only [add_assoc, h13] using hab3 (t + 1))
      (hab4 t)
  have hcol01 : ∀ t : Fin L, p2d4Col.getD (st t) 0 = 0 ∨ p2d4Col.getD (st t) 0 = 1 := by
    intro t
    have hlt : st t < 256 := (bit4_extract (a t) (a (t + 1)) (a (t + 2)) (a (t + 3)) (b t) (b (t + 1)) (b (t + 2)) (b (t + 3))).1
    have h1 := List.all_eq_true.mp p2d4Col_val_01 (st t / 16) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (st t % 16) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    dsimp only at h2; rw [show st t / 16 * 16 + st t % 16 = st t by omega, decide_eq_true_eq] at h2; exact h2
  obtain ⟨t0, ht0⟩ := odd_walk_same_color hodd (fun t => p2d4Col.getD (st t) 0) hcol01
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun t _ => hstep t)
  have hpen_ge1 : 1 ≤ ∑ t : Fin L, (if p2d4Col.getD (st t) 0 == p2d4Col.getD (st (t + 1)) 0 then 1 else 0) := by
    calc 1 = (if p2d4Col.getD (st t0) 0 == p2d4Col.getD (st (t0 + 1)) 0 then 1 else 0) := by simp [ht0]
      _ ≤ ∑ t : Fin L, (if p2d4Col.getD (st t) 0 == p2d4Col.getD (st (t + 1)) 0 then 1 else 0) :=
          Finset.single_le_sum (f := fun t : Fin L => if p2d4Col.getD (st t) 0 == p2d4Col.getD (st (t + 1)) 0 then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t0)
  have hpot_eq : ∑ t : Fin L, p2d4Pot.getD (st (t + 1)) 0 = ∑ t : Fin L, p2d4Pot.getD (st t) 0 :=
    Fintype.sum_bijective (fun t : Fin L => t + 1) (Equiv.addRight (1 : Fin L)).bijective _ _ (fun _ => rfl)
  have ha_eq : ∑ t : Fin L, b2n (a (t + 4)) = ∑ t : Fin L, b2n (a t) :=
    Fintype.sum_bijective (fun t : Fin L => t + 4) (Equiv.addRight (4 : Fin L)).bijective _ _ (fun _ => rfl)
  have hb_eq : ∑ t : Fin L, b2n (b (t + 4)) = ∑ t : Fin L, b2n (b t) :=
    Fintype.sum_bijective (fun t : Fin L => t + 4) (Equiv.addRight (4 : Fin L)).bijective _ _ (fun _ => rfl)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [hpot_eq, ha_eq, hb_eq] at hsum
  rw [hcard_a, hcard_b]; omega

-- =========================================================================
-- PART 2: P_2 + P_4 (d = 2) AUTOMATON: 7*(du + dv) <= 5*L + EXACT {23, 27, 29, 31}
-- =========================================================================

private def p2p4Pot : Array ℕ := #[
  18, 18, 18, 18, 18, 0, 18, 0, 16, 16, 0, 0, 14, 0, 0, 0,
  18, 15, 18, 15, 18, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  18, 18, 18, 17, 18, 0, 12, 0, 16, 13, 0, 0, 12, 0, 0, 0,
  18, 15, 17, 10, 15, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  18, 18, 18, 15, 14, 0, 12, 0, 14, 14, 0, 0, 7, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  18, 17, 12, 10, 12, 0, 5, 0, 12, 10, 0, 0, 5, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  16, 0, 16, 0, 14, 0, 12, 0, 9, 0, 0, 0, 7, 0, 0, 0,
  16, 0, 13, 0, 14, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  14, 0, 12, 0, 7, 0, 5, 0, 7, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

private def p2p4Valid (s : ℕ) : Bool :=
  let a0 := (s >>> 0) &&& 1; let a1 := (s >>> 1) &&& 1; let a2 := (s >>> 2) &&& 1; let a3 := (s >>> 3) &&& 1
  let b0 := (s >>> 4) &&& 1; let b1 := (s >>> 5) &&& 1; let b2 := (s >>> 6) &&& 1; let b3 := (s >>> 7) &&& 1
  (a0 &&& a2 == 0) && (a1 &&& a3 == 0) && (b0 &&& b2 == 0) && (b1 &&& b3 == 0) &&
  (a0 &&& b3 == 0) && (b0 &&& a3 == 0)

private def p2p4StepCheck : Bool :=
  (List.range 16).all fun hi =>
    (List.range 16).all fun lo =>
      let s := hi * 16 + lo
      if !p2p4Valid s then true
      else
        let a0 := (s >>> 0) &&& 1; let a1 := (s >>> 1) &&& 1; let a2 := (s >>> 2) &&& 1; let a3 := (s >>> 3) &&& 1
        let b0 := (s >>> 4) &&& 1; let b1 := (s >>> 5) &&& 1; let b2 := (s >>> 6) &&& 1; let b3 := (s >>> 7) &&& 1
        let ps := p2p4Pot.getD s 0
        [0, 1].all fun an =>
          [0, 1].all fun bn =>
            let ok := (a2 &&& an == 0) && (b1 &&& an == 0) && (b0 &&& an == 0) &&
                      (b2 &&& bn == 0) && (a1 &&& bn == 0) && (a0 &&& bn == 0)
            if !ok then true
            else
              let ns := a1 + 2 * a2 + 4 * a3 + 8 * an + 16 * b1 + 32 * b2 + 64 * b3 + 128 * bn
              decide (7 * (an + bn) + p2p4Pot.getD ns 0 ≤ 5 + ps)

private lemma p2p4StepCheck_ok : p2p4StepCheck = true := by decide +kernel

private lemma p2p4_step_ineq (a0 a1 a2 a3 b0 b1 b2 b3 an bn : Bool)
    (ha02 : !(a0 && a2)) (ha13 : !(a1 && a3)) (hb02 : !(b0 && b2)) (hb13 : !(b1 && b3))
    (hab03 : !(a0 && b3)) (hba03 : !(b0 && a3))
    (ha2n : !(a2 && an)) (hb1n : !(b1 && an)) (hb0n : !(b0 && an))
    (hb2n : !(b2 && bn)) (ha1bn : !(a1 && bn)) (ha0bn : !(a0 && bn)) :
    let s := b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 + 16 * b2n b0 + 32 * b2n b1 + 64 * b2n b2 + 128 * b2n b3
    let ns := b2n a1 + 2 * b2n a2 + 4 * b2n a3 + 8 * b2n an + 16 * b2n b1 + 32 * b2n b2 + 64 * b2n b3 + 128 * b2n bn
    7 * (b2n an + b2n bn) + p2p4Pot.getD ns 0 ≤ 5 + p2p4Pot.getD s 0 := by
  intro s ns
  obtain ⟨hs_lt, h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b⟩ := bit4_extract a0 a1 a2 a3 b0 b1 b2 b3
  have h1 := List.all_eq_true.mp p2p4StepCheck_ok (s / 16) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (s % 16) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hs_div : s / 16 * 16 + s % 16 = s := by omega
  simp only [hs_div] at h2
  have hand : ∀ x y : Bool, (!(x && y)) = true → (b2n x &&& b2n y == 0) = true := by intro x y h; cases x <;> cases y <;> simp [b2n] at h ⊢
  have hval : p2p4Valid s = true := by
    unfold p2p4Valid; dsimp only; rw [h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hand _ _ ha02, hand _ _ ha13⟩, hand _ _ hb02⟩, hand _ _ hb13⟩, hand _ _ hab03⟩, hand _ _ hba03⟩
  rw [hval] at h2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have han_m : b2n an ∈ ([0, 1] : List ℕ) := by cases an <;> simp [b2n]
  have hbn_m : b2n bn ∈ ([0, 1] : List ℕ) := by cases bn <;> simp [b2n]
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 (b2n an) han_m) (b2n bn) hbn_m
  rw [h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b] at h3
  have hok : (((b2n a2 &&& b2n an == 0) && (b2n b1 &&& b2n an == 0) && (b2n b0 &&& b2n an == 0) &&
              (b2n b2 &&& b2n bn == 0) && (b2n a1 &&& b2n bn == 0) && (b2n a0 &&& b2n bn == 0))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hand _ _ ha2n, hand _ _ hb1n⟩, hand _ _ hb0n⟩, hand _ _ hb2n⟩, hand _ _ ha1bn⟩, hand _ _ ha0bn⟩
  rw [hok] at h3; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h3
  exact h3

private def p2p4IdxOf256 : Array ℕ := #[
  0, 1, 2, 3, 4, 0, 5, 0, 6, 7, 0, 0, 8, 0, 0, 0,
  9, 10, 11, 12, 13, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  15, 16, 17, 18, 19, 0, 20, 0, 21, 22, 0, 0, 23, 0, 0, 0,
  24, 25, 26, 27, 28, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  30, 31, 32, 33, 34, 0, 35, 0, 36, 37, 0, 0, 38, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  39, 40, 41, 42, 43, 0, 44, 0, 45, 46, 0, 0, 47, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  48, 0, 49, 0, 50, 0, 51, 0, 52, 0, 0, 0, 53, 0, 0, 0,
  54, 0, 55, 0, 56, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  58, 0, 59, 0, 60, 0, 61, 0, 62, 0, 0, 0, 63, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private def p2p4InEdges : Array (List (ℕ × ℕ)) := #[
  [(0, 0), (1, 0), (9, 0), (10, 0)],
  [(2, 0), (3, 0), (11, 0), (12, 0)],
  [(4, 0), (13, 0)],
  [(5, 0), (14, 0)],
  [(6, 0), (7, 0)],
  [(8, 0)],
  [(0, 1), (1, 1)],
  [(2, 1), (3, 1)],
  [(6, 1), (7, 1)],
  [(15, 0), (16, 0), (24, 0), (25, 0)],
  [(17, 0), (18, 0), (26, 0), (27, 0)],
  [(19, 0), (28, 0)],
  [(20, 0), (29, 0)],
  [(21, 0), (22, 0)],
  [(23, 0)],
  [(30, 0), (31, 0)],
  [(32, 0), (33, 0)],
  [(34, 0)],
  [(35, 0)],
  [(36, 0), (37, 0)],
  [(38, 0)],
  [(30, 1), (31, 1)],
  [(32, 1), (33, 1)],
  [(36, 1), (37, 1)],
  [(39, 0), (40, 0)],
  [(41, 0), (42, 0)],
  [(43, 0)],
  [(44, 0)],
  [(45, 0), (46, 0)],
  [(47, 0)],
  [(48, 0), (54, 0)],
  [(49, 0), (55, 0)],
  [(50, 0), (56, 0)],
  [(51, 0), (57, 0)],
  [(52, 0)],
  [(53, 0)],
  [(48, 1)],
  [(49, 1)],
  [(52, 1)],
  [(58, 0)],
  [(59, 0)],
  [(60, 0)],
  [(61, 0)],
  [(62, 0)],
  [(63, 0)],
  [(58, 1)],
  [(59, 1)],
  [(62, 1)],
  [(0, 1), (9, 1)],
  [(4, 1), (13, 1)],
  [(6, 1)],
  [(8, 1)],
  [(0, 2)],
  [(6, 2)],
  [(15, 1), (24, 1)],
  [(19, 1), (28, 1)],
  [(21, 1)],
  [(23, 1)],
  [(48, 1), (54, 1)],
  [(50, 1), (56, 1)],
  [(52, 1)],
  [(53, 1)],
  [(48, 2)],
  [(52, 2)]
]
private def p2p4Starts : List ℕ := [6, 7, 21, 22, 36, 37, 45, 46, 52, 62]

private def p2p4DpStep (dp : List ℕ) : List ℕ :=
  (List.range 64).map fun v =>
    (p2p4InEdges.getD v []).foldl (fun acc uw =>
      let du := dp.getD uw.1 0
      if du > 0 then max acc (du + uw.2) else acc) 0

private def p2p4DpIter (steps : ℕ) (dp : List ℕ) : List ℕ :=
  match steps with
  | 0 => dp
  | n + 1 => p2p4DpIter n (p2p4DpStep dp)

private def p2p4InitDp (st : ℕ) : List ℕ :=
  (List.range 64).map fun i => if i == st then 1 else 0

private def p2p4CheckL (L B : ℕ) : Bool :=
  p2p4Starts.all fun st =>
    decide ((p2p4DpIter L (p2p4InitDp st)).getD st 0 ≤ B + 1)

private lemma p2p4Check_23 : p2p4CheckL 23 14 = true := by decide +kernel
private lemma p2p4Check_27 : p2p4CheckL 27 17 = true := by decide +kernel
private lemma p2p4Check_29 : p2p4CheckL 29 19 = true := by decide +kernel
private lemma p2p4Check_31 : p2p4CheckL 31 21 = true := by decide +kernel

private def p2p4EdgeSoundCheck : Bool :=
  (List.range 16).all fun hi =>
    (List.range 16).all fun lo =>
      let s := hi * 16 + lo
      if !p2p4Valid s then true
      else
        let a0 := (s >>> 0) &&& 1; let a1 := (s >>> 1) &&& 1; let a2 := (s >>> 2) &&& 1; let a3 := (s >>> 3) &&& 1
        let b0 := (s >>> 4) &&& 1; let b1 := (s >>> 5) &&& 1; let b2 := (s >>> 6) &&& 1; let b3 := (s >>> 7) &&& 1
        let u := p2p4IdxOf256.getD s 0
        [0, 1].all fun an =>
          [0, 1].all fun bn =>
            let ok := (a2 &&& an == 0) && (b1 &&& an == 0) && (b0 &&& an == 0) &&
                      (b2 &&& bn == 0) && (a1 &&& bn == 0) && (a0 &&& bn == 0)
            if !ok then true
            else
              let ns := a1 + 2 * a2 + 4 * a3 + 8 * an + 16 * b1 + 32 * b2 + 64 * b3 + 128 * bn
              let v := p2p4IdxOf256.getD ns 0
              decide (u < 64 ∧ v < 64 ∧ (u, an + bn) ∈ p2p4InEdges.getD v [])

private lemma p2p4EdgeSound_ok : p2p4EdgeSoundCheck = true := by decide +kernel

private def p2p4StartCheck : Bool :=
  (List.range 16).all fun hi =>
    (List.range 16).all fun lo =>
      let s := hi * 16 + lo
      if !p2p4Valid s then true
      else if ((s >>> 3) &&& 1 == 1) && ((s >>> 2) &&& 1 == 0) then
        decide (p2p4IdxOf256.getD s 0 ∈ p2p4Starts ∧ p2p4IdxOf256.getD s 0 < 64)
      else true

private lemma p2p4StartCheck_ok : p2p4StartCheck = true := by decide +kernel

private lemma foldl_ge_of_mem (l : List (ℕ × ℕ)) (dp : List ℕ) (acc0 u w : ℕ)
    (hmem : (u, w) ∈ l) (hpos : 0 < dp.getD u 0) :
    dp.getD u 0 + w ≤ l.foldl (fun acc uw => let du := dp.getD uw.1 0; if du > 0 then max acc (du + uw.2) else acc) acc0 := by
  have hmono : ∀ (xs : List (ℕ × ℕ)) (a b : ℕ), a ≤ b →
      a ≤ xs.foldl (fun acc uw => let du := dp.getD uw.1 0; if du > 0 then max acc (du + uw.2) else acc) b := by
    intro xs; induction xs with
    | nil => intro a b hab; exact hab
    | cons hd tl ih =>
      intro a b hab; simp only [List.foldl_cons]
      apply ih; split_ifs
      · exact le_trans hab (le_max_left _ _)
      · exact hab
  induction l generalizing acc0 with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · dsimp only; rw [if_pos hpos]; exact hmono tl _ _ (le_max_right _ _)
    · exact ih _ htl

private lemma p2p4DpStep_ge (dp : List ℕ) (u v w : ℕ) (hv : v < 64)
    (hmem : (u, w) ∈ p2p4InEdges.getD v []) (hpos : 0 < dp.getD u 0) :
    dp.getD u 0 + w ≤ (p2p4DpStep dp).getD v 0 := by
  unfold p2p4DpStep
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv, Option.map_some, Option.getD_some]
  exact foldl_ge_of_mem _ dp 0 u w hmem hpos

/-- **Unified `P_2 + P_4 (d = 2)` Bound:**
For odd `L >= 15` (`C_{L-2}`-free), if `u ≠ v` outside `C_L` have BOTH a `P_2` and a `P_4`,
then `7 * (du + dv) <= 5 * L`, AND for `L ∈ {23, 27, 29, 31}` we have exact `du + dv <= 14, 17, 19, 21`! -/
theorem thm_p2p4_d2_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 15 ≤ L) (hodd : Odd L)
    (f : Fin L ↪ V) (hfU : ∀ j, f j ∈ U) (hcyc : ∀ j : Fin L, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u w v w1 w2 w3 : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (hw1U : w1 ∈ U) (hw2U : w2 ∈ U) (hw3U : w3 ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu3 : u ≠ w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h1v : w1 ≠ v)
    (h23 : w2 ≠ w3) (h2v : w2 ≠ v) (h3v : w3 ≠ v)
    (huO : ∀ j, f j ≠ u) (hwO : ∀ j, f j ≠ w) (hvO : ∀ j, f j ≠ v)
    (hw1O : ∀ j, f j ≠ w1) (hw2O : ∀ j, f j ≠ w2) (hw3O : ∀ j, f j ≠ w3)
    (hp2_1 : G.Adj u w) (hp2_2 : G.Adj w v)
    (hp4_1 : G.Adj u w1) (hp4_2 : G.Adj w1 w2) (hp4_3 : G.Adj w2 w3) (hp4_4 : G.Adj w3 v) :
    let du := ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card
    let dv := ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card
    7 * (du + dv) ≤ 5 * L ∧
    (L = 23 → du + dv ≤ 14) ∧ (L = 27 → du + dv ≤ 17) ∧
    (L = 29 → du + dv ≤ 19) ∧ (L = 31 → du + dv ≤ 21) := by
  intro du dv
  let a : Fin L → Bool := fun t => decide (G.Adj u (f (t + t)))
  let b : Fin L → Bool := fun t => decide (G.Adj v (f (t + t)))
  have hcard_a : du = ∑ t : Fin L, b2n (a t) := by
    dsimp only [du]
    rw [Fintype.sum_bijective (fun t : Fin L => t + t) (dbl_bijective hodd) (fun t => b2n (a t)) (fun x => b2n (decide (G.Adj u (f x)))) (fun _ => rfl)]
    rw [Finset.card_filter]; refine Finset.sum_congr rfl (fun x _ => ?_); by_cases h : G.Adj u (f x) <;> simp [b2n, h]
  have hcard_b : dv = ∑ t : Fin L, b2n (b t) := by
    dsimp only [dv]
    rw [Fintype.sum_bijective (fun t : Fin L => t + t) (dbl_bijective hodd) (fun t => b2n (b t)) (fun x => b2n (decide (G.Adj v (f x)))) (fun _ => rfl)]
    rw [Finset.card_filter]; refine Finset.sum_congr rfl (fun x _ => ?_); by_cases h : G.Adj v (f x) <;> simp [b2n, h]
  have hno_a2 : ∀ t : Fin L, (!(a t && a (t + 2))) = true := by
    intro t; by_contra h; replace h := not_bnot_and h
    have hidx : (t + 2) + (t + 2) = (t + t) + ⟨4 % L, Nat.mod_lt 4 (NeZero.pos L)⟩ := fin_dbl_add t 2 (by omega)
    rw [hidx] at h
    exact OddP2D6D8.single_detour_cycle (by omega) f hfU hcyc hno2 huU huO (t + t) 4 (by omega) (by omega) h.1 (by simpa using h.2)
  have hno_b2 : ∀ t : Fin L, (!(b t && b (t + 2))) = true := by
    intro t; by_contra h; replace h := not_bnot_and h
    have hidx : (t + 2) + (t + 2) = (t + t) + ⟨4 % L, Nat.mod_lt 4 (NeZero.pos L)⟩ := fin_dbl_add t 2 (by omega)
    rw [hidx] at h
    exact OddP2D6D8.single_detour_cycle (by omega) f hfU hcyc hno2 hvU hvO (t + t) 4 (by omega) (by omega) h.1 (by simpa using h.2)
  have hno_ab3 : ∀ t : Fin L, (!(a t && b (t + 3))) = true := by
    intro t; by_contra h; replace h := not_bnot_and h
    have hidx : (t + 3) + (t + 3) = (t + t) + ⟨6 % L, Nat.mod_lt 6 (NeZero.pos L)⟩ := fin_dbl_add t 3 (by omega)
    rw [hidx] at h
    exact OddP2D6D8.p2_detour_cycle_neg (by omega) f hfU hcyc hno2 huU hwU hvU huv huw hwv huO hwO hvO hp2_1 hp2_2 (t + t) 6 (by omega) (by omega) h.1 (by simpa using h.2)
  have hno_ba3 : ∀ t : Fin L, (!(b t && a (t + 3))) = true := by
    intro t; by_contra h; replace h := not_bnot_and h
    have hidx : (t + 3) + (t + 3) = (t + t) + ⟨6 % L, Nat.mod_lt 6 (NeZero.pos L)⟩ := fin_dbl_add t 3 (by omega)
    rw [hidx] at h
    exact OddP2D6D8.p2_detour_cycle_neg (by omega) f hfU hcyc hno2 hvU hwU huU huv.symm hwv.symm huw.symm hvO hwO huO (G.symm.symm _ _ hp2_2) (G.symm.symm _ _ hp2_1) (t + t) 6 (by omega) (by omega) h.1 (by simpa using h.2)
  have hno_ab4 : ∀ t : Fin L, (!(a t && b (t + 4))) = true := by
    intro t; by_contra h; replace h := not_bnot_and h
    have hidx : (t + 4) + (t + 4) = (t + t) + ⟨8 % L, Nat.mod_lt 8 (NeZero.pos L)⟩ := fin_dbl_add t 4 (by omega)
    rw [hidx] at h
    exact p4_detour_no8 hL f hfU hcyc hno2 huU hw1U hw2U hw3U hvU huv hu1 hu2 hu3 h12 h13 h1v h23 h2v h3v huO hw1O hw2O hw3O hvO hp4_1 hp4_2 hp4_3 hp4_4 (t + t) h.1 h.2
  have hno_ba4 : ∀ t : Fin L, (!(b t && a (t + 4))) = true := by
    intro t; by_contra h; replace h := not_bnot_and h
    have hidx : (t + 4) + (t + 4) = (t + t) + ⟨8 % L, Nat.mod_lt 8 (NeZero.pos L)⟩ := fin_dbl_add t 4 (by omega)
    rw [hidx] at h
    exact p4_detour_no8 hL f hfU hcyc hno2 hvU hw3U hw2U hw1U huU huv.symm h3v.symm h2v.symm h1v.symm h23.symm h13.symm hu3.symm h12.symm hu2.symm hu1.symm hvO hw3O hw2O hw1O huO (G.symm.symm _ _ hp4_4) (G.symm.symm _ _ hp4_3) (G.symm.symm _ _ hp4_2) (G.symm.symm _ _ hp4_1) (t + t) h.1 h.2
  let st : Fin L → ℕ := fun t =>
    b2n (a t) + 2 * b2n (a (t + 1)) + 4 * b2n (a (t + 2)) + 8 * b2n (a (t + 3)) +
    16 * b2n (b t) + 32 * b2n (b (t + 1)) + 64 * b2n (b (t + 2)) + 128 * b2n (b (t + 3))
  have h11 : (1 : Fin L) + 1 = 2 := fin_add_nat 1 1 (by omega)
  have h12 : (1 : Fin L) + 2 = 3 := fin_add_nat 1 2 (by omega)
  have h13 : (1 : Fin L) + 3 = 4 := fin_add_nat 1 3 (by omega)
  have h22 : (2 : Fin L) + 2 = 4 := fin_add_nat 2 2 (by omega)
  have hst1 : ∀ t : Fin L, st (t + 1) =
      b2n (a (t + 1)) + 2 * b2n (a (t + 2)) + 4 * b2n (a (t + 3)) + 8 * b2n (a (t + 4)) +
      16 * b2n (b (t + 1)) + 32 * b2n (b (t + 2)) + 64 * b2n (b (t + 3)) + 128 * b2n (b (t + 4)) := by
    intro t; dsimp only [st]; simp only [add_assoc, h11, h12, h13]
  have huniv : 7 * (du + dv) ≤ 5 * L := by
    have hstep : ∀ t : Fin L, 7 * (b2n (a (t + 4)) + b2n (b (t + 4))) + p2p4Pot.getD (st (t + 1)) 0 ≤ 5 + p2p4Pot.getD (st t) 0 := by
      intro t; rw [hst1 t]
      refine p2p4_step_ineq (a t) (a (t + 1)) (a (t + 2)) (a (t + 3)) (b t) (b (t + 1)) (b (t + 2)) (b (t + 3)) (a (t + 4)) (b (t + 4))
        (hno_a2 t) (by simpa only [add_assoc, h12] using hno_a2 (t + 1)) (hno_b2 t) (by simpa only [add_assoc, h12] using hno_b2 (t + 1))
        (hno_ab3 t) (hno_ba3 t) (by simpa only [add_assoc, h22] using hno_a2 (t + 2)) (by simpa only [add_assoc, h13] using hno_ba3 (t + 1))
        (hno_ba4 t) (by simpa only [add_assoc, h22] using hno_b2 (t + 2)) (by simpa only [add_assoc, h13] using hno_ab3 (t + 1)) (hno_ab4 t)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun t _ => hstep t)
    have hpot_eq : ∑ t : Fin L, p2p4Pot.getD (st (t + 1)) 0 = ∑ t : Fin L, p2p4Pot.getD (st t) 0 :=
      Fintype.sum_bijective (fun t : Fin L => t + 1) (Equiv.addRight (1 : Fin L)).bijective _ _ (fun _ => rfl)
    have ha_eq : ∑ t : Fin L, b2n (a (t + 4)) = ∑ t : Fin L, b2n (a t) :=
      Fintype.sum_bijective (fun t : Fin L => t + 4) (Equiv.addRight (4 : Fin L)).bijective _ _ (fun _ => rfl)
    have hb_eq : ∑ t : Fin L, b2n (b (t + 4)) = ∑ t : Fin L, b2n (b t) :=
      Fintype.sum_bijective (fun t : Fin L => t + 4) (Equiv.addRight (4 : Fin L)).bijective _ _ (fun _ => rfl)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [hpot_eq, ha_eq, hb_eq] at hsum
    rw [hcard_a, hcard_b]; omega
  have hexact : ∀ B : ℕ, p2p4CheckL L B = true → (L - 1) / 2 ≤ B → du + dv ≤ B := by
    intro B hchk hhalf
    by_cases ha0 : du = 0
    · have hdv : 2 * dv ≤ L - 1 := by
        have hsum_b : ∀ t : Fin L, b2n (b t) + b2n (b (t + 2)) ≤ 1 := fun t => by
          have := hno_b2 t; cases hb1 : b t <;> cases hb2 : b (t + 2) <;> simp [hb1, hb2, b2n] at this ⊢
        have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun t _ => hsum_b t)
        have hbe : ∑ t : Fin L, b2n (b (t + 2)) = ∑ t : Fin L, b2n (b t) :=
          Fintype.sum_bijective (fun t : Fin L => t + 2) (Equiv.addRight (2 : Fin L)).bijective _ _ (fun _ => rfl)
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
        rw [hbe, ← hcard_b] at hs; rcases hodd with ⟨m, rfl⟩; omega
      omega
    · have hna_all : ∃ t : Fin L, a t = false := by
        by_contra hall; push_neg at hall
        have := hno_a2 0; simp [hall 0, hall 2] at this
      have ha_some : ∃ t : Fin L, a t = true := by
        by_contra hnone; push_neg at hnone
        have : du = 0 := by rw [hcard_a]; exact Finset.sum_eq_zero (fun t _ => by simp [hnone t, b2n])
        exact ha0 this
      have hrun_start : ∃ t1 : Fin L, a t1 = false ∧ a (t1 + 1) = true := by
        obtain ⟨t_f, htf⟩ := hna_all
        by_contra hno_rs; push Not at hno_rs
        have hall_f : ∀ n : ℕ, a (t_f + Fin.ofNat L n) = false := by
          intro n; induction n with
          | zero => simpa using htf
          | succ n ih =>
            have : t_f + Fin.ofNat L (n + 1) = (t_f + Fin.ofNat L n) + 1 := by
              apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]; congr 1
            rw [this]; have h1 := hno_rs (t_f + Fin.ofNat L n) ih
            cases ha : a ((t_f + Fin.ofNat L n) + 1)
            · rfl
            · exact absurd ha h1
        obtain ⟨t_t, htt⟩ := ha_some
        have h1 := hall_f (t_t - t_f).val
        have heq : t_f + Fin.ofNat L (t_t - t_f).val = t_t := by
          have : Fin.ofNat L (t_t - t_f).val = t_t - t_f := by
            apply Fin.ext; simp [Fin.val_ofNat, Nat.mod_eq_of_lt (t_t - t_f).isLt]
          rw [this]; abel
        rw [heq, htt] at h1; simp at h1
      obtain ⟨t1, ht1_f, ht1_t⟩ := hrun_start
      let t0 : Fin L := t1 - 2
      have ht0_2 : a (t0 + 2) = false := by simpa [t0] using ht1_f
      have ht0_3 : a (t0 + 3) = true := by
        have : t0 + 3 = t1 + 1 := by
          dsimp only [t0]; rw [show (3 : Fin L) = 2 + 1 from (fin_add_nat 2 1 (by omega)).symm, ← add_assoc, sub_add_cancel]
        rw [this]; exact ht1_t
      have hand : ∀ x y : Bool, (!(x && y)) = true → (b2n x &&& b2n y == 0) = true := by intro x y h; cases x <;> cases y <;> simp [b2n] at h ⊢
      have hst_lt : ∀ t : Fin L, st t < 256 := fun t => (bit4_extract (a t) (a (t + 1)) (a (t + 2)) (a (t + 3)) (b t) (b (t + 1)) (b (t + 2)) (b (t + 3))).1
      have hst_val : ∀ t : Fin L, p2p4Valid (st t) = true := fun t => by
        obtain ⟨_, h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b⟩ := bit4_extract (a t) (a (t + 1)) (a (t + 2)) (a (t + 3)) (b t) (b (t + 1)) (b (t + 2)) (b (t + 3))
        unfold p2p4Valid; dsimp only [st] at *; rw [h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b]
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨hand _ _ (hno_a2 t), hand _ _ (by simpa only [add_assoc, h12] using hno_a2 (t + 1))⟩,
          hand _ _ (hno_b2 t)⟩, hand _ _ (by simpa only [add_assoc, h12] using hno_b2 (t + 1))⟩,
          hand _ _ (hno_ab3 t)⟩, hand _ _ (hno_ba3 t)⟩
      let idx : Fin L → ℕ := fun t => p2p4IdxOf256.getD (st t) 0
      have hstart_mem : idx t0 ∈ p2p4Starts ∧ idx t0 < 64 := by
        have hlt := hst_lt t0
        have h1 := List.all_eq_true.mp p2p4StartCheck_ok (st t0 / 16) (List.mem_range.mpr (by omega))
        have h2 := List.all_eq_true.mp h1 (st t0 % 16) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
        dsimp only at h2; rw [show st t0 / 16 * 16 + st t0 % 16 = st t0 by omega, hst_val t0] at h2
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨_, _, _, h2b, h3b, _, _, _, _⟩ := bit4_extract (a t0) (a (t0 + 1)) (a (t0 + 2)) (a (t0 + 3)) (b t0) (b (t0 + 1)) (b (t0 + 2)) (b (t0 + 3))
        have h2b' : (st t0 >>> 2) &&& 1 = 0 := h2b.trans (by rw [ht0_2, b2n_false])
        have h3b' : (st t0 >>> 3) &&& 1 = 1 := h3b.trans (by rw [ht0_3, b2n_true])
        rw [h2b', h3b'] at h2
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h2
        exact h2
      have hedge_mem : ∀ t : Fin L, idx t < 64 ∧ idx (t + 1) < 64 ∧
          (idx t, b2n (a (t + 4)) + b2n (b (t + 4))) ∈ p2p4InEdges.getD (idx (t + 1)) [] := by
        intro t
        have hlt := hst_lt t
        have h1 := List.all_eq_true.mp p2p4EdgeSound_ok (st t / 16) (List.mem_range.mpr (by omega))
        have h2 := List.all_eq_true.mp h1 (st t % 16) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
        dsimp only at h2; rw [show st t / 16 * 16 + st t % 16 = st t by omega, hst_val t] at h2
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
        have han_m : b2n (a (t + 4)) ∈ ([0, 1] : List ℕ) := by cases a (t + 4) <;> simp [b2n]
        have hbn_m : b2n (b (t + 4)) ∈ ([0, 1] : List ℕ) := by cases b (t + 4) <;> simp [b2n]
        have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 (b2n (a (t + 4))) han_m) (b2n (b (t + 4))) hbn_m
        obtain ⟨_, h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b⟩ := bit4_extract (a t) (a (t + 1)) (a (t + 2)) (a (t + 3)) (b t) (b (t + 1)) (b (t + 2)) (b (t + 3))
        dsimp only [st] at h3; rw [h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b] at h3
        have hok : (((b2n (a (t + 2)) &&& b2n (a (t + 4)) == 0) && (b2n (b (t + 1)) &&& b2n (a (t + 4)) == 0) &&
                     (b2n (b t) &&& b2n (a (t + 4)) == 0) && (b2n (b (t + 2)) &&& b2n (b (t + 4)) == 0) &&
                     (b2n (a (t + 1)) &&& b2n (b (t + 4)) == 0) && (b2n (a t) &&& b2n (b (t + 4)) == 0))) = true := by
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨⟨⟨hand _ _ (by simpa only [add_assoc, h22] using hno_a2 (t + 2)),
            hand _ _ (by simpa only [add_assoc, h13] using hno_ba3 (t + 1))⟩, hand _ _ (hno_ba4 t)⟩,
            hand _ _ (by simpa only [add_assoc, h22] using hno_b2 (t + 2))⟩,
            hand _ _ (by simpa only [add_assoc, h13] using hno_ab3 (t + 1))⟩, hand _ _ (hno_ab4 t)⟩
        rw [hok] at h3; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h3
        dsimp only [idx]; rw [hst1 t]; exact h3
      have hdp_ind : ∀ m : ℕ,
          (∑ j ∈ Finset.range m, (b2n (a (t0 + Fin.ofNat L j + 4)) + b2n (b (t0 + Fin.ofNat L j + 4)))) + 1 ≤
            (p2p4DpIter m (p2p4InitDp (idx t0))).getD (idx (t0 + Fin.ofNat L m)) 0 := by
        intro m; induction m with
        | zero =>
          simp only [Finset.sum_range_zero, zero_add, p2p4DpIter, p2p4InitDp]
          rw [show t0 + Fin.ofNat L 0 = t0 by simp]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hstart_mem.2]
          simp
        | succ m ih =>
          have hiter : ∀ (n : ℕ) (dp : List ℕ), p2p4DpIter (n + 1) dp = p2p4DpStep (p2p4DpIter n dp) := by
            intro n; induction n with
            | zero => intro dp; rfl
            | succ n ihn => intro dp; exact ihn (p2p4DpStep dp)
          rw [Finset.sum_range_succ, hiter]
          have hsucc : t0 + Fin.ofNat L (m + 1) = (t0 + Fin.ofNat L m) + 1 := by
            apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]; congr 1
          rw [hsucc]
          obtain ⟨_, hv_lt, hmem⟩ := hedge_mem (t0 + Fin.ofNat L m)
          have hpos : 0 < (p2p4DpIter m (p2p4InitDp (idx t0))).getD (idx (t0 + Fin.ofNat L m)) 0 := by omega
          have hstep_ge := p2p4DpStep_ge (p2p4DpIter m (p2p4InitDp (idx t0))) (idx (t0 + Fin.ofNat L m)) (idx ((t0 + Fin.ofNat L m) + 1))
            (b2n (a ((t0 + Fin.ofNat L m) + 4)) + b2n (b ((t0 + Fin.ofNat L m) + 4))) hv_lt hmem hpos
          omega
      have hL_ge := hdp_ind L
      have ht0L : t0 + Fin.ofNat L L = t0 := by
        apply Fin.ext; simp [Fin.val_add, Fin.val_ofNat, Nat.mod_self, Nat.mod_eq_of_lt t0.isLt]
      rw [ht0L] at hL_ge
      have hchk_st := List.all_eq_true.mp hchk (idx t0) hstart_mem.1
      rw [decide_eq_true_eq] at hchk_st
      have hsum_eq : ∑ j ∈ Finset.range L, (b2n (a (t0 + Fin.ofNat L j + 4)) + b2n (b (t0 + Fin.ofNat L j + 4))) = du + dv := by
        rw [hcard_a, hcard_b, ← Finset.sum_add_distrib]
        have hbij : ∑ j ∈ Finset.range L, (b2n (a (t0 + Fin.ofNat L j + 4)) + b2n (b (t0 + Fin.ofNat L j + 4))) =
            ∑ j : Fin L, (b2n (a (t0 + j + 4)) + b2n (b (t0 + j + 4))) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hj : Fin.ofNat L j.val = j := by apply Fin.ext; simp [Fin.val_ofNat, Nat.mod_eq_of_lt j.isLt]
          rw [hj]
        rw [hbij]
        exact Fintype.sum_bijective (fun j : Fin L => t0 + j + 4)
          ((Equiv.addLeft t0).trans (Equiv.addRight (4 : Fin L))).bijective _ _ (fun _ => rfl)
      rw [hsum_eq] at hL_ge; omega
  refine ⟨huniv, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; exact hexact 14 p2p4Check_23 (by omega)
  · intro h; subst h; exact hexact 17 p2p4Check_27 (by omega)
  · intro h; subst h; exact hexact 19 p2p4Check_29 (by omega)
  · intro h; subst h; exact hexact 21 p2p4Check_31 (by omega)

-- =========================================================================
-- PART 2B: P_2 + P_4 (d >= 4) AUTOMATON: 7*(du + dv) <= 4*L (80 valid states!)
-- =========================================================================

private def p4d4Pot : Array ℕ := #[
  20, 20, 20, 20, 20, 0, 20, 0, 20, 0, 0, 0, 18, 0, 0, 0,
  17, 17, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0,
  20, 16, 20, 16, 20, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  20, 20, 20, 19, 20, 0, 15, 0, 20, 0, 0, 0, 15, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  20, 16, 19, 12, 19, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  20, 20, 20, 19, 18, 0, 15, 0, 18, 0, 0, 0, 11, 0, 0, 0,
  17, 17, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  20, 19, 15, 12, 15, 0, 8, 0, 15, 0, 0, 0, 8, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  20, 0, 20, 0, 18, 0, 15, 0, 14, 0, 0, 0, 11, 0, 0, 0,
  14, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  18, 0, 15, 0, 11, 0, 8, 0, 11, 0, 0, 0, 4, 0, 0, 0,
  11, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  17, 0, 0, 0, 17, 0, 0, 0, 14, 0, 0, 0, 11, 0, 0, 0,
  10, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0,
  17, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  14, 0, 0, 0, 11, 0, 0, 0, 7, 0, 0, 0, 4, 0, 0, 0,
  7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

private def p4d4Valid (s : ℕ) : Bool :=
  let a0 := (s >>> 0) &&& 1; let a1 := (s >>> 1) &&& 1; let a2 := (s >>> 2) &&& 1; let a3 := (s >>> 3) &&& 1; let a4 := (s >>> 4) &&& 1
  let b0 := (s >>> 5) &&& 1; let b1 := (s >>> 6) &&& 1; let b2 := (s >>> 7) &&& 1; let b3 := (s >>> 8) &&& 1; let b4 := (s >>> 9) &&& 1
  (a0 &&& a2 == 0) && (a1 &&& a3 == 0) && (a2 &&& a4 == 0) &&
  (b0 &&& b2 == 0) && (b1 &&& b3 == 0) && (b2 &&& b4 == 0) &&
  (a0 &&& a3 == 0) && (a1 &&& a4 == 0) && (b0 &&& b3 == 0) && (b1 &&& b4 == 0) &&
  (a0 &&& b3 == 0) && (a1 &&& b4 == 0) && (b0 &&& a3 == 0) && (b1 &&& a4 == 0) &&
  (a0 &&& b4 == 0) && (b0 &&& a4 == 0)

private def p4d4StepCheck : Bool :=
  (List.range 32).all fun hi =>
    (List.range 32).all fun lo =>
      let s := hi * 32 + lo
      if !p4d4Valid s then true
      else
        let a0 := (s >>> 0) &&& 1; let a1 := (s >>> 1) &&& 1; let a2 := (s >>> 2) &&& 1; let a3 := (s >>> 3) &&& 1; let a4 := (s >>> 4) &&& 1
        let b0 := (s >>> 5) &&& 1; let b1 := (s >>> 6) &&& 1; let b2 := (s >>> 7) &&& 1; let b3 := (s >>> 8) &&& 1; let b4 := (s >>> 9) &&& 1
        let ps := p4d4Pot.getD s 0
        [0, 1].all fun an =>
          [0, 1].all fun bn =>
            let ok := (a3 &&& an == 0) && (a2 &&& an == 0) && (b2 &&& an == 0) && (b1 &&& an == 0) && (b0 &&& an == 0) &&
                      (b3 &&& bn == 0) && (b2 &&& bn == 0) && (a2 &&& bn == 0) && (a1 &&& bn == 0) && (a0 &&& bn == 0)
            if !ok then true
            else
              let ns := a1 + 2 * a2 + 4 * a3 + 8 * a4 + 16 * an +
                        32 * b1 + 64 * b2 + 128 * b3 + 256 * b4 + 512 * bn
              decide (7 * (an + bn) + p4d4Pot.getD ns 0 ≤ 4 + ps)

private lemma p4d4StepCheck_ok : p4d4StepCheck = true := by decide +kernel

private lemma bit5_extract (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Bool) :
    let z := b2n x0 + 2 * b2n x1 + 4 * b2n x2 + 8 * b2n x3 + 16 * b2n x4 +
             32 * b2n y0 + 64 * b2n y1 + 128 * b2n y2 + 256 * b2n y3 + 512 * b2n y4
    z < 1024 ∧
    ((z >>> 0) &&& 1 = b2n x0) ∧ ((z >>> 1) &&& 1 = b2n x1) ∧ ((z >>> 2) &&& 1 = b2n x2) ∧ ((z >>> 3) &&& 1 = b2n x3) ∧ ((z >>> 4) &&& 1 = b2n x4) ∧
    ((z >>> 5) &&& 1 = b2n y0) ∧ ((z >>> 6) &&& 1 = b2n y1) ∧ ((z >>> 7) &&& 1 = b2n y2) ∧ ((z >>> 8) &&& 1 = b2n y3) ∧ ((z >>> 9) &&& 1 = b2n y4) := by
  have h0 := b2n_le_one x0; have h1 := b2n_le_one x1; have h2 := b2n_le_one x2; have h3 := b2n_le_one x3; have h4 := b2n_le_one x4
  have h5 := b2n_le_one y0; have h6 := b2n_le_one y1; have h7 := b2n_le_one y2; have h8 := b2n_le_one y3; have h9 := b2n_le_one y4
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Sharp `P_2 + P_4 (d >= 4)` Bound (`7 * (du + dv) <= 4 * L`):**
For ALL odd `L >= 15` (`C_{L-2}` and `C_{L-4}`-free), any `u ≠ v` outside `C_L` having BOTH a `P_2` and a `P_4`
satisfy `7 * (du + dv) <= 4 * L` (giving `min <= (2 * L) / 7`). -/
theorem thm_p2p4_d4_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL : 15 ≤ L) (hodd : Odd L)
    (f : Fin L ↪ V) (hfU : ∀ j, f j ∈ U) (hcyc : ∀ j : Fin L, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4 : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (u w v w1 w2 w3 : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (hw1U : w1 ∈ U) (hw2U : w2 ∈ U) (hw3U : w3 ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu3 : u ≠ w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h1v : w1 ≠ v)
    (h23 : w2 ≠ w3) (h2v : w2 ≠ v) (h3v : w3 ≠ v)
    (huO : ∀ j, f j ≠ u) (hwO : ∀ j, f j ≠ w) (hvO : ∀ j, f j ≠ v)
    (hw1O : ∀ j, f j ≠ w1) (hw2O : ∀ j, f j ≠ w2) (hw3O : ∀ j, f j ≠ w3)
    (hp2_1 : G.Adj u w) (hp2_2 : G.Adj w v)
    (hp4_1 : G.Adj u w1) (hp4_2 : G.Adj w1 w2) (hp4_3 : G.Adj w2 w3) (hp4_4 : G.Adj w3 v) :
    7 * (((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card +
         ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card) ≤ 4 * L := by
  let a : Fin L → Bool := fun t => decide (G.Adj u (f (t + t)))
  let b : Fin L → Bool := fun t => decide (G.Adj v (f (t + t)))
  have hcard_a : ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card = ∑ t : Fin L, b2n (a t) := by
    rw [Fintype.sum_bijective (fun t : Fin L => t + t) (dbl_bijective hodd) (fun t => b2n (a t)) (fun x => b2n (decide (G.Adj u (f x)))) (fun _ => rfl)]
    rw [Finset.card_filter]; refine Finset.sum_congr rfl (fun x _ => ?_); by_cases h : G.Adj u (f x) <;> simp [b2n, h]
  have hcard_b : ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card = ∑ t : Fin L, b2n (b t) := by
    rw [Fintype.sum_bijective (fun t : Fin L => t + t) (dbl_bijective hodd) (fun t => b2n (b t)) (fun x => b2n (decide (G.Adj v (f x)))) (fun _ => rfl)]
    rw [Finset.card_filter]; refine Finset.sum_congr rfl (fun x _ => ?_); by_cases h : G.Adj v (f x) <;> simp [b2n, h]
  have hno_s : ∀ (x : V) (hxU : x ∈ U) (hxO : ∀ j, f j ≠ x) (r : ℕ) (hr : r = 2 ∨ r = 3),
      ∀ t : Fin L, (!(decide (G.Adj x (f (t + t))) && decide (G.Adj x (f ((t + Fin.ofNat L r) + (t + Fin.ofNat L r)))))) = true := by
    intro x hxU hxO r hr t; by_contra h
    replace h := not_bnot_and h
    have hidx : (t + Fin.ofNat L r) + (t + Fin.ofNat L r) = (t + t) + ⟨(2 * r) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : r < L), Nat.mod_eq_of_lt (by omega : 2 * r < L)]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
    rw [hidx] at h
    rcases hr with rfl | rfl
    · exact OddP2D6D8.single_detour_cycle (by omega) f hfU hcyc hno2 hxU hxO (t + t) 4 (by omega) (by omega) h.1 (by simpa using h.2)
    · exact OddP2D6D8.single_detour_cycle (by omega) f hfU hcyc hno4 hxU hxO (t + t) 6 (by omega) (by omega) h.1 (by simpa using h.2)
  have hno_p2 : ∀ (x y : V) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y) (hxw : x ≠ w) (hwy : w ≠ y)
      (hxO : ∀ j, f j ≠ x) (hyO : ∀ j, f j ≠ y) (hxwA : G.Adj x w) (hwyA : G.Adj w y) (r : ℕ) (hr : r = 3 ∨ r = 4),
      ∀ t : Fin L, (!(decide (G.Adj x (f (t + t))) && decide (G.Adj y (f ((t + Fin.ofNat L r) + (t + Fin.ofNat L r)))))) = true := by
    intro x y hxU hyU hxy hxw hwy hxO hyO hxwA hwyA r hr t; by_contra h
    replace h := not_bnot_and h
    have hidx : (t + Fin.ofNat L r) + (t + Fin.ofNat L r) = (t + t) + ⟨(2 * r) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
      apply Fin.ext; simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : r < L), Nat.mod_eq_of_lt (by omega : 2 * r < L)]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
    rw [hidx] at h
    rcases hr with rfl | rfl
    · exact OddP2D6D8.p2_detour_cycle_neg (by omega) f hfU hcyc hno2 hxU hwU hyU hxy hxw hwy hxO hwO hyO hxwA hwyA (t + t) 6 (by omega) (by omega) h.1 (by simpa using h.2)
    · exact OddP2D6D8.p2_detour_cycle_neg (by omega) f hfU hcyc hno4 hxU hwU hyU hxy hxw hwy hxO hwO hyO hxwA hwyA (t + t) 8 (by omega) (by omega) h.1 (by simpa using h.2)
  have hno_ab5 : ∀ t : Fin L, (!(a t && b (t + 5))) = true := by
    intro t; by_contra h; replace h := not_bnot_and h
    have hidx : (t + 5) + (t + 5) = (t + t) + ⟨10 % L, Nat.mod_lt 10 (NeZero.pos L)⟩ := fin_dbl_add t 5 (by omega)
    rw [hidx] at h
    exact p4_detour_no10 hL f hfU hcyc hno4 huU hw1U hw2U hw3U hvU huv hu1 hu2 hu3 h12 h13 h1v h23 h2v h3v huO hw1O hw2O hw3O hvO hp4_1 hp4_2 hp4_3 hp4_4 (t + t) h.1 h.2
  have hno_ba5 : ∀ t : Fin L, (!(b t && a (t + 5))) = true := by
    intro t; by_contra h; replace h := not_bnot_and h
    have hidx : (t + 5) + (t + 5) = (t + t) + ⟨10 % L, Nat.mod_lt 10 (NeZero.pos L)⟩ := fin_dbl_add t 5 (by omega)
    rw [hidx] at h
    exact p4_detour_no10 hL f hfU hcyc hno4 hvU hw3U hw2U hw1U huU huv.symm h3v.symm h2v.symm h1v.symm h23.symm h13.symm hu3.symm h12.symm hu2.symm hu1.symm hvO hw3O hw2O hw1O huO (G.symm.symm _ _ hp4_4) (G.symm.symm _ _ hp4_3) (G.symm.symm _ _ hp4_2) (G.symm.symm _ _ hp4_1) (t + t) h.1 h.2
  let st : Fin L → ℕ := fun t =>
    b2n (a t) + 2 * b2n (a (t + 1)) + 4 * b2n (a (t + 2)) + 8 * b2n (a (t + 3)) + 16 * b2n (a (t + 4)) +
    32 * b2n (b t) + 64 * b2n (b (t + 1)) + 128 * b2n (b (t + 2)) + 256 * b2n (b (t + 3)) + 512 * b2n (b (t + 4))
  have hand : ∀ x y : Bool, (!(x && y)) = true → (b2n x &&& b2n y == 0) = true := by intro x y h; cases x <;> cases y <;> simp [b2n] at h ⊢
  have hstep : ∀ t : Fin L, 7 * (b2n (a (t + 5)) + b2n (b (t + 5))) + p4d4Pot.getD (st (t + 1)) 0 ≤ 4 + p4d4Pot.getD (st t) 0 := by
    intro t
    obtain ⟨hlt, h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b, h8b, h9b⟩ :=
      bit5_extract (a t) (a (t + 1)) (a (t + 2)) (a (t + 3)) (a (t + 4)) (b t) (b (t + 1)) (b (t + 2)) (b (t + 3)) (b (t + 4))
    have hlt' : st t < 1024 := hlt
    have h1 := List.all_eq_true.mp p4d4StepCheck_ok (st t / 32) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (st t % 32) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    dsimp only at h2; rw [show st t / 32 * 32 + st t % 32 = st t by omega] at h2
    have h11 : (1 : Fin L) + 1 = 2 := fin_add_nat 1 1 (by omega)
    have h12 : (1 : Fin L) + 2 = 3 := fin_add_nat 1 2 (by omega)
    have h13 : (1 : Fin L) + 3 = 4 := fin_add_nat 1 3 (by omega)
    have h14 : (1 : Fin L) + 4 = 5 := fin_add_nat 1 4 (by omega)
    have h22 : (2 : Fin L) + 2 = 4 := fin_add_nat 2 2 (by omega)
    have h23 : (2 : Fin L) + 3 = 5 := fin_add_nat 2 3 (by omega)
    have h32 : (3 : Fin L) + 2 = 5 := fin_add_nat 3 2 (by omega)
    have ha2 : ∀ s : Fin L, (!(a s && a (s + 2))) = true := fun s => hno_s u huU huO 2 (Or.inl rfl) s
    have hb2 : ∀ s : Fin L, (!(b s && b (s + 2))) = true := fun s => hno_s v hvU hvO 2 (Or.inl rfl) s
    have ha3 : ∀ s : Fin L, (!(a s && a (s + 3))) = true := fun s => hno_s u huU huO 3 (Or.inr rfl) s
    have hb3 : ∀ s : Fin L, (!(b s && b (s + 3))) = true := fun s => hno_s v hvU hvO 3 (Or.inr rfl) s
    have hab3 : ∀ s : Fin L, (!(a s && b (s + 3))) = true := fun s => hno_p2 u v huU hvU huv huw hwv huO hvO hp2_1 hp2_2 3 (Or.inl rfl) s
    have hba3 : ∀ s : Fin L, (!(b s && a (s + 3))) = true := fun s => hno_p2 v u hvU huU huv.symm hwv.symm huw.symm hvO huO (G.symm.symm _ _ hp2_2) (G.symm.symm _ _ hp2_1) 3 (Or.inl rfl) s
    have hab4 : ∀ s : Fin L, (!(a s && b (s + 4))) = true := fun s => hno_p2 u v huU hvU huv huw hwv huO hvO hp2_1 hp2_2 4 (Or.inr rfl) s
    have hba4 : ∀ s : Fin L, (!(b s && a (s + 4))) = true := fun s => hno_p2 v u hvU huU huv.symm hwv.symm huw.symm hvO huO (G.symm.symm _ _ hp2_2) (G.symm.symm _ _ hp2_1) 4 (Or.inr rfl) s
    have hval : p4d4Valid (st t) = true := by
      unfold p4d4Valid; dsimp only [st] at *; rw [h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b, h8b, h9b]
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hand _ _ (ha2 t),
        hand _ _ (by simpa only [add_assoc, h12] using ha2 (t + 1))⟩,
        hand _ _ (by simpa only [add_assoc, h22] using ha2 (t + 2))⟩,
        hand _ _ (hb2 t)⟩,
        hand _ _ (by simpa only [add_assoc, h12] using hb2 (t + 1))⟩,
        hand _ _ (by simpa only [add_assoc, h22] using hb2 (t + 2))⟩,
        hand _ _ (ha3 t)⟩,
        hand _ _ (by simpa only [add_assoc, h13] using ha3 (t + 1))⟩,
        hand _ _ (hb3 t)⟩,
        hand _ _ (by simpa only [add_assoc, h13] using hb3 (t + 1))⟩,
        hand _ _ (hab3 t)⟩,
        hand _ _ (by simpa only [add_assoc, h13] using hab3 (t + 1))⟩,
        hand _ _ (hba3 t)⟩,
        hand _ _ (by simpa only [add_assoc, h13] using hba3 (t + 1))⟩,
        hand _ _ (hab4 t)⟩,
        hand _ _ (hba4 t)⟩
    rw [hval] at h2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
    have han_m : b2n (a (t + 5)) ∈ ([0, 1] : List ℕ) := by cases a (t + 5) <;> simp [b2n]
    have hbn_m : b2n (b (t + 5)) ∈ ([0, 1] : List ℕ) := by cases b (t + 5) <;> simp [b2n]
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 (b2n (a (t + 5))) han_m) (b2n (b (t + 5))) hbn_m
    dsimp only [st] at h3; rw [h0, h1b, h2b, h3b, h4b, h5b, h6b, h7b, h8b, h9b] at h3
    have hok : (((b2n (a (t + 3)) &&& b2n (a (t + 5)) == 0) && (b2n (a (t + 2)) &&& b2n (a (t + 5)) == 0) &&
                 (b2n (b (t + 2)) &&& b2n (a (t + 5)) == 0) && (b2n (b (t + 1)) &&& b2n (a (t + 5)) == 0) &&
                 (b2n (b t) &&& b2n (a (t + 5)) == 0) && (b2n (b (t + 3)) &&& b2n (b (t + 5)) == 0) &&
                 (b2n (b (t + 2)) &&& b2n (b (t + 5)) == 0) && (b2n (a (t + 2)) &&& b2n (b (t + 5)) == 0) &&
                 (b2n (a (t + 1)) &&& b2n (b (t + 5)) == 0) && (b2n (a t) &&& b2n (b (t + 5)) == 0))) = true := by
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hand _ _ (by simpa only [add_assoc, h32] using ha2 (t + 3)),
        hand _ _ (by simpa only [add_assoc, h23] using ha3 (t + 2))⟩,
        hand _ _ (by simpa only [add_assoc, h23] using hba3 (t + 2))⟩,
        hand _ _ (by simpa only [add_assoc, h14] using hba4 (t + 1))⟩,
        hand _ _ (hno_ba5 t)⟩,
        hand _ _ (by simpa only [add_assoc, h32] using hb2 (t + 3))⟩,
        hand _ _ (by simpa only [add_assoc, h23] using hb3 (t + 2))⟩,
        hand _ _ (by simpa only [add_assoc, h23] using hab3 (t + 2))⟩,
        hand _ _ (by simpa only [add_assoc, h14] using hab4 (t + 1))⟩,
        hand _ _ (hno_ab5 t)⟩
    rw [hok] at h3; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h3
    have hst1 : st (t + 1) =
        b2n (a (t + 1)) + 2 * b2n (a (t + 2)) + 4 * b2n (a (t + 3)) + 8 * b2n (a (t + 4)) + 16 * b2n (a (t + 5)) +
        32 * b2n (b (t + 1)) + 64 * b2n (b (t + 2)) + 128 * b2n (b (t + 3)) + 256 * b2n (b (t + 4)) + 512 * b2n (b (t + 5)) := by
      dsimp only [st]; simp only [add_assoc, h11, h12, h13, h14]
    rw [hst1]; exact h3
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun t _ => hstep t)
  have hpot_eq : ∑ t : Fin L, p4d4Pot.getD (st (t + 1)) 0 = ∑ t : Fin L, p4d4Pot.getD (st t) 0 :=
    Fintype.sum_bijective (fun t : Fin L => t + 1) (Equiv.addRight (1 : Fin L)).bijective _ _ (fun _ => rfl)
  have ha_eq : ∑ t : Fin L, b2n (a (t + 5)) = ∑ t : Fin L, b2n (a t) :=
    Fintype.sum_bijective (fun t : Fin L => t + 5) (Equiv.addRight (5 : Fin L)).bijective _ _ (fun _ => rfl)
  have hb_eq : ∑ t : Fin L, b2n (b (t + 5)) = ∑ t : Fin L, b2n (b t) :=
    Fintype.sum_bijective (fun t : Fin L => t + 5) (Equiv.addRight (5 : Fin L)).bijective _ _ (fun _ => rfl)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [hpot_eq, ha_eq, hb_eq] at hsum
  rw [hcard_a, hcard_b]; omega

-- =========================================================================
-- PART 3: RIGOROUS CAUCHY-SCHWARZ EDGE PEELING FOR P_2 + P_4-FREE H SUBSET S
-- =========================================================================

set_option maxHeartbeats 800000 in
theorem p2p4_edge_peel {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S H : Finset V) (hHS : H ⊆ S)
    (hno : ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      (∃ w ∈ S, G.Adj u w ∧ G.Adj w v) →
      ¬ (∃ w1 ∈ S, ∃ w2 ∈ S, ∃ w3 ∈ S,
          u ≠ w1 ∧ u ≠ w2 ∧ u ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w1 ≠ v ∧ w2 ≠ w3 ∧ w2 ≠ v ∧ w3 ≠ v ∧
          G.Adj u w1 ∧ G.Adj w1 w2 ∧ G.Adj w2 w3 ∧ G.Adj w3 v)) :
    let h := H.card
    let R := S \ H
    let eH := (G.induce (H : Set V)).edgeFinset.card
    let eR := (G.induce (R : Set V)).edgeFinset.card
    let eS := (G.induce (S : Set V)).edgeFinset.card
    let R3 := R.filter (fun w => 3 ≤ (H.filter (G.Adj w)).card)
    let E3 := ∑ w ∈ R3, (H.filter (G.Adj w)).card
    4 * eH * eH ≤ h * h * (h - 1) + 5 * h * eH ∧
    3 * R3.card ≤ E3 ∧ E3 ≤ h * R3.card ∧
    E3 * E3 ≤ R3.card * h * (h - 1) + R3.card * E3 ∧
    E3 * E3 ≤ h * R3.card * (R3.card - 1) + h * E3 ∧
    eS ≤ eR + eH + min (h * (R.card - R3.card)) (2 * (R.card - R3.card)) + E3 := by
  intro h R eH eR eS R3 E3
  have hCS : ∀ (I : Finset V) (d : V → ℕ),
      (∑ x ∈ I, d x) * (∑ x ∈ I, d x) ≤ I.card * ∑ x ∈ I, d x * d x := by
    intro I d
    have h1 : ((∑ x ∈ I, d x : ℕ) : ℤ) ^ 2 ≤ (I.card : ℤ) * (∑ x ∈ I, ((d x : ℕ) : ℤ) ^ 2) := by
      have := sq_sum_le_card_mul_sum_sq (s := I) (f := fun x => (d x : ℤ))
      simpa using this
    have h2 : (∑ x ∈ I, ((d x : ℕ) : ℤ) ^ 2) = ((∑ x ∈ I, d x * d x : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [h2, sq] at h1; exact_mod_cast h1
  have h2eH : 2 * eH = ∑ u ∈ H, (H.filter (G.Adj u)).card := by
    have h1 := (G.induce (H : Set V)).sum_degrees_eq_twice_card_edges
    have h2 : ∑ x : (H : Set V), (G.induce (H : Set V)).degree x = ∑ u ∈ H, (H.filter (G.Adj u)).card := by
      rw [← Finset.sum_coe_sort H (fun u => (H.filter (G.Adj u)).card)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y.val)
        (fun y hy => Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset (G.induce (H : Set V)) x y).mp hy⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩, (SimpleGraph.mem_neighborFinset (G.induce (H : Set V)) x _).mpr (Finset.mem_filter.mp hy).2, rfl⟩)
    dsimp only [eH]; omega
  have hdeg_in_Nu : ∀ u ∈ H, ∀ v ∈ H, v ≠ u → ((H.filter (G.Adj u)).filter (G.Adj v)).card ≤ 2 := by
    intro u hu v hv hvu
    by_contra h3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ ((H.filter (G.Adj u)).filter (G.Adj v)).card by omega)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
    have ha := Finset.mem_filter.mp (hTsub (by simp : a ∈ ({a, b, c} : Finset V)))
    have hb := Finset.mem_filter.mp (hTsub (by simp : b ∈ ({a, b, c} : Finset V)))
    have hc := Finset.mem_filter.mp (hTsub (by simp : c ∈ ({a, b, c} : Finset V)))
    have haH := (Finset.mem_filter.mp ha.1).1; have hau := (Finset.mem_filter.mp ha.1).2; have hav := ha.2
    have hbH := (Finset.mem_filter.mp hb.1).1; have hbu := (Finset.mem_filter.mp hb.1).2; have hbv := hb.2
    have hcH := (Finset.mem_filter.mp hc.1).1; have hcu := (Finset.mem_filter.mp hc.1).2; have hcv := hc.2
    exact hno a haH b hbH hab ⟨u, hHS hu, G.symm.symm _ _ hau, hbu⟩
      ⟨v, hHS hv, c, hHS hcH, u, hHS hu,
        G.ne_of_adj (G.symm.symm _ _ hav), hac, G.ne_of_adj (G.symm.symm _ _ hau),
        G.ne_of_adj hcv, hvu, G.ne_of_adj hbv,
        G.ne_of_adj (G.symm.symm _ _ hcu), hbc.symm, G.ne_of_adj hbu,
        G.symm.symm _ _ hav, hcv, G.symm.symm _ _ hcu, hbu⟩
  have hM2_bound : ∀ u ∈ H,
      2 * ((H.filter (fun w => w ≠ u ∧ ¬ G.Adj u w ∧ ((H.filter (G.Adj u)).filter (G.Adj w)).card = 2)).card) ≤
        (H.filter (G.Adj u)).card := by
    intro u hu
    let Nu := H.filter (G.Adj u)
    let M2 := H.filter (fun w => w ≠ u ∧ ¬ G.Adj u w ∧ (Nu.filter (G.Adj w)).card = 2)
    have hdisj_pairs : ∀ w1 ∈ M2, ∀ w2 ∈ M2, w1 ≠ w2 → Disjoint (Nu.filter (G.Adj w1)) (Nu.filter (G.Adj w2)) := by
      intro w1 hw1 w2 hw2 hw12
      rw [Finset.disjoint_left]; intro a ha1 ha2
      have hw1f := Finset.mem_filter.mp hw1; have hw2f := Finset.mem_filter.mp hw2
      obtain ⟨x1, y1, hxy1, hS1⟩ := Finset.card_eq_two.mp hw1f.2.2.2
      obtain ⟨x2, y2, hxy2, hS2⟩ := Finset.card_eq_two.mp hw2f.2.2.2
      have ha_eq1 : a = x1 ∨ a = y1 := by rw [hS1] at ha1; simpa using ha1
      have ha_eq2 : a = x2 ∨ a = y2 := by rw [hS2] at ha2; simpa using ha2
      obtain ⟨b, hab, hb1⟩ : ∃ b, a ≠ b ∧ b ∈ Nu.filter (G.Adj w1) := by
        rcases ha_eq1 with rfl | rfl
        · exact ⟨y1, hxy1, by rw [hS1]; simp⟩
        · exact ⟨x1, hxy1.symm, by rw [hS1]; simp⟩
      obtain ⟨c, hac, hc2⟩ : ∃ c, a ≠ c ∧ c ∈ Nu.filter (G.Adj w2) := by
        rcases ha_eq2 with rfl | rfl
        · exact ⟨y2, hxy2, by rw [hS2]; simp⟩
        · exact ⟨x2, hxy2.symm, by rw [hS2]; simp⟩
      have haN := (Finset.mem_filter.mp ha1).1; have haH := (Finset.mem_filter.mp haN).1; have hau := (Finset.mem_filter.mp haN).2
      have haw1 := (Finset.mem_filter.mp ha1).2; have haw2 := (Finset.mem_filter.mp ha2).2
      have hbN := (Finset.mem_filter.mp hb1).1; have hbH := (Finset.mem_filter.mp hbN).1; have hbu := (Finset.mem_filter.mp hbN).2; have hbw1 := (Finset.mem_filter.mp hb1).2
      have hcN := (Finset.mem_filter.mp hc2).1; have hcH := (Finset.mem_filter.mp hcN).1; have hcu := (Finset.mem_filter.mp hcN).2; have hcw2 := (Finset.mem_filter.mp hc2).2
      by_cases hbc : b = c
      · subst hbc
        exact hno u hu w1 hw1f.1 hw1f.2.1.symm ⟨a, hHS haH, hau, G.symm.symm _ _ haw1⟩
          ⟨b, hHS hbH, w2, hHS hw2f.1, a, hHS haH,
            G.ne_of_adj hbu, hw2f.2.1.symm, G.ne_of_adj hau,
            G.ne_of_adj (G.symm.symm _ _ hcw2), hab.symm, G.ne_of_adj (G.symm.symm _ _ hbw1),
            G.ne_of_adj haw2, hw12.symm, G.ne_of_adj (G.symm.symm _ _ haw1),
            hbu, G.symm.symm _ _ hcw2, haw2, G.symm.symm _ _ haw1⟩
      · exact hno b hbH c hcH hbc ⟨u, hHS hu, G.symm.symm _ _ hbu, hcu⟩
          ⟨w1, hHS hw1f.1, a, hHS haH, w2, hHS hw2f.1,
            G.ne_of_adj (G.symm.symm _ _ hbw1), hab.symm, (by intro heq; subst heq; exact hw2f.2.2.1 hbu),
            G.ne_of_adj haw1, hw12, (by intro heq; subst heq; exact hw1f.2.2.1 hcu),
            G.ne_of_adj (G.symm.symm _ _ haw2), hac, G.ne_of_adj hcw2,
            G.symm.symm _ _ hbw1, haw1, G.symm.symm _ _ haw2, hcw2⟩
    have hcard_bi : (M2.biUnion (fun w => Nu.filter (G.Adj w))).card = ∑ w ∈ M2, (Nu.filter (G.Adj w)).card :=
      Finset.card_biUnion (fun w1 hw1 w2 hw2 hne => hdisj_pairs w1 hw1 w2 hw2 hne)
    have hsub : M2.biUnion (fun w => Nu.filter (G.Adj w)) ⊆ Nu := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
    have hsum2 : ∑ w ∈ M2, (Nu.filter (G.Adj w)).card = 2 * M2.card := by
      calc ∑ w ∈ M2, (Nu.filter (G.Adj w)).card = ∑ _w ∈ M2, 2 := Finset.sum_congr rfl (fun w hw => (Finset.mem_filter.mp hw).2.2.2)
        _ = 2 * M2.card := by simp [mul_comm]
    have := Finset.card_le_card hsub
    change 2 * M2.card ≤ Nu.card; omega
  have hsum_deg_sq : 2 * ∑ u ∈ H, (H.filter (G.Adj u)).card * (H.filter (G.Adj u)).card ≤
      2 * h * (h - 1) + 5 * (2 * eH) := by
    have hper_u : ∀ u ∈ H, 2 * ∑ v ∈ H.filter (G.Adj u), (H.filter (G.Adj v)).card ≤
        2 * (h - 1) + 5 * (H.filter (G.Adj u)).card := by
      intro u hu
      let Nu := H.filter (G.Adj u)
      have hswap : ∑ v ∈ Nu, (H.filter (G.Adj v)).card = ∑ w ∈ H, (Nu.filter (G.Adj w)).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun v _ => by
          by_cases hadj : G.Adj v w
          · simp [hadj, G.symm.symm _ _ hadj]
          · have hnot : ¬ G.Adj w v := fun h' => hadj (G.symm.symm _ _ h')
            simp [hadj, hnot]))
      rw [hswap]
      let M2 := H.filter (fun w => w ≠ u ∧ ¬ G.Adj u w ∧ (Nu.filter (G.Adj w)).card = 2)
      have hterm : ∀ w ∈ H, (Nu.filter (G.Adj w)).card ≤
          (if w = u then Nu.card else if G.Adj u w then 2 else 1 + if w ∈ M2 then 1 else 0) := by
        intro w hw
        by_cases hwu : w = u
        · rw [if_pos hwu]; subst hwu; exact Finset.card_le_card (Finset.filter_subset _ _)
        · rw [if_neg hwu]
          have hle2 := hdeg_in_Nu u hu w hw hwu
          by_cases hadj : G.Adj u w
          · rw [if_pos hadj]; exact hle2
          · rw [if_neg hadj]
            by_cases hm2 : w ∈ M2
            · rw [if_pos hm2]; exact hle2
            · rw [if_neg hm2]
              have hne2 : (Nu.filter (G.Adj w)).card ≠ 2 := fun heq => hm2 (Finset.mem_filter.mpr ⟨hw, hwu, hadj, heq⟩)
              change (Nu.filter (G.Adj w)).card ≤ 2 at hle2
              omega
      have hle_sum := Finset.sum_le_sum hterm
      have h1 : ∑ w ∈ H, (if w = u then Nu.card else if G.Adj u w then 2 else 1 + if w ∈ M2 then 1 else 0) =
          Nu.card + 2 * Nu.card + (h - 1 - Nu.card) + M2.card := by
        have hdisj1 : Disjoint ({u} : Finset V) Nu := by
          rw [Finset.disjoint_singleton_left]; intro hmem; exact G.loopless.irrefl u (Finset.mem_filter.mp hmem).2
        let Rest := H \ ({u} ∪ Nu)
        have hsub1 : ({u} ∪ Nu) ⊆ H := Finset.union_subset (Finset.singleton_subset_iff.mpr hu) (Finset.filter_subset _ _)
        have hcov : ({u} ∪ Nu) ∪ Rest = H := Finset.union_sdiff_of_subset hsub1
        have hM2_sub : M2 ⊆ Rest := by
          intro w hw; have hwf := Finset.mem_filter.mp hw
          refine Finset.mem_sdiff.mpr ⟨hwf.1, ?_⟩
          simp only [Finset.mem_union, Finset.mem_singleton, Nu, Finset.mem_filter]
          rintro (rfl | ⟨_, hadj⟩)
          · exact hwf.2.1 rfl
          · exact hwf.2.2.1 hadj
        have hRest_card : Rest.card = h - 1 - Nu.card := by
          have := Finset.card_sdiff_of_subset hsub1
          rw [Finset.card_union_of_disjoint hdisj1, Finset.card_singleton] at this; dsimp only [Rest, h]; omega
        rw [← hcov, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hdisj1]
        have hs1 : ∑ w ∈ ({u} : Finset V), (if w = u then Nu.card else if G.Adj u w then 2 else 1 + if w ∈ M2 then 1 else 0) = Nu.card := by simp
        have hs2 : ∑ w ∈ Nu, (if w = u then Nu.card else if G.Adj u w then 2 else 1 + if w ∈ M2 then 1 else 0) = 2 * Nu.card := by
          calc ∑ w ∈ Nu, _ = ∑ _w ∈ Nu, 2 := Finset.sum_congr rfl (fun w hw => by
                have hadj := (Finset.mem_filter.mp hw).2
                rw [if_neg (G.ne_of_adj hadj).symm, if_pos hadj])
            _ = 2 * Nu.card := by simp [mul_comm]
        have hs3 : ∑ w ∈ Rest, (if w = u then Nu.card else if G.Adj u w then 2 else 1 + if w ∈ M2 then 1 else 0) = Rest.card + M2.card := by
          have heq : ∑ w ∈ Rest, (if w = u then Nu.card else if G.Adj u w then 2 else 1 + if w ∈ M2 then 1 else 0) =
              ∑ w ∈ Rest, (1 + if w ∈ M2 then 1 else 0) := Finset.sum_congr rfl (fun w hw => by
                have hnot := (Finset.mem_sdiff.mp hw).2
                simp only [Finset.mem_union, Finset.mem_singleton, Nu, Finset.mem_filter, not_or, not_and] at hnot
                rw [if_neg hnot.1, if_neg (hnot.2 (Finset.mem_sdiff.mp hw).1)])
          rw [heq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hM2_sub]
        rw [hs1, hs2, hs3, hRest_card]; omega
      have hM2 := hM2_bound u hu
      change 2 * M2.card ≤ Nu.card at hM2
      have hNu_le : Nu.card ≤ h - 1 := by
        have hsub : Nu ⊆ H.erase u := fun w hw => Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm, (Finset.mem_filter.mp hw).1⟩
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hu])
      change 2 * ∑ w ∈ H, (Nu.filter (G.Adj w)).card ≤ 2 * (h - 1) + 5 * Nu.card
      omega
    have hsum_u := Finset.sum_le_sum hper_u
    have hlhs : ∑ u ∈ H, ∑ v ∈ H.filter (G.Adj u), (H.filter (G.Adj v)).card = ∑ v ∈ H, (H.filter (G.Adj v)).card * (H.filter (G.Adj v)).card := by
      have h1 : ∀ u ∈ H, ∑ v ∈ H.filter (G.Adj u), (H.filter (G.Adj v)).card =
          ∑ v ∈ H, if G.Adj u v then (H.filter (G.Adj v)).card else 0 := fun u _ => by rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have h2 : ∑ u ∈ H, (if G.Adj u v then (H.filter (G.Adj v)).card else 0) =
          ∑ _u ∈ H.filter (G.Adj v), (H.filter (G.Adj v)).card := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun u _ => by
          by_cases hadj : G.Adj u v
          · simp [hadj, G.symm.symm _ _ hadj]
          · have : ¬ G.Adj v u := fun h' => hadj (G.symm.symm _ _ h'); simp [hadj, this])
      rw [h2, Finset.sum_const, smul_eq_mul]
    rw [← Finset.mul_sum, hlhs, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← h2eH] at hsum_u
    dsimp only [h]; linarith only [hsum_u]
  have heH_cs : 4 * eH * eH ≤ h * h * (h - 1) + 5 * h * eH := by
    have hcs := hCS H (fun u => (H.filter (G.Adj u)).card)
    rw [← h2eH] at hcs
    have hmul := Nat.mul_le_mul_left h hsum_deg_sq
    nlinarith only [hcs, hmul]
  have hC4_free : ∀ w1 ∈ R3, ∀ w2 ∈ R3, w1 ≠ w2 →
      ((H.filter (G.Adj w1)) ∩ (H.filter (G.Adj w2))).card ≤ 1 := by
    intro w1 hw1 w2 hw2 hw12
    by_contra h2
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ ((H.filter (G.Adj w1)) ∩ (H.filter (G.Adj w2))).card by omega)
    obtain ⟨u1, u2, hu12, rfl⟩ := Finset.card_eq_two.mp hTcard
    have hw1_deg : 3 ≤ (H.filter (G.Adj w1)).card := (Finset.mem_filter.mp hw1).2
    have hne_sdiff : ((H.filter (G.Adj w1)) \ {u1, u2}).Nonempty := by
      rw [← Finset.card_pos]
      have hsub1 : ({u1, u2} : Finset V) ⊆ H.filter (G.Adj w1) := Finset.Subset.trans hTsub Finset.inter_subset_left
      rw [Finset.card_sdiff_of_subset hsub1, Finset.card_pair hu12]; omega
    obtain ⟨u3, hu3_sd⟩ := hne_sdiff
    have hu3_1 := (Finset.mem_sdiff.mp hu3_sd).1
    have hu3_ne := (Finset.mem_sdiff.mp hu3_sd).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu3_ne
    have hu1_m := Finset.mem_inter.mp (hTsub (by simp : u1 ∈ ({u1, u2} : Finset V)))
    have hu2_m := Finset.mem_inter.mp (hTsub (by simp : u2 ∈ ({u1, u2} : Finset V)))
    have hu1H := (Finset.mem_filter.mp hu1_m.1).1; have hw1u1 := (Finset.mem_filter.mp hu1_m.1).2; have hw2u1 := (Finset.mem_filter.mp hu1_m.2).2
    have hu2H := (Finset.mem_filter.mp hu2_m.1).1; have hw1u2 := (Finset.mem_filter.mp hu2_m.1).2; have hw2u2 := (Finset.mem_filter.mp hu2_m.2).2
    have hu3H := (Finset.mem_filter.mp hu3_1).1; have hw1u3 := (Finset.mem_filter.mp hu3_1).2
    have hw1R := (Finset.mem_filter.mp hw1).1; have hw2R := (Finset.mem_filter.mp hw2).1
    have hw1S := (Finset.mem_sdiff.mp hw1R).1; have hw1nH := (Finset.mem_sdiff.mp hw1R).2
    have hw2S := (Finset.mem_sdiff.mp hw2R).1; have hw2nH := (Finset.mem_sdiff.mp hw2R).2
    exact hno u3 hu3H u1 hu1H hu3_ne.1 ⟨w1, hw1S, G.symm.symm _ _ hw1u3, hw1u1⟩
      ⟨w1, hw1S, u2, hHS hu2H, w2, hw2S,
        fun h => hw1nH (h ▸ hu3H), hu3_ne.2, fun h => hw2nH (h ▸ hu3H),
        fun h => hw1nH (h ▸ hu2H), hw12, fun h => hw1nH (h ▸ hu1H),
        fun h => hw2nH (h ▸ hu2H), hu12.symm, fun h => hw2nH (h ▸ hu1H),
        G.symm.symm _ _ hw1u3, hw1u2, G.symm.symm _ _ hw2u2, hw2u1⟩
  have hE3_lo : 3 * R3.card ≤ E3 := by
    calc 3 * R3.card = ∑ _w ∈ R3, 3 := by simp [mul_comm]
      _ ≤ ∑ w ∈ R3, (H.filter (G.Adj w)).card := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp hw).2)
  have hE3_hi : E3 ≤ h * R3.card := by
    calc E3 ≤ ∑ _w ∈ R3, h := Finset.sum_le_sum (fun w _ => Finset.card_le_card (Finset.filter_subset _ _))
      _ = h * R3.card := by simp [mul_comm]
  have hKST1 : E3 * E3 ≤ R3.card * h * (h - 1) + R3.card * E3 := by
    have hpair : ∑ w ∈ R3, (H.filter (G.Adj w)).card * ((H.filter (G.Adj w)).card - 1) ≤ h * (h - 1) := by
      let P_H := (H ×ˢ H).filter (fun p => p.1 ≠ p.2)
      have hPH_card : P_H.card = h * (h - 1) := by
        have h1 : P_H.card = ∑ u ∈ H, (H.erase u).card := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [← Finset.card_filter]; congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
        rw [h1]; calc ∑ u ∈ H, (H.erase u).card = ∑ _u ∈ H, (h - 1) := Finset.sum_congr rfl (fun u hu => Finset.card_erase_of_mem hu)
          _ = h * (h - 1) := by simp [h]
      have hcount : ∀ w ∈ R3, (H.filter (G.Adj w)).card * ((H.filter (G.Adj w)).card - 1) =
          (P_H.filter (fun p => G.Adj w p.1 ∧ G.Adj w p.2)).card := by
        intro w _
        let Nw := H.filter (G.Adj w)
        have heq : P_H.filter (fun p => G.Adj w p.1 ∧ G.Adj w p.2) = (Nw ×ˢ Nw).filter (fun p => p.1 ≠ p.2) := by
          ext ⟨x, y⟩; simp only [P_H, Nw, Finset.mem_filter, Finset.mem_product]; tauto
        have h1 : ((Nw ×ˢ Nw).filter (fun p => p.1 ≠ p.2)).card = ∑ x ∈ Nw, (Nw.erase x).card := by
          rw [Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl (fun x _ => by
            rw [← Finset.card_filter]; congr 1; ext y
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩)
        rw [heq, h1]; symm; calc ∑ x ∈ Nw, (Nw.erase x).card = ∑ _x ∈ Nw, (Nw.card - 1) := Finset.sum_congr rfl (fun x hx => Finset.card_erase_of_mem hx)
          _ = Nw.card * (Nw.card - 1) := by simp
      rw [Finset.sum_congr rfl hcount, ← hPH_card]
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      calc ∑ p ∈ P_H, ∑ w ∈ R3, (if G.Adj w p.1 ∧ G.Adj w p.2 then 1 else 0)
          ≤ ∑ _p ∈ P_H, 1 := Finset.sum_le_sum (fun p hp => by
            rw [← Finset.card_filter]
            by_contra h2
            obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ (R3.filter (fun w => G.Adj w p.1 ∧ G.Adj w p.2)).card by omega)
            obtain ⟨w1, w2, hw12, rfl⟩ := Finset.card_eq_two.mp hTcard
            have hw1 := Finset.mem_filter.mp (hTsub (by simp : w1 ∈ ({w1, w2} : Finset V)))
            have hw2 := Finset.mem_filter.mp (hTsub (by simp : w2 ∈ ({w1, w2} : Finset V)))
            have hp_f := Finset.mem_filter.mp hp; have hp_p := Finset.mem_product.mp hp_f.1
            have hsub2 : ({p.1, p.2} : Finset V) ⊆ (H.filter (G.Adj w1)) ∩ (H.filter (G.Adj w2)) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [hp_p.1, hp_p.2, hw1.2.1, hw1.2.2, hw2.2.1, hw2.2.2]
            have := Finset.card_le_card hsub2
            rw [Finset.card_pair hp_f.2] at this
            have := hC4_free w1 hw1.1 w2 hw2.1 hw12; omega)
        _ = P_H.card := by simp
    have hsq_eq : ∑ w ∈ R3, (H.filter (G.Adj w)).card * (H.filter (G.Adj w)).card =
        (∑ w ∈ R3, (H.filter (G.Adj w)).card * ((H.filter (G.Adj w)).card - 1)) + E3 := by
      dsimp only [E3]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      cases (H.filter (G.Adj w)).card with
      | zero => simp
      | succ k => simp; ring
    have hcs := hCS R3 (fun w => (H.filter (G.Adj w)).card)
    rw [hsq_eq] at hcs
    calc E3 * E3 ≤ R3.card * ((∑ w ∈ R3, (H.filter (G.Adj w)).card * ((H.filter (G.Adj w)).card - 1)) + E3) := hcs
      _ ≤ R3.card * (h * (h - 1) + E3) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hpair _)
      _ = R3.card * h * (h - 1) + R3.card * E3 := by ring
  have hKST2 : E3 * E3 ≤ h * R3.card * (R3.card - 1) + h * E3 := by
    have hE3_swap : E3 = ∑ u ∈ H, (R3.filter (G.Adj u)).card := by
      dsimp only [E3]; simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun w _ => by
        by_cases hadj : G.Adj w u
        · simp [hadj, G.symm.symm _ _ hadj]
        · have : ¬ G.Adj u w := fun h' => hadj (G.symm.symm _ _ h'); simp [hadj, this]))
    have hpair : ∑ u ∈ H, (R3.filter (G.Adj u)).card * ((R3.filter (G.Adj u)).card - 1) ≤ R3.card * (R3.card - 1) := by
      let P_R := (R3 ×ˢ R3).filter (fun p => p.1 ≠ p.2)
      have hPR_card : P_R.card = R3.card * (R3.card - 1) := by
        have h1 : P_R.card = ∑ w ∈ R3, (R3.erase w).card := by
          rw [Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [← Finset.card_filter]; congr 1; ext w'
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
        rw [h1]; calc ∑ w ∈ R3, (R3.erase w).card = ∑ _w ∈ R3, (R3.card - 1) := Finset.sum_congr rfl (fun w hw => Finset.card_erase_of_mem hw)
          _ = R3.card * (R3.card - 1) := by simp
      have hcount : ∀ u ∈ H, (R3.filter (G.Adj u)).card * ((R3.filter (G.Adj u)).card - 1) =
          (P_R.filter (fun p => G.Adj u p.1 ∧ G.Adj u p.2)).card := by
        intro u _
        let Nu := R3.filter (G.Adj u)
        have heq : P_R.filter (fun p => G.Adj u p.1 ∧ G.Adj u p.2) = (Nu ×ˢ Nu).filter (fun p => p.1 ≠ p.2) := by
          ext ⟨x, y⟩; simp only [P_R, Nu, Finset.mem_filter, Finset.mem_product]; tauto
        have h1 : ((Nu ×ˢ Nu).filter (fun p => p.1 ≠ p.2)).card = ∑ x ∈ Nu, (Nu.erase x).card := by
          rw [Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl (fun x _ => by
            rw [← Finset.card_filter]; congr 1; ext y
            simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩)
        rw [heq, h1]; symm; calc ∑ x ∈ Nu, (Nu.erase x).card = ∑ _x ∈ Nu, (Nu.card - 1) := Finset.sum_congr rfl (fun x hx => Finset.card_erase_of_mem hx)
          _ = Nu.card * (Nu.card - 1) := by simp
      rw [Finset.sum_congr rfl hcount, ← hPR_card]
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      calc ∑ p ∈ P_R, ∑ u ∈ H, (if G.Adj u p.1 ∧ G.Adj u p.2 then 1 else 0)
          ≤ ∑ _p ∈ P_R, 1 := Finset.sum_le_sum (fun p hp => by
            have hp_f := Finset.mem_filter.mp hp; have hp_p := Finset.mem_product.mp hp_f.1
            rw [← Finset.card_filter]
            have heq : H.filter (fun u => G.Adj u p.1 ∧ G.Adj u p.2) = (H.filter (G.Adj p.1)) ∩ (H.filter (G.Adj p.2)) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_inter]
              constructor
              · rintro ⟨hu, h1, h2⟩; exact ⟨⟨hu, G.symm.symm _ _ h1⟩, ⟨hu, G.symm.symm _ _ h2⟩⟩
              · rintro ⟨⟨hu, h1⟩, ⟨_, h2⟩⟩; exact ⟨hu, G.symm.symm _ _ h1, G.symm.symm _ _ h2⟩
            rw [heq]; exact hC4_free p.1 hp_p.1 p.2 hp_p.2 hp_f.2)
        _ = P_R.card := by simp
    have hsq_eq : ∑ u ∈ H, (R3.filter (G.Adj u)).card * (R3.filter (G.Adj u)).card =
        (∑ u ∈ H, (R3.filter (G.Adj u)).card * ((R3.filter (G.Adj u)).card - 1)) + E3 := by
      rw [hE3_swap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      cases (R3.filter (G.Adj u)).card with
      | zero => simp
      | succ k => simp; ring
    have hcs := hCS H (fun u => (R3.filter (G.Adj u)).card)
    rw [← hE3_swap, hsq_eq] at hcs
    calc E3 * E3 ≤ h * ((∑ u ∈ H, (R3.filter (G.Adj u)).card * ((R3.filter (G.Adj u)).card - 1)) + E3) := hcs
      _ ≤ h * (R3.card * (R3.card - 1) + E3) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hpair _)
      _ = h * R3.card * (R3.card - 1) + h * E3 := by ring
  have heS_split : eS ≤ eR + eH + min (h * (R.card - R3.card)) (2 * (R.card - R3.card)) + E3 := by
    let R2 := R \ R3
    have hR2_card : R2.card = R.card - R3.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hHR_sum : ∑ w ∈ R, (H.filter (G.Adj w)).card ≤ min (h * R2.card) (2 * R2.card) + E3 := by
      have hcov : R3 ∪ R2 = R := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      rw [← hcov, Finset.sum_union Finset.disjoint_sdiff]
      have hR2_le : ∑ w ∈ R2, (H.filter (G.Adj w)).card ≤ min (h * R2.card) (2 * R2.card) := by
        refine le_min ?_ ?_
        · calc ∑ w ∈ R2, (H.filter (G.Adj w)).card ≤ ∑ _w ∈ R2, h := Finset.sum_le_sum (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _))
            _ = h * R2.card := by simp [mul_comm]
        · calc ∑ w ∈ R2, (H.filter (G.Adj w)).card ≤ ∑ _w ∈ R2, 2 := Finset.sum_le_sum (fun w hw => by
              have hnot : w ∉ R3 := (Finset.mem_sdiff.mp hw).2
              have hwR : w ∈ R := (Finset.mem_sdiff.mp hw).1
              have : ¬ (3 ≤ (H.filter (G.Adj w)).card) := fun h3 => hnot (Finset.mem_filter.mpr ⟨hwR, h3⟩)
              omega)
            _ = 2 * R2.card := by simp [mul_comm]
      change ∑ w ∈ R3, (H.filter (G.Adj w)).card + ∑ w ∈ R2, (H.filter (G.Adj w)).card ≤ _
      dsimp only [E3]; omega
    have h2eS : 2 * eS = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
      have h1 := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
      have h2 : ∑ x : (S : Set V), (G.induce (S : Set V)).degree x = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
        rw [← Finset.sum_coe_sort S (fun v => (S.filter (G.Adj v)).card)]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => y.val)
          (fun y hy => Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) x y).mp hy⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩, (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) x _).mpr (Finset.mem_filter.mp hy).2, rfl⟩)
      dsimp only [eS]; omega
    have h2eR : 2 * eR = ∑ v ∈ R, (R.filter (G.Adj v)).card := by
      have h1 := (G.induce (R : Set V)).sum_degrees_eq_twice_card_edges
      have h2 : ∑ x : (R : Set V), (G.induce (R : Set V)).degree x = ∑ v ∈ R, (R.filter (G.Adj v)).card := by
        rw [← Finset.sum_coe_sort R (fun v => (R.filter (G.Adj v)).card)]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => y.val)
          (fun y hy => Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset (G.induce (R : Set V)) x y).mp hy⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩, (SimpleGraph.mem_neighborFinset (G.induce (R : Set V)) x _).mpr (Finset.mem_filter.mp hy).2, rfl⟩)
      dsimp only [eR]; omega
    have hcovS : H ∪ R = S := Finset.union_sdiff_of_subset hHS
    have hdisjHR : Disjoint H R := Finset.disjoint_sdiff
    have hdeg_split : ∀ v : V, (S.filter (G.Adj v)).card = (H.filter (G.Adj v)).card + (R.filter (G.Adj v)).card := fun v => by
      rw [← hcovS, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjHR)]
    have hsym_cross : ∑ u ∈ H, (R.filter (G.Adj u)).card = ∑ w ∈ R, (H.filter (G.Adj w)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => by
        by_cases hadj : G.Adj u w
        · simp [hadj, G.symm.symm _ _ hadj]
        · have : ¬ G.Adj w u := fun h' => hadj (G.symm.symm _ _ h'); simp [hadj, this]))
    have h2eq : 2 * eS = 2 * eH + 2 * eR + 2 * ∑ w ∈ R, (H.filter (G.Adj w)).card := by
      have hsumS_split : ∑ v ∈ S, (S.filter (G.Adj v)).card =
          (∑ v ∈ H, (S.filter (G.Adj v)).card) + (∑ v ∈ R, (S.filter (G.Adj v)).card) := by
        rw [← Finset.sum_union hdisjHR, hcovS]
      rw [h2eS, hsumS_split]
      simp only [hdeg_split, Finset.sum_add_distrib]
      rw [← h2eH, ← h2eR, hsym_cross]; ring
    rw [← hR2_card]; omega
  exact ⟨heH_cs, hE3_lo, hE3_hi, hKST1, hKST2, heS_split⟩

end OddP2P4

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


/-!
# Lemma 5: Williamson Panconnected Cross-Edge Bound (`OddWillCross.lean`)

Proves that for any Williamson panconnected subset `H0` of order `t` (`d + 6 <= t <= 2*k`)
disjoint from an odd cycle `O` of length `L = 2*k + 1 + d` (`2 <= d <= 12`) in a `C_{2k+1}`-free
graph `G`:
  `3 * e(H0, O) <= t * (L - t + d + 7) + 3 * L`.
-/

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

-- =============================================================================
-- Sharp L = 19, d = 2 (C_17-free) Williamson bound for t >= 5 via step-4 DP
-- =============================================================================

/-- Linear-time DP upper bound on the maximum no-consecutive subset of `[lo..hi]`
among vertices allowed by `ok : ℕ → Bool`. -/
private def maxIndPath (ok : ℕ → Bool) (lo : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, dp0, dp1 => max dp0 dp1
  | n + 1, dp0, dp1 =>
    let ndp0 := max dp0 dp1
    let ndp1 := if ok lo then dp0 + 1 else dp0
    maxIndPath ok (lo + 1) n ndp0 ndp1

private def maxIndCyc19 (ok : ℕ → Bool) : ℕ :=
  let c0 := maxIndPath ok 1 18 0 0
  let c1 := if ok 0 then maxIndPath ok 2 16 1 1 else 0
  max c0 c1

private def check19F (F4 : List ℕ) (chosen : List ℕ) : Bool :=
  let ok : ℕ → Bool := fun j =>
    chosen.all (fun a => F4.all (fun f => ((a + f) % 19) != j))
  maxIndCyc19 ok <= 4

private def bt19_5 (F4 : List ℕ) : ℕ → Bool → List ℕ → Bool
  | 0, _, chosen => if chosen.length < 5 then true else check19F F4 chosen
  | rem + 1, last, chosen =>
    let idx := 18 - (rem + 1)
    if chosen.length == 5 then check19F F4 chosen
    else if chosen.length + (rem + 1 + (if last then 0 else 1)) / 2 < 5 then true
    else
      bt19_5 F4 rem false chosen &&
      (if last then true else bt19_5 F4 rem true (idx :: chosen))

private lemma maxIndPath_sound (ok : ℕ → Bool) (lo : ℕ) :
    ∀ (n : ℕ) (S : Finset ℕ) (dp0 dp1 : ℕ),
      (∀ i ∈ S, lo ≤ i ∧ i < lo + n) →
      (∀ i ∈ S, ok i = true) →
      (∀ i ∈ S, i + 1 ∉ S) →
      (lo ∉ S → dp0 ≤ dp1 → True) →
      S.card + (if lo ∈ S then dp0 else max dp0 dp1) ≤ maxIndPath ok lo n dp0 dp1 := by
  intro n; induction n generalizing lo with
  | zero =>
    intro S dp0 dp1 hrg _ _ _
    have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by have := hrg i hi; omega)
    subst hemp; simp [maxIndPath]
  | succ n ih =>
    intro S dp0 dp1 hrg hok hnc _
    dsimp only [maxIndPath]
    by_cases hlo : lo ∈ S
    · have hoklo : ok lo = true := hok lo hlo
      have hlo1 : lo + 1 ∉ S := hnc lo hlo
      let S' := S.erase lo
      have hS'card : S'.card + 1 = S.card := by rw [Finset.card_erase_of_mem hlo]; have := Finset.card_pos.mpr ⟨lo, hlo⟩; omega
      have hih := ih (lo + 1) S' (max dp0 dp1) (dp0 + 1)
        (fun i hi => by have := hrg i (Finset.mem_erase.mp hi).2; have hne := (Finset.mem_erase.mp hi).1; omega)
        (fun i hi => hok i (Finset.mem_erase.mp hi).2)
        (fun i hi h1 => hnc i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp h1).2)
        (fun _ _ => trivial)
      have hlo1' : lo + 1 ∉ S' := fun h => hlo1 (Finset.mem_erase.mp h).2
      simp only [hoklo, ↓reduceIte, hlo, hlo1'] at hih ⊢
      have hle : dp0 + 1 ≤ max (max dp0 dp1) (dp0 + 1) := le_max_right _ _
      omega
    · have hih := ih (lo + 1) S (max dp0 dp1) (if ok lo then dp0 + 1 else dp0)
        (fun i hi => by have := hrg i hi; have : i ≠ lo := fun h => hlo (h ▸ hi); omega)
        hok hnc (fun _ _ => trivial)
      simp only [hlo, ↓reduceIte] at hih ⊢
      have h1 : max dp0 dp1 ≤ max (max dp0 dp1) (if ok lo then dp0 + 1 else dp0) := le_max_left _ _
      split_ifs at hih ⊢ <;> omega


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


/-- General odd-`L` cyclic independent-set DP upper bound (reusing `maxIndPath`). -/
private def maxIndCycGen (L : ℕ) (ok : ℕ → Bool) : ℕ :=
  let c0 := maxIndPath ok 1 (L - 1) 0 0
  let c1 := if ok 0 then maxIndPath ok 2 (L - 3) 1 1 else 0
  max c0 c1

private def checkWillGen (L maxB : ℕ) (F4 : List ℕ) (chosen : List ℕ) : Bool :=
  let ok : ℕ → Bool := fun j =>
    chosen.all (fun a => F4.all (fun f => ((a + f) % L) != j))
  maxIndCycGen L ok <= maxB

private def btWillGen (L szA maxB : ℕ) (F4 : List ℕ) : ℕ → Bool → List ℕ → Bool
  | 0, _, chosen => if chosen.length < szA then true else checkWillGen L maxB F4 chosen
  | rem + 1, last, chosen =>
    let idx := L - 1 - (rem + 1)
    if chosen.length == szA then checkWillGen L maxB F4 chosen
    else if chosen.length + (rem + 1 + (if last then 0 else 1)) / 2 < szA then true
    else
      btWillGen L szA maxB F4 rem false chosen &&
      (if last then true else btWillGen L szA maxB F4 rem true (idx :: chosen))

private lemma maxIndCycGen_sound (L : ℕ) (hL : 5 ≤ L) (ok : ℕ → Bool) (S : Finset ℕ)
    (hrg : ∀ i ∈ S, i < L) (hok : ∀ i ∈ S, ok i = true)
    (hnc : ∀ i ∈ S, (i + 1) % L ∉ S) :
    S.card ≤ maxIndCycGen L ok := by
  dsimp only [maxIndCycGen]
  by_cases h0 : 0 ∈ S
  · have hok0 : ok 0 = true := hok 0 h0
    have hn1 : 1 ∉ S := by have := hnc 0 h0; rwa [Nat.mod_eq_of_lt (by omega)] at this
    have hnL : L - 1 ∉ S := fun hL1 => hnc (L - 1) hL1 (by
      rw [show L - 1 + 1 = L by omega, Nat.mod_self]; exact h0)
    let S' := S.erase 0
    have hS'card : S'.card + 1 = S.card := by rw [Finset.card_erase_of_mem h0]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
    have h1 := maxIndPath_sound ok 2 (L - 3) S' 1 1
      (fun i hi => by
        have hlt := hrg i (Finset.mem_erase.mp hi).2
        have hne0 := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ 1 := fun h => hn1 (h ▸ (Finset.mem_erase.mp hi).2)
        have hneL : i ≠ L - 1 := fun h => hnL (h ▸ (Finset.mem_erase.mp hi).2)
        omega)
      (fun i hi => hok i (Finset.mem_erase.mp hi).2)
      (fun i hi h1 => by
        have hlt := hrg i (Finset.mem_erase.mp hi).2
        have hneL : i ≠ L - 1 := fun h => hnL (h ▸ (Finset.mem_erase.mp hi).2)
        exact hnc i (Finset.mem_erase.mp hi).2 (by rw [Nat.mod_eq_of_lt (by omega)]; exact (Finset.mem_erase.mp h1).2))
      (fun _ _ => trivial)
    simp only [hok0, ↓reduceIte] at h1 ⊢
    split_ifs at h1 <;> omega
  · have h1 := maxIndPath_sound ok 1 (L - 1) S 0 0
      (fun i hi => by have := hrg i hi; have : i ≠ 0 := fun h => h0 (h ▸ hi); omega)
      hok
      (fun i hi h1 => by
        have hlt := hrg i hi
        by_cases hL1 : i = L - 1
        · subst hL1; have := hrg (L - 1 + 1) h1; omega
        · exact hnc i hi (by rwa [Nat.mod_eq_of_lt (by omega)]))
      (fun _ _ => trivial)
    split_ifs at h1 <;> omega

private lemma btWillGen_sound {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 szA maxB : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (F : List ℕ)
    (hbt : btWillGen L szA maxB (F.map (fun r => (inv4 * r) % L)) (L - 2) true [0] = true)
    (A B : Finset (ZMod L))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, ∀ r ∈ F, y ≠ x + (r : ZMod L))
    (hA : szA ≤ A.card) (hB : maxB + 1 ≤ B.card) (hszA : 1 ≤ szA) : False := by
  have hinv4' : (4 : ZMod L) * (inv4 : ZMod L) = 1 := by rw [mul_comm]; exact h4inv
  let F4 := F.map (fun r => (inv4 * r) % L)
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let As := A.image (fun x => x - a0)
  let Bs := B.image (fun y => y - a0)
  have h0As : (0 : ZMod L) ∈ As := Finset.mem_image.mpr ⟨a0, ha0, sub_self a0⟩
  have hAsc : As.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hBsc : Bs.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hmul4_inj : ∀ i j : ℕ, i < L → j < L → ((4 * i : ℕ) : ZMod L) = ((4 * j : ℕ) : ZMod L) → i = j := by
    intro i j hi hj h
    have hz : (i : ZMod L) = (j : ZMod L) := by
      push_cast at h
      calc (i : ZMod L) = ((inv4 : ZMod L) * 4) * (i : ZMod L) := by rw [h4inv, one_mul]
        _ = (inv4 : ZMod L) * (4 * (i : ZMod L)) := by ring
        _ = (inv4 : ZMod L) * (4 * (j : ZMod L)) := by rw [h]
        _ = ((inv4 : ZMod L) * 4) * (j : ZMod L) := by ring
        _ = (j : ZMod L) := by rw [h4inv, one_mul]
    have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
  let SA : Finset ℕ := (Finset.range L).filter (fun i => ((4 * i : ℕ) : ZMod L) ∈ As)
  let SB : Finset ℕ := (Finset.range L).filter (fun j => ((4 * j : ℕ) : ZMod L) ∈ Bs)
  have hSA_card : SA.card = As.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod L))
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => hmul4_inj a b (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) h)
      (fun z hz => ⟨((inv4 : ZMod L) * z).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, hinv4', one_mul]; exact hz⟩,
        by rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, hinv4', one_mul]⟩)
  have hSB_card : SB.card = Bs.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod L))
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => hmul4_inj a b (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) h)
      (fun z hz => ⟨((inv4 : ZMod L) * z).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, hinv4', one_mul]; exact hz⟩,
        by rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, ← mul_assoc, hinv4', one_mul]⟩)
  have h0SA : 0 ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h0As⟩
  have hSAnc : ∀ i ∈ SA, (i + 1) % L ∉ SA := by
    intro i hi h1
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).2
    have h4 : (((4 * ((i + 1) % L) : ℕ) : ZMod L)) = ((4 * i : ℕ) : ZMod L) + 4 := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    exact hno4A a ha (by convert hb using 1; linear_combination hae - hbe - h4)
  have hSBnc : ∀ j ∈ SB, (j + 1) % L ∉ SB := by
    intro j hj h1
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).2
    have h4 : (((4 * ((j + 1) % L) : ℕ) : ZMod L)) = ((4 * j : ℕ) : ZMod L) + 4 := by
      rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    exact hno4B a ha (by convert hb using 1; linear_combination hae - hbe - h4)
  have hnL1 : L - 1 ∉ SA := fun hL1 => hSAnc (L - 1) hL1 (by rw [show L - 1 + 1 = L by omega, Nat.mod_self]; exact h0SA)
  have hcheck_false : ∀ chosen : List ℕ, (∀ i ∈ chosen, i ∈ SA) → checkWillGen L maxB F4 chosen = true → False := by
    intro chosen hch hck
    dsimp only [checkWillGen] at hck
    have hle : maxIndCycGen L (fun j => chosen.all (fun a => F4.all (fun f => ((a + f) % L) != j))) ≤ maxB :=
      of_decide_eq_true hck
    have hok : ∀ j ∈ SB, chosen.all (fun a => F4.all (fun f => ((a + f) % L) != j)) = true := by
      intro j hj
      rw [List.all_eq_true]; intro a ha
      rw [List.all_eq_true]; intro f hf
      simp only [bne_iff_ne, ne_eq]
      intro heq
      obtain ⟨r, hrF, rfl⟩ := List.mem_map.mp hf
      obtain ⟨x, hxA, hxe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hch a ha)).2
      obtain ⟨y, hyB, hye⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
      have h4j : ((4 * j : ℕ) : ZMod L) = ((4 * a : ℕ) : ZMod L) + (r : ZMod L) := by
        rw [← heq, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_ofNat, mul_add, ← mul_assoc, hinv4', one_mul]
      exact hforb x hxA y hyB r hrF (by linear_combination hye - hxe + h4j)
    have hSB_le := maxIndCycGen_sound L (by omega) _ SB
      (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hok hSBnc
    omega
  have hmain : ∀ (rem : ℕ) (last : Bool) (chosen : List ℕ), rem ≤ L - 2 → chosen.Nodup →
      (last = true → (L - 1 - rem) ∉ SA) →
      (∀ i, i ∈ chosen ↔ i ∈ SA ∧ i < L - 1 - rem) →
      btWillGen L szA maxB F4 rem last chosen = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last chosen _ hnd _ hmem hbt'
      have hlen : chosen.length = SA.card := by
        have hset : chosen.toFinset = SA := by
          ext i; rw [List.mem_toFinset, hmem]
          exact ⟨fun h => h.1, fun h => ⟨h, by have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; have : i ≠ L - 1 := fun he => hnL1 (he ▸ h); omega⟩⟩
        rw [← hset, List.toFinset_card_of_nodup hnd]
      simp only [btWillGen, show ¬ (chosen.length < szA) by omega, ↓reduceIte] at hbt'
      exact hcheck_false chosen (fun i hi => (hmem i).mp hi |>.1) hbt'
    | succ rem ih =>
      intro last chosen hrem hnd hlast hmem hbt'
      let idx := L - 1 - (rem + 1)
      by_cases hlenA : chosen.length = szA
      · simp only [btWillGen, show (chosen.length == szA) = true from beq_iff_eq.mpr hlenA, ↓reduceIte] at hbt'
        exact hcheck_false chosen (fun i hi => (hmem i).mp hi |>.1) hbt'
      · have hlen_lt : chosen.length = (SA.filter (fun i => i < idx)).card := by
          have hset : chosen.toFinset = SA.filter (fun i => i < idx) := by
            ext i; rw [List.mem_toFinset, Finset.mem_filter, hmem]
          rw [← hset, List.toFinset_card_of_nodup hnd]
        have hrem_card : (SA.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 := by
          let R := SA.filter (fun i => ¬ i < idx)
          have hRnc : ∀ i ∈ R, i + 1 ∉ R := fun i hi h1 => by
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have hneL1 : i ≠ L - 1 := fun h => hnL1 (h ▸ (Finset.mem_filter.mp hi).1)
            exact hSAnc i (Finset.mem_filter.mp hi).1 (by rw [Nat.mod_eq_of_lt (by omega)]; exact (Finset.mem_filter.mp h1).1)
          have hdisjR : Disjoint R (R.image (· + 1)) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz2; exact hRnc i hi hz1
          have hloR : ∀ i ∈ R, (if last then idx + 1 else idx) ≤ i ∧ i < L - 1 := by
            intro i hi
            have hiSA := (Finset.mem_filter.mp hi).1
            have hge := (Finset.mem_filter.mp hi).2
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hiSA).1
            have hneL1 : i ≠ L - 1 := fun h => hnL1 (h ▸ hiSA)
            split_ifs with hl
            · have : i ≠ idx := fun h => hlast hl (by convert hiSA using 1; omega)
              omega
            · omega
          have hsub : R ∪ R.image (· + 1) ⊆ Finset.Ico (if last then idx + 1 else idx) L := by
            intro z hz; rcases Finset.mem_union.mp hz with h | h
            · have := hloR z h; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h; have := hloR i hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisjR, Finset.card_image_of_injective _ (add_left_injective 1), Nat.card_Ico] at hc
          change R.card ≤ (rem + 1 + if last = true then 0 else 1) / 2
          split_ifs at hc ⊢ <;> omega
        have hsplit := Finset.card_filter_add_card_filter_not (s := SA) (p := fun i => i < idx)
        have hnot_pr : ¬ (chosen.length + (rem + 1 + (if last then 0 else 1)) / 2 < szA) := by omega
        have hneqA : (chosen.length == szA) = false := beq_eq_false_iff_ne.mpr hlenA
        simp only [btWillGen, hneqA, hnot_pr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbt'
        by_cases hidx : idx ∈ SA
        · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
          have hbt2 := hbt'.2
          change (if last then true else btWillGen L szA maxB F4 rem true (idx :: chosen)) = true at hbt2
          simp only [hlastf, Bool.false_eq_true, ↓reduceIte] at hbt2
          have hnot_in : idx ∉ chosen := fun h => by have := ((hmem idx).mp h).2; omega
          exact ih true (idx :: chosen) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
            (fun _ => by
              have h := hSAnc idx hidx
              rwa [Nat.mod_eq_of_lt (by omega), show idx + 1 = L - 1 - rem by omega] at h)
            (fun i => by
              simp only [List.mem_cons, hmem]; constructor
              · rintro (rfl | ⟨h1, h2⟩); exact ⟨hidx, by omega⟩; exact ⟨h1, by omega⟩
              · rintro ⟨h1, h2⟩; by_cases hie : i = idx; exact Or.inl hie; exact Or.inr ⟨h1, by omega⟩) hbt2
        · exact ih false chosen (by omega) hnd (fun h => Bool.noConfusion h)
            (fun i => by
              rw [hmem]; constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
              · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ h1)) hbt'.1
  exact hmain (L - 2) true [0] (le_refl _) (by simp)
    (fun _ => by have := hSAnc 0 h0SA; rw [show L - 1 - (L - 2) = 1 by omega]; rwa [Nat.mod_eq_of_lt (by omega)] at this)
    (fun i => by
      simp only [List.mem_singleton, show L - 1 - (L - 2) = 1 by omega]; constructor
      · rintro rfl; exact ⟨h0SA, by omega⟩
      · rintro ⟨_, h2⟩; omega) hbt

private lemma bt17_5_ok : btWillGen 17 5 3 ([6, 7, 8, 9, 10, 11].map (fun r => (13 * r) % 17)) 15 true [0] = true := by decide
private lemma bt19_6_ok : btWillGen 19 6 4 ([6, 7, 8, 9, 10, 11, 12, 13].map (fun r => (5 * r) % 19)) 17 true [0] = true := by decide
private lemma bt21_6_ok : btWillGen 21 6 4 ([6, 7, 8, 9, 12, 13, 14, 15].map (fun r => (16 * r) % 21)) 19 true [0] = true := by decide

/-- **Sharp `L = 17, d = 2` (`C_15`-free) Williamson Bound for `t >= 5`:** `e(H0, O) <= 4 * |H0|`. -/
theorem will_L17_tge5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 15 ⊑ G))
    {f : Fin 17 → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin 17, G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin 17, u ≠ f i)
    (ht_lo : 5 ≤ H0.card)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) :
    ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin 17 => G.Adj u (f x))).card ≤ 4 * H0.card := by
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin 17 => G.Adj u (f x))).card
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  by_cases hu0_le4 : degO u0 ≤ 4
  · calc ∑ u ∈ H0, degO u ≤ ∑ _u ∈ H0, 4 := Finset.sum_le_sum (fun u hu => le_trans (hu0_max u hu) hu0_le4)
      _ = 4 * H0.card := by simp [mul_comm]
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  let toFin : ZMod 17 → Fin 17 := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod 17) (r : ℕ) (hr : r < 17), toFin (z + (r : ZMod 17)) = toFin z + ⟨r, hr⟩ := fun z r hr => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, Fin.val_add, ZMod.val_natCast_of_lt hr]
  let Az : Finset (ZMod 17) := Finset.univ.filter (fun z => G.Adj u0 (f (toFin z)))
  let Bz : Finset (ZMod 17) := Finset.univ.filter (fun z => G.Adj v0 (f (toFin z)))
  have hAcard : Az.card = degO u0 := by
    refine Finset.card_bij (fun z _ => toFin z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun a _ b _ h => ZMod.val_injective 17 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 17), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hBcard : Bz.card = degO v0 := by
    refine Finset.card_bij (fun z _ => toFin z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun a _ b _ h => ZMod.val_injective 17 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 17), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hno4 : ∀ w ∈ H0, let Wz : Finset (ZMod 17) := Finset.univ.filter (fun z => G.Adj w (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro w hw Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hx4).2
    have h4eq : toFin (x + 4) = toFin x + ⟨4, by omega⟩ := by have := htoFin_add x 4 (by omega); simpa using this
    rw [h4eq] at h2
    exact single_no_gap_d2 (k := 7) (d := 2) (by omega) (by omega) hno hfinj hcyc (hdisj w hw) h1 h2
  have hu0_le8 : degO u0 ≤ 8 := by
    have hdisj4 : Disjoint Az (Az.image (· + 4)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact hno4 u0 hu0H x hx hz1
    have hle := Finset.card_le_univ (Az ∪ Az.image (· + 4))
    rw [Finset.card_union_of_disjoint hdisj4, Finset.card_image_of_injective _ (add_left_injective (4 : ZMod 17)),
        ZMod.card, hAcard] at hle; omega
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
    exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH (by omega) hdegH
  have hforb_path : ∀ l : ℕ, 2 ≤ l → l ≤ 4 →
      ∀ x ∈ Az, ∀ y ∈ Bz, y ≠ x + ((l + 4 : ℕ) : ZMod 17) ∧ y ≠ x + ((13 - l : ℕ) : ZMod 17) := by
    intro l hl1 hl2 x hx y hy
    have hne_sub : (⟨u0, hu0H⟩ : ↑H0) ≠ ⟨v0, hv0H⟩ := fun h => hv0_ne (congrArg Subtype.val h).symm
    have hp1 := hpan _ _ hne_sub l hl1 (by omega)
    have hp2 := hpan _ _ hne_sub.symm l hl1 (by omega)
    have hux := (Finset.mem_filter.mp hx).2; have hvy := (Finset.mem_filter.mp hy).2
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hyf : toFin y = toFin x + ⟨l + 4, by omega⟩ := by rw [heq]; exact htoFin_add x (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 17) (n := 15) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisj hp1 hyf hux hvy)
    · have hxf : toFin x = toFin y + ⟨l + 4, by omega⟩ := by
        have hx' : x = y + ((l + 4 : ℕ) : ZMod 17) := by
          have h17 : ((13 - l : ℕ) : ZMod 17) + ((l + 4 : ℕ) : ZMod 17) = 0 := by
            rw [← Nat.cast_add, show 13 - l + (l + 4) = 17 by omega, ZMod.natCast_self]
          linear_combination -heq - h17
        rw [hx']; exact htoFin_add y (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 17) (n := 15) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisj hp2 hxf hvy hux)
  have hv0_le3 : degO v0 ≤ 3 := by
    by_contra hgt; push Not at hgt
    refine btWillGen_sound (L := 17) (by omega) 13 5 3 (by decide) [6, 7, 8, 9, 10, 11] bt17_5_ok Az Bz
      (hno4 u0 hu0H) (hno4 v0 hv0H) (fun x hx y hy r hr => ?_) (by omega) (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hforb_path 2 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 3 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 4 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 4 (by omega) (by omega) x hx y hy).2
    · exact (hforb_path 3 (by omega) (by omega) x hx y hy).2
    · exact (hforb_path 2 (by omega) (by omega) x hx y hy).2
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := (Finset.add_sum_erase H0 degO hu0H).symm
  have hrest : ∑ u ∈ H1, degO u ≤ H1.card * 3 := by
    calc ∑ u ∈ H1, degO u ≤ ∑ _u ∈ H1, 3 := Finset.sum_le_sum (fun u hu => le_trans (hv0_max u hu) hv0_le3)
      _ = H1.card * 3 := by simp
  change ∑ u ∈ H0, degO u ≤ 4 * H0.card; rw [hsum_split]; omega

/-- **Sharp `L = 19, d = 2` (`C_17`-free) Williamson Bound for `t >= 6`:** `e(H0, O) <= 5 * |H0|`. -/
theorem will_L19_tge6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 17 ⊑ G))
    {f : Fin 19 → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin 19, G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin 19, u ≠ f i)
    (ht_lo : 6 ≤ H0.card)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) :
    ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin 19 => G.Adj u (f x))).card ≤ 5 * H0.card := by
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin 19 => G.Adj u (f x))).card
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  by_cases hu0_le5 : degO u0 ≤ 5
  · calc ∑ u ∈ H0, degO u ≤ ∑ _u ∈ H0, 5 := Finset.sum_le_sum (fun u hu => le_trans (hu0_max u hu) hu0_le5)
      _ = 5 * H0.card := by simp [mul_comm]
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  let toFin : ZMod 19 → Fin 19 := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod 19) (r : ℕ) (hr : r < 19), toFin (z + (r : ZMod 19)) = toFin z + ⟨r, hr⟩ := fun z r hr => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, Fin.val_add, ZMod.val_natCast_of_lt hr]
  let Az : Finset (ZMod 19) := Finset.univ.filter (fun z => G.Adj u0 (f (toFin z)))
  let Bz : Finset (ZMod 19) := Finset.univ.filter (fun z => G.Adj v0 (f (toFin z)))
  have hAcard : Az.card = degO u0 := by
    refine Finset.card_bij (fun z _ => toFin z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun a _ b _ h => ZMod.val_injective 19 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 19), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hBcard : Bz.card = degO v0 := by
    refine Finset.card_bij (fun z _ => toFin z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun a _ b _ h => ZMod.val_injective 19 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 19), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hno4 : ∀ w ∈ H0, let Wz : Finset (ZMod 19) := Finset.univ.filter (fun z => G.Adj w (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro w hw Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hx4).2
    have h4eq : toFin (x + 4) = toFin x + ⟨4, by omega⟩ := by have := htoFin_add x 4 (by omega); simpa using this
    rw [h4eq] at h2
    exact single_no_gap_d2 (k := 8) (d := 2) (by omega) (by omega) hno hfinj hcyc (hdisj w hw) h1 h2
  have hu0_le9 : degO u0 ≤ 9 := by
    have hdisj4 : Disjoint Az (Az.image (· + 4)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact hno4 u0 hu0H x hx hz1
    have hle := Finset.card_le_univ (Az ∪ Az.image (· + 4))
    rw [Finset.card_union_of_disjoint hdisj4, Finset.card_image_of_injective _ (add_left_injective (4 : ZMod 19)),
        ZMod.card, hAcard] at hle; omega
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
    exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH (by omega) hdegH
  have hforb_path : ∀ l : ℕ, 2 ≤ l → l ≤ 5 →
      ∀ x ∈ Az, ∀ y ∈ Bz, y ≠ x + ((l + 4 : ℕ) : ZMod 19) ∧ y ≠ x + ((15 - l : ℕ) : ZMod 19) := by
    intro l hl1 hl2 x hx y hy
    have hne_sub : (⟨u0, hu0H⟩ : ↑H0) ≠ ⟨v0, hv0H⟩ := fun h => hv0_ne (congrArg Subtype.val h).symm
    have hp1 := hpan _ _ hne_sub l hl1 (by omega)
    have hp2 := hpan _ _ hne_sub.symm l hl1 (by omega)
    have hux := (Finset.mem_filter.mp hx).2; have hvy := (Finset.mem_filter.mp hy).2
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hyf : toFin y = toFin x + ⟨l + 4, by omega⟩ := by rw [heq]; exact htoFin_add x (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 19) (n := 17) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisj hp1 hyf hux hvy)
    · have hxf : toFin x = toFin y + ⟨l + 4, by omega⟩ := by
        have hx' : x = y + ((l + 4 : ℕ) : ZMod 19) := by
          have h19 : ((15 - l : ℕ) : ZMod 19) + ((l + 4 : ℕ) : ZMod 19) = 0 := by
            rw [← Nat.cast_add, show 15 - l + (l + 4) = 19 by omega, ZMod.natCast_self]
          linear_combination -heq - h19
        rw [hx']; exact htoFin_add y (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 19) (n := 17) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisj hp2 hxf hvy hux)
  have hv0_le4 : degO v0 ≤ 4 := by
    by_contra hgt; push Not at hgt
    refine btWillGen_sound (L := 19) (by omega) 5 6 4 (by decide) [6, 7, 8, 9, 10, 11, 12, 13] bt19_6_ok Az Bz
      (hno4 u0 hu0H) (hno4 v0 hv0H) (fun x hx y hy r hr => ?_) (by omega) (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hforb_path 2 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 3 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 4 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 5 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 5 (by omega) (by omega) x hx y hy).2
    · exact (hforb_path 4 (by omega) (by omega) x hx y hy).2
    · exact (hforb_path 3 (by omega) (by omega) x hx y hy).2
    · exact (hforb_path 2 (by omega) (by omega) x hx y hy).2
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := (Finset.add_sum_erase H0 degO hu0H).symm
  have hrest : ∑ u ∈ H1, degO u ≤ H1.card * 4 := by
    calc ∑ u ∈ H1, degO u ≤ ∑ _u ∈ H1, 4 := Finset.sum_le_sum (fun u hu => le_trans (hv0_max u hu) hv0_le4)
      _ = H1.card * 4 := by simp
  change ∑ u ∈ H0, degO u ≤ 5 * H0.card; rw [hsum_split]; omega

/-- **Sharp `L = 21, d = 2` (`C_19`-free) Williamson Bound for `t >= 6`:** `e(H0, O) <= 5 * |H0|`. -/
theorem will_L21_tge6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno : ¬ (cycleGraph 19 ⊑ G))
    {f : Fin 21 → V} (hfinj : Function.Injective f)
    (hcyc : ∀ i : Fin 21, G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin 21, u ≠ f i)
    (ht_lo : 6 ≤ H0.card)
    (hdeg : ∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) :
    ∑ u ∈ H0, (Finset.univ.filter (fun x : Fin 21 => G.Adj u (f x))).card ≤ 5 * H0.card := by
  let degO : V → ℕ := fun u => (Finset.univ.filter (fun x : Fin 21 => G.Adj u (f x))).card
  have hH0_ne : H0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0H, hu0_max⟩ := Finset.exists_max_image H0 degO hH0_ne
  by_cases hu0_le5 : degO u0 ≤ 5
  · calc ∑ u ∈ H0, degO u ≤ ∑ _u ∈ H0, 5 := Finset.sum_le_sum (fun u hu => le_trans (hu0_max u hu) hu0_le5)
      _ = 5 * H0.card := by simp [mul_comm]
  let H1 := H0.erase u0
  have hH1_card : H1.card = H0.card - 1 := Finset.card_erase_of_mem hu0H
  have hH1_ne : H1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0H1, hv0_max⟩ := Finset.exists_max_image H1 degO hH1_ne
  have hv0H : v0 ∈ H0 := (Finset.mem_erase.mp hv0H1).2
  have hv0_ne : v0 ≠ u0 := (Finset.mem_erase.mp hv0H1).1
  let toFin : ZMod 21 → Fin 21 := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod 21) (r : ℕ) (hr : r < 21), toFin (z + (r : ZMod 21)) = toFin z + ⟨r, hr⟩ := fun z r hr => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, Fin.val_add, ZMod.val_natCast_of_lt hr]
  let Az : Finset (ZMod 21) := Finset.univ.filter (fun z => G.Adj u0 (f (toFin z)))
  let Bz : Finset (ZMod 21) := Finset.univ.filter (fun z => G.Adj v0 (f (toFin z)))
  have hAcard : Az.card = degO u0 := by
    refine Finset.card_bij (fun z _ => toFin z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun a _ b _ h => ZMod.val_injective 21 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 21), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hBcard : Bz.card = degO v0 := by
    refine Finset.card_bij (fun z _ => toFin z)
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun a _ b _ h => ZMod.val_injective 21 (congrArg Fin.val h))
      (fun x hx => ⟨(x.val : ZMod 21), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        convert (Finset.mem_filter.mp hx).2 using 2; apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩,
        by apply Fin.ext; exact ZMod.val_natCast_of_lt x.isLt⟩)
  have hno4 : ∀ w ∈ H0, let Wz : Finset (ZMod 21) := Finset.univ.filter (fun z => G.Adj w (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro w hw Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hx4).2
    have h4eq : toFin (x + 4) = toFin x + ⟨4, by omega⟩ := by have := htoFin_add x 4 (by omega); simpa using this
    rw [h4eq] at h2
    exact single_no_gap_d2 (k := 9) (d := 2) (by omega) (by omega) hno hfinj hcyc (hdisj w hw) h1 h2
  have hu0_le10 : degO u0 ≤ 10 := by
    have hdisj4 : Disjoint Az (Az.image (· + 4)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact hno4 u0 hu0H x hx hz1
    have hle := Finset.card_le_univ (Az ∪ Az.image (· + 4))
    rw [Finset.card_union_of_disjoint hdisj4, Finset.card_image_of_injective _ (add_left_injective (4 : ZMod 21)),
        ZMod.card, hAcard] at hle; omega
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
    exact GraphLib.williamson_panconnected H0.card (G.induce (H0 : Set V)) hcardH (by omega) hdegH
  have hforb_path : ∀ l : ℕ, 2 ≤ l → l ≤ 5 →
      ∀ x ∈ Az, ∀ y ∈ Bz, y ≠ x + ((l + 4 : ℕ) : ZMod 21) ∧ y ≠ x + ((17 - l : ℕ) : ZMod 21) := by
    intro l hl1 hl2 x hx y hy
    have hne_sub : (⟨u0, hu0H⟩ : ↑H0) ≠ ⟨v0, hv0H⟩ := fun h => hv0_ne (congrArg Subtype.val h).symm
    have hp1 := hpan _ _ hne_sub l hl1 (by omega)
    have hp2 := hpan _ _ hne_sub.symm l hl1 (by omega)
    have hux := (Finset.mem_filter.mp hx).2; have hvy := (Finset.mem_filter.mp hy).2
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have hyf : toFin y = toFin x + ⟨l + 4, by omega⟩ := by rw [heq]; exact htoFin_add x (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 21) (n := 19) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisj hp1 hyf hux hvy)
    · have hxf : toFin x = toFin y + ⟨l + 4, by omega⟩ := by
        have hx' : x = y + ((l + 4 : ℕ) : ZMod 21) := by
          have h21 : ((17 - l : ℕ) : ZMod 21) + ((l + 4 : ℕ) : ZMod 21) = 0 := by
            rw [← Nat.cast_add, show 17 - l + (l + 4) = 21 by omega, ZMod.natCast_self]
          linear_combination -heq - h21
        rw [hx']; exact htoFin_add y (l + 4) (by omega)
      exact hno (cycle_of_path_and_arc (L := 21) (n := 19) (l := l) (r := l + 4)
        (by omega) (by omega) (by omega) (by omega) (by omega) hfinj hcyc hdisj hp2 hxf hvy hux)
  have hv0_le4 : degO v0 ≤ 4 := by
    by_contra hgt; push Not at hgt
    refine btWillGen_sound (L := 21) (by omega) 16 6 4 (by decide) [6, 7, 8, 9, 12, 13, 14, 15] bt21_6_ok Az Bz
      (hno4 u0 hu0H) (hno4 v0 hv0H) (fun x hx y hy r hr => ?_) (by omega) (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hforb_path 2 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 3 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 4 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 5 (by omega) (by omega) x hx y hy).1
    · exact (hforb_path 5 (by omega) (by omega) x hx y hy).2
    · exact (hforb_path 4 (by omega) (by omega) x hx y hy).2
    · exact (hforb_path 3 (by omega) (by omega) x hx y hy).2
    · exact (hforb_path 2 (by omega) (by omega) x hx y hy).2
  have hsum_split : ∑ u ∈ H0, degO u = degO u0 + ∑ u ∈ H1, degO u := (Finset.add_sum_erase H0 degO hu0H).symm
  have hrest : ∑ u ∈ H1, degO u ≤ H1.card * 4 := by
    calc ∑ u ∈ H1, degO u ≤ ∑ _u ∈ H1, 4 := Finset.sum_le_sum (fun u hu => le_trans (hv0_max u hu) hv0_le4)
      _ = H1.card * 4 := by simp
  change ∑ u ∈ H0, degO u ≤ 5 * H0.card; rw [hsum_split]; omega

end OddWillCross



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

namespace OddProofSubA11_23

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

private def a0Val (L d : ℕ) : ℕ :=
  min ((L - 1) / 2) ((4 * L) / (d + 6))

private def crRVal (L d r : ℕ) : ℕ :=
  if r = 0 then 0
  else if d = 2 ∧ L = 13 then (if r = 1 then 48 else 32 * r + 8)
  else if d = 2 ∧ L = 15 then 40 * r + 16
  else if d = 2 ∧ L = 17 then 56 * r + 8
  else if d = 2 ∧ L = 19 then 56 * r + 16
  else if d = 2 ∧ L = 21 then 56 * r + 24
  else min (8 * a0Val L d * r) ((3 * L + 14) * r + L)

private def tp2d2Val (L : ℕ) : ℕ :=
  if L = 13 then 4
  else if L = 15 then 4
  else if L = 17 then 5
  else if L = 21 ∨ L = 23 ∨ L = 29 then (L + 2) / 3
  else (L + 4) / 3

private def faVal (k t m' : ℕ) : ℕ :=
  if m' ≤ t then m' * (m' - 1) / 2
  else if m' ≤ 2 * k then
    t * (t - 1) / 2 + ((m' + 1) / 2) * ((m' + 2) / 2) - ((t + 1) / 2) * ((t + 2) / 2)
  else
    t * (t - 1) / 2 + k * (k + 1) - ((t + 1) / 2) * ((t + 2) / 2) + k * (m' - 2 * k)

private def tp2Val (L d : ℕ) : ℕ :=
  if d = 2 then tp2d2Val L
  else if d = 4 then (L - 1) / 3
  else if d = 6 then (2 * L) / 7
  else L / 4

private def tp4Val (L d : ℕ) : ℕ :=
  if d = 2 then
    if L = 23 then 7
    else if L = 27 then 8
    else if L = 29 then 9
    else if L = 31 then 10
    else min (tp2Val L d) ((5 * L) / 14)
  else if d = 4 then min (tp2Val L d) ((2 * L) / 7)
  else tp2Val L d

private lemma tp4Val_le_tp2Val (L d : ℕ) (hL : 13 ≤ L) : tp4Val L d ≤ tp2Val L d := by
  unfold tp4Val tp2Val tp2d2Val
  split_ifs <;> omega

private def pmVal (L d : ℕ) : ℕ → ℕ
  | 0 => 0
  | hb + 1 => max (pmVal L d hb) (crRVal L d (hb + 1) / 8 - (hb + 1) * tp2Val L d)

private lemma pmVal_sound (L d hb x : ℕ) (hx : x ≤ hb) :
    crRVal L d x / 8 ≤ x * tp2Val L d + pmVal L d hb := by
  induction hb with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp [crRVal, pmVal]
  | succ hb ih =>
    dsimp only [pmVal]
    by_cases hxe : x = hb + 1
    · subst hxe
      have hle : crRVal L d (hb + 1) / 8 - (hb + 1) * tp2Val L d ≤
          max (pmVal L d hb) (crRVal L d (hb + 1) / 8 - (hb + 1) * tp2Val L d) := le_max_right _ _
      omega
    · have h1 := ih (by omega)
      have h2 : pmVal L d hb ≤ max (pmVal L d hb) (crRVal L d (hb + 1) / 8 - (hb + 1) * tp2Val L d) := le_max_left _ _
      omega

private def eHCapTbl : Array ℕ := #[0, 0, 1, 3, 6, 9, 11, 14, 16, 19, 22, 25, 28, 32, 35, 38, 42, 46, 50, 53, 57, 61, 66, 70, 74, 78, 83, 87, 92, 96, 101, 106, 111, 116, 121, 126, 131, 136, 141, 147]

private def eHCap (h : ℕ) : ℕ := eHCapTbl.getD h 0

private lemma eHCapTbl_ok :
    (List.range 40).all (fun h =>
      let e := eHCapTbl.getD h 0
      decide (h * (h - 1) < 2 * (e + 1) ∨ h * h * (h - 1) + 5 * h * (e + 1) < 4 * (e + 1) * (e + 1))) = true := by
  decide +kernel

private lemma eHCap_sound (h eH : ℕ) (hh : h ≤ 39) (he1 : 2 * eH ≤ h * (h - 1))
    (he2 : 4 * eH * eH ≤ h * h * (h - 1) + 5 * h * eH) :
    eH ≤ eHCap h := by
  by_contra hgt; push Not at hgt; unfold eHCap at hgt
  have hchk := List.all_eq_true.mp eHCapTbl_ok h (List.mem_range.mpr (by omega))
  dsimp only at hchk; rw [decide_eq_true_eq] at hchk
  set e := eHCapTbl.getD h 0
  have ha1 : 2 * (e + 1) ≤ h * (h - 1) := by omega
  have ha2 : 4 * (e + 1) * (e + 1) ≤ h * h * (h - 1) + 5 * h * (e + 1) := by
    by_cases h4a : 4 * (e + 1) ≤ 5 * h
    · have : 4 * (e + 1) * (e + 1) ≤ 5 * h * (e + 1) := Nat.mul_le_mul_right (e + 1) h4a
      omega
    · have hbz : 4 * (eH : ℤ) * (eH : ℤ) ≤ (h : ℤ) * (h : ℤ) * ((h - 1 : ℕ) : ℤ) + 5 * (h : ℤ) * (eH : ℤ) := by exact_mod_cast he2
      have habz : ((e + 1 : ℕ) : ℤ) ≤ (eH : ℤ) := by exact_mod_cast (show e + 1 ≤ eH by omega)
      have h4az : 5 * (h : ℤ) ≤ 4 * ((e + 1 : ℕ) : ℤ) := by omega
      have hres : 4 * ((e + 1 : ℕ) : ℤ) * ((e + 1 : ℕ) : ℤ) ≤ (h : ℤ) * (h : ℤ) * ((h - 1 : ℕ) : ℤ) + 5 * (h : ℤ) * ((e + 1 : ℕ) : ℤ) := by nlinarith
      exact_mod_cast hres
  omega

private def e3CapTbl : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38],
  #[0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38],
  #[0, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41],
  #[0, 4, 5, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44],
  #[0, 5, 6, 8, 10, 12, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48],
  #[0, 6, 7, 9, 12, 14, 16, 18, 20, 21, 23, 24, 25, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52],
  #[0, 7, 8, 10, 13, 15, 18, 21, 22, 24, 26, 27, 29, 30, 32, 33, 35, 36, 37, 39, 40, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 54, 56],
  #[0, 8, 9, 12, 14, 17, 20, 22, 25, 27, 29, 30, 32, 34, 35, 37, 38, 40, 42, 43, 44, 46, 47, 49, 50, 51, 53, 54, 56, 57, 58, 59],
  #[0, 9, 10, 13, 15, 18, 21, 24, 27, 30, 32, 34, 36, 37, 39, 41, 42, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 62, 63],
  #[0, 10, 11, 14, 17, 20, 23, 26, 29, 32, 35, 37, 39, 41, 43, 45, 46, 48, 50, 51, 53, 55, 56, 58, 60, 61, 63, 64, 66, 67],
  #[0, 11, 12, 15, 18, 21, 24, 27, 30, 34, 37, 40, 42, 44, 46, 48, 50, 52, 54, 56, 57, 59, 61, 63, 64, 66, 68, 69, 71],
  #[0, 12, 13, 16, 19, 22, 25, 29, 32, 36, 39, 42, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 67, 69, 71, 73, 74],
  #[0, 13, 14, 17, 20, 23, 27, 30, 34, 37, 41, 44, 48, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78],
  #[0, 14, 15, 18, 21, 25, 28, 32, 35, 39, 43, 46, 50, 54, 57, 60, 62, 64, 66, 69, 71, 73, 75, 77, 79, 81],
  #[0, 15, 16, 19, 22, 26, 30, 33, 37, 41, 45, 48, 52, 56, 60, 64, 66, 68, 71, 73, 75, 77, 79, 81, 84],
  #[0, 16, 17, 20, 24, 27, 31, 35, 38, 42, 46, 50, 54, 58, 62, 66, 70, 72, 75, 77, 80, 82, 84, 86],
  #[0, 17, 18, 21, 25, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 77, 79, 82, 84, 86, 89],
  #[0, 18, 19, 22, 26, 30, 33, 37, 42, 46, 50, 54, 58, 62, 66, 71, 75, 79, 83, 86, 88, 91],
  #[0, 19, 20, 23, 27, 31, 35, 39, 43, 47, 51, 56, 60, 64, 69, 73, 77, 82, 86, 90, 93],
  #[0, 20, 21, 24, 28, 32, 36, 40, 44, 49, 53, 57, 62, 66, 71, 75, 80, 84, 88, 93],
  #[0, 21, 22, 25, 29, 33, 37, 42, 46, 50, 55, 59, 64, 68, 73, 77, 82, 86, 91],
  #[0, 22, 23, 26, 30, 34, 38, 43, 47, 52, 56, 61, 66, 70, 75, 79, 84, 89],
  #[0, 23, 24, 27, 31, 35, 40, 44, 49, 53, 58, 63, 67, 72, 77, 81, 86],
  #[0, 24, 25, 28, 32, 36, 41, 45, 50, 55, 60, 64, 69, 74, 79, 84],
  #[0, 25, 26, 30, 33, 38, 42, 47, 51, 56, 61, 66, 71, 76, 81],
  #[0, 26, 27, 31, 34, 39, 43, 48, 53, 58, 63, 68, 73, 78],
  #[0, 27, 28, 32, 36, 40, 45, 49, 54, 59, 64, 69, 74],
  #[0, 28, 29, 33, 37, 41, 46, 51, 56, 61, 66, 71],
  #[0, 29, 30, 34, 38, 42, 47, 52, 57, 62, 67],
  #[0, 30, 31, 35, 39, 43, 48, 53, 58, 63],
  #[0, 31, 32, 36, 40, 44, 49, 54, 59],
  #[0, 32, 33, 37, 41, 45, 50, 56],
  #[0, 33, 34, 38, 42, 47, 52],
  #[0, 34, 35, 39, 43, 48],
  #[0, 35, 36, 40, 44],
  #[0, 36, 37, 41],
  #[0, 37, 38],
  #[0, 38],
  #[0]
]

private def e3Cap (h r3 : ℕ) : ℕ := (e3CapTbl.getD h #[]).getD r3 0

private lemma e3CapTbl_ok :
    (List.range 40).all (fun h =>
      (List.range (40 - h)).all (fun r3 =>
        let e := (e3CapTbl.getD h #[]).getD r3 0
        decide (h * r3 < e + 1 ∨
          r3 * h * (h - 1) + r3 * (e + 1) < (e + 1) * (e + 1) ∨
          h * r3 * (r3 - 1) + h * (e + 1) < (e + 1) * (e + 1)))) = true := by
  decide +kernel

private lemma e3Cap_sound (h r3 E3 : ℕ) (hhr : h + r3 ≤ 39)
    (h1 : E3 ≤ h * r3)
    (h2 : E3 * E3 ≤ r3 * h * (h - 1) + r3 * E3)
    (h3 : E3 * E3 ≤ h * r3 * (r3 - 1) + h * E3) :
    E3 ≤ e3Cap h r3 := by
  by_contra hgt; push Not at hgt; unfold e3Cap at hgt
  have hchk1 := List.all_eq_true.mp e3CapTbl_ok h (List.mem_range.mpr (by omega))
  have hchk := List.all_eq_true.mp hchk1 r3 (List.mem_range.mpr (by omega))
  dsimp only at hchk; rw [decide_eq_true_eq] at hchk
  set e := (e3CapTbl.getD h #[]).getD r3 0
  have ha1 : e + 1 ≤ h * r3 := by omega
  have ha2 : (e + 1) * (e + 1) ≤ r3 * h * (h - 1) + r3 * (e + 1) := by
    by_cases ha : e + 1 ≤ r3
    · have : (e + 1) * (e + 1) ≤ r3 * (e + 1) := Nat.mul_le_mul_right (e + 1) ha; omega
    · have hbz : (E3 : ℤ) * (E3 : ℤ) ≤ (r3 : ℤ) * (h : ℤ) * ((h - 1 : ℕ) : ℤ) + (r3 : ℤ) * (E3 : ℤ) := by exact_mod_cast h2
      have habz : ((e + 1 : ℕ) : ℤ) ≤ (E3 : ℤ) := by exact_mod_cast (show e + 1 ≤ E3 by omega)
      have hrz : (r3 : ℤ) ≤ ((e + 1 : ℕ) : ℤ) := by omega
      have hres : ((e + 1 : ℕ) : ℤ) * ((e + 1 : ℕ) : ℤ) ≤ (r3 : ℤ) * (h : ℤ) * ((h - 1 : ℕ) : ℤ) + (r3 : ℤ) * ((e + 1 : ℕ) : ℤ) := by nlinarith
      exact_mod_cast hres
  have ha3 : (e + 1) * (e + 1) ≤ h * r3 * (r3 - 1) + h * (e + 1) := by
    by_cases ha : e + 1 ≤ h
    · have : (e + 1) * (e + 1) ≤ h * (e + 1) := Nat.mul_le_mul_right (e + 1) ha; omega
    · have hbz : (E3 : ℤ) * (E3 : ℤ) ≤ (h : ℤ) * (r3 : ℤ) * ((r3 - 1 : ℕ) : ℤ) + (h : ℤ) * (E3 : ℤ) := by exact_mod_cast h3
      have habz : ((e + 1 : ℕ) : ℤ) ≤ (E3 : ℤ) := by exact_mod_cast (show e + 1 ≤ E3 by omega)
      have hhz : (h : ℤ) ≤ ((e + 1 : ℕ) : ℤ) := by omega
      have hres : ((e + 1 : ℕ) : ℤ) * ((e + 1 : ℕ) : ℤ) ≤ (h : ℤ) * (r3 : ℤ) * ((r3 - 1 : ℕ) : ℤ) + (h : ℤ) * ((e + 1 : ℕ) : ℤ) := by nlinarith
      exact_mod_cast hres
  omega

private def eHRCapTbl : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38],
  #[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74],
  #[0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73],
  #[0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72],
  #[0, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71],
  #[0, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70],
  #[0, 7, 9, 11, 13, 15, 18, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71],
  #[0, 8, 10, 12, 14, 17, 20, 22, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71],
  #[0, 9, 11, 13, 15, 18, 21, 24, 27, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72],
  #[0, 10, 12, 14, 17, 20, 23, 26, 29, 32, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73],
  #[0, 11, 13, 15, 18, 21, 24, 27, 30, 34, 37, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74],
  #[0, 12, 14, 16, 19, 22, 25, 29, 32, 36, 39, 42, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76],
  #[0, 13, 15, 17, 20, 23, 27, 30, 34, 37, 41, 44, 48, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78],
  #[0, 14, 16, 18, 21, 25, 28, 32, 35, 39, 43, 46, 50, 54, 57, 60, 62, 64, 66, 69, 71, 73, 75, 77, 79, 81],
  #[0, 15, 17, 19, 22, 26, 30, 33, 37, 41, 45, 48, 52, 56, 60, 64, 66, 68, 71, 73, 75, 77, 79, 81, 84],
  #[0, 16, 18, 20, 24, 27, 31, 35, 38, 42, 46, 50, 54, 58, 62, 66, 70, 72, 75, 77, 80, 82, 84, 86],
  #[0, 17, 19, 21, 25, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 77, 79, 82, 84, 86, 89],
  #[0, 18, 20, 22, 26, 30, 33, 37, 42, 46, 50, 54, 58, 62, 66, 71, 75, 79, 83, 86, 88, 91],
  #[0, 19, 21, 23, 27, 31, 35, 39, 43, 47, 51, 56, 60, 64, 69, 73, 77, 82, 86, 90, 93],
  #[0, 20, 22, 24, 28, 32, 36, 40, 44, 49, 53, 57, 62, 66, 71, 75, 80, 84, 88, 93],
  #[0, 21, 23, 25, 29, 33, 37, 42, 46, 50, 55, 59, 64, 68, 73, 77, 82, 86, 91],
  #[0, 22, 24, 26, 30, 34, 38, 43, 47, 52, 56, 61, 66, 70, 75, 79, 84, 89],
  #[0, 23, 25, 27, 31, 35, 40, 44, 49, 53, 58, 63, 67, 72, 77, 81, 86],
  #[0, 24, 26, 28, 32, 36, 41, 45, 50, 55, 60, 64, 69, 74, 79, 84],
  #[0, 25, 27, 30, 33, 38, 42, 47, 51, 56, 61, 66, 71, 76, 81],
  #[0, 26, 28, 31, 34, 39, 43, 48, 53, 58, 63, 68, 73, 78],
  #[0, 27, 29, 32, 36, 40, 45, 49, 54, 59, 64, 69, 74],
  #[0, 28, 30, 33, 37, 41, 46, 51, 56, 61, 66, 71],
  #[0, 29, 31, 34, 38, 42, 47, 52, 57, 62, 67],
  #[0, 30, 32, 35, 39, 43, 48, 53, 58, 63],
  #[0, 31, 33, 36, 40, 44, 49, 54, 59],
  #[0, 32, 34, 37, 41, 45, 50, 56],
  #[0, 33, 35, 38, 42, 47, 52],
  #[0, 34, 36, 39, 43, 48],
  #[0, 35, 37, 40, 44],
  #[0, 36, 38, 41],
  #[0, 37, 39],
  #[0, 38],
  #[0]
]

private def eHRCap (h r : ℕ) : ℕ := (eHRCapTbl.getD h #[]).getD r 0

private lemma eHRCapTbl_ok :
    (List.range 40).all (fun h =>
      (List.range (40 - h)).all (fun r =>
        let cap := (eHRCapTbl.getD h #[]).getD r 0
        decide (min (h * r) (2 * r) ≤ cap) &&
        (List.range (r + 1)).all (fun r3 =>
          let e3 := (e3CapTbl.getD h #[]).getD r3 0
          decide (e3 < 3 * r3 ∨ min (h * (r - r3)) (2 * (r - r3)) + e3 ≤ cap)))) = true := by
  decide +kernel

private lemma eHRCap_sound (h r r3 E3 : ℕ) (hhr : h + r ≤ 39) (hr3 : r3 ≤ r)
    (h3le : 3 * r3 ≤ E3) (hE3 : E3 ≤ e3Cap h r3) :
    min (h * (r - r3)) (2 * (r - r3)) + E3 ≤ eHRCap h r := by
  have h1 := List.all_eq_true.mp eHRCapTbl_ok h (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr (by omega))
  dsimp only at h2
  rw [Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.mp h2.2 r3 (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at h3
  unfold e3Cap at hE3; unfold eHRCap
  omega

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
    if 2 ≤ dp ∧ dp ≤ 12 ∧ dp + 7 ≤ 2 * kp ∧ dp + 6 ≤ t ∧ t ≤ 2 * kp ∧ t ≤ L + dp + 7 ∧ 5 ≤ kp then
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
  let r0 := min (willCrOne k d t a0) (min (willCrOne (k + (d - 2) / 2) 2 t a0) (crRVal L d t / 8))
  let r1 := if d = 2 ∧ L = 17 ∧ 5 ≤ t then min r0 (4 * t) else r0
  let r2 := if d = 2 ∧ L = 19 ∧ 6 ≤ t then min r1 (5 * t) else r1
  if d = 2 ∧ L = 21 ∧ 6 ≤ t then min r2 (5 * t) else r2

private def checkHtAux (k L1 d1 L2 d2 V t W base crH0 cr1_b cr2_b eS_b pm1 pm2 t1b t2b t1t t2t rhs hb : ℕ) :
    ℕ → ℕ → Bool
  | _, 0 => true
  | ht, fuel + 1 =>
    let eS_t :=
      if ht = 0 then eS_b
      else
        let eh := eHCap ht
        let ehr := eHRCap ht (V - ht)
        if 8 * (eh + ehr) ≤ 8 * k * ht + 8 * V - 8 * k + 4 * ht then
          min eS_b (faVal k t (V - ht) + eh + ehr)
        else eS_b
    let cr1_t := min cr1_b (W * t1t + ht * (t1b - t1t) + pm1)
    let cr2_t := min cr2_b (W * t2t + ht * (t2b - t2t) + pm2)
    if 6 * (base + eS_t + crH0 + cr1_t + cr2_t) < rhs then
      checkHtAux k L1 d1 L2 d2 V t W base crH0 cr1_b cr2_b eS_b pm1 pm2 t1b t2b t1t t2t rhs hb (ht + 1) fuel
    else false

private lemma checkHtAux_sound (k L1 d1 L2 d2 V t W base crH0 cr1_b cr2_b eS_b pm1 pm2 t1b t2b t1t t2t rhs hb : ℕ) :
    ∀ fuel ht0 ht : ℕ,
      checkHtAux k L1 d1 L2 d2 V t W base crH0 cr1_b cr2_b eS_b pm1 pm2 t1b t2b t1t t2t rhs hb ht0 fuel = true →
      ht0 ≤ ht → ht < ht0 + fuel →
      let eS_t :=
        if ht = 0 then eS_b
        else
          let eh := eHCap ht
          let ehr := eHRCap ht (V - ht)
          if 8 * (eh + ehr) ≤ 8 * k * ht + 8 * V - 8 * k + 4 * ht then
            min eS_b (faVal k t (V - ht) + eh + ehr)
          else eS_b
      let cr1_t := min cr1_b (W * t1t + ht * (t1b - t1t) + pm1)
      let cr2_t := min cr2_b (W * t2t + ht * (t2b - t2t) + pm2)
      6 * (base + eS_t + crH0 + cr1_t + cr2_t) < rhs := by
  intro fuel; induction fuel with
  | zero => intro ht0 ht _ h1 h2; omega
  | succ fuel ih =>
    intro ht0 ht hok hge hlt
    dsimp only [checkHtAux] at hok
    by_cases hlt0 : 6 * (base + (if ht0 = 0 then eS_b
        else if 8 * (eHCap ht0 + eHRCap ht0 (V - ht0)) ≤ 8 * k * ht0 + 8 * V - 8 * k + 4 * ht0 then
          min eS_b (faVal k t (V - ht0) + eHCap ht0 + eHRCap ht0 (V - ht0))
        else eS_b) + crH0 + min cr1_b (W * t1t + ht0 * (t1b - t1t) + pm1) + min cr2_b (W * t2t + ht0 * (t2b - t2t) + pm2)) < rhs
    · rw [if_pos hlt0] at hok
      by_cases heq : ht = ht0
      · subst heq; exact hlt0
      · exact ih (ht0 + 1) ht hok (by omega) (by omega)
    · rw [if_neg hlt0] at hok; exact Bool.noConfusion hok

private def checkHbAux (k L1 d1 L2 d2 V t W base crH0 cr1_max cr2_max t1b t2b t1t t2t rhs : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, 0 => true
  | hb, pm1, pm2, fuel + 1 =>
    let eS_b :=
      if hb = 0 then faVal k t V
      else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2)
    let cr1_b := min cr1_max (W * t1b + pm1)
    let cr2_b := min cr2_max (W * t2b + pm2)
    let ok_this :=
      if 6 * (base + eS_b + crH0 + cr1_b + cr2_b) < rhs then true
      else checkHtAux k L1 d1 L2 d2 V t W base crH0 cr1_b cr2_b eS_b pm1 pm2 t1b t2b t1t t2t rhs hb hb (W + 1 - hb)
    if ok_this then
      let hb' := hb + 1
      let pm1' := max pm1 (crRVal L1 d1 hb' / 8 - hb' * t1b)
      let pm2' := max pm2 (crRVal L2 d2 hb' / 8 - hb' * t2b)
      checkHbAux k L1 d1 L2 d2 V t W base crH0 cr1_max cr2_max t1b t2b t1t t2t rhs hb' pm1' pm2' fuel
    else false

private lemma checkHbAux_sound (k L1 d1 L2 d2 V t W base crH0 cr1_max cr2_max rhs : ℕ) :
    ∀ fuel hb0 hb ht : ℕ,
      let t1b := tp2Val L1 d1
      let t2b := tp2Val L2 d2
      let t1t := tp4Val L1 d1
      let t2t := tp4Val L2 d2
      checkHbAux k L1 d1 L2 d2 V t W base crH0 cr1_max cr2_max t1b t2b t1t t2t rhs
        hb0 (pmVal L1 d1 hb0) (pmVal L2 d2 hb0) fuel = true →
      hb0 ≤ hb → hb < hb0 + fuel → hb ≤ ht → ht ≤ W →
      let pm1 := pmVal L1 d1 hb
      let pm2 := pmVal L2 d2 hb
      let eS_b :=
        if hb = 0 then faVal k t V
        else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2)
      let cr1_b := min cr1_max (W * t1b + pm1)
      let cr2_b := min cr2_max (W * t2b + pm2)
      let eS_t :=
        if ht = 0 then eS_b
        else
          let eh := eHCap ht
          let ehr := eHRCap ht (V - ht)
          if 8 * (eh + ehr) ≤ 8 * k * ht + 8 * V - 8 * k + 4 * ht then
            min eS_b (faVal k t (V - ht) + eh + ehr)
          else eS_b
      let cr1_t := min cr1_b (W * t1t + ht * (t1b - t1t) + pm1)
      let cr2_t := min cr2_b (W * t2t + ht * (t2b - t2t) + pm2)
      6 * (base + eS_t + crH0 + cr1_t + cr2_t) < rhs := by
  intro fuel; induction fuel with
  | zero => intro hb0 hb ht _ h1 h2 _ _; omega
  | succ fuel ih =>
    intro hb0 hb ht; dsimp only; intro hok hge hlt hbh hhtW
    rw [checkHbAux.eq_def] at hok; dsimp only at hok
    by_cases hbe : hb = hb0
    · subst hbe
      by_cases hfast : 6 * (base + (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2)) + crH0 +
          min cr1_max (W * tp2Val L1 d1 + pmVal L1 d1 hb) + min cr2_max (W * tp2Val L2 d2 + pmVal L2 d2 hb)) < rhs
      · have he_le : (if ht = 0 then (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2))
            else if 8 * (eHCap ht + eHRCap ht (V - ht)) ≤ 8 * k * ht + 8 * V - 8 * k + 4 * ht then
              min (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2))
                  (faVal k t (V - ht) + eHCap ht + eHRCap ht (V - ht))
            else (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2))) ≤
            (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2)) := by
          by_cases hht0 : ht = 0
          · rw [if_pos hht0]
          · rw [if_neg hht0]
            by_cases hg : 8 * (eHCap ht + eHRCap ht (V - ht)) ≤ 8 * k * ht + 8 * V - 8 * k + 4 * ht
            · rw [if_pos hg]; exact min_le_left _ _
            · rw [if_neg hg]
        have hc1_le : min (min cr1_max (W * tp2Val L1 d1 + pmVal L1 d1 hb))
            (W * tp4Val L1 d1 + ht * (tp2Val L1 d1 - tp4Val L1 d1) + pmVal L1 d1 hb) ≤
            min cr1_max (W * tp2Val L1 d1 + pmVal L1 d1 hb) := min_le_left _ _
        have hc2_le : min (min cr2_max (W * tp2Val L2 d2 + pmVal L2 d2 hb))
            (W * tp4Val L2 d2 + ht * (tp2Val L2 d2 - tp4Val L2 d2) + pmVal L2 d2 hb) ≤
            min cr2_max (W * tp2Val L2 d2 + pmVal L2 d2 hb) := min_le_left _ _
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 (by linarith only [he_le, hc1_le, hc2_le])) hfast
      · rw [if_neg hfast] at hok
        by_cases hhtok : checkHtAux k L1 d1 L2 d2 V t W base crH0
            (min cr1_max (W * tp2Val L1 d1 + pmVal L1 d1 hb)) (min cr2_max (W * tp2Val L2 d2 + pmVal L2 d2 hb))
            (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2))
            (pmVal L1 d1 hb) (pmVal L2 d2 hb) (tp2Val L1 d1) (tp2Val L2 d2) (tp4Val L1 d1) (tp4Val L2 d2) rhs hb hb (W + 1 - hb) = true
        · exact checkHtAux_sound k L1 d1 L2 d2 V t W base crH0 _ _ _ _ _ _ _ _ _ rhs hb (W + 1 - hb) hb ht hhtok hbh (by omega)
        · rw [if_neg hhtok] at hok; exact Bool.noConfusion hok
    · have hok_this : (if 6 * (base + (if hb0 = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb0) + (V - hb0) + hb0 / 2)) + crH0 +
          min cr1_max (W * tp2Val L1 d1 + pmVal L1 d1 hb0) + min cr2_max (W * tp2Val L2 d2 + pmVal L2 d2 hb0)) < rhs then true
          else checkHtAux k L1 d1 L2 d2 V t W base crH0
            (min cr1_max (W * tp2Val L1 d1 + pmVal L1 d1 hb0)) (min cr2_max (W * tp2Val L2 d2 + pmVal L2 d2 hb0))
            (if hb0 = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb0) + (V - hb0) + hb0 / 2))
            (pmVal L1 d1 hb0) (pmVal L2 d2 hb0) (tp2Val L1 d1) (tp2Val L2 d2) (tp4Val L1 d1) (tp4Val L2 d2) rhs hb0 hb0 (W + 1 - hb0)) = true := by
        by_contra hf; rw [if_neg hf] at hok; exact Bool.noConfusion hok
      rw [if_pos hok_this] at hok
      exact ih (hb0 + 1) hb ht hok (by omega) (by omega) hbh hhtW

private def checkUseH (k d1 d2 V t useH : ℕ) : Bool :=
  let n := 2 * k + 1
  let L1 := n + d1
  let L2 := n + d2
  let Vmax := 4 * n - 3 - L1 - L2
  let base := eOVal k L1 + eOVal k L2 + min (c12Val L1 L2) (crRVal L1 d1 L2 / 8) + k * (Vmax - V)
  let rhs := (4 * n - 3) * (4 * n - 4)
  let W := if useH = 1 then V - t else V
  let crH0 := if useH = 1 then willCrPair k d1 t + willCrPair k d2 t else 0
  let cr1_max := crRVal L1 d1 W / 8
  let cr2_max := crRVal L2 d2 W / 8
  if 6 * (base + faVal k t V + crH0 + cr1_max + cr2_max) < rhs then true
  else
    checkHbAux k L1 d1 L2 d2 V t W base crH0 cr1_max cr2_max
      (tp2Val L1 d1) (tp2Val L2 d2) (tp4Val L1 d1) (tp4Val L2 d2) rhs 0 0 0 (W + 1)

private def checkSubATuple (k d1 d2 V t : ℕ) : Bool :=
  if 4 ≤ t then
    checkUseH k d1 d2 V t 1 || checkUseH k d1 d2 V t 0
  else
    checkUseH k d1 d2 V t 0

private def checkSmallVTuple (k d1 d2 V : ℕ) : Bool :=
  let n := 2 * k + 1
  let L1 := n + d1
  let L2 := n + d2
  let Vmax := 4 * n - 3 - L1 - L2
  let base := eOVal k L1 + eOVal k L2 + min (c12Val L1 L2) (crRVal L1 d1 L2 / 8) + k * (Vmax - V)
  let rhs := (4 * n - 3) * (4 * n - 4)
  decide (6 * (base + V * (V - 1) / 2 + crRVal L1 d1 V / 8 + crRVal L2 d2 V / 8) < rhs)

private def checkSubAK (k : ℕ) : Bool :=
  let n := 2 * k + 1
  (List.range 6).all fun i1 =>
    let d1 := 2 * (i1 + 1)
    (List.range (6 - i1)).all fun j =>
      let d2 := d1 + 2 * j
      let L1 := n + d1
      let L2 := n + d2
      let Vmax := 4 * n - 3 - L1 - L2
      let smallOk := (List.range (min (2 * k) (Vmax + 1))).all fun V =>
        checkSmallVTuple k d1 d2 V
      let largeOk :=
        if Vmax < 2 * k then true
        else
          (List.range (Vmax + 1 - 2 * k)).all fun vi =>
            let V := 2 * k + vi
            (List.range (2 * k - 2)).all fun ti =>
              checkSubATuple k d1 d2 V (3 + ti)
      smallOk && largeOk

private lemma checkSubAK_5_ok : checkSubAK 5 = true := by decide +kernel
private lemma checkSubAK_6_ok : checkSubAK 6 = true := by decide +kernel
private lemma checkSubAK_7_ok : checkSubAK 7 = true := by decide +kernel
private lemma checkSubAK_8_ok : checkSubAK 8 = true := by decide +kernel
private lemma checkSubAK_9_ok : checkSubAK 9 = true := by decide +kernel
private lemma checkSubAK_10_ok : checkSubAK 10 = true := by decide +kernel
private lemma checkSubAK_11_ok : checkSubAK 11 = true := by decide +kernel

private lemma checkSubAK_of_range {k : ℕ} (hk1 : 5 ≤ k) (hk2 : k ≤ 11) :
    checkSubAK k = true := by
  by_cases hk5 : k = 5
  · subst hk5; exact checkSubAK_5_ok
  by_cases hk6 : k = 6
  · subst hk6; exact checkSubAK_6_ok
  by_cases hk7 : k = 7
  · subst hk7; exact checkSubAK_7_ok
  by_cases hk8 : k = 8
  · subst hk8; exact checkSubAK_8_ok
  by_cases hk9 : k = 9
  · subst hk9; exact checkSubAK_9_ok
  by_cases hk10 : k = 10
  · subst hk10; exact checkSubAK_10_ok
  · have hke : k = 11 := by omega
    subst hke; exact checkSubAK_11_ok

private lemma checkSmallV_of_all {k d1 d2 V : ℕ}
    (hk1 : 5 ≤ k) (hk2 : k ≤ 11)
    (hd1 : 2 ≤ d1) (hd12 : d1 ≤ d2) (hd2 : d2 ≤ 12) (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0)
    (hVlt : V < 2 * k) (hVmax : V ≤ 4 * (2 * k + 1) - 3 - (2 * k + 1 + d1) - (2 * k + 1 + d2)) :
    checkSmallVTuple k d1 d2 V = true := by
  have hk_ok := checkSubAK_of_range hk1 hk2
  unfold checkSubAK at hk_ok
  have h1 := List.all_eq_true.mp hk_ok (d1 / 2 - 1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 ((d2 - d1) / 2) (List.mem_range.mpr (by omega))
  dsimp only at h2
  rw [show 2 * (d1 / 2 - 1 + 1) = d1 by omega, show d1 + 2 * ((d2 - d1) / 2) = d2 by omega] at h2
  have hsm := (Bool.and_eq_true _ _).mp h2
  exact List.all_eq_true.mp hsm.1 V (List.mem_range.mpr (by omega))

private lemma checkSubATuple_of_all {k d1 d2 V t : ℕ}
    (hk1 : 5 ≤ k) (hk2 : k ≤ 11)
    (hd1 : 2 ≤ d1) (hd12 : d1 ≤ d2) (hd2 : d2 ≤ 12) (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0)
    (hVlo : 2 * k ≤ V) (hVmax : V ≤ 4 * (2 * k + 1) - 3 - (2 * k + 1 + d1) - (2 * k + 1 + d2))
    (ht1 : 3 ≤ t) (ht2 : t ≤ 2 * k) :
    checkSubATuple k d1 d2 V t = true := by
  have hk_ok := checkSubAK_of_range hk1 hk2
  unfold checkSubAK at hk_ok
  have h1 := List.all_eq_true.mp hk_ok (d1 / 2 - 1) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 ((d2 - d1) / 2) (List.mem_range.mpr (by omega))
  dsimp only at h2
  rw [show 2 * (d1 / 2 - 1 + 1) = d1 by omega, show d1 + 2 * ((d2 - d1) / 2) = d2 by omega] at h2
  have hlg := ((Bool.and_eq_true _ _).mp h2).2
  rw [if_neg (by omega)] at hlg
  have h3 := List.all_eq_true.mp hlg (V - 2 * k) (List.mem_range.mpr (by omega))
  rw [show 2 * k + (V - 2 * k) = V by omega] at h3
  have h4 := List.all_eq_true.mp h3 (t - 3) (List.mem_range.mpr (by omega))
  rwa [show 3 + (t - 3) = t by omega] at h4

private lemma apply_will_cr_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {kp dp t a0 : ℕ} (hk : 5 ≤ kp) (hd_lo : 2 ≤ dp) (hd_ev : dp % 2 = 0)
    (hno_all : ∀ L' : ℕ, Odd L' → 2 * kp + 1 ≤ L' → L' < 2 * kp + 1 + dp → ¬ (cycleGraph L' ⊑ G))
    (f : Fin (2 * kp + 1 + dp) ↪ V)
    (hcyc : ∀ i : Fin (2 * kp + 1 + dp), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * kp + 1 + dp), u ≠ f i)
    (hH0c : H0.card = t) (ht4 : 4 ≤ t)
    (hdeg : ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card)
    (ha0 : ∀ u ∈ H0, ((Finset.univ : Finset (Fin (2 * kp + 1 + dp))).filter (fun x => G.Adj u (f x))).card ≤ a0) :
    ∑ u ∈ H0, ((Finset.univ : Finset (Fin (2 * kp + 1 + dp))).filter (fun x => G.Adj u (f x))).card ≤
      willCrOne kp dp t a0 := by
  let L := 2 * kp + 1 + dp
  have : NeZero L := ⟨by omega⟩
  have hb0 : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card ≤ t * a0 := by
    calc ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card
        ≤ ∑ _u ∈ H0, a0 := Finset.sum_le_sum (fun u hu => ha0 u hu)
      _ = t * a0 := by rw [Finset.sum_const, smul_eq_mul, hH0c]
  have hno_np : ¬ (cycleGraph (2 * kp + 1) ⊑ G) := hno_all (2 * kp + 1) ⟨kp, rfl⟩ (le_refl _) (by omega)
  have hb1 : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card ≤
      if 4 ≤ t ∧ t ≤ L then
        let lo1 := dp + 4
        let hi1 := min (L - 1) (dp + t + 1)
        let lo2 := max 1 (2 * kp + 1 - t - 1)
        let hi2 := 2 * kp + 1 - 4
        let len :=
          if lo1 ≤ hi1 then
            if lo2 ≤ hi2 ∧ lo2 ≤ hi1 + 1 ∧ lo1 ≤ hi2 + 1 then max hi1 hi2 - min lo1 lo2 + 1
            else hi1 - lo1 + 1
          else 0
        if 0 < len ∧ len ≤ L + 1 then ((t - 1) * (L - len + 1)) / 2 + a0 else t * a0
      else t * a0 := by
    by_cases h1 : 4 ≤ t ∧ t ≤ L
    · rw [if_pos h1]
      let lo1 := dp + 4
      let hi1 := min (L - 1) (dp + t + 1)
      let lo2 := max 1 (2 * kp + 1 - t - 1)
      let hi2 := 2 * kp + 1 - 4
      let len :=
        if lo1 ≤ hi1 then
          if lo2 ≤ hi2 ∧ lo2 ≤ hi1 + 1 ∧ lo1 ≤ hi2 + 1 then max hi1 hi2 - min lo1 lo2 + 1
          else hi1 - lo1 + 1
        else 0
      by_cases h2 : 0 < len ∧ len ≤ L + 1
      · rw [if_pos h2]
        have hlo1_hi1 : lo1 ≤ hi1 := by by_contra hn; simp only [len, if_neg hn] at h2; omega
        by_cases hmerge : lo2 ≤ hi2 ∧ lo2 ≤ hi1 + 1 ∧ lo1 ≤ hi2 + 1
        · have hbound := OddWillCross.will_sym_1shift_bound (k := kp) (d := dp) hk hd_lo hno_np f.injective hcyc H0 hdisj
            (by omega) (by omega) (by rw [hH0c]; exact hdeg) a0 ha0 (min lo1 lo2) (max hi1 hi2)
            (by dsimp only [lo1, lo2]; omega) (by dsimp only [hi1, hi2, L]; omega) (by dsimp only [lo1, lo2, hi1, hi2]; omega)
            (fun r hr1 hr2 => by dsimp only [lo1, lo2, hi1, hi2, L] at *; rw [hH0c]; omega)
          rw [hH0c] at hbound
          rw [if_pos hlo1_hi1, if_pos hmerge]
          dsimp only [L, lo1, hi1, lo2, hi2] at hbound ⊢; omega
        · have hbound := OddWillCross.will_sym_1shift_bound (k := kp) (d := dp) hk hd_lo hno_np f.injective hcyc H0 hdisj
            (by omega) (by omega) (by rw [hH0c]; exact hdeg) a0 ha0 lo1 hi1
            (by dsimp only [lo1]; omega) (by dsimp only [hi1, L]; omega) hlo1_hi1
            (fun r hr1 hr2 => Or.inl (by dsimp only [lo1, hi1, L] at *; rw [hH0c]; omega))
          rw [hH0c] at hbound
          rw [if_pos hlo1_hi1, if_neg hmerge]
          dsimp only [L, lo1, hi1] at hbound ⊢; omega
      · rw [if_neg h2]; exact hb0
    · rw [if_neg h1]; exact hb0
  have hb2 : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card ≤
      if 2 ≤ dp ∧ dp ≤ 12 ∧ dp + 7 ≤ 2 * kp ∧ dp + 6 ≤ t ∧ t ≤ 2 * kp ∧ t ≤ L + dp + 7 ∧ 5 ≤ kp then
        ((t - 1) * (L - t + dp + 7) + 3 * a0) / 3
      else t * a0 := by
    by_cases h2 : 2 ≤ dp ∧ dp ≤ 12 ∧ dp + 7 ≤ 2 * kp ∧ dp + 6 ≤ t ∧ t ≤ 2 * kp ∧ t ≤ L + dp + 7 ∧ 5 ≤ kp
    · rw [if_pos h2]
      have hbound := OddWillCross.williamson_cross_edge_bound_cap (k := kp) (d := dp) hk h2.1 h2.2.1 h2.2.2.1
        hno_np f.injective hcyc H0 hdisj (by rw [hH0c]; exact h2.2.2.2.1) (by rw [hH0c]; exact h2.2.2.2.2.1)
        (by rw [hH0c]; exact hdeg) a0 ha0
      rw [hH0c] at hbound
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by rw [mul_comm]; exact hbound)
    · rw [if_neg h2]; exact hb0
  have hb3 : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card ≤
      if 4 ≤ t ∧ t ≤ 2 * kp - 1 ∧ dp + t + 2 ≤ L then
        let LW := dp + t + 2
        (L * (4 * (t - 1) + 4 * (LW / (dp + 6)) + min 4 (LW % (dp + 6)))) / LW
      else t * a0 := by
    split_ifs with h3
    · have hbound := OddWillCross.will_sliding_window_bound hk hd_lo hd_ev hno_all f.injective hcyc H0 hdisj
        (by omega) (by omega) (by rw [hH0c]; exact hdeg)
      dsimp only at hbound
      rw [hH0c] at hbound
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hbound)
    · exact hb0
  exact le_min hb0 (le_min hb1 (le_min hb2 hb3))

private lemma apply_will_cr_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d t : ℕ} (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_hi : d ≤ 12) (hd_ev : d % 2 = 0)
    (hno_all : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < 2 * k + 1 + d → ¬ (cycleGraph L' ⊑ G))
    (f : Fin (2 * k + 1 + d) ↪ V)
    (hcyc : ∀ i : Fin (2 * k + 1 + d), G.Adj (f i) (f (i + 1)))
    (H0 : Finset V) (hdisj : ∀ u ∈ H0, ∀ i : Fin (2 * k + 1 + d), u ≠ f i)
    (hH0c : H0.card = t) (ht4 : 4 ≤ t)
    (hdeg : ∀ u ∈ H0, (t + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card)
    (ha0 : ∀ u ∈ H0, ((Finset.univ : Finset (Fin (2 * k + 1 + d))).filter (fun x => G.Adj u (f x))).card ≤ a0Val (2 * k + 1 + d) d)
    (hcr : ∑ u ∈ H0, ((Finset.univ : Finset (Fin (2 * k + 1 + d))).filter (fun x => G.Adj u (f x))).card ≤ crRVal (2 * k + 1 + d) d t / 8) :
    ∑ u ∈ H0, ((Finset.univ : Finset (Fin (2 * k + 1 + d))).filter (fun x => G.Adj u (f x))).card ≤
      willCrPair k d t := by
  let L := 2 * k + 1 + d
  let a0 := a0Val L d
  have h1 := apply_will_cr_one (kp := k) (dp := d) (t := t) (a0 := a0) hk hd_lo hd_ev hno_all f hcyc H0 hdisj hH0c ht4 hdeg ha0
  have h2 : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card ≤
      willCrOne (k + (d - 2) / 2) 2 t a0 := by
    have hLeq : 2 * (k + (d - 2) / 2) + 1 + 2 = L := by omega
    let eFin : Fin (2 * (k + (d - 2) / 2) + 1 + 2) ≃ Fin L := finCongr hLeq
    let f' : Fin (2 * (k + (d - 2) / 2) + 1 + 2) ↪ V := eFin.toEmbedding.trans f
    have hcyc' : ∀ i, G.Adj (f' i) (f' (i + 1)) := by
      intro i
      have h1' : eFin (i + 1) = eFin i + 1 := by
        apply Fin.ext; simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_add, Fin.val_one', hLeq]
      change G.Adj (f (eFin i)) (f (eFin (i + 1)))
      rw [h1']; exact hcyc (eFin i)
    have hno' : ∀ L' : ℕ, Odd L' → 2 * (k + (d - 2) / 2) + 1 ≤ L' → L' < 2 * (k + (d - 2) / 2) + 1 + 2 → ¬ (cycleGraph L' ⊑ G) :=
      fun L' ho hlo hlt => hno_all L' ho (by omega) (by omega)
    have hdeg_eq : ∀ u : V, ((Finset.univ : Finset (Fin (2 * (k + (d - 2) / 2) + 1 + 2))).filter (fun x => G.Adj u (f' x))).card =
        ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card := by
      intro u
      refine Finset.card_bij (fun x _ => eFin x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => eFin.injective h)
        (fun y hy => ⟨eFin.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change G.Adj u (f (eFin (eFin.symm y))); rw [eFin.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩, eFin.apply_symm_apply y⟩)
    have hres := apply_will_cr_one (kp := k + (d - 2) / 2) (dp := 2) (t := t) (a0 := a0) (by omega) (by omega) (by omega)
      hno' f' hcyc' H0 (fun u hu i => hdisj u hu (eFin i)) hH0c ht4 hdeg (fun u hu => by rw [hdeg_eq u]; exact ha0 u hu)
    simpa only [hdeg_eq] using hres
  have hr0 : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card ≤
      min (willCrOne k d t a0) (min (willCrOne (k + (d - 2) / 2) 2 t a0) (crRVal L d t / 8)) :=
    le_min h1 (le_min h2 hcr)
  have hr1 : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card ≤
      if d = 2 ∧ L = 17 ∧ 5 ≤ t then min (min (willCrOne k d t a0) (min (willCrOne (k + (d - 2) / 2) 2 t a0) (crRVal L d t / 8))) (4 * t)
      else min (willCrOne k d t a0) (min (willCrOne (k + (d - 2) / 2) 2 t a0) (crRVal L d t / 8)) := by
    by_cases h17 : d = 2 ∧ L = 17 ∧ 5 ≤ t
    · rw [if_pos h17]; refine le_min hr0 ?_
      rcases h17 with ⟨hd2, hL17, ht5⟩
      have hk7 : k = 7 := by dsimp only [L] at hL17; omega
      subst hd2; subst hk7
      have hno15 : ¬ (cycleGraph 15 ⊑ G) := hno_all 15 ⟨7, rfl⟩ (by omega) (by omega)
      have hw17 := OddWillCross.will_L17_tge5 hno15 f.injective hcyc H0
        (fun u hu i => hdisj u hu i) (by omega) (by rw [hH0c]; exact hdeg)
      simpa [hH0c] using hw17
    · rw [if_neg h17]; exact hr0
  have hr2 : ∑ u ∈ H0, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card ≤
      if d = 2 ∧ L = 19 ∧ 6 ≤ t then min (if d = 2 ∧ L = 17 ∧ 5 ≤ t then min (min (willCrOne k d t a0) (min (willCrOne (k + (d - 2) / 2) 2 t a0) (crRVal L d t / 8))) (4 * t) else min (willCrOne k d t a0) (min (willCrOne (k + (d - 2) / 2) 2 t a0) (crRVal L d t / 8))) (5 * t)
      else (if d = 2 ∧ L = 17 ∧ 5 ≤ t then min (min (willCrOne k d t a0) (min (willCrOne (k + (d - 2) / 2) 2 t a0) (crRVal L d t / 8))) (4 * t) else min (willCrOne k d t a0) (min (willCrOne (k + (d - 2) / 2) 2 t a0) (crRVal L d t / 8))) := by
    by_cases h19 : d = 2 ∧ L = 19 ∧ 6 ≤ t
    · rw [if_pos h19]; refine le_min hr1 ?_
      rcases h19 with ⟨hd2, hL19, ht6⟩
      have hk8 : k = 8 := by dsimp only [L] at hL19; omega
      subst hd2; subst hk8
      have hno17 : ¬ (cycleGraph 17 ⊑ G) := hno_all 17 ⟨8, rfl⟩ (by omega) (by omega)
      have hw19 := OddWillCross.will_L19_tge6 hno17 f.injective hcyc H0
        (fun u hu i => hdisj u hu i) (by omega) (by rw [hH0c]; exact hdeg)
      simpa [hH0c] using hw19
    · rw [if_neg h19]; exact hr1
  dsimp only [willCrPair]
  by_cases h21 : d = 2 ∧ L = 21 ∧ 6 ≤ t
  · rw [if_pos h21]; refine le_min hr2 ?_
    rcases h21 with ⟨hd2, hL21, ht6⟩
    have hk9 : k = 9 := by dsimp only [L] at hL21; omega
    subst hd2; subst hk9
    have hno19 : ¬ (cycleGraph 19 ⊑ G) := hno_all 19 ⟨9, rfl⟩ (by omega) (by omega)
    have hw21 := OddWillCross.will_L21_tge6 hno19 f.injective hcyc H0
      (fun u hu i => hdisj u hu i) (by omega) (by rw [hH0c]; exact hdeg)
    simpa [hH0c] using hw21
  · rw [if_neg h21]; exact hr2

private lemma p2_peel_edges {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S H : Finset V) (hHS : H ⊆ S)
    (hno : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ (∃ w ∈ S, G.Adj u w ∧ G.Adj w v)) :
    2 * (G.induce (S : Set V)).edgeFinset.card ≤
      2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + 2 * (S.card - H.card) + H.card := by
  have hdisj : Disjoint (S \ H) H := Finset.sdiff_disjoint
  have hunion : (S \ H) ∪ H = S := Finset.sdiff_union_of_subset hHS
  have h2S := OddEdgeSplit.sum_induce_degrees_eq_twice_edges G S
  have h2R := OddEdgeSplit.sum_induce_degrees_eq_twice_edges G (S \ H)
  have h2H := OddEdgeSplit.sum_induce_degrees_eq_twice_edges G H
  have hdeg_sp : ∀ v : V, (S.filter (G.Adj v)).card = ((S \ H).filter (G.Adj v)).card + (H.filter (G.Adj v)).card := fun v => by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ← Finset.filter_union, hunion]
  have hsum_sp : ∑ v ∈ S, (S.filter (G.Adj v)).card =
      (∑ v ∈ S \ H, (S.filter (G.Adj v)).card) + (∑ v ∈ H, (S.filter (G.Adj v)).card) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsym : ∑ u ∈ H, ((S \ H).filter (G.Adj u)).card = ∑ w ∈ S \ H, (H.filter (G.Adj w)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => by
      by_cases h : G.Adj u w
      · simp [h, G.symm.symm _ _ h]
      · have hn : ¬ G.Adj w u := fun h' => h (G.symm.symm _ _ h'); simp [h, hn]))
  have hpart : 2 * (G.induce (S : Set V)).edgeFinset.card =
      2 * (G.induce ((S \ H : Finset V) : Set V)).edgeFinset.card + 2 * (G.induce (H : Set V)).edgeFinset.card +
      2 * ∑ w ∈ S \ H, (H.filter (G.Adj w)).card := by
    rw [← h2S, hsum_sp]; simp only [hdeg_sp, Finset.sum_add_distrib]
    rw [h2R, h2H, hsym]; ring
  have heH : 2 * (G.induce (H : Set V)).edgeFinset.card ≤ H.card := by
    rw [← h2H]
    calc ∑ u ∈ H, (H.filter (G.Adj u)).card
        ≤ ∑ _u ∈ H, 1 := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          by_contra hgt; push Not at hgt
          obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.mp hgt
          have h1 := Finset.mem_filter.mp hw1; have h2 := Finset.mem_filter.mp hw2
          exact hno w1 h1.1 w2 h2.1 hne ⟨u, hHS hu, h1.2.symm, h2.2⟩
      _ = H.card := by simp
  have hcr : ∑ w ∈ S \ H, (H.filter (G.Adj w)).card ≤ (S \ H).card := by
    calc ∑ w ∈ S \ H, (H.filter (G.Adj w)).card
        ≤ ∑ _w ∈ S \ H, 1 := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          by_contra hgt; push Not at hgt
          obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp hgt
          have h1 := Finset.mem_filter.mp hu1; have h2 := Finset.mem_filter.mp hu2
          exact hno u1 h1.1 u2 h2.1 hne ⟨w, (Finset.mem_sdiff.mp hw).1, h1.2.symm, h2.2⟩
      _ = (S \ H).card := by simp
  have hcard : (S \ H).card = S.card - H.card := Finset.card_sdiff_of_subset hHS
  omega

private lemma sum_deg_two_level {V : Type*} [DecidableEq V]
    (W : Finset V) (deg : V → ℕ) (L d hb ht : ℕ) (hL : 13 ≤ L)
    (hHb_card : (W.filter (fun v => tp2Val L d < deg v)).card ≤ hb)
    (hHt_card : (W.filter (fun v => tp4Val L d < deg v)).card ≤ ht)
    (hcrHb : 8 * ∑ v ∈ W.filter (fun v => tp2Val L d < deg v), deg v ≤
      crRVal L d (W.filter (fun v => tp2Val L d < deg v)).card) :
    ∑ v ∈ W, deg v ≤ W.card * tp4Val L d + ht * (tp2Val L d - tp4Val L d) + pmVal L d hb := by
  let t2 := tp2Val L d
  let t4 := tp4Val L d
  have ht42 : t4 ≤ t2 := tp4Val_le_tp2Val L d hL
  let Hb := W.filter (fun v => t2 < deg v)
  let Ht := W.filter (fun v => t4 < deg v)
  have hHb_sub : Hb ⊆ Ht := fun v hv => by
    have h := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨h.1, by omega⟩
  have hHt_sub : Ht ⊆ W := Finset.filter_subset _ W
  have hsplit1 : ∑ v ∈ W, deg v = ∑ v ∈ W \ Ht, deg v + ∑ v ∈ Ht, deg v := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hHt_sub]
  have hsplit2 : ∑ v ∈ Ht, deg v = ∑ v ∈ Ht \ Hb, deg v + ∑ v ∈ Hb, deg v := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hHb_sub]
  have hlow : ∑ v ∈ W \ Ht, deg v ≤ (W.card - Ht.card) * t4 := by
    calc ∑ v ∈ W \ Ht, deg v ≤ ∑ _v ∈ W \ Ht, t4 := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hmem := Finset.mem_sdiff.mp hv
          by_contra hgt; push Not at hgt
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hgt⟩)
      _ = (W \ Ht).card * t4 := by simp
      _ = (W.card - Ht.card) * t4 := by rw [Finset.card_sdiff_of_subset hHt_sub]
  have hmid : ∑ v ∈ Ht \ Hb, deg v ≤ (Ht.card - Hb.card) * t2 := by
    calc ∑ v ∈ Ht \ Hb, deg v ≤ ∑ _v ∈ Ht \ Hb, t2 := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hmem := Finset.mem_sdiff.mp hv
          by_contra hgt; push Not at hgt
          exact hmem.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem.1).1, hgt⟩)
      _ = (Ht \ Hb).card * t2 := by simp
      _ = (Ht.card - Hb.card) * t2 := by rw [Finset.card_sdiff_of_subset hHb_sub]
  have hhi : ∑ v ∈ Hb, deg v ≤ Hb.card * t2 + pmVal L d hb := by
    have hdiv : ∑ v ∈ Hb, deg v ≤ crRVal L d Hb.card / 8 := by
      change 8 * ∑ v ∈ Hb, deg v ≤ crRVal L d Hb.card at hcrHb; omega
    exact le_trans hdiv (pmVal_sound L d hb Hb.card hHb_card)
  have hHbHt : Hb.card ≤ Ht.card := Finset.card_le_card hHb_sub
  have hHtW : Ht.card ≤ W.card := Finset.card_le_card hHt_sub
  have hmul1 : (W.card - Ht.card) * t4 + Ht.card * t4 = W.card * t4 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hHtW]
  have hmul2 : (Ht.card - Hb.card) * t2 + Hb.card * t2 = Ht.card * t2 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hHbHt]
  have hmul3 : Ht.card * t2 = Ht.card * t4 + Ht.card * (t2 - t4) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le ht42]
  have hmul4 : Ht.card * (t2 - t4) ≤ ht * (t2 - t4) := Nat.mul_le_mul_right _ hHt_card
  change ∑ v ∈ W, deg v ≤ W.card * t4 + ht * (t2 - t4) + pmVal L d hb
  omega

private lemma sum_deg_one_level {V : Type*} [DecidableEq V]
    (W : Finset V) (deg : V → ℕ) (L d hb : ℕ)
    (hHb_card : (W.filter (fun v => tp2Val L d < deg v)).card ≤ hb)
    (hcrHb : 8 * ∑ v ∈ W.filter (fun v => tp2Val L d < deg v), deg v ≤
      crRVal L d (W.filter (fun v => tp2Val L d < deg v)).card) :
    ∑ v ∈ W, deg v ≤ W.card * tp2Val L d + pmVal L d hb := by
  let t2 := tp2Val L d
  let Hb := W.filter (fun v => t2 < deg v)
  have hHb_sub : Hb ⊆ W := Finset.filter_subset _ W
  have hsplit : ∑ v ∈ W, deg v = ∑ v ∈ W \ Hb, deg v + ∑ v ∈ Hb, deg v := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hHb_sub]
  have hlow : ∑ v ∈ W \ Hb, deg v ≤ (W.card - Hb.card) * t2 := by
    calc ∑ v ∈ W \ Hb, deg v ≤ ∑ _v ∈ W \ Hb, t2 := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hmem := Finset.mem_sdiff.mp hv
          by_contra hgt; push Not at hgt
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hgt⟩)
      _ = (W \ Hb).card * t2 := by simp
      _ = (W.card - Hb.card) * t2 := by rw [Finset.card_sdiff_of_subset hHb_sub]
  have hhi : ∑ v ∈ Hb, deg v ≤ Hb.card * t2 + pmVal L d hb := by
    have hdiv : ∑ v ∈ Hb, deg v ≤ crRVal L d Hb.card / 8 := by
      change 8 * ∑ v ∈ Hb, deg v ≤ crRVal L d Hb.card at hcrHb; omega
    exact le_trans hdiv (pmVal_sound L d hb Hb.card hHb_card)
  have hHbW : Hb.card ≤ W.card := Finset.card_le_card hHb_sub
  have hmul : (W.card - Hb.card) * t2 + Hb.card * t2 = W.card * t2 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hHbW]
  change ∑ v ∈ W, deg v ≤ W.card * t2 + pmVal L d hb
  omega

private lemma p2_free_of_gt_tp2 {m L d : ℕ} [NeZero L]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (U : Set (Fin m)) (S : Finset (Fin m)) (hSU : ∀ v ∈ S, v ∈ U)
    (hL_ge : 11 + d ≤ L) (hL_odd : Odd L) (hd_lo : 2 ≤ d) (hd_ev : d % 2 = 0)
    (f : Fin L ↪ Fin m) (hfU : ∀ j, f j ∈ U) (hcyc : ∀ j : Fin L, G.Adj (f j) (f (j + 1)))
    (hdisj : ∀ v ∈ S, ∀ j, f j ≠ v)
    (hno_all : ∀ L' : ℕ, Odd L' → L - d ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (hp2_d2 : d = 2 → ∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, u ≠ v → u ≠ w → w ≠ v → G.Adj u w → G.Adj w v →
      min ((Finset.univ : Finset (Fin L)).filter (fun i => G.Adj u (f i))).card
          ((Finset.univ : Finset (Fin L)).filter (fun i => G.Adj v (f i))).card ≤ tp2d2Val L)
    (W : Finset (Fin m)) (hWS : W ⊆ S) :
    let H := W.filter (fun v => tp2Val L d < ((Finset.univ : Finset (Fin L)).filter (fun i => G.Adj v (f i))).card)
    ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ (∃ w ∈ S, G.Adj u w ∧ G.Adj w v) := by
  intro H u hu v hv huv ⟨w, hwS, huw, hwv⟩
  have huW := (Finset.mem_filter.mp hu).1; have huD := (Finset.mem_filter.mp hu).2
  have hvW := (Finset.mem_filter.mp hv).1; have hvD := (Finset.mem_filter.mp hv).2
  have huS := hWS huW; have hvS := hWS hvW
  have hne_uw : u ≠ w := G.ne_of_adj huw
  have hne_wv : w ≠ v := G.ne_of_adj hwv
  have hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U) :=
    hno_all (L - 2) (by rcases hL_odd with ⟨q, rfl⟩; exact ⟨q - 1, by omega⟩) (by omega) (by omega)
  unfold tp2Val at huD hvD
  by_cases hd2 : d = 2
  · rw [if_pos hd2] at huD hvD
    have hbd := hp2_d2 hd2 u huS w hwS v hvS huv hne_uw hne_wv huw hwv
    omega
  · rw [if_neg hd2] at huD hvD
    have hno4 : ¬ (cycleGraph (L - 4) ⊑ G.induce U) :=
      hno_all (L - 4) (by rcases hL_odd with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩) (by omega) (by omega)
    by_cases hd4 : d = 4
    · rw [if_pos hd4] at huD hvD
      have hbd := OddP2P4.thm_p2_d4_odd_bound (by omega) hL_odd f hfU hcyc hno2 hno4
        u w v (hSU u huS) (hSU w hwS) (hSU v hvS) huv hne_uw hne_wv
        (hdisj u huS) (hdisj w hwS) (hdisj v hvS) huw hwv
      omega
    · rw [if_neg hd4] at huD hvD
      have hno6 : ¬ (cycleGraph (L - 6) ⊑ G.induce U) :=
        hno_all (L - 6) (by rcases hL_odd with ⟨q, rfl⟩; exact ⟨q - 3, by omega⟩) (by omega) (by omega)
      by_cases hd6 : d = 6
      · rw [if_pos hd6] at huD hvD
        have hbd := OddP2D6D8.thm_p2_d6_bound (by omega) hL_odd f hfU hcyc hno2 hno4 hno6
          u w v (hSU u huS) (hSU w hwS) (hSU v hvS) huv hne_uw hne_wv
          (hdisj u huS) (hdisj w hwS) (hdisj v hvS) huw hwv
        omega
      · rw [if_neg hd6] at huD hvD
        have hno8 : ¬ (cycleGraph (L - 8) ⊑ G.induce U) :=
          hno_all (L - 8) (by rcases hL_odd with ⟨q, rfl⟩; exact ⟨q - 4, by omega⟩) (by omega) (by omega)
        have hbd := OddP2D6D8.thm_p2_d8_bound (by omega) hL_odd f hfU hcyc hno2 hno4 hno6 hno8
          u w v (hSU u huS) (hSU w hwS) (hSU v hvS) huv hne_uw hne_wv
          (hdisj u huS) (hdisj w hwS) (hdisj v hvS) huw hwv
        omega

private lemma p2p4_free_of_gt_tp4 {m L d : ℕ} [NeZero L]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (U : Set (Fin m)) (S : Finset (Fin m)) (hSU : ∀ v ∈ S, v ∈ U)
    (hL_ge : 11 + d ≤ L) (hL_odd : Odd L) (hd_lo : 2 ≤ d) (hd_ev : d % 2 = 0)
    (f : Fin L ↪ Fin m) (hfU : ∀ j, f j ∈ U) (hcyc : ∀ j : Fin L, G.Adj (f j) (f (j + 1)))
    (hdisj : ∀ v ∈ S, ∀ j, f j ≠ v)
    (hno_all : ∀ L' : ℕ, Odd L' → L - d ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (hp2_d2 : d = 2 → ∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, u ≠ v → u ≠ w → w ≠ v → G.Adj u w → G.Adj w v →
      min ((Finset.univ : Finset (Fin L)).filter (fun i => G.Adj u (f i))).card
          ((Finset.univ : Finset (Fin L)).filter (fun i => G.Adj v (f i))).card ≤ tp2d2Val L)
    (W : Finset (Fin m)) (hWS : W ⊆ S) :
    let H := W.filter (fun v => tp4Val L d < ((Finset.univ : Finset (Fin L)).filter (fun i => G.Adj v (f i))).card)
    ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      (∃ w ∈ S, G.Adj u w ∧ G.Adj w v) →
      ¬ (∃ w1 ∈ S, ∃ w2 ∈ S, ∃ w3 ∈ S,
          u ≠ w1 ∧ u ≠ w2 ∧ u ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w1 ≠ v ∧ w2 ≠ w3 ∧ w2 ≠ v ∧ w3 ≠ v ∧
          G.Adj u w1 ∧ G.Adj w1 w2 ∧ G.Adj w2 w3 ∧ G.Adj w3 v) := by
  intro H u hu v hv huv ⟨w, hwS, huw, hwv⟩ ⟨w1, hw1S, w2, hw2S, w3, hw3S, hu1, hu2, hu3, h12, h13, h1v, h23, h2v, h3v, hp1, hp2, hp3, hp4⟩
  have huW := (Finset.mem_filter.mp hu).1; have huD := (Finset.mem_filter.mp hu).2
  have hvW := (Finset.mem_filter.mp hv).1; have hvD := (Finset.mem_filter.mp hv).2
  have huS := hWS huW; have hvS := hWS hvW
  have hne_uw : u ≠ w := G.ne_of_adj huw
  have hne_wv : w ≠ v := G.ne_of_adj hwv
  have hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U) :=
    hno_all (L - 2) (by rcases hL_odd with ⟨q, rfl⟩; exact ⟨q - 1, by omega⟩) (by omega) (by omega)
  by_cases hgt2 : tp2Val L d < ((Finset.univ : Finset (Fin L)).filter (fun i => G.Adj u (f i))).card ∧
                  tp2Val L d < ((Finset.univ : Finset (Fin L)).filter (fun i => G.Adj v (f i))).card
  · exact p2_free_of_gt_tp2 G U S hSU hL_ge hL_odd hd_lo hd_ev f hfU hcyc hdisj hno_all hp2_d2 W hWS
      u (Finset.mem_filter.mpr ⟨huW, hgt2.1⟩) v (Finset.mem_filter.mpr ⟨hvW, hgt2.2⟩) huv ⟨w, hwS, huw, hwv⟩
  · -- At least one of deg u, deg v is <= tp2Val L d; actually if tp4Val = tp2Val, hgt2 holds!
    by_cases hd2 : d = 2
    · by_cases hL13 : L = 13
      · have htp : tp4Val L d = tp2Val L d := by subst hd2 hL13; rfl
        rw [htp] at huD hvD; exact hgt2 ⟨huD, hvD⟩
      · have hL15 : 15 ≤ L := by rcases hL_odd with ⟨q, rfl⟩; omega
        have hbd := OddP2P4.thm_p2p4_d2_bound hL15 hL_odd f hfU hcyc hno2
          u w v w1 w2 w3 (hSU u huS) (hSU w hwS) (hSU v hvS) (hSU w1 hw1S) (hSU w2 hw2S) (hSU w3 hw3S)
          huv hne_uw hne_wv hu1 hu2 hu3 h12 h13 h1v h23 h2v h3v
          (hdisj u huS) (hdisj w hwS) (hdisj v hvS) (hdisj w1 hw1S) (hdisj w2 hw2S) (hdisj w3 hw3S)
          huw hwv hp1 hp2 hp3 hp4
        dsimp only at hbd
        unfold tp4Val at huD hvD
        rw [if_pos hd2] at huD hvD
        split_ifs at huD hvD with h23' h27' h29' h31'
        · have := hbd.2.1 h23'; omega
        · have := hbd.2.2.1 h27'; omega
        · have := hbd.2.2.2.1 h29'; omega
        · have := hbd.2.2.2.2 h31'; omega
        · have := hbd.1; omega
    · by_cases hd4 : d = 4
      · have hL15 : 15 ≤ L := by rcases hL_odd with ⟨q, rfl⟩; omega
        have hno4 : ¬ (cycleGraph (L - 4) ⊑ G.induce U) :=
          hno_all (L - 4) (by rcases hL_odd with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩) (by omega) (by omega)
        have hbd := OddP2P4.thm_p2p4_d4_bound hL15 hL_odd f hfU hcyc hno2 hno4
          u w v w1 w2 w3 (hSU u huS) (hSU w hwS) (hSU v hvS) (hSU w1 hw1S) (hSU w2 hw2S) (hSU w3 hw3S)
          huv hne_uw hne_wv hu1 hu2 hu3 h12 h13 h1v h23 h2v h3v
          (hdisj u huS) (hdisj w hwS) (hdisj v hvS) (hdisj w1 hw1S) (hdisj w2 hw2S) (hdisj w3 hw3S)
          huw hwv hp1 hp2 hp3 hp4
        unfold tp4Val at huD hvD
        rw [if_neg hd2, if_pos hd4] at huD hvD
        omega
      · have htp : tp4Val L d = tp2Val L d := by unfold tp4Val; rw [if_neg hd2, if_neg hd4]
        rw [htp] at huD hvD; exact hgt2 ⟨huD, hvD⟩

private lemma copy_univ_iff {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    SimpleGraph.cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ SimpleGraph.cycleGraph L ⊑ G := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => ⟨c x, Set.mem_univ _⟩, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

set_option maxHeartbeats 1200000 in
theorem solve_subA : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro hEdgeCap hC1P2 n m hn1 hn2 hodd hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  dsimp only
  intro hcase
  rcases hodd with ⟨k, rfl⟩
  have hk_lo : 5 ≤ k := by omega
  have hk_hi : k ≤ 11 := by omega
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  simp only [hdiv] at hcase ⊢
  let d1 := L1 - (2 * k + 1)
  let d2 := L2 - (2 * k + 1)
  have hd1_lo : 2 ≤ d1 := by omega
  have hd12 : d1 ≤ d2 := by omega
  have hd2_hi : d2 ≤ 12 := by omega
  have hd1_ev : d1 % 2 = 0 := by rcases ho1 with ⟨q, rfl⟩; omega
  have hd2_ev : d2 % 2 = 0 := by rcases ho2 with ⟨q, rfl⟩; omega
  have hL1_eq : L1 = 2 * k + 1 + d1 := by omega
  have hL2_eq : L2 = 2 * k + 1 + d2 := by omega
  let C1 : Finset (Fin m) := Finset.univ.image f1
  let C2 : Finset (Fin m) := Finset.univ.image f2
  let S : Finset (Fin m) := Finset.univ.filter (fun v => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
  have hdisj12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hv2
    exact hd i j hji.symm
  have hdisj1S : Disjoint C1 S := by
    rw [Finset.disjoint_left]; intro v hv1 hvS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    exact (Finset.mem_filter.mp hvS).2.1 ⟨i, rfl⟩
  have hdisj2S : Disjoint C2 S := by
    rw [Finset.disjoint_left]; intro v hv2 hvS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv2
    exact (Finset.mem_filter.mp hvS).2.2 ⟨j, rfl⟩
  have hcov : C1 ∪ C2 ∪ S = Finset.univ := by
    ext v; simp only [C1, C2, S, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_range, iff_true]
    rcases Classical.em (∃ i, f1 i = v) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases Classical.em (∃ j, f2 j = v) with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hC1c : C1.card = L1 := by rw [Finset.card_image_of_injective _ f1.injective, Finset.card_univ, Fintype.card_fin]
  have hC2c : C2.card = L2 := by rw [Finset.card_image_of_injective _ f2.injective, Finset.card_univ, Fintype.card_fin]
  have hSc : S.card = m - (L1 + L2) := by
    have h12_S : Disjoint (C1 ∪ C2) S := Finset.disjoint_union_left.mpr ⟨hdisj1S, hdisj2S⟩
    have hu := Finset.card_union_of_disjoint h12_S
    rw [hcov, Finset.card_union_of_disjoint hdisj12, Finset.card_univ, Fintype.card_fin, hC1c, hC2c] at hu
    omega
  set V := S.card
  set Vmax := 4 * (2 * k + 1) - 3 - L1 - L2
  have hL1L2_le_m : L1 + L2 ≤ m := by
    rw [← hC1c, ← hC2c, ← Finset.card_union_of_disjoint hdisj12]
    exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
  have hV_le_max : V ≤ Vmax := by clear hcase; omega
  have hm_rem : 4 * (2 * k + 1) - 3 - m = Vmax - V := by clear hcase; omega
  have hpart := OddEdgeSplit.card_edgeFinset_partition3 G hdisj12 hdisj1S hdisj2S hcov
  rw [OddEdgeSplit.crossEdges_symm G C1 S, OddEdgeSplit.crossEdges_symm G C2 S] at hpart
  have hcr12_eq : OddEdgeSplit.crossEdges G C1 C2 =
      (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card := by
    change OddEdgeSplit.crossEdges G (Finset.univ.image f1) (Finset.univ.image f2) = _
    rw [OddEdgeSplit.crossEdges_image_eq_sum G (Finset.univ.image f1) f2,
        Finset.sum_image (fun _ _ _ _ h => f1.injective h),
        ← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
  obtain ⟨he1_cap, he2_cap, hcr12_cap⟩ := @hEdgeCap (2 * k + 1) m (by omega) (by omega) ⟨k, rfl⟩ hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  rw [hdiv] at he1_cap he2_cap
  have hcr1_sum : ∀ R : Finset (Fin m), OddEdgeSplit.crossEdges G R C1 =
      ∑ v ∈ R, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card :=
    fun R => OddEdgeSplit.crossEdges_image_eq_sum G R f1
  have hcr2_sum : ∀ R : Finset (Fin m), OddEdgeSplit.crossEdges G R C2 =
      ∑ v ∈ R, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card :=
    fun R => OddEdgeSplit.crossEdges_image_eq_sum G R f2
  obtain ⟨ha0_S, hcrR1_all, hcrR2_S, hp2d2_1, hp2d2_2⟩ :=
    @hC1P2 (2 * k + 1) m (by omega) (by omega) ⟨k, rfl⟩ hm_lo hm_hi G hdec hno L1 L2 hne1 hne2 f1 f2
      hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  have hcrR_S : ∀ R ⊆ S,
      8 * ∑ v ∈ R, ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card ≤ crRVal L1 d1 R.card ∧
      8 * ∑ v ∈ R, ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card ≤ crRVal L2 d2 R.card :=
    fun R hRS => ⟨hcrR1_all R (fun v hv => (Finset.mem_filter.mp (hRS hv)).2.1), hcrR2_S R hRS⟩
  have hcr12_c2 : OddEdgeSplit.crossEdges G C1 C2 ≤ crRVal L1 d1 L2 / 8 := by
    have hdisjC2 : ∀ v ∈ C2, v ∉ Set.range f1 := by
      intro v hv ⟨i, hi⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact hd i j hi
    have h1 := hcrR1_all C2 hdisjC2
    rw [hC2c] at h1
    rw [OddEdgeSplit.crossEdges_symm G C1 C2, hcr1_sum C2]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by rw [mul_comm]; exact h1)
  let deg1 : Fin m → ℕ := fun v => ((Finset.univ : Finset (Fin L1)).filter (fun i => G.Adj v (f1 i))).card
  let deg2 : Fin m → ℕ := fun v => ((Finset.univ : Finset (Fin L2)).filter (fun j => G.Adj v (f2 j))).card
  let eS := (G.induce (S : Set (Fin m))).edgeFinset.card
  let base := eOVal k L1 + eOVal k L2 + min (c12Val L1 L2) (crRVal L1 d1 L2 / 8) + k * (Vmax - V)
  have hcr12_min : OddEdgeSplit.crossEdges G C1 C2 ≤ min (c12Val L1 L2) (crRVal L1 d1 L2 / 8) :=
    le_min (by rw [hcr12_eq]; exact hcr12_cap) hcr12_c2
  have htot_le : G.edgeFinset.card + k * (4 * (2 * k + 1) - 3 - m) ≤
      base + eS + ∑ v ∈ S, deg1 v + ∑ v ∈ S, deg2 v := by
    rw [hpart, hcr1_sum S, hcr2_sum S, hm_rem]
    change (G.induce (C1 : Set (Fin m))).edgeFinset.card ≤ eOVal k L1 at he1_cap
    change (G.induce (C2 : Set (Fin m))).edgeFinset.card ≤ eOVal k L2 at he2_cap
    dsimp only [base, eS, deg1, deg2]
    linarith only [he1_cap, he2_cap, hcr12_min]
  rcases hcase with hVlt | ⟨hVge, t, ht3, ht2k, hfaS, hlift, hH0_ex⟩
  · -- Branch 1: V < 2 * k (trivial complete-graph bound on eS + crR)
    have hcomplete : 2 * eS ≤ V * (V - 1) := by
      dsimp only [eS, V]
      rw [← OddEdgeSplit.sum_induce_degrees_eq_twice_edges G S]
      calc ∑ v ∈ S, (S.filter (G.Adj v)).card
          ≤ ∑ _v ∈ S, (S.card - 1) := Finset.sum_le_sum (fun v hv => by
            have hsub : S.filter (G.Adj v) ⊆ S.erase v := fun u hu =>
              Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm, (Finset.mem_filter.mp hu).1⟩
            exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hv]))
        _ = S.card * (S.card - 1) := by simp
    have hcrS := hcrR_S S (Finset.Subset.refl S)
    have hsm := checkSmallV_of_all hk_lo hk_hi hd1_lo hd12 hd2_hi hd1_ev hd2_ev hVlt (by omega)
    unfold checkSmallVTuple at hsm
    rw [decide_eq_true_eq] at hsm
    rw [← hL1_eq, ← hL2_eq] at hsm
    have heS_d : eS ≤ V * (V - 1) / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact hcomplete)
    have hc1_d : ∑ v ∈ S, deg1 v ≤ crRVal L1 d1 V / 8 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by rw [mul_comm]; exact hcrS.1)
    have hc2_d : ∑ v ∈ S, deg2 v ≤ crRVal L2 d2 V / 8 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by rw [mul_comm]; exact hcrS.2)
    have hsm' : 6 * (base + V * (V - 1) / 2 + crRVal L1 d1 V / 8 + crRVal L2 d2 V / 8) < (4 * (2 * k + 1) - 3) * (4 * (2 * k + 1) - 4) := hsm
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 (by linarith only [htot_le, heS_d, hc1_d, hc2_d])) hsm'
  · -- Branch 2: 2 * k <= V (3-tier P_2 / P_2+P_4 / Williamson closure)
    change 2 * k ≤ V at hVge
    have hchk := checkSubATuple_of_all hk_lo hk_hi hd1_lo hd12 hd2_hi hd1_ev hd2_ev hVge (by rw [← hL1_eq, ← hL2_eq]; exact hV_le_max) ht3 ht2k
    have hno_univ : ∀ L' : ℕ, Odd L' → L1 - d1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce Set.univ) :=
      fun L' ho hlo hlt hc => hm1 L' (by omega) hlt ho (copy_univ_iff.mp hc)
    let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
    have hno_U1 : ∀ L' : ℕ, Odd L' → L2 - d2 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) :=
      fun L' ho hlo hlt hc => hm2 L' (by omega) hlt ho hc
    have hSU1 : ∀ v ∈ S, v ∈ U1 := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hf2U1 : ∀ j : Fin L2, f2 j ∈ U1 := fun j ⟨i, hi⟩ => hd i j hi
    have hdisj_S1 : ∀ v ∈ S, ∀ i : Fin L1, f1 i ≠ v := fun v hv i h => (Finset.mem_filter.mp hv).2.1 ⟨i, h⟩
    have hdisj_S2 : ∀ v ∈ S, ∀ j : Fin L2, f2 j ≠ v := fun v hv j h => (Finset.mem_filter.mp hv).2.2 ⟨j, h⟩
    have hsolve_useH : ∀ (useH : ℕ), checkUseH k d1 d2 V t useH = true →
        (useH = 1 → 4 ≤ t) →
        6 * (G.edgeFinset.card + k * (4 * (2 * k + 1) - 3 - m)) < (4 * (2 * k + 1) - 3) * (4 * (2 * k + 1) - 4) := by
      intro useH huseH huseH_t4
      unfold checkUseH at huseH
      dsimp only at huseH
      rw [← hL1_eq, ← hL2_eq] at huseH
      -- Choose W and crH0 according to useH
      have hex_W : ∃ W : Finset (Fin m), W ⊆ S ∧
          W.card = (if useH = 1 then V - t else V) ∧
          ∑ v ∈ S, deg1 v + ∑ v ∈ S, deg2 v ≤
            (if useH = 1 then willCrPair k d1 t + willCrPair k d2 t else 0) +
              ∑ v ∈ W, deg1 v + ∑ v ∈ W, deg2 v := by
        by_cases hu1 : useH = 1
        · rw [if_pos hu1, if_pos hu1]
          obtain ⟨H0, hH0S, hH0c, hH0d⟩ := hH0_ex (huseH_t4 hu1)
          refine ⟨S \ H0, Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hH0S, hH0c], ?_⟩
          have hsp1 : ∑ v ∈ S, deg1 v = ∑ v ∈ S \ H0, deg1 v + ∑ v ∈ H0, deg1 v := by
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hH0S]
          have hsp2 : ∑ v ∈ S, deg2 v = ∑ v ∈ S \ H0, deg2 v + ∑ v ∈ H0, deg2 v := by
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hH0S]
          have hcrH := hcrR_S H0 hH0S
          have hw1 : ∑ v ∈ H0, deg1 v ≤ willCrPair k d1 t := by
            have hL1c : 2 * k + 1 + d1 = L1 := hL1_eq.symm
            let e1 : Fin (2 * k + 1 + d1) ≃ Fin L1 := finCongr hL1c
            let f1' : Fin (2 * k + 1 + d1) ↪ Fin m := e1.toEmbedding.trans f1
            have hcyc1' : ∀ i, G.Adj (f1' i) (f1' (i + 1)) := by
              intro i
              have hst : e1 (i + 1) = e1 i + 1 := by
                apply Fin.ext; simp only [e1, finCongr_apply, Fin.val_cast, Fin.val_add, Fin.val_one', hL1c]
              change G.Adj (f1 (e1 i)) (f1 (e1 (i + 1))); rw [hst]; exact hf1 (e1 i)
            have hdeq : ∀ u, ((Finset.univ : Finset (Fin (2 * k + 1 + d1))).filter (fun x => G.Adj u (f1' x))).card = deg1 u := by
              intro u
              refine Finset.card_bij (fun x _ => e1 x)
                (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ _ _ h => e1.injective h)
                (fun y hy => ⟨e1.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change G.Adj u (f1 (e1 (e1.symm y))); rw [e1.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩, e1.apply_symm_apply y⟩)
            have hres := apply_will_cr_pair (k := k) (d := d1) (t := t) (by omega) hd1_lo (by omega) hd1_ev
              (fun L' ho hlo hlt => hm1 L' hlo (by omega) ho) f1' hcyc1' H0
              (fun u hu i => (hdisj_S1 u (hH0S hu) (e1 i)).symm) hH0c (huseH_t4 hu1) hH0d
              (fun u hu => by rw [hdeq u, hL1c]; exact (ha0_S u (hH0S hu)).1)
              (by simp only [hdeq]; rw [hL1c]; have := hcrH.1; rw [hH0c] at this; exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by rw [mul_comm]; exact this))
            simpa only [hdeq] using hres
          have hw2 : ∑ v ∈ H0, deg2 v ≤ willCrPair k d2 t := by
            let G1 : SimpleGraph U1 := G.induce U1
            have hL2c : 2 * k + 1 + d2 = L2 := hL2_eq.symm
            let e2 : Fin (2 * k + 1 + d2) ≃ Fin L2 := finCongr hL2c
            let f2' : Fin (2 * k + 1 + d2) ↪ U1 :=
              ⟨fun i => ⟨f2 (e2 i), hf2U1 (e2 i)⟩, fun _ _ h => e2.injective (f2.injective (congrArg Subtype.val h))⟩
            have hcyc2' : ∀ i, G1.Adj (f2' i) (f2' (i + 1)) := by
              intro i
              have hst : e2 (i + 1) = e2 i + 1 := by
                apply Fin.ext; simp only [e2, finCongr_apply, Fin.val_cast, Fin.val_add, Fin.val_one', hL2c]
              change G.Adj (f2 (e2 i)) (f2 (e2 (i + 1))); rw [hst]; exact hf2 (e2 i)
            let H0U : Finset U1 := Finset.univ.filter (fun x => x.val ∈ H0)
            have hH0U_c : H0U.card = t := by
              rw [← hH0c]
              refine Finset.card_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun u hu => ⟨⟨u, hSU1 u (hH0S hu)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
            have hdeq : ∀ u : U1, ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun x => (G.induce U1).Adj u (f2' x))).card = deg2 u.val := by
              intro u
              refine Finset.card_bij (fun x _ => e2 x)
                (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ _ _ h => e2.injective h)
                (fun y hy => ⟨e2.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  change G.Adj u.val (f2 (e2 (e2.symm y))); rw [e2.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩, e2.apply_symm_apply y⟩)
            have hsum_eq : ∑ u ∈ H0U, deg2 u.val = ∑ u ∈ H0, deg2 u :=
              Finset.sum_bij (fun x _ => x.val) (fun x hx => (Finset.mem_filter.mp hx).2)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun u hu => ⟨⟨u, hSU1 u (hH0S hu)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
                (fun _ _ => rfl)
            have hdegU : ∀ u ∈ H0U, (t + 1) / 2 + 1 ≤ (H0U.filter (G1.Adj u)).card := by
              intro u hu
              have huH := (Finset.mem_filter.mp hu).2
              have hbij : (H0U.filter (G1.Adj u)).card = (H0.filter (G.Adj u.val)).card :=
                Finset.card_bij (fun x _ => x.val)
                  (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun v hv => ⟨⟨v, hSU1 v (hH0S (Finset.mem_filter.mp hv).1)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
              rw [hbij]; exact hH0d u.val huH
            have hres := apply_will_cr_pair (k := k) (d := d2) (t := t) (by omega) (by omega) hd2_hi hd2_ev
              (fun L' ho hlo hlt => hm2 L' hlo (by omega) ho) f2' hcyc2' H0U
              (fun u hu i h => hdisj_S2 u.val (hH0S (Finset.mem_filter.mp hu).2) (e2 i) (congrArg Subtype.val h).symm)
              hH0U_c (huseH_t4 hu1) hdegU
              (fun u hu => by change ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun x => (G.induce U1).Adj u (f2' x))).card ≤ _; rw [hdeq u, hL2c]; exact (ha0_S u.val (hH0S (Finset.mem_filter.mp hu).2)).2)
              (by change ∑ u ∈ H0U, ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun x => (G.induce U1).Adj u (f2' x))).card ≤ _; simp only [hdeq, hsum_eq]; rw [hL2c]; have := hcrH.2; rw [hH0c] at this; exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by rw [mul_comm]; exact this))
            have hres' : ∑ u ∈ H0U, ((Finset.univ : Finset (Fin (2 * k + 1 + d2))).filter (fun x => (G.induce U1).Adj u (f2' x))).card ≤ willCrPair k d2 t := hres
            simpa only [hdeq, hsum_eq] using hres'
          omega
        · rw [if_neg hu1, if_neg hu1]
          exact ⟨S, Finset.Subset.refl S, rfl, by omega⟩
      obtain ⟨W, hWS, hWc, hS_split⟩ := hex_W
      have hcrW := hcrR_S W hWS
      have hcr1_W : ∑ v ∈ W, deg1 v ≤ crRVal L1 d1 W.card / 8 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by rw [mul_comm]; exact hcrW.1)
      have hcr2_W : ∑ v ∈ W, deg2 v ≤ crRVal L2 d2 W.card / 8 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by rw [mul_comm]; exact hcrW.2)
      have hfaS' : eS ≤ faVal k t V := hfaS
      by_cases htier1 : 6 * (base + faVal k t V + (if useH = 1 then willCrPair k d1 t + willCrPair k d2 t else 0) +
          crRVal L1 d1 (if useH = 1 then V - t else V) / 8 +
          crRVal L2 d2 (if useH = 1 then V - t else V) / 8) < (4 * (2 * k + 1) - 3) * (4 * (2 * k + 1) - 4)
      · rw [← hWc] at htier1
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 (by linarith only [htot_le, hfaS', hS_split, hcr1_W, hcr2_W])) htier1
      · rw [if_neg htier1] at huseH
        let Hb1 := W.filter (fun v => tp2Val L1 d1 < deg1 v)
        let Hb2 := W.filter (fun v => tp2Val L2 d2 < deg2 v)
        let Ht1 := W.filter (fun v => tp4Val L1 d1 < deg1 v)
        let Ht2 := W.filter (fun v => tp4Val L2 d2 < deg2 v)
        let hb := max Hb1.card Hb2.card
        let ht := max Ht1.card Ht2.card
        have hHb1_Ht1 : Hb1 ⊆ Ht1 := fun v hv =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, lt_of_le_of_lt (tp4Val_le_tp2Val L1 d1 (by omega)) (Finset.mem_filter.mp hv).2⟩
        have hHb2_Ht2 : Hb2 ⊆ Ht2 := fun v hv =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, lt_of_le_of_lt (tp4Val_le_tp2Val L2 d2 (by omega)) (Finset.mem_filter.mp hv).2⟩
        have hhb_ht : hb ≤ ht := max_le_max (Finset.card_le_card hHb1_Ht1) (Finset.card_le_card hHb2_Ht2)
        have hht_W : ht ≤ W.card := max_le (Finset.card_le_card (Finset.filter_subset _ W)) (Finset.card_le_card (Finset.filter_subset _ W))
        have hHb1_free := p2_free_of_gt_tp2 G Set.univ S (fun _ _ => Set.mem_univ _) (by omega) ho1 hd1_lo hd1_ev
          f1 (fun _ => Set.mem_univ _) hf1 hdisj_S1 hno_univ (fun hd2 => hp2d2_1 (by omega)) W hWS
        have hHb2_free := p2_free_of_gt_tp2 G U1 S hSU1 (by omega) ho2 (by omega) hd2_ev
          f2 hf2U1 hf2 hdisj_S2 hno_U1 (fun hd2 => hp2d2_2 (by omega)) W hWS
        have hHt1_free := p2p4_free_of_gt_tp4 G Set.univ S (fun _ _ => Set.mem_univ _) (by omega) ho1 hd1_lo hd1_ev
          f1 (fun _ => Set.mem_univ _) hf1 hdisj_S1 hno_univ (fun hd2 => hp2d2_1 (by omega)) W hWS
        have hHt2_free := p2p4_free_of_gt_tp4 G U1 S hSU1 (by omega) ho2 (by omega) hd2_ev
          f2 hf2U1 hf2 hdisj_S2 hno_U1 (fun hd2 => hp2d2_2 (by omega)) W hWS
        -- P_2 peel on whichever of Hb1, Hb2 has size hb
        have heS_b : eS ≤ if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2) := by
          split_ifs with hhb0
          · exact hfaS'
          · refine le_min hfaS' ?_
            have hex_Hb : ∃ Hb : Finset (Fin m), Hb ⊆ S ∧ Hb.card = hb ∧
                ∀ u ∈ Hb, ∀ v ∈ Hb, u ≠ v → ¬ (∃ w ∈ S, G.Adj u w ∧ G.Adj w v) := by
              by_cases h12 : Hb2.card ≤ Hb1.card
              · exact ⟨Hb1, Finset.Subset.trans (Finset.filter_subset _ W) hWS, by simp [hb, max_eq_left h12], hHb1_free⟩
              · exact ⟨Hb2, Finset.Subset.trans (Finset.filter_subset _ W) hWS, by simp [hb, max_eq_right (le_of_not_ge h12)], hHb2_free⟩
            obtain ⟨Hb, hHbS, hHbc, hHbf⟩ := hex_Hb
            have hpeel := p2_peel_edges S Hb hHbS hHbf
            have h8lift : 8 * eS + 8 * k ≤
                8 * (G.induce ((S \ Hb : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
                  8 * k * Hb.card + 8 * S.card + 4 * Hb.card := by
              have hkhb : 8 * k ≤ 8 * k * Hb.card := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rw [hHbc]; exact hhb0))
              have hsub_le : S.card - Hb.card ≤ S.card := Nat.sub_le _ _
              change 8 * (G.induce (S : Set (Fin m))).edgeFinset.card + 8 * k ≤ _
              linarith only [hpeel, hkhb, hsub_le]
            have hfaR : (G.induce ((S \ Hb : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ faVal k t (V - hb) := by
              have := hlift Hb hHbS h8lift
              rw [hHbc] at this; exact this
            change (G.induce (S : Set (Fin m))).edgeFinset.card ≤ _
            rw [hHbc] at hpeel
            have hpeel' : 2 * (G.induce (S : Set (Fin m))).edgeFinset.card ≤
                2 * ((G.induce ((S \ Hb : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + (V - hb)) + hb := by
              linarith only [hpeel]
            have hdiv := Nat.div_le_div_right (c := 2) hpeel'
            rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_add_div (by decide : 0 < 2)] at hdiv
            linarith only [hdiv, hfaR]
        -- P_2 + P_4 peel on whichever of Ht1, Ht2 has size ht
        have heS_t : eS ≤
            if ht = 0 then (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2))
            else if 8 * (eHCap ht + eHRCap ht (V - ht)) ≤ 8 * k * ht + 8 * V - 8 * k + 4 * ht then
              min (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2))
                  (faVal k t (V - ht) + eHCap ht + eHRCap ht (V - ht))
            else (if hb = 0 then faVal k t V else min (faVal k t V) (faVal k t (V - hb) + (V - hb) + hb / 2)) := by
          by_cases hht0 : ht = 0
          · rw [if_pos hht0]; exact heS_b
          · rw [if_neg hht0]
            by_cases hguard : 8 * (eHCap ht + eHRCap ht (V - ht)) ≤ 8 * k * ht + 8 * V - 8 * k + 4 * ht
            · rw [if_pos hguard]
              refine le_min heS_b ?_
              have hex_Ht : ∃ Ht : Finset (Fin m), Ht ⊆ S ∧ Ht.card = ht ∧
                  ∀ u ∈ Ht, ∀ v ∈ Ht, u ≠ v → (∃ w ∈ S, G.Adj u w ∧ G.Adj w v) →
                    ¬ (∃ w1 ∈ S, ∃ w2 ∈ S, ∃ w3 ∈ S,
                        u ≠ w1 ∧ u ≠ w2 ∧ u ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w1 ≠ v ∧ w2 ≠ w3 ∧ w2 ≠ v ∧ w3 ≠ v ∧
                        G.Adj u w1 ∧ G.Adj w1 w2 ∧ G.Adj w2 w3 ∧ G.Adj w3 v) := by
                by_cases h12 : Ht2.card ≤ Ht1.card
                · exact ⟨Ht1, Finset.Subset.trans (Finset.filter_subset _ W) hWS, by simp [ht, max_eq_left h12], hHt1_free⟩
                · exact ⟨Ht2, Finset.Subset.trans (Finset.filter_subset _ W) hWS, by simp [ht, max_eq_right (le_of_not_ge h12)], hHt2_free⟩
              obtain ⟨Ht, hHtS, hHtc, hHtf⟩ := hex_Ht
              obtain ⟨hqH, h3E3, hE3h, hq1, hq2, hpeel⟩ := OddP2P4.p2p4_edge_peel S Ht hHtS hHtf
              have heH_complete : 2 * (G.induce (Ht : Set (Fin m))).edgeFinset.card ≤ Ht.card * (Ht.card - 1) := by
                rw [← OddEdgeSplit.sum_induce_degrees_eq_twice_edges G Ht]
                calc ∑ v ∈ Ht, (Ht.filter (G.Adj v)).card
                    ≤ ∑ _v ∈ Ht, (Ht.card - 1) := Finset.sum_le_sum (fun v hv => by
                      have hsub : Ht.filter (G.Adj v) ⊆ Ht.erase v := fun u hu =>
                        Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm, (Finset.mem_filter.mp hu).1⟩
                      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hv]))
                  _ = Ht.card * (Ht.card - 1) := by simp
              have hht_V : ht ≤ V := le_trans hht_W (by rw [hWc]; split_ifs; exact Nat.sub_le _ _; exact le_refl _)
              have hV_max_hi : V ≤ 39 := by
                have hL1lo : 2 * k + 3 ≤ L1 := by linarith only [hL1]
                have hL2lo : 2 * k + 3 ≤ L2 := by linarith only [hL1, hL12]
                have hV1 : V + L1 + L2 ≤ 4 * (2 * k + 1) - 3 := by
                  have hVm : V + (L1 + L2) = m := by rw [hSc]; exact Nat.sub_add_cancel hL1L2_le_m
                  linarith only [hVm, hm_hi]
                have h4eq : 4 * (2 * k + 1) - 3 = 8 * k + 1 := by
                  have : 4 * (2 * k + 1) = (8 * k + 1) + 3 := by ring
                  rw [this, Nat.add_sub_cancel]
                linarith only [hV1, h4eq, hL1lo, hL2lo, hk_hi]
              have heH_le : (G.induce (Ht : Set (Fin m))).edgeFinset.card ≤ eHCap ht := by
                rw [hHtc] at heH_complete hqH
                exact eHCap_sound ht _ (le_trans hht_V hV_max_hi) heH_complete hqH
              let R := S \ Ht
              have hRc : R.card = V - ht := by rw [Finset.card_sdiff_of_subset hHtS, hHtc]
              let R3 := R.filter (fun w => 3 ≤ (Ht.filter (G.Adj w)).card)
              let E3 := ∑ w ∈ R3, (Ht.filter (G.Adj w)).card
              have hR3_le : R3.card ≤ V - ht := by rw [← hRc]; exact Finset.card_le_card (Finset.filter_subset _ R)
              have hE3_le : E3 ≤ e3Cap ht R3.card := by
                rw [hHtc] at hE3h hq1 hq2
                exact e3Cap_sound ht R3.card E3 (le_trans (Nat.add_le_add_left hR3_le ht) (by rw [Nat.add_sub_of_le hht_V]; exact hV_max_hi)) hE3h hq1 hq2
              have heHR_le : min (ht * (V - ht - R3.card)) (2 * (V - ht - R3.card)) + E3 ≤ eHRCap ht (V - ht) :=
                eHRCap_sound ht (V - ht) R3.card E3 (by rw [Nat.add_sub_of_le hht_V]; exact hV_max_hi) hR3_le h3E3 hE3_le
              have heS_peel : eS ≤ (G.induce ((S \ Ht : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + eHCap ht + eHRCap ht (V - ht) := by
                change (G.induce (S : Set (Fin m))).edgeFinset.card ≤ _
                rw [hHtc, hRc] at hpeel
                dsimp only [R3, E3, R] at heHR_le
                linarith only [hpeel, heH_le, heHR_le]
              have h8lift : 8 * eS + 8 * k ≤
                  8 * (G.induce ((S \ Ht : Finset (Fin m)) : Set (Fin m))).edgeFinset.card +
                    8 * k * Ht.card + 8 * S.card + 4 * Ht.card := by
                have hkh : 8 * k ≤ 8 * k * ht := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hht0)
                rw [hHtc]
                have hguard' : 8 * (eHCap ht + eHRCap ht (V - ht)) + 8 * k ≤ 8 * k * ht + 8 * V + 4 * ht := by
                  have hkV : 8 * k ≤ 8 * V := Nat.mul_le_mul_left 8 (le_trans (Nat.le_mul_of_pos_left k (by decide : 0 < 2)) hVge)
                  have h1 : 8 * k ≤ 8 * k * ht + 8 * V := le_trans hkV (Nat.le_add_left _ _)
                  have h2 : 8 * k * ht + 8 * V - 8 * k + 4 * ht + 8 * k = 8 * k * ht + 8 * V + 4 * ht := by
                    rw [add_right_comm, Nat.sub_add_cancel h1]
                  exact h2 ▸ Nat.add_le_add_right hguard (8 * k)
                change 8 * eS + 8 * k ≤ 8 * (G.induce ((S \ Ht : Finset (Fin m)) : Set (Fin m))).edgeFinset.card + 8 * k * ht + 8 * V + 4 * ht
                linarith only [heS_peel, hguard']
              have hfaR : (G.induce ((S \ Ht : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ faVal k t (V - ht) := by
                have := hlift Ht hHtS h8lift
                rw [hHtc] at this; exact this
              linarith only [heS_peel, hfaR]
            · rw [if_neg hguard]; exact heS_b
        -- Two-level cross bounds for both C1 and C2
        have hcr1_1 := sum_deg_one_level W deg1 L1 d1 hb (le_max_left _ _)
          (hcrR_S Hb1 (Finset.Subset.trans (Finset.filter_subset _ W) hWS)).1
        have hcr2_1 := sum_deg_one_level W deg2 L2 d2 hb (le_max_right _ _)
          (hcrR_S Hb2 (Finset.Subset.trans (Finset.filter_subset _ W) hWS)).2
        have hcr1_2 := sum_deg_two_level W deg1 L1 d1 hb ht (by omega) (le_max_left _ _) (le_max_left _ _)
          (hcrR_S Hb1 (Finset.Subset.trans (Finset.filter_subset _ W) hWS)).1
        have hcr2_2 := sum_deg_two_level W deg2 L2 d2 hb ht (by omega) (le_max_right _ _) (le_max_right _ _)
          (hcrR_S Hb2 (Finset.Subset.trans (Finset.filter_subset _ W) hWS)).2
        have hcr1_t : ∑ v ∈ W, deg1 v ≤ min (min (crRVal L1 d1 W.card / 8) (W.card * tp2Val L1 d1 + pmVal L1 d1 hb))
            (W.card * tp4Val L1 d1 + ht * (tp2Val L1 d1 - tp4Val L1 d1) + pmVal L1 d1 hb) :=
          le_min (le_min hcr1_W hcr1_1) hcr1_2
        have hcr2_t : ∑ v ∈ W, deg2 v ≤ min (min (crRVal L2 d2 W.card / 8) (W.card * tp2Val L2 d2 + pmVal L2 d2 hb))
            (W.card * tp4Val L2 d2 + ht * (tp2Val L2 d2 - tp4Val L2 d2) + pmVal L2 d2 hb) :=
          le_min (le_min hcr2_W hcr2_1) hcr2_2
        have hfin := checkHbAux_sound k L1 d1 L2 d2 V t (if useH = 1 then V - t else V) base
          (if useH = 1 then willCrPair k d1 t + willCrPair k d2 t else 0)
          (crRVal L1 d1 (if useH = 1 then V - t else V) / 8)
          (crRVal L2 d2 (if useH = 1 then V - t else V) / 8)
          ((4 * (2 * k + 1) - 3) * (4 * (2 * k + 1) - 4))
          ((if useH = 1 then V - t else V) + 1) 0 hb ht huseH (Nat.zero_le hb)
            (by rw [← hWc, zero_add]; exact Nat.lt_succ_of_le (le_trans hhb_ht hht_W)) hhb_ht (by rw [← hWc]; exact hht_W)
        dsimp only at hfin
        rw [← hWc] at hfin
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 (by linarith only [htot_le, heS_t, hS_split, hcr1_t, hcr2_t])) hfin
    unfold checkSubATuple at hchk
    by_cases ht4 : 4 ≤ t
    · rw [if_pos ht4, Bool.or_eq_true] at hchk
      rcases hchk with h1 | h0
      · exact hsolve_useH 1 h1 (fun _ => ht4)
      · exact hsolve_useH 0 h0 (fun h => by omega)
    · rw [if_neg ht4] at hchk
      exact hsolve_useH 0 hchk (fun h => by omega)

end OddProofSubA11_23

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := OddProofSubA11_23.solve_subA
