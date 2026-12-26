import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2` (Single-vertex `a0` + linear small-`L` `C1` cross bounds for `11 <= n <= 39` odd)
-/


namespace OddCycleLib

open SimpleGraph Finset

/-! ### Section 1: Explicit Simple-Cycle Builder from a Nodup List -/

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

/-- Build `cycleGraph vs.length ⊑ G.induce U` from a `Nodup` list `vs` in `U` of length `>= 3`
whose consecutive cyclic pairs are adjacent in `G`. -/
theorem cycleGraph_of_nodup_list {V : Type*} {G : SimpleGraph V} {U : Set V}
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

/-- Helper: cyclic arc along `f : Fin L ↪ V` starting at integer `a` of length `len`. -/
def cycArc {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) : List V :=
  (List.range len).map (fun i => f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩)

lemma cycArc_length {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) :
    (cycArc f a len).length = len := by
  simp [cycArc]

lemma cycArc_getElem {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len i : ℕ)
    (hi : i < (cycArc f a len).length) :
    (cycArc f a len)[i] = f ⟨(a + i) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  simp [cycArc]

lemma cycArc_nodup {V : Type*} {L : ℕ} [NeZero L] (f : Fin L ↪ V) (a len : ℕ) (hlen : len ≤ L) :
    (cycArc f a len).Nodup := by
  rw [cycArc, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  exact mod_eq_cancel_add (by omega) (by omega) (congrArg Fin.val (f.injective heq))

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

/- ### Section 2: Forward (+2)-Detour Simple `C_{L_1 - 2}` -/

private def detourMid {V : Type*} {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (f1 : Fin L1 ↪ V) (f2 : Fin L2 ↪ V) (t2 q : ℕ) (b : Fin (2 * q + 1) → ℕ) :
    (m : ℕ) → m ≤ q → List V
  | 0, _ => []
  | m + 1, hm =>
      let p0 := b ⟨2 * m, by omega⟩
      let p1 := b ⟨2 * m + 1, by omega⟩
      let p2 := b ⟨2 * m + 2, by omega⟩
      detourMid f1 f2 t2 q b m (by omega) ++
        cycArc f1 p0 (p1 - p0 + 1) ++
        cycArc f2 (p1 + t2) (p2 - p1 + 1)

theorem forward_detour_cycle {V : Type*} {G : SimpleGraph V} {U : Set V}
    {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (hL1 : 30 ≤ L1) (hL12 : L1 ≤ L2)
    (f1 : Fin L1 ↪ V) (f2 : Fin L2 ↪ V)
    (hmem1 : ∀ j, f1 j ∈ U) (hmem2 : ∀ j, f2 j ∈ U)
    (hdisj : ∀ i j, f1 i ≠ f2 j)
    (hadj1 : ∀ j : Fin L1, G.Adj (f1 j) (f1 (j + 1)))
    (hadj2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (t2 r v1 : ℕ) (hr_lo : 2 ≤ r) (hr_hi : r ≤ 6) (hv1_ltL : v1 < L1 - 4)
    (b : Fin (2 * (r - 2) + 1) → ℕ)
    (hb_mono : ∀ i j : Fin (2 * (r - 2) + 1), i < j → b i < b j)
    (hb0 : v1 + 2 * r ≤ b ⟨0, by omega⟩)
    (hb_lt : ∀ j : Fin (2 * (r - 2) + 1), b j < L1 - 4)
    (he_v1 : G.Adj (f1 ⟨v1, by omega⟩) (f2 ⟨(v1 + t2 + 2 * r) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩))
    (he_b : ∀ j : Fin (2 * (r - 2) + 1),
      G.Adj (f1 ⟨b j, by have := hb_lt j; omega⟩)
            (f2 ⟨(b j + t2) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩)) :
    cycleGraph (L1 - 2) ⊑ G.induce U := by
  let q := r - 2
  let b0 := b ⟨0, by omega⟩
  let blast := b ⟨2 * q, by omega⟩
  have hbl_lt : blast < L1 - 4 := hb_lt ⟨2 * q, by omega⟩
  have hb0_le : b0 ≤ blast := by
    by_cases hq0 : q = 0
    · simp [b0, blast, hq0]
    · exact le_of_lt (hb_mono _ _ (by show 0 < 2 * q; omega))
  let tailArc := cycArc f1 blast (L1 - blast + v1 + 1)
  let mainDet := cycArc f2 (v1 + t2 + 2 * r) (b0 - v1 - 2 * r + 1)
  let vs := tailArc ++ mainDet ++ detourMid f1 f2 t2 q b q (le_refl q)
  have hmid_len : ∀ (m : ℕ) (hm : m ≤ q),
      (detourMid f1 f2 t2 q b m hm).length = b ⟨2 * m, by omega⟩ - b0 + 2 * m := by
    intro m
    induction m with
    | zero => intro _; simp [detourMid, b0]
    | succ m ih =>
      intro hm
      simp only [detourMid, List.length_append, cycArc_length, ih (by omega)]
      have h01 : b ⟨2 * m, by omega⟩ < b ⟨2 * m + 1, by omega⟩ :=
        hb_mono _ _ (by show 2 * m < 2 * m + 1; omega)
      have h12 : b ⟨2 * m + 1, by omega⟩ < b ⟨2 * m + 2, by omega⟩ :=
        hb_mono _ _ (by show 2 * m + 1 < 2 * m + 2; omega)
      have h0b : b0 ≤ b ⟨2 * m, by omega⟩ := by
        by_cases h0 : m = 0
        · subst h0; exact le_refl _
        · exact le_of_lt (hb_mono _ _ (by show 0 < 2 * m; omega))
      have h2m2 : b ⟨2 * (m + 1), by omega⟩ = b ⟨2 * m + 2, by omega⟩ := by congr 1
      omega
  have hvs_len : vs.length = L1 - 2 := by
    simp only [vs, tailArc, mainDet, List.length_append, cycArc_length, hmid_len q (le_refl q)]
    omega
  have hmid_mem : ∀ (m : ℕ) (hm : m ≤ q), ∀ x ∈ detourMid f1 f2 t2 q b m hm, x ∈ U := by
    intro m
    induction m with
    | zero => intro _ x hx; simp [detourMid] at hx
    | succ m ih =>
      intro hm x hx
      simp only [detourMid, List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact ih (by omega) x h1
      · simp only [cycArc, List.mem_map] at h2; obtain ⟨_, _, rfl⟩ := h2; exact hmem1 _
      · simp only [cycArc, List.mem_map] at h3; obtain ⟨_, _, rfl⟩ := h3; exact hmem2 _
  have hvs_mem : ∀ x ∈ vs, x ∈ U := by
    intro x hx
    simp only [vs, List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · simp only [tailArc, cycArc, List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; exact hmem1 _
    · simp only [mainDet, cycArc, List.mem_map] at h2; obtain ⟨_, _, rfl⟩ := h2; exact hmem2 _
    · exact hmid_mem q (le_refl q) x h3
  have hmid_range : ∀ (m : ℕ) (hm : m ≤ q), ∀ x ∈ detourMid f1 f2 t2 q b m hm,
      (∃ (u : ℕ) (hu : u < L1), b0 ≤ u ∧ u < b ⟨2 * m, by omega⟩ ∧ x = f1 ⟨u, hu⟩) ∨
      (∃ w, b0 < w ∧ w ≤ b ⟨2 * m, by omega⟩ ∧ x = f2 ⟨(w + t2) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩) := by
    intro m
    induction m with
    | zero => intro _ x hx; simp [detourMid] at hx
    | succ m ih =>
      intro hm x hx
      have h01 : b ⟨2 * m, by omega⟩ < b ⟨2 * m + 1, by omega⟩ :=
        hb_mono _ _ (by show 2 * m < 2 * m + 1; omega)
      have h12 : b ⟨2 * m + 1, by omega⟩ < b ⟨2 * m + 2, by omega⟩ :=
        hb_mono _ _ (by show 2 * m + 1 < 2 * m + 2; omega)
      have h0b : b0 ≤ b ⟨2 * m, by omega⟩ := by
        by_cases h0 : m = 0
        · subst h0; exact le_refl _
        · exact le_of_lt (hb_mono _ _ (by show 0 < 2 * m; omega))
      have h2lt : b ⟨2 * m + 2, by omega⟩ < L1 - 4 := hb_lt ⟨2 * m + 2, by omega⟩
      have h2m2 : b ⟨2 * (m + 1), by omega⟩ = b ⟨2 * m + 2, by omega⟩ := by congr 1
      simp only [detourMid, List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · rcases ih (by omega) x h1 with ⟨u, hu, hu1, hu2, rfl⟩ | ⟨w, hw1, hw2, rfl⟩
        · left; exact ⟨u, hu, hu1, by omega, rfl⟩
        · right; exact ⟨w, hw1, by omega, rfl⟩
      · simp only [cycArc, List.mem_map, List.mem_range] at h2
        obtain ⟨i, hi, rfl⟩ := h2
        left
        refine ⟨b ⟨2 * m, by omega⟩ + i, by omega, by omega, by omega, ?_⟩
        congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
      · simp only [cycArc, List.mem_map, List.mem_range] at h3
        obtain ⟨i, hi, rfl⟩ := h3
        right
        refine ⟨b ⟨2 * m + 1, by omega⟩ + i, by omega, by omega, ?_⟩
        congr 1; apply Fin.ext; simp [Nat.add_comm, Nat.add_left_comm]
  have hmid_nodup : ∀ (m : ℕ) (hm : m ≤ q), (detourMid f1 f2 t2 q b m hm).Nodup := by
    intro m
    induction m with
    | zero => intro _; simp [detourMid]
    | succ m ih =>
      intro hm
      have h01 : b ⟨2 * m, by omega⟩ < b ⟨2 * m + 1, by omega⟩ :=
        hb_mono _ _ (by show 2 * m < 2 * m + 1; omega)
      have h12 : b ⟨2 * m + 1, by omega⟩ < b ⟨2 * m + 2, by omega⟩ :=
        hb_mono _ _ (by show 2 * m + 1 < 2 * m + 2; omega)
      have h2lt : b ⟨2 * m + 2, by omega⟩ < L1 - 4 := hb_lt ⟨2 * m + 2, by omega⟩
      simp only [detourMid]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨ih (by omega), cycArc_nodup f1 _ _ (by omega), ?_⟩, cycArc_nodup f2 _ _ (by omega), ?_⟩
      · intro x hx y hy hxy
        subst hxy
        simp only [cycArc, List.mem_map, List.mem_range] at hy
        obtain ⟨i, hi, rfl⟩ := hy
        rcases hmid_range m (by omega) _ hx with ⟨u, _, _, hu2, heq⟩ | ⟨w, _, _, heq⟩
        · have hv := congrArg Fin.val (f1.injective heq)
          have hlt1 : b ⟨2 * m, by omega⟩ + i < L1 := by omega
          simp only [Nat.mod_eq_of_lt hlt1] at hv
          omega
        · exact hdisj _ _ heq
      · intro x hx y hy hxy
        subst hxy
        simp only [cycArc, List.mem_map, List.mem_range] at hy
        obtain ⟨i, hi, rfl⟩ := hy
        rw [List.mem_append] at hx
        rcases hx with hx1 | hx2
        · rcases hmid_range m (by omega) _ hx1 with ⟨u, _, _, _, heq⟩ | ⟨w, hw1, hw2, heq⟩
          · exact hdisj _ _ heq.symm
          · have hv : (t2 + (b ⟨2 * m + 1, by omega⟩ + i)) % L2 = (t2 + w) % L2 := by
              have := congrArg Fin.val (f2.injective heq)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
            have hlt2 : b ⟨2 * m + 1, by omega⟩ + i < L2 := by omega
            have heq_w := mod_eq_cancel_add hlt2 (by omega : w < L2) hv
            omega
        · simp only [cycArc, List.mem_map, List.mem_range] at hx2
          obtain ⟨j, _, heq⟩ := hx2
          exact hdisj _ _ heq
  have hvs_nodup : vs.Nodup := by
    simp only [vs]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨cycArc_nodup f1 _ _ (by omega), cycArc_nodup f2 _ _ (by omega), ?_⟩, hmid_nodup q (le_refl q), ?_⟩
    · intro x hx y hy hxy
      subst hxy
      simp only [tailArc, mainDet, cycArc, List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, heq⟩ := hy
      exact hdisj _ _ heq.symm
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · simp only [tailArc, cycArc, List.mem_map, List.mem_range] at hx1
        obtain ⟨i, hi, rfl⟩ := hx1
        rcases hmid_range q (le_refl q) _ hy with ⟨u, _, hu1, hu2, heq⟩ | ⟨w, _, _, heq⟩
        · have hv : (blast + i) % L1 = u := congrArg Fin.val (f1.injective heq)
          by_cases hlt : blast + i < L1
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hmod : (blast + i) % L1 = blast + i - L1 := by
              have h3 : blast + i = L1 + (blast + i - L1) := by omega
              conv_lhs => rw [h3]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hv; omega
        · exact hdisj _ _ heq
      · simp only [mainDet, cycArc, List.mem_map, List.mem_range] at hx2
        obtain ⟨i, hi, rfl⟩ := hx2
        rcases hmid_range q (le_refl q) _ hy with ⟨u, _, _, _, heq⟩ | ⟨w, hw1, hw2, heq⟩
        · exact hdisj _ _ heq.symm
        · have hv : (t2 + (v1 + 2 * r + i)) % L2 = (t2 + w) % L2 := by
            have := congrArg Fin.val (f2.injective heq)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
          have heq_w := mod_eq_cancel_add (by omega : v1 + 2 * r + i < L2) (by omega : w < L2) hv
          omega
  have hcycArc_chain : ∀ {L : ℕ} [NeZero L] (hL : 2 ≤ L) (f : Fin L ↪ V)
      (hadj : ∀ j : Fin L, G.Adj (f j) (f (j + 1))) (a len : ℕ),
      (cycArc f a len).IsChain G.Adj := by
    intro L _ hL f hadj a len
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [cycArc_length] at hi
    rw [cycArc_getElem, cycArc_getElem]
    exact cycArc_adj hL f hadj a len i hi
  have hchain_append : ∀ (A B : List V), A.IsChain G.Adj → B.IsChain G.Adj →
      (∀ (hA : A ≠ []) (hB : B ≠ []), G.Adj (A.getLast hA) (B.head hB)) →
      (A ++ B).IsChain G.Adj := by
    intro A B hA hB hlink
    rw [List.isChain_append]
    refine ⟨hA, hB, ?_⟩
    intro x hx y hy
    cases A with
    | nil => simp at hx
    | cons a as =>
      cases B with
      | nil => simp at hy
      | cons b bs =>
        have hx' : x = (a :: as).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hx
          exact Option.some.inj hx.symm
        have hy' : y = (b :: bs).head (List.cons_ne_nil _ _) := by
          simp at hy; exact hy.symm
        rw [hx', hy']
        exact hlink (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
  have hdm : ∀ (m : ℕ) (hm : m ≤ q),
      (mainDet ++ detourMid f1 f2 t2 q b m hm).IsChain G.Adj ∧
      ∀ hne : (mainDet ++ detourMid f1 f2 t2 q b m hm) ≠ [],
        (mainDet ++ detourMid f1 f2 t2 q b m hm).getLast hne =
          f2 ⟨(b ⟨2 * m, by omega⟩ + t2) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by simpa [detourMid] using hcycArc_chain (by omega) f2 hadj2 _ _, ?_⟩
      intro hne
      simp only [detourMid, List.append_nil]
      rw [List.getLast_eq_getElem]
      simp only [mainDet, cycArc_length, cycArc_getElem]
      congr 1; apply Fin.ext
      have : v1 + t2 + 2 * r + (b0 - v1 - 2 * r + 1 - 1) = b ⟨0, by omega⟩ + t2 := by omega
      rw [this]
    | succ m ih =>
      intro hm
      obtain ⟨hch_prev, hlast_prev⟩ := ih (by omega)
      have h01 : b ⟨2 * m, by omega⟩ < b ⟨2 * m + 1, by omega⟩ :=
        hb_mono _ _ (by show 2 * m < 2 * m + 1; omega)
      have h12 : b ⟨2 * m + 1, by omega⟩ < b ⟨2 * m + 2, by omega⟩ :=
        hb_mono _ _ (by show 2 * m + 1 < 2 * m + 2; omega)
      have h0lt : b ⟨2 * m, by omega⟩ < L1 - 4 := hb_lt ⟨2 * m, by omega⟩
      have h1lt : b ⟨2 * m + 1, by omega⟩ < L1 - 4 := hb_lt ⟨2 * m + 1, by omega⟩
      have h2lt : b ⟨2 * m + 2, by omega⟩ < L1 - 4 := hb_lt ⟨2 * m + 2, by omega⟩
      let A1 := cycArc f1 (b ⟨2 * m, by omega⟩) (b ⟨2 * m + 1, by omega⟩ - b ⟨2 * m, by omega⟩ + 1)
      let A2 := cycArc f2 (b ⟨2 * m + 1, by omega⟩ + t2) (b ⟨2 * m + 2, by omega⟩ - b ⟨2 * m + 1, by omega⟩ + 1)
      have hA1_ne : A1 ≠ [] := by intro h; have := congrArg List.length h; simp [A1, cycArc_length] at this
      have hA2_ne : A2 ≠ [] := by intro h; have := congrArg List.length h; simp [A2, cycArc_length] at this
      have hA1_head : A1.head hA1_ne = f1 ⟨b ⟨2 * m, by omega⟩, by omega⟩ := by
        rw [List.head_eq_getElem_zero]; simp only [A1, cycArc_getElem, Nat.add_zero]
        congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
      have hA1_last : A1.getLast hA1_ne = f1 ⟨b ⟨2 * m + 1, by omega⟩, by omega⟩ := by
        rw [List.getLast_eq_getElem]; simp only [A1, cycArc_length, cycArc_getElem]
        congr 1; apply Fin.ext
        have : b ⟨2 * m, by omega⟩ + (b ⟨2 * m + 1, by omega⟩ - b ⟨2 * m, by omega⟩ + 1 - 1) =
            b ⟨2 * m + 1, by omega⟩ := by omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have hA2_head : A2.head hA2_ne = f2 ⟨(b ⟨2 * m + 1, by omega⟩ + t2) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
        rw [List.head_eq_getElem_zero]; simp only [A2, cycArc_getElem, Nat.add_zero]
      have hA2_last : A2.getLast hA2_ne = f2 ⟨(b ⟨2 * m + 2, by omega⟩ + t2) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
        rw [List.getLast_eq_getElem]; simp only [A2, cycArc_length, cycArc_getElem]
        congr 1; apply Fin.ext
        have : b ⟨2 * m + 1, by omega⟩ + t2 + (b ⟨2 * m + 2, by omega⟩ - b ⟨2 * m + 1, by omega⟩ + 1 - 1) =
            b ⟨2 * m + 2, by omega⟩ + t2 := by omega
        rw [this]
      have hrew : mainDet ++ detourMid f1 f2 t2 q b (m + 1) hm =
          (mainDet ++ detourMid f1 f2 t2 q b m (by omega)) ++ (A1 ++ A2) := by
        simp [detourMid, A1, A2, List.append_assoc]
      rw [hrew]
      have hA12_ch : (A1 ++ A2).IsChain G.Adj := by
        apply hchain_append A1 A2 (hcycArc_chain (by omega) f1 hadj1 _ _) (hcycArc_chain (by omega) f2 hadj2 _ _)
        intro h1 h2
        rw [hA1_last, hA2_head]
        exact he_b ⟨2 * m + 1, by omega⟩
      refine ⟨?_, ?_⟩
      · apply hchain_append _ _ hch_prev hA12_ch
        intro hp h12'
        rw [hlast_prev hp, List.head_append_of_ne_nil hA1_ne, hA1_head]
        exact (he_b ⟨2 * m, by omega⟩).symm
      · intro hne
        rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil A1 hA2_ne),
            List.getLast_append_of_ne_nil _ hA2_ne]
        exact hA2_last
  have htail_ne : tailArc ≠ [] := by intro h; have := congrArg List.length h; simp [tailArc, cycArc_length] at this
  have hmd_ne : mainDet ≠ [] := by intro h; have := congrArg List.length h; simp [mainDet, cycArc_length] at this
  have hdm_ne : (mainDet ++ detourMid f1 f2 t2 q b q (le_refl q)) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hmd_ne _
  have htail_head : tailArc.head htail_ne = f1 ⟨blast, by omega⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [tailArc, cycArc_getElem, Nat.add_zero]
    congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have htail_last : tailArc.getLast htail_ne = f1 ⟨v1, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp only [tailArc, cycArc_length, cycArc_getElem]
    congr 1; apply Fin.ext
    have : blast + (L1 - blast + v1 + 1 - 1) = L1 + v1 := by omega
    simp only [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : v1 < L1)]
  have hmd_head : mainDet.head hmd_ne = f2 ⟨(v1 + t2 + 2 * r) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
    rw [List.head_eq_getElem_zero]; simp only [mainDet, cycArc_getElem, Nat.add_zero]
  have hvs_eq : vs = tailArc ++ (mainDet ++ detourMid f1 f2 t2 q b q (le_refl q)) := by
    simp [vs, List.append_assoc]
  have hvs_ch : vs.IsChain G.Adj := by
    rw [hvs_eq]
    apply hchain_append _ _ (hcycArc_chain (by omega) f1 hadj1 _ _) (hdm q (le_refl q)).1
    intro h1 h2
    rw [htail_last, List.head_append_of_ne_nil hmd_ne, hmd_head]
    exact he_v1
  have hvs_wrap : G.Adj vs[vs.length - 1] vs[0] := by
    have hne : vs ≠ [] := by rw [hvs_eq]; exact List.append_ne_nil_of_left_ne_nil htail_ne _
    have hlast : vs[vs.length - 1] = vs.getLast hne := (List.getLast_eq_getElem hne).symm
    have hhead : vs[0] = vs.head hne := (List.head_eq_getElem_zero hne).symm
    rw [hlast, hhead]
    have hlast_eq : vs.getLast hne = f2 ⟨(blast + t2) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
      simp only [hvs_eq]
      rw [List.getLast_append_of_ne_nil _ hdm_ne]
      exact (hdm q (le_refl q)).2 hdm_ne
    have hhead_eq : vs.head hne = f1 ⟨blast, by omega⟩ := by
      simp only [hvs_eq]
      rw [List.head_append_of_ne_nil htail_ne]
      exact htail_head
    rw [hlast_eq, hhead_eq]
    exact (he_b ⟨2 * q, by omega⟩).symm
  have hcyc := cycleGraph_of_nodup_list vs (by omega) hvs_nodup hvs_mem
    (List.isChain_iff_getElem.mp hvs_ch) hvs_wrap
  rwa [hvs_len] at hcyc


/-! ### Section 3: Zero-g_step2 Forward-Only Diamond K=16 Bound -/

/-- Deleting elements with `< c` strictly larger elements deletes at most `c` elements. -/
private lemma card_top_lt_le (S : Finset ℕ) (c : ℕ) :
    (S.filter (fun v => (S.filter (fun w => v < w)).card < c)).card ≤ c := by
  let T := S.filter (fun v => (S.filter (fun w => v < w)).card < c)
  have hinj : Set.InjOn (fun v => (S.filter (fun w => v < w)).card) (T : Set ℕ) := by
    intro a ha b hb hab
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : S.filter (fun w => b < w) ⊂ S.filter (fun w => a < w) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, ?_⟩
        · rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, lt_trans hlt hw.2⟩
        · intro heq
          have hb_in : b ∈ S.filter (fun w => a < w) := Finset.mem_filter.mpr ⟨hbS, hlt⟩
          rw [← heq, Finset.mem_filter] at hb_in
          exact lt_irrefl b hb_in.2
      exact absurd hab (ne_of_gt (Finset.card_lt_card hsub))
    · have hsub : S.filter (fun w => a < w) ⊂ S.filter (fun w => b < w) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => ?_, ?_⟩
        · rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, lt_trans hgt hw.2⟩
        · intro heq
          have ha_in : a ∈ S.filter (fun w => b < w) := Finset.mem_filter.mpr ⟨haS, hgt⟩
          rw [← heq, Finset.mem_filter] at ha_in
          exact lt_irrefl a ha_in.2
      exact absurd hab (ne_of_lt (Finset.card_lt_card hsub))
  have hmaps : Set.MapsTo (fun v => (S.filter (fun w => v < w)).card) (T : Set ℕ) (Finset.range c : Set ℕ) := by
    intro v hv
    simp only [Finset.mem_coe, Finset.mem_range]
    exact (Finset.mem_filter.mp hv).2
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using hle

/-- In a strictly monotone map `g : Fin m → ℕ` with `v < g 0`, we have `v + 1 + j.val ≤ g j`. -/
private lemma strictMono_lower_bound {m : ℕ} (g : Fin m → ℕ) (hg : StrictMono g)
    (v : ℕ) (h0 : ∀ j : Fin m, v < g j) :
    ∀ j : Fin m, v + 1 + j.val ≤ g j := by
  intro ⟨j, hj⟩
  induction j with
  | zero =>
    have := h0 ⟨0, hj⟩
    dsimp only
    omega
  | succ j ih =>
    have hprev := ih (by omega)
    have hstep : g ⟨j, by omega⟩ < g ⟨j + 1, hj⟩ := hg (by show j < j + 1; omega)
    dsimp only at hprev ⊢
    omega

/-- Any subset of `{0, ..., 15}` of uniform parity avoiding differences in `{4, 6, 8, 10, 12}`
has cardinality at most `2`. -/
private lemma card_parity_avoid_4_12_le_two (S : Finset ℕ)
    (hsub : ∀ a ∈ S, a < 16)
    (hpar : ∀ a ∈ S, ∀ b ∈ S, a % 2 = b % 2)
    (havoid : ∀ a ∈ S, ∀ b ∈ S, a < b → b - a ≠ 4 ∧ b - a ≠ 6 ∧ b - a ≠ 8 ∧ b - a ≠ 10 ∧ b - a ≠ 12) :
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
  have ha16 := hsub a ha
  have hb16 := hsub b hb
  have hc16 := hsub c hc
  have hpab := hpar a ha b hb
  have hpbc := hpar b hb c hc
  have h1 := havoid a ha b hb hab
  have h2 := havoid b hb c hc hbc
  have h3 := havoid a ha c hc hac
  omega

/-- Main Diamond K=16 bound: if `O_1` (`L_1 >= 30`) and `O_2` (`L_2 >= L_1`) are vertex-disjoint
cycles in `G[U]` and `G[U]` has no `C_{L_1 - 2}`, then `16 * e(O_1, O_2) <= L_1 * L_2 + 752 * L_2`. -/
theorem diamond_oo_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L1 L2 : ℕ} [NeZero L1] [NeZero L2]
    (hL1 : 30 ≤ L1) (hL12 : L1 ≤ L2)
    (f1 : Fin L1 ↪ V) (f2 : Fin L2 ↪ V)
    (hmem1 : ∀ j : Fin L1, f1 j ∈ U)
    (hmem2 : ∀ j : Fin L2, f2 j ∈ U)
    (hdisj : ∀ (i : Fin L1) (j : Fin L2), f1 i ≠ f2 j)
    (hadj1 : ∀ j : Fin L1, G.Adj (f1 j) (f1 (j + 1)))
    (hadj2 : ∀ j : Fin L2, G.Adj (f2 j) (f2 (j + 1)))
    (hnoC : ¬ (cycleGraph (L1 - 2) ⊑ G.induce U)) :
    16 * ((Finset.univ : Finset (Fin L1 × Fin L2)).filter
      (fun p => G.Adj (f1 p.1) (f2 p.2))).card ≤ L1 * L2 + 752 * L2 := by
  let H := L1 - 4
  have hH_ge : 26 ≤ H := by omega
  let Eall := (Finset.univ : Finset (Fin L1 × Fin L2)).filter (fun p => G.Adj (f1 p.1) (f2 p.2))
  let E := Eall.filter (fun p => p.1.val < H)
  -- At most 4 * L2 edges have v >= H
  have hEall_le : Eall.card ≤ E.card + 4 * L2 := by
    have hsplit : Eall.card = E.card + (Eall.filter (fun p => ¬ p.1.val < H)).card :=
      (Finset.card_filter_add_card_filter_not (s := Eall) (p := fun p : Fin L1 × Fin L2 => p.1.val < H)).symm
    have htail : (Eall.filter (fun p => ¬ p.1.val < H)).card ≤ 4 * L2 := by
      let B : Finset (Fin L1 × Fin L2) :=
        ((Finset.univ : Finset (Fin L1)).filter (fun i => H ≤ i.val)) ×ˢ (Finset.univ : Finset (Fin L2))
      have hsub : Eall.filter (fun p => ¬ p.1.val < H) ⊆ B := by
        intro p hp
        simp only [Finset.mem_filter, B, Finset.mem_product, Finset.mem_univ, true_and, and_true] at hp ⊢
        omega
      have hcardB : B.card = ((Finset.univ : Finset (Fin L1)).filter (fun i => H ≤ i.val)).card * L2 := by
        simp [B, Finset.card_product]
      have hcard4 : ((Finset.univ : Finset (Fin L1)).filter (fun i => H ≤ i.val)).card ≤ 4 := by
        have hinj : Set.InjOn (fun i : Fin L1 => i.val - H)
            (((Finset.univ : Finset (Fin L1)).filter (fun i => H ≤ i.val)) : Set (Fin L1)) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          dsimp only at hab
          exact Fin.ext (by omega)
        have hmaps : Set.MapsTo (fun i : Fin L1 => i.val - H)
            (((Finset.univ : Finset (Fin L1)).filter (fun i => H ≤ i.val)) : Set (Fin L1))
            (Finset.range 4 : Set ℕ) := by
          intro a ha
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ha ⊢
          have := a.isLt
          omega
        have := Finset.card_le_card_of_injOn _ hmaps hinj
        simpa using this
      calc (Eall.filter (fun p => ¬ p.1.val < H)).card ≤ B.card := Finset.card_le_card hsub
        _ = _ := hcardB
        _ ≤ 4 * L2 := Nat.mul_le_mul_right L2 hcard4
    omega
  -- Diagonal and antidiagonal coordinate maps
  let diagOf : Fin L1 × Fin L2 → Fin L2 := fun p => p.2 - ⟨p.1.val, by omega⟩
  let antiOf : Fin L1 × Fin L2 → Fin L2 := fun p => p.2 + ⟨p.1.val, by omega⟩
  -- For each t : Fin L2, the diagonal set D t ⊆ range H and antidiagonal set D' s ⊆ range H
  let D : Fin L2 → Finset ℕ := fun t =>
    (Finset.range H).filter (fun v =>
      ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 ⟨(v + t.val) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩))
  let D' : Fin L2 → Finset ℕ := fun s =>
    (Finset.range H).filter (fun v =>
      ∃ hv : v < L1, G.Adj (f1 ⟨v, hv⟩) (f2 (- ⟨(v + (-s).val) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩)))
  -- Surviving set X: not in top 21 of its diagonal nor top 21 of its antidiagonal
  let X := E.filter (fun p =>
    21 ≤ ((D (diagOf p)).filter (fun w => p.1.val < w)).card ∧
    21 ≤ ((D' (antiOf p)).filter (fun w => p.1.val < w)).card)
  -- Bound |E| <= |X| + 42 * L2
  have hE_le_X : E.card ≤ X.card + 42 * L2 := by
    let Bad1 := E.filter (fun p => ((D (diagOf p)).filter (fun w => p.1.val < w)).card < 21)
    let Bad2 := E.filter (fun p => ((D' (antiOf p)).filter (fun w => p.1.val < w)).card < 21)
    have hcover : E ⊆ X ∪ (Bad1 ∪ Bad2) := by
      intro p hp
      simp only [Finset.mem_union, X, Bad1, Bad2, Finset.mem_filter]
      by_cases h1 : 21 ≤ ((D (diagOf p)).filter (fun w => p.1.val < w)).card
      · by_cases h2 : 21 ≤ ((D' (antiOf p)).filter (fun w => p.1.val < w)).card
        · left; exact ⟨hp, h1, h2⟩
        · right; right; exact ⟨hp, by omega⟩
      · right; left; exact ⟨hp, by omega⟩
    have hBad1 : Bad1.card ≤ 21 * L2 := by
      have hfib : Bad1.card = ∑ t : Fin L2, (Bad1.filter (fun p => diagOf p = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro t1 _ t2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact hne (hp1.2.symm.trans hp2.2)
      rw [hfib]
      calc ∑ t : Fin L2, (Bad1.filter (fun p => diagOf p = t)).card
          ≤ ∑ _t : Fin L2, 21 := by
            apply Finset.sum_le_sum
            intro t _
            let T := (D t).filter (fun v => ((D t).filter (fun w => v < w)).card < 21)
            have hinj : Set.InjOn (fun p : Fin L1 × Fin L2 => p.1.val)
                ((Bad1.filter (fun p => diagOf p = t)) : Set (Fin L1 × Fin L2)) := by
              intro a ha b hb hab
              simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
              have h1 : a.1 = b.1 := Fin.ext hab
              have h2 : a.2 = b.2 := by
                have hda : a.2 - ⟨a.1.val, by omega⟩ = t := ha.2
                have hdb : b.2 - ⟨b.1.val, by omega⟩ = t := hb.2
                have hval : (⟨a.1.val, by omega⟩ : Fin L2) = ⟨b.1.val, by omega⟩ := Fin.ext hab
                rw [← hval] at hdb
                exact sub_left_inj.mp (hda.trans hdb.symm)
              exact Prod.ext h1 h2
            have hmaps : Set.MapsTo (fun p : Fin L1 × Fin L2 => p.1.val)
                ((Bad1.filter (fun p => diagOf p = t)) : Set (Fin L1 × Fin L2)) (T : Set ℕ) := by
              intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter, Bad1, E, Eall, T, D, Finset.mem_range, Finset.mem_univ, true_and] at hp ⊢
              obtain ⟨⟨⟨hadj, hvH⟩, hlt21⟩, hdt⟩ := hp
              refine ⟨⟨hvH, p.1.isLt, ?_⟩, ?_⟩
              · have hp2 : p.2 = ⟨(p.1.val + t.val) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
                  have : p.2 = t + ⟨p.1.val, by omega⟩ := eq_add_of_sub_eq hdt
                  rw [this]; apply Fin.ext; simp [Fin.val_add, Nat.add_comm]
                rwa [← hp2]
              · rwa [← hdt]
            exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) (card_top_lt_le (D t) 21)
        _ = 21 * L2 := by simp [Nat.mul_comm]
    have hBad2 : Bad2.card ≤ 21 * L2 := by
      have hfib : Bad2.card = ∑ s : Fin L2, (Bad2.filter (fun p => antiOf p = s)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro s1 _ s2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact hne (hp1.2.symm.trans hp2.2)
      rw [hfib]
      calc ∑ s : Fin L2, (Bad2.filter (fun p => antiOf p = s)).card
          ≤ ∑ _s : Fin L2, 21 := by
            apply Finset.sum_le_sum
            intro s _
            let T := (D' s).filter (fun v => ((D' s).filter (fun w => v < w)).card < 21)
            have hinj : Set.InjOn (fun p : Fin L1 × Fin L2 => p.1.val)
                ((Bad2.filter (fun p => antiOf p = s)) : Set (Fin L1 × Fin L2)) := by
              intro a ha b hb hab
              simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
              have h1 : a.1 = b.1 := Fin.ext hab
              have h2 : a.2 = b.2 := by
                have hda : a.2 + ⟨a.1.val, by omega⟩ = s := ha.2
                have hdb : b.2 + ⟨b.1.val, by omega⟩ = s := hb.2
                have hval : (⟨a.1.val, by omega⟩ : Fin L2) = ⟨b.1.val, by omega⟩ := Fin.ext hab
                rw [← hval] at hdb
                exact add_right_cancel (hda.trans hdb.symm)
              exact Prod.ext h1 h2
            have hmaps : Set.MapsTo (fun p : Fin L1 × Fin L2 => p.1.val)
                ((Bad2.filter (fun p => antiOf p = s)) : Set (Fin L1 × Fin L2)) (T : Set ℕ) := by
              intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter, Bad2, E, Eall, T, D', Finset.mem_range, Finset.mem_univ, true_and] at hp ⊢
              obtain ⟨⟨⟨hadj, hvH⟩, hlt21⟩, hds⟩ := hp
              refine ⟨⟨hvH, p.1.isLt, ?_⟩, ?_⟩
              · have hp2 : p.2 = - ⟨(p.1.val + (-s).val) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
                  have hsum : (⟨(p.1.val + (-s).val) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ : Fin L2) =
                      ⟨p.1.val, by omega⟩ + (-s) := by
                    apply Fin.ext; simp [Fin.val_add]
                  rw [hsum, neg_add, neg_neg]
                  have : p.2 + ⟨p.1.val, by omega⟩ = s := hds
                  calc p.2 = s - ⟨p.1.val, by omega⟩ := eq_sub_of_add_eq this
                    _ = -⟨p.1.val, by omega⟩ + s := by rw [sub_eq_add_neg, add_comm]
                rwa [← hp2]
              · rwa [← hds]
            exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) (card_top_lt_le (D' s) 21)
        _ = 21 * L2 := by simp [Nat.mul_comm]
    calc E.card ≤ (X ∪ (Bad1 ∪ Bad2)).card := Finset.card_le_card hcover
      _ ≤ X.card + (Bad1 ∪ Bad2).card := Finset.card_union_le _ _
      _ ≤ X.card + (Bad1.card + Bad2.card) := by have := Finset.card_union_le Bad1 Bad2; omega
      _ ≤ X.card + 42 * L2 := by omega
  -- Diamond B(t0, σ0) for t0 : Fin L2 and σ0 ∈ Finset.range (2 * H + 29)
  let inDiam : Fin L2 → ℕ → Fin L1 × Fin L2 → Prop := fun t0 σ0 p =>
    (diagOf p - t0).val < 16 ∧
    2 * p.1.val + (diagOf p - t0).val ≤ σ0 ∧
    σ0 < 2 * p.1.val + (diagOf p - t0).val + 16
  -- Reversed O2 embedding f2' u = f2 (-u)
  let f2' : Fin L2 ↪ V := ⟨fun u => f2 (-u), fun a b hab => neg_injective (f2.injective hab)⟩
  have hadj2' : ∀ j : Fin L2, G.Adj (f2' j) (f2' (j + 1)) := by
    intro j
    show G.Adj (f2 (-j)) (f2 (-(j + 1)))
    have hrew : -j = (-(j + 1)) + 1 := by abel
    rw [hrew]
    exact (hadj2 (-(j + 1))).symm
  -- Core lemma: every diamond contains at most 8 points of X
  have hdiam_le_8 : ∀ (t0 : Fin L2) (σ0 : ℕ), (X.filter (inDiam t0 σ0)).card ≤ 8 := by
    intro t0 σ0
    let BX := X.filter (inDiam t0 σ0)
    -- Conflict 1 (Diagonal): no two points in BX have dt1 - dt2 = 2*r (2 <= r <= 6)
    have hconf_dt : ∀ p1 ∈ BX, ∀ p2 ∈ BX,
        ∀ r : ℕ, 2 ≤ r → r ≤ 6 →
        (diagOf p1 - t0).val = (diagOf p2 - t0).val + 2 * r → False := by
      intro p1 hp1 p2 hp2 r hr_lo hr_hi hdt_eq
      simp only [BX, X, E, Eall, Finset.mem_filter, Finset.mem_univ, true_and, inDiam] at hp1 hp2
      obtain ⟨⟨⟨hadj1p, hv1H⟩, _, _⟩, hdt1_lt, hy1_le, hy1_gt⟩ := hp1
      obtain ⟨⟨⟨_, hv2H⟩, hD2_21, _⟩, hdt2_lt, hy2_le, hy2_gt⟩ := hp2
      have hv_ineq : p1.1.val + 2 * r ≤ p2.1.val + r + 7 := by omega
      let W := (D (diagOf p2)).filter (fun w => p2.1.val < w)
      have hW_card : 21 ≤ W.card := hD2_21
      let eW := W.orderEmbOfFin rfl
      let q := r - 2
      let b : Fin (2 * q + 1) → ℕ := fun j => eW ⟨r + 6 + j.val, by omega⟩
      have hb_mono : ∀ i j : Fin (2 * q + 1), i < j → b i < b j := by
        intro i j hij
        exact eW.strictMono (by show r + 6 + i.val < r + 6 + j.val; omega)
      have hb_mem : ∀ j : Fin (2 * q + 1), b j ∈ W := fun j => Finset.orderEmbOfFin_mem W rfl _
      have hb_lt : ∀ j : Fin (2 * q + 1), b j < L1 - 4 := by
        intro j
        have hm := hb_mem j
        simp only [W, D, Finset.mem_filter, Finset.mem_range] at hm
        exact hm.1.1
      have hb0 : p1.1.val + 2 * r ≤ b ⟨0, by omega⟩ := by
        have hlb := strictMono_lower_bound (fun idx : Fin W.card => eW idx) eW.strictMono p2.1.val
          (fun idx => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem W rfl idx)).2)
          ⟨r + 6, by omega⟩
        have h0 : b ⟨0, by omega⟩ = eW ⟨r + 6, by omega⟩ := by
          simp only [b]
        dsimp only at hlb
        omega
      have he_b : ∀ j : Fin (2 * q + 1),
          G.Adj (f1 ⟨b j, by have := hb_lt j; omega⟩)
                (f2 ⟨(b j + (diagOf p2).val) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩) := by
        intro j
        have hm := hb_mem j
        simp only [W, D, Finset.mem_filter] at hm
        obtain ⟨hv, hadj⟩ := hm.1.2
        exact hadj
      have he_v1 : G.Adj (f1 ⟨p1.1.val, by omega⟩)
          (f2 ⟨(p1.1.val + (diagOf p2).val + 2 * r) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩) := by
        have hp1_2 : p1.2 = ⟨(p1.1.val + (diagOf p2).val + 2 * r) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
          have ht12 : diagOf p1 = diagOf p2 + ⟨2 * r, by omega⟩ := by
            have hsub1 : diagOf p1 - t0 = (diagOf p2 - t0) + ⟨2 * r, by omega⟩ := by
              apply Fin.ext
              rw [hdt_eq, Fin.val_add]
              dsimp only
              rw [Nat.mod_eq_of_lt (by omega)]
            calc diagOf p1 = (diagOf p1 - t0) + t0 := (sub_add_cancel _ _).symm
              _ = ((diagOf p2 - t0) + ⟨2 * r, by omega⟩) + t0 := by rw [hsub1]
              _ = ((diagOf p2 - t0) + t0) + ⟨2 * r, by omega⟩ := by abel
              _ = diagOf p2 + ⟨2 * r, by omega⟩ := by rw [sub_add_cancel]
          have hp1_eq : p1.2 = diagOf p1 + ⟨p1.1.val, by omega⟩ := (sub_add_cancel _ _).symm
          rw [hp1_eq, ht12]
          apply Fin.ext
          simp only [Fin.val_add]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rwa [← hp1_2]
      exact hnoC (forward_detour_cycle hL1 hL12 f1 f2 hmem1 hmem2 hdisj hadj1 hadj2
        (diagOf p2).val r p1.1.val hr_lo hr_hi hv1H b hb_mono hb0 hb_lt he_v1 he_b)
    -- Conflict 2 (Antidiagonal via reversed f2'): no two points in BX have y2 - y1 = 2*r (2 <= r <= 6)
    have hconf_y : ∀ p1 ∈ BX, ∀ p2 ∈ BX,
        ∀ r : ℕ, 2 ≤ r → r ≤ 6 →
        2 * p2.1.val + (diagOf p2 - t0).val = 2 * p1.1.val + (diagOf p1 - t0).val + 2 * r → False := by
      intro p1 hp1 p2 hp2 r hr_lo hr_hi hy_eq
      simp only [BX, X, E, Eall, Finset.mem_filter, Finset.mem_univ, true_and, inDiam] at hp1 hp2
      obtain ⟨⟨⟨hadj1p, hv1H⟩, _, _⟩, hdt1_lt, hy1_le, hy1_gt⟩ := hp1
      obtain ⟨⟨⟨_, hv2H⟩, _, hD'2_21⟩, hdt2_lt, hy2_le, hy2_gt⟩ := hp2
      have hv_ineq : p1.1.val + 2 * r ≤ p2.1.val + r + 7 := by omega
      let W := (D' (antiOf p2)).filter (fun w => p2.1.val < w)
      have hW_card : 21 ≤ W.card := hD'2_21
      let eW := W.orderEmbOfFin rfl
      let q := r - 2
      let b : Fin (2 * q + 1) → ℕ := fun j => eW ⟨r + 6 + j.val, by omega⟩
      have hb_mono : ∀ i j : Fin (2 * q + 1), i < j → b i < b j := by
        intro i j hij
        exact eW.strictMono (by show r + 6 + i.val < r + 6 + j.val; omega)
      have hb_mem : ∀ j : Fin (2 * q + 1), b j ∈ W := fun j => Finset.orderEmbOfFin_mem W rfl _
      have hb_lt : ∀ j : Fin (2 * q + 1), b j < L1 - 4 := by
        intro j
        have hm := hb_mem j
        simp only [W, D', Finset.mem_filter, Finset.mem_range] at hm
        exact hm.1.1
      have hb0 : p1.1.val + 2 * r ≤ b ⟨0, by omega⟩ := by
        have hlb := strictMono_lower_bound (fun idx : Fin W.card => eW idx) eW.strictMono p2.1.val
          (fun idx => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem W rfl idx)).2)
          ⟨r + 6, by omega⟩
        have h0 : b ⟨0, by omega⟩ = eW ⟨r + 6, by omega⟩ := by
          simp only [b]
        dsimp only at hlb
        omega
      let t2' : Fin L2 := -(antiOf p2)
      have he_b : ∀ j : Fin (2 * q + 1),
          G.Adj (f1 ⟨b j, by have := hb_lt j; omega⟩)
                (f2' ⟨(b j + t2'.val) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩) := by
        intro j
        have hm := hb_mem j
        simp only [W, D', Finset.mem_filter] at hm
        obtain ⟨hv, hadj⟩ := hm.1.2
        exact hadj
      have he_v1 : G.Adj (f1 ⟨p1.1.val, by omega⟩)
          (f2' ⟨(p1.1.val + t2'.val + 2 * r) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩) := by
        show G.Adj (f1 ⟨p1.1.val, by omega⟩)
          (f2 (- ⟨(p1.1.val + t2'.val + 2 * r) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩))
        have hp1_2 : p1.2 = - ⟨(p1.1.val + t2'.val + 2 * r) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
          have hanti_eq : antiOf p2 = antiOf p1 + ⟨2 * r, by omega⟩ := by
            have hanti_p : ∀ p : Fin L1 × Fin L2,
                antiOf p = ⟨p.1.val, by omega⟩ + ⟨p.1.val, by omega⟩ + (diagOf p - t0) + t0 := by
              intro p
              simp only [antiOf, diagOf]; abel
            rw [hanti_p p1, hanti_p p2]
            have hfin_eq : (⟨p2.1.val, by omega⟩ : Fin L2) + ⟨p2.1.val, by omega⟩ + (diagOf p2 - t0) =
                ⟨p1.1.val, by omega⟩ + ⟨p1.1.val, by omega⟩ + (diagOf p1 - t0) + ⟨2 * r, by omega⟩ := by
              apply Fin.ext
              simp only [Fin.val_add, Nat.mod_add_mod]
              congr 1; omega
            calc (⟨p2.1.val, by omega⟩ : Fin L2) + ⟨p2.1.val, by omega⟩ + (diagOf p2 - t0) + t0
                = (⟨p1.1.val, by omega⟩ + ⟨p1.1.val, by omega⟩ + (diagOf p1 - t0) + ⟨2 * r, by omega⟩) + t0 := by
                  rw [hfin_eq]
              _ = (⟨p1.1.val, by omega⟩ + ⟨p1.1.val, by omega⟩ + (diagOf p1 - t0) + t0) + ⟨2 * r, by omega⟩ := by abel
          have hfin_rhs : (⟨(p1.1.val + t2'.val + 2 * r) % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ : Fin L2) =
              ⟨p1.1.val, by omega⟩ + t2' + ⟨2 * r, by omega⟩ := by
            apply Fin.ext
            simp only [Fin.val_add, Nat.mod_add_mod]
          rw [hfin_rhs]
          simp only [t2', hanti_eq, antiOf]
          abel
        rwa [← hp1_2]
      exact hnoC (forward_detour_cycle hL1 hL12 f1 f2' hmem1 (fun j => hmem2 (-j))
        (fun i j => hdisj i (-j)) hadj1 hadj2' t2'.val r p1.1.val hr_lo hr_hi hv1H b hb_mono hb0 hb_lt he_v1 he_b)
    -- Split BX by parity of dt = (diagOf p - t0).val; each half injects into S_dt × S_dy with |S_dt| <= 2, |S_dy| <= 2
    have hhalf : ∀ par : ℕ, (BX.filter (fun p => (diagOf p - t0).val % 2 = par)).card ≤ 4 := by
      intro par
      let Bpar := BX.filter (fun p => (diagOf p - t0).val % 2 = par)
      let Sdt := Bpar.image (fun p => (diagOf p - t0).val)
      let Sdy := Bpar.image (fun p => σ0 - (2 * p.1.val + (diagOf p - t0).val))
      have hSdt : Sdt.card ≤ 2 := by
        apply card_parity_avoid_4_12_le_two
        · intro a ha
          simp only [Sdt, Finset.mem_image] at ha
          obtain ⟨p, hp, rfl⟩ := ha
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        · intro a ha b hb
          simp only [Sdt, Finset.mem_image] at ha hb
          obtain ⟨p1, hp1, rfl⟩ := ha
          obtain ⟨p2, hp2, rfl⟩ := hb
          rw [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]
        · intro a ha b hb hab
          simp only [Sdt, Finset.mem_image] at ha hb
          obtain ⟨p1, hp1, rfl⟩ := hb
          obtain ⟨p2, hp2, rfl⟩ := ha
          have hp1B := (Finset.mem_filter.mp hp1).1
          have hp2B := (Finset.mem_filter.mp hp2).1
          refine ⟨fun h => hconf_dt p1 hp1B p2 hp2B 2 (by omega) (by omega) (by omega),
                  fun h => hconf_dt p1 hp1B p2 hp2B 3 (by omega) (by omega) (by omega),
                  fun h => hconf_dt p1 hp1B p2 hp2B 4 (by omega) (by omega) (by omega),
                  fun h => hconf_dt p1 hp1B p2 hp2B 5 (by omega) (by omega) (by omega),
                  fun h => hconf_dt p1 hp1B p2 hp2B 6 (by omega) (by omega) (by omega)⟩
      have hSdy : Sdy.card ≤ 2 := by
        apply card_parity_avoid_4_12_le_two
        · intro a ha
          simp only [Sdy, Finset.mem_image] at ha
          obtain ⟨p, hp, rfl⟩ := ha
          have hin := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          omega
        · intro a ha b hb
          simp only [Sdy, Finset.mem_image] at ha hb
          obtain ⟨p1, hp1, rfl⟩ := ha
          obtain ⟨p2, hp2, rfl⟩ := hb
          have hin1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
          have hin2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
          have hpar1 := (Finset.mem_filter.mp hp1).2
          have hpar2 := (Finset.mem_filter.mp hp2).2
          omega
        · intro a ha b hb hab
          simp only [Sdy, Finset.mem_image] at ha hb
          obtain ⟨p1, hp1, rfl⟩ := hb
          obtain ⟨p2, hp2, rfl⟩ := ha
          have hp1B := (Finset.mem_filter.mp hp1).1
          have hp2B := (Finset.mem_filter.mp hp2).1
          have hin1 := (Finset.mem_filter.mp hp1B).2
          have hin2 := (Finset.mem_filter.mp hp2B).2
          refine ⟨fun h => hconf_y p1 hp1B p2 hp2B 2 (by omega) (by omega) (by omega),
                  fun h => hconf_y p1 hp1B p2 hp2B 3 (by omega) (by omega) (by omega),
                  fun h => hconf_y p1 hp1B p2 hp2B 4 (by omega) (by omega) (by omega),
                  fun h => hconf_y p1 hp1B p2 hp2B 5 (by omega) (by omega) (by omega),
                  fun h => hconf_y p1 hp1B p2 hp2B 6 (by omega) (by omega) (by omega)⟩
      have hinj : Set.InjOn (fun p : Fin L1 × Fin L2 =>
          ((diagOf p - t0).val, σ0 - (2 * p.1.val + (diagOf p - t0).val))) (Bpar : Set (Fin L1 × Fin L2)) := by
        intro p1 hp1 p2 hp2 heq
        have hin1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
        have hin2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
        have hdt : (diagOf p1 - t0).val = (diagOf p2 - t0).val := congrArg Prod.fst heq
        have hdy : σ0 - (2 * p1.1.val + (diagOf p1 - t0).val) =
            σ0 - (2 * p2.1.val + (diagOf p2 - t0).val) := congrArg Prod.snd heq
        have hv : p1.1 = p2.1 := Fin.ext (by omega)
        have hdiag : diagOf p1 = diagOf p2 := by
          have : diagOf p1 - t0 = diagOf p2 - t0 := Fin.ext hdt
          exact sub_left_inj.mp this
        have hu : p1.2 = p2.2 := by
          simp only [diagOf, hv] at hdiag
          exact sub_left_inj.mp hdiag
        exact Prod.ext hv hu
      have hmaps : Set.MapsTo (fun p : Fin L1 × Fin L2 =>
          ((diagOf p - t0).val, σ0 - (2 * p.1.val + (diagOf p - t0).val)))
          (Bpar : Set (Fin L1 × Fin L2)) ((Sdt ×ˢ Sdy : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro p hp
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
      calc Bpar.card ≤ (Sdt ×ˢ Sdy).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = Sdt.card * Sdy.card := Finset.card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul hSdt hSdy
        _ = 4 := by norm_num
    have hsplit : BX.card =
        (BX.filter (fun p => (diagOf p - t0).val % 2 = 0)).card +
        (BX.filter (fun p => (diagOf p - t0).val % 2 = 1)).card := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := BX) (p := fun p : Fin L1 × Fin L2 => (diagOf p - t0).val % 2 = 0)
      have h2 : BX.filter (fun p => ¬ (diagOf p - t0).val % 2 = 0) =
          BX.filter (fun p => (diagOf p - t0).val % 2 = 1) := by
        ext p; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨hp, h⟩; exact ⟨hp, by omega⟩)
      rw [← h2]; exact h1.symm
    have h0 := hhalf 0
    have h1 := hhalf 1
    change BX.card ≤ 8
    omega
  -- Double counting: every p ∈ X lies in exactly 256 diamonds (t0, σ0) ∈ Fin L2 × range (2 * H + 29)
  let Diams : Finset (Fin L2 × ℕ) := (Finset.univ : Finset (Fin L2)) ×ˢ Finset.range (2 * H + 29)
  have hdouble_lhs : ∑ d ∈ Diams, (X.filter (inDiam d.1 d.2)).card =
      ∑ p ∈ X, (Diams.filter (fun d => inDiam d.1 d.2 p)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hp_256 : ∀ p ∈ X, (Diams.filter (fun d => inDiam d.1 d.2 p)).card = 256 := by
    intro p hp
    have hvH : p.1.val < H := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    let T0 : Finset (Fin L2) := (Finset.univ : Finset (Fin L2)).filter (fun t0 => (diagOf p - t0).val < 16)
    have hT0_card : T0.card = 16 := by
      let g : ℕ → Fin L2 := fun d => diagOf p - ⟨d % L2, Nat.mod_lt _ (NeZero.pos L2)⟩
      have hT0_eq : T0 = (Finset.range 16).image g := by
        ext t0
        simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, g]
        constructor
        · intro hlt
          refine ⟨(diagOf p - t0).val, hlt, ?_⟩
          have hmod : (⟨(diagOf p - t0).val % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ : Fin L2) = diagOf p - t0 := by
            apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]; abel
        · rintro ⟨d, hd, rfl⟩
          have hsub : diagOf p - (diagOf p - ⟨d % L2, Nat.mod_lt _ (NeZero.pos L2)⟩) =
              ⟨d % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by abel
          rw [hsub]; simp only [Nat.mod_eq_of_lt (by omega : d < L2)]; exact hd
      rw [hT0_eq, Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have h1 : (⟨a % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ : Fin L2) =
            ⟨b % L2, Nat.mod_lt _ (NeZero.pos L2)⟩ := by
          have := sub_right_inj.mp hab
          exact this
        have h2 := congrArg Fin.val h1
        simp only [Nat.mod_eq_of_lt (by omega : a < L2), Nat.mod_eq_of_lt (by omega : b < L2)] at h2
        exact h2
    have hfib : (Diams.filter (fun d => inDiam d.1 d.2 p)).card =
        ∑ t0 ∈ T0, ((Finset.range (2 * H + 29)).filter
          (fun σ0 => 2 * p.1.val + (diagOf p - t0).val ≤ σ0 ∧
                     σ0 < 2 * p.1.val + (diagOf p - t0).val + 16)).card := by
      have h1 : Diams.filter (fun d : Fin L2 × ℕ => inDiam d.1 d.2 p) =
          (T0.sigma (fun t0 => (Finset.range (2 * H + 29)).filter
            (fun σ0 => 2 * p.1.val + (diagOf p - t0).val ≤ σ0 ∧
                       σ0 < 2 * p.1.val + (diagOf p - t0).val + 16))).map
            ⟨fun x => (x.1, x.2), fun a b h => by cases a; cases b; cases h; rfl⟩ := by
        ext ⟨t0, σ0⟩
        simp only [Diams, T0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_map, Finset.mem_sigma, inDiam]
        constructor
        · rintro ⟨hσ, hdt, hle, hgt⟩
          exact ⟨⟨t0, σ0⟩, ⟨hdt, hσ, hle, hgt⟩, rfl⟩
        · rintro ⟨⟨t0', σ0'⟩, ⟨hdt, hσ, hle, hgt⟩, heq⟩
          cases heq
          exact ⟨hσ, hdt, hle, hgt⟩
      rw [h1, Finset.card_map, Finset.card_sigma]
    rw [hfib]
    have hinner : ∀ t0 ∈ T0,
        ((Finset.range (2 * H + 29)).filter
          (fun σ0 => 2 * p.1.val + (diagOf p - t0).val ≤ σ0 ∧
                     σ0 < 2 * p.1.val + (diagOf p - t0).val + 16)).card = 16 := by
      intro t0 ht0
      have hdt : (diagOf p - t0).val < 16 := (Finset.mem_filter.mp ht0).2
      let y := 2 * p.1.val + (diagOf p - t0).val
      have heq : (Finset.range (2 * H + 29)).filter (fun σ0 => y ≤ σ0 ∧ σ0 < y + 16) =
          Finset.Ico y (y + 16) := by
        ext σ0
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
      rw [heq, Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hT0_card]; norm_num
  have h256X : 256 * X.card ≤ 8 * (L2 * (2 * H + 29)) := by
    have hlhs : 256 * X.card = ∑ d ∈ Diams, (X.filter (inDiam d.1 d.2)).card := by
      rw [hdouble_lhs, Finset.sum_congr rfl hp_256, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hlhs]
    calc ∑ d ∈ Diams, (X.filter (inDiam d.1 d.2)).card
        ≤ ∑ _d ∈ Diams, 8 := Finset.sum_le_sum (fun d _ => hdiam_le_8 d.1 d.2)
      _ = Diams.card * 8 := by simp
      _ = 8 * (L2 * (2 * H + 29)) := by simp [Diams, Finset.card_product, mul_comm]
  -- Final arithmetic: 16 * Eall.card <= L1 * L2 + 752 * L2
  have h16X : 16 * X.card ≤ H * L2 + 15 * L2 := by
    have : 16 * (16 * X.card) ≤ 16 * (H * L2 + 15 * L2) := by
      calc 16 * (16 * X.card) = 256 * X.card := by ring
        _ ≤ 8 * (L2 * (2 * H + 29)) := h256X
        _ ≤ 16 * (H * L2 + 15 * L2) := by nlinarith
    omega
  have hfin : 16 * Eall.card ≤ L1 * L2 + 752 * L2 := by
    have hH_mul : H * L2 + 4 * L2 = L1 * L2 := by
      have : H + 4 = L1 := by omega
      calc H * L2 + 4 * L2 = (H + 4) * L2 := by ring
        _ = L1 * L2 := by rw [this]
    nlinarith
  exact hfin

end OddCycleLib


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

/-! ### Section 4: Zero-Exhaustion Theorem C1 on `ZMod L` (`8 * min(|A|, |B|) <= 3 * L + 25`) -/

/-- Zero-exhaustion start-block charging on `ZMod L`: if `A' ⊆ ZMod L` (`L >= 13`) avoids `+3` and `+4`,
then for any `q1 ∈ {1, 2}, q2 ∈ {2, 3}` (`q1 ≠ q2`), `5 * |A'| <= 3 * |A' ∪ (A' + q1) ∪ (A' + q2)|`. -/
private lemma start_block_charging_zmod_strong {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A' : Finset (ZMod L))
    (hno3 : ∀ x ∈ A', x + 3 ∉ A') (hno4 : ∀ x ∈ A', x + 4 ∉ A')
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A'.card + (if q2 = 3 ∧ A'.Nonempty then 1 else 0) ≤
      3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := by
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
  have hlocal : ∀ s ∈ S, 5 * (blk s).card + (if q2 = 3 then 1 else 0) ≤ 3 * (Qblk s).card := by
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
    have hne23 : (2 : ZMod L) ≠ 3 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega),
          show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv
      omega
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
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hT := hcard_from {0, 1, 2, 3, 4} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add (s + 2) hs2).2.1 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ5 : 5 ≤ (Qblk s).card := by simpa using hT
        rw [if_neg hne23]; omega
      · have hT := hcard_from {0, 1, 2, 3, 4, 5} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add s hs_in).2.2 using 1; norm_num
          · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ6 : 6 ≤ (Qblk s).card := by simpa using hT
        rw [if_pos rfl]; omega
      · exact absurd rfl hq12
      · have hT := hcard_from {0, 1, 2, 3, 4, 5} (by decide) (by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · simpa using (hmem_add s hs_in).1
          · simpa using (hmem_add (s + 1) hs1).1
          · simpa using (hmem_add (s + 2) hs2).1
          · convert (hmem_add s hs_in).2.2 using 1; norm_num
          · convert (hmem_add (s + 1) hs1).2.2 using 1; norm_num; ring
          · convert (hmem_add (s + 2) hs2).2.2 using 1; norm_num; ring)
        have hQ6 : 6 ≤ (Qblk s).card := by simpa using hT
        rw [if_pos rfl]; omega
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
      split_ifs <;> omega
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
      split_ifs <;> omega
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
      split_ifs <;> omega
  have hQsub : S.biUnion Qblk ⊆ A' ∪ A'.image (· + q1) ∪ A'.image (· + q2) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨s, _, hzs⟩ := hz
    simp only [Qblk, Finset.mem_union, Finset.mem_image] at hzs ⊢
    rcases hzs with (h0 | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact Or.inl (Or.inl (Finset.mem_filter.mp h0).1)
    · exact Or.inl (Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩)
    · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
  have hbonus : (if q2 = 3 ∧ A'.Nonempty then 1 else 0) ≤ ∑ _s ∈ S, (if q2 = 3 then 1 else 0) := by
    split_ifs with h1 h2
    · obtain ⟨x, hx⟩ := h1.2
      obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.mp (hcover hx)
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
      simpa using hpos
    · exact absurd h1.1 h2
    · simp
    · simp
  calc 5 * A'.card + (if q2 = 3 ∧ A'.Nonempty then 1 else 0)
      ≤ 5 * (S.biUnion blk).card + ∑ _s ∈ S, (if q2 = 3 then 1 else 0) :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 (Finset.card_le_card hcover)) hbonus
    _ ≤ 5 * (∑ s ∈ S, (blk s).card) + ∑ _s ∈ S, (if q2 = 3 then 1 else 0) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 5 Finset.card_biUnion_le) _
    _ = ∑ s ∈ S, (5 * (blk s).card + (if q2 = 3 then 1 else 0)) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ∑ s ∈ S, 3 * (Qblk s).card := Finset.sum_le_sum hlocal
    _ = 3 * ∑ s ∈ S, (Qblk s).card := (Finset.mul_sum _ _ _).symm
    _ = 3 * (S.biUnion Qblk).card := by rw [Finset.card_biUnion hQdisj]
    _ ≤ 3 * (A' ∪ A'.image (· + q1) ∪ A'.image (· + q2)).card := Nat.mul_le_mul_left 3 (Finset.card_le_card hQsub)

private def inList6 (b0 b3 b4 b7 b8 b10 : Bool) : List ℕ :=
  (if b0 then [0] else []) ++ [2] ++ (if b3 then [3] else []) ++ (if b4 then [4] else []) ++
  [5] ++ (if b7 then [7] else []) ++ (if b8 then [8] else []) ++ (if b10 then [10] else [])

private def ok6 (b0 b3 b4 b7 b8 b10 : Bool) : Bool :=
  let L := inList6 b0 b3 b4 b7 b8 b10
  L.all (fun i =>
    !(L.contains (i + 4)) &&
    (!(L.contains (i + 3)) || i == 2 || i == 4 || i == 5))

private def qCnt6 (b0 b3 b4 b7 b8 b10 : Bool) (q1 q2 : ℕ) : ℕ :=
  let L := inList6 b0 b3 b4 b7 b8 b10
  ((List.range 14).filter (fun j =>
    L.contains j || (q1 ≤ j && L.contains (j - q1)) || (q2 ≤ j && L.contains (j - q2)))).length

private lemma inList6_nodup (b0 b3 b4 b7 b8 b10 : Bool) :
    (inList6 b0 b3 b4 b7 b8 b10).Nodup := by
  cases b0 <;> cases b3 <;> cases b4 <;> cases b7 <;> cases b8 <;> cases b10 <;> decide

private lemma mem_inList6_imp (b0 b3 b4 b7 b8 b10 : Bool) (i : ℕ)
    (h : i ∈ inList6 b0 b3 b4 b7 b8 b10) :
    (b0 = true ∧ i = 0) ∨ i = 2 ∨ (b3 = true ∧ i = 3) ∨ (b4 = true ∧ i = 4) ∨
    i = 5 ∨ (b7 = true ∧ i = 7) ∨ (b8 = true ∧ i = 8) ∨ (b10 = true ∧ i = 10) := by
  revert h
  cases b0 <;> cases b3 <;> cases b4 <;> cases b7 <;> cases b8 <;> cases b10 <;>
    simp [inList6]

private lemma qCnt6_eq_card (b0 b3 b4 b7 b8 b10 : Bool) (Iin : Finset ℕ) (n1 n2 : ℕ)
    (hmem : ∀ i, i ∈ inList6 b0 b3 b4 b7 b8 b10 ↔ i ∈ Iin) :
    qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 =
      ((Finset.range 14).filter (fun j =>
        j ∈ Iin ∨ (n1 ≤ j ∧ j - n1 ∈ Iin) ∨ (n2 ≤ j ∧ j - n2 ∈ Iin))).card := by
  dsimp only [qCnt6]
  let L6 := inList6 b0 b3 b4 b7 b8 b10
  let pred : ℕ → Bool := fun j =>
    L6.contains j || (n1 ≤ j && L6.contains (j - n1)) || (n2 ≤ j && L6.contains (j - n2))
  have hnd : ((List.range 14).filter pred).Nodup := List.Nodup.filter pred List.nodup_range
  change ((List.range 14).filter pred).length = _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp only [pred, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
  change (j < 14 ∧ ((j ∈ L6 ∨ n1 ≤ j ∧ j - n1 ∈ L6) ∨ n2 ≤ j ∧ j - n2 ∈ L6)) ↔ _
  simp only [L6, hmem]; tauto

private lemma fin6_charging_check :
    ∀ b0 b3 b4 b7 b8 b10 : Bool,
      ok6 b0 b3 b4 b7 b8 b10 = true →
      5 * (inList6 b0 b3 b4 b7 b8 b10).length ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 1 2 + 2 ∧
      5 * (inList6 b0 b3 b4 b7 b8 b10).length + 1 ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 1 3 ∧
      5 * (inList6 b0 b3 b4 b7 b8 b10).length + 1 ≤ 3 * qCnt6 b0 b3 b4 b7 b8 b10 2 3 := by decide

/-- Full Component Charging Lemma (`THEOREM_C_ALPHA_CROSSING_PROOF.md` Step 3):
for any nonempty dist-4-free `A ⊆ ZMod L` (`L >= 13`) whose `H3(A)` is either empty or contained in
`{y0, y0 + 2, y0 + 3}` for some `y0 ∈ H3(A)`:
- `5 * |A| <= 3 * |A + {0, 1, 2}| + 2`
- `5 * |A| + 1 <= 3 * |A + {0, 1, 3}|` and `5 * |A| + 1 <= 3 * |A + {0, 2, 3}|`. -/
private lemma full_component_charging_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hAne : A.Nonempty)
    (hno4 : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ y0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = y0 ∨ x = y0 + 2 ∨ x = y0 + 3)
    (q1 q2 : ZMod L) (hq1 : q1 = 1 ∨ q1 = 2) (hq2 : q2 = 2 ∨ q2 = 3) (hq12 : q1 ≠ q2) :
    5 * A.card + (if q2 = 3 then 1 else 0) ≤
      3 * (A ∪ A.image (· + q1) ∪ A.image (· + q2)).card + (if q2 = 2 then 2 else 0) := by
  rcases hH3 with hemp | ⟨y0, hy0, hH3_sub⟩
  · have hno3 : ∀ x ∈ A, x + 3 ∉ A := fun x hx hx3 => by
      have hmem : x ∈ A.filter (fun z => z + 3 ∈ A) := Finset.mem_filter.mpr ⟨hx, hx3⟩
      rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty x)
    have h1 := start_block_charging_zmod_strong hL A hno3 hno4 q1 q2 hq1 hq2 hq12
    simp only [hAne, and_true] at h1
    split_ifs at h1 ⊢ <;> omega
  · have hy0A : y0 ∈ A := (Finset.mem_filter.mp hy0).1
    have hy3A : y0 + 3 ∈ A := (Finset.mem_filter.mp hy0).2
    let loI : ℕ := if y0 - 2 ∈ A then 0 else 2
    let hiI : ℕ := if y0 + 6 ∈ A then (if y0 + 8 ∈ A then 10 else 8) else (if y0 + 5 ∈ A then 7 else 5)
    let pos : ℕ → ZMod L := fun i => y0 - 2 + (i : ZMod L)
    have hspan_lt : hiI + 4 - loI ≤ L := by
      by_cases h13 : 14 ≤ L
      · dsimp only [loI, hiI]; split_ifs <;> omega
      · have hL13 : L = 13 := by omega
        by_contra hbig
        have hlo0 : loI = 0 := by dsimp only [loI, hiI] at hbig ⊢; split_ifs at hbig ⊢ <;> omega
        have hhi10 : hiI = 10 := by dsimp only [loI, hiI] at hbig ⊢; split_ifs at hbig ⊢ <;> omega
        have hm2 : y0 - 2 ∈ A := by
          by_contra h; dsimp only [loI] at hlo0; rw [if_neg h] at hlo0; omega
        have hp8 : y0 + 8 ∈ A := by
          by_contra h; dsimp only [hiI] at hhi10; split_ifs at hhi10 <;> omega
        have h8_3 : (y0 + 8) + 3 = y0 - 2 := by
          have h13z : (13 : ZMod L) = 0 := by
            have h1 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
            have h2 : ((13 : ℕ) : ZMod L) = ((L : ℕ) : ZMod L) := congrArg (Nat.cast : ℕ → ZMod L) hL13.symm
            simpa using h2.trans h1
          linear_combination h13z
        have h8H3 : y0 + 8 ∈ A.filter (fun x => x + 3 ∈ A) := Finset.mem_filter.mpr ⟨hp8, h8_3 ▸ hm2⟩
        rcases hH3_sub _ h8H3 with h | h | h
        · have h80 : (8 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h80
          rw [show (8 : ZMod L).val = 8 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 8) (by omega),
              ZMod.val_zero] at hv; omega
        · have h60 : (6 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h60
          rw [show (6 : ZMod L).val = 6 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 6) (by omega),
              ZMod.val_zero] at hv; omega
        · have h50 : (5 : ZMod L) = 0 := by linear_combination h
          have hv := congrArg ZMod.val h50
          rw [show (5 : ZMod L).val = 5 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 5) (by omega),
              ZMod.val_zero] at hv; omega
    have hpos_inj : Set.InjOn pos ((Finset.Icc loI (hiI + 3)) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have h0 : (a : ZMod L) = (b : ZMod L) := add_left_cancel hab
      rcases le_total a b with hle | hle
      · have hd : ((b - a : ℕ) : ZMod L) = 0 := by
          rw [Nat.cast_sub hle]; linear_combination -h0
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      · have hd : ((a - b : ℕ) : ZMod L) = 0 := by
          rw [Nat.cast_sub hle]; linear_combination h0
        have hv := congrArg ZMod.val hd
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    let W_in : Finset (ZMod L) := (Finset.Icc loI hiI).image pos
    let A_in : Finset (ZMod L) := A ∩ W_in
    let A_out : Finset (ZMod L) := A \ A_in
    have hdisj_io : Disjoint A_in A_out := disjoint_sdiff_self_right
    have hunion_io : A_in ∪ A_out = A := Finset.union_sdiff_of_subset Finset.inter_subset_left
    have hne_z : ∀ c : ℕ, 1 ≤ c → c < L → (c : ZMod L) ≠ 0 := by
      intro c hc1 hcl h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hcl, ZMod.val_zero] at hv; omega
    have hnot_h3 : ∀ z : ZMod L, z ≠ y0 → z ≠ y0 + 2 → z ≠ y0 + 3 → z + 3 ∈ A → z ∉ A := by
      intro z h0 h2 h3 hz3 hz
      rcases hH3_sub z (Finset.mem_filter.mpr ⟨hz, hz3⟩) with rfl | rfl | rfl
      · exact h0 rfl
      · exact h2 rfl
      · exact h3 rfl
    have hgap_left : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → pos loI - (k : ZMod L) ∉ A := by
      intro k hk1 hk3
      dsimp only [loI, pos]
      split_ifs with hm2
      · have hsimp : y0 - 2 + ((0 : ℕ) : ZMod L) - (k : ZMod L) = y0 - ((k + 2 : ℕ) : ZMod L) := by push_cast; ring
        rw [hsimp]
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · refine hnot_h3 _ (fun h => hne_z 3 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 6 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hy0A using 1; norm_num
        · intro h4; exact hno4 (y0 - 4) (by convert h4 using 1; norm_num) (by convert hy0A using 1; ring)
        · refine hnot_h3 _ (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 7 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 8 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hm2 using 1; norm_num; ring
      · have hsimp : y0 - 2 + ((2 : ℕ) : ZMod L) - (k : ZMod L) = y0 - (k : ZMod L) := by push_cast; ring
        rw [hsimp]
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · intro h1; exact hno4 (y0 - 1) (by simpa using h1) (by convert hy3A using 1; ring)
        · simpa using hm2
        · refine hnot_h3 _ (fun h => hne_z 3 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 5 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h))
            (fun h => hne_z 6 (by omega) (by omega) (by push_cast at h ⊢; linear_combination -h)) ?_
          convert hy0A using 1; norm_num
    have hgap_right : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → pos hiI + (k : ZMod L) ∉ A := by
      intro k hk1 hk3
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      dsimp only [hiI, pos]
      split_ifs with h6 h8 h5
      · rcases hk_cases with rfl | rfl | rfl
        · intro h9; exact hnot_h3 (y0 + 6)
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 4 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h9 using 1; norm_num; ring) h6
        · intro h10; exact hno4 (y0 + 6) h6 (by convert h10 using 1; norm_num; ring)
        · intro h11; exact hnot_h3 (y0 + 8)
            (fun h => hne_z 8 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 5 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h11 using 1; norm_num; ring) h8
      · rcases hk_cases with rfl | rfl | rfl
        · intro h7; exact hno4 (y0 + 3) hy3A (by convert h7 using 1; norm_num; ring)
        · intro h8'; exact h8 (by convert h8' using 1; norm_num; ring)
        · intro h9; exact hnot_h3 (y0 + 6)
            (fun h => hne_z 6 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 4 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h9 using 1; norm_num; ring) h6
      · rcases hk_cases with rfl | rfl | rfl
        · intro h6'; exact h6 (by convert h6' using 1; norm_num; ring)
        · intro h7; exact hno4 (y0 + 3) hy3A (by convert h7 using 1; norm_num; ring)
        · intro h8'; exact hnot_h3 (y0 + 5)
            (fun h => hne_z 5 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 3 (by omega) (by omega) (by norm_num; linear_combination h))
            (fun h => hne_z 2 (by omega) (by omega) (by norm_num; linear_combination h))
            (by convert h8' using 1; norm_num; ring) h5
      · rcases hk_cases with rfl | rfl | rfl
        · intro h4; exact hno4 y0 hy0A (by convert h4 using 1; norm_num; ring)
        · intro h5'; exact h5 (by convert h5' using 1; norm_num; ring)
        · intro h6'; exact h6 (by convert h6' using 1; norm_num; ring)
    have hAout_no3 : ∀ x ∈ A_out, x + 3 ∉ A_out := by
      intro x hx hx3
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hx3A : x + 3 ∈ A := (Finset.mem_sdiff.mp hx3).1
      have hxnot : x ∉ A_in := (Finset.mem_sdiff.mp hx).2
      have hW_mem : ∀ i : ℕ, loI ≤ i → i ≤ hiI → pos i ∈ W_in := fun i h1 h2 =>
        Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
      have hlo_le2 : loI ≤ 2 := by dsimp only [loI]; split_ifs <;> omega
      have h5_le_hi : 5 ≤ hiI := by dsimp only [hiI]; split_ifs <;> omega
      rcases hH3_sub x (Finset.mem_filter.mpr ⟨hxA, hx3A⟩) with rfl | rfl | rfl
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 2 hlo_le2 (by omega) using 1; dsimp only [pos]; norm_num⟩)
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 4 (by omega) (by omega) using 1; dsimp only [pos]; norm_num; ring⟩)
      · exact hxnot (Finset.mem_inter.mpr ⟨hxA, by convert hW_mem 5 (by omega) h5_le_hi using 1; dsimp only [pos]; norm_num; ring⟩)
    have hAout_no4 : ∀ x ∈ A_out, x + 4 ∉ A_out := fun x hx hx4 =>
      hno4 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx4).1
    let Qop : Finset (ZMod L) → Finset (ZMod L) := fun X => X ∪ X.image (· + q1) ∪ X.image (· + q2)
    have hQdisj_io : Disjoint (Qop A_in) (Qop A_out) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hmemQ : ∀ X : Finset (ZMod L), z ∈ Qop X → ∃ x ∈ X, ∃ r : ℕ, r ≤ 3 ∧ z = x + (r : ZMod L) := by
        intro X hz
        simp only [Qop, Finset.mem_union, Finset.mem_image] at hz
        rcases hz with (h0 | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
        · exact ⟨z, h0, 0, by omega, by simp⟩
        · rcases hq1 with rfl | rfl
          · exact ⟨x, hx, 1, by omega, by norm_num⟩
          · exact ⟨x, hx, 2, by omega, by norm_num⟩
        · rcases hq2 with rfl | rfl
          · exact ⟨x, hx, 2, by omega, by norm_num⟩
          · exact ⟨x, hx, 3, by omega, by norm_num⟩
      obtain ⟨x1, hx1, r1, hr1, hz_eq1⟩ := hmemQ A_in hz1
      obtain ⟨x2, hx2, r2, hr2, hz_eq2⟩ := hmemQ A_out hz2
      have hx2A : x2 ∈ A := (Finset.mem_sdiff.mp hx2).1
      have hx2not : x2 ∉ W_in := fun hw => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mpr ⟨hx2A, hw⟩)
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx1).2
      simp only [Finset.mem_Icc] at hi1
      have hx2_eq : x2 = pos i1 + (r1 : ZMod L) - (r2 : ZMod L) := by linear_combination hz_eq1 - hz_eq2
      by_cases hge : r2 ≤ i1 + r1
      · let j := i1 + r1 - r2
        have hx2_pos : x2 = pos j := by
          rw [hx2_eq]; dsimp only [pos, j]
          rw [Nat.cast_sub hge, Nat.cast_add]; ring
        by_cases hj_lo : j < loI
        · have hk1 : 1 ≤ loI - j := by omega
          have hk3 : loI - j ≤ 3 := by omega
          have hcast : ((loI - j : ℕ) : ZMod L) = (loI : ZMod L) - (j : ZMod L) := Nat.cast_sub (by omega)
          have heq : x2 = pos loI - ((loI - j : ℕ) : ZMod L) := by
            rw [hx2_pos, hcast]; dsimp only [pos]; ring
          exact hgap_left (loI - j) hk1 hk3 (heq ▸ hx2A)
        · by_cases hj_hi : j ≤ hiI
          · exact hx2not (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩, hx2_pos.symm⟩)
          · have hk1 : 1 ≤ j - hiI := by omega
            have hk3 : j - hiI ≤ 3 := by omega
            have hcast : ((j - hiI : ℕ) : ZMod L) = (j : ZMod L) - (hiI : ZMod L) := Nat.cast_sub (by omega)
            have heq : x2 = pos hiI + ((j - hiI : ℕ) : ZMod L) := by
              rw [hx2_pos, hcast]; dsimp only [pos]; ring
            exact hgap_right (j - hiI) hk1 hk3 (heq ▸ hx2A)
      · have hk1 : 1 ≤ loI + r2 - (i1 + r1) := by omega
        have hk3 : loI + r2 - (i1 + r1) ≤ 3 := by omega
        have hcast : ((loI + r2 - (i1 + r1) : ℕ) : ZMod L) = (loI : ZMod L) + (r2 : ZMod L) - ((i1 : ZMod L) + (r1 : ZMod L)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
        have heq : x2 = pos loI - ((loI + r2 - (i1 + r1) : ℕ) : ZMod L) := by
          rw [hx2_eq, hcast]; dsimp only [pos]; ring
        exact hgap_left (loI + r2 - (i1 + r1)) hk1 hk3 (heq ▸ hx2A)
    have h_out : 5 * A_out.card ≤ 3 * (Qop A_out).card := by
      have h1 := start_block_charging_zmod_strong hL A_out hAout_no3 hAout_no4 q1 q2 hq1 hq2 hq12
      change 5 * A_out.card + _ ≤ 3 * (Qop A_out).card at h1
      omega
    -- Bound A_in via fin6_charging_check (only 6 free booleans)!
    let Iin : Finset ℕ := (Finset.Icc loI hiI).filter (fun i => pos i ∈ A)
    have hAin_card : A_in.card = Iin.card := by
      symm
      refine Finset.card_bij (fun i _ => pos i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩⟩
      · intro a ha b hb hab
        exact hpos_inj
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2; omega⟩)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2; omega⟩) hab
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, (Finset.mem_inter.mp hz).1⟩, rfl⟩
    have h2in : 2 ∈ Iin := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩,
       by dsimp only [pos]; convert hy0A using 1; norm_num⟩
    have h5in : 5 ∈ Iin := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩,
       by dsimp only [pos]; convert hy3A using 1; norm_num; ring⟩
    have h1out : 1 ∉ Iin := fun h => hno4 (pos 1) (Finset.mem_filter.mp h).2 (by dsimp only [pos]; convert hy3A using 1; norm_num; ring)
    have h6out : 6 ∉ Iin := fun h => hno4 y0 hy0A (by have h' := (Finset.mem_filter.mp h).2; dsimp only [pos] at h'; convert h' using 1; norm_num; ring)
    have h9out : 9 ∉ Iin := fun h => hno4 (y0 + 3) hy3A (by have h' := (Finset.mem_filter.mp h).2; dsimp only [pos] at h'; convert h' using 1; norm_num; ring)
    let b0 := decide (0 ∈ Iin); let b3 := decide (3 ∈ Iin); let b4 := decide (4 ∈ Iin)
    let b7 := decide (7 ∈ Iin); let b8 := decide (8 ∈ Iin); let b10 := decide (10 ∈ Iin)
    let L6 := inList6 b0 b3 b4 b7 b8 b10
    have hL6_nodup : L6.Nodup := inList6_nodup b0 b3 b4 b7 b8 b10
    have hL6_mem : ∀ i : ℕ, i ∈ L6 ↔ i ∈ Iin := by
      intro i
      have hi11 : i ∈ Iin → i ≤ 10 := fun h => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
        dsimp only [hiI] at this; split_ifs at this <;> omega
      constructor
      · intro h
        have hcases := mem_inList6_imp b0 b3 b4 b7 b8 b10 i h
        rcases hcases with ⟨hb, rfl⟩ | rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | rfl | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩
        · exact of_decide_eq_true hb
        · exact h2in
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
        · exact h5in
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
        · exact of_decide_eq_true hb
      · intro hi
        have hle := hi11 hi
        dsimp only [L6, inList6]
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hb : b0 = true := decide_eq_true hi; simp [hb]
        · exact absurd hi h1out
        · simp
        · have hb : b3 = true := decide_eq_true hi; simp [hb]
        · have hb : b4 = true := decide_eq_true hi; simp [hb]
        · simp
        · exact absurd hi h6out
        · have hb : b7 = true := decide_eq_true hi; simp [hb]
        · have hb : b8 = true := decide_eq_true hi; simp [hb]
        · exact absurd hi h9out
        · have hb : b10 = true := decide_eq_true hi; simp [hb]
    have hL6_len : L6.length = Iin.card := by
      rw [← List.toFinset_card_of_nodup hL6_nodup]
      congr 1; ext i; rw [List.mem_toFinset, hL6_mem]
    have hok6 : ok6 b0 b3 b4 b7 b8 b10 = true := by
      dsimp only [ok6]
      rw [List.all_eq_true]
      intro i hi
      have hiIn : i ∈ Iin := (hL6_mem i).mp hi
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_false_iff_not, beq_iff_eq]
      constructor
      · intro h4
        have h4I : i + 4 ∈ Iin := (hL6_mem (i + 4)).mp h4
        exact hno4 (pos i) (Finset.mem_filter.mp hiIn).2
          (by have h' := (Finset.mem_filter.mp h4I).2; dsimp only [pos] at h' ⊢; convert h' using 1; push_cast; ring)
      · by_cases h3 : i + 3 ∈ L6
        · have h3I : i + 3 ∈ Iin := (hL6_mem (i + 3)).mp h3
          have hH3i : pos i ∈ A.filter (fun x => x + 3 ∈ A) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiIn).2,
              by have h' := (Finset.mem_filter.mp h3I).2; dsimp only [pos] at h' ⊢; convert h' using 1; push_cast; ring⟩
          have hi_in_icc : i ∈ Finset.Icc loI (hiI + 3) :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hiIn).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiIn).1).2; omega⟩
          rcases hH3_sub (pos i) hH3i with h | h | h
          · left; left; right
            have h2icc : 2 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h2icc (by rw [h]; dsimp only [pos]; norm_num)
          · left; right
            have h4icc : 4 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h4icc (by rw [h]; dsimp only [pos]; norm_num; ring)
          · right
            have h5icc : 5 ∈ Finset.Icc loI (hiI + 3) := Finset.mem_Icc.mpr ⟨by dsimp only [loI]; split_ifs <;> omega, by dsimp only [hiI]; split_ifs <;> omega⟩
            exact hpos_inj hi_in_icc h5icc (by rw [h]; dsimp only [pos]; norm_num; ring)
        · left; left; left; exact h3
    have hchk := fin6_charging_check b0 b3 b4 b7 b8 b10 hok6
    have hpopQ_le : ∀ (n1 n2 : ℕ), q1 = (n1 : ZMod L) → q2 = (n2 : ZMod L) → n1 ≤ 3 → n2 ≤ 3 →
        qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 ≤ (Qop A_in).card := by
      intro n1 n2 hn1 hn2 hn1_le hn2_le
      let Jq : Finset ℕ := (Finset.range 14).filter (fun j =>
        j ∈ Iin ∨ (n1 ≤ j ∧ j - n1 ∈ Iin) ∨ (n2 ≤ j ∧ j - n2 ∈ Iin))
      have hJq_eq : qCnt6 b0 b3 b4 b7 b8 b10 n1 n2 = Jq.card :=
        qCnt6_eq_card b0 b3 b4 b7 b8 b10 Iin n1 n2 hL6_mem
      rw [hJq_eq]
      have hJq_icc : ∀ j ∈ Jq, j ∈ Finset.Icc loI (hiI + 3) := by
        intro j hj
        have hor := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_Icc]
        rcases hor with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1; omega
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1; omega
        · have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1; omega
      have hmaps : Set.MapsTo pos (Jq : Set ℕ) (Qop A_in : Set (ZMod L)) := by
        intro j hj
        have hor := (Finset.mem_filter.mp hj).2
        have hmem_Ain : ∀ i ∈ Iin, pos i ∈ A_in := fun i hi =>
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩⟩
        simp only [Finset.mem_coe, Qop, Finset.mem_union, Finset.mem_image]
        rcases hor with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl (hmem_Ain j h0))
        · exact Or.inl (Or.inr ⟨pos (j - n1), hmem_Ain _ h2, by dsimp only [pos]; rw [hn1, Nat.cast_sub h1]; ring⟩)
        · exact Or.inr ⟨pos (j - n2), hmem_Ain _ h2, by dsimp only [pos]; rw [hn2, Nat.cast_sub h1]; ring⟩
      exact Finset.card_le_card_of_injOn pos hmaps (hpos_inj.mono (fun j hj => hJq_icc j hj))
    have h_in : 5 * A_in.card + (if q2 = 3 then 1 else 0) ≤
        3 * (Qop A_in).card + (if q2 = 2 then 2 else 0) := by
      have hlen_eq : A_in.card = (inList6 b0 b3 b4 b7 b8 b10).length := by
        rw [hAin_card, ← hL6_len]
      have hne23 : (2 : ZMod L) ≠ 3 := by
        intro h; have hv := congrArg ZMod.val h
        rw [show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega),
            show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv; omega
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hq := hpopQ_le 1 2 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_neg hne23, if_pos rfl]; omega
      · have hq := hpopQ_le 1 3 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_pos rfl, if_neg hne23.symm]; omega
      · exact absurd rfl hq12
      · have hq := hpopQ_le 2 3 (by norm_num) (by norm_num) (by omega) (by omega)
        rw [if_pos rfl, if_neg hne23.symm]; omega
    have hA_card_eq : A.card = A_in.card + A_out.card := by
      rw [← hunion_io, Finset.card_union_of_disjoint hdisj_io]
    have hQsub : Qop A_in ∪ Qop A_out ⊆ Qop A := by
      intro z hz
      have hmono : ∀ X : Finset (ZMod L), X ⊆ A → Qop X ⊆ Qop A := fun X hXA =>
        Finset.union_subset_union (Finset.union_subset_union hXA (Finset.image_subset_image hXA))
          (Finset.image_subset_image hXA)
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact hmono A_in Finset.inter_subset_left h1
      · exact hmono A_out Finset.sdiff_subset h2
    have hQ_card_ge : (Qop A_in).card + (Qop A_out).card ≤ (Qop A).card := by
      rw [← Finset.card_union_of_disjoint hQdisj_io]
      exact Finset.card_le_card hQsub
    change 5 * A.card + (if q2 = 3 then 1 else 0) ≤ 3 * (Qop A).card + (if q2 = 2 then 2 else 0)
    omega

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
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ y0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = y0 ∨ x = y0 + 2 ∨ x = y0 + 3)
    (hcr : ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A →
      ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    5 * A.card + 3 * B.card ≤ 3 * L + 14 := by
  by_cases hAemp : A = ∅
  · subst hAemp
    have hB_le : B.card ≤ L := by simpa [ZMod.card] using Finset.card_le_univ B
    simp; omega
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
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
  -- Combine full_component_charging_zmod on A with (ka, kb)!
  have hfinish : ∀ (ka kb : ℕ), (ka = 1 ∨ ka = 5) → (kb = 2 ∨ kb = 4) →
      3 * ((Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3) +
        (if (ka = 1 ∧ kb = 2) ∨ (ka = 5 ∧ kb = 4) then 2 else 0) ≤
        14 + (if (ka = 1 ∧ kb = 4) ∨ (ka = 5 ∧ kb = 2) then 1 else 0) →
      5 * A.card + 3 * B.card ≤ 3 * L + 14 := by
    intro ka kb hka hkb hbudget
    let AP := A.image (fun x => x - (ka : ZMod L)) ∪
              A.image (fun x => x - (kb : ZMod L)) ∪
              A.image (fun x => x - (3 : ZMod L))
    have hB_AP : (B ∩ AP).card ≤ (Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3 := by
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
        _ ≤ (Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3 := by omega
    have hB_plus_AP : B.card + AP.card ≤ L + ((Sk ka \ Sk 3).card + (Sk kb \ Sk 3).card + 3) := by
      have hu := Finset.card_union_add_card_inter B AP
      have hleL : (B ∪ AP).card ≤ L := by
        have := Finset.card_le_univ (B ∪ AP); simpa [ZMod.card] using this
      omega
    have h5A_le : 5 * A.card + (if (ka = 1 ∧ kb = 4) ∨ (ka = 5 ∧ kb = 2) then 1 else 0) ≤
        3 * AP.card + (if (ka = 1 ∧ kb = 2) ∨ (ka = 5 ∧ kb = 4) then 2 else 0) := by
      have hshift_card : ∀ (m0 q1 q2 : ZMod L),
          (q1 = 1 ∨ q1 = 2) → (q2 = 2 ∨ q2 = 3) → q1 ≠ q2 →
          (∀ x ∈ A, x - m0 ∈ AP ∧ x + q1 - m0 ∈ AP ∧ x + q2 - m0 ∈ AP) →
          5 * A.card + (if q2 = 3 then 1 else 0) ≤ 3 * AP.card + (if q2 = 2 then 2 else 0) := by
        intro m0 q1 q2 hq1 hq2 hq12 hmem_sh
        let Qset := A ∪ A.image (· + q1) ∪ A.image (· + q2)
        have h1 := full_component_charging_zmod hL A hAne hA_no4 hH3 q1 q2 hq1 hq2 hq12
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
        dsimp only [Qset] at hle
        omega
      have hne_z : ∀ a b : ℕ, a < b → b < 5 → (a : ZMod L) ≠ (b : ZMod L) := by
        intro a b hab hb h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hne23 : (2 : ZMod L) ≠ 3 := by simpa using hne_z 2 3 (by omega) (by omega)
      rcases hka with rfl | rfl <;> rcases hkb with rfl | rfl
      · have h := hshift_card 3 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_neg hne23, if_pos rfl] at h; simpa using h
      · have h := hshift_card 4 1 3 (Or.inl rfl) (Or.inr rfl) (by simpa using hne_z 1 3 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_pos rfl, if_neg hne23.symm] at h; simpa using h
      · have h := hshift_card 5 2 3 (Or.inr rfl) (Or.inr rfl) (by simpa using hne_z 2 3 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩))⟩)
        rw [if_pos rfl, if_neg hne23.symm] at h; simpa using h
      · have h := hshift_card 5 1 2 (Or.inl rfl) (Or.inl rfl) (by simpa using hne_z 1 2 (by omega) (by omega)) (by
          intro x hxA
          refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, rfl⟩)),
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)),
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, by norm_num; ring⟩)⟩)
        rw [if_neg hne23, if_pos rfl] at h; simpa using h
    omega
  rcases ha15 with (h1e | h5e) | ⟨ha1_le, ha5_le⟩ <;> rcases ha24 with ha2_le | ha4_le
  · exact hfinish 1 2 (Or.inl rfl) (Or.inl rfl) (by simp [h1e]; omega)
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp [h1e]; omega)
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp [h5e]; omega)
  · exact hfinish 5 4 (Or.inr rfl) (Or.inr rfl) (by simp [h5e]; omega)
  · exact hfinish 5 2 (Or.inr rfl) (Or.inl rfl) (by simp; omega)
  · exact hfinish 1 4 (Or.inl rfl) (Or.inr rfl) (by simp; omega)

/-- Tight Theorem C1 (`+14`): `8 * min(d(u, O), d(v, O)) <= 3 * L + 14` for all `L >= 13`. -/
theorem thm_c1_pair_bound_14 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 14 := by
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
  -- Either H3(Bz) = ∅ or H3(Az) fits in {x0, x0 + 2, x0 + 3}!
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  by_cases hBemp : H3B = ∅
  · have h1 := thm_c1_asym_zmod hL_ge Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out) (Or.inl hBemp)
      (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA_struct : H3A = ∅ ∨
        ∃ x0 ∈ H3A, ∀ x ∈ H3A, x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      by_cases hAemp : H3A = ∅
      · exact Or.inl hAemp
      · right
        let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
        have hT_ne : T.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hAemp).image _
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
        let m0 := T.min' hT_ne
        have hm0_mem : m0 ∈ T := Finset.min'_mem T hT_ne
        obtain ⟨x0, hx0, hx0_eq⟩ := Finset.mem_image.mp hm0_mem
        refine ⟨x0, hx0, ?_⟩
        intro x hx
        have htx : (x - y0 + 2).val ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hle : m0 ≤ (x - y0 + 2).val := Finset.min'_le T _ htx
        have hlt5 := hT_sub _ htx
        have hm5 := hT_sub _ hm0_mem
        by_cases heq : (x - y0 + 2).val = m0
        · left
          have : x - y0 + 2 = x0 - y0 + 2 := (ZMod.val_injective L) (heq.trans hx0_eq.symm)
          linear_combination this
        · have hno14 := hT_no_adj m0 hm0_mem _ htx (by omega)
          have hdiff : (x - y0 + 2).val - m0 = 2 ∨ (x - y0 + 2).val - m0 = 3 := by omega
          rcases hdiff with hd2 | hd3
          · right; left
            have : x - y0 + 2 = (x0 - y0 + 2) + 2 := (ZMod.val_injective L) (by
              have hz2 : (2 : ZMod L).val = 2 := by simpa using zmod_val_small (L := L) 2 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 2, hx0_eq, hz2, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          · right; right
            have : x - y0 + 2 = (x0 - y0 + 2) + 3 := (ZMod.val_injective L) (by
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 3, hx0_eq, hz3, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
    have h1 := thm_c1_asym_zmod hL_ge Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out) hA_struct
      (hcr_gen u v huU hvU huv hu_out hv_out)
    have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    omega

/-- Main Theorem C1 (`+25` compatibility wrapper): `8 * min(d(u, O), d(v, O)) <= 3 * L + 25`. -/
theorem thm_c1_pair_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    8 * min A.card B.card ≤ 3 * L + 25 := by
  have h := thm_c1_pair_bound_14 hL_ge f hmem hadj hno u v huU hvU huv hu_out hv_out
  dsimp only at h ⊢; omega

/-! ### Section 6: `P_2` (`u - w - v`) Pair Bounds (`3 * min <= L + 4` for `d >= 2`, `3 * (|A|+|B|) <= 2 * L` for `d >= 4`) -/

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

private lemma p2_shift_expansion_ge {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (s1 s2 : ℕ) (hs1 : s1 = 1 ∨ s1 = 5) (hs2 : s2 = 2 ∨ s2 = 4) :
    let P := A.image (fun a => a - (s1 : ZMod L)) ∪ A.image (fun a => a - (s2 : ZMod L)) ∪
             A.image (fun a => a - 3) ∪ A.image (fun a => a - 6)
    2 * A.card ≤ P.card + 1 := by
  intro P
  let Q := P.image (fun z => z + 6)
  have hQcard : Q.card = P.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hA0 : A ⊆ Q := by
    intro a ha
    refine Finset.mem_image.mpr ⟨a - 6, ?_, by ring⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hA3 : A.image (fun a => a + 3) ⊆ Q := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨a - 3, ?_, by ring⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  have hAq : ∀ q : ℕ, (q = 6 - s1 ∨ q = 6 - s2) → ∀ a ∈ A, a + (q : ZMod L) ∈ Q := by
    intro q hq a ha
    rcases hq with rfl | rfl
    · refine Finset.mem_image.mpr ⟨a - (s1 : ZMod L), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      · rcases hs1 with rfl | rfl <;> norm_num <;> ring
    · refine Finset.mem_image.mpr ⟨a - (s2 : ZMod L), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
      · rcases hs2 with rfl | rfl <;> norm_num <;> ring
  let H3 := A.filter (fun x => x + 3 ∈ A)
  let U0 := A ∪ A.image (fun a => a + 3)
  have hU0_sub : U0 ⊆ Q := Finset.union_subset hA0 hA3
  have hU0_card : U0.card + H3.card = 2 * A.card := by
    have h1 := Finset.card_union_add_card_inter A (A.image (fun a => a + 3))
    have h2 : (A.image (fun a => a + 3)).card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have h3 : (A ∩ A.image (fun a => a + 3)).card = H3.card := by
      refine Finset.card_bij (fun z _ => z - 3) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_inter] at hz
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hz.2
        have haz : z - 3 = a := by linear_combination haeq.symm
        rw [haz]; exact Finset.mem_filter.mpr ⟨ha, haeq.symm ▸ hz.1⟩
      · intro a _ b _ h; linear_combination h
      · intro x hx
        have hxf := Finset.mem_filter.mp hx
        exact ⟨x + 3, Finset.mem_inter.mpr ⟨hxf.2, Finset.mem_image.mpr ⟨x, hxf.1, rfl⟩⟩, by ring⟩
    dsimp only [U0]; rw [h2, h3] at h1; omega
  have hU0_le : U0.card ≤ Q.card := Finset.card_le_card hU0_sub
  by_cases hH3_le1 : H3.card ≤ 1
  · omega
  · rcases hH3 with hE | ⟨x0, hx0, hx0_all⟩
    · have hE' : H3 = ∅ := hE
      rw [hE', Finset.card_empty] at hH3_le1; omega
    · have hx0A : x0 ∈ A := (Finset.mem_filter.mp hx0).1
      have hx0_3A : x0 + 3 ∈ A := (Finset.mem_filter.mp hx0).2
      have hnot_both : ¬ (x0 + 2 ∈ H3 ∧ x0 + 3 ∈ H3) := by
        intro ⟨h2, h3⟩
        have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
        have ha6 : (x0 + 3) + 3 ∈ A := (Finset.mem_filter.mp h3).2
        exact hno4A (x0 + 2) ha2 (by convert ha6 using 1; ring)
      have hH3_le2 : H3.card ≤ 2 := by
        by_cases h2 : x0 + 2 ∈ H3
        · have hsub : H3 ⊆ {x0, x0 + 2} := by
            intro x hx
            rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd ⟨h2, hx⟩ hnot_both
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        · have hsub : H3 ⊆ {x0, x0 + 3} := by
            intro x hx
            rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · exact absurd hx h2
            · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      -- Show there exists a witness z ∈ Q \ U0 so U0.card + 1 ≤ Q.card!
      have hex_wit : ∃ z ∈ Q, z ∉ U0 := by
        have hnotU0 : ∀ z : ZMod L, z ∉ A → z - 3 ∉ A → z ∉ U0 := by
          intro z hz1 hz2 hmem
          rcases Finset.mem_union.mp hmem with hA | hA3'
          · exact hz1 hA
          · obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hA3'
            exact hz2 (by convert ha using 1; linear_combination -haeq)
        by_cases h2 : x0 + 2 ∈ H3
        · have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
          have ha5 : x0 + 5 ∈ A := by convert (Finset.mem_filter.mp h2).2 using 1; ring
          refine ⟨x0 + 4, ?_, hnotU0 _ (hno4A x0 hx0A) ?_⟩
          · rcases hs2 with rfl | rfl
            · exact hAq 4 (Or.inr rfl) x0 hx0A
            · convert hAq 2 (Or.inr rfl) (x0 + 2) ha2 using 1; norm_num; ring
          · intro h1
            have h1' : x0 + 1 ∈ A := by convert h1 using 1; ring
            exact hno4A (x0 + 1) h1' (by convert ha5 using 1; ring)
        · have h3 : x0 + 3 ∈ H3 := by
            by_contra h3
            have hsub : H3 ⊆ {x0} := by
              intro x hx
              rcases hx0_all x hx with rfl | rfl | rfl
              · simp
              · exact absurd hx h2
              · exact absurd hx h3
            have := Finset.card_le_card hsub; simp at this; omega
          have ha6 : x0 + 6 ∈ A := by convert (Finset.mem_filter.mp h3).2 using 1; ring
          have hno2 : x0 + 2 ∉ A := fun hm => hno4A (x0 + 2) hm (by convert ha6 using 1; ring)
          have hno4 : x0 + 4 ∉ A := hno4A x0 hx0A
          have hno7 : x0 + 7 ∉ A := fun hm => hno4A (x0 + 3) hx0_3A (by convert hm using 1; ring)
          rcases hs1 with rfl | rfl
          · rcases hs2 with rfl | rfl
            · -- Q has 4, 5
              by_cases h1 : x0 + 1 ∈ A
              · refine ⟨x0 + 5, ?_, hnotU0 _ (fun hm => hno4A (x0 + 1) h1 (by convert hm using 1; ring)) (by convert hno2 using 1; ring)⟩
                exact hAq 5 (Or.inl rfl) x0 hx0A
              · refine ⟨x0 + 4, ?_, hnotU0 _ hno4 (by convert h1 using 1; ring)⟩
                exact hAq 4 (Or.inr rfl) x0 hx0A
            · -- Q has 2, 5
              by_cases h5 : x0 + 5 ∈ A
              · refine ⟨x0 + 7, ?_, hnotU0 _ hno7 (by convert hno4 using 1; ring)⟩
                convert hAq 2 (Or.inr rfl) (x0 + 5) h5 using 1; norm_num; ring
              · refine ⟨x0 + 5, ?_, hnotU0 _ h5 (by convert hno2 using 1; ring)⟩
                exact hAq 5 (Or.inl rfl) x0 hx0A
          · -- Q has 1 (and 2 or 4)
            by_cases h1 : x0 + 1 ∈ A
            · refine ⟨x0 + 5, ?_, hnotU0 _ (fun hm => hno4A (x0 + 1) h1 (by convert hm using 1; ring)) (by convert hno2 using 1; ring)⟩
              rcases hs2 with rfl | rfl
              · convert hAq 4 (Or.inr rfl) (x0 + 1) h1 using 1; norm_num; ring
              · convert hAq 2 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring
            · refine ⟨x0 + 4, ?_, hnotU0 _ hno4 (by convert h1 using 1; ring)⟩
              convert hAq 1 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring
      obtain ⟨z, hzQ, hzU0⟩ := hex_wit
      have hss : insert z U0 ⊆ Q := Finset.insert_subset_iff.mpr ⟨hzQ, hU0_sub⟩
      have hcard := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem hzU0] at hcard
      omega

private lemma p2_cr_window {L : ℕ} [NeZero L] (hL : 13 ≤ L) (k1 k2 : ℕ)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hks : k1 + k2 = 6)
    (y1 y2 : ZMod L) (hncr : ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    (y2 - y1 + ((k2 - 1 : ℕ) : ZMod L)).val < 5 := by
  have hlt := ZMod.val_lt (y2 - y1)
  have hk2_val : (((k2 - 1 : ℕ) : ZMod L)).val = k2 - 1 := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_add, hk2_val]
  by_cases h1 : (y2 - y1).val < k1
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have h2 : L - k2 < (y2 - y1).val := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma p2_min_P4_inter_le_3 {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hno6 : ∀ y ∈ B, y + 6 ∉ A ∧ y - 6 ∉ A)
    (hcr : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) :
    ∃ s1 s2 : ℕ, (s1 = 1 ∨ s1 = 5) ∧ (s2 = 2 ∨ s2 = 4) ∧
      (B.filter (fun y => y + (s1 : ZMod L) ∈ A) ∪
       B.filter (fun y => y + (s2 : ZMod L) ∈ A) ∪
       B.filter (fun y => y + 3 ∈ A)).card ≤ 3 := by
  let S : ℕ → Finset (ZMod L) := fun k => B.filter (fun y => y + (k : ZMod L) ∈ A)
  have hS_mem : ∀ k y, y ∈ S k ↔ y ∈ B ∧ y + (k : ZMod L) ∈ A := fun k y => Finset.mem_filter
  have hS_win : ∀ k1 k2, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ S k1, ∀ y2 ∈ S k2, (y2 - y1 + ((k2 - 1 : ℕ) : ZMod L)).val < 5 := by
    intro k1 k2 hk1 hk2 hks y1 hy1 y2 hy2
    exact p2_cr_window hL k1 k2 hk1 hk2 hks y1 y2
      (hcr k1 k2 hk1 hk2 hks y1 (hS_mem k1 y1 |>.mp hy1).1 (hS_mem k1 y1 |>.mp hy1).2
        y2 (hS_mem k2 y2 |>.mp hy2).1 (hS_mem k2 y2 |>.mp hy2).2)
  have hS3_sub : ∀ z ∈ S 3, ∀ w ∈ S 3, (w - z + 2).val < 5 := fun z hz w hw => by
    simpa using hS_win 3 3 (by omega) (by omega) rfl z hz w hw
  have hS3_le3 : (S 3).card ≤ 3 := by
    by_cases hE : S 3 = ∅
    · simp [hE]
    · obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      -- Take min of (w - z0 + 2).val over w ∈ S 3
      let T := (S 3).image (fun w => (w - z0 + 2).val)
      have hTne : T.Nonempty := ⟨_, Finset.mem_image.mpr ⟨z0, hz0, rfl⟩⟩
      let m0 := T.min' hTne
      obtain ⟨w0, hw0, hw0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
      have hsub : S 3 ⊆ {w0, w0 + 1, w0 + 2} := by
        intro w hw
        have hlt := hS3_sub w0 hw0 w hw
        have hle : m0 ≤ (w - z0 + 2).val := Finset.min'_le T _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
        have hm5 : m0 < 5 := by dsimp only [m0]; rw [← hw0_eq]; exact hS3_sub z0 hz0 w0 hw0
        have hw5 : (w - z0 + 2).val < 5 := hS3_sub z0 hz0 w hw
        have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
        have hdiff : (w - w0).val = (w - z0 + 2).val - m0 := by
          have heq : w - w0 = (w - z0 + 2) - (w0 - z0 + 2) := by ring
          rw [heq]
          have hadd : ((w - z0 + 2) - (w0 - z0 + 2) + (w0 - z0 + 2)).val = (w - z0 + 2).val := by
            congr 1; ring
          rw [ZMod.val_add, hw0_eq] at hadd
          have hlt1 := ZMod.val_lt ((w - z0 + 2) - (w0 - z0 + 2))
          by_cases hsm : ((w - z0 + 2) - (w0 - z0 + 2)).val + m0 < L
          · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
            -- Impossible because (w - w0 + 2).val < 5!
            have hlt' : (w - w0 + 2).val < 5 := hlt
            rw [heq] at hlt'
            rw [ZMod.val_add, h2v] at hlt'
            by_cases hsm2 : ((w - z0 + 2) - (w0 - z0 + 2)).val + 2 < L
            · rw [Nat.mod_eq_of_lt hsm2] at hlt'; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'; omega
        have hval_le2 : (w - w0).val ≤ 2 := by
          rw [ZMod.val_add, h2v, Nat.mod_eq_of_lt (by omega)] at hlt; omega
        have : (w - w0).val = 0 ∨ (w - w0).val = 1 ∨ (w - w0).val = 2 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases this with h0 | h1 | h2
        · left; simpa using zmod_eq_add_nat_of_val w w0 0 (by omega) h0
        · right; left; simpa using zmod_eq_add_nat_of_val w w0 1 (by omega) h1
        · right; right; simpa using zmod_eq_add_nat_of_val w w0 2 (by omega) h2
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
  -- Fact B: For any y1 ∈ S 1 and y5 ∈ S 5, (y1 - y5).val ∈ {1, 2, 3}!
  have h15_diff : ∀ y1 ∈ S 1, ∀ y5 ∈ S 5, (y1 - y5).val = 1 ∨ (y1 - y5).val = 2 ∨ (y1 - y5).val = 3 := by
    intro y1 hy1 y5 hy5
    have hw := hS_win 5 1 (by omega) (by omega) rfl y5 hy5 y1 hy1
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hw
    have h1B := (hS_mem 1 y1).mp hy1; have h5B := (hS_mem 5 y5).mp hy5
    have hne0 : (y1 - y5).val ≠ 0 := by
      intro h0
      have heq : y1 = y5 := by simpa using zmod_eq_add_nat_of_val y1 y5 0 (by omega) h0
      rw [heq] at h1B
      exact hno4A (y5 + 1) (by simpa using h1B.2) (by convert h5B.2 using 1; norm_num; ring)
    have hne4 : (y1 - y5).val ≠ 4 := by
      intro h4
      have heq : y1 = y5 + 4 := by simpa using zmod_eq_add_nat_of_val y1 y5 4 (by omega) h4
      exact hno4B y5 h5B.1 (heq ▸ h1B.1)
    omega
  -- Fact B2: min(|S 1|, |S 5|) ≤ 1!
  have h15_min : (S 1).card ≤ 1 ∨ (S 5).card ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨y5a, hy5a⟩ := Finset.card_pos.mp (by omega : 0 < (S 5).card)
    obtain ⟨y5b, hy5b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy5a]; omega : 0 < ((S 5).erase y5a).card)
    have hne5 : y5b ≠ y5a := (Finset.mem_erase.mp hy5b).1
    have hy5b' : y5b ∈ S 5 := (Finset.mem_erase.mp hy5b).2
    obtain ⟨y1a, hy1a⟩ := Finset.card_pos.mp (by omega : 0 < (S 1).card)
    obtain ⟨y1b, hy1b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy1a]; omega : 0 < ((S 1).erase y1a).card)
    have hne1 : y1b ≠ y1a := (Finset.mem_erase.mp hy1b).1
    have hy1b' : y1b ∈ S 1 := (Finset.mem_erase.mp hy1b).2
    have hno_step1 : ∀ u ∈ S 5, u + 1 ∉ S 5 := by
      intro u hu hu1
      exact (hno6 u ((hS_mem 5 u).mp hu).1).1 (by convert ((hS_mem 5 (u + 1)).mp hu1).2 using 1; norm_num; ring)
    have hdiff_ab : (y1a - y5a).val = 1 ∨ (y1a - y5a).val = 2 ∨ (y1a - y5a).val = 3 := h15_diff y1a hy1a y5a hy5a
    have hdiff_bb : (y1a - y5b).val = 1 ∨ (y1a - y5b).val = 2 ∨ (y1a - y5b).val = 3 := h15_diff y1a hy1a y5b hy5b'
    -- So y5b = y5a + 2 or y5a = y5b + 2!
    have hcase5 : y5b = y5a + 2 ∨ y5a = y5b + 2 := by
      rcases hdiff_ab with ha | ha | ha <;> rcases hdiff_bb with hb | hb | hb
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
          linear_combination e1 - e2) hne5
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          have : y5a = y5b + 1 := by linear_combination e2 - e1
          rw [this] at hy5a; exact hy5a) (hno_step1 y5b hy5b')
      · right
        have e1 := zmod_eq_add_nat_of_val y1a y5a 1 (by omega) ha
        have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
        norm_num at e1 e2; linear_combination e2 - e1
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
          have : y5b = y5a + 1 := by linear_combination e1 - e2
          rw [this] at hy5b'; exact hy5b') (hno_step1 y5a hy5a)
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          linear_combination e1 - e2) hne5
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 2 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
          have : y5a = y5b + 1 := by linear_combination e2 - e1
          rw [this] at hy5a; exact hy5a) (hno_step1 y5b hy5b')
      · left
        have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
        have e2 := zmod_eq_add_nat_of_val y1a y5b 1 (by omega) hb
        norm_num at e1 e2; linear_combination e1 - e2
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 2 (by omega) hb
          have : y5b = y5a + 1 := by linear_combination e1 - e2
          rw [this] at hy5b'; exact hy5b') (hno_step1 y5a hy5a)
      · exact absurd (by
          have e1 := zmod_eq_add_nat_of_val y1a y5a 3 (by omega) ha
          have e2 := zmod_eq_add_nat_of_val y1a y5b 3 (by omega) hb
          linear_combination e1 - e2) hne5
    have huniq1 : ∀ u ∈ S 5, u + 2 ∈ S 5 → ∀ z ∈ S 1, z = u + 3 := by
      intro u hu hu2 z hz
      have h1 := h15_diff z hz u hu
      have h2 := h15_diff z hz (u + 2) hu2
      have hsub : (z - (u + 2)).val + 2 = (z - u).val ∨ (z - u).val + L = (z - (u + 2)).val + 2 := by
        have hadd : ((z - (u + 2)) + 2).val = (z - u).val := by congr 1; ring
        have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
        rw [ZMod.val_add, h2v] at hadd
        by_cases hsm : (z - (u + 2)).val + 2 < L
        · left; rw [Nat.mod_eq_of_lt hsm] at hadd; exact hadd
        · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
      have h3 : (z - u).val = 3 := by omega
      simpa using zmod_eq_add_nat_of_val z u 3 (by omega) h3
    rcases hcase5 with h | h
    · exact hne1 ((huniq1 y5a hy5a (h ▸ hy5b') y1b hy1b').trans (huniq1 y5a hy5a (h ▸ hy5b') y1a hy1a).symm)
    · exact hne1 ((huniq1 y5b hy5b' (h ▸ hy5a) y1b hy1b').trans (huniq1 y5b hy5b' (h ▸ hy5a) y1a hy1a).symm)
  -- Now split on min(|S 2|, |S 4|) == 0, == 1, or >= 2!
  by_cases h24_0 : (S 2).card = 0 ∨ (S 4).card = 0
  · -- Subcase 1: S 2 = ∅ or S 4 = ∅!
    have hex2 : ∃ s2, (s2 = 2 ∨ s2 = 4) ∧ S s2 = ∅ := by
      rcases h24_0 with h | h
      · exact ⟨2, Or.inl rfl, Finset.card_eq_zero.mp h⟩
      · exact ⟨4, Or.inr rfl, Finset.card_eq_zero.mp h⟩
    obtain ⟨s2, hs2, hSs2⟩ := hex2
    by_cases h15_0 : (S 1).card = 0 ∨ (S 5).card = 0
    · rcases h15_0 with h | h
      · refine ⟨1, s2, Or.inl rfl, hs2, ?_⟩
        change (S 1 ∪ S s2 ∪ S 3).card ≤ 3
        rw [Finset.card_eq_zero.mp h, hSs2]; simp; exact hS3_le3
      · refine ⟨5, s2, Or.inr rfl, hs2, ?_⟩
        change (S 5 ∪ S s2 ∪ S 3).card ≤ 3
        rw [Finset.card_eq_zero.mp h, hSs2]; simp; exact hS3_le3
    · push Not at h15_0
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (S 1).card)
      obtain ⟨y5, hy5⟩ := Finset.card_pos.mp (by omega : 0 < (S 5).card)
      have hd := h15_diff y1 hy1 y5 hy5
      -- d = 1 => y5 ∈ S 2 and y1 ∈ S 4; d = 3 => y1 ∈ S 2 and y5 ∈ S 4; both contradict S s2 = ∅!
      have hd2 : (y1 - y5).val = 2 := by
        rcases hd with h1 | h2 | h3
        · exfalso
          have heq : y1 = y5 + 1 := by simpa using zmod_eq_add_nat_of_val y1 y5 1 (by omega) h1
          have hy5_S2 : y5 ∈ S 2 := (hS_mem 2 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
            by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
          have hy1_S4 : y1 ∈ S 4 := (hS_mem 4 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
            by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
          rcases hs2 with rfl | rfl
          · exact Finset.notMem_empty _ (hSs2 ▸ hy5_S2)
          · exact Finset.notMem_empty _ (hSs2 ▸ hy1_S4)
        · exact h2
        · exfalso
          have heq : y1 = y5 + 3 := by simpa using zmod_eq_add_nat_of_val y1 y5 3 (by omega) h3
          have hy1_S2 : y1 ∈ S 2 := (hS_mem 2 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
            by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
          have hy5_S4 : y5 ∈ S 4 := (hS_mem 4 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
            by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
          rcases hs2 with rfl | rfl
          · exact Finset.notMem_empty _ (hSs2 ▸ hy1_S2)
          · exact Finset.notMem_empty _ (hSs2 ▸ hy5_S4)
      have heq : y1 = y5 + 2 := by simpa using zmod_eq_add_nat_of_val y1 y5 2 (by omega) hd2
      have hy1_S3 : y1 ∈ S 3 := (hS_mem 3 y1).mpr ⟨((hS_mem 1 y1).mp hy1).1,
        by convert ((hS_mem 5 y5).mp hy5).2 using 1; rw [heq]; norm_num; ring⟩
      have hy5_S3 : y5 ∈ S 3 := (hS_mem 3 y5).mpr ⟨((hS_mem 5 y5).mp hy5).1,
        by convert ((hS_mem 1 y1).mp hy1).2 using 1; rw [heq]; norm_num; ring⟩
      rcases h15_min with h1le | h5le
      · have hS1_eq : S 1 = {y1} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (S 1).card = 1)
          have : y1 = a := Finset.mem_singleton.mp (ha ▸ hy1); rwa [← this] at ha
        refine ⟨1, s2, Or.inl rfl, hs2, ?_⟩
        change (S 1 ∪ S s2 ∪ S 3).card ≤ 3
        rw [hS1_eq, hSs2, Finset.union_empty]
        have : ({y1} ∪ S 3) = S 3 := Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy1_S3)
        rw [this]; exact hS3_le3
      · have hS5_eq : S 5 = {y5} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (S 5).card = 1)
          have : y5 = a := Finset.mem_singleton.mp (ha ▸ hy5); rwa [← this] at ha
        refine ⟨5, s2, Or.inr rfl, hs2, ?_⟩
        change (S 5 ∪ S s2 ∪ S 3).card ≤ 3
        rw [hS5_eq, hSs2, Finset.union_empty]
        have : ({y5} ∪ S 3) = S 3 := Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hy5_S3)
        rw [this]; exact hS3_le3
  · -- Both S 2 and S 4 are nonempty!
    push Not at h24_0
    by_cases h24_1 : (S 2).card ≤ 1 ∨ (S 4).card ≤ 1
    · -- Subcase 2: min(|S 2|, |S 4|) = 1!
      have hex1 : ∃ s1, (s1 = 1 ∨ s1 = 5) ∧ (S s1).card ≤ 1 := by
        rcases h15_min with h | h
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨5, Or.inr rfl, h⟩
      have hex2 : ∃ s2, (s2 = 2 ∨ s2 = 4) ∧ (S s2).card = 1 := by
        rcases h24_1 with h | h
        · exact ⟨2, Or.inl rfl, by omega⟩
        · exact ⟨4, Or.inr rfl, by omega⟩
      obtain ⟨s1, hs1, hcs1⟩ := hex1
      obtain ⟨s2, hs2, hcs2⟩ := hex2
      by_cases hS3_1 : (S 3).card ≤ 1
      · refine ⟨s1, s2, hs1, hs2, ?_⟩
        change (S s1 ∪ S s2 ∪ S 3).card ≤ 3
        have h1 := Finset.card_union_le (S s1 ∪ S s2) (S 3)
        have h2 := Finset.card_union_le (S s1) (S s2)
        omega
      · -- |S 3| >= 2! Pick two distinct elements z1, z2 ∈ S 3 with z2 = z1 + 1 or z2 = z1 + 2!
        obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (S 3).card)
        obtain ⟨z2, hz2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz1]; omega : 0 < ((S 3).erase z1).card)
        have hz_ne : z2 ≠ z1 := (Finset.mem_erase.mp hz2).1
        have hz2' : z2 ∈ S 3 := (Finset.mem_erase.mp hz2).2
        have hwin := hS3_sub z1 hz1 z2 hz2'
        have hstep : z2 = z1 + 1 ∨ z2 = z1 + 2 ∨ z1 = z2 + 1 ∨ z1 = z2 + 2 := by
          have hv := hwin
          have : (z2 - z1 + 2).val = 0 ∨ (z2 - z1 + 2).val = 1 ∨ (z2 - z1 + 2).val = 2 ∨
                 (z2 - z1 + 2).val = 3 ∨ (z2 - z1 + 2).val = 4 := by omega
          rcases this with h0 | h1 | h2 | h3 | h4
          · right; right; right
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 0 (by omega) (by convert h0 using 2; ring)
            norm_num at e; linear_combination -e
          · right; right; left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 1 (by omega) (by convert h1 using 2; ring)
            norm_num at e; linear_combination -e
          · exfalso
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 2 (by omega) (by convert h2 using 2; ring)
            norm_num at e; exact hz_ne (by linear_combination e)
          · left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
          · right; left
            have e := zmod_eq_add_nat_of_val (z2 + 2) z1 4 (by omega) (by convert h4 using 2; ring)
            norm_num at e; linear_combination e
        have hS3_ne3 : (S 3).card = 2 := by
          by_contra hne2
          have h3 : (S 3).card = 3 := by omega
          -- If |S 3| = 3, then S 3 = {w0, w0 + 1, w0 + 2}, forcing w0+1, w0+2 ∈ S 2 AND w0, w0+1 ∈ S 4!
          let T := (S 3).image (fun w => (w - z1 + 2).val)
          have hTne : T.Nonempty := ⟨_, Finset.mem_image.mpr ⟨z1, hz1, rfl⟩⟩
          let m0 := T.min' hTne
          obtain ⟨w0, hw0, hw0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hTne)
          have hsub3 : S 3 ⊆ {w0, w0 + 1, w0 + 2} := by
            intro w hw
            have hlt := hS3_sub w0 hw0 w hw
            have hle : m0 ≤ (w - z1 + 2).val := Finset.min'_le T _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
            have hm5 : m0 < 5 := by dsimp only [m0]; rw [← hw0_eq]; exact hS3_sub z1 hz1 w0 hw0
            have hw5 : (w - z1 + 2).val < 5 := hS3_sub z1 hz1 w hw
            have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
            have hdiff : (w - w0).val = (w - z1 + 2).val - m0 := by
              have heq : w - w0 = (w - z1 + 2) - (w0 - z1 + 2) := by ring
              rw [heq]
              have hadd : ((w - z1 + 2) - (w0 - z1 + 2) + (w0 - z1 + 2)).val = (w - z1 + 2).val := by congr 1; ring
              rw [ZMod.val_add, hw0_eq] at hadd
              have hlt1 := ZMod.val_lt ((w - z1 + 2) - (w0 - z1 + 2))
              by_cases hsm : ((w - z1 + 2) - (w0 - z1 + 2)).val + m0 < L
              · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
                have hlt' : (w - w0 + 2).val < 5 := hlt; rw [heq] at hlt'
                rw [ZMod.val_add, h2v] at hlt'
                by_cases hsm2 : ((w - z1 + 2) - (w0 - z1 + 2)).val + 2 < L
                · rw [Nat.mod_eq_of_lt hsm2] at hlt'; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt'; omega
            have hval_le2 : (w - w0).val ≤ 2 := by
              rw [ZMod.val_add, h2v, Nat.mod_eq_of_lt (by omega)] at hlt; omega
            have : (w - w0).val = 0 ∨ (w - w0).val = 1 ∨ (w - w0).val = 2 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with h0 | h1 | h2
            · left; simpa using zmod_eq_add_nat_of_val w w0 0 (by omega) h0
            · right; left; simpa using zmod_eq_add_nat_of_val w w0 1 (by omega) h1
            · right; right; simpa using zmod_eq_add_nat_of_val w w0 2 (by omega) h2
          have hcard_tri : ({w0, w0 + 1, w0 + 2} : Finset (ZMod L)).card = 3 := by
            have h01 : w0 ≠ w0 + 1 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have h02 : w0 ≠ w0 + 2 := fun h => by
              have : (2 : ZMod L) = 0 := by linear_combination -h
              have h2v : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
              have := congrArg ZMod.val this; rw [h2v, ZMod.val_zero] at this; omega
            have h12 : w0 + 1 ≠ w0 + 2 := fun h => h01 (by linear_combination h)
            simp [h01, h02, h12]
          have hS3_eq : S 3 = {w0, w0 + 1, w0 + 2} := Finset.eq_of_subset_of_card_le hsub3 (by omega)
          have hw0_1 : w0 + 1 ∈ S 3 := hS3_eq ▸ by simp
          have hw0_2 : w0 + 2 ∈ S 3 := hS3_eq ▸ by simp
          have hS2_ge2 : 2 ≤ (S 2).card := by
            have h1 : w0 + 1 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp hw0_1).1,
              by convert ((hS_mem 3 _).mp hw0).2 using 1; norm_num; ring⟩
            have h2 : w0 + 2 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp hw0_2).1,
              by convert ((hS_mem 3 _).mp hw0_1).2 using 1; norm_num; ring⟩
            have hne : w0 + 1 ≠ w0 + 2 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have hsub : {w0 + 1, w0 + 2} ⊆ S 2 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
          have hS4_ge2 : 2 ≤ (S 4).card := by
            have h1 : w0 ∈ S 4 := (hS_mem 4 _).mpr ⟨((hS_mem 3 _).mp hw0).1,
              by convert ((hS_mem 3 _).mp hw0_1).2 using 1; norm_num; ring⟩
            have h2 : w0 + 1 ∈ S 4 := (hS_mem 4 _).mpr ⟨((hS_mem 3 _).mp hw0_1).1,
              by convert ((hS_mem 3 _).mp hw0_2).2 using 1; norm_num; ring⟩
            have hne : w0 ≠ w0 + 1 := fun h => by
              have : (1 : ZMod L) = 0 := by linear_combination -h
              have := congrArg ZMod.val this; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this; omega
            have hsub : {w0, w0 + 1} ⊆ S 4 := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
          rcases hs2 with rfl | rfl <;> omega
        -- Now |S 3| = 2, and either adj (diff 1 => S s2 ⊆ S 3!) or gap 2 (diff 2 => S s1 ⊆ S 3!)
        have hstep1_ok : ∀ a ∈ S 3, a + 1 ∈ S 3 →
            (S s1 ∪ S s2 ∪ S 3).card ≤ 3 := by
          intro a ha ha1
          have ha_S4 : a ∈ S 4 := (hS_mem 4 a).mpr ⟨((hS_mem 3 a).mp ha).1,
            by convert ((hS_mem 3 _).mp ha1).2 using 1; norm_num; ring⟩
          have ha1_S2 : a + 1 ∈ S 2 := (hS_mem 2 _).mpr ⟨((hS_mem 3 _).mp ha1).1,
            by convert ((hS_mem 3 a).mp ha).2 using 1; norm_num; ring⟩
          have hSs2_sub : S s2 ⊆ S 3 := by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcs2
            rcases hs2 with rfl | rfl
            · have : a + 1 = u := Finset.mem_singleton.mp (hu ▸ ha1_S2)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha1
            · have : a = u := Finset.mem_singleton.mp (hu ▸ ha_S4)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha
          have hu_eq : S s1 ∪ S s2 ∪ S 3 = S s1 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro ((h | h) | h)
              · exact Or.inl h
              · exact Or.inr (hSs2_sub h)
              · exact Or.inr h
            · rintro (h | h); exact Or.inl (Or.inl h); exact Or.inr h
          rw [hu_eq]
          have := Finset.card_union_le (S s1) (S 3); omega
        have hstep2_ok : ∀ a ∈ S 3, a + 2 ∈ S 3 →
            (S s1 ∪ S s2 ∪ S 3).card ≤ 3 := by
          intro a ha ha2
          have ha_S5 : a ∈ S 5 := (hS_mem 5 a).mpr ⟨((hS_mem 3 a).mp ha).1,
            by convert ((hS_mem 3 _).mp ha2).2 using 1; norm_num; ring⟩
          have ha2_S1 : a + 2 ∈ S 1 := (hS_mem 1 _).mpr ⟨((hS_mem 3 _).mp ha2).1,
            by convert ((hS_mem 3 a).mp ha).2 using 1; norm_num; ring⟩
          have hSs1_sub : S s1 ⊆ S 3 := by
            have hpos : 0 < (S s1).card := by
              rcases hs1 with rfl | rfl
              · exact Finset.card_pos.mpr ⟨_, ha2_S1⟩
              · exact Finset.card_pos.mpr ⟨_, ha_S5⟩
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (S s1).card = 1)
            rcases hs1 with rfl | rfl
            · have : a + 2 = u := Finset.mem_singleton.mp (hu ▸ ha2_S1)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha2
            · have : a = u := Finset.mem_singleton.mp (hu ▸ ha_S5)
              rw [hu, ← this]; exact Finset.singleton_subset_iff.mpr ha
          have hu_eq : S s1 ∪ S s2 ∪ S 3 = S s2 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro ((h | h) | h)
              · exact Or.inr (hSs1_sub h)
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h); exact Or.inl (Or.inr h); exact Or.inr h
          rw [hu_eq]
          have := Finset.card_union_le (S s2) (S 3); omega
        refine ⟨s1, s2, hs1, hs2, ?_⟩
        rcases hstep with rfl | rfl | rfl | rfl
        · exact hstep1_ok z1 hz1 hz2'
        · exact hstep2_ok z1 hz1 hz2'
        · exact hstep1_ok z2 hz2' hz1
        · exact hstep2_ok z2 hz2' hz1
    · -- Subcase 3: |S 2| >= 2 AND |S 4| >= 2!
      push Not at h24_1
      obtain ⟨y4a, hy4a⟩ := Finset.card_pos.mp (by omega : 0 < (S 4).card)
      obtain ⟨y4b, hy4b⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy4a]; omega : 0 < ((S 4).erase y4a).card)
      have hne4 : y4b ≠ y4a := (Finset.mem_erase.mp hy4b).1
      have hy4b' : y4b ∈ S 4 := (Finset.mem_erase.mp hy4b).2
      obtain ⟨x2a, hx2a⟩ := Finset.card_pos.mp (by omega : 0 < (S 2).card)
      -- Every y ∈ S 4 satisfies (y - x2a + 3).val < 5, and diff of any two in S 4 cannot be 2 (hno6) or 4 (hno4B)!
      have h4_no2 : ∀ u ∈ S 4, u + 2 ∉ S 4 := fun u hu hu2 =>
        (hno6 u ((hS_mem 4 u).mp hu).1).1 (by convert ((hS_mem 4 _).mp hu2).2 using 1; norm_num; ring)
      have h4_no4 : ∀ u ∈ S 4, u + 4 ∉ S 4 := fun u hu hu4 =>
        hno4B u ((hS_mem 4 u).mp hu).1 ((hS_mem 4 _).mp hu4).1
      -- Pick min of (y - x2a + 3).val in S 4 -> y0!
      let T4 := (S 4).image (fun y => (y - x2a + 3).val)
      have hT4ne : T4.Nonempty := ⟨_, Finset.mem_image.mpr ⟨y4a, hy4a, rfl⟩⟩
      let m4 := T4.min' hT4ne
      obtain ⟨y0, hy0, hy0_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T4 hT4ne)
      have hS4_diff : ∀ y ∈ S 4, y = y0 ∨ y = y0 + 1 ∨ y = y0 + 3 := by
        intro y hy
        have hlt_y : (y - x2a + 3).val < 5 := by simpa using hS_win 2 4 (by omega) (by omega) rfl x2a hx2a y hy
        have hlt_0 : m4 < 5 := by dsimp only [m4]; rw [← hy0_eq]; simpa using hS_win 2 4 (by omega) (by omega) rfl x2a hx2a y0 hy0
        have hle : m4 ≤ (y - x2a + 3).val := Finset.min'_le T4 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        have hsub : (y - y0).val = (y - x2a + 3).val - m4 := by
          have heq : y - y0 = (y - x2a + 3) - (y0 - x2a + 3) := by ring
          rw [heq]
          have hadd : ((y - x2a + 3) - (y0 - x2a + 3) + (y0 - x2a + 3)).val = (y - x2a + 3).val := by congr 1; ring
          rw [ZMod.val_add, hy0_eq] at hadd
          by_cases hsm : ((y - x2a + 3) - (y0 - x2a + 3)).val + m4 < L
          · rw [Nat.mod_eq_of_lt hsm] at hadd; omega
          · have hlt_v := ZMod.val_lt ((y - x2a + 3) - (y0 - x2a + 3))
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
        have : (y - y0).val = 0 ∨ (y - y0).val = 1 ∨ (y - y0).val = 2 ∨ (y - y0).val = 3 ∨ (y - y0).val = 4 := by omega
        rcases this with h0 | h1 | h2 | h3 | h4
        · left; simpa using zmod_eq_add_nat_of_val y y0 0 (by omega) h0
        · right; left; simpa using zmod_eq_add_nat_of_val y y0 1 (by omega) h1
        · exact absurd (by simpa [zmod_eq_add_nat_of_val y y0 2 (by omega) h2] using hy) (h4_no2 y0 hy0)
        · right; right; simpa using zmod_eq_add_nat_of_val y y0 3 (by omega) h3
        · exact absurd (by simpa [zmod_eq_add_nat_of_val y y0 4 (by omega) h4] using hy) (h4_no4 y0 hy0)
      have hS4_not13 : ¬ (y0 + 1 ∈ S 4 ∧ y0 + 3 ∈ S 4) := fun ⟨h1, h3⟩ =>
        h4_no2 (y0 + 1) h1 (by convert h3 using 1; ring)
      by_cases hy01 : y0 + 1 ∈ S 4
      · -- Case 3a: S 4 = {y0, y0 + 1}! Pick P = {5, 4, 3, 6} -> S 5 = {y0} ⊆ S 4, and S 3 \ {y0, y0+1} has size ≤ 1!
        have hS4_eq : S 4 ⊆ {y0, y0 + 1} := by
          intro y hy; rcases hS4_diff y hy with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd ⟨hy01, hy⟩ hS4_not13
        have hy0B : y0 ∈ B := ((hS_mem 4 y0).mp hy0).1
        have hy01B : y0 + 1 ∈ B := ((hS_mem 4 _).mp hy01).1
        have hy04A : y0 + 4 ∈ A := ((hS_mem 4 y0).mp hy0).2
        have hy05A : y0 + 5 ∈ A := by convert ((hS_mem 4 _).mp hy01).2 using 1; norm_num; ring
        have hy0_S5 : y0 ∈ S 5 := (hS_mem 5 y0).mpr ⟨hy0B, hy05A⟩
        have hy01_S3 : y0 + 1 ∈ S 3 := (hS_mem 3 _).mpr ⟨hy01B, by convert hy04A using 1; norm_num; ring⟩
        -- Every x ∈ S 2 satisfies (x - y0).val ∈ {0, 1, 2, 3}!
        have hS2_in : ∀ x ∈ S 2, x = y0 ∨ x = y0 + 1 ∨ x = y0 + 2 ∨ x = y0 + 3 := by
          intro x hx
          have h1 := hS_win 4 2 (by omega) (by omega) rfl y0 hy0 x hx
          have h2 := hS_win 4 2 (by omega) (by omega) rfl (y0 + 1) hy01 x hx
          simp only [show (2 - 1 : ℕ) = 1 by omega, Nat.cast_one] at h1 h2
          -- h1: (x - y0 + 1).val < 5; h2: (x - (y0 + 1) + 1).val = (x - y0).val < 5!
          have h2' : (x - y0).val < 5 := by convert h2 using 2; ring
          have h1' : (x - y0).val ≠ 4 := by
            intro h4
            rw [ZMod.val_add, h4, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          have : (x - y0).val = 0 ∨ (x - y0).val = 1 ∨ (x - y0).val = 2 ∨ (x - y0).val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · left; simpa using zmod_eq_add_nat_of_val x y0 0 (by omega) h0
          · right; left; simpa using zmod_eq_add_nat_of_val x y0 1 (by omega) h1
          · right; right; left; simpa using zmod_eq_add_nat_of_val x y0 2 (by omega) h2
          · right; right; right; simpa using zmod_eq_add_nat_of_val x y0 3 (by omega) h3
        -- Show S 5 ⊆ {y0} using |S 2| >= 2 (forces an element of S 1 in {y0+1, y0+2, y0+3})!
        have hS5_sub : S 5 ⊆ {y0} := by
          -- First find some x1 ∈ S 2 with x1 ≠ y0, so x1 ∈ {y0+1, y0+2, y0+3}!
          obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by
            have h1 := Finset.card_erase_le (s := S 2) (a := y0)
            by_cases hm : y0 ∈ S 2
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega : 0 < ((S 2).erase y0).card)
          have hx1_ne : x1 ≠ y0 := (Finset.mem_erase.mp hx1).1
          have hx1' : x1 ∈ S 2 := (Finset.mem_erase.mp hx1).2
          have hno5_m1 : y0 - 1 ∉ S 5 := fun h =>
            (hno6 (y0 - 1) ((hS_mem 5 _).mp h).1).1 (by convert hy05A using 1; ring)
          have hno5_p1 : y0 + 1 ∉ S 5 := fun h =>
            (hno6 y0 hy0B).1 (by convert ((hS_mem 5 _).mp h).2 using 1; norm_num; ring)
          have hno5_p2 : y0 + 2 ∉ S 5 := fun h =>
            (hno6 (y0 + 1) hy01B).1 (by convert ((hS_mem 5 _).mp h).2 using 1; norm_num; ring)
          have hno5_m3 : y0 - 3 ∉ S 5 := fun h =>
            hno4B (y0 - 3) ((hS_mem 5 _).mp h).1 (by convert hy01B using 1; ring)
          -- Helper: if u ∈ S 1 and u = y0 + 3, every z ∈ S 5 has z = y0 (since z ∈ {y0, y0+1, y0+2}!)
          -- If u ∈ S 1 and u = y0 + 2 (and y0+2 ∈ B), z ∈ {y0-1, y0, y0+1} -> z = y0!
          -- If u ∈ S 1 and u = y0 + 1 (and y0+2 ∈ B), z ∈ {y0-2, y0-1, y0} and y0-2 ∉ B (dist 4 from y0+2)!
          have hS5_of_S1 : ∀ u ∈ S 1, (u = y0 + 3 ∨ (u = y0 + 2 ∧ y0 + 2 ∈ B) ∨ (u = y0 + 1 ∧ y0 + 2 ∈ B)) →
              S 5 ⊆ {y0} := by
            intro u hu hcase z hz
            rw [Finset.mem_singleton]
            have hd := h15_diff u hu z hz
            rcases hcase with rfl | ⟨rfl, hB2⟩ | ⟨rfl, hB2⟩
            · rcases hd with h1 | h2 | h3
              · exfalso; exact hno5_p2 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 3) z 1 (by omega) h1
                  have : z = y0 + 2 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso; exact hno5_p1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 3) z 2 (by omega) h2
                  have : z = y0 + 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · have e := zmod_eq_add_nat_of_val (y0 + 3) z 3 (by omega) h3
                norm_num at e; linear_combination -e
            · rcases hd with h1 | h2 | h3
              · exfalso; exact hno5_p1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 2) z 1 (by omega) h1
                  have : z = y0 + 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · have e := zmod_eq_add_nat_of_val (y0 + 2) z 2 (by omega) h2
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 2) z 3 (by omega) h3
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
            · rcases hd with h1 | h2 | h3
              · have e := zmod_eq_add_nat_of_val (y0 + 1) z 1 (by omega) h1
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 1) z 2 (by omega) h2
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso
                have e := zmod_eq_add_nat_of_val (y0 + 1) z 3 (by omega) h3
                have hz2 : z + 4 = y0 + 2 := by norm_num at e; linear_combination -e
                exact hno4B z ((hS_mem 5 z).mp hz).1 (hz2 ▸ hB2)
          by_cases h3 : y0 + 3 ∈ S 2
          · exact hS5_of_S1 (y0 + 3) ((hS_mem 1 _).mpr ⟨((hS_mem 2 _).mp h3).1, by convert hy04A using 1; norm_num; ring⟩) (Or.inl rfl)
          · by_cases h2 : y0 + 2 ∈ S 2
            · have hB2 : y0 + 2 ∈ B := ((hS_mem 2 _).mp h2).1
              -- Other element of S 2 must be y0 or y0 + 1!
              obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h2]; omega : 0 < ((S 2).erase (y0 + 2)).card)
              have hx2_ne : x2 ≠ y0 + 2 := (Finset.mem_erase.mp hx2).1
              have hx2' : x2 ∈ S 2 := (Finset.mem_erase.mp hx2).2
              rcases hS2_in x2 hx2' with hx2_eq | hx2_eq | hx2_eq | hx2_eq
              · exact hS5_of_S1 (y0 + 1) ((hS_mem 1 _).mpr ⟨hy01B, by convert ((hS_mem 2 _).mp hx2').2 using 1; rw [hx2_eq]; norm_num; ring⟩)
                  (Or.inr (Or.inr ⟨rfl, hB2⟩))
              · exact hS5_of_S1 (y0 + 2) ((hS_mem 1 _).mpr ⟨hB2, by convert ((hS_mem 2 _).mp hx2').2 using 1; rw [hx2_eq]; norm_num; ring⟩)
                  (Or.inr (Or.inl ⟨rfl, hB2⟩))
              · exact absurd hx2_eq hx2_ne
              · exact absurd (hx2_eq ▸ hx2') h3
            · -- Neither y0+2 nor y0+3 in S 2, so S 2 = {y0, y0 + 1}!
              have h0_in : y0 ∈ S 2 := by
                by_contra h0
                have hsub : S 2 ⊆ {y0 + 1} := by
                  intro x hx; rcases hS2_in x hx with rfl | rfl | rfl | rfl
                  · exact absurd hx h0
                  · simp
                  · exact absurd hx h2
                  · exact absurd hx h3
                have := Finset.card_le_card hsub; simp at this; omega
              have h1_in : y0 + 1 ∈ S 2 := by
                rcases hS2_in x1 hx1' with rfl | rfl | rfl | rfl
                · exact absurd rfl hx1_ne
                · exact hx1'
                · exact absurd hx1' h2
                · exact absurd hx1' h3
              -- Here y0+2 ∈ A (from y0 ∈ S 2) and y0+3 ∈ A (from y0+1 ∈ S 2)!
              -- So y0+1 ∈ S 1! Every z ∈ S 5 satisfies (y0+1 - z).val ∈ {1,2,3} => z ∈ {y0, y0-1, y0-2}.
              -- y0-1 ∉ S 5 (hno5_m1), and y0-2 ∉ S 5 because (y0-2)+5 = y0+3 ∈ A AND y0-2 ∈ B, wait: (y0-2)+6 = y0+4 ∈ A (hno6)!!
              intro z hz; rw [Finset.mem_singleton]
              have hy01_S1 : y0 + 1 ∈ S 1 := (hS_mem 1 _).mpr ⟨hy01B, by convert ((hS_mem 2 _).mp h0_in).2 using 1; norm_num; ring⟩
              rcases h15_diff (y0 + 1) hy01_S1 z hz with h1 | h2' | h3'
              · have e := zmod_eq_add_nat_of_val (y0 + 1) z 1 (by omega) h1
                norm_num at e; linear_combination -e
              · exfalso; exact hno5_m1 (by
                  have e := zmod_eq_add_nat_of_val (y0 + 1) z 2 (by omega) h2'
                  have : z = y0 - 1 := by norm_num at e; linear_combination -e
                  rwa [← this])
              · exfalso
                have e := zmod_eq_add_nat_of_val (y0 + 1) z 3 (by omega) h3'
                have hz6 : z + 6 = y0 + 4 := by norm_num at e; linear_combination -e
                exact (hno6 z ((hS_mem 5 z).mp hz).1).1 (hz6 ▸ hy04A)
        -- Every z ∈ S 3 satisfies z ∈ {y0-1, y0, y0+1, y0+2}, and ¬ (y0-1 ∈ S 3 ∧ y0+2 ∈ S 3)!
        have hS3_in : ∀ z ∈ S 3, z = y0 - 1 ∨ z = y0 ∨ z = y0 + 1 ∨ z = y0 + 2 := by
          intro z hz
          have hw := hS3_sub (y0 + 1) hy01_S3 z hz
          have hw' : (z - y0 + 1).val < 5 := by convert hw using 2; ring
          have hne4 : (z - y0 + 1).val ≠ 4 := by
            intro h4
            have ez : z = y0 + 3 := by
              have e := zmod_eq_add_nat_of_val (z + 1) y0 4 (by omega) (by convert h4 using 2; ring)
              norm_num at e; linear_combination e
            exact (hno6 y0 hy0B).1 (by convert ((hS_mem 3 z).mp hz).2 using 1; rw [ez]; norm_num; ring)
          have : (z - y0 + 1).val = 0 ∨ (z - y0 + 1).val = 1 ∨ (z - y0 + 1).val = 2 ∨ (z - y0 + 1).val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 0 (by omega) (by convert h0 using 2; ring)
            norm_num at e; linear_combination e
          · right; left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 1 (by omega) (by convert h1 using 2; ring)
            norm_num at e; linear_combination e
          · right; right; left
            have e := zmod_eq_add_nat_of_val (z + 1) y0 2 (by omega) (by convert h2 using 2; ring)
            norm_num at e; linear_combination e
          · right; right; right
            have e := zmod_eq_add_nat_of_val (z + 1) y0 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
        have hS3_notm1p2 : ¬ (y0 - 1 ∈ S 3 ∧ y0 + 2 ∈ S 3) := by
          intro ⟨hm1, hp2⟩
          have hw := hS3_sub (y0 - 1) hm1 (y0 + 2) hp2
          have h5 : ((y0 + 2) - (y0 - 1) + 2 : ZMod L) = (5 : ZMod L) := by ring
          have h5v : (5 : ZMod L).val = 5 := by simpa using ZMod.val_natCast_of_lt (by omega : 5 < L)
          rw [h5, h5v] at hw; omega
        refine ⟨5, 4, Or.inr rfl, Or.inr rfl, ?_⟩
        by_cases hm1 : y0 - 1 ∈ S 3
        · have hsub : S 5 ∪ S 4 ∪ S 3 ⊆ {y0 - 1, y0, y0 + 1} := by
            intro z hz
            rcases Finset.mem_union.mp hz with h54 | h3
            · rcases Finset.mem_union.mp h54 with h5 | h4
              · have := hS5_sub h5; simp at this; simp [this]
              · have := hS4_eq h4; simp at this ⊢; rcases this with rfl | rfl <;> simp
            · rcases hS3_in z h3 with rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd ⟨hm1, h3⟩ hS3_notm1p2
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
        · have hsub : S 5 ∪ S 4 ∪ S 3 ⊆ {y0, y0 + 1, y0 + 2} := by
            intro z hz
            rcases Finset.mem_union.mp hz with h54 | h3
            · rcases Finset.mem_union.mp h54 with h5 | h4
              · have := hS5_sub h5; simp at this; simp [this]
              · have := hS4_eq h4; simp at this ⊢; rcases this with rfl | rfl <;> simp
            · rcases hS3_in z h3 with rfl | rfl | rfl | rfl
              · exact absurd h3 hm1
              · simp
              · simp
              · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_three
      · -- Case 3b: S 4 = {y0, y0 + 3}! Pick P = {1, 2, 3, 6} -> S 1 ∪ S 2 ∪ S 3 ⊆ {y0+1, y0+2, y0+3}!
        have hy03 : y0 + 3 ∈ S 4 := by
          by_contra h3
          have hsub : S 4 ⊆ {y0} := by
            intro y hy; rcases hS4_diff y hy with rfl | rfl | rfl
            · simp
            · exact absurd hy hy01
            · exact absurd hy h3
          have := Finset.card_le_card hsub; simp at this; omega
        have hy0B : y0 ∈ B := ((hS_mem 4 y0).mp hy0).1
        have hy03B : y0 + 3 ∈ B := ((hS_mem 4 _).mp hy03).1
        have hy04A : y0 + 4 ∈ A := ((hS_mem 4 y0).mp hy0).2
        have hy07A : y0 + 7 ∈ A := by convert ((hS_mem 4 _).mp hy03).2 using 1; norm_num; ring
        have hS2_sub : S 2 ⊆ {y0 + 2, y0 + 3} := by
          intro x hx
          have h1 := hS_win 4 2 (by omega) (by omega) rfl y0 hy0 x hx
          have h2 := hS_win 4 2 (by omega) (by omega) rfl (y0 + 3) hy03 x hx
          simp only [show (2 - 1 : ℕ) = 1 by omega, Nat.cast_one] at h1 h2
          -- h1: (x - y0 + 1).val < 5; h2: (x - y0 - 2).val < 5!
          have hsub : (x - y0 + 1).val = (x - (y0 + 3) + 1).val + 3 ∨
              (x - (y0 + 3) + 1).val + 3 = (x - y0 + 1).val + L := by
            have hadd : ((x - (y0 + 3) + 1) + 3).val = (x - y0 + 1).val := by congr 1; ring
            have h3v : (3 : ZMod L).val = 3 := by simpa using ZMod.val_natCast_of_lt (by omega : 3 < L)
            rw [ZMod.val_add, h3v] at hadd
            by_cases hsm : (x - (y0 + 3) + 1).val + 3 < L
            · left; rw [Nat.mod_eq_of_lt hsm] at hadd; exact hadd.symm
            · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega
          have hv : (x - y0 + 1).val = 3 ∨ (x - y0 + 1).val = 4 := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hv with h3 | h4
          · left
            have e := zmod_eq_add_nat_of_val (x + 1) y0 3 (by omega) (by convert h3 using 2; ring)
            norm_num at e; linear_combination e
          · right
            have e := zmod_eq_add_nat_of_val (x + 1) y0 4 (by omega) (by convert h4 using 2; ring)
            norm_num at e; linear_combination e
        have hy02_S2 : y0 + 2 ∈ S 2 := by
          by_contra h2
          have hsub : S 2 ⊆ {y0 + 3} := by
            intro x hx; have := hS2_sub hx; simp at this ⊢; rcases this with rfl | rfl
            · exact absurd hx h2
            · rfl
          have := Finset.card_le_card hsub; simp at this; omega
        have hy03_S2 : y0 + 3 ∈ S 2 := by
          by_contra h3
          have hsub : S 2 ⊆ {y0 + 2} := by
            intro x hx; have := hS2_sub hx; simp at this ⊢; rcases this with rfl | rfl
            · rfl
            · exact absurd hx h3
          have := Finset.card_le_card hsub; simp at this; omega
        have hy05A : y0 + 5 ∈ A := by convert ((hS_mem 2 _).mp hy03_S2).2 using 1; norm_num; ring
        have hy0_S5 : y0 ∈ S 5 := (hS_mem 5 y0).mpr ⟨hy0B, hy05A⟩
        have hy02_S3 : y0 + 2 ∈ S 3 := (hS_mem 3 _).mpr ⟨((hS_mem 2 _).mp hy02_S2).1, by convert hy05A using 1; norm_num; ring⟩
        refine ⟨1, 2, Or.inl rfl, Or.inl rfl, ?_⟩
        have hsub : S 1 ∪ S 2 ∪ S 3 ⊆ {y0 + 1, y0 + 2, y0 + 3} := by
          intro z hz
          rcases Finset.mem_union.mp hz with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · -- z ∈ S 1: by h15_diff with y0 ∈ S 5, z ∈ {y0+1, y0+2, y0+3}!
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases h15_diff z h1 y0 hy0_S5 with d1 | d2 | d3
              · left; simpa using zmod_eq_add_nat_of_val z y0 1 (by omega) d1
              · right; left; simpa using zmod_eq_add_nat_of_val z y0 2 (by omega) d2
              · right; right; simpa using zmod_eq_add_nat_of_val z y0 3 (by omega) d3
            · have := hS2_sub h2; simp at this ⊢; rcases this with rfl | rfl <;> simp
          · -- z ∈ S 3: by hS3_sub with y0+2 ∈ S 3, (z - y0).val < 5; z=y0 forbidden (y0+3, y0+7 ∈ A), z=y0+4 forbidden (y0, y0+4 ∈ B)!
            have hw := hS3_sub (y0 + 2) hy02_S3 z h3
            have hw' : (z - y0).val < 5 := by convert hw using 2; ring
            have hne0 : (z - y0).val ≠ 0 := fun h0 => by
              have ez : z = y0 := by simpa using zmod_eq_add_nat_of_val z y0 0 (by omega) h0
              exact hno4A (y0 + 3) (by convert ((hS_mem 3 z).mp h3).2 using 1; rw [ez]; norm_num) (by convert hy07A using 1; ring)
            have hne4 : (z - y0).val ≠ 4 := fun h4 => by
              have ez : z = y0 + 4 := by simpa using zmod_eq_add_nat_of_val z y0 4 (by omega) h4
              exact hno4B y0 hy0B (ez ▸ ((hS_mem 3 z).mp h3).1)
            have : (z - y0).val = 1 ∨ (z - y0).val = 2 ∨ (z - y0).val = 3 := by omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases this with d1 | d2 | d3
            · left; simpa using zmod_eq_add_nat_of_val z y0 1 (by omega) d1
            · right; left; simpa using zmod_eq_add_nat_of_val z y0 2 (by omega) d2
            · right; right; simpa using zmod_eq_add_nat_of_val z y0 3 (by omega) d3
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_three

/-- **Theorem P2 (`d >= 2`):** If `u ≠ v` outside `O` (`L >= 13`) share a common neighbor `w`
outside `O` (`u ~ w ~ v`, a `P_2` in `S`) and `G[U]` has no `C_{L-2}`, then
`3 * min(d(u, O), d(v, O)) <= L + 4`. -/
theorem thm_p2_pair_bound_4 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * min A.card B.card ≤ L + 4 := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
  let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
  have hcard_eq : ∀ (z0 : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))).card := by
    intro z0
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
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z1 z2 : ZMod L), (toFin z1 - toFin z2).val = (z1 - z2).val := by
    intro z1 z2
    have h1 : toFin z1 = toFin z2 + ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z1 - toFin z2 = ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (z0 : V), z0 ∈ U → (∀ j, f j ≠ z0) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro z0 hzU hz_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hz_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hno6_dir : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → u0 ≠ w → w ≠ v0 →
      (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) → G.Adj u0 w → G.Adj w v0 →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au := by
    intro u0 v0 hu0 hv0 huv0 hu0w hwv0 hu0o hv0o h1w h2w Au Bv y hy
    have hv_y := (Finset.mem_filter.mp hy).2
    refine ⟨fun h6 => ?_, fun hm6 => ?_⟩
    · have hu_y6 := (Finset.mem_filter.mp h6).2
      have hadd6 : toFin (y + 6) = ⟨((toFin y).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add y 6
      rw [hadd6] at hu_y6
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v0 w u0 hv0 hwU hu0 huv0.symm hwv0.symm hu0w.symm
        hv0o hw_out hu0o h2w.symm h1w.symm (toFin y) 6 (by omega) (by omega) hv_y hu_y6
      rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno hcyc
    · have hu_ym6 := (Finset.mem_filter.mp hm6).2
      have hadd6 : toFin y = ⟨((toFin (y - 6)).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
        have := htoFin_add (y - 6) 6; simp only [Nat.cast_ofNat, sub_add_cancel] at this; exact this
      rw [hadd6] at hv_y
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u0 w v0 hu0 hwU hv0 huv0 hu0w hwv0
        hu0o hw_out hv0o h1w h2w (toFin (y - 6)) 6 (by omega) (by omega) hu_ym6 hv_y
      rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno hcyc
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
  -- Helper combining expansion + intersection bound on any oriented pair (Au, Bv)
  have hfinish : ∀ (Au Bv : Finset (ZMod L)),
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) →
      (∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au) →
      (Au.filter (fun x => x + 3 ∈ Au) = ∅ ∨
        ∃ x0 ∈ Au.filter (fun x => x + 3 ∈ Au),
          ∀ x ∈ Au.filter (fun x => x + 3 ∈ Au), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      2 * Au.card + Bv.card ≤ L + 4 := by
    intro Au Bv h4A h4B h6 hH3 hcr
    obtain ⟨s1, s2, hs1, hs2, hinter⟩ := p2_min_P4_inter_le_3 hL_ge Au Bv h4A h4B h6 hcr
    have hexp := p2_shift_expansion_ge hL_ge Au h4A hH3 s1 s2 hs1 hs2
    let P := Au.image (fun a => a - (s1 : ZMod L)) ∪ Au.image (fun a => a - (s2 : ZMod L)) ∪
             Au.image (fun a => a - 3) ∪ Au.image (fun a => a - 6)
    have hBI_sub : Bv ∩ P ⊆
        Bv.filter (fun y => y + (s1 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + (s2 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + 3 ∈ Au) := by
      intro y hy
      obtain ⟨hyB, hyP⟩ := Finset.mem_inter.mp hy
      rcases Finset.mem_union.mp hyP with h123 | h6m
      · rcases Finset.mem_union.mp h123 with h12 | h3m
        · rcases Finset.mem_union.mp h12 with h1m | h2m
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h1m
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2m
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h3m
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h6m
        exact absurd (by convert ha using 1; linear_combination -hae) (h6 y hyB).1
    have hBI_le : (Bv ∩ P).card ≤ 3 := le_trans (Finset.card_le_card hBI_sub) hinter
    have hu := Finset.card_union_add_card_inter Bv P
    have hleL : (Bv ∪ P).card ≤ L := by have := Finset.card_le_univ (Bv ∪ P); rwa [ZMod.card] at this
    change 2 * Au.card ≤ P.card + 1 at hexp
    omega
  let H3A := Az.filter (fun x => x + 3 ∈ Az)
  let H3B := Bz.filter (fun x => x + 3 ∈ Bz)
  have hmin : min Afin.card Bfin.card ≤ Afin.card ∧ min Afin.card Bfin.card ≤ Bfin.card :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  by_cases hBemp : H3B = ∅
  · have h1 := hfinish Bz Az (hno4 v hvU hv_out) (hno4 u huU hu_out)
      (hno6_dir v u hvU huU huv.symm hwv.symm huw.symm hv_out hu_out hadj_wv.symm hadj_uw.symm)
      (Or.inl hBemp) (hcr_gen v u hvU huU huv.symm hv_out hu_out)
    omega
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hBemp
    have hA_struct : H3A = ∅ ∨
        ∃ x0 ∈ H3A, ∀ x ∈ H3A, x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      by_cases hAemp : H3A = ∅
      · exact Or.inl hAemp
      · right
        let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
        have hT_ne : T.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hAemp).image _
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
        let m0 := T.min' hT_ne
        have hm0_mem : m0 ∈ T := Finset.min'_mem T hT_ne
        obtain ⟨x0, hx0, hx0_eq⟩ := Finset.mem_image.mp hm0_mem
        refine ⟨x0, hx0, ?_⟩
        intro x hx
        have htx : (x - y0 + 2).val ∈ T := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hle : m0 ≤ (x - y0 + 2).val := Finset.min'_le T _ htx
        have hlt5 := hT_sub _ htx
        have hm5 := hT_sub _ hm0_mem
        by_cases heq : (x - y0 + 2).val = m0
        · left
          have : x - y0 + 2 = x0 - y0 + 2 := (ZMod.val_injective L) (heq.trans hx0_eq.symm)
          linear_combination this
        · have hno14 := hT_no_adj m0 hm0_mem _ htx (by omega)
          have hdiff : (x - y0 + 2).val - m0 = 2 ∨ (x - y0 + 2).val - m0 = 3 := by omega
          rcases hdiff with hd2 | hd3
          · right; left
            have : x - y0 + 2 = (x0 - y0 + 2) + 2 := (ZMod.val_injective L) (by
              have hz2 : (2 : ZMod L).val = 2 := by simpa using zmod_val_small (L := L) 2 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 2, hx0_eq, hz2, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
          · right; right
            have : x - y0 + 2 = (x0 - y0 + 2) + 3 := (ZMod.val_injective L) (by
              have hz3 : (3 : ZMod L).val = 3 := by simpa using zmod_val_small (L := L) 3 (by omega)
              rw [ZMod.val_add (x0 - y0 + 2) 3, hx0_eq, hz3, Nat.mod_eq_of_lt (by omega)]; omega)
            linear_combination this
    have h1 := hfinish Az Bz (hno4 u huU hu_out) (hno4 v hvU hv_out)
      (hno6_dir u v huU hvU huv huw hwv hu_out hv_out hadj_uw hadj_wv)
      hA_struct (hcr_gen u v huU hvU huv hu_out hv_out)
    omega

/-- Compact Bellman-Ford potential on 8-bit sliding window `(a0,a1,a2,a3,b0,b1,b2,b3)` for `d >= 4` `P_2`. -/
private def p2d4Phi (s : ℕ) : ℤ :=
  match s with
  | 8 => 1 | 12 => 2 | 17 => 2 | 19 => 2 | 22 => 1 | 35 => 1 | 38 => 3 | 40 => 1
  | 44 => 3 | 49 => 2 | 50 => 1 | 51 => 4 | 52 => 1 | 54 => 4 | 67 => 1 | 68 => 2
  | 70 => 3 | 72 => 2 | 76 => 5 | 97 => 1 | 98 => 3 | 99 => 4 | 100 => 3 | 102 => 6
  | 104 => 3 | 108 => 6 | 128 => 1 | 130 => 1 | 132 => 2 | 134 => 3 | 136 => 4 | 140 => 5
  | 192 => 2 | 194 => 3 | 196 => 5 | 198 => 6 | 200 => 5 | 204 => 8
  | _ => 0

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def p2d4State (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) : ℕ :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 +
  16 * b2n b0 + 32 * b2n b1 + 64 * b2n b2 + 128 * b2n b3

private lemma p2d4_step_check :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 a4 b4 : Bool,
      (!(a0 && a2) && !(a1 && a3) && !(a0 && a3) && !(a2 && a4) && !(a1 && a4) &&
       !(b0 && b2) && !(b1 && b3) && !(b0 && b3) && !(b2 && b4) && !(b1 && b4) &&
       !(a0 && b3) && !(b0 && a3) && !(a1 && b4) && !(a0 && b4) && !(b1 && a4) && !(b0 && a4)) = true →
      3 * ((b2n a4 : ℤ) + (b2n b4 : ℤ)) - 2 ≤
        p2d4Phi (p2d4State a1 a2 a3 a4 b1 b2 b3 b4) - p2d4Phi (p2d4State a0 a1 a2 a3 b0 b1 b2 b3) := by
  decide

/-- **Theorem P2 (`d >= 4`, zero error term!):** If `u ≠ v` outside `O` (`L >= 11` odd) share a common
neighbor `w` outside `O` and `G[U]` has neither `C_{L-2}` nor `C_{L-4}`, then
`3 * (d(u, O) + d(v, O)) <= 2 * L` (hence `3 * min(d(u, O), d(v, O)) <= L`). -/
theorem thm_p2_d4_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 11 ≤ L) (hL_odd : Odd L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno2 : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (hno4c : ¬ (cycleGraph (L - 4) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * (A.card + B.card) ≤ 2 * L := by
  intro Afin Bfin
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  -- Doubling map t ↦ 2 * t on ZMod L is a bijection because L is odd!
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
      (s = 4 ∨ s = 6) → ∀ z : ZMod L, ¬ (G.Adj z0 (f (toFin z)) ∧ G.Adj z0 (f (toFin (z + (s : ZMod L))))) := by
    intro z0 hzU hzo s hs z ⟨h1, h2⟩
    rw [htoFin_add] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hzo (toFin z) s (by omega) (by omega) h1 h2
    rcases hs with rfl | rfl
    · rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno2 hcyc
    · rw [show L - 6 + 2 = L - 4 by omega] at hcyc; exact hno4c hcyc
  have hno_cross : ∀ (s : ℕ), (s = 6 ∨ s = 8) → ∀ z : ZMod L,
      ¬ (G.Adj u (f (toFin z)) ∧ G.Adj v (f (toFin (z + (s : ZMod L))))) ∧
      ¬ (G.Adj v (f (toFin z)) ∧ G.Adj u (f (toFin (z + (s : ZMod L))))) := by
    intro s hs z
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj u w v huU hwU hvU huv huw hwv
        hu_out hw_out hv_out hadj_uw hadj_wv (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4c hcyc
    · rw [htoFin_add] at h2
      have hcyc := p2_detour_cycle (by omega) f hmem hadj v w u hvU hwU huU huv.symm hwv.symm huw.symm
        hv_out hw_out hu_out hadj_wv.symm hadj_uw.symm (toFin z) s (by omega) (by omega) h1 h2
      rcases hs with rfl | rfl
      · rw [show L - 6 + 4 = L - 2 by omega] at hcyc; exact hno2 hcyc
      · rw [show L - 8 + 4 = L - 4 by omega] at hcyc; exact hno4c hcyc
  have hstep : ∀ t : ZMod L,
      3 * ((b2n (aB (t + 4)) : ℤ) + (b2n (bB (t + 4)) : ℤ)) - 2 ≤
        p2d4Phi (p2d4State (aB (t + 1)) (aB (t + 2)) (aB (t + 3)) (aB (t + 4))
                           (bB (t + 1)) (bB (t + 2)) (bB (t + 3)) (bB (t + 4))) -
        p2d4Phi (p2d4State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3))
                           (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3))) := by
    intro t
    apply p2d4_step_check
    have ha_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3) → !(aB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [aB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj u (f (toFin (2 * x))) := by
        by_contra hn; simp [hn] at h
      have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by
        by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl
      · exact hno_self u huU hu_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self u huU hu_out 6 (Or.inr rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hb_step : ∀ (x : ZMod L) (d : ℕ), (d = 2 ∨ d = 3) → !(bB x && bB (x + (d : ZMod L))) = true := by
      intro x d hd
      simp only [bB, Bool.not_eq_true', decide_eq_false_iff_not]
      by_contra h
      have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
      have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
      rcases hd with rfl | rfl
      · exact hno_self v hvU hv_out 4 (Or.inl rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · exact hno_self v hvU hv_out 6 (Or.inr rfl) (2 * x) ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have hab_step : ∀ (x : ZMod L) (d : ℕ), (d = 3 ∨ d = 4) →
        !(aB x && bB (x + (d : ZMod L))) = true ∧ !(bB x && aB (x + (d : ZMod L))) = true := by
      intro x d hd
      constructor
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj u (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj v (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr rfl) (2 * x)).1 ⟨h1, by convert h2 using 3; norm_num; ring⟩
      · simp only [aB, bB, Bool.not_eq_true', decide_eq_false_iff_not]
        by_contra h
        have h1 : G.Adj v (f (toFin (2 * x))) := by by_contra hn; simp [hn] at h
        have h2 : G.Adj u (f (toFin (2 * (x + (d : ZMod L))))) := by by_contra hn; simp [hn] at h
        rcases hd with rfl | rfl
        · exact (hno_cross 6 (Or.inl rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
        · exact (hno_cross 8 (Or.inr rfl) (2 * x)).2 ⟨h1, by convert h2 using 3; norm_num; ring⟩
    have c1 : !(aB t && aB (t + 2)) = true := by simpa using ha_step t 2 (Or.inl rfl)
    have c2 : !(aB (t + 1) && aB (t + 3)) = true := by
      have h := ha_step (t + 1) 2 (Or.inl rfl)
      rwa [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h
    have c3 : !(aB t && aB (t + 3)) = true := by simpa using ha_step t 3 (Or.inr rfl)
    have c4 : !(aB (t + 2) && aB (t + 4)) = true := by
      have h := ha_step (t + 2) 2 (Or.inl rfl)
      rwa [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c5 : !(aB (t + 1) && aB (t + 4)) = true := by
      have h := ha_step (t + 1) 3 (Or.inr rfl)
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c6 : !(bB t && bB (t + 2)) = true := by simpa using hb_step t 2 (Or.inl rfl)
    have c7 : !(bB (t + 1) && bB (t + 3)) = true := by
      have h := hb_step (t + 1) 2 (Or.inl rfl)
      rwa [show t + 1 + ((2 : ℕ) : ZMod L) = t + 3 by push_cast; ring] at h
    have c8 : !(bB t && bB (t + 3)) = true := by simpa using hb_step t 3 (Or.inr rfl)
    have c9 : !(bB (t + 2) && bB (t + 4)) = true := by
      have h := hb_step (t + 2) 2 (Or.inl rfl)
      rwa [show t + 2 + ((2 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c10 : !(bB (t + 1) && bB (t + 4)) = true := by
      have h := hb_step (t + 1) 3 (Or.inr rfl)
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c11 : !(aB t && bB (t + 3)) = true := by simpa using (hab_step t 3 (Or.inl rfl)).1
    have c12 : !(bB t && aB (t + 3)) = true := by simpa using (hab_step t 3 (Or.inl rfl)).2
    have c13 : !(aB (t + 1) && bB (t + 4)) = true := by
      have h := (hab_step (t + 1) 3 (Or.inl rfl)).1
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c14 : !(aB t && bB (t + 4)) = true := by simpa using (hab_step t 4 (Or.inr rfl)).1
    have c15 : !(bB (t + 1) && aB (t + 4)) = true := by
      have h := (hab_step (t + 1) 3 (Or.inl rfl)).2
      rwa [show t + 1 + ((3 : ℕ) : ZMod L) = t + 4 by push_cast; ring] at h
    have c16 : !(bB t && aB (t + 4)) = true := by simpa using (hab_step t 4 (Or.inr rfl)).2
    simp only [Bool.decide_eq_true] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]; rfl
  let Φ : ZMod L → ℤ := fun t =>
    p2d4Phi (p2d4State (aB t) (aB (t + 1)) (aB (t + 2)) (aB (t + 3))
                       (bB t) (bB (t + 1)) (bB (t + 2)) (bB (t + 3)))
  have hsum_le : ∑ t : ZMod L, (3 * ((b2n (aB (t + 4)) : ℤ) + (b2n (bB (t + 4)) : ℤ)) - 2) ≤
      ∑ t : ZMod L, (Φ (t + 1) - Φ t) := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    have h := hstep t
    dsimp only [Φ]
    have e1 : t + 1 + 1 = t + 2 := by ring
    have e2 : t + 1 + 2 = t + 3 := by ring
    have e3 : t + 1 + 3 = t + 4 := by ring
    rw [e1, e2, e3]; exact h
  have htele : ∑ t : ZMod L, (Φ (t + 1) - Φ t) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ t : ZMod L, Φ (t + 1) = ∑ t : ZMod L, Φ t :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  have hsum_card : ∀ (z0 : V), (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 4)))))) : ℤ)) =
      (((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card : ℤ) := by
    intro z0
    have hshift : (∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * (t + 4)))))) : ℤ)) =
        ∑ t : ZMod L, (b2n (decide (G.Adj z0 (f (toFin (2 * t))))) : ℤ) :=
      Fintype.sum_equiv (Equiv.addRight (4 : ZMod L)) _ _ (fun _ => rfl)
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

/-! ### Section 7: Sharp Small-`L` Bounds (`L = 13, 15, 17, 19, 21, 23, 29`) -/

/-- Shared `ZMod L` extraction for a pair of distinct vertices `u ≠ v` outside `O`. -/
private lemma pair_zmod_setup {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_ge : 13 ≤ L)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
    let Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
    let Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
    ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card = Az.card ∧
    ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card = Bz.card ∧
    (∀ x ∈ Az, x + 4 ∉ Az) ∧ (∀ y ∈ Bz, y + 4 ∉ Bz) ∧
    (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bz, y1 + (k1 : ZMod L) ∈ Az → ∀ y2 ∈ Bz, y2 + (k2 : ZMod L) ∈ Az →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) ∧
    (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Az, y1 + (k1 : ZMod L) ∈ Bz → ∀ y2 ∈ Az, y2 + (k2 : ZMod L) ∈ Bz →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) ∧
    (∀ x ∈ Az, x + 3 ∈ Az → ∀ y ∈ Bz, y + 3 ∈ Bz → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3)) := by
  intro toFin Az Bz
  have hcard_eq : ∀ (z0 : V), ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj z0 (f x))).card =
      ((Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))).card := by
    intro z0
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
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
    intro z k; apply Fin.ext; dsimp only [toFin]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have htoFin_sub : ∀ (z1 z2 : ZMod L), (toFin z1 - toFin z2).val = (z1 - z2).val := by
    intro z1 z2
    have h1 : toFin z1 = toFin z2 + ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by
      apply Fin.ext; dsimp only [toFin]; rw [Fin.val_add, ← ZMod.val_add]; congr 1; ring
    have h2 : toFin z1 - toFin z2 = ⟨(z1 - z2).val, ZMod.val_lt _⟩ := by rw [h1]; abel
    rw [h2]
  have hno4 : ∀ (z0 : V), z0 ∈ U → (∀ j, f j ≠ z0) →
      let Wz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj z0 (f (toFin z)))
      ∀ x ∈ Wz, x + 4 ∉ Wz := by
    intro z0 hzU hz_out Wz x hx hx4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx4).2
    have h4 : toFin (x + 4) = ⟨((toFin x).val + 4) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add x 4
    rw [h4] at h2
    have hcyc := single_vertex_detour_cycle (by omega) f hmem hadj z0 hzU hz_out (toFin x) 4 (by omega) (by omega) h1 h2
    rw [show L - 4 + 2 = L - 2 by omega] at hcyc; exact hno hcyc
  have hcr : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ (k1 k2 : ℕ), 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
    intro u0 v0 hu0 hv0 huv0 hu0o hv0o Au Bv k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A ⟨hlo, hhi⟩
    have hv1 := (Finset.mem_filter.mp hy1).2
    have hu1 := (Finset.mem_filter.mp hy1A).2
    have hv2 := (Finset.mem_filter.mp hy2).2
    have hu2 := (Finset.mem_filter.mp hy2A).2
    rw [htoFin_add] at hu1 hu2
    rw [← htoFin_sub] at hlo hhi
    exact hno (crossing_6_cycle (by omega) f hmem hadj u0 v0 hu0 hv0 huv0 hu0o hv0o
      k1 k2 hk1 hk2 hks (toFin y1) (toFin y2) hlo hhi hv1 hu1 hv2 hu2)
  refine ⟨hcard_eq u, hcard_eq v, hno4 u huU hu_out, hno4 v hvU hv_out,
    hcr u v huU hvU huv hu_out hv_out, hcr v u hvU huU huv.symm hv_out hu_out, ?_⟩
  intro x hx hx3 y hy hy3 ⟨hlo, hhi⟩
  have hu1 := (Finset.mem_filter.mp hx).2
  have hu2 := (Finset.mem_filter.mp hx3).2
  have hv1 := (Finset.mem_filter.mp hy).2
  have hv2 := (Finset.mem_filter.mp hy3).2
  have h3a : toFin (x + 3) = toFin x + 3 := by
    have h := htoFin_add x 3
    rw [show ((3 : ℕ) : ZMod L) = 3 by norm_num] at h
    rw [h]; apply Fin.ext; dsimp only [toFin]
    rw [Fin.val_add, show (3 : Fin L).val = 3 from by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 3 < L)]]
  have h3b : toFin (y + 3) = toFin y + 3 := by
    have h := htoFin_add y 3
    rw [show ((3 : ℕ) : ZMod L) = 3 by norm_num] at h
    rw [h]; apply Fin.ext; dsimp only [toFin]
    rw [Fin.val_add, show (3 : Fin L).val = 3 from by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 3 < L)]]
  rw [h3a] at hu2; rw [h3b] at hv2
  rw [← htoFin_sub] at hlo hhi
  exact hno (non_crossing_33_cycle (by omega) f hmem hadj u v huU hvU huv hu_out hv_out
    (toFin x) (toFin y) hlo hhi hu1 hu2 hv1 hv2)

/-- From `non_crossing_33`, if `H3(B)` is nonempty then `H3(A)` has the `{x0, x0+2, x0+3}` structure. -/
private lemma h3_struct_of_nonempty_other {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hnc33 : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (hBne : (B.filter (fun y => y + 3 ∈ B)).Nonempty) :
    A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
  let H3A := A.filter (fun x => x + 3 ∈ A)
  by_cases hAemp : H3A = ∅
  · exact Or.inl hAemp
  · right
    obtain ⟨y0, hy0⟩ := hBne
    have hy0B := (Finset.mem_filter.mp hy0).1
    have hy0_3B := (Finset.mem_filter.mp hy0).2
    have hwin : ∀ x ∈ H3A, (x - y0 + 2).val < 5 := by
      intro x hx
      have hxA := (Finset.mem_filter.mp hx).1
      have hx3A := (Finset.mem_filter.mp hx).2
      have hnc := hnc33 x hxA hx3A y0 hy0B hy0_3B
      have hlt_yx := ZMod.val_lt (y0 - x)
      by_cases h1 : (y0 - x).val < 3
      · have hxy_eq : x - y0 + 2 = ((2 - (y0 - x).val : ℕ) : ZMod L) := by
          have hsub : y0 - x = ((y0 - x).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
          have hadd : ((2 - (y0 - x).val : ℕ) : ZMod L) + ((y0 - x).val : ZMod L) = 2 := by
            rw [← Nat.cast_add, show 2 - (y0 - x).val + (y0 - x).val = 2 by omega]; norm_num
          linear_combination -hsub - hadd
        rw [hxy_eq, ZMod.val_natCast_of_lt (by omega)]; omega
      · have h2 : L - 3 < (y0 - x).val := by omega
        have hxy_eq : x - y0 + 2 = ((L + 2 - (y0 - x).val : ℕ) : ZMod L) := by
          have hsub : y0 - x = ((y0 - x).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
          have hadd : ((L + 2 - (y0 - x).val : ℕ) : ZMod L) + ((y0 - x).val : ZMod L) = 2 := by
            rw [← Nat.cast_add, show L + 2 - (y0 - x).val + (y0 - x).val = L + 2 by omega,
              Nat.cast_add, ZMod.natCast_self, zero_add]; norm_num
          linear_combination -hsub - hadd
        rw [hxy_eq, ZMod.val_natCast_of_lt (by omega)]; omega
    have hAne : H3A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
    let T := H3A.image (fun x : ZMod L => (x - y0 + 2).val)
    have hTne : T.Nonempty := hAne.image _
    obtain ⟨m, hmT, hm_min⟩ := Finset.exists_min_image T id hTne
    obtain ⟨x0, hx0H, hx0_eq⟩ := Finset.mem_image.mp hmT
    refine ⟨x0, hx0H, fun x hx => ?_⟩
    have hmx_le : m ≤ (x - y0 + 2).val := hm_min _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hx_lt5 := hwin x hx
    have hx0_lt5 := hwin x0 hx0H
    have hdiff_eq : x - x0 = (((x - y0 + 2).val - m : ℕ) : ZMod L) := by
      have ha : x - y0 + 2 = ((x - y0 + 2).val : ZMod L) := (ZMod.natCast_zmod_val _).symm
      have hb : x0 - y0 + 2 = (m : ZMod L) := by rw [← hx0_eq]; exact (ZMod.natCast_zmod_val _).symm
      have hc : (((x - y0 + 2).val - m : ℕ) : ZMod L) + (m : ZMod L) = ((x - y0 + 2).val : ZMod L) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hmx_le]
      linear_combination ha - hb - hc
    have hd_lt5 : (x - y0 + 2).val - m < 5 := by omega
    have hx0A := (Finset.mem_filter.mp hx0H).1
    have hx0_3A := (Finset.mem_filter.mp hx0H).2
    have hxA := (Finset.mem_filter.mp hx).1
    have hx3A := (Finset.mem_filter.mp hx).2
    have hcases : (x - y0 + 2).val - m = 0 ∨ (x - y0 + 2).val - m = 1 ∨
        (x - y0 + 2).val - m = 2 ∨ (x - y0 + 2).val - m = 3 ∨ (x - y0 + 2).val - m = 4 := by omega
    rcases hcases with hd | hd | hd | hd | hd
    · left; rw [hd] at hdiff_eq; simp at hdiff_eq; linear_combination hdiff_eq
    · exfalso; rw [hd] at hdiff_eq; simp at hdiff_eq
      have : x + 3 = x0 + 4 := by linear_combination hdiff_eq
      exact hno4A x0 hx0A (this ▸ hx3A)
    · right; left; rw [hd] at hdiff_eq; simp at hdiff_eq; linear_combination hdiff_eq
    · right; right; rw [hd] at hdiff_eq; simp at hdiff_eq; linear_combination hdiff_eq
    · exfalso; rw [hd] at hdiff_eq; simp at hdiff_eq
      have : x = x0 + 4 := by linear_combination hdiff_eq
      exact hno4A x0 hx0A (this ▸ hxA)

/-! #### 7.1 `L = 19`: Sharp C1 Bound (`min <= 7`, and `8 <= max -> min <= 6`) -/

/-- Any `no4` set `A ⊆ ZMod 19` with `H3_struct(A)` has `|A| ≤ 7`. -/
private lemma card_le_7_of_h3_struct_19 (A : Finset (ZMod 19))
    (hno4 : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3) :
    A.card ≤ 7 := by
  let ind (x : ZMod 19) : ℕ := if x ∈ A then 1 else 0
  have hcard_sum : A.card = ∑ x : ZMod 19, ind x := by
    simp [ind, Finset.sum_boole]
  have hpair : ∀ x y : ZMod 19, (x ∈ A → y ∉ A) → ind x + ind y ≤ 1 := by
    intro x y h; dsimp only [ind]; by_cases hx : x ∈ A
    · simp [hx, h hx]
    · simp [hx]; split_ifs <;> omega
  rcases hH3 with hemp | ⟨x0, hx0, hx0_all⟩
  · -- H3(A) = ∅: no3 AND no4! Shift so 0 ∈ A (or A = ∅)
    by_cases hAne : A.Nonempty
    · obtain ⟨a0, ha0⟩ := hAne
      let S := A.image (fun x => x - a0)
      have hScard : S.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
      have h0S : (0 : ZMod 19) ∈ S := Finset.mem_image.mpr ⟨a0, ha0, sub_self a0⟩
      have hS4 : ∀ x ∈ S, x + 4 ∉ S := by
        intro x hx hx4
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx4
        exact hno4 a ha (by convert hb using 1; linear_combination -hbe)
      have hS3 : ∀ x ∈ S, x + 3 ∉ S := by
        intro x hx hx3
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx3
        have hb3 : a + 3 ∈ A := by convert hb using 1; linear_combination -hbe
        have hmem : a ∈ A.filter (fun z => z + 3 ∈ A) := Finset.mem_filter.mpr ⟨ha, hb3⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      -- On ZMod 19, 0 ∈ S forbids {3, 4, 15, 16}; partition remaining 14 elements into pairs + 2-sets!
      let I (x : ZMod 19) : ℕ := if x ∈ S then 1 else 0
      have hp : ∀ x y : ZMod 19, (y = x + 3 ∨ y = x + 4) → I x + I y ≤ 1 := by
        intro x y h; dsimp only [I]; by_cases hx : x ∈ S
        · rcases h with rfl | rfl
          · simp [hx, hS3 x hx]
          · simp [hx, hS4 x hx]
        · simp [hx]; split_ifs <;> omega
      have hn3 : I 3 = 0 := by simp [I, show (3 : ZMod 19) ∉ S from by simpa using hS3 0 h0S]
      have hn4 : I 4 = 0 := by simp [I, show (4 : ZMod 19) ∉ S from by simpa using hS4 0 h0S]
      have hn15 : I 15 = 0 := by
        simp only [I, ite_eq_right_iff, one_ne_zero, imp_false]
        intro h; exact hS4 15 h (by rw [show (15 : ZMod 19) + 4 = 0 by decide]; exact h0S)
      have hn16 : I 16 = 0 := by
        simp only [I, ite_eq_right_iff, one_ne_zero, imp_false]
        intro h; exact hS3 16 h (by rw [show (16 : ZMod 19) + 3 = 0 by decide]; exact h0S)
      have hSsum : S.card = I 0 + I 1 + I 2 + I 3 + I 4 + I 5 + I 6 + I 7 + I 8 + I 9 +
          I 10 + I 11 + I 12 + I 13 + I 14 + I 15 + I 16 + I 17 + I 18 := by
        have h1 : S.card = ∑ x : ZMod 19, I x := by simp [I, Finset.sum_boole]
        have h2 : ∑ x : ZMod 19, I x = ∑ i ∈ Finset.range 19, I (i : ZMod 19) := by
          symm; refine Finset.sum_bij (fun i _ => (i : ZMod 19)) (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => by
              have := congrArg ZMod.val h
              rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
                   ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at this)
            (fun z _ => ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩)
            (fun _ _ => rfl)
        rw [h1, h2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat]
      -- Wait: simplify sum directly via Finset.sum_bij over Fin 19!
      -- Even simpler: partition {1,2,5,6,7,8,9,10,11,12,13,14,17,18} into 7 pairs of dist 3 or 4, wait:
      -- {1,5}, {2,6}, {7,10}, {8,11}, {9,12}, {13,17}, {14,18} = 7 pairs (total <= 1 + 7 = 8)!
      -- To get <= 7: check I 14 + I 17 + I 18? Wait: 14+3=17, 14+4=18, 17+3=1, 18+3=2!
      -- If I 1 = 0: {2,6}, {5,9}, {7,10}, {8,12}, {11,14}, {13,17}, {18} -> still 7!
      -- Look at 14 elements: {1,2, 5,6,7,8,9,10,11,12,13,14, 17,18}:
      -- Split on I 10:
      --   If I 10 = 1: then I 6 = I 7 = I 13 = I 14 = 0! Remaining {1,2, 5,8,9,11,12, 17,18}:
      --     {1,5}, {2,18}, {8,11}, {9,12}, {17} -> 5 + 1(at 0) + 1(at 10) = 7!!
      --   If I 10 = 0: remaining 13 elements {1,2, 5,6,7,8,9, 11,12,13,14, 17,18}:
      --     Wait: {1,5}, {2,6}, {7,11}, {8,12}, {9,13}, {14,17}, {18} -> 7 + 1(at 0) = 8!
      --     Split on I 18:
      --       If I 18 = 1: then I 2 = I 14 = 0! Remaining {1,5}, {6,9}, {7,11}, {8,12}, {13,17} -> 5 + 1(0) + 1(18) = 7!!
      --       If I 18 = 0: remaining 12 elements {1,5}, {2,6}, {7,11}, {8,12}, {9,13}, {14,17} -> 6 + 1(0) = 7!!
      have h0le : I 0 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
      have h10le : I 10 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
      have h17le : I 17 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
      have h18le : I 18 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
      have p1_5 := hp 1 5 (Or.inr (by decide))
      have p2_6 := hp 2 6 (Or.inr (by decide))
      have p6_9 := hp 6 9 (Or.inl (by decide))
      have p7_11 := hp 7 11 (Or.inr (by decide))
      have p8_11 := hp 8 11 (Or.inl (by decide))
      have p8_12 := hp 8 12 (Or.inr (by decide))
      have p9_12 := hp 9 12 (Or.inl (by decide))
      have p9_13 := hp 9 13 (Or.inr (by decide))
      have p13_17 := hp 13 17 (Or.inr (by decide))
      have p14_17 := hp 14 17 (Or.inl (by decide))
      have p18_2 := hp 18 2 (Or.inl (by decide))
      have p14_18 := hp 14 18 (Or.inr (by decide))
      have p6_10 := hp 6 10 (Or.inr (by decide))
      have p7_10 := hp 7 10 (Or.inl (by decide))
      have p10_13 := hp 10 13 (Or.inl (by decide))
      have p10_14 := hp 10 14 (Or.inr (by decide))
      by_cases h10 : I 10 = 1
      · omega
      · by_cases h18 : I 18 = 1
        · omega
        · omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.card_empty]; omega
  · -- H3(A) ≠ ∅: shift x0 to 0 so 0, 3 ∈ S and H3(S) ⊆ {0, 2, 3}!
    let S := A.image (fun x => x - x0)
    have hScard : S.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have h0S : (0 : ZMod 19) ∈ S := Finset.mem_image.mpr ⟨x0, (Finset.mem_filter.mp hx0).1, sub_self x0⟩
    have h3S : (3 : ZMod 19) ∈ S := Finset.mem_image.mpr ⟨x0 + 3, (Finset.mem_filter.mp hx0).2, by ring⟩
    have hS4 : ∀ x ∈ S, x + 4 ∉ S := by
      intro x hx hx4
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx4
      exact hno4 a ha (by convert hb using 1; linear_combination -hbe)
    have hS3 : ∀ x ∈ S, x ≠ 0 → x ≠ 2 → x ≠ 3 → x + 3 ∉ S := by
      intro x hx hne0 hne2 hne3 hx3
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx3
      have hb3 : a + 3 ∈ A := by convert hb using 1; linear_combination -hbe
      rcases hx0_all a (Finset.mem_filter.mpr ⟨ha, hb3⟩) with rfl | rfl | rfl
      · exact hne0 (by ring)
      · exact hne2 (by ring)
      · exact hne3 (by ring)
    let I (x : ZMod 19) : ℕ := if x ∈ S then 1 else 0
    have hp4 : ∀ x y : ZMod 19, y = x + 4 → I x + I y ≤ 1 := by
      intro x y h; dsimp only [I]; by_cases hx : x ∈ S
      · rw [h]; simp [hx, hS4 x hx]
      · simp [hx]; split_ifs <;> omega
    have hp3 : ∀ x y : ZMod 19, x ≠ 0 → x ≠ 2 → x ≠ 3 → y = x + 3 → I x + I y ≤ 1 := by
      intro x y h0 h2 h3 h; dsimp only [I]; by_cases hx : x ∈ S
      · rw [h]; simp [hx, hS3 x hx h0 h2 h3]
      · simp [hx]; split_ifs <;> omega
    have hn4 : I 4 = 0 := by simp [I, show (4 : ZMod 19) ∉ S from by simpa using hS4 0 h0S]
    have hn7 : I 7 = 0 := by simp [I, show (7 : ZMod 19) ∉ S from by
      have := hS4 3 h3S; rwa [show (3 : ZMod 19) + 4 = 7 by decide] at this]
    have hn15 : I 15 = 0 := by
      simp only [I, ite_eq_right_iff, one_ne_zero, imp_false]
      intro h; exact hS4 15 h (by rw [show (15 : ZMod 19) + 4 = 0 by decide]; exact h0S)
    have hn16 : I 16 = 0 := by
      simp only [I, ite_eq_right_iff, one_ne_zero, imp_false]
      intro h; exact hS3 16 h (by decide) (by decide) (by decide) (by rw [show (16 : ZMod 19) + 3 = 0 by decide]; exact h0S)
    have hn18 : I 18 = 0 := by
      simp only [I, ite_eq_right_iff, one_ne_zero, imp_false]
      intro h; exact hS4 18 h (by rw [show (18 : ZMod 19) + 4 = 3 by decide]; exact h3S)
    have hSsum : S.card = I 0 + I 1 + I 2 + I 3 + I 4 + I 5 + I 6 + I 7 + I 8 + I 9 +
        I 10 + I 11 + I 12 + I 13 + I 14 + I 15 + I 16 + I 17 + I 18 := by
      have h1 : S.card = ∑ x : ZMod 19, I x := by simp [I, Finset.sum_boole]
      have h2 : ∑ x : ZMod 19, I x = ∑ i ∈ Finset.range 19, I (i : ZMod 19) := by
        symm; refine Finset.sum_bij (fun i _ => (i : ZMod 19)) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
                 ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at this)
          (fun z _ => ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩)
          (fun _ _ => rfl)
      rw [h1, h2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat]
    have h0le : I 0 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
    have h3le : I 3 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
    have h11le : I 11 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
    have h12le : I 12 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
    have h17le : I 17 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
    have p1_5 := hp4 1 5 (by decide)
    have p2_6 := hp4 2 6 (by decide)
    have p5_9 := hp4 5 9 (by decide)
    have p6_10 := hp4 6 10 (by decide)
    have p8_11 := hp3 8 11 (by decide) (by decide) (by decide) (by decide)
    have p8_12 := hp4 8 12 (by decide)
    have p9_12 := hp3 9 12 (by decide) (by decide) (by decide) (by decide)
    have p9_13 := hp4 9 13 (by decide)
    have p10_13 := hp3 10 13 (by decide) (by decide) (by decide) (by decide)
    have p10_14 := hp4 10 14 (by decide)
    have p11_14 := hp3 11 14 (by decide) (by decide) (by decide) (by decide)
    have p13_17 := hp4 13 17 (by decide)
    have p14_17 := hp3 14 17 (by decide) (by decide) (by decide) (by decide)
    have p17_1 := hp3 17 1 (by decide) (by decide) (by decide) (by decide)
    have p17_2 := hp4 17 2 (by decide)
    by_cases h17 : I 17 = 1
    · omega
    · by_cases h11 : I 11 = 1
      · omega
      · omega

private def cr6OkList (L : Nat) (Au Bv : List Nat) : Bool :=
  ([1, 2, 3, 4, 5] : List Nat).all fun k1 =>
    let k2 := 6 - k1
    Bv.all fun y1 =>
      if !Au.contains ((y1 + k1) % L) then true
      else Bv.all fun y2 =>
        if !Au.contains ((y2 + k2) % L) then true
        else
          let d := (y2 + L - y1) % L
          !(k1 <= d && d <= L - k2)

private def nc33OkList (L : Nat) (A B : List Nat) : Bool :=
  A.all fun x =>
    if !A.contains ((x + 3) % L) then true
    else B.all fun y =>
      if !B.contains ((y + 3) % L) then true
      else
        let d := (y + L - x) % L
        !(3 <= d && d <= L - 3)

private def isShiftOf19 (B base : List Nat) : Bool :=
  (List.range 19).any fun c =>
    B.length == base.length && base.all (fun x => B.contains ((x + c) % 19))

private def bt19B : Nat → List Nat → Bool
  | 0, B =>
    if B.length < 7 then true
    else if B.any (fun x => B.contains ((x + 3) % 19) || B.contains ((x + 4) % 19)) then true
    else isShiftOf19 B [0, 1, 2, 7, 8, 9, 14] || isShiftOf19 B [0, 1, 2, 7, 8, 13, 14]
  | rem + 1, B =>
    let pos := 19 - (rem + 1)
    if B.length + ((rem + 7) / 7) * 3 < 7 then true
    else
      let okSkip := bt19B rem B
      let okTake :=
        if (pos >= 3 && B.contains (pos - 3)) || (pos >= 4 && B.contains (pos - 4)) then true
        else bt19B rem (pos :: B)
      okSkip && okTake

private lemma bt19B_check : bt19B 18 [0] = true := by decide

private def bt19A (B : List Nat) : Nat → Bool → List Nat → Bool
  | 0, _, A =>
    if A.length < 8 then true
    else !(cr6OkList 19 A B)
  | rem + 1, last, A =>
    let idx := 19 - (rem + 1)
    let remSlots := rem + 1
    let maxMore := (remSlots + (if last then 0 else 1)) / 2
    if A.length + maxMore < 8 then true
    else
      let okSkip := bt19A B rem false A
      let v := (4 * idx) % 19
      let okTake :=
        if last || (idx == 18 && A.contains 0) then true
        else bt19A B rem true (v :: A)
      okSkip && okTake

private lemma bt19A_check1 : bt19A [0, 1, 2, 7, 8, 9, 14] 19 false [] = true := by decide
private lemma bt19A_check2 : bt19A [0, 1, 2, 7, 8, 13, 14] 19 false [] = true := by decide

private lemma card_no34_interval_le (B : Finset ℕ) (a len : ℕ)
    (hsub : ∀ x ∈ B, a ≤ x ∧ x < a + len)
    (hno3 : ∀ x ∈ B, x + 3 ∉ B) (hno4 : ∀ x ∈ B, x + 4 ∉ B) :
    B.card ≤ ((len + 6) / 7) * 3 := by
  induction len using Nat.strong_induction_on generalizing a B with
  | h len ih =>
    by_cases h0 : len = 0
    · have : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by have := hsub x hx; omega)
      rw [this, Finset.card_empty]; omega
    · by_cases h7 : len ≤ 7
      · -- At most 3 elements in [a, a + 7) avoiding diff 3 and 4:
        -- Partition [a..a+6] into {a, a+3}, {a+1, a+4}, {a+2, a+5}, {a+6}, wait:
        -- {a, a+3, a+6} has a+3 conflicting with both a and a+6, wait a and a+6 can both be in B!
        -- Actually check {a, a+4}, {a+1, a+5}, {a+2, a+6}, {a+3}: if a+3 in B then a, a+6 not in B => {a+4}, {a+1,a+5}, {a+2}, {a+3} -> wait a+2+3=a+5!
        let I (t : ℕ) : ℕ := if a + t ∈ B then 1 else 0
        have hp : ∀ i j : ℕ, (j = i + 3 ∨ j = i + 4) → I i + I j ≤ 1 := by
          intro i j h; dsimp only [I]
          by_cases hi : a + i ∈ B
          · rcases h with rfl | rfl
            · have : a + (i + 3) ∉ B := by rw [← add_assoc]; exact hno3 _ hi
              simp [hi, this]
            · have : a + (i + 4) ∉ B := by rw [← add_assoc]; exact hno4 _ hi
              simp [hi, this]
          · simp [hi]; split_ifs <;> omega
        have hsub7 : B ⊆ (Finset.range 7).image (fun t => a + t) := by
          intro x hx; have hx' := hsub x hx
          exact Finset.mem_image.mpr ⟨x - a, Finset.mem_range.mpr (by omega), by omega⟩
        have hBcard : B.card ≤ I 0 + I 1 + I 2 + I 3 + I 4 + I 5 + I 6 := by
          have hle := Finset.card_le_card (Finset.subset_inter (Finset.Subset.refl B) hsub7)
          rw [Finset.inter_eq_left.mpr hsub7] at hle
          have hsum : ∑ t ∈ Finset.range 7, I t = I 0 + I 1 + I 2 + I 3 + I 4 + I 5 + I 6 := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          rw [← hsum]
          calc B.card = ((Finset.range 7).image (fun t => a + t) |>.filter (fun x => x ∈ B)).card := by
                congr 1; ext x; simp only [Finset.mem_filter]; exact ⟨fun hx => ⟨hsub7 hx, hx⟩, fun hx => hx.2⟩
            _ ≤ ((Finset.range 7).filter (fun t => a + t ∈ B)).card := by
                refine Finset.card_le_card_of_injOn (fun x => x - a) ?_ ?_
                · intro x hx
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx ⊢
                  obtain ⟨⟨t, ht, rfl⟩, hxB⟩ := hx
                  exact ⟨by omega, by rwa [show a + t - a = t by omega]⟩
                · intro x hx y hy hxy
                  simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
                  dsimp only at hxy
                  have hx' := hsub x hx.2; have hy' := hsub y hy.2; omega
            _ = ∑ t ∈ Finset.range 7, I t := by simp [I, Finset.sum_boole]
        have h03 := hp 0 3 (Or.inl rfl); have h04 := hp 0 4 (Or.inr rfl)
        have h14 := hp 1 4 (Or.inl rfl); have h15 := hp 1 5 (Or.inr rfl)
        have h25 := hp 2 5 (Or.inl rfl); have h26 := hp 2 6 (Or.inr rfl)
        have h36 := hp 3 6 (Or.inl rfl)
        have h0le : I 0 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
        have h1le : I 1 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
        have h2le : I 2 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
        have h3le : I 3 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
        have h4le : I 4 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
        have h5le : I 5 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
        have h6le : I 6 ≤ 1 := by dsimp only [I]; split_ifs <;> omega
        have h3 : I 0 + I 1 + I 2 + I 3 + I 4 + I 5 + I 6 ≤ 3 := by omega
        have hq : 1 ≤ (len + 6) / 7 := by omega
        omega
      · let B1 := B.filter (fun x => x < a + 7)
        let B2 := B.filter (fun x => ¬ x < a + 7)
        have hsp : B.card = B1.card + B2.card := (Finset.card_filter_add_card_filter_not _).symm
        have h1 := ih 7 (by omega) B1 a (fun x hx => by
          have := hsub x (Finset.mem_filter.mp hx).1; have := (Finset.mem_filter.mp hx).2; omega)
          (fun x hx h3 => hno3 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h3).1)
          (fun x hx h4 => hno4 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h4).1)
        have h2 := ih (len - 7) (by omega) B2 (a + 7) (fun x hx => by
          have := hsub x (Finset.mem_filter.mp hx).1; have := (Finset.mem_filter.mp hx).2; omega)
          (fun x hx h3 => hno3 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h3).1)
          (fun x hx h4 => hno4 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h4).1)
        have hdiv : ((len - 7) + 6) / 7 + 1 = (len + 6) / 7 := by omega
        omega

private lemma card_no_consec_le (S : Finset ℕ) (a len : ℕ) (last : Bool)
    (hsub : ∀ x ∈ S, a ≤ x ∧ x < a + len)
    (hlast : last = true → a ∉ S)
    (hnc : ∀ x ∈ S, x + 1 ∉ S) :
    S.card ≤ (len + (if last then 0 else 1)) / 2 := by
  induction len using Nat.strong_induction_on generalizing a S last with
  | h len ih =>
    by_cases h0 : len = 0
    · have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by have := hsub x hx; omega)
      rw [this, Finset.card_empty]; omega
    · by_cases ha : a ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd ha (hlast rfl)
        let S' := S.erase a
        have h1 := ih (len - 1) (by omega) S' (a + 1) true
          (fun x hx => by
            have hx' := hsub x (Finset.mem_erase.mp hx).2
            have hne := (Finset.mem_erase.mp hx).1; omega)
          (fun _ hmem => hnc a ha (Finset.mem_erase.mp hmem).2)
          (fun x hx h1 => hnc x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp h1).2)
        have hce : S.card = S'.card + 1 := (Finset.card_erase_add_one ha).symm
        simp only [hlastf, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega
      · have h1 := ih (len - 1) (by omega) S (a + 1) false
          (fun x hx => by
            have hx' := hsub x hx
            have hne : x ≠ a := fun h => ha (h ▸ hx); omega)
          (fun h => Bool.noConfusion h) hnc
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma bt19B_sound (B : Finset (ZMod 19)) (h0B : (0 : ZMod 19) ∈ B)
    (hno3 : ∀ x ∈ B, x + 3 ∉ B) (hno4 : ∀ x ∈ B, x + 4 ∉ B) (hcard : 7 ≤ B.card) :
    ∃ c : ZMod 19,
      (∀ x ∈ ([0, 1, 2, 7, 8, 9, 14] : List ℕ), (x : ZMod 19) + c ∈ B) ∨
      (∀ x ∈ ([0, 1, 2, 7, 8, 13, 14] : List ℕ), (x : ZMod 19) + c ∈ B) := by
  let S : Finset ℕ := (Finset.range 19).filter (fun i => (i : ZMod 19) ∈ B)
  have hScard : S.card = B.card := by
    refine Finset.card_bij (fun i _ => (i : ZMod 19)) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a ha b hb h
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
    · intro z hz
      exact ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), by simpa using hz⟩,
        ZMod.natCast_zmod_val z⟩
  have hS3 : ∀ x ∈ S, x + 3 ∉ S := by
    intro x hx h3
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp h3).2
    exact hno3 (x : ZMod 19) h1 (by simpa [Nat.cast_add] using h2)
  have hS4 : ∀ x ∈ S, x + 4 ∉ S := by
    intro x hx h4
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp h4).2
    exact hno4 (x : ZMod 19) h1 (by simpa [Nat.cast_add] using h2)
  have hmain : ∀ (rem : ℕ) (L : List ℕ), rem ≤ 18 →
      L.Nodup →
      (∀ x, x ∈ L ↔ x ∈ S ∧ x < 19 - rem) →
      bt19B rem L = true →
      ∃ c : ZMod 19,
        (∀ x ∈ ([0, 1, 2, 7, 8, 9, 14] : List ℕ), (x : ZMod 19) + c ∈ B) ∨
        (∀ x ∈ ([0, 1, 2, 7, 8, 13, 14] : List ℕ), (x : ZMod 19) + c ∈ B) := by
    intro rem; induction rem with
    | zero =>
      intro L _ hnd hmem hbt
      have hlen : L.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext x; rw [List.mem_toFinset, hmem]
        exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩⟩
      simp only [bt19B, show ¬ (L.length < 7) by omega, ↓reduceIte] at hbt
      have hno_any : L.any (fun x => L.contains ((x + 3) % 19) || L.contains ((x + 4) % 19)) = false := by
        rw [List.any_eq_false]
        intro x hx
        simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, not_or]
        have hxS := ((hmem x).mp hx).1
        have hxB := (Finset.mem_filter.mp hxS).2
        constructor
        · intro h3
          have h3B := (Finset.mem_filter.mp ((hmem _).mp h3).1).2
          rw [ZMod.natCast_mod, Nat.cast_add] at h3B
          exact hno3 _ hxB h3B
        · intro h4
          have h4B := (Finset.mem_filter.mp ((hmem _).mp h4).1).2
          rw [ZMod.natCast_mod, Nat.cast_add] at h4B
          exact hno4 _ hxB h4B
      simp only [hno_any, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hbt
      have hex : ∀ base : List ℕ, isShiftOf19 L base = true →
          ∃ c : ZMod 19, ∀ x ∈ base, (x : ZMod 19) + c ∈ B := by
        intro base hsh
        simp only [isShiftOf19, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
          List.contains_iff_mem, decide_eq_true_eq] at hsh
        obtain ⟨c, _, _, hall⟩ := hsh
        refine ⟨(c : ZMod 19), fun x hx => ?_⟩
        have hmx := hall x hx
        have hB := (Finset.mem_filter.mp ((hmem _).mp hmx).1).2
        rwa [ZMod.natCast_mod, Nat.cast_add] at hB
      rcases hbt with h1 | h2
      · obtain ⟨c, hc⟩ := hex _ h1; exact ⟨c, Or.inl hc⟩
      · obtain ⟨c, hc⟩ := hex _ h2; exact ⟨c, Or.inr hc⟩
    | succ rem ih =>
      intro L hrem hnd hmem hbt
      let pos := 19 - (rem + 1)
      have hlen_lt : L.length = (S.filter (fun x => x < pos)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext x; rw [List.mem_toFinset, Finset.mem_filter, hmem]
      have hrem_card : (S.filter (fun x => ¬ x < pos)).card ≤ ((rem + 7) / 7) * 3 := by
        have h1 := card_no34_interval_le (S.filter (fun x => ¬ x < pos)) pos (rem + 1)
          (fun x hx => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have := (Finset.mem_filter.mp hx).2; omega)
          (fun x hx h3 => hS3 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h3).1)
          (fun x hx h4 => hS4 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h4).1)
        simpa only [show rem + 1 + 6 = rem + 7 by omega] using h1
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x < pos)
      have hnot_prune : ¬ (L.length + ((rem + 7) / 7) * 3 < 7) := by omega
      simp only [bt19B, hnot_prune, ↓reduceIte, Bool.and_eq_true] at hbt
      by_cases hpos : pos ∈ S
      · have hnot34 : ((pos >= 3 && L.contains (pos - 3)) || (pos >= 4 && L.contains (pos - 4))) = false := by
          rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
          simp only [Bool.eq_false_iff, ne_eq, decide_eq_true_eq, List.contains_iff_mem]
          constructor
          · by_cases h3 : pos ≥ 3
            · right; intro hm
              have hS' := ((hmem _).mp hm).1
              exact hS3 (pos - 3) hS' (by rwa [show pos - 3 + 3 = pos by omega])
            · exact Or.inl h3
          · by_cases h4 : pos ≥ 4
            · right; intro hm
              have hS' := ((hmem _).mp hm).1
              exact hS4 (pos - 4) hS' (by rwa [show pos - 4 + 4 = pos by omega])
            · exact Or.inl h4
        have hbt2 := hbt.2
        change (if (pos >= 3 && L.contains (pos - 3)) || (pos >= 4 && L.contains (pos - 4)) then true
          else bt19B rem (pos :: L)) = true at hbt2
        simp only [hnot34, Bool.false_eq_true, ↓reduceIte] at hbt2
        have hnot_in : pos ∉ L := fun hm => by have := ((hmem pos).mp hm).2; omega
        exact ih (pos :: L) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun x => by
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | ⟨hxS, hxl⟩); exact ⟨hpos, by omega⟩; exact ⟨hxS, by omega⟩
            · rintro ⟨hxS, hxl⟩
              by_cases hxp : x = pos
              · exact Or.inl hxp
              · exact Or.inr ⟨hxS, by omega⟩) hbt2
      · exact ih L (by omega) hnd
          (fun x => by
            rw [hmem]; constructor
            · rintro ⟨hxS, hxl⟩; exact ⟨hxS, by omega⟩
            · rintro ⟨hxS, hxl⟩
              exact ⟨hxS, by
                by_contra hge
                have hpe : pos = x := by omega
                exact hpos (hpe ▸ hxS)⟩)
          hbt.1
  exact hmain 18 [0] (le_refl 18) (by simp)
    (fun x => by
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0B⟩, by omega⟩
      · rintro ⟨hxS, hxl⟩; omega) bt19B_check

private lemma cr6OkList_of_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hcr : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (LA LB : List ℕ)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A)
    (hLB : ∀ y ∈ LB, y < L ∧ (y : ZMod L) ∈ B)
    (hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA) :
    cr6OkList L LA LB = true := by
  unfold cr6OkList
  rw [List.all_eq_true]; intro k1 hk1
  have hk1_r : 1 ≤ k1 ∧ k1 ≤ 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1; omega
  rw [List.all_eq_true]; intro y1 hy1
  by_cases h1 : LA.contains ((y1 + k1) % L)
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.all_eq_true]; intro y2 hy2
    by_cases h2 : LA.contains ((y2 + (6 - k1)) % L)
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      have hy1B := (hLB y1 hy1).2; have hy1lt := (hLB y1 hy1).1
      have hy2B := (hLB y2 hy2).2; have hy2lt := (hLB y2 hy2).1
      have ha1 := (hLA _ (List.contains_iff_mem.mp h1)).2
      have ha2 := (hLA _ (List.contains_iff_mem.mp h2)).2
      rw [ZMod.natCast_mod, Nat.cast_add] at ha1 ha2
      have hbad := hcr k1 (6 - k1) (by omega) (by omega) (by omega) _ hy1B ha1 _ hy2B ha2
      have hdeq : ((y2 : ZMod L) - (y1 : ZMod L)).val = (y2 + L - y1) % L := by
        have hz : ((y2 : ZMod L) - (y1 : ZMod L)) = (((y2 + L - y1) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
          have h1' : (((y2 + L - y1 : ℕ) : ZMod L)) + (y1 : ZMod L) = (y2 : ZMod L) := by
            rw [← Nat.cast_add, show y2 + L - y1 + y1 = y2 + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination -h1'
        rw [hz, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
      rw [hdeq] at hbad
      by_cases hlo : k1 ≤ (y2 + L - y1) % L
      · exact Or.inr (fun hhi => hbad ⟨hlo, hhi⟩)
      · exact Or.inl hlo
    · have h2f : LA.contains ((y2 + (6 - k1)) % L) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.not_false, ↓reduceIte]
  · have h1f : LA.contains ((y1 + k1) % L) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.not_false, ↓reduceIte]

private lemma bt19A_sound (Bbase : List ℕ) (hBchk : bt19A Bbase 19 false [] = true)
    (A B : Finset (ZMod 19))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hAcard : 8 ≤ A.card)
    (hBsub : ∀ y ∈ Bbase, y < 19 ∧ (y : ZMod 19) ∈ B)
    (hcr : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod 19) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod 19) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 19 - k2)) :
    False := by
  let S : Finset ℕ := (Finset.range 19).filter (fun i => ((4 * i : ℕ) : ZMod 19) ∈ A)
  have hScard : S.card = A.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod 19)) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a ha b hb h
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have h4inv : (5 : ZMod 19) * 4 = 1 := by decide
      have hz : (a : ZMod 19) = (b : ZMod 19) := by
        have h' : (4 : ZMod 19) * (a : ZMod 19) = (4 : ZMod 19) * (b : ZMod 19) := by simpa [Nat.cast_mul] using h
        calc (a : ZMod 19) = (5 * 4) * (a : ZMod 19) := by rw [h4inv, one_mul]
          _ = 5 * (4 * (a : ZMod 19)) := by ring
          _ = 5 * (4 * (b : ZMod 19)) := by rw [h']
          _ = (5 * 4) * (b : ZMod 19) := by ring
          _ = (b : ZMod 19) := by rw [h4inv, one_mul]
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
    · intro z hz
      have h4inv : (4 : ZMod 19) * 5 = 1 := by decide
      let i := (5 * z).val
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ?_⟩
      · have hzi : ((4 * i : ℕ) : ZMod 19) = z := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          calc (4 : ZMod 19) * (5 * z) = (4 * 5) * z := by ring
            _ = z := by rw [h4inv, one_mul]
        rwa [hzi]
      · rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        calc (4 : ZMod 19) * (5 * z) = (4 * 5) * z := by ring
          _ = z := by rw [h4inv, one_mul]
  have hSnc : ∀ i ∈ S, i + 1 ∉ S := by
    intro i hi h1
    have ha1 := (Finset.mem_filter.mp hi).2
    have ha2 := (Finset.mem_filter.mp h1).2
    have heq : ((4 * (i + 1) : ℕ) : ZMod 19) = ((4 * i : ℕ) : ZMod 19) + 4 := by push_cast; ring
    rw [heq] at ha2; exact hno4A _ ha1 ha2
  have h0_18 : ¬ (0 ∈ S ∧ 18 ∈ S) := by
    intro ⟨h0, h18⟩
    have ha0 := (Finset.mem_filter.mp h0).2
    have ha18 := (Finset.mem_filter.mp h18).2
    have heq : ((4 * 18 : ℕ) : ZMod 19) + 4 = ((4 * 0 : ℕ) : ZMod 19) := by decide
    exact hno4A _ ha18 (heq.symm ▸ ha0)
  have hmain : ∀ (rem : ℕ) (last : Bool) (L : List ℕ), rem ≤ 19 →
      L.Nodup →
      (last = true → 19 - rem ∉ S) →
      (∀ v, v ∈ L ↔ ∃ i ∈ S, i < 19 - rem ∧ v = (4 * i) % 19) →
      bt19A Bbase rem last L = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last L _ hnd _ hmem hbt
      have hlen : L.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((5 * (v : ZMod 19)).val)) ?_ ?_ ?_
        · intro v hv
          obtain ⟨i, hiS, hi19, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv)
          have h45 : (5 : ZMod 19) * 4 = 1 := by decide
          have heq : ((5 * (((4 * i) % 19 : ℕ) : ZMod 19)).val) = i := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, show (5 : ZMod 19) * (4 * (i : ZMod 19)) = (5 * 4) * (i : ZMod 19) by ring,
                h45, one_mul, ZMod.val_natCast_of_lt hi19]
          rwa [heq]
        · intro a ha b hb heq
          obtain ⟨ia, hiaS, hia19, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, hibS, hib19, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          have h45 : (5 : ZMod 19) * 4 = 1 := by decide
          have hea : ((5 * (((4 * ia) % 19 : ℕ) : ZMod 19)).val) = ia := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, show (5 : ZMod 19) * (4 * (ia : ZMod 19)) = (5 * 4) * (ia : ZMod 19) by ring,
                h45, one_mul, ZMod.val_natCast_of_lt hia19]
          have heb : ((5 * (((4 * ib) % 19 : ℕ) : ZMod 19)).val) = ib := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, show (5 : ZMod 19) * (4 * (ib : ZMod 19)) = (5 * 4) * (ib : ZMod 19) by ring,
                h45, one_mul, ZMod.val_natCast_of_lt hib19]
          rw [hea, heb] at heq; rw [heq]
        · intro i hiS
          have hi19 := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
          refine ⟨(4 * i) % 19, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hi19, rfl⟩), ?_⟩
          have h45 : (5 : ZMod 19) * 4 = 1 := by decide
          rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, show (5 : ZMod 19) * (4 * (i : ZMod 19)) = (5 * 4) * (i : ZMod 19) by ring,
              h45, one_mul, ZMod.val_natCast_of_lt hi19]
      simp only [bt19A, show ¬ (L.length < 8) by omega, ↓reduceIte, Bool.not_eq_true'] at hbt
      have hcr_ok : cr6OkList 19 L Bbase = true := by
        apply cr6OkList_of_zmod (by omega) A B hcr L Bbase
        · intro x hx
          obtain ⟨i, hiS, _, rfl⟩ := (hmem x).mp hx
          exact ⟨Nat.mod_lt _ (by omega), by rw [ZMod.natCast_mod]; exact (Finset.mem_filter.mp hiS).2⟩
        · exact hBsub
        · intro x hx hxA
          have h45 : (4 : ZMod 19) * 5 = 1 := by decide
          let i := (5 * (x : ZMod 19)).val
          refine (hmem x).mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ZMod.val_lt _, ?_⟩
          · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod 19) * (5 * (x : ZMod 19)) = (4 * 5) * (x : ZMod 19) by ring, h45, one_mul]
            exact hxA
          · have hz : (((4 * i) % 19 : ℕ) : ZMod 19) = (x : ZMod 19) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                  show (4 : ZMod 19) * (5 * (x : ZMod 19)) = (4 * 5) * (x : ZMod 19) by ring, h45, one_mul]
            have hv := congrArg ZMod.val hz
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hx] at hv
            exact hv.symm
      rw [hcr_ok] at hbt; exact Bool.noConfusion hbt
    | succ rem ih =>
      intro last L hrem hnd hlast hmem hbt
      let idx := 19 - (rem + 1)
      have hlen_lt : L.length = (S.filter (fun i => i < idx)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((5 * (v : ZMod 19)).val)) ?_ ?_ ?_
        · intro v hv
          obtain ⟨i, hiS, hiidx, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv)
          have h45 : (5 : ZMod 19) * 4 = 1 := by decide
          have heq : ((5 * (((4 * i) % 19 : ℕ) : ZMod 19)).val) = i := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, show (5 : ZMod 19) * (4 * (i : ZMod 19)) = (5 * 4) * (i : ZMod 19) by ring,
                h45, one_mul, ZMod.val_natCast_of_lt (by omega)]
          rw [heq]; exact Finset.mem_filter.mpr ⟨hiS, hiidx⟩
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          have h45 : (5 : ZMod 19) * 4 = 1 := by decide
          have hea : ((5 * (((4 * ia) % 19 : ℕ) : ZMod 19)).val) = ia := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, show (5 : ZMod 19) * (4 * (ia : ZMod 19)) = (5 * 4) * (ia : ZMod 19) by ring,
                h45, one_mul, ZMod.val_natCast_of_lt (by omega)]
          have heb : ((5 * (((4 * ib) % 19 : ℕ) : ZMod 19)).val) = ib := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, show (5 : ZMod 19) * (4 * (ib : ZMod 19)) = (5 * 4) * (ib : ZMod 19) by ring,
                h45, one_mul, ZMod.val_natCast_of_lt (by omega)]
          rw [hea, heb] at heq; rw [heq]
        · intro i hi
          have hiS := (Finset.mem_filter.mp hi).1; have hiidx := (Finset.mem_filter.mp hi).2
          refine ⟨(4 * i) % 19, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiidx, rfl⟩), ?_⟩
          have h45 : (5 : ZMod 19) * 4 = 1 := by decide
          rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, show (5 : ZMod 19) * (4 * (i : ZMod 19)) = (5 * 4) * (i : ZMod 19) by ring,
              h45, one_mul, ZMod.val_natCast_of_lt (by omega)]
      have hrem_card : (S.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 :=
        card_no_consec_le (S.filter (fun i => ¬ i < idx)) idx (rem + 1) last
          (fun i hi => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have := (Finset.mem_filter.mp hi).2; omega)
          (fun hl hmem => hlast hl (Finset.mem_filter.mp hmem).1)
          (fun i hi h1 => hSnc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp h1).1)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i < idx)
      have hnot_prune : ¬ (L.length + (rem + 1 + (if last then 0 else 1)) / 2 < 8) := by omega
      simp only [bt19A, hnot_prune, ↓reduceIte, Bool.and_eq_true] at hbt
      by_cases hidx : idx ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
        have hnot18 : (last || (idx == 18 && L.contains 0)) = false := by
          rw [hlastf, Bool.false_or, Bool.and_eq_false_iff]
          simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq, List.contains_iff_mem]
          by_cases h18 : idx = 18
          · right; intro h0
            obtain ⟨i0, hi0S, hi0lt, h4i0⟩ := (hmem 0).mp h0
            have hi0z : i0 = 0 := by
              have h45 : (5 : ZMod 19) * 4 = 1 := by decide
              have hz : (i0 : ZMod 19) = 0 := by
                have h' : (((4 * i0) % 19 : ℕ) : ZMod 19) = 0 := by rw [← h4i0]; rfl
                rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat] at h'
                calc (i0 : ZMod 19) = (5 * 4) * (i0 : ZMod 19) := by rw [h45, one_mul]
                  _ = 5 * (4 * (i0 : ZMod 19)) := by ring
                  _ = 0 := by rw [h', mul_zero]
              have hv := congrArg ZMod.val hz; rw [ZMod.val_natCast_of_lt (by omega)] at hv; exact hv
            rw [hi0z] at hi0S; exact h0_18 ⟨hi0S, h18 ▸ hidx⟩
          · exact Or.inl h18
        have hbt2 := hbt.2
        change (if last || (idx == 18 && L.contains 0) then true else bt19A Bbase rem true (((4 * idx) % 19) :: L)) = true at hbt2
        simp only [hnot18, Bool.false_eq_true, ↓reduceIte] at hbt2
        have hnot_in : (4 * idx) % 19 ∉ L := by
          intro hm; obtain ⟨i, _, hilt, heq⟩ := (hmem _).mp hm
          have h45 : (5 : ZMod 19) * 4 = 1 := by decide
          have hz : (i : ZMod 19) = (idx : ZMod 19) := by
            have h' : (((4 * i) % 19 : ℕ) : ZMod 19) = (((4 * idx) % 19 : ℕ) : ZMod 19) := by rw [heq]
            rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h'
            calc (i : ZMod 19) = (5 * 4) * (i : ZMod 19) := by rw [h45, one_mul]
              _ = 5 * (4 * (i : ZMod 19)) := by ring
              _ = 5 * (4 * (idx : ZMod 19)) := by rw [h']
              _ = (5 * 4) * (idx : ZMod 19) := by ring
              _ = (idx : ZMod 19) := by rw [h45, one_mul]
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
        exact ih true (((4 * idx) % 19) :: L) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun _ => by rw [show 19 - rem = idx + 1 by omega]; exact hSnc idx hidx)
          (fun v => by
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | ⟨i, hiS, hilt, rfl⟩)
              · exact ⟨idx, hidx, by omega, rfl⟩
              · exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              by_cases hie : i = idx
              · exact Or.inl (by rw [hie])
              · exact Or.inr ⟨i, hiS, by omega, rfl⟩) hbt2
      · exact ih false L (by omega) hnd (fun h => Bool.noConfusion h)
          (fun v => by
            rw [hmem]; constructor
            · rintro ⟨i, hiS, hilt, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              refine ⟨i, hiS, ?_, rfl⟩
              by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ hiS)) hbt.1
  exact hmain 19 false [] (le_refl 19) (by simp) (fun h => Bool.noConfusion h)
    (fun v => by simp) hBchk

/-- **Sharp `L = 19` C1 Bound:** For any `u ≠ v` outside `O` (`L = 19`) avoiding `C_17`:
1. `min(d(u, O), d(v, O)) ≤ 7`, AND
2. if `8 ≤ max(d(u, O), d(v, O))`, then `min(d(u, O), d(v, O)) ≤ 6`! -/
theorem thm_c1_L19_sharp {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 19 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 17 ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin 19)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 19)).filter (fun x => G.Adj v (f x))
    min A.card B.card ≤ 7 ∧ (8 ≤ max A.card B.card → min A.card B.card ≤ 6) := by
  intro Afin Bfin
  have hsetup := pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out
  rcases hsetup with ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  set toFin : ZMod 19 → Fin 19 := fun z => ⟨z.val, ZMod.val_lt z⟩
  set Az := (Finset.univ : Finset (ZMod 19)).filter (fun z => G.Adj u (f (toFin z)))
  set Bz := (Finset.univ : Finset (ZMod 19)).filter (fun z => G.Adj v (f (toFin z)))
  -- Oriented helper: if 8 <= |Au| and 7 <= |Bv| under no4 + crossing_6 + non_crossing_33, False!
  have hno_8_7 : ∀ (Au Bv : Finset (ZMod 19)),
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod 19) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod 19) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 19 - k2)) →
      (∀ x ∈ Au, x + 3 ∈ Au → ∀ y ∈ Bv, y + 3 ∈ Bv → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ 19 - 3)) →
      8 ≤ Au.card → 7 ≤ Bv.card → False := by
    intro Au Bv h4A h4B hcr hnc h8 h7
    -- Since |Au| >= 8, H3(Bv) MUST be empty (otherwise H3_struct(Au) => |Au| <= 7!)
    have hHB_emp : Bv.filter (fun y => y + 3 ∈ Bv) = ∅ := by
      by_contra hne
      have hst := h3_struct_of_nonempty_other (by omega) Au Bv h4A hnc (Finset.nonempty_iff_ne_empty.mpr hne)
      have := card_le_7_of_h3_struct_19 Au h4A hst; omega
    have hno3B : ∀ y ∈ Bv, y + 3 ∉ Bv := fun y hy h3 => by
      have hm : y ∈ Bv.filter (fun z => z + 3 ∈ Bv) := Finset.mem_filter.mpr ⟨hy, h3⟩
      rw [hHB_emp] at hm; exact Finset.notMem_empty _ hm
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < Bv.card)
    let B0 := Bv.image (fun y => y - b0)
    have h0B0 : (0 : ZMod 19) ∈ B0 := Finset.mem_image.mpr ⟨b0, hb0, sub_self b0⟩
    have hB0card : B0.card = Bv.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hB0_3 : ∀ y ∈ B0, y + 3 ∉ B0 := by
      intro y hy h3; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h3
      exact hno3B a ha (by convert hb using 1; linear_combination -hbe)
    have hB0_4 : ∀ y ∈ B0, y + 4 ∉ B0 := by
      intro y hy h4; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
      exact h4B a ha (by convert hb using 1; linear_combination -hbe)
    obtain ⟨c0, hc0⟩ := bt19B_sound B0 h0B0 hB0_3 hB0_4 (by omega)
    let c := b0 + c0
    let As := Au.image (fun x => x - c)
    let Bs := Bv.image (fun y => y - c)
    have hAscard : As.card = Au.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hAs4 : ∀ x ∈ As, x + 4 ∉ As := by
      intro x hx h4; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
      exact h4A a ha (by convert hb using 1; linear_combination -hbe)
    have hcrS : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bs, y1 + (k1 : ZMod 19) ∈ As → ∀ y2 ∈ Bs, y2 + (k2 : ZMod 19) ∈ As →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 19 - k2) := by
      intro k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A hwin
      obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hy2
      obtain ⟨a1, ha1, ha1e⟩ := Finset.mem_image.mp hy1A
      obtain ⟨a2, ha2, ha2e⟩ := Finset.mem_image.mp hy2A
      have h1 : b1 + (k1 : ZMod 19) ∈ Au := by convert ha1 using 1; linear_combination -ha1e
      have h2 : b2 + (k2 : ZMod 19) ∈ Au := by convert ha2 using 1; linear_combination -ha2e
      have hsub : (b2 - c) - (b1 - c) = b2 - b1 := by ring
      rw [hsub] at hwin
      exact hcr k1 k2 hk1 hk2 hks b1 hb1 h1 b2 hb2 h2 hwin
    have hmem_Bs : ∀ x : ℕ, (x : ZMod 19) + c0 ∈ B0 → (x : ZMod 19) ∈ Bs := by
      intro x hx
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨b, hb, by dsimp only [c]; linear_combination hbe⟩
    rcases hc0 with hB1 | hB2
    · exact bt19A_sound [0, 1, 2, 7, 8, 9, 14] bt19A_check1 As Bs hAs4 (by omega)
        (fun y hy => ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega, hmem_Bs y (hB1 y hy)⟩) hcrS
    · exact bt19A_sound [0, 1, 2, 7, 8, 13, 14] bt19A_check2 As Bs hAs4 (by omega)
        (fun y hy => ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega, hmem_Bs y (hB2 y hy)⟩) hcrS
  have hnc33_sym : ∀ x ∈ Bz, x + 3 ∈ Bz → ∀ y ∈ Az, y + 3 ∈ Az → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ 19 - 3) := by
    intro x hx hx3 y hy hy3 ⟨hlo, hhi⟩
    have hlt := ZMod.val_lt (y - x)
    have hxy : (x - y).val = 19 - (y - x).val := by
      have hsum : (x - y) + (y - x) = 0 := by ring
      have hv : ((x - y).val + (y - x).val) % 19 = 0 := by
        rw [← ZMod.val_add, hsum]; rfl
      have hlt2 := ZMod.val_lt (x - y)
      omega
    exact hnc33 y hy hy3 x hx hx3 (by omega)
  rw [hAeq, hBeq]
  constructor
  · by_contra hgt; push Not at hgt
    have h8A : 8 ≤ Az.card := by omega
    have h8B : 8 ≤ Bz.card := by omega
    exact hno_8_7 Az Bz hno4A hno4B hcrAB hnc33 h8A (by omega)
  · intro hmax
    by_contra hgt; push Not at hgt
    by_cases hA8 : 8 ≤ Az.card
    · exact hno_8_7 Az Bz hno4A hno4B hcrAB hnc33 hA8 (by omega)
    · exact hno_8_7 Bz Az hno4B hno4A hcrBA hnc33_sym (by omega) (by omega)

/-! #### 7.2 `L = 13` (C1 <= 4), `L = 15` (P2 <= 4), `L = 17` (P2 <= 5) -/

private def h3StructOkAux (L : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | [x, y] => let d := (y + L - x) % L; d == 2 || d == 3 || d == L - 2 || d == L - 3
  | _ => false

private def h3StructOkList (L : Nat) (A : List Nat) : Bool :=
  h3StructOkAux L (A.filter (fun x => A.contains ((x + 3) % L)))

private def btSmallB_av (L sz : Nat) (A : List Nat) : List Nat → List Nat → Bool
  | [], B =>
    if B.length < sz then true
    else !(cr6OkList L A B && nc33OkList L A B)
  | y :: ys, B =>
    if B.length + (ys.length + 1) < sz then true
    else
      let okSkip := btSmallB_av L sz A ys B
      let okTake :=
        if B.contains ((y + L - 4) % L) || B.contains ((y + 4) % L) then true
        else btSmallB_av L sz A ys (y :: B)
      okSkip && okTake

private def btSmallB4 (L sz : Nat) (A : List Nat) : Nat → Bool → List Nat → Bool
  | 0, _, B =>
    if B.length < sz then true
    else !(cr6OkList L A B && cr6OkList L B A && nc33OkList L A B)
  | rem + 1, last, B =>
    let idx := L - (rem + 1)
    let maxMore := (rem + 1 + (if last then 0 else 1)) / 2
    if B.length + maxMore < sz then true
    else
      let okSkip := btSmallB4 L sz A rem false B
      let v := (4 * idx) % L
      let okTake :=
        if last || (idx == L - 1 && B.contains 0) then true
        else btSmallB4 L sz A rem true (v :: B)
      okSkip && okTake

private def btSmallA4 (L sz : Nat) (isP2 : Bool) : Nat → Bool → List Nat → Bool
  | 0, _, A =>
    if A.length < sz then true
    else if !h3StructOkList L A then true
    else if isP2 then
      let av := (List.range L).filter (fun y => !(A.contains ((y + 6) % L)) && !(A.contains ((y + L - 6) % L)))
      btSmallB_av L sz A av []
    else
      btSmallB4 L sz A L false []
  | rem + 1, last, A =>
    let idx := L - (rem + 1)
    let maxMore := (rem + 1 + (if last then 0 else 1)) / 2
    if A.length + maxMore < sz then true
    else
      let okSkip := btSmallA4 L sz isP2 rem false A
      let v := (4 * idx) % L
      let okTake :=
        if last || idx == L - 1 then true
        else btSmallA4 L sz isP2 rem true (v :: A)
      okSkip && okTake

private lemma bt13_check_skip : btSmallA4 13 5 false 11 false [0] = true := by decide
private lemma bt13_check_take : btSmallA4 13 5 false 10 true [8, 0] = true := by decide
private lemma bt15_check : btSmallA4 15 5 true 14 true [0] = true := by decide
private lemma bt17_check : btSmallA4 17 6 true 16 true [0] = true := by decide

private lemma nc33OkList_of_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A B : Finset (ZMod L))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (LA LB : List ℕ)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A)
    (hLB : ∀ y ∈ LB, y < L ∧ (y : ZMod L) ∈ B) :
    nc33OkList L LA LB = true := by
  unfold nc33OkList
  rw [List.all_eq_true]; intro x hx
  by_cases h1 : LA.contains ((x + 3) % L)
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.all_eq_true]; intro y hy
    by_cases h2 : LB.contains ((y + 3) % L)
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      have hxA := (hLA x hx).2; have hxlt := (hLA x hx).1
      have hx3 := (hLA _ (List.contains_iff_mem.mp h1)).2
      have hyB := (hLB y hy).2; have hylt := (hLB y hy).1
      have hy3 := (hLB _ (List.contains_iff_mem.mp h2)).2
      rw [ZMod.natCast_mod, Nat.cast_add] at hx3 hy3
      have hbad := hnc _ hxA hx3 _ hyB hy3
      have hdeq : ((y : ZMod L) - (x : ZMod L)).val = (y + L - x) % L := by
        have hz : ((y : ZMod L) - (x : ZMod L)) = (((y + L - x) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
          have h1' : (((y + L - x : ℕ) : ZMod L)) + (x : ZMod L) = (y : ZMod L) := by
            rw [← Nat.cast_add, show y + L - x + x = y + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination -h1'
        rw [hz, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
      rw [hdeq] at hbad
      by_cases hlo : 3 ≤ (y + L - x) % L
      · exact Or.inr (fun hhi => hbad ⟨hlo, hhi⟩)
      · exact Or.inl hlo
    · have h2f : LB.contains ((y + 3) % L) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.not_false, ↓reduceIte]
  · have h1f : LA.contains ((x + 3) % L) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.not_false, ↓reduceIte]

private lemma h3StructOkList_of_zmod {L : ℕ} [NeZero L] (hL : 13 ≤ L)
    (A : Finset (ZMod L)) (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (LA : List ℕ) (hnd : LA.Nodup)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A) :
    h3StructOkList L LA = true := by
  let H3L := LA.filter (fun x => LA.contains ((x + 3) % L))
  have hH3_mem : ∀ x ∈ H3L, x < L ∧ (x : ZMod L) ∈ A.filter (fun z => z + 3 ∈ A) := by
    intro x hx
    have hxf := List.mem_filter.mp hx
    have hx1 := hLA x hxf.1
    have hx3 := (hLA _ (List.contains_iff_mem.mp hxf.2)).2
    rw [ZMod.natCast_mod, Nat.cast_add] at hx3
    exact ⟨hx1.1, Finset.mem_filter.mpr ⟨hx1.2, hx3⟩⟩
  have hH3_nd : H3L.Nodup := List.Nodup.filter _ hnd
  rcases hH3 with hemp | ⟨x0, hx0, hx0_all⟩
  · have hnil : H3L = [] := by
      cases h : H3L with
      | nil => rfl
      | cons a _ =>
        have ha := (hH3_mem a (h ▸ List.mem_cons_self)).2
        rw [hemp] at ha; exact absurd ha (Finset.notMem_empty _)
    change h3StructOkAux L H3L = true
    rw [hnil]; rfl
  · have hH3_le2 : H3L.length ≤ 2 := by
      have hnot_both : ¬ (x0 + 2 ∈ A.filter (fun z => z + 3 ∈ A) ∧ x0 + 3 ∈ A.filter (fun z => z + 3 ∈ A)) := by
        intro ⟨h2, h3⟩
        exact hno4A (x0 + 2) (Finset.mem_filter.mp h2).1 (by convert (Finset.mem_filter.mp h3).2 using 1; ring)
      have hfin_le2 : (A.filter (fun z => z + 3 ∈ A)).card ≤ 2 := by
        by_cases h2 : x0 + 2 ∈ A.filter (fun z => z + 3 ∈ A)
        · have hsub : A.filter (fun z => z + 3 ∈ A) ⊆ {x0, x0 + 2} := by
            intro z hz; rcases hx0_all z hz with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd ⟨h2, hz⟩ hnot_both
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        · have hsub : A.filter (fun z => z + 3 ∈ A) ⊆ {x0, x0 + 3} := by
            intro z hz; rcases hx0_all z hz with rfl | rfl | rfl
            · simp
            · exact absurd hz h2
            · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      rw [← List.toFinset_card_of_nodup hH3_nd]
      calc H3L.toFinset.card ≤ (A.filter (fun z => z + 3 ∈ A)).card := by
            refine Finset.card_le_card_of_injOn (fun x => (x : ZMod L)) ?_ ?_
            · intro x hx; exact (hH3_mem x (List.mem_toFinset.mp hx)).2
            · intro a ha b hb h
              have ha' := (hH3_mem a (List.mem_toFinset.mp ha)).1
              have hb' := (hH3_mem b (List.mem_toFinset.mp hb)).1
              have hv := congrArg ZMod.val h
              rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
        _ ≤ 2 := hfin_le2
    change h3StructOkAux L H3L = true
    rcases h : H3L with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · rfl
    · rfl
    · have ha := hH3_mem a (h ▸ List.mem_cons_self)
      have hb := hH3_mem b (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hne : a ≠ b := by
        have hnd2 : [a, b].Nodup := h ▸ hH3_nd
        simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd2
        exact hnd2.1
      have hzne : (a : ZMod L) ≠ (b : ZMod L) := fun hz => by
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv
        exact hne hv
      have hnot_both : ¬ (x0 + 2 ∈ A.filter (fun z => z + 3 ∈ A) ∧ x0 + 3 ∈ A.filter (fun z => z + 3 ∈ A)) := by
        intro ⟨h2, h3⟩
        exact hno4A (x0 + 2) (Finset.mem_filter.mp h2).1 (by convert (Finset.mem_filter.mp h3).2 using 1; ring)
      have hdiff_z : (b : ZMod L) - (a : ZMod L) = 2 ∨ (b : ZMod L) - (a : ZMod L) = 3 ∨
          (b : ZMod L) - (a : ZMod L) = -2 ∨ (b : ZMod L) - (a : ZMod L) = -3 := by
        rcases hx0_all _ ha.2 with h1 | h1 | h1 <;> rcases hx0_all _ hb.2 with h2 | h2 | h2
        · exact absurd (h1.trans h2.symm) hzne
        · left; linear_combination h2 - h1
        · right; left; linear_combination h2 - h1
        · right; right; left; linear_combination h2 - h1
        · exact absurd (h1.trans h2.symm) hzne
        · exact absurd ⟨h1 ▸ ha.2, h2 ▸ hb.2⟩ hnot_both
        · right; right; right; linear_combination h2 - h1
        · exact absurd ⟨h2 ▸ hb.2, h1 ▸ ha.2⟩ hnot_both
        · exact absurd (h1.trans h2.symm) hzne
      have hdeq : ((b : ZMod L) - (a : ZMod L)).val = (b + L - a) % L := by
        have hz : ((b : ZMod L) - (a : ZMod L)) = (((b + L - a) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
          have h1' : (((b + L - a : ℕ) : ZMod L)) + (a : ZMod L) = (b : ZMod L) := by
            rw [← Nat.cast_add, show b + L - a + a = b + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
          linear_combination -h1'
        rw [hz, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
      dsimp only [h3StructOkAux]
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hdiff_z with hd | hd | hd | hd
      · left; left; left; rw [← hdeq, hd]; simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega)
      · left; left; right; rw [← hdeq, hd]; simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)
      · left; right; rw [← hdeq, hd]
        have hneg : (-2 : ZMod L) = ((L - 2 : ℕ) : ZMod L) := by
          have : ((L - 2 : ℕ) : ZMod L) + 2 = 0 := by
            rw [show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
              show L - 2 + 2 = L by omega, ZMod.natCast_self]
          linear_combination -this
        rw [hneg, ZMod.val_natCast_of_lt (by omega)]
      · right; rw [← hdeq, hd]
        have hneg : (-3 : ZMod L) = ((L - 3 : ℕ) : ZMod L) := by
          have : ((L - 3 : ℕ) : ZMod L) + 3 = 0 := by
            rw [show (3 : ZMod L) = ((3 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
              show L - 3 + 3 = L by omega, ZMod.natCast_self]
          linear_combination -this
        rw [hneg, ZMod.val_natCast_of_lt (by omega)]
    · rw [h] at hH3_le2; simp at hH3_le2

private lemma btSmallB_av_sound {L : ℕ} [NeZero L] (hL : 13 ≤ L) (sz : ℕ)
    (A B : Finset (ZMod L)) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hBcard : sz ≤ B.card)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (LA : List ℕ)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A)
    (hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA)
    (av : List ℕ) (hav_nd : av.Nodup) (hav_lt : ∀ y ∈ av, y < L)
    (hav_cov : ∀ y < L, (y : ZMod L) ∈ B → y ∈ av)
    (hbt : btSmallB_av L sz LA av [] = true) : False := by
  let SB : Finset ℕ := (Finset.range L).filter (fun y => (y : ZMod L) ∈ B)
  have hSBcard : SB.card = B.card := by
    refine Finset.card_bij (fun y _ => (y : ZMod L)) (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun a ha b hb h => by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] at this)
      (fun z hz => ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), by simpa using hz⟩, ZMod.natCast_zmod_val z⟩)
  have hmain : ∀ (rem : List ℕ) (LB : List ℕ), rem.Nodup → LB.Nodup →
      (∀ y ∈ rem, y < L) →
      (∀ y ∈ LB, y ∈ SB) →
      (∀ y ∈ SB, y ∈ LB ∨ y ∈ rem) →
      (∀ y ∈ LB, y ∉ rem) →
      btSmallB_av L sz LA rem LB = true → False := by
    intro rem; induction rem with
    | nil =>
      intro LB _ hLBnd _ hLB_in hcov _ hbt'
      have hlen : LB.length = SB.card := by
        rw [← List.toFinset_card_of_nodup hLBnd]
        congr 1; ext y; rw [List.mem_toFinset]
        exact ⟨fun h => hLB_in y h, fun h => (hcov y h).resolve_right (by simp)⟩
      simp only [btSmallB_av, show ¬ (LB.length < sz) by omega, ↓reduceIte, Bool.not_eq_true'] at hbt'
      have h1 := cr6OkList_of_zmod hL A B hcrAB LA LB hLA
        (fun y hy => ⟨Finset.mem_range.mp (Finset.mem_filter.mp (hLB_in y hy)).1, (Finset.mem_filter.mp (hLB_in y hy)).2⟩)
        hLA_cov
      have h2 := nc33OkList_of_zmod hL A B hnc LA LB hLA
        (fun y hy => ⟨Finset.mem_range.mp (Finset.mem_filter.mp (hLB_in y hy)).1, (Finset.mem_filter.mp (hLB_in y hy)).2⟩)
      rw [h1, h2] at hbt'; exact Bool.noConfusion hbt'
    | cons y ys ih =>
      intro LB hnd_r hLBnd hlt_r hLB_in hcov hdisj hbt'
      have hy_lt : y < L := hlt_r y List.mem_cons_self
      have hsub_tot : SB ⊆ LB.toFinset ∪ (y :: ys).toFinset := by
        intro z hz; rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]; exact hcov z hz
      have hcard_le : SB.card ≤ LB.length + (ys.length + 1) := by
        calc SB.card ≤ (LB.toFinset ∪ (y :: ys).toFinset).card := Finset.card_le_card hsub_tot
          _ ≤ LB.toFinset.card + (y :: ys).toFinset.card := Finset.card_union_le _ _
          _ = LB.length + (ys.length + 1) := by rw [List.toFinset_card_of_nodup hLBnd, List.toFinset_card_of_nodup hnd_r]; simp
      have hnot_pr : ¬ (LB.length + (ys.length + 1) < sz) := by omega
      simp only [btSmallB_av, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt'
      have hy_notin_ys : y ∉ ys := (List.nodup_cons.mp hnd_r).1
      have hys_nd : ys.Nodup := (List.nodup_cons.mp hnd_r).2
      by_cases hyS : y ∈ SB
      · have hyB : (y : ZMod L) ∈ B := (Finset.mem_filter.mp hyS).2
        have hnot4 : (LB.contains ((y + L - 4) % L) || LB.contains ((y + 4) % L)) = false := by
          rw [Bool.or_eq_false_iff]
          simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
          constructor
          · intro hm
            have hmB := (Finset.mem_filter.mp (hLB_in _ hm)).2
            have hz : ((((y + L - 4) % L : ℕ) : ZMod L)) + 4 = (y : ZMod L) := by
              rw [ZMod.natCast_mod, show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
                show y + L - 4 + 4 = y + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
            exact hno4B _ hmB (hz ▸ hyB)
          · intro hm
            have hmB := (Finset.mem_filter.mp (hLB_in _ hm)).2
            rw [ZMod.natCast_mod, Nat.cast_add] at hmB
            exact hno4B _ hyB hmB
        have hbt2 := hbt'.2
        change (if LB.contains ((y + L - 4) % L) || LB.contains ((y + 4) % L) then true
          else btSmallB_av L sz LA ys (y :: LB)) = true at hbt2
        simp only [hnot4, Bool.false_eq_true, ↓reduceIte] at hbt2
        have hy_notin_LB : y ∉ LB := fun hm => hdisj y hm List.mem_cons_self
        exact ih (y :: LB) hys_nd (List.nodup_cons.mpr ⟨hy_notin_LB, hLBnd⟩)
          (fun z hz => hlt_r z (List.mem_cons_of_mem _ hz))
          (fun z hz => by rcases List.mem_cons.mp hz with rfl | h; exact hyS; exact hLB_in z h)
          (fun z hz => by
            rcases hcov z hz with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.mp h with rfl | h2
              · exact Or.inl List.mem_cons_self
              · exact Or.inr h2)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | h
            · exact hy_notin_ys
            · intro h2; exact hdisj z h (List.mem_cons_of_mem _ h2)) hbt2
      · exact ih LB hys_nd hLBnd (fun z hz => hlt_r z (List.mem_cons_of_mem _ hz)) hLB_in
          (fun z hz => by
            rcases hcov z hz with h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | h2
              · exact absurd hz hyS
              · exact Or.inr h2)
          (fun z hz h2 => hdisj z hz (List.mem_cons_of_mem _ h2)) hbt'.1
  exact hmain av [] hav_nd (by simp) hav_lt (fun _ h => by simp at h)
    (fun y hy => Or.inr (hav_cov y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2))
    (fun _ h => by simp at h) hbt

private lemma btSmallB4_sound {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (sz : ℕ)
    (A B : Finset (ZMod L)) (hno4B : ∀ y ∈ B, y + 4 ∉ B) (hBcard : sz ≤ B.card)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hcrBA : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ A, y1 + (k1 : ZMod L) ∈ B → ∀ y2 ∈ A, y2 + (k2 : ZMod L) ∈ B →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (LA : List ℕ)
    (hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A)
    (hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA)
    (hbt : btSmallB4 L sz LA L false [] = true) : False := by
  have hinv4' : (4 : ZMod L) * (inv4 : ZMod L) = 1 := by rw [mul_comm]; exact h4inv
  let S : Finset ℕ := (Finset.range L).filter (fun i => ((4 * i : ℕ) : ZMod L) ∈ B)
  have hScard : S.card = B.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod L)) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => by
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h' : (4 : ZMod L) * (a : ZMod L) = (4 : ZMod L) * (b : ZMod L) := by simpa [Nat.cast_mul] using h
        have hz : (a : ZMod L) = (b : ZMod L) := by
          calc (a : ZMod L) = ((inv4 : ZMod L) * 4) * (a : ZMod L) := by rw [h4inv, one_mul]
            _ = (inv4 : ZMod L) * (4 * (a : ZMod L)) := by ring
            _ = (inv4 : ZMod L) * (4 * (b : ZMod L)) := by rw [h']
            _ = ((inv4 : ZMod L) * 4) * (b : ZMod L) := by ring
            _ = (b : ZMod L) := by rw [h4inv, one_mul]
        have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv)
      (fun z hz => by
        let i := ((inv4 : ZMod L) * z).val
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ?_⟩
        · have hzi : ((4 * i : ℕ) : ZMod L) = z := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul]
          rwa [hzi]
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul])
  have hSnc : ∀ i ∈ S, i + 1 ∉ S := by
    intro i hi h1
    have ha1 := (Finset.mem_filter.mp hi).2; have ha2 := (Finset.mem_filter.mp h1).2
    have heq : ((4 * (i + 1) : ℕ) : ZMod L) = ((4 * i : ℕ) : ZMod L) + 4 := by push_cast; ring
    rw [heq] at ha2; exact hno4B _ ha1 ha2
  have h0_last : ¬ (0 ∈ S ∧ L - 1 ∈ S) := by
    intro ⟨h0, hl⟩
    have ha0 := (Finset.mem_filter.mp h0).2; have hal := (Finset.mem_filter.mp hl).2
    have heq : ((4 * (L - 1) : ℕ) : ZMod L) + 4 = ((4 * 0 : ℕ) : ZMod L) := by
      rw [show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
        show 4 * (L - 1) + 4 = 4 * L by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]; simp
    exact hno4B _ hal (heq.symm ▸ ha0)
  have hinv_id : ∀ i < L, ((inv4 : ZMod L) * (((4 * i) % L : ℕ) : ZMod L)).val = i := fun i hi => by
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
        show (inv4 : ZMod L) * (4 * (i : ZMod L)) = ((inv4 : ZMod L) * 4) * (i : ZMod L) by ring,
        h4inv, one_mul, ZMod.val_natCast_of_lt hi]
  have hmain : ∀ (rem : ℕ) (last : Bool) (LB : List ℕ), rem ≤ L → LB.Nodup →
      (last = true → L - rem ∉ S) →
      (∀ v, v ∈ LB ↔ ∃ i ∈ S, i < L - rem ∧ v = (4 * i) % L) →
      btSmallB4 L sz LA rem last LB = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last LB _ hnd _ hmem hbt'
      have hlen : LB.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiL, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv); rwa [hinv_id i hiL]
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia hia, hinv_id ib hib] at heq; rw [heq]
        · intro i hiS; have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiL, rfl⟩), hinv_id i hiL⟩
      simp only [btSmallB4, show ¬ (LB.length < sz) by omega, ↓reduceIte, Bool.not_eq_true'] at hbt'
      have hLB : ∀ y ∈ LB, y < L ∧ (y : ZMod L) ∈ B := fun y hy => by
        obtain ⟨i, hiS, _, rfl⟩ := (hmem y).mp hy
        exact ⟨Nat.mod_lt _ (by omega), by rw [ZMod.natCast_mod]; exact (Finset.mem_filter.mp hiS).2⟩
      have hLB_cov : ∀ y < L, (y : ZMod L) ∈ B → y ∈ LB := fun y hy hyB => by
        let i := ((inv4 : ZMod L) * (y : ZMod L)).val
        refine (hmem y).mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ZMod.val_lt _, ?_⟩
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * (y : ZMod L)) = (4 * (inv4 : ZMod L)) * (y : ZMod L) by ring, hinv4', one_mul]
          exact hyB
        · have hz : (((4 * i) % L : ℕ) : ZMod L) = (y : ZMod L) := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * (y : ZMod L)) = (4 * (inv4 : ZMod L)) * (y : ZMod L) by ring, hinv4', one_mul]
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hy] at hv; exact hv.symm
      have h1 := cr6OkList_of_zmod hL A B hcrAB LA LB hLA hLB hLA_cov
      have h2 := cr6OkList_of_zmod hL B A hcrBA LB LA hLB hLA hLB_cov
      have h3 := nc33OkList_of_zmod hL A B hnc LA LB hLA hLB
      rw [h1, h2, h3] at hbt'; exact Bool.noConfusion hbt'
    | succ rem ih =>
      intro last LB hrem hnd hlast hmem hbt'
      let idx := L - (rem + 1)
      have hlen_lt : LB.length = (S.filter (fun i => i < idx)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiidx, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv)
          rw [hinv_id i (by omega)]; exact Finset.mem_filter.mpr ⟨hiS, hiidx⟩
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia (by omega), hinv_id ib (by omega)] at heq; rw [heq]
        · intro i hi; have hiS := (Finset.mem_filter.mp hi).1; have hiidx := (Finset.mem_filter.mp hi).2
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiidx, rfl⟩), hinv_id i (by omega)⟩
      have hrem_card : (S.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 :=
        card_no_consec_le (S.filter (fun i => ¬ i < idx)) idx (rem + 1) last
          (fun i hi => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have := (Finset.mem_filter.mp hi).2; omega)
          (fun hl hmem => hlast hl (Finset.mem_filter.mp hmem).1)
          (fun i hi h1 => hSnc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp h1).1)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i < idx)
      have hnot_pr : ¬ (LB.length + (rem + 1 + (if last then 0 else 1)) / 2 < sz) := by omega
      simp only [btSmallB4, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt'
      by_cases hidx : idx ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
        have hnotL : (last || (idx == L - 1 && LB.contains 0)) = false := by
          rw [hlastf, Bool.false_or, Bool.and_eq_false_iff]
          simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq, List.contains_iff_mem]
          by_cases hlasti : idx = L - 1
          · right; intro h0
            obtain ⟨i0, hi0S, hi0lt, h4i0⟩ := (hmem 0).mp h0
            have hi0z : i0 = 0 := by
              have := hinv_id i0 (by omega); rw [← h4i0] at this; simpa using this.symm
            rw [hi0z] at hi0S; exact h0_last ⟨hi0S, hlasti ▸ hidx⟩
          · exact Or.inl hlasti
        have hbt2 := hbt'.2
        change (if last || (idx == L - 1 && LB.contains 0) then true else btSmallB4 L sz LA rem true (((4 * idx) % L) :: LB)) = true at hbt2
        simp only [hnotL, Bool.false_eq_true, ↓reduceIte] at hbt2
        have hnot_in : (4 * idx) % L ∉ LB := by
          intro hm; obtain ⟨i, _, hilt, heq⟩ := (hmem _).mp hm
          have h1 := hinv_id i (by omega); have h2 := hinv_id idx (by omega); rw [← heq] at h1; omega
        exact ih true (((4 * idx) % L) :: LB) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun _ => by rw [show L - rem = idx + 1 by omega]; exact hSnc idx hidx)
          (fun v => by
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | ⟨i, hiS, hilt, rfl⟩); exact ⟨idx, hidx, by omega, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              by_cases hie : i = idx; exact Or.inl (by rw [hie]); exact Or.inr ⟨i, hiS, by omega, rfl⟩) hbt2
      · exact ih false LB (by omega) hnd (fun h => Bool.noConfusion h)
          (fun v => by
            rw [hmem]; constructor
            · rintro ⟨i, hiS, hilt, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              refine ⟨i, hiS, ?_, rfl⟩
              by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ hiS)) hbt'.1
  exact hmain L false [] (le_refl L) (by simp) (fun h => Bool.noConfusion h) (fun _ => by simp) hbt

private lemma btSmallA4_sound {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (sz : ℕ) (isP2 : Bool)
    (A B : Finset (ZMod L)) (h0A : (0 : ZMod L) ∈ A)
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hAcard : sz ≤ A.card) (hBcard : sz ≤ B.card)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (hno6 : isP2 = true → ∀ y ∈ B, y + 6 ∉ A ∧ y - 6 ∉ A)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hcrBA : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ A, y1 + (k1 : ZMod L) ∈ B → ∀ y2 ∈ A, y2 + (k2 : ZMod L) ∈ B →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (hbt : btSmallA4 L sz isP2 (L - 1) true [0] = true) : False := by
  have hinv4' : (4 : ZMod L) * (inv4 : ZMod L) = 1 := by rw [mul_comm]; exact h4inv
  let S : Finset ℕ := (Finset.range L).filter (fun i => ((4 * i : ℕ) : ZMod L) ∈ A)
  have hScard : S.card = A.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod L)) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => by
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h' : (4 : ZMod L) * (a : ZMod L) = (4 : ZMod L) * (b : ZMod L) := by simpa [Nat.cast_mul] using h
        have hz : (a : ZMod L) = (b : ZMod L) := by
          calc (a : ZMod L) = ((inv4 : ZMod L) * 4) * (a : ZMod L) := by rw [h4inv, one_mul]
            _ = (inv4 : ZMod L) * (4 * (a : ZMod L)) := by ring
            _ = (inv4 : ZMod L) * (4 * (b : ZMod L)) := by rw [h']
            _ = ((inv4 : ZMod L) * 4) * (b : ZMod L) := by ring
            _ = (b : ZMod L) := by rw [h4inv, one_mul]
        have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv)
      (fun z hz => by
        let i := ((inv4 : ZMod L) * z).val
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ?_⟩
        · have hzi : ((4 * i : ℕ) : ZMod L) = z := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul]
          rwa [hzi]
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul])
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h0A⟩
  have hSnc : ∀ i ∈ S, i + 1 ∉ S := by
    intro i hi h1
    have ha1 := (Finset.mem_filter.mp hi).2; have ha2 := (Finset.mem_filter.mp h1).2
    have heq : ((4 * (i + 1) : ℕ) : ZMod L) = ((4 * i : ℕ) : ZMod L) + 4 := by push_cast; ring
    rw [heq] at ha2; exact hno4A _ ha1 ha2
  have hlast_out : L - 1 ∉ S := by
    intro hl
    have hal := (Finset.mem_filter.mp hl).2
    have heq : ((4 * (L - 1) : ℕ) : ZMod L) + 4 = (0 : ZMod L) := by
      rw [show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
        show 4 * (L - 1) + 4 = 4 * L by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    exact hno4A _ hal (heq.symm ▸ h0A)
  have hinv_id : ∀ i < L, ((inv4 : ZMod L) * (((4 * i) % L : ℕ) : ZMod L)).val = i := fun i hi => by
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
        show (inv4 : ZMod L) * (4 * (i : ZMod L)) = ((inv4 : ZMod L) * 4) * (i : ZMod L) by ring,
        h4inv, one_mul, ZMod.val_natCast_of_lt hi]
  have hmain : ∀ (rem : ℕ) (last : Bool) (LA : List ℕ), rem ≤ L - 1 → LA.Nodup →
      (last = true → L - rem ∉ S) →
      (∀ v, v ∈ LA ↔ ∃ i ∈ S, i < L - rem ∧ v = (4 * i) % L) →
      btSmallA4 L sz isP2 rem last LA = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last LA _ hnd _ hmem hbt'
      have hlen : LA.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiL, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv); rwa [hinv_id i hiL]
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia hia, hinv_id ib hib] at heq; rw [heq]
        · intro i hiS; have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiL, rfl⟩), hinv_id i hiL⟩
      have hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A := fun x hx => by
        obtain ⟨i, hiS, _, rfl⟩ := (hmem x).mp hx
        exact ⟨Nat.mod_lt _ (by omega), by rw [ZMod.natCast_mod]; exact (Finset.mem_filter.mp hiS).2⟩
      have hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA := fun x hx hxA => by
        let i := ((inv4 : ZMod L) * (x : ZMod L)).val
        refine (hmem x).mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ZMod.val_lt _, ?_⟩
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * (x : ZMod L)) = (4 * (inv4 : ZMod L)) * (x : ZMod L) by ring, hinv4', one_mul]
          exact hxA
        · have hz : (((4 * i) % L : ℕ) : ZMod L) = (x : ZMod L) := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * (x : ZMod L)) = (4 * (inv4 : ZMod L)) * (x : ZMod L) by ring, hinv4', one_mul]
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hx] at hv; exact hv.symm
      have h3ok := h3StructOkList_of_zmod hL A hno4A hH3 LA hnd hLA
      simp only [btSmallA4, show ¬ (LA.length < sz) by omega, h3ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbt'
      cases isP2 with
      | true =>
        simp only [↓reduceIte] at hbt'
        let av := (List.range L).filter (fun y => !(LA.contains ((y + 6) % L)) && !(LA.contains ((y + L - 6) % L)))
        refine btSmallB_av_sound hL sz A B hno4B hBcard hcrAB hnc LA hLA hLA_cov av
          (List.Nodup.filter _ List.nodup_range)
          (fun y hy => List.mem_range.mp (List.mem_filter.mp hy).1) ?_ hbt'
        intro y hy hyB
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hy, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
        have h6 := hno6 rfl (y : ZMod L) hyB
        constructor
        · intro hm
          have ha := (hLA _ hm).2; rw [ZMod.natCast_mod, Nat.cast_add] at ha; exact h6.1 ha
        · intro hm
          have ha := (hLA _ hm).2
          have hz : (((y + L - 6) % L : ℕ) : ZMod L) = (y : ZMod L) - 6 := by
            rw [ZMod.natCast_mod]
            have h1' : (((y + L - 6 : ℕ) : ZMod L)) + 6 = (y : ZMod L) := by
              rw [show (6 : ZMod L) = ((6 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
                show y + L - 6 + 6 = y + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
            linear_combination h1'
          rw [hz] at ha; exact h6.2 ha
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbt'
        exact btSmallB4_sound hL inv4 h4inv sz A B hno4B hBcard hcrAB hcrBA hnc LA hLA hLA_cov hbt'
    | succ rem ih =>
      intro last LA hrem hnd hlast hmem hbt'
      let idx := L - (rem + 1)
      have hlen_lt : LA.length = (S.filter (fun i => i < idx)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiidx, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv)
          rw [hinv_id i (by omega)]; exact Finset.mem_filter.mpr ⟨hiS, hiidx⟩
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia (by omega), hinv_id ib (by omega)] at heq; rw [heq]
        · intro i hi; have hiS := (Finset.mem_filter.mp hi).1; have hiidx := (Finset.mem_filter.mp hi).2
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiidx, rfl⟩), hinv_id i (by omega)⟩
      have hrem_card : (S.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 :=
        card_no_consec_le (S.filter (fun i => ¬ i < idx)) idx (rem + 1) last
          (fun i hi => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have := (Finset.mem_filter.mp hi).2; omega)
          (fun hl hmem => hlast hl (Finset.mem_filter.mp hmem).1)
          (fun i hi h1 => hSnc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp h1).1)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i < idx)
      have hnot_pr : ¬ (LA.length + (rem + 1 + (if last then 0 else 1)) / 2 < sz) := by omega
      simp only [btSmallA4, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt'
      by_cases hidx : idx ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
        have hnotL : idx ≠ L - 1 := fun h => hlast_out (h ▸ hidx)
        have hbt2 := hbt'.2
        change (if last || idx == L - 1 then true else btSmallA4 L sz isP2 rem true (((4 * idx) % L) :: LA)) = true at hbt2
        simp only [hlastf, Bool.false_or, beq_iff_eq, hnotL, ↓reduceIte] at hbt2
        have hnot_in : (4 * idx) % L ∉ LA := by
          intro hm; obtain ⟨i, _, hilt, heq⟩ := (hmem _).mp hm
          have h1 := hinv_id i (by omega); have h2 := hinv_id idx (by omega); rw [← heq] at h1; omega
        exact ih true (((4 * idx) % L) :: LA) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun _ => by rw [show L - rem = idx + 1 by omega]; exact hSnc idx hidx)
          (fun v => by
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | ⟨i, hiS, hilt, rfl⟩); exact ⟨idx, hidx, by omega, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              by_cases hie : i = idx; exact Or.inl (by rw [hie]); exact Or.inr ⟨i, hiS, by omega, rfl⟩) hbt2
      · exact ih false LA (by omega) hnd (fun h => Bool.noConfusion h)
          (fun v => by
            rw [hmem]; constructor
            · rintro ⟨i, hiS, hilt, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              refine ⟨i, hiS, ?_, rfl⟩
              by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ hiS)) hbt'.1
  exact hmain (L - 1) true [0] (le_refl _) (by simp)
    (fun _ => by rw [show L - (L - 1) = 1 by omega]; exact hSnc 0 h0S)
    (fun v => by
      simp only [List.mem_singleton, show L - (L - 1) = 1 by omega]
      constructor
      · rintro rfl; exact ⟨0, h0S, by omega, by simp⟩
      · rintro ⟨i, _, hi1, rfl⟩; have : i = 0 := (by omega); subst this; simp) hbt

private lemma bt13_check_full : btSmallA4 13 5 false 12 true [0] = true := by
  have h1 : btSmallA4 13 5 false 12 true [0] = btSmallA4 13 5 false 11 false [0] := by decide
  rw [h1]; exact bt13_check_skip

private lemma small_pair_dispatch {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (sz : ℕ) (hsz : 1 ≤ sz) (isP2 : Bool)
    (hbt : btSmallA4 L sz isP2 (L - 1) true [0] = true)
    (Az Bz : Finset (ZMod L))
    (hno4A : ∀ x ∈ Az, x + 4 ∉ Az) (hno4B : ∀ y ∈ Bz, y + 4 ∉ Bz)
    (hno6AB : isP2 = true → ∀ y ∈ Bz, y + 6 ∉ Az ∧ y - 6 ∉ Az)
    (hno6BA : isP2 = true → ∀ x ∈ Az, x + 6 ∉ Bz ∧ x - 6 ∉ Bz)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bz, y1 + (k1 : ZMod L) ∈ Az → ∀ y2 ∈ Bz, y2 + (k2 : ZMod L) ∈ Az →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hcrBA : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Az, y1 + (k1 : ZMod L) ∈ Bz → ∀ y2 ∈ Az, y2 + (k2 : ZMod L) ∈ Bz →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ Az, x + 3 ∈ Az → ∀ y ∈ Bz, y + 3 ∈ Bz → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3)) :
    min Az.card Bz.card ≤ sz - 1 := by
  by_contra hgt; push Not at hgt
  have hA : sz ≤ Az.card := by omega
  have hB : sz ≤ Bz.card := by omega
  have hrun : ∀ (Au Bv : Finset (ZMod L)),
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) →
      sz ≤ Au.card → sz ≤ Bv.card →
      (Au.filter (fun x => x + 3 ∈ Au) = ∅ ∨
        ∃ x0 ∈ Au.filter (fun x => x + 3 ∈ Au),
          ∀ x ∈ Au.filter (fun x => x + 3 ∈ Au), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3) →
      (isP2 = true → ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Au, y1 + (k1 : ZMod L) ∈ Bv → ∀ y2 ∈ Au, y2 + (k2 : ZMod L) ∈ Bv →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      (∀ x ∈ Au, x + 3 ∈ Au → ∀ y ∈ Bv, y + 3 ∈ Bv → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3)) →
      False := by
    intro Au Bv h4A h4B hAc hBc hH3 hn6 hc1 hc2 hnc'
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < Au.card)
    let As := Au.image (fun x => x - a0)
    let Bs := Bv.image (fun y => y - a0)
    have h0As : (0 : ZMod L) ∈ As := Finset.mem_image.mpr ⟨a0, ha0, sub_self a0⟩
    have hAsc : As.card = Au.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hBsc : Bs.card = Bv.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hAs4 : ∀ x ∈ As, x + 4 ∉ As := fun x hx h4 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
      exact h4A a ha (by convert hb using 1; linear_combination -hbe)
    have hBs4 : ∀ y ∈ Bs, y + 4 ∉ Bs := fun y hy h4 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
      exact h4B a ha (by convert hb using 1; linear_combination -hbe)
    have hH3s : As.filter (fun x => x + 3 ∈ As) = ∅ ∨
        ∃ x0 ∈ As.filter (fun x => x + 3 ∈ As),
          ∀ x ∈ As.filter (fun x => x + 3 ∈ As), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3 := by
      rcases hH3 with hemp | ⟨x0, hx0, hx0a⟩
      · left; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hx1 := (Finset.mem_filter.mp hx).1; have hx2 := (Finset.mem_filter.mp hx).2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx2
        have hmem : a ∈ Au.filter (fun z => z + 3 ∈ Au) :=
          Finset.mem_filter.mpr ⟨ha, by convert hb using 1; linear_combination -hbe⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      · right; refine ⟨x0 - a0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x0, (Finset.mem_filter.mp hx0).1, rfl⟩,
          Finset.mem_image.mpr ⟨x0 + 3, (Finset.mem_filter.mp hx0).2, by ring⟩⟩, ?_⟩
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
        obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
        have hmem : a ∈ Au.filter (fun z => z + 3 ∈ Au) :=
          Finset.mem_filter.mpr ⟨ha, by convert hb using 1; linear_combination -hbe⟩
        rcases hx0a a hmem with rfl | rfl | rfl
        · left; rfl
        · right; left; ring
        · right; right; ring
    have hn6s : isP2 = true → ∀ y ∈ Bs, y + 6 ∉ As ∧ y - 6 ∉ As := fun hp y hy => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have h6 := hn6 hp b hb
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
        exact h6.1 (by convert ha using 1; linear_combination -hae)
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
        exact h6.2 (by convert ha using 1; linear_combination -hae)
    have hcrS1 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bs, y1 + (k1 : ZMod L) ∈ As → ∀ y2 ∈ Bs, y2 + (k2 : ZMod L) ∈ As →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
      intro k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A hw
      obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hy2
      obtain ⟨a1, ha1, h1e⟩ := Finset.mem_image.mp hy1A; obtain ⟨a2, ha2, h2e⟩ := Finset.mem_image.mp hy2A
      rw [show b2 - a0 - (b1 - a0) = b2 - b1 by ring] at hw
      exact hc1 k1 k2 hk1 hk2 hks b1 hb1 (by convert ha1 using 1; linear_combination -h1e)
        b2 hb2 (by convert ha2 using 1; linear_combination -h2e) hw
    have hcrS2 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ As, y1 + (k1 : ZMod L) ∈ Bs → ∀ y2 ∈ As, y2 + (k2 : ZMod L) ∈ Bs →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
      intro k1 k2 hk1 hk2 hks y1 hy1 hy1B y2 hy2 hy2B hw
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hy2
      obtain ⟨b1, hb1, h1e⟩ := Finset.mem_image.mp hy1B; obtain ⟨b2, hb2, h2e⟩ := Finset.mem_image.mp hy2B
      rw [show a2 - a0 - (a1 - a0) = a2 - a1 by ring] at hw
      exact hc2 k1 k2 hk1 hk2 hks a1 ha1 (by convert hb1 using 1; linear_combination -h1e)
        a2 ha2 (by convert hb2 using 1; linear_combination -h2e) hw
    have hncs : ∀ x ∈ As, x + 3 ∈ As → ∀ y ∈ Bs, y + 3 ∈ Bs → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3) := by
      intro x hx hx3 y hy hy3 hw
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨a2, ha2, ha2e⟩ := Finset.mem_image.mp hx3
      obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b2, hb2, hb2e⟩ := Finset.mem_image.mp hy3
      rw [show b1 - a0 - (a1 - a0) = b1 - a1 by ring] at hw
      exact hnc' a1 ha1 (by convert ha2 using 1; linear_combination -ha2e)
        b1 hb1 (by convert hb2 using 1; linear_combination -hb2e) hw
    exact btSmallA4_sound hL inv4 h4inv sz isP2 As Bs h0As hAs4 hBs4 (by omega) (by omega)
      hH3s hn6s hcrS1 hcrS2 hncs hbt
  have hnc_sym : ∀ x ∈ Bz, x + 3 ∈ Bz → ∀ y ∈ Az, y + 3 ∈ Az → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3) := by
    intro x hx hx3 y hy hy3 ⟨hlo, hhi⟩
    have hlt := ZMod.val_lt (y - x); have hlt2 := ZMod.val_lt (x - y)
    have hxy : (x - y).val = L - (y - x).val := by
      have hv : ((x - y).val + (y - x).val) % L = 0 := by rw [← ZMod.val_add, show (x - y) + (y - x) = 0 by ring, ZMod.val_zero]
      by_cases hltL : (x - y).val + (y - x).val < L
      · rw [Nat.mod_eq_of_lt hltL] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    exact hnc y hy hy3 x hx hx3 (by omega)
  by_cases hBemp : Bz.filter (fun y => y + 3 ∈ Bz) = ∅
  · exact hrun Bz Az hno4B hno4A hB hA (Or.inl hBemp) hno6BA hcrBA hcrAB hnc_sym
  · exact hrun Az Bz hno4A hno4B hA hB
      (h3_struct_of_nonempty_other hL Az Bz hno4A hnc (Finset.nonempty_iff_ne_empty.mpr hBemp))
      hno6AB hcrAB hcrBA hnc

/-- **Sharp `L = 13` C1 Bound:** `min(d(u, O), d(v, O)) ≤ 4`. -/
theorem thm_c1_L13 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 13 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 11 ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin 13)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 13)).filter (fun x => G.Adj v (f x))
    min A.card B.card ≤ 4 := by
  intro Afin Bfin
  rcases pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  rw [hAeq, hBeq]
  exact small_pair_dispatch (by omega) 10 (by decide) 5 (by omega) false bt13_check_full _ _
    hno4A hno4B (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hcrAB hcrBA hnc33

/-- **Sharp `L = 15` P2 Bound (`d >= 2`):** `min(d(u, O), d(v, O)) ≤ 4`. -/
theorem thm_p2_L15 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 15 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 13 ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin 15)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 15)).filter (fun x => G.Adj v (f x))
    min A.card B.card ≤ 4 := by
  intro Afin Bfin
  rcases pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  let toFin : ZMod 15 → Fin 15 := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod 15) (k : ℕ), toFin (z + (k : ZMod 15)) =
      ⟨(z.val + k) % 15, Nat.mod_lt _ (by omega)⟩ := fun z k => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hno6_dir : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → u0 ≠ w → w ≠ v0 →
      (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) → G.Adj u0 w → G.Adj w v0 →
      let Au := (Finset.univ : Finset (ZMod 15)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod 15)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au := by
    intro u0 v0 hu0 hv0 huv0 hu0w hwv0 hu0o hv0o h1w h2w Au Bv y hy
    have hv_y := (Finset.mem_filter.mp hy).2
    refine ⟨fun h6 => ?_, fun hm6 => ?_⟩
    · have hu_y6 := (Finset.mem_filter.mp h6).2
      have hadd6 : toFin (y + 6) = ⟨((toFin y).val + 6) % 15, Nat.mod_lt _ (by omega)⟩ := by simpa using htoFin_add y 6
      rw [hadd6] at hu_y6
      exact hno (p2_detour_cycle (by omega) f hmem hadj v0 w u0 hv0 hwU hu0 huv0.symm hwv0.symm hu0w.symm
        hv0o hw_out hu0o h2w.symm h1w.symm (toFin y) 6 (by omega) (by omega) hv_y hu_y6)
    · have hu_ym6 := (Finset.mem_filter.mp hm6).2
      have hadd6 : toFin y = ⟨((toFin (y - 6)).val + 6) % 15, Nat.mod_lt _ (by omega)⟩ := by
        have := htoFin_add (y - 6) 6; simp only [Nat.cast_ofNat, sub_add_cancel] at this; exact this
      rw [hadd6] at hv_y
      exact hno (p2_detour_cycle (by omega) f hmem hadj u0 w v0 hu0 hwU hv0 huv0 hu0w hwv0
        hu0o hw_out hv0o h1w h2w (toFin (y - 6)) 6 (by omega) (by omega) hu_ym6 hv_y)
  rw [hAeq, hBeq]
  exact small_pair_dispatch (by omega) 4 (by decide) 5 (by omega) true bt15_check _ _
    hno4A hno4B
    (fun _ => hno6_dir u v huU hvU huv huw hwv hu_out hv_out hadj_uw hadj_wv)
    (fun _ => hno6_dir v u hvU huU huv.symm hwv.symm huw.symm hv_out hu_out hadj_wv.symm hadj_uw.symm)
    hcrAB hcrBA hnc33

/-- **Sharp `L = 17` P2 Bound (`d >= 2`):** `min(d(u, O), d(v, O)) ≤ 5`. -/
theorem thm_p2_L17 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 17 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 15 ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin 17)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 17)).filter (fun x => G.Adj v (f x))
    min A.card B.card ≤ 5 := by
  intro Afin Bfin
  rcases pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  let toFin : ZMod 17 → Fin 17 := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod 17) (k : ℕ), toFin (z + (k : ZMod 17)) =
      ⟨(z.val + k) % 17, Nat.mod_lt _ (by omega)⟩ := fun z k => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hno6_dir : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → u0 ≠ w → w ≠ v0 →
      (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) → G.Adj u0 w → G.Adj w v0 →
      let Au := (Finset.univ : Finset (ZMod 17)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod 17)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au := by
    intro u0 v0 hu0 hv0 huv0 hu0w hwv0 hu0o hv0o h1w h2w Au Bv y hy
    have hv_y := (Finset.mem_filter.mp hy).2
    refine ⟨fun h6 => ?_, fun hm6 => ?_⟩
    · have hu_y6 := (Finset.mem_filter.mp h6).2
      have hadd6 : toFin (y + 6) = ⟨((toFin y).val + 6) % 17, Nat.mod_lt _ (by omega)⟩ := by simpa using htoFin_add y 6
      rw [hadd6] at hu_y6
      exact hno (p2_detour_cycle (by omega) f hmem hadj v0 w u0 hv0 hwU hu0 huv0.symm hwv0.symm hu0w.symm
        hv0o hw_out hu0o h2w.symm h1w.symm (toFin y) 6 (by omega) (by omega) hv_y hu_y6)
    · have hu_ym6 := (Finset.mem_filter.mp hm6).2
      have hadd6 : toFin y = ⟨((toFin (y - 6)).val + 6) % 17, Nat.mod_lt _ (by omega)⟩ := by
        have := htoFin_add (y - 6) 6; simp only [Nat.cast_ofNat, sub_add_cancel] at this; exact this
      rw [hadd6] at hv_y
      exact hno (p2_detour_cycle (by omega) f hmem hadj u0 w v0 hu0 hwU hv0 huv0 hu0w hwv0
        hu0o hw_out hv0o h1w h2w (toFin (y - 6)) 6 (by omega) (by omega) hu_ym6 hv_y)
  rw [hAeq, hBeq]
  exact small_pair_dispatch (by omega) 13 (by decide) 6 (by omega) true bt17_check _ _
    hno4A hno4B
    (fun _ => hno6_dir u v huU hvU huv huw hwv hu_out hv_out hadj_uw hadj_wv)
    (fun _ => hno6_dir v u hvU huU huv.symm hwv.symm huw.symm hv_out hu_out hadj_wv.symm hadj_uw.symm)
    hcrAB hcrBA hnc33

/-! #### 7.3 `L ∈ {21, 23, 29}`: Sharp P2 Bound (`3 * min <= L + 2`, i.e., `7, 8, 10`) -/

private def countExtraQ (L : Nat) (A : List Nat) : Nat :=
  let inU0 (z : Nat) : Bool := A.contains z || A.contains ((z + L - 3) % L)
  let inQ (z : Nat) : Bool :=
    A.contains ((z + L - 1) % L) || A.contains ((z + L - 2) % L) || A.contains ((z + L - 12) % L)
  ((List.range L).filter (fun z => !inU0 z && inQ z)).length

private def btOut12 (L minOut : Nat) : Nat → List Nat → Bool
  | 0, Aout =>
    if Aout.length < minOut then true
    else 2 <= countExtraQ L (0 :: 1 :: 2 :: 3 :: Aout)
  | rem + 1, Aout =>
    let pos := (L - 4) - (rem + 1)
    if Aout.length + ((rem + 7) / 7) * 3 < minOut then true
    else
      let okSkip := btOut12 L minOut rem Aout
      let okTake :=
        if (pos >= 3 && Aout.contains (pos - 3)) || (pos >= 4 && Aout.contains (pos - 4)) then true
        else btOut12 L minOut rem (pos :: Aout)
      okSkip && okTake

private lemma btOut12_21 : btOut12 21 4 9 [] = true := by decide
private lemma btOut12_23 : btOut12 23 5 11 [] = true := by decide
private lemma btOut12_29 : btOut12 29 7 17 [] = true := by decide

private lemma btOut12_sound {L : ℕ} [NeZero L] (hL : 21 ≤ L) (minOut : ℕ)
    (hbt : btOut12 L minOut (L - 12) [] = true)
    (A : Finset (ZMod L)) (h0123 : (0 : ZMod L) ∈ A ∧ (1 : ZMod L) ∈ A ∧ (2 : ZMod L) ∈ A ∧ (3 : ZMod L) ∈ A)
    (hAcard : 4 + minOut ≤ A.card) (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hH3only0 : ∀ x ∈ A, x + 3 ∈ A → x = 0) :
    let U0 := A ∪ A.image (fun a => a + 3)
    let Q := U0 ∪ A.image (fun a => a + 1) ∪ A.image (fun a => a + 2) ∪ A.image (fun a => a + 12)
    U0.card + 2 ≤ Q.card := by
  intro U0 Q
  let Sout : Finset ℕ := (Finset.Ico 8 (L - 4)).filter (fun i => (i : ZMod L) ∈ A)
  have hnot_in : ∀ x ∈ A, x.val < 8 ∨ L - 4 ≤ x.val → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x hx hrg
    have hxlt := ZMod.val_lt x
    have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
        x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨
        x.val = L - 4 ∨ x.val = L - 3 ∨ x.val = L - 2 ∨ x.val = L - 1 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
    · left; exact (ZMod.val_injective L) (by rw [h, ZMod.val_zero])
    · right; left; exact (ZMod.val_injective L) (by rw [h]; symm; simpa using ZMod.val_natCast_of_lt (n := L) (a := 1) (by omega))
    · right; right; left; exact (ZMod.val_injective L) (by rw [h]; symm; simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega))
    · right; right; right; exact (ZMod.val_injective L) (by rw [h]; symm; simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega))
    · exfalso; have : x = 4 := (ZMod.val_injective L) (by rw [h]; symm; simpa using ZMod.val_natCast_of_lt (n := L) (a := 4) (by omega))
      exact hno4A 0 h0123.1 (by simpa [this] using hx)
    · exfalso; have : x = 5 := (ZMod.val_injective L) (by rw [h]; symm; simpa using ZMod.val_natCast_of_lt (n := L) (a := 5) (by omega))
      exact hno4A 1 h0123.2.1 (by rw [show (1 : ZMod L) + 4 = 5 by ring]; exact this ▸ hx)
    · exfalso; have : x = 6 := (ZMod.val_injective L) (by rw [h]; symm; simpa using ZMod.val_natCast_of_lt (n := L) (a := 6) (by omega))
      exact hno4A 2 h0123.2.2.1 (by rw [show (2 : ZMod L) + 4 = 6 by ring]; exact this ▸ hx)
    · exfalso; have : x = 7 := (ZMod.val_injective L) (by rw [h]; symm; simpa using ZMod.val_natCast_of_lt (n := L) (a := 7) (by omega))
      exact hno4A 3 h0123.2.2.2 (by rw [show (3 : ZMod L) + 4 = 7 by ring]; exact this ▸ hx)
    · exfalso; have hx4 : x + 4 = 0 := by
        have h1 : x = ((L - 4 : ℕ) : ZMod L) := (ZMod.val_injective L) (by rw [h, ZMod.val_natCast_of_lt (by omega)])
        rw [h1, show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add, show L - 4 + 4 = L by omega, ZMod.natCast_self]
      exact hno4A x hx (hx4 ▸ h0123.1)
    · exfalso; have hx4 : x + 4 = 1 := by
        have h1 : x = ((L - 3 : ℕ) : ZMod L) := (ZMod.val_injective L) (by rw [h, ZMod.val_natCast_of_lt (by omega)])
        rw [h1, show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add, show L - 3 + 4 = L + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
      exact hno4A x hx (hx4 ▸ h0123.2.1)
    · exfalso; have hx4 : x + 4 = 2 := by
        have h1 : x = ((L - 2 : ℕ) : ZMod L) := (ZMod.val_injective L) (by rw [h, ZMod.val_natCast_of_lt (by omega)])
        rw [h1, show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add, show L - 2 + 4 = L + 2 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]; norm_num
      exact hno4A x hx (hx4 ▸ h0123.2.2.1)
    · exfalso; have hx4 : x + 4 = 3 := by
        have h1 : x = ((L - 1 : ℕ) : ZMod L) := (ZMod.val_injective L) (by rw [h, ZMod.val_natCast_of_lt (by omega)])
        rw [h1, show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add, show L - 1 + 4 = L + 3 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]; norm_num
      exact hno4A x hx (hx4 ▸ h0123.2.2.2)
  have hSout_card : Sout.card + 4 = A.card := by
    have hdisj : Disjoint ({0, 1, 2, 3} : Finset (ZMod L)) (Sout.image (fun i : ℕ => (i : ZMod L))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hz2
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hiS).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with h | h | h | h
      · have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      · have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt (by omega), show (1 : ZMod L).val = 1 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 1) (by omega)] at hv; omega
      · have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt (by omega), show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega)] at hv; omega
      · have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt (by omega), show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv; omega
    have hAeq : A = {0, 1, 2, 3} ∪ Sout.image (fun i : ℕ => (i : ZMod L)) := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro hz
        by_cases hrg : z.val < 8 ∨ L - 4 ≤ z.val
        · exact Or.inl (hnot_in z hz hrg)
        · right; refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simpa using hz⟩, ZMod.natCast_zmod_val z⟩
      · rintro ((rfl | rfl | rfl | rfl) | ⟨i, hiS, rfl⟩)
        · exact h0123.1
        · exact h0123.2.1
        · exact h0123.2.2.1
        · exact h0123.2.2.2
        · exact (Finset.mem_filter.mp hiS).2
    have h4c : ({0, 1, 2, 3} : Finset (ZMod L)).card = 4 := by
      have hne : ∀ a b : ℕ, a < 4 → b < 4 → a ≠ b → (a : ZMod L) ≠ (b : ZMod L) := fun a b ha hb hne hz => by
        have hv := congrArg ZMod.val hz; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; exact hne hv
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; simpa using hne 2 3 (by omega) (by omega) (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by simpa using hne 1 2 (by omega) (by omega) (by omega), by simpa using hne 1 3 (by omega) (by omega) (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by simpa using hne 0 1 (by omega) (by omega) (by omega), by simpa using hne 0 2 (by omega) (by omega) (by omega), by simpa using hne 0 3 (by omega) (by omega) (by omega)⟩
    have himg : (Sout.image (fun i : ℕ => (i : ZMod L))).card = Sout.card := by
      refine Finset.card_image_of_injOn (fun a ha b hb h => ?_)
      have ha' := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
      have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    rw [hAeq, Finset.card_union_of_disjoint hdisj, h4c, himg]; omega
  have hS3 : ∀ x ∈ Sout, x + 3 ∉ Sout := by
    intro x hx h3
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp h3).2
    have hx0 := hH3only0 _ h1 (by simpa [Nat.cast_add] using h2)
    have hxlt := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    have hv := congrArg ZMod.val hx0; rw [ZMod.val_natCast_of_lt (by omega)] at hv; simp at hv; omega
  have hS4 : ∀ x ∈ Sout, x + 4 ∉ Sout := by
    intro x hx h4
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp h4).2
    exact hno4A _ h1 (by simpa [Nat.cast_add] using h2)
  have hmain : ∀ (rem : ℕ) (LA : List ℕ), rem ≤ L - 12 → LA.Nodup →
      (∀ x, x ∈ LA ↔ x ∈ Sout ∧ x < (L - 4) - rem) →
      btOut12 L minOut rem LA = true → U0.card + 2 ≤ Q.card := by
    intro rem; induction rem with
    | zero =>
      intro LA _ hnd hmem hbt'
      have hlen : LA.length = Sout.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext x; rw [List.mem_toFinset, hmem]
        exact ⟨fun h => h.1, fun h => ⟨h, (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2⟩⟩
      simp only [btOut12, show ¬ (LA.length < minOut) by omega, ↓reduceIte, decide_eq_true_eq] at hbt'
      let fullA := 0 :: 1 :: 2 :: 3 :: LA
      have hfull_iff : ∀ z < L, z ∈ fullA ↔ (z : ZMod L) ∈ A := by
        intro z hz
        simp only [fullA, List.mem_cons, hmem]
        constructor
        · rintro (rfl | rfl | rfl | rfl | ⟨hzS, _⟩)
          · simpa using h0123.1
          · simpa using h0123.2.1
          · simpa using h0123.2.2.1
          · simpa using h0123.2.2.2
          · exact (Finset.mem_filter.mp hzS).2
        · intro hzA
          by_cases hrg : z < 8 ∨ L - 4 ≤ z
          · have h1 := hnot_in (z : ZMod L) hzA (by rwa [ZMod.val_natCast_of_lt hz])
            rcases h1 with h | h | h | h
            · left; have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt hz, ZMod.val_zero] at hv
            · right; left; have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt hz, show (1 : ZMod L).val = 1 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 1) (by omega)] at hv
            · right; right; left; have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt hz, show (2 : ZMod L).val = 2 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 2) (by omega)] at hv
            · right; right; right; left; have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt hz, show (3 : ZMod L).val = 3 from by simpa using ZMod.val_natCast_of_lt (n := L) (a := 3) (by omega)] at hv
          · right; right; right; right
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hzA⟩, by omega⟩
      -- Every element counted by countExtraQ lies in Q \ U0!
      let extraL := (List.range L).filter (fun z =>
        !(fullA.contains z || fullA.contains ((z + L - 3) % L)) &&
        (fullA.contains ((z + L - 1) % L) || fullA.contains ((z + L - 2) % L) || fullA.contains ((z + L - 12) % L)))
      have hex_nd : extraL.Nodup := List.Nodup.filter _ List.nodup_range
      have hU0_sub : U0 ⊆ Q := by
        intro z hz; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
      have hcard_ex : 2 ≤ (Q \ U0).card := by
        calc 2 ≤ extraL.length := hbt'
          _ = extraL.toFinset.card := (List.toFinset_card_of_nodup hex_nd).symm
          _ ≤ (Q \ U0).card := by
            refine Finset.card_le_card_of_injOn (fun z => (z : ZMod L)) ?_ ?_
            · intro z hz
              have hzf := List.mem_filter.mp (List.mem_toFinset.mp hz)
              have hzL : z < L := List.mem_range.mp hzf.1
              have hcond := hzf.2
              rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.or_eq_true, Bool.or_eq_true] at hcond
              simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hcond
              have hsub_cast : ∀ k : ℕ, k ≤ 12 → (((z + L - k) % L : ℕ) : ZMod L) = (z : ZMod L) - (k : ZMod L) := fun k hk => by
                rw [ZMod.natCast_mod]
                have h1' : (((z + L - k : ℕ) : ZMod L)) + (k : ZMod L) = (z : ZMod L) := by
                  rw [← Nat.cast_add, show z + L - k + k = z + L by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
                linear_combination h1'
              refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
              · rcases hcond.2 with (h1 | h2) | h12
                · have ha := (hfull_iff _ (Nat.mod_lt _ (by omega))).mp h1
                  rw [hsub_cast 1 (by omega)] at ha
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨(z : ZMod L) - 1, by simpa using ha, by ring⟩)))
                · have ha := (hfull_iff _ (Nat.mod_lt _ (by omega))).mp h2
                  rw [hsub_cast 2 (by omega)] at ha
                  exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨(z : ZMod L) - 2, by simpa using ha, by ring⟩))
                · have ha := (hfull_iff _ (Nat.mod_lt _ (by omega))).mp h12
                  rw [hsub_cast 12 (by omega)] at ha
                  exact Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨(z : ZMod L) - 12, by simpa using ha, by ring⟩)
              · intro hmemU
                rcases Finset.mem_union.mp hmemU with hA | hA3
                · exact hcond.1.1 ((hfull_iff z hzL).mpr hA)
                · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hA3
                  have ha' : (z : ZMod L) - ((3 : ℕ) : ZMod L) ∈ A := by convert ha using 1; norm_num; linear_combination -hae
                  rw [← hsub_cast 3 (by omega)] at ha'
                  exact hcond.1.2 ((hfull_iff _ (Nat.mod_lt _ (by omega))).mpr ha')
            · intro a ha b hb h
              have ha' := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
              have hb' := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
              have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
      have hsdiff := Finset.card_sdiff_add_card_eq_card hU0_sub
      omega
    | succ rem ih =>
      intro LA hrem hnd hmem hbt'
      let pos := (L - 4) - (rem + 1)
      have hlen_lt : LA.length = (Sout.filter (fun x => x < pos)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext x; rw [List.mem_toFinset, Finset.mem_filter, hmem]
      have hrem_card : (Sout.filter (fun x => ¬ x < pos)).card ≤ ((rem + 7) / 7) * 3 := by
        have h1 := card_no34_interval_le (Sout.filter (fun x => ¬ x < pos)) pos (rem + 1)
          (fun x hx => by
            have := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have := (Finset.mem_filter.mp hx).2; omega)
          (fun x hx h3 => hS3 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h3).1)
          (fun x hx h4 => hS4 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h4).1)
        simpa only [show rem + 1 + 6 = rem + 7 by omega] using h1
      have hsplit := Finset.card_filter_add_card_filter_not (s := Sout) (p := fun x => x < pos)
      have hnot_pr : ¬ (LA.length + ((rem + 7) / 7) * 3 < minOut) := by omega
      simp only [btOut12, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt'
      by_cases hpos : pos ∈ Sout
      · have hnot34 : ((pos >= 3 && LA.contains (pos - 3)) || (pos >= 4 && LA.contains (pos - 4))) = false := by
          rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
          simp only [Bool.eq_false_iff, ne_eq, decide_eq_true_eq, List.contains_iff_mem]
          constructor
          · by_cases h3 : pos ≥ 3
            · right; intro hm; exact hS3 (pos - 3) ((hmem _).mp hm).1 (by rwa [show pos - 3 + 3 = pos by omega])
            · exact Or.inl h3
          · by_cases h4 : pos ≥ 4
            · right; intro hm; exact hS4 (pos - 4) ((hmem _).mp hm).1 (by rwa [show pos - 4 + 4 = pos by omega])
            · exact Or.inl h4
        have hbt2 := hbt'.2
        change (if (pos >= 3 && LA.contains (pos - 3)) || (pos >= 4 && LA.contains (pos - 4)) then true
          else btOut12 L minOut rem (pos :: LA)) = true at hbt2
        simp only [hnot34, Bool.false_eq_true, ↓reduceIte] at hbt2
        have hnot_in : pos ∉ LA := fun hm => by have := ((hmem pos).mp hm).2; omega
        exact ih (pos :: LA) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun x => by
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | ⟨hxS, hxl⟩); exact ⟨hpos, by omega⟩; exact ⟨hxS, by omega⟩
            · rintro ⟨hxS, hxl⟩
              by_cases hxp : x = pos; exact Or.inl hxp; exact Or.inr ⟨hxS, by omega⟩) hbt2
      · exact ih LA (by omega) hnd
          (fun x => by
            rw [hmem]; constructor
            · rintro ⟨hxS, hxl⟩; exact ⟨hxS, by omega⟩
            · rintro ⟨hxS, hxl⟩
              refine ⟨hxS, ?_⟩
              by_contra hge; have : pos = x := (by omega); exact hpos (this ▸ hxS)) hbt'.1
  exact hmain (L - 12) [] (le_refl _) (by simp)
    (fun x => by
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hxS; have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hxS).1).1; omega) hbt

/-- Strong `P5` expansion (`2 * |A| + 1 <= |P5|`) for `L ∈ {21, 23, 29}` when `L + 3 <= 3 * |A|`. -/
private lemma p2_shift_expansion_ge_plus1_21_23_29 {L : ℕ} [NeZero L]
    (hL_cases : L = 21 ∨ L = 23 ∨ L = 29)
    (A : Finset (ZMod L)) (hbig : L + 3 ≤ 3 * A.card) (hno4A : ∀ x ∈ A, x + 4 ∉ A)
    (hH3 : A.filter (fun x => x + 3 ∈ A) = ∅ ∨
      ∃ x0 ∈ A.filter (fun x => x + 3 ∈ A),
        ∀ x ∈ A.filter (fun x => x + 3 ∈ A), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3)
    (s1 s2 : ℕ) (hs1 : s1 = 1 ∨ s1 = 5) (hs2 : s2 = 2 ∨ s2 = 4) :
    let P5 := A.image (fun a => a - (s1 : ZMod L)) ∪ A.image (fun a => a - (s2 : ZMod L)) ∪
              A.image (fun a => a - 3) ∪ A.image (fun a => a - 6) ∪ A.image (fun a => a + 6)
    2 * A.card + 1 ≤ P5.card := by
  intro P5
  have hL : 21 ≤ L := by omega
  let Q := P5.image (fun z => z + 6)
  have hQcard : Q.card = P5.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hA0 : A ⊆ Q := fun a ha => Finset.mem_image.mpr ⟨a - 6,
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)), by ring⟩
  have hA3 : A.image (fun a => a + 3) ⊆ Q := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨a - 3,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))), by ring⟩
  have hA12 : A.image (fun a => a + 12) ⊆ Q := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨a + 6, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩), by ring⟩
  have hAq : ∀ q : ℕ, (q = 6 - s1 ∨ q = 6 - s2) → ∀ a ∈ A, a + (q : ZMod L) ∈ Q := by
    intro q hq a ha
    rcases hq with rfl | rfl
    · refine Finset.mem_image.mpr ⟨a - (s1 : ZMod L),
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))), ?_⟩
      rcases hs1 with rfl | rfl <;> norm_num <;> ring
    · refine Finset.mem_image.mpr ⟨a - (s2 : ZMod L),
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))), ?_⟩
      rcases hs2 with rfl | rfl <;> norm_num <;> ring
  let H3 := A.filter (fun x => x + 3 ∈ A)
  let U0 := A ∪ A.image (fun a => a + 3)
  have hU0_sub : U0 ⊆ Q := Finset.union_subset hA0 hA3
  have hU0_card : U0.card + H3.card = 2 * A.card := by
    have h1 := Finset.card_union_add_card_inter A (A.image (fun a => a + 3))
    have h2 : (A.image (fun a => a + 3)).card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have h3 : (A ∩ A.image (fun a => a + 3)).card = H3.card := by
      refine Finset.card_bij (fun z _ => z - 3) ?_ (fun _ _ _ _ h => by linear_combination h) ?_
      · intro z hz; rw [Finset.mem_inter] at hz; obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hz.2
        rw [show z - 3 = a by linear_combination hae.symm]; exact Finset.mem_filter.mpr ⟨ha, hae.symm ▸ hz.1⟩
      · intro x hx; have hxf := Finset.mem_filter.mp hx
        exact ⟨x + 3, Finset.mem_inter.mpr ⟨hxf.2, Finset.mem_image.mpr ⟨x, hxf.1, rfl⟩⟩, by ring⟩
    dsimp only [U0]; rw [h2, h3] at h1; omega
  have hnotU0 : ∀ z : ZMod L, z ∉ A → z - 3 ∉ A → z ∉ U0 := by
    intro z hz1 hz2 hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact hz1 h
    · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h
      exact hz2 (by convert ha using 1; linear_combination -hae)
  have hdistinct_nat : ∀ a b : ℕ, a < L → b < L → a ≠ b → ∀ x : ZMod L, x + (a : ZMod L) ≠ x + (b : ZMod L) := by
    intro a b ha hb hne x heq
    have h1 : (a : ZMod L) = (b : ZMod L) := add_left_cancel heq
    have hv := congrArg ZMod.val h1; rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv; exact hne hv
  -- Helper: from k distinct elements in Q \ U0, conclude U0.card + k <= Q.card
  have hadd1 : ∀ z1 : ZMod L, z1 ∈ Q → z1 ∉ U0 → U0.card + 1 ≤ Q.card := fun z1 h1 hn1 => by
    have hss : insert z1 U0 ⊆ Q := Finset.insert_subset_iff.mpr ⟨h1, hU0_sub⟩
    have hc := Finset.card_le_card hss; rw [Finset.card_insert_of_notMem hn1] at hc; exact hc
  have hadd2 : ∀ z1 z2 : ZMod L, z1 ≠ z2 → z1 ∈ Q → z1 ∉ U0 → z2 ∈ Q → z2 ∉ U0 → U0.card + 2 ≤ Q.card :=
    fun z1 z2 hne h1 hn1 h2 hn2 => by
      have hss : insert z1 (insert z2 U0) ⊆ Q := Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, hU0_sub⟩⟩
      have hc := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem (by simp [hne, hn1]), Finset.card_insert_of_notMem hn2] at hc; omega
  have hadd3 : ∀ z1 z2 z3 : ZMod L, z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
      z1 ∈ Q → z1 ∉ U0 → z2 ∈ Q → z2 ∉ U0 → z3 ∈ Q → z3 ∉ U0 → U0.card + 3 ≤ Q.card :=
    fun z1 z2 z3 h12 h13 h23 h1 hn1 h2 hn2 h3 hn3 => by
      have hss : insert z1 (insert z2 (insert z3 U0)) ⊆ Q :=
        Finset.insert_subset_iff.mpr ⟨h1, Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr ⟨h3, hU0_sub⟩⟩⟩
      have hc := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, hn1]),
          Finset.card_insert_of_notMem (by simp [h23, hn2]),
          Finset.card_insert_of_notMem hn3] at hc; omega
  -- Existence of a run end in any nonempty A (since A != univ by no4A)
  have hex_end : ∀ (S : Finset (ZMod L)), S.Nonempty → (∀ x ∈ S, x + 4 ∉ S) → ∃ a ∈ S, a + 1 ∉ S := by
    intro S hSne hS4
    by_contra hall; push Not at hall
    obtain ⟨a, ha⟩ := hSne
    have h1 := hall a ha; have h2 := hall (a + 1) h1; have h3 := hall (a + 1 + 1) h2; have h4 := hall (a + 1 + 1 + 1) h3
    exact hS4 a ha (by convert h4 using 1; ring)
  rcases hH3 with hE | ⟨x0, hx0, hx0_all⟩
  · -- Case 1: H3 = ∅ (need 1 witness in Q \ U0!)
    have hH3c : H3.card = 0 := by rw [show H3 = ∅ from hE, Finset.card_empty]
    have hno3 : ∀ x ∈ A, x + 3 ∉ A := fun x hx h3 => by
      have hm : x ∈ H3 := Finset.mem_filter.mpr ⟨hx, h3⟩
      rw [show H3 = ∅ from hE] at hm; exact Finset.notMem_empty _ hm
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    suffices h1 : U0.card + 1 ≤ Q.card by omega
    by_cases hs2_2 : s2 = 2
    · obtain ⟨a, ha, ha1⟩ := hex_end A hAne hno4A
      exact hadd1 (a + 4) (hAq 4 (Or.inr (by omega)) a ha)
        (hnotU0 _ (hno4A a ha) (by convert ha1 using 1; ring))
    · have hs2_4 : s2 = 4 := by omega
      -- Q has +2 (from s2=4) and +(6-s1) ∈ {1, 5} and +12!
      by_cases hex_gap2 : ∃ a ∈ A, a + 1 ∉ A ∧ a + 2 ∈ A
      · obtain ⟨a, ha, ha1, ha2⟩ := hex_gap2
        exact hadd1 (a + 4) (by convert hAq 2 (Or.inr (by omega)) (a + 2) ha2 using 1; norm_num; ring)
          (hnotU0 _ (hno4A a ha) (by convert ha1 using 1; ring))
      · push Not at hex_gap2
        by_cases hex_short : ∃ a ∈ A, a + 1 ∉ A ∧ a - 1 ∉ A
        · obtain ⟨a, ha, ha1, ham1⟩ := hex_short
          exact hadd1 (a + 2) (hAq 2 (Or.inr (by omega)) a ha)
            (hnotU0 _ (hex_gap2 a ha ha1) (by convert ham1 using 1; ring))
        · push Not at hex_short
          by_cases hs1_1 : s1 = 1
          · obtain ⟨a, ha, ha1⟩ := hex_end A hAne hno4A
            have ham1 : a - 1 ∈ A := hex_short a ha ha1
            exact hadd1 (a + 4) (by convert hAq 5 (Or.inl (by omega)) (a - 1) ham1 using 1; norm_num; ring)
              (hnotU0 _ (hno4A a ha) (by convert ha1 using 1; ring))
          · have hs1_5 : s1 = 5 := by omega
            -- Q has +1, +2, +12! If any run end has a - 2 ∉ A, then a + 1 ∈ Q \ U0!
            by_cases hex_len2 : ∃ a ∈ A, a + 1 ∉ A ∧ a - 2 ∉ A
            · obtain ⟨a, ha, ha1, ham2⟩ := hex_len2
              exact hadd1 (a + 1) (by convert hAq 1 (Or.inl (by omega)) a ha using 1; norm_num)
                (hnotU0 _ ha1 (by convert ham2 using 1; ring))
            · push Not at hex_len2
              -- Every run end a ∈ R has {a-2, a-1, a} ⊆ A and a+1, a+2, a+3, a+4 ∉ A!
              -- Check if any a ∈ R has a + 5 ∈ A or a + 6 ∈ A:
              by_cases hex5 : ∃ a ∈ A, a + 1 ∉ A ∧ a + 5 ∈ A
              · obtain ⟨a, ha, ha1, ha5⟩ := hex5
                have ham1 : a - 1 ∈ A := hex_short a ha ha1
                have ha8n : a + 8 ∉ A := fun h => hno3 (a + 5) ha5 (by convert h using 1; ring)
                have ha11n : a + 11 ∉ A := by
                  -- Since a+5 ∈ A and a+4 ∉ A, a+5 starts a run of length 3, so a+7 ∈ A!
                  have ha4n : a + 4 ∉ A := hno4A a ha
                  have ha6 : a + 6 ∈ A := by
                    by_contra h6; exact ha4n (by convert hex_short (a + 5) ha5 (by convert h6 using 1; ring) using 1; ring)
                  have ha7 : a + 7 ∈ A := by
                    by_contra h7; exact ha4n (by convert hex_len2 (a + 6) ha6 (by convert h7 using 1; ring) using 1; ring)
                  exact fun h => hno4A (a + 7) ha7 (by convert h using 1; ring)
                exact hadd1 (a + 11) (hA12 (Finset.mem_image.mpr ⟨a - 1, ham1, by ring⟩))
                  (hnotU0 _ ha11n (by convert ha8n using 1; ring))
              · push Not at hex5
                by_cases hex6 : ∃ a ∈ A, a + 1 ∉ A ∧ a + 6 ∈ A
                · obtain ⟨a, ha, ha1, ha6⟩ := hex6
                  have ha5n : a + 5 ∉ A := hex5 a ha ha1
                  have ha7 : a + 7 ∈ A := by
                    by_contra h7; exact ha5n (by convert hex_short (a + 6) ha6 (by convert h7 using 1; ring) using 1; ring)
                  have ha8 : a + 8 ∈ A := by
                    by_contra h8; exact ha5n (by convert hex_len2 (a + 7) ha7 (by convert h8 using 1; ring) using 1; ring)
                  have ha9n : a + 9 ∉ A := fun h => hno3 (a + 6) ha6 (by convert h using 1; ring)
                  have ha12n : a + 12 ∉ A := fun h => hno4A (a + 8) ha8 (by convert h using 1; ring)
                  exact hadd1 (a + 12) (hA12 (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
                    (hnotU0 _ ha12n (by convert ha9n using 1; ring))
                · push Not at hex6
                  -- Every run end a ∈ R has {a-2, a-1, a} ⊆ A and {a+1..a+6} ∩ A = ∅!
                  -- Hence A = ⋃_{a ∈ R} {a-2, a-1, a} (|A| = 3*|R|) and ⋃_{a ∈ R} {a-2..a+6} has size 9*|R| <= L!
                  exfalso
                  let R := A.filter (fun a => a + 1 ∉ A)
                  have hR_gap : ∀ a ∈ R, ∀ t : ℕ, 1 ≤ t → t ≤ 6 → a + (t : ZMod L) ∉ A := by
                    intro a ha t ht1 ht6
                    have haA := (Finset.mem_filter.mp ha).1; have ha1 := (Finset.mem_filter.mp ha).2
                    interval_cases t
                    · simpa using ha1
                    · simpa using hex_gap2 a haA ha1
                    · simpa using hno3 a haA
                    · simpa using hno4A a haA
                    · simpa using hex5 a haA ha1
                    · simpa using hex6 a haA ha1
                  -- Map each x ∈ A to its run end in R (either x, x+1, or x+2)
                  have hA_le3R : A.card ≤ 3 * R.card := by
                    have hsub : A ⊆ R ∪ R.image (fun a => a - 1) ∪ R.image (fun a => a - 2) := by
                      intro x hx
                      by_cases h1 : x + 1 ∈ A
                      · by_cases h2 : x + 2 ∈ A
                        · have h3 : x + 3 ∉ A := hno3 x hx
                          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + 2,
                            Finset.mem_filter.mpr ⟨h2, by convert h3 using 1; ring⟩, by ring⟩)
                        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + 1,
                            Finset.mem_filter.mpr ⟨h1, by convert h2 using 1; ring⟩, by ring⟩))
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩))
                    have hc1 := Finset.card_le_card hsub
                    have hc2 := Finset.card_union_le (R ∪ R.image (fun a => a - 1)) (R.image (fun a => a - 2))
                    have hc3 := Finset.card_union_le R (R.image (fun a => a - 1))
                    have hi1 : (R.image (fun a => a - 1)).card = R.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
                    have hi2 : (R.image (fun a => a - 2)).card = R.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
                    omega
                  -- Map (a, t) ∈ R × Fin 9 to a + (t : ZMod L) - 2: injective!
                  have h9R_leL : 9 * R.card ≤ L := by
                    let fn : ZMod L × Fin 9 → ZMod L := fun p => p.1 + (p.2.val : ZMod L) - 2
                    let S9 : Finset (ZMod L × Fin 9) := R ×ˢ (Finset.univ : Finset (Fin 9))
                    have hinj : Set.InjOn fn (S9 : Set (ZMod L × Fin 9)) := by
                      intro p hp q hq heq
                      simp only [S9, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hp hq
                      dsimp only [fn] at heq
                      by_cases hpq : p.1 = q.1
                      · rw [hpq] at heq
                        have hv : (p.2.val : ZMod L) = (q.2.val : ZMod L) := by linear_combination heq
                        have hval := congrArg ZMod.val hv
                        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
                        exact Prod.ext hpq (Fin.ext hval)
                      · exfalso
                        -- If p.2.val < q.2.val, then p.1 = q.1 + (q.2 - p.2), where 1 <= q.2 - p.2 <= 8!
                        -- Even simpler: p.1 - q.1 = q.2 - p.2 ∈ {-8..-1, 1..8}
                        have hnot_1_8 : ∀ a ∈ R, ∀ b ∈ R, ∀ d : ℕ, 1 ≤ d → d ≤ 8 → b ≠ a + (d : ZMod L) := by
                          intro a ha b hb d hd1 hd8 hba
                          have hbA := (Finset.mem_filter.mp hb).1; have hb1 := (Finset.mem_filter.mp hb).2
                          by_cases hd6 : d ≤ 6
                          · exact hR_gap a ha d hd1 hd6 (hba ▸ hbA)
                          · have hbm2 : b - 2 ∈ A := hex_len2 b hbA hb1
                            have hbm2_eq : b - 2 = a + ((d - 2 : ℕ) : ZMod L) := by
                              rw [hba, show (d : ZMod L) = ((d - 2 : ℕ) : ZMod L) + 2 by
                                rw [show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add, show d - 2 + 2 = d by omega]]
                              ring
                            exact hR_gap a ha (d - 2) (by omega) (by omega) (hbm2_eq ▸ hbm2)
                        by_cases hlt : p.2.val < q.2.val
                        · refine hnot_1_8 q.1 hq p.1 hp (q.2.val - p.2.val) (by omega) (by omega) ?_
                          have h1 : (q.2.val : ZMod L) = (p.2.val : ZMod L) + ((q.2.val - p.2.val : ℕ) : ZMod L) := by
                            rw [← Nat.cast_add, show p.2.val + (q.2.val - p.2.val) = q.2.val by omega]
                          linear_combination heq + h1
                        · by_cases hgt : q.2.val < p.2.val
                          · refine hnot_1_8 p.1 hp q.1 hq (p.2.val - q.2.val) (by omega) (by omega) ?_
                            have h1 : (p.2.val : ZMod L) = (q.2.val : ZMod L) + ((p.2.val - q.2.val : ℕ) : ZMod L) := by
                              rw [← Nat.cast_add, show q.2.val + (p.2.val - q.2.val) = p.2.val by omega]
                            linear_combination -heq + h1
                          · have heqv : p.2.val = q.2.val := by omega
                            rw [heqv] at heq; exact hpq (by linear_combination heq)
                    have hle := Finset.card_le_card_of_injOn fn (s := S9) (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
                    dsimp only [S9] at hle
                    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin, ZMod.card] at hle
                    omega
                  omega
  · -- Case 2: H3 ≠ ∅!
    have hx0A : x0 ∈ A := (Finset.mem_filter.mp hx0).1
    have hx0_3A : x0 + 3 ∈ A := (Finset.mem_filter.mp hx0).2
    have hnot_both : ¬ (x0 + 2 ∈ H3 ∧ x0 + 3 ∈ H3) := by
      intro ⟨h2, h3⟩
      exact hno4A (x0 + 2) (Finset.mem_filter.mp h2).1 (by convert (Finset.mem_filter.mp h3).2 using 1; ring)
    by_cases h2 : x0 + 2 ∈ H3
    · -- Subcase 2a: H3 = {x0, x0 + 2}, |H3| = 2, need 3 witnesses in Q \ U0!
      have hH3_le2 : H3.card ≤ 2 := by
        have hsub : H3 ⊆ {x0, x0 + 2} := by
          intro x hx; rcases hx0_all x hx with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd ⟨h2, hx⟩ hnot_both
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have ha2 : x0 + 2 ∈ A := (Finset.mem_filter.mp h2).1
      have ha5 : x0 + 5 ∈ A := by convert (Finset.mem_filter.mp h2).2 using 1; ring
      have hn1 : x0 + 1 ∉ A := fun h => hno4A (x0 + 1) h (by convert ha5 using 1; ring)
      have hn4 : x0 + 4 ∉ A := hno4A x0 hx0A
      have hn6 : x0 + 6 ∉ A := fun h => hno4A (x0 + 2) ha2 (by convert h using 1; ring)
      have hn7 : x0 + 7 ∉ A := fun h => hno4A (x0 + 3) hx0_3A (by convert h using 1; ring)
      have hn9 : x0 + 9 ∉ A := fun h => hno4A (x0 + 5) ha5 (by convert h using 1; ring)
      have hnm2 : x0 - 2 ∉ A := fun h => hno4A (x0 - 2) h (by convert ha2 using 1; ring)
      have hn8 : x0 + 8 ∉ A := fun h => by
        rcases hx0_all (x0 + 5) (Finset.mem_filter.mpr ⟨ha5, by convert h using 1; ring⟩) with heq | heq | heq
        · exact hdistinct_nat 5 0 (by omega) (by omega) (by omega) x0 (by simpa using heq)
        · exact hdistinct_nat 5 2 (by omega) (by omega) (by omega) x0 (by simpa using heq)
        · exact hdistinct_nat 5 3 (by omega) (by omega) (by omega) x0 (by simpa using heq)
      have hU_1 : x0 + 1 ∉ U0 := hnotU0 _ hn1 (by convert hnm2 using 1; ring)
      have hU_4 : x0 + 4 ∉ U0 := hnotU0 _ hn4 (by convert hn1 using 1; ring)
      have hU_7 : x0 + 7 ∉ U0 := hnotU0 _ hn7 (by convert hn4 using 1; ring)
      have hU_9 : x0 + 9 ∉ U0 := hnotU0 _ hn9 (by convert hn6 using 1; ring)
      suffices h3w : U0.card + 3 ≤ Q.card by omega
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · -- q1 = 5, q2 = 4: {4, 7, 9}
        exact hadd3 (x0 + 4) (x0 + 7) (x0 + 9)
          (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
          (hdistinct_nat 4 9 (by omega) (by omega) (by omega) x0)
          (hdistinct_nat 7 9 (by omega) (by omega) (by omega) x0)
          (hAq 4 (Or.inr rfl) x0 hx0A) hU_4
          (by convert hAq 5 (Or.inl rfl) (x0 + 2) ha2 using 1; norm_num; ring) hU_7
          (by convert hAq 4 (Or.inr rfl) (x0 + 5) ha5 using 1; norm_num; ring) hU_9
      · -- q1 = 5, q2 = 2: {4, 7} + one of {10, 12, 14, 16}!
        have hQ4 : x0 + 4 ∈ Q := by convert hAq 2 (Or.inr rfl) (x0 + 2) ha2 using 1; norm_num; ring
        have hQ7 : x0 + 7 ∈ Q := by convert hAq 5 (Or.inl rfl) (x0 + 2) ha2 using 1; norm_num; ring
        have h47 : x0 + 4 ≠ x0 + 7 := hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0
        by_cases ha10 : x0 + 10 ∈ A
        · have hn13 : x0 + 13 ∉ A := fun h => by
            rcases hx0_all (x0 + 10) (Finset.mem_filter.mpr ⟨ha10, by convert h using 1; ring⟩) with heq | heq | heq
            · exact hdistinct_nat 10 0 (by omega) (by omega) (by omega) x0 (by simpa using heq)
            · exact hdistinct_nat 10 2 (by omega) (by omega) (by omega) x0 (by simpa using heq)
            · exact hdistinct_nat 10 3 (by omega) (by omega) (by omega) x0 (by simpa using heq)
          have hn14 : x0 + 14 ∉ A := fun h => hno4A (x0 + 10) ha10 (by convert h using 1; ring)
          by_cases ha12 : x0 + 12 ∈ A
          · have hn16 : x0 + 16 ∉ A := fun h => hno4A (x0 + 12) ha12 (by convert h using 1; ring)
            by_cases ha11 : x0 + 11 ∈ A
            · exact hadd3 (x0 + 4) (x0 + 7) (x0 + 16) h47
                (hdistinct_nat 4 16 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 7 16 (by omega) (by omega) (by omega) x0)
                hQ4 hU_4 hQ7 hU_7
                (by convert hAq 5 (Or.inl rfl) (x0 + 11) ha11 using 1; norm_num; ring)
                (hnotU0 _ hn16 (by convert hn13 using 1; ring))
            · exact hadd3 (x0 + 4) (x0 + 7) (x0 + 14) h47
                (hdistinct_nat 4 14 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 7 14 (by omega) (by omega) (by omega) x0)
                hQ4 hU_4 hQ7 hU_7
                (by convert hAq 2 (Or.inr rfl) (x0 + 12) ha12 using 1; norm_num; ring)
                (hnotU0 _ hn14 (by convert ha11 using 1; ring))
          · exact hadd3 (x0 + 4) (x0 + 7) (x0 + 12) h47
              (hdistinct_nat 4 12 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 7 12 (by omega) (by omega) (by omega) x0)
              hQ4 hU_4 hQ7 hU_7
              (by convert hAq 2 (Or.inr rfl) (x0 + 10) ha10 using 1; norm_num; ring)
              (hnotU0 _ ha12 (by convert hn9 using 1; ring))
        · exact hadd3 (x0 + 4) (x0 + 7) (x0 + 10) h47
            (hdistinct_nat 4 10 (by omega) (by omega) (by omega) x0)
            (hdistinct_nat 7 10 (by omega) (by omega) (by omega) x0)
            hQ4 hU_4 hQ7 hU_7
            (by convert hAq 5 (Or.inl rfl) (x0 + 5) ha5 using 1; norm_num; ring)
            (hnotU0 _ ha10 (by convert hn7 using 1; ring))
      · -- q1 = 1, q2 = 4: {1, 4, 7}
        exact hadd3 (x0 + 1) (x0 + 4) (x0 + 7)
          (by simpa using hdistinct_nat 1 4 (by omega) (by omega) (by omega) x0)
          (by simpa using hdistinct_nat 1 7 (by omega) (by omega) (by omega) x0)
          (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
          (by convert hAq 1 (Or.inl rfl) x0 hx0A using 1; norm_num) hU_1
          (hAq 4 (Or.inr rfl) x0 hx0A) hU_4
          (by convert hAq 4 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_7
      · -- q1 = 1, q2 = 2: {1, 4, 7}
        exact hadd3 (x0 + 1) (x0 + 4) (x0 + 7)
          (by simpa using hdistinct_nat 1 4 (by omega) (by omega) (by omega) x0)
          (by simpa using hdistinct_nat 1 7 (by omega) (by omega) (by omega) x0)
          (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
          (by convert hAq 1 (Or.inl rfl) x0 hx0A using 1; norm_num) hU_1
          (by convert hAq 1 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_4
          (by convert hAq 2 (Or.inr rfl) (x0 + 5) ha5 using 1; norm_num; ring) hU_7
    · by_cases h3 : x0 + 3 ∈ H3
      · -- Subcase 2b: H3 = {x0, x0 + 3}, |H3| = 2, need 3 witnesses in Q \ U0!
        have hH3_le2 : H3.card ≤ 2 := by
          have hsub : H3 ⊆ {x0, x0 + 3} := by
            intro x hx; rcases hx0_all x hx with rfl | rfl | rfl
            · simp
            · exact absurd hx h2
            · simp
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        have ha6 : x0 + 6 ∈ A := by convert (Finset.mem_filter.mp h3).2 using 1; ring
        have hn2 : x0 + 2 ∉ A := fun h => hno4A (x0 + 2) h (by convert ha6 using 1; ring)
        have hn4 : x0 + 4 ∉ A := hno4A x0 hx0A
        have hn7 : x0 + 7 ∉ A := fun h => hno4A (x0 + 3) hx0_3A (by convert h using 1; ring)
        have hn10 : x0 + 10 ∉ A := fun h => hno4A (x0 + 6) ha6 (by convert h using 1; ring)
        have hnm1 : x0 - 1 ∉ A := fun h => hno4A (x0 - 1) h (by convert hx0_3A using 1; ring)
        have hn9 : x0 + 9 ∉ A := fun h => by
          rcases hx0_all (x0 + 6) (Finset.mem_filter.mpr ⟨ha6, by convert h using 1; ring⟩) with heq | heq | heq
          · exact hdistinct_nat 6 0 (by omega) (by omega) (by omega) x0 (by simpa using heq)
          · exact hdistinct_nat 6 2 (by omega) (by omega) (by omega) x0 (by simpa using heq)
          · exact hdistinct_nat 6 3 (by omega) (by omega) (by omega) x0 (by simpa using heq)
        have hU_2 : x0 + 2 ∉ U0 := hnotU0 _ hn2 (by convert hnm1 using 1; ring)
        have hU_7 : x0 + 7 ∉ U0 := hnotU0 _ hn7 (by convert hn4 using 1; ring)
        have hU_10 : x0 + 10 ∉ U0 := hnotU0 _ hn10 (by convert hn7 using 1; ring)
        suffices h3w : U0.card + 3 ≤ Q.card by omega
        by_cases ha5 : x0 + 5 ∈ A
        · have hn1 : x0 + 1 ∉ A := fun h => hno4A (x0 + 1) h (by convert ha5 using 1; ring)
          have hn8 : x0 + 8 ∉ A := fun h => by
            rcases hx0_all (x0 + 5) (Finset.mem_filter.mpr ⟨ha5, by convert h using 1; ring⟩) with heq | heq | heq
            · exact hdistinct_nat 5 0 (by omega) (by omega) (by omega) x0 (by simpa using heq)
            · exact hdistinct_nat 5 2 (by omega) (by omega) (by omega) x0 (by simpa using heq)
            · exact hdistinct_nat 5 3 (by omega) (by omega) (by omega) x0 (by simpa using heq)
          have hU_4 : x0 + 4 ∉ U0 := hnotU0 _ hn4 (by convert hn1 using 1; ring)
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · exact hadd3 (x0 + 4) (x0 + 7) (x0 + 10)
              (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 4 10 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 7 10 (by omega) (by omega) (by omega) x0)
              (hAq 4 (Or.inr rfl) x0 hx0A) hU_4
              (by convert hAq 4 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_7
              (by convert hAq 4 (Or.inr rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_10
          · exact hadd3 (x0 + 2) (x0 + 7) (x0 + 10)
              (hdistinct_nat 2 7 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 2 10 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 7 10 (by omega) (by omega) (by omega) x0)
              (hAq 2 (Or.inr rfl) x0 hx0A) hU_2
              (by convert hAq 2 (Or.inr rfl) (x0 + 5) ha5 using 1; norm_num; ring) hU_7
              (by convert hAq 5 (Or.inl rfl) (x0 + 5) ha5 using 1; norm_num; ring) hU_10
          · exact hadd3 (x0 + 4) (x0 + 7) (x0 + 10)
              (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 4 10 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 7 10 (by omega) (by omega) (by omega) x0)
              (hAq 4 (Or.inr rfl) x0 hx0A) hU_4
              (by convert hAq 1 (Or.inl rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_7
              (by convert hAq 4 (Or.inr rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_10
          · exact hadd3 (x0 + 2) (x0 + 4) (x0 + 7)
              (hdistinct_nat 2 4 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 2 7 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
              (hAq 2 (Or.inr rfl) x0 hx0A) hU_2
              (by convert hAq 1 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_4
              (by convert hAq 1 (Or.inl rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_7
        · -- x0 + 5 ∉ A! So x0 + 5 ∉ U0!
          have hU_5 : x0 + 5 ∉ U0 := hnotU0 _ ha5 (by convert hn2 using 1; ring)
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · exact hadd3 (x0 + 5) (x0 + 7) (x0 + 10)
              (hdistinct_nat 5 7 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 5 10 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 7 10 (by omega) (by omega) (by omega) x0)
              (hAq 5 (Or.inl rfl) x0 hx0A) hU_5
              (by convert hAq 4 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_7
              (by convert hAq 4 (Or.inr rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_10
          · by_cases ha8 : x0 + 8 ∈ A
            · exact hadd3 (x0 + 2) (x0 + 5) (x0 + 10)
                (hdistinct_nat 2 5 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 2 10 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 5 10 (by omega) (by omega) (by omega) x0)
                (hAq 2 (Or.inr rfl) x0 hx0A) hU_2
                (hAq 5 (Or.inl rfl) x0 hx0A) hU_5
                (by convert hAq 2 (Or.inr rfl) (x0 + 8) ha8 using 1; norm_num; ring) hU_10
            · exact hadd3 (x0 + 2) (x0 + 5) (x0 + 8)
                (hdistinct_nat 2 5 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 2 8 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 5 8 (by omega) (by omega) (by omega) x0)
                (hAq 2 (Or.inr rfl) x0 hx0A) hU_2
                (hAq 5 (Or.inl rfl) x0 hx0A) hU_5
                (by convert hAq 5 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring)
                (hnotU0 _ ha8 (by convert ha5 using 1; ring))
          · by_cases h1 : x0 + 1 ∈ A
            · exact hadd3 (x0 + 2) (x0 + 7) (x0 + 10)
                (hdistinct_nat 2 7 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 2 10 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 7 10 (by omega) (by omega) (by omega) x0)
                (by convert hAq 1 (Or.inl rfl) (x0 + 1) h1 using 1; norm_num; ring) hU_2
                (by convert hAq 1 (Or.inl rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_7
                (by convert hAq 4 (Or.inr rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_10
            · exact hadd3 (x0 + 4) (x0 + 7) (x0 + 10)
                (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 4 10 (by omega) (by omega) (by omega) x0)
                (hdistinct_nat 7 10 (by omega) (by omega) (by omega) x0)
                (hAq 4 (Or.inr rfl) x0 hx0A) (hnotU0 _ hn4 (by convert h1 using 1; ring))
                (by convert hAq 1 (Or.inl rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_7
                (by convert hAq 4 (Or.inr rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_10
          · -- q1 = 1, q2 = 2, x0 + 5 ∉ A: {2, 5, 7}!
            exact hadd3 (x0 + 2) (x0 + 5) (x0 + 7)
              (hdistinct_nat 2 5 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 2 7 (by omega) (by omega) (by omega) x0)
              (hdistinct_nat 5 7 (by omega) (by omega) (by omega) x0)
              (hAq 2 (Or.inr rfl) x0 hx0A) hU_2
              (by convert hAq 2 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_5
              (by convert hAq 1 (Or.inl rfl) (x0 + 6) ha6 using 1; norm_num; ring) hU_7
      · -- Subcase 2c: H3 = {x0}, |H3| = 1, need 2 witnesses in Q \ U0!
        have hH3_eq1 : H3.card = 1 := by
          have hsub : H3 = {x0} := by
            ext x; simp only [Finset.mem_singleton]
            refine ⟨fun hx => ?_, fun h => h ▸ hx0⟩
            rcases hx0_all x hx with rfl | rfl | rfl
            · rfl
            · exact absurd hx h2
            · exact absurd hx h3
          rw [hsub, Finset.card_singleton]
        have hH3_only : ∀ x ∈ A, x + 3 ∈ A → x = x0 := fun x hx hx3 => by
          rcases hx0_all x (Finset.mem_filter.mpr ⟨hx, hx3⟩) with rfl | h' | h'
          · rfl
          · exact absurd (h' ▸ Finset.mem_filter.mpr ⟨hx, hx3⟩) h2
          · exact absurd (h' ▸ Finset.mem_filter.mpr ⟨hx, hx3⟩) h3
        have hn4 : x0 + 4 ∉ A := hno4A x0 hx0A
        have hn6 : x0 + 6 ∉ A := fun h => h3 (Finset.mem_filter.mpr ⟨hx0_3A, by convert h using 1; ring⟩)
        have hn7 : x0 + 7 ∉ A := fun h => hno4A (x0 + 3) hx0_3A (by convert h using 1; ring)
        have hnm1 : x0 - 1 ∉ A := fun h => hno4A (x0 - 1) h (by convert hx0_3A using 1; ring)
        have hnm3 : x0 - 3 ∉ A := fun h => by
          have heq := hH3_only (x0 - 3) h (by convert hx0A using 1; ring)
          exact hdistinct_nat 0 3 (by omega) (by omega) (by omega) (x0 - 3)
            (by rw [Nat.cast_zero, add_zero, show ((3 : ℕ) : ZMod L) = 3 by norm_num]; linear_combination heq)
        have hU_7 : x0 + 7 ∉ U0 := hnotU0 _ hn7 (by convert hn4 using 1; ring)
        suffices h2w : U0.card + 2 ≤ Q.card by omega
        by_cases ha1 : x0 + 1 ∈ A <;> by_cases ha2 : x0 + 2 ∈ A
        · -- {x0, x0+1, x0+2, x0+3} ⊆ A!
          have hn5 : x0 + 5 ∉ A := fun h => hno4A (x0 + 1) ha1 (by rwa [show (x0 + 1) + 4 = x0 + 5 by ring])
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · -- q1=5, q2=4: 7 ∈ Q \ U0, plus a + 4 for any run end a ∈ A \ {x0..x0+3}!
            let Aout := A \ {x0, x0 + 1, x0 + 2, x0 + 3}
            have hAout_ne : Aout.Nonempty := by
              have hle : ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L)).card ≤ 4 := by
                have := Finset.card_insert_le x0 {x0 + 1, x0 + 2, x0 + 3}
                have := Finset.card_insert_le (x0 + 1) {x0 + 2, x0 + 3}
                have := Finset.card_le_two (a := x0 + 2) (b := x0 + 3)
                omega
              have hc := Finset.card_sdiff_add_card_inter A ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L))
              have hi : (A ∩ ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L))).card ≤ ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L)).card :=
                Finset.card_le_card Finset.inter_subset_right
              have hAout_eq : Aout.card = (A \ ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L))).card := rfl
              exact Finset.card_pos.mp (by omega)
            obtain ⟨a, haO, ha1O⟩ := hex_end Aout hAout_ne (fun x hx h4 => hno4A x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp h4).1)
            have haA : a ∈ A := (Finset.mem_sdiff.mp haO).1
            have ha1n : a + 1 ∉ A := by
              intro h1
              have hnot4 : a + 1 ∉ ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L)) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨fun h => hnm1 (by convert haA using 1; linear_combination -h),
                  fun h => (Finset.mem_sdiff.mp haO).2 (by simp [show a = x0 by linear_combination h]),
                  fun h => (Finset.mem_sdiff.mp haO).2 (by simp [show a = x0 + 1 by linear_combination h]),
                  fun h => (Finset.mem_sdiff.mp haO).2 (by simp [show a = x0 + 2 by linear_combination h])⟩
              exact ha1O (Finset.mem_sdiff.mpr ⟨h1, hnot4⟩)
            have hne7 : x0 + 7 ≠ a + 4 := fun h =>
              (Finset.mem_sdiff.mp haO).2 (by simp [show a = x0 + 3 by linear_combination -h])
            exact hadd2 (x0 + 7) (a + 4) hne7
              (by convert hAq 4 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_7
              (hAq 4 (Or.inr rfl) a haA) (hnotU0 _ (hno4A a haA) (by convert ha1n using 1; ring))
          · -- q1=5, q2=2: 7 ∈ Q \ U0, plus one of {8, 10, 12, 14}!
            have hQ7 : x0 + 7 ∈ Q := by convert hAq 5 (Or.inl rfl) (x0 + 2) ha2 using 1; norm_num; ring
            by_cases ha8 : x0 + 8 ∈ A
            · have hn11 : x0 + 11 ∉ A := fun h => by
                have heq := hH3_only (x0 + 8) ha8 (by convert h using 1; ring)
                exact hdistinct_nat 8 0 (by omega) (by omega) (by omega) x0 (by simpa using heq)
              have hn12 : x0 + 12 ∉ A := fun h => hno4A (x0 + 8) ha8 (by convert h using 1; ring)
              by_cases ha10 : x0 + 10 ∈ A
              · have hn14 : x0 + 14 ∉ A := fun h => hno4A (x0 + 10) ha10 (by convert h using 1; ring)
                by_cases ha9 : x0 + 9 ∈ A
                · exact hadd2 (x0 + 7) (x0 + 14) (hdistinct_nat 7 14 (by omega) (by omega) (by omega) x0)
                    hQ7 hU_7 (by convert hAq 5 (Or.inl rfl) (x0 + 9) ha9 using 1; norm_num; ring)
                    (hnotU0 _ hn14 (by convert hn11 using 1; ring))
                · exact hadd2 (x0 + 7) (x0 + 12) (hdistinct_nat 7 12 (by omega) (by omega) (by omega) x0)
                    hQ7 hU_7 (by convert hAq 2 (Or.inr rfl) (x0 + 10) ha10 using 1; norm_num; ring)
                    (hnotU0 _ hn12 (by convert ha9 using 1; ring))
              · exact hadd2 (x0 + 7) (x0 + 10) (hdistinct_nat 7 10 (by omega) (by omega) (by omega) x0)
                  hQ7 hU_7 (by convert hAq 2 (Or.inr rfl) (x0 + 8) ha8 using 1; norm_num; ring)
                  (hnotU0 _ ha10 (by convert hn7 using 1; ring))
            · exact hadd2 (x0 + 7) (x0 + 8) (hdistinct_nat 7 8 (by omega) (by omega) (by omega) x0)
                hQ7 hU_7 (by convert hAq 5 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring)
                (hnotU0 _ ha8 (by convert hn5 using 1; ring))
          · -- q1=1, q2=4: exact same {7, a + 4}!
            let Aout := A \ {x0, x0 + 1, x0 + 2, x0 + 3}
            have hAout_ne : Aout.Nonempty := by
              have hle : ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L)).card ≤ 4 := by
                have := Finset.card_insert_le x0 {x0 + 1, x0 + 2, x0 + 3}
                have := Finset.card_insert_le (x0 + 1) {x0 + 2, x0 + 3}
                have := Finset.card_le_two (a := x0 + 2) (b := x0 + 3)
                omega
              have hc := Finset.card_sdiff_add_card_inter A ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L))
              have hi : (A ∩ ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L))).card ≤ ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L)).card :=
                Finset.card_le_card Finset.inter_subset_right
              have hAout_eq : Aout.card = (A \ ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L))).card := rfl
              exact Finset.card_pos.mp (by omega)
            obtain ⟨a, haO, ha1O⟩ := hex_end Aout hAout_ne (fun x hx h4 => hno4A x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp h4).1)
            have haA : a ∈ A := (Finset.mem_sdiff.mp haO).1
            have ha1n : a + 1 ∉ A := by
              intro h1
              have hnot4 : a + 1 ∉ ({x0, x0 + 1, x0 + 2, x0 + 3} : Finset (ZMod L)) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨fun h => hnm1 (by convert haA using 1; linear_combination -h),
                  fun h => (Finset.mem_sdiff.mp haO).2 (by simp [show a = x0 by linear_combination h]),
                  fun h => (Finset.mem_sdiff.mp haO).2 (by simp [show a = x0 + 1 by linear_combination h]),
                  fun h => (Finset.mem_sdiff.mp haO).2 (by simp [show a = x0 + 2 by linear_combination h])⟩
              exact ha1O (Finset.mem_sdiff.mpr ⟨h1, hnot4⟩)
            have hne7 : x0 + 7 ≠ a + 4 := fun h =>
              (Finset.mem_sdiff.mp haO).2 (by simp [show a = x0 + 3 by linear_combination -h])
            exact hadd2 (x0 + 7) (a + 4) hne7
              (by convert hAq 4 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_7
              (hAq 4 (Or.inr rfl) a haA) (hnotU0 _ (hno4A a haA) (by convert ha1n using 1; ring))
          · -- q1=1, q2=2: shift x0 to 0 and call btOut12_sound!
            let As := A.image (fun x => x - x0)
            have hAsc : As.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
            have hAs0123 : (0 : ZMod L) ∈ As ∧ (1 : ZMod L) ∈ As ∧ (2 : ZMod L) ∈ As ∧ (3 : ZMod L) ∈ As :=
              ⟨Finset.mem_image.mpr ⟨x0, hx0A, sub_self x0⟩,
               Finset.mem_image.mpr ⟨x0 + 1, ha1, by ring⟩,
               Finset.mem_image.mpr ⟨x0 + 2, ha2, by ring⟩,
               Finset.mem_image.mpr ⟨x0 + 3, hx0_3A, by ring⟩⟩
            have hAs4 : ∀ x ∈ As, x + 4 ∉ As := fun x hx h4 => by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
              exact hno4A a ha (by convert hb using 1; linear_combination -hbe)
            have hAsH3 : ∀ x ∈ As, x + 3 ∈ As → x = 0 := fun x hx h3 => by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h3
              have := hH3_only a ha (by convert hb using 1; linear_combination -hbe); rw [this, sub_self]
            have hQsub : (As ∪ As.image (fun a => a + 3) ∪ As.image (fun a => a + 1) ∪ As.image (fun a => a + 2) ∪
                As.image (fun a => a + 12)).card ≤ Q.card := by
              have hle : (Q.image (fun z => z - x0)).card = Q.card :=
                Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
              rw [← hle]; refine Finset.card_le_card (fun z hz => ?_)
              simp only [As, Finset.mem_union, Finset.mem_image] at hz
              rcases hz with (((⟨a, ha, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
              · exact Finset.mem_image.mpr ⟨a, hA0 ha, rfl⟩
              · exact Finset.mem_image.mpr ⟨a + 3, hA3 (Finset.mem_image.mpr ⟨a, ha, rfl⟩), by ring⟩
              · exact Finset.mem_image.mpr ⟨a + 1, by convert hAq 1 (Or.inl rfl) a ha using 1; norm_num, by ring⟩
              · exact Finset.mem_image.mpr ⟨a + 2, hAq 2 (Or.inr rfl) a ha, by ring⟩
              · exact Finset.mem_image.mpr ⟨a + 12, hA12 (Finset.mem_image.mpr ⟨a, ha, rfl⟩), by ring⟩
            have hU0eq : (As ∪ As.image (fun a => a + 3)).card = U0.card := by
              have heq : As ∪ As.image (fun a => a + 3) = U0.image (fun z => z - x0) := by
                ext z; simp only [Finset.mem_union, Finset.mem_image, U0, As]
                constructor
                · rintro (⟨a, ha, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
                  · exact ⟨a, Or.inl ha, rfl⟩
                  · exact ⟨a + 3, Or.inr ⟨a, ha, rfl⟩, by ring⟩
                · rintro ⟨w, hw | ⟨a, ha, rfl⟩, rfl⟩
                  · exact Or.inl ⟨w, hw, rfl⟩
                  · exact Or.inr ⟨a - x0, ⟨a, ha, rfl⟩, by ring⟩
              rw [heq]; exact Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
            have hres : (As ∪ As.image (fun a => a + 3)).card + 2 ≤
                (As ∪ As.image (fun a => a + 3) ∪ As.image (fun a => a + 1) ∪ As.image (fun a => a + 2) ∪ As.image (fun a => a + 12)).card := by
              rcases hL_cases with rfl | rfl | rfl
              · exact btOut12_sound (by omega) 4 btOut12_21 As hAs0123 (by omega) hAs4 hAsH3
              · exact btOut12_sound (by omega) 5 btOut12_23 As hAs0123 (by omega) hAs4 hAsH3
              · exact btOut12_sound (by omega) 7 btOut12_29 As hAs0123 (by omega) hAs4 hAsH3
            omega
        · -- ha1 : x0 + 1 ∈ A, ha2 : x0 + 2 ∉ A!
          have hn5 : x0 + 5 ∉ A := fun h => hno4A (x0 + 1) ha1 (by rwa [show (x0 + 1) + 4 = x0 + 5 by ring])
          have hU_2 : x0 + 2 ∉ U0 := hnotU0 _ ha2 (by convert hnm1 using 1; ring)
          have hU_5 : x0 + 5 ∉ U0 := hnotU0 _ hn5 (by convert ha2 using 1; ring)
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · exact hadd2 (x0 + 5) (x0 + 7) (hdistinct_nat 5 7 (by omega) (by omega) (by omega) x0)
              (hAq 5 (Or.inl rfl) x0 hx0A) hU_5 (by convert hAq 4 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_7
          · exact hadd2 (x0 + 2) (x0 + 5) (hdistinct_nat 2 5 (by omega) (by omega) (by omega) x0)
              (hAq 2 (Or.inr rfl) x0 hx0A) hU_2 (hAq 5 (Or.inl rfl) x0 hx0A) hU_5
          · exact hadd2 (x0 + 2) (x0 + 5) (hdistinct_nat 2 5 (by omega) (by omega) (by omega) x0)
              (by convert hAq 1 (Or.inl rfl) (x0 + 1) ha1 using 1; norm_num; ring) hU_2
              (by convert hAq 4 (Or.inr rfl) (x0 + 1) ha1 using 1; norm_num; ring) hU_5
          · exact hadd2 (x0 + 2) (x0 + 5) (hdistinct_nat 2 5 (by omega) (by omega) (by omega) x0)
              (hAq 2 (Or.inr rfl) x0 hx0A) hU_2
              (by convert hAq 2 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_5
        · -- ha1 : x0 + 1 ∉ A, ha2 : x0 + 2 ∈ A!
          have hn5 : x0 + 5 ∉ A := fun h => h2 (Finset.mem_filter.mpr ⟨ha2, by convert h using 1; ring⟩)
          have hnm2 : x0 - 2 ∉ A := fun h => hno4A (x0 - 2) h (by convert ha2 using 1; ring)
          have hU_1 : x0 + 1 ∉ U0 := hnotU0 _ ha1 (by convert hnm2 using 1; ring)
          have hU_4 : x0 + 4 ∉ U0 := hnotU0 _ hn4 (by convert ha1 using 1; ring)
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · exact hadd2 (x0 + 4) (x0 + 7) (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
              (hAq 4 (Or.inr rfl) x0 hx0A) hU_4 (by convert hAq 5 (Or.inl rfl) (x0 + 2) ha2 using 1; norm_num; ring) hU_7
          · exact hadd2 (x0 + 4) (x0 + 7) (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
              (by convert hAq 2 (Or.inr rfl) (x0 + 2) ha2 using 1; norm_num; ring) hU_4
              (by convert hAq 5 (Or.inl rfl) (x0 + 2) ha2 using 1; norm_num; ring) hU_7
          · exact hadd2 (x0 + 1) (x0 + 4) (by simpa using hdistinct_nat 1 4 (by omega) (by omega) (by omega) x0)
              (by convert hAq 1 (Or.inl rfl) x0 hx0A using 1; norm_num) hU_1 (hAq 4 (Or.inr rfl) x0 hx0A) hU_4
          · exact hadd2 (x0 + 1) (x0 + 4) (by simpa using hdistinct_nat 1 4 (by omega) (by omega) (by omega) x0)
              (by convert hAq 1 (Or.inl rfl) x0 hx0A using 1; norm_num) hU_1
              (by convert hAq 1 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_4
        · -- ha1 : x0 + 1 ∉ A, ha2 : x0 + 2 ∉ A!
          have hU_2 : x0 + 2 ∉ U0 := hnotU0 _ ha2 (by convert hnm1 using 1; ring)
          have hU_4 : x0 + 4 ∉ U0 := hnotU0 _ hn4 (by convert ha1 using 1; ring)
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · exact hadd2 (x0 + 4) (x0 + 7) (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
              (hAq 4 (Or.inr rfl) x0 hx0A) hU_4 (by convert hAq 4 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_7
          · by_cases ha5 : x0 + 5 ∈ A
            · exact hadd2 (x0 + 2) (x0 + 7) (hdistinct_nat 2 7 (by omega) (by omega) (by omega) x0)
                (hAq 2 (Or.inr rfl) x0 hx0A) hU_2 (by convert hAq 2 (Or.inr rfl) (x0 + 5) ha5 using 1; norm_num; ring) hU_7
            · exact hadd2 (x0 + 2) (x0 + 5) (hdistinct_nat 2 5 (by omega) (by omega) (by omega) x0)
                (hAq 2 (Or.inr rfl) x0 hx0A) hU_2 (hAq 5 (Or.inl rfl) x0 hx0A) (hnotU0 _ ha5 (by convert ha2 using 1; ring))
          · exact hadd2 (x0 + 4) (x0 + 7) (hdistinct_nat 4 7 (by omega) (by omega) (by omega) x0)
              (hAq 4 (Or.inr rfl) x0 hx0A) hU_4 (by convert hAq 4 (Or.inr rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_7
          · exact hadd2 (x0 + 2) (x0 + 4) (hdistinct_nat 2 4 (by omega) (by omega) (by omega) x0)
              (hAq 2 (Or.inr rfl) x0 hx0A) hU_2 (by convert hAq 1 (Or.inl rfl) (x0 + 3) hx0_3A using 1; norm_num; ring) hU_4

/-- **Sharp `L ∈ {21, 23, 29}` P2 Bound (`d >= 2`):** `3 * min(d(u, O), d(v, O)) ≤ L + 2`. -/
theorem thm_p2_L21_23_29 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V} {L : ℕ} [NeZero L] (hL_cases : L = 21 ∨ L = 23 ∨ L = 29)
    (f : Fin L ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph (L - 2) ⊑ G.induce U))
    (u w v : V) (huU : u ∈ U) (hwU : w ∈ U) (hvU : v ∈ U)
    (huv : u ≠ v) (huw : u ≠ w) (hwv : w ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hw_out : ∀ j, f j ≠ w) (hv_out : ∀ j, f j ≠ v)
    (hadj_uw : G.Adj u w) (hadj_wv : G.Adj w v) :
    let A := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))
    3 * min A.card B.card ≤ L + 2 := by
  intro Afin Bfin
  have hL_ge : 13 ≤ L := by omega
  rcases pair_zmod_setup hL_ge f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  let toFin : ZMod L → Fin L := fun z => ⟨z.val, ZMod.val_lt z⟩
  have htoFin_add : ∀ (z : ZMod L) (k : ℕ), toFin (z + (k : ZMod L)) =
      ⟨(z.val + k) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := fun z k => by
    apply Fin.ext; dsimp only [toFin]; rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hno6_dir : ∀ (u0 v0 : V), u0 ∈ U → v0 ∈ U → u0 ≠ v0 → u0 ≠ w → w ≠ v0 →
      (∀ j, f j ≠ u0) → (∀ j, f j ≠ v0) → G.Adj u0 w → G.Adj w v0 →
      let Au := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u0 (f (toFin z)))
      let Bv := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v0 (f (toFin z)))
      ∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au := by
    intro u0 v0 hu0 hv0 huv0 hu0w hwv0 hu0o hv0o h1w h2w Au Bv y hy
    have hv_y := (Finset.mem_filter.mp hy).2
    refine ⟨fun h6 => ?_, fun hm6 => ?_⟩
    · have hu_y6 := (Finset.mem_filter.mp h6).2
      have hadd6 : toFin (y + 6) = ⟨((toFin y).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by simpa using htoFin_add y 6
      rw [hadd6] at hu_y6
      have hc := p2_detour_cycle (by omega) f hmem hadj v0 w u0 hv0 hwU hu0 huv0.symm hwv0.symm hu0w.symm
        hv0o hw_out hu0o h2w.symm h1w.symm (toFin y) 6 (by omega) (by omega) hv_y hu_y6
      rw [show L - 6 + 4 = L - 2 by omega] at hc; exact hno hc
    · have hu_ym6 := (Finset.mem_filter.mp hm6).2
      have hadd6 : toFin y = ⟨((toFin (y - 6)).val + 6) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
        have := htoFin_add (y - 6) 6; simp only [Nat.cast_ofNat, sub_add_cancel] at this; exact this
      rw [hadd6] at hv_y
      have hc := p2_detour_cycle (by omega) f hmem hadj u0 w v0 hu0 hwU hv0 huv0 hu0w hwv0
        hu0o hw_out hv0o h1w h2w (toFin (y - 6)) 6 (by omega) (by omega) hu_ym6 hv_y
      rw [show L - 6 + 4 = L - 2 by omega] at hc; exact hno hc
  set Az := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj u (f (toFin z)))
  set Bz := (Finset.univ : Finset (ZMod L)).filter (fun z => G.Adj v (f (toFin z)))
  rw [hAeq, hBeq]
  by_contra hgt; push Not at hgt
  have hA3 : L + 3 ≤ 3 * Az.card := by omega
  have hB3 : L + 3 ≤ 3 * Bz.card := by omega
  have hfinish : ∀ (Au Bv : Finset (ZMod L)),
      L + 3 ≤ 3 * Au.card → L + 3 ≤ 3 * Bv.card →
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) →
      (∀ y ∈ Bv, y + 6 ∉ Au ∧ y - 6 ∉ Au) →
      (Au.filter (fun x => x + 3 ∈ Au) = ∅ ∨
        ∃ x0 ∈ Au.filter (fun x => x + 3 ∈ Au),
          ∀ x ∈ Au.filter (fun x => x + 3 ∈ Au), x = x0 ∨ x = x0 + 2 ∨ x = x0 + 3) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod L) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod L) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2)) →
      False := by
    intro Au Bv hAu3 hBv3 h4A h4B h6 hH3 hcr
    obtain ⟨s1, s2, hs1, hs2, hinter⟩ := p2_min_P4_inter_le_3 hL_ge Au Bv h4A h4B h6 hcr
    have hexp := p2_shift_expansion_ge_plus1_21_23_29 hL_cases Au hAu3 h4A hH3 s1 s2 hs1 hs2
    let P5 := Au.image (fun a => a - (s1 : ZMod L)) ∪ Au.image (fun a => a - (s2 : ZMod L)) ∪
              Au.image (fun a => a - 3) ∪ Au.image (fun a => a - 6) ∪ Au.image (fun a => a + 6)
    have hBI_sub : Bv ∩ P5 ⊆
        Bv.filter (fun y => y + (s1 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + (s2 : ZMod L) ∈ Au) ∪
        Bv.filter (fun y => y + 3 ∈ Au) := by
      intro y hy
      obtain ⟨hyB, hyP⟩ := Finset.mem_inter.mp hy
      rcases Finset.mem_union.mp hyP with h1234 | hp6
      · rcases Finset.mem_union.mp h1234 with h123 | hm6
        · rcases Finset.mem_union.mp h123 with h12 | h3m
          · rcases Finset.mem_union.mp h12 with h1m | h2m
            · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h1m
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
            · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h2m
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩))
          · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h3m
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, by convert ha using 1; linear_combination -hae⟩)
        · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm6
          exact absurd (by convert ha using 1; linear_combination -hae) (h6 y hyB).1
      · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hp6
        exact absurd (by convert ha using 1; linear_combination -hae) (h6 y hyB).2
    have hBI_le : (Bv ∩ P5).card ≤ 3 := le_trans (Finset.card_le_card hBI_sub) hinter
    have hun := Finset.card_union_add_card_inter Bv P5
    have hleL : (Bv ∪ P5).card ≤ L := by have := Finset.card_le_univ (Bv ∪ P5); rwa [ZMod.card] at this
    change 2 * Au.card + 1 ≤ P5.card at hexp
    omega
  by_cases hBemp : Bz.filter (fun y => y + 3 ∈ Bz) = ∅
  · exact hfinish Bz Az hB3 hA3 hno4B hno4A
      (hno6_dir v u hvU huU huv.symm hwv.symm huw.symm hv_out hu_out hadj_wv.symm hadj_uw.symm)
      (Or.inl hBemp) hcrBA
  · exact hfinish Az Bz hA3 hB3 hno4A hno4B
      (hno6_dir u v huU hvU huv huw hwv hu_out hv_out hadj_uw hadj_wv)
      (h3_struct_of_nonempty_other hL_ge Az Bz hno4A hnc33 (Finset.nonempty_iff_ne_empty.mpr hBemp)) hcrAB


/-- Asymmetric small-`L` backtracking checker: checks `|A| >= szA` and `|B| >= szB` is impossible
(without `H3` pruning, for tiny `|A|` sets such as `L=13 (6,4)` and `L=17 (8,7)`). -/
private def btSmallA4_asym (L szA szB : ℕ) : ℕ → Bool → List ℕ → Bool
  | 0, _, LA =>
    if LA.length < szA then true
    else btSmallB4 L szB LA L false []
  | rem + 1, last, LA =>
    let idx := L - (rem + 1)
    if LA.length + (rem + 1 + (if last then 0 else 1)) / 2 < szA then true
    else
      btSmallA4_asym L szA szB rem false LA &&
      (if last || idx == L - 1 then true else btSmallA4_asym L szA szB rem true (((4 * idx) % L) :: LA))

private lemma btSmallA4_asym_sound {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (szA szB : ℕ)
    (A B : Finset (ZMod L)) (h0A : (0 : ZMod L) ∈ A)
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hno4B : ∀ y ∈ B, y + 4 ∉ B)
    (hAcard : szA ≤ A.card) (hBcard : szB ≤ B.card)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ B, y1 + (k1 : ZMod L) ∈ A → ∀ y2 ∈ B, y2 + (k2 : ZMod L) ∈ A →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hcrBA : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ A, y1 + (k1 : ZMod L) ∈ B → ∀ y2 ∈ A, y2 + (k2 : ZMod L) ∈ B →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ A, x + 3 ∈ A → ∀ y ∈ B, y + 3 ∈ B → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (hbt : btSmallA4_asym L szA szB (L - 1) true [0] = true) : False := by
  have hinv4' : (4 : ZMod L) * (inv4 : ZMod L) = 1 := by rw [mul_comm]; exact h4inv
  let S : Finset ℕ := (Finset.range L).filter (fun i => ((4 * i : ℕ) : ZMod L) ∈ A)
  have hScard : S.card = A.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod L)) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => by
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h' : (4 : ZMod L) * (a : ZMod L) = (4 : ZMod L) * (b : ZMod L) := by simpa [Nat.cast_mul] using h
        have hz : (a : ZMod L) = (b : ZMod L) := by
          calc (a : ZMod L) = ((inv4 : ZMod L) * 4) * (a : ZMod L) := by rw [h4inv, one_mul]
            _ = (inv4 : ZMod L) * (4 * (a : ZMod L)) := by ring
            _ = (inv4 : ZMod L) * (4 * (b : ZMod L)) := by rw [h']
            _ = ((inv4 : ZMod L) * 4) * (b : ZMod L) := by ring
            _ = (b : ZMod L) := by rw [h4inv, one_mul]
        have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv)
      (fun z hz => by
        let i := ((inv4 : ZMod L) * z).val
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ?_⟩
        · have hzi : ((4 * i : ℕ) : ZMod L) = z := by
            rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul]
          rwa [hzi]
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * z) = (4 * (inv4 : ZMod L)) * z by ring, hinv4', one_mul])
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h0A⟩
  have hSnc : ∀ i ∈ S, i + 1 ∉ S := by
    intro i hi h1
    have ha1 := (Finset.mem_filter.mp hi).2; have ha2 := (Finset.mem_filter.mp h1).2
    have heq : ((4 * (i + 1) : ℕ) : ZMod L) = ((4 * i : ℕ) : ZMod L) + 4 := by push_cast; ring
    rw [heq] at ha2; exact hno4A _ ha1 ha2
  have hlast_out : L - 1 ∉ S := by
    intro hl
    have hal := (Finset.mem_filter.mp hl).2
    have heq : ((4 * (L - 1) : ℕ) : ZMod L) + 4 = (0 : ZMod L) := by
      rw [show (4 : ZMod L) = ((4 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add,
        show 4 * (L - 1) + 4 = 4 * L by omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    exact hno4A _ hal (heq.symm ▸ h0A)
  have hinv_id : ∀ i < L, ((inv4 : ZMod L) * (((4 * i) % L : ℕ) : ZMod L)).val = i := fun i hi => by
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
        show (inv4 : ZMod L) * (4 * (i : ZMod L)) = ((inv4 : ZMod L) * 4) * (i : ZMod L) by ring,
        h4inv, one_mul, ZMod.val_natCast_of_lt hi]
  have hmain : ∀ (rem : ℕ) (last : Bool) (LA : List ℕ), rem ≤ L - 1 → LA.Nodup →
      (last = true → L - rem ∉ S) →
      (∀ v, v ∈ LA ↔ ∃ i ∈ S, i < L - rem ∧ v = (4 * i) % L) →
      btSmallA4_asym L szA szB rem last LA = true → False := by
    intro rem; induction rem with
    | zero =>
      intro last LA _ hnd _ hmem hbt'
      have hlen : LA.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiL, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv); rwa [hinv_id i hiL]
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia hia, hinv_id ib hib] at heq; rw [heq]
        · intro i hiS; have hiL := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiL, rfl⟩), hinv_id i hiL⟩
      have hLA : ∀ x ∈ LA, x < L ∧ (x : ZMod L) ∈ A := fun x hx => by
        obtain ⟨i, hiS, _, rfl⟩ := (hmem x).mp hx
        exact ⟨Nat.mod_lt _ (by omega), by rw [ZMod.natCast_mod]; exact (Finset.mem_filter.mp hiS).2⟩
      have hLA_cov : ∀ x < L, (x : ZMod L) ∈ A → x ∈ LA := fun x hx hxA => by
        let i := ((inv4 : ZMod L) * (x : ZMod L)).val
        refine (hmem x).mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ZMod.val_lt _, ?_⟩
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod L) * ((inv4 : ZMod L) * (x : ZMod L)) = (4 * (inv4 : ZMod L)) * (x : ZMod L) by ring, hinv4', one_mul]
          exact hxA
        · have hz : (((4 * i) % L : ℕ) : ZMod L) = (x : ZMod L) := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod L) * ((inv4 : ZMod L) * (x : ZMod L)) = (4 * (inv4 : ZMod L)) * (x : ZMod L) by ring, hinv4', one_mul]
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hx] at hv; exact hv.symm
      simp only [btSmallA4_asym, show ¬ (LA.length < szA) by omega, ↓reduceIte] at hbt'
      exact btSmallB4_sound hL inv4 h4inv szB A B hno4B hBcard hcrAB hcrBA hnc LA hLA hLA_cov hbt'
    | succ rem ih =>
      intro last LA hrem hnd hlast hmem hbt'
      let idx := L - (rem + 1)
      have hlen_lt : LA.length = (S.filter (fun i => i < idx)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((inv4 : ZMod L) * (v : ZMod L)).val) ?_ ?_ ?_
        · intro v hv; obtain ⟨i, hiS, hiidx, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv)
          rw [hinv_id i (by omega)]; exact Finset.mem_filter.mpr ⟨hiS, hiidx⟩
        · intro a ha b hb heq
          obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
          obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
          rw [hinv_id ia (by omega), hinv_id ib (by omega)] at heq; rw [heq]
        · intro i hi; have hiS := (Finset.mem_filter.mp hi).1; have hiidx := (Finset.mem_filter.mp hi).2
          exact ⟨(4 * i) % L, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, hiidx, rfl⟩), hinv_id i (by omega)⟩
      have hrem_card : (S.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 :=
        card_no_consec_le (S.filter (fun i => ¬ i < idx)) idx (rem + 1) last
          (fun i hi => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have := (Finset.mem_filter.mp hi).2; omega)
          (fun hl hmem => hlast hl (Finset.mem_filter.mp hmem).1)
          (fun i hi h1 => hSnc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp h1).1)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i < idx)
      have hnot_pr : ¬ (LA.length + (rem + 1 + (if last then 0 else 1)) / 2 < szA) := by omega
      simp only [btSmallA4_asym, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt'
      by_cases hidx : idx ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
        have hnotL : idx ≠ L - 1 := fun h => hlast_out (h ▸ hidx)
        have hbt2 := hbt'.2
        change (if last || idx == L - 1 then true else btSmallA4_asym L szA szB rem true (((4 * idx) % L) :: LA)) = true at hbt2
        simp only [hlastf, Bool.false_or, beq_iff_eq, hnotL, ↓reduceIte] at hbt2
        have hnot_in : (4 * idx) % L ∉ LA := by
          intro hm; obtain ⟨i, _, hilt, heq⟩ := (hmem _).mp hm
          have h1 := hinv_id i (by omega); have h2 := hinv_id idx (by omega); rw [← heq] at h1; omega
        exact ih true (((4 * idx) % L) :: LA) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun _ => by rw [show L - rem = idx + 1 by omega]; exact hSnc idx hidx)
          (fun v => by
            simp only [List.mem_cons, hmem]
            constructor
            · rintro (rfl | ⟨i, hiS, hilt, rfl⟩); exact ⟨idx, hidx, by omega, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              by_cases hie : i = idx; exact Or.inl (by rw [hie]); exact Or.inr ⟨i, hiS, by omega, rfl⟩) hbt2
      · exact ih false LA (by omega) hnd (fun h => Bool.noConfusion h)
          (fun v => by
            rw [hmem]; constructor
            · rintro ⟨i, hiS, hilt, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              refine ⟨i, hiS, ?_, rfl⟩
              by_contra hge; have : idx = i := (by omega); exact hidx (this ▸ hiS)) hbt'.1
  exact hmain (L - 1) true [0] (le_refl _) (by simp)
    (fun _ => by rw [show L - (L - 1) = 1 by omega]; exact hSnc 0 h0S)
    (fun v => by
      simp only [List.mem_singleton, show L - (L - 1) = 1 by omega]
      constructor
      · rintro rfl; exact ⟨0, h0S, by omega, by simp⟩
      · rintro ⟨i, _, hi1, rfl⟩; have : i = 0 := (by omega); subst this; simp) hbt

private lemma small_pair_asym_dispatch {L : ℕ} [NeZero L] (hL : 13 ≤ L) (inv4 : ℕ)
    (h4inv : (inv4 : ZMod L) * 4 = 1) (szA szB : ℕ) (hszA : 1 ≤ szA)
    (hbt : btSmallA4_asym L szA szB (L - 1) true [0] = true)
    (Az Bz : Finset (ZMod L))
    (hno4A : ∀ x ∈ Az, x + 4 ∉ Az) (hno4B : ∀ y ∈ Bz, y + 4 ∉ Bz)
    (hcrAB : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bz, y1 + (k1 : ZMod L) ∈ Az → ∀ y2 ∈ Bz, y2 + (k2 : ZMod L) ∈ Az →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hcrBA : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Az, y1 + (k1 : ZMod L) ∈ Bz → ∀ y2 ∈ Az, y2 + (k2 : ZMod L) ∈ Bz →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2))
    (hnc : ∀ x ∈ Az, x + 3 ∈ Az → ∀ y ∈ Bz, y + 3 ∈ Bz → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3))
    (hA : szA ≤ Az.card) :
    Bz.card ≤ szB - 1 := by
  by_contra hgt; push Not at hgt
  have hB : szB ≤ Bz.card := by omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < Az.card)
  let As := Az.image (fun x => x - a0)
  let Bs := Bz.image (fun y => y - a0)
  have h0As : (0 : ZMod L) ∈ As := Finset.mem_image.mpr ⟨a0, ha0, sub_self a0⟩
  have hAsc : As.card = Az.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hBsc : Bs.card = Bz.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hAs4 : ∀ x ∈ As, x + 4 ∉ As := fun x hx h4 => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
    exact hno4A a ha (by convert hb using 1; linear_combination -hbe)
  have hBs4 : ∀ y ∈ Bs, y + 4 ∉ Bs := fun y hy h4 => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
    exact hno4B a ha (by convert hb using 1; linear_combination -hbe)
  have hcrS1 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ Bs, y1 + (k1 : ZMod L) ∈ As → ∀ y2 ∈ Bs, y2 + (k2 : ZMod L) ∈ As →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
    intro k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A hw
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hy2
    obtain ⟨a1, ha1, h1e⟩ := Finset.mem_image.mp hy1A; obtain ⟨a2, ha2, h2e⟩ := Finset.mem_image.mp hy2A
    rw [show b2 - a0 - (b1 - a0) = b2 - b1 by ring] at hw
    exact hcrAB k1 k2 hk1 hk2 hks b1 hb1 (by convert ha1 using 1; linear_combination -h1e)
      b2 hb2 (by convert ha2 using 1; linear_combination -h2e) hw
  have hcrS2 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
      ∀ y1 ∈ As, y1 + (k1 : ZMod L) ∈ Bs → ∀ y2 ∈ As, y2 + (k2 : ZMod L) ∈ Bs →
      ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ L - k2) := by
    intro k1 k2 hk1 hk2 hks y1 hy1 hy1B y2 hy2 hy2B hw
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hy2
    obtain ⟨b1, hb1, h1e⟩ := Finset.mem_image.mp hy1B; obtain ⟨b2, hb2, h2e⟩ := Finset.mem_image.mp hy2B
    rw [show a2 - a0 - (a1 - a0) = a2 - a1 by ring] at hw
    exact hcrBA k1 k2 hk1 hk2 hks a1 ha1 (by convert hb1 using 1; linear_combination -h1e)
      a2 ha2 (by convert hb2 using 1; linear_combination -h2e) hw
  have hncs : ∀ x ∈ As, x + 3 ∈ As → ∀ y ∈ Bs, y + 3 ∈ Bs → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ L - 3) := by
    intro x hx hx3 y hy hy3 hw
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨a2, ha2, ha2e⟩ := Finset.mem_image.mp hx3
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b2, hb2, hb2e⟩ := Finset.mem_image.mp hy3
    rw [show b1 - a0 - (a1 - a0) = b1 - a1 by ring] at hw
    exact hnc a1 ha1 (by convert ha2 using 1; linear_combination -ha2e)
      b1 hb1 (by convert hb2 using 1; linear_combination -hb2e) hw
  exact btSmallA4_asym_sound hL inv4 h4inv szA szB As Bs h0As hAs4 hBs4 (by omega) (by omega)
    hcrS1 hcrS2 hncs hbt

private lemma bt13_64_ok : btSmallA4_asym 13 6 4 12 true [0] = true := by decide +kernel
private lemma bt15_c1_ok : btSmallA4 15 6 false 14 true [0] = true := by decide +kernel
private lemma bt17_87_ok : btSmallA4_asym 17 8 7 16 true [0] = true := by decide +kernel

private def isShiftOf21 (B base : List Nat) : Bool :=
  (List.range 21).any fun c => base.all (fun x => B.contains ((x + c) % 21))

private def bt21B : Nat → List Nat → Bool
  | 0, B =>
    if B.length < 8 then true
    else if B.any (fun x => B.contains ((x + 3) % 21) || B.contains ((x + 4) % 21)) then true
    else
      isShiftOf21 B [0, 1, 2, 7, 8, 9, 14, 15] ||
      isShiftOf21 B [0, 1, 2, 7, 8, 9, 14, 16] ||
      isShiftOf21 B [0, 1, 2, 7, 8, 9, 15, 16] ||
      isShiftOf21 B [0, 1, 2, 7, 8, 13, 14, 15]
  | rem + 1, B =>
    let pos := 21 - (rem + 1)
    if B.length + ((rem + 7) / 7) * 3 < 8 then true
    else
      let okSkip := bt21B rem B
      let okTake :=
        if (pos >= 3 && B.contains (pos - 3)) || (pos >= 4 && B.contains (pos - 4)) then true
        else bt21B rem (pos :: B)
      okSkip && okTake

private def gen21No4 (pred : List Nat → Bool) : Nat → Bool → List Nat → List (List Nat)
  | 0, _, A => if A.length < 8 then [] else if pred A then [A] else []
  | rem + 1, last, A =>
    let idx := 21 - (rem + 1)
    let maxMore := (rem + 1 + (if last then 0 else 1)) / 2
    if A.length + maxMore < 8 then []
    else
      let s := gen21No4 pred rem false A
      let v := (4 * idx) % 21
      let t := if last || (idx == 20 && A.contains 0) then [] else gen21No4 pred rem true (v :: A)
      s ++ t

private def isH3Win21 (A : List Nat) : Bool :=
  A.any (fun x => A.contains ((x + 3) % 21)) &&
  !(A.any (fun x => A.contains ((x + 3) % 21) && !(x == 0 || x == 1 || x == 2 || x == 19 || x == 20)))

private def bt21A_check (Bbase : List Nat) : Bool :=
  (gen21No4 (fun _ => true) 21 false []).all fun LA =>
    !(cr6OkList 21 LA Bbase && cr6OkList 21 Bbase LA)

private def bt21C2_check : Bool :=
  let allA := gen21No4 isH3Win21 21 false []
  let allB := gen21No4 (fun LB => LB.contains 0 && LB.contains 3) 21 false []
  allA.all fun LA => allB.all fun LB =>
    !(nc33OkList 21 LA LB && cr6OkList 21 LA LB && cr6OkList 21 LB LA)

private lemma bt21B_check : bt21B 20 [0] = true := by decide +kernel
private lemma bt21A_ok1 : bt21A_check [0, 1, 2, 7, 8, 9, 14, 15] = true := by decide +kernel
private lemma bt21A_ok2 : bt21A_check [0, 1, 2, 7, 8, 9, 14, 16] = true := by decide +kernel
private lemma bt21A_ok3 : bt21A_check [0, 1, 2, 7, 8, 9, 15, 16] = true := by decide +kernel
private lemma bt21A_ok4 : bt21A_check [0, 1, 2, 7, 8, 13, 14, 15] = true := by decide +kernel
private lemma bt21C2_ok : bt21C2_check = true := by decide +kernel

private lemma bt21B_sound (B : Finset (ZMod 21)) (h0B : (0 : ZMod 21) ∈ B)
    (hno3 : ∀ y ∈ B, y + 3 ∉ B) (hno4 : ∀ y ∈ B, y + 4 ∉ B) (hBcard : 8 ≤ B.card) :
    ∃ c : ZMod 21,
      (∀ x ∈ ([0, 1, 2, 7, 8, 9, 14, 15] : List ℕ), (x : ZMod 21) + c ∈ B) ∨
      (∀ x ∈ ([0, 1, 2, 7, 8, 9, 14, 16] : List ℕ), (x : ZMod 21) + c ∈ B) ∨
      (∀ x ∈ ([0, 1, 2, 7, 8, 9, 15, 16] : List ℕ), (x : ZMod 21) + c ∈ B) ∨
      (∀ x ∈ ([0, 1, 2, 7, 8, 13, 14, 15] : List ℕ), (x : ZMod 21) + c ∈ B) := by
  let S : Finset ℕ := (Finset.range 21).filter (fun n => (n : ZMod 21) ∈ B)
  have hScard : S.card = B.card := by
    refine Finset.card_bij (fun n _ => (n : ZMod 21)) (fun _ h => (Finset.mem_filter.mp h).2)
      (fun a ha b hb h => by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] at hv)
      (fun z hz => ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), by simpa using hz⟩, by simp⟩)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using h0B⟩
  have hSno3 : ∀ x ∈ S, x + 3 ∉ S := fun x hx h3 =>
    hno3 (x : ZMod 21) (Finset.mem_filter.mp hx).2 (by simpa [Nat.cast_add] using (Finset.mem_filter.mp h3).2)
  have hSno4 : ∀ x ∈ S, x + 4 ∉ S := fun x hx h4 =>
    hno4 (x : ZMod 21) (Finset.mem_filter.mp hx).2 (by simpa [Nat.cast_add] using (Finset.mem_filter.mp h4).2)
  have hmain : ∀ (rem : ℕ) (L : List ℕ), rem ≤ 20 → L.Nodup →
      (∀ x, x ∈ L ↔ x ∈ S ∧ x < 21 - rem) → bt21B rem L = true →
      ∃ c : ZMod 21,
        (∀ x ∈ ([0, 1, 2, 7, 8, 9, 14, 15] : List ℕ), (x : ZMod 21) + c ∈ B) ∨
        (∀ x ∈ ([0, 1, 2, 7, 8, 9, 14, 16] : List ℕ), (x : ZMod 21) + c ∈ B) ∨
        (∀ x ∈ ([0, 1, 2, 7, 8, 9, 15, 16] : List ℕ), (x : ZMod 21) + c ∈ B) ∨
        (∀ x ∈ ([0, 1, 2, 7, 8, 13, 14, 15] : List ℕ), (x : ZMod 21) + c ∈ B) := by
    intro rem; induction rem with
    | zero =>
      intro L _ hnd hmem hbt
      have hset : L.toFinset = S := by
        ext x; rw [List.mem_toFinset, hmem]
        exact ⟨fun h => h.1, fun h => ⟨h, Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩⟩
      have hlen : L.length = S.card := by rw [← hset, List.toFinset_card_of_nodup hnd]
      have hno34 : L.any (fun x => L.contains ((x + 3) % 21) || L.contains ((x + 4) % 21)) = false := by
        rw [List.any_eq_false]; intro x hx
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or]
        have hxS := ((hmem x).mp hx).1
        constructor <;> intro hm
        · have hmS := ((hmem _).mp hm).1
          exact hno3 (x : ZMod 21) (Finset.mem_filter.mp hxS).2 (by
            have h1 := (Finset.mem_filter.mp hmS).2; rwa [ZMod.natCast_mod, Nat.cast_add] at h1)
        · have hmS := ((hmem _).mp hm).1
          exact hno4 (x : ZMod 21) (Finset.mem_filter.mp hxS).2 (by
            have h1 := (Finset.mem_filter.mp hmS).2; rwa [ZMod.natCast_mod, Nat.cast_add] at h1)
      simp only [bt21B, show ¬ (L.length < 8) by omega, hno34, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hbt
      have hshift : ∀ base : List ℕ, isShiftOf21 L base = true →
          ∃ c : ZMod 21, ∀ x ∈ base, (x : ZMod 21) + c ∈ B := by
        intro base hs
        unfold isShiftOf21 at hs; rw [List.any_eq_true] at hs
        obtain ⟨c, _, hall⟩ := hs
        refine ⟨(c : ZMod 21), fun x hx => ?_⟩
        have hmemL := List.contains_iff_mem.mp (List.all_eq_true.mp hall x hx)
        have h1 := (Finset.mem_filter.mp ((hmem _).mp hmemL).1).2
        rwa [ZMod.natCast_mod, Nat.cast_add] at h1
      rcases hbt with ((h1 | h2) | h3) | h4
      · obtain ⟨c, hc⟩ := hshift _ h1; exact ⟨c, Or.inl hc⟩
      · obtain ⟨c, hc⟩ := hshift _ h2; exact ⟨c, Or.inr (Or.inl hc)⟩
      · obtain ⟨c, hc⟩ := hshift _ h3; exact ⟨c, Or.inr (Or.inr (Or.inl hc))⟩
      · obtain ⟨c, hc⟩ := hshift _ h4; exact ⟨c, Or.inr (Or.inr (Or.inr hc))⟩
    | succ rem ih =>
      intro L hrem hnd hmem hbt
      let pos := 21 - (rem + 1)
      have hlen_lt : L.length = (S.filter (fun x => x < pos)).card := by
        have hset : L.toFinset = S.filter (fun x => x < pos) := by
          ext x; rw [List.mem_toFinset, Finset.mem_filter, hmem]
        rw [← hset, List.toFinset_card_of_nodup hnd]
      have hrem_card : (S.filter (fun x => ¬ x < pos)).card ≤ ((rem + 7) / 7) * 3 :=
        card_no34_interval_le (S.filter (fun x => ¬ x < pos)) pos (rem + 1)
          (fun x hx => ⟨by have := (Finset.mem_filter.mp hx).2; omega,
            by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; omega⟩)
          (fun x hx h3 => hSno3 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h3).1)
          (fun x hx h4 => hSno4 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp h4).1)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x < pos)
      have hnot_pr : ¬ (L.length + ((rem + 7) / 7) * 3 < 8) := by omega
      simp only [bt21B, hnot_pr, ↓reduceIte, Bool.and_eq_true] at hbt
      by_cases hpos : pos ∈ S
      · have hnot3 : ¬ (pos ≥ 3 ∧ pos - 3 ∈ L) := fun ⟨hge, hm⟩ =>
          hSno3 (pos - 3) ((hmem _).mp hm).1 (by rwa [show pos - 3 + 3 = pos by omega])
        have hnot4 : ¬ (pos ≥ 4 ∧ pos - 4 ∈ L) := fun ⟨hge, hm⟩ =>
          hSno4 (pos - 4) ((hmem _).mp hm).1 (by rwa [show pos - 4 + 4 = pos by omega])
        have hbt2 := hbt.2
        change (if (pos >= 3 && L.contains (pos - 3)) || (pos >= 4 && L.contains (pos - 4)) then true else bt21B rem (pos :: L)) = true at hbt2
        have hcond : ((pos >= 3 && L.contains (pos - 3)) || (pos >= 4 && L.contains (pos - 4))) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          constructor <;> [by_cases h : pos ≥ 3; by_cases h : pos ≥ 4]
          · exact Or.inr (Bool.eq_false_iff.mpr fun hm => hnot3 ⟨h, List.contains_iff_mem.mp hm⟩)
          · exact Or.inl h
          · exact Or.inr (Bool.eq_false_iff.mpr fun hm => hnot4 ⟨h, List.contains_iff_mem.mp hm⟩)
          · exact Or.inl h
        rw [hcond] at hbt2; simp only [Bool.false_eq_true, ↓reduceIte] at hbt2
        have hnot_in : pos ∉ L := fun hm => by have := ((hmem pos).mp hm).2; omega
        exact ih (pos :: L) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩) (fun x => by
          simp only [List.mem_cons, hmem]; constructor
          · rintro (rfl | ⟨h1, h2⟩); exact ⟨hpos, by omega⟩; exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩; by_cases hxe : x = pos; exact Or.inl hxe; exact Or.inr ⟨h1, by omega⟩) hbt2
      · exact ih L (by omega) hnd (fun x => by
          rw [hmem]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            by_contra hge
            have hEq : x = pos := by omega
            exact hpos (by rw [← hEq]; exact h1)) hbt.1
  exact hmain 20 [0] (le_refl _) (by simp) (fun x => by
    simp only [List.mem_singleton]; constructor
    · rintro rfl; exact ⟨h0S, by omega⟩
    · rintro ⟨_, h2⟩; omega) bt21B_check

private lemma mem_gen21No4 (pred : List ℕ → Bool) (A : Finset (ZMod 21))
    (hno4A : ∀ x ∈ A, x + 4 ∉ A) (hAcard : 8 ≤ A.card) :
    ∃ LA : List ℕ,
      (∀ x ∈ LA, x < 21 ∧ (x : ZMod 21) ∈ A) ∧
      (∀ x : ℕ, x < 21 → (x : ZMod 21) ∈ A → x ∈ LA) ∧
      (pred LA = true → LA ∈ gen21No4 pred 21 false []) := by
  have h4inv : (16 : ZMod 21) * 4 = 1 := by decide
  have h4inv' : (4 : ZMod 21) * 16 = 1 := by decide
  let S : Finset ℕ := (Finset.range 21).filter (fun i => ((4 * i : ℕ) : ZMod 21) ∈ A)
  have hScard : S.card = A.card := by
    refine Finset.card_bij (fun i _ => ((4 * i : ℕ) : ZMod 21)) (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fun a ha b hb h => by
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h' : (4 : ZMod 21) * (a : ZMod 21) = (4 : ZMod 21) * (b : ZMod 21) := by simpa [Nat.cast_mul] using h
        have hz : (a : ZMod 21) = (b : ZMod 21) := by
          calc (a : ZMod 21) = (16 * 4) * (a : ZMod 21) := by rw [h4inv, one_mul]
            _ = 16 * (4 * (a : ZMod 21)) := by ring
            _ = 16 * (4 * (b : ZMod 21)) := by rw [h']
            _ = (16 * 4) * (b : ZMod 21) := by ring
            _ = (b : ZMod 21) := by rw [h4inv, one_mul]
        have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv)
      (fun z hz => by
        let i := ((16 : ZMod 21) * z).val
        have hzi : ((4 * i : ℕ) : ZMod 21) = z := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod 21) * (16 * z) = (4 * 16) * z by ring, h4inv', one_mul]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), by rwa [hzi]⟩, hzi⟩)
  have hSnc : ∀ i ∈ S, i + 1 ∉ S := fun i hi h1 => by
    have heq : ((4 * (i + 1) : ℕ) : ZMod 21) = ((4 * i : ℕ) : ZMod 21) + 4 := by push_cast; ring
    have ha2 := (Finset.mem_filter.mp h1).2; rw [heq] at ha2
    exact hno4A _ (Finset.mem_filter.mp hi).2 ha2
  have h0_20 : ¬ (0 ∈ S ∧ 20 ∈ S) := fun ⟨h0, h20⟩ => by
    have heq : ((4 * 20 : ℕ) : ZMod 21) + 4 = ((4 * 0 : ℕ) : ZMod 21) := by decide
    exact hno4A _ (Finset.mem_filter.mp h20).2 (heq.symm ▸ (Finset.mem_filter.mp h0).2)
  have hinv_id : ∀ i < 21, ((16 : ZMod 21) * (((4 * i) % 21 : ℕ) : ZMod 21)).val = i := fun i hi => by
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
        show (16 : ZMod 21) * (4 * (i : ZMod 21)) = (16 * 4) * (i : ZMod 21) by ring,
        h4inv, one_mul, ZMod.val_natCast_of_lt hi]
  have hmain : ∀ (rem : ℕ) (last : Bool) (L : List ℕ), rem ≤ 21 → L.Nodup →
      (last = true → 21 - rem ∉ S) →
      (∀ v, v ∈ L ↔ ∃ i ∈ S, i < 21 - rem ∧ v = (4 * i) % 21) →
      ∃ LA : List ℕ,
        (∀ x ∈ LA, x < 21 ∧ (x : ZMod 21) ∈ A) ∧
        (∀ x : ℕ, x < 21 → (x : ZMod 21) ∈ A → x ∈ LA) ∧
        (pred LA = true → LA ∈ gen21No4 pred rem last L) := by
    intro rem; induction rem with
    | zero =>
      intro last L _ hnd _ hmem
      have hlen : L.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((16 : ZMod 21) * (v : ZMod 21)).val)
          (fun v hv => by obtain ⟨i, hiS, hi21, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv); rwa [hinv_id i hi21])
          (fun a ha b hb heq => by
            obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
            obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
            rw [hinv_id ia hia, hinv_id ib hib] at heq; rw [heq])
          (fun i hiS => ⟨(4 * i) % 21, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, hiS, Finset.mem_range.mp (Finset.mem_filter.mp hiS).1, rfl⟩),
            hinv_id i (Finset.mem_range.mp (Finset.mem_filter.mp hiS).1)⟩)
      refine ⟨L, fun x hx => ?_, fun x hx hxA => ?_, fun hpr => ?_⟩
      · obtain ⟨i, hiS, _, rfl⟩ := (hmem x).mp hx
        exact ⟨Nat.mod_lt _ (by omega), by rw [ZMod.natCast_mod]; exact (Finset.mem_filter.mp hiS).2⟩
      · let i := ((16 : ZMod 21) * (x : ZMod 21)).val
        refine (hmem x).mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩, ZMod.val_lt _, ?_⟩
        · rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
              show (4 : ZMod 21) * (16 * (x : ZMod 21)) = (4 * 16) * (x : ZMod 21) by ring, h4inv', one_mul]; exact hxA
        · have hz : (((4 * i) % 21 : ℕ) : ZMod 21) = (x : ZMod 21) := by
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
                show (4 : ZMod 21) * (16 * (x : ZMod 21)) = (4 * 16) * (x : ZMod 21) by ring, h4inv', one_mul]
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hx] at hv; exact hv.symm
      · simp only [gen21No4, show ¬ (L.length < 8) by omega, hpr, ↓reduceIte, List.mem_singleton]
    | succ rem ih =>
      intro last L hrem hnd hlast hmem
      let idx := 21 - (rem + 1)
      have hlen_lt : L.length = (S.filter (fun i => i < idx)).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v _ => ((16 : ZMod 21) * (v : ZMod 21)).val)
          (fun v hv => by obtain ⟨i, hiS, hiidx, rfl⟩ := (hmem v).mp (List.mem_toFinset.mp hv); rw [hinv_id i (by omega)]; exact Finset.mem_filter.mpr ⟨hiS, hiidx⟩)
          (fun a ha b hb heq => by
            obtain ⟨ia, _, hia, rfl⟩ := (hmem a).mp (List.mem_toFinset.mp ha)
            obtain ⟨ib, _, hib, rfl⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
            rw [hinv_id ia (by omega), hinv_id ib (by omega)] at heq; rw [heq])
          (fun i hi => ⟨(4 * i) % 21, List.mem_toFinset.mpr ((hmem _).mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2, rfl⟩),
            hinv_id i (by have := (Finset.mem_filter.mp hi).2; omega)⟩)
      have hrem_card : (S.filter (fun i => ¬ i < idx)).card ≤ (rem + 1 + (if last then 0 else 1)) / 2 :=
        card_no_consec_le (S.filter (fun i => ¬ i < idx)) idx (rem + 1) last
          (fun i hi => by have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1; have := (Finset.mem_filter.mp hi).2; omega)
          (fun hl hm => hlast hl (Finset.mem_filter.mp hm).1)
          (fun i hi h1 => hSnc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp h1).1)
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i < idx)
      have hnot_pr : ¬ (L.length + (rem + 1 + (if last then 0 else 1)) / 2 < 8) := by omega
      by_cases hidx : idx ∈ S
      · have hlastf : last = false := by cases last; rfl; exact absurd hidx (hlast rfl)
        have hnot_20_0 : ¬ (idx = 20 ∧ 0 ∈ L) := fun ⟨h20, h0L⟩ => by
          obtain ⟨i, hiS, hilt, h0eq⟩ := (hmem 0).mp h0L
          have hi0 : i = 0 := by have := hinv_id i (by omega); rw [← h0eq] at this; simpa using this.symm
          exact h0_20 ⟨hi0 ▸ hiS, h20 ▸ hidx⟩
        have hnot_in : (4 * idx) % 21 ∉ L := fun hm => by
          obtain ⟨i, _, hilt, heq⟩ := (hmem _).mp hm
          have h1 := hinv_id i (by omega); have h2 := hinv_id idx (by omega); rw [← heq] at h1; omega
        obtain ⟨LA, hLA1, hLA2, hLA3⟩ := ih true (((4 * idx) % 21) :: L) (by omega) (List.nodup_cons.mpr ⟨hnot_in, hnd⟩)
          (fun _ => by rw [show 21 - rem = idx + 1 by omega]; exact hSnc idx hidx)
          (fun v => by
            simp only [List.mem_cons, hmem]; constructor
            · rintro (rfl | ⟨i, hiS, hilt, rfl⟩); exact ⟨idx, hidx, by omega, rfl⟩; exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩; by_cases hie : i = idx; exact Or.inl (by rw [hie]); exact Or.inr ⟨i, hiS, by omega, rfl⟩)
        refine ⟨LA, hLA1, hLA2, fun hpr => ?_⟩
        unfold gen21No4; dsimp only; rw [if_neg hnot_pr]
        have hcond : (last || (idx == 20 && L.contains 0)) = false := by
          simp only [hlastf, Bool.false_or, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_cases h20 : idx = 20
          · exact Or.inr (Bool.eq_false_iff.mpr fun h0 => hnot_20_0 ⟨h20, List.contains_iff_mem.mp h0⟩)
          · exact Or.inl h20
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ (hLA3 hpr)
      · obtain ⟨LA, hLA1, hLA2, hLA3⟩ := ih false L (by omega) hnd (fun h => Bool.noConfusion h)
          (fun v => by
            rw [hmem]; constructor
            · rintro ⟨i, hiS, hilt, rfl⟩
              exact ⟨i, hiS, by omega, rfl⟩
            · rintro ⟨i, hiS, hilt, rfl⟩
              refine ⟨i, hiS, ?_, rfl⟩
              by_contra hge
              have hEq : i = idx := by omega
              exact hidx (by rw [← hEq]; exact hiS))
        refine ⟨LA, hLA1, hLA2, fun hpr => ?_⟩
        unfold gen21No4; dsimp only; rw [if_neg hnot_pr]
        exact List.mem_append_left _ (hLA3 hpr)
  exact hmain 21 false [] (le_refl _) (by simp) (fun h => Bool.noConfusion h) (fun v => by simp)

/-- **Sharp `L = 13` C1 Asymmetric Cap:** `d(u, O) >= 6 → d(v, O) ≤ 3`. -/
theorem thm_c1_L13_64 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 13 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 11 ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin 13)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 13)).filter (fun x => G.Adj v (f x))
    6 ≤ A.card → B.card ≤ 3 := by
  intro Afin Bfin hA6
  rcases pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  rw [hAeq] at hA6; rw [hBeq]
  exact small_pair_asym_dispatch (by omega) 10 (by decide) 6 4 (by omega) bt13_64_ok _ _
    hno4A hno4B hcrAB hcrBA hnc33 hA6

/-- **Sharp `L = 15` C1 Bound:** `min(d(u, O), d(v, O)) ≤ 5`. -/
theorem thm_c1_L15 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 15 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 13 ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin 15)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 15)).filter (fun x => G.Adj v (f x))
    min A.card B.card ≤ 5 := by
  intro Afin Bfin
  rcases pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  rw [hAeq, hBeq]
  exact small_pair_dispatch (by omega) 4 (by decide) 6 (by omega) false bt15_c1_ok _ _
    hno4A hno4B (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hcrAB hcrBA hnc33

/-- **Sharp `L = 17` C1 Asymmetric Cap:** `d(u, O) >= 8 → d(v, O) ≤ 6`. -/
theorem thm_c1_L17_86 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 17 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 15 ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin 17)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 17)).filter (fun x => G.Adj v (f x))
    8 ≤ A.card → B.card ≤ 6 := by
  intro Afin Bfin hA8
  rcases pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  rw [hAeq] at hA8; rw [hBeq]
  exact small_pair_asym_dispatch (by omega) 13 (by decide) 8 7 (by omega) bt17_87_ok _ _
    hno4A hno4B hcrAB hcrBA hnc33 hA8

/-- **Sharp `L = 21` C1 Bound:** `min(d(u, O), d(v, O)) ≤ 7`. -/
theorem thm_c1_L21 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Set V}
    (f : Fin 21 ↪ V) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno : ¬ (cycleGraph 19 ⊑ G.induce U))
    (u v : V) (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (hu_out : ∀ j, f j ≠ u) (hv_out : ∀ j, f j ≠ v) :
    let A := (Finset.univ : Finset (Fin 21)).filter (fun x => G.Adj u (f x))
    let B := (Finset.univ : Finset (Fin 21)).filter (fun x => G.Adj v (f x))
    min A.card B.card ≤ 7 := by
  intro Afin Bfin
  rcases pair_zmod_setup (by omega) f hmem hadj hno u v huU hvU huv hu_out hv_out with
    ⟨hAeq, hBeq, hno4A, hno4B, hcrAB, hcrBA, hnc33⟩
  rw [hAeq, hBeq]
  by_contra hgt; push Not at hgt
  have hA8 : 8 ≤ ((Finset.univ : Finset (ZMod 21)).filter (fun z => G.Adj u (f ⟨z.val, ZMod.val_lt z⟩))).card := by omega
  have hB8 : 8 ≤ ((Finset.univ : Finset (ZMod 21)).filter (fun z => G.Adj v (f ⟨z.val, ZMod.val_lt z⟩))).card := by omega
  set Az := (Finset.univ : Finset (ZMod 21)).filter (fun z => G.Adj u (f ⟨z.val, ZMod.val_lt z⟩))
  set Bz := (Finset.univ : Finset (ZMod 21)).filter (fun z => G.Adj v (f ⟨z.val, ZMod.val_lt z⟩))
  have hcase1 : ∀ (Au Bv : Finset (ZMod 21)),
      (∀ x ∈ Au, x + 4 ∉ Au) → (∀ y ∈ Bv, y + 4 ∉ Bv) → (∀ y ∈ Bv, y + 3 ∉ Bv) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bv, y1 + (k1 : ZMod 21) ∈ Au → ∀ y2 ∈ Bv, y2 + (k2 : ZMod 21) ∈ Au →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 21 - k2)) →
      (∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Au, y1 + (k1 : ZMod 21) ∈ Bv → ∀ y2 ∈ Au, y2 + (k2 : ZMod 21) ∈ Bv →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 21 - k2)) →
      8 ≤ Au.card → 8 ≤ Bv.card → False := by
    intro Au Bv h4A h4B h3B hcr1 hcr2 hAu8 hBv8
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < Bv.card)
    let B0 := Bv.image (fun y => y - b0)
    have h0B0 : (0 : ZMod 21) ∈ B0 := Finset.mem_image.mpr ⟨b0, hb0, sub_self b0⟩
    have hB0c : B0.card = Bv.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hB0_3 : ∀ y ∈ B0, y + 3 ∉ B0 := fun y hy h3 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h3
      exact h3B a ha (by convert hb using 1; linear_combination -hbe)
    have hB0_4 : ∀ y ∈ B0, y + 4 ∉ B0 := fun y hy h4 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
      exact h4B a ha (by convert hb using 1; linear_combination -hbe)
    obtain ⟨c0, hc0⟩ := bt21B_sound B0 h0B0 hB0_3 hB0_4 (by omega)
    let c := b0 + c0
    let As := Au.image (fun x => x - c)
    let Bs := Bv.image (fun y => y - c)
    have hAsc : As.card = Au.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hAs4 : ∀ x ∈ As, x + 4 ∉ As := fun x hx h4 => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
      exact h4A a ha (by convert hb using 1; linear_combination -hbe)
    have hcrS1 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ Bs, y1 + (k1 : ZMod 21) ∈ As → ∀ y2 ∈ Bs, y2 + (k2 : ZMod 21) ∈ As →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 21 - k2) := by
      intro k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A hw
      obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hy2
      obtain ⟨a1, ha1, h1e⟩ := Finset.mem_image.mp hy1A; obtain ⟨a2, ha2, h2e⟩ := Finset.mem_image.mp hy2A
      rw [show b2 - c - (b1 - c) = b2 - b1 by ring] at hw
      exact hcr1 k1 k2 hk1 hk2 hks b1 hb1 (by convert ha1 using 1; linear_combination -h1e)
        b2 hb2 (by convert ha2 using 1; linear_combination -h2e) hw
    have hcrS2 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
        ∀ y1 ∈ As, y1 + (k1 : ZMod 21) ∈ Bs → ∀ y2 ∈ As, y2 + (k2 : ZMod 21) ∈ Bs →
        ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 21 - k2) := by
      intro k1 k2 hk1 hk2 hks y1 hy1 hy1B y2 hy2 hy2B hw
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hy2
      obtain ⟨b1, hb1, h1e⟩ := Finset.mem_image.mp hy1B; obtain ⟨b2, hb2, h2e⟩ := Finset.mem_image.mp hy2B
      rw [show a2 - c - (a1 - c) = a2 - a1 by ring] at hw
      exact hcr2 k1 k2 hk1 hk2 hks a1 ha1 (by convert hb1 using 1; linear_combination -h1e)
        a2 ha2 (by convert hb2 using 1; linear_combination -h2e) hw
    have hmem_Bs : ∀ x : ℕ, (x : ZMod 21) + c0 ∈ B0 → (x : ZMod 21) ∈ Bs := fun x hx => by
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨b, hb, by dsimp only [c]; linear_combination hbe⟩
    obtain ⟨LA, hLA1, hLA2, hLA3⟩ := mem_gen21No4 (fun _ => true) As hAs4 (by omega)
    have hLA_mem := hLA3 rfl
    have hclose_base : ∀ (Bbase : List ℕ), bt21A_check Bbase = true →
        (∀ y ∈ Bbase, y < 21 ∧ (y : ZMod 21) ∈ Bs) → False := by
      intro Bbase hchk hBsub
      have hbad := List.all_eq_true.mp hchk LA hLA_mem
      have hc1 : cr6OkList 21 LA Bbase = true :=
        cr6OkList_of_zmod (by omega) As Bs hcrS1 LA Bbase hLA1 hBsub hLA2
      let Bs' : Finset (ZMod 21) := Bbase.toFinset.image (fun y : ℕ => (y : ZMod 21))
      have hBs'_sub : Bs' ⊆ Bs := fun z hz => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact (hBsub y (List.mem_toFinset.mp hy)).2
      have hc2 : cr6OkList 21 Bbase LA = true :=
        cr6OkList_of_zmod (by omega) Bs' As
          (fun k1 k2 hk1 hk2 hks y1 hy1 h1 y2 hy2 h2 => hcrS2 k1 k2 hk1 hk2 hks y1 hy1 (hBs'_sub h1) y2 hy2 (hBs'_sub h2))
          Bbase LA
          (fun y hy => ⟨(hBsub y hy).1, Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr hy, rfl⟩⟩)
          hLA1
          (fun x hx hx' => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
            have hv := congrArg ZMod.val hyx
            rw [ZMod.val_natCast_of_lt (hBsub y (List.mem_toFinset.mp hy)).1, ZMod.val_natCast_of_lt hx] at hv
            exact hv ▸ List.mem_toFinset.mp hy)
      simp [hc1, hc2] at hbad
    rcases hc0 with h1 | h2 | h3 | h4
    · exact hclose_base _ bt21A_ok1 (fun y hy => ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega, hmem_Bs y (h1 y hy)⟩)
    · exact hclose_base _ bt21A_ok2 (fun y hy => ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega, hmem_Bs y (h2 y hy)⟩)
    · exact hclose_base _ bt21A_ok3 (fun y hy => ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega, hmem_Bs y (h3 y hy)⟩)
    · exact hclose_base _ bt21A_ok4 (fun y hy => ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega, hmem_Bs y (h4 y hy)⟩)
  by_cases hB3 : ∃ y ∈ Bz, y + 3 ∈ Bz
  · by_cases hA3 : ∃ x ∈ Az, x + 3 ∈ Az
    · obtain ⟨b0, hb0, hb03⟩ := hB3
      let As := Az.image (fun x => x - b0)
      let Bs := Bz.image (fun y => y - b0)
      have hAsc : As.card = Az.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
      have hBsc : Bs.card = Bz.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
      have hAs4 : ∀ x ∈ As, x + 4 ∉ As := fun x hx h4 => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
        exact hno4A a ha (by convert hb using 1; linear_combination -hbe)
      have hBs4 : ∀ y ∈ Bs, y + 4 ∉ Bs := fun y hy h4 => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp h4
        exact hno4B a ha (by convert hb using 1; linear_combination -hbe)
      have h0Bs : (0 : ZMod 21) ∈ Bs := Finset.mem_image.mpr ⟨b0, hb0, sub_self b0⟩
      have h3Bs : (3 : ZMod 21) ∈ Bs := Finset.mem_image.mpr ⟨b0 + 3, hb03, by ring⟩
      have hcrS1 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
          ∀ y1 ∈ Bs, y1 + (k1 : ZMod 21) ∈ As → ∀ y2 ∈ Bs, y2 + (k2 : ZMod 21) ∈ As →
          ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 21 - k2) := by
        intro k1 k2 hk1 hk2 hks y1 hy1 hy1A y2 hy2 hy2A hw
        obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hy2
        obtain ⟨a1, ha1, h1e⟩ := Finset.mem_image.mp hy1A; obtain ⟨a2, ha2, h2e⟩ := Finset.mem_image.mp hy2A
        rw [show b2 - b0 - (b1 - b0) = b2 - b1 by ring] at hw
        exact hcrAB k1 k2 hk1 hk2 hks b1 hb1 (by convert ha1 using 1; linear_combination -h1e)
          b2 hb2 (by convert ha2 using 1; linear_combination -h2e) hw
      have hcrS2 : ∀ k1 k2 : ℕ, 1 ≤ k1 → 1 ≤ k2 → k1 + k2 = 6 →
          ∀ y1 ∈ As, y1 + (k1 : ZMod 21) ∈ Bs → ∀ y2 ∈ As, y2 + (k2 : ZMod 21) ∈ Bs →
          ¬ (k1 ≤ (y2 - y1).val ∧ (y2 - y1).val ≤ 21 - k2) := by
        intro k1 k2 hk1 hk2 hks y1 hy1 hy1B y2 hy2 hy2B hw
        obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hy1; obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hy2
        obtain ⟨b1, hb1, h1e⟩ := Finset.mem_image.mp hy1B; obtain ⟨b2, hb2, h2e⟩ := Finset.mem_image.mp hy2B
        rw [show a2 - b0 - (a1 - b0) = a2 - a1 by ring] at hw
        exact hcrBA k1 k2 hk1 hk2 hks a1 ha1 (by convert hb1 using 1; linear_combination -h1e)
          a2 ha2 (by convert hb2 using 1; linear_combination -h2e) hw
      have hncS : ∀ x ∈ As, x + 3 ∈ As → ∀ y ∈ Bs, y + 3 ∈ Bs → ¬ (3 ≤ (y - x).val ∧ (y - x).val ≤ 21 - 3) := by
        intro x hx hx3 y hy hy3 hw
        obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨a2, ha2, ha2e⟩ := Finset.mem_image.mp hx3
        obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨b2, hb2, hb2e⟩ := Finset.mem_image.mp hy3
        rw [show b1 - b0 - (a1 - b0) = b1 - a1 by ring] at hw
        exact hnc33 a1 ha1 (by convert ha2 using 1; linear_combination -ha2e)
          b1 hb1 (by convert hb2 using 1; linear_combination -hb2e) hw
      obtain ⟨LA, hLA1, hLA2, hLA3⟩ := mem_gen21No4 isH3Win21 As hAs4 (by omega)
      obtain ⟨LB, hLB1, hLB2, hLB3⟩ := mem_gen21No4 (fun LB => LB.contains 0 && LB.contains 3) Bs hBs4 (by omega)
      have hwinA : isH3Win21 LA = true := by
        unfold isH3Win21
        rw [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', List.any_eq_false]
        refine ⟨?_, ?_⟩
        · obtain ⟨x0, hx0, hx03⟩ := hA3
          let z0 : ZMod 21 := x0 - b0
          have hz0A : z0 ∈ As := Finset.mem_image.mpr ⟨x0, hx0, rfl⟩
          have hz03A : z0 + 3 ∈ As := Finset.mem_image.mpr ⟨x0 + 3, hx03, by dsimp only [z0]; ring⟩
          refine ⟨z0.val, hLA2 z0.val (ZMod.val_lt _) (by simpa using hz0A), List.contains_iff_mem.mpr ?_⟩
          refine hLA2 ((z0.val + 3) % 21) (Nat.mod_lt _ (by omega)) ?_
          rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]; simpa using hz03A
        · intro x hx hbad
          simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', Bool.or_eq_false_iff,
            beq_eq_false_iff_ne] at hbad
          have hxA := (hLA1 x hx).2; have hxlt := (hLA1 x hx).1
          have hx3A := (hLA1 _ hbad.1).2; rw [ZMod.natCast_mod, Nat.cast_add] at hx3A
          have hno_win := hncS (x : ZMod 21) hxA hx3A 0 h0Bs (by simpa using h3Bs)
          have hval : ((0 : ZMod 21) - (x : ZMod 21)).val = (21 - x) % 21 := by
            have hz : ((0 : ZMod 21) - (x : ZMod 21)) = (((21 - x) % 21 : ℕ) : ZMod 21) := by
              rw [ZMod.natCast_mod]
              have h1 : (((21 - x : ℕ) : ZMod 21)) + (x : ZMod 21) = 0 := by
                rw [← Nat.cast_add, show 21 - x + x = 21 by omega, ZMod.natCast_self]
              linear_combination -h1
            rw [hz, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
          rw [hval] at hno_win
          rcases hbad.2 with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h19⟩, h20⟩
          omega
      have h03B : (LB.contains 0 && LB.contains 3) = true := by
        simp only [Bool.and_eq_true, List.contains_iff_mem]
        exact ⟨hLB2 0 (by omega) h0Bs, hLB2 3 (by omega) h3Bs⟩
      have hbad := List.all_eq_true.mp (List.all_eq_true.mp bt21C2_ok LA (hLA3 hwinA)) LB (hLB3 h03B)
      have hnc_ok := nc33OkList_of_zmod (by omega) As Bs hncS LA LB hLA1 hLB1
      have hc1_ok := cr6OkList_of_zmod (by omega) As Bs hcrS1 LA LB hLA1 hLB1 hLA2
      have hc2_ok := cr6OkList_of_zmod (by omega) Bs As hcrS2 LB LA hLB1 hLA1 hLB2
      simp [hnc_ok, hc1_ok, hc2_ok] at hbad
    · push Not at hA3
      exact hcase1 Bz Az hno4B hno4A hA3 hcrBA hcrAB hB8 hA8
  · push Not at hB3
    exact hcase1 Az Bz hno4A hno4B hB3 hcrAB hcrBA hA8 hB8

end OddCycleLibC1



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

namespace OddProofSB1H2

open SimpleGraph Finset

private lemma copy_univ_iff {V : Type*} {G : SimpleGraph V} {L : ℕ} :
    SimpleGraph.cycleGraph L ⊑ G.induce (Set.univ : Set V) ↔ SimpleGraph.cycleGraph L ⊑ G := by
  constructor
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  · intro ⟨c⟩
    exact ⟨⟨⟨fun x => ⟨c x, Set.mem_univ _⟩, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (congrArg Subtype.val h)⟩⟩

private lemma sum_deg_of_pair_min {V : Type*} [DecidableEq V]
    (R : Finset V) (deg : V → ℕ) (M T : ℕ)
    (hM : ∀ v ∈ R, deg v ≤ M)
    (hmin : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → min (deg u) (deg v) ≤ T) :
    ∑ v ∈ R, deg v ≤ T * R.card + (M - T) := by
  by_cases hR0 : R = ∅
  · subst hR0; simp
  · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR0
    obtain ⟨u0, hu0R, hu0_max⟩ := Finset.exists_max_image R deg hRne
    have hsplit : ∑ v ∈ R, deg v = deg u0 + ∑ v ∈ R.erase u0, deg v := (Finset.add_sum_erase R deg hu0R).symm
    have hrest : ∑ v ∈ R.erase u0, deg v ≤ (R.card - 1) * T := by
      have hc : (R.erase u0).card = R.card - 1 := Finset.card_erase_of_mem hu0R
      calc ∑ v ∈ R.erase u0, deg v ≤ ∑ _v ∈ R.erase u0, T := Finset.sum_le_sum (fun v hv => by
            have hvR := (Finset.mem_erase.mp hv).2; have hne := (Finset.mem_erase.mp hv).1
            have hle := hu0_max v hvR; have hm := hmin u0 hu0R v hvR hne.symm
            have := min_choice (deg u0) (deg v); omega)
        _ = (R.card - 1) * T := by simp [hc]
    have h1 := hM u0 hu0R
    have hR1 : 1 ≤ R.card := Finset.card_pos.mpr hRne
    have hid : T + (R.card - 1) * T = T * R.card := by
      calc T + (R.card - 1) * T = T * (1 + (R.card - 1)) := by ring
        _ = T * R.card := by rw [show 1 + (R.card - 1) = R.card by omega]
    rw [hsplit]; omega

private lemma crR_cycle_bound {m L : ℕ} [NeZero L]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (U : Set (Fin m)) (k d : ℕ) (hk : 5 ≤ k) (hd_lo : 2 ≤ d) (hd_ev : d % 2 = 0)
    (hL_eq : L = 2 * k + 1 + d)
    (f : Fin L ↪ Fin m) (hmem : ∀ j, f j ∈ U) (hadj : ∀ j, G.Adj (f j) (f (j + 1)))
    (hno_all : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L → ¬ (cycleGraph L' ⊑ G.induce U))
    (S : Finset (Fin m)) (hSU : ∀ v ∈ S, v ∈ U) (hdisj : ∀ v ∈ S, ∀ i : Fin L, f i ≠ v) :
    let a0 := min ((L - 1) / 2) ((4 * L) / (d + 6))
    let crR := fun r => if d = 2 ∧ L = 13 then 32 * r + 16 else if d = 2 ∧ L = 15 then 40 * r + 16 else if d = 2 ∧ L = 17 then 56 * r + 8 else if d = 2 ∧ L = 19 then 56 * r + 16 else if d = 2 ∧ L = 21 then 56 * r + 24 else min (8 * a0 * r) ((3 * L + 14) * r + L)
    (∀ v ∈ S, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ a0) ∧
    (∀ R ⊆ S, 8 * ∑ v ∈ R, (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ crR R.card) := by
  intro a0 crR
  have hsingle : ∀ v ∈ S, 2 * (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ L - 1 ∧ (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card ≤ a0 := by
    intro v hv
    have h12 := OddCycleLibC1.external_deg_bound (by omega) hd_ev hd_lo hL_eq f hmem hadj hno_all v (hSU v hv) (hdisj v hv)
    refine ⟨h12.1, le_min (by omega) ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h12.2))⟩
  have hno_pred : ¬ (cycleGraph (L - 2) ⊑ G.induce U) :=
    hno_all (L - 2) ⟨k + d / 2 - 1, by omega⟩ (by omega) (by omega)
  refine ⟨fun v hv => (hsingle v hv).2, fun R hRS => ?_⟩
  let deg : Fin m → ℕ := fun v => (Finset.univ.filter (fun i : Fin L => G.Adj v (f i))).card
  dsimp only [crR]
  split_ifs with h13 h15 h17 h19 h21
  · rcases h13 with ⟨rfl, rfl⟩
    have hsum := sum_deg_of_pair_min R deg 6 4 (fun v hv => by have := (hsingle v (hRS hv)).1; dsimp only [deg]; omega)
      (fun u hu v hv huv => OddCycleLibC1.thm_c1_L13 f hmem hadj hno_pred u v (hSU u (hRS hu)) (hSU v (hRS hv)) huv (hdisj u (hRS hu)) (hdisj v (hRS hv)))
    change 8 * ∑ v ∈ R, deg v ≤ 32 * R.card + 16; omega
  · rcases h15 with ⟨rfl, rfl⟩
    have hsum := sum_deg_of_pair_min R deg 7 5 (fun v hv => by have := (hsingle v (hRS hv)).1; dsimp only [deg]; omega)
      (fun u hu v hv huv => OddCycleLibC1.thm_c1_L15 f hmem hadj hno_pred u v (hSU u (hRS hu)) (hSU v (hRS hv)) huv (hdisj u (hRS hu)) (hdisj v (hRS hv)))
    change 8 * ∑ v ∈ R, deg v ≤ 40 * R.card + 16; omega
  · rcases h17 with ⟨rfl, rfl⟩
    by_cases hR0 : R = ∅
    · subst hR0; simp
    · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR0
      obtain ⟨u0, hu0R, hu0_max⟩ := Finset.exists_max_image R deg hRne
      have hsplit : ∑ v ∈ R, deg v = deg u0 + ∑ v ∈ R.erase u0, deg v := (Finset.add_sum_erase R deg hu0R).symm
      have hu0_le8 : deg u0 ≤ 8 := by have := (hsingle u0 (hRS hu0R)).1; dsimp only [deg]; omega
      by_cases hu0_8 : 8 ≤ deg u0
      · have hrest : ∑ v ∈ R.erase u0, deg v ≤ (R.card - 1) * 6 := by
          have hc : (R.erase u0).card = R.card - 1 := Finset.card_erase_of_mem hu0R
          calc ∑ v ∈ R.erase u0, deg v ≤ ∑ _v ∈ R.erase u0, 6 := Finset.sum_le_sum (fun v hv =>
                OddCycleLibC1.thm_c1_L17_86 f hmem hadj hno_pred u0 v (hSU u0 (hRS hu0R)) (hSU v (hRS (Finset.mem_erase.mp hv).2))
                  (Finset.mem_erase.mp hv).1.symm (hdisj u0 (hRS hu0R)) (hdisj v (hRS (Finset.mem_erase.mp hv).2)) hu0_8)
            _ = (R.card - 1) * 6 := by simp [hc]
        have hR1 : 1 ≤ R.card := Finset.card_pos.mpr hRne
        change 8 * ∑ v ∈ R, deg v ≤ 56 * R.card + 8; rw [hsplit]; omega
      · have htot : ∑ v ∈ R, deg v ≤ R.card * 7 := by
          calc ∑ v ∈ R, deg v ≤ ∑ _v ∈ R, 7 := Finset.sum_le_sum (fun v hv => by have := hu0_max v hv; omega)
            _ = R.card * 7 := by simp
        change 8 * ∑ v ∈ R, deg v ≤ 56 * R.card + 8; omega
  · rcases h19 with ⟨rfl, rfl⟩
    have hsum := sum_deg_of_pair_min R deg 9 7 (fun v hv => by have := (hsingle v (hRS hv)).1; dsimp only [deg]; omega)
      (fun u hu v hv huv => (OddCycleLibC1.thm_c1_L19_sharp f hmem hadj hno_pred u v (hSU u (hRS hu)) (hSU v (hRS hv)) huv (hdisj u (hRS hu)) (hdisj v (hRS hv))).1)
    change 8 * ∑ v ∈ R, deg v ≤ 56 * R.card + 16; omega
  · rcases h21 with ⟨rfl, rfl⟩
    have hsum := sum_deg_of_pair_min R deg 10 7 (fun v hv => by have := (hsingle v (hRS hv)).1; dsimp only [deg]; omega)
      (fun u hu v hv huv => OddCycleLibC1.thm_c1_L21 f hmem hadj hno_pred u v (hSU u (hRS hu)) (hSU v (hRS hv)) huv (hdisj u (hRS hu)) (hdisj v (hRS hv)))
    change 8 * ∑ v ∈ R, deg v ≤ 56 * R.card + 24; omega
  · refine le_min ?_ ?_
    · have h1 : ∑ v ∈ R, deg v ≤ R.card * a0 := by
        calc ∑ v ∈ R, deg v ≤ ∑ _v ∈ R, a0 := Finset.sum_le_sum (fun v hv => (hsingle v (hRS hv)).2)
          _ = R.card * a0 := by simp
      have h2 : 8 * (R.card * a0) = 8 * a0 * R.card := by ring
      change 8 * ∑ v ∈ R, deg v ≤ 8 * a0 * R.card; omega
    · have h1 : 8 * ∑ v ∈ R, deg v ≤ R.card * (3 * L + 14) + L := by
        refine OddEdgeSplit.cross_sum_of_c1_pair_14 R deg L (fun v hv => (hsingle v (hRS hv)).1) ?_
        intro u hu v hv huv
        exact OddCycleLibC1.thm_c1_pair_bound_14 (by omega) f hmem hadj hno_pred u v (hSU u (hRS hu)) (hSU v (hRS hv)) huv (hdisj u (hRS hu)) (hdisj v (hRS hv))
      have h2 : R.card * (3 * L + 14) = (3 * L + 14) * R.card := mul_comm _ _
      change 8 * ∑ v ∈ R, deg v ≤ (3 * L + 14) * R.card + L; omega

theorem solve_sb1_h2 : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro n m hn hn39 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  dsimp only
  rcases hodd with ⟨k, rfl⟩
  have hk : 5 ≤ k := by omega
  have hno_univ : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce Set.univ) :=
    fun L' ho hlo hlt hc => hm1 L' hlo hlt ho (copy_univ_iff.mp hc)
  let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
  have hf2_mem : ∀ j : Fin L2, f2 j ∈ U1 := fun j ⟨i, hi⟩ => hd i j hi
  have hno_U1 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) :=
    fun L' ho hlo hlt hc => hm2 L' hlo hlt ho hc
  let S : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
  have hSU1 : ∀ v ∈ S, v ∈ U1 := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hdisj1 : ∀ v ∈ S, ∀ i : Fin L1, f1 i ≠ v := fun v hv i h => (Finset.mem_filter.mp hv).2.1 ⟨i, h⟩
  have hdisj2 : ∀ v ∈ S, ∀ j : Fin L2, f2 j ≠ v := fun v hv j h => (Finset.mem_filter.mp hv).2.2 ⟨j, h⟩
  have hd1e : (L1 - (2 * k + 1)) % 2 = 0 := by rcases ho1 with ⟨q, rfl⟩; omega
  have hd2e : (L2 - (2 * k + 1)) % 2 = 0 := by rcases ho2 with ⟨q, rfl⟩; omega
  have hb1 := crR_cycle_bound G Set.univ k (L1 - (2 * k + 1)) hk (by omega) hd1e (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_univ S (fun _ _ => Set.mem_univ _) hdisj1
  have hb2 := crR_cycle_bound G U1 k (L2 - (2 * k + 1)) hk (by omega) hd2e (by omega) f2 hf2_mem hf2 hno_U1 S hSU1 hdisj2
  exact ⟨fun v hv => ⟨hb1.1 v hv, hb2.1 v hv⟩, fun R hRS => ⟨hb1.2 R hRS, hb2.2 R hRS⟩⟩

end OddProofSB1H2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := OddProofSB1H2.solve_sb1_h2
