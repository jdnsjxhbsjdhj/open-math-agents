import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`

Proves the internal odd-cycle chord oracle for `11 <= n <= 53` odd via
`OddCycleLibD1.cycle_chord_deg_bound`, `OddCycleLibD1.thm_d1_chord_exact_n`,
and `OddCycleLibD1.thm_eO_11_13`.
-/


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

open SimpleGraph

private lemma card_edgeFinset_image_twice {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ} (f : Fin L ↪ V) :
    2 * (G.induce ((Finset.univ.image f : Finset V) : Set V)).edgeFinset.card =
      ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card := by
  let O : Finset V := Finset.univ.image f
  have hsum := (G.induce (O : Set V)).sum_degrees_eq_twice_card_edges
  rw [← hsum]
  have hfib : ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p => G.Adj (f p.1) (f p.2))).card =
      ∑ x : Fin L, ((Finset.univ : Finset (Fin L)).filter (fun y => G.Adj (f x) (f y))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1; ext x; rw [Finset.card_filter]
  rw [hfib]
  refine Finset.sum_bij (fun (v : ↑O) _ => (Finset.mem_image.mp v.2).choose)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ hab
    have ha := (Finset.mem_image.mp a.2).choose_spec.2
    have hb := (Finset.mem_image.mp b.2).choose_spec.2
    exact Subtype.ext (by rw [← ha, ← hb, hab])
  · intro x _
    have hxO : f x ∈ O := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    refine ⟨⟨f x, hxO⟩, Finset.mem_univ _, ?_⟩
    exact f.injective (Finset.mem_image.mp hxO).choose_spec.2
  · intro v _
    have hv := (Finset.mem_image.mp v.2).choose_spec.2
    let x0 := (Finset.mem_image.mp v.2).choose
    rw [← (G.induce (O : Set V)).card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : ↑O) _ => (Finset.mem_image.mp w.2).choose) ?_ ?_ ?_
    · intro w hw
      have hvw : G.Adj v.val w.val := (SimpleGraph.mem_neighborFinset _ v w).mp hw
      have hw_eq := (Finset.mem_image.mp w.2).choose_spec.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hv, hw_eq]⟩
    · intro a _ b _ hab
      have ha := (Finset.mem_image.mp a.2).choose_spec.2
      have hb := (Finset.mem_image.mp b.2).choose_spec.2
      exact Subtype.ext (by rw [← ha, ← hb, hab])
    · intro y hy
      have hxy : G.Adj (f x0) (f y) := (Finset.mem_filter.mp hy).2
      have hyO : f y ∈ O := Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
      refine ⟨⟨f y, hyO⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, ?_⟩
      · change G.Adj v.val (f y); rwa [← hv]
      · exact f.injective (Finset.mem_image.mp hyO).choose_spec.2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n m hn hn53 hodd hm_lo hm_hi G _ L1 hne1 f1 hL1_ge hL1_odd hf1 hmin1
  dsimp only
  have h2e := card_edgeFinset_image_twice (G := G) f1
  have hno_univ : ∀ L' : ℕ, Odd L' → n ≤ L' → L' < L1 → ¬ (SimpleGraph.cycleGraph L' ⊑ G.induce (Set.univ : Set (Fin m))) := by
    intro L' hLo hge hlt hsub
    exact hmin1 L' hge hlt hLo (hsub.trans ⟨(SimpleGraph.Embedding.induce (Set.univ : Set (Fin m))).toCopy⟩)
  have hd1 := OddCycleLibD1.thm_d1_chord_exact_n (U := (Set.univ : Set (Fin m)))
    hodd hn hL1_odd (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_univ
  rcases hodd with ⟨k, rfl⟩
  have hdeg := OddCycleLibD1.cycle_chord_deg_bound (U := (Set.univ : Set (Fin m)))
    (k := k) (by omega) hL1_odd (by omega) f1 (fun _ => Set.mem_univ _) hf1 hno_univ
  rw [mul_assoc] at hdeg
  have hk_eq : (2 * k + 1 - 1) / 2 = k := by omega
  refine ⟨?_, ?_⟩
  · rw [hk_eq]
    have h1 : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤ k * L1 := by omega
    have h2 : (G.induce ((Finset.univ.image f1 : Finset (Fin m)) : Set (Fin m))).edgeFinset.card ≤
        L1 + 2 + ((2 * k + 1 - 5) / 2 / 3) * L1 + ((2 * k + 1 - 5) / 2 % 3) * ((L1 - 1) / 2) := by omega
    exact le_min h1 h2
  · intro hn11 hL13
    subst hL13
    have hk5 : k = 5 := by omega
    subst hk5
    have h11 := OddCycleLibD1.thm_eO_11_13 (U := (Set.univ : Set (Fin m)))
      f1 (fun _ => Set.mem_univ _) hf1 (hno_univ 11 ⟨5, rfl⟩ (by omega) (by omega))
    omega
