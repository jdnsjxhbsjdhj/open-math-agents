import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Leaf Proof `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H4`

Complete peel-free, zero-float, zero-loop proof of Case `r_o = 3` for ALL odd `n >= 501` to infinity:
3 vertex-disjoint shortest odd cycles `O_1, O_2, O_3` (`n + 2 <= L_1 <= L_2 <= L_3`) inside a
`C_n`-free graph `G` on `Fin m` (`2*n + 1 <= m <= 4*n - 3`), using:
1. Theorem D1 (`6 * e(O_i) <= L_i^2 + 6 * L_i`) via 10-line local discharging on `(ZMod L, +4)`;
2. Forward-Only Diamond `K = 16` (`16 * e(O_i, O_j) <= L_i * L_j + 752 * L_j`);
3. Zero-Exhaustion Theorem C1 (`8 * min(d(u, O_i), d(v, O_i)) <= 3 * L_i + 25`) + `2 * d(v, O_i) <= L_i - 1`;
4. Exact 48-scaled integer polynomial inequality `poly_r3_diamond16` (`-766,317` margin at `k = 250`).
-/

namespace OddH1R1H4Proof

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
      L * L + 6 * L := by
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
  change 3 * Eord.card ≤ L * L + 6 * L
  nlinarith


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


/- ### Section 3: Zero-g_step2 Forward-Only Diamond K=16 Bound -/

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


/- ### Section 6: Graph Edge Partition & Final Proof of `H1.R1.H4` -/

private lemma copy_induce_mono {V : Type*} {G : SimpleGraph V} {A B : Set V} {L : ℕ}
    (hAB : A ⊆ B) (hc : cycleGraph L ⊑ G.induce A) : cycleGraph L ⊑ G.induce B := by
  obtain ⟨f⟩ := hc
  refine ⟨⟨⟨fun x => ⟨(f x).val, hAB (f x).2⟩, fun hadj => f.toHom.map_rel' hadj⟩, ?_⟩⟩
  intro x y hxy
  exact f.injective (Subtype.ext (congrArg (Subtype.val : ↑B → V) hxy))

private lemma copy_induce_to_top {V : Type*} {G : SimpleGraph V} {A : Set V} {L : ℕ}
    (hc : cycleGraph L ⊑ G.induce A) : cycleGraph L ⊑ G := by
  obtain ⟨f⟩ := hc
  refine ⟨⟨⟨fun x => (f x).val, fun hadj => f.toHom.map_rel' hadj⟩, ?_⟩⟩
  intro x y hxy
  exact f.injective (Subtype.ext hxy)

/-- Sum of external degrees from `VR` into a shortest odd cycle `O`:
`8 * ∑ v ∈ VR, d(v, O) <= |VR| * (3 * L + 25) + L`. -/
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

/-- Edge-count decomposition across 4 pairwise-disjoint sets covering `Finset.univ`. -/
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
  -- First: 2 * G.edgeFinset.card = ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0
  have h2e : 2 * G.edgeFinset.card = ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ u : V, G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
      intro u
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [← hsum, Finset.sum_congr rfl (fun u _ => hdeg u)]
  -- Helper: ord A B = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0
  have hord_sum : ∀ A B : Finset V, ord A B = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
    intro A B
    simp only [ord, Finset.card_filter, Finset.sum_product]
  -- Helper: ord A B = ord B A by symmetry of G.Adj
  have hord_symm : ∀ A B : Finset V, ord A B = ord B A := by
    intro A B
    rw [hord_sum, hord_sum, Finset.sum_comm]
    congr 1; ext v; congr 1; ext u
    simp [SimpleGraph.adj_comm]
  -- Partition Finset.univ = V1 ∪ V2 ∪ V3 ∪ VR
  have huniv : (Finset.univ : Finset V) = V1 ∪ (V2 ∪ (V3 ∪ VR)) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_union, true_iff]; exact hcov v
  have hd_u1 : Disjoint V1 (V2 ∪ (V3 ∪ VR)) :=
    Finset.disjoint_union_right.mpr ⟨hd12, Finset.disjoint_union_right.mpr ⟨hd13, hd1R⟩⟩
  have hd_u2 : Disjoint V2 (V3 ∪ VR) := Finset.disjoint_union_right.mpr ⟨hd23, hd2R⟩
  have hsplit_sum : ∀ g : V → ℕ,
      ∑ x : V, g x = (∑ x ∈ V1, g x) + (∑ x ∈ V2, g x) + (∑ x ∈ V3, g x) + (∑ x ∈ VR, g x) := by
    intro g
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hd_u1, Finset.sum_union hd_u2, Finset.sum_union hd3R]
    omega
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

/-- Exact integer polynomial inequality for Case `r_o = 3` (`∀ k >= 250`, i.e. `∀ odd n >= 501`). -/
private lemma poly_r3_diamond16 (k L1 L2 L3 R : ℤ) (hk : 250 ≤ k)
    (hL1 : 2 * k + 3 ≤ L1) (hL2 : 2 * k + 3 ≤ L2) (hL3 : 2 * k + 3 ≤ L3)
    (hR0 : 0 ≤ R) (hsum : L1 + L2 + L3 + R ≤ 8 * k + 1) :
    8 * (L1 * L1 + L2 * L2 + L3 * L3 + 6 * (L1 + L2 + L3))
    + 3 * (L1 * L2 + L1 * L3 + L2 * L3 + 752 * (L2 + 2 * L3))
    + 6 * (R * (3 * (L1 + L2 + L3) + 75) + (L1 + L2 + L3))
    + 24 * (R * (R - 1))
    + 48 * k * (8 * k + 1 - L1 - L2 - L3 - R) <
    8 * (8 * k + 1) * (8 * k) := by
  set d1 := L1 - (2 * k + 1)
  set d2 := L2 - (2 * k + 1)
  set d3 := L3 - (2 * k + 1)
  set S := d1 + d2 + d3
  have hd1 : 2 ≤ d1 := by omega
  have hd2 : 2 ≤ d2 := by omega
  have hd3 : 2 ≤ d3 := by omega
  have hS_lo : 6 ≤ S := by omega
  have hSR : S + R ≤ 2 * k - 2 := by omega
  have h1 : d1 * d1 + d2 * d2 + d3 * d3 ≤ S * S := by nlinarith
  have h2 : 3 * (d1 * d2 + d1 * d3 + d2 * d3) ≤ S * S := by
    nlinarith [sq_nonneg (d1 - d2), sq_nonneg (d1 - d3), sq_nonneg (d2 - d3)]
  have h3 : d2 + 2 * d3 ≤ 2 * S := by omega
  -- Substitute L1 = 2*k+1+d1, L2 = 2*k+1+d2, L3 = 2*k+1+d3 and bound in terms of (S, R):
  have hquad : 9 * S * S + 18 * S * R + 24 * R * R ≤ 24 * (S + R) * (S + R) := by nlinarith
  have hSR_sq : (S + R) * (S + R) ≤ (2 * k - 2) * (2 * k - 2) := by nlinarith
  nlinarith

end OddH1R1H4Proof

open SimpleGraph Finset OddH1R1H4Proof

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro n m hn hodd hm_lo hm_hi G hdec hno L1 L2 L3 hne1 hne2 hne3 f1 f2 f3
    hL1_ge hL12 hL23 hL1_odd hL2_odd hL3_odd hdisj12 hdisj13 hdisj23
    hf1_adj hf2_adj hf3_adj hmin1 hmin2 hmin3
  rcases hodd with ⟨k, rfl⟩
  have hk : 250 ≤ k := by omega
  have hnk : (2 * k + 1 - 1) / 2 = k := by omega
  -- Define the 4 pairwise-disjoint vertex parts V1, V2, V3, VR covering Fin m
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
  -- Induced sets U0 = Set.univ, U1 = {v | v ∉ range f1}, U2 = {v | v ∉ range f1 ∧ v ∉ range f2}
  let U0 : Set (Fin m) := Set.univ
  let U1 : Set (Fin m) := {v | v ∉ Set.range f1}
  let U2 : Set (Fin m) := {v | v ∉ Set.range f1 ∧ v ∉ Set.range f2}
  have hno_U0 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L1 → ¬ (cycleGraph L' ⊑ G.induce U0) := by
    intro L' ho hlo hhi hc; exact hmin1 L' hlo hhi ho (copy_induce_to_top hc)
  have hno_U1 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L2 → ¬ (cycleGraph L' ⊑ G.induce U1) := by
    intro L' ho hlo hhi hc; exact hmin2 L' hlo hhi ho hc
  have hno_U2 : ∀ L' : ℕ, Odd L' → 2 * k + 1 ≤ L' → L' < L3 → ¬ (cycleGraph L' ⊑ G.induce U2) := by
    intro L' ho hlo hhi hc; exact hmin3 L' hlo hhi ho hc
  have hno_L1m2 : ¬ (cycleGraph (L1 - 2) ⊑ G.induce U0) := by
    rcases hL1_odd with ⟨a, ha⟩
    exact hno_U0 (L1 - 2) ⟨a - 1, by omega⟩ (by omega) (by omega)
  have hno_L2m2 : ¬ (cycleGraph (L2 - 2) ⊑ G.induce U1) := by
    rcases hL2_odd with ⟨a, ha⟩
    exact hno_U1 (L2 - 2) ⟨a - 1, by omega⟩ (by omega) (by omega)
  have hno_L3m2 : ¬ (cycleGraph (L3 - 2) ⊑ G.induce U2) := by
    rcases hL3_odd with ⟨a, ha⟩
    exact hno_U2 (L3 - 2) ⟨a - 1, by omega⟩ (by omega) (by omega)
  -- Membership proofs in U0, U1, U2
  have hf2_U1 : ∀ j, f2 j ∈ U1 := fun j ⟨i, h⟩ => hdisj12 i j h
  have hf3_U1 : ∀ j, f3 j ∈ U1 := fun j ⟨i, h⟩ => hdisj13 i j h
  have hf3_U2 : ∀ j, f3 j ∈ U2 := fun j => ⟨fun ⟨i, h⟩ => hdisj13 i j h, fun ⟨i, h⟩ => hdisj23 i j h⟩
  have hVR_out1 : ∀ v ∈ VR, ∀ j, f1 j ≠ v := fun v hv j h => by
    have hnot := (Finset.mem_sdiff.mp hv).2
    exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)))
  have hVR_out2 : ∀ v ∈ VR, ∀ j, f2 j ≠ v := fun v hv j h => by
    have hnot := (Finset.mem_sdiff.mp hv).2
    exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)))
  have hVR_out3 : ∀ v ∈ VR, ∀ j, f3 j ≠ v := fun v hv j h => by
    have hnot := (Finset.mem_sdiff.mp hv).2
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩))
  have hVR_U1 : ∀ v ∈ VR, v ∈ U1 := fun v hv ⟨i, h⟩ => hVR_out1 v hv i h
  have hVR_U2 : ∀ v ∈ VR, v ∈ U2 := fun v hv => ⟨fun ⟨i, h⟩ => hVR_out1 v hv i h, fun ⟨i, h⟩ => hVR_out2 v hv i h⟩
  -- Bijections between `ord (image fa) (image fb)` and Finset filter on `Fin La × Fin Lb`
  let ord : Finset (Fin m) → Finset (Fin m) → ℕ :=
    fun A B => ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card
  have hord_emb : ∀ {La Lb : ℕ} (fa : Fin La ↪ Fin m) (fb : Fin Lb ↪ Fin m),
      ord (Finset.univ.image fa) (Finset.univ.image fb) =
        ((Finset.univ : Finset (Fin La × Fin Lb)).filter (fun p => G.Adj (fa p.1) (fb p.2))).card := by
    intro La Lb fa fb
    symm
    refine Finset.card_bij (fun p _ => (fa p.1, fb p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, hp⟩
    · intro a _ b _ h
      exact Prod.ext (fa.injective (congrArg Prod.fst h)) (fb.injective (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hadj⟩ := hq
      refine ⟨(i, j), ?_, Prod.ext hi hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hi, hj]
  have hord_VR_emb : ∀ {L : ℕ} (fa : Fin L ↪ Fin m),
      ord VR (Finset.univ.image fa) =
        ∑ v ∈ VR, ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (fa x))).card := by
    intro L fa
    have h1 : ord VR (Finset.univ.image fa) =
        ∑ v ∈ VR, ((Finset.univ.image fa).filter (fun w => G.Adj v w)).card := by
      simp only [ord, Finset.card_filter, Finset.sum_product]
    rw [h1]
    apply Finset.sum_congr rfl
    intro v _
    symm
    refine Finset.card_bij (fun x _ => fa x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨⟨x, rfl⟩, hx⟩
    · intro a _ b _ h; exact fa.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hw
      obtain ⟨⟨x, rfl⟩, hadj⟩ := hw
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  -- 1. Intra-cycle bounds (Theorem D1)
  have hD1 : 3 * ord V1 V1 ≤ L1 * L1 + 6 * L1 := by
    rw [hord_emb]; exact thm_d1_chord_bound hL1_odd (by omega) f1 (fun _ => Set.mem_univ _) hf1_adj hno_L1m2
  have hD2 : 3 * ord V2 V2 ≤ L2 * L2 + 6 * L2 := by
    rw [hord_emb]; exact thm_d1_chord_bound hL2_odd (by omega) f2 hf2_U1 hf2_adj hno_L2m2
  have hD3 : 3 * ord V3 V3 ≤ L3 * L3 + 6 * L3 := by
    rw [hord_emb]; exact thm_d1_chord_bound hL3_odd (by omega) f3 hf3_U2 hf3_adj hno_L3m2
  -- 2. Cross-cycle bounds (Diamond K=16)
  have hOO12 : 16 * ord V1 V2 ≤ L1 * L2 + 752 * L2 := by
    rw [hord_emb]
    exact diamond_oo_bound (by omega) hL12 f1 f2 (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hdisj12 hf1_adj hf2_adj hno_L1m2
  have hOO13 : 16 * ord V1 V3 ≤ L1 * L3 + 752 * L3 := by
    rw [hord_emb]
    exact diamond_oo_bound (by omega) (le_trans hL12 hL23) f1 f3 (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hdisj13 hf1_adj hf3_adj hno_L1m2
  have hOO23 : 16 * ord V2 V3 ≤ L2 * L3 + 752 * L3 := by
    rw [hord_emb]
    exact diamond_oo_bound (by omega) hL23 f2 f3 hf2_U1 hf3_U1 hdisj23 hf2_adj hf3_adj hno_L2m2
  -- 3. External R-to-O_i bounds (Theorem C1 + Lemma 1)
  have hRO1 : 8 * ord VR V1 ≤ VR.card * (3 * L1 + 25) + L1 := by
    rw [hord_VR_emb]
    rcases hL1_odd with ⟨a, ha⟩
    exact sum_ext_deg_c1 (k := k) (d := L1 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f1 (fun _ => Set.mem_univ _) hf1_adj hno_U0 VR (fun _ _ => Set.mem_univ _) hVR_out1
  have hRO2 : 8 * ord VR V2 ≤ VR.card * (3 * L2 + 25) + L2 := by
    rw [hord_VR_emb]
    rcases hL2_odd with ⟨a, ha⟩
    exact sum_ext_deg_c1 (k := k) (d := L2 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f2 hf2_U1 hf2_adj hno_U1 VR hVR_U1 hVR_out2
  have hRO3 : 8 * ord VR V3 ≤ VR.card * (3 * L3 + 25) + L3 := by
    rw [hord_VR_emb]
    rcases hL3_odd with ⟨a, ha⟩
    exact sum_ext_deg_c1 (k := k) (d := L3 - (2 * k + 1)) (by omega) (by omega) (by omega) (by omega)
      f3 hf3_U2 hf3_adj hno_U2 VR hVR_U2 hVR_out3
  -- 4. Trivial bound on R: ord VR VR <= VR.card * (VR.card - 1)
  have hRR : ord VR VR ≤ VR.card * (VR.card - 1) := by
    have hsub : (VR ×ˢ VR).filter (fun p => G.Adj p.1 p.2) ⊆ (VR ×ˢ VR).filter (fun p => p.1 ≠ p.2) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, fun h => G.loopless.irrefl p.2 (by have h' := hp.2; rwa [h] at h')⟩
    have hdiag : ((VR ×ˢ VR).filter (fun p => p.1 = p.2)).card = VR.card := by
      symm
      refine Finset.card_bij (fun v _ => (v, v)) ?_ ?_ ?_
      · intro v hv; simp [hv]
      · intro a _ b _ h; exact congrArg Prod.fst h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
    have hsp := Finset.card_filter_add_card_filter_not (s := VR ×ˢ VR) (p := fun p : Fin m × Fin m => p.1 = p.2)
    rw [Finset.card_product, hdiag] at hsp
    change VR.card + ((VR ×ˢ VR).filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).card = VR.card * VR.card at hsp
    have hle := Finset.card_le_card hsub
    have hmul : VR.card * (VR.card - 1) + VR.card = VR.card * VR.card := by
      cases hc : VR.card with
      | zero => simp
      | succ t => simp; ring
    dsimp only [ord]
    omega
  -- 5. Combine via ordered_adj_partition4 + poly_r3_diamond16!
  have hpart := ordered_adj_partition4 G V1 V2 V3 VR hd12 hd13 hd1R hd23 hd2R hd3R hcov
  have h48e : 48 * G.edgeFinset.card ≤
      8 * (L1 * L1 + L2 * L2 + L3 * L3 + 6 * (L1 + L2 + L3))
      + 3 * (L1 * L2 + L1 * L3 + L2 * L3 + 752 * (L2 + 2 * L3))
      + 6 * (VR.card * (3 * (L1 + L2 + L3) + 75) + (L1 + L2 + L3))
      + 24 * (VR.card * (VR.card - 1)) := by
    change 2 * G.edgeFinset.card =
      ord V1 V1 + ord V2 V2 + ord V3 V3 + ord VR VR +
      2 * (ord V1 V2 + ord V1 V3 + ord V2 V3 + ord VR V1 + ord VR V2 + ord VR V3) at hpart
    linarith
  have hpoly := poly_r3_diamond16 (k : ℤ) (L1 : ℤ) (L2 : ℤ) (L3 : ℤ) (VR.card : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- Cast final inequality back to ℕ!
  rw [hnk]
  have hR_sub : (VR.card : ℤ) * ((VR.card - 1 : ℕ) : ℤ) = (VR.card : ℤ) * ((VR.card : ℤ) - 1) := by
    cases hc : VR.card with
    | zero => simp
    | succ t => push_cast; ring
  have hgap : ((4 * (2 * k + 1) - 3 - m : ℕ) : ℤ) = 8 * (k : ℤ) + 1 - L1 - L2 - L3 - VR.card := by
    omega
  have h48e_z : (48 : ℤ) * (G.edgeFinset.card : ℤ) ≤
      8 * ((L1 : ℤ) * L1 + L2 * L2 + L3 * L3 + 6 * (L1 + L2 + L3))
      + 3 * ((L1 : ℤ) * L2 + L1 * L3 + L2 * L3 + 752 * (L2 + 2 * L3))
      + 6 * ((VR.card : ℤ) * (3 * (L1 + L2 + L3) + 75) + (L1 + L2 + L3))
      + 24 * ((VR.card : ℤ) * ((VR.card : ℤ) - 1)) := by
    have hz : ((48 * G.edgeFinset.card : ℕ) : ℤ) ≤
        ((8 * (L1 * L1 + L2 * L2 + L3 * L3 + 6 * (L1 + L2 + L3))
        + 3 * (L1 * L2 + L1 * L3 + L2 * L3 + 752 * (L2 + 2 * L3))
        + 6 * (VR.card * (3 * (L1 + L2 + L3) + 75) + (L1 + L2 + L3))
        + 24 * (VR.card * (VR.card - 1)) : ℕ) : ℤ) := by exact_mod_cast h48e
    push_cast at hz
    rw [hR_sub] at hz
    exact hz
  have hfin_z : (48 : ℤ) * ((G.edgeFinset.card : ℤ) + (k : ℤ) * ((4 * (2 * k + 1) - 3 - m : ℕ) : ℤ)) <
      8 * (8 * (k : ℤ) + 1) * (8 * (k : ℤ)) := by
    rw [hgap]; linarith
  have hfin_nat : 48 * (G.edgeFinset.card + k * (4 * (2 * k + 1) - 3 - m)) <
      8 * ((4 * (2 * k + 1) - 3) * (4 * (2 * k + 1) - 4)) := by
    have h41 : ((4 * (2 * k + 1) - 3 : ℕ) : ℤ) = 8 * (k : ℤ) + 1 := by omega
    have h40 : ((4 * (2 * k + 1) - 4 : ℕ) : ℤ) = 8 * (k : ℤ) := by omega
    zify
    rw [h41, h40]
    linarith
  omega
