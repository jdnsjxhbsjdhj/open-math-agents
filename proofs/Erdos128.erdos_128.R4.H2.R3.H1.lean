import OMAReductions.R_Erdos128_erdos_128_R4_H2_R3

-- Step Erdos128.erdos_128.R4.H2.R3.H1: hypothesis H1 of reduction Erdos128.erdos_128.R4.H2.R3
-- Credit: @ordinarybob
/-!
Proof of vertex connectivity of a minimum counterexample to sparse halves (`Erdos128.R4.H2.R3.H1`):
for any partition `A ⊔ B ⊔ S = V` with `A, B` nonempty and anticomplete,
  `2 * n < 25 * |S| ∧ (n < 11 * |S| ∨ ∃ x : V, deg(x) ≤ |S|)`.

Note that the first conjunct follows directly from the second (either `n < 11 * |S|` gives
`2 * n < 22 * |S| ≤ 25 * |S|`, or `deg(x) ≤ |S|` gives `2 * n < 25 * deg(x) ≤ 25 * |S|`).
To prove the second conjunct, assume `11 * |S| ≤ n` and `∀ x, |S| < deg(x)`, and WLOG `|A| ≤ |B|`.
Taking trimmed sparse halves `T_A ⊆ A` (`|T_A| = ⌊|A|/2⌋`) and `T_B ⊆ B` (`|T_B| = ⌊|B|/2⌋`),
averaging `T_A ∪ X ∪ T_B` over `r`-subsets `X ⊆ A \ T_A` (where `r = n/2 - |T_A| - |T_B|`)
together with Mantel's theorem on `A` gives a direct polynomial contradiction for `n ≥ 104`.
For `n < 104`, combining the exact second-order averaging bound on `T_A ∪ X ∪ T_B` (upper-bounding
`e(A \ T_A)`) with the complementary refill `(A \ T_A) ∪ T_B ∪ Y` (lower-bounding `e(A \ T_A)`
when `|A|` is odd) yields a contradiction for every admissible `(n, |S|, |A|)`.
-/

namespace OMA.P_Erdos128_R4_H2_R3_H1

open Finset SimpleGraph

private noncomputable def edgeCount {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : ℕ :=
  (G.induce (U : Set V)).edgeSet.ncard

private lemma two_mul_edgeCount {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) :
    2 * edgeCount G U = ∑ u ∈ U, (U.filter (G.Adj u)).card :=
  OMA.R_Erdos128_erdos_128_R4.two_mul_induce_edgeSet_ncard G U

private lemma edgeCount_mono {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W : Finset V} (h : U ⊆ W) :
    edgeCount G U ≤ edgeCount G W := by
  have h1 := two_mul_edgeCount G U
  have h2 := two_mul_edgeCount G W
  have hsum : ∑ u ∈ U, (U.filter (G.Adj u)).card ≤ ∑ u ∈ W, (W.filter (G.Adj u)).card := by
    calc ∑ u ∈ U, (U.filter (G.Adj u)).card
        ≤ ∑ u ∈ U, (W.filter (G.Adj u)).card :=
          Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ h)
      _ ≤ ∑ u ∈ W, (W.filter (G.Adj u)).card :=
          Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
  omega

private lemma cross_symm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) :
    ∑ u ∈ U, (W.filter (G.Adj u)).card = ∑ w ∈ W, (U.filter (G.Adj w)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [G.adj_comm]

private lemma edgeCount_union_disjoint {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} (hdisj : Disjoint U W) :
    edgeCount G (U ∪ W) = edgeCount G U + edgeCount G W + ∑ u ∈ U, (W.filter (G.Adj u)).card := by
  have h1 := two_mul_edgeCount G (U ∪ W)
  have hU := two_mul_edgeCount G U
  have hW := two_mul_edgeCount G W
  have hfilt : ∀ x : V, ((U ∪ W).filter (G.Adj x)).card =
      (U.filter (G.Adj x)).card + (W.filter (G.Adj x)).card := by
    intro x
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.sum_union hdisj] at h1
  simp_rw [hfilt, Finset.sum_add_distrib] at h1
  have hsym := cross_symm G U W
  omega

private lemma edgeCount_union_anticomplete {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} (hdisj : Disjoint U W)
    (hanti : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w) :
    edgeCount G (U ∪ W) = edgeCount G U + edgeCount G W := by
  rw [edgeCount_union_disjoint G hdisj]
  have hzero : ∑ u ∈ U, (W.filter (G.Adj u)).card = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw => hanti u hu w hw
  omega

private lemma not_triangle {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    False := by
  have huv' : u ≠ v := huv.ne
  have huw' : u ≠ w := huw.ne
  have hvw' : v ≠ w := hvw.ne
  refine htf {u, v, w} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim
      | exact huv
      | exact huv.symm
      | exact huw
      | exact huw.symm
      | exact hvw
      | exact hvw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw']
    · simp [huv', huw']

/-- Mantel's theorem on an induced subgraph `G[U]`: `4 * e(U) ≤ |U|^2`. -/
private lemma four_mul_edgeCount_le_sq {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) (U : Finset V) :
    4 * edgeCount G U ≤ U.card ^ 2 := by
  let d : V → ℕ := fun u => (U.filter (G.Adj u)).card
  have hadj_sum : ∀ u ∈ U, ∀ v ∈ U.filter (G.Adj u), d u + d v ≤ U.card := by
    intro u hu v hv
    have hv' := Finset.mem_filter.mp hv
    have hdisj : Disjoint (U.filter (G.Adj u)) (U.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      exact not_triangle htf hv'.2 (Finset.mem_filter.mp hwu).2 (Finset.mem_filter.mp hwv).2
    have hunion : (U.filter (G.Adj u)) ∪ (U.filter (G.Adj v)) ⊆ U :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc d u + d v
        = ((U.filter (G.Adj u)) ∪ (U.filter (G.Adj v))).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ U.card := Finset.card_le_card hunion
  have hsum_ineq :
      ∑ u ∈ U, ∑ v ∈ U.filter (G.Adj u), (d u + d v) ≤
      ∑ u ∈ U, ∑ _v ∈ U.filter (G.Adj u), U.card :=
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hadj_sum u hu v hv
  have hrhs : ∑ u ∈ U, ∑ _v ∈ U.filter (G.Adj u), U.card = U.card * (2 * edgeCount G U) := by
    simp_rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]
    rw [← two_mul_edgeCount G U, mul_comm]
  have hswap : ∑ u ∈ U, ∑ v ∈ U.filter (G.Adj u), d v = ∑ u ∈ U, d u * d u := by
    calc ∑ u ∈ U, ∑ v ∈ U.filter (G.Adj u), d v
        = ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then d v else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
      _ = ∑ v ∈ U, ∑ u ∈ U, if G.Adj u v then d v else 0 := Finset.sum_comm
      _ = ∑ v ∈ U, ∑ u ∈ U, if G.Adj v u then d v else 0 := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          simp only [G.adj_comm]
      _ = ∑ v ∈ U, ∑ _u ∈ U.filter (G.Adj v), d v := by
          refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
      _ = ∑ v ∈ U, d v * d v := by
          refine Finset.sum_congr rfl fun v _ => by
            rw [Finset.sum_const, smul_eq_mul]
  have hlhs : ∑ u ∈ U, ∑ v ∈ U.filter (G.Adj u), (d u + d v) = 2 * ∑ u ∈ U, d u * d u := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ u ∈ U, ∑ _v ∈ U.filter (G.Adj u), d u = ∑ u ∈ U, d u * d u := by
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, smul_eq_mul]
    rw [h1, hswap]
    omega
  have hsq_le : ∑ u ∈ U, d u ^ 2 ≤ U.card * edgeCount G U := by
    have h1 : 2 * ∑ u ∈ U, d u * d u ≤ 2 * (U.card * edgeCount G U) := by
      rw [← hlhs]
      calc ∑ u ∈ U, ∑ v ∈ U.filter (G.Adj u), (d u + d v)
          ≤ ∑ u ∈ U, ∑ _v ∈ U.filter (G.Adj u), U.card := hsum_ineq
        _ = U.card * (2 * edgeCount G U) := hrhs
        _ = 2 * (U.card * edgeCount G U) := by ring
    have h2 : ∑ u ∈ U, d u ^ 2 = ∑ u ∈ U, d u * d u :=
      Finset.sum_congr rfl fun u _ => sq (d u)
    rw [h2]
    omega
  have hcs : (∑ u ∈ U, (d u : ℤ)) ^ 2 ≤ (U.card : ℤ) * ∑ u ∈ U, (d u : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u ∈ U, ∑ v ∈ U, ((d u : ℤ) - (d v : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ u ∈ U, ∑ v ∈ U, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
        2 * ((U.card : ℤ) * ∑ u ∈ U, (d u : ℤ) ^ 2 - (∑ u ∈ U, (d u : ℤ)) ^ 2) := by
      have hterm : ∀ u v : V, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
          (d u : ℤ) ^ 2 + (d v : ℤ) ^ 2 - 2 * ((d u : ℤ) * (d v : ℤ)) := fun u v => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hsum_d : ∑ u ∈ U, d u = 2 * edgeCount G U := (two_mul_edgeCount G U).symm
  have hcs_nat : (2 * edgeCount G U) ^ 2 ≤ U.card * (U.card * edgeCount G U) := by
    have h1 : (∑ u ∈ U, (d u : ℤ)) = (2 * edgeCount G U : ℕ) := by
      rw [← hsum_d]; push_cast; rfl
    have h2 : ∑ u ∈ U, (d u : ℤ) ^ 2 ≤ (U.card * edgeCount G U : ℕ) := by
      have : (∑ u ∈ U, d u ^ 2 : ℤ) ≤ (U.card * edgeCount G U : ℕ) := by exact_mod_cast hsq_le
      simpa using this
    have h3 : ((2 * edgeCount G U : ℕ) : ℤ) ^ 2 ≤ (U.card : ℤ) * (U.card * edgeCount G U : ℕ) := by
      rw [← h1]
      exact hcs.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    exact_mod_cast h3
  by_cases he : edgeCount G U = 0
  · rw [he]; simp
  · have hpos : 0 < edgeCount G U := Nat.pos_of_ne_zero he
    nlinarith only [hcs_nat, hpos]

private lemma card_powersetCard_filter_mem {V : Type} [DecidableEq V]
    (R : Finset V) {v : V} (hv : v ∈ R) {r : ℕ} (hr : 1 ≤ r) :
    ((R.powersetCard r).filter (fun X => v ∈ X)).card = (R.card - 1).choose (r - 1) := by
  have hbij : ((R.powersetCard r).filter (fun X => v ∈ X)).card =
      ((R.erase v).powersetCard (r - 1)).card := by
    refine Finset.card_bij (fun X _ => X.erase v) ?_ ?_ ?_
    · intro X hX
      have hX' := Finset.mem_filter.mp hX
      have hXp := Finset.mem_powersetCard.mp hX'.1
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v hXp.1, ?_⟩
      rw [Finset.card_erase_of_mem hX'.2, hXp.2]
    · intro X₁ hX₁ X₂ hX₂ heq
      have hv₁ := (Finset.mem_filter.mp hX₁).2
      have hv₂ := (Finset.mem_filter.mp hX₂).2
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
    · intro Y hY
      have hYp := Finset.mem_powersetCard.mp hY
      have hvY : v ∉ Y := fun h => (Finset.mem_erase.mp (hYp.1 h)).1 rfl
      refine ⟨insert v Y, ?_, Finset.erase_insert hvY⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self v Y⟩
      · exact Finset.insert_subset_iff.mpr ⟨hv, hYp.1.trans (Finset.erase_subset v R)⟩
      · rw [Finset.card_insert_of_notMem hvY, hYp.2]
        omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv]

private lemma card_powersetCard_filter_mem₂ {V : Type} [DecidableEq V]
    (R : Finset V) {v w : V} (hv : v ∈ R) (hw : w ∈ R) (hne : v ≠ w) {r : ℕ} :
    ((R.powersetCard r).filter (fun X => v ∈ X ∧ w ∈ X)).card =
      if 2 ≤ r then (R.card - 2).choose (r - 2) else 0 := by
  by_cases hr : 2 ≤ r
  · rw [if_pos hr]
    have hw' : w ∈ R.erase v := Finset.mem_erase.mpr ⟨hne.symm, hw⟩
    have hbij : ((R.powersetCard r).filter (fun X => v ∈ X ∧ w ∈ X)).card =
        (((R.erase v).erase w).powersetCard (r - 2)).card := by
      refine Finset.card_bij (fun X _ => (X.erase v).erase w) ?_ ?_ ?_
      · intro X hX
        have hX' := Finset.mem_filter.mp hX
        have hXp := Finset.mem_powersetCard.mp hX'.1
        have hwXv : w ∈ X.erase v := Finset.mem_erase.mpr ⟨hne.symm, hX'.2.2⟩
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase w (Finset.erase_subset_erase v hXp.1), ?_⟩
        rw [Finset.card_erase_of_mem hwXv, Finset.card_erase_of_mem hX'.2.1, hXp.2]
        omega
      · intro X₁ hX₁ X₂ hX₂ heq
        have h₁ := (Finset.mem_filter.mp hX₁).2
        have h₂ := (Finset.mem_filter.mp hX₂).2
        have hw₁ : w ∈ X₁.erase v := Finset.mem_erase.mpr ⟨hne.symm, h₁.2⟩
        have hw₂ : w ∈ X₂.erase v := Finset.mem_erase.mpr ⟨hne.symm, h₂.2⟩
        have hmid : X₁.erase v = X₂.erase v := by
          rw [← Finset.insert_erase hw₁, ← Finset.insert_erase hw₂, heq]
        rw [← Finset.insert_erase h₁.1, ← Finset.insert_erase h₂.1, hmid]
      · intro Y hY
        have hYp := Finset.mem_powersetCard.mp hY
        have hwY : w ∉ Y := fun h => (Finset.mem_erase.mp (hYp.1 h)).1 rfl
        have hvY : v ∉ Y := fun h =>
          (Finset.mem_erase.mp (Finset.erase_subset w _ (hYp.1 h))).1 rfl
        have hvWY : v ∉ insert w Y := by simp [hne, hvY]
        refine ⟨insert v (insert w Y), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self v _, Finset.mem_insert_of_mem (Finset.mem_insert_self w _)⟩
          · refine Finset.insert_subset_iff.mpr ⟨hv, Finset.insert_subset_iff.mpr ⟨hw, ?_⟩⟩
            exact hYp.1.trans ((Finset.erase_subset w _).trans (Finset.erase_subset v R))
          · rw [Finset.card_insert_of_notMem hvWY, Finset.card_insert_of_notMem hwY, hYp.2]
            omega
        · rw [Finset.erase_insert hvWY, Finset.erase_insert hwY]
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw', Finset.card_erase_of_mem hv,
      Nat.sub_sub]
  · rw [if_neg hr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X hX ⟨hvX, hwX⟩
    have hcard := (Finset.mem_powersetCard.mp hX).2
    have h2 : ({v, w} : Finset V) ⊆ X := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle : ({v, w} : Finset V).card ≤ X.card := Finset.card_le_card h2
    rw [Finset.card_pair hne, hcard] at hle
    omega

private lemma mul_choose_pred {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    m * (m - 1).choose (r - 1) = r * m.choose r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := Nat.add_one_mul_choose_eq m' r'
  linarith

private lemma exists_le_avg {α : Type} (P : Finset α) (hP : P.Nonempty) (f : α → ℕ) :
    ∃ x ∈ P, P.card * f x ≤ ∑ y ∈ P, f y := by
  by_contra h
  push Not at h
  have hlt : ∑ _x ∈ P, ∑ y ∈ P, f y < ∑ x ∈ P, P.card * f x :=
    Finset.sum_lt_sum_of_nonempty hP h
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hlt
  omega

/-- Exact averaging sum over all `r`-subsets `X ⊆ R`. -/
private lemma sum_powersetCard_edgeCount {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T R : Finset V} (hdisj : Disjoint T R) {r : ℕ} (hr : 1 ≤ r) :
    ∑ X ∈ R.powersetCard r, edgeCount G (T ∪ X) =
      R.card.choose r * edgeCount G T +
      (R.card - 1).choose (r - 1) * (∑ u ∈ T, (R.filter (G.Adj u)).card) +
      (if 2 ≤ r then (R.card - 2).choose (r - 2) else 0) * edgeCount G R := by
  let P := R.powersetCard r
  change ∑ X ∈ P, edgeCount G (T ∪ X) = _
  have hsplit : ∀ X ∈ P,
      edgeCount G (T ∪ X) =
        edgeCount G T + edgeCount G X + ∑ u ∈ T, (X.filter (G.Adj u)).card := by
    intro X hX
    have hXR : X ⊆ R := (Finset.mem_powersetCard.mp hX).1
    exact edgeCount_union_disjoint G (hdisj.mono_right hXR)
  have hsum_eq : ∑ X ∈ P, edgeCount G (T ∪ X) =
      ∑ X ∈ P, edgeCount G T + ∑ X ∈ P, edgeCount G X +
        ∑ X ∈ P, ∑ u ∈ T, (X.filter (G.Adj u)).card := by
    rw [Finset.sum_congr rfl hsplit]
    simp_rw [Finset.sum_add_distrib]
  have hT_sum : ∑ _X ∈ P, edgeCount G T = R.card.choose r * edgeCount G T := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  have hCross_sum :
      ∑ X ∈ P, ∑ u ∈ T, (X.filter (G.Adj u)).card =
      (R.card - 1).choose (r - 1) * ∑ u ∈ T, (R.filter (G.Adj u)).card := by
    have hinner : ∀ X ∈ P, ∑ u ∈ T, (X.filter (G.Adj u)).card =
        ∑ u ∈ T, ∑ v ∈ R, if v ∈ X ∧ G.Adj u v then 1 else 0 := by
      intro X hX
      have hXR : X ⊆ R := (Finset.mem_powersetCard.mp hX).1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
      have hsub : (∑ v ∈ X, if G.Adj u v then 1 else 0) =
          ∑ v ∈ X, if v ∈ X ∧ G.Adj u v then 1 else 0 :=
        Finset.sum_congr rfl fun v hv => by simp [hv]
      rw [hsub]
      exact Finset.sum_subset hXR fun v _ hv => by simp [hv]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    by_cases hadj : G.Adj u v
    · simp only [hadj, and_true, ↓reduceIte, mul_one]
      rw [← Finset.card_filter]
      exact card_powersetCard_filter_mem R hv hr
    · simp only [hadj, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hInner_sum :
      ∑ X ∈ P, edgeCount G X =
      (if 2 ≤ r then (R.card - 2).choose (r - 2) else 0) * edgeCount G R := by
    have h2 : 2 * ∑ X ∈ P, edgeCount G X =
        (if 2 ≤ r then (R.card - 2).choose (r - 2) else 0) * (2 * edgeCount G R) := by
      rw [Finset.mul_sum]
      have hstep : ∀ X ∈ P, 2 * edgeCount G X =
          ∑ v ∈ R, ∑ w ∈ R, if v ∈ X ∧ w ∈ X ∧ G.Adj v w then 1 else 0 := by
        intro X hX
        have hXR : X ⊆ R := (Finset.mem_powersetCard.mp hX).1
        rw [two_mul_edgeCount G X]
        have h1 : ∑ v ∈ X, (X.filter (G.Adj v)).card =
            ∑ v ∈ X, ∑ w ∈ R, if v ∈ X ∧ w ∈ X ∧ G.Adj v w then 1 else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [Finset.card_filter]
          have h2' : (∑ w ∈ X, if G.Adj v w then 1 else 0) =
              ∑ w ∈ X, if v ∈ X ∧ w ∈ X ∧ G.Adj v w then 1 else 0 :=
            Finset.sum_congr rfl fun w hw => by simp [hv, hw]
          rw [h2']
          exact Finset.sum_subset hXR fun w _ hw => by simp [hw]
        rw [h1]
        exact Finset.sum_subset hXR fun v _ hv =>
          Finset.sum_eq_zero fun w _ => by simp [hv]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm, two_mul_edgeCount G R, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.sum_comm, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      by_cases hadj : G.Adj v w
      · simp only [hadj, and_true, ↓reduceIte, mul_one]
        rw [← Finset.card_filter]
        exact card_powersetCard_filter_mem₂ R hv hw hadj.ne
      · simp only [hadj, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have h2' : 2 * ∑ X ∈ P, edgeCount G X =
        2 * ((if 2 ≤ r then (R.card - 2).choose (r - 2) else 0) * edgeCount G R) := by
      rw [h2]; ring
    omega
  rw [hsum_eq, hT_sum, hCross_sum, hInner_sum]
  ring

/-- Exact second-order refill bound keeping the negative `- r * (m - r) * e(R)` term. -/
private lemma exists_refill_exact {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T R : Finset V} (hdisj : Disjoint T R) {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ R.card) (hm2 : 2 ≤ R.card) :
    ∃ X ⊆ R, X.card = r ∧
      R.card * (R.card - 1) * edgeCount G (T ∪ X) + r * (R.card - r) * edgeCount G R ≤
      (R.card - r) * (R.card - 1) * edgeCount G T + r * (R.card - 1) * edgeCount G (T ∪ R) := by
  let m := R.card
  let P := R.powersetCard r
  have hPpos : 0 < P.card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hrm
  have hPne : P.Nonempty := Finset.card_pos.mp hPpos
  obtain ⟨X, hXP, hXavg⟩ := exists_le_avg P hPne (fun X => edgeCount G (T ∪ X))
  have hXR : X ⊆ R := (Finset.mem_powersetCard.mp hXP).1
  have hXcard : X.card = r := (Finset.mem_powersetCard.mp hXP).2
  refine ⟨X, hXR, hXcard, ?_⟩
  rw [Finset.card_powersetCard, sum_powersetCard_edgeCount G hdisj hr1] at hXavg
  have hCpos : 0 < m.choose r := Nat.choose_pos hrm
  have hch1 : m * (m - 1).choose (r - 1) = r * m.choose r := mul_choose_pred hr1 hrm
  have hch2 : m * (m - 1) * (if 2 ≤ r then (m - 2).choose (r - 2) else 0) =
      r * (r - 1) * m.choose r := by
    by_cases hr2 : 2 ≤ r
    · rw [if_pos hr2]
      have h1 : (m - 1) * (m - 2).choose (r - 2) = (r - 1) * (m - 1).choose (r - 1) := by
        have := mul_choose_pred (m := m - 1) (r := r - 1) (by omega) (by omega)
        simpa [Nat.sub_sub] using this
      calc m * (m - 1) * (m - 2).choose (r - 2)
          = m * ((m - 1) * (m - 2).choose (r - 2)) := by ring
        _ = m * ((r - 1) * (m - 1).choose (r - 1)) := by rw [h1]
        _ = (r - 1) * (m * (m - 1).choose (r - 1)) := by ring
        _ = (r - 1) * (r * m.choose r) := by rw [hch1]
        _ = r * (r - 1) * m.choose r := by ring
    · rw [if_neg hr2]
      have : r = 1 := by omega
      subst this
      simp
  have hmul := Nat.mul_le_mul_left (m * (m - 1)) hXavg
  have hpart := edgeCount_union_disjoint G hdisj
  have hcross_eq :
      m * (m - 1) * ((m - 1).choose (r - 1) * ∑ u ∈ T, (R.filter (G.Adj u)).card) =
      m.choose r * (r * (m - 1) * ∑ u ∈ T, (R.filter (G.Adj u)).card) := by
    calc m * (m - 1) * ((m - 1).choose (r - 1) * ∑ u ∈ T, (R.filter (G.Adj u)).card)
        = (m - 1) * (m * (m - 1).choose (r - 1)) * ∑ u ∈ T, (R.filter (G.Adj u)).card := by ring
      _ = (m - 1) * (r * m.choose r) * ∑ u ∈ T, (R.filter (G.Adj u)).card := by rw [hch1]
      _ = m.choose r * (r * (m - 1) * ∑ u ∈ T, (R.filter (G.Adj u)).card) := by ring
  have hinner_eq :
      m * (m - 1) * ((if 2 ≤ r then (m - 2).choose (r - 2) else 0) * edgeCount G R) =
      m.choose r * (r * (r - 1) * edgeCount G R) := by
    calc m * (m - 1) * ((if 2 ≤ r then (m - 2).choose (r - 2) else 0) * edgeCount G R)
        = (m * (m - 1) * (if 2 ≤ r then (m - 2).choose (r - 2) else 0)) * edgeCount G R := by ring
      _ = (r * (r - 1) * m.choose r) * edgeCount G R := by rw [hch2]
      _ = m.choose r * (r * (r - 1) * edgeCount G R) := by ring
  have hcomb :
      m.choose r * (m * (m - 1) * edgeCount G (T ∪ X)) ≤
      m.choose r * (m * (m - 1) * edgeCount G T +
        r * (m - 1) * (∑ u ∈ T, (R.filter (G.Adj u)).card) +
        r * (r - 1) * edgeCount G R) := by
    have h1 : m * (m - 1) * (m.choose r * edgeCount G (T ∪ X)) =
        m.choose r * (m * (m - 1) * edgeCount G (T ∪ X)) := by ring
    have h2 : m * (m - 1) * (m.choose r * edgeCount G T) =
        m.choose r * (m * (m - 1) * edgeCount G T) := by ring
    simp only [mul_add] at hmul
    rw [h1, h2, hcross_eq, hinner_eq] at hmul
    linarith
  have hcancel : m * (m - 1) * edgeCount G (T ∪ X) ≤
      m * (m - 1) * edgeCount G T +
      r * (m - 1) * (∑ u ∈ T, (R.filter (G.Adj u)).card) +
      r * (r - 1) * edgeCount G R :=
    Nat.le_of_mul_le_mul_left hcomb hCpos
  -- Eliminate cross term using hpart : e(T ∪ R) = e(T) + e(R) + cross
  change m * (m - 1) * edgeCount G (T ∪ X) + r * (m - r) * edgeCount G R ≤
      (m - r) * (m - 1) * edgeCount G T + r * (m - 1) * edgeCount G (T ∪ R)
  have hm1 : 1 ≤ m := by omega
  have hrm' : r ≤ m := hrm
  zify [hrm', hr1, hm1] at hcancel hpart ⊢
  have hident :
      ((m : ℤ) * ((m : ℤ) - 1) * (edgeCount G (T ∪ X) : ℤ) +
        (r : ℤ) * ((m : ℤ) - (r : ℤ)) * (edgeCount G R : ℤ)) -
      (((m : ℤ) - (r : ℤ)) * ((m : ℤ) - 1) * (edgeCount G T : ℤ) +
        (r : ℤ) * ((m : ℤ) - 1) * (edgeCount G (T ∪ R) : ℤ)) =
      ((m : ℤ) * ((m : ℤ) - 1) * (edgeCount G (T ∪ X) : ℤ) -
        ((m : ℤ) * ((m : ℤ) - 1) * (edgeCount G T : ℤ) +
          (r : ℤ) * ((m : ℤ) - 1) * (∑ x ∈ T, ((R.filter (G.Adj x)).card : ℤ)) +
          (r : ℤ) * ((r : ℤ) - 1) * (edgeCount G R : ℤ))) +
      (r : ℤ) * ((m : ℤ) - 1) *
        ((edgeCount G T : ℤ) + (edgeCount G R : ℤ) +
          (∑ x ∈ T, ((R.filter (G.Adj x)).card : ℤ)) - (edgeCount G (T ∪ R) : ℤ)) := by ring
  have hzero : (edgeCount G T : ℤ) + (edgeCount G R : ℤ) +
      (∑ x ∈ T, ((R.filter (G.Adj x)).card : ℤ)) - (edgeCount G (T ∪ R) : ℤ) = 0 := by
    linarith only [hpart]
  rw [hzero, mul_zero, add_zero] at hident
  linarith only [hident, hcancel]

/-- Simpler linear refill bound valid for all `0 ≤ r ≤ R.card` (including `r = 0` and `R.card = 1`). -/
private lemma exists_refill_simple {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T R : Finset V} (hdisj : Disjoint T R) {r : ℕ}
    (hrm : r ≤ R.card) :
    ∃ X ⊆ R, X.card = r ∧
      R.card * edgeCount G (T ∪ X) ≤ (R.card - r) * edgeCount G T + r * edgeCount G (T ∪ R) := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨∅, Finset.empty_subset R, rfl, ?_⟩
    simp
  have hr1 : 1 ≤ r := by omega
  by_cases hm1 : R.card = 1
  · have hr_eq : r = 1 := by omega
    subst hr_eq
    refine ⟨R, Finset.Subset.refl R, hm1, ?_⟩
    simp [hm1]
  have hm2 : 2 ≤ R.card := by omega
  obtain ⟨X, hXR, hXcard, hXex⟩ := exists_refill_exact G hdisj hr1 hrm hm2
  refine ⟨X, hXR, hXcard, ?_⟩
  have hm1_pos : 0 < R.card - 1 := by omega
  have h1 : (R.card - 1) * (R.card * edgeCount G (T ∪ X)) ≤
      (R.card - 1) * ((R.card - r) * edgeCount G T + r * edgeCount G (T ∪ R)) := by
    have hl : (R.card - 1) * (R.card * edgeCount G (T ∪ X)) =
        R.card * (R.card - 1) * edgeCount G (T ∪ X) := by ring
    have hr' : (R.card - 1) * ((R.card - r) * edgeCount G T + r * edgeCount G (T ∪ R)) =
        (R.card - r) * (R.card - 1) * edgeCount G T + r * (R.card - 1) * edgeCount G (T ∪ R) := by
      ring
    rw [hl, hr']
    omega
  exact Nat.le_of_mul_le_mul_left h1 hm1_pos

/-- Finite arithmetic verification for all even `n < 104` (`m = n / 2 ∈ [6, 51]`). -/
private def checkSmallTriple (n s a : ℕ) : Bool :=
  let b := n - s - a
  let dmin := max (s + 1) (2 * n / 25 + 1)
  if 2 * dmin ≤ a + s then
    let tA := a / 2
    let tB := b / 2
    let ap := a - tA
    let bp := b - tB
    let r := n / 2 - tA - tB
    let need := n ^ 2 / 50 + 1
    let eA := a ^ 2 / 50
    let eB := b ^ 2 / 50
    let eAt := a ^ 2 / 4
    let eBt := b ^ 2 / 4
    if (ap - r) * eA + r * eAt + ap * eB < ap * need then true
    else
      a % 2 == 1 &&
      1 ≤ r &&
      r < ap &&
      r - 1 ≤ bp &&
      (let rhs1 := (ap - r) * (ap - 1) * eA + r * (ap - 1) * eAt + ap * (ap - 1) * eB -
          ap * (ap - 1) * need
       let k := rhs1 / (r * (ap - r))
       bp * k + (bp - (r - 1)) * eB + (r - 1) * eBt < bp * need)
  else true

private def checkSmallN : Bool :=
  (List.range 52).all fun m =>
    if m < 6 then true
    else
      let n := 2 * m
      (List.range (n / 11 + 1)).all fun s =>
        if s == 0 then true
        else
          (List.range ((n - s) / 2 + 1)).all fun a =>
            if a < s + 2 then true
            else checkSmallTriple n s a

private lemma checkSmallN_true : checkSmallN = true := by
  decide

private lemma checkSmallTriple_of_valid {n s a : ℕ}
    (hn_even : n % 2 = 0) (hn_lo : 12 ≤ n) (hn_hi : n < 104)
    (hs1 : 1 ≤ s) (hs11 : 11 * s ≤ n) (ha_lo : s + 2 ≤ a) (ha_hi : 2 * a ≤ n - s) :
    checkSmallTriple n s a = true := by
  have hall := checkSmallN_true
  unfold checkSmallN at hall
  rw [List.all_eq_true] at hall
  have hm_mem : n / 2 ∈ List.range 52 := List.mem_range.mpr (by omega)
  have hm_ok := hall (n / 2) hm_mem
  have hm_ge : ¬ n / 2 < 6 := by omega
  rw [if_neg hm_ge] at hm_ok
  have h2m : 2 * (n / 2) = n := by omega
  dsimp only at hm_ok
  rw [h2m, List.all_eq_true] at hm_ok
  have hs_mem : s ∈ List.range (n / 11 + 1) := List.mem_range.mpr (by omega)
  have hs_ok := hm_ok s hs_mem
  have hs_ne : (s == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp only [hs_ne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hs_ok
  have ha_mem : a ∈ List.range ((n - s) / 2 + 1) := List.mem_range.mpr (by omega)
  have ha_ok := hs_ok a ha_mem
  have ha_ge : ¬ a < s + 2 := by omega
  rw [if_neg ha_ge] at ha_ok
  exact ha_ok

/-- Core contradiction under `11 * |S| ≤ n`, `∀ x, |S| < deg(x)`, and WLOG `|A| ≤ |B|`. -/
private lemma core_contradiction_wlog
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3)
    (heven : Even (Fintype.card V))
    (hlocal : ∀ R : Finset V, R.card < Fintype.card V →
      ∃ T ⊆ R, 2 * T.card + 1 ≥ R.card ∧ 50 * edgeCount G T ≤ R.card ^ 2)
    (hdia : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hmindeg : ∀ x : V, 2 * Fintype.card V < 25 * (univ.filter (G.Adj x)).card)
    (hbad : ∀ T : Finset V, 2 * T.card = Fintype.card V →
      Fintype.card V ^ 2 < 50 * edgeCount G T)
    (A B S : Finset V)
    (hdisj1 : Disjoint A (B ∪ S)) (hdisj2 : Disjoint B S) (huniv : A ∪ (B ∪ S) = univ)
    (hApos : 0 < A.card) (hBpos : 0 < B.card) (hanti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hab : A.card ≤ B.card)
    (h11 : 11 * S.card ≤ Fintype.card V)
    (hdegS : ∀ x : V, S.card < (univ.filter (G.Adj x)).card) :
    False := by
  set n := Fintype.card V
  set a := A.card
  set b := B.card
  set s := S.card
  have hdisjAB : Disjoint A B := hdisj1.mono_right Finset.subset_union_left
  have hdisjAS : Disjoint A S := hdisj1.mono_right Finset.subset_union_right
  have hn_sum : a + b + s = n := by
    have h1 : (A ∪ (B ∪ S)).card = n := by rw [huniv, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2] at h1
    omega
  -- s ≥ 1 from diameter 2 across A and B
  have hs1 : 1 ≤ s := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hApos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hBpos
    have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp hdisjAB hu (h ▸ hv)
    obtain ⟨z, huz, hvz⟩ := hdia u v huv_ne (hanti u hu v hv)
    have hzS : z ∈ S := by
      have hzU : z ∈ A ∪ (B ∪ S) := by rw [huniv]; exact Finset.mem_univ z
      rcases Finset.mem_union.mp hzU with hzA | hzBS
      · exact (hanti z hzA v hv hvz.symm).elim
      · rcases Finset.mem_union.mp hzBS with hzB | hzS
        · exact (hanti u hu z hzB huz).elim
        · exact hzS
    exact Finset.card_pos.mpr ⟨z, hzS⟩
  have hn_even : n % 2 = 0 := by
    obtain ⟨k, hk⟩ := heven; omega
  have hn12 : 12 ≤ n := by omega
  -- Lower bound on a: pick u ∈ A, find neighbor w ∈ A, use triangle-freeness N(u) ∩ N(w) = ∅
  have ha_lb : 2 * max (s + 1) (2 * n / 25 + 1) ≤ a + s := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hApos
    have hNu_sub : univ.filter (G.Adj u) ⊆ A ∪ S := by
      intro x hx
      have hxadj := (Finset.mem_filter.mp hx).2
      have hxU : x ∈ A ∪ (B ∪ S) := by rw [huniv]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hxU with hxA | hxBS
      · exact Finset.mem_union_left _ hxA
      · rcases Finset.mem_union.mp hxBS with hxB | hxS
        · exact (hanti u hu x hxB hxadj).elim
        · exact Finset.mem_union_right _ hxS
    have hNu_not_sub : ¬ univ.filter (G.Adj u) ⊆ S := by
      intro hsub
      have := Finset.card_le_card hsub
      have := hdegS u
      omega
    obtain ⟨w, hwNu, hwS⟩ := Finset.not_subset.mp hNu_not_sub
    have huw : G.Adj u w := (Finset.mem_filter.mp hwNu).2
    have hwA : w ∈ A := by
      rcases Finset.mem_union.mp (hNu_sub hwNu) with h | h
      · exact h
      · exact (hwS h).elim
    have hNw_sub : univ.filter (G.Adj w) ⊆ A ∪ S := by
      intro x hx
      have hxadj := (Finset.mem_filter.mp hx).2
      have hxU : x ∈ A ∪ (B ∪ S) := by rw [huniv]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hxU with hxA | hxBS
      · exact Finset.mem_union_left _ hxA
      · rcases Finset.mem_union.mp hxBS with hxB | hxS
        · exact (hanti w hwA x hxB hxadj).elim
        · exact Finset.mem_union_right _ hxS
    have hNdisj : Disjoint (univ.filter (G.Adj u)) (univ.filter (G.Adj w)) := by
      rw [Finset.disjoint_left]
      intro z hzu hzw
      exact not_triangle htf huw (Finset.mem_filter.mp hzu).2 (Finset.mem_filter.mp hzw).2
    have hunion_le : (univ.filter (G.Adj u)).card + (univ.filter (G.Adj w)).card ≤ a + s := by
      calc (univ.filter (G.Adj u)).card + (univ.filter (G.Adj w)).card
          = ((univ.filter (G.Adj u)) ∪ (univ.filter (G.Adj w))).card :=
            (Finset.card_union_of_disjoint hNdisj).symm
        _ ≤ (A ∪ S).card := Finset.card_le_card (Finset.union_subset hNu_sub hNw_sub)
        _ = a + s := Finset.card_union_of_disjoint hdisjAS
    have hdu1 := hdegS u
    have hdw1 := hdegS w
    have hdu2 := hmindeg u
    have hdw2 := hmindeg w
    have hdu3 : 2 * n / 25 + 1 ≤ (univ.filter (G.Adj u)).card := by omega
    have hdw3 : 2 * n / 25 + 1 ≤ (univ.filter (G.Adj w)).card := by omega
    rcases max_cases (s + 1) (2 * n / 25 + 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have ha_ge : s + 2 ≤ a := by omega
  -- Apply localH to A and B and trim to exact sizes ⌊a/2⌋ and ⌊b/2⌋
  obtain ⟨TA0, hTA0_sub, hTA0_card, hTA0_e⟩ := hlocal A (by omega)
  obtain ⟨TB0, hTB0_sub, hTB0_card, hTB0_e⟩ := hlocal B (by omega)
  obtain ⟨TA, hTA_sub0, hTA_card⟩ := Finset.exists_subset_card_eq (show a / 2 ≤ TA0.card by omega)
  obtain ⟨TB, hTB_sub0, hTB_card⟩ := Finset.exists_subset_card_eq (show b / 2 ≤ TB0.card by omega)
  have hTA_sub : TA ⊆ A := hTA_sub0.trans hTA0_sub
  have hTB_sub : TB ⊆ B := hTB_sub0.trans hTB0_sub
  have hTA_e : 50 * edgeCount G TA ≤ a ^ 2 :=
    (Nat.mul_le_mul_left 50 (edgeCount_mono G hTA_sub0)).trans hTA0_e
  have hTB_e : 50 * edgeCount G TB ≤ b ^ 2 :=
    (Nat.mul_le_mul_left 50 (edgeCount_mono G hTB_sub0)).trans hTB0_e
  -- Remainder sets A' = A \ TA and B' = B \ TB
  let A' := A \ TA
  let B' := B \ TB
  have hdisjA : Disjoint TA A' := Finset.disjoint_sdiff
  have hdisjB : Disjoint TB B' := Finset.disjoint_sdiff
  have hunionA : TA ∪ A' = A := Finset.union_sdiff_of_subset hTA_sub
  have hunionB : TB ∪ B' = B := Finset.union_sdiff_of_subset hTB_sub
  have hA'_card : A'.card = a - a / 2 := by
    have h := Finset.card_union_of_disjoint hdisjA
    rw [hunionA, hTA_card] at h
    omega
  have hB'_card : B'.card = b - b / 2 := by
    have h := Finset.card_union_of_disjoint hdisjB
    rw [hunionB, hTB_card] at h
    omega
  let r := n / 2 - a / 2 - b / 2
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hrm : r ≤ A'.card := by dsimp only [r]; omega
  have hA'2 : 2 ≤ A'.card := by omega
  -- Mantel bounds on A and B
  have hMantelA : 4 * edgeCount G A ≤ a ^ 2 := four_mul_edgeCount_le_sq G htf A
  have hMantelB : 4 * edgeCount G B ≤ b ^ 2 := four_mul_edgeCount_le_sq G htf B
  -- Refill #1: H1 = (TA ∪ X) ∪ TB with X ⊆ A', |X| = r
  obtain ⟨X, hXA', hXcard, hXex⟩ := exists_refill_exact G hdisjA hr1 hrm hA'2
  rw [hunionA] at hXex
  have hTAX_sub : TA ∪ X ⊆ A :=
    Finset.union_subset hTA_sub (hXA'.trans Finset.sdiff_subset)
  have hH1_disj : Disjoint (TA ∪ X) TB := hdisjAB.mono hTAX_sub hTB_sub
  have hH1_card : 2 * ((TA ∪ X) ∪ TB).card = n := by
    rw [Finset.card_union_of_disjoint hH1_disj,
      Finset.card_union_of_disjoint (hdisjA.mono_right hXA'), hTA_card, hXcard, hTB_card]
    dsimp only [r]; omega
  have hH1_e : edgeCount G ((TA ∪ X) ∪ TB) = edgeCount G (TA ∪ X) + edgeCount G TB :=
    edgeCount_union_anticomplete G hH1_disj fun u hu v hv => hanti u (hTAX_sub hu) v (hTB_sub hv)
  have hH1_bad : n ^ 2 < 50 * (edgeCount G (TA ∪ X) + edgeCount G TB) := by
    rw [← hH1_e]
    exact hbad ((TA ∪ X) ∪ TB) hH1_card
  have hXsimp : A'.card * edgeCount G (TA ∪ X) ≤
      (A'.card - r) * edgeCount G TA + r * edgeCount G A := by
    have hA'1_pos : 0 < A'.card - 1 := by omega
    have h1 : (A'.card - 1) * (A'.card * edgeCount G (TA ∪ X)) ≤
        (A'.card - 1) * ((A'.card - r) * edgeCount G TA + r * edgeCount G A) := by
      have hl : (A'.card - 1) * (A'.card * edgeCount G (TA ∪ X)) =
          A'.card * (A'.card - 1) * edgeCount G (TA ∪ X) := by ring
      have hr' : (A'.card - 1) * ((A'.card - r) * edgeCount G TA + r * edgeCount G A) =
          (A'.card - r) * (A'.card - 1) * edgeCount G TA + r * (A'.card - 1) * edgeCount G A := by
        ring
      rw [hl, hr']
      omega
    exact Nat.le_of_mul_le_mul_left h1 hA'1_pos
  -- Branch 1: n ≥ 104 -> direct polynomial contradiction from Refill #1 alone
  by_cases hn104 : 104 ≤ n
  · have h100 : 2 * A'.card * n ^ 2 < (2 * A'.card + 23 * r) * a ^ 2 + 2 * A'.card * b ^ 2 := by
      have hA'pos : 0 < A'.card := by omega
      have hbad100 : 2 * A'.card * n ^ 2 <
          100 * A'.card * edgeCount G (TA ∪ X) + 100 * A'.card * edgeCount G TB := by
        nlinarith only [hH1_bad, hA'pos]
      have hmul100 : 100 * A'.card * edgeCount G (TA ∪ X) ≤ (2 * A'.card + 23 * r) * a ^ 2 := by
        have hstep1 : 100 * A'.card * edgeCount G (TA ∪ X) ≤
            2 * (A'.card - r) * (50 * edgeCount G TA) + 25 * r * (4 * edgeCount G A) := by
          nlinarith only [hXsimp]
        have hstep2 : 2 * (A'.card - r) * (50 * edgeCount G TA) + 25 * r * (4 * edgeCount G A) ≤
            2 * (A'.card - r) * a ^ 2 + 25 * r * a ^ 2 := by
          have := Nat.mul_le_mul_left (2 * (A'.card - r)) hTA_e
          have := Nat.mul_le_mul_left (25 * r) hMantelA
          omega
        have hstep3 : 2 * (A'.card - r) * a ^ 2 + 25 * r * a ^ 2 = (2 * A'.card + 23 * r) * a ^ 2 := by
          zify [hrm]; ring
        omega
      have hB100 : 100 * A'.card * edgeCount G TB ≤ 2 * A'.card * b ^ 2 := by
        nlinarith only [hTB_e]
      omega
    have h2A' : a ≤ 2 * A'.card := by omega
    have h2r : 2 * r ≤ s + 2 := by dsimp only [r]; omega
    have hnsq : n ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b + 2 * s * a + 2 * s * b + s ^ 2 := by
      rw [← hn_sum]; ring
    have hgap : 2 * A'.card * (2 * a * b + 2 * s * a + 2 * s * b + s ^ 2) < 23 * r * a ^ 2 := by
      nlinarith only [h100, hnsq]
    have hgap2 : a * (2 * a * b + 2 * s * a + 2 * s * b + s ^ 2) < 23 * r * a ^ 2 := by
      have hmul := Nat.mul_le_mul_right (2 * a * b + 2 * s * a + 2 * s * b + s ^ 2) h2A'
      omega
    have hgap3 : 2 * a * b + 2 * s * a + 2 * s * b + s ^ 2 < 23 * r * a := by
      have h1 : a * (2 * a * b + 2 * s * a + 2 * s * b + s ^ 2) < a * (23 * r * a) := by
        nlinarith only [hgap2]
      exact Nat.lt_of_mul_lt_mul_left h1
    have hgap4 : 2 * a * n + 6 * s * a ≤ 4 * a * b + 4 * s * a + 4 * s * b + 2 * s ^ 2 := by
      nlinarith only [hab, hn_sum]
    have hgap5 : 2 * a * n + 6 * s * a < 23 * s * a + 46 * a := by
      nlinarith only [hgap3, hgap4, h2r]
    have hgap6 : a * (2 * n) < a * (17 * s + 46) := by
      nlinarith only [hgap5]
    have hgap7 : 2 * n < 17 * s + 46 := Nat.lt_of_mul_lt_mul_left hgap6
    omega
  · -- Branch 2: n < 104 -> finite arithmetic check + Refill #2 when Refill #1 alone is tight
    have hn_lt : n < 104 := by omega
    have hchk := checkSmallTriple_of_valid hn_even hn12 hn_lt hs1 h11 ha_ge (by omega)
    unfold checkSmallTriple at hchk
    have hb_eq : n - s - a = b := by omega
    dsimp only at hchk
    rw [hb_eq, if_pos ha_lb] at hchk
    set need := n ^ 2 / 50 + 1
    set eA_ub := a ^ 2 / 50
    set eB_ub := b ^ 2 / 50
    set eAt_ub := a ^ 2 / 4
    set eBt_ub := b ^ 2 / 4
    have hTA_ub : edgeCount G TA ≤ eA_ub := by dsimp only [eA_ub]; omega
    have hTB_ub : edgeCount G TB ≤ eB_ub := by dsimp only [eB_ub]; omega
    have hA_ub : edgeCount G A ≤ eAt_ub := by dsimp only [eAt_ub]; omega
    have hB_ub : edgeCount G B ≤ eBt_ub := by dsimp only [eBt_ub]; omega
    have hH1_need : need ≤ edgeCount G (TA ∪ X) + edgeCount G TB := by dsimp only [need]; omega
    by_cases hfast : (A'.card - r) * eA_ub + r * eAt_ub + A'.card * eB_ub < A'.card * need
    · have hcomb : A'.card * need ≤ (A'.card - r) * eA_ub + r * eAt_ub + A'.card * eB_ub := by
        have h1 : A'.card * need ≤ A'.card * edgeCount G (TA ∪ X) + A'.card * edgeCount G TB := by
          nlinarith only [hH1_need]
        have h2 : (A'.card - r) * edgeCount G TA ≤ (A'.card - r) * eA_ub :=
          Nat.mul_le_mul_left _ hTA_ub
        have h3 : r * edgeCount G A ≤ r * eAt_ub := Nat.mul_le_mul_left _ hA_ub
        have h4 : A'.card * edgeCount G TB ≤ A'.card * eB_ub := Nat.mul_le_mul_left _ hTB_ub
        omega
      omega
    · have hfast' : ¬ ((a - a / 2 - r) * eA_ub + r * eAt_ub + (a - a / 2) * eB_ub <
          (a - a / 2) * need) := by
        simpa only [← hA'_card] using hfast
      rw [if_neg hfast'] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨ha_odd, _⟩, hr_lt⟩, hr2_le⟩, hcontra_k⟩
      -- Form Refill #2: H2 = A' ∪ (TB ∪ Y) with Y ⊆ B', |Y| = r - 1
      have hr2_le' : r - 1 ≤ B'.card := by rw [hB'_card]; exact hr2_le
      obtain ⟨Y, hYB', hYcard, hYsimp⟩ := exists_refill_simple G hdisjB hr2_le'
      rw [hunionB] at hYsimp
      have hTBY_sub : TB ∪ Y ⊆ B :=
        Finset.union_subset hTB_sub (hYB'.trans Finset.sdiff_subset)
      have hA'_sub : A' ⊆ A := Finset.sdiff_subset
      have hH2_disj : Disjoint A' (TB ∪ Y) := hdisjAB.mono hA'_sub hTBY_sub
      have hH2_card : 2 * (A' ∪ (TB ∪ Y)).card = n := by
        rw [Finset.card_union_of_disjoint hH2_disj,
          Finset.card_union_of_disjoint (hdisjB.mono_right hYB'), hA'_card, hTB_card, hYcard]
        dsimp only [r]; omega
      have hH2_e : edgeCount G (A' ∪ (TB ∪ Y)) = edgeCount G A' + edgeCount G (TB ∪ Y) :=
        edgeCount_union_anticomplete G hH2_disj fun u hu v hv => hanti u (hA'_sub hu) v (hTBY_sub hv)
      have hH2_bad : n ^ 2 < 50 * (edgeCount G A' + edgeCount G (TB ∪ Y)) := by
        rw [← hH2_e]
        exact hbad (A' ∪ (TB ∪ Y)) hH2_card
      have hH2_need : need ≤ edgeCount G A' + edgeCount G (TB ∪ Y) := by dsimp only [need]; omega
      -- Upper bound e(A') from Refill #1 exact bound
      have heIn_mul :
          A'.card * (A'.card - 1) * need + r * (A'.card - r) * edgeCount G A' ≤
          (A'.card - r) * (A'.card - 1) * eA_ub + r * (A'.card - 1) * eAt_ub +
          A'.card * (A'.card - 1) * eB_ub := by
        have h1 : A'.card * (A'.card - 1) * need ≤
            A'.card * (A'.card - 1) * edgeCount G (TA ∪ X) +
            A'.card * (A'.card - 1) * edgeCount G TB := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left _ hH1_need
        have h2 : (A'.card - r) * (A'.card - 1) * edgeCount G TA ≤
            (A'.card - r) * (A'.card - 1) * eA_ub := Nat.mul_le_mul_left _ hTA_ub
        have h3 : r * (A'.card - 1) * edgeCount G A ≤ r * (A'.card - 1) * eAt_ub :=
          Nat.mul_le_mul_left _ hA_ub
        have h4 : A'.card * (A'.card - 1) * edgeCount G TB ≤
            A'.card * (A'.card - 1) * eB_ub := Nat.mul_le_mul_left _ hTB_ub
        omega
      set rhs1 := (a - a / 2 - r) * (a - a / 2 - 1) * eA_ub + r * (a - a / 2 - 1) * eAt_ub +
          (a - a / 2) * (a - a / 2 - 1) * eB_ub - (a - a / 2) * (a - a / 2 - 1) * need
      have hden_pos : 0 < r * (a - a / 2 - r) := Nat.mul_pos hr1 (by omega)
      have heIn_le : edgeCount G A' ≤ rhs1 / (r * (a - a / 2 - r)) := by
        rw [Nat.le_div_iff_mul_le hden_pos]
        rw [hA'_card] at heIn_mul
        have : r * (a - a / 2 - r) * edgeCount G A' ≤ rhs1 := by
          dsimp only [rhs1]; omega
        linarith
      -- Lower bound from Refill #2
      have hH2_mul : B'.card * need ≤
          B'.card * edgeCount G A' + (B'.card - (r - 1)) * eB_ub + (r - 1) * eBt_ub := by
        have h1 : B'.card * need ≤ B'.card * edgeCount G A' + B'.card * edgeCount G (TB ∪ Y) := by
          nlinarith only [hH2_need]
        have h2 : (B'.card - (r - 1)) * edgeCount G TB ≤ (B'.card - (r - 1)) * eB_ub :=
          Nat.mul_le_mul_left _ hTB_ub
        have h3 : (r - 1) * edgeCount G B ≤ (r - 1) * eBt_ub := Nat.mul_le_mul_left _ hB_ub
        omega
      rw [hB'_card] at hH2_mul
      have hmul_k : (b - b / 2) * edgeCount G A' ≤ (b - b / 2) * (rhs1 / (r * (a - a / 2 - r))) :=
        Nat.mul_le_mul_left _ heIn_le
      have hcomb_final : (b - b / 2) * need ≤
          (b - b / 2) * (rhs1 / (r * (a - a / 2 - r))) +
            (b - b / 2 - (r - 1)) * eB_ub + (r - 1) * eBt_ub := by
        omega
      exact absurd hcomb_final (not_le_of_gt hcontra_k)

end OMA.P_Erdos128_R4_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R3.H1 := by
  intro V _ _ G _ htf heven hlocal hdia hmindeg hbad A B S hdisj1 hdisj2 huniv hApos hBpos hanti
  have hsecond : Fintype.card V < 11 * S.card ∨
      ∃ x : V, (Finset.univ.filter (G.Adj x)).card ≤ S.card := by
    by_contra h
    push Not at h
    rcases h with ⟨h11, hdegS⟩
    rcases le_total A.card B.card with hab | hba
    · exact OMA.P_Erdos128_R4_H2_R3_H1.core_contradiction_wlog
        G htf heven hlocal hdia hmindeg hbad A B S hdisj1 hdisj2 huniv hApos hBpos hanti hab h11 hdegS
    · have hdisj1' : Disjoint B (A ∪ S) := by
        rw [Finset.disjoint_union_right]
        exact ⟨(hdisj1.mono_right Finset.subset_union_left).symm, hdisj2⟩
      have hdisj2' : Disjoint A S := hdisj1.mono_right Finset.subset_union_right
      have huniv' : B ∪ (A ∪ S) = Finset.univ := by
        rw [← huniv]
        ext x; simp only [Finset.mem_union]; tauto
      have hanti' : ∀ u ∈ B, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv hadj => hanti v hv u hu hadj.symm
      exact OMA.P_Erdos128_R4_H2_R3_H1.core_contradiction_wlog
        G htf heven hlocal hdia hmindeg hbad B A S hdisj1' hdisj2' huniv' hBpos hApos hanti' hba h11 hdegS
  refine ⟨?_, hsecond⟩
  rcases hsecond with h11 | ⟨x, hx⟩
  · omega
  · have hmx := hmindeg x
    omega
