import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3

/-!
# Sparse minimum-degree-two regime (`M7`, pivot `r0 ≥ 5`): `8 ≤ deg(u)` on `R`, edge common-neighbor `≤ 3`, `I4`-cover `≥ 8`, and `s ≤ 24` vs `s ≥ 26` split

Strengthens `R1.H2.R1.H1.R1.H2.R1.H3.R1.H3` by proving:
1. `no_outer_seven_deg2`: every `u ∈ R` has `8 ≤ G.degree u` (adapting `R1.H2.R1.H2.R1.H1.R1`).
2. `common_nbr_edge_le_three`: for every edge `x y` in `L`, `|N_R(x) ∩ N_R(y)| ≤ 3`.
3. `i4_a00_le_six` + `R(3,3) = 6` on `M7`: every `I4`-pair `{v1, v2} ⊆ L` satisfies
   `8 ≤ |N_R(v1) ∪ N_R(v2)|`, and in particular `∃ x ∈ M7, 8 ≤ |N_R(0) ∪ N_R(x)|`.

Splits `s = ∑ v ∈ L, (L.filter (G.Adj v)).card` into `H1` (`s ∈ {20, 22, 24}`, 9 `L`-graphs / 22 orbits)
and `H2` (`s ∈ {26, 28}`, 84 `L`-graphs / 222 orbits).
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1

/-- Sparse minimum-degree-two regime (`s ∈ {20, 22, 24}`), with `8 ≤ deg(u)` on `R`, edge common-neighbor `≤ 3`, and `I4`-cover `≥ 8`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (5 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3) →
    (∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    (∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
     s = 20 ∨ s = 22 ∨ s = 24) →
    False

/-- Sparse minimum-degree-two regime (`s ∈ {26, 28}`), with `8 ≤ deg(u)` on `R`, edge common-neighbor `≤ 3`, and `I4`-cover `≥ 8`. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (5 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3) →
    (∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    (∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
     s = 26 ∨ s = 28) →
    False

lemma ramsey_in_set {m r k : ℕ} (hr : IsGraphRamsey m r k) (G : SimpleGraph (Fin 24))
    (X : Finset (Fin 24)) (hX : m ≤ X.card) :
    (∃ S ⊆ X, G.IsNClique r S) ∨ (∃ S ⊆ X, Gᶜ.IsNClique k S) := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin m) (s := X)
    (by simpa using hX)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have hsub (t : Finset (Fin m)) : t.map f ⊆ X := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hf ⟨i, rfl⟩
  exact hr H ⟨fun t ht => h.1 _ (hsub t) (map_clique e ht),
    fun t ht => h.2 _ (hsub t) (map_clique ec ht)⟩

lemma four_two : IsGraphRamsey 4 4 2 := by
  classical
  rintro G ⟨h4, h2⟩
  apply h4 Finset.univ
  refine ⟨?_, by simp⟩
  intro x _ y _ hxy
  by_contra hn
  apply h2 {x, y}
  refine ⟨?_, Finset.card_pair hxy⟩
  rw [Finset.coe_pair, SimpleGraph.isClique_pair]
  intro _
  exact (G.compl_adj x y).mpr ⟨hxy, hn⟩

lemma cross_sum_comm (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (A W : Finset (Fin 24)) :
    (∑ a ∈ A, (W.filter (G.Adj a)).card) = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
  calc ∑ a ∈ A, (W.filter (G.Adj a)).card
      = ∑ a ∈ A, ∑ w ∈ W, if G.Adj a w then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj a w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj w a then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
        by_cases h : G.Adj a w
        · simp [h, h.symm]
        · have h' : ¬ G.Adj w a := fun hwa => h hwa.symm
          simp [h, h']
    _ = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_filter]

lemma filter_split (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (S : Finset (Fin 24))
    (p : Fin 24 → Prop) [DecidablePred p] (y : Fin 24) :
    (S.filter (G.Adj y)).card =
      ((S.filter p).filter (G.Adj y)).card + ((S.filter (fun x => ¬ p x)).filter (G.Adj y)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := S.filter (G.Adj y)) (p := p),
    Finset.filter_comm p (G.Adj y) S, Finset.filter_comm (fun x => ¬ p x) (G.Adj y) S]

lemma no_outer_seven_deg2 (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (hI5 : Gᶜ.CliqueFree 5)
    (L R : Finset (Fin 24)) (hLc : L.card = 10) (hRc : R.card = 14)
    (hdis : Disjoint L R) (hcov : L ∪ R = Finset.univ)
    (outR : ∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S)
    (hdegL : ∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card)
    (hcross : ∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card)
    (hs : ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ 28)
    (u : Fin 24) (hu : u ∈ R) (h7 : G.degree u = 7) : False := by
  classical
  have r43 : IsGraphRamsey 9 4 3 := (IsGraphRamsey.symm 9 3 4).mp nine_works
  let A := L.filter (G.Adj u)
  let N := L.filter (fun x => ¬ G.Adj u x)
  let B := R.filter (G.Adj u)
  let M := (R.erase u).filter (fun x => ¬ G.Adj u x)
  have hmemN {x : Fin 24} (hx : x ∈ N) : x ∈ L ∧ ¬ G.Adj u x := Finset.mem_filter.mp hx
  have hmemM {x : Fin 24} (hx : x ∈ M) : x ∈ R ∧ x ≠ u ∧ ¬ G.Adj u x := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h1
    exact ⟨h4, h3, h2⟩
  have hLu : u ∉ L := fun h => Finset.disjoint_left.mp hdis h hu
  have uNon : ∀ x ∈ N ∪ M, Gᶜ.Adj u x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hxL, hna⟩ := hmemN hx
      exact (G.compl_adj u x).mpr ⟨fun h => hLu (h ▸ hxL), hna⟩
    · obtain ⟨_, hne, hna⟩ := hmemM hx
      exact (G.compl_adj u x).mpr ⟨fun h => hne h.symm, hna⟩
  have hdisNM : Disjoint N M := by
    refine Finset.disjoint_left.mpr fun x hxN hxM => ?_
    exact Finset.disjoint_left.mp hdis (hmemN hxN).1 (hmemM hxM).1
  have hAN : A.card + N.card = 10 := by
    rw [← hLc]; exact Finset.card_filter_add_card_filter_not (s := L) (p := G.Adj u)
  have hBM : B.card + M.card = 13 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := R.erase u) (p := G.Adj u)
    rw [Finset.card_erase_of_mem hu, hRc] at h1
    have h2 : (R.erase u).filter (G.Adj u) = B := by
      ext x
      simp only [B, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hx⟩, ha⟩; exact ⟨hx, ha⟩
      · rintro ⟨hx, ha⟩; exact ⟨⟨fun h => by subst h; exact G.irrefl ha, hx⟩, ha⟩
    rw [h2] at h1
    exact h1
  have hdegu : G.degree u = A.card + B.card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hm : G.neighborFinset u = A ∪ B := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, Finset.mem_filter]
      have hx : x ∈ L ∪ R := hcov ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx with hx | hx <;> tauto
    rw [hm, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdis)]
  have hM3 : ∀ S ⊆ M, ¬ Gᶜ.IsNClique 3 S := by
    intro S hS hc
    apply outR (insert u S)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact (hmemM (hS hx)).1
    · exact hc.insert fun b hb => uNon b (Finset.mem_union_right _ (hS hb))
  have hMle : M.card ≤ 8 := by
    by_contra! h9
    rcases ramsey_in_set r43 G M h9 with ⟨S, _, hS⟩ | ⟨S, hSM, hS⟩
    · exact hK4 S hS
    · exact hM3 S hSM hS
  have hA2 : 2 ≤ A.card := hcross u hu
  have hA : A.card = 2 := by omega
  have hM8 : M.card = 8 := by omega
  have hN8 : N.card = 8 := by omega
  have hdM : ∀ z ∈ M, 4 ≤ (M.filter (G.Adj z)).card := by
    intro z hz
    let Z := (M.erase z).filter (fun x => ¬ G.Adj z x)
    have hsplit := Finset.card_filter_add_card_filter_not (s := M.erase z) (p := G.Adj z)
    rw [Finset.card_erase_of_mem hz, hM8] at hsplit
    have hfe : (M.erase z).filter (G.Adj z) = M.filter (G.Adj z) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem (fun h => G.irrefl (Finset.mem_filter.mp h).2)
    rw [hfe] at hsplit
    have hZ : Z.card ≤ 3 := by
      by_contra! h4
      rcases ramsey_in_set four_two G Z h4 with ⟨S, _, hS⟩ | ⟨S, hSZ, hS⟩
      · exact hK4 S hS
      · apply hM3 (insert z S)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hz
          · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSZ hx)).1
        · refine hS.insert fun b hb => ?_
          obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp (hSZ hb)
          exact (G.compl_adj z b).mpr ⟨fun h => (Finset.mem_erase.mp hb1).1 h.symm, hb2⟩
    change (M.filter (G.Adj z)).card + Z.card = _ at hsplit
    omega
  have hzNM : ∀ z ∈ M, (N.filter (G.Adj z)).card + (M.filter (G.Adj z)).card ≤ 8 := by
    intro z hz
    let Y := (N ∪ M).filter (G.Adj z)
    have hY : Y.card = (N.filter (G.Adj z)).card + (M.filter (G.Adj z)).card := by
      change ((N ∪ M).filter (G.Adj z)).card = _
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisNM)]
    rw [← hY]
    by_contra! h9
    rcases ramsey_in_set nine_works G Y h9 with ⟨S, hSY, hS⟩ | ⟨S, hSY, hS⟩
    · exact hK4 _ (hS.insert fun b hb => (Finset.mem_filter.mp (hSY hb)).2)
    · exact hI5 _ (hS.insert fun b hb => uNon b (Finset.mem_filter.mp (hSY hb)).1)
  have hyNM : ∀ y ∈ N, 7 ≤ (N.filter (G.Adj y)).card + (M.filter (G.Adj y)).card := by
    intro y hy
    have hyNM' : y ∈ N ∪ M := Finset.mem_union_left _ hy
    let W := ((N ∪ M).erase y).filter (fun x => ¬ G.Adj y x)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (N ∪ M).erase y) (p := G.Adj y)
    rw [Finset.card_erase_of_mem hyNM', Finset.card_union_of_disjoint hdisNM, hN8, hM8] at hsplit
    have hfe : ((N ∪ M).erase y).filter (G.Adj y) = (N ∪ M).filter (G.Adj y) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem (fun h => G.irrefl (Finset.mem_filter.mp h).2)
    rw [hfe, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisNM)] at hsplit
    have hW : W.card ≤ 8 := by
      by_contra! h9
      rcases ramsey_in_set r43 G W h9 with ⟨S, _, hS⟩ | ⟨S, hSW, hS⟩
      · exact hK4 S hS
      · have h4 : Gᶜ.IsNClique 4 (insert u S) :=
          hS.insert fun b hb => uNon b (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSW hb)).1)
        apply hI5 _ (h4.insert (a := y) ?_)
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (uNon y hyNM').symm
        · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp (hSW hb)
          exact (G.compl_adj y b).mpr ⟨fun h => (Finset.mem_erase.mp hb1).1 h.symm, hb2⟩
    change _ + W.card = _ at hsplit
    omega
  have hLsplit : ∀ y, (L.filter (G.Adj y)).card =
      (A.filter (G.Adj y)).card + (N.filter (G.Adj y)).card := fun y => filter_split G L (G.Adj u) y
  have hsumL : ∑ v ∈ L, (L.filter (G.Adj v)).card =
      ∑ a ∈ A, (L.filter (G.Adj a)).card + ∑ y ∈ N, (L.filter (G.Adj y)).card :=
    (Finset.sum_filter_add_sum_filter_not L (G.Adj u) _).symm
  have hsumN : ∑ y ∈ N, (L.filter (G.Adj y)).card =
      ∑ y ∈ N, (A.filter (G.Adj y)).card + ∑ y ∈ N, (N.filter (G.Adj y)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => hLsplit y
  have hcomm1 := cross_sum_comm G N A
  have hA_lo : 6 ≤ ∑ a ∈ A, ((L.filter (G.Adj a)).card + (N.filter (G.Adj a)).card) := by
    have hle : ∀ a ∈ A, 3 ≤ (L.filter (G.Adj a)).card + (N.filter (G.Adj a)).card := by
      intro a ha
      have haL : a ∈ L := (Finset.mem_filter.mp ha).1
      have h2 := hdegL a haL
      have hsp := hLsplit a
      have hA1 : (A.filter (G.Adj a)).card ≤ 1 := by
        have hsub : A.filter (G.Adj a) ⊆ A.erase a := by
          intro x hx
          obtain ⟨hxA, hax⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact G.irrefl hax, hxA⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ha, hA] at this
        exact this
      omega
    calc 6 = ∑ _a ∈ A, 3 := by rw [Finset.sum_const, hA]; rfl
      _ ≤ _ := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib] at hA_lo
  have hNN : ∑ y ∈ N, (N.filter (G.Adj y)).card ≤ 22 := by omega
  have hcomm2 := cross_sum_comm G N M
  have hNtot : 56 ≤ ∑ y ∈ N, ((N.filter (G.Adj y)).card + (M.filter (G.Adj y)).card) := by
    calc 56 = ∑ _y ∈ N, 7 := by rw [Finset.sum_const, hN8]; rfl
      _ ≤ _ := Finset.sum_le_sum hyNM
  have hMtot : ∑ z ∈ M, ((N.filter (G.Adj z)).card + (M.filter (G.Adj z)).card) ≤ 64 := by
    calc ∑ z ∈ M, ((N.filter (G.Adj z)).card + (M.filter (G.Adj z)).card)
        ≤ ∑ _z ∈ M, 8 := Finset.sum_le_sum hzNM
      _ = 64 := by rw [Finset.sum_const, hM8]; rfl
  have hMM : 32 ≤ ∑ z ∈ M, (M.filter (G.Adj z)).card := by
    calc 32 = ∑ _z ∈ M, 4 := by rw [Finset.sum_const, hM8]; rfl
      _ ≤ _ := Finset.sum_le_sum hdM
  rw [Finset.sum_add_distrib] at hNtot hMtot
  omega

lemma common_nbr_edge_le_three (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (R : Finset (Fin 24))
    (outR : ∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) {x y : Fin 24} (hxy : G.Adj x y) :
    (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3 := by
  by_contra! h4
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
  apply outR T (hTsub.trans (Finset.filter_subset _ _))
  refine ⟨?_, hTcard⟩
  intro a ha b hb hab
  have ha' := (Finset.mem_filter.mp (hTsub ha)).2
  have hb' := (Finset.mem_filter.mp (hTsub hb)).2
  refine (G.compl_adj a b).mpr ⟨hab, fun hadj => ?_⟩
  have h2 : G.IsNClique 2 {a, b} := ⟨by rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact hadj,
    Finset.card_pair hab⟩
  have h3 : G.IsNClique 3 (insert x {a, b}) := h2.insert fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha'.1
    · exact hb'.1
  apply hK4 (insert y (insert x {a, b}))
  refine h3.insert fun z hz => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact hxy.symm
  · exact ha'.2
  · exact hb'.2

lemma five_two_regular_finset (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (C : Finset (Fin 24)) (hC5 : C.card = 5)
    (noK3 : ∀ S ⊆ C, ¬ G.IsNClique 3 S) (noI3 : ∀ S ⊆ C, ¬ Gᶜ.IsNClique 3 S)
    (v : Fin 24) (hv : v ∈ C) : (C.filter (G.Adj v)).card = 2 := by
  classical
  have hle2 : (C.filter (G.Adj v)).card ≤ 2 := by
    by_contra! h3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
    apply noI3 T (hTsub.trans (Finset.filter_subset _ _))
    refine ⟨?_, hTcard⟩
    intro x hx y hy hxy
    refine (G.compl_adj x y).mpr ⟨hxy, fun hadj => ?_⟩
    have h2 : G.IsNClique 2 {x, y} := ⟨by rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact hadj,
      Finset.card_pair hxy⟩
    refine noK3 (insert v {x, y}) ?_ (h2.insert fun z hz => ?_)
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv
      · exact (Finset.mem_filter.mp (hTsub hx)).1
      · exact (Finset.mem_filter.mp (hTsub hy)).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_filter.mp (hTsub hx)).2
      · exact (Finset.mem_filter.mp (hTsub hy)).2
  have hge2 : 2 ≤ (C.filter (G.Adj v)).card := by
    let Non := (C.erase v).filter (fun x => ¬ G.Adj v x)
    have hsp := Finset.card_filter_add_card_filter_not (s := C.erase v) (p := G.Adj v)
    rw [Finset.card_erase_of_mem hv, hC5] at hsp
    have hfe : (C.erase v).filter (G.Adj v) = C.filter (G.Adj v) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem (fun h => G.irrefl (Finset.mem_filter.mp h).2)
    rw [hfe] at hsp
    have hNon_le2 : Non.card ≤ 2 := by
      by_contra! h3
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
      apply noK3 T (hTsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))
      refine ⟨?_, hTcard⟩
      intro x hx y hy hxy
      by_contra hna
      have hx' := Finset.mem_filter.mp (hTsub hx)
      have hy' := Finset.mem_filter.mp (hTsub hy)
      have h2 : Gᶜ.IsNClique 2 {x, y} := ⟨by rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact (G.compl_adj x y).mpr ⟨hxy, hna⟩,
        Finset.card_pair hxy⟩
      refine noI3 (insert v {x, y}) ?_ (h2.insert fun z hz => ?_)
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hv
        · exact Finset.mem_of_mem_erase hx'.1
        · exact Finset.mem_of_mem_erase hy'.1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · rw [h]; exact (G.compl_adj v x).mpr ⟨(Finset.mem_erase.mp hx'.1).1.symm, hx'.2⟩
        · rw [h]; exact (G.compl_adj v y).mpr ⟨(Finset.mem_erase.mp hy'.1).1.symm, hy'.2⟩
    change (C.filter (G.Adj v)).card + Non.card = 4 at hsp
    omega
  omega

lemma i4_a00_le_six (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (hI5 : Gᶜ.CliqueFree 5)
    (R : Finset (Fin 24)) (v1 v2 v3 v4 : Fin 24)
    (hv1 : v1 ∉ R) (hv2 : v2 ∉ R) (hv3 : v3 ∉ R) (hv4 : v4 ∉ R)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (hn12 : ¬ G.Adj v1 v2) (hn13 : ¬ G.Adj v1 v3) (hn14 : ¬ G.Adj v1 v4)
    (hn23 : ¬ G.Adj v2 v3) (hn24 : ¬ G.Adj v2 v4) (hn34 : ¬ G.Adj v3 v4) :
    (R.filter (fun u => ¬ G.Adj v1 u ∧ ¬ G.Adj v2 u)).card ≤ 6 := by
  classical
  let A00 := R.filter (fun u => ¬ G.Adj v1 u ∧ ¬ G.Adj v2 u)
  change A00.card ≤ 6
  by_contra! h7
  have hA00_noI3 : ∀ T ⊆ A00, ¬ Gᶜ.IsNClique 3 T := by
    intro T hT hc
    have h4 : Gᶜ.IsNClique 4 (insert v1 T) := hc.insert fun u hu =>
      (G.compl_adj v1 u).mpr ⟨fun h => hv1 (h ▸ (Finset.mem_filter.mp (hT hu)).1),
        (Finset.mem_filter.mp (hT hu)).2.1⟩
    apply hI5 (insert v2 (insert v1 T))
    refine h4.insert fun u hu => ?_
    rcases Finset.mem_insert.mp hu with h | hu
    · rw [h]; exact (G.compl_adj v2 v1).mpr ⟨h12.symm, fun h => hn12 h.symm⟩
    · exact (G.compl_adj v2 u).mpr ⟨fun h => hv2 (h ▸ (Finset.mem_filter.mp (hT hu)).1),
        (Finset.mem_filter.mp (hT hu)).2.2⟩
  let S3 := A00.filter (fun u => ¬ G.Adj v3 u)
  let C3 := A00.filter (G.Adj v3)
  let S4 := A00.filter (fun u => ¬ G.Adj v4 u)
  let C4 := A00.filter (G.Adj v4)
  have hS3_clq : ∀ x ∈ S3, ∀ y ∈ S3, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra hna
    have hxA := (Finset.mem_filter.mp hx).1; have hyA := (Finset.mem_filter.mp hy).1
    have h2 : Gᶜ.IsNClique 2 {x, y} := ⟨by rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact (G.compl_adj x y).mpr ⟨hxy, hna⟩,
      Finset.card_pair hxy⟩
    have h3 : Gᶜ.IsNClique 3 (insert v3 {x, y}) := h2.insert fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · rw [h]; exact (G.compl_adj v3 x).mpr ⟨fun h => hv3 (h ▸ (Finset.mem_filter.mp hxA).1), (Finset.mem_filter.mp hx).2⟩
      · rw [h]; exact (G.compl_adj v3 y).mpr ⟨fun h => hv3 (h ▸ (Finset.mem_filter.mp hyA).1), (Finset.mem_filter.mp hy).2⟩
    have h4 : Gᶜ.IsNClique 4 (insert v1 (insert v3 {x, y})) := h3.insert fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · rw [h]; exact (G.compl_adj v1 v3).mpr ⟨h13, hn13⟩
      · rw [h]; exact (G.compl_adj v1 x).mpr ⟨fun h => hv1 (h ▸ (Finset.mem_filter.mp hxA).1), (Finset.mem_filter.mp hxA).2.1⟩
      · rw [h]; exact (G.compl_adj v1 y).mpr ⟨fun h => hv1 (h ▸ (Finset.mem_filter.mp hyA).1), (Finset.mem_filter.mp hyA).2.1⟩
    apply hI5 (insert v2 (insert v1 (insert v3 {x, y})))
    refine h4.insert fun w hw => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h
    · rw [h]; exact (G.compl_adj v2 v1).mpr ⟨h12.symm, fun h => hn12 h.symm⟩
    · rw [h]; exact (G.compl_adj v2 v3).mpr ⟨h23, hn23⟩
    · rw [h]; exact (G.compl_adj v2 x).mpr ⟨fun h => hv2 (h ▸ (Finset.mem_filter.mp hxA).1), (Finset.mem_filter.mp hxA).2.2⟩
    · rw [h]; exact (G.compl_adj v2 y).mpr ⟨fun h => hv2 (h ▸ (Finset.mem_filter.mp hyA).1), (Finset.mem_filter.mp hyA).2.2⟩
  have hS4_clq : ∀ x ∈ S4, ∀ y ∈ S4, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra hna
    have hxA := (Finset.mem_filter.mp hx).1; have hyA := (Finset.mem_filter.mp hy).1
    have h2 : Gᶜ.IsNClique 2 {x, y} := ⟨by rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact (G.compl_adj x y).mpr ⟨hxy, hna⟩,
      Finset.card_pair hxy⟩
    have h3 : Gᶜ.IsNClique 3 (insert v4 {x, y}) := h2.insert fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · rw [h]; exact (G.compl_adj v4 x).mpr ⟨fun h => hv4 (h ▸ (Finset.mem_filter.mp hxA).1), (Finset.mem_filter.mp hx).2⟩
      · rw [h]; exact (G.compl_adj v4 y).mpr ⟨fun h => hv4 (h ▸ (Finset.mem_filter.mp hyA).1), (Finset.mem_filter.mp hy).2⟩
    have h4 : Gᶜ.IsNClique 4 (insert v1 (insert v4 {x, y})) := h3.insert fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · rw [h]; exact (G.compl_adj v1 v4).mpr ⟨h14, hn14⟩
      · rw [h]; exact (G.compl_adj v1 x).mpr ⟨fun h => hv1 (h ▸ (Finset.mem_filter.mp hxA).1), (Finset.mem_filter.mp hxA).2.1⟩
      · rw [h]; exact (G.compl_adj v1 y).mpr ⟨fun h => hv1 (h ▸ (Finset.mem_filter.mp hyA).1), (Finset.mem_filter.mp hyA).2.1⟩
    apply hI5 (insert v2 (insert v1 (insert v4 {x, y})))
    refine h4.insert fun w hw => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h
    · rw [h]; exact (G.compl_adj v2 v1).mpr ⟨h12.symm, fun h => hn12 h.symm⟩
    · rw [h]; exact (G.compl_adj v2 v4).mpr ⟨h24, hn24⟩
    · rw [h]; exact (G.compl_adj v2 x).mpr ⟨fun h => hv2 (h ▸ (Finset.mem_filter.mp hxA).1), (Finset.mem_filter.mp hxA).2.2⟩
    · rw [h]; exact (G.compl_adj v2 y).mpr ⟨fun h => hv2 (h ▸ (Finset.mem_filter.mp hyA).1), (Finset.mem_filter.mp hyA).2.2⟩
  have hC3_noK3 : ∀ T ⊆ C3, ¬ G.IsNClique 3 T := fun T hT hc =>
    hK4 (insert v3 T) (hc.insert fun w hw => (Finset.mem_filter.mp (hT hw)).2)
  have hC4_noK3 : ∀ T ⊆ C4, ¬ G.IsNClique 3 T := fun T hT hc =>
    hK4 (insert v4 T) (hc.insert fun w hw => (Finset.mem_filter.mp (hT hw)).2)
  have hC3_le5 : C3.card ≤ 5 := by
    by_contra! h6
    rcases ramsey_in_set six_works G C3 h6 with ⟨T, hT, hc⟩ | ⟨T, hT, hc⟩
    · exact hC3_noK3 T hT hc
    · exact hA00_noI3 T (hT.trans (Finset.filter_subset _ _)) hc
  have hC4_le5 : C4.card ≤ 5 := by
    by_contra! h6
    rcases ramsey_in_set six_works G C4 h6 with ⟨T, hT, hc⟩ | ⟨T, hT, hc⟩
    · exact hC4_noK3 T hT hc
    · exact hA00_noI3 T (hT.trans (Finset.filter_subset _ _)) hc
  have hSdis : Disjoint S3 S4 := by
    refine Finset.disjoint_left.mpr fun u hu3 hu4 => ?_
    have huA := (Finset.mem_filter.mp hu3).1
    have h2 : Gᶜ.IsNClique 2 {v3, v4} := ⟨by rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact (G.compl_adj v3 v4).mpr ⟨h34, hn34⟩,
      Finset.card_pair h34⟩
    have h3 : Gᶜ.IsNClique 3 (insert u {v3, v4}) := h2.insert fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · rw [h]; exact (G.compl_adj u v3).mpr ⟨fun h => hv3 (h ▸ (Finset.mem_filter.mp huA).1), fun h => (Finset.mem_filter.mp hu3).2 h.symm⟩
      · rw [h]; exact (G.compl_adj u v4).mpr ⟨fun h => hv4 (h ▸ (Finset.mem_filter.mp huA).1), fun h => (Finset.mem_filter.mp hu4).2 h.symm⟩
    have h4 : Gᶜ.IsNClique 4 (insert v1 (insert u {v3, v4})) := h3.insert fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · rw [h]; exact (G.compl_adj v1 u).mpr ⟨fun h => hv1 (h ▸ (Finset.mem_filter.mp huA).1), (Finset.mem_filter.mp huA).2.1⟩
      · rw [h]; exact (G.compl_adj v1 v3).mpr ⟨h13, hn13⟩
      · rw [h]; exact (G.compl_adj v1 v4).mpr ⟨h14, hn14⟩
    apply hI5 (insert v2 (insert v1 (insert u {v3, v4})))
    refine h4.insert fun w hw => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h
    · rw [h]; exact (G.compl_adj v2 v1).mpr ⟨h12.symm, fun h => hn12 h.symm⟩
    · rw [h]; exact (G.compl_adj v2 u).mpr ⟨fun h => hv2 (h ▸ (Finset.mem_filter.mp huA).1), (Finset.mem_filter.mp huA).2.2⟩
    · rw [h]; exact (G.compl_adj v2 v3).mpr ⟨h23, hn23⟩
    · rw [h]; exact (G.compl_adj v2 v4).mpr ⟨h24, hn24⟩
  have hS3_sub : S3 ⊆ C4 := fun u hu => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hu).1, by by_contra h; exact Finset.disjoint_left.mp hSdis hu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, h⟩)⟩
  have hS4_sub : S4 ⊆ C3 := fun u hu => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hu).1, by by_contra h; exact Finset.disjoint_right.mp hSdis hu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, h⟩)⟩
  have hS3_le2 : S3.card ≤ 2 := by
    by_contra! h3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
    exact hC4_noK3 T (hTsub.trans hS3_sub) ⟨fun x hx y hy hxy => hS3_clq x (hTsub hx) y (hTsub hy) hxy, hTcard⟩
  have hS4_le2 : S4.card ≤ 2 := by
    by_contra! h3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
    exact hC3_noK3 T (hTsub.trans hS4_sub) ⟨fun x hx y hy hxy => hS4_clq x (hTsub hx) y (hTsub hy) hxy, hTcard⟩
  have hsp3 := Finset.card_filter_add_card_filter_not (s := A00) (p := G.Adj v3)
  have hsp4 := Finset.card_filter_add_card_filter_not (s := A00) (p := G.Adj v4)
  change C3.card + S3.card = A00.card at hsp3
  change C4.card + S4.card = A00.card at hsp4
  have hA00_7 : A00.card = 7 := by omega
  have hC3_5 : C3.card = 5 := by omega
  have hC4_5 : C4.card = 5 := by omega
  have hS3_2 : S3.card = 2 := by omega
  have hS4_2 : S4.card = 2 := by omega
  let M3 := A00 \ (S3 ∪ S4)
  have hM3_3 : M3.card = 3 := by
    have hU : S3 ∪ S4 ⊆ A00 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU, Finset.card_union_of_disjoint hSdis, hA00_7, hS3_2, hS4_2]
  have hC3_eq : C3 = M3 ∪ S4 := by
    ext x; simp only [C3, M3, S3, S4, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hxA, h3x⟩; by_cases h4x : G.Adj v4 x
      · exact Or.inl ⟨hxA, by push Not; exact ⟨fun _ => h3x, fun _ => h4x⟩⟩
      · exact Or.inr ⟨hxA, h4x⟩
    · rintro (⟨hxA, hnot⟩ | ⟨hxA, h4x⟩)
      · exact ⟨hxA, by by_contra h; exact hnot (Or.inl ⟨hxA, h⟩)⟩
      · exact ⟨hxA, by by_contra h; exact Finset.disjoint_left.mp hSdis (Finset.mem_filter.mpr ⟨hxA, h⟩) (Finset.mem_filter.mpr ⟨hxA, h4x⟩)⟩
  have hC4_eq : C4 = M3 ∪ S3 := by
    ext x; simp only [C4, M3, S3, S4, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hxA, h4x⟩; by_cases h3x : G.Adj v3 x
      · exact Or.inl ⟨hxA, by push Not; exact ⟨fun _ => h3x, fun _ => h4x⟩⟩
      · exact Or.inr ⟨hxA, h3x⟩
    · rintro (⟨hxA, hnot⟩ | ⟨hxA, h3x⟩)
      · exact ⟨hxA, by by_contra h; exact hnot (Or.inr ⟨hxA, h⟩)⟩
      · exact ⟨hxA, by by_contra h; exact Finset.disjoint_left.mp hSdis (Finset.mem_filter.mpr ⟨hxA, h3x⟩) (Finset.mem_filter.mpr ⟨hxA, h⟩)⟩
  have hdisM3S4 : Disjoint M3 S4 := Finset.disjoint_left.mpr fun x hxM hx4 =>
    (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_right _ hx4)
  have hdisM3S3 : Disjoint M3 S3 := Finset.disjoint_left.mpr fun x hxM hx3 =>
    (Finset.mem_sdiff.mp hxM).2 (Finset.mem_union_left _ hx3)
  have hregC3 : ∀ v ∈ C3, (C3.filter (G.Adj v)).card = 2 :=
    fun v hv => five_two_regular_finset G C3 hC3_5 hC3_noK3 (fun T hT => hA00_noI3 T (hT.trans (Finset.filter_subset _ _))) v hv
  have hregC4 : ∀ v ∈ C4, (C4.filter (G.Adj v)).card = 2 :=
    fun v hv => five_two_regular_finset G C4 hC4_5 hC4_noK3 (fun T hT => hA00_noI3 T (hT.trans (Finset.filter_subset _ _))) v hv
  have hS4_to_M3 : ∑ z ∈ S4, (M3.filter (G.Adj z)).card = 2 := by
    have h1 : ∀ z ∈ S4, (M3.filter (G.Adj z)).card = 1 := by
      intro z hz
      have hd := hregC3 z (hS4_sub hz)
      rw [hC3_eq, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisM3S4)] at hd
      have hS4_1 : (S4.filter (G.Adj z)).card = 1 := by
        have heq : S4.filter (G.Adj z) = S4.erase z := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hw, hzw⟩; exact ⟨fun h => G.irrefl (h ▸ hzw), hw⟩
          · rintro ⟨hne, hw⟩; exact ⟨hw, hS4_clq z hz w hw hne.symm⟩
        rw [heq, Finset.card_erase_of_mem hz, hS4_2]
      omega
    calc ∑ z ∈ S4, (M3.filter (G.Adj z)).card = ∑ _z ∈ S4, 1 := Finset.sum_congr rfl h1
      _ = 2 := by rw [Finset.sum_const, hS4_2]; rfl
  have hM3_sum : ∑ m ∈ M3, (M3.filter (G.Adj m)).card = 4 := by
    have h1 : ∀ m ∈ M3, (M3.filter (G.Adj m)).card + (S4.filter (G.Adj m)).card = 2 := by
      intro m hm
      have hd := hregC3 m (by rw [hC3_eq]; exact Finset.mem_union_left _ hm)
      rw [hC3_eq, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisM3S4)] at hd
      exact hd
    have htot : ∑ m ∈ M3, ((M3.filter (G.Adj m)).card + (S4.filter (G.Adj m)).card) = 6 := by
      calc ∑ m ∈ M3, ((M3.filter (G.Adj m)).card + (S4.filter (G.Adj m)).card)
          = ∑ _m ∈ M3, 2 := Finset.sum_congr rfl h1
        _ = 6 := by rw [Finset.sum_const, hM3_3]; rfl
    rw [Finset.sum_add_distrib] at htot
    have hcomm := cross_sum_comm G S4 M3
    omega
  have hex_m2 : ∃ m2 ∈ M3, (M3.filter (G.Adj m2)).card = 2 := by
    by_contra! hno
    have hle1 : ∀ m ∈ M3, (M3.filter (G.Adj m)).card ≤ 1 := by
      intro m hm
      have hne := hno m hm
      have hle2 : (M3.filter (G.Adj m)).card ≤ 2 := by
        have hsub : M3.filter (G.Adj m) ⊆ M3.erase m := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => by subst h; exact G.irrefl (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hx).1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hm, hM3_3] at this; exact this
      omega
    have hsum_le3 : ∑ m ∈ M3, (M3.filter (G.Adj m)).card ≤ 3 := by
      calc ∑ m ∈ M3, (M3.filter (G.Adj m)).card ≤ ∑ _m ∈ M3, 1 := Finset.sum_le_sum hle1
        _ = 3 := by rw [Finset.sum_const, hM3_3]; rfl
    omega
  obtain ⟨m2, hm2, hm2_deg⟩ := hex_m2
  have hm2_noS4 : ∀ z ∈ S4, ¬ G.Adj m2 z := by
    have hd := hregC3 m2 (by rw [hC3_eq]; exact Finset.mem_union_left _ hm2)
    rw [hC3_eq, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisM3S4), hm2_deg] at hd
    have h0 : (S4.filter (G.Adj m2)).card = 0 := by omega
    exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)
  have hm2_noS3 : ∀ z ∈ S3, ¬ G.Adj m2 z := by
    have hd := hregC4 m2 (by rw [hC4_eq]; exact Finset.mem_union_left _ hm2)
    rw [hC4_eq, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisM3S3), hm2_deg] at hd
    have h0 : (S3.filter (G.Adj m2)).card = 0 := by omega
    exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)
  have hUcard : (S3 ∪ S4).card = 4 := by rw [Finset.card_union_of_disjoint hSdis, hS3_2, hS4_2]
  apply hK4 (S3 ∪ S4)
  refine ⟨?_, hUcard⟩
  intro x hx y hy hxy
  by_contra hna
  have hxA : x ∈ A00 := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hx
  have hyA : y ∈ A00 := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hy
  have hm2A : m2 ∈ A00 := (Finset.mem_sdiff.mp hm2).1
  have hm2_nx : ¬ G.Adj m2 x := by
    rcases Finset.mem_union.mp hx with h | h
    · exact hm2_noS3 x h
    · exact hm2_noS4 x h
  have hm2_ny : ¬ G.Adj m2 y := by
    rcases Finset.mem_union.mp hy with h | h
    · exact hm2_noS3 y h
    · exact hm2_noS4 y h
  have hm2_nex : m2 ≠ x := fun h => (Finset.mem_sdiff.mp hm2).2 (h ▸ hx)
  have hm2_ney : m2 ≠ y := fun h => (Finset.mem_sdiff.mp hm2).2 (h ▸ hy)
  have h2 : Gᶜ.IsNClique 2 {x, y} := ⟨by rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact (G.compl_adj x y).mpr ⟨hxy, hna⟩,
    Finset.card_pair hxy⟩
  refine hA00_noI3 (insert m2 {x, y}) ?_ (h2.insert fun w hw => ?_)
  · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · rw [h]; exact (G.compl_adj m2 x).mpr ⟨hm2_nex, hm2_nx⟩
    · rw [h]; exact (G.compl_adj m2 y).mpr ⟨hm2_ney, hm2_ny⟩

lemma i4_pair_cover (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (hI5 : Gᶜ.CliqueFree 5)
    (L R : Finset (Fin 24)) (hRc : R.card = 14) (hdis : Disjoint L R)
    {v1 v2 : Fin 24} (hv1L : v1 ∈ L) (hv2L : v2 ∈ L) (h12 : v1 ≠ v2)
    {S : Finset (Fin 24)} (hSL : S ⊆ L) (hv1S : v1 ∈ S) (hv2S : v2 ∈ S) (hS : Gᶜ.IsNClique 4 S) :
    8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card := by
  have hcard_er : ((S.erase v1).erase v2).card = 2 := by
    have h2S : v2 ∈ S.erase v1 := Finset.mem_erase.mpr ⟨h12.symm, hv2S⟩
    rw [Finset.card_erase_of_mem h2S, Finset.card_erase_of_mem hv1S, hS.2]
  obtain ⟨v3, v4, h34, h34eq⟩ := Finset.card_eq_two.mp hcard_er
  have hv3er : v3 ∈ (S.erase v1).erase v2 := h34eq.symm ▸ by simp
  have hv4er : v4 ∈ (S.erase v1).erase v2 := h34eq.symm ▸ by simp
  have h23 : v2 ≠ v3 := (Finset.ne_of_mem_erase hv3er).symm
  have h24 : v2 ≠ v4 := (Finset.ne_of_mem_erase hv4er).symm
  have hv3er1 : v3 ∈ S.erase v1 := Finset.mem_of_mem_erase hv3er
  have hv4er1 : v4 ∈ S.erase v1 := Finset.mem_of_mem_erase hv4er
  have h13 : v1 ≠ v3 := (Finset.ne_of_mem_erase hv3er1).symm
  have h14 : v1 ≠ v4 := (Finset.ne_of_mem_erase hv4er1).symm
  have hv3S : v3 ∈ S := Finset.mem_of_mem_erase hv3er1
  have hv4S : v4 ∈ S := Finset.mem_of_mem_erase hv4er1
  have hn12 : ¬ G.Adj v1 v2 := ((G.compl_adj v1 v2).mp (hS.1 hv1S hv2S h12)).2
  have hn13 : ¬ G.Adj v1 v3 := ((G.compl_adj v1 v3).mp (hS.1 hv1S hv3S h13)).2
  have hn14 : ¬ G.Adj v1 v4 := ((G.compl_adj v1 v4).mp (hS.1 hv1S hv4S h14)).2
  have hn23 : ¬ G.Adj v2 v3 := ((G.compl_adj v2 v3).mp (hS.1 hv2S hv3S h23)).2
  have hn24 : ¬ G.Adj v2 v4 := ((G.compl_adj v2 v4).mp (hS.1 hv2S hv4S h24)).2
  have hn34 : ¬ G.Adj v3 v4 := ((G.compl_adj v3 v4).mp (hS.1 hv3S hv4S h34)).2
  have hv1R : v1 ∉ R := fun h => Finset.disjoint_left.mp hdis hv1L h
  have hv2R : v2 ∉ R := fun h => Finset.disjoint_left.mp hdis hv2L h
  have hv3R : v3 ∉ R := fun h => Finset.disjoint_left.mp hdis (hSL hv3S) h
  have hv4R : v4 ∉ R := fun h => Finset.disjoint_left.mp hdis (hSL hv4S) h
  have ha00 := i4_a00_le_six G hK4 hI5 R v1 v2 v3 v4 hv1R hv2R hv3R hv4R
    h12 h13 h14 h23 h24 h34 hn12 hn13 hn14 hn23 hn24 hn34
  have hsp := Finset.card_filter_add_card_filter_not (s := R) (p := fun u => G.Adj v1 u ∨ G.Adj v2 u)
  rw [hRc] at hsp
  have hfe : R.filter (fun u => ¬ (G.Adj v1 u ∨ G.Adj v2 u)) =
      R.filter (fun u => ¬ G.Adj v1 u ∧ ¬ G.Adj v2 u) := by
    ext u; simp [not_or]
  rw [hfe] at hsp
  omega

theorem main : H1 → H2 →
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 G _ hK4 hI5 L M7 R noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcrossR hs
  have hLc : L.card = 10 := by decide
  have hRc : R.card = 14 := by decide
  have hM7c : M7.card = 7 := by decide
  have hdis : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun v hvL hvR => ?_
    have h1' := (Finset.mem_filter.mp hvL).2
    have h2' := (Finset.mem_filter.mp hvR).2
    omega
  have hcov : L ∪ R = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, L, R, Finset.mem_filter, true_and]
    omega
  have hM7_subL : M7 ⊆ L := by
    intro x hx
    simp only [L, M7, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  have h0L : (0 : Fin 24) ∈ L := by decide
  have h0M7 : (0 : Fin 24) ∉ M7 := by decide
  have hs' : (∑ v ∈ L, (L.filter (G.Adj v)).card) = 20 ∨
      (∑ v ∈ L, (L.filter (G.Adj v)).card) = 22 ∨
      (∑ v ∈ L, (L.filter (G.Adj v)).card) = 24 ∨
      (∑ v ∈ L, (L.filter (G.Adj v)).card) = 26 ∨
      (∑ v ∈ L, (L.filter (G.Adj v)).card) = 28 := hs
  have hs28 : ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ 28 := by omega
  have hR8 : ∀ u ∈ R, 8 ≤ G.degree u := by
    intro u hu
    have h7 := (hcrossR u hu).2.2.1
    by_contra hlt
    exact @no_outer_seven_deg2 G _ hK4 hI5 L R hLc hRc hdis hcov outR
      (fun v hv => (hdegL v hv).1) (fun w hw => (hcrossR w hw).1) hs28 u hu (by omega)
  have hcross8 : ∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13 :=
    fun u hu => ⟨(hcrossR u hu).1, (hcrossR u hu).2.1, hR8 u hu, (hcrossR u hu).2.2.2⟩
  have hEdge : ∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3 :=
    fun x _ y _ hxy => common_nbr_edge_le_three G hK4 R outR hxy
  have hI4cov : ∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card := by
    rintro v1 hv1 v2 hv2 hne ⟨S, hSL, hv1S, hv2S, hS⟩
    exact i4_pair_cover G hK4 hI5 L R hRc hdis hv1 hv2 hne hSL hv1S hv2S hS
  have hex_x : ∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card := by
    rcases ramsey_in_set six_works G M7 (by omega) with ⟨S, hSM, hS⟩ | ⟨S, hSM, hS⟩
    · exact absurd hS (noTri S (hSM.trans hM7_subL))
    · obtain ⟨x, hxS⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hS.2]; omega)
      have hxM : x ∈ M7 := hSM hxS
      have h0x : (0 : Fin 24) ≠ x := fun h => h0M7 (h ▸ hxM)
      have hS4 : Gᶜ.IsNClique 4 (insert 0 S) := hS.insert fun y hy =>
        (G.compl_adj 0 y).mpr ⟨fun h => h0M7 (h ▸ hSM hy), h0M y (hSM hy)⟩
      have hS4L : insert 0 S ⊆ L := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact h0L
        · exact hM7_subL (hSM hy)
      exact ⟨x, hxM, i4_pair_cover G hK4 hI5 L R hRc hdis h0L (hM7_subL hxM) h0x hS4L
        (Finset.mem_insert_self 0 S) (Finset.mem_insert_of_mem hxS) hS4⟩
  rcases hs' with h20 | h22 | h24 | h26 | h28
  · exact @h1 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcross8
      hEdge hex_x hI4cov (Or.inl h20)
  · exact @h1 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcross8
      hEdge hex_x hI4cov (Or.inr (Or.inl h22))
  · exact @h1 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcross8
      hEdge hex_x hI4cov (Or.inr (Or.inr h24))
  · exact @h2 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcross8
      hEdge hex_x hI4cov (Or.inl h26)
  · exact @h2 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcross8
      hEdge hex_x hI4cov (Or.inr h28)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
