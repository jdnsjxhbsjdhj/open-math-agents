import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4

/-!
# Degree-one regime (`a ∈ {7, 8}`): split `a = 7` vs `a = 8`, parity on `M8`, `8 ≤ deg(u)` on `sum = 20`, `I4`-cover, and `|N_R(0) ∩ N_R(1)| ≤ 3`

Splits `R1.H2.R1.H1.R1.H1.R1.H4.R1.H4` into `H1` (`|N_R(0)| = 7`) and `H2` (`|N_R(0)| = 8`),
attaching:
1. Handshake parity `∑ x ∈ M8, deg_{M8}(x) ∈ {20, 22, 24}`.
2. `no_outer_seven_m8_20`: when `∑ x ∈ M8, deg_{M8}(x) = 20`, every `u ∈ R` has `8 ≤ G.degree u`.
3. `common_nbr_01_le_three`: `|N_R(0) ∩ N_R(1)| ≤ 3`.
4. `i4_a00_le_six`: on `a = 7`, `∃ x ∈ M8, 8 ≤ |N_R(0) ∪ N_R(x)|`.
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1

/-- `a = 7` branch with `M8` parity, `8 ≤ deg(u)` on `sum = 20`, `|N_R(0) ∩ N_R(1)| ≤ 3`, and `∃ x ∈ M8, 8 ≤ |N_R(0) ∪ N_R(x)|`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (R.filter (G.Adj 0)).card = 7 →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (let s := ∑ x ∈ M8, (M8.filter (G.Adj x)).card; s = 20 ∨ s = 22 ∨ s = 24) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    ((∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 20 → ∀ u ∈ R, 8 ≤ G.degree u) →
    (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
    (∃ x ∈ M8, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    False

/-- `a = 8` branch with `M8` parity, `8 ≤ deg(u)` on `sum = 20`, and `|N_R(0) ∩ N_R(1)| ≤ 3`. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (R.filter (G.Adj 0)).card = 8 →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (let s := ∑ x ∈ M8, (M8.filter (G.Adj x)).card; s = 20 ∨ s = 22 ∨ s = 24) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    ((∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 20 → ∀ u ∈ R, 8 ≤ G.degree u) →
    (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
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

lemma even_induced_deg_sum (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (S : Finset (Fin 24)) :
    Even (∑ x ∈ S, (S.filter (G.Adj x)).card) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : ((insert a s).filter (G.Adj a)).card = (s.filter (G.Adj a)).card := by
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hadj⟩
        · exact absurd hadj (G.irrefl)
        · exact ⟨hx, hadj⟩
      · rintro ⟨hx, hadj⟩; exact ⟨Or.inr hx, hadj⟩
    have h2 : ∑ x ∈ s, ((insert a s).filter (G.Adj x)).card =
        (∑ x ∈ s, (s.filter (G.Adj x)).card) + (s.filter (G.Adj a)).card := by
      have hstep : ∀ x ∈ s, ((insert a s).filter (G.Adj x)).card =
          (s.filter (G.Adj x)).card + (if G.Adj a x then 1 else 0) := by
        intro x _
        by_cases hax : G.Adj a x
        · have heq : (insert a s).filter (G.Adj x) = insert a (s.filter (G.Adj x)) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hxy⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hy, hxy⟩
            · rintro (rfl | ⟨hy, hxy⟩)
              · exact ⟨Or.inl rfl, hax.symm⟩
              · exact ⟨Or.inr hy, hxy⟩
          rw [heq, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1), if_pos hax]
        · have heq : (insert a s).filter (G.Adj x) = s.filter (G.Adj x) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hxy⟩
              · exact absurd hxy.symm hax
              · exact ⟨hy, hxy⟩
            · rintro ⟨hy, hxy⟩; exact ⟨Or.inr hy, hxy⟩
          rw [heq, if_neg hax, add_zero]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.card_filter]
    rw [h1, h2]
    rcases ih with ⟨k, hk⟩
    exact ⟨k + (s.filter (G.Adj a)).card, by omega⟩

lemma indep_card_le_three (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hI5 : Gᶜ.CliqueFree 5) (L : Finset (Fin 24)) (noTri : ∀ S ⊆ L, ¬ G.IsNClique 3 S)
    (u : Fin 24) (huL : u ∉ L) (N : Finset (Fin 24)) (hNL : N ⊆ L)
    (hNu : ∀ x ∈ N, ¬ G.Adj u x) (v : Fin 24) (hvL : v ∈ L) :
    (N.filter (G.Adj v)).card ≤ 3 := by
  by_contra! h4
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
  have hTind : Gᶜ.IsNClique 4 T := by
    refine ⟨?_, hTcard⟩
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp (hTsub hx)
    have hy' := Finset.mem_filter.mp (hTsub hy)
    refine (G.compl_adj x y).mpr ⟨hxy, fun hadj => ?_⟩
    have h2 : G.IsNClique 2 {x, y} := ⟨by
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact hadj,
      Finset.card_pair hxy⟩
    refine noTri (insert v {x, y}) ?_ (h2.insert fun z hz => ?_)
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hvL
      · exact hNL hx'.1
      · exact hNL hy'.1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx'.2
      · exact hy'.2
  apply hI5 (insert u T)
  refine hTind.insert fun x hx => ?_
  have hxN : x ∈ N := (Finset.mem_filter.mp (hTsub hx)).1
  exact (G.compl_adj u x).mpr ⟨fun h => huL (h ▸ hNL hxN), hNu x hxN⟩

lemma induced_sum_erase (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (S : Finset (Fin 24)) (a : Fin 24) (ha : a ∈ S) :
    ∑ x ∈ S.erase a, ((S.erase a).filter (G.Adj x)).card + 2 * (S.filter (G.Adj a)).card =
      ∑ x ∈ S, (S.filter (G.Adj x)).card := by
  classical
  have h1 : ∀ x ∈ S.erase a,
      (S.filter (G.Adj x)).card =
        ((S.erase a).filter (G.Adj x)).card + (if G.Adj x a then 1 else 0) := by
    intro x _
    have hsp : S.filter (G.Adj x) =
        (S.erase a).filter (G.Adj x) ∪ (if G.Adj x a then {a} else ∅) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      split_ifs with h
      · simp only [Finset.mem_singleton]; constructor
        · rintro ⟨hyS, hxy⟩; by_cases hya : y = a
          · exact Or.inr hya
          · exact Or.inl ⟨⟨hya, hyS⟩, hxy⟩
        · rintro (⟨⟨_, hyS⟩, hxy⟩ | rfl)
          · exact ⟨hyS, hxy⟩
          · exact ⟨ha, h⟩
      · simp only [Finset.notMem_empty, or_false]; constructor
        · rintro ⟨hyS, hxy⟩; exact ⟨⟨fun hya => h (hya ▸ hxy), hyS⟩, hxy⟩
        · rintro ⟨⟨_, hyS⟩, hxy⟩; exact ⟨hyS, hxy⟩
    rw [hsp, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs
      · exact Finset.disjoint_singleton_right.mpr (by simp)
      · exact Finset.disjoint_empty_right _
  have hsum_er : ∑ x ∈ S.erase a, (S.filter (G.Adj x)).card =
      ∑ x ∈ S.erase a, ((S.erase a).filter (G.Adj x)).card +
      ∑ x ∈ S.erase a, (if G.Adj x a then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl h1
  have hind : ∑ x ∈ S.erase a, (if G.Adj x a then 1 else 0) = (S.filter (G.Adj a)).card := by
    rw [← Finset.card_filter]
    congr 1
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxS⟩, hxa⟩; exact ⟨hxS, hxa.symm⟩
    · rintro ⟨hxS, hax⟩; exact ⟨⟨fun h => by subst h; exact G.irrefl hax, hxS⟩, hax.symm⟩
  rw [← Finset.add_sum_erase _ _ ha, hsum_er, hind]
  omega

lemma no_outer_seven_m8_20 (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (hI5 : Gᶜ.CliqueFree 5)
    (L M8 R : Finset (Fin 24)) (hLc : L.card = 10) (hRc : R.card = 14)
    (hdis : Disjoint L R) (hcov : L ∪ R = Finset.univ)
    (noTri : ∀ S ⊆ L, ¬ G.IsNClique 3 S)
    (outR : ∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S)
    (hLpart : L = insert 0 (insert 1 M8))
    (h0M8 : (0 : Fin 24) ∉ M8) (h1M8 : (1 : Fin 24) ∉ M8)
    (h01 : G.Adj 0 1) (h0M : ∀ x ∈ M8, ¬ G.Adj 0 x)
    (hdeg1 : (L.filter (G.Adj 1)).card ≤ 4)
    (hM8deg : ∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card)
    (hM8sum : ∑ x ∈ M8, (M8.filter (G.Adj x)).card = 20)
    (hcross : ∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card)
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
  have hdisNM : Disjoint N M := Finset.disjoint_left.mpr fun x hxN hxM =>
    Finset.disjoint_left.mp hdis (hmemN hxN).1 (hmemM hxM).1
  have hAN : A.card + N.card = 10 := by
    rw [← hLc]; exact Finset.card_filter_add_card_filter_not (s := L) (p := G.Adj u)
  have hBM : B.card + M.card = 13 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := R.erase u) (p := G.Adj u)
    rw [Finset.card_erase_of_mem hu, hRc] at h1
    have h2 : (R.erase u).filter (G.Adj u) = B := by
      ext x; simp only [B, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hx⟩, ha⟩; exact ⟨hx, ha⟩
      · rintro ⟨hx, ha⟩; exact ⟨⟨fun h => by subst h; exact G.irrefl ha, hx⟩, ha⟩
    rw [h2] at h1; exact h1
  have hdegu : G.degree u = A.card + B.card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hm : G.neighborFinset u = A ∪ B := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, A, B, Finset.mem_filter]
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
  have hNN_ge24 : 24 ≤ ∑ y ∈ N, (N.filter (G.Adj y)).card := by omega
  have hNsub : N ⊆ L := fun x hx => (hmemN hx).1
  have hNu : ∀ x ∈ N, ¬ G.Adj u x := fun x hx => (hmemN hx).2
  have hdegN_le : ∀ v ∈ L, (N.filter (G.Adj v)).card ≤ 3 :=
    fun v hv => indep_card_le_three G hI5 L noTri u hLu N hNsub hNu v hv
  have hdegN_eq3 : ∀ y ∈ N, (N.filter (G.Adj y)).card = 3 := by
    intro y hy
    by_contra hne
    have hy2 : (N.filter (G.Adj y)).card ≤ 2 := by have := hdegN_le y (hNsub hy); omega
    have hsum : ∑ x ∈ N, (N.filter (G.Adj x)).card ≤ 23 := by
      rw [← Finset.add_sum_erase _ _ hy]
      have hrest : ∑ x ∈ N.erase y, (N.filter (G.Adj x)).card ≤ 21 := by
        calc ∑ x ∈ N.erase y, (N.filter (G.Adj x)).card
            ≤ ∑ _x ∈ N.erase y, 3 := Finset.sum_le_sum fun x hx => hdegN_le x (hNsub (Finset.mem_of_mem_erase hx))
          _ = 21 := by rw [Finset.sum_const, Finset.card_erase_of_mem hy, hN8]; rfl
      omega
    omega
  have h0L : (0 : Fin 24) ∈ L := by rw [hLpart]; simp
  have hdeg0 : (L.filter (G.Adj 0)).card = 1 := by
    have heq : L.filter (G.Adj 0) = {1} := by
      ext v; rw [hLpart]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hvM, hadj⟩
        · exact absurd hadj G.irrefl
        · rfl
        · exact absurd hadj (h0M v hvM)
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h01⟩
    rw [heq]; simp
  have h0inA : (0 : Fin 24) ∈ A := by
    by_contra hnot
    have h0N : (0 : Fin 24) ∈ N := Finset.mem_filter.mpr ⟨h0L, fun ha => hnot (Finset.mem_filter.mpr ⟨h0L, ha⟩)⟩
    have h3 := hdegN_eq3 0 h0N
    have hle : (N.filter (G.Adj 0)).card ≤ (L.filter (G.Adj 0)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hNsub)
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (A.erase 0).card = 1 by rw [Finset.card_erase_of_mem h0inA, hA])
  have haA : a ∈ A := Finset.mem_of_mem_erase (ha.symm ▸ Finset.mem_singleton_self a)
  have hane0 : a ≠ 0 := Finset.ne_of_mem_erase (ha.symm ▸ Finset.mem_singleton_self a)
  have hAeq : A = {0, a} := by
    ext x; constructor
    · intro hx; by_cases h0 : x = 0
      · simp [h0]
      · have : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨h0, hx⟩
        rw [ha] at this; simp [Finset.mem_singleton.mp this]
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  have hNeq : N = L \ {0, a} := by
    ext x; rw [← hAeq]; simp only [N, A, Finset.mem_filter, Finset.mem_sdiff]; tauto
  by_cases ha1 : a = 1
  · have hNM8 : N = M8 := by
      rw [hNeq, ha1, hLpart]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hxM, hne⟩
        · exact absurd (Or.inl rfl) hne
        · exact absurd (Or.inr rfl) hne
        · exact hxM
      · intro hxM; refine ⟨Or.inr (Or.inr hxM), ?_⟩
        rintro (rfl | rfl)
        · exact h0M8 hxM
        · exact h1M8 hxM
    rw [hNM8, hM8sum] at hNN_ge24
    omega
  · have haL : a ∈ L := (Finset.mem_filter.mp haA).1
    have haM8 : a ∈ M8 := by
      rw [hLpart] at haL; simp only [Finset.mem_insert] at haL
      rcases haL with h | h | h
      · exact absurd h hane0
      · exact absurd h ha1
      · exact h
    have hNeq2 : N = insert 1 (M8.erase a) := by
      rw [hNeq, hLpart]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | rfl | hxM, hne⟩
        · exact absurd (Or.inl rfl) hne
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hne (Or.inr h), hxM⟩
      · rintro (rfl | ⟨hxa, hxM⟩)
        · exact ⟨Or.inr (Or.inl rfl), by push Not; exact ⟨by decide, fun h => ha1 h.symm⟩⟩
        · refine ⟨Or.inr (Or.inr hxM), ?_⟩
          rintro (rfl | rfl)
          · exact h0M8 hxM
          · exact hxa rfl
    have h1notEr : (1 : Fin 24) ∉ M8.erase a := fun h => h1M8 (Finset.mem_of_mem_erase h)
    have hEr_eq : N.erase 1 = M8.erase a := by
      rw [hNeq2, Finset.erase_insert h1notEr]
    have h1inN : (1 : Fin 24) ∈ N := by rw [hNeq2]; simp
    have hsum_er := induced_sum_erase G N 1 h1inN
    rw [hEr_eq] at hsum_er
    have hsum_m8 := induced_sum_erase G M8 a haM8
    have hdeg1_N : (N.filter (G.Adj 1)).card ≤ 3 := by
      have h0inL1 : (0 : Fin 24) ∈ L.filter (G.Adj 1) := Finset.mem_filter.mpr ⟨h0L, h01.symm⟩
      have hsub : N.filter (G.Adj 1) ⊆ (L.filter (G.Adj 1)).erase 0 := by
        intro x hx
        obtain ⟨hxN, h1x⟩ := Finset.mem_filter.mp hx
        have hxne0 : x ≠ 0 := by
          rw [hNeq] at hxN; exact fun h => (Finset.mem_sdiff.mp hxN).2 (by simp [h])
        exact Finset.mem_erase.mpr ⟨hxne0, Finset.mem_filter.mpr ⟨hNsub hxN, h1x⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0inL1] at hle
      omega
    have hdega : 2 ≤ (M8.filter (G.Adj a)).card := hM8deg a haM8
    omega

lemma common_nbr_01_le_three (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (R : Finset (Fin 24))
    (outR : ∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) (h01 : G.Adj 0 1) :
    (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 := by
  by_contra! h4
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
  apply outR T (hTsub.trans (Finset.filter_subset _ _))
  refine ⟨?_, hTcard⟩
  intro x hx y hy hxy
  have hx' := (Finset.mem_filter.mp (hTsub hx)).2
  have hy' := (Finset.mem_filter.mp (hTsub hy)).2
  refine (G.compl_adj x y).mpr ⟨hxy, fun hadj => ?_⟩
  have h2 : G.IsNClique 2 {x, y} := ⟨by rw [Finset.coe_pair, SimpleGraph.isClique_pair]; intro _; exact hadj,
    Finset.card_pair hxy⟩
  have h3 : G.IsNClique 3 (insert 0 {x, y}) := h2.insert fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx'.1
    · exact hy'.1
  apply hK4 (insert 1 (insert 0 {x, y}))
  refine h3.insert fun z hz => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact h01.symm
  · exact hx'.2
  · exact hy'.2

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
  -- Every z ∈ S4 has deg_{S4}(z) = 1 (since S4 is an edge of size 2), so deg_{M3}(z) = 1, hence e(S4, M3) = 2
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
  -- Hence ∃ m2 ∈ M3 with deg_{M3}(m2) = 2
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
  -- m2 has 0 neighbors in S4 and 0 neighbors in S3!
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
  -- Therefore S3 ∪ S4 (size 4) is a K4 in G!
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

theorem main : H1 → H2 →
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
  classical
  intro h1 h2 G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL hR0 hcrossL hM8deg hM8sum hdegR hcrossR
  have hLc : L.card = 10 := by decide
  have hRc : R.card = 14 := by decide
  have hM8c : M8.card = 8 := by decide
  have hdis : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun v hvL hvR => ?_
    have h1' := (Finset.mem_filter.mp hvL).2
    have h2' := (Finset.mem_filter.mp hvR).2
    omega
  have hcov : L ∪ R = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true, L, R, Finset.mem_filter, true_and]; omega
  have hLpart : L = insert 0 (insert 1 M8) := by
    ext v; simp only [L, M8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have h0M8 : (0 : Fin 24) ∉ M8 := by decide
  have h1M8 : (1 : Fin 24) ∉ M8 := by decide
  have h01le3 : (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 :=
    common_nbr_01_le_three G hK4 R outR h01
  -- Exists x ∈ M8 with |N_R(0) ∪ N_R(x)| ≥ 8 via R(3,3) = 6 on M8 + i4_a00_le_six
  have hex_x : ∃ x ∈ M8, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card := by
    have hM8_subL : M8 ⊆ L := by rw [hLpart]; intro x hx; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    rcases ramsey_in_set six_works G M8 (by omega) with ⟨S, hSM, hS⟩ | ⟨S, hSM, hS⟩
    · exact absurd hS (noTri S (hSM.trans hM8_subL))
    · obtain ⟨x, hxS⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hS.2]; omega)
      have hS1 : (S.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxS, hS.2]
      obtain ⟨y, z, hyz, hSyz⟩ := Finset.card_eq_two.mp hS1
      have hyEr : y ∈ S.erase x := hSyz.symm ▸ by simp
      have hzEr : z ∈ S.erase x := hSyz.symm ▸ by simp
      have hyS : y ∈ S := Finset.mem_of_mem_erase hyEr
      have hzS : z ∈ S := Finset.mem_of_mem_erase hzEr
      have hxy : x ≠ y := (Finset.ne_of_mem_erase hyEr).symm
      have hxz : x ≠ z := (Finset.ne_of_mem_erase hzEr).symm
      have hxM : x ∈ M8 := hSM hxS
      have hyM : y ∈ M8 := hSM hyS
      have hzM : z ∈ M8 := hSM hzS
      have h0R : (0 : Fin 24) ∉ R := by decide
      have hxR : x ∉ R := fun h => Finset.disjoint_left.mp hdis (hM8_subL hxM) h
      have hyR : y ∉ R := fun h => Finset.disjoint_left.mp hdis (hM8_subL hyM) h
      have hzR : z ∉ R := fun h => Finset.disjoint_left.mp hdis (hM8_subL hzM) h
      have h0x : (0 : Fin 24) ≠ x := fun h => h0M8 (h ▸ hxM)
      have h0y : (0 : Fin 24) ≠ y := fun h => h0M8 (h ▸ hyM)
      have h0z : (0 : Fin 24) ≠ z := fun h => h0M8 (h ▸ hzM)
      have hnxy : ¬ G.Adj x y := ((G.compl_adj x y).mp (hS.1 hxS hyS hxy)).2
      have hnxz : ¬ G.Adj x z := ((G.compl_adj x z).mp (hS.1 hxS hzS hxz)).2
      have hnyz : ¬ G.Adj y z := ((G.compl_adj y z).mp (hS.1 hyS hzS hyz)).2
      have ha00 := i4_a00_le_six G hK4 hI5 R 0 x y z h0R hxR hyR hzR h0x h0y h0z hxy hxz hyz
        (h0M x hxM) (h0M y hyM) (h0M z hzM) hnxy hnxz hnyz
      have hsp := Finset.card_filter_add_card_filter_not (s := R) (p := fun u => G.Adj 0 u ∨ G.Adj x u)
      rw [hRc] at hsp
      have hfe : R.filter (fun u => ¬ (G.Adj 0 u ∨ G.Adj x u)) = R.filter (fun u => ¬ G.Adj 0 u ∧ ¬ G.Adj x u) := by
        ext u; simp [not_or]
      rw [hfe] at hsp
      exact ⟨x, hxM, by omega⟩
  have heven := even_induced_deg_sum G M8
  obtain ⟨k, hk⟩ := heven
  have hcases : (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 20 ∨
      (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 22 ∨
      (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 24 := by omega
  have hR8_of_20 : (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = 20 → ∀ u ∈ R, 8 ≤ G.degree u := by
    intro h20 u hu
    have h7 := (hcrossR u hu).2.2.1
    by_contra hlt
    exact @no_outer_seven_m8_20 G _ hK4 hI5 L M8 R hLc hRc hdis hcov noTri outR hLpart h0M8 h1M8
      h01 h0M (hdegL 1 (by decide)).2 (fun x hx => (hM8deg x hx).1) h20
      (fun w hw => (hcrossR w hw).1) u hu (by omega)
  rcases (show (R.filter (G.Adj 0)).card = 7 ∨ (R.filter (G.Adj 0)).card = 8 by omega) with ha7 | ha8
  · exact @h1 G _ hK4 hI5 noTri outR h01 h0M hdegL ha7 hcrossL hM8deg hcases hdegR hcrossR hR8_of_20 h01le3 hex_x
  · exact @h2 G _ hK4 hI5 noTri outR h01 h0M hdegL ha8 hcrossL hM8deg hcases hdegR hcrossR hR8_of_20 h01le3

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
