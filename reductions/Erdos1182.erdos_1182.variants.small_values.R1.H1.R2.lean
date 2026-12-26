import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

-- Credit: @bigdegenenergy

/-! Reduction of the small values of F(n) for n = 3..12.
Discharges F(3) <= 2, F(4) = 5, F(5) = 7, F(6) = 8, and all upper bounds
F(7) <= 11, F(8) <= 11, F(9) <= 16, F(10) <= 18, F(11) <= 23, F(12) <= 23.
Splits the remaining lower bounds by vertex order into four hypotheses. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2

open SimpleGraph Finset

/-- Lower bound for F(7). -/
def H1 : Prop := 11 ≤ Erdos1182.F 7

/-- Lower bound for F(8). -/
def H2 : Prop := 11 ≤ Erdos1182.F 8

/-- Lower bounds for F(9) and F(10). -/
def H3 : Prop := 16 ≤ Erdos1182.F 9 ∧ 18 ≤ Erdos1182.F 10

/-- Lower bounds for F(11) and F(12). -/
def H4 : Prop := 23 ≤ Erdos1182.F 11 ∧ 23 ≤ Erdos1182.F 12

lemma eraseTail {A : Type} [DecidableEq A] {x : A} {xs ys : List A}
    (h : (x :: xs).Subperm ys) : xs.Subperm (ys.erase x) := by
  apply List.subperm_iff_count.mpr
  intro a
  have ha := List.subperm_iff_count.mp h a
  by_cases he : a = x
  · subst a
    simp only [List.count_cons_self, List.count_erase_self] at *
    omega
  · simpa [List.count_cons, List.count_erase_of_ne he, he, Ne.symm he] using ha

lemma search_complete {V A : Type} [DecidableEq A] (edge : V → V → Bool) (red : A → A → Bool)
    (colors : List A) (allColors : ∀ c, c ∈ colors) (label : V → A)
    (valid : ∀ v w, edge v w = true → red (label v) (label w) = false)
    (order : List V) (used : List (V × A)) (supply : List A)
    (prior : ∀ p ∈ used, p.2 = label p.1) (enough : (order.map label).Subperm supply) :
    (order.foldr (fun v cont seen stock => colors.any (fun c =>
      stock.contains c && (seen.all fun p => !(edge v p.1 && red c p.2)) &&
        cont ((v, c) :: seen) (stock.erase c))) (fun _ _ => true)) used supply = true := by
  induction order generalizing used supply with
  | nil => rfl
  | cons v vs ih =>
    apply List.any_eq_true.mpr
    refine ⟨label v, allColors _, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply List.contains_iff_mem.mpr
      obtain ⟨l, hp, hs⟩ := enough
      exact hs.subset (hp.mem_iff.mpr (by simp))
    · apply List.all_eq_true.mpr
      intro p hp
      rw [prior p hp]
      cases he : edge v p.1 with
      | false => simp
      | true => simp [valid _ _ he]
    · apply ih _ _ _ (eraseTail enough)
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · rfl
      · exact prior p h

lemma excludes {n h t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : SimpleGraph (Fin t)) [DecidableRel R.Adj] (group : Fin h → Fin t)
    (check : ((List.finRange n).foldr (fun v cont seen stock => (List.finRange t).any (fun c =>
      stock.contains c && (seen.all fun p => !(decide (G.Adj v p.1) && decide (R.Adj c p.2))) &&
        cont ((v, c) :: seen) (stock.erase c))) (fun _ _ => true))
      ([] : List (Fin n × Fin t)) ((List.finRange h).map group) = false) :
    ¬ G ⊑ (R.comap group)ᶜ := by
  rintro ⟨e⟩
  let label (i : Fin n) := group (e i)
  have enoughVertices : ((List.finRange n).map (fun v => e v)).Subperm (List.finRange h) :=
    ((List.nodup_finRange _).map e.injective).subperm (by intro x _; simp)
  obtain ⟨l, hp, hs⟩ := enoughVertices
  have en : ((List.finRange n).map label).Subperm ((List.finRange h).map group) := by
    refine ⟨l.map group, ?_, hs.map group⟩
    simpa [List.map_map, label, Function.comp_def] using hp.map group
  have ok := search_complete (fun i j => decide (G.Adj i j)) (fun i j => decide (R.Adj i j))
    (List.finRange t) (by simp) label (by
      intro i j hij
      apply decide_eq_false
      exact (e.toHom.map_rel' (of_decide_eq_true hij)).2) (List.finRange n) [] _ (by simp) en
  exact Bool.noConfusion (ok.symm.trans check)

lemma forces_copy {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (good : Erdos1182.IsTriangleGood G)
    (C : SimpleGraph (Fin (2 * n - 1))) (ht : C.CliqueFree 3) : G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ B : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ B ∨ G ⊑ Bᶜ}
  change sInf S = 2 * n - 1 at good
  have ne : S.Nonempty := by
    by_contra hs
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at good
    omega
  have hit := Nat.sInf_mem ne
  rw [good] at hit
  exact (hit C).resolve_left (by
    simpa only [← completeGraph_eq_top, ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)

lemma blocks_upper {n q : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (size : G.edgeSet.ncard = q + 1) (C : SimpleGraph (Fin (2 * n - 1))) (tr : C.CliqueFree 3)
    (no : ¬ G ⊑ Cᶜ) : Erdos1182.F n ≤ q := by
  unfold Erdos1182.F
  apply csSup_le'
  rintro z ⟨_, hz⟩
  by_contra! hlt
  exact no (forces_copy hn G (hz G gc (by omega)) C tr)

lemma triangle_free_comap {h t : ℕ} (R : SimpleGraph (Fin t)) (group : Fin h → Fin t)
    (tr : ∀ i j k, R.Adj i j → R.Adj i k → ¬ R.Adj j k) : (R.comap group).CliqueFree 3 := by
  intro S hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact tr (group a) (group b) (group c) hab hac hbc

lemma radius {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (ball : ∀ w, v = w ∨ G.Adj v w ∨ ∃ k, G.Adj v k ∧ G.Adj k w) : G.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨v, ?_⟩
  intro w
  rcases ball w with h | a | ⟨k, b, c⟩
  · subst w; exact Reachable.refl _
  · exact a.reachable
  · exact b.reachable.trans c.reachable

lemma edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper3 : Erdos1182.F 3 ≤ 2 := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j => i ≠ j ∧ (38 : ℕ).testBit ((min i j).val * 3 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper4 : Erdos1182.F 4 ≤ 5 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j => i ≠ j ∧ (2254 : ℕ).testBit ((min i j).val * 4 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 7 → Fin 5 := ![0, 1, 2, 3, 3, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper5 : Erdos1182.F 5 ≤ 7 := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (533150 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 9 → Fin 5 := ![0, 1, 1, 2, 2, 3, 3, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper6 : Erdos1182.F 6 ≤ 8 := by
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun i j => i ≠ j ∧ (545360154 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (649195563651347488628968623064480 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 11 → Fin 11 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper7 : Erdos1182.F 7 ≤ 11 := by
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun i j => i ≠ j ∧ (235277854 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45674713929892103111903021731849029443312095648 : ℕ).testBit ((min i j).val * 13 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  apply blocks_upper (by decide) G (radius G 3 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper8 : Erdos1182.F 8 ≤ 11 := by
  let G : SimpleGraph (Fin 8) :=
    { Adj := fun i j => i ≠ j ∧ (36099853235266634 : ℕ).testBit ((min i j).val * 8 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 15 → Fin 5 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper9 : Erdos1182.F 9 ≤ 16 := by
  let G : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2363493607849974646870 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 17 → Fin 5 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper10 : Erdos1182.F 10 ≤ 18 := by
  let G : SimpleGraph (Fin 10) :=
    { Adj := fun i j => i ≠ j ∧ (619272841609893681163702414 : ℕ).testBit ((min i j).val * 10 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 19 → Fin 5 := ![0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper11 : Erdos1182.F 11 ≤ 23 := by
  let G : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i ≠ j ∧ (649354097366536385312813346898726 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 21 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma upper12 : Erdos1182.F 12 ≤ 23 := by
  let G : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ (2722923671064814990385729468407340106006 : ℕ).testBit ((min i j).val * 12 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (532626 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 23 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

lemma cover {n q : ℕ} [NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (place : ℕ → Fin n → Fin n)
    (rows : List (ℕ × List (Sym2 (Fin n))))
    (maps : rows.all (fun r => decide (Function.Injective (place r.1) ∧ ∀ i j : Fin n, i ≠ j → ¬ T.Adj (place r.1 i) (place r.1 j) → s(i, j) ∈ r.2)) = true)
    (sets : (((⊤ : SimpleGraph (Fin n)).edgeFinset.powersetCard q).filter
      (fun S => !(rows.any (fun r => r.2.all (fun e => decide (e ∉ S)))))) = ∅)
    (hq : q ≤ n.choose 2) (G : SimpleGraph (Fin n)) (small : G.edgeSet.ncard ≤ q) : G ⊑ T := by
  classical
  have ecount : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  obtain ⟨W, hGW, hWT, hw⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono (show G ≤ ⊤ from le_top))
    (ecount ▸ small) (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; exact hq)
  have yes : rows.any (fun r => r.2.all (fun e => decide (e ∉ W))) = true := by
    by_contra! no
    have mem : W ∈ (((⊤ : SimpleGraph (Fin n)).edgeFinset.powersetCard q).filter
        (fun S => !(rows.any (fun r => r.2.all (fun e => decide (e ∉ S)))))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hWT, hw⟩, by simpa using no⟩
    rw [sets] at mem
    simp at mem
  obtain ⟨r, hr, hdis⟩ := List.any_eq_true.mp yes
  have ok := of_decide_eq_true (List.all_eq_true.mp maps r hr)
  refine ⟨⟨⟨place r.1, ?_⟩, ok.1⟩⟩
  intro i j h
  by_contra hh
  exact (of_decide_eq_true (List.all_eq_true.mp hdis _ (ok.2 i j h.ne hh))) (hGW (SimpleGraph.mem_edgeFinset.mpr h))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma placed4 (G : SimpleGraph (Fin 4)) (h : G.edgeSet.ncard ≤ 5) :
    ∃ e : Fin 4 ↪ Fin 4, ∀ i j, G.Adj i j → (2048 : ℕ).testBit ((min (e i) (e j)).val * 4 + (max (e i) (e j)).val) = false := by
  let R : SimpleGraph (Fin 4) :=
    { Adj := fun i j => i ≠ j ∧ (2048 : ℕ).testBit ((min i j).val * 4 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let place (code : ℕ) (i : Fin 4) := Fin.ofNat 4 ((code >>> (4 * i.val)) % 16)
  let rows : List (ℕ × List (Sym2 (Fin 4))) := [(12816, [s(2, 3)]),
    (12576, [s(1, 3)]), (4896, [s(1, 2)]), (12546, [s(0, 3)]),
    (4866, [s(0, 2)]), (4146, [s(0, 1)])]
  obtain ⟨f⟩ := cover Rᶜ place rows (by decide +kernel) (by decide +kernel) (by decide) G h
  refine ⟨f.toEmbedding, fun i j hij => ?_⟩
  have hno := (f.toHom.map_rel' hij).2
  exact Bool.eq_false_iff.mpr (fun he => hno ⟨f.injective.ne hij.ne, he⟩)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma placed5 (G : SimpleGraph (Fin 5)) (h : G.edgeSet.ncard ≤ 7) :
    ∃ e : Fin 5 ↪ Fin 5, ∀ i j, G.Adj i j → (540672 : ℕ).testBit ((min (e i) (e j)).val * 5 + (max (e i) (e j)).val) = false := by
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i ≠ j ∧ (540672 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let place (code : ℕ) (i : Fin 5) := Fin.ofNat 5 ((code >>> (4 * i.val)) % 16)
  let rows : List (ℕ × List (Sym2 (Fin 5))) := [(274960, [s(2, 4), s(3, 4)]),
    (82720, [s(1, 3), s(2, 3)]), (201280, [s(1, 2), s(1, 4)]), (205060, [s(0, 3), s(0, 4)]),
    (66340, [s(0, 1), s(0, 2)]), (213520, [s(2, 3), s(3, 4)]), (205840, [s(2, 3), s(2, 4)]),
    (213280, [s(1, 3), s(3, 4)]), (266290, [s(0, 4), s(1, 4)]), (66610, [s(0, 2), s(1, 2)]),
    (66370, [s(0, 1), s(1, 2)]), (81970, [s(0, 3), s(1, 3)]), (200770, [s(0, 1), s(1, 4)]),
    (213250, [s(0, 3), s(3, 4)]), (267010, [s(0, 4), s(2, 4)]), (82690, [s(0, 3), s(2, 3)]),
    (267040, [s(1, 4), s(2, 4)]), (274690, [s(0, 4), s(3, 4)]), (201760, [s(1, 2), s(2, 4)]),
    (201730, [s(0, 2), s(2, 4)]), (78850, [s(0, 2), s(2, 3)]), (77890, [s(0, 1), s(1, 3)]),
    (274720, [s(1, 4), s(3, 4)]), (78880, [s(1, 2), s(2, 3)]), (205120, [s(1, 3), s(1, 4)]),
    (78400, [s(1, 2), s(1, 3)]), (201220, [s(0, 2), s(0, 4)]), (78340, [s(0, 2), s(0, 3)]),
    (200740, [s(0, 1), s(0, 4)]), (77860, [s(0, 1), s(0, 3)])]
  obtain ⟨f⟩ := cover Rᶜ place rows (by decide +kernel) (by decide +kernel) (by decide) G h
  refine ⟨f.toEmbedding, fun i j hij => ?_⟩
  have hno := (f.toHom.map_rel' hij).2
  exact Bool.eq_false_iff.mpr (fun he => hno ⟨f.injective.ne hij.ne, he⟩)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
lemma placed6 (G : SimpleGraph (Fin 6)) (h : G.edgeSet.ncard ≤ 8) :
    ∃ e : Fin 6 ↪ Fin 6, ∀ i j, G.Adj i j → (541065248 : ℕ).testBit ((min (e i) (e j)).val * 6 + (max (e i) (e j)).val) = false := by
  let R : SimpleGraph (Fin 6) :=
    { Adj := fun i j => i ≠ j ∧ (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = true
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let place (code : ℕ) (i : Fin 6) := Fin.ofNat 6 ((code >>> (4 * i.val)) % 16)
  let rows : List (ℕ × List (Sym2 (Fin 6))) := [(5517840, [s(0, 5), s(3, 4), s(4, 5)]),
    (4346640, [s(0, 3), s(2, 5), s(3, 5)]), (2438160, [s(0, 4), s(2, 3), s(2, 4)]),
    (3282240, [s(0, 2), s(1, 2), s(1, 5)]), (2437440, [s(0, 4), s(1, 3), s(1, 4)]),
    (2364240, [s(0, 1), s(1, 4), s(2, 4)]), (2179920, [s(0, 1), s(1, 3), s(2, 3)]),
    (4400400, [s(0, 2), s(2, 5), s(4, 5)]), (5456385, [s(1, 5), s(3, 4), s(3, 5)]),
    (5379120, [s(0, 5), s(1, 2), s(2, 5)]), (5386500, [s(0, 3), s(0, 5), s(1, 5)]),
    (2118420, [s(0, 2), s(0, 3), s(3, 4)]), (2295105, [s(1, 2), s(1, 4), s(2, 3)]),
    (336180, [s(0, 1), s(0, 4), s(4, 5)]), (5374740, [s(0, 2), s(0, 5), s(3, 5)]),
    (2110785, [s(1, 2), s(1, 3), s(2, 4)]), (5448705, [s(1, 5), s(2, 4), s(2, 5)]),
    (4534785, [s(1, 4), s(3, 5), s(4, 5)]), (3167265, [s(2, 3), s(2, 5), s(3, 4)]),
    (2175060, [s(0, 1), s(0, 3), s(1, 2)]), (5255745, [s(1, 3), s(1, 5), s(4, 5)]),
    (2425140, [s(0, 1), s(0, 4), s(3, 4)]), (340500, [s(0, 3), s(0, 4), s(4, 5)]),
    (341025, [s(2, 3), s(2, 4), s(4, 5)]), (206100, [s(0, 2), s(0, 4), s(2, 5)]),
    (3297540, [s(0, 3), s(0, 5), s(1, 3)]), (4338000, [s(0, 1), s(1, 5), s(3, 5)]),
    (2425665, [s(1, 2), s(1, 4), s(3, 4)]), (2180400, [s(0, 2), s(1, 3), s(2, 3)]),
    (3489825, [s(2, 4), s(3, 4), s(3, 5)]), (5448000, [s(0, 5), s(1, 4), s(1, 5)]),
    (2109780, [s(0, 1), s(0, 3), s(1, 4)]), (3294465, [s(1, 2), s(2, 3), s(3, 5)]),
    (2163540, [s(0, 1), s(0, 2), s(1, 3)]), (2364720, [s(0, 2), s(1, 4), s(2, 4)]),
    (4346625, [s(1, 3), s(2, 5), s(3, 5)]), (3297600, [s(0, 3), s(1, 3), s(1, 5)]),
    (2437380, [s(0, 3), s(0, 4), s(1, 4)]), (2311440, [s(0, 2), s(2, 3), s(3, 4)]),
    (5447940, [s(0, 4), s(0, 5), s(1, 5)]), (3428865, [s(1, 3), s(3, 4), s(4, 5)]),
    (5387280, [s(0, 5), s(2, 3), s(2, 5)]), (5378880, [s(0, 5), s(1, 2), s(1, 5)])]
  obtain ⟨f⟩ := cover Rᶜ place rows (by decide +kernel) (by decide +kernel) (by decide) G h
  refine ⟨f.toEmbedding, fun i j hij => ?_⟩
  have hno := (f.toHom.map_rel' hij).2
  exact Bool.eq_false_iff.mpr (fun he => hno ⟨f.injective.ne hij.ne, he⟩)

lemma saturation_witness {A : Type*} [DecidableEq A] {P : SimpleGraph A}
    (hm : Maximal (fun D : SimpleGraph A => D.CliqueFree 3) P)
    {i j : A} (ne : i ≠ j) (no : ¬ P.Adj i j) : ∃ z, P.Adj i z ∧ P.Adj j z := by
  obtain ⟨s, hx, hy, ci, cj⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) hm ne no
  have hcard := ci.card_eq
  rw [Finset.card_insert_of_notMem hx] at hcard
  have one : s.card = 1 := by omega
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp one
  have iz : i ≠ z := by simpa using hx
  have jz : j ≠ z := by simpa using hy
  exact ⟨z, ci.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) iz,
    cj.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) jz⟩

lemma saturated_parent {k : ℕ} {V : Type*} (G : SimpleGraph V) (H : SimpleGraph (Fin (k + 1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (k + 1)) => D.CliqueFree 3) H)
    (avoid : ¬ G ⊑ Hᶜ) :
    ∃ (P : SimpleGraph (Fin k)) (S : Finset (Fin k)),
      Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) P ∧
      (¬ G ⊑ Pᶜ) ∧ (∀ j, j ∉ S → ∃ i ∈ S, P.Adj i j) ∧
      (∀ i, i ∈ S ↔ H.Adj 0 i.succ) ∧
      (∀ i j, H.Adj i.succ j.succ ↔ P.Adj i j ∧ ¬ (i ∈ S ∧ j ∈ S)) := by
  classical
  let B := H.comap Fin.succ
  let f : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have sub : B ↪g H := SimpleGraph.Embedding.comap f H
  have ht : B.CliqueFree 3 := hm.1.comap ⟨sub.toCopy⟩
  let fam : Set (SimpleGraph (Fin k)) := {D | D.CliqueFree 3}
  obtain ⟨P, hBP, hmP⟩ := fam.toFinite.exists_le_maximal (show B ∈ fam from ht)
  let S := Finset.univ.filter (fun i : Fin k => H.Adj 0 i.succ)
  have mem (i : Fin k) : i ∈ S ↔ H.Adj 0 i.succ := by simp [S]
  refine ⟨P, S, hmP, fun e => avoid ((e.mono_right (compl_le_compl hBP)).trans
    ⟨(SimpleGraph.Embedding.complEquiv sub).toCopy⟩), ?_, mem, ?_⟩
  · intro j notin
    have hne : (0 : Fin (k + 1)) ≠ j.succ := Fin.ne_of_lt (Fin.succ_pos _)
    obtain ⟨z, zero, jz⟩ := saturation_witness hm hne (fun hj => notin ((mem j).mpr hj))
    refine Fin.cases ?_ (fun i z0 ji => ?_) z zero jz
    · exact fun h => (h.ne rfl).elim
    · exact ⟨i, (mem i).mpr z0, hBP (show B.Adj i j from ji.symm)⟩
  · intro i j
    constructor
    · intro e
      exact ⟨hBP (show B.Adj i j from e), fun ⟨hi, hj⟩ =>
        (H.isIndepSet_neighborSet_of_triangleFree hm.1 0
          ((mem i).mp hi) ((mem j).mp hj) e.ne) e⟩
    · rintro ⟨e, ns⟩
      by_contra no
      obtain ⟨z, iz, jz⟩ := saturation_witness hm (fun h => e.ne (Fin.succ_injective _ h)) no
      refine Fin.cases ?_ (fun l il jl => ?_) z iz jz
      · exact fun h h' => ns ⟨(mem i).mpr h.symm, (mem j).mpr h'.symm⟩
      · exact P.isIndepSet_neighborSet_of_triangleFree hmP.1 l
          (hBP (show B.Adj l i from il.symm)) (hBP (show B.Adj l j from jl.symm)) e.ne e

lemma mask_of_set {k : ℕ} (U : Finset (Fin k)) :
    ∃ w < 2 ^ k, ∀ x : Fin k, w.testBit x.val = true ↔ x ∈ U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, Nat.two_pow_pos _, by simp⟩
  | @insert a U fresh ih =>
    obtain ⟨w, _, ew⟩ := ih
    refine ⟨(w ||| 2 ^ a.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos _), fun x => ?_⟩
    simp only [Nat.testBit_mod_two_pow, decide_eq_true x.isLt, Bool.true_and,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert,
      ew x, Fin.ext_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

lemma covers {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) (cert :
    let edge := fun (p i j : ℕ) => i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true
    ∃ A : ℕ → List ℕ, 0 ∈ A 0 ∧ A N = [] ∧ ∀ k < N, ∀ p ∈ A k, ∀ s : Fin (2 ^ k),
      let S := fun i : ℕ => s.val.testBit i = true
      let E := fun i j : Fin (k + 1) =>
        if i.val = 0 then j.val ≠ 0 ∧ S (j.val - 1) else if j.val = 0 then S (i.val - 1)
        else edge p (i.val - 1) (j.val - 1) ∧ ¬ (S (i.val - 1) ∧ S (j.val - 1))
      (∃ v : Fin k, ¬ S v.val ∧ ∀ u : Fin k, S u.val → ¬ edge p u.val v.val) ∨
      (∃ x y, x ≠ y ∧ ¬ E x y ∧ ∀ z, ¬ (E x z ∧ E y z)) ∨
      (∃ f : Fin n ↪ Fin (k + 1), ∀ x y, G.Adj x y → ¬ E (f x) (f y)) ∨
      ∃ b ∈ A (k + 1), ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, E x y ↔ edge b (f x).val (f y).val
    ) : ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → G ⊑ Hᶜ := by
  classical
  let edge (p i j : ℕ) := i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true
  obtain ⟨A, init, finalRow, steps⟩ := cert
  have classify (k : ℕ) (bound : k ≤ N) (H : SimpleGraph (Fin k))
      (hm : Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) H) (avoid : ¬ G ⊑ Hᶜ) :
      ∃ b ∈ A k, ∃ e : Fin k ≃ Fin k, ∀ x y, H.Adj x y ↔ edge b (e x).val (e y).val := by
    induction k with
    | zero => exact ⟨0, init, Equiv.refl _, fun x => Fin.elim0 x⟩
    | succ k ih =>
      obtain ⟨P, S, hP, noP, dom, mem, old⟩ := saturated_parent G H hm avoid
      obtain ⟨p, hp, e, code⟩ := ih (Nat.le_of_succ_le bound) P hP noP
      obtain ⟨w, hw, enc⟩ := mask_of_set (S.map e.toEmbedding)
      have mask (i : Fin k) : w.testBit (e i).val = true ↔ i ∈ S :=
        (enc (e i)).trans (Finset.mem_map' ..)
      let R (i j : Fin (k + 1)) :=
        if i.val = 0 then j.val ≠ 0 ∧ w.testBit (j.val - 1) = true else
          if j.val = 0 then w.testBit (i.val - 1) = true else
          edge p (i.val - 1) (j.val - 1) ∧ ¬ (w.testBit (i.val - 1) = true ∧ w.testBit (j.val - 1) = true)
      let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
      have f0 : f 0 = 0 := (finSuccEquiv k).injective (by simp [f])
      have fs (i : Fin k) : f i.succ = (e i).succ :=
        (finSuccEquiv k).injective (by simp [f])
      have lift (x y : Fin (k + 1)) : H.Adj x y ↔ R (f x) (f y) := by
        revert y
        refine Fin.cases ?_ (fun i => ?_) x
        · intro y
          refine Fin.cases ?_ (fun j => ?_) y
          · simp [f0, R]
          · simpa [f0, fs, R, mask] using (mem j).symm
        · intro y
          refine Fin.cases ?_ (fun j => ?_) y
          · rw [H.adj_comm]
            simpa [f0, fs, R, mask] using (mem i).symm
          · simpa only [fs, R, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
              mask, ← code] using old i j
      have back (x y : Fin (k + 1)) : H.Adj (f.symm x) (f.symm y) ↔ R x y := by
        simpa using lift (f.symm x) (f.symm y)
      rcases steps k bound p hp ⟨w, hw⟩ with ⟨v, none, unhit⟩ | ⟨x, y, ne, miss, empty⟩ | ⟨g, hit⟩ | ⟨b, hb, g, hg⟩
      · have nv : e.symm v ∉ S := fun hv => none (by simpa using (mask _).mpr hv)
        obtain ⟨i, hi, iv⟩ := dom (e.symm v) nv
        exact (unhit (e i) ((mask i).mpr hi) (by simpa using (code _ _).mp iv)).elim
      · change ∀ z, ¬ (R x z ∧ R y z) at empty
        obtain ⟨z, xz, yz⟩ := saturation_witness hm (f.symm.injective.ne ne)
          (fun a => miss ((back x y).mp a))
        exact (empty (f z) ⟨by simpa using (lift _ z).mp xz, by simpa using (lift _ z).mp yz⟩).elim
      · let h := g.trans f.symm.toEmbedding
        let hom : G →g Hᶜ :=
          { toFun := h
            map_rel' := fun {i j} a => ⟨h.injective.ne a.ne,
              fun adj => hit i j a ((back (g i) (g j)).mp adj)⟩ }
        exact (avoid ⟨hom.toCopy h.injective⟩).elim
      · exact ⟨b, hb, f.trans g, fun x y => (lift x y).trans (hg (f x) (f y))⟩
  intro H ht
  let fam : Set (SimpleGraph (Fin N)) := {D | D.CliqueFree 3}
  obtain ⟨P, leP, hm⟩ := fam.toFinite.exists_le_maximal (show H ∈ fam from ht)
  by_contra miss
  obtain ⟨_, hb, _⟩ := classify N le_rfl P hm (fun h => miss (h.mono_right (compl_le_compl leP)))
  simp [finalRow] at hb

lemma template (n N q : ℕ) (A : ℕ → List ℕ) (init : 0 ∈ A 0) (finalRow : A N = [])
    (tests :
    ∀ k < N, ∀ p ∈ A k, ∃ select : ℕ → ℕ, ∀ s : Fin (2 ^ k),
      let edge (b i j : ℕ) := i ≠ j ∧ b.testBit (max i j * (max i j - 1) / 2 + min i j) = true
      let S (i : ℕ) := s.val.testBit i = true
      let E (i j : Fin (k + 1)) :=
        if i.val = 0 then j.val ≠ 0 ∧ S (j.val - 1) else if j.val = 0 then S (i.val - 1)
        else edge p (i.val - 1) (j.val - 1) ∧ ¬ (S (i.val - 1) ∧ S (j.val - 1))
      let u := select s.val
      let d := u / 4
      let v (w i : ℕ) : Fin (k + 1) := ⟨((w >>> (4 * i)) % 16) % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      (match u % 4 with
      | 0 => if d < k then decide (¬ S d ∧ ∀ x : Fin k, S x.val → ¬ edge p x.val d) else false
      | 1 => let a := v d 0; let b := v d 1
             decide (a ≠ b ∧ ¬ E a b ∧ ∀ z, ¬ (E a z ∧ E b z))
      | 2 => let f (i : Fin n) := v d i.val
             decide ((∀ i j, f i = f j → i = j) ∧
               ∀ i j : Fin n, i ≠ j → q.testBit (min i.val j.val * n + max i.val j.val) = false → ¬ E (f i) (f j))
      | _ => let f (i : Fin (k + 1)) := v (d / 16) i.val; let b := (A (k + 1)).getD (d % 16) 0
             decide (b ∈ A (k + 1) ∧ (∀ x y, f x = f y → x = y) ∧ ∀ x y, E x y ↔ edge b (f x).val (f y).val)) = true
    ) (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3) :
    ∃ f : Fin n ↪ Fin N, ∀ i j, i ≠ j → q.testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (f i) (f j) := by
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => i ≠ j ∧ q.testBit (min i.val j.val * n + max i.val j.val) = false
      symm := ⟨fun {i j} g => ⟨Ne.symm g.1, by rw [min_comm, max_comm]; exact g.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have found := covers G N (by
    refine ⟨A, init, finalRow, ?_⟩
    intro k hk p hp s
    obtain ⟨select, valid⟩ := tests k hk p hp
    have proof := valid s
    dsimp only at proof
    generalize val : select s.val = u at proof
    split at proof
    · split at proof
      · rename_i lo
        exact Or.inl ⟨⟨u / 4, lo⟩, of_decide_eq_true proof⟩
      · contradiction
    · exact Or.inr (Or.inl ⟨_, _, of_decide_eq_true proof⟩)
    · obtain ⟨inj, hom⟩ := of_decide_eq_true proof
      exact Or.inr (Or.inr (Or.inl ⟨⟨_, inj⟩, fun i j h => hom i j h.1 h.2⟩))
    · obtain ⟨hb, inj, r⟩ := of_decide_eq_true proof
      exact Or.inr (Or.inr (Or.inr ⟨_, hb, Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),
        fun x y => r x y⟩))) C ht
  obtain ⟨f⟩ := found
  refine ⟨f.toEmbedding, fun i j hij keep => ?_⟩
  have adj : G.Adj i j := ⟨hij, by simpa using keep⟩
  exact (f.toHom.map_rel adj).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma template4 (C : SimpleGraph (Fin 7)) (ht : C.CliqueFree 3) :
    ∃ f : Fin 4 ↪ Fin 7, ∀ i j, i ≠ j → (2048 : ℕ).testBit ((min i j).val * 4 + (max i j).val) = false → ¬ C.Adj (f i) (f j) := by
  let A := fun k => ([[0], [0], [1], [6], [51, 56], [787, 504], [15243], []] : List (List ℕ)).getD k []
  apply template 4 7 2048 A (by decide) (by decide) ?_ C ht
  intro k hk
  interval_cases k
  · intro p hp
    change p ∈ [0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun _ => 3, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 1027] : List ℕ).getD ((0x2 >>> (1 * s)) % 2) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [1] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 18435, 33795, 16515] : List ℕ).getD ((0xe4 >>> (2 * s)) % 4) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [6] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 4, 820227, 820231, 133, 540871] : List ℕ).getD ((0xb23408 >>> (3 * s)) % 8) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [51, 56] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun s => ([0, 12, 8, 17597443, 4, 17351683, 9487367, 261, 17320967, 9456643, 201, 8719363, 68742] : List ℕ).getD ((0xc7aba98076543210 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 17318087, 51266, 133, 197, 68742] : List ℕ).getD ((0xf6ed6c608408 >>> (3 * s)) % 8) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [787, 504] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun s => ([0, 12, 8, 16, 4, 86082, 261, 85122, 201, 34114, 325, 67778, 50434, 269, 68742] : List ℕ).getD ((0xe68a86d06d848cb0a689827065143210 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 353141763, 16, 16586, 32966, 68742, 49286, 67782, 66762, 337, 12, 85126, 84166, 83146, 51266, 133, 197] : List ℕ).getD ((0x3c632946305bdc8698ac5a928398a41802010020 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [15243] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 16, 8, 33038, 4, 49418, 12, 66762, 65738, 50442, 34062, 103490, 325, 20, 82310, 100678, 101702, 85126, 102726, 86150, 86214, 389, 98630, 84358, 85382, 101510, 86406, 102534, 102598, 68738, 201, 86218, 265, 85258, 84238, 68742] : List ℕ).getD ((0x8cc7a27a180881f7857837403157166d66966566165d604054c50e4ce48e44e40e3ce34030b2842422041c61440c2040 >>> (6 * s)) % 64) 0, ?_⟩
    decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma template5 (C : SimpleGraph (Fin 9)) (ht : C.CliqueFree 3) :
    ∃ f : Fin 5 ↪ Fin 9, ∀ i j, i ≠ j → (540672 : ℕ).testBit ((min i j).val * 5 + (max i j).val) = false → ¬ C.Adj (f i) (f j) := by
  let A := fun k => ([[0], [0], [1], [6], [51, 56], [787, 504, 960], [15169, 15243, 16320], [946323, 507840], [60117131, 63928395], []] : List (List ℕ)).getD k []
  apply template 5 9 540672 A (by decide) (by decide) ?_ C ht
  intro k hk
  interval_cases k
  · intro p hp
    change p ∈ [0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun _ => 3, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 1027] : List ℕ).getD ((0x2 >>> (1 * s)) % 2) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [1] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 18435, 33795, 16515] : List ℕ).getD ((0xe4 >>> (2 * s)) % 4) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [6] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 4, 820227, 820231, 133, 540871] : List ℕ).getD ((0xb23408 >>> (3 * s)) % 8) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [51, 56] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun s => ([0, 12, 8, 17597443, 4, 17351683, 9487367, 261, 17320967, 9456643, 201, 8719363, 13123851] : List ℕ).getD ((0xc7aba98076543210 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 17318087, 17597451, 133, 197, 13123851] : List ℕ).getD ((0xf6ed6c608408 >>> (3 * s)) % 8) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [787, 504, 960] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨fun s => ([0, 12, 8, 16, 4, 68488323, 261, 88133763, 201, 223363203, 325, 340529283, 348455043, 269, 1379462] : List ℕ).getD ((0xe68a86d06d848cb0a689827065143210 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 353141767, 16, 353141763, 353126403, 272681283, 352634883, 273418563, 273449283, 337, 12, 290227203, 290211843, 83937603, 289720323, 84674883, 84705603, 353141771, 133, 197, 1379462] : List ℕ).getD ((0xb5295ad2935ca307b9ac5a928398a41802010020 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 348668171, 1099842, 133, 197, 261, 1379462] : List ℕ).getD ((0x96677668866776654010201030102010 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [15169, 15243, 16320] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨fun s => ([0, 8, 12, 2442396867, 4455678147, 329, 4, 20, 1641538, 197, 261, 389, 1379458, 16, 201, 265, 591042, 1379462] : List ℕ).getD ((0x8a5c94b92a525c94b9302adc0739e07bdc0735805a4a64a926525464a0e629060084201084008420 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 16, 8, 6795592707, 4, 6795346947, 12, 6787481667, 6787482627, 6795345987, 6795591747, 3381986311, 325, 20, 4455681027, 2442398787, 4454697987, 2441169987, 6451942467, 1624390, 4435037187, 2417577027, 6459806787, 1640774, 6460052547, 1641798, 389, 2442415107, 4455664707, 2441432067, 4454435907, 412144707, 1362310, 2421771267, 4430842947, 420009027, 1378694, 420254787, 1379718, 6791122951, 4522772547, 201, 4521543747, 1152202, 265, 4497950787, 890122, 627982, 1379462] : List ℕ).getD ((0xc0ca6fa6eb2db2ba6aa689c031a9a59238a181f79d71b04068c6585d65544d24503ce34030b2842422041c61440c2040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 6791119111, 20, 327882, 590022, 1379462, 852102, 1378502, 51462, 1097862, 1362182, 67782, 68742, 1377482, 405, 16, 1641606, 1640646, 1624326, 1639626, 1099842, 133, 197, 261] : List ℕ).getD ((0x46319ce31ad6319ce3178da8f9baac9ae8999cd28c14f439ac42d4941cc520020100201802010020 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [946323, 507840] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun s => ([0, 12, 8, 20, 4, 1658946, 261, 16, 201, 325, 907394, 640386, 389, 24, 71208635395, 70956977155, 393, 453, 38996380675, 38744722435, 457, 610498, 869634, 269, 333, 1379462] : List ℕ).getD ((0xc990c41ae035d17427004991841ae035d0445aa06191141a8032511426604991141a403450418c608990c41a003250c425e04990c419c0331046b5a06190b409403242140820498e7408e03142418820 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 127054676999, 20, 327882, 590022, 1379462, 852102, 1378502, 51462, 1097862, 1362182, 67782, 68742, 1377482, 405, 16, 1641606, 1640646, 1624326, 1639626, 24, 469, 1903750, 1902790, 1886470, 1901770, 1099842, 133, 197, 261] : List ℕ).getD ((0x21e79f7de7a081e79f7de79d45650f4ce54c4cb5094c719245028f20e34c20b28920718561c68f64e6cc64b68964719261028f20e34c20b28920719745650f4ce54c4cb5094c719245028f20e34c20b2892071851000400800400c0040080040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [60117131, 63928395] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun s => ([0, 16, 8, 20, 4, 12, 325, 1692738, 24, 201, 389, 923778, 1972290, 28, 644290, 2217026, 2165890, 461, 918978, 1937734, 453, 1448002, 265, 401, 1641602, 2199682, 393, 517, 269, 337, 521, 1378498, 1921218, 333, 1658114, 1411330, 1187018, 1379462] : List ℕ).getD ((0x94624a2465a158625d2468401a126125d59d5a12612575c028625724659758625d24674019d25d25d59d5a426326260050624a24672170625d2468401a124425d7047212442607c028625b24671e70620824620019d2440c30c47072040c30c06c624a24659a58624a24668018a24a25459158a24a34d34028625724258258625924260019704124204259504134204050624a2464d244524524540018a24424f38418524434534028624c2422c22852052422001870440c20441850440c2040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 20, 8, 606478, 4, 868618, 12, 348362, 1130698, 347402, 68938, 16, 1377482, 1376458, 331082, 85258, 1131722, 86218, 869642, 607502, 2218050, 389, 24, 1704390, 662918, 925062, 1886598, 1187206, 1902982, 1904006, 1641606, 1449350, 1919366, 1920390, 1657990, 1921414, 1659014, 1659078, 453, 1966470, 661958, 924102, 1624518, 1186246, 1640902, 1641926, 1903750, 1448390, 1657286, 1658310, 1920134, 1659334, 1921158, 1921222, 28, 121350, 2214278, 2215302, 1936518, 2216326, 1937542, 1937606, 2217350, 1938566, 1938630, 1938694, 517, 2212230, 645638, 907782, 1624582, 1169926, 1640966, 1641990, 2165894, 1432070, 1657350, 1658374, 2182278, 1659398, 2183302, 2183366, 137670, 1968518, 1969542, 2198662, 1970566, 2199686, 2199750, 1971590, 2200710, 2200774, 2200838, 138630, 1706438, 1707462, 2215046, 1708486, 2216070, 2216134, 1709510, 2217094, 2217158, 2217222, 1379458, 201, 1659082, 265, 1658122, 329, 1641802, 1657102, 1379462] : List ℕ).getD ((0xe0574efd3b3591d7ab48fd3bb68ddbab48ad3b3588d7ab485d20f4002a99add69773dd657735dcb7725d5d771ddc5770ddc176fddbd740804c552d2494ae52454add2b54acd23d4ac52af4ab52ab4aa52a748b002b0a8c3a10e7c39d0e6c3990e5c3950e4c3910e3c38d0e2c3890c08084552b748de0b744de0377eddf373cddeb778dddb774ddcb770ddb002a99aa7689d9a7649d8a7609d7a75c9d6a7589d5a7549d4a7509c0804c55297485d197445d097405cf973c5ce97385cd97345cc97305cb002a50984240888420187841c08684182c50412084040e182840608080 >>> (7 * s)) % 128) 0, ?_⟩
      decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma template6 (C : SimpleGraph (Fin 11)) (ht : C.CliqueFree 3) :
    ∃ f : Fin 6 ↪ Fin 11, ∀ i j, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (f i) (f j) := by
  let A := fun k => ([[0], [0], [1], [6], [51, 56], [787, 504, 960], [15169, 31744, 15243, 16320], [946323, 514624, 1012737, 1047552, 507840], [57925920, 127797387, 63927297, 60117131, 66059264, 63928395], [4154330304, 8116958209, 4086633664, 16233924755, 8387558400], [2094048417867, 20072748419211, 4277382612043], []] : List (List ℕ)).getD k []
  apply template 6 11 541065248 A (by decide) (by decide) ?_ C ht
  intro k hk
  interval_cases k
  · intro p hp
    change p ∈ [0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun _ => 3, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 1027] : List ℕ).getD ((0x2 >>> (1 * s)) % 2) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [1] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 18435, 33795, 16515] : List ℕ).getD ((0xe4 >>> (2 * s)) % 4) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [6] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    refine ⟨fun s => ([0, 4, 820227, 820231, 133, 540871] : List ℕ).getD ((0xb23408 >>> (3 * s)) % 8) 0, ?_⟩
    decide +kernel
  · intro p hp
    change p ∈ [51, 56] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun s => ([0, 12, 8, 17597443, 4, 17351683, 9487367, 261, 17320967, 9456643, 201, 8719363, 13123851] : List ℕ).getD ((0xc7aba98076543210 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 17318087, 17597451, 133, 197, 13123851] : List ℕ).getD ((0xf6ed6c608408 >>> (3 * s)) % 8) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [787, 504, 960] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨fun s => ([0, 12, 8, 16, 4, 68488323, 261, 88133763, 201, 223363203, 325, 340529283, 348455043, 269, 281559367] : List ℕ).getD ((0xe68a86d06d848cb0a689827065143210 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 353141771, 16, 353141763, 353126403, 272681283, 352634883, 273418563, 273449283, 337, 12, 290227203, 290211843, 83937603, 289720323, 84674883, 84705603, 353141775, 133, 197, 281559367] : List ℕ).getD ((0xb5295ad2935ca307b9ac5a928398a41802010020 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 348668175, 353141767, 133, 197, 261, 281559367] : List ℕ).getD ((0x96677668866776654010201030102010 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [15169, 31744, 15243, 16320] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨fun s => ([0, 8, 12, 2442396867, 4455678147, 329, 4, 20, 5780081671, 197, 261, 389, 6786699271, 16, 201, 265, 6795575435, 26544206] : List ℕ).getD ((0x8a5c94b92a525c94b9302adc0739e07bdc0735805a4a64a926525464a0e629060084201084008420 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 16, 6724010319, 22070282, 133, 197, 261, 325, 26544206] : List ℕ).getD ((0xb77887799778877aa77887799778877650102010301020104010201030102010 >>> (4 * s)) % 16) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 16, 8, 6795592707, 4, 6795346947, 12, 6787481667, 6787482627, 6795345987, 6795591747, 3381986323, 325, 20, 4455681027, 2442398787, 4454697987, 2441169987, 6451942467, 5587353991, 4435037187, 2417577027, 6459806787, 5579489671, 6460052547, 5578752391, 389, 2442415107, 4455664707, 2441432067, 4454435907, 412144707, 3574088071, 2421771267, 4430842947, 420009027, 3566223751, 420254787, 3565486471, 6791122963, 4522772547, 201, 4521543747, 2236354951, 265, 4497950787, 2228490631, 2227261831, 26544206] : List ℕ).getD ((0xc0ca6fa6eb2db2ba6aa689c031a9a59238a181f79d71b04068c6585d65544d24503ce34030b2842422041c61440c2040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 6791119123, 20, 6795592715, 6795577355, 6786695431, 6795085835, 6787186951, 6724010311, 5436918155, 6783289355, 6791119111, 6720078151, 5452646795, 6719586631, 5453384075, 5453414795, 405, 16, 5788959755, 5788944395, 5780062471, 5788452875, 5780553991, 4710744391, 1410386315, 5776656395, 5784486151, 4706812231, 1426114955, 4706320711, 1426852235, 1426882955, 6795592719, 133, 197, 261, 26544206] : List ℕ).getD ((0xa259669a59679e59669a59645238a181f79d71b69961759551349140f38d30b2892071851000400800400c0040080040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [946323, 514624, 1012737, 1047552, 507840] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun s => ([0, 12, 8, 20, 4, 72286569475, 261, 16, 201, 325, 90689552519, 72436957323, 389, 24, 71208635407, 70956977167, 393, 453, 38996380687, 38744722447, 457, 127054659719, 126982897803, 269, 333, 26544206] : List ℕ).getD ((0xc990c41ae035d17427004991841ae035d0445aa06191141a8032511426604991141a403450418c608990c41a003250c425e04990c419c0331046b5a06190b409403242140820498e7408e03142418820 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 121346787719, 126035738755, 389, 401, 127054122115, 329, 333, 24, 469, 16, 20, 197, 133, 265, 26018826, 261, 22071302, 26544206] : List ℕ).getD ((0xac20f7c2139c20f7c2094c20f7c2118c20f7c2143420f7c2139c20f7c2126420f7c1ce8b60d7b5cd6192952929399295292b4814048100180601806031c2110821314211082120020100201802010020 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 8, 12, 16, 93697082763, 125909352843, 393, 4, 24, 8736962, 197, 261, 325, 453, 4804802, 20, 201, 265, 329, 9767942, 26544206] : List ℕ).getD ((0xa2a0a5414b5aa0a5414c62a0a5414b5aa0a5415333600842208c6008424094a00842208c60083dc06a8c752d475a967531476298752d475a967525073148008420108400842018c60084201084008420 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 16, 126983094611, 24, 5573762, 9768002, 610502, 13961282, 872582, 872522, 22612046, 18139202, 1133702, 1133642, 26544206, 1132622, 26545226, 26545286, 22071362, 1379462, 1379402, 26298446, 1378382, 26299466, 26299526, 21039182, 26038346, 26038406, 25776326, 473, 20, 22874190, 30738510, 30739530, 30739590, 30492750, 30493770, 30493830, 30232650, 30232710, 29970630, 22070282, 133, 197, 261, 325] : List ℕ).getD ((0x46db6ebadb6fbedb6ebadb70c2db6ebadb6fbedb6ebadb6c82592b8eaa5c8a89d99975958e59128d03ce88c2ca2481e18144df45e75c35b6996175954544d24503ce34c2ca2481c61400400800400c00400800401000400800400c0040080040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 127054677015, 20, 127054677003, 127054661643, 126790715399, 127054170123, 126790469639, 126790438919, 126706829643, 127042373643, 126782605319, 126782574599, 126718626123, 126781837319, 126719117643, 126719133003, 405, 16, 126048044043, 126048028683, 121757550599, 126047537163, 121757304839, 121757274119, 120667031883, 126035740683, 121749440519, 121749409799, 120678828363, 121748672519, 120679319883, 120679335243, 24, 93835788363, 93835757643, 107597021635, 93835020363, 107596775875, 107596745155, 26298446, 93819291723, 107581047235, 107581016515, 26036306, 107579787715, 25775186, 25513106, 469, 93835789323, 93835773963, 25120786439, 93835282443, 25120540679, 25120509959, 7924140363, 93823485963, 25112676359, 25112645639, 7935936843, 25111908359, 7936428363, 7936443723, 126048043083, 126048012363, 75384766915, 126047275083, 75384521155, 75384490435, 30492750, 126031546443, 75368792515, 75368761795, 30230610, 75367532995, 29969490, 29707410, 127054676043, 127054645323, 72364868035, 127053908043, 72364622275, 72364591555, 30509134, 127038179403, 72348893635, 72348862915, 30246994, 72347634115, 29985874, 29723794, 127054677011, 133, 197, 261, 26544206] : List ℕ).getD ((0xc57efe0c17efe1c37efe0c17efde2976e5bb566c57ad56a53a546815293e74d992e549911e345890e105670603f7cf5e3b74e5c376cd5a1566c98b05eb96ac56a94a84e992a4288d121407cf1d386cd19305cb15284c911203c70d182c509101c3050800080040008006000800400080 >>> (7 * s)) % 128) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [57925920, 127797387, 63927297, 60117131, 66059264, 63928395] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun s => ([0, 4, 8, 20, 16, 22612046, 12, 18434126, 1515545182467, 525, 2292650098947, 13994066, 465, 13731926, 469, 537, 28, 201, 197, 389, 34180102, 24, 265, 261, 325, 29970438, 26264586, 133, 26544206] : List ℕ).getD ((0xe6f7296f77bef7296f78c6f7296f77bef7296f739ef7296f77bef7296f78c6f7296f77bef7296f7a65ed74ded7bdaf8bdaf8c5ed7c5ed7bdaf9108427ded74ded5bdaf8bdaf5c5ed7c5ed518c63108424ca329465364a329465374a329465364a30946509ca32946549ca32318c69ca32210849ca30318c660020780207002068020600205802050020100204802040020380203002028020200201802010020 >>> (5 * s)) % 32) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 16, 8, 24, 4, 12, 265, 201, 2030602159107, 325, 20, 389, 2032874840067, 1160137425031, 453, 28, 12917058, 17094978, 21598402, 2305462227275, 2287275725195, 25776322, 2304455594315, 2288282358155, 457, 517, 1790066151755, 1514181611915, 1789059518795, 1515188244875, 521, 25775122, 5346318, 333, 337, 397, 26544206] : List ℕ).getD ((0x9091ce1c91a11891e21c98402611e11e21a21a11e11cb8c02c91e31c91a11891e21c98402611c41e21841a11c41e07c03891d91c919e1891de1c978024b1d91cb19d18b1dc1cb5402c91d91c919b1891da1c94802591c41d11841901c40c30c06491ce1c91981891d81c960024b1ce1cb19718b1d61cb5402c91ce1c91941891d31c948024e1c41d11841901c43cf3c03891cd1c21821851c51c230024b0411c20421850451c20402c928a1c22821852851c22802480441c20441850440c2040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 8, 12, 16, 2326006350151, 1445824315599, 393, 4, 24, 8736962, 197, 261, 325, 453, 28, 20, 4248842, 4265162, 10309830, 4280522, 10294470, 10278150, 473, 517, 10571974, 10556614, 10540294, 537, 4804802, 201, 265, 329, 9767942, 26544206] : List ℕ).getD ((0x84a74a29d28b2ca74a29d28c30a74a29d28b2ca74a29d2a018d74075d78079e74075d7c07df74075d78079e74074f70034a18a28b28b2ca2ca28c28c30a30a28b28b2ca2ca2972081976c01976801976401974c019760019744019740018f2005ca18a28b28b2ca2ca28c28c30a30a28b28b2ca2ca28d38e18d58018d54018d50018d4c018d48018d44018d40018f38034a18728b2872ca2c728c28730a30728b2872ca2c72892071851000410400820800410400c30c0041040082080041040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 16, 8, 20, 4, 12, 325, 26608670, 24, 201, 389, 656615952395, 10330118, 28, 1692439793675, 14769158, 2032874840075, 461, 571601685515, 1771755078155, 453, 913177641995, 265, 401, 34441234, 5380106, 393, 517, 1433605899275, 269, 337, 521, 29969426, 5362702, 333, 22597642, 2275398211595, 1239573387275, 608103043595, 26544206] : List ℕ).getD ((0x9c624a2465a258625e2468801a226225e59e5a22622575c028625724659758625e24678019e25e25e59e5a62652648c050624a24676274625e2468801a224425e74476224426180028625b24675f74620824620019e2440c30c475c2040c30c06c624a24659a58624a24668018a24a25459158a24a34d34028625724258258625924260019704124204259504134204050624a2464d244524524540018a24424f38418524434534028624c2422c22852052422001870440c20441850440c2040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 16, 2326006350163, 24, 5573762, 9768002, 610502, 13961282, 872582, 872522, 22612046, 18139202, 1133702, 1133642, 26544206, 1132622, 26545226, 26545286, 22071362, 1379462, 1379402, 26298446, 1378382, 26299466, 26299526, 21039182, 26038346, 26038406, 25776326, 473, 20, 22874190, 30738510, 30739530, 30739590, 30492750, 30493770, 30493830, 30232650, 30232710, 29970630, 28, 537, 23136334, 34932814, 34933834, 34933894, 34687054, 34688074, 34688134, 34426954, 34427014, 34164934, 22070282, 133, 197, 261, 325] : List ℕ).getD ((0x479e7aeb9e7bef9e7aeb9e7cf39e7aeb9e7bef9e7aeb9e7882592b8eaa5c8a89d99975958e59128d03ce88c2ca2481e18144df45e75c35b6996175954544d24503ce34c2ca2481c6b71c37bf6d5cbb4cd9c97595bf1c12bd03ceb8c2ca2481e1b544df45e75c35b6996175954544d24503ce34c2ca2481ec82592b8eaa5c8a89d99975958e59128d03ce88c2ca2481e18144df45e75c35b6996175954544d24503ce34c2ca2481c61400400800400c00400800401000400800400c0040080040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 20, 8, 2326077932559, 4, 2326077686799, 12, 1153766605831, 2326069822479, 1153762673671, 1153762182151, 16, 2325881077839, 2325881078799, 1153636844551, 1153636353031, 2326069821519, 1153624556551, 2326077685839, 2326077931599, 1153766605843, 389, 24, 1445824318479, 2326006354951, 1445823089679, 2326006109191, 1152692865031, 2028651446787, 1445799496719, 2325998244871, 1152688932871, 2028647514627, 1152688441351, 2028647023107, 2319438633039, 22613126, 1445359094799, 2325809501191, 1152563103751, 2028521685507, 1152562612231, 2028521193987, 2319627376719, 18435206, 1152550815751, 2028509397507, 2319635241039, 14241926, 2319635486799, 10047686, 453, 1413612063759, 2309900227591, 1413610834959, 2309899981831, 1120480610311, 1948120809987, 1413587241999, 2309892117511, 1120476678151, 1948116877827, 1120476186631, 1948116386307, 2206695741519, 22875270, 1413146840079, 2309703373831, 1120350849031, 1947991048707, 1120350357511, 1947990557187, 2206884485199, 18697350, 1120338561031, 1947978760707, 2206892349519, 14504070, 2206892595279, 10309830, 28, 2307752745991, 640517934159, 2307752500231, 640516459599, 1428571820547, 34461770, 2307744635911, 640488934479, 1428552159747, 34723914, 1428550685187, 34723918, 30772370, 31000654, 2307555892231, 639985617999, 1428174672387, 34986058, 1428173197827, 34986062, 30510230, 31017038, 1428145672707, 34986066, 30249110, 31017042, 29987030, 31018066, 517, 640517950479, 1794504152071, 640516721679, 1794503906311, 347386497031, 401932583427, 640493128719, 1794496041991, 347382564871, 401928651267, 347382073351, 401928159747, 145111439439, 23137414, 640052726799, 1794307298311, 347256735751, 401802822147, 347256244231, 401802330627, 145300183119, 18959494, 347244447751, 401790534147, 145308047439, 14766214, 145308293199, 10571974, 1792356670471, 1413612047439, 1792356424711, 1413610572879, 913175745027, 30283850, 1792348560391, 1413583047759, 913156084227, 30545994, 913154609667, 30545998, 34966674, 35194958, 1792159816711, 1413079731279, 912778596867, 30808138, 912777122307, 30808142, 34704534, 35211342, 912749597187, 30808146, 34443414, 35211346, 34181334, 35212370, 1744038288391, 1445824302159, 1744038042631, 1445822827599, 864857362947, 26090570, 1744030178311, 1445795302479, 864837702147, 26352714, 864836227587, 26352718, 34983058, 35457102, 1743841434631, 1445291985999, 864460214787, 26614858, 864458740227, 26614862, 34720918, 35473486, 864431215107, 26614866, 34459798, 35473490, 34197718, 35474514, 2326006354963, 1446898042959, 201, 1446896568399, 5119370, 265, 1446869043279, 5381514, 5381518, 329, 1446365726799, 5643658, 5643662, 5643666, 26544206] : List ℕ).getD ((0xd015c46bc469c7cfc765c4cec4cdcbcccb5dc4cac4c9c7c8c7c6c4c5c4c3c2001533c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a601003315a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a1600156d898887868584838281807f7e7d7c7b7a797877767574737271706f6e01006d156c6b6a696867666564636261605f5e5d5c5b5a595857565554535251500015334f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534010033153231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a1918171600151413041202110410060f040e020d040c0b0a04090208040706050403020100 >>> (8 * s)) % 256) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [4154330304, 8116958209, 4086633664, 16233924755, 8387558400] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun s => ([0, 4, 8, 12, 41908496532483, 20, 25776326, 25514186, 597, 16, 21598406, 21336266, 601, 38411270, 453, 457, 28, 34719822, 34457682, 605, 32, 5804226, 9982146, 14747714, 18925634, 5542082, 9720002, 517, 24, 30541902, 30279762, 609, 14485570, 18663490, 38900750, 333, 337, 397, 201, 197, 261, 18662410, 133, 18924554, 21564422, 26544206] : List ℕ).getD ((0xb6aaa79eaaa8a2aaa79eaaa38e79a79e69e8a279a79e69e59679a79e69e8a279a79e69e38e79a79e69e8a279a79e69ec3aaaa79eaaa8a2aaa79eaa9b2279a79e69e8a279a79e69e93279a79e69e8a279a79e69e92279a79e69e8a279a771c71c6eaaa79eaaa8a2aaa79eaa8e2279a79e69e8a279a79e69eb3279a79e69e8a279a79e69eb2279a79e69e8a279a74104103aaaa79eaaa8a2aaa79eaaa92279899e69c9a279899e69c93279859e69c5a279859e69c52279899e69c9a2798971c70920e3ce8e38e39249248e38d48e38e39249248e38e39659549659658e38e39249248e38d48c00409000408c004088004038f39b38f39b38f39b38f39431f7df31e7a131d76031a65421f7df21e7a121d7602165547c00407800407400407000406ce3ce6ce3ce6ce3ce6ce3d43134d331249831145731a6542134d32124982114572165544c004048004044004040004038f38d0820820c30c308208230b2890820820c30c30820822071850820820c30c30820821000400800400c0040080040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 8, 12, 16, 38410270, 6184986, 393, 4, 28, 24, 457, 8443142, 8459462, 5853386, 8474822, 5838026, 5821706, 537, 20, 6115530, 6100170, 6083850, 541, 8736962, 197, 261, 325, 517, 32, 4248842, 4265162, 10571974, 4280522, 10556614, 10540294, 13128962, 17323202, 21516482, 581, 10834118, 10818758, 10802438, 601, 4804802, 201, 265, 329, 9767942, 26544206] : List ℕ).getD ((0xc18b1862c619658b1862c61a698b1862c619658b1862c62f19bb2cb2cb6db6db2cb2cbaebaeb2cb2cb6db6db2cb1229229bb2cb2cb6db6db2cb2cbaebaeb2cb2cb6db6db2cb0918919bb00b2cb40b6db00b2cb80baeb00b2cb40b6db00b12ac06d819861961965865861a61a6986986196196586586262081962961a62a91a62a81a62a51a62a71a62a41a62a31922122911912a61a92a61a82a61a52a61a72a61a42a61a32892091a6a801a6a401a6a001a68001a69c01a67801a674019220099819861961965865861a61a69869861961965865861b71c19b29119b2a219b2a119b2a519b29f19b2a419b2a319271229b19629b1a229b1a129b1a529b19f29b1a429b1a328970919b44019b88019b84019b80019b7c019b78019b7401927006d818761960765864761a60769868761960765864761720719628719528719428718e28719328718c28718b28719220729118729018728f18728e18728d18728c18728b1872892071851000410400820800410400c30c0041040082080041040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 35496982, 27041798, 405, 469, 23124998, 461, 31507466, 453, 23140362, 393, 401, 27330566, 16, 28, 32, 517, 27071502, 333, 337, 20, 24, 22875142, 22597642, 597, 11088838809607, 261, 11121027548167, 201, 133, 197, 30458890, 265, 18924554, 269, 26019846, 26544206] : List ℕ).getD ((0x9e082186081d7608218608155617e185f85d7617e185f84d36081f7e081d76081f7e081555d7df7df8dd7637df7df7662e082186081d7608218608155617e185f85d7617e185f8621a081f7d78177606187d761755d7df7d79577656187d76174e082186081d76082186080d1a17d085f8507617d045145036081f7e081d76081f7e082435d7d07df8d07637d04514502e082186081d7608218608221a17d085f8507617d04514501a081f7d78177606187d76176dd7d07d779075c6104576106cb34d55555559659655555255555559659655555538e35234d38e5555555965965555525405405805805405403406802c92c95555555965965555525550415960415550411990411871935575575966185576175400405800405400405000404cb34d24b34d38e34d38e35218b35018b35038e35045145034d38e08208234d18f0820823403800800803403000800802c92c92c72ca0c30c30c30c31890411880410c30410c30411871850820820c30c30820821000400800400c0040080040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 12, 8, 24, 4, 12948738, 261, 16, 201, 325, 20, 389, 4874690, 10886150, 453, 28, 4266318, 4282638, 14521606, 4297998, 14506246, 14489926, 457, 517, 14783750, 14768390, 14752070, 521, 32, 35246166, 34984026, 34722906, 581, 15045894, 15030534, 15014214, 585, 39440470, 39178330, 38917210, 39456854, 39194714, 38933594, 5084418, 14241798, 269, 333, 397, 26544206] : List ℕ).getD ((0xc0620e206b401ad22d209b8024622e206b401ad22d20bbc02c622f206b401ad22d209b8024622e206b401ad20422cac03862172066c0189217209a80246217206a4018b21720b4c02c6217206a001892172094402462172064001972040c30c05c620e20658018920e2099c024620e20698018b20e20b4c02c620e20694018920e20944024620e20640018e2043cf3c03862202069001892202098c024622020688018b22020b4c02c62202068401892202094402462202064001a02040c30c080620e20658018920e2097c024620e20678018b20e20b4c02c620e20674018920e20944024620e20640018e20471c7003862172066c018921720968024621720664018b21720b4c02c62172066001892172094402462172064001972040c30c05c620e20658018920e20954024620e20650018b20e20b4c02c620e20648018920e20944024620e20640018e2043cf3c038620d2023001890412020402461c72021c018b0412020402c628a2022801890412020402461c72021c01850440c2040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 4, 8, 12, 16, 41908496532491, 24, 5573762, 9768002, 610502, 13961282, 872582, 872522, 22612046, 18139202, 1133702, 1133642, 26544206, 1132622, 26545226, 26545286, 22071362, 1379462, 1379402, 26298446, 1378382, 26299466, 26299526, 21039182, 26038346, 26038406, 25776326, 473, 20, 22874190, 30738510, 30739530, 30739590, 30492750, 30493770, 30493830, 30232650, 30232710, 29970630, 28, 537, 23136334, 34932814, 34933834, 34933894, 34687054, 34688074, 34688134, 34426954, 34427014, 34164934, 32, 601, 23398478, 39127118, 39128138, 39128198, 38881358, 38882378, 38882438, 38621258, 38621318, 38359238, 22070282, 133, 197, 261, 325] : List ℕ).getD ((0x23162c68d162c78f162c68d162c891162c68d162c78f162c68d162c4409522b46a949c44a13994c5cb154695212464078e443058a12203a1405099f2278e9c1a6cd19305cb152250992224078e1a3058a12203865ac58375ed9a9c5cd1999645cb155ec58125e4078e5c3058a12203a15a5099f2278e9c1a6cd19305cb152250992224078e1a3058a12203ac409522b46a949c44a13994c5cb154695212464078e443058a12203a1405099f2278e9c1a6cd19305cb152250992224078e1a3058a122038672f5e43770a09c7501f997c5cb1576f5e12764078e743058a12203a1725099f2278e9c1a6cd19305cb152250992224078e1a3058a12203b8409522b46a949c44a13994c5cb154695212464078e443058a12203a1405099f2278e9c1a6cd19305cb152250992224078e1a3058a12203865ac58375ed9a9c5cd1999645cb155ec58125e4078e5c3058a12203a15a5099f2278e9c1a6cd19305cb152250992224078e1a3058a12203ac409522b46a949c44a13994c5cb154695212464078e443058a12203a1405099f2278e9c1a6cd19305cb152250992224078e1a3058a12203860a000800400080060008004000800800080040008006000800400080 >>> (7 * s)) % 128) 0, ?_⟩
      decide +kernel
  · intro p hp
    change p ∈ [2094048417867, 20072748419211, 4277382612043] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨fun s => ([0, 20, 8, 28, 4, 12, 19488130, 16, 389, 23666050, 517, 35554330, 24, 10278146, 14456066, 453, 42588242, 42850386, 42588246, 42850390, 31884322, 10016002, 14193922, 42572882, 42835026, 42572886, 42835030, 27690018, 36, 521, 525, 39192590, 38930446, 11165702, 32, 19221634, 43147338, 43147342, 39748634, 23399554, 43409482, 43409486, 581, 27650114, 30054498, 30316642, 44161106, 39454802, 39455826, 44161110, 39454806, 39455830, 31828034, 25861218, 26123362, 44145746, 39716946, 39717970, 44145750, 39716950, 39717974, 585, 18959490, 43131978, 43131982, 23137410, 43394122, 43394126, 27387970, 30054502, 30316646, 44423250, 35276882, 35277906, 44423254, 35276886, 35277910, 31565890, 25861222, 26123366, 44407890, 35539026, 35540050, 44407894, 35539030, 35540054, 30248982, 29986838, 19519494, 401, 405, 465, 645, 43277698, 269, 265, 665, 329, 43015554, 673, 42832022, 42569942, 42833042, 42570962, 42848406, 42586326, 42849426, 42587346, 23136270, 201, 39193746, 38931606, 23398414, 39725146, 39463006, 35015826, 34753686, 35547226, 35285086, 26038282, 26544206] : List ℕ).getD ((0xf02368ada2af8abe236d9db670d9c2236dadb6afdabe236d9db66c801166fd9bd66fd9bf6af5abf6b0dac366fd9bd66fd9be3ef5bbf6ed801e22fdbbd6efdbbe22f59bf670d9c222fdabd6afdabe22f59bf66c801166fd9bd66fd9bf6af5abf6b0dac366fd9bd66fd9bf82f57bf5bb80142369eda76faabe2369eda770bdc22369eda76fbdbe2369eda75e80103efaabcaafaabe3ef76bfdb0f6c23eff6bddaff6be3ef76bfdb6001e22faabcaafaabe22f75bfd70f5c222ff5bdd6ff5be22f75bfd760010aafaabcaafaabf82f74bfd30c1c382ff3bdcefbe060c183060c180542368ada2af8abe2369dda7b09dc22369dda7af9dbe2369dda78e80103ef8abc2af8abe3ef72bfcb0f2c23eff2bdcaff2be3ef72bfcb8001e22f8abc2af8abe22f71bfc70f1c222ff1bdc6ff1be22f71bfc7800102af8abc2af8abf82f6fbfbf0a7c382feebdbafa344891224489100142369eda76fe3be2369eda770a0c22369eda76f9fbe2369eda77600103efe3bd8c081be3ef6bbfa8081c23efe9bda0081be3ef16be540801e22fe3bd8c60cbe22f67bf9860cc222fe5bd9060cbe22f0ebe346001172fe3bd8c081bf82f62bf88081c382fddbd74081060c183060c080b820e8a3c28e8ab222cd9b366cd9b422d5ab56ad5ab222cd9b364e001166cd9b366cd9116ad5ab56ad5a1166cd9b366cd9103eddbb76ce001e22ddbb76eddbb222cd9b366cd9b422d5ab56ad5ab222cd9b364e001166c84b20ac84116ad04b40ad041166c84b20ac841162b84ac08e00142051e147452a3a20f1e3a75ebd3a20f1e3a75ebd3a20f1e3a74e00103c52a14a852a103eacda9369cd103e94da33684d103e7cd9d34e001e2052a14a852a1e2264497125441e224c491123c41e223448b10e0010a85041408504102e184840a084102e0047e09f04060c18406081805420e8a3c28e8a7a20e9d3c78e9d7a20e9d3c78e9d7a20e9d3c78e00103d50a542950a103de3476d1d34103dcb470d1bb4103db346ad0e001e2150a542950a1e219ab64ad8ab1e2182b5ead72b1e216ab58ace0010295045409504109948450093841099284480918444891044409100142051e14745213a14f053a150053a1cf073a1cf873a14f053a14e00103c51b146c0811014d053214085101cc072e1c0871014b052a140801e20514145060c1e1498524146051e1c887201c6071e147051a14600102c504140808410144841208084101c3040c0808406141840608080 >>> (7 * s)) % 128) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 16, 8, 24, 4, 12, 28, 31556630, 325, 20, 36, 389, 32, 31524878, 201, 265, 36324382, 453, 333, 40502294, 517, 401, 44418074, 465, 581, 337, 31622166, 43648022, 44107790, 42846226, 32080918, 645, 397, 35537946, 589, 38930446, 39945238, 39175194, 31787022, 26544206] : List ℕ).getD ((0x9c83913883d23c83993884802123923993d93d239238b8002c83a03883d23c83993884802123843993c43d23843975c04483973883e03c83993886402193993993d93cb39538b8002c83a03883d53c83993886402193843993c43e03843a28805083913883d23c83993884802123923993d93d239238b8002c83a03883d23c83993884802123843993c43d23843a28804483983883e03c83993886402193990c30c33cb39f0c30c02c83a03883d81861861861802193840c30c41861840c30c06083913883d23c839538848021239238b3e03d239238b8002c83a03883d23c83a03884802123843953c43d23843975c04483973883e03c839538880020b04138b0413cb04138b0402c83a03883d53c83a03889802200443950443e00443a50405083913883d23c538538548021239238b3e03c53853858002c83a03883d23c53853854802123843a43c43c53843858c04483a23883e03c538538580020b0410c30413c50450c50402c83a03883e11851851851802200440c30441850440c50407c83913883d23c83993884802123923993d93d239238b5402c83953883d23c83993884802123843993c43d23843975c04483973823c23c83993826402193993823c23cb3953825402c83953823c23c83993826402193843823c43de3843827405083913883d23c83993884802123923993d93d239238b7002c82493882493c82493882402122443992443d224439b2404483983823c23c83993826402193990c20c23cb39a0c20c02c82493822421862491822402192440c22441862440c22406083913883d23c839538848021239238b3d430c30c30c3002c839528a28a3c839128a28021238428a28430c30430c3004483973823c23c839538254020b04138204230c0413020402c83952822823c839628228021504428204430c0443020405083913883d23c538538548021239238b3d33053053053002c824928a2493c524528524021224428a2443052443052404483903823c23c538538234020b0410c20423050450c20402c82492822421852451822402070440c20441850440c2040 >>> (6 * s)) % 64) 0, ?_⟩
      decide +kernel
    · refine ⟨fun s => ([0, 24, 8, 10047682, 4, 14241922, 12, 890122, 18435202, 1152202, 1152142, 16, 25513106, 22613122, 1413322, 1413262, 5852306, 1412242, 5853326, 5853386, 20, 26545286, 26545282, 1659082, 1659022, 5606546, 1658002, 5607566, 5607626, 22613126, 25250962, 5346446, 5346506, 18435206, 5084426, 14241926, 10047686, 44434462, 453, 28, 32137282, 22875270, 18697350, 14504070, 10309830, 30738510, 18713734, 14520454, 10326214, 31000654, 14521478, 10327238, 31017038, 10327302, 31017042, 31018066, 517, 36330562, 23137414, 18959494, 14766214, 10571974, 34932814, 18975878, 14782598, 10588358, 35194958, 14783622, 10589382, 35211342, 10589446, 35211346, 35212370, 32, 2270302, 42622050, 42884194, 38673482, 43146338, 38935626, 38935630, 35457102, 43408482, 39197770, 39197774, 35473486, 39197778, 35473490, 35474514, 43670626, 39459914, 39459918, 35489870, 39459922, 35489874, 35490898, 39459926, 35489878, 35490902, 35491926, 581, 40508482, 23399558, 19221638, 15028358, 10834118, 39127118, 19238022, 15044742, 10850502, 39389262, 15045766, 10851526, 39405646, 10851590, 39405650, 39406674, 2531422, 11164770, 15359074, 34495562, 19553378, 34757706, 34757710, 39651406, 23747682, 35019850, 35019854, 39667790, 35019858, 39667794, 39668818, 27941986, 35281994, 35281998, 39684174, 35282002, 39684178, 39685202, 35282006, 39684182, 39685206, 39686230, 2530402, 11165790, 15360094, 30302282, 19554398, 30564426, 30564430, 39913550, 23748702, 30826570, 30826574, 39929934, 30826578, 39929938, 39930962, 27943006, 31088714, 31088718, 39946318, 31088722, 39946322, 39947346, 31088726, 39946326, 39947350, 39948374, 36, 44440650, 44440654, 39962702, 44440658, 39962706, 39963730, 27085970, 44440662, 39962710, 39963734, 31018130, 39964758, 31019150, 31019210, 44440666, 39962714, 39963738, 30772370, 39964762, 30773390, 30773450, 39965786, 30512270, 30512330, 30250250, 645, 44440642, 23661702, 19483782, 15290502, 11096262, 43321422, 19500166, 15306886, 11112646, 43583566, 15307910, 11113670, 43599950, 11113734, 43599954, 43600978, 2777182, 10919010, 15113314, 34511946, 19307618, 34774090, 34774094, 43845710, 23501922, 35036234, 35036238, 43862094, 35036242, 43862098, 43863122, 27696226, 35298378, 35298382, 43878478, 35298386, 43878482, 43879506, 35298390, 43878486, 43879510, 43880534, 2776162, 10920030, 15114334, 30318666, 19308638, 30580810, 30580814, 44107854, 23502942, 30842954, 30842958, 44124238, 30842962, 44124242, 44125266, 27697246, 31105098, 31105102, 44140622, 31105106, 44140626, 44141650, 31105110, 44140630, 44141654, 44142678, 40508490, 40508494, 44157006, 40508498, 44157010, 44158034, 40508502, 44157014, 44158038, 44159062, 40508506, 44157018, 44158042, 44159066, 44160090, 42097762, 10658910, 14853214, 30319690, 19047518, 30581834, 30581838, 44369998, 23241822, 30843978, 30843982, 44386382, 30843986, 44386386, 44387410, 27436126, 31106122, 31106126, 44402766, 31106130, 44402770, 44403794, 31106134, 44402774, 44403798, 44404822, 36330570, 36330574, 44419150, 36330578, 44419154, 44420178, 36330582, 44419158, 44420182, 44421206, 36330586, 44419162, 44420186, 44421210, 44422234, 32137290, 32137294, 44435534, 32137298, 44435538, 44436562, 27348114, 32137302, 44435542, 44436566, 35212434, 44437590, 35213454, 35213514, 32137306, 44435546, 44436570, 34966674, 44437594, 34967694, 34967754, 44438618, 34706574, 34706634, 34444554, 26544142, 201, 44436638, 265, 44437662, 329, 44438686, 393, 44439710, 26544206] : List ℕ).getD ((0xb109ab4b7ad2dab8c2ae2d2b4c1ad302bc1eaf2c2b4bead2f6b81aae2eeb418ad586c016b02d2b4b7ad2dab811ae2d2b40fad57ebc0daf2c2b40aad576b808ae56eb405ad00eb200130e0914d23d31515822d294f575355aaa1e21519495451d4ea41a50d46a018a785e9c161f5293b4d4e53296114d52a920fa403a8e0d4b51a8a0aa20268608a101e8205a000c02001c0986eb71b2d91cc21a2d11ac1463027e1e18ac114be44af67c1a43aee7a189e05e761616ad106b7412da7411402d2720f9c03a6e0d3e2c26c0a9a82668089981e64059880c4e0013190e91739c5e611738c5e5f179745e5b173745e591795c5e551794c5e511793c5e4d173545e4b179245e47179145e43179045e3f178f45e3b178e45e37178d45e33178c45c0200320986eb71b2d8c6c21a2d0c4c130b022c1e18ac0bebe2f2f62a1a2e2ee28188985e241616ad0b0b72bada22112aad2200f8783a1c0d28ac21a0a8602616088501e12058400c9200130e090ee23bba0eee22bba0cee82bba08ee213ba06ee813ba02ee803b9feee7f3b9faee1f3b9f8ee7dbb9f4ee7cbb9f0ee7bbb9ecee7abb9e8ee79bb9e4ee78bb9e0ee77bb802001c0986ed41b351dad41a351d8d475b51d4d418b51d2d474351ced473351cad472351c6d416b51c4d470b51c0d46fb51bcd46eb51b8d46db51b4d46cb51b0d46bb51acd46ab504e001330da6c469311a2c4683119ec4673103cc466b1198c465b1034c46531030c40bb102cc464b1190c463b1022c4633101ec4073101ac462b1014c404b1010c403b100ac401b100200618986eb71b2d8c6c21a2d0c4c130b017e1e18ac0bebe2f2f5781a2e2ed74185c85d701616ad0b0b72bad96a112aad1660f59039620d28ac15e0a570255a085601d56055500d5200130e0908f23a3d508f22a3d4e8f5323d4a8f2123d488f51a3d448f50a3d408f4fa3d3c8f1f23d3a8f4e23d368f4d23d328f4c23d2e8f4b23d2a8f4a23d268f4923d228f4823c02001c0986e751b1d51c751a1d51a75461d51675189d51475449d51075439d50c75429d50875169d50675411d50275401d4fe753f1d4fa753e1d4f6753d1d4f2753c1d4ee753b1d44e0013190e86539994e46538994e065379943c6537194da653619434653599430650b9942c6535194d265341942265339941e65071941a65331941465049941065039940a65019940200320986e4a1b128c64a1a128c44a30928c04a18928be4a2f128ba4a2e128b64a2d128b24a16928b04a2b928ac4a2a928a84a29928a44a28928a04a279289c4a26928984a259289200130e09039238e48c39228e48839218e43c39210e48239200e434391f8e430390b8e42c391f0e47a391e0e422391d8e41e39070e41a391d0e41439048e41039038e40a39018e402001c0986e281b0a06a281a0a06628190a03c28188a06028178a03428170a030280b8a02c28168a05828158a02228150a01e28070a01a28148a01428048a01028038a00a28018a04e001309448041180844041081840040f8083c040e82c38040d80834040c81830040b8082c040a8502604090082204080181e04070081a040602c1404048081004038180a04018080200 >>> (9 * s)) % 512) 0, ?_⟩
      decide +kernel

lemma sufficient {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (all : ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 → G ⊑ Cᶜ) : Erdos1182.IsTriangleGood G := by
  classical
  let S : Set ℕ := {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  change sInf S = 2 * n - 1
  have hm : 2 * n - 1 ∈ S := by
    intro C
    by_cases ht : C.CliqueFree 3
    · exact Or.inr (all C ht)
    · exact Or.inl (by simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp ht)
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨_, hm⟩
  intro m hh
  by_contra! hl
  obtain ⟨C, ht, no⟩ := OMA.tree_ramsey_lower_witness n m hn hl G gc
  exact (hh C).elim ht no

lemma enlarge {n q : ℕ} (G : SimpleGraph (Fin n)) (lo : G.edgeSet.ncard ≤ q) (hi : q ≤ n.choose 2) :
    ∃ D : SimpleGraph (Fin n), G ≤ D ∧ D.edgeSet.ncard = q := by
  classical
  obtain ⟨W, hG, hT, hq⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono (show G ≤ ⊤ from le_top))
    ((Set.ncard_eq_toFinset_card' _ : G.edgeSet.ncard = G.edgeFinset.card) ▸ lo)
    (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; exact hi)
  let D := fromEdgeSet (W : Set (Sym2 (Fin n)))
  have eD : D.edgeSet = (W : Set (Sym2 (Fin n))) := by
    rw [show D.edgeSet = _ from edgeSet_fromEdgeSet (W : Set (Sym2 (Fin n)))]
    ext e
    refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
    exact (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hT he))
  refine ⟨D, edgeSet_subset_edgeSet.mp ?_, by simpa [eD] using hq⟩
  rw [eD]
  exact fun e he => hG (SimpleGraph.mem_edgeFinset.mpr he)

lemma lower4 : 5 ≤ Erdos1182.F 4 := by
  apply Erdos1182.le_F (by decide)
  intro G gc ge
  apply sufficient (by decide) G gc
  intro C ht
  obtain ⟨e, he⟩ := placed4 G ge
  obtain ⟨f, hf⟩ := template4 C ht
  refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
  intro i j hij
  exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ hij)⟩

lemma lower5 : 7 ≤ Erdos1182.F 5 := by
  apply Erdos1182.le_F (by decide)
  intro G gc ge
  apply sufficient (by decide) G gc
  intro C ht
  obtain ⟨e, he⟩ := placed5 G ge
  obtain ⟨f, hf⟩ := template5 C ht
  refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
  intro i j hij
  exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ hij)⟩

lemma lower6 : 8 ≤ Erdos1182.F 6 := by
  apply Erdos1182.le_F (by decide)
  intro G gc ge
  apply sufficient (by decide) G gc
  intro C ht
  obtain ⟨e, he⟩ := placed6 G ge
  obtain ⟨f, hf⟩ := template6 C ht
  refine ⟨⟨⟨fun i => f (e i), ?_⟩, f.injective.comp e.injective⟩⟩
  intro i j hij
  exact ⟨(f.injective.comp e.injective).ne hij.ne, hf _ _ (e.injective.ne hij.ne) (he _ _ hij)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1.H1 := by
  intro h7 h8 h910 h1112
  exact ⟨upper3, le_antisymm upper4 lower4, le_antisymm upper5 lower5, le_antisymm upper6 lower6,
    le_antisymm upper7 h7, le_antisymm upper8 h8, le_antisymm upper9 h910.1,
    le_antisymm upper10 h910.2, le_antisymm upper11 h1112.1, le_antisymm upper12 h1112.2⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2
