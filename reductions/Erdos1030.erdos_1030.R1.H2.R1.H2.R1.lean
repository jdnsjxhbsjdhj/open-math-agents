import OMAReductions.R_Erdos1030_erdos_1030_R1_H2_R1

/-!
A sufficient diagonal growth criterion. In a two-colouring on 2n+1 vertices,
a monochromatic star has n leaves. A clique in the star colour on the leaves
extends through its centre, saving one vertex in that colour's forbidden size.
-/

namespace OMA.R_Erdos1030_erdos_1030_R1_H2_R1_H2_R1

open Filter Finset SimpleGraph
open scoped Classical

/-- Finite star extraction, with either choice of colour. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (2*n+1))),
    ∃ (v : Fin (2*n+1)) (e : Fin n ↪ Fin (2*n+1)),
      (∀ i : Fin n, G.Adj v (e i)) ∨ (∀ i : Fin n, Gᶜ.Adj v (e i))

/-- The consecutive diagonal growth factor eventually stays strictly above two
by a uniform margin. This is a sufficient, potentially stronger conjecture. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    (2+c) * (classicalRamsey k k : ℝ) ≤ (classicalRamsey (k+1) (k+1) : ℝ)

theorem star : H1 := by
  intro n G
  let v : Fin (2*n+1) := 0
  let U := (univ : Finset (Fin (2*n+1))).erase v
  have hU : U.card = 2*n := by simp [U]
  have pick (P : Fin (2*n+1) → Prop) [DecidablePred P] (h : n ≤ (U.filter P).card) :
      ∃ e : Fin n ↪ Fin (2*n+1), ∀ i : Fin n, e i ∈ U ∧ P (e i) := by
    obtain ⟨s, hs, hn⟩ := exists_subset_card_eq h
    let f : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simp [hn])).symm
    exact ⟨⟨fun i => (f i).1, fun i j hij => f.injective (Subtype.ext hij)⟩,
      fun i => mem_filter.mp (hs (f i).2)⟩
  by_cases h : n ≤ (U.filter (G.Adj v)).card
  · obtain ⟨e, he⟩ := pick _ h
    exact ⟨v, e, Or.inl fun i => (he i).2⟩
  · have hc := card_filter_add_card_filter_not (s := U) (G.Adj v)
    rw [hU] at hc
    have aux (a b : ℕ) (ha : ¬ n ≤ a) (hab : a + b = 2*n) : n ≤ b := by omega
    obtain ⟨e, he⟩ := pick (fun x => ¬ G.Adj v x) (aux _ _ h hc)
    exact ⟨v, e, Or.inr fun i => (G.compl_adj _ _).2
      ⟨(mem_erase.mp (he i).1).1.symm, (he i).2⟩⟩

lemma leaves {m n k : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) (e : Fin n ↪ Fin m)
    (h : ∀ i : Fin n, G.Adj v (e i)) (hr : G.CliqueFree (k+1))
    (hb : Gᶜ.CliqueFree (k+1)) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree (k+1) ∧ Fᶜ.CliqueFree k := by
  refine ⟨(G.comap e)ᶜ, ?_, ?_⟩
  · intro s hs
    exact hb _ (R_Erdos1030_erdos_1030_R1_H2_R1.isNClique_compl_map_of_comap e hs)
  · rw [compl_compl]
    intro s hs
    apply hr (insert v (s.map e))
    apply (R_Erdos1030_erdos_1030_R1_H2_R1.isNClique_map_of_comap e hs).insert
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact h i

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R1_H2_R1.H2 := by
  rintro hstar ⟨c, hc, hg⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / c)
  refine ⟨c/4, by positivity, ?_⟩
  filter_upwards [hg, eventually_ge_atTop K, eventually_ge_atTop 1] with k hk hkK hk1
  let n := ⌊(1+c/4) * (classicalRamsey k k : ℝ)⌋₊
  have hlarge : 2 / c < (classicalRamsey k k : ℝ) :=
    hK.trans_le (by exact_mod_cast hkK.trans (R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hk1))
  have hn : (n : ℝ) ≤ (1+c/4) * (classicalRamsey k k : ℝ) := Nat.floor_le (by positivity)
  have hlt : 2*n+1 < classicalRamsey (k+1) (k+1) := by
    have ht : 2*(n : ℝ)+1 < (classicalRamsey (k+1) (k+1) : ℝ) := by
      linarith [(div_lt_iff₀ hc).mp hlarge]
    exact_mod_cast ht
  have hex : ∃ G : SimpleGraph (Fin (2*n+1)),
      G.CliqueFree (k+1) ∧ Gᶜ.CliqueFree (k+1) := by
    by_contra! h
    apply hlt.not_ge
    unfold classicalRamsey graphRamsey
    apply Nat.sInf_le
    simp only [Set.mem_setOf_eq, ← not_cliqueFree_iff_top_isContained]
    intro G
    exact or_iff_not_imp_left.mpr (fun hG => h G (not_not.mp hG))
  obtain ⟨G, hr, hb⟩ := hex
  obtain ⟨v, e, he⟩ := hstar n G
  have hf : ∃ F : SimpleGraph (Fin n), F.CliqueFree (k+1) ∧ Fᶜ.CliqueFree k := by
    rcases he with he | he
    · exact leaves G v e he hr hb
    · exact leaves Gᶜ v e he hb (by simpa using hr)
  obtain ⟨F, ha, hd⟩ := hf
  exact ⟨n, F, ∅, ∅, 1, by norm_num, le_rfl, by simp, by simp,
    fun s hs => (ha s hs).elim, fun t ht => (hd t ht).elim, by simp [n]⟩

end OMA.R_Erdos1030_erdos_1030_R1_H2_R1_H2_R1
