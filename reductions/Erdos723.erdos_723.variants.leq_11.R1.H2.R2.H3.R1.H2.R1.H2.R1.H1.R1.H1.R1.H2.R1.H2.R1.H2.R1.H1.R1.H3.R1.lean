import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Pure-kernel 4-hypothesis reduction of
`Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3`
(`0x35a5807` one-triple family, `p35 = H1`, `p56 = M3`).

Classifies the unique exterior intersection point `p45` of heavy lines `4` and `5`:
since `t₁ = {2, 4, 7}` is the unique triple-heavy exterior point, `A M p45 = {4, 5}`
and `B M p45` induces a 4-chord heavy-disjoint perfect matching of `rem45 = {2, 3, 4, 5, 8, 10, 12, 15}`
that is disjoint from both `B M q` (`p35`) and `B M p56` (all three lie on heavy line `5`).
Of the 10 heavy-disjoint matchings `N0..N9`, `p35` eliminates `N0, N1` (sharing `{2, 4}`)
and `p56 = M3` eliminates `N6` (sharing `{3, 5}`),
leaving 7 matchings `{N2, N3, N4, N5, N7, N8, N9}` partitioned into 4 hypotheses `H1..H4`.
-/

open Finset

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

private abbrev P := Fin 111
private abbrev R := Fin 8 ⊕ Fin 72

private def A (M : R → P → Bool) (p : P) : Finset (Fin 8) :=
  univ.filter fun l : Fin 8 => M (.inl l) p = true

private def B (M : R → P → Bool) (p : P) : Finset (Fin 72) :=
  univ.filter fun l : Fin 72 => M (.inr l) p = true

private def E : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

private def C : List (Fin 8 × Fin 8) :=
  (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst

private def heavyPair (i : Fin 16) : Finset (Fin 8) :=
  {C[i.val]!.1, C[i.val]!.2}

private def heavyPairFast : Fin 16 → Finset (Fin 8) :=
  ![{0,4},{0,5},{0,6},{0,7},{1,2},{1,3},{1,4},{1,5},
    {2,3},{2,5},{2,6},{3,4},{3,7},{4,6},{5,7},{6,7}]

private def valid (M : R → P → Bool) (S : Finset P) : Prop :=
  S.card = 16 ∧ (∀ l, (univ.filter fun p => M l p).card = 11) ∧
  (∀ a : Fin 8, (S.filter fun p => M (.inl a) p).card = 4) ∧
  (∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2) ∧
  (∀ p ∈ S, (A M p).card = 2 ∧ (B M p).card = 9) ∧
  (∀ p ∉ S, 2 * (A M p).card + (B M p).card = 8) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
  (∀ p ∉ S, (A M p).card ≤ 3) ∧ (univ.filter fun p => p ∉ S ∧ (A M p).card = 3).card = 1

private def word (M : R → P → Bool) (S : Finset P) (e : Equiv.Perm (Fin 8)) : Nat :=
  let G (a b : Fin 8) := decide (b ≠ a ∧ ∃ p ∉ S, M (.inl (e a)) p = true ∧ M (.inl (e b)) p = true)
  (E.zipIdx.map fun ((a, b), i) => if G a b then 2 ^ i else 0).foldr Nat.lor 0

private def rem45 : Finset (Fin 16) := {2, 3, 4, 5, 8, 10, 12, 15}

private def N0 : Finset (Finset (Fin 16)) := {{2, 4}, {3, 5}, {8, 15}, {10, 12}}
private def N1 : Finset (Finset (Fin 16)) := {{2, 4}, {3, 8}, {5, 15}, {10, 12}}
private def N2 : Finset (Finset (Fin 16)) := {{2, 5}, {3, 4}, {8, 15}, {10, 12}}
private def N3 : Finset (Finset (Fin 16)) := {{2, 5}, {3, 8}, {4, 15}, {10, 12}}
private def N4 : Finset (Finset (Fin 16)) := {{2, 5}, {3, 10}, {4, 12}, {8, 15}}
private def N5 : Finset (Finset (Fin 16)) := {{2, 8}, {3, 4}, {5, 15}, {10, 12}}
private def N6 : Finset (Finset (Fin 16)) := {{2, 8}, {3, 5}, {4, 15}, {10, 12}}
private def N7 : Finset (Finset (Fin 16)) := {{2, 8}, {3, 10}, {4, 12}, {5, 15}}
private def N8 : Finset (Finset (Fin 16)) := {{2, 12}, {3, 4}, {5, 10}, {8, 15}}
private def N9 : Finset (Finset (Fin 16)) := {{2, 12}, {3, 8}, {4, 15}, {5, 10}}

private def CaseAt45 (targets : Finset (Finset (Finset (Fin 16)))) : Prop :=
  ¬ ∃ M S, valid M S ∧
    word M S (Equiv.refl _) = 0x35a5807 ∧
    (∀ p ∉ S, (A M p).card = 3 → A M p = {2, 4, 7}) ∧
    ∃ (c : Fin 16 ≃ ↥S) (r : Fin 72 → Fin 16 × Fin 16) (q p56 p45 : P),
      (∀ i, A M (c i).val = heavyPair i) ∧
      (∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) ∧
      q ∉ S ∧ A M q = {3, 5} ∧ (B M q).image r = {(0, 10), (2, 4), (3, 13), (6, 15)} ∧
      p56 ∉ S ∧ A M p56 = {5, 6} ∧
      (B M p56).image (fun b => ({(r b).1, (r b).2} : Finset (Fin 16))) =
        {{0, 8}, {3, 5}, {4, 11}, {6, 12}} ∧
      p45 ∉ S ∧ A M p45 = {4, 5} ∧
      (B M p45).image (fun b => ({(r b).1, (r b).2} : Finset (Fin 16))) ∈ targets

private lemma heavyPair_eq (i : Fin 16) : heavyPair i = heavyPairFast i := by
  fin_cases i <;> decide

private lemma no_heavy45 (i : Fin 16) : ¬ ((4 : Fin 8) ∈ heavyPair i ∧ (5 : Fin 8) ∈ heavyPair i) := by
  rw [heavyPair_eq i]; fin_cases i <;> decide

private lemma mem_rem45_iff (i : Fin 16) :
    i ∈ rem45 ↔ (4 : Fin 8) ∉ heavyPair i ∧ (5 : Fin 8) ∉ heavyPair i := by
  rw [heavyPair_eq i]; fin_cases i <;> decide

private lemma chord_ok_rem45 {i j : Fin 16} (hi : i ∈ rem45) (hj : j ∈ rem45)
    (hdisj : Disjoint (heavyPair i) (heavyPair j)) :
    (i = 10 → j = 3 ∨ j = 5 ∨ j = 12) ∧
    (i = 12 → j = 2 ∨ j = 4 ∨ j = 10) ∧
    (i = 15 → j = 4 ∨ j = 5 ∨ j = 8) ∧
    (i = 8 → j = 2 ∨ j = 3 ∨ j = 15) ∧
    (i = 2 → j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 12) ∧
    (i = 3 → j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 10) := by
  rw [heavyPair_eq i, heavyPair_eq j] at hdisj
  have hcheck : ∀ i j : Fin 16, i ∈ rem45 → j ∈ rem45 → Disjoint (heavyPairFast i) (heavyPairFast j) →
      (i = 10 → j = 3 ∨ j = 5 ∨ j = 12) ∧
      (i = 12 → j = 2 ∨ j = 4 ∨ j = 10) ∧
      (i = 15 → j = 4 ∨ j = 5 ∨ j = 8) ∧
      (i = 8 → j = 2 ∨ j = 3 ∨ j = 15) ∧
      (i = 2 → j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 12) ∧
      (i = 3 → j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 10) := by decide
  exact hcheck i j hi hj hdisj

private lemma classify_matching45 (U : Finset (Finset (Fin 16)))
    (hcard : U.card = 4)
    (h2 : ∀ e ∈ U, e.card = 2)
    (hsub : ∀ e ∈ U, e ⊆ rem45)
    (hdisj : ∀ e ∈ U, ∀ f ∈ U, e ≠ f → Disjoint e f)
    (hchord : ∀ e ∈ U, ∀ i ∈ e, ∀ j ∈ e, i ≠ j → Disjoint (heavyPair i) (heavyPair j)) :
    U = N0 ∨ U = N1 ∨ U = N2 ∨ U = N3 ∨ U = N4 ∨
    U = N5 ∨ U = N6 ∨ U = N7 ∨ U = N8 ∨ U = N9 := by
  have hcov : U.biUnion id = rem45 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
      exact hsub e he hxe
    · have hpw : (U : Set (Finset (Fin 16))).PairwiseDisjoint id := by
        intro e he f hf hne; exact hdisj e he f hf hne
      rw [Finset.card_biUnion hpw]
      have hsum : ∑ e ∈ U, (id e).card = 8 := by
        calc ∑ e ∈ U, e.card = ∑ _e ∈ U, 2 := Finset.sum_congr rfl fun e he => h2 e he
          _ = U.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 8 := by rw [hcard]
      have hrem8 : rem45.card = 8 := by decide
      omega
  have partner : ∀ i ∈ rem45, ∃ j ∈ rem45, i ≠ j ∧ {i, j} ∈ U ∧ Disjoint (heavyPair i) (heavyPair j) := by
    intro i hi
    rw [← hcov] at hi
    rcases Finset.mem_biUnion.mp hi with ⟨e, heU, hie⟩
    rcases Finset.card_eq_two.mp (h2 e heU) with ⟨a, b, hab, rfl⟩
    dsimp only [id] at hie
    simp only [Finset.mem_insert, Finset.mem_singleton] at hie
    rcases hie with rfl | rfl
    · refine ⟨b, hsub _ heU (by simp), hab, heU, hchord _ heU i (by simp) b (by simp) hab⟩
    · refine ⟨a, hsub _ heU (by simp), hab.symm, ?_, hchord _ heU i (by simp) a (by simp) hab.symm⟩
      rwa [Finset.pair_comm]
  have uniq_of_mem : ∀ (x : Fin 16) {e f : Finset (Fin 16)}, e ∈ U → f ∈ U → x ∈ e → x ∈ f → e = f := by
    intro x e f he hf hxe hxf
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj e he f hf hne) hxe hxf
  have eq_of_four : ∀ {e1 e2 e3 e4 : Finset (Fin 16)},
      e1 ∈ U → e2 ∈ U → e3 ∈ U → e4 ∈ U →
      e1 ≠ e2 → e1 ≠ e3 → e1 ≠ e4 → e2 ≠ e3 → e2 ≠ e4 → e3 ≠ e4 →
      U = {e1, e2, e3, e4} := by
    intro e1 e2 e3 e4 h1 h2' h3 h4 h12 h13 h14 h23 h24 h34
    have hsub4 : ({e1, e2, e3, e4} : Finset (Finset (Fin 16))) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({e1, e2, e3, e4} : Finset (Finset (Fin 16))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, h13, h14, h23, h24, h34]
    exact (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
  rcases partner 10 (by decide) with ⟨p10, hp10r, _, hp10U, hp10d⟩
  rcases partner 12 (by decide) with ⟨p12, hp12r, _, hp12U, hp12d⟩
  rcases partner 15 (by decide) with ⟨p15, hp15r, _, hp15U, hp15d⟩
  rcases partner 8 (by decide) with ⟨p8, hp8r, _, hp8U, hp8d⟩
  rcases partner 2 (by decide) with ⟨p2, hp2r, _, hp2U, hp2d⟩
  rcases partner 3 (by decide) with ⟨p3, hp3r, _, hp3U, hp3d⟩
  have h10v : p10 = 3 ∨ p10 = 5 ∨ p10 = 12 := (chord_ok_rem45 (by decide) hp10r hp10d).1 rfl
  have h12v : p12 = 2 ∨ p12 = 4 ∨ p12 = 10 := (chord_ok_rem45 (by decide) hp12r hp12d).2.1 rfl
  have h15v : p15 = 4 ∨ p15 = 5 ∨ p15 = 8 := (chord_ok_rem45 (by decide) hp15r hp15d).2.2.1 rfl
  have h8v : p8 = 2 ∨ p8 = 3 ∨ p8 = 15 := (chord_ok_rem45 (by decide) hp8r hp8d).2.2.2.1 rfl
  have h2v : p2 = 4 ∨ p2 = 5 ∨ p2 = 8 ∨ p2 = 12 := (chord_ok_rem45 (by decide) hp2r hp2d).2.2.2.2.1 rfl
  have h3v : p3 = 4 ∨ p3 = 5 ∨ p3 = 8 ∨ p3 = 10 := (chord_ok_rem45 (by decide) hp3r hp3d).2.2.2.2.2 rfl
  rcases h10v with rfl | rfl | rfl
  · -- {3, 10} ∈ U
    have h310 : ({3, 10} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
    rcases h12v with rfl | rfl | rfl
    · have h212 : ({2, 12} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h8v with rfl | rfl | rfl
      · exact absurd (uniq_of_mem 2 hp8U h212 (by decide) (by decide)) (by decide)
      · exact absurd (uniq_of_mem 3 hp8U h310 (by decide) (by decide)) (by decide)
      · rcases partner 4 (by decide) with ⟨p4, hp4r, _, hp4U, hp4d⟩
        have h4ne : p4 = 2 ∨ p4 = 3 ∨ p4 = 12 ∨ p4 = 15 := by
          rw [heavyPair_eq 4, heavyPair_eq p4] at hp4d
          have hc : ∀ j : Fin 16, j ∈ rem45 → Disjoint (heavyPairFast 4) (heavyPairFast j) →
              j = 2 ∨ j = 3 ∨ j = 12 ∨ j = 15 := by decide
          exact hc p4 hp4r hp4d
        rcases h4ne with rfl | rfl | rfl | rfl
        · exact absurd (uniq_of_mem 2 hp4U h212 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 3 hp4U h310 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 12 hp4U h212 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 15 hp4U hp8U (by decide) (by decide)) (by decide)
    · have h412 : ({4, 12} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h15v with rfl | rfl | rfl
      · exact absurd (uniq_of_mem 4 hp15U h412 (by decide) (by decide)) (by decide)
      · have h515 : ({5, 15} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h8v with rfl | rfl | rfl
        · have h28 : ({2, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (eq_of_four h28 h310 h412 h515 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
        · exact absurd (uniq_of_mem 3 hp8U h310 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 15 hp8U h515 (by decide) (by decide)) (by decide)
      · have h815 : ({8, 15} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h2v with rfl | rfl | rfl | rfl
        · exact absurd (uniq_of_mem 4 hp2U h412 (by decide) (by decide)) (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (eq_of_four hp2U h310 h412 h815 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))
        · exact absurd (uniq_of_mem 8 hp2U h815 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 12 hp2U h412 (by decide) (by decide)) (by decide)
    · exact absurd (uniq_of_mem 10 hp12U h310 (by decide) (by decide)) (by decide)
  · -- {5, 10} ∈ U
    have h510 : ({5, 10} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
    rcases h12v with rfl | rfl | rfl
    · have h212 : ({2, 12} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h15v with rfl | rfl | rfl
      · have h415 : ({4, 15} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h8v with rfl | rfl | rfl
        · exact absurd (uniq_of_mem 2 hp8U h212 (by decide) (by decide)) (by decide)
        · have h38 : ({3, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (eq_of_four h212 h38 h415 h510 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
        · exact absurd (uniq_of_mem 15 hp8U h415 (by decide) (by decide)) (by decide)
      · exact absurd (uniq_of_mem 5 hp15U h510 (by decide) (by decide)) (by decide)
      · have h815 : ({8, 15} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h3v with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (eq_of_four h212 hp3U h510 h815 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
        · exact absurd (uniq_of_mem 5 hp3U h510 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 8 hp3U h815 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 10 hp3U h510 (by decide) (by decide)) (by decide)
    · have h412 : ({4, 12} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h15v with rfl | rfl | rfl
      · exact absurd (uniq_of_mem 4 hp15U h412 (by decide) (by decide)) (by decide)
      · exact absurd (uniq_of_mem 5 hp15U h510 (by decide) (by decide)) (by decide)
      · have h815 : ({8, 15} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h2v with rfl | rfl | rfl | rfl
        · exact absurd (uniq_of_mem 4 hp2U h412 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 5 hp2U h510 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 8 hp2U h815 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 12 hp2U h412 (by decide) (by decide)) (by decide)
    · exact absurd (uniq_of_mem 10 hp12U h510 (by decide) (by decide)) (by decide)
  · -- {10, 12} ∈ U
    rcases h15v with rfl | rfl | rfl
    · have h415 : ({4, 15} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h8v with rfl | rfl | rfl
      · have h28 : ({2, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h3v with rfl | rfl | rfl | rfl
        · exact absurd (uniq_of_mem 4 hp3U h415 (by decide) (by decide)) (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (eq_of_four h28 hp3U h415 hp10U (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))
        · exact absurd (uniq_of_mem 8 hp3U h28 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 10 hp3U hp10U (by decide) (by decide)) (by decide)
      · have h38 : ({3, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h2v with rfl | rfl | rfl | rfl
        · exact absurd (uniq_of_mem 4 hp2U h415 (by decide) (by decide)) (by decide)
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (eq_of_four hp2U h38 h415 hp10U (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))
        · exact absurd (uniq_of_mem 8 hp2U h38 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 12 hp2U hp10U (by decide) (by decide)) (by decide)
      · exact absurd (uniq_of_mem 15 hp8U h415 (by decide) (by decide)) (by decide)
    · have h515 : ({5, 15} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h8v with rfl | rfl | rfl
      · have h28 : ({2, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h3v with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (eq_of_four h28 hp3U h515 hp10U (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))
        · exact absurd (uniq_of_mem 5 hp3U h515 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 8 hp3U h28 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 10 hp3U hp10U (by decide) (by decide)) (by decide)
      · have h38 : ({3, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h2v with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl
            (eq_of_four hp2U h38 h515 hp10U (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
        · exact absurd (uniq_of_mem 5 hp2U h515 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 8 hp2U h38 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 12 hp2U hp10U (by decide) (by decide)) (by decide)
      · exact absurd (uniq_of_mem 15 hp8U h515 (by decide) (by decide)) (by decide)
    · have h815 : ({8, 15} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h2v with rfl | rfl | rfl | rfl
      · rcases h3v with rfl | rfl | rfl | rfl
        · exact absurd (uniq_of_mem 4 hp3U hp2U (by decide) (by decide)) (by decide)
        · exact Or.inl
            (eq_of_four hp2U hp3U h815 hp10U (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        · exact absurd (uniq_of_mem 8 hp3U h815 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 10 hp3U hp10U (by decide) (by decide)) (by decide)
      · rcases h3v with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl
            (eq_of_four hp2U hp3U h815 hp10U (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
        · exact absurd (uniq_of_mem 5 hp3U hp2U (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 8 hp3U h815 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 10 hp3U hp10U (by decide) (by decide)) (by decide)
      · exact absurd (uniq_of_mem 8 hp2U h815 (by decide) (by decide)) (by decide)
      · exact absurd (uniq_of_mem 12 hp2U hp10U (by decide) (by decide)) (by decide)

def H1 : Prop := CaseAt45 {N2, N3}
def H2 : Prop := CaseAt45 {N4}
def H3 : Prop := CaseAt45 {N5, N7}
def H4 : Prop := CaseAt45 {N8, N9}

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  rintro ⟨M, S, hval, hword, htri, c, r, q, p56, hc, hr, hqS, hqA, hqB, hp56S, hp56A, hp56B⟩
  rcases hval with ⟨hScard, hRow, hSheavy, hSmed, hInS, hOutS, hLL, hPP, hAle3, hA3card⟩
  rcases hLL (.inl 4) (.inl 5) (by decide) with ⟨p45, ⟨hp4, hp5⟩, _⟩
  have hp45S : p45 ∉ S := by
    intro hmem
    let i := c.symm ⟨p45, hmem⟩
    have hci : (c i).val = p45 := by simp [i]
    have hAeq : A M p45 = heavyPair i := by rw [← hci]; exact hc i
    have h4m : (4 : Fin 8) ∈ heavyPair i := by rw [← hAeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4⟩
    have h5m : (5 : Fin 8) ∈ heavyPair i := by rw [← hAeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp5⟩
    exact no_heavy45 i ⟨h4m, h5m⟩
  have hp45A : A M p45 = {4, 5} := by
    have hsub : ({4, 5} : Finset (Fin 8)) ⊆ A M p45 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp5⟩
    have hcard45 : ({4, 5} : Finset (Fin 8)).card = 2 := by decide
    have hge2 : 2 ≤ (A M p45).card := by
      have := Finset.card_le_card hsub
      omega
    have hle3 : (A M p45).card ≤ 3 := hAle3 p45 hp45S
    have hne3 : (A M p45).card ≠ 3 := by
      intro hc3
      have heq := htri p45 hp45S hc3
      have h5m : (5 : Fin 8) ∈ ({2, 4, 7} : Finset (Fin 8)) := by
        rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp5⟩
      exact absurd h5m (by decide)
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hp45Bcard : (B M p45).card = 4 := by
    have h8 : 2 * (A M p45).card + (B M p45).card = 8 := hOutS p45 hp45S
    rw [hp45A] at h8
    have h2 : ({4, 5} : Finset (Fin 8)).card = 2 := by decide
    omega
  let f : Fin 72 → Finset (Fin 16) := fun b => {(r b).1, (r b).2}
  let U : Finset (Finset (Fin 16)) := (B M p45).image f
  have hrb_ne : ∀ b : Fin 72, (r b).1 ≠ (r b).2 := by
    intro b heq
    have hS2 := hSmed b
    have hsub : (S.filter fun p => M (.inr b) p = true) ⊆ {(c (r b).1).val} := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hbp⟩
      let i := c.symm ⟨p, hpS⟩
      have hci : (c i).val = p := by simp [i]
      have hbi : M (.inr b) (c i).val = true := by rwa [hci]
      rcases (hr b i).mp hbi with h1' | h2'
      · rw [← hci, h1']; simp
      · rw [← hci, h2', ← heq]; simp
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hf_inj : ∀ b1 b2 : Fin 72, f b1 = f b2 → b1 = b2 := by
    intro b1 b2 heq
    have hm11 : M (.inr b1) (c (r b1).1).val = true := (hr b1 (r b1).1).mpr (Or.inl rfl)
    have hm12 : M (.inr b1) (c (r b1).2).val = true := (hr b1 (r b1).2).mpr (Or.inr rfl)
    have hmem1 : (r b1).1 ∈ f b2 := by rw [← heq]; simp [f]
    have hmem2 : (r b1).2 ∈ f b2 := by rw [← heq]; simp [f]
    have hm21 : M (.inr b2) (c (r b1).1).val = true := (hr b2 (r b1).1).mpr (by simpa [f] using hmem1)
    have hm22 : M (.inr b2) (c (r b1).2).val = true := (hr b2 (r b1).2).mpr (by simpa [f] using hmem2)
    have hneq : (c (r b1).1).val ≠ (c (r b1).2).val := fun h => hrb_ne b1 (c.injective (Subtype.ext h))
    exact Sum.inr.inj (hPP (c (r b1).1).val (c (r b1).2).val hneq (.inr b1) (.inr b2) hm11 hm12 hm21 hm22)
  have h_disj_b : ∀ b1 ∈ B M p45, ∀ b2 ∈ B M p45, b1 ≠ b2 → Disjoint (f b1) (f b2) := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hm1 : M (.inr b1) (c i).val = true := (hr b1 i).mpr (by simpa [f] using hi1)
    have hm2 : M (.inr b2) (c i).val = true := (hr b2 i).mpr (by simpa [f] using hi2)
    have hp1 : M (.inr b1) p45 = true := (Finset.mem_filter.mp hb1).2
    have hp2 : M (.inr b2) p45 = true := (Finset.mem_filter.mp hb2).2
    have hneq : (c i).val ≠ p45 := fun h => hp45S (h ▸ (c i).2)
    exact hne (Sum.inr.inj (hPP (c i).val p45 hneq (.inr b1) (.inr b2) hm1 hp1 hm2 hp2))
  have hU_card : U.card = 4 := by
    rw [Finset.card_image_of_injOn]
    · exact hp45Bcard
    · intro b1 _ b2 _ heq; exact hf_inj b1 b2 heq
  have hU_2 : ∀ e ∈ U, e.card = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
    exact Finset.card_pair (hrb_ne b)
  have hU_sub : ∀ e ∈ U, e ⊆ rem45 := by
    intro e he i hi
    rcases Finset.mem_image.mp he with ⟨b, hb, rfl⟩
    have hmb : M (.inr b) (c i).val = true := (hr b i).mpr (by simpa [f] using hi)
    have hpb : M (.inr b) p45 = true := (Finset.mem_filter.mp hb).2
    have hneq : (c i).val ≠ p45 := fun h => hp45S (h ▸ (c i).2)
    rw [mem_rem45_iff]
    have hci' : A M (c i).val = heavyPair i := hc i
    constructor
    · intro h4'
      rw [← hci'] at h4'
      have hm4 : M (.inl 4) (c i).val = true := (Finset.mem_filter.mp h4').2
      cases (hPP (c i).val p45 hneq (.inl 4) (.inr b) hm4 hp4 hmb hpb)
    · intro h5'
      rw [← hci'] at h5'
      have hm5 : M (.inl 5) (c i).val = true := (Finset.mem_filter.mp h5').2
      cases (hPP (c i).val p45 hneq (.inl 5) (.inr b) hm5 hp5 hmb hpb)
  have hU_disj : ∀ e ∈ U, ∀ g ∈ U, e ≠ g → Disjoint e g := by
    intro e he g hg hne
    rcases Finset.mem_image.mp he with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.mp hg with ⟨b2, hb2, rfl⟩
    have hbne : b1 ≠ b2 := fun h => hne (by rw [h])
    exact h_disj_b b1 hb1 b2 hb2 hbne
  have hU_chord : ∀ e ∈ U, ∀ i ∈ e, ∀ j ∈ e, i ≠ j → Disjoint (heavyPair i) (heavyPair j) := by
    intro e he i hi j hj hij
    rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
    rw [Finset.disjoint_left]
    intro a hai haj
    have hci' : A M (c i).val = heavyPair i := hc i
    have hcj' : A M (c j).val = heavyPair j := hc j
    rw [← hci'] at hai
    rw [← hcj'] at haj
    have hmai : M (.inl a) (c i).val = true := (Finset.mem_filter.mp hai).2
    have hmaj : M (.inl a) (c j).val = true := (Finset.mem_filter.mp haj).2
    have hmbi : M (.inr b) (c i).val = true := (hr b i).mpr (by simpa [f] using hi)
    have hmbj : M (.inr b) (c j).val = true := (hr b j).mpr (by simpa [f] using hj)
    have hneq : (c i).val ≠ (c j).val := fun h => hij (c.injective (Subtype.ext h))
    cases (hPP (c i).val (c j).val hneq (.inl a) (.inr b) hmai hmaj hmbi hmbj)
  have hqA' : A M q = {3, 5} := hqA
  have hqB' : (B M q).image r = {(0, 10), (2, 4), (3, 13), (6, 15)} := hqB
  have hp56A' : A M p56 = {5, 6} := hp56A
  have hp56B' : (B M p56).image f = {{0, 8}, {3, 5}, {4, 11}, {6, 12}} := hp56B
  have h_not_in_U_of_q : ∀ {b1 : Fin 72}, b1 ∈ B M q → f b1 ∉ U := by
    intro b1 hb1 hmem
    rcases Finset.mem_image.mp hmem with ⟨b2, hb2, heq⟩
    have hb12 : b1 = b2 := hf_inj b1 b2 heq.symm
    subst hb12
    have hq5 : M (.inl 5) q = true := by
      have h5m : (5 : Fin 8) ∈ A M q := by rw [hqA']; decide
      exact (Finset.mem_filter.mp h5m).2
    have hneq : p45 ≠ q := by
      intro h; subst h; rw [hp45A] at hqA'; exact absurd hqA' (by decide)
    have hmbq : M (.inr b1) q = true := (Finset.mem_filter.mp hb1).2
    have hmb45 : M (.inr b1) p45 = true := (Finset.mem_filter.mp hb2).2
    cases (hPP p45 q hneq (.inl 5) (.inr b1) hp5 hq5 hmb45 hmbq)
  have h_not_in_U_of_56 : ∀ {e : Finset (Fin 16)}, e ∈ ({{0, 8}, {3, 5}, {4, 11}, {6, 12}} : Finset (Finset (Fin 16))) → e ∉ U := by
    intro e he hmem
    rw [← hp56B'] at he
    rcases Finset.mem_image.mp he with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨b2, hb2, heq⟩
    have hb12 : b1 = b2 := hf_inj b1 b2 heq.symm
    subst hb12
    have h56_5 : M (.inl 5) p56 = true := by
      have h5m : (5 : Fin 8) ∈ A M p56 := by rw [hp56A']; decide
      exact (Finset.mem_filter.mp h5m).2
    have hneq : p45 ≠ p56 := by
      intro h; subst h; rw [hp45A] at hp56A'; exact absurd hp56A' (by decide)
    have hmb56 : M (.inr b1) p56 = true := (Finset.mem_filter.mp hb1).2
    have hmb45 : M (.inr b1) p45 = true := (Finset.mem_filter.mp hb2).2
    cases (hPP p45 p56 hneq (.inl 5) (.inr b1) hp5 h56_5 hmb45 hmb56)
  have hq_forb_not_U : ({2, 4} : Finset (Fin 16)) ∉ U := by
    have hmem : ((2 : Fin 16), (4 : Fin 16)) ∈ (B M q).image r := by rw [hqB']; decide
    rcases Finset.mem_image.mp hmem with ⟨b1, hb1, hrb1⟩
    have hfb1 : f b1 = {2, 4} := by simp [f, hrb1]
    rw [← hfb1]; exact h_not_in_U_of_q hb1
  have h56_forb_not_U : ({3, 5} : Finset (Fin 16)) ∉ U := h_not_in_U_of_56 (by decide)
  have hval' : valid M S := ⟨hScard, hRow, hSheavy, hSmed, hInS, hOutS, hLL, hPP, hAle3, hA3card⟩
  rcases classify_matching45 U hU_card hU_2 hU_sub hU_disj hU_chord with
    hM | hM | hM | hM | hM | hM | hM | hM | hM | hM
  · rw [hM] at hq_forb_not_U; exact absurd (by decide : ({2, 4} : Finset (Fin 16)) ∈ N0) hq_forb_not_U
  · rw [hM] at hq_forb_not_U; exact absurd (by decide : ({2, 4} : Finset (Fin 16)) ∈ N1) hq_forb_not_U
  · exact h1 ⟨M, S, hval', hword, htri, c, r, q, p56, p45, hc, hr, hqS, hqA', hqB', hp56S, hp56A', hp56B', hp45S, hp45A, by change U ∈ _; rw [hM]; decide⟩
  · exact h1 ⟨M, S, hval', hword, htri, c, r, q, p56, p45, hc, hr, hqS, hqA', hqB', hp56S, hp56A', hp56B', hp45S, hp45A, by change U ∈ _; rw [hM]; decide⟩
  · exact h2 ⟨M, S, hval', hword, htri, c, r, q, p56, p45, hc, hr, hqS, hqA', hqB', hp56S, hp56A', hp56B', hp45S, hp45A, by change U ∈ _; rw [hM]; decide⟩
  · exact h3 ⟨M, S, hval', hword, htri, c, r, q, p56, p45, hc, hr, hqS, hqA', hqB', hp56S, hp56A', hp56B', hp45S, hp45A, by change U ∈ _; rw [hM]; decide⟩
  · rw [hM] at h56_forb_not_U; exact absurd (by decide : ({3, 5} : Finset (Fin 16)) ∈ N6) h56_forb_not_U
  · exact h3 ⟨M, S, hval', hword, htri, c, r, q, p56, p45, hc, hr, hqS, hqA', hqB', hp56S, hp56A', hp56B', hp45S, hp45A, by change U ∈ _; rw [hM]; decide⟩
  · exact h4 ⟨M, S, hval', hword, htri, c, r, q, p56, p45, hc, hr, hqS, hqA', hqB', hp56S, hp56A', hp56B', hp45S, hp45A, by change U ∈ _; rw [hM]; decide⟩
  · exact h4 ⟨M, S, hval', hword, htri, c, r, q, p56, p45, hc, hr, hqS, hqA', hqB', hp56S, hp56A', hp56B', hp45S, hp45A, by change U ∈ _; rw [hM]; decide⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
