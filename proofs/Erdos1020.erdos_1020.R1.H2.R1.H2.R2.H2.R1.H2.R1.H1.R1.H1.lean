import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Exact small crossover case k = 3 for Erdos 1020

We prove `OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1`:
for `k = 3`, the first crossover parameters force `t = 10`, `B.card = 8`, `t - B.card = 2`,
pair count `10 ≤ |G_2|`, and target `2 * |G_2| + |G_3| ≤ 64`.

Transporting `G` along the unique order isomorphism `Fin 8 ≃o B` yields a shifted,
upward-closed 2/3-uniform hypergraph `H` on `Fin 8` with no 3-matching and at least 10 pairs.
Every shifted 2-graph on `Fin 8` belongs to the 128-leaf binary classification tree
`enumShifted 0 7`. For each leaf with at least 10 pairs, either the pairs together with their
upward-closed triples already contain a 3-matching, or else the pairs plus all triples that do
not complete a 3-matching with two forced edges satisfy `2 * |H_2| + |allowed_3| ≤ 64`
(indeed at most 62 across all 8 surviving pair profiles).
-/

namespace OMA.P_Erdos1020_k3

open Finset FinsetFamily

/-- Encode a vertex subset of `Fin 8` as an 8-bit mask. -/
private def maskOfList (e : Finset (Fin 8)) : List (Fin 8) → ℕ
  | [] => 0
  | x :: xs => (if x ∈ e then 1 <<< x.val else 0) ||| maskOfList e xs

private def maskOfFinset (e : Finset (Fin 8)) : ℕ :=
  maskOfList e (List.finRange 8)

private def pairMask (a b : ℕ) : ℕ :=
  (1 <<< a) ||| (1 <<< b)

private def tripleMask (a b c : ℕ) : ℕ :=
  (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

private lemma testBit_maskOfList (e : Finset (Fin 8)) (L : List (Fin 8)) (k : ℕ) :
    (maskOfList e L).testBit k = true ↔ ∃ x ∈ L, x ∈ e ∧ x.val = k := by
  induction L with
  | nil => simp [maskOfList]
  | cons a xs ih =>
    simp only [maskOfList, Nat.testBit_lor, Bool.or_eq_true_iff, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨x, hx, hxe, hxk⟩)
      · split_ifs at h with ha
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq,
            Nat.testBit_one_eq_true_iff_self_eq_zero] at h
          exact ⟨a, Or.inl rfl, ha, by omega⟩
        · simp at h
      · exact ⟨x, Or.inr hx, hxe, hxk⟩
    · rintro ⟨x, rfl | hx, hxe, hxk⟩
      · left
        rw [if_pos hxe, hxk]
        simp [Nat.testBit_shiftLeft]
      · right
        exact ⟨x, hx, hxe, hxk⟩

private lemma testBit_maskOfFinset (e : Finset (Fin 8)) (k : ℕ) :
    (maskOfFinset e).testBit k = true ↔ ∃ hk : k < 8, (⟨k, hk⟩ : Fin 8) ∈ e := by
  rw [maskOfFinset, testBit_maskOfList]
  constructor
  · rintro ⟨x, _, hxe, rfl⟩
    exact ⟨x.isLt, hxe⟩
  · rintro ⟨hk, hmem⟩
    exact ⟨⟨k, hk⟩, List.mem_finRange _, hmem, rfl⟩

private lemma pairMask_eq (a b : Fin 8) (hab : a ≠ b) :
    maskOfFinset ({a, b} : Finset (Fin 8)) = pairMask a.val b.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, testBit_maskOfFinset]
  simp only [pairMask, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true_iff,
    Bool.and_eq_true_iff, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, rfl | rfl⟩
    · left; exact ⟨le_rfl, Nat.sub_self _⟩
    · right; exact ⟨le_rfl, Nat.sub_self _⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hk : k = a.val := by omega
      subst hk
      exact ⟨a.isLt, Or.inl rfl⟩
    · have hk : k = b.val := by omega
      subst hk
      exact ⟨b.isLt, Or.inr rfl⟩

private lemma tripleMask_eq (a b c : Fin 8) :
    maskOfFinset ({a, b, c} : Finset (Fin 8)) = tripleMask a.val b.val c.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Bool.eq_iff_iff, testBit_maskOfFinset]
  simp only [tripleMask, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true_iff,
    Bool.and_eq_true_iff, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, rfl | rfl | rfl⟩
    · left; left; exact ⟨le_rfl, Nat.sub_self _⟩
    · left; right; exact ⟨le_rfl, Nat.sub_self _⟩
    · right; exact ⟨le_rfl, Nat.sub_self _⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · have hk : k = a.val := by omega
      subst hk
      exact ⟨a.isLt, Or.inl rfl⟩
    · have hk : k = b.val := by omega
      subst hk
      exact ⟨b.isLt, Or.inr (Or.inl rfl)⟩
    · have hk : k = c.val := by omega
      subst hk
      exact ⟨c.isLt, Or.inr (Or.inr rfl)⟩

private lemma disjoint_of_land_eq_zero {e₁ e₂ : Finset (Fin 8)}
    (h : (maskOfFinset e₁ &&& maskOfFinset e₂) = 0) : Disjoint e₁ e₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h0 := congrArg (fun n => n.testBit x.val) h
  rw [Nat.testBit_land, Nat.zero_testBit] at h0
  have h1 : (maskOfFinset e₁).testBit x.val = true := (testBit_maskOfFinset e₁ x.val).mpr ⟨x.isLt, hx₁⟩
  have h2 : (maskOfFinset e₂).testBit x.val = true := (testBit_maskOfFinset e₂ x.val).mpr ⟨x.isLt, hx₂⟩
  rw [h1, h2] at h0
  exact Bool.noConfusion h0

/-- Build the list of pairs `(i, j)` with `i < j ≤ r` (as `Nat × Nat`). -/
private def rowPairs (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 =>
    if i < r + 1 then (i, r + 1) :: rowPairs i r else []

private lemma mem_rowPairs {i r a b : ℕ} :
    (a, b) ∈ rowPairs i r ↔ a = i ∧ i < b ∧ b ≤ r := by
  induction r with
  | zero =>
    simp only [rowPairs, List.not_mem_nil, false_iff]
    omega
  | succ r ih =>
    unfold rowPairs
    split_ifs with h
    · simp only [List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩) <;> omega
      · rintro ⟨rfl, h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, h1, by omega⟩
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨_, h1, h2⟩
      omega

/-- Enumerate all `2^(r - i)` shifted 2-graphs on `{i, ..., r}`. -/
private def enumShifted : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _, _ => [[]]
  | fuel + 1, i, r =>
    if r ≤ i then [[]]
    else
      enumShifted fuel i (r - 1) ++
      (enumShifted fuel (i + 1) r).map (fun E => rowPairs i r ++ E)

private lemma enumShifted_complete (H : Finset (Finset (Fin 8)))
    (hshift : ∀ e ∈ H, ∀ i j : Fin 8, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ H) :
    ∀ fuel i r : ℕ, r < 8 → r - i ≤ fuel →
      (∀ a b : Fin 8, i ≤ a.val → a < b → ({a, b} : Finset (Fin 8)) ∈ H → b.val ≤ r) →
      ∃ E ∈ enumShifted fuel i r,
        (∀ p ∈ E, i ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ r) ∧
        (∀ a b : Fin 8, i ≤ a.val → a < b → (({a, b} : Finset (Fin 8)) ∈ H ↔ (a.val, b.val) ∈ E)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i r hr hle hbound
    refine ⟨[], by simp [enumShifted], by simp, ?_⟩
    intro a b ha hab
    simp only [List.not_mem_nil, iff_false]
    intro hmem
    have hb := hbound a b ha hab hmem
    have : a.val < b.val := hab
    omega
  | succ fuel ih =>
    intro i r hr hle hbound
    unfold enumShifted
    split_ifs with hri
    · refine ⟨[], by simp, by simp, ?_⟩
      intro a b ha hab
      simp only [List.not_mem_nil, iff_false]
      intro hmem
      have hb := hbound a b ha hab hmem
      have : a.val < b.val := hab
      omega
    · have hir : i < r := by omega
      have hi8 : i < 8 := by omega
      let fi : Fin 8 := ⟨i, hi8⟩
      let fr : Fin 8 := ⟨r, hr⟩
      by_cases hir_mem : ({fi, fr} : Finset (Fin 8)) ∈ H
      · have hnext : ∀ a b : Fin 8, i + 1 ≤ a.val → a < b →
            ({a, b} : Finset (Fin 8)) ∈ H → b.val ≤ r :=
          fun a b ha hab hm => hbound a b (by omega) hab hm
        obtain ⟨E, hE_mem, hE_rng, hE_iff⟩ := ih (i + 1) r hr (by omega) hnext
        refine ⟨rowPairs i r ++ E, List.mem_append_right _ (List.mem_map.mpr ⟨E, hE_mem, rfl⟩), ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · obtain ⟨rfl, hlt, hle'⟩ := mem_rowPairs.mp h1
            exact ⟨le_rfl, hlt, hle'⟩
          · obtain ⟨h1, h2, h3⟩ := hE_rng p h2
            exact ⟨by omega, h2, h3⟩
        · intro a b ha hab
          rcases eq_or_lt_of_le ha with hia | hia
          · have hfa : a = fi := Fin.ext hia.symm
            subst hfa
            have hbi : i < b.val := hab
            rw [List.mem_append, mem_rowPairs]
            constructor
            · intro hmem
              left
              exact ⟨rfl, hbi, hbound fi b le_rfl hab hmem⟩
            · rintro (⟨_, _, hbr⟩ | hInE)
              · rcases eq_or_lt_of_le hbr with hEq | hlt
                · have hfb : b = fr := Fin.ext hEq
                  subst hfb
                  exact hir_mem
                · have hsh := hshift {fi, fr} hir_mem b fr hlt
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self fr))
                    (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨Fin.ne_of_gt hab, Fin.ne_of_lt hlt⟩)
                  have heq : insert b (({fi, fr} : Finset (Fin 8)).erase fr) = {fi, b} := by
                    ext x
                    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
                    have hne : fi ≠ fr := Fin.ne_of_lt (by change i < r; omega)
                    constructor
                    · rintro (rfl | ⟨hxr, rfl | rfl⟩)
                      · exact Or.inr rfl
                      · exact Or.inl rfl
                      · exact (hxr rfl).elim
                    · rintro (rfl | rfl)
                      · exact Or.inr ⟨hne, Or.inl rfl⟩
                      · exact Or.inl rfl
                  rwa [heq] at hsh
              · exfalso
                have := (hE_rng _ hInE).1
                change i + 1 ≤ i at this
                omega
          · rw [List.mem_append, mem_rowPairs]
            have hne : a.val ≠ i := by omega
            simp only [hne, false_and, false_or]
            exact hE_iff a b (by omega) hab
      · have hbound' : ∀ a b : Fin 8, i ≤ a.val → a < b →
            ({a, b} : Finset (Fin 8)) ∈ H → b.val ≤ r - 1 := by
          intro a b ha hab hmem
          have hbr := hbound a b ha hab hmem
          rcases eq_or_lt_of_le hbr with hEq | hlt
          · exfalso
            have hfb : b = fr := Fin.ext hEq
            subst hfb
            rcases eq_or_lt_of_le ha with hia | hia
            · exact hir_mem (by rwa [show fi = a from Fin.ext hia])
            · have hia' : fi < a := hia
              have hsh := hshift {a, fr} hmem fi a hia'
                (Finset.mem_insert_self a _)
                (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨Fin.ne_of_lt hia', Fin.ne_of_lt (by change i < r; omega)⟩)
              have heq : insert fi (({a, fr} : Finset (Fin 8)).erase a) = {fi, fr} := by
                ext x
                simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
                have hne : fr ≠ a := Fin.ne_of_gt hab
                constructor
                · rintro (rfl | ⟨hxa, rfl | rfl⟩)
                  · exact Or.inl rfl
                  · exact (hxa rfl).elim
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hne, Or.inr rfl⟩
              exact hir_mem (heq ▸ hsh)
          · omega
        obtain ⟨E, hE_mem, hE_rng, hE_iff⟩ := ih i (r - 1) (by omega) (by omega) hbound'
        refine ⟨E, List.mem_append_left _ hE_mem, ?_, hE_iff⟩
        intro p hp
        obtain ⟨h1, h2, h3⟩ := hE_rng p hp
        exact ⟨h1, h2, by omega⟩

private def allTriples8 : List (ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun a =>
    (List.range 8).flatMap fun b =>
      if a < b then
        (List.range 8).flatMap fun c =>
          if b < c then [(a, b, c)] else []
      else []

private lemma mem_allTriples8 {a b c : ℕ} :
    (a, b, c) ∈ allTriples8 ↔ a < b ∧ b < c ∧ c < 8 := by
  simp only [allTriples8, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    split_ifs at h with hab
    · simp only [List.mem_flatMap, List.mem_range] at h
      obtain ⟨c', hc', h'⟩ := h
      split_ifs at h' with hbc
      · simp only [List.mem_singleton, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl⟩ := h'
        exact ⟨hab, hbc, hc'⟩
      · simp at h'
    · simp at h
  · rintro ⟨hab, hbc, hc8⟩
    refine ⟨a, by omega, b, by omega, ?_⟩
    rw [if_pos hab]
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨c, hc8, ?_⟩
    rw [if_pos hbc]
    simp

private def containsPair (E : List (ℕ × ℕ)) (a b c : ℕ) : Bool :=
  E.any fun p => (p.1 == a && p.2 == b) || (p.1 == a && p.2 == c) || (p.1 == b && p.2 == c)

private def forcedMasks (E : List (ℕ × ℕ)) : List ℕ :=
  E.map (fun p => pairMask p.1 p.2) ++
  (allTriples8.filter (fun t => containsPair E t.1 t.2.1 t.2.2)).map
    (fun t => tripleMask t.1 t.2.1 t.2.2)

private def hasDisjointPair (ms : List ℕ) (t : ℕ) : Bool :=
  ms.any fun m1 =>
    (m1 &&& t == 0) &&
    ms.any fun m2 => (m2 &&& t == 0) && (m1 &&& m2 == 0)

private def hasDisjointTriple (ms : List ℕ) : Bool :=
  ms.any fun m1 => hasDisjointPair ms m1

private def checkProfile (E : List (ℕ × ℕ)) : Bool :=
  if E.length < 10 then true
  else
    let ms := forcedMasks E
    if hasDisjointTriple ms then true
    else
      let allowed := (allTriples8.filter fun t =>
        !(hasDisjointPair ms (tripleMask t.1 t.2.1 t.2.2))).length
      2 * E.length + allowed ≤ 64

private theorem all_profiles_ok : (enumShifted 7 0 7).all checkProfile = true := by
  decide +kernel

private lemma mask_in_forcedMasks_mem_H (H : Finset (Finset (Fin 8)))
    (hup : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H)
    (E : List (ℕ × ℕ))
    (hE_rng : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < 8)
    (hE_mem : ∀ a b : Fin 8, a < b → (a.val, b.val) ∈ E → ({a, b} : Finset (Fin 8)) ∈ H)
    {m : ℕ} (hm : m ∈ forcedMasks E) :
    ∃ e ∈ H, (e.card = 2 ∨ e.card = 3) ∧ maskOfFinset e = m := by
  simp only [forcedMasks, List.mem_append, List.mem_map, List.mem_filter] at hm
  rcases hm with ⟨⟨a, b⟩, hp, rfl⟩ | ⟨⟨a, b, c⟩, ⟨ht, hcp⟩, rfl⟩
  · obtain ⟨hab, hb8⟩ := hE_rng (a, b) hp
    let fa : Fin 8 := ⟨a, by omega⟩
    let fb : Fin 8 := ⟨b, hb8⟩
    have hlt : fa < fb := hab
    have hne : fa ≠ fb := Fin.ne_of_lt hlt
    refine ⟨{fa, fb}, hE_mem fa fb hlt hp, Or.inl (Finset.card_pair hne), pairMask_eq fa fb hne⟩
  · obtain ⟨hab, hbc, hc8⟩ := mem_allTriples8.mp ht
    let fa : Fin 8 := ⟨a, by omega⟩
    let fb : Fin 8 := ⟨b, by omega⟩
    let fc : Fin 8 := ⟨c, hc8⟩
    have hlt_ab : fa < fb := hab
    have hlt_bc : fb < fc := hbc
    have hlt_ac : fa < fc := lt_trans hlt_ab hlt_bc
    have hne_ab : fa ≠ fb := Fin.ne_of_lt hlt_ab
    have hne_ac : fa ≠ fc := Fin.ne_of_lt hlt_ac
    have hne_bc : fb ≠ fc := Fin.ne_of_lt hlt_bc
    have hcard3 : ({fa, fb, fc} : Finset (Fin 8)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne_bc]
      simp [hne_ab, hne_ac]
    simp only [containsPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcp
    obtain ⟨⟨x, y⟩, hxy, hmatch⟩ := hcp
    have htr_mem : ({fa, fb, fc} : Finset (Fin 8)) ∈ H := by
      rcases hmatch with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · have hp2 := hE_mem fa fb hlt_ab hxy
        have h3 := hup {fa, fb} hp2 (by rw [Finset.card_pair hne_ab]; omega) fc
          (by simp [hne_ac.symm, hne_bc.symm])
        have heq : insert fc ({fa, fb} : Finset (Fin 8)) = {fa, fb, fc} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rwa [heq] at h3
      · have hp2 := hE_mem fa fc hlt_ac hxy
        have h3 := hup {fa, fc} hp2 (by rw [Finset.card_pair hne_ac]; omega) fb
          (by simp [hne_ab.symm, hne_bc])
        have heq : insert fb ({fa, fc} : Finset (Fin 8)) = {fa, fb, fc} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rwa [heq] at h3
      · have hp2 := hE_mem fb fc hlt_bc hxy
        have h3 := hup {fb, fc} hp2 (by rw [Finset.card_pair hne_bc]; omega) fa
          (by simp [hne_ab, hne_ac])
        exact h3
    exact ⟨{fa, fb, fc}, htr_mem, Or.inr hcard3, tripleMask_eq fa fb fc⟩

private lemma no_disjoint_pair_of_no_matching (H : Finset (Finset (Fin 8)))
    (hup : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H)
    (hno : ¬ ∃ e₁ e₂ e₃ : Finset (Fin 8), e₁ ∈ H ∧ e₂ ∈ H ∧ e₃ ∈ H ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃)
    (E : List (ℕ × ℕ))
    (hE_rng : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < 8)
    (hE_mem : ∀ a b : Fin 8, a < b → (a.val, b.val) ∈ E → ({a, b} : Finset (Fin 8)) ∈ H)
    {e : Finset (Fin 8)} (he : e ∈ H) :
    hasDisjointPair (forcedMasks E) (maskOfFinset e) = false := by
  cases h : hasDisjointPair (forcedMasks E) (maskOfFinset e)
  · rfl
  · exfalso
    simp only [hasDisjointPair, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨m1, hm1, hd1, m2, hm2, hd2, hd12⟩ := h
    obtain ⟨e1, he1, _, rfl⟩ := mask_in_forcedMasks_mem_H H hup E hE_rng hE_mem hm1
    obtain ⟨e2, he2, _, rfl⟩ := mask_in_forcedMasks_mem_H H hup E hE_rng hE_mem hm2
    exact hno ⟨e, e1, e2, he, he1, he2,
      (disjoint_of_land_eq_zero hd1).symm,
      (disjoint_of_land_eq_zero hd2).symm,
      disjoint_of_land_eq_zero hd12⟩

private lemma no_disjoint_triple_of_no_matching (H : Finset (Finset (Fin 8)))
    (hup : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H)
    (hno : ¬ ∃ e₁ e₂ e₃ : Finset (Fin 8), e₁ ∈ H ∧ e₂ ∈ H ∧ e₃ ∈ H ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃)
    (E : List (ℕ × ℕ))
    (hE_rng : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < 8)
    (hE_mem : ∀ a b : Fin 8, a < b → (a.val, b.val) ∈ E → ({a, b} : Finset (Fin 8)) ∈ H) :
    hasDisjointTriple (forcedMasks E) = false := by
  cases h : hasDisjointTriple (forcedMasks E)
  · rfl
  · exfalso
    simp only [hasDisjointTriple, List.any_eq_true] at h
    obtain ⟨m1, hm1, hdp⟩ := h
    obtain ⟨e1, he1, _, rfl⟩ := mask_in_forcedMasks_mem_H H hup E hE_rng hE_mem hm1
    have hf := no_disjoint_pair_of_no_matching H hup hno E hE_rng hE_mem he1
    rw [hf] at hdp
    exact Bool.noConfusion hdp

private lemma fin8_bound (H : Finset (Finset (Fin 8)))
    (hshift : ∀ e ∈ H, ∀ i j : Fin 8, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ H)
    (hup : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H)
    (hno : ¬ ∃ e₁ e₂ e₃ : Finset (Fin 8), e₁ ∈ H ∧ e₂ ∈ H ∧ e₃ ∈ H ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃)
    (hmass : 10 ≤ (H.filter fun e => e.card = 2).card) :
    2 * (H.filter fun e => e.card = 2).card + (H.filter fun e => e.card = 3).card ≤ 64 := by
  classical
  obtain ⟨E, hE_enum, hE_rng0, hE_iff⟩ := enumShifted_complete H hshift 7 0 7 (by omega) (by omega)
    (fun _ b _ _ _ => Nat.lt_succ_iff.mp b.isLt)
  have hE_rng : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < 8 := fun p hp =>
    let ⟨_, h1, h2⟩ := hE_rng0 p hp
    ⟨h1, by omega⟩
  have hE_nodup : E.Nodup := by
    have hsub : ∀ fuel i r : ℕ, ∀ L ∈ enumShifted fuel i r, L.Nodup ∧ (∀ p ∈ L, i ≤ p.1) := by
      intro fuel
      induction fuel with
      | zero => intro i r L hL; simp [enumShifted] at hL; subst hL; simp
      | succ fuel ih =>
        intro i r L hL
        unfold enumShifted at hL
        split_ifs at hL with hri
        · simp at hL; subst hL; simp
        · rcases List.mem_append.mp hL with h1 | h2
          · exact ih i (r - 1) L h1
          · obtain ⟨L', hL', rfl⟩ := List.mem_map.mp h2
            obtain ⟨hn, hge⟩ := ih (i + 1) r L' hL'
            have hrp_nd : ∀ k, (rowPairs i k).Nodup := by
              intro k
              induction k with
              | zero => simp [rowPairs]
              | succ k ihk =>
                unfold rowPairs
                split_ifs with hik
                · rw [List.nodup_cons]
                  refine ⟨fun hm => ?_, ihk⟩
                  have := (mem_rowPairs.mp hm).2.2
                  omega
                · simp
            refine ⟨List.nodup_append.mpr ⟨hrp_nd r, hn, fun p hp q hq hEq => ?_⟩, ?_⟩
            · subst hEq
              have hpi := (mem_rowPairs.mp hp).1
              have hqi := hge p hq
              omega
            · intro p hp
              rcases List.mem_append.mp hp with h1 | h2
              · rw [(mem_rowPairs.mp h1).1]
              · have := hge p h2; omega
    exact (hsub 7 0 7 E hE_enum).1
  -- Bijection between E.toFinset and H.filter (card = 2)
  have hcard2 : (H.filter fun e => e.card = 2).card = E.length := by
    rw [← List.toFinset_card_of_nodup hE_nodup]
    symm
    refine Finset.card_bij
      (fun p (hp : p ∈ E.toFinset) =>
        let h := hE_rng p (List.mem_toFinset.mp hp)
        ({⟨p.1, by omega⟩, ⟨p.2, h.2⟩} : Finset (Fin 8))) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      have hpE : (a, b) ∈ E := List.mem_toFinset.mp hp
      have hr := hE_rng (a, b) hpE
      let fa : Fin 8 := ⟨a, by omega⟩
      let fb : Fin 8 := ⟨b, hr.2⟩
      have hlt : fa < fb := hr.1
      exact Finset.mem_filter.mpr
        ⟨(hE_iff fa fb (Nat.zero_le _) hlt).mpr hpE, Finset.card_pair (Fin.ne_of_lt hlt)⟩
    · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 heq
      have hr1 := hE_rng (a1, b1) (List.mem_toFinset.mp hp1)
      have hr2 := hE_rng (a2, b2) (List.mem_toFinset.mp hp2)
      have hmem1 : (⟨a1, by omega⟩ : Fin 8) ∈ ({⟨a2, by omega⟩, ⟨b2, hr2.2⟩} : Finset (Fin 8)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hmem2 : (⟨b1, hr1.2⟩ : Fin 8) ∈ ({⟨a2, by omega⟩, ⟨b2, hr2.2⟩} : Finset (Fin 8)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at hmem1 hmem2
      rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl <;> (try rfl) <;> omega
    · intro e he
      obtain ⟨heH, hce⟩ := Finset.mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hce
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a.val, b.val), List.mem_toFinset.mpr ((hE_iff a b (Nat.zero_le _) hlt).mp heH), ?_⟩
        ext x; simp [Fin.ext_iff]
      · have hba : ({b, a} : Finset (Fin 8)) ∈ H := by rwa [Finset.pair_comm]
        refine ⟨(b.val, a.val), List.mem_toFinset.mpr ((hE_iff b a (Nat.zero_le _) hgt).mp hba), ?_⟩
        ext x; simp [Fin.ext_iff, or_comm]
  -- Upper bound on H.filter (card = 3) via allowed triples
  let allowedList := allTriples8.filter fun t =>
    !(hasDisjointPair (forcedMasks E) (tripleMask t.1 t.2.1 t.2.2))
  let tripleOfNat : (ℕ × ℕ × ℕ) → Finset (Fin 8) := fun t =>
    if h : t.1 < 8 ∧ t.2.1 < 8 ∧ t.2.2 < 8 then
      {⟨t.1, h.1⟩, ⟨t.2.1, h.2.1⟩, ⟨t.2.2, h.2.2⟩}
    else ∅
  have hsub3 : (H.filter fun e => e.card = 3) ⊆ (allowedList.map tripleOfNat).toFinset := by
    intro e he
    obtain ⟨heH, hce⟩ := Finset.mem_filter.mp he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hce
    have hsort3 : ∃ x y z : Fin 8, x < y ∧ y < z ∧
        ({a, b, c} : Finset (Fin 8)) = {x, y, z} := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨a, b, c, h1, h3, rfl⟩
      · exact ⟨a, c, b, h2, h3, by ext w; simp [or_comm]⟩
      · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
      · exact ⟨c, a, b, h2, h1, by ext w; simp [or_comm, or_left_comm]⟩
      · exact ⟨b, a, c, h1, h2, by ext w; simp [or_left_comm]⟩
      · exact absurd (lt_trans h1 h2) (not_lt_of_gt h3)
      · exact ⟨b, c, a, h3, h2, by ext w; simp [or_comm, or_left_comm]⟩
      · exact ⟨c, b, a, h3, h1, by ext w; simp [or_comm, or_left_comm]⟩
    obtain ⟨x, y, z, hxy, hyz, heq⟩ := hsort3
    have hno_dp := no_disjoint_pair_of_no_matching H hup hno E hE_rng
      (fun u v huv hp => (hE_iff u v (Nat.zero_le _) huv).mpr hp) heH
    rw [heq, tripleMask_eq] at hno_dp
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(x.val, y.val, z.val), ?_, ?_⟩
    · simp only [allowedList, List.mem_filter, mem_allTriples8, hno_dp, Bool.not_false, and_true]
      exact ⟨hxy, hyz, z.isLt⟩
    · simp only [tripleOfNat, x.isLt, y.isLt, z.isLt, and_self, ↓reduceDIte]
      exact heq.symm
  have hcard3 : (H.filter fun e => e.card = 3).card ≤ allowedList.length := by
    calc (H.filter fun e => e.card = 3).card
        ≤ (allowedList.map tripleOfNat).toFinset.card := Finset.card_le_card hsub3
      _ ≤ (allowedList.map tripleOfNat).length := List.toFinset_card_le _
      _ = allowedList.length := List.length_map _
  -- Invoke the kernel-certified profile check on E
  have hchk := List.all_eq_true.mp all_profiles_ok E hE_enum
  have hlen10 : ¬ E.length < 10 := by omega
  have hnodt := no_disjoint_triple_of_no_matching H hup hno E hE_rng
    (fun a b hab hp => (hE_iff a b (Nat.zero_le _) hab).mpr hp)
  simp only [checkProfile, hlen10, ↓reduceIte, hnodt, Bool.false_eq_true, decide_eq_true_eq] at hchk
  change 2 * E.length + allowedList.length ≤ 64 at hchk
  omega

end OMA.P_Erdos1020_k3

theorem OMA.solution :
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro N t htlo htup hcross hfirst B G hB hsize hshift hup hno hmass
  have ht : t = 10 := by
    have h9 : t ≠ 9 := by
      intro h
      subst h
      norm_num [Nat.choose] at hcross
    omega
  subst ht
  have hB8 : B.card = 8 := hB
  rw [hB8] at hmass ⊢
  have hmass10 : 10 ≤ (G.filter fun e => e.card = 2).card := by
    norm_num [Nat.choose] at hmass
    omega
  -- Order isomorphism Fin 8 ≃o B
  let φ : Fin 8 ≃o B := B.orderIsoOfFin hB8
  let f : Fin 8 ↪ Fin N := ⟨fun x => (φ x).val, fun x y hxy =>
    φ.injective (Subtype.ext hxy)⟩
  have hf_strict : StrictMono f := fun x y hxy => φ.strictMono hxy
  have hf_mem : ∀ x : Fin 8, f x ∈ B := fun x => (φ x).property
  have hf_surj : ∀ v ∈ B, ∃ x : Fin 8, f x = v := fun v hv =>
    ⟨φ.symm ⟨v, hv⟩, by change (φ (φ.symm ⟨v, hv⟩)).val = v; simp⟩
  let H : Finset (Finset (Fin 8)) := Finset.univ.filter fun e => e.map f ∈ G
  have hmemH : ∀ e : Finset (Fin 8), e ∈ H ↔ e.map f ∈ G := by
    intro e; simp [H]
  have hpre : ∀ e ∈ G, ∃ e' : Finset (Fin 8), e'.map f = e := by
    intro e he
    have hsub := (hsize e he).1
    refine ⟨Finset.univ.filter fun x => f x ∈ e, ?_⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hv
      obtain ⟨x, rfl⟩ := hf_surj v (hsub hv)
      exact ⟨x, hv, rfl⟩
  have hcard_eq : ∀ k : ℕ, (H.filter fun e => e.card = k).card =
      (G.filter fun e => e.card = k).card := by
    intro k
    refine Finset.card_bij (fun e _ => e.map f) ?_ ?_ ?_
    · intro e he
      obtain ⟨heH, hck⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(hmemH e).mp heH, by rw [Finset.card_map, hck]⟩
    · intro e₁ _ e₂ _ heq
      exact Finset.map_injective f heq
    · intro e he
      obtain ⟨heG, hck⟩ := Finset.mem_filter.mp he
      obtain ⟨e', rfl⟩ := hpre e heG
      exact ⟨e', Finset.mem_filter.mpr ⟨(hmemH e').mpr heG, by rwa [Finset.card_map] at hck⟩, rfl⟩
  have hH_shift : ∀ e ∈ H, ∀ i j : Fin 8, i < j → j ∈ e → i ∉ e → insert i (e.erase j) ∈ H := by
    intro e he i j hij hj hi
    rw [hmemH] at he ⊢
    have hsh := hshift (e.map f) he (f i) (f j) (hf_mem i) (hf_strict hij)
      (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      (fun h => hi (let ⟨x, hx, hfx⟩ := Finset.mem_map.mp h; (f.injective hfx) ▸ hx))
    have heq : (insert i (e.erase j)).map f = insert (f i) ((e.map f).erase (f j)) := by
      ext v
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨x, rfl | ⟨hxj, hxe⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hxj (f.injective h), ⟨x, hxe, rfl⟩⟩
      · rintro (rfl | ⟨hvj, x, hxe, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr ⟨fun h => hvj (congrArg f h), hxe⟩, rfl⟩
    rwa [heq]
  have hH_up : ∀ e ∈ H, e.card < 3 → ∀ i : Fin 8, i ∉ e → insert i e ∈ H := by
    intro e he hlt i hi
    rw [hmemH] at he ⊢
    have hu := hup (e.map f) he (by rwa [Finset.card_map]) (f i) (hf_mem i)
      (fun h => hi (let ⟨x, hx, hfx⟩ := Finset.mem_map.mp h; (f.injective hfx) ▸ hx))
    rwa [Finset.map_insert]
  have hH_no : ¬ ∃ e₁ e₂ e₃ : Finset (Fin 8), e₁ ∈ H ∧ e₂ ∈ H ∧ e₃ ∈ H ∧
      Disjoint e₁ e₂ ∧ Disjoint e₁ e₃ ∧ Disjoint e₂ e₃ := by
    rintro ⟨e₁, e₂, e₃, h1, h2, h3, d12, d13, d23⟩
    apply hno
    have hm1 : e₁.map f ∈ G := (hmemH e₁).mp h1
    have hm2 : e₂.map f ∈ G := (hmemH e₂).mp h2
    have hm3 : e₃.map f ∈ G := (hmemH e₃).mp h3
    have hdm : ∀ {s t : Finset (Fin 8)}, Disjoint s t → Disjoint (s.map f) (t.map f) := by
      intro s t hst
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv1
      obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hv2
      exact Finset.disjoint_left.mp hst hx ((f.injective hxy) ▸ hy)
    have hd12 : Disjoint (e₁.map f) (e₂.map f) := hdm d12
    have hd13 : Disjoint (e₁.map f) (e₃.map f) := hdm d13
    have hd23 : Disjoint (e₂.map f) (e₃.map f) := hdm d23
    have hne1 : (e₁.map f).Nonempty := Finset.card_pos.mp (by have := (hsize _ hm1).2.1; omega)
    have hne2 : (e₂.map f).Nonempty := Finset.card_pos.mp (by have := (hsize _ hm2).2.1; omega)
    have hne12 : e₁.map f ≠ e₂.map f := fun h => by
      rw [h] at hd12; exact hne2.ne_empty (Disjoint.eq_bot_of_self hd12)
    have hne13 : e₁.map f ≠ e₃.map f := fun h => by
      rw [h] at hd13; exact hne1.ne_empty (Disjoint.eq_bot_of_self (h ▸ hd13))
    have hne23 : e₂.map f ≠ e₃.map f := fun h => by
      rw [h] at hd23; exact hne2.ne_empty (Disjoint.eq_bot_of_self (h ▸ hd23))
    refine ⟨{e₁.map f, e₂.map f, e₃.map f}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
      simp [hne12, hne13]
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hd12
      · exact hd13
      · exact hd12.symm
      · exact (hxy rfl).elim
      · exact hd23
      · exact hd13.symm
      · exact hd23.symm
      · exact (hxy rfl).elim
  have hbound := OMA.P_Erdos1020_k3.fin8_bound H hH_shift hH_up hH_no (by rw [hcard_eq 2]; exact hmass10)
  rw [hcard_eq 2, hcard_eq 3] at hbound
  have hsum : (∑ edge ∈ G, (10 - 8).choose (3 - edge.card)) =
      2 * (G.filter fun e => e.card = 2).card + (G.filter fun e => e.card = 3).card := by
    have hpart : G = (G.filter fun e => e.card = 2) ∪ (G.filter fun e => e.card = 3) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        have hc := (hsize e he).2
        have : e.card = 2 ∨ e.card = 3 := by omega
        rcases this with h2 | h3
        · exact Or.inl ⟨he, h2⟩
        · exact Or.inr ⟨he, h3⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hdisj : Disjoint (G.filter fun e => e.card = 2) (G.filter fun e => e.card = 3) := by
      rw [Finset.disjoint_left]
      intro e h2 h3
      have := (Finset.mem_filter.mp h2).2
      have := (Finset.mem_filter.mp h3).2
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have s2 : (∑ edge ∈ G.filter (fun e => e.card = 2), (10 - 8).choose (3 - edge.card)) =
        2 * (G.filter fun e => e.card = 2).card := by
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]]
      simp [Nat.mul_comm]
    have s3 : (∑ edge ∈ G.filter (fun e => e.card = 3), (10 - 8).choose (3 - edge.card)) =
        (G.filter fun e => e.card = 3).card := by
      rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]]
      simp
    rw [s2, s3]
  rw [hsum]
  have hrhs : (10 : ℕ).choose 3 - (10 - (3 - 1)).choose 3 = 64 := by decide
  omega
