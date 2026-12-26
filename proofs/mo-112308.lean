import OMAStatements.S_mo_112308
import Mathlib

open OMA.S_mo_112308 MvPolynomial

/-! ### Part 1: YoungDiag n ≃ Nat.Partition n -/

private lemma finset_downward_eq_range (T : Finset ℕ)
    (hdown : ∀ b b' : ℕ, b ∈ T → b' ≤ b → b' ∈ T) :
    T = Finset.range T.card := by
  ext k
  rw [Finset.mem_range]
  constructor
  · intro hk
    have hsub : Finset.range (k + 1) ⊆ T := by
      intro x hx
      rw [Finset.mem_range] at hx
      exact hdown k x hk (by omega)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hk
    by_contra hnk
    have hsub : T ⊆ Finset.range k := by
      intro x hx
      rw [Finset.mem_range]
      by_contra hge
      exact hnk (hdown x k hx (by omega))
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega

private def colLen (S : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (S.filter (fun p => p.1 = i)).card

private lemma mem_iff_lt_colLen {S : Finset (ℕ × ℕ)}
    (hdown : ∀ a b a' b' : ℕ, (a, b) ∈ S → a' ≤ a → b' ≤ b → (a', b') ∈ S)
    (i j : ℕ) : (i, j) ∈ S ↔ j < colLen S i := by
  let T : Finset ℕ := (S.filter (fun p => p.1 = i)).image Prod.snd
  have hTcard : T.card = colLen S i := by
    unfold colLen
    exact Finset.card_image_of_injOn fun p hp q hq heq => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) heq
  have hTdown : ∀ b b' : ℕ, b ∈ T → b' ≤ b → b' ∈ T := by
    intro b b' hb hle
    rw [Finset.mem_image] at hb ⊢
    obtain ⟨⟨a, b0⟩, hmem, rfl⟩ := hb
    rw [Finset.mem_filter] at hmem
    refine ⟨(i, b'), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨hdown a b0 i b' hmem.1 (by omega) hle, rfl⟩
  have hTeq : T = Finset.range (colLen S i) := by
    rw [← hTcard]
    exact finset_downward_eq_range T hTdown
  have hmemT : j ∈ T ↔ (i, j) ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, hmem, rfl⟩
      rw [Finset.mem_filter] at hmem
      rcases hmem with ⟨h1, h2⟩
      dsimp only at h2 ⊢
      rwa [← h2]
    · intro h
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
  rw [← hmemT, hTeq, Finset.mem_range]

private lemma colLen_antitone {S : Finset (ℕ × ℕ)}
    (hdown : ∀ a b a' b' : ℕ, (a, b) ∈ S → a' ≤ a → b' ≤ b → (a', b') ∈ S)
    {i' i : ℕ} (hle : i' ≤ i) : colLen S i ≤ colLen S i' := by
  have hsub : (S.filter (fun p => p.1 = i)).image Prod.snd ⊆
      (S.filter (fun p => p.1 = i')).image Prod.snd := by
    intro j hj
    rw [Finset.mem_image] at hj ⊢
    obtain ⟨⟨a, b⟩, hmem, rfl⟩ := hj
    rw [Finset.mem_filter] at hmem
    exact ⟨(i', b), Finset.mem_filter.mpr ⟨hdown a b i' b hmem.1 (by omega) le_rfl, rfl⟩, rfl⟩
  have hc1 : ((S.filter (fun p => p.1 = i)).image Prod.snd).card = colLen S i :=
    Finset.card_image_of_injOn fun p hp q hq heq => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) heq
  have hc2 : ((S.filter (fun p => p.1 = i')).image Prod.snd).card = colLen S i' :=
    Finset.card_image_of_injOn fun p hp q hq heq => by
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) heq
  rw [← hc1, ← hc2]
  exact Finset.card_le_card hsub

private lemma colLen_pos_iff {S : Finset (ℕ × ℕ)}
    (hdown : ∀ a b a' b' : ℕ, (a, b) ∈ S → a' ≤ a → b' ≤ b → (a', b') ∈ S)
    (i : ℕ) : 0 < colLen S i ↔ i < (S.image Prod.fst).card := by
  have hdownF : ∀ a a' : ℕ, a ∈ S.image Prod.fst → a' ≤ a → a' ∈ S.image Prod.fst := by
    intro a a' ha hle
    rw [Finset.mem_image] at ha ⊢
    obtain ⟨⟨a0, b0⟩, hmem, rfl⟩ := ha
    exact ⟨(a', 0), hdown a0 b0 a' 0 hmem hle (Nat.zero_le _), rfl⟩
  have hrange := finset_downward_eq_range (S.image Prod.fst) hdownF
  conv_rhs => rw [← Finset.mem_range, ← hrange]
  rw [Finset.mem_image]
  constructor
  · intro hpos
    have hmem : (i, 0) ∈ S := (mem_iff_lt_colLen hdown i 0).mpr hpos
    exact ⟨(i, 0), hmem, rfl⟩
  · rintro ⟨⟨a, b⟩, hmem, rfl⟩
    have : (a, 0) ∈ S := hdown a b a 0 hmem le_rfl (Nat.zero_le _)
    have hlt := (mem_iff_lt_colLen hdown a 0).mp this
    exact hlt

private lemma sum_colLen_eq_card {S : Finset (ℕ × ℕ)}
    (hdown : ∀ a b a' b' : ℕ, (a, b) ∈ S → a' ≤ a → b' ≤ b → (a', b') ∈ S) :
    ∑ i ∈ Finset.range (S.image Prod.fst).card, colLen S i = S.card := by
  have hdownF : ∀ a a' : ℕ, a ∈ S.image Prod.fst → a' ≤ a → a' ∈ S.image Prod.fst := by
    intro a a' ha hle
    rw [Finset.mem_image] at ha ⊢
    obtain ⟨⟨a0, b0⟩, hmem, rfl⟩ := ha
    exact ⟨(a', 0), hdown a0 b0 a' 0 hmem hle (Nat.zero_le _), rfl⟩
  rw [← finset_downward_eq_range (S.image Prod.fst) hdownF]
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := S.image Prod.fst)
    (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
  exact h.symm

private def youngToPart (n : ℕ) (Y : YoungDiag n) : Nat.Partition n :=
  { parts := ((List.range (Y.val.image Prod.fst).card).map (colLen Y.val) : Multiset ℕ)
    parts_pos := by
      intro x hx
      rw [Multiset.mem_coe, List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [List.mem_range] at hi
      exact (colLen_pos_iff Y.property.2 i).mpr hi
    parts_sum := by
      rw [Multiset.sum_coe]
      have h : ((List.range (Y.val.image Prod.fst).card).map (colLen Y.val)).sum =
          ∑ i ∈ Finset.range (Y.val.image Prod.fst).card, colLen Y.val i := by
        rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe]
        rfl
      rw [h, sum_colLen_eq_card Y.property.2, Y.property.1] }

private def partToYoung (n : ℕ) (P : Nat.Partition n) : YoungDiag n :=
  let l : List ℕ := P.parts.sort (· ≥ ·)
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range l.length) ×ˢ (Finset.range n)).filter (fun p => p.2 < l.getD p.1 0)
  ⟨S, by
    have hle_n : ∀ i : ℕ, l.getD i 0 ≤ n := by
      intro i
      by_cases hi : i < l.length
      · have hmem : l[i] ∈ l := List.getElem_mem hi
        have hgetD : l.getD i 0 = l[i] := by simp [List.getD, hi]
        rw [hgetD]
        have hmp : l[i] ∈ P.parts := by
          rw [← Multiset.sort_eq P.parts (· ≥ ·), Multiset.mem_coe]
          exact hmem
        have := Multiset.le_sum_of_mem hmp
        rw [P.parts_sum] at this
        exact this
      · simp [List.getD, hi]
    have hcard : S.card = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
      let rowEmb (i : ℕ) : ℕ ↪ (ℕ × ℕ) :=
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
      have h1 : S = (Finset.range l.length).biUnion
          (fun i => (Finset.range (l.getD i 0)).map (rowEmb i)) := by
        ext ⟨i, j⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
          Finset.mem_map, rowEmb]
        constructor
        · rintro ⟨⟨hi, _⟩, hj⟩
          exact ⟨i, hi, j, hj, rfl⟩
        · rintro ⟨i0, hi0, j0, hj0, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨⟨hi0, lt_of_lt_of_le hj0 (hle_n i0)⟩, hj0⟩
      rw [h1, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_map, Finset.card_range]
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpi hpj
        simp only [Finset.mem_map, rowEmb] at hpi hpj
        obtain ⟨_, _, rfl⟩ := hpi
        obtain ⟨_, _, heq⟩ := hpj
        exact hij (Prod.mk.inj heq).1.symm
    rw [hcard]
    have hsum : ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
      have hmap : (List.range l.length).map (fun i => l.getD i 0) = l := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [List.getD, h2]
      calc ∑ i ∈ Finset.range l.length, l.getD i 0
          = ((List.range l.length).map (fun i => l.getD i 0)).sum := by
              rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe]; rfl
        _ = l.sum := by rw [hmap]
    rw [hsum, ← Multiset.sum_coe, Multiset.sort_eq P.parts (· ≥ ·), P.parts_sum], by
    have hpair : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort P.parts (· ≥ ·)
    have hget_anti : ∀ {a' a : ℕ}, a' ≤ a → l.getD a 0 ≤ l.getD a' 0 := by
      intro a' a hle
      by_cases ha : a < l.length
      · have ha' : a' < l.length := by omega
        by_cases heq : a' = a
        · subst heq; exact le_rfl
        · have h := List.pairwise_iff_getElem.mp hpair a' a ha' ha (by omega)
          simpa [List.getD, ha, ha'] using h
      · simp [List.getD, ha]
    intro a b a' b' hmem ha hb
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hanti := hget_anti ha
    omega⟩

private lemma list_sort_ge_eq_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  have h1 : ((l : Multiset ℕ).sort (· ≥ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  exact h1.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    (Multiset.pairwise_sort (l : Multiset ℕ) (· ≥ ·)) hl

private def youngDiagEquivPartition (n : ℕ) : YoungDiag n ≃ Nat.Partition n where
  toFun := youngToPart n
  invFun := partToYoung n
  left_inv Y := by
    apply Subtype.ext
    ext ⟨i, j⟩
    let m := (Y.val.image Prod.fst).card
    let l0 := (List.range m).map (colLen Y.val)
    have hpair0 : l0.Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hlt
      simp only [l0, List.getElem_map, List.getElem_range]
      exact colLen_antitone Y.property.2 (by omega)
    have hsort : (youngToPart n Y).parts.sort (· ≥ ·) = l0 :=
      list_sort_ge_eq_of_pairwise hpair0
    have hlen : l0.length = m := by simp [l0]
    have hmem_part := mem_iff_lt_colLen Y.property.2 i j
    change (i, j) ∈ ((Finset.range ((youngToPart n Y).parts.sort (· ≥ ·)).length) ×ˢ (Finset.range n)).filter
        (fun p => p.2 < ((youngToPart n Y).parts.sort (· ≥ ·)).getD p.1 0) ↔ (i, j) ∈ Y.val
    simp only [hsort, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hlen]
    rw [hmem_part]
    constructor
    · rintro ⟨⟨hi, _⟩, hj⟩
      simpa [l0, List.getD, hi] using hj
    · intro hj
      have hi : i < m := (colLen_pos_iff Y.property.2 i).mp (by omega)
      have hjn : j < n := by
        have hmemS : (i, j) ∈ Y.val := hmem_part.mpr hj
        have hsub : (Finset.range (j + 1)).map ⟨fun k => (i, k), fun _ _ h => (Prod.mk.inj h).2⟩ ⊆ Y.val := by
          intro p hp
          simp only [Finset.mem_map, Finset.mem_range] at hp
          obtain ⟨k, hk, rfl⟩ := hp
          exact Y.property.2 i j i k hmemS le_rfl (by omega)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_range, Y.property.1] at hc
        omega
      refine ⟨⟨hi, hjn⟩, ?_⟩
      simpa [l0, List.getD, hi] using hj
  right_inv P := by
    apply Nat.Partition.ext
    let l : List ℕ := P.parts.sort (· ≥ ·)
    let Y := partToYoung n P
    have hcol : ∀ i : ℕ, colLen Y.val i = l.getD i 0 := by
      intro i
      have hpos_iff := mem_iff_lt_colLen Y.property.2 i
      have hmem_iff : ∀ j : ℕ, (i, j) ∈ Y.val ↔ j < l.getD i 0 := by
        intro j
        change (i, j) ∈ ((Finset.range l.length) ×ˢ (Finset.range n)).filter
          (fun p => p.2 < l.getD p.1 0) ↔ j < l.getD i 0
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        constructor
        · exact fun h => h.2
        · intro hj
          have hi : i < l.length := by
            by_contra hge
            simp [List.getD, hge] at hj
          have hle_n : l.getD i 0 ≤ n := by
            have hgetD : l.getD i 0 = l[i] := by simp [List.getD, hi]
            rw [hgetD]
            have hmp : l[i] ∈ P.parts := by
              rw [← Multiset.sort_eq P.parts (· ≥ ·), Multiset.mem_coe]
              exact List.getElem_mem hi
            have := Multiset.le_sum_of_mem hmp
            rwa [P.parts_sum] at this
          exact ⟨⟨hi, by omega⟩, hj⟩
      have h1 : ∀ j : ℕ, j < colLen Y.val i ↔ j < l.getD i 0 := fun j => by
        rw [← hpos_iff j, hmem_iff j]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (lt_irrefl _) ((h1 (colLen Y.val i)).mpr hlt)
      · exact (lt_irrefl _) ((h1 (l.getD i 0)).mp hgt)
    have hlen : (Y.val.image Prod.fst).card = l.length := by
      have hiff : ∀ i : ℕ, i < (Y.val.image Prod.fst).card ↔ i < l.length := by
        intro i
        rw [← colLen_pos_iff Y.property.2 i, hcol i]
        constructor
        · intro hpos
          by_contra hge
          simp [List.getD, hge] at hpos
        · intro hi
          have hgetD : l.getD i 0 = l[i] := by simp [List.getD, hi]
          rw [hgetD]
          have hmp : l[i] ∈ P.parts := by
            rw [← Multiset.sort_eq P.parts (· ≥ ·), Multiset.mem_coe]
            exact List.getElem_mem hi
          exact P.parts_pos hmp
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (lt_irrefl _) ((hiff _).mpr hlt)
      · exact (lt_irrefl _) ((hiff _).mp hgt)
    change ((List.range (Y.val.image Prod.fst).card).map (colLen Y.val) : Multiset ℕ) = P.parts
    have hmap : (List.range (Y.val.image Prod.fst).card).map (colLen Y.val) = l := by
      rw [hlen]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [hcol i, List.getD, h2]
    rw [hmap]
    exact Multiset.sort_eq P.parts (· ≥ ·)

/-! ### Part 2: Colength-4 ideal m^2 in Q[x,y,z] has tangent space dim 18 > 12 -/

private noncomputable def expDeg (s : Fin 3 →₀ ℕ) : ℕ :=
  s 0 + s 1 + s 2

private lemma expDeg_zero : expDeg 0 = 0 := by simp [expDeg]

private lemma expDeg_add (s t : Fin 3 →₀ ℕ) : expDeg (s + t) = expDeg s + expDeg t := by
  simp only [expDeg, Finsupp.add_apply]; omega

private lemma expDeg_single (i : Fin 3) (n : ℕ) : expDeg (Finsupp.single i n) = n := by
  fin_cases i <;> simp [expDeg]

private lemma coeff_eq_zero_of_mem_maxIdeal3 {p : Poly3} (hp : p ∈ maxIdeal3) :
    MvPolynomial.coeff 0 p = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> simp [MvPolynomial.coeff_X]
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro r a _ ha
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.2 = 0 := by
      ext i
      have := congrArg (fun f : Fin 3 →₀ ℕ => f i) hx
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega
    rw [h2, ha, mul_zero]

private lemma mem_mSq3_iff (p : Poly3) :
    p ∈ mSq3 ↔ ∀ s : Fin 3 →₀ ℕ, expDeg s ≤ 1 → MvPolynomial.coeff s p = 0 := by
  constructor
  · intro hp
    have hspan : mSq3 = Ideal.span
        ((fun p : Fin 3 × Fin 3 => (X p.1 : Poly3) * X p.2) '' Set.univ) := by
      unfold mSq3 maxIdeal3
      rw [pow_two, Ideal.span_mul_span]
      congr 1
      ext q
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          exact ⟨_, _, rfl⟩
      · rintro ⟨i, j, rfl⟩
        refine ⟨X i, ?_, X j, ?_, rfl⟩ <;> fin_cases i <;> fin_cases j <;> simp
    rw [hspan] at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro q hq s hs
      simp only [Set.mem_image, Set.mem_univ, true_and, Prod.exists] at hq
      obtain ⟨i, j, rfl⟩ := hq
      rw [X, X, monomial_mul, one_mul, coeff_monomial]
      rw [if_neg]
      intro heq
      have h := congrArg expDeg heq
      rw [expDeg_add, expDeg_single, expDeg_single] at h
      omega
    · intro s _; simp
    · intro a b _ _ ha hb s hs; simp [ha s hs, hb s hs]
    · intro r a _ ha s hs
      rw [smul_eq_mul, coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hdeg : expDeg x.1 + expDeg x.2 = expDeg s := by rw [← expDeg_add, hx]
      rw [ha x.2 (by omega), mul_zero]
  · intro hzero
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro s hs
    have hdeg : 2 ≤ expDeg s := by
      by_contra hlt
      exact (mem_support_iff.mp hs) (hzero s (by omega))
    have hex : ∃ i j : Fin 3, Finsupp.single i 1 + Finsupp.single j 1 ≤ s := by
      unfold expDeg at hdeg
      by_cases h0 : 2 ≤ s 0
      · exact ⟨0, 0, fun k => by fin_cases k <;> simp <;> omega⟩
      · by_cases h1 : 2 ≤ s 1
        · exact ⟨1, 1, fun k => by fin_cases k <;> (simp; try omega)⟩
        · by_cases h2 : 2 ≤ s 2
          · exact ⟨2, 2, fun k => by fin_cases k <;> (simp; try omega)⟩
          · by_cases h01 : 1 ≤ s 0 ∧ 1 ≤ s 1
            · exact ⟨0, 1, fun k => by fin_cases k <;> (simp; try omega)⟩
            · by_cases h02 : 1 ≤ s 0 ∧ 1 ≤ s 2
              · exact ⟨0, 2, fun k => by fin_cases k <;> (simp; try omega)⟩
              · exact ⟨1, 2, fun k => by fin_cases k <;> (simp; try omega)⟩
    obtain ⟨i, j, hij⟩ := hex
    let t : Fin 3 →₀ ℕ := s - (Finsupp.single i 1 + Finsupp.single j 1)
    have hst : t + (Finsupp.single i 1 + Finsupp.single j 1) = s := by
      ext k
      exact Nat.sub_add_cancel (hij k)
    have hfac : monomial s (coeff s p) =
        monomial t (coeff s p) * ((X i : Poly3) * X j) := by
      rw [X, X, monomial_mul, monomial_mul, one_mul, mul_one, hst]
    rw [hfac]
    apply Ideal.mul_mem_left
    unfold mSq3
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by fin_cases i <;> simp))
      (Ideal.subset_span (by fin_cases j <;> simp))

private noncomputable def e1Exp : Fin 3 → (Fin 3 →₀ ℕ) :=
  fun i => Finsupp.single i 1

private noncomputable def e2Exp : Fin 6 → (Fin 3 →₀ ℕ)
  | 0 => Finsupp.single 0 2
  | 1 => Finsupp.single 1 2
  | 2 => Finsupp.single 2 2
  | 3 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 4 => Finsupp.single 0 1 + Finsupp.single 2 1
  | 5 => Finsupp.single 1 1 + Finsupp.single 2 1

private lemma expDeg_e2 (a : Fin 6) : expDeg (e2Exp a) = 2 := by
  fin_cases a <;> simp [e2Exp, expDeg_add, expDeg_single]

private lemma e2Exp_mem_mSq3 (a : Fin 6) : monomial (e2Exp a) (1 : ℚ) ∈ mSq3 := by
  rw [mem_mSq3_iff]
  intro s hs
  rw [coeff_monomial, if_neg]
  intro heq
  have := congrArg expDeg heq
  rw [expDeg_e2] at this
  omega

private lemma e2Exp_exhaust : ∀ s : Fin 3 →₀ ℕ, expDeg s = 2 → ∃ a : Fin 6, e2Exp a = s := by
  intro s hs
  unfold expDeg at hs
  by_cases h0 : s 0 = 2
  · exact ⟨0, by ext k; fin_cases k <;> simp [e2Exp] <;> omega⟩
  · by_cases h1 : s 1 = 2
    · exact ⟨1, by ext k; fin_cases k <;> simp [e2Exp] <;> omega⟩
    · by_cases h2 : s 2 = 2
      · exact ⟨2, by ext k; fin_cases k <;> simp [e2Exp] <;> omega⟩
      · by_cases h01 : s 0 = 1 ∧ s 1 = 1
        · exact ⟨3, by ext k; fin_cases k <;> simp [e2Exp] <;> omega⟩
        · by_cases h02 : s 0 = 1 ∧ s 2 = 1
          · exact ⟨4, by ext k; fin_cases k <;> simp [e2Exp] <;> omega⟩
          · exact ⟨5, by ext k; fin_cases k <;> simp [e2Exp] <;> omega⟩

private lemma e2Exp_injective : Function.Injective e2Exp := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    exfalso
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) hab
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) hab
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hab
    simp [e2Exp] at h0 h1 h2

private noncomputable def e2Elem (a : Fin 6) : mSq3 :=
  ⟨monomial (e2Exp a) 1, e2Exp_mem_mSq3 a⟩

private noncomputable def degLe1Exp : Fin 4 → (Fin 3 →₀ ℕ)
  | 0 => 0
  | 1 => Finsupp.single 0 1
  | 2 => Finsupp.single 1 1
  | 3 => Finsupp.single 2 1

private lemma expDeg_degLe1 (k : Fin 4) : expDeg (degLe1Exp k) ≤ 1 := by
  fin_cases k <;> simp [degLe1Exp, expDeg_zero, expDeg_single]

private noncomputable def qCoeff (s : Fin 3 →₀ ℕ) (hs : expDeg s ≤ 1) : (Poly3 ⧸ mSq3) →ₗ[ℚ] ℚ :=
  Submodule.liftQ (mSq3.restrictScalars ℚ)
    { toFun := fun p => coeff s p
      map_add' := fun p q => by simp
      map_smul' := fun c p => by simp }
    (fun p hp => by
      change coeff s p = 0
      exact (mem_mSq3_iff p).mp hp s hs)

private lemma qCoeff_mk (s : Fin 3 →₀ ℕ) (hs : expDeg s ≤ 1) (p : Poly3) :
    qCoeff s hs (Ideal.Quotient.mk mSq3 p) = coeff s p := rfl

private lemma quot_eq_zero_iff (x : Poly3 ⧸ mSq3) :
    x = 0 ↔ ∀ k : Fin 4, qCoeff (degLe1Exp k) (expDeg_degLe1 k) x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_mSq3_iff]
  constructor
  · intro h k; exact h _ (expDeg_degLe1 k)
  · intro h s hs
    unfold expDeg at hs
    by_cases h0 : s 0 = 1
    · have : s = degLe1Exp 1 := by ext i; fin_cases i <;> simp [degLe1Exp] <;> omega
      rw [this]; exact h 1
    · by_cases h1 : s 1 = 1
      · have : s = degLe1Exp 2 := by ext i; fin_cases i <;> simp [degLe1Exp] <;> omega
        rw [this]; exact h 2
      · by_cases h2 : s 2 = 1
        · have : s = degLe1Exp 3 := by ext i; fin_cases i <;> simp [degLe1Exp] <;> omega
          rw [this]; exact h 3
        · have : s = degLe1Exp 0 := by ext i; fin_cases i <;> simp [degLe1Exp] <;> omega
          rw [this]; exact h 0

private noncomputable def quotEquivFin4 : (Poly3 ⧸ mSq3) ≃ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearEquiv.ofBijective
    { toFun := fun x k => qCoeff (degLe1Exp k) (expDeg_degLe1 k) x
      map_add' := fun x y => by funext k; simp
      map_smul' := fun c x => by funext k; simp }
    ⟨fun x y hxy => by
      apply sub_eq_zero.mp
      rw [quot_eq_zero_iff]
      intro k
      have hk := congrFun hxy k
      simp only [LinearMap.coe_mk, AddHom.coe_mk] at hk
      rw [map_sub, hk, sub_self],
     fun v => by
      refine ⟨Ideal.Quotient.mk mSq3 (∑ k : Fin 4, monomial (degLe1Exp k) (v k)), ?_⟩
      funext k
      simp only [LinearMap.coe_mk, AddHom.coe_mk, qCoeff_mk, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [if_neg]
        intro heq
        fin_cases j <;> fin_cases k <;> simp [degLe1Exp] at heq hjk
        all_goals
          have := congrArg (fun f : Fin 3 →₀ ℕ => f 0 + f 1 * 2 + f 2 * 4) heq
          simp at this
      · intro hk; exact (hk (Finset.mem_univ k)).elim⟩

private lemma expDeg_e1 (i : Fin 3) : expDeg (e1Exp i) = 1 :=
  expDeg_single i 1

private lemma qCoeff_e1_X_smul (i j : Fin 3) (x : Poly3 ⧸ mSq3) :
    qCoeff (e1Exp j) (by rw [expDeg_e1]) ((X i : Poly3) • x) =
      if i = j then qCoeff 0 (by simp [expDeg_zero]) x else 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change coeff (Finsupp.single j 1) (X i * p) = if i = j then coeff 0 p else 0
  rw [X, coeff_mul]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    rw [Finset.sum_eq_single (Finsupp.single i 1, 0)]
    · simp [coeff_monomial]
    · intro y hy hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      by_cases hy1 : y.1 = Finsupp.single i 1
      · have hy2 : y.2 = 0 := by
          ext k
          have := congrArg (fun f : Fin 3 →₀ ℕ => f k) hy
          rw [hy1] at this
          simp only [Finsupp.add_apply, Finsupp.zero_apply] at this ⊢
          omega
        exact (hne (Prod.ext hy1 hy2)).elim
      · simp [coeff_monomial, Ne.symm hy1]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _))).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rw [coeff_monomial, if_neg]
    · simp
    · intro heq
      have := congrArg (fun f : Fin 3 →₀ ℕ => f i) hy
      rw [← heq] at this
      simp [h] at this

private lemma qCoeff_zero_of_hom (f : mSq3 →ₗ[Poly3] (Poly3 ⧸ mSq3)) (a : Fin 6) :
    qCoeff 0 (by simp [expDeg_zero]) (f (e2Elem a)) = 0 := by
  have hex : ∃ (i j : Fin 3) (b : Fin 6), i ≠ j ∧ (X i : Poly3) • e2Elem a = (X j : Poly3) • e2Elem b := by
    fin_cases a
    · refine ⟨1, 0, 3, by decide, Subtype.ext ?_⟩
      simp only [e2Elem, e2Exp, SetLike.val_smul, smul_eq_mul, X, monomial_mul, one_mul]
      exact congrArg (fun s => monomial s (1 : ℚ)) (by ext k; fin_cases k <;> simp)
    · refine ⟨0, 1, 3, by decide, Subtype.ext ?_⟩
      simp only [e2Elem, e2Exp, SetLike.val_smul, smul_eq_mul, X, monomial_mul, one_mul]
      exact congrArg (fun s => monomial s (1 : ℚ)) (by ext k; fin_cases k <;> simp)
    · refine ⟨0, 2, 4, by decide, Subtype.ext ?_⟩
      simp only [e2Elem, e2Exp, SetLike.val_smul, smul_eq_mul, X, monomial_mul, one_mul]
      exact congrArg (fun s => monomial s (1 : ℚ)) (by ext k; fin_cases k <;> simp)
    · refine ⟨2, 0, 5, by decide, Subtype.ext ?_⟩
      simp only [e2Elem, e2Exp, SetLike.val_smul, smul_eq_mul, X, monomial_mul, one_mul]
      exact congrArg (fun s => monomial s (1 : ℚ)) (by ext k; fin_cases k <;> simp)
    · refine ⟨1, 0, 5, by decide, Subtype.ext ?_⟩
      simp only [e2Elem, e2Exp, SetLike.val_smul, smul_eq_mul, X, monomial_mul, one_mul]
      exact congrArg (fun s => monomial s (1 : ℚ)) (by ext k; fin_cases k <;> simp)
    · refine ⟨0, 1, 4, by decide, Subtype.ext ?_⟩
      simp only [e2Elem, e2Exp, SetLike.val_smul, smul_eq_mul, X, monomial_mul, one_mul]
      exact congrArg (fun s => monomial s (1 : ℚ)) (by ext k; fin_cases k <;> simp)
  obtain ⟨i, j, b, hij, heq⟩ := hex
  have hf := congrArg (fun x => qCoeff (e1Exp i) (by rw [expDeg_e1]) (f x)) heq
  rw [f.map_smul, f.map_smul, qCoeff_e1_X_smul, qCoeff_e1_X_smul,
    if_pos rfl, if_neg (Ne.symm hij)] at hf
  exact hf

private lemma hom_ext_on_e2 (f g : mSq3 →ₗ[Poly3] (Poly3 ⧸ mSq3))
    (h : ∀ a : Fin 6, f (e2Elem a) = g (e2Elem a)) : f = g := by
  ext ⟨p, hp⟩
  have hmem_span : ∀ (q : Poly3) (hq : q ∈ mSq3), f ⟨q, hq⟩ = g ⟨q, hq⟩ := by
    intro q hq
    have hsum : ∀ s ∈ q.support, 2 ≤ expDeg s := fun s hs => by
      by_contra hlt
      exact (mem_support_iff.mp hs) ((mem_mSq3_iff q).mp hq s (by omega))
    have hstep : ∀ s ∈ q.support, monomial s (coeff s q) ∈ mSq3 := fun s hs => by
      rw [mem_mSq3_iff]
      intro t ht
      rw [coeff_monomial, if_neg]
      intro heq
      have := hsum s hs
      rw [heq] at this
      omega
    have hqeq : (⟨q, hq⟩ : mSq3) =
        ∑ s ∈ q.support.attach, ⟨monomial s.val (coeff s.val q), hstep s.val s.property⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact q.as_sum.trans (Finset.sum_attach q.support (fun s => monomial s (coeff s q))).symm
    rw [hqeq, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro ⟨s, hs⟩ _
    have hdeg := hsum s hs
    have hex : ∃ a : Fin 6, e2Exp a ≤ s := by
      unfold expDeg at hdeg
      by_cases h0 : 2 ≤ s 0
      · exact ⟨0, fun k => by fin_cases k <;> simp [e2Exp] <;> omega⟩
      · by_cases h1 : 2 ≤ s 1
        · exact ⟨1, fun k => by fin_cases k <;> simp [e2Exp] <;> omega⟩
        · by_cases h2 : 2 ≤ s 2
          · exact ⟨2, fun k => by fin_cases k <;> simp [e2Exp] <;> omega⟩
          · by_cases h01 : 1 ≤ s 0 ∧ 1 ≤ s 1
            · exact ⟨3, fun k => by fin_cases k <;> simp [e2Exp] <;> omega⟩
            · by_cases h02 : 1 ≤ s 0 ∧ 1 ≤ s 2
              · exact ⟨4, fun k => by fin_cases k <;> simp [e2Exp] <;> omega⟩
              · exact ⟨5, fun k => by fin_cases k <;> simp [e2Exp] <;> omega⟩
    obtain ⟨a, ha⟩ := hex
    let r : Poly3 := monomial (s - e2Exp a) (coeff s q)
    have hreq : (⟨monomial s (coeff s q), hstep s hs⟩ : mSq3) = r • e2Elem a := by
      apply Subtype.ext
      simp only [e2Elem, SetLike.val_smul, smul_eq_mul, r, monomial_mul, mul_one]
      exact congrArg (fun u => monomial u (coeff s q)) (by
        ext k
        exact (Nat.sub_add_cancel (ha k)).symm)
    rw [hreq, map_smul, map_smul, h a]
  exact hmem_span p hp

private noncomputable def tangentEquiv :
    (mSq3 →ₗ[Poly3] (Poly3 ⧸ mSq3)) ≃ₗ[ℚ] (Fin 6 → Fin 3 → ℚ) :=
  LinearEquiv.ofBijective
    { toFun := fun f a j => qCoeff (e1Exp j) (by simp [e1Exp, expDeg_single]) (f (e2Elem a))
      map_add' := fun f g => by funext a j; simp
      map_smul' := fun c f => by funext a j; simp }
    ⟨fun f g hfg => by
      apply hom_ext_on_e2
      intro a
      apply sub_eq_zero.mp
      rw [quot_eq_zero_iff]
      intro k
      fin_cases k
      · simp only [degLe1Exp, map_sub, qCoeff_zero_of_hom, sub_self]
      · have h := congrFun (congrFun hfg a) 0
        simpa [degLe1Exp, e1Exp, map_sub] using sub_eq_zero.mpr h
      · have h := congrFun (congrFun hfg a) 1
        simpa [degLe1Exp, e1Exp, map_sub] using sub_eq_zero.mpr h
      · have h := congrFun (congrFun hfg a) 2
        simpa [degLe1Exp, e1Exp, map_sub] using sub_eq_zero.mpr h,
     fun c => by
      let gFun : Poly3 → (Poly3 ⧸ mSq3) := fun p =>
        ∑ a : Fin 6, ∑ j : Fin 3, (c a j * coeff (e2Exp a) p) • Ideal.Quotient.mk mSq3 (X j)
      have hg_add : ∀ p q : Poly3, gFun (p + q) = gFun p + gFun q := by
        intro p q
        simp only [gFun, coeff_add, mul_add, add_smul, Finset.sum_add_distrib]
      have hg_smul : ∀ (r : Poly3) (p : Poly3), p ∈ mSq3 → gFun (r * p) = r • gFun p := by
        intro r p hp
        have hcoeff_mul : ∀ a : Fin 6, coeff (e2Exp a) (r * p) = coeff 0 r * coeff (e2Exp a) p := by
          intro a
          rw [coeff_mul]
          rw [Finset.sum_eq_single_of_mem (0, e2Exp a)
            (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))
            (fun x hx hne => by
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
              have hdeg : expDeg x.1 + expDeg x.2 = 2 := by
                rw [← expDeg_add, hx, expDeg_e2]
              by_cases hx2 : expDeg x.2 ≤ 1
              · rw [(mem_mSq3_iff p).mp hp x.2 hx2, mul_zero]
              · have hx1 : x.1 = 0 := by
                  ext k
                  have : expDeg x.1 = 0 := by omega
                  unfold expDeg at this
                  fin_cases k <;> (simp; try omega)
                have hx2eq : x.2 = e2Exp a := by
                  rw [hx1, zero_add] at hx; exact hx
                exact (hne (Prod.ext hx1 hx2eq)).elim)]
        have hsmul_X : ∀ j : Fin 3, r • Ideal.Quotient.mk mSq3 (X j) =
            coeff 0 r • Ideal.Quotient.mk mSq3 (X j) := by
          intro j
          apply sub_eq_zero.mp
          rw [show r • Ideal.Quotient.mk mSq3 (X j) = Ideal.Quotient.mk mSq3 (r * X j) from rfl,
              show coeff 0 r • Ideal.Quotient.mk mSq3 (X j) =
                Ideal.Quotient.mk mSq3 (C (coeff 0 r) * X j) by
                rw [← MvPolynomial.smul_eq_C_mul]
                rfl]
          rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_mSq3_iff]
          intro s hs
          rw [← sub_mul, coeff_mul]
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          have hdeg : expDeg x.1 + expDeg x.2 = expDeg s := by rw [← expDeg_add, hx]
          rw [X, coeff_monomial]
          by_cases h2 : Finsupp.single j 1 = x.2
          · rw [if_pos h2, mul_one]
            have hx1 : x.1 = 0 := by
              rw [← h2] at hdeg
              rw [expDeg_single] at hdeg
              have : expDeg x.1 = 0 := by omega
              ext k; unfold expDeg at this; fin_cases k <;> simp <;> omega
            rw [hx1, coeff_sub, coeff_C, if_pos rfl, sub_self]
          · rw [if_neg h2, mul_zero]
        simp only [gFun, hcoeff_mul, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro j _
        rw [smul_comm r, hsmul_X j, smul_smul]
        congr 1; ring
      let f : mSq3 →ₗ[Poly3] (Poly3 ⧸ mSq3) :=
        { toFun := fun p => gFun p.val
          map_add' := fun p q => hg_add p.val q.val
          map_smul' := fun r p => hg_smul r p.val p.property }
      refine ⟨f, ?_⟩
      funext a j
      change qCoeff (e1Exp j) (by rw [expDeg_e1]) (gFun (monomial (e2Exp a) 1)) = c a j
      rw [show (gFun (monomial (e2Exp a) 1)) =
        ∑ a', ∑ j', (c a' j' * coeff (e2Exp a') (monomial (e2Exp a) 1)) • Ideal.Quotient.mk mSq3 (X j') from rfl]
      simp only [map_sum, map_smul, qCoeff_mk, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [coeff_monomial, if_pos rfl]
        simp only [mul_one]
        rw [Finset.sum_eq_single j]
        · rw [X, coeff_monomial]; simp [e1Exp]
        · intro j' _ hjj'
          rw [X, coeff_monomial, if_neg]
          · simp
          · intro heq
            have := congrArg (fun u : Fin 3 →₀ ℕ => u j) heq
            simp [e1Exp, hjj'] at this
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro a' _ haa'
        rw [coeff_monomial, if_neg (fun heq => haa' (e2Exp_injective heq.symm))]
        simp
      · intro ha; exact (ha (Finset.mem_univ a)).elim⟩

theorem OMA.solution : type_of% @OMA.S_mo_112308.main := by
  refine ⟨fun n => ⟨youngDiagEquivPartition n⟩, ?_, ⟨tangentEquiv⟩, ?_, ?_⟩
  · rw [quotEquivFin4.finrank_eq, Module.finrank_fin_fun]
  · rw [tangentEquiv.finrank_eq]
    simp [Module.finrank_pi_fintype]
  · rw [quotEquivFin4.finrank_eq, tangentEquiv.finrank_eq]
    simp [Module.finrank_pi_fintype]
