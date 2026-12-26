import OMAReductions.R_mo_191526_R3

-- Credit: @GusEllerm

namespace MO191526R3H2

open Finset OMA.S_mo_191526

section Pencil

variable (F : Finset (Finset (Fin 49)))

def FAt (p : Fin 49) : Finset (Finset (Fin 49)) :=
  F.filter fun A => p ∈ A

def pencil (p : Fin 49) (A : Finset (Fin 49)) : Finset (Finset (Fin 49)) :=
  (FAt F p).filter fun B => B = A ∨ A ∩ B = {p}

lemma mem_FAt {p : Fin 49} {A : Finset (Fin 49)} : A ∈ FAt F p ↔ A ∈ F ∧ p ∈ A :=
  mem_filter

lemma inter_eq_singleton_of_card_one {A B : Finset (Fin 49)} {p : Fin 49}
    (hpA : p ∈ A) (hpB : p ∈ B) (h1 : (A ∩ B).card = 1) : A ∩ B = {p} := by
  have hp : p ∈ A ∩ B := mem_inter.mpr ⟨hpA, hpB⟩
  exact (Finset.card_eq_one.mp h1).elim fun q hq => by
    have : p = q := by simpa [hq] using hp
    simpa [this] using hq

lemma mem_pencil_self {p : Fin 49} {A : Finset (Fin 49)} (hA : A ∈ FAt F p) :
    A ∈ pencil F p A :=
  mem_filter.mpr ⟨hA, Or.inl rfl⟩

lemma pencil_symm {p : Fin 49} {A B : Finset (Fin 49)} (hA : A ∈ FAt F p)
    (hB : B ∈ pencil F p A) : A ∈ pencil F p B := by
  rcases (mem_filter.mp hB).2 with rfl | hAB
  · exact mem_pencil_self F hA
  · exact mem_filter.mpr ⟨hA, Or.inr (by rw [inter_comm]; exact hAB)⟩

lemma pencil_trans {p : Fin 49}
    (hpencil : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ q, A ≠ C →
      A ∩ B = {q} → B ∩ C = {q} → (A ∩ C).card = 1)
    {A B C : Finset (Fin 49)} (hA : A ∈ FAt F p)
    (hAB : B ∈ pencil F p A) (hBC : C ∈ pencil F p B) : C ∈ pencil F p A := by
  have hB : B ∈ FAt F p := (mem_filter.mp hAB).1
  have hC : C ∈ FAt F p := (mem_filter.mp hBC).1
  rcases (mem_filter.mp hAB).2 with rfl | h1
  · exact hBC
  rcases (mem_filter.mp hBC).2 with rfl | h2
  · exact hAB
  by_cases hAC : A = C
  · exact mem_filter.mpr ⟨hC, Or.inl hAC.symm⟩
  · have hcard1 : (A ∩ C).card = 1 :=
      hpencil A (mem_FAt F |>.mp hA).1 B (mem_FAt F |>.mp hB).1
        C (mem_FAt F |>.mp hC).1 p hAC h1 h2
    exact mem_filter.mpr ⟨hC, Or.inr
      (inter_eq_singleton_of_card_one (mem_FAt F |>.mp hA).2 (mem_FAt F |>.mp hC).2 hcard1)⟩

lemma pencil_eq_of_mem {p : Fin 49}
    (hpencil : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ q, A ≠ C →
      A ∩ B = {q} → B ∩ C = {q} → (A ∩ C).card = 1)
    {A B : Finset (Fin 49)} (hA : A ∈ FAt F p) (hB : B ∈ pencil F p A) :
    pencil F p B = pencil F p A := by
  ext C
  constructor
  · intro hC
    exact pencil_trans F hpencil hA hB hC
  · intro hC
    exact pencil_trans F hpencil (mem_filter.mp hB).1 (pencil_symm F hA hB) hC

lemma inter_card_four_of_not_mem_pencil {p : Fin 49}
    (hF : TwoIntersecting 49 13 1 4 F)
    {A B : Finset (Fin 49)} (hA : A ∈ FAt F p) (hB : B ∈ FAt F p)
    (hnot : B ∉ pencil F p A) : (A ∩ B).card = 4 := by
  have hne : A ≠ B := by
    rintro rfl
    exact hnot (mem_pencil_self F hA)
  rcases hF.2 A (mem_FAt F |>.mp hA).1 B (mem_FAt F |>.mp hB).1 hne with h1 | h4
  · exfalso
    exact hnot (mem_filter.mpr ⟨hB, Or.inr
      (inter_eq_singleton_of_card_one (mem_FAt F |>.mp hA).2 (mem_FAt F |>.mp hB).2 h1)⟩)
  · exact h4

lemma pencil_card_four {p : Fin 49}
    (hF : TwoIntersecting 49 13 1 4 F)
    (hreg : ∀ q, (F.filter fun A => q ∈ A).card = 52)
    (hpairs : ∀ q r, q ≠ r → (F.filter fun A => q ∈ A ∧ r ∈ A).card = 13)
    {A : Finset (Fin 49)} (hA : A ∈ FAt F p) : (pencil F p A).card = 4 := by
  have hFAt_card : (FAt F p).card = 52 := hreg p
  have hA_card : A.card = 13 := hF.1 A (mem_FAt F |>.mp hA).1
  have hpA : p ∈ A := (mem_FAt F |>.mp hA).2
  have hA_erase : (A.erase p).card = 12 := by
    rw [card_erase_of_mem hpA, hA_card]
  have hsum1 : ∑ q ∈ A.erase p, (((FAt F p).erase A).filter fun B => q ∈ B).card = 144 := by
    have hterm : ∀ q ∈ A.erase p, (((FAt F p).erase A).filter fun B => q ∈ B).card = 12 := by
      intro q hq
      have hqp : p ≠ q := (ne_of_mem_erase hq).symm
      have hsub : ((FAt F p).erase A).filter (fun B => q ∈ B) =
          (F.filter fun B => p ∈ B ∧ q ∈ B).erase A := by
        ext B
        simp only [mem_filter, mem_erase, FAt]
        tauto
      rw [hsub, card_erase_of_mem (mem_filter.mpr ⟨(mem_FAt F |>.mp hA).1, hpA, mem_of_mem_erase hq⟩),
        hpairs p q hqp]
    rw [sum_congr rfl hterm, sum_const, hA_erase]
    norm_num
  have hsum2 : ∑ q ∈ A.erase p, (((FAt F p).erase A).filter fun B => q ∈ B).card =
      ∑ B ∈ (FAt F p).erase A, (A.erase p ∩ B).card := by
    simp only [card_eq_sum_ones]
    have hL : ∀ q ∈ A.erase p,
        ∑ B ∈ ((FAt F p).erase A).filter (fun B => q ∈ B), 1 =
        ∑ B ∈ (FAt F p).erase A, if q ∈ B then 1 else 0 := by
      intro q _
      rw [sum_filter]
    rw [sum_congr rfl hL, sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter, filter_mem_eq_inter]
  have hsum3 : ∑ B ∈ (FAt F p).erase A, (A.erase p ∩ B).card =
      3 * ((FAt F p) \ pencil F p A).card := by
    have hsplit : (FAt F p).erase A =
        ((FAt F p) \ pencil F p A) ∪ ((pencil F p A).erase A) := by
      ext B
      simp only [mem_erase, mem_union, mem_sdiff, pencil, mem_filter]
      tauto
    have hdisj : Disjoint ((FAt F p) \ pencil F p A) ((pencil F p A).erase A) := by
      rw [disjoint_left]
      intro B h1 h2
      exact (mem_sdiff.mp h1).2 (mem_of_mem_erase h2)
    rw [hsplit, sum_union hdisj]
    have hzero : ∑ B ∈ (pencil F p A).erase A, (A.erase p ∩ B).card = 0 := by
      apply sum_eq_zero
      intro B hB
      have hne : B ≠ A := ne_of_mem_erase hB
      have hAB : A ∩ B = {p} := by
        rcases (mem_filter.mp (mem_of_mem_erase hB)).2 with rfl | h
        · exact (hne rfl).elim
        · exact h
      have hemp : A.erase p ∩ B = ∅ := by
        ext q
        simp only [mem_inter, mem_erase, notMem_empty, iff_false, not_and]
        intro ⟨hqp, hqA⟩ hqB
        have : q ∈ A ∩ B := mem_inter.mpr ⟨hqA, hqB⟩
        rw [hAB, mem_singleton] at this
        exact hqp this
      rw [hemp, card_empty]
    have hthree : ∑ B ∈ (FAt F p) \ pencil F p A, (A.erase p ∩ B).card =
        3 * ((FAt F p) \ pencil F p A).card := by
      have ht : ∀ B ∈ (FAt F p) \ pencil F p A, (A.erase p ∩ B).card = 3 := by
        intro B hB
        have hBF : B ∈ FAt F p := (mem_sdiff.mp hB).1
        have h4 := inter_card_four_of_not_mem_pencil F hF hA hBF (mem_sdiff.mp hB).2
        have heq : A.erase p ∩ B = (A ∩ B).erase p := by
          ext q; simp only [mem_inter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_inter.mpr ⟨hpA, (mem_FAt F |>.mp hBF).2⟩), h4]
      rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_comm]
    rw [hthree, hzero, add_zero]
  have hsub : pencil F p A ⊆ FAt F p := filter_subset _ _
  have hsdiff : (FAt F p \ pencil F p A).card = (FAt F p).card - (pencil F p A).card := by
    rw [card_sdiff, inter_eq_left.mpr hsub]
  have hle : (pencil F p A).card ≤ (FAt F p).card := card_le_card hsub
  rw [hsum1] at hsum2
  rw [hsum3] at hsum2
  omega

lemma pencil_pairwise_disjoint_erase {p : Fin 49}
    (hpencil : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ q, A ≠ C →
      A ∩ B = {q} → B ∩ C = {q} → (A ∩ C).card = 1)
    {A : Finset (Fin 49)} (hA : A ∈ FAt F p) :
    (pencil F p A : Set (Finset (Fin 49))).PairwiseDisjoint (fun B => B.erase p) := by
  intro B₁ hB₁ B₂ hB₂ hne
  rw [Function.onFun, disjoint_left]
  intro q hq1 hq2
  have hB₁_mem : B₁ ∈ pencil F p A := hB₁
  have hB₂_mem : B₂ ∈ pencil F p A := hB₂
  have hB₂_in : B₂ ∈ pencil F p B₁ := by
    rw [pencil_eq_of_mem F hpencil hA hB₁_mem]; exact hB₂_mem
  have h12 : B₁ ∩ B₂ = {p} := by
    rcases (mem_filter.mp hB₂_in).2 with h | h
    · exact (hne h.symm).elim
    · exact h
  have hq : q ∈ B₁ ∩ B₂ := mem_inter.mpr ⟨mem_of_mem_erase hq1, mem_of_mem_erase hq2⟩
  rw [h12, mem_singleton] at hq
  exact ne_of_mem_erase hq1 hq

lemma pencil_biUnion_erase {p : Fin 49}
    (hF : TwoIntersecting 49 13 1 4 F)
    (hreg : ∀ q, (F.filter fun A => q ∈ A).card = 52)
    (hpairs : ∀ q r, q ≠ r → (F.filter fun A => q ∈ A ∧ r ∈ A).card = 13)
    (hpencil : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ q, A ≠ C →
      A ∩ B = {q} → B ∩ C = {q} → (A ∩ C).card = 1)
    {A : Finset (Fin 49)} (hA : A ∈ FAt F p) :
    (pencil F p A).biUnion (fun B => B.erase p) = univ.erase p := by
  apply eq_of_subset_of_card_le
  · intro q hq
    rcases mem_biUnion.mp hq with ⟨B, _, hqB⟩
    exact mem_erase.mpr ⟨ne_of_mem_erase hqB, mem_univ _⟩
  · rw [card_biUnion (pencil_pairwise_disjoint_erase F hpencil hA)]
    have hcard_each : ∀ B ∈ pencil F p A, (B.erase p).card = 12 := by
      intro B hB
      have hBF : B ∈ FAt F p := (mem_filter.mp hB).1
      rw [card_erase_of_mem (mem_FAt F |>.mp hBF).2, hF.1 B (mem_FAt F |>.mp hBF).1]
    rw [sum_congr rfl hcard_each, sum_const, pencil_card_four F hF hreg hpairs hA]
    simp

lemma pencil_existsUnique_mem {p : Fin 49}
    (hF : TwoIntersecting 49 13 1 4 F)
    (hreg : ∀ q, (F.filter fun A => q ∈ A).card = 52)
    (hpairs : ∀ q r, q ≠ r → (F.filter fun A => q ∈ A ∧ r ∈ A).card = 13)
    (hpencil : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ q, A ≠ C →
      A ∩ B = {q} → B ∩ C = {q} → (A ∩ C).card = 1)
    {A : Finset (Fin 49)} (hA : A ∈ FAt F p) {q : Fin 49} (hqp : q ≠ p) :
    ∃! B, B ∈ pencil F p A ∧ q ∈ B := by
  have hmem : q ∈ (pencil F p A).biUnion (fun B => B.erase p) := by
    rw [pencil_biUnion_erase F hF hreg hpairs hpencil hA]
    exact mem_erase.mpr ⟨hqp, mem_univ _⟩
  rcases mem_biUnion.mp hmem with ⟨B, hBP, hqB⟩
  refine ⟨B, ⟨hBP, mem_of_mem_erase hqB⟩, ?_⟩
  intro B' ⟨hB'P, hqB'⟩
  by_contra hne
  have hdisj := pencil_pairwise_disjoint_erase F hpencil hA hB'P hBP hne
  exact (disjoint_left.mp hdisj) (mem_erase.mpr ⟨hqp, hqB'⟩) hqB

end Pencil

section Geometry

def cell (A : Finset (Fin 49)) : Finset (Fin 48) :=
  univ.filter fun i => i.succ ∈ A

lemma mem_cell {A : Finset (Fin 49)} {i : Fin 48} : i ∈ cell A ↔ i.succ ∈ A := by
  simp [cell]

lemma cell_card_of_mem_zero {A : Finset (Fin 49)} (h0 : (0 : Fin 49) ∈ A) (hc : A.card = 13) :
    (cell A).card = 12 := by
  have hmap : (cell A).map ⟨Fin.succ, Fin.succ_injective _⟩ = A.erase 0 := by
    ext q
    simp only [mem_map, mem_cell, Function.Embedding.coeFn_mk, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Fin.succ_ne_zero i, hi⟩
    · rintro ⟨hq0, hqA⟩
      exact ⟨q.pred hq0, by simpa [Fin.succ_pred] using hqA, Fin.succ_pred q hq0⟩
  have := congrArg Finset.card hmap
  rw [card_map, card_erase_of_mem h0, hc] at this
  exact this

lemma cell_card_of_not_mem_zero {A : Finset (Fin 49)} (h0 : (0 : Fin 49) ∉ A) (hc : A.card = 13) :
    (cell A).card = 13 := by
  have hmap : (cell A).map ⟨Fin.succ, Fin.succ_injective _⟩ = A := by
    ext q
    simp only [mem_map, mem_cell, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hqA
      have hq0 : q ≠ 0 := fun h => h0 (h ▸ hqA)
      exact ⟨q.pred hq0, by simpa [Fin.succ_pred] using hqA, Fin.succ_pred q hq0⟩
  have := congrArg Finset.card hmap
  rw [card_map, hc] at this
  exact this

lemma cell_inter (A B : Finset (Fin 49)) : cell A ∩ cell B = cell (A ∩ B) := by
  ext i
  simp [cell]

lemma cell_inter_card_of_not_mem_zero {A B : Finset (Fin 49)} (h0 : (0 : Fin 49) ∉ B) :
    (cell A ∩ cell B).card = (A ∩ B).card := by
  rw [cell_inter]
  have hmap : (cell (A ∩ B)).map ⟨Fin.succ, Fin.succ_injective _⟩ = A ∩ B := by
    ext q
    simp only [mem_map, mem_cell, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hq
      have hq0 : q ≠ 0 := fun h => h0 (h ▸ (mem_inter.mp hq).2)
      exact ⟨q.pred hq0, by simpa [Fin.succ_pred] using hq, Fin.succ_pred q hq0⟩
  have := congrArg Finset.card hmap
  rw [card_map] at this
  exact this

lemma cell_inter_card_of_mem_zero {A B : Finset (Fin 49)}
    (h0A : (0 : Fin 49) ∈ A) (h0B : (0 : Fin 49) ∈ B) :
    (cell A ∩ cell B).card = (A ∩ B).card - 1 := by
  rw [cell_inter]
  have hmap : (cell (A ∩ B)).map ⟨Fin.succ, Fin.succ_injective _⟩ = (A ∩ B).erase 0 := by
    ext q
    simp only [mem_map, mem_cell, Function.Embedding.coeFn_mk, mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.succ_ne_zero i, hi⟩
    · rintro ⟨hq0, hq⟩
      exact ⟨q.pred hq0, by simpa [Fin.succ_pred] using hq, Fin.succ_pred q hq0⟩
  have := congrArg Finset.card hmap
  rw [card_map, card_erase_of_mem (mem_inter.mpr ⟨h0A, h0B⟩)] at this
  exact this

lemma four_sq_ge_eight {α : Type*} [DecidableEq α] {P : Finset α} {k : α → ℕ}
    (_hP : P.card = 4) (hsum : ∑ x ∈ P, k x = 4) (hne1 : ∀ x ∈ P, k x ≠ 1) :
    8 ≤ ∑ x ∈ P, (k x) ^ 2 := by
  have hex : ∃ a ∈ P, 2 ≤ k a := by
    by_contra h
    push Not at h
    have hz : ∀ x ∈ P, k x = 0 := fun x hx => by
      have h1 := h x hx
      have h2 := hne1 x hx
      omega
    have := sum_eq_zero hz
    omega
  obtain ⟨a, ha, hka⟩ := hex
  by_cases ha3 : 3 ≤ k a
  · have h1 : (k a) ^ 2 ≤ ∑ x ∈ P, (k x) ^ 2 :=
      single_le_sum (f := fun x => (k x) ^ 2) (fun x _ => Nat.zero_le _) ha
    nlinarith
  · have hka2 : k a = 2 := by omega
    have hrem : ∑ x ∈ P.erase a, k x = 2 := by
      have := add_sum_erase P k ha
      omega
    have hex2 : ∃ b ∈ P.erase a, 2 ≤ k b := by
      by_contra h
      push Not at h
      have hz : ∀ x ∈ P.erase a, k x = 0 := fun x hx => by
        have h1 := h x hx
        have h2 := hne1 x (mem_of_mem_erase hx)
        omega
      have := sum_eq_zero hz
      omega
    obtain ⟨b, hb, hkb⟩ := hex2
    have hsplit : ∑ x ∈ P, (k x) ^ 2 = (k a) ^ 2 + ∑ x ∈ P.erase a, (k x) ^ 2 :=
      (add_sum_erase P (fun x => (k x) ^ 2) ha).symm
    have h2 : (k b) ^ 2 ≤ ∑ x ∈ P.erase a, (k x) ^ 2 :=
      single_le_sum (f := fun x => (k x) ^ 2) (fun x _ => Nat.zero_le _) hb
    nlinarith

def F0 (F : Finset (Finset (Fin 49))) : Finset (Finset (Fin 49)) := FAt F 0

def Fext (F : Finset (Finset (Fin 49))) : Finset (Finset (Fin 49)) :=
  F.filter fun B => (0 : Fin 49) ∉ B

def Tmat (F : Finset (Finset (Fin 49))) (i j : Fin 48) : ℤ :=
  (((F0 F).filter fun A => i.succ ∈ A ∧ j.succ ∈ A).card : ℤ)

def Gmat (F : Finset (Finset (Fin 49))) (i j : Fin 48) : ℤ :=
  (if i = j then (12 : ℤ) else 0) + 3 - Tmat F i j

lemma gram_core (F : Finset (Finset (Fin 49)))
    (hF : TwoIntersecting 49 13 1 4 F)
    (hreg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (hpairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (hpencil : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ p, A ≠ C →
      A ∩ B = {p} → B ∩ C = {p} → (A ∩ C).card = 1)
    (eX : Fin 144 ≃ Fext F) :
    let G := Gmat F
    let X : Fin 144 → Finset (Fin 48) := fun b => cell (eX b).val
    (∀ i j, G i j = G j i) ∧
    (∀ i, G i i = 2) ∧
    (∀ i, ∑ j, G i j = 0) ∧
    (∀ A ∈ F0 F, ∀ i : Fin 48, ∑ j ∈ cell A, G i j = 0) ∧
    (∀ i j, ∑ k, G i k * G k j = 12 * G i j) ∧
    (∀ (i : Fin 48) (S : Finset (Fin 48)),
      ∑ j ∈ S, Tmat F i j = ∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), ((cell A ∩ S).card : ℤ)) ∧
    (∀ b, (X b).card = 13) ∧
    (∀ b₁ b₂, b₁ ≠ b₂ → (X b₁ ∩ X b₂).card ≤ 4) ∧
    (∀ b i, (∑ j ∈ X b, G i j) % 3 = 2) ∧
    (∀ b, ∀ i ∈ X b, ∑ j ∈ X b, G i j = 2) := by
  classical
  dsimp only
  let p0 : Fin 49 := 0
  have hF0_card : (F0 F).card = 52 := hreg p0
  let T := Tmat F
  let G := Gmat F
  have hGdef : ∀ i j, G i j = (if i = j then (12 : ℤ) else 0) + 3 - T i j := fun _ _ => rfl
  let X : Fin 144 → Finset (Fin 48) := fun b => cell (eX b).val
  -- Basic properties of T and G
  have hT_symm : ∀ i j, T i j = T j i := by
    intro i j
    dsimp [T, Tmat]
    refine congrArg (fun s : Finset (Finset (Fin 49)) => (s.card : ℤ)) ?_
    ext A; simp only [mem_filter]; tauto
  have hG_symm : ∀ i j, G i j = G j i := by
    intro i j
    rw [hGdef, hGdef, hT_symm]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hT_diag : ∀ i, T i i = 13 := by
    intro i
    dsimp [T, Tmat, F0, FAt]
    have hflt : (F.filter (fun A => p0 ∈ A)).filter (fun A => i.succ ∈ A ∧ i.succ ∈ A) =
        F.filter (fun A => p0 ∈ A ∧ i.succ ∈ A) := by
      ext A; simp only [mem_filter]; tauto
    rw [hflt, hpairs p0 i.succ (Fin.succ_ne_zero i).symm]
    norm_num
  have hG_diag : ∀ i, G i i = 2 := by
    intro i
    rw [hGdef, if_pos rfl, hT_diag i]
    norm_num
  -- Sum of T over a subset S of Fin 48
  have hT_sum_subset : ∀ (i : Fin 48) (S : Finset (Fin 48)),
      ∑ j ∈ S, T i j = ∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), ((cell A ∩ S).card : ℤ) := by
    intro i S
    dsimp [T, Tmat]
    have hstep : ∀ j ∈ S,
        (((F0 F).filter fun A => i.succ ∈ A ∧ j.succ ∈ A).card : ℤ) =
        ∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), if j ∈ cell A then (1 : ℤ) else 0 := by
      intro j _
      rw [sum_boole]
      refine congrArg (fun s : Finset (Finset (Fin 49)) => (s.card : ℤ)) ?_
      ext A
      simp only [mem_filter, mem_cell]
      tauto
    rw [sum_congr rfl hstep, sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_boole]
    refine congrArg (fun s : Finset (Fin 48) => (s.card : ℤ)) ?_
    ext j
    simp only [mem_filter, mem_inter]
    tauto
  have hF0_through_card : ∀ i : Fin 48, ((F0 F).filter fun A => i.succ ∈ A).card = 13 := by
    intro i
    have hflt : (F0 F).filter (fun A => i.succ ∈ A) = F.filter (fun A => p0 ∈ A ∧ i.succ ∈ A) := by
      ext A; simp only [F0, FAt, mem_filter]; tauto
    rw [hflt, hpairs p0 i.succ (Fin.succ_ne_zero i).symm]
  have hT_row : ∀ i, ∑ j : Fin 48, T i j = 156 := by
    intro i
    rw [hT_sum_subset i univ]
    have ht : ∀ A ∈ (F0 F).filter (fun A => i.succ ∈ A), ((cell A ∩ univ).card : ℤ) = 12 := by
      intro A hA
      have hA0 : A ∈ F0 F := (mem_filter.mp hA).1
      rw [inter_univ, cell_card_of_mem_zero (mem_FAt F |>.mp hA0).2 (hF.1 A (mem_FAt F |>.mp hA0).1)]
      norm_num
    rw [sum_congr rfl ht, sum_const, hF0_through_card i]
    norm_num
  have hG_row : ∀ i, ∑ j : Fin 48, G i j = 0 := by
    intro i
    simp only [hGdef, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, if_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hT_row i]
    norm_num
  -- Cell sum of T and G for any A ∈ F0 F
  have hT_cell_sum : ∀ A ∈ F0 F, ∀ i : Fin 48,
      ∑ j ∈ cell A, T i j = (if i.succ ∈ A then (12 : ℤ) else 0) + 36 := by
    intro A hA i
    rw [hT_sum_subset i (cell A)]
    obtain ⟨B0, ⟨hB0P, hiB0⟩, hB0uniq⟩ :=
      pencil_existsUnique_mem F hF hreg hpairs hpencil hA (Fin.succ_ne_zero i)
    have hB0_mem : B0 ∈ (F0 F).filter (fun B => i.succ ∈ B) :=
      mem_filter.mpr ⟨(mem_filter.mp hB0P).1, hiB0⟩
    rw [← add_sum_erase _ _ hB0_mem]
    have hB0_val : ((cell B0 ∩ cell A).card : ℤ) = if i.succ ∈ A then 12 else 0 := by
      by_cases hiA : i.succ ∈ A
      · have heq : B0 = A := (hB0uniq A ⟨mem_pencil_self F hA, hiA⟩).symm
        rw [if_pos hiA, heq, inter_self,
          cell_card_of_mem_zero (mem_FAt F |>.mp hA).2 (hF.1 A (mem_FAt F |>.mp hA).1)]
        norm_num
      · rw [if_neg hiA]
        have hne : B0 ≠ A := fun h => hiA (h ▸ hiB0)
        have hAB0 : A ∩ B0 = {p0} := by
          rcases (mem_filter.mp hB0P).2 with rfl | h
          · exact (hne rfl).elim
          · exact h
        rw [inter_comm, cell_inter_card_of_mem_zero (mem_FAt F |>.mp hA).2
          (mem_FAt F |>.mp (mem_filter.mp hB0P).1).2, hAB0, card_singleton]
        norm_num
    have hrest : ∀ B ∈ ((F0 F).filter fun B => i.succ ∈ B).erase B0,
        ((cell B ∩ cell A).card : ℤ) = 3 := by
      intro B hB
      have hB_flt := mem_of_mem_erase hB
      have hBF0 := (mem_filter.mp hB_flt).1
      have hiB := (mem_filter.mp hB_flt).2
      have hnotP : B ∉ pencil F p0 A := fun hBP =>
        ne_of_mem_erase hB (hB0uniq B ⟨hBP, hiB⟩)
      have h4 := inter_card_four_of_not_mem_pencil F hF hA hBF0 hnotP
      rw [inter_comm, cell_inter_card_of_mem_zero (mem_FAt F |>.mp hA).2
        (mem_FAt F |>.mp hBF0).2, h4]
      norm_num
    rw [hB0_val, sum_congr rfl hrest, sum_const, card_erase_of_mem hB0_mem, hF0_through_card i]
    norm_num
  have hG_cell_sum : ∀ A ∈ F0 F, ∀ i : Fin 48, ∑ j ∈ cell A, G i j = 0 := by
    intro A hA i
    simp only [hGdef, sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul,
      mem_cell, hT_cell_sum A hA i,
      cell_card_of_mem_zero (mem_FAt F |>.mp hA).2 (hF.1 A (mem_FAt F |>.mp hA).1)]
    split_ifs <;> norm_num
  -- Frame identity G^2 = 12 * G
  have hT_sq : ∀ i j, ∑ k : Fin 48, T i k * T k j = 12 * T i j + 468 := by
    intro i j
    have h1 : ∀ k : Fin 48, T i k * T k j =
        ∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), (if k ∈ cell A then (1 : ℤ) else 0) * T k j := by
      intro k
      rw [← sum_mul]
      congr 1
      dsimp [T, Tmat]
      rw [sum_boole]
      refine congrArg (fun s : Finset (Finset (Fin 49)) => (s.card : ℤ)) ?_
      ext A; simp only [mem_filter, mem_cell]; tauto
    rw [sum_congr rfl (fun k _ => h1 k), sum_comm]
    have h2 : ∀ A ∈ (F0 F).filter (fun A => i.succ ∈ A),
        ∑ k : Fin 48, (if k ∈ cell A then (1 : ℤ) else 0) * T k j =
        (if j.succ ∈ A then (12 : ℤ) else 0) + 36 := by
      intro A hA
      have hite : ∀ k : Fin 48,
          (if k ∈ cell A then (1 : ℤ) else 0) * T k j = if k ∈ cell A then T j k else 0 := by
        intro k
        split_ifs
        · rw [one_mul, hT_symm]
        · rw [zero_mul]
      rw [sum_congr rfl (fun k _ => hite k), ← sum_filter, filter_mem_eq_inter, univ_inter]
      exact hT_cell_sum A (mem_filter.mp hA).1 j
    rw [sum_congr rfl h2, sum_add_distrib, sum_const, hF0_through_card i]
    have hsum_ite : ∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), (if j.succ ∈ A then (12 : ℤ) else 0) =
        12 * T i j := by
      have : ∀ A ∈ (F0 F).filter (fun A => i.succ ∈ A),
          (if j.succ ∈ A then (12 : ℤ) else 0) = 12 * (if j.succ ∈ A then (1 : ℤ) else 0) := by
        intro A _; split_ifs <;> norm_num
      rw [sum_congr rfl this, ← mul_sum, sum_boole]
      refine congrArg (fun s : Finset (Finset (Fin 49)) => (12 : ℤ) * (s.card : ℤ)) ?_
      ext A; simp only [mem_filter]; tauto
    rw [hsum_ite]
    norm_num
  have hG_frame : ∀ i j, ∑ k : Fin 48, G i k * G k j = 12 * G i j := by
    intro i j
    have hexp : ∀ k : Fin 48, G i k * G k j =
        (if i = k then (12 : ℤ) else 0) * (if k = j then 12 else 0)
        + 3 * (if i = k then (12 : ℤ) else 0)
        - (if i = k then (12 : ℤ) else 0) * T k j
        + 3 * (if k = j then (12 : ℤ) else 0)
        + 9
        - 3 * T k j
        - T i k * (if k = j then (12 : ℤ) else 0)
        - 3 * T i k
        + T i k * T k j := by
      intro k; simp only [hGdef]; ring
    rw [sum_congr rfl (fun k _ => hexp k)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      hT_row i, hT_sq i j]
    have hTkj : ∑ k : Fin 48, T k j = 156 := by
      simp_rw [hT_symm _ j]; exact hT_row j
    have hd1 : ∑ k : Fin 48, (if i = k then (12 : ℤ) else 0) * (if k = j then 12 else 0) =
        if i = j then 144 else 0 := by
      have : ∀ k : Fin 48, (if i = k then (12 : ℤ) else 0) * (if k = j then 12 else 0) =
          if k = i then (if i = j then 144 else 0) else 0 := by
        intro k
        by_cases hki : k = i
        · rw [hki]; by_cases hij : i = j <;> simp [hij]
        · have hik : i ≠ k := Ne.symm hki
          simp [hki, hik]
      rw [sum_congr rfl (fun k _ => this k), sum_ite_eq']
      simp
    have hd2 : ∑ k : Fin 48, (if i = k then (12 : ℤ) else 0) = 12 := by
      simp [sum_ite_eq]
    have hd3 : ∑ k : Fin 48, (if i = k then (12 : ℤ) else 0) * T k j = 12 * T i j := by
      have : ∀ k : Fin 48, (if i = k then (12 : ℤ) else 0) * T k j =
          if k = i then 12 * T i j else 0 := by
        intro k
        by_cases hki : k = i
        · rw [hki]; simp
        · simp [hki, Ne.symm hki]
      rw [sum_congr rfl (fun k _ => this k), sum_ite_eq']
      simp
    have hd4 : ∑ k : Fin 48, (if k = j then (12 : ℤ) else 0) = 12 := by
      simp [sum_ite_eq']
    have hd5 : ∑ k : Fin 48, T i k * (if k = j then (12 : ℤ) else 0) = 12 * T i j := by
      have : ∀ k : Fin 48, T i k * (if k = j then (12 : ℤ) else 0) =
          if k = j then 12 * T i j else 0 := by
        intro k
        by_cases hkj : k = j
        · rw [hkj]; simp [mul_comm]
        · simp [hkj]
      rw [sum_congr rfl (fun k _ => this k), sum_ite_eq']
      simp
    rw [hd1, hd2, hd3, hd4, hd5, hTkj]
    simp only [hGdef]
    split_ifs <;> ring
  -- External block properties: card 13, intersection <= 4, res mod 3 = 2, inc = 2
  have hX_card : ∀ b, (X b).card = 13 := by
    intro b
    have hb := (eX b).property
    exact cell_card_of_not_mem_zero (mem_filter.mp hb).2 (hF.1 _ (mem_filter.mp hb).1)
  have hX_inter : ∀ b₁ b₂, b₁ ≠ b₂ → (X b₁ ∩ X b₂).card ≤ 4 := by
    intro b₁ b₂ hne
    have h1 := (eX b₁).property
    have h2 := (eX b₂).property
    rw [cell_inter_card_of_not_mem_zero (mem_filter.mp h2).2]
    have hneB : (eX b₁).val ≠ (eX b₂).val := fun h => hne (eX.injective (Subtype.ext h))
    rcases hF.2 _ (mem_filter.mp h1).1 _ (mem_filter.mp h2).1 hneB with h | h <;> omega
  have hX_res : ∀ b i, (∑ j ∈ X b, G i j) % 3 = 2 := by
    intro b i
    have hb := (eX b).property
    have hsumG : ∑ j ∈ X b, G i j =
        (if i ∈ X b then (12 : ℤ) else 0) + 39 - ∑ j ∈ X b, T i j := by
      simp only [hGdef, sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul, hX_card b]
      norm_num
    rw [hsumG, hT_sum_subset i (X b)]
    have hmod : (∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), ((cell A ∩ X b).card : ℤ)) % 3 = 1 := by
      have hterm : ∀ A ∈ (F0 F).filter (fun A => i.succ ∈ A),
          ((cell A ∩ X b).card : ℤ) % 3 = 1 := by
        intro A hA
        have hAF : A ∈ F := (mem_FAt F |>.mp (mem_filter.mp hA).1).1
        have hA0 : p0 ∈ A := (mem_FAt F |>.mp (mem_filter.mp hA).1).2
        have hne : A ≠ (eX b).val := fun h => (mem_filter.mp hb).2 (h ▸ hA0)
        rw [cell_inter_card_of_not_mem_zero (mem_filter.mp hb).2]
        rcases hF.2 A hAF (eX b).val (mem_filter.mp hb).1 hne with h1 | h4
        · rw [h1]; norm_num
        · rw [h4]; norm_num
      have hsum_mod : (∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), ((cell A ∩ X b).card : ℤ)) % 3 =
          (∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), (((cell A ∩ X b).card : ℤ) % 3)) % 3 := by
        rw [Finset.sum_int_mod]
      rw [hsum_mod, sum_congr rfl hterm, sum_const, hF0_through_card i]
      norm_num
    split_ifs <;> omega
  -- Unique tangent in F0 F for each external block B and point q ∈ B
  have hunique_tangent : ∀ B ∈ Fext F, ∀ q ∈ B,
      ∃! A, A ∈ F0 F ∧ q ∈ A ∧ (A ∩ B).card = 1 := by
    intro B hB
    have hBF : B ∈ F := (mem_filter.mp hB).1
    have hBp0 : p0 ∉ B := (mem_filter.mp hB).2
    have hBcard : B.card = 13 := hF.1 B hBF
    let S : Finset (Finset (Fin 49)) := (F0 F).filter fun A => (A ∩ B).card = 1
    have hS_sum : ∑ A ∈ F0 F, (A ∩ B).card = 169 := by
      have h1 : ∑ A ∈ F0 F, (A ∩ B).card = ∑ q ∈ B, ((F0 F).filter fun A => q ∈ A).card := by
        simp only [card_eq_sum_ones]
        have hL : ∀ A ∈ F0 F, ∑ q ∈ A ∩ B, 1 = ∑ q ∈ B, if q ∈ A then 1 else 0 := by
          intro A _
          rw [← sum_filter]; congr 1; ext q; simp only [mem_inter, mem_filter]; tauto
        rw [sum_congr rfl hL, sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_filter]
      rw [h1]
      have ht : ∀ q ∈ B, ((F0 F).filter fun A => q ∈ A).card = 13 := by
        intro q hq
        have hqp0 : p0 ≠ q := fun h => hBp0 (h ▸ hq)
        have hflt : (F0 F).filter (fun A => q ∈ A) = F.filter (fun A => p0 ∈ A ∧ q ∈ A) := by
          ext A; simp only [F0, FAt, mem_filter]; tauto
        rw [hflt, hpairs p0 q hqp0]
      rw [sum_congr rfl ht, sum_const, hBcard]
      norm_num
    have hS_card : S.card = 13 := by
      have hsplit : F0 F = S ∪ (F0 F \ S) := by
        ext A; simp only [mem_union, mem_sdiff, S, mem_filter]; tauto
      have hdisj : Disjoint S (F0 F \ S) := disjoint_sdiff
      have h2 := hS_sum
      rw [hsplit, sum_union hdisj] at h2
      have h1s : ∑ A ∈ S, (A ∩ B).card = S.card := by
        have ht : ∀ A ∈ S, (A ∩ B).card = 1 := fun A hA => (mem_filter.mp hA).2
        rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_one]
      have h4s : ∑ A ∈ F0 F \ S, (A ∩ B).card = 4 * (F0 F \ S).card := by
        have ht : ∀ A ∈ F0 F \ S, (A ∩ B).card = 4 := by
          intro A hA
          have hAF0 := (mem_sdiff.mp hA).1
          have hnotS := (mem_sdiff.mp hA).2
          have hne : A ≠ B := fun h => hBp0 (h ▸ (mem_FAt F |>.mp hAF0).2)
          rcases hF.2 A (mem_FAt F |>.mp hAF0).1 B hBF hne with h1 | h4
          · exfalso; exact hnotS (mem_filter.mpr ⟨hAF0, h1⟩)
          · exact h4
        rw [sum_congr rfl ht, sum_const, smul_eq_mul, mul_comm]
      rw [h1s, h4s] at h2
      have hsub : S ⊆ F0 F := filter_subset _ _
      have hsdiff : (F0 F \ S).card = (F0 F).card - S.card := by
        rw [card_sdiff, inter_eq_left.mpr hsub]
      have hle : S.card ≤ (F0 F).card := card_le_card hsub
      omega
    have hatmost : ∀ q ∈ B, ∀ A₁ ∈ S, ∀ A₂ ∈ S, q ∈ A₁ → q ∈ A₂ → A₁ = A₂ := by
      intro q hq A₁ hA₁ A₂ hA₂ hq1 hq2
      by_contra hne
      have hA₁F0 := (mem_filter.mp hA₁).1
      have hA₂F0 := (mem_filter.mp hA₂).1
      have h1 : A₁ ∩ B = {q} := inter_eq_singleton_of_card_one hq1 hq (mem_filter.mp hA₁).2
      have h2 : B ∩ A₂ = {q} := by
        rw [inter_comm]
        exact inter_eq_singleton_of_card_one hq2 hq (mem_filter.mp hA₂).2
      have hc1 := hpencil A₁ (mem_FAt F |>.mp hA₁F0).1 B hBF A₂ (mem_FAt F |>.mp hA₂F0).1 q hne h1 h2
      have hqp0 : q ≠ p0 := fun h => hBp0 (h ▸ hq)
      have hpair : ({p0, q} : Finset (Fin 49)) ⊆ A₁ ∩ A₂ := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_FAt F |>.mp hA₁F0).2, (mem_FAt F |>.mp hA₂F0).2⟩
        · exact mem_inter.mpr ⟨hq1, hq2⟩
      have hle := card_le_card hpair
      rw [card_pair hqp0.symm, hc1] at hle
      omega
    have hpt : ∀ A ∈ S, ∃ q ∈ B, q ∈ A := by
      intro A hA
      have hne : (A ∩ B).Nonempty := Finset.card_pos.mp (by rw [(mem_filter.mp hA).2]; norm_num)
      obtain ⟨q, hq⟩ := hne
      exact ⟨q, (mem_inter.mp hq).2, (mem_inter.mp hq).1⟩
    let phi : Finset (Fin 49) → Fin 49 := fun A =>
      if h : A ∈ S then (hpt A h).choose else p0
    have hphi_mem : ∀ A ∈ S, phi A ∈ B ∧ phi A ∈ A := by
      intro A hA
      dsimp [phi]
      rw [dif_pos hA]
      exact (hpt A hA).choose_spec
    have hphi_inj : Set.InjOn phi (S : Set (Finset (Fin 49))) := by
      intro A₁ hA₁ A₂ hA₂ heq
      have h1 := hphi_mem A₁ hA₁
      have h2 := hphi_mem A₂ hA₂
      exact hatmost (phi A₁) h1.1 A₁ hA₁ A₂ hA₂ h1.2 (heq ▸ h2.2)
    have himg_eq : S.image phi = B := by
      apply eq_of_subset_of_card_le
      · intro q hq
        rcases mem_image.mp hq with ⟨A, hA, rfl⟩
        exact (hphi_mem A hA).1
      · rw [card_image_of_injOn hphi_inj, hS_card, hBcard]
    intro q hq
    have hqimg : q ∈ S.image phi := himg_eq.symm ▸ hq
    rcases mem_image.mp hqimg with ⟨A, hA, rfl⟩
    refine ⟨A, ⟨(mem_filter.mp hA).1, (hphi_mem A hA).2, (mem_filter.mp hA).2⟩, ?_⟩
    intro A' ⟨hA'F0, hqA', hA'1⟩
    exact hatmost (phi A) (hphi_mem A hA).1 A' (mem_filter.mpr ⟨hA'F0, hA'1⟩) A hA hqA' (hphi_mem A hA).2
  have hX_inc : ∀ b, ∀ i ∈ X b, ∑ j ∈ X b, G i j = 2 := by
    intro b i hi
    have hb := (eX b).property
    have hiB : i.succ ∈ (eX b).val := mem_cell.mp hi
    obtain ⟨A0, ⟨hA0F0, hiA0, hA01⟩, hA0uniq⟩ := hunique_tangent (eX b).val hb i.succ hiB
    have hsumG : ∑ j ∈ X b, G i j = 12 + 39 - ∑ j ∈ X b, T i j := by
      simp only [hGdef, sum_sub_distrib, sum_add_distrib, sum_ite_eq, hi, if_true,
        sum_const, nsmul_eq_mul, hX_card b]
      norm_num
    rw [hsumG, hT_sum_subset i (X b)]
    have hA0_mem : A0 ∈ (F0 F).filter (fun A => i.succ ∈ A) := mem_filter.mpr ⟨hA0F0, hiA0⟩
    rw [← add_sum_erase _ _ hA0_mem]
    have hA0_val : ((cell A0 ∩ X b).card : ℤ) = 1 := by
      rw [cell_inter_card_of_not_mem_zero (mem_filter.mp hb).2, hA01]
      norm_num
    have hrest : ∀ A ∈ ((F0 F).filter fun A => i.succ ∈ A).erase A0,
        ((cell A ∩ X b).card : ℤ) = 4 := by
      intro A hA
      have hAF0 := (mem_filter.mp (mem_of_mem_erase hA)).1
      have hiA := (mem_filter.mp (mem_of_mem_erase hA)).2
      have hneB : A ≠ (eX b).val := fun h => (mem_filter.mp hb).2 (h ▸ (mem_FAt F |>.mp hAF0).2)
      rw [cell_inter_card_of_not_mem_zero (mem_filter.mp hb).2]
      rcases hF.2 A (mem_FAt F |>.mp hAF0).1 (eX b).val (mem_filter.mp hb).1 hneB with h1 | h4
      · exfalso; exact ne_of_mem_erase hA (hA0uniq A ⟨hAF0, hiA, h1⟩)
      · rw [h4]; norm_num
    rw [hA0_val, sum_congr rfl hrest, sum_const, card_erase_of_mem hA0_mem, hF0_through_card i]
    norm_num
  exact ⟨hG_symm, hG_diag, hG_row, hG_cell_sum, hG_frame, hT_sum_subset, hX_card, hX_inter, hX_res, hX_inc⟩

lemma irr_partition (F : Finset (Finset (Fin 49)))
    (eX : Fin 144 ≃ Fext F)
    (hG_symm : ∀ i j, Gmat F i j = Gmat F j i)
    (hG_diag : ∀ i, Gmat F i i = 2)
    (hG_row : ∀ i, ∑ j, Gmat F i j = 0)
    (hG_cell_sum : ∀ A ∈ F0 F, ∀ i : Fin 48, ∑ j ∈ cell A, Gmat F i j = 0)
    (hG_frame : ∀ i j, ∑ k, Gmat F i k * Gmat F k j = 12 * Gmat F i j)
    (hX_res : ∀ b i, (∑ j ∈ cell (eX b).val, Gmat F i j) % 3 = 2)
    (hX_inc : ∀ b, ∀ i ∈ cell (eX b).val, ∑ j ∈ cell (eX b).val, Gmat F i j = 2)
    (U : Finset (Fin 48)) (hU : U.card = 12)
    (hzero_out : ∀ i ∈ U, ∀ j ∉ U, Gmat F i j = 0) :
    ∃ U1 U2 U3 : Finset (Fin 48),
      U1 ⊆ U ∧ U2 ⊆ U ∧ U3 ⊆ U ∧
      U1.card = 4 ∧ U2.card = 4 ∧ U3.card = 4 ∧
      (∀ i ∈ U, ∑ j ∈ U, Gmat F i j = 0) ∧
      (∀ A ∈ F0 F,
        (cell A ∩ U1).card = (cell A ∩ U2).card ∧
        (cell A ∩ U1).card = (cell A ∩ U3).card ∧
        (cell A ∩ U).card = 3 * (cell A ∩ U1).card) ∧
      (∀ b : Fin 144,
        ((cell (eX b).val ∩ U1).card + (cell (eX b).val ∩ U2).card + (cell (eX b).val ∩ U3).card = 1 ∧
          (cell (eX b).val ∩ U1).card % 2 + (cell (eX b).val ∩ U2).card % 2 + (cell (eX b).val ∩ U3).card % 2 = 1) ∨
        ((cell (eX b).val ∩ U1).card + (cell (eX b).val ∩ U2).card + (cell (eX b).val ∩ U3).card = 4 ∧
          (cell (eX b).val ∩ U1).card % 2 = 0 ∧ (cell (eX b).val ∩ U2).card % 2 = 0 ∧ (cell (eX b).val ∩ U3).card % 2 = 0)) := by
  classical
  set G := Gmat F
  set X : Fin 144 → Finset (Fin 48) := fun b => cell (eX b).val
  have hG_U_row : ∀ i ∈ U, ∑ j ∈ U, G i j = 0 := by
    intro i hi
    have := hG_row i
    rw [← sum_subset (subset_univ U) (fun j _ hj => hzero_out i hi j hj)] at this
    exact this
  have hG_U_frame : ∀ i ∈ U, ∀ j ∈ U, ∑ k ∈ U, G i k * G k j = 12 * G i j := by
    intro i hi j hj
    have := hG_frame i j
    rw [← sum_subset (subset_univ U) (fun k _ hk => by rw [hzero_out i hi k hk, zero_mul])] at this
    exact this
  have hG_bounds : ∀ i ∈ U, ∀ j ∈ U, -1 ≤ G i j ∧ G i j ≤ 2 := by
    intro i hi j hj
    have hsq_sub : 0 ≤ ∑ k ∈ U, (G i k - G j k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
    have hsq_sub_eq : ∑ k ∈ U, (G i k - G j k) ^ 2 = 24 * (2 - G i j) := by
      have hex : ∀ k ∈ U, (G i k - G j k) ^ 2 = G i k * G k i - 2 * (G i k * G k j) + G j k * G k j := by
        intro k _; rw [hG_symm k i, hG_symm k j]; ring
      rw [sum_congr rfl hex, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        hG_U_frame i hi i hi, hG_U_frame i hi j hj, hG_U_frame j hj j hj, hG_diag i, hG_diag j]
      ring
    have hle2 : G i j ≤ 2 := by linarith
    have hsq_add : 0 ≤ ∑ k ∈ U, (G i k + G j k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
    have hsq_add_eq : ∑ k ∈ U, (G i k + G j k) ^ 2 = 24 * (2 + G i j) := by
      have hex : ∀ k ∈ U, (G i k + G j k) ^ 2 = G i k * G k i + 2 * (G i k * G k j) + G j k * G k j := by
        intro k _; rw [hG_symm k i, hG_symm k j]; ring
      rw [sum_congr rfl hex, sum_add_distrib, sum_add_distrib, ← mul_sum,
        hG_U_frame i hi i hi, hG_U_frame i hi j hj, hG_U_frame j hj j hj, hG_diag i, hG_diag j]
      ring
    have hge2 : -2 ≤ G i j := by linarith
    have hne_neg2 : G i j ≠ -2 := by
      intro hneg2
      rw [hneg2] at hsq_add_eq
      have hsum0 : ∑ k ∈ U, (G i k + G j k) ^ 2 = 0 := by linarith
      have hall0 : ∀ k ∈ U, G j k = -G i k := by
        intro k hk
        have hk0 : (G i k + G j k) ^ 2 = 0 :=
          (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp hsum0 k hk
        have hlin : G i k + G j k = 0 := sq_eq_zero_iff.mp hk0
        omega
      have hall_all : ∀ k : Fin 48, G j k = -G i k := by
        intro k
        by_cases hk : k ∈ U
        · exact hall0 k hk
        · rw [hzero_out i hi k hk, hzero_out j hj k hk]; norm_num
      have h0 : Fin 144 := ⟨0, by norm_num⟩
      have hsum_neg : ∑ k ∈ X h0, G j k = -(∑ k ∈ X h0, G i k) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun k _ => hall_all k
      have hr1 : (∑ k ∈ X h0, G i k) % 3 = 2 := hX_res h0 i
      have hr2 : (∑ k ∈ X h0, G j k) % 3 = 2 := hX_res h0 j
      rw [hsum_neg] at hr2
      omega
    omega
  have hG_U_vals : ∀ i ∈ U, (U.filter fun j => G i j = 2).card = 4 ∧
      ∀ j ∈ U, G i j = 2 ∨ G i j = -1 := by
    intro i hi
    let S2 := U.filter fun j => G i j = 2
    let S1 := U.filter fun j => G i j = 1
    let S0 := U.filter fun j => G i j = 0
    let Sn := U.filter fun j => G i j = -1
    have hpart : ∀ j ∈ U, G i j = 2 ∨ G i j = 1 ∨ G i j = 0 ∨ G i j = -1 := by
      intro j hj; have := hG_bounds i hi j hj; omega
    have hcnt : (S2.card : ℤ) + S1.card + S0.card + Sn.card = 12 := by
      have hsum_one : ∑ j ∈ U, (1 : ℤ) =
          ∑ j ∈ U, ((if G i j = 2 then (1 : ℤ) else 0) +
            (if G i j = 1 then 1 else 0) + (if G i j = 0 then 1 else 0) +
            (if G i j = -1 then 1 else 0)) := by
        refine sum_congr rfl fun j hj => ?_
        rcases hpart j hj with h | h | h | h <;> simp [h]
      simp only [sum_const, nsmul_eq_mul, mul_one, hU, sum_add_distrib, sum_boole] at hsum_one
      exact hsum_one.symm
    have hlin : 2 * (S2.card : ℤ) + S1.card - Sn.card = 0 := by
      have hsum_g : ∑ j ∈ U, G i j =
          ∑ j ∈ U, (2 * (if G i j = 2 then (1 : ℤ) else 0) +
            (if G i j = 1 then 1 else 0) - (if G i j = -1 then 1 else 0)) := by
        refine sum_congr rfl fun j hj => ?_
        rcases hpart j hj with h | h | h | h <;> simp [h]
      rw [hG_U_row i hi] at hsum_g
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole] at hsum_g
      exact hsum_g.symm
    have hsq : 4 * (S2.card : ℤ) + S1.card + Sn.card = 24 := by
      have hsum_sq : ∑ j ∈ U, G i j * G j i =
          ∑ j ∈ U, (4 * (if G i j = 2 then (1 : ℤ) else 0) +
            (if G i j = 1 then 1 else 0) + (if G i j = -1 then 1 else 0)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hG_symm j i]
        rcases hpart j hj with h | h | h | h <;> simp [h]
      rw [hG_U_frame i hi i hi, hG_diag i] at hsum_sq
      simp only [sum_add_distrib, ← mul_sum, sum_boole] at hsum_sq
      linarith
    have hS2 : S2.card = 4 := by omega
    have hS1 : S1.card = 0 := by omega
    have hS0 : S0.card = 0 := by omega
    refine ⟨hS2, fun j hj => ?_⟩
    rcases hpart j hj with h | h | h | h
    · exact Or.inl h
    · exfalso; have hmem : j ∈ S1 := mem_filter.mpr ⟨hj, h⟩; have := card_pos.mpr ⟨j, hmem⟩; omega
    · exfalso; have hmem : j ∈ S0 := mem_filter.mpr ⟨hj, h⟩; have := card_pos.mpr ⟨j, hmem⟩; omega
    · exact Or.inr h
  have hG_eq_rows : ∀ i ∈ U, ∀ j ∈ U, G i j = 2 → ∀ k ∈ U, G i k = G j k := by
    intro i hi j hj h2
    have hsq_sub_eq : ∑ k ∈ U, (G i k - G j k) ^ 2 = 0 := by
      have hex : ∀ k ∈ U, (G i k - G j k) ^ 2 = G i k * G k i - 2 * (G i k * G k j) + G j k * G k j := by
        intro k _; rw [hG_symm k i, hG_symm k j]; ring
      rw [sum_congr rfl hex, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        hG_U_frame i hi i hi, hG_U_frame i hi j hj, hG_U_frame j hj j hj, hG_diag i, hG_diag j, h2]
      ring
    intro k hk
    have hk0 : (G i k - G j k) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp hsq_sub_eq k hk
    have hlin : G i k - G j k = 0 := sq_eq_zero_iff.mp hk0
    omega
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let U1 := U.filter fun j => G u1 j = 2
  have hU1_card : U1.card = 4 := (hG_U_vals u1 hu1).1
  have hU1_sub : U1 ⊆ U := filter_subset _ _
  have hU_minus_1 : (U \ U1).card = 8 := by
    rw [card_sdiff, inter_eq_left.mpr hU1_sub, hU, hU1_card]
  obtain ⟨u2, hu2_s⟩ := Finset.card_pos.mp (by omega : 0 < (U \ U1).card)
  have hu2 : u2 ∈ U := (mem_sdiff.mp hu2_s).1
  have hu2_n1 : G u1 u2 ≠ 2 := fun h => (mem_sdiff.mp hu2_s).2 (mem_filter.mpr ⟨hu2, h⟩)
  let U2 := U.filter fun j => G u2 j = 2
  have hU2_card : U2.card = 4 := (hG_U_vals u2 hu2).1
  have hU2_sub : U2 ⊆ U := filter_subset _ _
  have hdisj12 : Disjoint U1 U2 := by
    rw [disjoint_left]
    intro j hj1 hj2
    have hrow := hG_eq_rows u1 hu1 j (mem_filter.mp hj1).1 (mem_filter.mp hj1).2 u2 hu2
    rw [hG_symm j u2, (mem_filter.mp hj2).2] at hrow
    exact hu2_n1 hrow
  have hU12_sub : U1 ∪ U2 ⊆ U := union_subset hU1_sub hU2_sub
  have hU_minus_12 : (U \ (U1 ∪ U2)).card = 4 := by
    rw [card_sdiff, inter_eq_left.mpr hU12_sub, card_union_of_disjoint hdisj12, hU, hU1_card, hU2_card]
  obtain ⟨u3, hu3_s⟩ := Finset.card_pos.mp (by omega : 0 < (U \ (U1 ∪ U2)).card)
  have hu3 : u3 ∈ U := (mem_sdiff.mp hu3_s).1
  have hu3_n1 : G u1 u3 ≠ 2 := fun h => (mem_sdiff.mp hu3_s).2 (mem_union_left _ (mem_filter.mpr ⟨hu3, h⟩))
  have hu3_n2 : G u2 u3 ≠ 2 := fun h => (mem_sdiff.mp hu3_s).2 (mem_union_right _ (mem_filter.mpr ⟨hu3, h⟩))
  let U3 := U.filter fun j => G u3 j = 2
  have hU3_card : U3.card = 4 := (hG_U_vals u3 hu3).1
  have hU3_sub : U3 ⊆ U := filter_subset _ _
  have hdisj13 : Disjoint U1 U3 := by
    rw [disjoint_left]
    intro j hj1 hj3
    have hrow := hG_eq_rows u1 hu1 j (hU1_sub hj1) (mem_filter.mp hj1).2 u3 hu3
    rw [hG_symm j u3, (mem_filter.mp hj3).2] at hrow
    exact hu3_n1 hrow
  have hdisj23 : Disjoint U2 U3 := by
    rw [disjoint_left]
    intro j hj2 hj3
    have hrow := hG_eq_rows u2 hu2 j (hU2_sub hj2) (mem_filter.mp hj2).2 u3 hu3
    rw [hG_symm j u3, (mem_filter.mp hj3).2] at hrow
    exact hu3_n2 hrow
  have hU_union : U1 ∪ U2 ∪ U3 = U := by
    apply eq_of_subset_of_card_le (union_subset hU12_sub hU3_sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      card_union_of_disjoint hdisj12, hU1_card, hU2_card, hU3_card, hU]
  have hG_on_U : ∀ (S : Finset (Fin 48)),
      (∑ j ∈ S, G u1 j = 2 * ((S ∩ U1).card : ℤ) - (S ∩ U2).card - (S ∩ U3).card) ∧
      (∑ j ∈ S, G u2 j = 2 * ((S ∩ U2).card : ℤ) - (S ∩ U1).card - (S ∩ U3).card) ∧
      (∑ j ∈ S, G u3 j = 2 * ((S ∩ U3).card : ℤ) - (S ∩ U1).card - (S ∩ U2).card) := by
    intro S
    have haux : ∀ (u : Fin 48) (hu : u ∈ U) (Ua Ub Uc : Finset (Fin 48)),
        Ua = U.filter (fun j => G u j = 2) → Ua ∪ Ub ∪ Uc = U →
        Disjoint Ua Ub → Disjoint Ua Uc → Disjoint Ub Uc →
        ∑ j ∈ S, G u j = 2 * ((S ∩ Ua).card : ℤ) - (S ∩ Ub).card - (S ∩ Uc).card := by
      intro u hu Ua Ub Uc hUa hun hab hac hbc
      have hS_split : ∑ j ∈ S, G u j = ∑ j ∈ S ∩ U, G u j := by
        rw [← sum_subset inter_subset_left]
        intro j hj hjn
        exact hzero_out u hu j (fun hju => hjn (mem_inter.mpr ⟨hj, hju⟩))
      rw [hS_split, ← hun, inter_union_distrib_left, inter_union_distrib_left]
      have hd1 : Disjoint (S ∩ Ua) (S ∩ Ub) := hab.mono inter_subset_right inter_subset_right
      have hd2 : Disjoint (S ∩ Ua ∪ S ∩ Ub) (S ∩ Uc) :=
        disjoint_union_left.mpr ⟨hac.mono inter_subset_right inter_subset_right,
          hbc.mono inter_subset_right inter_subset_right⟩
      rw [sum_union hd2, sum_union hd1]
      have ha : ∑ j ∈ S ∩ Ua, G u j = 2 * ((S ∩ Ua).card : ℤ) := by
        have ht : ∀ j ∈ S ∩ Ua, G u j = 2 := fun j hj => by
          have := (mem_inter.mp hj).2; rw [hUa] at this; exact (mem_filter.mp this).2
        rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, mul_comm]
      have hb : ∑ j ∈ S ∩ Ub, G u j = -((S ∩ Ub).card : ℤ) := by
        have ht : ∀ j ∈ S ∩ Ub, G u j = -1 := fun j hj => by
          have hjU : j ∈ U := hun ▸ mem_union_left _ (mem_union_right _ (mem_inter.mp hj).2)
          rcases (hG_U_vals u hu).2 j hjU with h2 | hm1
          · exfalso
            have hja : j ∈ Ua := by rw [hUa]; exact mem_filter.mpr ⟨hjU, h2⟩
            exact disjoint_left.mp hab hja (mem_inter.mp hj).2
          · exact hm1
        rw [sum_congr rfl ht, sum_const, nsmul_eq_mul]; ring
      have hc : ∑ j ∈ S ∩ Uc, G u j = -((S ∩ Uc).card : ℤ) := by
        have ht : ∀ j ∈ S ∩ Uc, G u j = -1 := fun j hj => by
          have hjU : j ∈ U := hun ▸ mem_union_right _ (mem_inter.mp hj).2
          rcases (hG_U_vals u hu).2 j hjU with h2 | hm1
          · exfalso
            have hja : j ∈ Ua := by rw [hUa]; exact mem_filter.mpr ⟨hjU, h2⟩
            exact disjoint_left.mp hac hja (mem_inter.mp hj).2
          · exact hm1
        rw [sum_congr rfl ht, sum_const, nsmul_eq_mul]; ring
      rw [ha, hb, hc]; ring
    refine ⟨haux u1 hu1 U1 U2 U3 rfl hU_union hdisj12 hdisj13 hdisj23,
      haux u2 hu2 U2 U1 U3 rfl (by rw [union_comm U2 U1]; exact hU_union) hdisj12.symm hdisj23 hdisj13,
      haux u3 hu3 U3 U1 U2 rfl (by rw [← hU_union]; ext x; simp only [mem_union]; tauto) hdisj13.symm hdisj23.symm hdisj12⟩
  have hcell_eq : ∀ A ∈ F0 F,
      (cell A ∩ U1).card = (cell A ∩ U2).card ∧
      (cell A ∩ U1).card = (cell A ∩ U3).card ∧
      (cell A ∩ U).card = 3 * (cell A ∩ U1).card := by
    intro A hA
    have ⟨e1, e2, e3⟩ := hG_on_U (cell A)
    rw [hG_cell_sum A hA u1] at e1
    rw [hG_cell_sum A hA u2] at e2
    rw [hG_cell_sum A hA u3] at e3
    have he12 : (cell A ∩ U1).card = (cell A ∩ U2).card := by omega
    have he13 : (cell A ∩ U1).card = (cell A ∩ U3).card := by omega
    have htot : (cell A ∩ U).card =
        (cell A ∩ U1).card + (cell A ∩ U2).card + (cell A ∩ U3).card := by
      rw [← hU_union, inter_union_distrib_left, inter_union_distrib_left,
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj13.mono inter_subset_right inter_subset_right,
          hdisj23.mono inter_subset_right inter_subset_right⟩),
        card_union_of_disjoint (hdisj12.mono inter_subset_right inter_subset_right)]
    exact ⟨he12, he13, by omega⟩
  have hext_shape : ∀ b : Fin 144,
      ((X b ∩ U1).card + (X b ∩ U2).card + (X b ∩ U3).card = 1 ∧
        (X b ∩ U1).card % 2 + (X b ∩ U2).card % 2 + (X b ∩ U3).card % 2 = 1) ∨
      ((X b ∩ U1).card + (X b ∩ U2).card + (X b ∩ U3).card = 4 ∧
        (X b ∩ U1).card % 2 = 0 ∧ (X b ∩ U2).card % 2 = 0 ∧ (X b ∩ U3).card % 2 = 0) := by
    intro b
    have ⟨e1, e2, e3⟩ := hG_on_U (X b)
    have hinc_u : ∀ (u : Fin 48) (hu : u ∈ U) (Ua : Finset (Fin 48)),
        Ua = U.filter (fun j => G u j = 2) → 0 < (X b ∩ Ua).card →
        ∑ j ∈ X b, G u j = 2 := by
      intro u hu Ua hUa hpos
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hjX := (mem_inter.mp hj).1
      have hjUa := (mem_inter.mp hj).2
      rw [hUa] at hjUa
      have hrow : ∀ k : Fin 48, G u k = G j k := by
        intro k
        by_cases hk : k ∈ U
        · exact hG_eq_rows u hu j (mem_filter.mp hjUa).1 (mem_filter.mp hjUa).2 k hk
        · rw [hzero_out u hu k hk, hzero_out j (mem_filter.mp hjUa).1 k hk]
      rw [sum_congr rfl (fun k _ => hrow k)]
      exact hX_inc b j hjX
    have hr1 : (2 * ((X b ∩ U1).card : ℤ) - (X b ∩ U2).card - (X b ∩ U3).card) % 3 = 2 := by
      rw [← e1]; exact hX_res b u1
    let b1 := (X b ∩ U1).card
    let b2 := (X b ∩ U2).card
    let b3 := (X b ∩ U3).card
    have hb1 : 0 < b1 → 2 * (b1 : ℤ) - b2 - b3 = 2 := fun h => by
      have := hinc_u u1 hu1 U1 rfl h; linarith
    have hb2 : 0 < b2 → 2 * (b2 : ℤ) - b1 - b3 = 2 := fun h => by
      have := hinc_u u2 hu2 U2 rfl h; linarith
    have hb3 : 0 < b3 → 2 * (b3 : ℤ) - b1 - b2 = 2 := fun h => by
      have := hinc_u u3 hu3 U3 rfl h; linarith
    by_cases h1 : 0 < b1 <;> by_cases h2 : 0 < b2 <;> by_cases h3 : 0 < b3
    · have := hb1 h1; have := hb2 h2; have := hb3 h3; omega
    · have := hb1 h1; have := hb2 h2; right; omega
    · have := hb1 h1; have := hb3 h3; right; omega
    · have := hb1 h1; left; omega
    · have := hb2 h2; have := hb3 h3; right; omega
    · have := hb2 h2; left; omega
    · have := hb3 h3; left; omega
    · omega
  exact ⟨U1, U2, U3, hU1_sub, hU2_sub, hU3_sub, hU1_card, hU2_card, hU3_card,
    hG_U_row, hcell_eq, hext_shape⟩

lemma gram_irr (F : Finset (Finset (Fin 49)))
    (hF : TwoIntersecting 49 13 1 4 F)
    (hreg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (hpairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (hpencil : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ p, A ≠ C →
      A ∩ B = {p} → B ∩ C = {p} → (A ∩ C).card = 1)
    (eX : Fin 144 ≃ Fext F)
    (hG_symm : ∀ i j, Gmat F i j = Gmat F j i)
    (hG_diag : ∀ i, Gmat F i i = 2)
    (hG_row : ∀ i, ∑ j, Gmat F i j = 0)
    (hG_cell_sum : ∀ A ∈ F0 F, ∀ i : Fin 48, ∑ j ∈ cell A, Gmat F i j = 0)
    (hG_frame : ∀ i j, ∑ k, Gmat F i k * Gmat F k j = 12 * Gmat F i j)
    (hT_sum_subset : ∀ (i : Fin 48) (S : Finset (Fin 48)),
      ∑ j ∈ S, Tmat F i j = ∑ A ∈ (F0 F).filter (fun A => i.succ ∈ A), ((cell A ∩ S).card : ℤ))
    (hX_res : ∀ b i, (∑ j ∈ cell (eX b).val, Gmat F i j) % 3 = 2)
    (hX_inc : ∀ b, ∀ i ∈ cell (eX b).val, ∑ j ∈ cell (eX b).val, Gmat F i j = 2) :
    ∀ U : Finset (Fin 48), U.card = 12 → ∃ i ∈ U, ∃ j ∉ U, Gmat F i j ≠ 0 := by
  classical
  let p0 : Fin 49 := 0
  set T := Tmat F
  set G := Gmat F
  have hGdef : ∀ i j, G i j = (if i = j then (12 : ℤ) else 0) + 3 - T i j := fun _ _ => rfl
  have hF0_card : (F0 F).card = 52 := hreg p0
  intro U hU
  by_contra h
  push Not at h
  obtain ⟨U1, U2, U3, hU1_sub, hU2_sub, hU3_sub, hU1_card, hU2_card, hU3_card,
      hG_U_row, hcell_eq, hext_shape⟩ :=
    irr_partition F eX hG_symm hG_diag hG_row hG_cell_sum hG_frame hX_res hX_inc U hU h
  have hno_one : ∀ A ∈ F0 F, (cell A ∩ U1).card ≠ 1 := by
    intro A hA hc1
    have ⟨h12, h13, htot⟩ := hcell_eq A hA
    have hAc : (cell A).card = 12 :=
      cell_card_of_mem_zero (mem_FAt F |>.mp hA).2 (hF.1 A (mem_FAt F |>.mp hA).1)
    have hdiff_pos : 0 < (cell A \ U).card := by
      have hsdiff : (cell A \ U).card = (cell A).card - (cell A ∩ U).card := by
        rw [card_sdiff, inter_comm]
      have hle : (cell A ∩ U).card ≤ (cell A).card := card_le_card inter_subset_left
      omega
    obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hdiff_pos
    have hq0A : q0.succ ∈ A := mem_cell.mp (mem_sdiff.mp hq0).1
    have hq0nU : q0 ∉ U := (mem_sdiff.mp hq0).2
    let q := q0.succ
    have hAq : A ∈ FAt F q := mem_filter.mpr ⟨(mem_FAt F |>.mp hA).1, hq0A⟩
    let P := pencil F q A
    have hP_card : P.card = 4 := pencil_card_four F hF hreg hpairs hAq
    have hAP : A ∈ P := mem_pencil_self F hAq
    have hP_erase_card : (P.erase A).card = 3 := by rw [card_erase_of_mem hAP, hP_card]
    have hP_ext : ∀ B ∈ P.erase A, B ∈ Fext F := by
      intro B hB
      have hBP := mem_of_mem_erase hB
      have hBF : B ∈ F := (mem_FAt F |>.mp (mem_filter.mp hBP).1).1
      refine mem_filter.mpr ⟨hBF, ?_⟩
      intro hp0B
      have hAB : A ∩ B = {q} := by
        rcases (mem_filter.mp hBP).2 with h | h
        · exact (ne_of_mem_erase hB h).elim
        · exact h
      have hp0_in : p0 ∈ A ∩ B := mem_inter.mpr ⟨(mem_FAt F |>.mp hA).2, hp0B⟩
      rw [hAB, mem_singleton] at hp0_in
      exact Fin.succ_ne_zero q0 hp0_in.symm
    obtain ⟨B1, hB1⟩ := Finset.card_pos.mp (by omega : 0 < (P.erase A).card)
    have hP1_card : ((P.erase A).erase B1).card = 2 := by rw [card_erase_of_mem hB1, hP_erase_card]
    obtain ⟨B2, hB2⟩ := Finset.card_pos.mp (by omega : 0 < ((P.erase A).erase B1).card)
    have hP2_card : (((P.erase A).erase B1).erase B2).card = 1 := by
      rw [card_erase_of_mem hB2, hP1_card]
    obtain ⟨B3, hB3_eq⟩ := Finset.card_eq_one.mp hP2_card
    have hB3 : B3 ∈ ((P.erase A).erase B1).erase B2 := by rw [hB3_eq]; exact mem_singleton_self B3
    have hP_eq : P = {A, B1, B2, B3} := by
      ext B
      constructor
      · intro hB
        by_cases h1 : B = A
        · simp [h1]
        by_cases h2 : B = B1
        · simp [h2]
        by_cases h3 : B = B2
        · simp [h3]
        have : B ∈ ((P.erase A).erase B1).erase B2 :=
          mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hB⟩⟩⟩
        rw [hB3_eq, mem_singleton] at this
        simp [this]
      · intro hB
        simp only [mem_insert, mem_singleton] at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact hAP
        · exact mem_of_mem_erase hB1
        · exact mem_of_mem_erase (mem_of_mem_erase hB2)
        · exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hB3))
    have hne_12 : B1 ≠ B2 := (ne_of_mem_erase hB2).symm
    have hne_13 : B1 ≠ B3 := (ne_of_mem_erase (mem_of_mem_erase hB3)).symm
    have hne_23 : B2 ≠ B3 := (ne_of_mem_erase hB3).symm
    have hne_A1 : A ≠ B1 := (ne_of_mem_erase hB1).symm
    have hne_A2 : A ≠ B2 := (ne_of_mem_erase (mem_of_mem_erase hB2)).symm
    have hne_A3 : A ≠ B3 := (ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hB3))).symm
    have hUr_sum : ∀ Ur : Finset (Fin 48), Ur ⊆ U → Ur.card = 4 → (cell A ∩ Ur).card = 1 →
        (cell B1 ∩ Ur).card + (cell B2 ∩ Ur).card + (cell B3 ∩ Ur).card = 3 := by
      intro Ur hUrSub hUrCard hAUr
      have hdisjP := pencil_pairwise_disjoint_erase F hpencil hAq
      have hcovP := pencil_biUnion_erase F hF hreg hpairs hpencil hAq
      have hcell_disj : ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint (cell C₁ ∩ Ur) (cell C₂ ∩ Ur) := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [disjoint_left]
        intro j hj1 hj2
        have hjU : j ∈ U := hUrSub (mem_inter.mp hj1).2
        have hjq : j.succ ≠ q := fun heq => hq0nU (Fin.succ_injective _ heq ▸ hjU)
        exact disjoint_left.mp (hdisjP hC₁ hC₂ hne)
          (mem_erase.mpr ⟨hjq, mem_cell.mp (mem_inter.mp hj1).1⟩)
          (mem_erase.mpr ⟨hjq, mem_cell.mp (mem_inter.mp hj2).1⟩)
      have hUr_cov : (cell A ∩ Ur) ∪ (cell B1 ∩ Ur) ∪ (cell B2 ∩ Ur) ∪ (cell B3 ∩ Ur) = Ur := by
        ext j
        simp only [mem_union, mem_inter]
        constructor
        · rintro (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
        · intro hj
          have hjU : j ∈ U := hUrSub hj
          have hjq : j.succ ≠ q := fun heq => hq0nU (Fin.succ_injective _ heq ▸ hjU)
          have hmem : j.succ ∈ P.biUnion (fun B => B.erase q) := by
            rw [hcovP]; exact mem_erase.mpr ⟨hjq, mem_univ _⟩
          rcases mem_biUnion.mp hmem with ⟨C, hCP, hjC⟩
          rw [hP_eq] at hCP
          simp only [mem_insert, mem_singleton] at hCP
          have hjcell : j ∈ cell C := mem_cell.mpr (mem_of_mem_erase hjC)
          rcases hCP with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl ⟨hjcell, hj⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hjcell, hj⟩))
          · exact Or.inl (Or.inr ⟨hjcell, hj⟩)
          · exact Or.inr ⟨hjcell, hj⟩
      have hB1P : B1 ∈ P := mem_of_mem_erase hB1
      have hB2P : B2 ∈ P := mem_of_mem_erase (mem_of_mem_erase hB2)
      have hB3P : B3 ∈ P := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hB3))
      have hcard_u := congrArg Finset.card hUr_cov
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
          ⟨hcell_disj A hAP B3 hB3P hne_A3, hcell_disj B1 hB1P B3 hB3P hne_13⟩,
          hcell_disj B2 hB2P B3 hB3P hne_23⟩),
        card_union_of_disjoint (disjoint_union_left.mpr
          ⟨hcell_disj A hAP B2 hB2P hne_A2, hcell_disj B1 hB1P B2 hB2P hne_12⟩),
        card_union_of_disjoint (hcell_disj A hAP B1 hB1P hne_A1),
        hAUr, hUrCard] at hcard_u
      omega
    let b1 : Fin 144 := eX.symm ⟨B1, hP_ext B1 hB1⟩
    let b2 : Fin 144 := eX.symm ⟨B2, hP_ext B2 (mem_of_mem_erase hB2)⟩
    let b3 : Fin 144 := eX.symm ⟨B3, hP_ext B3 (mem_of_mem_erase (mem_of_mem_erase hB3))⟩
    have hXb1 : cell (eX b1).val = cell B1 := by simp [b1]
    have hXb2 : cell (eX b2).val = cell B2 := by simp [b2]
    have hXb3 : cell (eX b3).val = cell B3 := by simp [b3]
    have hs1 := hUr_sum U1 hU1_sub hU1_card hc1
    have hs2 := hUr_sum U2 hU2_sub hU2_card (by omega)
    have hs3 := hUr_sum U3 hU3_sub hU3_card (by omega)
    have hsh1 := hext_shape b1
    have hsh2 := hext_shape b2
    have hsh3 := hext_shape b3
    rw [hXb1] at hsh1
    rw [hXb2] at hsh2
    rw [hXb3] at hsh3
    rcases hsh1 with ⟨h1s, h1p⟩ | ⟨h1s, h1a, h1b, h1c⟩ <;>
    rcases hsh2 with ⟨h2s, h2p⟩ | ⟨h2s, h2a, h2b, h2c⟩ <;>
    rcases hsh3 with ⟨h3s, h3p⟩ | ⟨h3s, h3a, h3b, h3c⟩ <;> omega
  have hsum_sq_T : ∑ A ∈ F0 F, ((cell A ∩ U).card : ℤ) ^ 2 = 576 := by
    have h1 : ∑ i ∈ U, ∑ j ∈ U, T i j = 576 := by
      have ht : ∀ i ∈ U, ∑ j ∈ U, T i j = 48 := by
        intro i hi
        have hg : ∑ j ∈ U, G i j = 0 := hG_U_row i hi
        simp only [hGdef, sum_sub_distrib, sum_add_distrib, sum_ite_eq, hi, if_true,
          sum_const, nsmul_eq_mul, hU] at hg
        norm_num at hg
        linarith
      rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, hU]
      norm_num
    have h2 : ∑ i ∈ U, ∑ j ∈ U, T i j = ∑ A ∈ F0 F, ((cell A ∩ U).card : ℤ) ^ 2 := by
      have hstep : ∀ i ∈ U, ∑ j ∈ U, T i j =
          ∑ A ∈ F0 F, (if i ∈ cell A then (1 : ℤ) else 0) * ((cell A ∩ U).card : ℤ) := by
        intro i _
        rw [hT_sum_subset i U]
        have : ∀ A ∈ F0 F, (if i ∈ cell A then (1 : ℤ) else 0) * ((cell A ∩ U).card : ℤ) =
            if i.succ ∈ A then ((cell A ∩ U).card : ℤ) else 0 := by
          intro A _; simp [mem_cell]
        rw [sum_congr rfl this, ← sum_filter]
      rw [sum_congr rfl hstep, sum_comm]
      refine sum_congr rfl fun A _ => ?_
      rw [← sum_mul, sum_boole, sq]
      have heq : U.filter (fun i => i ∈ cell A) = cell A ∩ U := by
        ext i; simp only [mem_filter, mem_inter]; tauto
      rw [heq]
    linarith
  have hlower : ∀ A ∈ F0 F, (72 : ℤ) ≤ ∑ B ∈ pencil F p0 A, ((cell B ∩ U).card : ℤ) ^ 2 := by
    intro A hA
    let P := pencil F p0 A
    have hP_card : P.card = 4 := pencil_card_four F hF hreg hpairs hA
    have hP_sum_U : ∑ B ∈ P, (cell B ∩ U).card = 12 := by
      have hdisj := pencil_pairwise_disjoint_erase F hpencil hA
      have hcov := pencil_biUnion_erase F hF hreg hpairs hpencil hA
      have hcell_disj : (P : Set (Finset (Fin 49))).PairwiseDisjoint (fun B => cell B ∩ U) := by
        intro B₁ hB₁ B₂ hB₂ hne
        rw [Function.onFun, disjoint_left]
        intro j hj1 hj2
        exact disjoint_left.mp (hdisj hB₁ hB₂ hne)
          (mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_cell.mp (mem_inter.mp hj1).1⟩)
          (mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_cell.mp (mem_inter.mp hj2).1⟩)
      have hbi : P.biUnion (fun B => cell B ∩ U) = U := by
        ext j
        simp only [mem_biUnion, mem_inter]
        constructor
        · rintro ⟨_, _, _, hj⟩; exact hj
        · intro hj
          have hmem : j.succ ∈ P.biUnion (fun B => B.erase p0) := by
            rw [hcov]; exact mem_erase.mpr ⟨Fin.succ_ne_zero j, mem_univ _⟩
          rcases mem_biUnion.mp hmem with ⟨B, hBP, hjB⟩
          exact ⟨B, hBP, mem_cell.mpr (mem_of_mem_erase hjB), hj⟩
      rw [← card_biUnion hcell_disj, hbi, hU]
    have hksum : ∑ B ∈ P, (cell B ∩ U1).card = 4 := by
      have h3 : ∑ B ∈ P, (cell B ∩ U).card = ∑ B ∈ P, 3 * (cell B ∩ U1).card :=
        sum_congr rfl fun B hB => (hcell_eq B (mem_filter.mp hB).1).2.2
      rw [← mul_sum] at h3
      omega
    have hkne1 : ∀ B ∈ P, (cell B ∩ U1).card ≠ 1 := fun B hB => hno_one B (mem_filter.mp hB).1
    have h8 := four_sq_ge_eight hP_card hksum hkne1
    have h9 : ∑ B ∈ P, ((cell B ∩ U).card : ℤ) ^ 2 =
        9 * ∑ B ∈ P, ((cell B ∩ U1).card : ℤ) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun B hB => ?_
      have h3 := (hcell_eq B (mem_filter.mp hB).1).2.2
      rw [h3]; push_cast; ring
    rw [h9]
    have h8z : (8 : ℤ) ≤ ∑ B ∈ P, ((cell B ∩ U1).card : ℤ) ^ 2 := by exact_mod_cast h8
    linarith
  have hsum_lower : (3744 : ℤ) ≤ ∑ A ∈ F0 F, ∑ B ∈ pencil F p0 A, ((cell B ∩ U).card : ℤ) ^ 2 := by
    calc (3744 : ℤ) = ∑ _A ∈ F0 F, (72 : ℤ) := by rw [sum_const, nsmul_eq_mul, hF0_card]; norm_num
      _ ≤ _ := sum_le_sum hlower
  have hsum_upper : ∑ A ∈ F0 F, ∑ B ∈ pencil F p0 A, ((cell B ∩ U).card : ℤ) ^ 2 = 2304 := by
    have hrew : ∀ A ∈ F0 F, ∑ B ∈ pencil F p0 A, ((cell B ∩ U).card : ℤ) ^ 2 =
        ∑ B ∈ F0 F, if B ∈ pencil F p0 A then ((cell B ∩ U).card : ℤ) ^ 2 else 0 := by
      intro A _
      rw [← sum_filter]
      congr 1
      ext B; simp only [mem_filter, pencil, F0]; tauto
    rw [sum_congr rfl hrew, sum_comm]
    have hrew2 : ∀ B ∈ F0 F,
        (∑ A ∈ F0 F, if B ∈ pencil F p0 A then ((cell B ∩ U).card : ℤ) ^ 2 else 0) =
        4 * ((cell B ∩ U).card : ℤ) ^ 2 := by
      intro B hB
      have heq : ∀ A ∈ F0 F, (if B ∈ pencil F p0 A then ((cell B ∩ U).card : ℤ) ^ 2 else 0) =
          if A ∈ pencil F p0 B then ((cell B ∩ U).card : ℤ) ^ 2 else 0 := by
        intro A hA
        by_cases h : B ∈ pencil F p0 A
        · rw [if_pos h, if_pos (pencil_symm F hA h)]
        · rw [if_neg h, if_neg (fun h' => h (pencil_symm F hB h'))]
      rw [sum_congr rfl heq, ← sum_filter]
      have hsub : (F0 F).filter (fun A => A ∈ pencil F p0 B) = pencil F p0 B := by
        ext A; simp only [mem_filter, pencil, F0]; tauto
      rw [hsub, sum_const, nsmul_eq_mul, pencil_card_four F hF hreg hpairs hB]
      norm_num
    rw [sum_congr rfl hrew2, ← mul_sum, hsum_sq_T]
    norm_num
  omega

lemma gram_lines (F : Finset (Finset (Fin 49)))
    (hF : TwoIntersecting 49 13 1 4 F)
    (hreg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (hpairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (hpencil : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ p, A ≠ C →
      A ∩ B = {p} → B ∩ C = {p} → (A ∩ C).card = 1)
    (eX : Fin 144 ≃ Fext F)
    (hG_row : ∀ i, ∑ j, Gmat F i j = 0)
    (hG_cell_sum : ∀ A ∈ F0 F, ∀ i : Fin 48, ∑ j ∈ cell A, Gmat F i j = 0) :
    let G := Gmat F
    let X : Fin 144 → Finset (Fin 48) := fun b => cell (eX b).val
    ∀ f : Fin 144 → Fin 48, (∀ b, f b ∈ X b) →
      ∃ E : Finset (Fin 144 × Fin 144), E.card = 288 ∧
      ∀ e ∈ E, e.1 ≠ e.2 ∧ (X e.1 ∩ X e.2).card = 1 ∧
        ∃ b, ∀ i, (∑ j ∈ X b, G i j) + (∑ j ∈ X e.1, G i j) +
          (∑ j ∈ X e.2, G i j) = 3 * G i (f b) := by
  classical
  dsimp only
  let p0 : Fin 49 := 0
  set G := Gmat F
  let X : Fin 144 → Finset (Fin 48) := fun b => cell (eX b).val
  intro f hf
  let opp (b : Fin 144) : Finset (Fin 144) :=
    univ.filter fun c => c ≠ b ∧ (eX c).val ∈ pencil F (f b).succ (eX b).val
  have hopp_spec : ∀ b : Fin 144, (opp b).card = 2 ∧
      ∃ A0 ∈ F0 F, A0 ∈ pencil F (f b).succ (eX b).val ∧
      ∀ c ∈ opp b, (eX c).val ≠ A0 := by
    intro b
    let B := (eX b).val
    let q := (f b).succ
    have hBF : B ∈ F := (mem_filter.mp (eX b).property).1
    have hBp0 : p0 ∉ B := (mem_filter.mp (eX b).property).2
    have hqB : q ∈ B := mem_cell.mp (hf b)
    have hBq : B ∈ FAt F q := mem_filter.mpr ⟨hBF, hqB⟩
    let P := pencil F q B
    have hP_card : P.card = 4 := pencil_card_four F hF hreg hpairs hBq
    have hBP : B ∈ P := mem_pencil_self F hBq
    obtain ⟨A0, ⟨hA0P, hp0A0⟩, hA0uniq⟩ :=
      pencil_existsUnique_mem F hF hreg hpairs hpencil hBq (Fin.succ_ne_zero (f b)).symm
    have hA0F0 : A0 ∈ F0 F := mem_filter.mpr ⟨(mem_FAt F |>.mp (mem_filter.mp hA0P).1).1, hp0A0⟩
    have hA0neB : A0 ≠ B := fun h => hBp0 (h ▸ hp0A0)
    have hrem_card : ((P.erase B).erase A0).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hA0neB, hA0P⟩), card_erase_of_mem hBP, hP_card]
    have hrem_ext : ∀ C ∈ (P.erase B).erase A0, C ∈ Fext F := by
      intro C hC
      have hCP := mem_of_mem_erase (mem_of_mem_erase hC)
      refine mem_filter.mpr ⟨(mem_FAt F |>.mp (mem_filter.mp hCP).1).1, ?_⟩
      intro hp0C
      exact ne_of_mem_erase hC (hA0uniq C ⟨hCP, hp0C⟩)
    have hbij : (opp b).image (fun c => (eX c).val) = (P.erase B).erase A0 := by
      ext C
      simp only [mem_image, opp, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨c, ⟨hcb, hcP⟩, rfl⟩
        refine ⟨?_, fun h => hcb (eX.injective (Subtype.ext h)), hcP⟩
        intro hCA0
        exact (mem_filter.mp (eX c).property).2 (hCA0 ▸ hp0A0)
      · rintro ⟨hCA0, hCB, hCP⟩
        have hCext : C ∈ Fext F := hrem_ext C (mem_erase.mpr ⟨hCA0, mem_erase.mpr ⟨hCB, hCP⟩⟩)
        refine ⟨eX.symm ⟨C, hCext⟩, ⟨?_, ?_⟩, ?_⟩
        · intro h
          have := congrArg (fun x => (eX x).val) h
          simp at this
          exact hCB this
        · simpa using hCP
        · simp
    have hcard_opp : (opp b).card = 2 := by
      have hinj : Set.InjOn (fun c : Fin 144 => (eX c).val) (opp b : Set (Fin 144)) :=
        fun _ _ _ _ h => eX.injective (Subtype.ext h)
      rw [← card_image_of_injOn hinj, hbij, hrem_card]
    refine ⟨hcard_opp, A0, hA0F0, hA0P, fun c hc hCA0 => ?_⟩
    exact (mem_filter.mp (eX c).property).2 (hCA0 ▸ hp0A0)
  let pairsOf (b : Fin 144) : Finset (Fin 144 × Fin 144) :=
    (opp b ×ˢ opp b).filter fun e => e.1 ≠ e.2
  have hpairsOf_card : ∀ b : Fin 144, (pairsOf b).card = 2 := by
    intro b
    obtain ⟨c1, c2, hne, hpair⟩ := Finset.card_eq_two.mp (hopp_spec b).1
    have heq : pairsOf b = {(c1, c2), (c2, c1)} := by
      ext ⟨x, y⟩
      simp only [pairsOf, hpair, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hxy⟩
        · exact (hxy rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hxy rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hne⟩
        · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hne.symm⟩
    rw [heq, card_pair (by intro h; exact hne (congrArg Prod.fst h))]
  have hpairsOf_disj : ((univ : Finset (Fin 144)) : Set (Fin 144)).PairwiseDisjoint pairsOf := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro e he1 he2
    have h1 := mem_filter.mp he1
    have h2 := mem_filter.mp he2
    have he1_opp1 := (mem_product.mp h1.1).1
    have he2_opp1 := (mem_product.mp h1.1).2
    have he1_opp2 := (mem_product.mp h2.1).1
    have he2_opp2 := (mem_product.mp h2.1).2
    have hB1q1 : (eX b₁).val ∈ FAt F (f b₁).succ :=
      mem_filter.mpr ⟨(mem_filter.mp (eX b₁).property).1, mem_cell.mp (hf b₁)⟩
    have hB2q2 : (eX b₂).val ∈ FAt F (f b₂).succ :=
      mem_filter.mpr ⟨(mem_filter.mp (eX b₂).property).1, mem_cell.mp (hf b₂)⟩
    have hc1P1 : (eX e.1).val ∈ pencil F (f b₁).succ (eX b₁).val := (mem_filter.mp he1_opp1).2.2
    have hc2P1 : (eX e.2).val ∈ pencil F (f b₁).succ (eX b₁).val := (mem_filter.mp he2_opp1).2.2
    have hc1P2 : (eX e.1).val ∈ pencil F (f b₂).succ (eX b₂).val := (mem_filter.mp he1_opp2).2.2
    have hc2P2 : (eX e.2).val ∈ pencil F (f b₂).succ (eX b₂).val := (mem_filter.mp he2_opp2).2.2
    have he12_ne : (eX e.1).val ≠ (eX e.2).val := fun h => h1.2 (eX.injective (Subtype.ext h))
    have hint1 : (eX e.1).val ∩ (eX e.2).val = {(f b₁).succ} := by
      have hmem := pencil_eq_of_mem F hpencil hB1q1 hc1P1 ▸ hc2P1
      rcases (mem_filter.mp hmem).2 with h | h
      · exact (he12_ne h.symm).elim
      · exact h
    have hint2 : (eX e.1).val ∩ (eX e.2).val = {(f b₂).succ} := by
      have hmem := pencil_eq_of_mem F hpencil hB2q2 hc1P2 ▸ hc2P2
      rcases (mem_filter.mp hmem).2 with h | h
      · exact (he12_ne h.symm).elim
      · exact h
    have hfeq : f b₁ = f b₂ := Fin.succ_injective _ (Finset.singleton_injective (hint1.symm.trans hint2))
    rw [← hfeq] at hB2q2 hc1P2 hc2P2
    have hb2P1 : (eX b₂).val ∈ pencil F (f b₁).succ (eX b₁).val := by
      have hp_eq : pencil F (f b₁).succ (eX b₂).val = pencil F (f b₁).succ (eX b₁).val := by
        rw [← pencil_eq_of_mem F hpencil hB2q2 hc1P2, pencil_eq_of_mem F hpencil hB1q1 hc1P1]
      rw [← hp_eq]
      exact mem_pencil_self F hB2q2
    have hb2_in_opp1 : b₂ ∈ opp b₁ := mem_filter.mpr ⟨mem_univ _, hne.symm, hb2P1⟩
    have hb2_ne_e1 : b₂ ≠ e.1 := (mem_filter.mp he1_opp2).2.1.symm
    have hb2_ne_e2 : b₂ ≠ e.2 := (mem_filter.mp he2_opp2).2.1.symm
    have h3sub : ({e.1, e.2, b₂} : Finset (Fin 144)) ⊆ opp b₁ := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact he1_opp1
      · exact he2_opp1
      · exact hb2_in_opp1
    have h3card : ({e.1, e.2, b₂} : Finset (Fin 144)).card = 3 := by
      rw [card_insert_of_notMem (by simp [h1.2, hb2_ne_e1.symm]), card_pair hb2_ne_e2.symm]
    have hle := card_le_card h3sub
    rw [h3card, (hopp_spec b₁).1] at hle
    omega
  let E : Finset (Fin 144 × Fin 144) := univ.biUnion pairsOf
  refine ⟨E, ?_, ?_⟩
  · rw [card_biUnion hpairsOf_disj, sum_congr rfl (fun b _ => hpairsOf_card b), sum_const,
      card_univ, Fintype.card_fin]
    norm_num
  · intro e he
    rcases mem_biUnion.mp he with ⟨b, _, heb⟩
    have h1 := mem_filter.mp heb
    have he1_opp := (mem_product.mp h1.1).1
    have he2_opp := (mem_product.mp h1.1).2
    have hne_e : e.1 ≠ e.2 := h1.2
    let q := (f b).succ
    have hBq : (eX b).val ∈ FAt F q :=
      mem_filter.mpr ⟨(mem_filter.mp (eX b).property).1, mem_cell.mp (hf b)⟩
    have hc1P : (eX e.1).val ∈ pencil F q (eX b).val := (mem_filter.mp he1_opp).2.2
    have hc2P : (eX e.2).val ∈ pencil F q (eX b).val := (mem_filter.mp he2_opp).2.2
    have he12_ne : (eX e.1).val ≠ (eX e.2).val := fun h => hne_e (eX.injective (Subtype.ext h))
    have hint : (eX e.1).val ∩ (eX e.2).val = {q} := by
      have hmem := pencil_eq_of_mem F hpencil hBq hc1P ▸ hc2P
      rcases (mem_filter.mp hmem).2 with h | h
      · exact (he12_ne h.symm).elim
      · exact h
    have hXinter1 : (X e.1 ∩ X e.2).card = 1 := by
      rw [cell_inter_card_of_not_mem_zero (mem_filter.mp (eX e.2).property).2, hint, card_singleton]
    refine ⟨hne_e, hXinter1, b, ?_⟩
    obtain ⟨_, A0, hA0F0, hA0P, hA0ne⟩ := hopp_spec b
    let P := pencil F q (eX b).val
    have hnb1 : (eX b).val ≠ (eX e.1).val := fun h => (mem_filter.mp he1_opp).2.1 (eX.injective (Subtype.ext h.symm))
    have hnb2 : (eX b).val ≠ (eX e.2).val := fun h => (mem_filter.mp he2_opp).2.1 (eX.injective (Subtype.ext h.symm))
    have hnbA : (eX b).val ≠ A0 := fun h => (mem_filter.mp (eX b).property).2 (h ▸ (mem_FAt F |>.mp hA0F0).2)
    have hc1A : (eX e.1).val ≠ A0 := hA0ne e.1 he1_opp
    have hc2A : (eX e.2).val ≠ A0 := hA0ne e.2 he2_opp
    have hP_eq : P = {(eX b).val, (eX e.1).val, (eX e.2).val, A0} := by
      have hsub : ({(eX b).val, (eX e.1).val, (eX e.2).val, A0} : Finset (Finset (Fin 49))) ⊆ P := by
        intro C hC
        simp only [mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl | rfl
        · exact mem_pencil_self F hBq
        · exact hc1P
        · exact hc2P
        · exact hA0P
      have h4 : ({(eX b).val, (eX e.1).val, (eX e.2).val, A0} : Finset (Finset (Fin 49))).card = 4 := by
        rw [card_insert_of_notMem (by simp [hnb1, hnb2, hnbA]),
          card_insert_of_notMem (by simp [he12_ne, hc1A]),
          card_pair hc2A]
      exact (eq_of_subset_of_card_le hsub (by rw [h4, pencil_card_four F hF hreg hpairs hBq])).symm
    intro i
    have hfb_in_A0 : f b ∈ cell A0 := mem_cell.mpr (mem_FAt F |>.mp (mem_filter.mp hA0P).1).2
    have hfb_in_1 : f b ∈ X e.1 := mem_cell.mpr (mem_FAt F |>.mp (mem_filter.mp hc1P).1).2
    have hfb_in_2 : f b ∈ X e.2 := mem_cell.mpr (mem_FAt F |>.mp (mem_filter.mp hc2P).1).2
    have hfb_in_b : f b ∈ X b := hf b
    have hpt_sum : ∀ j : Fin 48,
        (if j ∈ X b then G i j else 0) + (if j ∈ X e.1 then G i j else 0) +
        (if j ∈ X e.2 then G i j else 0) + (if j ∈ cell A0 then G i j else 0) =
        G i j + (if j = f b then 3 * G i (f b) else 0) := by
      intro j
      by_cases hj : j = f b
      · subst hj
        simp only [hfb_in_b, hfb_in_1, hfb_in_2, hfb_in_A0, if_true]
        ring
      · have hjq : j.succ ≠ q := fun h => hj (Fin.succ_injective _ h)
        obtain ⟨C, ⟨hCP, hjC⟩, hCuniq⟩ :=
          pencil_existsUnique_mem F hF hreg hpairs hpencil hBq hjq
        have hP_mem : C ∈ P := hCP
        rw [hP_eq] at hP_mem
        simp only [mem_insert, mem_singleton] at hP_mem
        have hnot : ∀ D ∈ P, D ≠ C → j ∉ cell D := fun D hDP hDC hjD =>
          hDC (hCuniq D ⟨hDP, mem_cell.mp hjD⟩)
        rcases hP_mem with rfl | rfl | rfl | rfl
        · have h1 := hnot _ hc1P hnb1.symm
          have h2 := hnot _ hc2P hnb2.symm
          have h3 := hnot _ hA0P hnbA.symm
          simp only [X, mem_cell.mpr hjC, h1, h2, h3, hj, if_true, if_false]; ring
        · have h0 := hnot _ (mem_pencil_self F hBq) hnb1
          have h2 := hnot _ hc2P he12_ne.symm
          have h3 := hnot _ hA0P hc1A.symm
          simp only [X, mem_cell.mpr hjC, h0, h2, h3, hj, if_true, if_false]; ring
        · have h0 := hnot _ (mem_pencil_self F hBq) hnb2
          have h1 := hnot _ hc1P he12_ne
          have h3 := hnot _ hA0P hc2A.symm
          simp only [X, mem_cell.mpr hjC, h0, h1, h3, hj, if_true, if_false]; ring
        · have h0 := hnot _ (mem_pencil_self F hBq) hnbA
          have h1 := hnot _ hc1P hc1A
          have h2 := hnot _ hc2P hc2A
          simp only [X, mem_cell.mpr hjC, h0, h1, h2, hj, if_true, if_false]; ring
    have htot := sum_congr (s₁ := univ) rfl (fun j _ => hpt_sum j)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at htot
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter,
      hG_row i, hG_cell_sum A0 hA0F0 i, add_zero, zero_add] at htot
    exact htot

end Geometry

end MO191526R3H2

theorem OMA.solution : OMA.R_mo_191526_R3.H2 := by
  classical
  open Finset OMA.S_mo_191526 MO191526R3H2 in
  intro F hF hcard hreg hpairs hpencil
  have hF0_card : (F0 F).card = 52 := hreg 0
  have hFext_card : (Fext F).card = 144 := by
    have hsplit : F = F0 F ∪ Fext F := by
      ext A; simp only [mem_union, F0, FAt, Fext, mem_filter]; tauto
    have hdisj : Disjoint (F0 F) (Fext F) := by
      rw [disjoint_left]
      intro A h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have := congrArg Finset.card hsplit
    rw [card_union_of_disjoint hdisj, hcard, hF0_card] at this
    omega
  have hFext_fintype : Fintype.card (Fext F) = 144 := by
    rw [Fintype.card_coe, hFext_card]
  let eX : Fin 144 ≃ Fext F := (Fintype.equivFinOfCardEq hFext_fintype).symm
  obtain ⟨hG_symm, hG_diag, hG_row, hG_cell_sum, hG_frame, hT_sum_subset,
      hX_card, hX_inter, hX_res, hX_inc⟩ :=
    gram_core F hF hreg hpairs hpencil eX
  have hG_irr := gram_irr F hF hreg hpairs hpencil eX hG_symm hG_diag hG_row
    hG_cell_sum hG_frame hT_sum_subset hX_res hX_inc
  have hlines := gram_lines F hF hreg hpairs hpencil eX hG_row hG_cell_sum
  exact ⟨Gmat F, fun b => cell (eX b).val, hG_symm, hG_diag, hG_row, hG_frame,
    hG_irr, hX_card, hX_inter, hX_res, hX_inc, hlines⟩
