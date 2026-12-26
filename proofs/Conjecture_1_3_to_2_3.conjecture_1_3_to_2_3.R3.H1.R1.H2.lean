import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1
import Mathlib

/-!
# Proof of Peczarski (2008) level-two cardinality lemma (H2)

We prove that every finite poset P with 2 minimal elements, at most 6 elements incomparable
to every element having at most 3 predecessors, and no pair (x, y) with Pr(x < y) in [1/3, 2/3],
must have second-level size s = 3 or s = 4.
-/

namespace OMA.Proof_Peczarski_H2

open Finset

/- ### Section 2: Linear extensions, equivalence with `F`, and strict preference order -/

open scoped Classical

private def IsLinExt {α : Type*} [Fintype α] [PartialOrder α]
    (e : Fin (Fintype.card α) ≃ α) : Prop :=
  ∀ i j, e i ≤ e j → i ≤ j

private noncomputable def linExt (α : Type*) [Fintype α] [PartialOrder α] :
    Finset (Fin (Fintype.card α) ≃ α) :=
  univ.filter IsLinExt

private lemma mem_linExt {α : Type*} [Fintype α] [PartialOrder α]
    {e : Fin (Fintype.card α) ≃ α} :
    e ∈ linExt α ↔ ∀ i j, e i ≤ e j → i ≤ j := by
  simp [linExt, IsLinExt]

private lemma isLinExt_iff_symm_mono {α : Type*} [Fintype α] [PartialOrder α]
    (e : Fin (Fintype.card α) ≃ α) :
    e ∈ linExt α ↔ ∀ x y : α, x ≤ y → e.symm x ≤ e.symm y := by
  rw [mem_linExt]
  constructor
  · intro h x y hxy
    have := h (e.symm x) (e.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this hxy
  · intro h i j hij
    have := h (e i) (e j) hij
    simpa only [Equiv.symm_apply_apply] using this

private lemma linExt_nonempty_aux :
    ∀ (n : ℕ) (α : Type*) [Fintype α] [PartialOrder α],
      Fintype.card α = n → (linExt α).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro α _ _ hcard
    let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    refine ⟨e, mem_linExt.mpr fun i _ _ => ?_⟩
    omega
  | succ k ih =>
    intro α _ _ hcard
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨m, _, hm_min⟩ := (Set.toFinite (Set.univ : Set α)).exists_minimal Set.univ_nonempty
    let β := {x : α // x ≠ m}
    have hβ : Fintype.card β = k := by
      have h1 := Fintype.card_subtype_compl (fun x : α => x = m)
      have h2 : Fintype.card {x : α // x = m} = 1 := Fintype.card_unique
      change Fintype.card β = Fintype.card α - Fintype.card {x : α // x = m} at h1
      omega
    obtain ⟨e', he'⟩ := ih β hβ
    rw [mem_linExt] at he'
    let toF : Fin (k + 1) → α := fun i =>
      if h : i.val = 0 then m
      else (e' ⟨i.val - 1, by omega⟩).val
    have h_inj : Function.Injective toF := by
      intro i j hij
      dsimp only [toF] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact ((e' ⟨j.val - 1, by omega⟩).property hij.symm).elim
      · exact ((e' ⟨i.val - 1, by omega⟩).property hij).elim
      · have hsub : e' ⟨i.val - 1, by omega⟩ = e' ⟨j.val - 1, by omega⟩ := Subtype.ext hij
        have hidx := e'.injective hsub
        have : i.val - 1 = j.val - 1 := congrArg Fin.val hidx
        exact Fin.ext (by omega)
    have h_bij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨h_inj, by simp [hcard]⟩
    let e : Fin (Fintype.card α) ≃ α := (finCongr hcard).trans (Equiv.ofBijective toF h_bij)
    refine ⟨e, mem_linExt.mpr fun i j hij => ?_⟩
    change toF ⟨i.val, by omega⟩ ≤ toF ⟨j.val, by omega⟩ at hij
    dsimp only [toF] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · exfalso
      have hle := hm_min (Set.mem_univ _) hij
      exact (e' ⟨i.val - 1, by omega⟩).property (le_antisymm hij hle)
    · have hle := he' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij
      have hval : i.val - 1 ≤ j.val - 1 := Fin.le_iff_val_le_val.mp hle
      exact Fin.le_iff_val_le_val.mpr (by omega)

private lemma linExt_nonempty (α : Type*) [Fintype α] [PartialOrder α] :
    (linExt α).Nonempty :=
  linExt_nonempty_aux (Fintype.card α) α rfl

private lemma F_ncard_and_lt_eq {P : Type} [Fintype P] [PartialOrder P]
    (F : Set (P →o ℕ)) (hall : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    F.ncard = (linExt P).card ∧
    ∀ x y : P, {f ∈ F | f x < f y}.ncard =
      ((linExt P).filter fun e => e.symm x < e.symm y).card := by
  have hnc : Nat.card P = Fintype.card P := Nat.card_eq_fintype_card
  let φ : ∀ e, e ∈ linExt P → (P →o ℕ) := fun e he =>
    ⟨fun x => (e.symm x).val + 1, fun a b hab =>
      Nat.add_le_add_right (Fin.le_iff_val_le_val.mp
        ((isLinExt_iff_symm_mono e).mp he a b hab)) 1⟩
  have hφ_mem : ∀ e (he : e ∈ linExt P), φ e he ∈ F := by
    intro e he
    rw [hall, hnc]
    ext k
    change (∃ x : P, (e.symm x).val + 1 = k) ↔ 1 ≤ k ∧ k ≤ Fintype.card P
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨by omega, (e.symm x).isLt⟩
    · rintro ⟨h1, h2⟩
      refine ⟨e ⟨k - 1, by omega⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      omega
  have hφ_inj : ∀ e₁ (h₁ : e₁ ∈ linExt P) e₂ (h₂ : e₂ ∈ linExt P),
      φ e₁ h₁ = φ e₂ h₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ hEq
    apply Equiv.symm_bijective.injective
    ext x
    have hx := congrArg (fun f : P →o ℕ => f x) hEq
    change (e₁.symm x).val + 1 = (e₂.symm x).val + 1 at hx
    omega
  have hφ_surj : ∀ f ∈ F, ∃ e, ∃ he : e ∈ linExt P, φ e he = f := by
    intro f hf
    have hrange : Set.range f = Set.Icc 1 (Fintype.card P) := hnc ▸ (hall f).mp hf
    have hbd : ∀ x : P, 1 ≤ f x ∧ f x ≤ Fintype.card P := fun x =>
      Set.mem_Icc.mp (hrange ▸ Set.mem_range_self x)
    let g : P → Fin (Fintype.card P) := fun x => ⟨f x - 1, by have := hbd x; omega⟩
    have hsurj : Function.Surjective g := by
      intro i
      have hi : i.val + 1 ∈ Set.range f := by
        rw [hrange, Set.mem_Icc]
        exact ⟨by omega, i.isLt⟩
      obtain ⟨x, hx⟩ := hi
      refine ⟨x, Fin.ext ?_⟩
      dsimp [g]
      omega
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp⟩
    let e : Fin (Fintype.card P) ≃ P := (Equiv.ofBijective g hbij).symm
    have he_symm : ∀ x : P, (e.symm x).val = f x - 1 := fun x => rfl
    have he : e ∈ linExt P := by
      rw [isLinExt_iff_symm_mono]
      intro a b hab
      have hfab := f.monotone hab
      have ha := hbd a
      have hb := hbd b
      exact Fin.le_iff_val_le_val.mpr (by rw [he_symm, he_symm]; omega)
    refine ⟨e, he, ?_⟩
    ext x
    change (e.symm x).val + 1 = f x
    have hx := hbd x
    rw [he_symm]
    omega
  have hF_eq : F.ncard = (linExt P).card := by
    rw [← Set.ncard_coe_finset (linExt P)]
    symm
    refine Set.ncard_congr (fun e he => φ e (Finset.mem_coe.mp he))
      (fun e he => hφ_mem e (Finset.mem_coe.mp he))
      (fun e₁ e₂ h₁ h₂ hEq => hφ_inj e₁ (Finset.mem_coe.mp h₁) e₂ (Finset.mem_coe.mp h₂) hEq) ?_
    intro f hf
    obtain ⟨e, he, rfl⟩ := hφ_surj f hf
    exact ⟨e, Finset.mem_coe.mpr he, rfl⟩
  refine ⟨hF_eq, fun x y => ?_⟩
  rw [← Set.ncard_coe_finset ((linExt P).filter fun e => e.symm x < e.symm y)]
  symm
  refine Set.ncard_congr
    (fun e he => φ e (mem_filter.mp (Finset.mem_coe.mp he)).1)
    (fun e he => ?_) (fun e₁ e₂ h₁ h₂ hEq => ?_) ?_
  · have hmem := mem_filter.mp (Finset.mem_coe.mp he)
    refine ⟨hφ_mem e hmem.1, ?_⟩
    change (e.symm x).val + 1 < (e.symm y).val + 1
    have hlt := Fin.lt_def.mp hmem.2
    omega
  · exact hφ_inj e₁ (mem_filter.mp (Finset.mem_coe.mp h₁)).1
      e₂ (mem_filter.mp (Finset.mem_coe.mp h₂)).1 hEq
  · rintro f ⟨hf, hxy⟩
    obtain ⟨e, he, rfl⟩ := hφ_surj f hf
    change (e.symm x).val + 1 < (e.symm y).val + 1 at hxy
    refine ⟨e, Finset.mem_coe.mpr (mem_filter.mpr ⟨he, Fin.lt_def.mpr (by omega)⟩), rfl⟩

private noncomputable def ltCnt {P : Type} [Fintype P] [PartialOrder P] (x y : P) : ℕ :=
  ((linExt P).filter fun e => e.symm x < e.symm y).card

private lemma ltCnt_add_symm {P : Type} [Fintype P] [PartialOrder P] {x y : P} (hne : x ≠ y) :
    ltCnt x y + ltCnt y x = (linExt P).card := by
  unfold ltCnt
  have hdisj : Disjoint ((linExt P).filter fun e => e.symm x < e.symm y)
      ((linExt P).filter fun e => e.symm y < e.symm x) := by
    rw [disjoint_filter]
    intro e _ h1 h2
    exact lt_asymm h1 h2
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    rcases lt_trichotomy (e.symm x) (e.symm y) with h | h | h
    · exact Or.inl ⟨he, h⟩
    · exact (hne (e.symm.injective h)).elim
    · exact Or.inr ⟨he, h⟩

private lemma ltCnt_gap {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (x y : P) :
    3 * ltCnt x y < (linExt P).card ∨ 2 * (linExt P).card < 3 * ltCnt x y := by
  have hpos : 0 < (linExt P).card := card_pos.mpr (linExt_nonempty P)
  have hposQ : (0 : ℚ) < ((linExt P).card : ℚ) := by exact_mod_cast hpos
  by_contra h
  push Not at h
  apply hno x y
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hposQ]
    have h1 : ((linExt P).card : ℚ) ≤ 3 * (ltCnt x y : ℚ) := by exact_mod_cast h.1
    linarith
  · rw [div_le_iff₀ hposQ]
    have h2 : 3 * (ltCnt x y : ℚ) ≤ 2 * ((linExt P).card : ℚ) := by exact_mod_cast h.2
    linarith

private lemma pref_trans {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    {x y z : P}
    (hxy : 2 * (linExt P).card < 3 * ltCnt x y)
    (hyz : 2 * (linExt P).card < 3 * ltCnt y z) :
    2 * (linExt P).card < 3 * ltCnt x z := by
  let A := (linExt P).filter fun e => e.symm x < e.symm y
  let B := (linExt P).filter fun e => e.symm y < e.symm z
  let C := (linExt P).filter fun e => e.symm x < e.symm z
  have hsub : A ∩ B ⊆ C := by
    intro e he
    rw [mem_inter, mem_filter, mem_filter] at he
    exact mem_filter.mpr ⟨he.1.1, lt_trans he.1.2 he.2.2⟩
  have hunion : (A ∪ B).card ≤ (linExt P).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hinter : (A ∩ B).card ≤ C.card := card_le_card hsub
  have hui := card_union_add_card_inter A B
  have hA : A.card = ltCnt x y := rfl
  have hB : B.card = ltCnt y z := rfl
  have hC : C.card = ltCnt x z := rfl
  rcases ltCnt_gap hno x z with hlt | hgt
  · omega
  · exact hgt

private lemma sort_finset_by_pref {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (S : Finset P) :
    ∃ f : Fin S.card ↪ P,
      (∀ i, f i ∈ S) ∧
      (∀ i j : Fin S.card, i < j → 2 * (linExt P).card < 3 * ltCnt (f i) (f j)) := by
  let rel : P → P → Prop := fun x y => x = y ∨ 2 * (linExt P).card < 3 * ltCnt x y
  have htotal : ∀ a b : P, rel a b ∨ rel b a := by
    intro a b
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    · have hsum := ltCnt_add_symm hab
      rcases ltCnt_gap hno a b with h1 | h2
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inl (Or.inr h2)
  have htrans : ∀ a b c : P, rel a b → rel b c → rel a c := by
    rintro a b c (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (pref_trans hno h1 h2)
  have hanti : ∀ a b : P, rel a b → rel b a → a = b := by
    intro a b h1 h2
    by_contra hne
    have hsum := ltCnt_add_symm hne
    rcases h1 with rfl | h1'
    · exact hne rfl
    rcases h2 with rfl | h2'
    · exact hne rfl
    omega
  have : Std.Total rel := ⟨htotal⟩
  have : IsTrans P rel := ⟨htrans⟩
  have : Std.Antisymm rel := ⟨hanti⟩
  let l := S.sort rel
  have hl_len : l.length = S.card := S.length_sort rel
  have hl_nd : l.Nodup := S.sort_nodup rel
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ S := fun _ => S.mem_sort rel
  have hl_pw : l.Pairwise rel := S.pairwise_sort rel
  refine ⟨⟨fun i => l.get (i.cast hl_len.symm), fun i j hij => ?_⟩, ?_, ?_⟩
  · have hEq := (List.Nodup.get_inj_iff hl_nd).mp hij
    have hv : (i.cast hl_len.symm).val = (j.cast hl_len.symm).val := congrArg Fin.val hEq
    exact Fin.ext hv
  · intro i
    exact (hl_mem _).mp (List.get_mem l _)
  · intro i j hij
    have hrel := List.pairwise_iff_get.mp hl_pw (i.cast hl_len.symm) (j.cast hl_len.symm) hij
    rcases hrel with hEq | hlt
    · exfalso
      have hEq' := (List.Nodup.get_inj_iff hl_nd).mp hEq
      have hv : (i.cast hl_len.symm).val = (j.cast hl_len.symm).val := congrArg Fin.val hEq'
      exact (Fin.lt_def.mp hij).ne hv
    · exact hlt

/- ### Section 3: Down-set deletion and exact insertion bijection -/

section DownSetInsertion

variable {P : Type} [Fintype P] [PartialOrder P]
variable {r : ℕ} (m : Fin r ↪ P)

private abbrev Rest (m : Fin r ↪ P) := {x : P // x ∉ Set.range m}

omit [PartialOrder P] in
private lemma card_rest_add : Fintype.card (Rest m) + r = Fintype.card P := by
  have h1 := Fintype.card_subtype_compl (fun x : P => x ∈ Set.range m)
  have h2 : Fintype.card {x : P // x ∈ Set.range m} = r := by
    rw [Fintype.card_of_subtype (univ.image m) (by intro x; simp [Set.mem_range])]
    rw [card_image_of_injective _ m.injective, card_fin]
  have h3 : Fintype.card {x : P // x ∈ Set.range m} ≤ Fintype.card P :=
    Fintype.card_subtype_le _
  change Fintype.card (Rest m) = Fintype.card P - Fintype.card {x : P // x ∈ Set.range m} at h1
  omega

private noncomputable def gapBound (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) : ℕ :=
  let S := ((univ.filter fun j : Fin (Fintype.card (Rest m)) => m t ≤ (g j).val).image Fin.val) ∪
    {Fintype.card (Rest m)}
  S.min' (by simp [S])

private lemma gapBound_le_q (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) :
    gapBound m g t ≤ Fintype.card (Rest m) := by
  unfold gapBound
  exact min'_le _ _ (by simp)

private lemma le_gapBound_iff (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) (k : ℕ) :
    k ≤ gapBound m g t ↔ k ≤ Fintype.card (Rest m) ∧
      ∀ j : Fin (Fintype.card (Rest m)), m t ≤ (g j).val → k ≤ j.val := by
  unfold gapBound
  rw [le_min'_iff]
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    exact ⟨h _ (Or.inr rfl), fun j hj => h j.val (Or.inl ⟨j, hj, rfl⟩)⟩
  · rintro ⟨hq, hall⟩ y (⟨j, hj, rfl⟩ | rfl)
    · exact hall j hj
    · exact hq

private lemma gapBound_mono (g : Fin (Fintype.card (Rest m)) ≃ Rest m) {t s : Fin r}
    (hts : m t ≤ m s) : gapBound m g t ≤ gapBound m g s := by
  rw [le_gapBound_iff]
  refine ⟨gapBound_le_q m g t, fun j hj => ?_⟩
  exact ((le_gapBound_iff m g t (gapBound m g t)).mp le_rfl).2 j (hts.trans hj)

private lemma not_le_of_lt_gapBound (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r)
    (j : Fin (Fintype.card (Rest m))) (hlt : j.val < gapBound m g t) :
    ¬ m t ≤ (g j).val := by
  intro hle
  have := ((le_gapBound_iff m g t (gapBound m g t)).mp le_rfl).2 j hle
  omega

private noncomputable def insFinset (q : ℕ) (b : Fin r → ℕ) :
    Finset ((Fin r → Fin (q + 1)) × Equiv.Perm (Fin r)) :=
  univ.filter fun x =>
    (∀ t, (x.1 t).val ≤ b t) ∧
    (∀ i j : Fin r, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j)) ∧
    (∀ t s : Fin r, m t ≤ m s → x.2.symm t ≤ x.2.symm s)

private def insPos {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) : Fin r ↪ Fin (q + r) :=
  ⟨fun t => ⟨(gs t).val + (p.symm t).val, by have := (gs t).isLt; have := (p.symm t).isLt; omega⟩,
   by
     intro t₁ t₂ hEq
     have hv : (gs t₁).val + (p.symm t₁).val = (gs t₂).val + (p.symm t₂).val := congrArg Fin.val hEq
     rcases lt_trichotomy (p.symm t₁) (p.symm t₂) with hlt | heq | hgt
     · have hm1 := Fin.le_iff_val_le_val.mp (hmono _ _ hlt.le)
       simp only [Equiv.apply_symm_apply] at hm1
       have hltv := Fin.lt_def.mp hlt
       omega
     · exact p.symm.injective heq
     · have hm2 := Fin.le_iff_val_le_val.mp (hmono _ _ hgt.le)
       simp only [Equiv.apply_symm_apply] at hm2
       have hgtv := Fin.lt_def.mp hgt
       omega⟩

private lemma insPos_lt_iff {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t₁ t₂ : Fin r) :
    insPos gs p hmono t₁ < insPos gs p hmono t₂ ↔ p.symm t₁ < p.symm t₂ := by
  constructor
  · intro hlt
    have hv : (gs t₁).val + (p.symm t₁).val < (gs t₂).val + (p.symm t₂).val :=
      Fin.lt_def.mp hlt
    by_contra hge
    have hle : p.symm t₂ ≤ p.symm t₁ := not_lt.mp hge
    have hm := Fin.le_iff_val_le_val.mp (hmono _ _ hle)
    simp only [Equiv.apply_symm_apply] at hm
    have hlev := Fin.le_iff_val_le_val.mp hle
    omega
  · intro hlt
    have hm := Fin.le_iff_val_le_val.mp (hmono _ _ hlt.le)
    simp only [Equiv.apply_symm_apply] at hm
    have hltv := Fin.lt_def.mp hlt
    exact Fin.lt_def.mpr (by change (gs t₁).val + (p.symm t₁).val < (gs t₂).val + (p.symm t₂).val; omega)

private lemma rest_card_of_emb {q : ℕ} (φ : Fin r ↪ Fin (q + r)) :
    (univ \ univ.image φ).card = q := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injective _ φ.injective, card_univ, Fintype.card_fin]
  omega

private lemma rest_emb_lt_insPos_iff {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t : Fin r) (j : Fin q) :
    let φ := insPos gs p hmono
    let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
    emb j < φ t ↔ j.val < (gs t).val := by
  intro φ emb
  let Slt := univ.filter fun k : Fin (q + r) => k < φ t
  let Simg := Slt ∩ univ.image φ
  let Srest := Slt ∩ (univ \ univ.image φ)
  have hSlt_card : Slt.card = (φ t).val := by
    have : Slt.card = (range (φ t).val).card := by
      refine card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact mem_range.mpr (Fin.lt_def.mp (mem_filter.mp hk).2)
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro a ha; rw [mem_range] at ha
        exact ⟨⟨a, lt_trans ha (φ t).isLt⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr ha⟩, rfl⟩
    rw [this, card_range]
  have hSimg_card : Simg.card = (p.symm t).val := by
    have : Simg.card = (range (p.symm t).val).card := by
      refine card_bij (fun k hk => (p.symm (Classical.choose (mem_image.mp (mem_inter.mp hk).2))).val) ?_ ?_ ?_
      · intro k hk
        have hmem := mem_inter.mp hk
        have hch := Classical.choose_spec (mem_image.mp hmem.2)
        have hlt : φ (Classical.choose (mem_image.mp hmem.2)) < φ t := by
          rw [hch.2]; exact (mem_filter.mp hmem.1).2
        rw [insPos_lt_iff] at hlt
        exact mem_range.mpr (Fin.lt_def.mp hlt)
      · intro k₁ h₁ k₂ h₂ hEq
        have hc₁ := Classical.choose_spec (mem_image.mp (mem_inter.mp h₁).2)
        have hc₂ := Classical.choose_spec (mem_image.mp (mem_inter.mp h₂).2)
        have ht : Classical.choose (mem_image.mp (mem_inter.mp h₁).2) =
            Classical.choose (mem_image.mp (mem_inter.mp h₂).2) :=
          p.symm.injective (Fin.ext hEq)
        rw [← hc₁.2, ← hc₂.2, ht]
      · intro a ha
        rw [mem_range] at ha
        let s : Fin r := p ⟨a, lt_trans ha (p.symm t).isLt⟩
        have hs_lt : φ s < φ t := by
          rw [insPos_lt_iff]
          simp only [s, Equiv.symm_apply_apply]
          exact Fin.lt_def.mpr ha
        have hmem : φ s ∈ Simg :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs_lt⟩, mem_image_of_mem _ (mem_univ _)⟩
        refine ⟨φ s, hmem, ?_⟩
        have hch := Classical.choose_spec (mem_image.mp (mem_inter.mp hmem).2)
        have hs_eq : Classical.choose (mem_image.mp (mem_inter.mp hmem).2) = s := φ.injective hch.2
        rw [hs_eq]
        simp [s]
    rw [this, card_range]
  have hSlt_split : Slt = Simg ∪ Srest := by
    ext k
    simp only [Simg, Srest, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  have hS_disj : Disjoint Simg Srest := by
    rw [disjoint_left]
    intro k h1 h2
    exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
  have hSrest_card : Srest.card = (gs t).val := by
    have := card_union_of_disjoint hS_disj
    rw [← hSlt_split, hSlt_card, hSimg_card] at this
    change (gs t).val + (p.symm t).val = (p.symm t).val + Srest.card at this
    omega
  have hemb_mem : ∀ i : Fin q, emb i ∈ univ \ univ.image φ := fun i =>
    orderEmbOfFin_mem _ (rest_card_of_emb φ) i
  have hSrest_eq : Srest = (univ.filter fun i : Fin q => emb i < φ t).image emb := by
    ext k
    simp only [Srest, Slt, mem_inter, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hklt, hkrest⟩
      have hrange : k ∈ Set.range emb := by
        rw [range_orderEmbOfFin]
        exact hkrest
      obtain ⟨i, rfl⟩ := hrange
      exact ⟨i, hklt, rfl⟩
    · rintro ⟨i, hilt, rfl⟩
      exact ⟨hilt, hemb_mem i⟩
  have hfilt_card : (univ.filter fun i : Fin q => emb i < φ t).card = (gs t).val := by
    rw [← card_image_of_injective _ emb.injective, ← hSrest_eq, hSrest_card]
  have hfilt_eq : (univ.filter fun i : Fin q => emb i < φ t) =
      univ.filter fun i : Fin q => i.val < (gs t).val := by
    apply eq_of_subset_of_card_le
    · intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      by_contra hge
      push Not at hge
      have hsub : (univ.filter fun u : Fin q => u ≤ i) ⊆ univ.filter fun u : Fin q => emb u < φ t := by
        intro u hu
        rw [mem_filter] at hu ⊢
        exact ⟨mem_univ _, lt_of_le_of_lt (emb.monotone hu.2) hi.2⟩
      have hc1 : (univ.filter fun u : Fin q => u ≤ i).card = i.val + 1 := by
        have : (univ.filter fun u : Fin q => u ≤ i).card = (range (i.val + 1)).card := by
          refine card_bij (fun u _ => u.val) ?_ ?_ ?_
          · intro u hu; exact mem_range.mpr (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (mem_filter.mp hu).2))
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro a ha; rw [mem_range] at ha
            exact ⟨⟨a, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.le_iff_val_le_val.mpr (by dsimp; omega)⟩, rfl⟩
        rw [this, card_range]
      have hc2 := card_le_card hsub
      rw [hc1, hfilt_card] at hc2
      omega
    · rw [hfilt_card]
      have hgs_le : (gs t).val ≤ q := Nat.le_of_lt_succ (gs t).isLt
      have hc : (univ.filter fun i : Fin q => i.val < (gs t).val).card = (gs t).val := by
        have : (univ.filter fun i : Fin q => i.val < (gs t).val).card = (range (gs t).val).card := by
          refine card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro a ha; rw [mem_range] at ha
            exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
        rw [this, card_range]
      rw [hc]
  have := Finset.ext_iff.mp hfilt_eq j
  simpa only [mem_filter, mem_univ, true_and] using this

private noncomputable def mergeExt
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) :
    Fin (Fintype.card P) ≃ P := by
  let q := Fintype.card (Rest m)
  let φ := insPos gs p hmono
  let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
  let toPos : P → Fin (q + r) := fun x =>
    if h : x ∈ Set.range m then φ (Classical.choose h)
    else emb (g.symm ⟨x, h⟩)
  have h_inj : Function.Injective toPos := by
    intro x y hxy
    dsimp only [toPos] at hxy
    split_ifs at hxy with hx hy hy
    · have ht := φ.injective hxy
      rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, ht]
    · exfalso
      have h1 : φ (Classical.choose hx) ∈ univ.image φ := mem_image_of_mem _ (mem_univ _)
      have h2 : emb (g.symm ⟨y, hy⟩) ∈ univ \ univ.image φ :=
        orderEmbOfFin_mem _ (rest_card_of_emb φ) _
      rw [hxy] at h1
      exact (mem_sdiff.mp h2).2 h1
    · exfalso
      have h1 : φ (Classical.choose hy) ∈ univ.image φ := mem_image_of_mem _ (mem_univ _)
      have h2 : emb (g.symm ⟨x, hx⟩) ∈ univ \ univ.image φ :=
        orderEmbOfFin_mem _ (rest_card_of_emb φ) _
      rw [← hxy] at h1
      exact (mem_sdiff.mp h2).2 h1
    · have hEq := g.symm.injective (emb.injective hxy)
      exact congrArg Subtype.val hEq
  have h_bij : Function.Bijective toPos :=
    (Fintype.bijective_iff_injective_and_card toPos).mpr
      ⟨h_inj, by simp only [Fintype.card_fin]; exact (card_rest_add m).symm⟩
  exact (finCongr (card_rest_add m).symm).trans (Equiv.ofBijective toPos h_bij).symm

omit [PartialOrder P] in
private lemma mergeExt_symm_m
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t : Fin r) :
    ((mergeExt m g gs p hmono).symm (m t)).val = (insPos gs p hmono t).val := by
  unfold mergeExt
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.ofBijective_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  have hm_mem : m t ∈ Set.range m := ⟨t, rfl⟩
  rw [dif_pos hm_mem]
  have hch : Classical.choose hm_mem = t := m.injective (Classical.choose_spec hm_mem)
  rw [hch]

omit [PartialOrder P] in
private lemma mergeExt_symm_rest
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (j : Fin (Fintype.card (Rest m))) :
    ((mergeExt m g gs p hmono).symm (g j).val).val =
      ((univ \ univ.image (insPos gs p hmono)).orderEmbOfFin
        (rest_card_of_emb (insPos gs p hmono)) j).val := by
  unfold mergeExt
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.ofBijective_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  rw [dif_neg (g j).property]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply]

omit [PartialOrder P] in
private lemma mergeExt_lt_m_iff
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t₁ t₂ : Fin r) :
    (mergeExt m g gs p hmono).symm (m t₁) < (mergeExt m g gs p hmono).symm (m t₂) ↔
      p.symm t₁ < p.symm t₂ := by
  rw [Fin.lt_def, mergeExt_symm_m, mergeExt_symm_m, ← Fin.lt_def,
    insPos_lt_iff]

omit [PartialOrder P] in
private lemma mergeExt_rest_lt_m_iff
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j))
    (j : Fin (Fintype.card (Rest m))) (t : Fin r) :
    (mergeExt m g gs p hmono).symm (g j).val < (mergeExt m g gs p hmono).symm (m t) ↔
      j.val < (gs t).val := by
  rw [Fin.lt_def, mergeExt_symm_rest, mergeExt_symm_m, ← Fin.lt_def]
  exact rest_emb_lt_insPos_iff gs p hmono t j

private lemma mergeExt_mem_linExt (hdown : ∀ t : Fin r, ∀ y : P, y < m t → y ∈ Set.range m)
    {g : Fin (Fintype.card (Rest m)) ≃ Rest m} (hg : g ∈ linExt (Rest m))
    {gs : Fin r → Fin (Fintype.card (Rest m) + 1)} {p : Equiv.Perm (Fin r)}
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j))
    (hbd : ∀ t, (gs t).val ≤ gapBound m g t)
    (hord : ∀ t s : Fin r, m t ≤ m s → p.symm t ≤ p.symm s) :
    mergeExt m g gs p hmono ∈ linExt P := by
  rw [isLinExt_iff_symm_mono]
  intro x y hxy
  by_cases hx : x ∈ Set.range m
  · obtain ⟨t, rfl⟩ := hx
    by_cases hy : y ∈ Set.range m
    · obtain ⟨s, rfl⟩ := hy
      rcases eq_or_lt_of_le (hord t s hxy) with hEq | hlt
      · have hts : t = s := p.symm.injective hEq
        rw [hts]
      · exact le_of_lt ((mergeExt_lt_m_iff m g gs p hmono t s).mpr hlt)
    · let j := g.symm ⟨y, hy⟩
      have hj : (g j).val = y := by simp [j]
      rw [← hj] at hxy ⊢
      have hle := ((le_gapBound_iff m g t (gs t).val).mp (hbd t)).2 j hxy
      have hnotlt : ¬ (mergeExt m g gs p hmono).symm (g j).val <
          (mergeExt m g gs p hmono).symm (m t) := by
        rw [mergeExt_rest_lt_m_iff]
        omega
      exact le_of_not_gt hnotlt
  · by_cases hy : y ∈ Set.range m
    · obtain ⟨s, rfl⟩ := hy
      rcases eq_or_lt_of_le hxy with hEq | hlt
      · exact (hx ⟨s, hEq.symm⟩).elim
      · exact (hx (hdown s x hlt)).elim
    · let jx := g.symm ⟨x, hx⟩
      let jy := g.symm ⟨y, hy⟩
      have hgx : (g jx).val = x := by simp [jx]
      have hgy : (g jy).val = y := by simp [jy]
      have hle_j : jx ≤ jy :=
        (isLinExt_iff_symm_mono g).mp hg (⟨x, hx⟩ : Rest m) (⟨y, hy⟩ : Rest m) hxy
      rw [Fin.le_iff_val_le_val, ← hgx, ← hgy, mergeExt_symm_rest, mergeExt_symm_rest,
        ← Fin.le_iff_val_le_val]
      exact ((univ \ univ.image (insPos gs p hmono)).orderEmbOfFin
        (rest_card_of_emb (insPos gs p hmono))).monotone hle_j

private lemma sum_linExt_eq_sigma_ins (hdown : ∀ t : Fin r, ∀ y : P, y < m t → y ∈ Set.range m)
    (W : (Fin (Fintype.card P) ≃ P) → ℕ) :
    ∑ e ∈ linExt P, W e =
      ∑ g ∈ linExt (Rest m),
        ∑ x ∈ insFinset m (Fintype.card (Rest m)) (gapBound m g),
          if hx : ∀ i j : Fin r, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then
            W (mergeExt m g x.1 x.2 hx)
          else 0 := by
  rw [← Finset.sum_sigma (linExt (Rest m)) (fun g => insFinset m (Fintype.card (Rest m)) (gapBound m g))
    (fun s => if hx : ∀ i j : Fin r, i ≤ j → s.2.1 (s.2.2 i) ≤ s.2.1 (s.2.2 j) then
      W (mergeExt m s.1 s.2.1 s.2.2 hx) else 0)]
  symm
  refine sum_bij (fun s hs =>
    mergeExt m s.1 s.2.1 s.2.2 (mem_filter.mp (mem_sigma.mp hs).2).2.2.1) ?_ ?_ ?_ ?_
  · intro s hs
    have h1 := (mem_sigma.mp hs).1
    have h2 := (mem_filter.mp (mem_sigma.mp hs).2).2
    exact mergeExt_mem_linExt m hdown h1 h2.2.1 h2.1 h2.2.2
  · intro s₁ h₁ s₂ h₂ hEq
    have hm₁ := (mem_filter.mp (mem_sigma.mp h₁).2).2.2.1
    have hm₂ := (mem_filter.mp (mem_sigma.mp h₂).2).2.2.1
    have hp : s₁.2.2 = s₂.2.2 := by
      apply Equiv.symm_bijective.injective
      ext t
      have hord : ∀ t₁ t₂ : Fin r, s₁.2.2.symm t₁ < s₁.2.2.symm t₂ ↔ s₂.2.2.symm t₁ < s₂.2.2.symm t₂ := by
        intro t₁ t₂
        rw [← mergeExt_lt_m_iff m s₁.1 s₁.2.1 s₁.2.2 hm₁, hEq,
          mergeExt_lt_m_iff m s₂.1 s₂.2.1 s₂.2.2 hm₂]
      have hcard_lt : ∀ p : Equiv.Perm (Fin r), (univ.filter fun u : Fin r => p.symm u < p.symm t).card =
          (p.symm t).val := by
        intro p
        have : (univ.filter fun u : Fin r => p.symm u < p.symm t).card = (range (p.symm t).val).card := by
          refine card_bij (fun u _ => (p.symm u).val) ?_ ?_ ?_
          · intro u hu; exact mem_range.mpr (Fin.lt_def.mp (mem_filter.mp hu).2)
          · intro u₁ _ u₂ _ h; exact p.symm.injective (Fin.ext h)
          · intro a ha; rw [mem_range] at ha
            exact ⟨p ⟨a, lt_trans ha (p.symm t).isLt⟩,
              mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, ha]⟩, by simp⟩
        rw [this, card_range]
      rw [← hcard_lt s₁.2.2, ← hcard_lt s₂.2.2]
      congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hord]
    have hgs : s₁.2.1 = s₂.2.1 := by
      funext t
      have hv1 := mergeExt_symm_m m s₁.1 s₁.2.1 s₁.2.2 hm₁ t
      have hv2 := mergeExt_symm_m m s₂.1 s₂.2.1 s₂.2.2 hm₂ t
      rw [hEq] at hv1
      have : (insPos s₁.2.1 s₁.2.2 hm₁ t).val = (insPos s₂.2.1 s₂.2.2 hm₂ t).val := hv1.symm.trans hv2
      change (s₁.2.1 t).val + (s₁.2.2.symm t).val = (s₂.2.1 t).val + (s₂.2.2.symm t).val at this
      rw [hp] at this
      exact Fin.ext (by omega)
    have hg : s₁.1 = s₂.1 := by
      ext j
      have hpos : (mergeExt m s₁.1 s₁.2.1 s₁.2.2 hm₁).symm (s₁.1 j).val =
          (mergeExt m s₂.1 s₂.2.1 s₂.2.2 hm₂).symm (s₂.1 j).val := by
        apply Fin.ext
        rw [mergeExt_symm_rest, mergeExt_symm_rest]
        have hφ : insPos s₁.2.1 s₁.2.2 hm₁ = insPos s₂.2.1 s₂.2.2 hm₂ := by
          ext t
          change (s₁.2.1 t).val + (s₁.2.2.symm t).val = (s₂.2.1 t).val + (s₂.2.2.symm t).val
          rw [hgs, hp]
        simp only [hφ]
      rw [hEq] at hpos
      exact (mergeExt m s₂.1 s₂.2.1 s₂.2.2 hm₂).symm.injective hpos
    exact Sigma.ext hg (heq_of_eq (Prod.ext hgs hp))
  · intro e he
    let q := Fintype.card (Rest m)
    let φ : Fin r ↪ Fin (q + r) :=
      ⟨fun t => (e.symm (m t)).cast (card_rest_add m).symm,
       fun t₁ t₂ hEq => m.injective (e.symm.injective (Fin.ext (by simpa using congrArg Fin.val hEq)))⟩
    let img := univ.image φ
    have himg_card : img.card = r := by
      rw [card_image_of_injective _ φ.injective, card_fin]
    let ord := img.orderEmbOfFin himg_card
    have hord_mem : ∀ i : Fin r, ∃ t : Fin r, φ t = ord i := by
      intro i
      have := orderEmbOfFin_mem img himg_card i
      obtain ⟨t, _, ht⟩ := mem_image.mp this
      exact ⟨t, ht⟩
    let pFun : Fin r → Fin r := fun i => Classical.choose (hord_mem i)
    have hp_spec : ∀ i, φ (pFun i) = ord i := fun i => Classical.choose_spec (hord_mem i)
    have hp_inj : Function.Injective pFun := by
      intro i j hEq
      have : ord i = ord j := by rw [← hp_spec i, ← hp_spec j, hEq]
      exact ord.injective this
    let p : Equiv.Perm (Fin r) := Equiv.ofBijective pFun
      ((Fintype.bijective_iff_injective_and_card pFun).mpr ⟨hp_inj, rfl⟩)
    have hp_ord : ∀ i : Fin r, φ (p i) = ord i := hp_spec
    have hp_m_ord : ∀ t s : Fin r, m t ≤ m s → p.symm t ≤ p.symm s := by
      intro t s hts
      have hle_e := (isLinExt_iff_symm_mono e).mp he (m t) (m s) hts
      have hle_φ : φ t ≤ φ s := Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hle_e)
      have hle_o : ord (p.symm t) ≤ ord (p.symm s) := by
        rwa [← hp_ord (p.symm t), ← hp_ord (p.symm s), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ord.le_iff_le.mp hle_o
    have hgs_bound : ∀ t : Fin r, (p.symm t).val ≤ (φ t).val ∧ (φ t).val - (p.symm t).val ≤ q := by
      intro t
      have hlt_le : (p.symm t).val ≤ (φ t).val := by
        have hsub : (range (p.symm t).val).image (fun a => if h : a < r then (ord ⟨a, h⟩).val else 0) ⊆
            range (φ t).val := by
          intro v hv
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
          rw [mem_range] at ha ⊢
          have har : a < r := lt_trans ha (p.symm t).isLt
          rw [dif_pos har]
          have hlt : ord ⟨a, har⟩ < ord (p.symm t) := ord.strictMono (Fin.lt_def.mpr ha)
          rw [← hp_ord (p.symm t), Equiv.apply_symm_apply] at hlt
          exact Fin.lt_def.mp hlt
        have hcard := card_le_card hsub
        rw [card_range, card_image_of_injOn] at hcard
        · rwa [card_range] at hcard
        · intro a ha b hb hEq
          rw [mem_coe, mem_range] at ha hb
          have har : a < r := lt_trans ha (p.symm t).isLt
          have hbr : b < r := lt_trans hb (p.symm t).isLt
          dsimp only at hEq
          rw [dif_pos har, dif_pos hbr] at hEq
          exact congrArg Fin.val (ord.injective (Fin.ext hEq))
      have hgt_le : r - 1 - (p.symm t).val ≤ q + r - 1 - (φ t).val := by
        have hsub : (Ioo (p.symm t).val r).image (fun a => if h : a < r then (ord ⟨a, h⟩).val else 0) ⊆
            Ioo (φ t).val (q + r) := by
          intro v hv
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
          rw [mem_Ioo] at ha ⊢
          rw [dif_pos ha.2]
          have hlt : ord (p.symm t) < ord ⟨a, ha.2⟩ := ord.strictMono (Fin.lt_def.mpr ha.1)
          rw [← hp_ord (p.symm t), Equiv.apply_symm_apply] at hlt
          exact ⟨Fin.lt_def.mp hlt, (ord ⟨a, ha.2⟩).isLt⟩
        have hcard := card_le_card hsub
        rw [Nat.card_Ioo, card_image_of_injOn] at hcard
        · rw [Nat.card_Ioo] at hcard; omega
        · intro a ha b hb hEq
          rw [mem_coe, mem_Ioo] at ha hb
          dsimp only at hEq
          rw [dif_pos ha.2, dif_pos hb.2] at hEq
          exact congrArg Fin.val (ord.injective (Fin.ext hEq))
      have := (φ t).isLt
      have := (p.symm t).isLt
      omega
    let gs : Fin r → Fin (q + 1) := fun t => ⟨(φ t).val - (p.symm t).val, by have := hgs_bound t; omega⟩
    have hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j) := by
      intro i j hij
      apply Fin.le_iff_val_le_val.mpr
      dsimp only [gs]
      simp only [Equiv.symm_apply_apply]
      have hstep : ∀ a b : Fin r, a ≤ b → b.val - a.val ≤ (ord b).val - (ord a).val := by
        intro a b hab
        induction hn : b.val - a.val generalizing b with
        | zero => omega
        | succ d ih =>
          let b' : Fin r := ⟨b.val - 1, by omega⟩
          have hab' : a ≤ b' := Fin.le_iff_val_le_val.mpr (by dsimp [b']; omega)
          have hlt : b' < b := Fin.lt_def.mpr (by dsimp [b']; omega)
          have hordlt : (ord b').val < (ord b).val := Fin.lt_def.mp (ord.strictMono hlt)
          have hle_ab' : (ord a).val ≤ (ord b').val := Fin.le_iff_val_le_val.mp (ord.monotone hab')
          have := ih b' hab' (by dsimp [b']; omega)
          omega
      have h1 := hstep i j hij
      rw [← hp_ord i, ← hp_ord j] at h1
      have hle_φ : (φ (p i)).val ≤ (φ (p j)).val := by
        rw [hp_ord i, hp_ord j]
        exact Fin.le_iff_val_le_val.mp (ord.monotone hij)
      have hi_le : i.val ≤ (φ (p i)).val := by
        have := (hgs_bound (p i)).1; simpa using this
      have hj_le : j.val ≤ (φ (p j)).val := by
        have := (hgs_bound (p j)).1; simpa using this
      have hijv := Fin.le_iff_val_le_val.mp hij
      omega
    have hφ_eq : insPos gs p hmono = φ := by
      ext t
      change (gs t).val + (p.symm t).val = (φ t).val
      dsimp only [gs]
      have := (hgs_bound t).1
      omega
    let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
    have hg_notmem : ∀ j : Fin q, e ((emb j).cast (card_rest_add m)) ∉ Set.range m := by
      intro j ⟨t, ht⟩
      have h1 : emb j ∈ univ \ univ.image φ := orderEmbOfFin_mem _ (rest_card_of_emb φ) j
      have h2 : emb j = φ t := by
        apply Fin.ext
        change (emb j).val = ((e.symm (m t)).cast (card_rest_add m).symm).val
        rw [ht]
        simp
      exact (mem_sdiff.mp h1).2 (h2 ▸ mem_image_of_mem _ (mem_univ t))
    let gFun : Fin q → Rest m := fun j => ⟨e ((emb j).cast (card_rest_add m)), hg_notmem j⟩
    have hg_inj : Function.Injective gFun := by
      intro j₁ j₂ hEq
      have hv := congrArg Subtype.val hEq
      dsimp [gFun] at hv
      exact emb.injective (Fin.ext (by simpa using congrArg Fin.val (e.injective hv)))
    let g : Fin q ≃ Rest m := Equiv.ofBijective gFun
      ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hg_inj, by simp [q]⟩)
    have hg_lin : g ∈ linExt (Rest m) := by
      rw [mem_linExt]
      intro i j hij
      have hle := mem_linExt.mp he ((emb i).cast (card_rest_add m))
        ((emb j).cast (card_rest_add m)) hij
      exact emb.le_iff_le.mp (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hle))
    have hbd : ∀ t, (gs t).val ≤ gapBound m g t := by
      intro t
      rw [le_gapBound_iff]
      refine ⟨Nat.le_of_lt_succ (gs t).isLt, fun j hj => ?_⟩
      by_contra hlt
      push Not at hlt
      have hlt_emb : emb j < insPos gs p hmono t := by
        have h := (rest_emb_lt_insPos_iff gs p hmono t j).mpr hlt
        simpa only [hφ_eq] using h
      have hlt_e : (emb j).cast (card_rest_add m) < e.symm (m t) := by
        rw [hφ_eq] at hlt_emb
        exact Fin.lt_def.mpr (Fin.lt_def.mp hlt_emb)
      have hle_e := (isLinExt_iff_symm_mono e).mp he (m t) (g j).val hj
      have hgj : e.symm (g j).val = (emb j).cast (card_rest_add m) := by
        simp [g, gFun]
      rw [hgj] at hle_e
      exact not_lt_of_ge hle_e hlt_e
    refine ⟨⟨g, (gs, p)⟩, mem_sigma.mpr ⟨hg_lin, mem_filter.mpr ⟨mem_univ _, hbd, hmono, hp_m_ord⟩⟩, ?_⟩
    apply Equiv.symm_bijective.injective
    ext x
    by_cases hx : x ∈ Set.range m
    · obtain ⟨t, rfl⟩ := hx
      rw [mergeExt_symm_m, hφ_eq]
      rfl
    · let j := g.symm ⟨x, hx⟩
      have hgx : (g j).val = x := by simp [j]
      rw [← hgx, mergeExt_symm_rest]
      simp only [hφ_eq]
      change (emb j).val = (e.symm (e ((emb j).cast (card_rest_add m)))).val
      simp
  · intro s hs
    have hm := (mem_filter.mp (mem_sigma.mp hs).2).2.2.1
    rw [dif_pos hm]

end DownSetInsertion

/- ### Section 4: Equating `insFinset` fiber counts to `evalShape` -/

private noncomputable def monoEnd (q k : ℕ) (v : Fin (k + 1) → ℕ) (r : ℕ) : ℕ :=
  ((univ : Finset (Fin (k + 1) → Fin (q + 1))).filter fun y =>
    (∀ i, (y i).val ≤ v i) ∧ Monotone y ∧ (y (Fin.last k)).val = r).card

private lemma monoEnd_zero (q : ℕ) (v : Fin 1 → ℕ) (hv : v 0 ≤ q) (r : ℕ) :
    monoEnd q 0 v r = if r ≤ v 0 then 1 else 0 := by
  unfold monoEnd
  split_ifs with hr
  · have hEq : ((univ : Finset (Fin 1 → Fin (q + 1))).filter fun y =>
        (∀ i, (y i).val ≤ v i) ∧ Monotone y ∧ (y (Fin.last 0)).val = r) =
        {fun _ => ⟨r, by omega⟩} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨_, _, hy0⟩
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact Fin.ext hy0
      · rintro rfl
        refine ⟨fun i => by have : i = 0 := Subsingleton.elim i 0; subst this; exact hr,
          fun _ _ _ => le_rfl, rfl⟩
    rw [hEq, card_singleton]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro y _ ⟨hbd, _, hy0⟩
    have := hbd 0
    exact hr (hy0 ▸ this)

private lemma monoEnd_succ (q k : ℕ) (v : Fin (k + 2) → ℕ) (hv : v (Fin.last (k + 1)) ≤ q) (r : ℕ) :
    monoEnd q (k + 1) v r =
      if r ≤ v (Fin.last (k + 1)) then
        ∑ j ∈ range (r + 1), monoEnd q k (fun i => v i.castSucc) j
      else 0 := by
  unfold monoEnd
  split_ifs with hr
  · rw [← card_sigma]
    refine card_bij (fun y hy => ⟨(y (Fin.last k).castSucc).val, fun i => y i.castSucc⟩) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, hbd, hmono, hlast⟩ := mem_filter.mp hy
      have hle : (y (Fin.last k).castSucc).val ≤ r := by
        rw [← hlast]
        exact Fin.le_iff_val_le_val.mp (hmono (Fin.le_last _))
      refine mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega), mem_filter.mpr ⟨mem_univ _, ?_, ?_, rfl⟩⟩
      · intro i; exact hbd i.castSucc
      · intro i j hij; exact hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    · intro y₁ h₁ y₂ h₂ hEq
      have hl₁ := (mem_filter.mp h₁).2.2.2
      have hl₂ := (mem_filter.mp h₂).2.2.2
      have hrest : (fun i : Fin (k + 1) => y₁ i.castSucc) = (fun i : Fin (k + 1) => y₂ i.castSucc) :=
        eq_of_heq (Sigma.ext_iff.mp hEq).2
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hrest j) i
      exact Fin.ext (hl₁.trans hl₂.symm)
    · rintro ⟨j, y'⟩ hs
      obtain ⟨hj, hmem⟩ := mem_sigma.mp hs
      dsimp only at hj hmem
      obtain ⟨_, hbd', hmono', hlast'⟩ := mem_filter.mp hmem
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      let y : Fin (k + 2) → Fin (q + 1) := Fin.snoc y' ⟨r, by omega⟩
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun t => ?_) i
        · simp [y, hr]
        · simpa [y] using hbd' t
      · intro a b
        refine Fin.lastCases (fun hab => ?_) (fun a' => ?_) a
        · have hb : b = Fin.last (k + 1) := le_antisymm (Fin.le_last b) hab
          rw [hb]
        · refine Fin.lastCases (fun _ => ?_) (fun b' hab => ?_) b
          · simp only [y, Fin.snoc_castSucc, Fin.snoc_last]
            have hle1 : y' a' ≤ y' (Fin.last k) := hmono' (Fin.le_last a')
            exact Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp hle1; dsimp only; omega)
          · simp only [y, Fin.snoc_castSucc]
            exact hmono' (Fin.castSucc_le_castSucc_iff.mp hab)
      · simp [y]
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · simp [y, hlast']
        · funext i; simp [y]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro y _ ⟨hbd, _, hlast⟩
    have := hbd (Fin.last (k + 1))
    exact hr (hlast ▸ this)


/- ### Section 4: Generic `step6`, `genTopos`, and Farkas certificate engine -/

private def step6 (b : ℕ) (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let s0 := d.1
  let s1 := s0 + d.2.1
  let s2 := s1 + d.2.2.1
  let s3 := s2 + d.2.2.2.1
  let s4 := s3 + d.2.2.2.2.1
  let s5 := s4 + d.2.2.2.2.2
  (if 0 ≤ b then s0 else 0, if 1 ≤ b then s1 else 0, if 2 ≤ b then s2 else 0,
   if 3 ≤ b then s3 else 0, if 4 ≤ b then s4 else 0, if 5 ≤ b then s5 else 0)

private def sum6 (d : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  d.1 + d.2.1 + d.2.2.1 + d.2.2.2.1 + d.2.2.2.2.1 + d.2.2.2.2.2

private def monoFold (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | [] => st
  | b :: bs => monoFold (step6 b st) bs

private lemma monoFold_append (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (l₁ l₂ : List ℕ) :
    monoFold st (l₁ ++ l₂) = monoFold (monoFold st l₁) l₂ := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons b bs ih => exact ih (step6 b st)

private def monoList {r : ℕ} (u : Fin r → ℕ) (L : List (Fin r)) : ℕ :=
  sum6 (monoFold (1, 0, 0, 0, 0, 0) (L.map u))

private lemma step6_spec (q k : ℕ) (v : Fin (k + 2) → ℕ)
    (hv : v (Fin.last (k + 1)) ≤ q) :
    let u := fun i : Fin (k + 1) => v i.castSucc
    step6 (v (Fin.last (k + 1)))
      (monoEnd q k u 0, monoEnd q k u 1, monoEnd q k u 2,
       monoEnd q k u 3, monoEnd q k u 4, monoEnd q k u 5) =
      (monoEnd q (k + 1) v 0, monoEnd q (k + 1) v 1, monoEnd q (k + 1) v 2,
       monoEnd q (k + 1) v 3, monoEnd q (k + 1) v 4, monoEnd q (k + 1) v 5) := by
  intro u
  have h0 := monoEnd_succ q k v hv 0
  have h1 := monoEnd_succ q k v hv 1
  have h2 := monoEnd_succ q k v hv 2
  have h3 := monoEnd_succ q k v hv 3
  have h4 := monoEnd_succ q k v hv 4
  have h5 := monoEnd_succ q k v hv 5
  unfold step6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h0 h1 h2 h3 h4 h5
  dsimp only [u]
  rw [h0, h1, h2, h3, h4, h5]

private lemma monoFold_ofFn (q : ℕ) : ∀ (k : ℕ) (v : Fin (k + 1) → ℕ),
    (∀ i, v i ≤ q) →
    monoFold (1, 0, 0, 0, 0, 0) (List.ofFn v) =
      (monoEnd q k v 0, monoEnd q k v 1, monoEnd q k v 2,
       monoEnd q k v 3, monoEnd q k v 4, monoEnd q k v 5)
  | 0, v, hv => by
    rw [List.ofFn_succ, List.ofFn_zero]
    simp only [monoFold, step6, monoEnd_zero q v (hv 0)]
  | k + 1, v, hv => by
    rw [List.ofFn_succ', List.concat_eq_append, monoFold_append,
      monoFold_ofFn q k (fun i => v i.castSucc) (fun i => hv i.castSucc)]
    exact step6_spec q k v (hv (Fin.last (k + 1)))

private lemma monoList_eq_card {q k : ℕ} (u : Fin (k + 1) → ℕ) (p : Equiv.Perm (Fin (k + 1)))
    (hq : ∀ i, u i ≤ q) (h5 : ∀ i, u i ≤ 5) :
    monoList u ((List.finRange (k + 1)).map p) =
      ((univ : Finset (Fin (k + 1) → Fin (q + 1))).filter fun y =>
        (∀ i, (y i).val ≤ u (p i)) ∧ Monotone y).card := by
  let v : Fin (k + 1) → ℕ := fun i => u (p i)
  have hmap : ((List.finRange (k + 1)).map p).map u = List.ofFn v := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]
      rfl
  unfold monoList
  rw [hmap, monoFold_ofFn q k v (fun i => hq (p i))]
  unfold sum6
  have hsum : monoEnd q k v 0 + monoEnd q k v 1 + monoEnd q k v 2 +
      monoEnd q k v 3 + monoEnd q k v 4 + monoEnd q k v 5 =
      ∑ r ∈ range 6, monoEnd q k v r := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hsum]
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (k + 1) → Fin (q + 1) => (y (Fin.last k)).val)
      (t := range 6)]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    unfold monoEnd
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · intro y hy
    have hbd := (mem_filter.mp hy).2.1 (Fin.last k)
    have h5k := h5 (p (Fin.last k))
    exact mem_range.mpr (by dsimp only; omega)

private def genToposAux {r : ℕ} (rel : Fin r → Fin r → Bool) :
    ℕ → List (Fin r) → List (List (Fin r))
  | 0, _ => [[]]
  | fuel + 1, rem =>
      (rem.filter fun x => rem.all fun y => !rel y x).flatMap fun x =>
        (genToposAux rel fuel (rem.erase x)).map (x :: ·)

private def genTopos {r : ℕ} (rel : Fin r → Fin r → Bool) : List (List (Fin r)) :=
  genToposAux rel r (List.finRange r)

private lemma genToposAux_nodup {r : ℕ} (rel : Fin r → Fin r → Bool) :
    ∀ (fuel : ℕ) (rem : List (Fin r)), rem.Nodup → (genToposAux rel fuel rem).Nodup
  | 0, _, _ => List.nodup_singleton []
  | fuel + 1, rem, hnd => by
    unfold genToposAux
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => (genToposAux_nodup rel fuel (rem.erase x) (hnd.erase x)).map
      (fun _ _ h => (List.cons.inj h).2), ?_⟩
    refine (hnd.filter _).imp_of_mem ?_
    intro a b _ _ hab l ha hb
    rcases List.mem_map.mp ha with ⟨la, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨lb, _, hEq⟩
    exact hab (List.cons.inj hEq).1.symm

private lemma mem_genToposAux_iff {r : ℕ} (rel : Fin r → Fin r → Bool)
    (hirr : ∀ x, rel x x = false) :
    ∀ (fuel : ℕ) (rem : List (Fin r)), rem.Nodup → rem.length = fuel →
      ∀ L : List (Fin r),
        L ∈ genToposAux rel fuel rem ↔
          L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ rem) ∧ L.Pairwise (fun a b => !rel b a)
  | 0, rem, _, hlen, L => by
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero hlen
    subst hrem
    unfold genToposAux
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨List.nodup_nil, fun _ => Iff.rfl, List.Pairwise.nil⟩
    · rintro ⟨_, hmem, _⟩
      cases L with
      | nil => rfl
      | cons a _ => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
  | fuel + 1, rem, hnd, hlen, L => by
    unfold genToposAux
    simp only [List.mem_flatMap, List.mem_filter, List.all_eq_true, List.mem_map]
    constructor
    · rintro ⟨x, ⟨hx_rem, hmin⟩, rest, hrest, rfl⟩
      have hlen' : (rem.erase x).length = fuel := by
        rw [List.length_erase_of_mem hx_rem, hlen]; omega
      obtain ⟨hnd_r, hmem_r, hpw_r⟩ :=
        (mem_genToposAux_iff rel hirr fuel (rem.erase x) (hnd.erase x) hlen' rest).mp hrest
      have hx_not_rest : x ∉ rest := by
        intro hxin
        have := (hmem_r x).mp hxin
        exact (hnd.mem_erase_iff.mp this).1 rfl
      refine ⟨List.nodup_cons.mpr ⟨hx_not_rest, hnd_r⟩, ?_, ?_⟩
      · intro y
        rw [List.mem_cons, hmem_r, hnd.mem_erase_iff]
        by_cases hyx : y = x
        · subst hyx; simp [hx_rem]
        · simp [hyx]
      · rw [List.pairwise_cons]
        exact ⟨fun y hy => hmin y (hnd.mem_erase_iff.mp ((hmem_r y).mp hy)).2, hpw_r⟩
    · rintro ⟨hndL, hmemL, hpwL⟩
      cases L with
      | nil =>
        have hne : rem ≠ [] := fun h => by rw [h] at hlen; simp at hlen
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil rem hne
        exact absurd ((hmemL a).mpr ha) List.not_mem_nil
      | cons x rest =>
        obtain ⟨hx_not, hnd_r⟩ := List.nodup_cons.mp hndL
        obtain ⟨hfirst, hpw_r⟩ := List.pairwise_cons.mp hpwL
        have hx_rem : x ∈ rem := (hmemL x).mp List.mem_cons_self
        have hlen' : (rem.erase x).length = fuel := by
          rw [List.length_erase_of_mem hx_rem, hlen]; omega
        refine ⟨x, ⟨hx_rem, ?_⟩, rest, ?_, rfl⟩
        · intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [hirr]
          · have hyL := (hmemL y).mpr hy
            rcases List.mem_cons.mp hyL with rfl | hyr
            · exact absurd rfl hyx
            · exact hfirst y hyr
        · refine (mem_genToposAux_iff rel hirr fuel (rem.erase x) (hnd.erase x) hlen' rest).mpr
            ⟨hnd_r, ?_, hpw_r⟩
          intro y
          rw [hnd.mem_erase_iff]
          constructor
          · intro hyr
            exact ⟨fun h => hx_not (h ▸ hyr), (hmemL y).mp (List.mem_cons_of_mem x hyr)⟩
          · rintro ⟨hyx, hyrem⟩
            rcases List.mem_cons.mp ((hmemL y).mpr hyrem) with rfl | hyr
            · exact absurd rfl hyx
            · exact hyr

private lemma genTopos_nodup {r : ℕ} (rel : Fin r → Fin r → Bool) :
    (genTopos rel).Nodup :=
  genToposAux_nodup rel r (List.finRange r) (List.nodup_finRange r)

private lemma mem_genTopos_iff {r : ℕ} (rel : Fin r → Fin r → Bool)
    (hirr : ∀ x, rel x x = false) (L : List (Fin r)) :
    L ∈ genTopos rel ↔ L.Nodup ∧ (∀ x, x ∈ L) ∧ L.Pairwise (fun a b => !rel b a) := by
  have h := mem_genToposAux_iff rel hirr r (List.finRange r) (List.nodup_finRange r)
    (List.length_finRange) L
  simp only [List.mem_finRange, iff_true] at h
  exact h

private lemma validPerms_sum_eq_genTopos {r : ℕ} (rel : Fin r → Fin r → Bool)
    (hirr : ∀ x, rel x x = false) (W : List (Fin r) → ℕ) :
    ∑ p ∈ (univ : Finset (Equiv.Perm (Fin r))).filter (fun p =>
      ∀ i j : Fin r, rel (p i) (p j) = true → i ≤ j),
      W ((List.finRange r).map p) =
    ((genTopos rel).map W).sum := by
  rw [← List.sum_toFinset _ (genTopos_nodup rel)]
  refine sum_bij (fun p _ => (List.finRange r).map p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have hord := (mem_filter.mp hp).2
    rw [List.mem_toFinset, mem_genTopos_iff rel hirr]
    refine ⟨(List.nodup_finRange r).map p.injective,
      fun x => List.mem_map.mpr ⟨p.symm x, List.mem_finRange _, by simp⟩, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hi' : i < r := by simpa using hi
    have hj' : j < r := by simpa using hj
    cases hrel : rel (p ⟨j, hj'⟩) (p ⟨i, hi'⟩) with
    | false => rfl
    | true =>
      have hle := Fin.le_iff_val_le_val.mp (hord ⟨j, hj'⟩ ⟨i, hi'⟩ hrel)
      dsimp only at hle
      omega
  · intro p₁ _ p₂ _ hEq
    refine Equiv.ext fun i => ?_
    have hi1 : i.val < ((List.finRange r).map p₁).length := by simp
    have hi2 : i.val < ((List.finRange r).map p₂).length := by simp
    have hg : ((List.finRange r).map p₁)[i.val]'hi1 = ((List.finRange r).map p₂)[i.val]'hi2 := by
      simp [hEq]
    simpa [List.getElem_map, List.getElem_finRange] using hg
  · intro L hL
    rw [List.mem_toFinset, mem_genTopos_iff rel hirr] at hL
    obtain ⟨hndL, hmemL, hpwL⟩ := hL
    have hto : L.toFinset = (univ : Finset (Fin r)) := by
      ext x; simp [hmemL x]
    have hlen : L.length = r := by
      have hc := List.toFinset_card_of_nodup hndL
      rw [hto, card_fin] at hc
      exact hc.symm
    let f : Fin r → Fin r := fun i => L[i.val]'(by omega)
    have hfinj : Function.Injective f := by
      intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hndL).mp hij)
    let p : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro i j hrel
      by_contra hlt
      have hji : j.val < i.val := by
        have := Fin.lt_def.mp (not_le.mp hlt)
        exact this
      have hpw := (List.pairwise_iff_getElem.mp hpwL) j.val i.val (by omega) (by omega) hji
      have hpj : p j = L[j.val]'(by omega) := rfl
      have hpi : p i = L[i.val]'(by omega) := rfl
      rw [hpj, hpi] at hrel
      simp [hrel] at hpw
    · apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange]
        rfl

private def beforeList {r : ℕ} (i j : Fin r) : List (Fin r) → Bool
  | [] => false
  | x :: xs => if x = i then true else if x = j then false else beforeList i j xs

private lemma beforeList_iff_idxOf {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    ∀ L : List (Fin r), i ∈ L → j ∈ L →
      (beforeList i j L = true ↔ L.idxOf i < L.idxOf j)
  | [], hi, _ => absurd hi List.not_mem_nil
  | x :: xs, hi, hj => by
    unfold beforeList
    by_cases hxi : x = i
    · subst hxi
      have hne : x ≠ j := hij
      have hj' : j ∈ xs := (List.mem_cons.mp hj).resolve_left hne.symm
      simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
    · by_cases hxj : x = j
      · subst hxj
        simp [hxi, List.idxOf_cons_self]
      · have hi' : i ∈ xs := (List.mem_cons.mp hi).resolve_left (Ne.symm hxi)
        have hj' : j ∈ xs := (List.mem_cons.mp hj).resolve_left (Ne.symm hxj)
        have hbi : (x == i) = false := beq_false_of_ne hxi
        have hbj : (x == j) = false := beq_false_of_ne hxj
        simp only [hxi, hxj, ite_false, List.idxOf_cons, hbi, hbj, cond_false]
        rw [beforeList_iff_idxOf hij xs hi' hj']
        exact Nat.succ_lt_succ_iff.symm

private lemma idxOf_map_perm {r : ℕ} (p : Equiv.Perm (Fin r)) (x : Fin r) :
    ((List.finRange r).map p).idxOf x = (p.symm x).val := by
  have hnd : ((List.finRange r).map p).Nodup := (List.nodup_finRange r).map p.injective
  have hlt : (p.symm x).val < ((List.finRange r).map p).length := by simp
  have hget : ((List.finRange r).map p)[(p.symm x).val]'hlt = x := by simp
  conv_lhs => rw [← hget]
  exact List.Nodup.idxOf_getElem hnd (p.symm x).val hlt

private lemma beforeList_permToList {r : ℕ} (p : Equiv.Perm (Fin r)) {i j : Fin r} (hij : i ≠ j) :
    beforeList i j ((List.finRange r).map p) = true ↔ p.symm i < p.symm j := by
  have hi : i ∈ (List.finRange r).map p := List.mem_map.mpr ⟨p.symm i, List.mem_finRange _, by simp⟩
  have hj : j ∈ (List.finRange r).map p := List.mem_map.mpr ⟨p.symm j, List.mem_finRange _, by simp⟩
  rw [beforeList_iff_idxOf hij _ hi hj, idxOf_map_perm, idxOf_map_perm, Fin.lt_def]

private def posMult {r : ℕ} (terms : List (Fin r × Fin r × Bool × ℕ)) (L : List (Fin r)) : ℕ :=
  (terms.map fun t => t.2.2.2 * (if t.2.2.1 then 2 else if beforeList t.1 t.2.1 L then 3 else 0)).sum

private def negMult {r : ℕ} (terms : List (Fin r × Fin r × Bool × ℕ)) (L : List (Fin r)) : ℕ :=
  (terms.map fun t => t.2.2.2 * (if t.2.2.1 then (if beforeList t.1 t.2.1 L then 3 else 0) else 1)).sum

private def prepFarkas {r : ℕ} (rel : Fin r → Fin r → Bool)
    (terms : List (Fin r × Fin r × Bool × ℕ)) : List (List (Fin r) × ℕ × ℕ) :=
  (genTopos rel).map fun L =>
    let pm := posMult terms L
    let nm := negMult terms L
    (L, pm - nm, nm - pm)

private def evalFarkasDiff {r : ℕ} (prep : List (List (Fin r) × ℕ × ℕ)) (u : Fin r → ℕ) : ℕ × ℕ :=
  prep.foldl (fun (acc : ℕ × ℕ) item =>
    let m := monoList u item.1
    (acc.1 + item.2.1 * m, acc.2 + item.2.2 * m)) (0, 0)

private def checkFarkasVec {r : ℕ} (prep : List (List (Fin r) × ℕ × ℕ)) (u : Fin r → ℕ) : Bool :=
  let res := evalFarkasDiff prep u
  decide (res.2 ≤ res.1)

private lemma foldl_pair_add {α : Type*} (l : List α) (f g : α → ℕ) (a b : ℕ) :
    l.foldl (fun (acc : ℕ × ℕ) x => (acc.1 + f x, acc.2 + g x)) (a, b) =
      (a + (l.map f).sum, b + (l.map g).sum) := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (a + f x) (b + g x)]
    exact Prod.ext (by omega) (by omega)

private lemma checkFarkasVec_le {r : ℕ} (rel : Fin r → Fin r → Bool)
    (terms : List (Fin r × Fin r × Bool × ℕ)) (u : Fin r → ℕ)
    (h : checkFarkasVec (prepFarkas rel terms) u = true) :
    ((genTopos rel).map fun L => negMult terms L * monoList u L).sum ≤
      ((genTopos rel).map fun L => posMult terms L * monoList u L).sum := by
  unfold checkFarkasVec evalFarkasDiff prepFarkas at h
  have hle := of_decide_eq_true h
  rw [foldl_pair_add] at hle
  simp only [zero_add, List.map_map] at hle
  have haux : ∀ ls : List (List (Fin r)),
      (ls.map fun L => (negMult terms L - posMult terms L) * monoList u L).sum ≤
        (ls.map fun L => (posMult terms L - negMult terms L) * monoList u L).sum →
      (ls.map fun L => negMult terms L * monoList u L).sum ≤
        (ls.map fun L => posMult terms L * monoList u L).sum := by
    intro ls
    have hbal : ∀ l : List (List (Fin r)),
        (l.map fun L => negMult terms L * monoList u L).sum +
          (l.map fun L => (posMult terms L - negMult terms L) * monoList u L).sum =
        (l.map fun L => posMult terms L * monoList u L).sum +
          (l.map fun L => (negMult terms L - posMult terms L) * monoList u L).sum := by
      intro l
      induction l with
      | nil => simp
      | cons L tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hstep : negMult terms L * monoList u L + (posMult terms L - negMult terms L) * monoList u L =
            posMult terms L * monoList u L + (negMult terms L - posMult terms L) * monoList u L := by
          have : negMult terms L + (posMult terms L - negMult terms L) =
              posMult terms L + (negMult terms L - posMult terms L) := by omega
          calc negMult terms L * monoList u L + (posMult terms L - negMult terms L) * monoList u L
              = (negMult terms L + (posMult terms L - negMult terms L)) * monoList u L := (Nat.add_mul _ _ _).symm
            _ = (posMult terms L + (negMult terms L - posMult terms L)) * monoList u L := by rw [this]
            _ = posMult terms L * monoList u L + (negMult terms L - posMult terms L) * monoList u L := Nat.add_mul _ _ _
        omega
    have hb := hbal ls
    omega
  exact haux (genTopos rel) hle

private lemma insFinset_fiber_totals {P : Type} [Fintype P] [PartialOrder P]
    {k : ℕ} (m : Fin (k + 1) ↪ P)
    (rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (hrel : ∀ i j, rel i j = true ↔ m i < m j)
    (q : ℕ) (b : Fin (k + 1) → ℕ) (hbq : ∀ i, b i ≤ q) (hb5 : ∀ i, b i ≤ 5) :
    (insFinset m q b).card = ((genTopos rel).map (monoList b)).sum ∧
    ∀ i j : Fin (k + 1), i ≠ j →
      ((insFinset m q b).filter fun x => x.2.symm i < x.2.symm j).card =
        ((genTopos rel).map fun L => if beforeList i j L then monoList b L else 0).sum := by
  have hirr : ∀ x, rel x x = false := by
    intro x
    cases h : rel x x with
    | false => rfl
    | true => exact absurd ((hrel x x).mp h) (lt_irrefl _)
  let validP : Finset (Equiv.Perm (Fin (k + 1))) :=
    univ.filter fun p => ∀ i j : Fin (k + 1), rel (p i) (p j) = true → i ≤ j
  have hmemP : ∀ p : Equiv.Perm (Fin (k + 1)),
      (∀ t s : Fin (k + 1), m t ≤ m s → p.symm t ≤ p.symm s) ↔ p ∈ validP := by
    intro p
    simp only [validP, mem_filter, mem_univ, true_and]
    constructor
    · intro h i j hr
      have hlt := (hrel (p i) (p j)).mp hr
      simpa using h (p i) (p j) hlt.le
    · intro h t s hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hr : rel (p (p.symm t)) (p (p.symm s)) = true := by
          simp only [Equiv.apply_symm_apply]
          exact (hrel t s).mpr hlt
        exact h (p.symm t) (p.symm s) hr
      · rw [m.injective heq]
  have hfiber : ∀ p : Equiv.Perm (Fin (k + 1)), p ∈ validP →
      ((insFinset m q b).filter fun x => x.2 = p).card = monoList b ((List.finRange (k + 1)).map p) := by
    intro p hp
    rw [monoList_eq_card b p hbq hb5]
    refine card_bij (fun x _ => fun i => x.1 (p i)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxins, hxp⟩ := mem_filter.mp hx
      obtain ⟨_, hbd, hmono, _⟩ := mem_filter.mp hxins
      subst hxp
      exact mem_filter.mpr ⟨mem_univ _, fun i => hbd (x.2 i), fun i j hij => hmono i j hij⟩
    · intro x₁ h₁ x₂ h₂ hEq
      have hp1 := (mem_filter.mp h₁).2
      have hp2 := (mem_filter.mp h₂).2
      refine Prod.ext (funext fun t => ?_) (hp1.trans hp2.symm)
      have := congrFun hEq (p.symm t)
      simpa using this
    · intro y hy
      obtain ⟨_, hbd, hmono⟩ := mem_filter.mp hy
      refine ⟨(fun t => y (p.symm t), p), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
      · intro t; simpa using hbd (p.symm t)
      · intro i j hij; simpa using hmono hij
      · exact (hmemP p).mpr hp
      · funext i; simp
  constructor
  · have hpart := card_eq_sum_card_fiberwise (f := Prod.snd) (s := insFinset m q b) (t := validP)
      (fun x hx => (hmemP x.2).mp (mem_filter.mp hx).2.2.2)
    rw [hpart, ← validPerms_sum_eq_genTopos rel hirr (monoList b)]
    exact Finset.sum_congr rfl (fun p hp => hfiber p hp)
  · intro i j hij
    have hpart := card_eq_sum_card_fiberwise (f := Prod.snd)
      (s := (insFinset m q b).filter fun x => x.2.symm i < x.2.symm j) (t := validP)
      (fun x hx => (hmemP x.2).mp (mem_filter.mp (mem_filter.mp hx).1).2.2.2)
    rw [hpart, ← validPerms_sum_eq_genTopos rel hirr (fun L => if beforeList i j L then monoList b L else 0)]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hbl := beforeList_permToList p hij
    by_cases hlt : p.symm i < p.symm j
    · rw [if_pos (hbl.mpr hlt), ← hfiber p hp]
      congr 1
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hx, _⟩, hxp⟩; exact ⟨hx, hxp⟩
      · rintro ⟨hx, hxp⟩; exact ⟨⟨hx, hxp ▸ hlt⟩, hxp⟩
    · have hbf : beforeList i j ((List.finRange (k + 1)).map p) = false := by
        cases h : beforeList i j ((List.finRange (k + 1)).map p) with
        | false => rfl
        | true => exact absurd (hbl.mp h) hlt
      rw [hbf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxp
      exact hlt (hxp ▸ (mem_filter.mp hx).2)

private lemma sum_list_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma sum_list_map_mul_right {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private lemma sum_list_map_mul_left {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private lemma list_sum_swap {α β : Type*} (la : List α) (lb : List β) (f : α → β → ℕ) :
    (la.map fun a => (lb.map fun b => f a b).sum).sum =
      (lb.map fun b => (la.map fun a => f a b).sum).sum := by
  induction la with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_list_map_add]

private lemma farkas_contradiction {P : Type} [Fintype P] [PartialOrder P]
    {k : ℕ} (m : Fin (k + 1) ↪ P)
    (hdown : ∀ t : Fin (k + 1), ∀ y : P, y < m t → y ∈ Set.range m)
    (rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (hrel : ∀ i j, rel i j = true ↔ m i < m j)
    (terms : List (Fin (k + 1) × Fin (k + 1) × Bool × ℕ))
    (hdisj : ∀ t ∈ terms, t.1 ≠ t.2.1)
    (hne : ∃ t ∈ terms, 0 < t.2.2.2)
    (hneg : ∀ t ∈ terms,
      if t.2.2.1 then 2 * (linExt P).card < 3 * ltCnt (m t.1) (m t.2.1)
      else 3 * ltCnt (m t.1) (m t.2.1) < (linExt P).card)
    (hfib : ∀ g ∈ linExt (Rest m),
      (∀ i, gapBound m g i ≤ 5) ∧ checkFarkasVec (prepFarkas rel terms) (gapBound m g) = true) :
    False := by
  let q := Fintype.card (Rest m)
  have htot_eq : (linExt P).card =
      ∑ g ∈ linExt (Rest m), ((genTopos rel).map (monoList (gapBound m g))).sum := by
    have hs := sum_linExt_eq_sigma_ins m hdown (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at hs
    rw [hs]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    have hsum1 : (∑ x ∈ insFinset m q (gapBound m g),
        if hx : ∀ i j : Fin (k + 1), i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then 1 else 0) =
        (insFinset m q (gapBound m g)).card := by
      trans (∑ _ ∈ insFinset m q (gapBound m g), 1)
      · refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [dif_pos (mem_filter.mp hx).2.2.1]
      · simp
    rw [hsum1]
    exact (insFinset_fiber_totals m rel hrel q (gapBound m g)
      (gapBound_le_q m g) (hfib g hg).1).1
  have hlt_eq : ∀ i j : Fin (k + 1), i ≠ j →
      ltCnt (m i) (m j) =
        ∑ g ∈ linExt (Rest m),
          ((genTopos rel).map fun L => if beforeList i j L then monoList (gapBound m g) L else 0).sum := by
    intro i j hij
    unfold ltCnt
    have hcard_sum : ((linExt P).filter fun e => e.symm (m i) < e.symm (m j)).card =
        ∑ e ∈ linExt P, if e.symm (m i) < e.symm (m j) then 1 else 0 := by
      simp [sum_boole]
    rw [hcard_sum, sum_linExt_eq_sigma_ins m hdown (fun e => if e.symm (m i) < e.symm (m j) then 1 else 0)]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    have hsum_ij : (∑ x ∈ insFinset m q (gapBound m g),
        if hx : ∀ a b : Fin (k + 1), a ≤ b → x.1 (x.2 a) ≤ x.1 (x.2 b) then
          if (mergeExt m g x.1 x.2 hx).symm (m i) < (mergeExt m g x.1 x.2 hx).symm (m j) then 1 else 0
        else 0) =
        ((insFinset m q (gapBound m g)).filter fun x => x.2.symm i < x.2.symm j).card := by
      rw [card_filter]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hm := (mem_filter.mp hx).2.2.1
      rw [dif_pos hm]
      exact if_congr (mergeExt_lt_m_iff m g x.1 x.2 hm i j) rfl rfl
    rw [hsum_ij]
    exact (insFinset_fiber_totals m rel hrel q (gapBound m g)
      (gapBound_le_q m g) (hfib g hg).1).2 i j hij
  let lhsSum : ℕ := (terms.map fun t =>
    t.2.2.2 * (if t.2.2.1 then 2 * (linExt P).card else 3 * ltCnt (m t.1) (m t.2.1))).sum
  let rhsSum : ℕ := (terms.map fun t =>
    t.2.2.2 * (if t.2.2.1 then 3 * ltCnt (m t.1) (m t.2.1) else (linExt P).card)).sum
  have hstrict : lhsSum < rhsSum := by
    obtain ⟨t₀, ht₀, hw₀⟩ := hne
    have haux : ∀ ls : List (Fin (k + 1) × Fin (k + 1) × Bool × ℕ),
        (∀ t ∈ ls, if t.2.2.1 then 2 * (linExt P).card < 3 * ltCnt (m t.1) (m t.2.1)
                   else 3 * ltCnt (m t.1) (m t.2.1) < (linExt P).card) →
        (ls.map fun t => t.2.2.2 * (if t.2.2.1 then 2 * (linExt P).card else 3 * ltCnt (m t.1) (m t.2.1))).sum ≤
        (ls.map fun t => t.2.2.2 * (if t.2.2.1 then 3 * ltCnt (m t.1) (m t.2.1) else (linExt P).card)).sum ∧
        ((∃ t ∈ ls, 0 < t.2.2.2) →
          (ls.map fun t => t.2.2.2 * (if t.2.2.1 then 2 * (linExt P).card else 3 * ltCnt (m t.1) (m t.2.1))).sum <
          (ls.map fun t => t.2.2.2 * (if t.2.2.1 then 3 * ltCnt (m t.1) (m t.2.1) else (linExt P).card)).sum) := by
      intro ls
      induction ls with
      | nil => intro _; exact ⟨le_rfl, by rintro ⟨_, h, _⟩; exact absurd h List.not_mem_nil⟩
      | cons a tl ih =>
        intro hall
        have ha := hall a List.mem_cons_self
        have htl := ih (fun t ht => hall t (List.mem_cons_of_mem a ht))
        have hale : a.2.2.2 * (if a.2.2.1 then 2 * (linExt P).card else 3 * ltCnt (m a.1) (m a.2.1)) ≤
            a.2.2.2 * (if a.2.2.1 then 3 * ltCnt (m a.1) (m a.2.1) else (linExt P).card) := by
          cases hgt : a.2.2.1 <;> simp only [hgt, Bool.false_eq_true, ite_true, ite_false] at ha ⊢
          · exact Nat.mul_le_mul_left _ ha.le
          · exact Nat.mul_le_mul_left _ ha.le
        simp only [List.map_cons, List.sum_cons]
        refine ⟨Nat.add_le_add hale htl.1, ?_⟩
        rintro ⟨t, ht, hwt⟩
        rcases List.mem_cons.mp ht with heq | ht'
        · subst heq
          have halt : t.2.2.2 * (if t.2.2.1 then 2 * (linExt P).card else 3 * ltCnt (m t.1) (m t.2.1)) <
              t.2.2.2 * (if t.2.2.1 then 3 * ltCnt (m t.1) (m t.2.1) else (linExt P).card) := by
            cases hgt : t.2.2.1 <;> simp only [hgt, Bool.false_eq_true, ite_true, ite_false] at ha ⊢
            · exact Nat.mul_lt_mul_of_pos_left ha hwt
            · exact Nat.mul_lt_mul_of_pos_left ha hwt
          omega
        · have := htl.2 ⟨t, ht', hwt⟩
          omega
    exact (haux terms hneg).2 ⟨t₀, ht₀, hw₀⟩
  have hge : rhsSum ≤ lhsSum := by
    have hterm_lhs : ∀ t ∈ terms,
        t.2.2.2 * (if t.2.2.1 then 2 * (linExt P).card else 3 * ltCnt (m t.1) (m t.2.1)) =
        ∑ g ∈ linExt (Rest m), ((genTopos rel).map fun L =>
          (t.2.2.2 * (if t.2.2.1 then 2 else if beforeList t.1 t.2.1 L then 3 else 0)) *
            monoList (gapBound m g) L).sum := by
      intro t ht
      cases hgt : t.2.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hlt_eq t.1 t.2.1 (hdisj t ht), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [← sum_list_map_mul_left, ← sum_list_map_mul_left]
        congr 1
        refine List.map_congr_left (fun L _ => ?_)
        cases hb : beforeList t.1 t.2.1 L
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul]
        · simp only [↓reduceIte]; ring
      · simp only [↓reduceIte]
        rw [htot_eq, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [← sum_list_map_mul_left, ← sum_list_map_mul_left]
        congr 1
        refine List.map_congr_left (fun L _ => by ring)
    have hterm_rhs : ∀ t ∈ terms,
        t.2.2.2 * (if t.2.2.1 then 3 * ltCnt (m t.1) (m t.2.1) else (linExt P).card) =
        ∑ g ∈ linExt (Rest m), ((genTopos rel).map fun L =>
          (t.2.2.2 * (if t.2.2.1 then (if beforeList t.1 t.2.1 L then 3 else 0) else 1)) *
            monoList (gapBound m g) L).sum := by
      intro t ht
      cases hgt : t.2.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [htot_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [← sum_list_map_mul_left]
        congr 1
        refine List.map_congr_left (fun L _ => by ring)
      · simp only [↓reduceIte]
        rw [hlt_eq t.1 t.2.1 (hdisj t ht), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [← sum_list_map_mul_left, ← sum_list_map_mul_left]
        congr 1
        refine List.map_congr_left (fun L _ => ?_)
        cases hb : beforeList t.1 t.2.1 L
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul]
        · simp only [↓reduceIte]; ring
    have hlist_sum_finset : ∀ (ls : List (Fin (k + 1) × Fin (k + 1) × Bool × ℕ))
        (F : (Fin (k + 1) × Fin (k + 1) × Bool × ℕ) → (Fin (Fintype.card (Rest m)) ≃ Rest m) → ℕ),
        (ls.map fun t => ∑ g ∈ linExt (Rest m), F t g).sum =
          ∑ g ∈ linExt (Rest m), (ls.map fun t => F t g).sum := by
      intro ls F
      induction ls with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    have hlhs : lhsSum = ∑ g ∈ linExt (Rest m),
        ((genTopos rel).map fun L => posMult terms L * monoList (gapBound m g) L).sum := by
      dsimp only [lhsSum]
      rw [List.map_congr_left hterm_lhs, hlist_sum_finset]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [list_sum_swap]
      congr 1
      refine List.map_congr_left (fun L _ => ?_)
      unfold posMult
      rw [← sum_list_map_mul_right]
    have hrhs : rhsSum = ∑ g ∈ linExt (Rest m),
        ((genTopos rel).map fun L => negMult terms L * monoList (gapBound m g) L).sum := by
      dsimp only [rhsSum]
      rw [List.map_congr_left hterm_rhs, hlist_sum_finset]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [list_sum_swap]
      congr 1
      refine List.map_congr_left (fun L _ => ?_)
      unfold negMult
      rw [← sum_list_map_mul_right]
    rw [hlhs, hrhs]
    exact Finset.sum_le_sum (fun g hg => checkFarkasVec_le rel terms (gapBound m g) (hfib g hg).2)
  omega

/- ### Section 5: Generic `gapBound` helpers and `s >= 5` 9-shape checker -/

private lemma gapBound_eq_zero_of_forall_lt {P : Type} [Fintype P] [PartialOrder P]
    {r : ℕ} (m : Fin r ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r)
    (hlt : ∀ y : Rest m, m t < y.1) : gapBound m g t = 0 := by
  by_contra hne
  have hpos : 0 < gapBound m g t := Nat.pos_of_ne_zero hne
  have hltq : 0 < Fintype.card (Rest m) := lt_of_lt_of_le hpos (gapBound_le_q m g t)
  exact not_le_of_lt_gapBound m g t ⟨0, hltq⟩ hpos (hlt (g ⟨0, hltq⟩)).le

private lemma gapBound_exists_zero {P : Type} [Fintype P] [PartialOrder P]
    {r : ℕ} (m : Fin r ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (S : Finset (Fin r)) (hS : S.Nonempty)
    (hcov : ∀ y : Rest m, ∃ t ∈ S, m t < y.1) :
    ∃ t ∈ S, gapBound m g t = 0 := by
  by_cases hq : Fintype.card (Rest m) = 0
  · obtain ⟨t, ht⟩ := hS
    have hle := gapBound_le_q m g t
    exact ⟨t, ht, by omega⟩
  · have hpos : 0 < Fintype.card (Rest m) := Nat.pos_of_ne_zero hq
    obtain ⟨t, ht, hlt⟩ := hcov (g ⟨0, hpos⟩)
    refine ⟨t, ht, ?_⟩
    by_contra hne
    have hgt : 0 < gapBound m g t := Nat.pos_of_ne_zero hne
    exact not_le_of_lt_gapBound m g t ⟨0, hpos⟩ hgt hlt.le

private lemma gapBound_le_six_sub {P : Type} [Fintype P] [PartialOrder P]
    {r : ℕ} (m : Fin r ↪ P)
    (hdown : ∀ s : Fin r, ∀ y : P, y < m s → y ∈ Set.range m)
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r)
    (hinc : Set.ncard {y : P | ¬ m t ≤ y ∧ ¬ y ≤ m t} ≤ 6)
    (I : Finset (Fin r)) (hI : ∀ s ∈ I, ¬ m t ≤ m s ∧ ¬ m s ≤ m t) :
    gapBound m g t + I.card ≤ 6 := by
  let A : Finset P := (univ.filter fun j : Fin (Fintype.card (Rest m)) => j.val < gapBound m g t).image
    (fun j => (g j).1)
  let B : Finset P := I.image m
  have hAcard : A.card = gapBound m g t := by
    rw [card_image_of_injective _ (fun j₁ j₂ h => g.injective (Subtype.ext h))]
    have : (univ.filter fun j : Fin (Fintype.card (Rest m)) => j.val < gapBound m g t).card =
        (range (gapBound m g t)).card := by
      have hle := gapBound_le_q m g t
      refine card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro a ha; rw [mem_range] at ha
        exact ⟨⟨a, lt_of_lt_of_le ha hle⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
    rw [this, card_range]
  have hBcard : B.card = I.card := card_image_of_injective I m.injective
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hxA
    obtain ⟨s, _, hs⟩ := mem_image.mp hxB
    exact (g j).2 ⟨s, hs⟩
  have hsub : A ∪ B ⊆ univ.filter (fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t) := by
    intro x hx
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with hxA | hxB
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hxA
      have hjlt : j.val < gapBound m g t := (mem_filter.mp hj).2
      refine ⟨not_le_of_lt_gapBound m g t j hjlt, ?_⟩
      intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (g j).2 (hdown t (g j).1 hlt)
      · exact (g j).2 ⟨t, heq.symm⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hxB
      exact hI s hs
  have hcard_le := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hAcard, hBcard] at hcard_le
  have hnc : (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card =
      Set.ncard {y : P | ¬ m t ≤ y ∧ ¬ y ≤ m t} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  omega

private def aboveM0 (a b : ℕ) (j : Fin 4) : Bool :=
  decide (j.val < a ∨ a + b ≤ j.val)

private def aboveM1 (a : ℕ) (j : Fin 4) : Bool :=
  decide (a ≤ j.val)

private def shapeRel (a b : ℕ) (i j : Fin 6) : Bool :=
  if h : 2 ≤ j.val then
    let j4 : Fin 4 := ⟨j.val - 2, by omega⟩
    if i.val = 0 then aboveM0 a b j4
    else if i.val = 1 then aboveM1 a j4
    else false
  else false

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  let f : Fin 4 → List (Fin 4) := fun _ => [0, 1, 2, 3]
  (f 0).flatMap fun a =>
    (f 1).flatMap fun b =>
      (f 2).flatMap fun c =>
        (f 3).filterMap fun d =>
          if a ≠ b && a ≠ c && a ≠ d && b ≠ c && b ≠ d && c ≠ d then some (a, b, c, d) else none

private lemma perm4_mem_perms4 (ord : Equiv.Perm (Fin 4)) :
    (ord 0, ord 1, ord 2, ord 3) ∈ perms4 := by
  revert ord
  decide

private structure FiberCounts4 where
  tot : ℕ
  c01 : ℕ
  c02 : ℕ
  c03 : ℕ
  c12 : ℕ
  c13 : ℕ
  c23 : ℕ

private def pairCnt4 (fc : FiberCounts4) (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 0, 1 => fc.c01
  | 0, 2 => fc.c02
  | 0, 3 => fc.c03
  | 1, 2 => fc.c12
  | 1, 3 => fc.c13
  | 2, 3 => fc.c23
  | 1, 0 => fc.tot - fc.c01
  | 2, 0 => fc.tot - fc.c02
  | 3, 0 => fc.tot - fc.c03
  | 2, 1 => fc.tot - fc.c12
  | 3, 1 => fc.tot - fc.c13
  | 3, 2 => fc.tot - fc.c23
  | _, _ => 0

private def prepShape (a b : ℕ) :
    List (List (Fin 6) × Bool × Bool × Bool × Bool × Bool × Bool) :=
  (genTopos (shapeRel a b)).map fun L =>
    (L, beforeList 2 3 L, beforeList 2 4 L, beforeList 2 5 L,
        beforeList 3 4 L, beforeList 3 5 L, beforeList 4 5 L)

private def addFC4 (a b : FiberCounts4) : FiberCounts4 :=
  ⟨a.tot + b.tot, a.c01 + b.c01, a.c02 + b.c02, a.c03 + b.c03,
   a.c12 + b.c12, a.c13 + b.c13, a.c23 + b.c23⟩

private def evalShapeChunk (prep : List (List (Fin 6) × Bool × Bool × Bool × Bool × Bool × Bool))
    (u : Fin 6 → ℕ) : FiberCounts4 :=
  prep.foldl (fun fc item =>
    let w := monoList u item.1
    { tot := fc.tot + w
      c01 := if item.2.1 then fc.c01 + w else fc.c01
      c02 := if item.2.2.1 then fc.c02 + w else fc.c02
      c03 := if item.2.2.2.1 then fc.c03 + w else fc.c03
      c12 := if item.2.2.2.2.1 then fc.c12 + w else fc.c12
      c13 := if item.2.2.2.2.2.1 then fc.c13 + w else fc.c13
      c23 := if item.2.2.2.2.2.2 then fc.c23 + w else fc.c23 })
    ⟨0, 0, 0, 0, 0, 0, 0⟩

private def evalShapeFast (prep : List (List (Fin 6) × Bool × Bool × Bool × Bool × Bool × Bool))
    (u : Fin 6 → ℕ) : FiberCounts4 :=
  addFC4 (evalShapeChunk (prep.take 72) u) (evalShapeChunk (prep.drop 72) u)

private def checkOrd24 (fc : FiberCounts4) : Bool :=
  perms4.all fun ord =>
    decide (pairCnt4 fc ord.1 ord.2.1 + pairCnt4 fc ord.2.1 ord.2.2.1 +
      pairCnt4 fc ord.2.2.1 ord.2.2.2 ≤ 2 * fc.tot)

private def vec6 (u0 u1 w0 w1 w2 w3 : ℕ) : Fin 6 → ℕ
  | 0 => u0
  | 1 => u1
  | 2 => w0
  | 3 => w1
  | 4 => w2
  | 5 => w3

private def validVecGe5 (a b u0 u1 w0 w1 w2 w3 : ℕ) : Bool :=
  let okU0 := decide (u0 ≤ 5 - b)
  let okU1 := decide (u1 ≤ 5 - a)
  let okW0 := decide (w0 ≤ if a + b ≤ 0 then 3 else 2)
  let okW1 := decide (w1 ≤ if a + b ≤ 1 then 3 else 2)
  let okW2 := decide (w2 ≤ if a + b ≤ 2 then 3 else 2)
  let okW3 := decide (w3 ≤ if a + b ≤ 3 then 3 else 2)
  let okM0 :=
    (!aboveM0 a b 0 || decide (u0 ≤ w0)) &&
    (!aboveM0 a b 1 || decide (u0 ≤ w1)) &&
    (!aboveM0 a b 2 || decide (u0 ≤ w2)) &&
    (!aboveM0 a b 3 || decide (u0 ≤ w3))
  let okM1 :=
    (!aboveM1 a 0 || decide (u1 ≤ w0)) &&
    (!aboveM1 a 1 || decide (u1 ≤ w1)) &&
    (!aboveM1 a 2 || decide (u1 ≤ w2)) &&
    (!aboveM1 a 3 || decide (u1 ≤ w3))
  let okSort01 := (!(aboveM0 a b 0 == aboveM0 a b 1 && aboveM1 a 0 == aboveM1 a 1) || decide (w0 ≤ w1))
  let okSort12 := (!(aboveM0 a b 1 == aboveM0 a b 2 && aboveM1 a 1 == aboveM1 a 2) || decide (w1 ≤ w2))
  let okSort23 := (!(aboveM0 a b 2 == aboveM0 a b 3 && aboveM1 a 2 == aboveM1 a 3) || decide (w2 ≤ w3))
  okU0 && okU1 && okW0 && okW1 && okW2 && okW3 && okM0 && okM1 && okSort01 && okSort12 && okSort23

private def allN (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allN k f && f k

private lemma allN_true {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) {x : ℕ} (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold allN at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
    · exact ih h.1 hlt
    · exact h.2

private def checkShapeGe5U0 (a b u0 : ℕ) : Bool :=
  let prep := prepShape a b
  allN 4 fun u1 => allN 4 fun w0 => allN 4 fun w1 => allN 4 fun w2 => allN 4 fun w3 =>
    if validVecGe5 a b u0 u1 w0 w1 w2 w3 then
      checkOrd24 (evalShapeFast prep (vec6 u0 u1 w0 w1 w2 w3))
    else true

private def checkShapeGe5 (a b : ℕ) : Bool :=
  allN 4 fun u0 => checkShapeGe5U0 a b u0

private lemma cert_ge5_0_0 : checkShapeGe5 0 0 = true := by decide
private lemma cert_ge5_1_0_0 : checkShapeGe5U0 1 0 0 = true := by decide
private lemma cert_ge5_1_0_1 : checkShapeGe5U0 1 0 1 = true := by decide
private lemma cert_ge5_1_0_2 : checkShapeGe5U0 1 0 2 = true := by decide
private lemma cert_ge5_1_0_3 : checkShapeGe5U0 1 0 3 = true := by decide
private lemma cert_ge5_1_0 : checkShapeGe5 1 0 = true := by
  simp only [checkShapeGe5, allN, cert_ge5_1_0_0, cert_ge5_1_0_1, cert_ge5_1_0_2, cert_ge5_1_0_3,
    Bool.and_self]
private lemma cert_ge5_1_1_0 : checkShapeGe5U0 1 1 0 = true := by decide
private lemma cert_ge5_1_1_1 : checkShapeGe5U0 1 1 1 = true := by decide
private lemma cert_ge5_1_1_2 : checkShapeGe5U0 1 1 2 = true := by decide
private lemma cert_ge5_1_1_3 : checkShapeGe5U0 1 1 3 = true := by decide
private lemma cert_ge5_1_1 : checkShapeGe5 1 1 = true := by
  simp only [checkShapeGe5, allN, cert_ge5_1_1_0, cert_ge5_1_1_1, cert_ge5_1_1_2, cert_ge5_1_1_3,
    Bool.and_self]
private lemma cert_ge5_2_0_0 : checkShapeGe5U0 2 0 0 = true := by decide
private lemma cert_ge5_2_0_1 : checkShapeGe5U0 2 0 1 = true := by decide
private lemma cert_ge5_2_0_2 : checkShapeGe5U0 2 0 2 = true := by decide
private lemma cert_ge5_2_0_3 : checkShapeGe5U0 2 0 3 = true := by decide
private lemma cert_ge5_2_0 : checkShapeGe5 2 0 = true := by
  simp only [checkShapeGe5, allN, cert_ge5_2_0_0, cert_ge5_2_0_1, cert_ge5_2_0_2, cert_ge5_2_0_3,
    Bool.and_self]
private lemma cert_ge5_2_1_0 : checkShapeGe5U0 2 1 0 = true := by decide
private lemma cert_ge5_2_1_1 : checkShapeGe5U0 2 1 1 = true := by decide
private lemma cert_ge5_2_1_2 : checkShapeGe5U0 2 1 2 = true := by decide
private lemma cert_ge5_2_1_3 : checkShapeGe5U0 2 1 3 = true := by decide
private lemma cert_ge5_2_1 : checkShapeGe5 2 1 = true := by
  simp only [checkShapeGe5, allN, cert_ge5_2_1_0, cert_ge5_2_1_1, cert_ge5_2_1_2, cert_ge5_2_1_3,
    Bool.and_self]
private lemma cert_ge5_2_2 : checkShapeGe5 2 2 = true := by decide
private lemma cert_ge5_3_0_0 : checkShapeGe5U0 3 0 0 = true := by decide
private lemma cert_ge5_3_0_1 : checkShapeGe5U0 3 0 1 = true := by decide
private lemma cert_ge5_3_0_2 : checkShapeGe5U0 3 0 2 = true := by decide
private lemma cert_ge5_3_0_3 : checkShapeGe5U0 3 0 3 = true := by decide
private lemma cert_ge5_3_0 : checkShapeGe5 3 0 = true := by
  simp only [checkShapeGe5, allN, cert_ge5_3_0_0, cert_ge5_3_0_1, cert_ge5_3_0_2, cert_ge5_3_0_3,
    Bool.and_self]
private lemma cert_ge5_3_1 : checkShapeGe5 3 1 = true := by decide
private lemma cert_ge5_4_0_0 : checkShapeGe5U0 4 0 0 = true := by decide
private lemma cert_ge5_4_0_1 : checkShapeGe5U0 4 0 1 = true := by decide
private lemma cert_ge5_4_0_2 : checkShapeGe5U0 4 0 2 = true := by decide
private lemma cert_ge5_4_0_3 : checkShapeGe5U0 4 0 3 = true := by decide
private lemma cert_ge5_4_0 : checkShapeGe5 4 0 = true := by
  simp only [checkShapeGe5, allN, cert_ge5_4_0_0, cert_ge5_4_0_1, cert_ge5_4_0_2, cert_ge5_4_0_3,
    Bool.and_self]

private lemma cert_ge5_shape {a b : ℕ} (hba : b ≤ a) (hab : a + b ≤ 4) :
    checkShapeGe5 a b = true := by
  rcases (by omega :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
    (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨
    (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 0)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cert_ge5_0_0
  · exact cert_ge5_1_0
  · exact cert_ge5_1_1
  · exact cert_ge5_2_0
  · exact cert_ge5_2_1
  · exact cert_ge5_2_2
  · exact cert_ge5_3_0
  · exact cert_ge5_3_1
  · exact cert_ge5_4_0

private lemma evalShapeChunk_spec (ls : List (List (Fin 6))) (u : Fin 6 → ℕ) :
    let prep := ls.map fun L =>
      (L, beforeList 2 3 L, beforeList 2 4 L, beforeList 2 5 L,
          beforeList 3 4 L, beforeList 3 5 L, beforeList 4 5 L)
    let fc := evalShapeChunk prep u
    fc.tot = (ls.map (monoList u)).sum ∧
    fc.c01 = (ls.map fun L => if beforeList 2 3 L then monoList u L else 0).sum ∧
    fc.c02 = (ls.map fun L => if beforeList 2 4 L then monoList u L else 0).sum ∧
    fc.c03 = (ls.map fun L => if beforeList 2 5 L then monoList u L else 0).sum ∧
    fc.c12 = (ls.map fun L => if beforeList 3 4 L then monoList u L else 0).sum ∧
    fc.c13 = (ls.map fun L => if beforeList 3 5 L then monoList u L else 0).sum ∧
    fc.c23 = (ls.map fun L => if beforeList 4 5 L then monoList u L else 0).sum := by
  have haux : ∀ (acc : FiberCounts4) (l : List (List (Fin 6))),
      let prep := l.map fun L =>
        (L, beforeList 2 3 L, beforeList 2 4 L, beforeList 2 5 L,
            beforeList 3 4 L, beforeList 3 5 L, beforeList 4 5 L)
      let fc := prep.foldl (fun fc item =>
        let w := monoList u item.1
        { tot := fc.tot + w
          c01 := if item.2.1 then fc.c01 + w else fc.c01
          c02 := if item.2.2.1 then fc.c02 + w else fc.c02
          c03 := if item.2.2.2.1 then fc.c03 + w else fc.c03
          c12 := if item.2.2.2.2.1 then fc.c12 + w else fc.c12
          c13 := if item.2.2.2.2.2.1 then fc.c13 + w else fc.c13
          c23 := if item.2.2.2.2.2.2 then fc.c23 + w else fc.c23 }) acc
      fc.tot = acc.tot + (l.map (monoList u)).sum ∧
      fc.c01 = acc.c01 + (l.map fun L => if beforeList 2 3 L then monoList u L else 0).sum ∧
      fc.c02 = acc.c02 + (l.map fun L => if beforeList 2 4 L then monoList u L else 0).sum ∧
      fc.c03 = acc.c03 + (l.map fun L => if beforeList 2 5 L then monoList u L else 0).sum ∧
      fc.c12 = acc.c12 + (l.map fun L => if beforeList 3 4 L then monoList u L else 0).sum ∧
      fc.c13 = acc.c13 + (l.map fun L => if beforeList 3 5 L then monoList u L else 0).sum ∧
      fc.c23 = acc.c23 + (l.map fun L => if beforeList 4 5 L then monoList u L else 0).sum := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons L tl ih =>
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      let acc' : FiberCounts4 :=
        { tot := acc.tot + monoList u L
          c01 := if beforeList 2 3 L then acc.c01 + monoList u L else acc.c01
          c02 := if beforeList 2 4 L then acc.c02 + monoList u L else acc.c02
          c03 := if beforeList 2 5 L then acc.c03 + monoList u L else acc.c03
          c12 := if beforeList 3 4 L then acc.c12 + monoList u L else acc.c12
          c13 := if beforeList 3 5 L then acc.c13 + monoList u L else acc.c13
          c23 := if beforeList 4 5 L then acc.c23 + monoList u L else acc.c23 }
      have h := ih acc'
      rcases h with ⟨ht, h01, h02, h03, h12, h13, h23⟩
      refine ⟨by dsimp only [acc'] at ht ⊢; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases hb : beforeList 2 3 L <;> simp only [acc', hb, Bool.false_eq_true, ↓reduceIte] at h01 ⊢ <;> omega
      · cases hb : beforeList 2 4 L <;> simp only [acc', hb, Bool.false_eq_true, ↓reduceIte] at h02 ⊢ <;> omega
      · cases hb : beforeList 2 5 L <;> simp only [acc', hb, Bool.false_eq_true, ↓reduceIte] at h03 ⊢ <;> omega
      · cases hb : beforeList 3 4 L <;> simp only [acc', hb, Bool.false_eq_true, ↓reduceIte] at h12 ⊢ <;> omega
      · cases hb : beforeList 3 5 L <;> simp only [acc', hb, Bool.false_eq_true, ↓reduceIte] at h13 ⊢ <;> omega
      · cases hb : beforeList 4 5 L <;> simp only [acc', hb, Bool.false_eq_true, ↓reduceIte] at h23 ⊢ <;> omega
  simpa [evalShapeChunk] using haux ⟨0, 0, 0, 0, 0, 0, 0⟩ ls

private lemma evalShapeFast_spec (a b : ℕ) (u : Fin 6 → ℕ) :
    let ls := genTopos (shapeRel a b)
    let fc := evalShapeFast (prepShape a b) u
    fc.tot = (ls.map (monoList u)).sum ∧
    fc.c01 = (ls.map fun L => if beforeList 2 3 L then monoList u L else 0).sum ∧
    fc.c02 = (ls.map fun L => if beforeList 2 4 L then monoList u L else 0).sum ∧
    fc.c03 = (ls.map fun L => if beforeList 2 5 L then monoList u L else 0).sum ∧
    fc.c12 = (ls.map fun L => if beforeList 3 4 L then monoList u L else 0).sum ∧
    fc.c13 = (ls.map fun L => if beforeList 3 5 L then monoList u L else 0).sum ∧
    fc.c23 = (ls.map fun L => if beforeList 4 5 L then monoList u L else 0).sum := by
  intro ls
  unfold evalShapeFast prepShape addFC4
  rw [← List.map_take, ← List.map_drop]
  have h1 := evalShapeChunk_spec (ls.take 72) u
  have h2 := evalShapeChunk_spec (ls.drop 72) u
  have hsplit : ∀ f : List (Fin 6) → ℕ,
      ((ls.take 72).map f).sum + ((ls.drop 72).map f).sum = (ls.map f).sum := by
    intro f
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  refine ⟨by rw [h1.1, h2.1, hsplit],
    by rw [h1.2.1, h2.2.1, hsplit],
    by rw [h1.2.2.1, h2.2.2.1, hsplit],
    by rw [h1.2.2.2.1, h2.2.2.2.1, hsplit],
    by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hsplit],
    by rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, hsplit],
    by rw [h1.2.2.2.2.2.2, h2.2.2.2.2.2.2, hsplit]⟩

private lemma beforeList_symm_sum {r : ℕ} (ls : List (List (Fin r))) (u : Fin r → ℕ)
    {i j : Fin r} (hij : i ≠ j) (hcov : ∀ L ∈ ls, i ∈ L ∧ j ∈ L) :
    (ls.map fun L => if beforeList i j L then monoList u L else 0).sum +
      (ls.map fun L => if beforeList j i L then monoList u L else 0).sum =
    (ls.map (monoList u)).sum := by
  induction ls with
  | nil => simp
  | cons L tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hmem := hcov L List.mem_cons_self
    have htl := ih (fun L' hL' => hcov L' (List.mem_cons_of_mem L hL'))
    have hbij : beforeList i j L = true ↔ beforeList j i L = false := by
      rw [beforeList_iff_idxOf hij L hmem.1 hmem.2]
      have hji := beforeList_iff_idxOf hij.symm L hmem.2 hmem.1
      have hne_idx : L.idxOf i ≠ L.idxOf j := by
        intro hEq
        have hi_lt : L.idxOf i < L.length := List.idxOf_lt_length_of_mem hmem.1
        have hj_lt : L.idxOf j < L.length := List.idxOf_lt_length_of_mem hmem.2
        have hgi := List.getElem_idxOf hi_lt
        have hgj := List.getElem_idxOf hj_lt
        have hget : L[L.idxOf i]? = L[L.idxOf j]? := by rw [hEq]
        rw [List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hj_lt, hgi, hgj] at hget
        exact hij (Option.some.inj hget)
      cases h1 : beforeList j i L
      · simp only [iff_true]
        have hnot : ¬ L.idxOf j < L.idxOf i := fun h => by rw [hji.mpr h] at h1; cases h1
        omega
      · simp only [Bool.true_eq_false, iff_false]
        have hlt := hji.mp h1
        omega
    cases h1 : beforeList i j L <;> cases h2 : beforeList j i L
    · have hc := hbij.mpr h2; rw [h1] at hc; cases hc
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hc := hbij.mp h1; rw [h2] at hc; cases hc

private lemma pairCnt4_eq_filter {P : Type} [Fintype P] [PartialOrder P]
    {a b : ℕ} (m : Fin 6 ↪ P)
    (hrel : ∀ i j, shapeRel a b i j = true ↔ m i < m j)
    (q : ℕ) (u : Fin 6 → ℕ) (huq : ∀ i, u i ≤ q) (hu5 : ∀ i, u i ≤ 5)
    (i j : Fin 4) (hij : i ≠ j) :
    pairCnt4 (evalShapeFast (prepShape a b) u) i j =
      ((insFinset m q u).filter fun x =>
        x.2.symm ⟨i.val + 2, by omega⟩ < x.2.symm ⟨j.val + 2, by omega⟩).card := by
  have hirr : ∀ x, shapeRel a b x x = false := by
    intro x
    cases h : shapeRel a b x x with
    | false => rfl
    | true => exact absurd ((hrel x x).mp h) (lt_irrefl _)
  have hcov : ∀ p q : Fin 6, ∀ L ∈ genTopos (shapeRel a b), p ∈ L ∧ q ∈ L := by
    intro p q L hL
    have hm := ((mem_genTopos_iff (shapeRel a b) hirr L).mp hL).2.1
    exact ⟨hm p, hm q⟩
  have hsp := evalShapeFast_spec a b u
  have hft := insFinset_fiber_totals m (shapeRel a b) hrel q u huq hu5
  have hsub : ∀ p q : Fin 6, p ≠ q →
      (evalShapeFast (prepShape a b) u).tot -
        ((genTopos (shapeRel a b)).map fun L => if beforeList p q L then monoList u L else 0).sum =
      ((genTopos (shapeRel a b)).map fun L => if beforeList q p L then monoList u L else 0).sum := by
    intro p q hpq
    have hs := beforeList_symm_sum (genTopos (shapeRel a b)) u hpq (hcov p q)
    rw [hsp.1]
    omega
  rw [hft.2 ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
    (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))]
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact absurd rfl hij
  · exact hsp.2.1
  · exact hsp.2.2.1
  · exact hsp.2.2.2.1
  · dsimp only [pairCnt4]; rw [hsp.2.1]; exact hsub 2 3 (by decide)
  · exact absurd rfl hij
  · exact hsp.2.2.2.2.1
  · exact hsp.2.2.2.2.2.1
  · dsimp only [pairCnt4]; rw [hsp.2.2.1]; exact hsub 2 4 (by decide)
  · dsimp only [pairCnt4]; rw [hsp.2.2.2.2.1]; exact hsub 3 4 (by decide)
  · exact absurd rfl hij
  · exact hsp.2.2.2.2.2.2
  · dsimp only [pairCnt4]; rw [hsp.2.2.2.1]; exact hsub 2 5 (by decide)
  · dsimp only [pairCnt4]; rw [hsp.2.2.2.2.2.1]; exact hsub 3 5 (by decide)
  · dsimp only [pairCnt4]; rw [hsp.2.2.2.2.2.2]; exact hsub 4 5 (by decide)
  · exact absurd rfl hij

/- ### Section 6: The 22 Farkas certificates for `s = 1` and `s = 2` -/

private def vec4 (a0 a1 a2 a3 : ℕ) : Fin 4 → ℕ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3

private def vec5 (a0 a1 a2 a3 a4 : ℕ) : Fin 5 → ℕ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4

private def vec7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) : Fin 7 → ℕ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6

private def relOfEdges {r : ℕ} (edges : List (Fin r × Fin r)) (i j : Fin r) : Bool :=
  edges.any fun e => e.1 == i && e.2 == j

-- Case s1_K2_M2eq2: D = {0:a, 1:b, 2:c, 3:d1, 4:d2}, rels: a<c, c<d1, c<d2, a<d1, a<d2
private def rel_s1_K2_M2eq2 : Fin 5 → Fin 5 → Bool :=
  relOfEdges [(0,2), (2,3), (2,4), (0,3), (0,4)]

private def chk_s1_K2_M2eq2 (terms : List (Fin 5 × Fin 5 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s1_K2_M2eq2 terms
  allN 3 fun gb => allN 5 fun g1 => allN 5 fun g2 =>
    if g1 == 0 || g2 == 0 then checkFarkasVec prep (vec5 0 gb 0 g1 g2) else true

private lemma cert_s1_K2_M2eq2_bc_hi : chk_s1_K2_M2eq2 [(1, 2, true, 1)] = true := by decide
private lemma cert_s1_K2_M2eq2_bd2_lo : chk_s1_K2_M2eq2 [(1, 4, false, 1)] = true := by decide
private lemma cert_s1_K2_M2eq2_comb :
    chk_s1_K2_M2eq2 [(1, 2, false, 3), (1, 4, true, 2), (3, 4, false, 1)] = true := by decide

-- Case s1_K2_M2ge3: D = {0:a, 1:b, 2:c, 3:d1, 4:d2, 5:d3}, rels: a<c<d1,d2,d3; b<d3
private def rel_s1_K2_M2ge3 : Fin 6 → Fin 6 → Bool :=
  relOfEdges [(0,2), (2,3), (2,4), (2,5), (0,3), (0,4), (0,5), (1,5)]

private def chk_s1_K2_M2ge3 (terms : List (Fin 6 × Fin 6 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s1_K2_M2ge3 terms
  allN 3 fun gb => allN 4 fun g1 => allN 4 fun g2 => allN 5 fun g3 =>
    if decide (gb ≤ g3) then checkFarkasVec prep (vec6 0 gb 0 g1 g2 g3) else true

private lemma cert_s1_K2_M2ge3_bc_lo : chk_s1_K2_M2ge3 [(1, 2, false, 1)] = true := by decide
private lemma cert_s1_K2_M2ge3_bc_hi : chk_s1_K2_M2ge3 [(1, 2, true, 1)] = true := by decide

-- Case s1_Kge3: D = {0:a, 1:b, 2:c, 3:d1, 4:d2, 5:d3}, rels: a<c<d1,d2,d3
private def rel_s1_Kge3 : Fin 6 → Fin 6 → Bool :=
  relOfEdges [(0,2), (2,3), (2,4), (2,5), (0,3), (0,4), (0,5)]

private def chk_s1_Kge3 (terms : List (Fin 6 × Fin 6 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s1_Kge3 terms
  allN 2 fun gb => allN 4 fun g1 => allN 4 fun g2 => allN 4 fun g3 =>
    checkFarkasVec prep (vec6 0 gb 0 g1 g2 g3)

private lemma cert_s1_Kge3_comb :
    chk_s1_Kge3 [(3, 4, false, 1), (4, 5, false, 1)] = true := by decide

-- Case s2_2c: D = {0:a, 1:b, 2:c, 3:d}, rels: a<c, b<d
private def rel_s2_2c : Fin 4 → Fin 4 → Bool :=
  relOfEdges [(0,2), (1,3)]

private def chk_s2_2c (terms : List (Fin 4 × Fin 4 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2c terms
  allN 5 fun ga => allN 5 fun gb => allN 5 fun gc => allN 5 fun gd =>
    if decide (ga ≤ gc ∧ gb ≤ gd ∧ (gc = 0 ∨ gd = 0)) then
      checkFarkasVec prep (vec4 ga gb gc gd)
    else true

private lemma cert_s2_2c_ad_lo : chk_s2_2c [(0, 3, false, 1)] = true := by decide
private lemma cert_s2_2c_comb : chk_s2_2c [(0, 3, true, 1), (0, 1, false, 1)] = true := by decide

-- Case s2_2a: D = {0:a, 1:b, 2:c, 3:d}, rels: a<c, a<d, b<c
private def rel_s2_2a : Fin 4 → Fin 4 → Bool :=
  relOfEdges [(0,2), (0,3), (1,2)]

private def chk_s2_2a (terms : List (Fin 4 × Fin 4 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2a terms
  allN 5 fun gb => allN 6 fun gc => allN 5 fun gd =>
    if decide (gb ≤ gc ∧ (gc = 0 ∨ gd = 0)) then
      checkFarkasVec prep (vec4 0 gb gc gd)
    else true

private lemma cert_s2_2a_bd_lo : chk_s2_2a [(1, 3, false, 1)] = true := by decide

-- Case s2_2b base: D = {0:a, 1:b, 2:c, 3:d}, rels: a<c, a<d
private def rel_s2_2b : Fin 4 → Fin 4 → Bool :=
  relOfEdges [(0,2), (0,3)]

private def chk_s2_2b (terms : List (Fin 4 × Fin 4 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b terms
  allN 4 fun gb => allN 5 fun gc => allN 5 fun gd =>
    if decide (gc = 0 ∨ gd = 0) then checkFarkasVec prep (vec4 0 gb gc gd) else true

private lemma cert_s2_2b_bc_bd_lo :
    chk_s2_2b [(1, 2, false, 1), (1, 3, false, 1)] = true := by decide
private lemma cert_s2_2b_bc_lo_bd_hi :
    chk_s2_2b [(1, 2, false, 1), (1, 3, true, 1)] = true := by decide

private def chk_s2_2b_Fempty (terms : List (Fin 4 × Fin 4 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b terms
  allN 4 fun gb => allN 5 fun gc => checkFarkasVec prep (vec4 0 gb gc 0)

private lemma cert_s2_2b_Fempty : chk_s2_2b_Fempty [(1, 3, true, 1)] = true := by decide

-- Case s2_2b ef (T,F), (F,T), (F,F): D = {0:a, 1:b, 2:c, 3:d, 4:e, 5:f}
private def rel_s2_2b_ef_TF : Fin 6 → Fin 6 → Bool :=
  relOfEdges [(0,2), (0,3), (3,4), (0,4), (2,5), (0,5), (1,4)]

private def chk_s2_2b_ef_TF (terms : List (Fin 6 × Fin 6 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b_ef_TF terms
  allN 3 fun gb => allN 4 fun gc => allN 4 fun gd => allN 5 fun ge => allN 4 fun gf =>
    if decide ((gc = 0 ∨ gd = 0) ∧ gd ≤ ge ∧ gb ≤ ge ∧ gc ≤ gf) then
      checkFarkasVec prep (vec6 0 gb gc gd ge gf)
    else true

private lemma cert_s2_2b_ef_TF :
    chk_s2_2b_ef_TF [(1, 3, true, 1), (2, 3, false, 1)] = true := by decide

private def rel_s2_2b_ef_FT : Fin 6 → Fin 6 → Bool :=
  relOfEdges [(0,2), (0,3), (3,4), (0,4), (2,5), (0,5), (1,5)]

private def chk_s2_2b_ef_FT (terms : List (Fin 6 × Fin 6 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b_ef_FT terms
  allN 3 fun gb => allN 4 fun gc => allN 4 fun gd => allN 4 fun ge => allN 5 fun gf =>
    if decide ((gc = 0 ∨ gd = 0) ∧ gd ≤ ge ∧ gc ≤ gf ∧ gb ≤ gf) then
      checkFarkasVec prep (vec6 0 gb gc gd ge gf)
    else true

private lemma cert_s2_2b_ef_FT :
    chk_s2_2b_ef_FT [(1, 3, true, 1), (2, 3, false, 1)] = true := by decide

private def rel_s2_2b_ef_FF : Fin 6 → Fin 6 → Bool :=
  relOfEdges [(0,2), (0,3), (3,4), (0,4), (2,5), (0,5)]

private def chk_s2_2b_ef_FF (terms : List (Fin 6 × Fin 6 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b_ef_FF terms
  allN 2 fun gb => allN 4 fun gc => allN 4 fun gd => allN 4 fun ge => allN 4 fun gf =>
    if decide ((gc = 0 ∨ gd = 0) ∧ gd ≤ ge ∧ gc ≤ gf) then
      checkFarkasVec prep (vec6 0 gb gc gd ge gf)
    else true

private lemma cert_s2_2b_ef_FF :
    chk_s2_2b_ef_FF [(1, 2, true, 1), (1, 3, true, 1)] = true := by decide

-- Case s2_2b exists z: D = {0:a, 1:b, 2:c, 3:d, 4:z}, rels: a<c, a<d, c<z, d<z, a<z
private def rel_s2_2b_z : Fin 5 → Fin 5 → Bool :=
  relOfEdges [(0,2), (0,3), (2,4), (3,4), (0,4)]

private def chk_s2_2b_z (terms : List (Fin 5 × Fin 5 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b_z terms
  allN 3 fun gb => allN 5 fun gc => allN 5 fun gd => allN 6 fun gz =>
    if decide ((gc = 0 ∨ gd = 0) ∧ gc ≤ gz ∧ gd ≤ gz) then
      checkFarkasVec prep (vec5 0 gb gc gd gz)
    else true

private lemma cert_s2_2b_z :
    chk_s2_2b_z [(1, 3, true, 2), (2, 3, false, 1)] = true := by decide

-- Case s2_2b gb=0 |F|>=2: D = {0:a, 1:b, 2:c, 3:d, 4:f1, 5:f2}
private def rel_s2_2b_Fge2 : Fin 6 → Fin 6 → Bool :=
  relOfEdges [(0,2), (0,3), (1,4), (1,5), (2,4), (2,5), (0,4), (0,5)]

private def chk_s2_2b_Fge2 (terms : List (Fin 6 × Fin 6 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b_Fge2 terms
  allN 5 fun gc => allN 3 fun gd => allN 5 fun gf1 => allN 5 fun gf2 =>
    if decide ((gc = 0 ∨ gd = 0) ∧ gc ≤ gf1 ∧ gc ≤ gf2) then
      checkFarkasVec prep (vec6 0 0 gc gd gf1 gf2)
    else true

private lemma cert_s2_2b_Fge2 : chk_s2_2b_Fge2 [(2, 3, false, 1)] = true := by decide

-- Case s2_2b gb=0 |E|=1, |F|=1: D = {0:a, 1:b, 2:c, 3:d, 4:e, 5:f}
private def rel_s2_2b_E1F1 : Fin 6 → Fin 6 → Bool :=
  relOfEdges [(0,2), (0,3), (3,4), (0,4), (2,5), (0,5), (1,4), (1,5)]

private def chk_s2_2b_E1F1 (terms : List (Fin 6 × Fin 6 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b_E1F1 terms
  allN 4 fun gc => allN 4 fun gd => allN 5 fun ge => allN 5 fun gf =>
    if decide ((gc = 0 ∨ gd = 0) ∧ gd ≤ ge ∧ (gc = 0 ∨ ge = 0) ∧ gc ≤ gf ∧ (gd = 0 ∨ gf = 0)) then
      checkFarkasVec prep (vec6 0 0 gc gd ge gf)
    else true

private lemma cert_s2_2b_E1F1_ce_lo : chk_s2_2b_E1F1 [(2, 4, false, 1)] = true := by decide
private lemma cert_s2_2b_E1F1_comb :
    chk_s2_2b_E1F1 [(2, 3, false, 2), (2, 4, true, 1)] = true := by decide

-- Case s2_2b gb=0 |E|>=2, |F|=1: D = {0:a, 1:b, 2:c, 3:d, 4:e1, 5:e2, 6:f}
private def rel_s2_2b_E2F1 : Fin 7 → Fin 7 → Bool :=
  relOfEdges [(0,2), (0,3), (1,4), (1,5), (1,6), (3,4), (3,5), (2,6), (0,4), (0,5), (0,6)]

private def chk_s2_2b_E2F1 (terms : List (Fin 7 × Fin 7 × Bool × ℕ)) : Bool :=
  let prep := prepFarkas rel_s2_2b_E2F1 terms
  allN 3 fun gc => allN 4 fun gd => allN 4 fun gf => allN 4 fun ge1 => allN 4 fun ge2 =>
    if decide ((gc = 0 ∨ gd = 0) ∧ gc ≤ gf ∧ (gd = 0 ∨ gf = 0) ∧ gd ≤ ge1 ∧ gd ≤ ge2) then
      checkFarkasVec prep (vec7 0 0 gc gd ge1 ge2 gf)
    else true

private lemma cert_s2_2b_E2F1_ce2_lo : chk_s2_2b_E2F1 [(2, 5, false, 1)] = true := by decide
private lemma cert_s2_2b_E2F1_e1f_lo :
    chk_s2_2b_E2F1 [(2, 3, false, 1), (4, 6, false, 1)] = true := by decide
private lemma cert_s2_2b_E2F1_comb :
    chk_s2_2b_E2F1 [(1, 3, true, 55), (2, 3, false, 16), (4, 5, false, 9),
      (2, 5, true, 12), (4, 6, true, 7)] = true := by decide

private def vec3 (a0 a1 a2 : ℕ) : Fin 3 → ℕ
  | 0 => a0 | 1 => a1 | 2 => a2

private def rel_s1_K0 : Fin 3 → Fin 3 → Bool := relOfEdges [(0, 2)]

private lemma cert_s1_K0_lo :
    checkFarkasVec (prepFarkas rel_s1_K0 [(1, 2, false, 1)]) (vec3 0 0 0) = true := by decide
private lemma cert_s1_K0_hi :
    checkFarkasVec (prepFarkas rel_s1_K0 [(1, 2, true, 1)]) (vec3 0 0 0) = true := by decide

/- ### Section 7: Poset structure helpers, `s = 0`, `s >= 5`, and `s = 1` -/

private def NoBal (P : Type) [Fintype P] [PartialOrder P] : Prop :=
  ∀ x y : P, 3 * ltCnt x y < (linExt P).card ∨ 2 * (linExt P).card < 3 * ltCnt x y

private lemma noBal_to_rat {P : Type} [Fintype P] [PartialOrder P] (hno : NoBal P) :
    ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)) := by
  intro x y ⟨h1, h2⟩
  have hpos : (0 : ℚ) < ((linExt P).card : ℚ) := by
    exact_mod_cast (linExt_nonempty P).card_pos
  have h1' : ((linExt P).card : ℚ) ≤ 3 * (ltCnt x y : ℚ) := by
    rw [le_div_iff₀ hpos] at h1; linarith
  have h2' : 3 * (ltCnt x y : ℚ) ≤ 2 * ((linExt P).card : ℚ) := by
    rw [div_le_iff₀ hpos] at h2; linarith
  have h1n : (linExt P).card ≤ 3 * ltCnt x y := by exact_mod_cast h1'
  have h2n : 3 * ltCnt x y ≤ 2 * (linExt P).card := by exact_mod_cast h2'
  rcases hno x y with h | h <;> omega

private lemma noBal_flip {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P) {x y : P} (hne : x ≠ y) :
    3 * ltCnt x y < (linExt P).card ↔ 2 * (linExt P).card < 3 * ltCnt y x := by
  have hsum := ltCnt_add_symm hne
  rcases hno x y with h | h <;> omega

private lemma noBal_wlog_lt {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P) {x y : P} (hne : x ≠ y) :
    3 * ltCnt x y < (linExt P).card ∨ 3 * ltCnt y x < (linExt P).card := by
  have hsum := ltCnt_add_symm hne
  rcases hno x y with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

private lemma swap_min_balanced {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P) {a b : P} (hab : a ≠ b)
    (ha : ∀ y : P, ¬ y < a) (hb : ∀ y : P, ¬ y < b)
    (heq : ∀ z : P, z ≠ a → z ≠ b → (a < z ↔ b < z)) : False := by
  let sw : Equiv.Perm P := Equiv.swap a b
  let φ : (Fin (Fintype.card P) ≃ P) → (Fin (Fintype.card P) ≃ P) := fun e => e.trans sw
  have hφ_mem : ∀ e ∈ linExt P, φ e ∈ linExt P := by
    intro e he
    rw [mem_linExt] at he ⊢
    intro i j hij
    rcases eq_or_lt_of_le hij with hEq | hlt
    · exact (Equiv.injective (φ e) hEq).le
    · have hya : e j ≠ a := by
        intro h
        have hlt' : (φ e) i < b := by simpa [φ, sw, h] using hlt
        exact hb _ hlt'
      have hyb : e j ≠ b := by
        intro h
        have hlt' : (φ e) i < a := by simpa [φ, sw, h] using hlt
        exact ha _ hlt'
      have hφj : (φ e) j = e j := by
        change sw (e j) = e j
        exact Equiv.swap_apply_of_ne_of_ne hya hyb
      rw [hφj] at hlt
      have hlt_orig : e i < e j := by
        by_cases hxa : e i = a
        · rw [hxa]
          have : b < e j := by simpa [φ, sw, hxa] using hlt
          exact (heq (e j) hya hyb).mpr this
        · by_cases hxb : e i = b
          · rw [hxb]
            have : a < e j := by simpa [φ, sw, hxb] using hlt
            exact (heq (e j) hya hyb).mp this
          · have hφi : (φ e) i = e i := by
              change sw (e i) = e i
              exact Equiv.swap_apply_of_ne_of_ne hxa hxb
            rwa [hφi] at hlt
      exact he i j hlt_orig.le
  have hφ_inv : ∀ e, φ (φ e) = e := by
    intro e; ext i; simp [φ, sw]
  have hφ_symm_a : ∀ e : Fin (Fintype.card P) ≃ P, (φ e).symm a = e.symm b := by
    intro e; simp [φ, sw]
  have hφ_symm_b : ∀ e : Fin (Fintype.card P) ≃ P, (φ e).symm b = e.symm a := by
    intro e; simp [φ, sw]
  have hcnt : ltCnt a b = ltCnt b a := by
    unfold ltCnt
    refine card_bij (fun e _ => φ e) ?_ ?_ ?_
    · intro e he
      obtain ⟨heL, hlt⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hφ_mem e heL, by rw [hφ_symm_b, hφ_symm_a]; exact hlt⟩
    · intro e₁ _ e₂ _ hEq
      have := congrArg φ hEq
      rwa [hφ_inv, hφ_inv] at this
    · intro e he
      obtain ⟨heL, hlt⟩ := mem_filter.mp he
      refine ⟨φ e, mem_filter.mpr ⟨hφ_mem e heL, ?_⟩, hφ_inv e⟩
      rw [hφ_symm_a, hφ_symm_b]; exact hlt
  have hsum := ltCnt_add_symm hab
  have hpos : 0 < (linExt P).card := (linExt_nonempty P).card_pos
  rcases hno a b with h | h <;> omega

private def embOfList {P : Type} {r : ℕ} (l : List P) (hnd : l.Nodup) (hlen : l.length = r) :
    Fin r ↪ P :=
  ⟨fun i => l[i.val]'(by omega),
   fun i j hEq => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)⟩

private lemma mem_range_embOfList {P : Type} {r : ℕ} (l : List P) (hnd : l.Nodup) (hlen : l.length = r)
    (x : P) : x ∈ Set.range (embOfList l hnd hlen) ↔ x ∈ l := by
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem _
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i, by omega⟩, rfl⟩

private lemma incomp_le_six_of_Iio_sub {P : Type} [Fintype P] [PartialOrder P]
    (hcap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    {x : P} (S : Finset P) (hS : S.card ≤ 3) (hsub : ∀ y : P, y < x → y ∈ S) :
    Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6 := by
  apply hcap x
  have h1 : Set.Iio x ⊆ (S : Set P) := fun y hy => hsub y hy
  have h2 := Set.ncard_le_ncard h1 (S.finite_toSet)
  rw [Set.ncard_coe_finset] at h2
  omega

private lemma exists_min_le {P : Type} [Fintype P] [PartialOrder P] (x : P) :
    ∃ m : P, (∀ y : P, ¬ y < m) ∧ m ≤ x := by
  let S : Finset P := univ.filter (· ≤ x)
  have hne : (S : Set P).Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  obtain ⟨m, hmS, hmin⟩ := (S.finite_toSet).exists_minimal hne
  have hmx : m ≤ x := (mem_filter.mp hmS).2
  refine ⟨m, ?_, hmx⟩
  intro y hy
  have hyS : y ∈ (S : Set P) := mem_filter.mpr ⟨mem_univ _, hy.le.trans hmx⟩
  exact hy.not_ge (hmin hyS hy.le)

private lemma exists_lev1_le {P : Type} [Fintype P] [PartialOrder P]
    (M₀ : Finset P) (hM₀ : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m)
    (M₁ : Finset P) (hM₁ : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀)
    {x : P} (hx : x ∉ M₀) : ∃ t ∈ M₁, t ≤ x := by
  let S : Finset P := (univ.filter (· ≤ x)) \ M₀
  have hne : (S : Set P).Nonempty := ⟨x, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_rfl⟩, hx⟩⟩
  obtain ⟨t, htS, hmin⟩ := (S.finite_toSet).exists_minimal hne
  obtain ⟨htx, ht0⟩ := mem_sdiff.mp htS
  have htx' : t ≤ x := (mem_filter.mp htx).2
  refine ⟨t, (hM₁ t).mpr ⟨?_, ?_⟩, htx'⟩
  · by_contra hall
    push Not at hall
    exact ht0 ((hM₀ t).mpr hall)
  · intro i hit
    by_contra hi0
    have hiS : i ∈ (S : Set P) :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hit.le.trans htx'⟩, hi0⟩
    exact hit.not_ge (hmin hiS hit.le)

private lemma exists_lev2_le {P : Type} [Fintype P] [PartialOrder P]
    (M₀ M₁ M₂ : Finset P)
    (hM₂ : ∀ u, u ∈ M₂ ↔ u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁)
    {x : P} (hx0 : x ∉ M₀) (hx1 : x ∉ M₁) : ∃ u ∈ M₂, u ≤ x := by
  let S : Finset P := (univ.filter (· ≤ x)) \ (M₀ ∪ M₁)
  have hne : (S : Set P).Nonempty :=
    ⟨x, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_rfl⟩, by simp [hx0, hx1]⟩⟩
  obtain ⟨u, huS, hmin⟩ := (S.finite_toSet).exists_minimal hne
  obtain ⟨hux, hu01⟩ := mem_sdiff.mp huS
  have hux' : u ≤ x := (mem_filter.mp hux).2
  simp only [mem_union, not_or] at hu01
  refine ⟨u, (hM₂ u).mpr ⟨hu01.1, hu01.2, ?_⟩, hux'⟩
  intro i hiu
  by_contra hi01
  have hiS : i ∈ (S : Set P) :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hiu.le.trans hux'⟩, hi01⟩
  exact hiu.not_ge (hmin hiS hiu.le)

private def liftPerm4 (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun x := if h : 2 ≤ x.val then ⟨(σ ⟨x.val - 2, by omega⟩).val + 2, by omega⟩ else x
  invFun x := if h : 2 ≤ x.val then ⟨(σ.symm ⟨x.val - 2, by omega⟩).val + 2, by omega⟩ else x
  left_inv x := by
    by_cases h : 2 ≤ x.val
    · simp only [h, ↓reduceDIte]
      have h2 : 2 ≤ (σ ⟨x.val - 2, by omega⟩).val + 2 := by omega
      simp only [h2, ↓reduceDIte]
      apply Fin.ext
      have hsub : (σ ⟨x.val - 2, by omega⟩).val + 2 - 2 = (σ ⟨x.val - 2, by omega⟩).val := by omega
      simp only [hsub, Fin.eta, Equiv.symm_apply_apply]
      omega
    · simp [h]
  right_inv x := by
    by_cases h : 2 ≤ x.val
    · simp only [h, ↓reduceDIte]
      have h2 : 2 ≤ (σ.symm ⟨x.val - 2, by omega⟩).val + 2 := by omega
      simp only [h2, ↓reduceDIte]
      apply Fin.ext
      have hsub : (σ.symm ⟨x.val - 2, by omega⟩).val + 2 - 2 = (σ.symm ⟨x.val - 2, by omega⟩).val := by omega
      simp only [hsub, Fin.eta, Equiv.apply_symm_apply]
      omega
    · simp [h]

private lemma liftPerm4_zero (σ : Equiv.Perm (Fin 4)) : liftPerm4 σ 0 = 0 := by
  change (liftPerm4 σ).toFun 0 = 0; simp [liftPerm4]

private lemma liftPerm4_one (σ : Equiv.Perm (Fin 4)) : liftPerm4 σ 1 = 1 := by
  change (liftPerm4 σ).toFun 1 = 1; simp [liftPerm4]

private lemma liftPerm4_add2 (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    liftPerm4 σ ⟨j.val + 2, by omega⟩ = ⟨(σ j).val + 2, by omega⟩ := by
  change (liftPerm4 σ).toFun ⟨j.val + 2, by omega⟩ = _
  dsimp only [liftPerm4]
  have h2 : 2 ≤ j.val + 2 := by omega
  simp only [h2, ↓reduceDIte]
  apply Fin.ext
  dsimp only
  have hsub : (⟨j.val + 2 - 2, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
  rw [hsub]

private lemma insFinset_card_perm {P : Type} [Fintype P] [PartialOrder P] {r : ℕ}
    (m : Fin r ↪ P) (τ : Equiv.Perm (Fin r)) (q : ℕ) (u : Fin r → ℕ) :
    (insFinset (τ.toEmbedding.trans m) q (fun i => u (τ i))).card = (insFinset m q u).card := by
  refine card_bij (fun x _ => (fun t => x.1 (τ.symm t), x.2.trans τ)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hbd, hmono, hord_x⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
    · intro t; have := hbd (τ.symm t); simpa using this
    · intro i j hij; simpa using hmono i j hij
    · intro t s hle
      have := hord_x (τ.symm t) (τ.symm s) (by simpa using hle)
      simpa using this
  · intro x₁ _ x₂ _ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    refine Prod.ext (funext fun t => ?_) ?_
    · have := congrFun h1 (τ t); simpa using this
    · exact Equiv.ext fun i => τ.injective (by simpa using congrArg (fun e : Equiv.Perm (Fin r) => e i) h2)
  · intro x hx
    obtain ⟨_, hbd, hmono, hord_x⟩ := mem_filter.mp hx
    refine ⟨(fun t => x.1 (τ t), x.2.trans τ.symm), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · intro t; exact hbd (τ t)
    · intro i j hij; simpa using hmono i j hij
    · intro t s hle; simpa using hord_x (τ t) (τ s) hle
    · exact Prod.ext (funext fun t => by simp) (Equiv.ext fun i => by simp)

private lemma insFinset_filter_perm {P : Type} [Fintype P] [PartialOrder P] {r : ℕ}
    (m : Fin r ↪ P) (τ : Equiv.Perm (Fin r)) (q : ℕ) (u : Fin r → ℕ) (a b : Fin r) :
    ((insFinset (τ.toEmbedding.trans m) q (fun i => u (τ i))).filter fun x =>
      x.2.symm a < x.2.symm b).card =
    ((insFinset m q u).filter fun x =>
      x.2.symm (τ a) < x.2.symm (τ b)).card := by
  refine card_bij (fun x _ => (fun t => x.1 (τ.symm t), x.2.trans τ)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxins, hxlt⟩ := mem_filter.mp hx
    obtain ⟨_, hbd, hmono, hord_x⟩ := mem_filter.mp hxins
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · intro t; have := hbd (τ.symm t); simpa using this
    · intro i j hij; simpa using hmono i j hij
    · intro t s hle; simpa using hord_x (τ.symm t) (τ.symm s) (by simpa using hle)
    · simpa using hxlt
  · intro x₁ _ x₂ _ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    refine Prod.ext (funext fun t => ?_) ?_
    · have := congrFun h1 (τ t); simpa using this
    · exact Equiv.ext fun i => τ.injective (by simpa using congrArg (fun e : Equiv.Perm (Fin r) => e i) h2)
  · intro x hx
    obtain ⟨hxins, hxlt⟩ := mem_filter.mp hx
    obtain ⟨_, hbd, hmono, hord_x⟩ := mem_filter.mp hxins
    refine ⟨(fun t => x.1 (τ t), x.2.trans τ.symm),
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro t; exact hbd (τ t)
    · intro i j hij; simpa using hmono i j hij
    · intro t s hle; simpa using hord_x (τ t) (τ s) hle
    · simpa using hxlt
    · exact Prod.ext (funext fun t => by simp) (Equiv.ext fun i => by simp)

private lemma case_s_ge_5_fiber {P : Type} [Fintype P] [PartialOrder P]
    (a b : ℕ) (hba : b ≤ a) (hab : a + b ≤ 4)
    (mBase : Fin 6 ↪ P)
    (hmBase_rel : ∀ i j : Fin 6, shapeRel a b i j = true ↔ mBase i < mBase j)
    (ord : Equiv.Perm (Fin 4))
    (q : ℕ) (u : Fin 6 → ℕ)
    (huq : ∀ i : Fin 6, u i ≤ q)
    (hu0 : u 0 ≤ 5 - b) (hu1 : u 1 ≤ 5 - a)
    (hw : ∀ j : Fin 4, u ⟨j.val + 2, by omega⟩ ≤ if a + b ≤ j.val then 3 else 2)
    (hmono : ∀ i j : Fin 6, mBase i < mBase j → u i ≤ u j) :
    ((insFinset mBase q u).filter fun x =>
        x.2.symm ⟨(ord 0).val + 2, by omega⟩ < x.2.symm ⟨(ord 1).val + 2, by omega⟩).card +
    ((insFinset mBase q u).filter fun x =>
        x.2.symm ⟨(ord 1).val + 2, by omega⟩ < x.2.symm ⟨(ord 2).val + 2, by omega⟩).card +
    ((insFinset mBase q u).filter fun x =>
        x.2.symm ⟨(ord 2).val + 2, by omega⟩ < x.2.symm ⟨(ord 3).val + 2, by omega⟩).card ≤
    2 * (insFinset mBase q u).card := by
  let key : Fin 4 → ℕ := fun j =>
    (if j.val < a then 0 else if j.val < a + b then 1 else 2) * 100 + u ⟨j.val + 2, by omega⟩
  let σ : Equiv.Perm (Fin 4) := Tuple.sort key
  have hσ_mono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  have hσ_block : ∀ j : Fin 4,
      (j.val < a ↔ (σ j).val < a) ∧ (j.val < a + b ↔ (σ j).val < a + b) := by
    have hcard_lt : ∀ k : ℕ, k ≤ 4 →
        (univ.filter fun j : Fin 4 => j.val < k).card = k := by
      intro k hk
      have : (univ.filter fun j : Fin 4 => j.val < k).card = (range k).card := by
        refine card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro x hx; rw [mem_range] at hx
          exact ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
      rw [this, card_range]
    have hkey_lt100 : ∀ j : Fin 4, u ⟨j.val + 2, by omega⟩ < 100 := by
      intro j; have := hw j; split_ifs at this <;> omega
    have hblk_mono : ∀ i j : Fin 4, i ≤ j →
        (if (σ i).val < a then 0 else if (σ i).val < a + b then 1 else 2) ≤
        (if (σ j).val < a then 0 else if (σ j).val < a + b then 1 else 2) := by
      intro i j hij
      have hkm := hσ_mono hij
      dsimp only [Function.comp_apply, key] at hkm
      have h1 := hkey_lt100 (σ i)
      have h2 := hkey_lt100 (σ j)
      omega
    have hpre_eq : ∀ k : ℕ, k ≤ 4 →
        (∀ i j : Fin 4, i ≤ j → (σ j).val < k → (σ i).val < k) →
        ∀ j : Fin 4, j.val < k ↔ (σ j).val < k := by
      intro k hk hdown_k
      have hcard_pre : (univ.filter fun j : Fin 4 => (σ j).val < k).card = k := by
        trans (univ.filter fun j : Fin 4 => j.val < k).card
        · refine card_bij (fun j _ => σ j) ?_ ?_ ?_
          · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact σ.injective h
          · intro x hx; exact ⟨σ.symm x, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩, by simp⟩
        · exact hcard_lt k hk
      have hset_eq : (univ.filter fun j : Fin 4 => (σ j).val < k) = (univ.filter fun j : Fin 4 => j.val < k) := by
        apply eq_of_subset_of_card_le
        · intro j hj
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          by_contra hge
          have hsub : univ.filter (fun i : Fin 4 => i ≤ j) ⊆ univ.filter (fun i : Fin 4 => (σ i).val < k) := by
            intro i hi
            exact mem_filter.mpr ⟨mem_univ _, hdown_k i j (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
          have hle := card_le_card hsub
          have hle_j : (univ.filter fun i : Fin 4 => i ≤ j).card = j.val + 1 := by
            have : (univ.filter fun i : Fin 4 => i ≤ j).card = (range (j.val + 1)).card := by
              refine card_bij (fun i _ => i.val) ?_ ?_ ?_
              · intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (mem_filter.mp hi).2))
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro x hx; rw [mem_range] at hx
                exact ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.le_iff_val_le_val.mpr (by dsimp only; omega)⟩, rfl⟩
            rw [this, card_range]
          rw [hle_j, hcard_pre] at hle
          omega
        · rw [hcard_pre, hcard_lt k hk]
      intro j
      have := Finset.ext_iff.mp hset_eq j
      simpa [mem_filter] using this.symm
    intro j
    refine ⟨hpre_eq a (by omega) (fun i₁ i₂ hle hlt => ?_) j,
            hpre_eq (a + b) hab (fun i₁ i₂ hle hlt => ?_) j⟩
    · have hm := hblk_mono i₁ i₂ hle
      by_contra hn
      simp only [hlt, ↓reduceIte, hn] at hm
      split_ifs at hm <;> omega
    · have hm := hblk_mono i₁ i₂ hle
      by_contra hn
      have hn1 : ¬ (σ i₁).val < a := by omega
      simp only [hn1, hn, ↓reduceIte] at hm
      split_ifs at hm <;> omega
  let τ : Equiv.Perm (Fin 6) := liftPerm4 σ
  let mPerm : Fin 6 ↪ P := τ.toEmbedding.trans mBase
  have hτ_add2 : ∀ j : Fin 4, τ ⟨j.val + 2, by omega⟩ = ⟨(σ j).val + 2, by omega⟩ := liftPerm4_add2 σ
  have hτ_0 : τ 0 = 0 := liftPerm4_zero σ
  have hτ_1 : τ 1 = 1 := liftPerm4_one σ
  have hmPerm_rel : ∀ i j : Fin 6, shapeRel a b i j = true ↔ mPerm i < mPerm j := by
    intro i j
    change shapeRel a b i j = true ↔ mBase (τ i) < mBase (τ j)
    rw [← hmBase_rel (τ i) (τ j)]
    by_cases hj : 2 ≤ j.val
    · have hj_eq : j = ⟨(⟨j.val - 2, by omega⟩ : Fin 4).val + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hτj : τ j = ⟨(σ ⟨j.val - 2, by omega⟩).val + 2, by omega⟩ := by
        conv_lhs => rw [hj_eq]
        exact hτ_add2 ⟨j.val - 2, by omega⟩
      have hj' : 2 ≤ (τ j).val := by rw [hτj]; dsimp only; omega
      unfold shapeRel aboveM0 aboveM1
      simp only [hj, ↓reduceDIte, hj']
      have hsub : (τ j).val - 2 = (σ ⟨j.val - 2, by omega⟩).val := by rw [hτj]; dsimp only; omega
      have hblk := hσ_block ⟨j.val - 2, by omega⟩
      by_cases hi0 : i.val = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        have hτi : τ i = 0 := by rw [hi_eq]; exact hτ_0
        simp only [hi0, hτi, Fin.val_zero, ↓reduceIte, decide_eq_true_eq]
        dsimp only at hblk ⊢
        simp only [hsub]
        constructor <;> rintro (h | h)
        · exact Or.inl (hblk.1.mp h)
        · exact Or.inr (by omega)
        · exact Or.inl (hblk.1.mpr h)
        · exact Or.inr (by omega)
      · by_cases hi1 : i.val = 1
        · have hi_eq : i = 1 := Fin.ext hi1
          have hτi : τ i = 1 := by rw [hi_eq]; exact hτ_1
          simp only [hi1, hτi, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, decide_eq_true_eq]
          dsimp only at hblk ⊢
          simp only [hsub]
          exact not_lt.symm.trans ((not_congr hblk.1).trans not_lt)
        · have hi2 : 2 ≤ i.val := by omega
          have hi_eq : i = ⟨(⟨i.val - 2, by omega⟩ : Fin 4).val + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hτi : τ i = ⟨(σ ⟨i.val - 2, by omega⟩).val + 2, by omega⟩ := by
            conv_lhs => rw [hi_eq]
            exact hτ_add2 ⟨i.val - 2, by omega⟩
          have hi'0 : (τ i).val ≠ 0 := by rw [hτi]; dsimp only; omega
          have hi'1 : (τ i).val ≠ 1 := by rw [hτi]; dsimp only; omega
          simp only [hi0, hi1, hi'0, hi'1, ↓reduceIte]
    · have hτj : τ j = j := by
        rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
        · have : j = 0 := Fin.ext h0; rw [this]; exact hτ_0
        · have : j = 1 := Fin.ext h1; rw [this]; exact hτ_1
      unfold shapeRel
      rw [hτj]
      simp only [hj, ↓reduceDIte]
  let uPerm : Fin 6 → ℕ := fun i => u (τ i)
  have huPerm_q : ∀ i : Fin 6, uPerm i ≤ q := fun i => huq (τ i)
  have hu0_le : uPerm 0 ≤ 5 - b := by change u (τ 0) ≤ 5 - b; rw [hτ_0]; exact hu0
  have hu1_le : uPerm 1 ≤ 5 - a := by change u (τ 1) ≤ 5 - a; rw [hτ_1]; exact hu1
  have hw_le : ∀ j : Fin 4, uPerm ⟨j.val + 2, by omega⟩ ≤ if a + b ≤ j.val then 3 else 2 := by
    intro j
    change u (τ ⟨j.val + 2, by omega⟩) ≤ _
    rw [hτ_add2 j]
    have h1 := hw (σ j)
    have hblk := (hσ_block j).2
    split_ifs at h1 ⊢ <;> omega
  have hM0_mono : ∀ j : Fin 4, aboveM0 a b j = true → uPerm 0 ≤ uPerm ⟨j.val + 2, by omega⟩ := by
    intro j hj
    have hlt : mBase (τ 0) < mBase (τ ⟨j.val + 2, by omega⟩) := (hmPerm_rel 0 ⟨j.val + 2, by omega⟩).mp (by
      unfold shapeRel; simp [hj])
    exact hmono (τ 0) (τ ⟨j.val + 2, by omega⟩) hlt
  have hM1_mono : ∀ j : Fin 4, aboveM1 a j = true → uPerm 1 ≤ uPerm ⟨j.val + 2, by omega⟩ := by
    intro j hj
    have hlt : mBase (τ 1) < mBase (τ ⟨j.val + 2, by omega⟩) := (hmPerm_rel 1 ⟨j.val + 2, by omega⟩).mp (by
      unfold shapeRel; simp [hj])
    exact hmono (τ 1) (τ ⟨j.val + 2, by omega⟩) hlt
  have huPerm_lt4 : ∀ i : Fin 6, uPerm i < 4 := by
    intro i
    fin_cases i
    · change uPerm 0 < 4
      have := hM0_mono 0 (by unfold aboveM0; simp; omega); have := hw_le 0; split_ifs at * <;> omega
    · change uPerm 1 < 4
      by_cases ha4 : a = 4
      · omega
      · have := hM1_mono 3 (by unfold aboveM1; simp; omega); have := hw_le 3; split_ifs at * <;> omega
    · change uPerm ⟨(0 : Fin 4).val + 2, by omega⟩ < 4; have := hw_le 0; split_ifs at * <;> omega
    · change uPerm ⟨(1 : Fin 4).val + 2, by omega⟩ < 4; have := hw_le 1; split_ifs at * <;> omega
    · change uPerm ⟨(2 : Fin 4).val + 2, by omega⟩ < 4; have := hw_le 2; split_ifs at * <;> omega
    · change uPerm ⟨(3 : Fin 4).val + 2, by omega⟩ < 4; have := hw_le 3; split_ifs at * <;> omega
  have hsort_w : ∀ j₁ j₂ : Fin 4, j₁ ≤ j₂ →
      aboveM0 a b j₁ = aboveM0 a b j₂ → aboveM1 a j₁ = aboveM1 a j₂ →
      uPerm ⟨j₁.val + 2, by omega⟩ ≤ uPerm ⟨j₂.val + 2, by omega⟩ := by
    intro j₁ j₂ hle h0 h1
    have hkm := hσ_mono hle
    dsimp only [Function.comp_apply, key] at hkm
    have hb1 := hσ_block j₁
    have hb2 := hσ_block j₂
    have hsame_a : j₁.val < a ↔ j₂.val < a := by
      unfold aboveM1 at h1; simp only [decide_eq_decide] at h1; omega
    have hsame_ab : j₁.val < a + b ↔ j₂.val < a + b := by
      unfold aboveM0 at h0; simp only [decide_eq_decide] at h0; omega
    have hsame_blk : (if (σ j₁).val < a then 0 else if (σ j₁).val < a + b then 1 else 2) =
        (if (σ j₂).val < a then 0 else if (σ j₂).val < a + b then 1 else 2) := by
      by_cases hA1 : (σ j₁).val < a
      · have hA2 : (σ j₂).val < a := hb2.1.mp (hsame_a.mp (hb1.1.mpr hA1))
        simp [hA1, hA2]
      · have hA2 : ¬ (σ j₂).val < a := fun h => hA1 (hb1.1.mp (hsame_a.mpr (hb2.1.mpr h)))
        by_cases hB1 : (σ j₁).val < a + b
        · have hB2 : (σ j₂).val < a + b := hb2.2.mp (hsame_ab.mp (hb1.2.mpr hB1))
          simp [hA1, hA2, hB1, hB2]
        · have hB2 : ¬ (σ j₂).val < a + b := fun h => hB1 (hb1.2.mp (hsame_ab.mpr (hb2.2.mpr h)))
          simp [hA1, hA2, hB1, hB2]
    rw [hsame_blk] at hkm
    change u (τ ⟨j₁.val + 2, by omega⟩) ≤ u (τ ⟨j₂.val + 2, by omega⟩)
    rw [hτ_add2, hτ_add2]; omega
  have hcert := cert_ge5_shape hba hab
  unfold checkShapeGe5 at hcert
  have hc0 := allN_true hcert (huPerm_lt4 0)
  unfold checkShapeGe5U0 at hc0
  have hc1 := allN_true hc0 (huPerm_lt4 1)
  have hc2 := allN_true hc1 (huPerm_lt4 2)
  have hc3 := allN_true hc2 (huPerm_lt4 3)
  have hc4 := allN_true hc3 (huPerm_lt4 4)
  have hc5 := allN_true hc4 (huPerm_lt4 5)
  have hvalid : validVecGe5 a b (uPerm 0) (uPerm 1) (uPerm 2) (uPerm 3) (uPerm 4) (uPerm 5) = true := by
    unfold validVecGe5
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu0_le, hu1_le⟩, hw_le 0⟩, hw_le 1⟩, hw_le 2⟩, hw_le 3⟩,
      ⟨⟨⟨match h : aboveM0 a b 0 with | false => Or.inl rfl | true => Or.inr (hM0_mono 0 h),
         match h : aboveM0 a b 1 with | false => Or.inl rfl | true => Or.inr (hM0_mono 1 h)⟩,
         match h : aboveM0 a b 2 with | false => Or.inl rfl | true => Or.inr (hM0_mono 2 h)⟩,
         match h : aboveM0 a b 3 with | false => Or.inl rfl | true => Or.inr (hM0_mono 3 h)⟩⟩,
      ⟨⟨⟨match h : aboveM1 a 0 with | false => Or.inl rfl | true => Or.inr (hM1_mono 0 h),
         match h : aboveM1 a 1 with | false => Or.inl rfl | true => Or.inr (hM1_mono 1 h)⟩,
         match h : aboveM1 a 2 with | false => Or.inl rfl | true => Or.inr (hM1_mono 2 h)⟩,
         match h : aboveM1 a 3 with | false => Or.inl rfl | true => Or.inr (hM1_mono 3 h)⟩⟩,
      by by_cases hs : (aboveM0 a b 0 == aboveM0 a b 1 && aboveM1 a 0 == aboveM1 a 1) = true
         · simp only [Bool.and_eq_true, beq_iff_eq] at hs
           exact Or.inr (hsort_w 0 1 (by decide) hs.1 hs.2)
         · exact Or.inl (Bool.eq_false_iff.mpr hs)⟩,
      by by_cases hs : (aboveM0 a b 1 == aboveM0 a b 2 && aboveM1 a 1 == aboveM1 a 2) = true
         · simp only [Bool.and_eq_true, beq_iff_eq] at hs
           exact Or.inr (hsort_w 1 2 (by decide) hs.1 hs.2)
         · exact Or.inl (Bool.eq_false_iff.mpr hs)⟩,
      by by_cases hs : (aboveM0 a b 2 == aboveM0 a b 3 && aboveM1 a 2 == aboveM1 a 3) = true
         · simp only [Bool.and_eq_true, beq_iff_eq] at hs
           exact Or.inr (hsort_w 2 3 (by decide) hs.1 hs.2)
         · exact Or.inl (Bool.eq_false_iff.mpr hs)⟩
  rw [if_pos hvalid] at hc5
  have hvec_eq : vec6 (uPerm 0) (uPerm 1) (uPerm 2) (uPerm 3) (uPerm 4) (uPerm 5) = uPerm := by
    funext i; fin_cases i <;> rfl
  rw [hvec_eq] at hc5
  let ord' : Equiv.Perm (Fin 4) := ord.trans σ.symm
  have hord_chk := of_decide_eq_true ((List.all_eq_true.mp hc5) (ord' 0, ord' 1, ord' 2, ord' 3) (perm4_mem_perms4 ord'))
  have huPerm_5 : ∀ i : Fin 6, uPerm i ≤ 5 := fun i => by have := huPerm_lt4 i; omega
  have htot_perm : (evalShapeFast (prepShape a b) uPerm).tot = (insFinset mPerm q uPerm).card := by
    rw [(evalShapeFast_spec a b uPerm).1, (insFinset_fiber_totals mPerm (shapeRel a b) hmPerm_rel q uPerm huPerm_q huPerm_5).1]
  have h01 := pairCnt4_eq_filter mPerm hmPerm_rel q uPerm huPerm_q huPerm_5 (ord' 0) (ord' 1) (ord'.injective.ne (by decide))
  have h12 := pairCnt4_eq_filter mPerm hmPerm_rel q uPerm huPerm_q huPerm_5 (ord' 1) (ord' 2) (ord'.injective.ne (by decide))
  have h23 := pairCnt4_eq_filter mPerm hmPerm_rel q uPerm huPerm_q huPerm_5 (ord' 2) (ord' 3) (ord'.injective.ne (by decide))
  rw [htot_perm, h01, h12, h23] at hord_chk
  have hbij_tot : (insFinset mPerm q uPerm).card = (insFinset mBase q u).card :=
    insFinset_card_perm mBase τ q u
  have hbij_pair : ∀ i j : Fin 4,
      ((insFinset mPerm q uPerm).filter fun x =>
        x.2.symm ⟨(ord' i).val + 2, by omega⟩ < x.2.symm ⟨(ord' j).val + 2, by omega⟩).card =
      ((insFinset mBase q u).filter fun x =>
        x.2.symm ⟨(ord i).val + 2, by omega⟩ < x.2.symm ⟨(ord j).val + 2, by omega⟩).card := by
    intro i j
    have hτ_ord : ∀ k : Fin 4, τ ⟨(ord' k).val + 2, by omega⟩ = ⟨(ord k).val + 2, by omega⟩ := by
      intro k; rw [hτ_add2]; apply Fin.ext; simp [ord']
    rw [insFinset_filter_perm mBase τ q u, hτ_ord i, hτ_ord j]
  rw [hbij_tot, hbij_pair 0 1, hbij_pair 1 2, hbij_pair 2 3] at hord_chk
  exact hord_chk

private lemma case_s_ge_5 {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (hcap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M₀ M₁ : Finset P)
    (hM₀ : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m)
    (hM₁ : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀)
    (hM₀_card : M₀.card = 2) (hM₁_ge : 5 ≤ M₁.card) : False := by
  obtain ⟨mA, mB, hmAB, hM₀_eq⟩ := Finset.card_eq_two.mp hM₀_card
  obtain ⟨S, hSM₁, hS_card⟩ := Finset.exists_subset_card_eq (show 4 ≤ M₁.card by omega)
  have hM₀_min : ∀ x ∈ M₀, ∀ y : P, ¬ y < x := fun x hx => (hM₀ x).mp hx
  have hS_lev1 : ∀ t ∈ S, (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀ := fun t ht => (hM₁ t).mp (hSM₁ ht)
  have hS_anti : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → ¬ t₁ ≤ t₂ := by
    intro t₁ ht₁ t₂ ht₂ hne hle
    have hlt : t₁ < t₂ := lt_of_le_of_ne hle hne
    have ht₁0 : t₁ ∈ M₀ := (hS_lev1 t₂ ht₂).2 t₁ hlt
    obtain ⟨i, hit₁⟩ := (hS_lev1 t₁ ht₁).1
    exact hM₀_min t₁ ht₁0 i hit₁
  have hM₀_S_disj : ∀ m ∈ M₀, ∀ t ∈ S, m ≠ t := by
    intro m hm t ht hEq
    subst hEq
    obtain ⟨i, him⟩ := (hS_lev1 m ht).1
    exact hM₀_min m hm i him
  -- Partition S by predecessors in {mA, mB}
  let SA0 := S.filter fun t => mA < t ∧ ¬ mB < t
  let SB0 := S.filter fun t => ¬ mA < t ∧ mB < t
  -- Swap mA, mB so |SA| >= |SB|
  obtain ⟨m0, m1, hm01, hM₀_pair, hBA_le⟩ :
      ∃ m0 m1 : P, m0 ≠ m1 ∧ M₀ = {m0, m1} ∧
        (S.filter fun t => ¬ m0 < t ∧ m1 < t).card ≤ (S.filter fun t => m0 < t ∧ ¬ m1 < t).card := by
    by_cases hle : SB0.card ≤ SA0.card
    · exact ⟨mA, mB, hmAB, hM₀_eq, hle⟩
    · have hSA : (S.filter fun t => ¬ mB < t ∧ mA < t) = SA0 := by ext t; simp [SA0, and_comm]
      have hSB : (S.filter fun t => mB < t ∧ ¬ mA < t) = SB0 := by ext t; simp [SB0, and_comm]
      exact ⟨mB, mA, hmAB.symm, by rw [hM₀_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm, by rw [hSA, hSB]; omega⟩
  let A := S.filter fun t => m0 < t ∧ ¬ m1 < t
  let B := S.filter fun t => ¬ m0 < t ∧ m1 < t
  let C := S.filter fun t => m0 < t ∧ m1 < t
  have hS_part : ∀ t ∈ S, (t ∈ A ∧ t ∉ B ∧ t ∉ C) ∨ (t ∉ A ∧ t ∈ B ∧ t ∉ C) ∨ (t ∉ A ∧ t ∉ B ∧ t ∈ C) := by
    intro t ht
    obtain ⟨⟨i, hit⟩, hbelow⟩ := hS_lev1 t ht
    have hi01 : i = m0 ∨ i = m1 := by
      have := hbelow i hit; rw [hM₀_pair, mem_insert, mem_singleton] at this; exact this
    by_cases h0 : m0 < t <;> by_cases h1 : m1 < t
    · exact Or.inr (Or.inr ⟨by simp [A, h0, h1], by simp [B, h0, h1], by simp [C, ht, h0, h1]⟩)
    · exact Or.inl ⟨by simp [A, ht, h0, h1], by simp [B, h0, h1], by simp [C, h0, h1]⟩
    · exact Or.inr (Or.inl ⟨by simp [A, h0, h1], by simp [B, ht, h0, h1], by simp [C, h0, h1]⟩)
    · exfalso; rcases hi01 with rfl | rfl <;> contradiction
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun t htA htB =>
    (mem_filter.mp htB).2.1 (mem_filter.mp htA).2.1
  have hAC_disj : Disjoint A C := Finset.disjoint_left.mpr fun t htA htC =>
    (mem_filter.mp htA).2.2 (mem_filter.mp htC).2.2
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr fun t htB htC =>
    (mem_filter.mp htB).2.1 (mem_filter.mp htC).2.1
  have hS_union : A ∪ B ∪ C = S := by
    ext t
    simp only [mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · intro ht
      rcases hS_part t ht with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  let a := A.card
  let b := B.card
  have hab_card : a + b + C.card = 4 := by
    have hu := card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC_disj, hBC_disj⟩)
    rw [card_union_of_disjoint hAB_disj, hS_union, hS_card] at hu
    exact hu.symm
  have hba : b ≤ a := hBA_le
  have hab : a + b ≤ 4 := by omega
  -- Enumerate A, B, C into a Fin 4 ↪ P
  let eA : Fin a ≃ A := (Fintype.equivFinOfCardEq (by simp [a])).symm
  let eB : Fin b ≃ B := (Fintype.equivFinOfCardEq (by simp [b])).symm
  let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (by simp)).symm
  let tFun : Fin 4 → P := fun j =>
    if h1 : j.val < a then (eA ⟨j.val, h1⟩).1
    else if h2 : j.val < a + b then (eB ⟨j.val - a, by omega⟩).1
    else (eC ⟨j.val - (a + b), by omega⟩).1
  have htFun_mem : ∀ j : Fin 4, tFun j ∈ S := by
    intro j
    unfold tFun
    split_ifs with h1 h2
    · exact (mem_filter.mp (eA ⟨j.val, h1⟩).2).1
    · exact (mem_filter.mp (eB ⟨j.val - a, by omega⟩).2).1
    · exact (mem_filter.mp (eC ⟨j.val - (a + b), by omega⟩).2).1
  have htFun_above0 : ∀ j : Fin 4, m0 < tFun j ↔ aboveM0 a b j = true := by
    intro j
    unfold tFun aboveM0
    split_ifs with h1 h2
    · simp only [decide_eq_true_eq]
      exact ⟨fun _ => Or.inl h1, fun _ => (mem_filter.mp (eA ⟨j.val, h1⟩).2).2.1⟩
    · simp only [decide_eq_true_eq]
      exact ⟨fun h => absurd h (mem_filter.mp (eB ⟨j.val - a, by omega⟩).2).2.1, fun h => by omega⟩
    · simp only [decide_eq_true_eq]
      exact ⟨fun _ => Or.inr (by omega), fun _ => (mem_filter.mp (eC ⟨j.val - (a + b), by omega⟩).2).2.1⟩
  have htFun_above1 : ∀ j : Fin 4, m1 < tFun j ↔ aboveM1 a j = true := by
    intro j
    unfold tFun aboveM1
    split_ifs with h1 h2
    · simp only [decide_eq_true_eq]
      exact ⟨fun h => absurd h (mem_filter.mp (eA ⟨j.val, h1⟩).2).2.2, fun h => by omega⟩
    · simp only [decide_eq_true_eq]
      exact ⟨fun _ => by omega, fun _ => (mem_filter.mp (eB ⟨j.val - a, by omega⟩).2).2.2⟩
    · simp only [decide_eq_true_eq]
      exact ⟨fun _ => by omega, fun _ => (mem_filter.mp (eC ⟨j.val - (a + b), by omega⟩).2).2.2⟩
  have htFun_inj : Function.Injective tFun := by
    intro i j hEq
    unfold tFun at hEq
    split_ifs at hEq with hi1 hj1 hj2 hi2 hj1' hj2' hi2' hj1''
    · exact Fin.ext (by have := congrArg Fin.val (eA.injective (Subtype.ext hEq)); simpa using this)
    · exfalso; exact Finset.disjoint_left.mp hAB_disj (eA _).2 (hEq ▸ (eB _).2)
    · exfalso; exact Finset.disjoint_left.mp hAC_disj (eA _).2 (hEq ▸ (eC _).2)
    · exfalso; exact Finset.disjoint_left.mp hAB_disj (hEq ▸ (eA _).2) (eB _).2
    · exact Fin.ext (by have := congrArg Fin.val (eB.injective (Subtype.ext hEq)); dsimp at this; omega)
    · exfalso; exact Finset.disjoint_left.mp hBC_disj (eB _).2 (hEq ▸ (eC _).2)
    · exfalso; exact Finset.disjoint_left.mp hAC_disj (hEq ▸ (eA _).2) (eC _).2
    · exfalso; exact Finset.disjoint_left.mp hBC_disj (hEq ▸ (eB _).2) (eC _).2
    · exact Fin.ext (by have := congrArg Fin.val (eC.injective (Subtype.ext hEq)); dsimp at this; omega)
  let tEmb : Fin 4 ↪ P := ⟨tFun, htFun_inj⟩
  have hS_img : univ.image tEmb = S := by
    apply eq_of_subset_of_card_le
    · intro x hx; obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact htFun_mem j
    · rw [card_image_of_injective _ tEmb.injective, card_fin, hS_card]
  -- Sort S by pref using sort_finset_by_pref
  obtain ⟨f_sort, hf_mem, hf_pref⟩ := sort_finset_by_pref (noBal_to_rat hno) S
  have hf_inj : Function.Injective (fun i : Fin 4 => (⟨f_sort ⟨i.val, by omega⟩, hf_mem _⟩ : S)) := by
    intro i j h
    have h1 := f_sort.injective (congrArg Subtype.val h)
    exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; exact this)
  let fEquiv : Fin 4 ≃ S :=
    Equiv.ofBijective (fun i => ⟨f_sort ⟨i.val, by omega⟩, hf_mem _⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_inj, by simp [hS_card]⟩)
  let tEquiv : Fin 4 ≃ S :=
    Equiv.ofBijective (fun j => ⟨tEmb j, htFun_mem j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => tEmb.injective (congrArg Subtype.val h), by simp [hS_card]⟩)
  let ord : Equiv.Perm (Fin 4) := fEquiv.trans tEquiv.symm
  have hord_pref : ∀ i j : Fin 4, i < j → 2 * (linExt P).card < 3 * ltCnt (tEmb (ord i)) (tEmb (ord j)) := by
    intro i j hij
    have hteq : ∀ k : Fin 4, tEmb (ord k) = f_sort ⟨k.val, by omega⟩ := by
      intro k
      have h1 : tEquiv (ord k) = fEquiv k := Equiv.apply_symm_apply tEquiv (fEquiv k)
      exact congrArg Subtype.val h1
    rw [hteq i, hteq j]
    exact hf_pref ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hij))
  -- Build the 6-element down-set embedding mBase
  let mBaseFun : Fin 6 → P := fun i =>
    if i.val = 0 then m0 else if i.val = 1 then m1 else tEmb ⟨i.val - 2, by omega⟩
  have hmBase_inj : Function.Injective mBaseFun := by
    intro i j hEq
    have hm0S : ∀ k : Fin 4, m0 ≠ tEmb k := fun k => hM₀_S_disj m0 (by rw [hM₀_pair]; simp) _ (htFun_mem k)
    have hm1S : ∀ k : Fin 4, m1 ≠ tEmb k := fun k => hM₀_S_disj m1 (by rw [hM₀_pair]; simp) _ (htFun_mem k)
    unfold mBaseFun at hEq
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Nat.reduceEqDiff] at hEq ⊢
    all_goals first
      | rfl
      | exact absurd hEq hm01
      | exact absurd hEq.symm hm01
      | exact absurd hEq (hm0S _)
      | exact absurd hEq.symm (hm0S _)
      | exact absurd hEq (hm1S _)
      | exact absurd hEq.symm (hm1S _)
      | (have hval := congrArg Fin.val (tEmb.injective hEq); dsimp only at hval; omega)
  let mBase : Fin 6 ↪ P := ⟨mBaseFun, hmBase_inj⟩
  have hmBase_down : ∀ t : Fin 6, ∀ y : P, y < mBase t → y ∈ Set.range mBase := by
    intro t y hlt
    have hm0_min : ∀ z : P, ¬ z < m0 := hM₀_min m0 (by rw [hM₀_pair]; simp)
    have hm1_min : ∀ z : P, ¬ z < m1 := hM₀_min m1 (by rw [hM₀_pair]; simp)
    fin_cases t
    · exact absurd hlt (hm0_min y)
    · exact absurd hlt (hm1_min y)
    all_goals
      have hy0 := (hS_lev1 _ (htFun_mem _)).2 y hlt
      rw [hM₀_pair, mem_insert, mem_singleton] at hy0
      rcases hy0 with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hmBase_rel : ∀ i j : Fin 6, shapeRel a b i j = true ↔ mBase i < mBase j := by
    intro i j
    have hm0_min : ∀ z : P, ¬ z < m0 := hM₀_min m0 (by rw [hM₀_pair]; simp)
    have hm1_min : ∀ z : P, ¬ z < m1 := hM₀_min m1 (by rw [hM₀_pair]; simp)
    unfold shapeRel
    by_cases hj : 2 ≤ j.val
    · simp only [hj, ↓reduceDIte]
      have hmj : mBase j = tEmb ⟨j.val - 2, by omega⟩ := by
        change mBaseFun j = _; unfold mBaseFun
        have h0 : j.val ≠ 0 := by omega
        have h1 : j.val ≠ 1 := by omega
        simp [h0, h1]
      rw [hmj]
      by_cases hi0 : i.val = 0
      · have hmi : mBase i = m0 := by change mBaseFun i = _; unfold mBaseFun; simp [hi0]
        simp only [hi0, ↓reduceIte, hmi]
        exact (htFun_above0 ⟨j.val - 2, by omega⟩).symm
      · by_cases hi1 : i.val = 1
        · have hmi : mBase i = m1 := by change mBaseFun i = _; unfold mBaseFun; simp [hi1]
          simp only [hi1, ↓reduceIte, hmi]
          exact (htFun_above1 ⟨j.val - 2, by omega⟩).symm
        · have hmi : mBase i = tEmb ⟨i.val - 2, by omega⟩ := by
            change mBaseFun i = _; unfold mBaseFun; simp [hi0, hi1]
          simp only [hi0, hi1, ↓reduceIte, Bool.false_eq_true, false_iff, hmi]
          intro hlt
          exact hS_anti _ (htFun_mem _) _ (htFun_mem _) (ne_of_lt hlt) hlt.le
    · simp only [hj, ↓reduceDIte, Bool.false_eq_true, false_iff]
      have hmj : mBase j = m0 ∨ mBase j = m1 := by
        rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
        · left; change mBaseFun j = _; unfold mBaseFun; simp [h0]
        · right; change mBaseFun j = _; unfold mBaseFun; simp [h1]
      rcases hmj with h | h <;> rw [h]
      · exact hm0_min _
      · exact hm1_min _
  -- Fiberwise inequality via case_s_ge_5_fiber
  have hmBase_inc : ∀ i : Fin 6,
      Set.ncard {y : P | ¬ mBase i ≤ y ∧ ¬ y ≤ mBase i} ≤ 6 := by
    intro i
    refine incomp_le_six_of_Iio_sub hcap M₀ (by omega) (fun y hy => ?_)
    fin_cases i
    · exact absurd hy (hM₀_min m0 (by rw [hM₀_pair]; simp) y)
    · exact absurd hy (hM₀_min m1 (by rw [hM₀_pair]; simp) y)
    all_goals exact (hS_lev1 _ (htFun_mem _)).2 y hy
  have hfib_ineq : ∀ g ∈ linExt (Rest mBase),
      ((insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)).filter fun x =>
          x.2.symm ⟨(ord 0).val + 2, by omega⟩ < x.2.symm ⟨(ord 1).val + 2, by omega⟩).card +
      ((insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)).filter fun x =>
          x.2.symm ⟨(ord 1).val + 2, by omega⟩ < x.2.symm ⟨(ord 2).val + 2, by omega⟩).card +
      ((insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)).filter fun x =>
          x.2.symm ⟨(ord 2).val + 2, by omega⟩ < x.2.symm ⟨(ord 3).val + 2, by omega⟩).card ≤
      2 * (insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)).card := by
    intro g _
    have hu0_le : gapBound mBase g 0 ≤ 5 - b := by
      let I : Finset (Fin 6) := insert 1 ((univ.filter fun j : Fin 4 => a ≤ j.val ∧ j.val < a + b).image
        (fun j => ⟨j.val + 2, by omega⟩))
      have hIcard : I.card = b + 1 := by
        have h1not : (1 : Fin 6) ∉ (univ.filter fun j : Fin 4 => a ≤ j.val ∧ j.val < a + b).image
            (fun j : Fin 4 => (⟨j.val + 2, by omega⟩ : Fin 6)) := by
          simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
          intro j _ hEq; have := congrArg Fin.val hEq; dsimp at this; omega
        rw [card_insert_of_notMem h1not, card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        have hf : (univ.filter fun j : Fin 4 => a ≤ j.val ∧ j.val < a + b).card = b := by
          have : (univ.filter fun j : Fin 4 => a ≤ j.val ∧ j.val < a + b).card = (range b).card := by
            refine card_bij (fun j _ => j.val - a) ?_ ?_ ?_
            · intro j hj; have := (mem_filter.mp hj).2; exact mem_range.mpr (by omega)
            · intro j₁ h₁ j₂ h₂ h; have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; exact Fin.ext (by omega)
            · intro x hx; rw [mem_range] at hx
              exact ⟨⟨a + x, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp; omega⟩
          rw [this, card_range]
        omega
      have hbd := gapBound_le_six_sub mBase hmBase_down g 0 (hmBase_inc 0) I (fun s hs => ?_)
      · omega
      · rcases mem_insert.mp hs with rfl | hs'
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · exact hM₀_min m1 (by rw [hM₀_pair]; simp) m0 (lt_of_le_of_ne h hm01)
          · exact hM₀_min m0 (by rw [hM₀_pair]; simp) m1 (lt_of_le_of_ne h hm01.symm)
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp hs'
          have hjb := (mem_filter.mp hj).2
          have hnot : ¬ m0 < tEmb j := by
            change ¬ m0 < tFun j; rw [htFun_above0]; unfold aboveM0; simp only [decide_eq_true_eq]; omega
          refine ⟨fun h => hnot (lt_of_le_of_ne h (hM₀_S_disj m0 (by rw [hM₀_pair]; simp) _ (htFun_mem j))),
            fun h => hM₀_min m0 (by rw [hM₀_pair]; simp) _ (lt_of_le_of_ne h (hM₀_S_disj m0 (by rw [hM₀_pair]; simp) _ (htFun_mem j)).symm)⟩
    have hu1_le : gapBound mBase g 1 ≤ 5 - a := by
      let I : Finset (Fin 6) := insert 0 ((univ.filter fun j : Fin 4 => j.val < a).image
        (fun j => ⟨j.val + 2, by omega⟩))
      have hIcard : I.card = a + 1 := by
        have h0not : (0 : Fin 6) ∉ (univ.filter fun j : Fin 4 => j.val < a).image
            (fun j : Fin 4 => (⟨j.val + 2, by omega⟩ : Fin 6)) := by
          simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
          intro j _ hEq; have := congrArg Fin.val hEq; dsimp at this; omega
        rw [card_insert_of_notMem h0not, card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        have hf : (univ.filter fun j : Fin 4 => j.val < a).card = a := by
          have : (univ.filter fun j : Fin 4 => j.val < a).card = (range a).card := by
            refine card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro x hx; rw [mem_range] at hx
              exact ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
          rw [this, card_range]
        omega
      have hbd := gapBound_le_six_sub mBase hmBase_down g 1 (hmBase_inc 1) I (fun s hs => ?_)
      · omega
      · rcases mem_insert.mp hs with rfl | hs'
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · exact hM₀_min m0 (by rw [hM₀_pair]; simp) m1 (lt_of_le_of_ne h hm01.symm)
          · exact hM₀_min m1 (by rw [hM₀_pair]; simp) m0 (lt_of_le_of_ne h hm01)
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp hs'
          have hja := (mem_filter.mp hj).2
          have hnot : ¬ m1 < tEmb j := by
            change ¬ m1 < tFun j; rw [htFun_above1]; unfold aboveM1; simp only [decide_eq_true_eq]; omega
          refine ⟨fun h => hnot (lt_of_le_of_ne h (hM₀_S_disj m1 (by rw [hM₀_pair]; simp) _ (htFun_mem j))),
            fun h => hM₀_min m1 (by rw [hM₀_pair]; simp) _ (lt_of_le_of_ne h (hM₀_S_disj m1 (by rw [hM₀_pair]; simp) _ (htFun_mem j)).symm)⟩
    have hw_le : ∀ j : Fin 4, gapBound mBase g ⟨j.val + 2, by omega⟩ ≤ if a + b ≤ j.val then 3 else 2 := by
      intro j
      have hinc := hmBase_inc ⟨j.val + 2, by omega⟩
      let others : Finset (Fin 6) := ((univ : Finset (Fin 4)).erase j).image (fun k => ⟨k.val + 2, by omega⟩)
      have hoth_card : others.card = 3 := by
        rw [card_image_of_injective _ (fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
          card_erase_of_mem (mem_univ _), card_fin]
      have hoth_inc : ∀ s ∈ others, ¬ mBase ⟨j.val + 2, by omega⟩ ≤ mBase s ∧ ¬ mBase s ≤ mBase ⟨j.val + 2, by omega⟩ := by
        intro s hs
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
        have hne : k ≠ j := (mem_erase.mp hk).1
        have hneP : tEmb k ≠ tEmb j := fun h => hne (tEmb.injective h)
        exact ⟨hS_anti _ (htFun_mem _) _ (htFun_mem _) hneP.symm, hS_anti _ (htFun_mem _) _ (htFun_mem _) hneP⟩
      split_ifs with hC
      · have hbd := gapBound_le_six_sub mBase hmBase_down g ⟨j.val + 2, by omega⟩ hinc others hoth_inc
        omega
      · by_cases hA : j.val < a
        · have h1not : (1 : Fin 6) ∉ others := by
            simp only [others, mem_image, not_exists, not_and]
            intro k _ hEq; have := congrArg Fin.val hEq; dsimp at this; omega
          have hbd := gapBound_le_six_sub mBase hmBase_down g ⟨j.val + 2, by omega⟩ hinc (insert 1 others) ?_
          · rw [card_insert_of_notMem h1not, hoth_card] at hbd; omega
          · intro s hs
            rcases mem_insert.mp hs with rfl | hs'
            · have hnot : ¬ m1 < tEmb j := by
                change ¬ m1 < tFun j; rw [htFun_above1]; unfold aboveM1; simp; omega
              exact ⟨fun h => hM₀_min m1 (by rw [hM₀_pair]; simp) _ (lt_of_le_of_ne h (hM₀_S_disj m1 (by rw [hM₀_pair]; simp) _ (htFun_mem _)).symm),
                fun h => hnot (lt_of_le_of_ne h (hM₀_S_disj m1 (by rw [hM₀_pair]; simp) _ (htFun_mem _)))⟩
            · exact hoth_inc s hs'
        · have h0not : (0 : Fin 6) ∉ others := by
            simp only [others, mem_image, not_exists, not_and]
            intro k _ hEq; have := congrArg Fin.val hEq; dsimp at this; omega
          have hbd := gapBound_le_six_sub mBase hmBase_down g ⟨j.val + 2, by omega⟩ hinc (insert 0 others) ?_
          · rw [card_insert_of_notMem h0not, hoth_card] at hbd; omega
          · intro s hs
            rcases mem_insert.mp hs with rfl | hs'
            · have hnot : ¬ m0 < tEmb j := by
                change ¬ m0 < tFun j; rw [htFun_above0]; unfold aboveM0; simp; omega
              exact ⟨fun h => hM₀_min m0 (by rw [hM₀_pair]; simp) _ (lt_of_le_of_ne h (hM₀_S_disj m0 (by rw [hM₀_pair]; simp) _ (htFun_mem _)).symm),
                fun h => hnot (lt_of_le_of_ne h (hM₀_S_disj m0 (by rw [hM₀_pair]; simp) _ (htFun_mem _)))⟩
            · exact hoth_inc s hs'
    exact case_s_ge_5_fiber a b hba hab mBase hmBase_rel ord (Fintype.card (Rest mBase)) (gapBound mBase g)
      (gapBound_le_q mBase g) hu0_le hu1_le hw_le (fun _ _ h => gapBound_mono mBase g h.le)
  -- Sum hfib_ineq over g in linExt (Rest mBase) and contradict hord_pref
  have htot_sum : (linExt P).card =
      ∑ g ∈ linExt (Rest mBase), (insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)).card := by
    have hs := sum_linExt_eq_sigma_ins mBase hmBase_down (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at hs
    rw [hs]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    trans (∑ _ ∈ insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g), 1)
    · refine Finset.sum_congr rfl (fun x hx => ?_); rw [dif_pos (mem_filter.mp hx).2.2.1]
    · simp
  have hlt_sum : ∀ i j : Fin 4,
      ltCnt (tEmb (ord i)) (tEmb (ord j)) =
        ∑ g ∈ linExt (Rest mBase),
          ((insFinset mBase (Fintype.card (Rest mBase)) (gapBound mBase g)).filter fun x =>
            x.2.symm ⟨(ord i).val + 2, by omega⟩ < x.2.symm ⟨(ord j).val + 2, by omega⟩).card := by
    intro i j
    have hm_eq : ∀ k : Fin 4, mBase ⟨(ord k).val + 2, by omega⟩ = tEmb (ord k) := by
      intro k; change mBaseFun ⟨(ord k).val + 2, by omega⟩ = _; unfold mBaseFun; simp
    rw [← hm_eq i, ← hm_eq j]
    unfold ltCnt
    have hcard_sum : ((linExt P).filter fun e => e.symm (mBase ⟨(ord i).val + 2, by omega⟩) <
        e.symm (mBase ⟨(ord j).val + 2, by omega⟩)).card =
        ∑ e ∈ linExt P, if e.symm (mBase ⟨(ord i).val + 2, by omega⟩) <
          e.symm (mBase ⟨(ord j).val + 2, by omega⟩) then 1 else 0 := by
      simp [sum_boole]
    rw [hcard_sum, sum_linExt_eq_sigma_ins mBase hmBase_down]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [card_filter]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hm := (mem_filter.mp hx).2.2.1
    rw [dif_pos hm]
    exact if_congr (mergeExt_lt_m_iff mBase g x.1 x.2 hm _ _) rfl rfl
  have hsum_le : ltCnt (tEmb (ord 0)) (tEmb (ord 1)) +
      ltCnt (tEmb (ord 1)) (tEmb (ord 2)) + ltCnt (tEmb (ord 2)) (tEmb (ord 3)) ≤
      2 * (linExt P).card := by
    rw [hlt_sum 0 1, hlt_sum 1 2, hlt_sum 2 3, htot_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hfib_ineq
  have hp01 := hord_pref 0 1 (by decide)
  have hp12 := hord_pref 1 2 (by decide)
  have hp23 := hord_pref 2 3 (by decide)
  omega

private lemma case_s_eq_1 {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (hcap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M₀ M₁ M₂ : Finset P)
    (hM₀ : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m)
    (hM₁ : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀)
    (hM₂ : ∀ u, u ∈ M₂ ↔ u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁)
    (hM₀_card : M₀.card = 2) (hM₁_card : M₁.card = 1) : False := by
  obtain ⟨mA, mB, hmAB, hM₀_eq⟩ := Finset.card_eq_two.mp hM₀_card
  obtain ⟨c, hM₁_eq⟩ := Finset.card_eq_one.mp hM₁_card
  have hc_mem : c ∈ M₁ := by rw [hM₁_eq]; simp
  have hc_lev1 := (hM₁ c).mp hc_mem
  have hmA_min : ∀ y : P, ¬ y < mA := (hM₀ mA).mp (by rw [hM₀_eq]; simp)
  have hmB_min : ∀ y : P, ¬ y < mB := (hM₀ mB).mp (by rw [hM₀_eq]; simp)
  have hc_le_rest : ∀ z : P, z ≠ mA → z ≠ mB → c ≤ z := by
    intro z hzA hzB
    have hz0 : z ∉ M₀ := by rw [hM₀_eq]; simp [hzA, hzB]
    obtain ⟨t, ht1, htz⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hz0
    rw [hM₁_eq, mem_singleton] at ht1
    rwa [← ht1]
  by_cases hBoth : mA < c ∧ mB < c
  · exact swap_min_balanced hno hmAB hmA_min hmB_min (fun z hzA hzB => by
      have hcz := hc_le_rest z hzA hzB
      exact ⟨fun _ => lt_of_lt_of_le hBoth.2 hcz, fun _ => lt_of_lt_of_le hBoth.1 hcz⟩)
  · -- WLOG a < c and ¬ b < c
    obtain ⟨a, b, hab, hM₀_pair, ha_min, hb_min, hac, hnbc⟩ :
        ∃ a b : P, a ≠ b ∧ M₀ = {a, b} ∧ (∀ y : P, ¬ y < a) ∧ (∀ y : P, ¬ y < b) ∧
          a < c ∧ ¬ b < c := by
      obtain ⟨i, hic⟩ := hc_lev1.1
      have hi0 := hc_lev1.2 i hic
      rw [hM₀_eq, mem_insert, mem_singleton] at hi0
      rcases hi0 with hiA | hiB
      · rw [hiA] at hic
        exact ⟨mA, mB, hmAB, hM₀_eq, hmA_min, hmB_min, hic, fun h => hBoth ⟨hic, h⟩⟩
      · rw [hiB] at hic
        exact ⟨mB, mA, hmAB.symm, by rw [hM₀_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm, hmB_min, hmA_min, hic,
          fun h => hBoth ⟨h, hic⟩⟩
    have hc_le_all : ∀ z : P, z ≠ a → z ≠ b → c ≤ z := by
      intro z hza hzb
      have hz0 : z ∉ M₀ := by rw [hM₀_pair]; simp [hza, hzb]
      obtain ⟨t, ht1, htz⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hz0
      rw [hM₁_eq, mem_singleton] at ht1
      rwa [← ht1]
    have hac_ne : a ≠ c := ne_of_lt hac
    have hbc_ne : b ≠ c := by intro h; subst h; exact hb_min a hac
    have hbc_incomp : ¬ b ≤ c ∧ ¬ c ≤ b :=
      ⟨fun h => hnbc (lt_of_le_of_ne h hbc_ne), fun h => hb_min c (lt_of_le_of_ne h hbc_ne.symm)⟩
    have hab_incomp : ¬ a ≤ b ∧ ¬ b ≤ a :=
      ⟨fun h => hb_min a (lt_of_le_of_ne h hab), fun h => ha_min b (lt_of_le_of_ne h hab.symm)⟩
    have ha_inc : Set.ncard {y : P | ¬ a ≤ y ∧ ¬ y ≤ a} ≤ 6 :=
      incomp_le_six_of_Iio_sub hcap ∅ (by simp) (fun y hy => absurd hy (ha_min y))
    have hb_inc : Set.ncard {y : P | ¬ b ≤ y ∧ ¬ y ≤ b} ≤ 6 :=
      incomp_le_six_of_Iio_sub hcap ∅ (by simp) (fun y hy => absurd hy (hb_min y))
    have hc_inc : Set.ncard {y : P | ¬ c ≤ y ∧ ¬ y ≤ c} ≤ 6 :=
      incomp_le_six_of_Iio_sub hcap M₀ (by omega) (fun y hy => hc_lev1.2 y hy)
    have hM₂_props : ∀ u ∈ M₂, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ c < u ∧ a < u ∧
        Set.ncard {y : P | ¬ u ≤ y ∧ ¬ y ≤ u} ≤ 6 := by
      intro u hu
      obtain ⟨hu0, hu1, hubelow⟩ := (hM₂ u).mp hu
      have hua : u ≠ a := fun h => hu0 (by rw [h, hM₀_pair]; simp)
      have hub : u ≠ b := fun h => hu0 (by rw [h, hM₀_pair]; simp)
      have huc : u ≠ c := fun h => hu1 (by rw [h, hM₁_eq]; simp)
      have hcu : c < u := lt_of_le_of_ne (hc_le_all u hua hub) huc.symm
      have hau : a < u := lt_trans hac hcu
      have hu_inc : Set.ncard {y : P | ¬ u ≤ y ∧ ¬ y ≤ u} ≤ 6 := by
        refine incomp_le_six_of_Iio_sub hcap (M₀ ∪ M₁) ?_ hubelow
        have := card_union_le M₀ M₁; omega
      exact ⟨hua, hub, huc, hcu, hau, hu_inc⟩
    have hM₂_anti : ∀ u₁ ∈ M₂, ∀ u₂ ∈ M₂, u₁ ≠ u₂ → ¬ u₁ ≤ u₂ ∧ ¬ u₂ ≤ u₁ := by
      intro u₁ hu₁ u₂ hu₂ hne
      constructor
      · intro hle
        have hlt := lt_of_le_of_ne hle hne
        have h01 := ((hM₂ u₂).mp hu₂).2.2 u₁ hlt
        rw [mem_union] at h01
        rcases h01 with h0 | h1
        · exact ((hM₂ u₁).mp hu₁).1 h0
        · exact ((hM₂ u₁).mp hu₁).2.1 h1
      · intro hle
        have hlt := lt_of_le_of_ne hle hne.symm
        have h01 := ((hM₂ u₁).mp hu₁).2.2 u₂ hlt
        rw [mem_union] at h01
        rcases h01 with h0 | h1
        · exact ((hM₂ u₂).mp hu₂).1 h0
        · exact ((hM₂ u₂).mp hu₂).2.1 h1
    let K := M₂.filter fun u => ¬ b ≤ u
    by_cases hK0 : K.card = 0
    · -- K = empty: every z not in {a, b, c} has b < z
      have hK_emp : K = ∅ := card_eq_zero.mp hK0
      have hnd3 : ([a, b, c] : List P).Nodup := by simp [hab, hac_ne, hbc_ne]
      let m3 : Fin 3 ↪ P := embOfList [a, b, c] hnd3 rfl
      have hdown3 : ∀ t : Fin 3, ∀ y : P, y < m3 t → y ∈ Set.range m3 := by
        intro t y hy
        rw [mem_range_embOfList]
        fin_cases t
        · exact absurd hy (ha_min y)
        · exact absurd hy (hb_min y)
        · have hy0 := hc_lev1.2 y hy
          rw [hM₀_pair, mem_insert, mem_singleton] at hy0
          rcases hy0 with rfl | rfl <;> simp
      have hrel3 : ∀ i j : Fin 3, rel_s1_K0 i j = true ↔ m3 i < m3 j := by
        intro i j
        fin_cases i <;> fin_cases j
        all_goals first
          | (refine iff_of_true (by decide) ?_; exact hac)
          | (refine iff_of_false (by decide) ?_; first
              | exact lt_irrefl _
              | exact ha_min _
              | exact hb_min _
              | exact hnbc)
      have hall_rest : ∀ y : Rest m3, a < y.1 ∧ b < y.1 ∧ c < y.1 := by
        intro y
        have hnot : y.1 ∉ ([a, b, c] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd3 rfl _).mpr h)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        have h0 : y.1 ∉ M₀ := by rw [hM₀_pair]; simp [hnot.1, hnot.2.1]
        have h1 : y.1 ∉ M₁ := by rw [hM₁_eq]; simp [hnot.2.2]
        obtain ⟨u, hu2, huy⟩ := exists_lev2_le M₀ M₁ M₂ hM₂ h0 h1
        have hbu : b ≤ u := by
          by_contra hn
          have : u ∈ K := mem_filter.mpr ⟨hu2, hn⟩
          rw [hK_emp] at this; exact Finset.notMem_empty _ this
        have hp := hM₂_props u hu2
        exact ⟨lt_of_lt_of_le hp.2.2.2.2.1 huy, lt_of_lt_of_le (lt_of_le_of_ne hbu hp.2.1.symm) huy,
          lt_of_lt_of_le hp.2.2.2.1 huy⟩
      have hgap0 : ∀ g ∈ linExt (Rest m3), gapBound m3 g = vec3 0 0 0 := by
        intro g _
        funext i; fin_cases i
        · exact gapBound_eq_zero_of_forall_lt m3 g 0 (fun y => (hall_rest y).1)
        · exact gapBound_eq_zero_of_forall_lt m3 g 1 (fun y => (hall_rest y).2.1)
        · exact gapBound_eq_zero_of_forall_lt m3 g 2 (fun y => (hall_rest y).2.2)
      rcases hno b c with hlt | hgt
      · exact farkas_contradiction m3 hdown3 rel_s1_K0 hrel3 [(1, 2, false, 1)]
          (by decide) ⟨(1, 2, false, 1), by simp, by decide⟩
          (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hlt)
          (fun g hg => ⟨fun i => by rw [hgap0 g hg]; fin_cases i <;> decide,
            by rw [hgap0 g hg]; exact cert_s1_K0_lo⟩)
      · exact farkas_contradiction m3 hdown3 rel_s1_K0 hrel3 [(1, 2, true, 1)]
          (by decide) ⟨(1, 2, true, 1), by simp, by decide⟩
          (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hgt)
          (fun g hg => ⟨fun i => by rw [hgap0 g hg]; fin_cases i <;> decide,
            by rw [hgap0 g hg]; exact cert_s1_K0_hi⟩)
    · by_cases hK1 : K.card = 1
      · -- K = {d}: exact 2-line fiber count on m2 = [a, b]!
        obtain ⟨d, hK_eq⟩ := Finset.card_eq_one.mp hK1
        have hdK : d ∈ K := by rw [hK_eq]; simp
        have hd2 : d ∈ M₂ := (mem_filter.mp hdK).1
        have hnbd : ¬ b ≤ d := (mem_filter.mp hdK).2
        have hdp := hM₂_props d hd2
        have hnd2 : ([a, b] : List P).Nodup := by simp [hab]
        let m2 : Fin 2 ↪ P := embOfList [a, b] hnd2 rfl
        have hdown2 : ∀ t : Fin 2, ∀ y : P, y < m2 t → y ∈ Set.range m2 := by
          intro t y hy
          fin_cases t
          · exact absurd hy (ha_min y)
          · exact absurd hy (hb_min y)
        let Q := Rest m2
        have hcQ : c ∉ Set.range m2 := by rw [mem_range_embOfList]; simp [hac_ne.symm, hbc_ne.symm]
        have hdQ : d ∉ Set.range m2 := by rw [mem_range_embOfList]; simp [hdp.1, hdp.2.1]
        have hq_ge2 : 2 ≤ Fintype.card (Rest m2) := by
          have hpair : ({⟨c, hcQ⟩, ⟨d, hdQ⟩} : Finset Q).card = 2 := by
            rw [card_pair]; intro h; exact hdp.2.2.1 (congrArg Subtype.val h).symm
          calc 2 = ({⟨c, hcQ⟩, ⟨d, hdQ⟩} : Finset Q).card := hpair.symm
            _ ≤ (univ : Finset Q).card := card_le_card (subset_univ _)
            _ = Fintype.card (Rest m2) := card_univ
        have hq_ge2Q : 2 ≤ Fintype.card Q := hq_ge2
        have hg_props : ∀ g ∈ linExt Q,
            g ⟨0, by omega⟩ = ⟨c, hcQ⟩ ∧
            gapBound m2 g 0 = 0 ∧
            1 ≤ gapBound m2 g 1 ∧ gapBound m2 g 1 ≤ 5 ∧
            (gapBound m2 g 1 = 1 → 2 ≤ (g.symm ⟨d, hdQ⟩).val) ∧
            (2 ≤ gapBound m2 g 1 → g ⟨1, by omega⟩ = ⟨d, hdQ⟩) := by
          intro g hg
          have hc_le_Q : ∀ y : Q, (⟨c, hcQ⟩ : Q) ≤ y := by
            intro y
            have hy : y.1 ≠ a ∧ y.1 ≠ b := by
              have := y.2; rw [mem_range_embOfList] at this; simpa using this
            exact hc_le_all y.1 hy.1 hy.2
          have hg0 : g ⟨0, by omega⟩ = ⟨c, hcQ⟩ := by
            have hle := (isLinExt_iff_symm_mono g).mp hg ⟨c, hcQ⟩ (g ⟨0, by omega⟩) (hc_le_Q _)
            have h0 : g.symm ⟨c, hcQ⟩ = ⟨0, by omega⟩ :=
              Fin.ext (Nat.eq_zero_of_le_zero (by simpa using Fin.le_iff_val_le_val.mp hle))
            simpa using congrArg g h0.symm
          have hga0 : gapBound m2 g 0 = 0 := by
            refine gapBound_eq_zero_of_forall_lt m2 g 0 (fun y => ?_)
            exact lt_of_lt_of_le hac (hc_le_Q y)
          have hgb1 : 1 ≤ gapBound m2 g 1 := by
            rw [le_gapBound_iff]
            refine ⟨by omega, fun j hbj => ?_⟩
            by_contra hlt
            have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hj0, hg0] at hbj
            exact hbc_incomp.1 hbj
          have hgb5 : gapBound m2 g 1 ≤ 5 := by
            have hbd := gapBound_le_six_sub m2 hdown2 g 1 hb_inc {0} (by
              intro s hs; rw [mem_singleton] at hs; subst hs; exact ⟨hab_incomp.2, hab_incomp.1⟩)
            simp only [card_singleton] at hbd
            omega
          have hcase1 : gapBound m2 g 1 = 1 → 2 ≤ (g.symm ⟨d, hdQ⟩).val := by
            intro h1
            have hne0 : g.symm ⟨d, hdQ⟩ ≠ ⟨0, by omega⟩ := by
              intro h; have := congrArg g h; simp [hg0] at this; exact hdp.2.2.1 (congrArg Subtype.val this)
            by_contra hlt
            have hjd1 : g.symm ⟨d, hdQ⟩ = ⟨1, by omega⟩ := Fin.ext (by
              have : (g.symm ⟨d, hdQ⟩).val ≠ 0 := fun h => hne0 (Fin.ext h); dsimp only; omega)
            have hg1 : g ⟨1, by omega⟩ = ⟨d, hdQ⟩ := by simpa using congrArg g hjd1.symm
            have h2le : 2 ≤ gapBound m2 g 1 := by
              rw [le_gapBound_iff]
              refine ⟨hq_ge2, fun j hbj => ?_⟩
              by_contra hjlt
              rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1'
              · have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hg0] at hbj; exact hbc_incomp.1 hbj
              · have : j = ⟨1, by omega⟩ := Fin.ext h1'; rw [this, hg1] at hbj; exact hnbd hbj
            omega
          have hcase2 : 2 ≤ gapBound m2 g 1 → g ⟨1, by omega⟩ = ⟨d, hdQ⟩ := by
            intro h2
            have hnb : ¬ b ≤ (g ⟨1, by omega⟩).1 := not_le_of_lt_gapBound m2 g 1 ⟨1, by omega⟩ (by dsimp only; omega)
            have hy1_ne_c : (g ⟨1, by omega⟩).1 ≠ c := by
              intro h
              have : g ⟨1, by omega⟩ = g ⟨0, by omega⟩ := Subtype.ext (by rw [h, hg0])
              have := congrArg Fin.val (g.injective this); dsimp at this; omega
            have hy1_mem_M₂ : (g ⟨1, by omega⟩).1 ∈ M₂ := by
              have hnot : (g ⟨1, by omega⟩).1 ∉ ([a, b] : List P) := fun h =>
                (g ⟨1, by omega⟩).2 ((mem_range_embOfList _ hnd2 rfl _).mpr h)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
              refine (hM₂ _).mpr ⟨by rw [hM₀_pair]; simp [hnot.1, hnot.2],
                by rw [hM₁_eq]; simp [hy1_ne_c], fun i hi => ?_⟩
              by_cases hiab : i = a ∨ i = b
              · rw [mem_union]; left; rw [hM₀_pair]; rcases hiab with rfl | rfl <;> simp
              · push Not at hiab
                have hiQ : i ∉ Set.range m2 := by rw [mem_range_embOfList]; simp [hiab.1, hiab.2]
                have hle := (isLinExt_iff_symm_mono g).mp hg ⟨i, hiQ⟩ (g ⟨1, by omega⟩) hi.le
                have hne_i : g.symm ⟨i, hiQ⟩ ≠ ⟨1, by omega⟩ := by
                  intro h; have := congrArg (fun x : Q => x.1) (congrArg g h)
                  simp at this; exact (ne_of_lt hi) this
                have hi0 : g.symm ⟨i, hiQ⟩ = ⟨0, by omega⟩ := Fin.ext (by
                  have h1 := Fin.le_iff_val_le_val.mp hle
                  have h2' : (g.symm ⟨i, hiQ⟩).val ≠ 1 := fun h => hne_i (Fin.ext h)
                  simp only [Equiv.symm_apply_apply] at h1
                  dsimp only at h1 ⊢; omega)
                have hic : i = c := by
                  have := congrArg (fun x : Q => x.1) (congrArg g hi0)
                  simpa [hg0] using this
                rw [mem_union]; right; rw [hM₁_eq, hic]; simp
            have hy1K : (g ⟨1, by omega⟩).1 ∈ K := mem_filter.mpr ⟨hy1_mem_M₂, hnb⟩
            rw [hK_eq, mem_singleton] at hy1K
            exact Subtype.ext hy1K
          exact ⟨hg0, hga0, hgb1, hgb5, hcase1, hcase2⟩
        -- Exact fiber counts for m2 = [a, b]
        have hfib2 : ∀ g ∈ linExt Q,
            let ins := insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g)
            ins.card = gapBound m2 g 1 + 2 ∧
            (ins.filter fun x => (x.1 1).val = 0).card = 2 ∧
            (ins.filter fun x => (x.1 1).val ≤ 1).card = 3 := by
          intro g hg
          obtain ⟨_, hga0, hgb1, _, _, _⟩ := hg_props g hg
          have hgbq := gapBound_le_q m2 g 1
          have hmem_ins : ∀ x : (Fin 2 → Fin (Fintype.card (Rest m2) + 1)) × Equiv.Perm (Fin 2),
              x ∈ insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g) ↔
                (x.1 0).val = 0 ∧ (x.1 1).val ≤ gapBound m2 g 1 ∧
                (x.2 = Equiv.refl _ ∨ (x.2 = Equiv.swap 0 1 ∧ (x.1 1).val = 0)) := by
            intro x
            simp only [insFinset, mem_filter, mem_univ, true_and]
            have hord_triv : ∀ p : Equiv.Perm (Fin 2),
                ∀ t s : Fin 2, m2 t ≤ m2 s → p.symm t ≤ p.symm s := by
              intro p t s hle
              fin_cases t <;> fin_cases s
              · exact le_rfl
              · exact absurd hle hab_incomp.1
              · exact absurd hle hab_incomp.2
              · exact le_rfl
            have hp_cases : x.2 = Equiv.refl _ ∨ x.2 = Equiv.swap 0 1 := by
              by_cases h0 : x.2 0 = 0
              · left; ext i; fin_cases i
                · exact congrArg Fin.val h0
                · have hne : x.2 1 ≠ 0 := fun h => by have := x.2.injective (h.trans h0.symm); exact absurd this (by decide)
                  have := (x.2 1).isLt; change (x.2 1).val = 1; omega
              · right; ext i; fin_cases i
                · have := (x.2 0).isLt; change (x.2 0).val = 1
                  have hne0 : (x.2 0).val ≠ 0 := fun h => h0 (Fin.ext h); omega
                · have h01 : x.2 0 = 1 := Fin.ext (by have := (x.2 0).isLt; have : (x.2 0).val ≠ 0 := fun h => h0 (Fin.ext h); omega)
                  have hne1 : x.2 1 ≠ 1 := fun h => by have := x.2.injective (h.trans h01.symm); exact absurd this (by decide)
                  have := (x.2 1).isLt; change (x.2 1).val = 0
                  have : (x.2 1).val ≠ 1 := fun h => hne1 (Fin.ext h); omega
            constructor
            · rintro ⟨hbd, hmono, _⟩
              have hx0 : (x.1 0).val = 0 := Nat.eq_zero_of_le_zero (hga0 ▸ hbd 0)
              have hx1 : (x.1 1).val ≤ gapBound m2 g 1 := hbd 1
              refine ⟨hx0, hx1, ?_⟩
              rcases hp_cases with hr | hs
              · exact Or.inl hr
              · right
                refine ⟨hs, ?_⟩
                have hm := Fin.le_iff_val_le_val.mp (hmono 0 1 (by decide))
                rw [hs] at hm; simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hm
                omega
            · rintro ⟨hx0, hx1, hcase⟩
              refine ⟨fun t => ?_, ?_, hord_triv x.2⟩
              · fin_cases t
                · change (x.1 0).val ≤ gapBound m2 g 0; omega
                · exact hx1
              · intro i j hij
                rcases hcase with hr | ⟨hs, hx10⟩
                · rw [hr]; fin_cases i <;> fin_cases j <;> first
                    | exact le_rfl
                    | exact absurd hij (by decide)
                    | exact Fin.le_iff_val_le_val.mpr (by change (x.1 0).val ≤ (x.1 1).val; omega)
                · rw [hs]; fin_cases i <;> fin_cases j <;> first
                    | exact le_rfl
                    | exact absurd hij (by decide)
                    | exact Fin.le_iff_val_le_val.mpr (by change (x.1 1).val ≤ (x.1 0).val; omega)
          have hcard_le : ∀ bound : ℕ, bound ≤ gapBound m2 g 1 →
              ((insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g)).filter fun x => (x.1 1).val ≤ bound).card = bound + 2 := by
            intro bound hble
            let mkR : ℕ → (Fin 2 → Fin (Fintype.card (Rest m2) + 1)) × Equiv.Perm (Fin 2) := fun k =>
              (fun t => if t = 0 then ⟨0, by omega⟩ else ⟨min k (Fintype.card (Rest m2)), by omega⟩, Equiv.refl _)
            let s0 : (Fin 2 → Fin (Fintype.card (Rest m2) + 1)) × Equiv.Perm (Fin 2) :=
              (fun _ => ⟨0, by omega⟩, Equiv.swap 0 1)
            have hset : ((insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g)).filter fun x => (x.1 1).val ≤ bound) =
                insert s0 ((range (bound + 1)).image mkR) := by
              ext x
              simp only [mem_filter, hmem_ins, mem_insert, mem_image, mem_range]
              constructor
              · rintro ⟨⟨hx0, _, hcase⟩, hxb⟩
                rcases hcase with hr | ⟨hs, hx10⟩
                · right
                  refine ⟨(x.1 1).val, by omega, ?_⟩
                  refine Prod.ext (funext fun t => ?_) hr.symm
                  fin_cases t
                  · exact Fin.ext (by simp [mkR, hx0])
                  · change (mkR (x.1 1).val).1 1 = x.1 1
                    exact Fin.ext (by simp only [mkR, Fin.isValue, one_ne_zero, ↓reduceIte]; have := (x.1 1).isLt; omega)
                · left
                  refine Prod.ext (funext fun t => ?_) hs
                  fin_cases t
                  · exact Fin.ext (by simp [s0, hx0])
                  · exact Fin.ext (by simp [s0, hx10])
              · rintro (rfl | ⟨k, hk, rfl⟩)
                · exact ⟨⟨rfl, by simp [s0], Or.inr ⟨rfl, rfl⟩⟩, by simp [s0]⟩
                · exact ⟨⟨by simp [mkR], by simp [mkR]; omega, Or.inl rfl⟩, by simp [mkR]; omega⟩
            rw [hset]
            have hs0not : s0 ∉ (range (bound + 1)).image mkR := by
              simp only [mem_image, not_exists, not_and]
              intro k _ hEq
              have hp := congrArg Prod.snd hEq
              have h0 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) hp
              simp [mkR, s0] at h0
            rw [card_insert_of_notMem hs0not, card_image_of_injOn]
            · rw [card_range]
            · intro k₁ hk₁ k₂ hk₂ hEq
              have hk1 : k₁ < bound + 1 := mem_range.mp hk₁
              have hk2 : k₂ < bound + 1 := mem_range.mp hk₂
              have h1 := congrArg (fun z => (z.1 1).val) hEq
              simp only [mkR, Fin.isValue, one_ne_zero, ↓reduceIte] at h1
              omega
          refine ⟨?_, ?_, ?_⟩
          · have hall : insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g) =
                (insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g)).filter fun x => (x.1 1).val ≤ gapBound m2 g 1 := by
              ext x; simp only [mem_filter]
              exact ⟨fun hx => ⟨hx, (mem_filter.mp hx).2.1 1⟩, fun h => h.1⟩
            rw [hall]
            exact hcard_le (gapBound m2 g 1) le_rfl
          · have h0 : ((insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g)).filter fun x => (x.1 1).val = 0) =
                ((insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g)).filter fun x => (x.1 1).val ≤ 0) := by
              ext x; simp only [mem_filter]
              exact and_congr_right fun _ => Nat.le_zero.symm
            rw [h0]
            exact hcard_le 0 (Nat.zero_le _)
          · exact hcard_le 1 hgb1
        -- Sum over g in linExt Q
        have htot_eq : (linExt P).card = ∑ g ∈ linExt Q, (gapBound m2 g 1 + 2) := by
          have hs := sum_linExt_eq_sigma_ins m2 hdown2 (fun _ => 1)
          simp only [sum_const, smul_eq_mul, mul_one] at hs
          rw [hs]
          refine Finset.sum_congr rfl (fun g hg => ?_)
          trans (insFinset m2 (Fintype.card Q) (gapBound m2 g)).card
          · trans (∑ _ ∈ insFinset m2 (Fintype.card Q) (gapBound m2 g), 1)
            · refine Finset.sum_congr rfl (fun x hx => ?_); rw [dif_pos (mem_filter.mp hx).2.2.1]
            · simp
          · exact (hfib2 g hg).1
        have htot_lo : 3 * (linExt Q).card ≤ (linExt P).card := by
          rw [htot_eq]
          have : 3 * (linExt Q).card = ∑ _ ∈ linExt Q, 3 := by simp [mul_comm]
          rw [this]
          exact Finset.sum_le_sum (fun g hg => by have := (hg_props g hg).2.2.1; omega)
        have htot_hi : (linExt P).card ≤ 7 * (linExt Q).card := by
          rw [htot_eq]
          have : 7 * (linExt Q).card = ∑ _ ∈ linExt Q, 7 := by simp [mul_comm]
          rw [this]
          exact Finset.sum_le_sum (fun g hg => by have := (hg_props g hg).2.2.2.1; omega)
        have hbc_eq : ltCnt b c = 2 * (linExt Q).card := by
          unfold ltCnt
          have hcs : ((linExt P).filter fun e => e.symm b < e.symm c).card =
              ∑ e ∈ linExt P, if e.symm b < e.symm c then 1 else 0 := by simp [sum_boole]
          rw [hcs, sum_linExt_eq_sigma_ins m2 hdown2]
          have : 2 * (linExt Q).card = ∑ _ ∈ linExt Q, 2 := by simp [mul_comm]
          rw [this]
          refine Finset.sum_congr rfl (fun g hg => ?_)
          have hg0 := (hg_props g hg).1
          conv_rhs => rw [← (hfib2 g hg).2.1, card_filter]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hm := (mem_filter.mp hx).2.2.1
          rw [dif_pos hm]
          have hiff : (mergeExt m2 g x.1 x.2 hm).symm b < (mergeExt m2 g x.1 x.2 hm).symm c ↔
              (x.1 1).val = 0 := by
            have hbc_ne' : (mergeExt m2 g x.1 x.2 hm).symm b ≠ (mergeExt m2 g x.1 x.2 hm).symm c :=
              (mergeExt m2 g x.1 x.2 hm).symm.injective.ne hbc_ne
            have hcm : c = (g ⟨0, by omega⟩).1 := by rw [hg0]
            have hbm : b = m2 1 := rfl
            have hlt := mergeExt_rest_lt_m_iff m2 g x.1 x.2 hm ⟨0, by omega⟩ 1
            rw [← hcm, ← hbm] at hlt
            constructor
            · intro hlt1
              by_contra hne0
              have hpos : 0 < (x.1 1).val := Nat.pos_of_ne_zero hne0
              exact lt_asymm hlt1 (hlt.mpr hpos)
            · intro h0
              by_contra hnlt
              have hgt : (mergeExt m2 g x.1 x.2 hm).symm c < (mergeExt m2 g x.1 x.2 hm).symm b :=
                lt_of_le_of_ne (not_lt.mp hnlt) hbc_ne'.symm
              have := hlt.mp hgt
              dsimp only at this; omega
          exact if_congr hiff rfl rfl
        have hbd_eq : ltCnt b d = 3 * (linExt Q).card := by
          unfold ltCnt
          have hcs : ((linExt P).filter fun e => e.symm b < e.symm d).card =
              ∑ e ∈ linExt P, if e.symm b < e.symm d then 1 else 0 := by simp [sum_boole]
          rw [hcs, sum_linExt_eq_sigma_ins m2 hdown2]
          have : 3 * (linExt Q).card = ∑ _ ∈ linExt Q, 3 := by simp [mul_comm]
          rw [this]
          refine Finset.sum_congr rfl (fun g hg => ?_)
          obtain ⟨_, _, hgb1, _, hcase1, hcase2⟩ := hg_props g hg
          have hbd_ne' : b ≠ d := hdp.2.1.symm
          have hdm : d = (g (g.symm ⟨d, hdQ⟩)).1 := by simp
          have hbm : b = m2 1 := rfl
          by_cases hr1 : gapBound m2 g 1 = 1
          · have hjd2 := hcase1 hr1
            have htot3 : (insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g)).card = 3 := by
              rw [(hfib2 g hg).1, hr1]
            rw [← htot3]
            trans (∑ _ ∈ insFinset m2 (Fintype.card (Rest m2)) (gapBound m2 g), 1)
            · refine Finset.sum_congr rfl (fun x hx => ?_)
              have hm := (mem_filter.mp hx).2.2.1
              have hx1 : (x.1 1).val ≤ 1 := by have := (mem_filter.mp hx).2.1 1; omega
              rw [dif_pos hm, if_pos]
              have hlt := mergeExt_rest_lt_m_iff m2 g x.1 x.2 hm (g.symm ⟨d, hdQ⟩) 1
              rw [← hdm, ← hbm] at hlt
              have hne : (mergeExt m2 g x.1 x.2 hm).symm b ≠ (mergeExt m2 g x.1 x.2 hm).symm d :=
                (mergeExt m2 g x.1 x.2 hm).symm.injective.ne hbd_ne'
              by_contra hnlt
              have hgt : (mergeExt m2 g x.1 x.2 hm).symm d < (mergeExt m2 g x.1 x.2 hm).symm b :=
                lt_of_le_of_ne (not_lt.mp hnlt) hne.symm
              have := hlt.mp hgt
              omega
            · simp
          · have hr2 : 2 ≤ gapBound m2 g 1 := by omega
            have hg1 := hcase2 hr2
            conv_rhs => rw [← (hfib2 g hg).2.2, card_filter]
            refine Finset.sum_congr rfl (fun x hx => ?_)
            have hm := (mem_filter.mp hx).2.2.1
            rw [dif_pos hm]
            have hiff : (mergeExt m2 g x.1 x.2 hm).symm b < (mergeExt m2 g x.1 x.2 hm).symm d ↔
                (x.1 1).val ≤ 1 := by
              have hne : (mergeExt m2 g x.1 x.2 hm).symm b ≠ (mergeExt m2 g x.1 x.2 hm).symm d :=
                (mergeExt m2 g x.1 x.2 hm).symm.injective.ne hbd_ne'
              have hdm1 : d = (g ⟨1, by omega⟩).1 := by rw [hg1]
              have hlt := mergeExt_rest_lt_m_iff m2 g x.1 x.2 hm ⟨1, by omega⟩ 1
              rw [← hdm1, ← hbm] at hlt
              constructor
              · intro hlt1
                by_contra hgt1
                exact lt_asymm hlt1 (hlt.mpr (by dsimp only; omega))
              · intro hle1
                by_contra hnlt
                have hgt : (mergeExt m2 g x.1 x.2 hm).symm d < (mergeExt m2 g x.1 x.2 hm).symm b :=
                  lt_of_le_of_ne (not_lt.mp hnlt) hne.symm
                have := hlt.mp hgt
                dsimp only at this; omega
            exact if_congr hiff rfl rfl
        have hQpos : 0 < (linExt Q).card := (linExt_nonempty Q).card_pos
        rcases hno b c with hbc_lo | hbc_hi
        · rcases hno b d with hbd_lo | hbd_hi <;> omega
        · omega
      · -- 2 <= K.card: split on K.card = 2 vs 3 <= K.card
        by_cases hK2 : K.card = 2
        · obtain ⟨u₁, u₂, hu12, hK_eq⟩ := Finset.card_eq_two.mp hK2
          obtain ⟨d₁, d₂, hd12, hK_pair, hd12_lt⟩ :
              ∃ d₁ d₂ : P, d₁ ≠ d₂ ∧ K = {d₁, d₂} ∧ 3 * ltCnt d₁ d₂ < (linExt P).card := by
            rcases noBal_wlog_lt hno hu12 with h | h
            · exact ⟨u₁, u₂, hu12, hK_eq, h⟩
            · exact ⟨u₂, u₁, hu12.symm, by rw [hK_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm, h⟩
          have hd1K : d₁ ∈ K := by rw [hK_pair]; simp
          have hd2K : d₂ ∈ K := by rw [hK_pair]; simp
          have hd1_2 : d₁ ∈ M₂ := (mem_filter.mp hd1K).1
          have hd2_2 : d₂ ∈ M₂ := (mem_filter.mp hd2K).1
          have hnbd1 : ¬ b ≤ d₁ := (mem_filter.mp hd1K).2
          have hnbd2 : ¬ b ≤ d₂ := (mem_filter.mp hd2K).2
          have hp1 := hM₂_props d₁ hd1_2
          have hp2 := hM₂_props d₂ hd2_2
          have hd12_inc := hM₂_anti d₁ hd1_2 d₂ hd2_2 hd12
          have hbd1_inc : ¬ b ≤ d₁ ∧ ¬ d₁ ≤ b := ⟨hnbd1, fun h => hb_min d₁ (lt_of_le_of_ne h hp1.2.1)⟩
          have hbd2_inc : ¬ b ≤ d₂ ∧ ¬ d₂ ≤ b := ⟨hnbd2, fun h => hb_min d₂ (lt_of_le_of_ne h hp2.2.1)⟩
          by_cases hM2eq2 : M₂.card = 2
          · -- M₂ = K = {d₁, d₂}
            have hM2_eq : M₂ = {d₁, d₂} := by
              rw [← hK_pair]
              exact (eq_of_subset_of_card_le (filter_subset _ _) (by change M₂.card ≤ K.card; omega)).symm
            have hnd5 : ([a, b, c, d₁, d₂] : List P).Nodup := by
              simp [hab, hac_ne, hbc_ne, hp1.1.symm, hp1.2.1.symm, hp1.2.2.1.symm,
                hp2.1.symm, hp2.2.1.symm, hp2.2.2.1.symm, hd12]
            let m5 : Fin 5 ↪ P := embOfList [a, b, c, d₁, d₂] hnd5 rfl
            have hdown5 : ∀ t : Fin 5, ∀ y : P, y < m5 t → y ∈ Set.range m5 := by
              intro t y hy
              rw [mem_range_embOfList]
              fin_cases t
              · exact absurd hy (ha_min y)
              · exact absurd hy (hb_min y)
              · have hy0 := hc_lev1.2 y hy
                rw [hM₀_pair, mem_insert, mem_singleton] at hy0
                rcases hy0 with rfl | rfl <;> simp
              · have hy01 := ((hM₂ d₁).mp hd1_2).2.2 y hy
                rw [mem_union, hM₀_pair, hM₁_eq] at hy01
                rcases hy01 with h0 | h1
                · rcases mem_insert.mp h0 with rfl | h0'
                  · simp
                  · rw [mem_singleton.mp h0']; simp
                · rw [mem_singleton.mp h1]; simp
              · have hy01 := ((hM₂ d₂).mp hd2_2).2.2 y hy
                rw [mem_union, hM₀_pair, hM₁_eq] at hy01
                rcases hy01 with h0 | h1
                · rcases mem_insert.mp h0 with rfl | h0'
                  · simp
                  · rw [mem_singleton.mp h0']; simp
                · rw [mem_singleton.mp h1]; simp
            have hrel5 : ∀ i j : Fin 5, rel_s1_K2_M2eq2 i j = true ↔ m5 i < m5 j := by
              intro i j
              fin_cases i <;> fin_cases j
              all_goals first
                | (refine iff_of_true (by decide) ?_; first
                    | exact hac | exact hp1.2.2.2.1 | exact hp2.2.2.2.1
                    | exact hp1.2.2.2.2.1 | exact hp2.2.2.2.2.1)
                | (refine iff_of_false (by decide) ?_; first
                    | exact lt_irrefl _ | exact ha_min _ | exact hb_min _
                    | exact hnbc | exact fun h => hnbd1 h.le | exact fun h => hnbd2 h.le
                    | exact fun h => hd12_inc.1 h.le | exact fun h => hd12_inc.2 h.le
                    | exact fun h => ha_min _ (lt_trans hac h)
                    | exact fun h => lt_asymm hp1.2.2.2.1 h
                    | exact fun h => lt_asymm hp2.2.2.2.1 h)
            have hgap5 : ∀ g ∈ linExt (Rest m5),
                gapBound m5 g 0 = 0 ∧ gapBound m5 g 1 < 3 ∧ gapBound m5 g 2 = 0 ∧
                gapBound m5 g 3 < 5 ∧ gapBound m5 g 4 < 5 ∧
                (gapBound m5 g 3 = 0 ∨ gapBound m5 g 4 = 0) := by
              intro g _
              have hrest_ac : ∀ y : Rest m5, a < y.1 ∧ c < y.1 ∧ (d₁ < y.1 ∨ d₂ < y.1) := by
                intro y
                have hnot : y.1 ∉ ([a, b, c, d₁, d₂] : List P) := fun h =>
                  y.2 ((mem_range_embOfList _ hnd5 rfl _).mpr h)
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
                have h0 : y.1 ∉ M₀ := by rw [hM₀_pair]; simp [hnot.1, hnot.2.1]
                have h1 : y.1 ∉ M₁ := by rw [hM₁_eq]; simp [hnot.2.2.1]
                obtain ⟨u, hu2, huy⟩ := exists_lev2_le M₀ M₁ M₂ hM₂ h0 h1
                rw [hM2_eq, mem_insert, mem_singleton] at hu2
                rcases hu2 with rfl | rfl
                · exact ⟨lt_of_lt_of_le hp1.2.2.2.2.1 huy, lt_of_lt_of_le hp1.2.2.2.1 huy,
                    Or.inl (lt_of_le_of_ne huy (Ne.symm hnot.2.2.2.1))⟩
                · exact ⟨lt_of_lt_of_le hp2.2.2.2.2.1 huy, lt_of_lt_of_le hp2.2.2.2.1 huy,
                    Or.inr (lt_of_le_of_ne huy (Ne.symm hnot.2.2.2.2))⟩
              have hg0 : gapBound m5 g 0 = 0 := gapBound_eq_zero_of_forall_lt m5 g 0 (fun y => (hrest_ac y).1)
              have hg2 : gapBound m5 g 2 = 0 := gapBound_eq_zero_of_forall_lt m5 g 2 (fun y => (hrest_ac y).2.1)
              have hgb : gapBound m5 g 1 + ({0, 2, 3, 4} : Finset (Fin 5)).card ≤ 6 := by
                refine gapBound_le_six_sub m5 hdown5 g 1 hb_inc {0, 2, 3, 4} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hab_incomp.2, hab_incomp.1⟩
                · exact hbc_incomp
                · exact hbd1_inc
                · exact hbd2_inc
              have hgd1 : gapBound m5 g 3 + ({1, 4} : Finset (Fin 5)).card ≤ 6 := by
                refine gapBound_le_six_sub m5 hdown5 g 3 hp1.2.2.2.2.2 {1, 4} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hbd1_inc.2, hbd1_inc.1⟩
                · exact hd12_inc
              have hgd2 : gapBound m5 g 4 + ({1, 3} : Finset (Fin 5)).card ≤ 6 := by
                refine gapBound_le_six_sub m5 hdown5 g 4 hp2.2.2.2.2.2 {1, 3} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hbd2_inc.2, hbd2_inc.1⟩
                · exact ⟨hd12_inc.2, hd12_inc.1⟩
              have hmin := gapBound_exists_zero m5 g {3, 4} (by simp) (fun y => by
                rcases (hrest_ac y).2.2 with h | h
                · exact ⟨3, by simp, h⟩
                · exact ⟨4, by simp, h⟩)
              obtain ⟨t, ht, ht0⟩ := hmin
              have hor : gapBound m5 g 3 = 0 ∨ gapBound m5 g 4 = 0 := by
                rcases mem_insert.mp ht with rfl | ht'
                · exact Or.inl ht0
                · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
              have hc4 : ({0, 2, 3, 4} : Finset (Fin 5)).card = 4 := by decide
              have hc2a : ({1, 4} : Finset (Fin 5)).card = 2 := by decide
              have hc2b : ({1, 3} : Finset (Fin 5)).card = 2 := by decide
              exact ⟨hg0, by omega, hg2, by omega, by omega, hor⟩
            have hrun5 : ∀ (terms : List (Fin 5 × Fin 5 × Bool × ℕ)),
                chk_s1_K2_M2eq2 terms = true →
                ∀ g ∈ linExt (Rest m5),
                  (∀ i, gapBound m5 g i ≤ 5) ∧ checkFarkasVec (prepFarkas rel_s1_K2_M2eq2 terms) (gapBound m5 g) = true := by
              intro terms hchk g hg
              obtain ⟨hg0, hgb, hg2, hg1, hg4, hor⟩ := hgap5 g hg
              have hveq : gapBound m5 g = vec5 0 (gapBound m5 g 1) 0 (gapBound m5 g 3) (gapBound m5 g 4) := by
                funext i; fin_cases i <;> simp [vec5, hg0, hg2]
              refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec5] <;> omega, ?_⟩
              rw [hveq]
              unfold chk_s1_K2_M2eq2 at hchk
              have h1 := allN_true (allN_true (allN_true hchk hgb) hg1) hg4
              have hor_b : (gapBound m5 g 3 == 0 || gapBound m5 g 4 == 0) = true := by
                rcases hor with h | h <;> simp [h]
              simpa [hor_b] using h1
            have hbc_lt : 3 * ltCnt b c < (linExt P).card := by
              rcases hno b c with h | h
              · exact h
              · exact (farkas_contradiction m5 hdown5 rel_s1_K2_M2eq2 hrel5 [(1, 2, true, 1)]
                  (by decide) ⟨(1, 2, true, 1), by simp, by decide⟩
                  (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact h)
                  (hrun5 _ cert_s1_K2_M2eq2_bc_hi)).elim
            have hbd2_gt : 2 * (linExt P).card < 3 * ltCnt b d₂ := by
              rcases hno b d₂ with h | h
              · exact (farkas_contradiction m5 hdown5 rel_s1_K2_M2eq2 hrel5 [(1, 4, false, 1)]
                  (by decide) ⟨(1, 4, false, 1), by simp, by decide⟩
                  (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact h)
                  (hrun5 _ cert_s1_K2_M2eq2_bd2_lo)).elim
              · exact h
            exact farkas_contradiction m5 hdown5 rel_s1_K2_M2eq2 hrel5
              [(1, 2, false, 3), (1, 4, true, 2), (3, 4, false, 1)]
              (by decide) ⟨(1, 2, false, 3), by simp, by decide⟩
              (by intro t ht
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                  rcases ht with rfl | rfl | rfl
                  · exact hbc_lt
                  · exact hbd2_gt
                  · exact hd12_lt)
              (hrun5 _ cert_s1_K2_M2eq2_comb)
          · -- M₂.card >= 3, so exists d₃ ∈ M₂ \ K (hence b < d₃)!
            have hKsub : K ⊆ M₂ := filter_subset _ _
            have hM2_ge3 : 3 ≤ M₂.card := by
              have := card_le_card hKsub; omega
            have hsdiff_ne : (M₂ \ K).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hsub : M₂ ⊆ K := sdiff_eq_empty_iff_subset.mp hemp
              have := card_le_card hsub; omega
            obtain ⟨d₃, hd3_mem⟩ := hsdiff_ne
            obtain ⟨hd3_2, hd3_notK⟩ := mem_sdiff.mp hd3_mem
            have hbd3_le : b ≤ d₃ := by
              by_contra hn; exact hd3_notK (mem_filter.mpr ⟨hd3_2, hn⟩)
            have hp3 := hM₂_props d₃ hd3_2
            have hbd3 : b < d₃ := lt_of_le_of_ne hbd3_le hp3.2.1.symm
            have hd13 : d₁ ≠ d₃ := fun h => hd3_notK (h ▸ hd1K)
            have hd23 : d₂ ≠ d₃ := fun h => hd3_notK (h ▸ hd2K)
            have hd13_inc := hM₂_anti d₁ hd1_2 d₃ hd3_2 hd13
            have hd23_inc := hM₂_anti d₂ hd2_2 d₃ hd3_2 hd23
            have hnd6 : ([a, b, c, d₁, d₂, d₃] : List P).Nodup := by
              simp [hab, hac_ne, hbc_ne, hp1.1.symm, hp1.2.1.symm, hp1.2.2.1.symm,
                hp2.1.symm, hp2.2.1.symm, hp2.2.2.1.symm,
                hp3.1.symm, hp3.2.1.symm, hp3.2.2.1.symm, hd12, hd13, hd23]
            let m6 : Fin 6 ↪ P := embOfList [a, b, c, d₁, d₂, d₃] hnd6 rfl
            have hdown6 : ∀ t : Fin 6, ∀ y : P, y < m6 t → y ∈ Set.range m6 := by
              intro t y hy
              rw [mem_range_embOfList]
              fin_cases t
              · exact absurd hy (ha_min y)
              · exact absurd hy (hb_min y)
              · have hy0 := hc_lev1.2 y hy
                rw [hM₀_pair, mem_insert, mem_singleton] at hy0
                rcases hy0 with rfl | rfl <;> simp
              · have hy01 := ((hM₂ d₁).mp hd1_2).2.2 y hy
                rw [mem_union, hM₀_pair, hM₁_eq] at hy01
                rcases hy01 with h0 | h1
                · rcases mem_insert.mp h0 with rfl | h0'
                  · simp
                  · rw [mem_singleton.mp h0']; simp
                · rw [mem_singleton.mp h1]; simp
              · have hy01 := ((hM₂ d₂).mp hd2_2).2.2 y hy
                rw [mem_union, hM₀_pair, hM₁_eq] at hy01
                rcases hy01 with h0 | h1
                · rcases mem_insert.mp h0 with rfl | h0'
                  · simp
                  · rw [mem_singleton.mp h0']; simp
                · rw [mem_singleton.mp h1]; simp
              · have hy01 := ((hM₂ d₃).mp hd3_2).2.2 y hy
                rw [mem_union, hM₀_pair, hM₁_eq] at hy01
                rcases hy01 with h0 | h1
                · rcases mem_insert.mp h0 with rfl | h0'
                  · simp
                  · rw [mem_singleton.mp h0']; simp
                · rw [mem_singleton.mp h1]; simp
            have hrel6 : ∀ i j : Fin 6, rel_s1_K2_M2ge3 i j = true ↔ m6 i < m6 j := by
              intro i j
              fin_cases i <;> fin_cases j
              all_goals first
                | (refine iff_of_true (by decide) ?_; first
                    | exact hac | exact hbd3
                    | exact hp1.2.2.2.1 | exact hp2.2.2.2.1 | exact hp3.2.2.2.1
                    | exact hp1.2.2.2.2.1 | exact hp2.2.2.2.2.1 | exact hp3.2.2.2.2.1)
                | (refine iff_of_false (by decide) ?_; first
                    | exact lt_irrefl _ | exact ha_min _ | exact hb_min _
                    | exact hnbc | exact fun h => hnbd1 h.le | exact fun h => hnbd2 h.le
                    | exact fun h => hd12_inc.1 h.le | exact fun h => hd12_inc.2 h.le
                    | exact fun h => hd13_inc.1 h.le | exact fun h => hd13_inc.2 h.le
                    | exact fun h => hd23_inc.1 h.le | exact fun h => hd23_inc.2 h.le
                    | exact fun h => ha_min _ (lt_trans hac h)
                    | exact fun h => lt_asymm hp1.2.2.2.1 h
                    | exact fun h => lt_asymm hp2.2.2.2.1 h
                    | exact fun h => lt_asymm hp3.2.2.2.1 h)
            have hrun6 : ∀ (terms : List (Fin 6 × Fin 6 × Bool × ℕ)),
                chk_s1_K2_M2ge3 terms = true →
                ∀ g ∈ linExt (Rest m6),
                  (∀ i, gapBound m6 g i ≤ 5) ∧ checkFarkasVec (prepFarkas rel_s1_K2_M2ge3 terms) (gapBound m6 g) = true := by
              intro terms hchk g _
              have hrest_ac : ∀ y : Rest m6, a < y.1 ∧ c < y.1 := by
                intro y
                have hnot : y.1 ∉ ([a, b, c, d₁, d₂, d₃] : List P) := fun h =>
                  y.2 ((mem_range_embOfList _ hnd6 rfl _).mpr h)
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
                have hcy : c < y.1 := lt_of_le_of_ne (hc_le_all y.1 hnot.1 hnot.2.1) (Ne.symm hnot.2.2.1)
                exact ⟨lt_trans hac hcy, hcy⟩
              have hg0 : gapBound m6 g 0 = 0 := gapBound_eq_zero_of_forall_lt m6 g 0 (fun y => (hrest_ac y).1)
              have hg2 : gapBound m6 g 2 = 0 := gapBound_eq_zero_of_forall_lt m6 g 2 (fun y => (hrest_ac y).2)
              have hgb : gapBound m6 g 1 + ({0, 2, 3, 4} : Finset (Fin 6)).card ≤ 6 := by
                refine gapBound_le_six_sub m6 hdown6 g 1 hb_inc {0, 2, 3, 4} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hab_incomp.2, hab_incomp.1⟩
                · exact hbc_incomp
                · exact hbd1_inc
                · exact hbd2_inc
              have hg3 : gapBound m6 g 3 + ({1, 4, 5} : Finset (Fin 6)).card ≤ 6 := by
                refine gapBound_le_six_sub m6 hdown6 g 3 hp1.2.2.2.2.2 {1, 4, 5} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hbd1_inc.2, hbd1_inc.1⟩
                · exact hd12_inc
                · exact hd13_inc
              have hg4 : gapBound m6 g 4 + ({1, 3, 5} : Finset (Fin 6)).card ≤ 6 := by
                refine gapBound_le_six_sub m6 hdown6 g 4 hp2.2.2.2.2.2 {1, 3, 5} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hbd2_inc.2, hbd2_inc.1⟩
                · exact ⟨hd12_inc.2, hd12_inc.1⟩
                · exact hd23_inc
              have hg5 : gapBound m6 g 5 + ({3, 4} : Finset (Fin 6)).card ≤ 6 := by
                refine gapBound_le_six_sub m6 hdown6 g 5 hp3.2.2.2.2.2 {3, 4} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hd13_inc.2, hd13_inc.1⟩
                · exact ⟨hd23_inc.2, hd23_inc.1⟩
              have hmono_b5 : gapBound m6 g 1 ≤ gapBound m6 g 5 := gapBound_mono m6 g hbd3.le
              have hc4 : ({0, 2, 3, 4} : Finset (Fin 6)).card = 4 := by decide
              have hc3a : ({1, 4, 5} : Finset (Fin 6)).card = 3 := by decide
              have hc3b : ({1, 3, 5} : Finset (Fin 6)).card = 3 := by decide
              have hc2 : ({3, 4} : Finset (Fin 6)).card = 2 := by decide
              have hveq : gapBound m6 g = vec6 0 (gapBound m6 g 1) 0 (gapBound m6 g 3) (gapBound m6 g 4) (gapBound m6 g 5) := by
                funext i; fin_cases i <;> simp [vec6, hg0, hg2]
              refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec6] <;> omega, ?_⟩
              rw [hveq]
              unfold chk_s1_K2_M2ge3 at hchk
              have h1 := allN_true (allN_true (allN_true (allN_true hchk (by omega : gapBound m6 g 1 < 3))
                (by omega : gapBound m6 g 3 < 4)) (by omega : gapBound m6 g 4 < 4))
                (by omega : gapBound m6 g 5 < 5)
              rwa [if_pos (decide_eq_true hmono_b5)] at h1
            rcases hno b c with h | h
            · exact farkas_contradiction m6 hdown6 rel_s1_K2_M2ge3 hrel6 [(1, 2, false, 1)]
                (by decide) ⟨(1, 2, false, 1), by simp, by decide⟩
                (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact h)
                (hrun6 _ cert_s1_K2_M2ge3_bc_lo)
            · exact farkas_contradiction m6 hdown6 rel_s1_K2_M2ge3 hrel6 [(1, 2, true, 1)]
                (by decide) ⟨(1, 2, true, 1), by simp, by decide⟩
                (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact h)
                (hrun6 _ cert_s1_K2_M2ge3_bc_hi)
        · -- 3 <= K.card: pick 3 elements of K, sort in reverse pref order so d₁<d₂ < 1/3, d₂<d₃ < 1/3!
          have hK_ge3 : 3 ≤ K.card := by omega
          obtain ⟨K3, hK3_sub, hK3_card⟩ := Finset.exists_subset_card_eq hK_ge3
          obtain ⟨fs, hfs_mem, hfs_pref⟩ := sort_finset_by_pref (noBal_to_rat hno) K3
          let d₁ : P := fs ⟨2, by omega⟩
          let d₂ : P := fs ⟨1, by omega⟩
          let d₃ : P := fs ⟨0, by omega⟩
          have hd1K : d₁ ∈ K := hK3_sub (hfs_mem ⟨2, by omega⟩)
          have hd2K : d₂ ∈ K := hK3_sub (hfs_mem ⟨1, by omega⟩)
          have hd3K : d₃ ∈ K := hK3_sub (hfs_mem ⟨0, by omega⟩)
          have hd12 : d₁ ≠ d₂ := fun h => absurd (fs.injective h) (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
          have hd13 : d₁ ≠ d₃ := fun h => absurd (fs.injective h) (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
          have hd23 : d₂ ≠ d₃ := fun h => absurd (fs.injective h) (by intro h'; have := congrArg Fin.val h'; dsimp at this; omega)
          have hd12_lt : 3 * ltCnt d₁ d₂ < (linExt P).card :=
            (noBal_flip hno hd12).mpr (hfs_pref ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
          have hd23_lt : 3 * ltCnt d₂ d₃ < (linExt P).card :=
            (noBal_flip hno hd23).mpr (hfs_pref ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
          have hd1_2 : d₁ ∈ M₂ := (mem_filter.mp hd1K).1
          have hd2_2 : d₂ ∈ M₂ := (mem_filter.mp hd2K).1
          have hd3_2 : d₃ ∈ M₂ := (mem_filter.mp hd3K).1
          have hnbd1 : ¬ b ≤ d₁ := (mem_filter.mp hd1K).2
          have hnbd2 : ¬ b ≤ d₂ := (mem_filter.mp hd2K).2
          have hnbd3 : ¬ b ≤ d₃ := (mem_filter.mp hd3K).2
          have hp1 := hM₂_props d₁ hd1_2
          have hp2 := hM₂_props d₂ hd2_2
          have hp3 := hM₂_props d₃ hd3_2
          have hd12_inc := hM₂_anti d₁ hd1_2 d₂ hd2_2 hd12
          have hd13_inc := hM₂_anti d₁ hd1_2 d₃ hd3_2 hd13
          have hd23_inc := hM₂_anti d₂ hd2_2 d₃ hd3_2 hd23
          have hbd1_inc : ¬ b ≤ d₁ ∧ ¬ d₁ ≤ b := ⟨hnbd1, fun h => hb_min d₁ (lt_of_le_of_ne h hp1.2.1)⟩
          have hbd2_inc : ¬ b ≤ d₂ ∧ ¬ d₂ ≤ b := ⟨hnbd2, fun h => hb_min d₂ (lt_of_le_of_ne h hp2.2.1)⟩
          have hbd3_inc : ¬ b ≤ d₃ ∧ ¬ d₃ ≤ b := ⟨hnbd3, fun h => hb_min d₃ (lt_of_le_of_ne h hp3.2.1)⟩
          have hnd6 : ([a, b, c, d₁, d₂, d₃] : List P).Nodup := by
            simp [hab, hac_ne, hbc_ne, hp1.1.symm, hp1.2.1.symm, hp1.2.2.1.symm,
              hp2.1.symm, hp2.2.1.symm, hp2.2.2.1.symm,
              hp3.1.symm, hp3.2.1.symm, hp3.2.2.1.symm, hd12, hd13, hd23]
          let m6 : Fin 6 ↪ P := embOfList [a, b, c, d₁, d₂, d₃] hnd6 rfl
          have hdown6 : ∀ t : Fin 6, ∀ y : P, y < m6 t → y ∈ Set.range m6 := by
            intro t y hy
            rw [mem_range_embOfList]
            fin_cases t
            · exact absurd hy (ha_min y)
            · exact absurd hy (hb_min y)
            · have hy0 := hc_lev1.2 y hy
              rw [hM₀_pair, mem_insert, mem_singleton] at hy0
              rcases hy0 with rfl | rfl <;> simp
            · have hy01 := ((hM₂ d₁).mp hd1_2).2.2 y hy
              rw [mem_union, hM₀_pair, hM₁_eq] at hy01
              rcases hy01 with h0 | h1
              · rcases mem_insert.mp h0 with rfl | h0'
                · simp
                · rw [mem_singleton.mp h0']; simp
              · rw [mem_singleton.mp h1]; simp
            · have hy01 := ((hM₂ d₂).mp hd2_2).2.2 y hy
              rw [mem_union, hM₀_pair, hM₁_eq] at hy01
              rcases hy01 with h0 | h1
              · rcases mem_insert.mp h0 with rfl | h0'
                · simp
                · rw [mem_singleton.mp h0']; simp
              · rw [mem_singleton.mp h1]; simp
            · have hy01 := ((hM₂ d₃).mp hd3_2).2.2 y hy
              rw [mem_union, hM₀_pair, hM₁_eq] at hy01
              rcases hy01 with h0 | h1
              · rcases mem_insert.mp h0 with rfl | h0'
                · simp
                · rw [mem_singleton.mp h0']; simp
              · rw [mem_singleton.mp h1]; simp
          have hrel6 : ∀ i j : Fin 6, rel_s1_Kge3 i j = true ↔ m6 i < m6 j := by
            intro i j
            fin_cases i <;> fin_cases j
            all_goals first
              | (refine iff_of_true (by decide) ?_; first
                  | exact hac
                  | exact hp1.2.2.2.1 | exact hp2.2.2.2.1 | exact hp3.2.2.2.1
                  | exact hp1.2.2.2.2.1 | exact hp2.2.2.2.2.1 | exact hp3.2.2.2.2.1)
              | (refine iff_of_false (by decide) ?_; first
                  | exact lt_irrefl _ | exact ha_min _ | exact hb_min _
                  | exact hnbc | exact fun h => hnbd1 h.le | exact fun h => hnbd2 h.le | exact fun h => hnbd3 h.le
                  | exact fun h => hd12_inc.1 h.le | exact fun h => hd12_inc.2 h.le
                  | exact fun h => hd13_inc.1 h.le | exact fun h => hd13_inc.2 h.le
                  | exact fun h => hd23_inc.1 h.le | exact fun h => hd23_inc.2 h.le
                  | exact fun h => ha_min _ (lt_trans hac h)
                  | exact fun h => lt_asymm hp1.2.2.2.1 h
                  | exact fun h => lt_asymm hp2.2.2.2.1 h
                  | exact fun h => lt_asymm hp3.2.2.2.1 h)
          exact farkas_contradiction m6 hdown6 rel_s1_Kge3 hrel6
            [(3, 4, false, 1), (4, 5, false, 1)]
            (by decide) ⟨(3, 4, false, 1), by simp, by decide⟩
            (by intro t ht
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl
                · exact hd12_lt
                · exact hd23_lt)
            (fun g _ => by
              have hrest_ac : ∀ y : Rest m6, a < y.1 ∧ c < y.1 := by
                intro y
                have hnot : y.1 ∉ ([a, b, c, d₁, d₂, d₃] : List P) := fun h =>
                  y.2 ((mem_range_embOfList _ hnd6 rfl _).mpr h)
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
                have hcy : c < y.1 := lt_of_le_of_ne (hc_le_all y.1 hnot.1 hnot.2.1) (Ne.symm hnot.2.2.1)
                exact ⟨lt_trans hac hcy, hcy⟩
              have hg0 : gapBound m6 g 0 = 0 := gapBound_eq_zero_of_forall_lt m6 g 0 (fun y => (hrest_ac y).1)
              have hg2 : gapBound m6 g 2 = 0 := gapBound_eq_zero_of_forall_lt m6 g 2 (fun y => (hrest_ac y).2)
              have hgb : gapBound m6 g 1 + ({0, 2, 3, 4, 5} : Finset (Fin 6)).card ≤ 6 := by
                refine gapBound_le_six_sub m6 hdown6 g 1 hb_inc {0, 2, 3, 4, 5} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hab_incomp.2, hab_incomp.1⟩
                · exact hbc_incomp
                · exact hbd1_inc
                · exact hbd2_inc
                · exact hbd3_inc
              have hg3 : gapBound m6 g 3 + ({1, 4, 5} : Finset (Fin 6)).card ≤ 6 := by
                refine gapBound_le_six_sub m6 hdown6 g 3 hp1.2.2.2.2.2 {1, 4, 5} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hbd1_inc.2, hbd1_inc.1⟩
                · exact hd12_inc
                · exact hd13_inc
              have hg4 : gapBound m6 g 4 + ({1, 3, 5} : Finset (Fin 6)).card ≤ 6 := by
                refine gapBound_le_six_sub m6 hdown6 g 4 hp2.2.2.2.2.2 {1, 3, 5} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hbd2_inc.2, hbd2_inc.1⟩
                · exact ⟨hd12_inc.2, hd12_inc.1⟩
                · exact hd23_inc
              have hg5 : gapBound m6 g 5 + ({1, 3, 4} : Finset (Fin 6)).card ≤ 6 := by
                refine gapBound_le_six_sub m6 hdown6 g 5 hp3.2.2.2.2.2 {1, 3, 4} (fun s hs => ?_)
                fin_cases s <;> simp at hs
                · exact ⟨hbd3_inc.2, hbd3_inc.1⟩
                · exact ⟨hd13_inc.2, hd13_inc.1⟩
                · exact ⟨hd23_inc.2, hd23_inc.1⟩
              have hc5 : ({0, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
              have hc3a : ({1, 4, 5} : Finset (Fin 6)).card = 3 := by decide
              have hc3b : ({1, 3, 5} : Finset (Fin 6)).card = 3 := by decide
              have hc3c : ({1, 3, 4} : Finset (Fin 6)).card = 3 := by decide
              have hveq : gapBound m6 g = vec6 0 (gapBound m6 g 1) 0 (gapBound m6 g 3) (gapBound m6 g 4) (gapBound m6 g 5) := by
                funext i; fin_cases i <;> simp [vec6, hg0, hg2]
              refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec6] <;> omega, ?_⟩
              rw [hveq]
              have hchk := cert_s1_Kge3_comb
              unfold chk_s1_Kge3 at hchk
              exact allN_true (allN_true (allN_true (allN_true hchk (by omega : gapBound m6 g 1 < 2))
                (by omega : gapBound m6 g 3 < 4)) (by omega : gapBound m6 g 4 < 4))
                (by omega : gapBound m6 g 5 < 4))




/- ### Section 8: Case `s = 2` (Shapes 2c, 2a, 2b) and final `H2` assembly -/

private lemma case_s2_2c {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (hcap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M₀ M₁ : Finset P)
    (hM₀ : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m)
    (hM₁ : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀)
    {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d)
    (hM₀_eq : M₀ = {a, b}) (hM₁_eq : M₁ = {c, d})
    (hac : a < c) (hbd : b < d) (hnad : ¬ a < d) (hnbc : ¬ b < c) : False := by
  -- WLOG swap (a, c) <-> (b, d) so 3 * ltCnt a b < (linExt P).card
  suffices hmain : ∀ (a b c d : P), a ≠ b → c ≠ d → M₀ = {a, b} → M₁ = {c, d} →
      a < c → b < d → ¬ a < d → ¬ b < c → 3 * ltCnt a b < (linExt P).card → False by
    rcases noBal_wlog_lt hno hab with h | h
    · exact hmain a b c d hab hcd hM₀_eq hM₁_eq hac hbd hnad hnbc h
    · exact hmain b a d c hab.symm hcd.symm (by rw [hM₀_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm)
        (by rw [hM₁_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm) hbd hac hnbc hnad h
  intro a b c d hab hcd hM₀_eq hM₁_eq hac hbd hnad hnbc hab_lt
  have ha_min : ∀ y : P, ¬ y < a := (hM₀ a).mp (by rw [hM₀_eq]; simp)
  have hb_min : ∀ y : P, ¬ y < b := (hM₀ b).mp (by rw [hM₀_eq]; simp)
  have hc_lev1 := (hM₁ c).mp (by rw [hM₁_eq]; simp)
  have hd_lev1 := (hM₁ d).mp (by rw [hM₁_eq]; simp)
  have hac_ne : a ≠ c := ne_of_lt hac
  have hbd_ne : b ≠ d := ne_of_lt hbd
  have had_ne : a ≠ d := by intro h; subst h; exact ha_min b hbd
  have hbc_ne : b ≠ c := by intro h; subst h; exact hb_min a hac
  have hcd_inc : ¬ c ≤ d ∧ ¬ d ≤ c := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hc0 := hd_lev1.2 c (lt_of_le_of_ne h hcd)
      exact (hM₀ c).mp hc0 a hac
    · have hd0 := hc_lev1.2 d (lt_of_le_of_ne h hcd.symm)
      exact (hM₀ d).mp hd0 b hbd
  have hab_inc : ¬ a ≤ b ∧ ¬ b ≤ a :=
    ⟨fun h => hb_min a (lt_of_le_of_ne h hab), fun h => ha_min b (lt_of_le_of_ne h hab.symm)⟩
  have had_inc : ¬ a ≤ d ∧ ¬ d ≤ a :=
    ⟨fun h => hnad (lt_of_le_of_ne h had_ne), fun h => ha_min d (lt_of_le_of_ne h had_ne.symm)⟩
  have hbc_inc : ¬ b ≤ c ∧ ¬ c ≤ b :=
    ⟨fun h => hnbc (lt_of_le_of_ne h hbc_ne), fun h => hb_min c (lt_of_le_of_ne h hbc_ne.symm)⟩
  have hnd4 : ([a, b, c, d] : List P).Nodup := by simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd]
  let m4 : Fin 4 ↪ P := embOfList [a, b, c, d] hnd4 rfl
  have hdown4 : ∀ t : Fin 4, ∀ y : P, y < m4 t → y ∈ Set.range m4 := by
    intro t y hy; rw [mem_range_embOfList]
    fin_cases t
    · exact absurd hy (ha_min y)
    · exact absurd hy (hb_min y)
    · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
  have hrel4 : ∀ i j : Fin 4, rel_s2_2c i j = true ↔ m4 i < m4 j := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (refine iff_of_true (by decide) ?_; first | exact hac | exact hbd)
      | (refine iff_of_false (by decide) ?_; first
          | exact lt_irrefl _ | exact ha_min _ | exact hb_min _
          | exact hnad | exact hnbc | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le)
  have hM₀_c : M₀.card ≤ 3 := by rw [hM₀_eq]; have := card_insert_le a {b}; simp at this; omega
  have ha_inc : Set.ncard {y : P | ¬ a ≤ y ∧ ¬ y ≤ a} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap ∅ (by simp) (fun y hy => absurd hy (ha_min y))
  have hb_inc : Set.ncard {y : P | ¬ b ≤ y ∧ ¬ y ≤ b} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap ∅ (by simp) (fun y hy => absurd hy (hb_min y))
  have hc_inc : Set.ncard {y : P | ¬ c ≤ y ∧ ¬ y ≤ c} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap M₀ hM₀_c (fun y hy => hc_lev1.2 y hy)
  have hd_inc : Set.ncard {y : P | ¬ d ≤ y ∧ ¬ y ≤ d} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap M₀ hM₀_c (fun y hy => hd_lev1.2 y hy)
  have hrun4 : ∀ (terms : List (Fin 4 × Fin 4 × Bool × ℕ)),
      chk_s2_2c terms = true →
      ∀ g ∈ linExt (Rest m4),
        (∀ i, gapBound m4 g i ≤ 5) ∧ checkFarkasVec (prepFarkas rel_s2_2c terms) (gapBound m4 g) = true := by
    intro terms hchk g _
    have hga : gapBound m4 g 0 + ({1, 3} : Finset (Fin 4)).card ≤ 6 := by
      refine gapBound_le_six_sub m4 hdown4 g 0 ha_inc {1, 3} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact hab_inc
      · exact had_inc
    have hgb : gapBound m4 g 1 + ({0, 2} : Finset (Fin 4)).card ≤ 6 := by
      refine gapBound_le_six_sub m4 hdown4 g 1 hb_inc {0, 2} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hab_inc.2, hab_inc.1⟩
      · exact hbc_inc
    have hgc : gapBound m4 g 2 + ({1, 3} : Finset (Fin 4)).card ≤ 6 := by
      refine gapBound_le_six_sub m4 hdown4 g 2 hc_inc {1, 3} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hbc_inc.2, hbc_inc.1⟩
      · exact hcd_inc
    have hgd : gapBound m4 g 3 + ({0, 2} : Finset (Fin 4)).card ≤ 6 := by
      refine gapBound_le_six_sub m4 hdown4 g 3 hd_inc {0, 2} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨had_inc.2, had_inc.1⟩
      · exact ⟨hcd_inc.2, hcd_inc.1⟩
    have hm_ac : gapBound m4 g 0 ≤ gapBound m4 g 2 := gapBound_mono m4 g hac.le
    have hm_bd : gapBound m4 g 1 ≤ gapBound m4 g 3 := gapBound_mono m4 g hbd.le
    have hmin_cd : gapBound m4 g 2 = 0 ∨ gapBound m4 g 3 = 0 := by
      obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m4 g {2, 3} (by simp) (fun y => by
        have hnot : y.1 ∉ ([a, b, c, d] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd4 rfl _).mpr h)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        have hy0 : y.1 ∉ M₀ := by rw [hM₀_eq]; simp [hnot.1, hnot.2.1]
        obtain ⟨u, hu1, huy⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hy0
        rw [hM₁_eq, mem_insert, mem_singleton] at hu1
        rcases hu1 with rfl | rfl
        · exact ⟨2, by simp, lt_of_le_of_ne huy (Ne.symm hnot.2.2.1)⟩
        · exact ⟨3, by simp, lt_of_le_of_ne huy (Ne.symm hnot.2.2.2)⟩)
      rcases mem_insert.mp ht with rfl | ht'
      · exact Or.inl ht0
      · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
    have hc13 : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
    have hc02 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    have hveq : gapBound m4 g = vec4 (gapBound m4 g 0) (gapBound m4 g 1) (gapBound m4 g 2) (gapBound m4 g 3) := by
      funext i; fin_cases i <;> rfl
    refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec4] <;> omega, ?_⟩
    rw [hveq]
    unfold chk_s2_2c at hchk
    have h1 := allN_true (allN_true (allN_true (allN_true hchk (by omega : gapBound m4 g 0 < 5))
      (by omega : gapBound m4 g 1 < 5)) (by omega : gapBound m4 g 2 < 5))
      (by omega : gapBound m4 g 3 < 5)
    rwa [if_pos (decide_eq_true ⟨hm_ac, hm_bd, hmin_cd⟩)] at h1
  have had_gt : 2 * (linExt P).card < 3 * ltCnt a d := by
    rcases hno a d with h | h
    · exact (farkas_contradiction m4 hdown4 rel_s2_2c hrel4 [(0, 3, false, 1)]
        (by decide) ⟨(0, 3, false, 1), by simp, by decide⟩
        (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact h)
        (hrun4 _ cert_s2_2c_ad_lo)).elim
    · exact h
  exact farkas_contradiction m4 hdown4 rel_s2_2c hrel4 [(0, 3, true, 1), (0, 1, false, 1)]
    (by decide) ⟨(0, 3, true, 1), by simp, by decide⟩
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact had_gt
        · exact hab_lt)
    (hrun4 _ cert_s2_2c_comb)

private lemma case_s2_2a {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (hcap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M₀ M₁ : Finset P)
    (hM₀ : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m)
    (hM₁ : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀)
    {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d)
    (hM₀_eq : M₀ = {a, b}) (hM₁_eq : M₁ = {c, d})
    (hac : a < c) (had : a < d) (hbc : b < c) (hnbd : ¬ b < d) : False := by
  have ha_min : ∀ y : P, ¬ y < a := (hM₀ a).mp (by rw [hM₀_eq]; simp)
  have hb_min : ∀ y : P, ¬ y < b := (hM₀ b).mp (by rw [hM₀_eq]; simp)
  have hc_lev1 := (hM₁ c).mp (by rw [hM₁_eq]; simp)
  have hd_lev1 := (hM₁ d).mp (by rw [hM₁_eq]; simp)
  have ha_lt_rest : ∀ z : P, z ≠ a → z ≠ b → a < z := by
    intro z hza hzb
    have hz0 : z ∉ M₀ := by rw [hM₀_eq]; simp [hza, hzb]
    obtain ⟨t, ht1, htz⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hz0
    rw [hM₁_eq, mem_insert, mem_singleton] at ht1
    rcases ht1 with rfl | rfl
    · exact lt_of_lt_of_le hac htz
    · exact lt_of_lt_of_le had htz
  -- 5-line bijection miracle: swapping a <-> b bijects {b < a} with {a < b < d}!
  let sw : Equiv.Perm P := Equiv.swap a b
  let φ : (Fin (Fintype.card P) ≃ P) → (Fin (Fintype.card P) ≃ P) := fun e => e.trans sw
  have hφ_inv : ∀ e, φ (φ e) = e := fun e => by ext i; simp [φ, sw]
  have hφ_ba : ∀ e ∈ linExt P, e.symm b < e.symm a →
      φ e ∈ linExt P ∧ (φ e).symm a < (φ e).symm b ∧ (φ e).symm b < (φ e).symm d := by
    intro e he hba
    have hlt_a : ∀ z : P, z ≠ a → z ≠ b → e.symm a < e.symm z := by
      intro z hza hzb
      have hle := (isLinExt_iff_symm_mono e).mp he a z (ha_lt_rest z hza hzb).le
      exact lt_of_le_of_ne hle (e.symm.injective.ne hza.symm)
    have hsa : (φ e).symm a = e.symm b := by simp [φ, sw]
    have hsb : (φ e).symm b = e.symm a := by simp [φ, sw]
    have hφ_lin : φ e ∈ linExt P := by
      rw [isLinExt_iff_symm_mono]
      intro x y hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have hya : y ≠ a := fun h => ha_min x (h ▸ hlt)
        have hyb : y ≠ b := fun h => hb_min x (h ▸ hlt)
        have hsy : (φ e).symm y = e.symm y := by
          change e.symm (sw.symm y) = e.symm y
          rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hya hyb]
        rw [hsy]
        by_cases hxa : x = a
        · subst hxa
          rw [hsa]; exact (lt_trans hba (hlt_a y hya hyb)).le
        · by_cases hxb : x = b
          · subst hxb
            rw [hsb]; exact (hlt_a y hya hyb).le
          · have hsx : (φ e).symm x = e.symm x := by
              change e.symm (sw.symm x) = e.symm x
              rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb]
            rw [hsx]; exact (isLinExt_iff_symm_mono e).mp he x y hlt.le
    have hda : d ≠ a := (ne_of_lt had).symm
    have hdb : d ≠ b := by intro h; subst h; exact hb_min a had
    have hsd : (φ e).symm d = e.symm d := by
      change e.symm (sw.symm d) = e.symm d
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hda hdb]
    exact ⟨hφ_lin, by rw [hsa, hsb]; exact hba, by rw [hsb, hsd]; exact hlt_a d hda hdb⟩
  have hφ_abd : ∀ e ∈ linExt P, e.symm a < e.symm b → e.symm b < e.symm d →
      φ e ∈ linExt P ∧ (φ e).symm b < (φ e).symm a := by
    intro e he hab_e hbd_e
    have hlt_b : ∀ z : P, z ≠ a → z ≠ b → b < z → e.symm a < e.symm z := fun z hza hzb _ =>
      lt_of_le_of_ne ((isLinExt_iff_symm_mono e).mp he a z (ha_lt_rest z hza hzb).le) (e.symm.injective.ne hza.symm)
    -- Every z not in {a, b} satisfies e.symm b < e.symm z!
    have hb_before_rest : ∀ z : P, z ≠ a → z ≠ b → e.symm b < e.symm z := by
      intro z hza hzb
      have hz0 : z ∉ M₀ := by rw [hM₀_eq]; simp [hza, hzb]
      obtain ⟨t, ht1, htz⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hz0
      rw [hM₁_eq, mem_insert, mem_singleton] at ht1
      rcases ht1 with htc | htd
      · rw [htc] at htz
        have hbz : b < z := lt_of_lt_of_le hbc htz
        exact lt_of_le_of_ne ((isLinExt_iff_symm_mono e).mp he b z hbz.le) (e.symm.injective.ne hzb.symm)
      · rw [htd] at htz
        exact lt_of_lt_of_le hbd_e ((isLinExt_iff_symm_mono e).mp he d z htz)
    have hsa : (φ e).symm a = e.symm b := by simp [φ, sw]
    have hsb : (φ e).symm b = e.symm a := by simp [φ, sw]
    have hφ_lin : φ e ∈ linExt P := by
      rw [isLinExt_iff_symm_mono]
      intro x y hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have hya : y ≠ a := fun h => ha_min x (h ▸ hlt)
        have hyb : y ≠ b := fun h => hb_min x (h ▸ hlt)
        have hsy : (φ e).symm y = e.symm y := by
          change e.symm (sw.symm y) = e.symm y
          rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hya hyb]
        rw [hsy]
        by_cases hxa : x = a
        · subst hxa
          rw [hsa]; exact (hb_before_rest y hya hyb).le
        · by_cases hxb : x = b
          · subst hxb
            rw [hsb]; exact (hlt_b y hya hyb hlt).le
          · have hsx : (φ e).symm x = e.symm x := by
              change e.symm (sw.symm x) = e.symm x
              rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb]
            rw [hsx]; exact (isLinExt_iff_symm_mono e).mp he x y hlt.le
    exact ⟨hφ_lin, by rw [hsb, hsa]; exact hab_e⟩
  have hcard_abd : ((linExt P).filter fun e => e.symm a < e.symm b ∧ e.symm b < e.symm d).card =
      ltCnt b a := by
    unfold ltCnt
    symm
    refine card_bij (fun e _ => φ e) ?_ ?_ ?_
    · intro e he
      obtain ⟨heL, hba⟩ := mem_filter.mp he
      obtain ⟨h1, h2, h3⟩ := hφ_ba e heL hba
      exact mem_filter.mpr ⟨h1, h2, h3⟩
    · intro e₁ _ e₂ _ hEq
      have := congrArg φ hEq; rwa [hφ_inv, hφ_inv] at this
    · intro e he
      obtain ⟨heL, hab_e, hbd_e⟩ := mem_filter.mp he
      obtain ⟨h1, h2⟩ := hφ_abd e heL hab_e hbd_e
      exact ⟨φ e, mem_filter.mpr ⟨h1, h2⟩, hφ_inv e⟩
  have hbd_eq_2ba : ltCnt b d = 2 * ltCnt b a := by
    have hdisj : Disjoint ((linExt P).filter fun e => e.symm b < e.symm a)
        ((linExt P).filter fun e => e.symm a < e.symm b ∧ e.symm b < e.symm d) :=
      Finset.disjoint_left.mpr fun e h1 h2 => lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2.1
    have hunion : ((linExt P).filter fun e => e.symm b < e.symm d) =
        ((linExt P).filter fun e => e.symm b < e.symm a) ∪
        ((linExt P).filter fun e => e.symm a < e.symm b ∧ e.symm b < e.symm d) := by
      ext e
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨heL, hbd_e⟩
        have hne : e.symm b ≠ e.symm a := e.symm.injective.ne hab.symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨heL, hlt⟩
        · exact Or.inr ⟨heL, hgt, hbd_e⟩
      · rintro (⟨heL, hba⟩ | ⟨heL, _, hbd_e⟩)
        · refine ⟨heL, lt_trans hba ?_⟩
          exact lt_of_le_of_ne ((isLinExt_iff_symm_mono e).mp heL a d had.le)
            (e.symm.injective.ne (ne_of_lt had))
        · exact ⟨heL, hbd_e⟩
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hcard_abd] at hc
    change ltCnt b d = ltCnt b a + ltCnt b a at hc
    omega
  have hba_le_ab : ltCnt b a ≤ ltCnt a b := by
    rw [← hcard_abd]
    exact card_le_card (fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩)
  have hsum_ab := ltCnt_add_symm hab
  have hba_lt : 3 * ltCnt b a < (linExt P).card := by
    rcases hno b a with h | h <;> omega
  have hbd_lt : 3 * ltCnt b d < (linExt P).card := by
    rcases hno b d with h | h <;> omega
  -- Contradict 3 * ltCnt b d < (linExt P).card using cert_s2_2a_bd_lo!
  have hac_ne : a ≠ c := ne_of_lt hac
  have had_ne : a ≠ d := ne_of_lt had
  have hbc_ne : b ≠ c := ne_of_lt hbc
  have hbd_ne : b ≠ d := by intro h; subst h; exact hb_min a had
  have hcd_inc : ¬ c ≤ d ∧ ¬ d ≤ c := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hM₀ c).mp (hd_lev1.2 c (lt_of_le_of_ne h hcd)) a hac
    · exact (hM₀ d).mp (hc_lev1.2 d (lt_of_le_of_ne h hcd.symm)) a had
  have hab_inc : ¬ a ≤ b ∧ ¬ b ≤ a :=
    ⟨fun h => hb_min a (lt_of_le_of_ne h hab), fun h => ha_min b (lt_of_le_of_ne h hab.symm)⟩
  have hbd_inc : ¬ b ≤ d ∧ ¬ d ≤ b :=
    ⟨fun h => hnbd (lt_of_le_of_ne h hbd_ne), fun h => hb_min d (lt_of_le_of_ne h hbd_ne.symm)⟩
  have hnd4 : ([a, b, c, d] : List P).Nodup := by simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd]
  let m4 : Fin 4 ↪ P := embOfList [a, b, c, d] hnd4 rfl
  have hdown4 : ∀ t : Fin 4, ∀ y : P, y < m4 t → y ∈ Set.range m4 := by
    intro t y hy; rw [mem_range_embOfList]
    fin_cases t
    · exact absurd hy (ha_min y)
    · exact absurd hy (hb_min y)
    · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
  have hrel4 : ∀ i j : Fin 4, rel_s2_2a i j = true ↔ m4 i < m4 j := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (refine iff_of_true (by decide) ?_; first | exact hac | exact had | exact hbc)
      | (refine iff_of_false (by decide) ?_; first
          | exact lt_irrefl _ | exact ha_min _ | exact hb_min _
          | exact hnbd | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le)
  have hM₀_c : M₀.card ≤ 3 := by rw [hM₀_eq]; have := card_insert_le a {b}; simp at this; omega
  have hb_inc : Set.ncard {y : P | ¬ b ≤ y ∧ ¬ y ≤ b} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap ∅ (by simp) (fun y hy => absurd hy (hb_min y))
  have hc_inc : Set.ncard {y : P | ¬ c ≤ y ∧ ¬ y ≤ c} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap M₀ hM₀_c (fun y hy => hc_lev1.2 y hy)
  have hd_inc : Set.ncard {y : P | ¬ d ≤ y ∧ ¬ y ≤ d} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap M₀ hM₀_c (fun y hy => hd_lev1.2 y hy)
  exact farkas_contradiction m4 hdown4 rel_s2_2a hrel4 [(1, 3, false, 1)]
    (by decide) ⟨(1, 3, false, 1), by simp, by decide⟩
    (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hbd_lt)
    (fun g _ => by
      have hg0 : gapBound m4 g 0 = 0 := gapBound_eq_zero_of_forall_lt m4 g 0 (fun y => by
        have hnot : y.1 ∉ ([a, b, c, d] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd4 rfl _).mpr h)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        exact ha_lt_rest y.1 hnot.1 hnot.2.1)
      have hgb : gapBound m4 g 1 + ({0, 3} : Finset (Fin 4)).card ≤ 6 := by
        refine gapBound_le_six_sub m4 hdown4 g 1 hb_inc {0, 3} (fun s hs => ?_)
        fin_cases s <;> simp at hs
        · exact ⟨hab_inc.2, hab_inc.1⟩
        · exact hbd_inc
      have hgc : gapBound m4 g 2 + ({3} : Finset (Fin 4)).card ≤ 6 := by
        refine gapBound_le_six_sub m4 hdown4 g 2 hc_inc {3} (fun s hs => ?_)
        fin_cases s <;> simp at hs; exact hcd_inc
      have hgd : gapBound m4 g 3 + ({1, 2} : Finset (Fin 4)).card ≤ 6 := by
        refine gapBound_le_six_sub m4 hdown4 g 3 hd_inc {1, 2} (fun s hs => ?_)
        fin_cases s <;> simp at hs
        · exact ⟨hbd_inc.2, hbd_inc.1⟩
        · exact ⟨hcd_inc.2, hcd_inc.1⟩
      have hm_bc : gapBound m4 g 1 ≤ gapBound m4 g 2 := gapBound_mono m4 g hbc.le
      have hmin_cd : gapBound m4 g 2 = 0 ∨ gapBound m4 g 3 = 0 := by
        obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m4 g {2, 3} (by simp) (fun y => by
          have hnot : y.1 ∉ ([a, b, c, d] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd4 rfl _).mpr h)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
          have hy0 : y.1 ∉ M₀ := by rw [hM₀_eq]; simp [hnot.1, hnot.2.1]
          obtain ⟨u, hu1, huy⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hy0
          rw [hM₁_eq, mem_insert, mem_singleton] at hu1
          rcases hu1 with rfl | rfl
          · exact ⟨2, by simp, lt_of_le_of_ne huy (Ne.symm hnot.2.2.1)⟩
          · exact ⟨3, by simp, lt_of_le_of_ne huy (Ne.symm hnot.2.2.2)⟩)
        rcases mem_insert.mp ht with rfl | ht'
        · exact Or.inl ht0
        · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
      have hc03 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
      have hc3 : ({3} : Finset (Fin 4)).card = 1 := by decide
      have hc12 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
      have hveq : gapBound m4 g = vec4 0 (gapBound m4 g 1) (gapBound m4 g 2) (gapBound m4 g 3) := by
        funext i; fin_cases i <;> simp [vec4, hg0]
      refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec4] <;> omega, ?_⟩
      rw [hveq]
      have hchk := cert_s2_2a_bd_lo
      unfold chk_s2_2a at hchk
      have h1 := allN_true (allN_true (allN_true hchk (by omega : gapBound m4 g 1 < 5))
        (by omega : gapBound m4 g 2 < 6)) (by omega : gapBound m4 g 3 < 5)
      rwa [if_pos (decide_eq_true ⟨hm_bc, hmin_cd⟩)] at h1)

private lemma case_s2_2b_force {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (hcap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M₀ M₁ M₂ : Finset P)
    (hM₀ : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m)
    (hM₁ : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀)
    (hM₂ : ∀ u, u ∈ M₂ ↔ u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁)
    {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d)
    (hM₀_eq : M₀ = {a, b}) (hM₁_eq : M₁ = {c, d})
    (hac : a < c) (had : a < d) (hnbc : ¬ b < c) (hnbd : ¬ b < d) :
    2 * (linExt P).card < 3 * ltCnt b c ∧
    (M₂.filter fun u => c < u ∧ ¬ d < u).Nonempty := by
  have ha_min : ∀ y : P, ¬ y < a := (hM₀ a).mp (by rw [hM₀_eq]; simp)
  have hb_min : ∀ y : P, ¬ y < b := (hM₀ b).mp (by rw [hM₀_eq]; simp)
  have hc_lev1 := (hM₁ c).mp (by rw [hM₁_eq]; simp)
  have hd_lev1 := (hM₁ d).mp (by rw [hM₁_eq]; simp)
  have hac_ne : a ≠ c := ne_of_lt hac
  have had_ne : a ≠ d := ne_of_lt had
  have hbc_ne : b ≠ c := by intro h; subst h; exact hb_min a hac
  have hbd_ne : b ≠ d := by intro h; subst h; exact hb_min a had
  have hcd_inc : ¬ c ≤ d ∧ ¬ d ≤ c := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hM₀ c).mp (hd_lev1.2 c (lt_of_le_of_ne h hcd)) a hac
    · exact (hM₀ d).mp (hc_lev1.2 d (lt_of_le_of_ne h hcd.symm)) a had
  have hab_inc : ¬ a ≤ b ∧ ¬ b ≤ a :=
    ⟨fun h => hb_min a (lt_of_le_of_ne h hab), fun h => ha_min b (lt_of_le_of_ne h hab.symm)⟩
  have hbc_inc : ¬ b ≤ c ∧ ¬ c ≤ b :=
    ⟨fun h => hnbc (lt_of_le_of_ne h hbc_ne), fun h => hb_min c (lt_of_le_of_ne h hbc_ne.symm)⟩
  have hbd_inc : ¬ b ≤ d ∧ ¬ d ≤ b :=
    ⟨fun h => hnbd (lt_of_le_of_ne h hbd_ne), fun h => hb_min d (lt_of_le_of_ne h hbd_ne.symm)⟩
  have hnd4 : ([a, b, c, d] : List P).Nodup := by simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd]
  let m4 : Fin 4 ↪ P := embOfList [a, b, c, d] hnd4 rfl
  have hdown4 : ∀ t : Fin 4, ∀ y : P, y < m4 t → y ∈ Set.range m4 := by
    intro t y hy; rw [mem_range_embOfList]
    fin_cases t
    · exact absurd hy (ha_min y)
    · exact absurd hy (hb_min y)
    · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
  have hrel4 : ∀ i j : Fin 4, rel_s2_2b i j = true ↔ m4 i < m4 j := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (refine iff_of_true (by decide) ?_; first | exact hac | exact had)
      | (refine iff_of_false (by decide) ?_; first
          | exact lt_irrefl _ | exact ha_min _ | exact hb_min _
          | exact hnbc | exact hnbd | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le)
  have hM₀_c : M₀.card ≤ 3 := by rw [hM₀_eq]; have := card_insert_le a {b}; simp at this; omega
  have hb_inc : Set.ncard {y : P | ¬ b ≤ y ∧ ¬ y ≤ b} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap ∅ (by simp) (fun y hy => absurd hy (hb_min y))
  have hc_inc : Set.ncard {y : P | ¬ c ≤ y ∧ ¬ y ≤ c} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap M₀ hM₀_c (fun y hy => hc_lev1.2 y hy)
  have hd_inc : Set.ncard {y : P | ¬ d ≤ y ∧ ¬ y ≤ d} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap M₀ hM₀_c (fun y hy => hd_lev1.2 y hy)
  have hgap4 : ∀ g ∈ linExt (Rest m4),
      gapBound m4 g 0 = 0 ∧ gapBound m4 g 1 < 4 ∧ gapBound m4 g 2 < 5 ∧ gapBound m4 g 3 < 5 ∧
      (gapBound m4 g 2 = 0 ∨ gapBound m4 g 3 = 0) := by
    intro g _
    have hrest_a : ∀ y : Rest m4, a < y.1 ∧ (c < y.1 ∨ d < y.1) := by
      intro y
      have hnot : y.1 ∉ ([a, b, c, d] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd4 rfl _).mpr h)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
      have hy0 : y.1 ∉ M₀ := by rw [hM₀_eq]; simp [hnot.1, hnot.2.1]
      obtain ⟨u, hu1, huy⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hy0
      rw [hM₁_eq, mem_insert, mem_singleton] at hu1
      rcases hu1 with rfl | rfl
      · exact ⟨lt_of_lt_of_le hac huy, Or.inl (lt_of_le_of_ne huy (Ne.symm hnot.2.2.1))⟩
      · exact ⟨lt_of_lt_of_le had huy, Or.inr (lt_of_le_of_ne huy (Ne.symm hnot.2.2.2))⟩
    have hg0 : gapBound m4 g 0 = 0 := gapBound_eq_zero_of_forall_lt m4 g 0 (fun y => (hrest_a y).1)
    have hgb : gapBound m4 g 1 + ({0, 2, 3} : Finset (Fin 4)).card ≤ 6 := by
      refine gapBound_le_six_sub m4 hdown4 g 1 hb_inc {0, 2, 3} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hab_inc.2, hab_inc.1⟩
      · exact hbc_inc
      · exact hbd_inc
    have hgc : gapBound m4 g 2 + ({1, 3} : Finset (Fin 4)).card ≤ 6 := by
      refine gapBound_le_six_sub m4 hdown4 g 2 hc_inc {1, 3} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hbc_inc.2, hbc_inc.1⟩
      · exact hcd_inc
    have hgd : gapBound m4 g 3 + ({1, 2} : Finset (Fin 4)).card ≤ 6 := by
      refine gapBound_le_six_sub m4 hdown4 g 3 hd_inc {1, 2} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hbd_inc.2, hbd_inc.1⟩
      · exact ⟨hcd_inc.2, hcd_inc.1⟩
    have hmin_cd : gapBound m4 g 2 = 0 ∨ gapBound m4 g 3 = 0 := by
      obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m4 g {2, 3} (by simp) (fun y => by
        rcases (hrest_a y).2 with h | h
        · exact ⟨2, by simp, h⟩
        · exact ⟨3, by simp, h⟩)
      rcases mem_insert.mp ht with rfl | ht'
      · exact Or.inl ht0
      · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
    have hc023 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    have hc13 : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
    have hc12 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    exact ⟨hg0, by omega, by omega, by omega, hmin_cd⟩
  have hbc_gt : 2 * (linExt P).card < 3 * ltCnt b c := by
    rcases hno b c with hbc_lt | hbc_gt
    · exfalso
      have hrun : ∀ (terms : List (Fin 4 × Fin 4 × Bool × ℕ)),
          chk_s2_2b terms = true →
          ∀ g ∈ linExt (Rest m4),
            (∀ i, gapBound m4 g i ≤ 5) ∧ checkFarkasVec (prepFarkas rel_s2_2b terms) (gapBound m4 g) = true := by
        intro terms hchk g hg
        obtain ⟨hg0, hgb, hgc, hgd, hor⟩ := hgap4 g hg
        have hveq : gapBound m4 g = vec4 0 (gapBound m4 g 1) (gapBound m4 g 2) (gapBound m4 g 3) := by
          funext i; fin_cases i <;> simp [vec4, hg0]
        refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec4] <;> omega, ?_⟩
        rw [hveq]; unfold chk_s2_2b at hchk
        have h1 := allN_true (allN_true (allN_true hchk hgb) hgc) hgd
        rwa [if_pos (decide_eq_true hor)] at h1
      rcases hno b d with hbd_lt | hbd_gt
      · exact farkas_contradiction m4 hdown4 rel_s2_2b hrel4 [(1, 2, false, 1), (1, 3, false, 1)]
          (by decide) ⟨(1, 2, false, 1), by simp, by decide⟩
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl <;> assumption)
          (hrun _ cert_s2_2b_bc_bd_lo)
      · exact farkas_contradiction m4 hdown4 rel_s2_2b hrel4 [(1, 2, false, 1), (1, 3, true, 1)]
          (by decide) ⟨(1, 2, false, 1), by simp, by decide⟩
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl <;> assumption)
          (hrun _ cert_s2_2b_bc_lo_bd_hi)
    · exact hbc_gt
  -- Also prove bd_gt? Wait: swap c <-> d by calling? No, prove F = {u in M2 : c < u ∧ ¬ d < u} nonempty!
  -- Wait: if bd_gt holds, F empty gives gapBound m4 g 3 = 0 -> cert_s2_2b_Fempty!
  -- First note: we need bd_gt too! Let's prove hbd_gt right here using the symmetric check!
  have hbd_gt : 2 * (linExt P).card < 3 * ltCnt b d := by
    rcases hno b d with hbd_lt | hbd_gt
    · exfalso
      -- Swap c and d in m4!
      have hnd4' : ([a, b, d, c] : List P).Nodup := by simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd.symm]
      let m4' : Fin 4 ↪ P := embOfList [a, b, d, c] hnd4' rfl
      have hdown4' : ∀ t : Fin 4, ∀ y : P, y < m4' t → y ∈ Set.range m4' := by
        intro t y hy; rw [mem_range_embOfList]
        fin_cases t
        · exact absurd hy (ha_min y)
        · exact absurd hy (hb_min y)
        · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
        · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
      have hrel4' : ∀ i j : Fin 4, rel_s2_2b i j = true ↔ m4' i < m4' j := by
        intro i j
        fin_cases i <;> fin_cases j
        all_goals first
          | (refine iff_of_true (by decide) ?_; first | exact hac | exact had)
          | (refine iff_of_false (by decide) ?_; first
              | exact lt_irrefl _ | exact ha_min _ | exact hb_min _
              | exact hnbc | exact hnbd | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le)
      exact farkas_contradiction m4' hdown4' rel_s2_2b hrel4' [(1, 2, false, 1), (1, 3, true, 1)]
        (by decide) ⟨(1, 2, false, 1), by simp, by decide⟩
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact hbd_lt
            · exact hbc_gt)
        (fun g _ => by
          have hrest_a' : ∀ y : Rest m4', a < y.1 ∧ (d < y.1 ∨ c < y.1) := by
            intro y
            have hnot : y.1 ∉ ([a, b, d, c] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd4' rfl _).mpr h)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
            have hy0 : y.1 ∉ M₀ := by rw [hM₀_eq]; simp [hnot.1, hnot.2.1]
            obtain ⟨u, hu1, huy⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hy0
            rw [hM₁_eq, mem_insert, mem_singleton] at hu1
            rcases hu1 with rfl | rfl
            · exact ⟨lt_of_lt_of_le hac huy, Or.inr (lt_of_le_of_ne huy (Ne.symm hnot.2.2.2))⟩
            · exact ⟨lt_of_lt_of_le had huy, Or.inl (lt_of_le_of_ne huy (Ne.symm hnot.2.2.1))⟩
          have hg0 : gapBound m4' g 0 = 0 := gapBound_eq_zero_of_forall_lt m4' g 0 (fun y => (hrest_a' y).1)
          have hgb : gapBound m4' g 1 + ({0, 2, 3} : Finset (Fin 4)).card ≤ 6 := by
            refine gapBound_le_six_sub m4' hdown4' g 1 hb_inc {0, 2, 3} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hab_inc.2, hab_inc.1⟩
            · exact hbd_inc
            · exact hbc_inc
          have hgc : gapBound m4' g 2 + ({1, 3} : Finset (Fin 4)).card ≤ 6 := by
            refine gapBound_le_six_sub m4' hdown4' g 2 hd_inc {1, 3} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hbd_inc.2, hbd_inc.1⟩
            · exact ⟨hcd_inc.2, hcd_inc.1⟩
          have hgd : gapBound m4' g 3 + ({1, 2} : Finset (Fin 4)).card ≤ 6 := by
            refine gapBound_le_six_sub m4' hdown4' g 3 hc_inc {1, 2} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hbc_inc.2, hbc_inc.1⟩
            · exact hcd_inc
          have hmin' : gapBound m4' g 2 = 0 ∨ gapBound m4' g 3 = 0 := by
            obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m4' g {2, 3} (by simp) (fun y => by
              rcases (hrest_a' y).2 with h | h
              · exact ⟨2, by simp, h⟩
              · exact ⟨3, by simp, h⟩)
            rcases mem_insert.mp ht with rfl | ht'
            · exact Or.inl ht0
            · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
          have hc023 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
          have hc13 : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
          have hc12 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
          have hveq : gapBound m4' g = vec4 0 (gapBound m4' g 1) (gapBound m4' g 2) (gapBound m4' g 3) := by
            funext i; fin_cases i <;> simp [vec4, hg0]
          refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec4] <;> omega, ?_⟩
          rw [hveq]
          have hchk := cert_s2_2b_bc_lo_bd_hi
          unfold chk_s2_2b at hchk
          have h1 := allN_true (allN_true (allN_true hchk (by omega : gapBound m4' g 1 < 4))
            (by omega : gapBound m4' g 2 < 5)) (by omega : gapBound m4' g 3 < 5)
          rwa [if_pos (decide_eq_true hmin')] at h1)
    · exact hbd_gt
  refine ⟨hbc_gt, ?_⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro hFemp
  exact farkas_contradiction m4 hdown4 rel_s2_2b hrel4 [(1, 3, true, 1)]
    (by decide) ⟨(1, 3, true, 1), by simp, by decide⟩
    (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hbd_gt)
    (fun g hg => by
      obtain ⟨hg0, hgb, hgc, _, _⟩ := hgap4 g hg
      have hgd0 : gapBound m4 g 3 = 0 := gapBound_eq_zero_of_forall_lt m4 g 3 (fun y => by
        have hnot : y.1 ∉ ([a, b, c, d] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd4 rfl _).mpr h)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        have hy0 : y.1 ∉ M₀ := by rw [hM₀_eq]; simp [hnot.1, hnot.2.1]
        have hy1 : y.1 ∉ M₁ := by rw [hM₁_eq]; simp [hnot.2.2.1, hnot.2.2.2]
        obtain ⟨u, hu2, huy⟩ := exists_lev2_le M₀ M₁ M₂ hM₂ hy0 hy1
        have hu0 : u ∉ M₀ := ((hM₂ u).mp hu2).1
        have hu1 : u ∉ M₁ := ((hM₂ u).mp hu2).2.1
        obtain ⟨t, ht1, htu⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hu0
        have hdu : d < u := by
          by_contra hndu
          rw [hM₁_eq, mem_insert, mem_singleton] at ht1
          rcases ht1 with htc | htd
          · rw [htc] at htu
            have hcu : c < u := lt_of_le_of_ne htu (fun h => hu1 (h ▸ by rw [hM₁_eq]; exact mem_insert_self c {d}))
            have : u ∈ M₂.filter fun u => c < u ∧ ¬ d < u := mem_filter.mpr ⟨hu2, hcu, hndu⟩
            rw [hFemp] at this; exact Finset.notMem_empty _ this
          · rw [htd] at htu
            exact hndu (lt_of_le_of_ne htu (fun h => hu1 (h ▸ by rw [hM₁_eq]; simp)))
        exact lt_of_lt_of_le hdu huy)
      have hveq : gapBound m4 g = vec4 0 (gapBound m4 g 1) (gapBound m4 g 2) 0 := by
        funext i; fin_cases i <;> simp [vec4, hg0, hgd0]
      refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec4] <;> omega, ?_⟩
      rw [hveq]
      have hchk := cert_s2_2b_Fempty
      unfold chk_s2_2b_Fempty at hchk
      exact allN_true (allN_true hchk hgb) hgc)

private lemma case_s2_2b_E2F1 {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (M₀ M₁ M₂ : Finset P)
    (hM₂ : ∀ u, u ∈ M₂ ↔ u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁)
    {a b c d f : P} (hab : a ≠ b) (hcd : c ≠ d)
    (hM₀_eq : M₀ = {a, b}) (hM₁_eq : M₁ = {c, d})
    (hac : a < c) (had : a < d) (hnbc : ¬ b < c) (hnbd : ¬ b < d)
    (hcd_lt : 3 * ltCnt c d < (linExt P).card)
    (hbd_gt : 2 * (linExt P).card < 3 * ltCnt b d)
    (ha_min : ∀ y : P, ¬ y < a) (hb_min : ∀ y : P, ¬ y < b)
    (hc_lev1 : (∃ i, i < c) ∧ ∀ i, i < c → i ∈ M₀)
    (hd_lev1 : (∃ i, i < d) ∧ ∀ i, i < d → i ∈ M₀)
    (hac_ne : a ≠ c) (had_ne : a ≠ d) (hbc_ne : b ≠ c) (hbd_ne : b ≠ d)
    (hbc_inc : ¬ b ≤ c ∧ ¬ c ≤ b) (hbd_inc : ¬ b ≤ d ∧ ¬ d ≤ b) (hcd_inc : ¬ c ≤ d ∧ ¬ d ≤ c)
    (hc_inc : Set.ncard {y : P | ¬ c ≤ y ∧ ¬ y ≤ c} ≤ 6)
    (hd_inc : Set.ncard {y : P | ¬ d ≤ y ∧ ¬ y ≤ d} ≤ 6)
    (hM₂_anti : ∀ u₁ ∈ M₂, ∀ u₂ ∈ M₂, u₁ ≠ u₂ → ¬ u₁ ≤ u₂ ∧ ¬ u₂ ≤ u₁)
    (hM₂_base : ∀ u ∈ M₂, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ a < u ∧ (c < u ∨ d < u))
    (E F : Finset P)
    (hE_eq_def : E = M₂.filter fun u => d < u ∧ ¬ c < u)
    (hF_eq_def : F = M₂.filter fun u => c < u ∧ ¬ d < u)
    (hE_inc : ∀ e ∈ E, Set.ncard {y : P | ¬ e ≤ y ∧ ¬ y ≤ e} ≤ 6)
    (hF_inc : ∀ f ∈ F, Set.ncard {y : P | ¬ f ≤ y ∧ ¬ y ≤ f} ≤ 6)
    (habcd_rest : ∀ y : P, y ≠ a → y ≠ b → y ≠ c → y ≠ d → a < y ∧ (c < y ∨ d < y))
    (hb_lt_rest : ∀ y : P, y ≠ a → y ≠ b → y ≠ c → y ≠ d → b < y)
    (hz_ex : ∀ u ∈ M₂, b < u)
    (hE_ne : E.Nonempty) (hE1 : E.card ≠ 1)
    (hfF : f ∈ F) (hf2 : f ∈ M₂) (hcf : c < f) (hbf : b < f)
    (hfb : f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ a < f ∧ (c < f ∨ d < f))
    (hdf_inc : ¬ d ≤ f ∧ ¬ f ≤ d)
    (hdf_cov : ∀ y : P, y ≠ a → y ≠ b → y ≠ c → y ≠ d → y ≠ f → d < y ∨ f < y) : False := by
  have hE_mem : ∀ e ∈ E, e ∈ M₂ ∧ d < e ∧ ¬ c < e := fun e he => by
    rw [hE_eq_def] at he; exact mem_filter.mp he
  have hEge2 : 1 < E.card := by have : 0 < E.card := hE_ne.card_pos; omega
  obtain ⟨u₁, hu1E, u₂, hu2E, hu12⟩ := Finset.one_lt_card.mp hEge2
  obtain ⟨e₁, he1E, e₂, he2E, he12, he12_lt⟩ :
      ∃ e₁ ∈ E, ∃ e₂ ∈ E, e₁ ≠ e₂ ∧ 3 * ltCnt e₁ e₂ < (linExt P).card := by
    rcases noBal_wlog_lt hno hu12 with h | h
    · exact ⟨u₁, hu1E, u₂, hu2E, hu12, h⟩
    · exact ⟨u₂, hu2E, u₁, hu1E, hu12.symm, h⟩
  obtain ⟨he1_2, hde1, hnce1⟩ := hE_mem e₁ he1E
  obtain ⟨he2_2, hde2, hnce2⟩ := hE_mem e₂ he2E
  have hbe1 : b < e₁ := hz_ex e₁ he1_2
  have hbe2 : b < e₂ := hz_ex e₂ he2_2
  have hp1 := hM₂_base e₁ he1_2
  have hp2 := hM₂_base e₂ he2_2
  have he1f : e₁ ≠ f := fun h => hnce1 (h ▸ hcf)
  have he2f : e₂ ≠ f := fun h => hnce2 (h ▸ hcf)
  have he12_inc := hM₂_anti e₁ he1_2 e₂ he2_2 he12
  have he1f_inc := hM₂_anti e₁ he1_2 f hf2 he1f
  have he2f_inc := hM₂_anti e₂ he2_2 f hf2 he2f
  have hce1_inc : ¬ c ≤ e₁ ∧ ¬ e₁ ≤ c :=
    ⟨fun h => hnce1 (lt_of_le_of_ne h hp1.2.2.1.symm),
     fun h => ((hM₂ e₁).mp he1_2).1 (hc_lev1.2 e₁ (lt_of_le_of_ne h hp1.2.2.1))⟩
  have hce2_inc : ¬ c ≤ e₂ ∧ ¬ e₂ ≤ c :=
    ⟨fun h => hnce2 (lt_of_le_of_ne h hp2.2.2.1.symm),
     fun h => ((hM₂ e₂).mp he2_2).1 (hc_lev1.2 e₂ (lt_of_le_of_ne h hp2.2.2.1))⟩
  have hnd7 : ([a, b, c, d, e₁, e₂, f] : List P).Nodup := by
    simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd,
      hp1.1.symm, hp1.2.1.symm, hp1.2.2.1.symm, hp1.2.2.2.1.symm,
      hp2.1.symm, hp2.2.1.symm, hp2.2.2.1.symm, hp2.2.2.2.1.symm,
      hfb.1.symm, hfb.2.1.symm, hfb.2.2.1.symm, hfb.2.2.2.1.symm, he12, he1f, he2f]
  let m7 : Fin 7 ↪ P := embOfList [a, b, c, d, e₁, e₂, f] hnd7 rfl
  have hdown7 : ∀ t : Fin 7, ∀ y : P, y < m7 t → y ∈ Set.range m7 := by
    intro t y hy; rw [mem_range_embOfList]
    fin_cases t
    · exact absurd hy (ha_min y)
    · exact absurd hy (hb_min y)
    · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · have hy01 := ((hM₂ e₁).mp he1_2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
      rcases hy01 with h0 | h1
      · rcases mem_insert.mp h0 with rfl | h0'
        · simp
        · rw [mem_singleton.mp h0']; simp
      · rcases mem_insert.mp h1 with rfl | h1'
        · simp
        · rw [mem_singleton.mp h1']; simp
    · have hy01 := ((hM₂ e₂).mp he2_2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
      rcases hy01 with h0 | h1
      · rcases mem_insert.mp h0 with rfl | h0'
        · simp
        · rw [mem_singleton.mp h0']; simp
      · rcases mem_insert.mp h1 with rfl | h1'
        · simp
        · rw [mem_singleton.mp h1']; simp
    · have hy01 := ((hM₂ f).mp hf2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
      rcases hy01 with h0 | h1
      · rcases mem_insert.mp h0 with rfl | h0'
        · simp
        · rw [mem_singleton.mp h0']; simp
      · rcases mem_insert.mp h1 with rfl | h1'
        · simp
        · rw [mem_singleton.mp h1']; simp
  have hrel7 : ∀ i j : Fin 7, rel_s2_2b_E2F1 i j = true ↔ m7 i < m7 j := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (refine iff_of_true (by decide) ?_; first
          | exact hac | exact had | exact hbe1 | exact hbe2 | exact hbf | exact hde1 | exact hde2 | exact hcf
          | exact hp1.2.2.2.2.1 | exact hp2.2.2.2.2.1 | exact hfb.2.2.2.2.1)
      | (refine iff_of_false (by decide) ?_; first
          | exact lt_irrefl _ | exact ha_min _ | exact hb_min _ | exact hnbc | exact hnbd
          | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le
          | exact fun h => hce1_inc.1 h.le | exact fun h => hce1_inc.2 h.le
          | exact fun h => hce2_inc.1 h.le | exact fun h => hce2_inc.2 h.le
          | exact fun h => hdf_inc.1 h.le | exact fun h => hdf_inc.2 h.le
          | exact fun h => he12_inc.1 h.le | exact fun h => he12_inc.2 h.le
          | exact fun h => he1f_inc.1 h.le | exact fun h => he1f_inc.2 h.le
          | exact fun h => he2f_inc.1 h.le | exact fun h => he2f_inc.2 h.le
          | exact fun h => lt_asymm hde1 h | exact fun h => lt_asymm hde2 h | exact fun h => lt_asymm hcf h)
  have hrun7 : ∀ (terms : List (Fin 7 × Fin 7 × Bool × ℕ)),
      chk_s2_2b_E2F1 terms = true →
      ∀ g ∈ linExt (Rest m7),
        (∀ i, gapBound m7 g i ≤ 5) ∧ checkFarkasVec (prepFarkas rel_s2_2b_E2F1 terms) (gapBound m7 g) = true := by
    intro terms hchk g _
    have hrest : ∀ y : Rest m7,
        a < y.1 ∧ b < y.1 ∧ (c < y.1 ∨ d < y.1) ∧ (d < y.1 ∨ f < y.1) := by
      intro y
      have hnot : y.1 ∉ ([a, b, c, d, e₁, e₂, f] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd7 rfl _).mpr h)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
      have h1 := habcd_rest y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1
      exact ⟨h1.1, hb_lt_rest y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1, h1.2,
        hdf_cov y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2.2.2⟩
    have hg0 : gapBound m7 g 0 = 0 := gapBound_eq_zero_of_forall_lt m7 g 0 (fun y => (hrest y).1)
    have hg1 : gapBound m7 g 1 = 0 := gapBound_eq_zero_of_forall_lt m7 g 1 (fun y => (hrest y).2.1)
    have hgc : gapBound m7 g 2 + ({1, 3, 4, 5} : Finset (Fin 7)).card ≤ 6 := by
      refine gapBound_le_six_sub m7 hdown7 g 2 hc_inc {1, 3, 4, 5} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hbc_inc.2, hbc_inc.1⟩
      · exact hcd_inc
      · exact hce1_inc
      · exact hce2_inc
    have hgd : gapBound m7 g 3 + ({1, 2, 6} : Finset (Fin 7)).card ≤ 6 := by
      refine gapBound_le_six_sub m7 hdown7 g 3 hd_inc {1, 2, 6} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hbd_inc.2, hbd_inc.1⟩
      · exact ⟨hcd_inc.2, hcd_inc.1⟩
      · exact hdf_inc
    have hge1 : gapBound m7 g 4 + ({2, 5, 6} : Finset (Fin 7)).card ≤ 6 := by
      refine gapBound_le_six_sub m7 hdown7 g 4 (hE_inc e₁ he1E) {2, 5, 6} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hce1_inc.2, hce1_inc.1⟩
      · exact he12_inc
      · exact he1f_inc
    have hge2 : gapBound m7 g 5 + ({2, 4, 6} : Finset (Fin 7)).card ≤ 6 := by
      refine gapBound_le_six_sub m7 hdown7 g 5 (hE_inc e₂ he2E) {2, 4, 6} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hce2_inc.2, hce2_inc.1⟩
      · exact ⟨he12_inc.2, he12_inc.1⟩
      · exact he2f_inc
    have hgf : gapBound m7 g 6 + ({3, 4, 5} : Finset (Fin 7)).card ≤ 6 := by
      refine gapBound_le_six_sub m7 hdown7 g 6 (hF_inc f hfF) {3, 4, 5} (fun s hs => ?_)
      fin_cases s <;> simp at hs
      · exact ⟨hdf_inc.2, hdf_inc.1⟩
      · exact ⟨he1f_inc.2, he1f_inc.1⟩
      · exact ⟨he2f_inc.2, he2f_inc.1⟩
    have hmin_cd : gapBound m7 g 2 = 0 ∨ gapBound m7 g 3 = 0 := by
      obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m7 g {2, 3} (by simp) (fun y => by
        rcases (hrest y).2.2.1 with h | h
        · exact ⟨2, by simp, h⟩
        · exact ⟨3, by simp, h⟩)
      rcases mem_insert.mp ht with rfl | ht'
      · exact Or.inl ht0
      · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
    have hmin_df : gapBound m7 g 3 = 0 ∨ gapBound m7 g 6 = 0 := by
      obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m7 g {3, 6} (by simp) (fun y => by
        rcases (hrest y).2.2.2 with h | h
        · exact ⟨3, by simp, h⟩
        · exact ⟨6, by simp, h⟩)
      rcases mem_insert.mp ht with rfl | ht'
      · exact Or.inl ht0
      · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
    have hm26 : gapBound m7 g 2 ≤ gapBound m7 g 6 := gapBound_mono m7 g hcf.le
    have hm34 : gapBound m7 g 3 ≤ gapBound m7 g 4 := gapBound_mono m7 g hde1.le
    have hm35 : gapBound m7 g 3 ≤ gapBound m7 g 5 := gapBound_mono m7 g hde2.le
    have hc4 : ({1, 3, 4, 5} : Finset (Fin 7)).card = 4 := by decide
    have hc3a : ({1, 2, 6} : Finset (Fin 7)).card = 3 := by decide
    have hc3b : ({2, 5, 6} : Finset (Fin 7)).card = 3 := by decide
    have hc3c : ({2, 4, 6} : Finset (Fin 7)).card = 3 := by decide
    have hc3d : ({3, 4, 5} : Finset (Fin 7)).card = 3 := by decide
    have hveq : gapBound m7 g = vec7 0 0 (gapBound m7 g 2) (gapBound m7 g 3)
        (gapBound m7 g 4) (gapBound m7 g 5) (gapBound m7 g 6) := by
      funext i; fin_cases i <;> simp [vec7, hg0, hg1]
    refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec7] <;> omega, ?_⟩
    rw [hveq]; unfold chk_s2_2b_E2F1 at hchk
    have h1 := allN_true (allN_true (allN_true (allN_true (allN_true hchk
      (by omega : gapBound m7 g 2 < 3)) (by omega : gapBound m7 g 3 < 4))
      (by omega : gapBound m7 g 6 < 4)) (by omega : gapBound m7 g 4 < 4))
      (by omega : gapBound m7 g 5 < 4)
    rwa [if_pos (decide_eq_true ⟨hmin_cd, hm26, hmin_df, hm34, hm35⟩)] at h1
  have hce2_gt : 2 * (linExt P).card < 3 * ltCnt c e₂ := by
    rcases hno c e₂ with h | h
    · exact (farkas_contradiction m7 hdown7 rel_s2_2b_E2F1 hrel7 [(2, 5, false, 1)]
        (by decide) ⟨(2, 5, false, 1), by simp, by decide⟩
        (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact h)
        (hrun7 _ cert_s2_2b_E2F1_ce2_lo)).elim
    · exact h
  have he1f_gt : 2 * (linExt P).card < 3 * ltCnt e₁ f := by
    rcases hno e₁ f with h | h
    · exact (farkas_contradiction m7 hdown7 rel_s2_2b_E2F1 hrel7 [(2, 3, false, 1), (4, 6, false, 1)]
        (by decide) ⟨(2, 3, false, 1), by simp, by decide⟩
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact hcd_lt
            · exact h)
        (hrun7 _ cert_s2_2b_E2F1_e1f_lo)).elim
    · exact h
  exact farkas_contradiction m7 hdown7 rel_s2_2b_E2F1 hrel7
    [(1, 3, true, 55), (2, 3, false, 16), (4, 5, false, 9), (2, 5, true, 12), (4, 6, true, 7)]
    (by decide) ⟨(1, 3, true, 55), by simp, by decide⟩
    (by intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact hbd_gt
        · exact hcd_lt
        · exact he12_lt
        · exact hce2_gt
        · exact he1f_gt)
    (hrun7 _ cert_s2_2b_E2F1_comb)


private lemma case_s2_2b_allb {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (M₀ M₁ M₂ : Finset P)
    (hM₂ : ∀ u, u ∈ M₂ ↔ u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁)
    {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d)
    (hM₀_eq : M₀ = {a, b}) (hM₁_eq : M₁ = {c, d})
    (hac : a < c) (had : a < d) (hnbc : ¬ b < c) (hnbd : ¬ b < d)
    (hcd_lt : 3 * ltCnt c d < (linExt P).card)
    (hbd_gt : 2 * (linExt P).card < 3 * ltCnt b d)
    (ha_min : ∀ y : P, ¬ y < a) (hb_min : ∀ y : P, ¬ y < b)
    (hc_lev1 : (∃ i, i < c) ∧ ∀ i, i < c → i ∈ M₀)
    (hd_lev1 : (∃ i, i < d) ∧ ∀ i, i < d → i ∈ M₀)
    (hac_ne : a ≠ c) (had_ne : a ≠ d) (hbc_ne : b ≠ c) (hbd_ne : b ≠ d)
    (hbc_inc : ¬ b ≤ c ∧ ¬ c ≤ b) (hbd_inc : ¬ b ≤ d ∧ ¬ d ≤ b) (hcd_inc : ¬ c ≤ d ∧ ¬ d ≤ c)
    (hc_inc : Set.ncard {y : P | ¬ c ≤ y ∧ ¬ y ≤ c} ≤ 6)
    (hd_inc : Set.ncard {y : P | ¬ d ≤ y ∧ ¬ y ≤ d} ≤ 6)
    (hM₂_anti : ∀ u₁ ∈ M₂, ∀ u₂ ∈ M₂, u₁ ≠ u₂ → ¬ u₁ ≤ u₂ ∧ ¬ u₂ ≤ u₁)
    (hM₂_base : ∀ u ∈ M₂, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ a < u ∧ (c < u ∨ d < u))
    (hE_ne : (M₂.filter fun u => d < u ∧ ¬ c < u).Nonempty)
    (hF_ne : (M₂.filter fun u => c < u ∧ ¬ d < u).Nonempty)
    (hE_inc : ∀ e ∈ M₂.filter (fun u => d < u ∧ ¬ c < u), Set.ncard {y : P | ¬ e ≤ y ∧ ¬ y ≤ e} ≤ 6)
    (hF_inc : ∀ f ∈ M₂.filter (fun u => c < u ∧ ¬ d < u), Set.ncard {y : P | ¬ f ≤ y ∧ ¬ y ≤ f} ≤ 6)
    (habcd_rest : ∀ y : P, y ≠ a → y ≠ b → y ≠ c → y ≠ d → a < y ∧ (c < y ∨ d < y))
    (hz_ex : ∀ u ∈ M₂, b < u) : False := by
  let E := M₂.filter fun u => d < u ∧ ¬ c < u
  let F := M₂.filter fun u => c < u ∧ ¬ d < u
  have hb_lt_rest : ∀ y : P, y ≠ a → y ≠ b → y ≠ c → y ≠ d → b < y := by
    intro y hya hyb hyc hyd
    have hy0 : y ∉ M₀ := by rw [hM₀_eq]; simp [hya, hyb]
    have hy1 : y ∉ M₁ := by rw [hM₁_eq]; simp [hyc, hyd]
    obtain ⟨u, hu2, huy⟩ := exists_lev2_le M₀ M₁ M₂ hM₂ hy0 hy1
    exact lt_of_lt_of_le (hz_ex u hu2) huy
  by_cases hFge2 : 2 ≤ F.card
  · -- Subbranch 3a: |F| >= 2
    obtain ⟨f₁, hf1F, f₂, hf2F, hf12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
    obtain ⟨hf1_2, hcf1, hndf1⟩ := mem_filter.mp hf1F
    obtain ⟨hf2_2, hcf2, hndf2⟩ := mem_filter.mp hf2F
    have hbf1 : b < f₁ := hz_ex f₁ hf1_2
    have hbf2 : b < f₂ := hz_ex f₂ hf2_2
    have hp1 := hM₂_base f₁ hf1_2
    have hp2 := hM₂_base f₂ hf2_2
    have hf12_inc := hM₂_anti f₁ hf1_2 f₂ hf2_2 hf12
    have hdf1_inc : ¬ d ≤ f₁ ∧ ¬ f₁ ≤ d :=
      ⟨fun h => hndf1 (lt_of_le_of_ne h hp1.2.2.2.1.symm),
       fun h => ((hM₂ f₁).mp hf1_2).1 (hd_lev1.2 f₁ (lt_of_le_of_ne h hp1.2.2.2.1))⟩
    have hdf2_inc : ¬ d ≤ f₂ ∧ ¬ f₂ ≤ d :=
      ⟨fun h => hndf2 (lt_of_le_of_ne h hp2.2.2.2.1.symm),
       fun h => ((hM₂ f₂).mp hf2_2).1 (hd_lev1.2 f₂ (lt_of_le_of_ne h hp2.2.2.2.1))⟩
    have hnd6 : ([a, b, c, d, f₁, f₂] : List P).Nodup := by
      simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd,
        hp1.1.symm, hp1.2.1.symm, hp1.2.2.1.symm, hp1.2.2.2.1.symm,
        hp2.1.symm, hp2.2.1.symm, hp2.2.2.1.symm, hp2.2.2.2.1.symm, hf12]
    let m6 : Fin 6 ↪ P := embOfList [a, b, c, d, f₁, f₂] hnd6 rfl
    have hdown6 : ∀ t : Fin 6, ∀ y : P, y < m6 t → y ∈ Set.range m6 := by
      intro t y hy; rw [mem_range_embOfList]
      fin_cases t
      · exact absurd hy (ha_min y)
      · exact absurd hy (hb_min y)
      · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · have hy01 := ((hM₂ f₁).mp hf1_2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
        rcases hy01 with h0 | h1
        · rcases mem_insert.mp h0 with rfl | h0'
          · simp
          · rw [mem_singleton.mp h0']; simp
        · rcases mem_insert.mp h1 with rfl | h1'
          · simp
          · rw [mem_singleton.mp h1']; simp
      · have hy01 := ((hM₂ f₂).mp hf2_2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
        rcases hy01 with h0 | h1
        · rcases mem_insert.mp h0 with rfl | h0'
          · simp
          · rw [mem_singleton.mp h0']; simp
        · rcases mem_insert.mp h1 with rfl | h1'
          · simp
          · rw [mem_singleton.mp h1']; simp
    have hrel6 : ∀ i j : Fin 6, rel_s2_2b_Fge2 i j = true ↔ m6 i < m6 j := by
      intro i j
      fin_cases i <;> fin_cases j
      all_goals first
        | (refine iff_of_true (by decide) ?_; first
            | exact hac | exact had | exact hbf1 | exact hbf2 | exact hcf1 | exact hcf2
            | exact hp1.2.2.2.2.1 | exact hp2.2.2.2.2.1)
        | (refine iff_of_false (by decide) ?_; first
            | exact lt_irrefl _ | exact ha_min _ | exact hb_min _ | exact hnbc | exact hnbd
            | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le
            | exact fun h => hdf1_inc.1 h.le | exact fun h => hdf1_inc.2 h.le
            | exact fun h => hdf2_inc.1 h.le | exact fun h => hdf2_inc.2 h.le
            | exact fun h => hf12_inc.1 h.le | exact fun h => hf12_inc.2 h.le
            | exact fun h => lt_asymm hcf1 h | exact fun h => lt_asymm hcf2 h)
    exact farkas_contradiction m6 hdown6 rel_s2_2b_Fge2 hrel6 [(2, 3, false, 1)]
      (by decide) ⟨(2, 3, false, 1), by simp, by decide⟩
      (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hcd_lt)
      (fun g _ => by
        have hrest : ∀ y : Rest m6, a < y.1 ∧ b < y.1 ∧ (c < y.1 ∨ d < y.1) := by
          intro y
          have hnot : y.1 ∉ ([a, b, c, d, f₁, f₂] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd6 rfl _).mpr h)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
          have h1 := habcd_rest y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1
          exact ⟨h1.1, hb_lt_rest y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1, h1.2⟩
        have hg0 : gapBound m6 g 0 = 0 := gapBound_eq_zero_of_forall_lt m6 g 0 (fun y => (hrest y).1)
        have hg1 : gapBound m6 g 1 = 0 := gapBound_eq_zero_of_forall_lt m6 g 1 (fun y => (hrest y).2.1)
        have hgc : gapBound m6 g 2 + ({1, 3} : Finset (Fin 6)).card ≤ 6 := by
          refine gapBound_le_six_sub m6 hdown6 g 2 hc_inc {1, 3} (fun s hs => ?_)
          fin_cases s <;> simp at hs
          · exact ⟨hbc_inc.2, hbc_inc.1⟩
          · exact hcd_inc
        have hgd : gapBound m6 g 3 + ({1, 2, 4, 5} : Finset (Fin 6)).card ≤ 6 := by
          refine gapBound_le_six_sub m6 hdown6 g 3 hd_inc {1, 2, 4, 5} (fun s hs => ?_)
          fin_cases s <;> simp at hs
          · exact ⟨hbd_inc.2, hbd_inc.1⟩
          · exact ⟨hcd_inc.2, hcd_inc.1⟩
          · exact hdf1_inc
          · exact hdf2_inc
        have hgf1 : gapBound m6 g 4 + ({3, 5} : Finset (Fin 6)).card ≤ 6 := by
          refine gapBound_le_six_sub m6 hdown6 g 4 (hF_inc f₁ hf1F) {3, 5} (fun s hs => ?_)
          fin_cases s <;> simp at hs
          · exact ⟨hdf1_inc.2, hdf1_inc.1⟩
          · exact hf12_inc
        have hgf2 : gapBound m6 g 5 + ({3, 4} : Finset (Fin 6)).card ≤ 6 := by
          refine gapBound_le_six_sub m6 hdown6 g 5 (hF_inc f₂ hf2F) {3, 4} (fun s hs => ?_)
          fin_cases s <;> simp at hs
          · exact ⟨hdf2_inc.2, hdf2_inc.1⟩
          · exact ⟨hf12_inc.2, hf12_inc.1⟩
        have hmin : gapBound m6 g 2 = 0 ∨ gapBound m6 g 3 = 0 := by
          obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m6 g {2, 3} (by simp) (fun y => by
            rcases (hrest y).2.2 with h | h
            · exact ⟨2, by simp, h⟩
            · exact ⟨3, by simp, h⟩)
          rcases mem_insert.mp ht with rfl | ht'
          · exact Or.inl ht0
          · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
        have hm24 : gapBound m6 g 2 ≤ gapBound m6 g 4 := gapBound_mono m6 g hcf1.le
        have hm25 : gapBound m6 g 2 ≤ gapBound m6 g 5 := gapBound_mono m6 g hcf2.le
        have hc2a : ({1, 3} : Finset (Fin 6)).card = 2 := by decide
        have hc4 : ({1, 2, 4, 5} : Finset (Fin 6)).card = 4 := by decide
        have hc2b : ({3, 5} : Finset (Fin 6)).card = 2 := by decide
        have hc2c : ({3, 4} : Finset (Fin 6)).card = 2 := by decide
        have hveq : gapBound m6 g = vec6 0 0 (gapBound m6 g 2) (gapBound m6 g 3)
            (gapBound m6 g 4) (gapBound m6 g 5) := by
          funext i; fin_cases i <;> simp [vec6, hg0, hg1]
        refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec6] <;> omega, ?_⟩
        rw [hveq]
        have hchk := cert_s2_2b_Fge2
        unfold chk_s2_2b_Fge2 at hchk
        have h1 := allN_true (allN_true (allN_true (allN_true hchk
          (by omega : gapBound m6 g 2 < 5)) (by omega : gapBound m6 g 3 < 3))
          (by omega : gapBound m6 g 4 < 5)) (by omega : gapBound m6 g 5 < 5)
        rwa [if_pos (decide_eq_true ⟨hmin, hm24, hm25⟩)] at h1)
  · -- Subbranch 3b: |F| = 1 (F = {f})
    have hF1 : F.card = 1 := by have : 0 < F.card := hF_ne.card_pos; omega
    obtain ⟨f, hF_eq⟩ := Finset.card_eq_one.mp hF1
    have hfF : f ∈ F := by rw [hF_eq]; simp
    obtain ⟨hf2, hcf, hndf⟩ := mem_filter.mp hfF
    have hbf : b < f := hz_ex f hf2
    have hfb := hM₂_base f hf2
    have hdf_inc : ¬ d ≤ f ∧ ¬ f ≤ d :=
      ⟨fun h => hndf (lt_of_le_of_ne h hfb.2.2.2.1.symm),
       fun h => ((hM₂ f).mp hf2).1 (hd_lev1.2 f (lt_of_le_of_ne h hfb.2.2.2.1))⟩
    have hdf_cov : ∀ y : P, y ≠ a → y ≠ b → y ≠ c → y ≠ d → y ≠ f → d < y ∨ f < y := by
      intro y hya hyb hyc hyd hyf
      have hy0 : y ∉ M₀ := by rw [hM₀_eq]; simp [hya, hyb]
      have hy1 : y ∉ M₁ := by rw [hM₁_eq]; simp [hyc, hyd]
      obtain ⟨u, hu2, huy⟩ := exists_lev2_le M₀ M₁ M₂ hM₂ hy0 hy1
      by_cases hdu : d < u
      · exact Or.inl (lt_of_lt_of_le hdu huy)
      · have hcu : c < u := ((hM₂_base u hu2).2.2.2.2.2).resolve_right hdu
        have huF : u ∈ F := mem_filter.mpr ⟨hu2, hcu, hdu⟩
        rw [hF_eq, mem_singleton] at huF
        subst huF
        exact Or.inr (lt_of_le_of_ne huy hyf.symm)
    by_cases hE1 : E.card = 1
    · -- |E| = 1, |F| = 1
      obtain ⟨e, hE_eq⟩ := Finset.card_eq_one.mp hE1
      have heE : e ∈ E := by rw [hE_eq]; simp
      obtain ⟨he2, hde, hnce⟩ := mem_filter.mp heE
      have hbe : b < e := hz_ex e he2
      have heb := hM₂_base e he2
      have hef : e ≠ f := fun h => hnce (h ▸ hcf)
      have hef_inc := hM₂_anti e he2 f hf2 hef
      have hce_inc : ¬ c ≤ e ∧ ¬ e ≤ c :=
        ⟨fun h => hnce (lt_of_le_of_ne h heb.2.2.1.symm),
         fun h => ((hM₂ e).mp he2).1 (hc_lev1.2 e (lt_of_le_of_ne h heb.2.2.1))⟩
      have hce_cov : ∀ y : P, y ≠ a → y ≠ b → y ≠ c → y ≠ d → y ≠ e → c < y ∨ e < y := by
        intro y hya hyb hyc hyd hye
        have hy0 : y ∉ M₀ := by rw [hM₀_eq]; simp [hya, hyb]
        have hy1 : y ∉ M₁ := by rw [hM₁_eq]; simp [hyc, hyd]
        obtain ⟨u, hu2, huy⟩ := exists_lev2_le M₀ M₁ M₂ hM₂ hy0 hy1
        by_cases hcu : c < u
        · exact Or.inl (lt_of_lt_of_le hcu huy)
        · have hdu : d < u := ((hM₂_base u hu2).2.2.2.2.2).resolve_left hcu
          have huE : u ∈ E := mem_filter.mpr ⟨hu2, hdu, hcu⟩
          rw [hE_eq, mem_singleton] at huE
          subst huE
          exact Or.inr (lt_of_le_of_ne huy hye.symm)
      have hnd6 : ([a, b, c, d, e, f] : List P).Nodup := by
        simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd,
          heb.1.symm, heb.2.1.symm, heb.2.2.1.symm, heb.2.2.2.1.symm,
          hfb.1.symm, hfb.2.1.symm, hfb.2.2.1.symm, hfb.2.2.2.1.symm, hef]
      let m6 : Fin 6 ↪ P := embOfList [a, b, c, d, e, f] hnd6 rfl
      have hdown6 : ∀ t : Fin 6, ∀ y : P, y < m6 t → y ∈ Set.range m6 := by
        intro t y hy; rw [mem_range_embOfList]
        fin_cases t
        · exact absurd hy (ha_min y)
        · exact absurd hy (hb_min y)
        · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
        · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
        · have hy01 := ((hM₂ e).mp he2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
          rcases hy01 with h0 | h1
          · rcases mem_insert.mp h0 with rfl | h0'
            · simp
            · rw [mem_singleton.mp h0']; simp
          · rcases mem_insert.mp h1 with rfl | h1'
            · simp
            · rw [mem_singleton.mp h1']; simp
        · have hy01 := ((hM₂ f).mp hf2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
          rcases hy01 with h0 | h1
          · rcases mem_insert.mp h0 with rfl | h0'
            · simp
            · rw [mem_singleton.mp h0']; simp
          · rcases mem_insert.mp h1 with rfl | h1'
            · simp
            · rw [mem_singleton.mp h1']; simp
      have hrel6 : ∀ i j : Fin 6, rel_s2_2b_E1F1 i j = true ↔ m6 i < m6 j := by
        intro i j
        fin_cases i <;> fin_cases j
        all_goals first
          | (refine iff_of_true (by decide) ?_; first
              | exact hac | exact had | exact hde | exact heb.2.2.2.2.1 | exact hcf | exact hfb.2.2.2.2.1
              | exact hbe | exact hbf)
          | (refine iff_of_false (by decide) ?_; first
              | exact lt_irrefl _ | exact ha_min _ | exact hb_min _ | exact hnbc | exact hnbd
              | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le
              | exact fun h => hce_inc.1 h.le | exact fun h => hce_inc.2 h.le
              | exact fun h => hdf_inc.1 h.le | exact fun h => hdf_inc.2 h.le
              | exact fun h => hef_inc.1 h.le | exact fun h => hef_inc.2 h.le
              | exact fun h => lt_asymm hde h | exact fun h => lt_asymm hcf h)
      have hrun : ∀ (terms : List (Fin 6 × Fin 6 × Bool × ℕ)),
          chk_s2_2b_E1F1 terms = true →
          ∀ g ∈ linExt (Rest m6),
            (∀ i, gapBound m6 g i ≤ 5) ∧ checkFarkasVec (prepFarkas rel_s2_2b_E1F1 terms) (gapBound m6 g) = true := by
        intro terms hchk g _
        have hrest : ∀ y : Rest m6,
            a < y.1 ∧ b < y.1 ∧ (c < y.1 ∨ d < y.1) ∧ (c < y.1 ∨ e < y.1) ∧ (d < y.1 ∨ f < y.1) := by
          intro y
          have hnot : y.1 ∉ ([a, b, c, d, e, f] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd6 rfl _).mpr h)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
          have h1 := habcd_rest y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1
          exact ⟨h1.1, hb_lt_rest y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1, h1.2,
            hce_cov y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2.1,
            hdf_cov y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2.2⟩
        have hg0 : gapBound m6 g 0 = 0 := gapBound_eq_zero_of_forall_lt m6 g 0 (fun y => (hrest y).1)
        have hg1 : gapBound m6 g 1 = 0 := gapBound_eq_zero_of_forall_lt m6 g 1 (fun y => (hrest y).2.1)
        have hgc : gapBound m6 g 2 + ({1, 3, 4} : Finset (Fin 6)).card ≤ 6 := by
          refine gapBound_le_six_sub m6 hdown6 g 2 hc_inc {1, 3, 4} (fun s hs => ?_)
          fin_cases s <;> simp at hs
          · exact ⟨hbc_inc.2, hbc_inc.1⟩
          · exact hcd_inc
          · exact hce_inc
        have hgd : gapBound m6 g 3 + ({1, 2, 5} : Finset (Fin 6)).card ≤ 6 := by
          refine gapBound_le_six_sub m6 hdown6 g 3 hd_inc {1, 2, 5} (fun s hs => ?_)
          fin_cases s <;> simp at hs
          · exact ⟨hbd_inc.2, hbd_inc.1⟩
          · exact ⟨hcd_inc.2, hcd_inc.1⟩
          · exact hdf_inc
        have hge : gapBound m6 g 4 + ({2, 5} : Finset (Fin 6)).card ≤ 6 := by
          refine gapBound_le_six_sub m6 hdown6 g 4 (hE_inc e heE) {2, 5} (fun s hs => ?_)
          fin_cases s <;> simp at hs
          · exact ⟨hce_inc.2, hce_inc.1⟩
          · exact hef_inc
        have hgf : gapBound m6 g 5 + ({3, 4} : Finset (Fin 6)).card ≤ 6 := by
          refine gapBound_le_six_sub m6 hdown6 g 5 (hF_inc f hfF) {3, 4} (fun s hs => ?_)
          fin_cases s <;> simp at hs
          · exact ⟨hdf_inc.2, hdf_inc.1⟩
          · exact ⟨hef_inc.2, hef_inc.1⟩
        have hmin_cd : gapBound m6 g 2 = 0 ∨ gapBound m6 g 3 = 0 := by
          obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m6 g {2, 3} (by simp) (fun y => by
            rcases (hrest y).2.2.1 with h | h
            · exact ⟨2, by simp, h⟩
            · exact ⟨3, by simp, h⟩)
          rcases mem_insert.mp ht with rfl | ht'
          · exact Or.inl ht0
          · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
        have hmin_ce : gapBound m6 g 2 = 0 ∨ gapBound m6 g 4 = 0 := by
          obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m6 g {2, 4} (by simp) (fun y => by
            rcases (hrest y).2.2.2.1 with h | h
            · exact ⟨2, by simp, h⟩
            · exact ⟨4, by simp, h⟩)
          rcases mem_insert.mp ht with rfl | ht'
          · exact Or.inl ht0
          · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
        have hmin_df : gapBound m6 g 3 = 0 ∨ gapBound m6 g 5 = 0 := by
          obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m6 g {3, 5} (by simp) (fun y => by
            rcases (hrest y).2.2.2.2 with h | h
            · exact ⟨3, by simp, h⟩
            · exact ⟨5, by simp, h⟩)
          rcases mem_insert.mp ht with rfl | ht'
          · exact Or.inl ht0
          · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
        have hm34 : gapBound m6 g 3 ≤ gapBound m6 g 4 := gapBound_mono m6 g hde.le
        have hm25 : gapBound m6 g 2 ≤ gapBound m6 g 5 := gapBound_mono m6 g hcf.le
        have hc3a : ({1, 3, 4} : Finset (Fin 6)).card = 3 := by decide
        have hc3b : ({1, 2, 5} : Finset (Fin 6)).card = 3 := by decide
        have hc2a : ({2, 5} : Finset (Fin 6)).card = 2 := by decide
        have hc2b : ({3, 4} : Finset (Fin 6)).card = 2 := by decide
        have hveq : gapBound m6 g = vec6 0 0 (gapBound m6 g 2) (gapBound m6 g 3)
            (gapBound m6 g 4) (gapBound m6 g 5) := by
          funext i; fin_cases i <;> simp [vec6, hg0, hg1]
        refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec6] <;> omega, ?_⟩
        rw [hveq]; unfold chk_s2_2b_E1F1 at hchk
        have h1 := allN_true (allN_true (allN_true (allN_true hchk
          (by omega : gapBound m6 g 2 < 4)) (by omega : gapBound m6 g 3 < 4))
          (by omega : gapBound m6 g 4 < 5)) (by omega : gapBound m6 g 5 < 5)
        rwa [if_pos (decide_eq_true ⟨hmin_cd, hm34, hmin_ce, hm25, hmin_df⟩)] at h1
      rcases hno c e with hce_lt | hce_gt
      · exact farkas_contradiction m6 hdown6 rel_s2_2b_E1F1 hrel6 [(2, 4, false, 1)]
          (by decide) ⟨(2, 4, false, 1), by simp, by decide⟩
          (by intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hce_lt)
          (hrun _ cert_s2_2b_E1F1_ce_lo)
      · exact farkas_contradiction m6 hdown6 rel_s2_2b_E1F1 hrel6 [(2, 3, false, 2), (2, 4, true, 1)]
          (by decide) ⟨(2, 3, false, 2), by simp, by decide⟩
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl
              · exact hcd_lt
              · exact hce_gt)
          (hrun _ cert_s2_2b_E1F1_comb)
    · exact case_s2_2b_E2F1 hno M₀ M₁ M₂ hM₂ hab hcd hM₀_eq hM₁_eq hac had hnbc hnbd hcd_lt hbd_gt
        ha_min hb_min hc_lev1 hd_lev1 hac_ne had_ne hbc_ne hbd_ne hbc_inc hbd_inc hcd_inc hc_inc hd_inc
        hM₂_anti hM₂_base E F rfl rfl hE_inc hF_inc habcd_rest hb_lt_rest hz_ex hE_ne hE1
        hfF hf2 hcf hbf hfb hdf_inc hdf_cov

private lemma case_s2_2b {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (hcap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M₀ M₁ M₂ : Finset P)
    (hM₀ : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m)
    (hM₁ : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀)
    (hM₂ : ∀ u, u ∈ M₂ ↔ u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁)
    {a b c₀ d₀ : P} (hab : a ≠ b) (hcd₀ : c₀ ≠ d₀)
    (hM₀_eq : M₀ = {a, b}) (hM₁_eq₀ : M₁ = {c₀, d₀})
    (hac₀ : a < c₀) (had₀ : a < d₀) (hnbc₀ : ¬ b < c₀) (hnbd₀ : ¬ b < d₀) : False := by
  -- WLOG swap c₀ <-> d₀ so 3 * ltCnt c d < (linExt P).card
  obtain ⟨c, d, hcd, hM₁_eq, hac, had, hnbc, hnbd, hcd_lt⟩ :
      ∃ c d : P, c ≠ d ∧ M₁ = {c, d} ∧ a < c ∧ a < d ∧ ¬ b < c ∧ ¬ b < d ∧
        3 * ltCnt c d < (linExt P).card := by
    rcases noBal_wlog_lt hno hcd₀ with h | h
    · exact ⟨c₀, d₀, hcd₀, hM₁_eq₀, hac₀, had₀, hnbc₀, hnbd₀, h⟩
    · exact ⟨d₀, c₀, hcd₀.symm, by rw [hM₁_eq₀]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm, had₀, hac₀, hnbd₀, hnbc₀, h⟩
  obtain ⟨hbc_gt, hF_ne⟩ := case_s2_2b_force hno hcap M₀ M₁ M₂ hM₀ hM₁ hM₂ hab hcd hM₀_eq hM₁_eq hac had hnbc hnbd
  obtain ⟨hbd_gt, hE_ne⟩ := case_s2_2b_force hno hcap M₀ M₁ M₂ hM₀ hM₁ hM₂ hab hcd.symm hM₀_eq
    (by rw [hM₁_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm) had hac hnbd hnbc
  let E := M₂.filter fun u => d < u ∧ ¬ c < u
  let F := M₂.filter fun u => c < u ∧ ¬ d < u
  have ha_min : ∀ y : P, ¬ y < a := (hM₀ a).mp (by rw [hM₀_eq]; simp)
  have hb_min : ∀ y : P, ¬ y < b := (hM₀ b).mp (by rw [hM₀_eq]; simp)
  have hc_lev1 := (hM₁ c).mp (by rw [hM₁_eq]; simp)
  have hd_lev1 := (hM₁ d).mp (by rw [hM₁_eq]; simp)
  have hac_ne : a ≠ c := ne_of_lt hac
  have had_ne : a ≠ d := ne_of_lt had
  have hbc_ne : b ≠ c := by intro h; subst h; exact hb_min a hac
  have hbd_ne : b ≠ d := by intro h; subst h; exact hb_min a had
  have hab_inc : ¬ a ≤ b ∧ ¬ b ≤ a :=
    ⟨fun h => hb_min a (lt_of_le_of_ne h hab), fun h => ha_min b (lt_of_le_of_ne h hab.symm)⟩
  have hbc_inc : ¬ b ≤ c ∧ ¬ c ≤ b :=
    ⟨fun h => hnbc (lt_of_le_of_ne h hbc_ne), fun h => hb_min c (lt_of_le_of_ne h hbc_ne.symm)⟩
  have hbd_inc : ¬ b ≤ d ∧ ¬ d ≤ b :=
    ⟨fun h => hnbd (lt_of_le_of_ne h hbd_ne), fun h => hb_min d (lt_of_le_of_ne h hbd_ne.symm)⟩
  have hcd_inc : ¬ c ≤ d ∧ ¬ d ≤ c := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hM₀ c).mp (hd_lev1.2 c (lt_of_le_of_ne h hcd)) a hac
    · exact (hM₀ d).mp (hc_lev1.2 d (lt_of_le_of_ne h hcd.symm)) a had
  have hM₀_c : M₀.card ≤ 3 := by rw [hM₀_eq]; have := card_insert_le a {b}; simp at this; omega
  have hb_inc : Set.ncard {y : P | ¬ b ≤ y ∧ ¬ y ≤ b} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap ∅ (by simp) (fun y hy => absurd hy (hb_min y))
  have hc_inc : Set.ncard {y : P | ¬ c ≤ y ∧ ¬ y ≤ c} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap M₀ hM₀_c (fun y hy => hc_lev1.2 y hy)
  have hd_inc : Set.ncard {y : P | ¬ d ≤ y ∧ ¬ y ≤ d} ≤ 6 :=
    incomp_le_six_of_Iio_sub hcap M₀ hM₀_c (fun y hy => hd_lev1.2 y hy)
  have hM₂_anti : ∀ u₁ ∈ M₂, ∀ u₂ ∈ M₂, u₁ ≠ u₂ → ¬ u₁ ≤ u₂ ∧ ¬ u₂ ≤ u₁ := by
    intro u₁ hu₁ u₂ hu₂ hne
    constructor
    · intro hle; have h01 := ((hM₂ u₂).mp hu₂).2.2 u₁ (lt_of_le_of_ne hle hne)
      rw [mem_union] at h01; rcases h01 with h0 | h1
      · exact ((hM₂ u₁).mp hu₁).1 h0
      · exact ((hM₂ u₁).mp hu₁).2.1 h1
    · intro hle; have h01 := ((hM₂ u₁).mp hu₁).2.2 u₂ (lt_of_le_of_ne hle hne.symm)
      rw [mem_union] at h01; rcases h01 with h0 | h1
      · exact ((hM₂ u₂).mp hu₂).1 h0
      · exact ((hM₂ u₂).mp hu₂).2.1 h1
  have hM₂_base : ∀ u ∈ M₂, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ a < u ∧ (c < u ∨ d < u) := by
    intro u hu
    obtain ⟨hu0, hu1, _⟩ := (hM₂ u).mp hu
    have hua : u ≠ a := fun h => hu0 (by rw [h, hM₀_eq]; simp)
    have hub : u ≠ b := fun h => hu0 (by rw [h, hM₀_eq]; simp)
    have huc : u ≠ c := fun h => hu1 (by rw [h, hM₁_eq]; simp)
    have hud : u ≠ d := fun h => hu1 (by rw [h, hM₁_eq]; simp)
    obtain ⟨t, ht1, htu⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hu0
    rw [hM₁_eq, mem_insert, mem_singleton] at ht1
    rcases ht1 with rfl | rfl
    · exact ⟨hua, hub, huc, hud, lt_of_lt_of_le hac htu, Or.inl (lt_of_le_of_ne htu huc.symm)⟩
    · exact ⟨hua, hub, huc, hud, lt_of_lt_of_le had htu, Or.inr (lt_of_le_of_ne htu hud.symm)⟩
  have hE_inc : ∀ e ∈ E, Set.ncard {y : P | ¬ e ≤ y ∧ ¬ y ≤ e} ≤ 6 := by
    intro e he
    obtain ⟨he2, _, hnce⟩ := mem_filter.mp he
    refine incomp_le_six_of_Iio_sub hcap ({a, b, d} : Finset P) ?_ (fun y hy => ?_)
    · have := card_insert_le a ({b, d} : Finset P); have := card_insert_le b ({d} : Finset P); simp at *; omega
    · have hy01 := ((hM₂ e).mp he2).2.2 y hy
      rw [mem_union, hM₀_eq, hM₁_eq] at hy01
      rcases hy01 with h0 | h1
      · rcases mem_insert.mp h0 with rfl | h0'
        · simp
        · rw [mem_singleton.mp h0']; simp
      · rcases mem_insert.mp h1 with rfl | h1'
        · exact absurd hy hnce
        · rw [mem_singleton.mp h1']; simp
  have hF_inc : ∀ f ∈ F, Set.ncard {y : P | ¬ f ≤ y ∧ ¬ y ≤ f} ≤ 6 := by
    intro f hf
    obtain ⟨hf2, _, hndf⟩ := mem_filter.mp hf
    refine incomp_le_six_of_Iio_sub hcap ({a, b, c} : Finset P) ?_ (fun y hy => ?_)
    · have := card_insert_le a ({b, c} : Finset P); have := card_insert_le b ({c} : Finset P); simp at *; omega
    · have hy01 := ((hM₂ f).mp hf2).2.2 y hy
      rw [mem_union, hM₀_eq, hM₁_eq] at hy01
      rcases hy01 with h0 | h1
      · rcases mem_insert.mp h0 with rfl | h0'
        · simp
        · rw [mem_singleton.mp h0']; simp
      · rcases mem_insert.mp h1 with rfl | h1'
        · simp
        · rw [mem_singleton.mp h1'] at hy; exact absurd hy hndf
  -- Helper: any y outside D >= {a, b, c, d} has a < y and (c < y ∨ d < y)
  have habcd_rest : ∀ y : P, y ≠ a → y ≠ b → y ≠ c → y ≠ d → a < y ∧ (c < y ∨ d < y) := by
    intro y hya hyb hyc hyd
    have hy0 : y ∉ M₀ := by rw [hM₀_eq]; simp [hya, hyb]
    obtain ⟨t, ht1, hty⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hy0
    rw [hM₁_eq, mem_insert, mem_singleton] at ht1
    rcases ht1 with rfl | rfl
    · exact ⟨lt_of_lt_of_le hac hty, Or.inl (lt_of_le_of_ne hty hyc.symm)⟩
    · exact ⟨lt_of_lt_of_le had hty, Or.inr (lt_of_le_of_ne hty hyd.symm)⟩
  -- Branch 1: exists e ∈ E with ¬ b < e, or exists f ∈ F with ¬ b < f
  by_cases hnotb : (∃ e ∈ E, ¬ b < e) ∨ (∃ f ∈ F, ¬ b < f)
  · obtain ⟨e, heE, f, hfF, hne_both⟩ : ∃ e ∈ E, ∃ f ∈ F, ¬ (b < e ∧ b < f) := by
      rcases hnotb with ⟨e, heE, hnbe⟩ | ⟨f, hfF, hnbf⟩
      · obtain ⟨f, hfF⟩ := hF_ne; exact ⟨e, heE, f, hfF, fun h => hnbe h.1⟩
      · obtain ⟨e, heE⟩ := hE_ne; exact ⟨e, heE, f, hfF, fun h => hnbf h.2⟩
    obtain ⟨he2, hde, hnce⟩ := mem_filter.mp heE
    obtain ⟨hf2, hcf, hndf⟩ := mem_filter.mp hfF
    have heb := hM₂_base e he2
    have hfb := hM₂_base f hf2
    have hef : e ≠ f := fun h => hnce (h ▸ hcf)
    have hef_inc := hM₂_anti e he2 f hf2 hef
    have hce_inc : ¬ c ≤ e ∧ ¬ e ≤ c :=
      ⟨fun h => hnce (lt_of_le_of_ne h heb.2.2.1.symm),
       fun h => ((hM₂ e).mp he2).1 (hc_lev1.2 e (lt_of_le_of_ne h heb.2.2.1))⟩
    have hdf_inc : ¬ d ≤ f ∧ ¬ f ≤ d :=
      ⟨fun h => hndf (lt_of_le_of_ne h hfb.2.2.2.1.symm),
       fun h => ((hM₂ f).mp hf2).1 (hd_lev1.2 f (lt_of_le_of_ne h hfb.2.2.2.1))⟩
    have hnd6 : ([a, b, c, d, e, f] : List P).Nodup := by
      simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd,
        heb.1.symm, heb.2.1.symm, heb.2.2.1.symm, heb.2.2.2.1.symm,
        hfb.1.symm, hfb.2.1.symm, hfb.2.2.1.symm, hfb.2.2.2.1.symm, hef]
    let m6 : Fin 6 ↪ P := embOfList [a, b, c, d, e, f] hnd6 rfl
    have hdown6 : ∀ t : Fin 6, ∀ y : P, y < m6 t → y ∈ Set.range m6 := by
      intro t y hy; rw [mem_range_embOfList]
      fin_cases t
      · exact absurd hy (ha_min y)
      · exact absurd hy (hb_min y)
      · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · have hy01 := ((hM₂ e).mp he2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
        rcases hy01 with h0 | h1
        · rcases mem_insert.mp h0 with rfl | h0'
          · simp
          · rw [mem_singleton.mp h0']; simp
        · rcases mem_insert.mp h1 with rfl | h1'
          · simp
          · rw [mem_singleton.mp h1']; simp
      · have hy01 := ((hM₂ f).mp hf2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
        rcases hy01 with h0 | h1
        · rcases mem_insert.mp h0 with rfl | h0'
          · simp
          · rw [mem_singleton.mp h0']; simp
        · rcases mem_insert.mp h1 with rfl | h1'
          · simp
          · rw [mem_singleton.mp h1']; simp
    have hcommon6 : ∀ g ∈ linExt (Rest m6),
        gapBound m6 g 0 = 0 ∧ gapBound m6 g 2 < 4 ∧ gapBound m6 g 3 < 4 ∧
        (gapBound m6 g 2 = 0 ∨ gapBound m6 g 3 = 0) ∧
        gapBound m6 g 3 ≤ gapBound m6 g 4 ∧ gapBound m6 g 2 ≤ gapBound m6 g 5 := by
      intro g _
      have hrest : ∀ y : Rest m6, a < y.1 ∧ (c < y.1 ∨ d < y.1) := by
        intro y
        have hnot : y.1 ∉ ([a, b, c, d, e, f] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd6 rfl _).mpr h)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        exact habcd_rest y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1
      have hg0 : gapBound m6 g 0 = 0 := gapBound_eq_zero_of_forall_lt m6 g 0 (fun y => (hrest y).1)
      have hgc : gapBound m6 g 2 + ({1, 3, 4} : Finset (Fin 6)).card ≤ 6 := by
        refine gapBound_le_six_sub m6 hdown6 g 2 hc_inc {1, 3, 4} (fun s hs => ?_)
        fin_cases s <;> simp at hs
        · exact ⟨hbc_inc.2, hbc_inc.1⟩
        · exact hcd_inc
        · exact hce_inc
      have hgd : gapBound m6 g 3 + ({1, 2, 5} : Finset (Fin 6)).card ≤ 6 := by
        refine gapBound_le_six_sub m6 hdown6 g 3 hd_inc {1, 2, 5} (fun s hs => ?_)
        fin_cases s <;> simp at hs
        · exact ⟨hbd_inc.2, hbd_inc.1⟩
        · exact ⟨hcd_inc.2, hcd_inc.1⟩
        · exact hdf_inc
      have hmin_cd : gapBound m6 g 2 = 0 ∨ gapBound m6 g 3 = 0 := by
        obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m6 g {2, 3} (by simp) (fun y => by
          rcases (hrest y).2 with h | h
          · exact ⟨2, by simp, h⟩
          · exact ⟨3, by simp, h⟩)
        rcases mem_insert.mp ht with rfl | ht'
        · exact Or.inl ht0
        · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
      have hc134 : ({1, 3, 4} : Finset (Fin 6)).card = 3 := by decide
      have hc125 : ({1, 2, 5} : Finset (Fin 6)).card = 3 := by decide
      exact ⟨hg0, by omega, by omega, hmin_cd, gapBound_mono m6 g hde.le, gapBound_mono m6 g hcf.le⟩
    by_cases hbe : b < e
    · have hnbf : ¬ b < f := fun h => hne_both ⟨hbe, h⟩
      have hbf_inc : ¬ b ≤ f ∧ ¬ f ≤ b :=
        ⟨fun h => hnbf (lt_of_le_of_ne h hfb.2.1.symm), fun h => hb_min f (lt_of_le_of_ne h hfb.2.1)⟩
      have hrel : ∀ i j : Fin 6, rel_s2_2b_ef_TF i j = true ↔ m6 i < m6 j := by
        intro i j
        fin_cases i <;> fin_cases j
        all_goals first
          | (refine iff_of_true (by decide) ?_; first
              | exact hac | exact had | exact hde | exact heb.2.2.2.2.1 | exact hcf | exact hfb.2.2.2.2.1 | exact hbe)
          | (refine iff_of_false (by decide) ?_; first
              | exact lt_irrefl _ | exact ha_min _ | exact hb_min _ | exact hnbc | exact hnbd | exact hnbf
              | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le
              | exact fun h => hce_inc.1 h.le | exact fun h => hce_inc.2 h.le
              | exact fun h => hdf_inc.1 h.le | exact fun h => hdf_inc.2 h.le
              | exact fun h => hef_inc.1 h.le | exact fun h => hef_inc.2 h.le
              | exact fun h => lt_asymm hde h | exact fun h => lt_asymm hcf h)
      exact farkas_contradiction m6 hdown6 rel_s2_2b_ef_TF hrel [(1, 3, true, 1), (2, 3, false, 1)]
        (by decide) ⟨(1, 3, true, 1), by simp, by decide⟩
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact hbd_gt
            · exact hcd_lt)
        (fun g hg => by
          obtain ⟨hg0, hgc, hgd, hmin, hm34, hm25⟩ := hcommon6 g hg
          have hgb : gapBound m6 g 1 + ({0, 2, 3, 5} : Finset (Fin 6)).card ≤ 6 := by
            refine gapBound_le_six_sub m6 hdown6 g 1 hb_inc {0, 2, 3, 5} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hab_inc.2, hab_inc.1⟩
            · exact hbc_inc
            · exact hbd_inc
            · exact hbf_inc
          have hge : gapBound m6 g 4 + ({2, 5} : Finset (Fin 6)).card ≤ 6 := by
            refine gapBound_le_six_sub m6 hdown6 g 4 (hE_inc e heE) {2, 5} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hce_inc.2, hce_inc.1⟩
            · exact hef_inc
          have hgf : gapBound m6 g 5 + ({1, 3, 4} : Finset (Fin 6)).card ≤ 6 := by
            refine gapBound_le_six_sub m6 hdown6 g 5 (hF_inc f hfF) {1, 3, 4} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hbf_inc.2, hbf_inc.1⟩
            · exact ⟨hdf_inc.2, hdf_inc.1⟩
            · exact ⟨hef_inc.2, hef_inc.1⟩
          have hm14 : gapBound m6 g 1 ≤ gapBound m6 g 4 := gapBound_mono m6 g hbe.le
          have hc4 : ({0, 2, 3, 5} : Finset (Fin 6)).card = 4 := by decide
          have hc2 : ({2, 5} : Finset (Fin 6)).card = 2 := by decide
          have hc3 : ({1, 3, 4} : Finset (Fin 6)).card = 3 := by decide
          have hveq : gapBound m6 g = vec6 0 (gapBound m6 g 1) (gapBound m6 g 2)
              (gapBound m6 g 3) (gapBound m6 g 4) (gapBound m6 g 5) := by
            funext i; fin_cases i <;> simp [vec6, hg0]
          refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec6] <;> omega, ?_⟩
          rw [hveq]
          have hchk := cert_s2_2b_ef_TF
          unfold chk_s2_2b_ef_TF at hchk
          have h1 := allN_true (allN_true (allN_true (allN_true (allN_true hchk
            (by omega : gapBound m6 g 1 < 3)) hgc) hgd)
            (by omega : gapBound m6 g 4 < 5)) (by omega : gapBound m6 g 5 < 4)
          rwa [if_pos (decide_eq_true ⟨hmin, hm34, hm14, hm25⟩)] at h1)
    · have hbe_inc : ¬ b ≤ e ∧ ¬ e ≤ b :=
        ⟨fun h => hbe (lt_of_le_of_ne h heb.2.1.symm), fun h => hb_min e (lt_of_le_of_ne h heb.2.1)⟩
      by_cases hbf : b < f
      · have hrel : ∀ i j : Fin 6, rel_s2_2b_ef_FT i j = true ↔ m6 i < m6 j := by
          intro i j
          fin_cases i <;> fin_cases j
          all_goals first
            | (refine iff_of_true (by decide) ?_; first
                | exact hac | exact had | exact hde | exact heb.2.2.2.2.1 | exact hcf | exact hfb.2.2.2.2.1 | exact hbf)
            | (refine iff_of_false (by decide) ?_; first
                | exact lt_irrefl _ | exact ha_min _ | exact hb_min _ | exact hnbc | exact hnbd | exact hbe
                | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le
                | exact fun h => hce_inc.1 h.le | exact fun h => hce_inc.2 h.le
                | exact fun h => hdf_inc.1 h.le | exact fun h => hdf_inc.2 h.le
                | exact fun h => hef_inc.1 h.le | exact fun h => hef_inc.2 h.le
                | exact fun h => lt_asymm hde h | exact fun h => lt_asymm hcf h)
        exact farkas_contradiction m6 hdown6 rel_s2_2b_ef_FT hrel [(1, 3, true, 1), (2, 3, false, 1)]
          (by decide) ⟨(1, 3, true, 1), by simp, by decide⟩
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl
              · exact hbd_gt
              · exact hcd_lt)
          (fun g hg => by
            obtain ⟨hg0, hgc, hgd, hmin, hm34, hm25⟩ := hcommon6 g hg
            have hgb : gapBound m6 g 1 + ({0, 2, 3, 4} : Finset (Fin 6)).card ≤ 6 := by
              refine gapBound_le_six_sub m6 hdown6 g 1 hb_inc {0, 2, 3, 4} (fun s hs => ?_)
              fin_cases s <;> simp at hs
              · exact ⟨hab_inc.2, hab_inc.1⟩
              · exact hbc_inc
              · exact hbd_inc
              · exact hbe_inc
            have hge : gapBound m6 g 4 + ({1, 2, 5} : Finset (Fin 6)).card ≤ 6 := by
              refine gapBound_le_six_sub m6 hdown6 g 4 (hE_inc e heE) {1, 2, 5} (fun s hs => ?_)
              fin_cases s <;> simp at hs
              · exact ⟨hbe_inc.2, hbe_inc.1⟩
              · exact ⟨hce_inc.2, hce_inc.1⟩
              · exact hef_inc
            have hgf : gapBound m6 g 5 + ({3, 4} : Finset (Fin 6)).card ≤ 6 := by
              refine gapBound_le_six_sub m6 hdown6 g 5 (hF_inc f hfF) {3, 4} (fun s hs => ?_)
              fin_cases s <;> simp at hs
              · exact ⟨hdf_inc.2, hdf_inc.1⟩
              · exact ⟨hef_inc.2, hef_inc.1⟩
            have hm15 : gapBound m6 g 1 ≤ gapBound m6 g 5 := gapBound_mono m6 g hbf.le
            have hc4 : ({0, 2, 3, 4} : Finset (Fin 6)).card = 4 := by decide
            have hc3 : ({1, 2, 5} : Finset (Fin 6)).card = 3 := by decide
            have hc2 : ({3, 4} : Finset (Fin 6)).card = 2 := by decide
            have hveq : gapBound m6 g = vec6 0 (gapBound m6 g 1) (gapBound m6 g 2)
                (gapBound m6 g 3) (gapBound m6 g 4) (gapBound m6 g 5) := by
              funext i; fin_cases i <;> simp [vec6, hg0]
            refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec6] <;> omega, ?_⟩
            rw [hveq]
            have hchk := cert_s2_2b_ef_FT
            unfold chk_s2_2b_ef_FT at hchk
            have h1 := allN_true (allN_true (allN_true (allN_true (allN_true hchk
              (by omega : gapBound m6 g 1 < 3)) hgc) hgd)
              (by omega : gapBound m6 g 4 < 4)) (by omega : gapBound m6 g 5 < 5)
            rwa [if_pos (decide_eq_true ⟨hmin, hm34, hm25, hm15⟩)] at h1)
      · have hbf_inc : ¬ b ≤ f ∧ ¬ f ≤ b :=
          ⟨fun h => hbf (lt_of_le_of_ne h hfb.2.1.symm), fun h => hb_min f (lt_of_le_of_ne h hfb.2.1)⟩
        have hrel : ∀ i j : Fin 6, rel_s2_2b_ef_FF i j = true ↔ m6 i < m6 j := by
          intro i j
          fin_cases i <;> fin_cases j
          all_goals first
            | (refine iff_of_true (by decide) ?_; first
                | exact hac | exact had | exact hde | exact heb.2.2.2.2.1 | exact hcf | exact hfb.2.2.2.2.1)
            | (refine iff_of_false (by decide) ?_; first
                | exact lt_irrefl _ | exact ha_min _ | exact hb_min _ | exact hnbc | exact hnbd | exact hbe | exact hbf
                | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le
                | exact fun h => hce_inc.1 h.le | exact fun h => hce_inc.2 h.le
                | exact fun h => hdf_inc.1 h.le | exact fun h => hdf_inc.2 h.le
                | exact fun h => hef_inc.1 h.le | exact fun h => hef_inc.2 h.le
                | exact fun h => lt_asymm hde h | exact fun h => lt_asymm hcf h)
        exact farkas_contradiction m6 hdown6 rel_s2_2b_ef_FF hrel [(1, 2, true, 1), (1, 3, true, 1)]
          (by decide) ⟨(1, 2, true, 1), by simp, by decide⟩
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl
              · exact hbc_gt
              · exact hbd_gt)
          (fun g hg => by
            obtain ⟨hg0, hgc, hgd, hmin, hm34, hm25⟩ := hcommon6 g hg
            have hgb : gapBound m6 g 1 + ({0, 2, 3, 4, 5} : Finset (Fin 6)).card ≤ 6 := by
              refine gapBound_le_six_sub m6 hdown6 g 1 hb_inc {0, 2, 3, 4, 5} (fun s hs => ?_)
              fin_cases s <;> simp at hs
              · exact ⟨hab_inc.2, hab_inc.1⟩
              · exact hbc_inc
              · exact hbd_inc
              · exact hbe_inc
              · exact hbf_inc
            have hge : gapBound m6 g 4 + ({1, 2, 5} : Finset (Fin 6)).card ≤ 6 := by
              refine gapBound_le_six_sub m6 hdown6 g 4 (hE_inc e heE) {1, 2, 5} (fun s hs => ?_)
              fin_cases s <;> simp at hs
              · exact ⟨hbe_inc.2, hbe_inc.1⟩
              · exact ⟨hce_inc.2, hce_inc.1⟩
              · exact hef_inc
            have hgf : gapBound m6 g 5 + ({1, 3, 4} : Finset (Fin 6)).card ≤ 6 := by
              refine gapBound_le_six_sub m6 hdown6 g 5 (hF_inc f hfF) {1, 3, 4} (fun s hs => ?_)
              fin_cases s <;> simp at hs
              · exact ⟨hbf_inc.2, hbf_inc.1⟩
              · exact ⟨hdf_inc.2, hdf_inc.1⟩
              · exact ⟨hef_inc.2, hef_inc.1⟩
            have hc5 : ({0, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
            have hc3a : ({1, 2, 5} : Finset (Fin 6)).card = 3 := by decide
            have hc3b : ({1, 3, 4} : Finset (Fin 6)).card = 3 := by decide
            have hveq : gapBound m6 g = vec6 0 (gapBound m6 g 1) (gapBound m6 g 2)
                (gapBound m6 g 3) (gapBound m6 g 4) (gapBound m6 g 5) := by
              funext i; fin_cases i <;> simp [vec6, hg0]
            refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec6] <;> omega, ?_⟩
            rw [hveq]
            have hchk := cert_s2_2b_ef_FF
            unfold chk_s2_2b_ef_FF at hchk
            have h1 := allN_true (allN_true (allN_true (allN_true (allN_true hchk
              (by omega : gapBound m6 g 1 < 2)) hgc) hgd)
              (by omega : gapBound m6 g 4 < 4)) (by omega : gapBound m6 g 5 < 4)
            rwa [if_pos (decide_eq_true ⟨hmin, hm34, hm25⟩)] at h1)
  · -- Every e ∈ E and every f ∈ F satisfies b < e and b < f!
    push Not at hnotb
    obtain ⟨hE_b, hF_b⟩ := hnotb
    -- Branch 2: exists z ∈ M₂ with ¬ b < z
    by_cases hz_ex : ∃ z ∈ M₂, ¬ b < z
    · obtain ⟨z, hz2, hnbz⟩ := hz_ex
      have hzb := hM₂_base z hz2
      have hcz : c < z := by
        by_contra hncz
        rcases hzb.2.2.2.2.2 with h | hdz
        · exact hncz h
        · exact hnbz (hE_b z (mem_filter.mpr ⟨hz2, hdz, hncz⟩))
      have hdz : d < z := by
        by_contra hndz
        exact hnbz (hF_b z (mem_filter.mpr ⟨hz2, hcz, hndz⟩))
      have hbz_inc : ¬ b ≤ z ∧ ¬ z ≤ b :=
        ⟨fun h => hnbz (lt_of_le_of_ne h hzb.2.1.symm), fun h => hb_min z (lt_of_le_of_ne h hzb.2.1)⟩
      have hz_inc : Set.ncard {y : P | ¬ z ≤ y ∧ ¬ y ≤ z} ≤ 6 := by
        refine incomp_le_six_of_Iio_sub hcap ({a, c, d} : Finset P) ?_ (fun y hy => ?_)
        · have := card_insert_le a ({c, d} : Finset P); have := card_insert_le c ({d} : Finset P); simp at *; omega
        · have hy01 := ((hM₂ z).mp hz2).2.2 y hy
          rw [mem_union, hM₀_eq, hM₁_eq] at hy01
          rcases hy01 with h0 | h1
          · rcases mem_insert.mp h0 with rfl | h0'
            · simp
            · rw [mem_singleton.mp h0'] at hy; exact absurd hy hnbz
          · rcases mem_insert.mp h1 with rfl | h1'
            · simp
            · rw [mem_singleton.mp h1']; simp
      have hnd5 : ([a, b, c, d, z] : List P).Nodup := by
        simp [hab, hac_ne, had_ne, hbc_ne, hbd_ne, hcd,
          hzb.1.symm, hzb.2.1.symm, hzb.2.2.1.symm, hzb.2.2.2.1.symm]
      let m5 : Fin 5 ↪ P := embOfList [a, b, c, d, z] hnd5 rfl
      have hdown5 : ∀ t : Fin 5, ∀ y : P, y < m5 t → y ∈ Set.range m5 := by
        intro t y hy; rw [mem_range_embOfList]
        fin_cases t
        · exact absurd hy (ha_min y)
        · exact absurd hy (hb_min y)
        · have := hc_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
        · have := hd_lev1.2 y hy; rw [hM₀_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
        · have hy01 := ((hM₂ z).mp hz2).2.2 y hy; rw [mem_union, hM₀_eq, hM₁_eq] at hy01
          rcases hy01 with h0 | h1
          · rcases mem_insert.mp h0 with rfl | h0'
            · simp
            · rw [mem_singleton.mp h0']; simp
          · rcases mem_insert.mp h1 with rfl | h1'
            · simp
            · rw [mem_singleton.mp h1']; simp
      have hrel5 : ∀ i j : Fin 5, rel_s2_2b_z i j = true ↔ m5 i < m5 j := by
        intro i j
        fin_cases i <;> fin_cases j
        all_goals first
          | (refine iff_of_true (by decide) ?_; first
              | exact hac | exact had | exact hcz | exact hdz | exact hzb.2.2.2.2.1)
          | (refine iff_of_false (by decide) ?_; first
              | exact lt_irrefl _ | exact ha_min _ | exact hb_min _ | exact hnbc | exact hnbd | exact hnbz
              | exact fun h => hcd_inc.1 h.le | exact fun h => hcd_inc.2 h.le
              | exact fun h => lt_asymm hcz h | exact fun h => lt_asymm hdz h)
      exact farkas_contradiction m5 hdown5 rel_s2_2b_z hrel5 [(1, 3, true, 2), (2, 3, false, 1)]
        (by decide) ⟨(1, 3, true, 2), by simp, by decide⟩
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact hbd_gt
            · exact hcd_lt)
        (fun g _ => by
          have hrest : ∀ y : Rest m5, a < y.1 ∧ (c < y.1 ∨ d < y.1) := by
            intro y
            have hnot : y.1 ∉ ([a, b, c, d, z] : List P) := fun h => y.2 ((mem_range_embOfList _ hnd5 rfl _).mpr h)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
            exact habcd_rest y.1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1
          have hg0 : gapBound m5 g 0 = 0 := gapBound_eq_zero_of_forall_lt m5 g 0 (fun y => (hrest y).1)
          have hgb : gapBound m5 g 1 + ({0, 2, 3, 4} : Finset (Fin 5)).card ≤ 6 := by
            refine gapBound_le_six_sub m5 hdown5 g 1 hb_inc {0, 2, 3, 4} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hab_inc.2, hab_inc.1⟩
            · exact hbc_inc
            · exact hbd_inc
            · exact hbz_inc
          have hgc : gapBound m5 g 2 + ({1, 3} : Finset (Fin 5)).card ≤ 6 := by
            refine gapBound_le_six_sub m5 hdown5 g 2 hc_inc {1, 3} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hbc_inc.2, hbc_inc.1⟩
            · exact hcd_inc
          have hgd : gapBound m5 g 3 + ({1, 2} : Finset (Fin 5)).card ≤ 6 := by
            refine gapBound_le_six_sub m5 hdown5 g 3 hd_inc {1, 2} (fun s hs => ?_)
            fin_cases s <;> simp at hs
            · exact ⟨hbd_inc.2, hbd_inc.1⟩
            · exact ⟨hcd_inc.2, hcd_inc.1⟩
          have hgz : gapBound m5 g 4 + ({1} : Finset (Fin 5)).card ≤ 6 := by
            refine gapBound_le_six_sub m5 hdown5 g 4 hz_inc {1} (fun s hs => ?_)
            fin_cases s <;> simp at hs; exact ⟨hbz_inc.2, hbz_inc.1⟩
          have hmin : gapBound m5 g 2 = 0 ∨ gapBound m5 g 3 = 0 := by
            obtain ⟨t, ht, ht0⟩ := gapBound_exists_zero m5 g {2, 3} (by simp) (fun y => by
              rcases (hrest y).2 with h | h
              · exact ⟨2, by simp, h⟩
              · exact ⟨3, by simp, h⟩)
            rcases mem_insert.mp ht with rfl | ht'
            · exact Or.inl ht0
            · rw [mem_singleton.mp ht'] at ht0; exact Or.inr ht0
          have hm24 : gapBound m5 g 2 ≤ gapBound m5 g 4 := gapBound_mono m5 g hcz.le
          have hm34 : gapBound m5 g 3 ≤ gapBound m5 g 4 := gapBound_mono m5 g hdz.le
          have hc4 : ({0, 2, 3, 4} : Finset (Fin 5)).card = 4 := by decide
          have hc2a : ({1, 3} : Finset (Fin 5)).card = 2 := by decide
          have hc2b : ({1, 2} : Finset (Fin 5)).card = 2 := by decide
          have hc1 : ({1} : Finset (Fin 5)).card = 1 := by decide
          have hveq : gapBound m5 g = vec5 0 (gapBound m5 g 1) (gapBound m5 g 2)
              (gapBound m5 g 3) (gapBound m5 g 4) := by
            funext i; fin_cases i <;> simp [vec5, hg0]
          refine ⟨fun i => by rw [hveq]; fin_cases i <;> dsimp only [vec5] <;> omega, ?_⟩
          rw [hveq]
          have hchk := cert_s2_2b_z
          unfold chk_s2_2b_z at hchk
          have h1 := allN_true (allN_true (allN_true (allN_true hchk
            (by omega : gapBound m5 g 1 < 3)) (by omega : gapBound m5 g 2 < 5))
            (by omega : gapBound m5 g 3 < 5)) (by omega : gapBound m5 g 4 < 6)
          rwa [if_pos (decide_eq_true ⟨hmin, hm24, hm34⟩)] at h1)
    · -- Branch 3: ∀ u ∈ M₂, b < u
      push Not at hz_ex
      exact case_s2_2b_allb hno M₀ M₁ M₂ hM₂ hab hcd hM₀_eq hM₁_eq hac had hnbc hnbd hcd_lt hbd_gt
        ha_min hb_min hc_lev1 hd_lev1 hac_ne had_ne hbc_ne hbd_ne hbc_inc hbd_inc hcd_inc hc_inc hd_inc
        hM₂_anti hM₂_base hE_ne hF_ne hE_inc hF_inc habcd_rest hz_ex

private lemma case_s_eq_2 {P : Type} [Fintype P] [PartialOrder P]
    (hno : NoBal P)
    (hcap : ∀ x : P, (Set.Iio x).ncard ≤ 3 → Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (M₀ M₁ M₂ : Finset P)
    (hM₀ : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m)
    (hM₁ : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀)
    (hM₂ : ∀ u, u ∈ M₂ ↔ u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁)
    (hM₀_card : M₀.card = 2) (hM₁_card : M₁.card = 2) : False := by
  obtain ⟨a, b, hab, hM₀_eq⟩ := Finset.card_eq_two.mp hM₀_card
  obtain ⟨c, d, hcd, hM₁_eq⟩ := Finset.card_eq_two.mp hM₁_card
  have ha_min : ∀ y : P, ¬ y < a := (hM₀ a).mp (by rw [hM₀_eq]; simp)
  have hb_min : ∀ y : P, ¬ y < b := (hM₀ b).mp (by rw [hM₀_eq]; simp)
  have hc_has : a < c ∨ b < c := by
    obtain ⟨i, hic⟩ := ((hM₁ c).mp (by rw [hM₁_eq]; simp)).1
    have hi0 := ((hM₁ c).mp (by rw [hM₁_eq]; simp)).2 i hic
    rw [hM₀_eq, mem_insert, mem_singleton] at hi0
    rcases hi0 with rfl | rfl
    · exact Or.inl hic
    · exact Or.inr hic
  have hd_has : a < d ∨ b < d := by
    obtain ⟨i, hid⟩ := ((hM₁ d).mp (by rw [hM₁_eq]; simp)).1
    have hi0 := ((hM₁ d).mp (by rw [hM₁_eq]; simp)).2 i hid
    rw [hM₀_eq, mem_insert, mem_singleton] at hi0
    rcases hi0 with rfl | rfl
    · exact Or.inl hid
    · exact Or.inr hid
  by_cases hac : a < c <;> by_cases had : a < d <;> by_cases hbc : b < c <;> by_cases hbd : b < d
  · -- All 4 edges: swap a <-> b!
    exact swap_min_balanced hno hab ha_min hb_min (fun z hza hzb => by
      have hz0 : z ∉ M₀ := by rw [hM₀_eq]; simp [hza, hzb]
      obtain ⟨t, ht1, htz⟩ := exists_lev1_le M₀ hM₀ M₁ hM₁ hz0
      rw [hM₁_eq, mem_insert, mem_singleton] at ht1
      rcases ht1 with rfl | rfl
      · exact ⟨fun _ => lt_of_lt_of_le hbc htz, fun _ => lt_of_lt_of_le hac htz⟩
      · exact ⟨fun _ => lt_of_lt_of_le hbd htz, fun _ => lt_of_lt_of_le had htz⟩)
  · exact case_s2_2a hno hcap M₀ M₁ hM₀ hM₁ hab hcd hM₀_eq hM₁_eq hac had hbc hbd
  · exact case_s2_2a hno hcap M₀ M₁ hM₀ hM₁ hab hcd.symm hM₀_eq (by rw [hM₁_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm) had hac hbd hbc
  · exact case_s2_2b hno hcap M₀ M₁ M₂ hM₀ hM₁ hM₂ hab hcd hM₀_eq hM₁_eq hac had hbc hbd
  · exact case_s2_2a hno hcap M₀ M₁ hM₀ hM₁ hab.symm hcd (by rw [hM₀_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm) hM₁_eq hbc hbd hac had
  · exfalso; exact hd_has.elim had hbd
  · exact case_s2_2c hno hcap M₀ M₁ hM₀ hM₁ hab hcd hM₀_eq hM₁_eq hac hbd had hbc
  · exfalso; exact hd_has.elim had hbd
  · exact case_s2_2a hno hcap M₀ M₁ hM₀ hM₁ hab.symm hcd.symm (by rw [hM₀_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm)
      (by rw [hM₁_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm) hbd hbc had hac
  · exact case_s2_2c hno hcap M₀ M₁ hM₀ hM₁ hab hcd.symm hM₀_eq (by rw [hM₁_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm) had hbc hac hbd
  · exfalso; exact hc_has.elim hac hbc
  · exfalso; exact hc_has.elim hac hbc
  · exact case_s2_2b hno hcap M₀ M₁ M₂ hM₀ hM₁ hM₂ hab.symm hcd (by rw [hM₀_eq]; ext x; simp only [mem_insert, mem_singleton]; exact or_comm) hM₁_eq hbc hbd hac had
  · exfalso; exact hd_has.elim had hbd
  · exfalso; exact hc_has.elim hac hbc
  · exfalso; exact hc_has.elim hac hbc

private lemma H2_main : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H2 := by
  intro P _ _ htwo hcap F hall hno
  cases nonempty_fintype P
  have hnoBal : NoBal P := by
    have hbal := F_ncard_and_lt_eq F hall
    have hno' : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)) := by
      intro x y hIcc
      exact hno ⟨x, y, by rw [hbal.1, hbal.2 x y]; exact hIcc⟩
    exact fun x y => ltCnt_gap hno' x y
  let M₀ : Finset P := univ.filter fun m => ∀ y : P, ¬ y < m
  let M₁ : Finset P := univ.filter fun t => (∃ i : P, i < t) ∧ ∀ i : P, i < t → ∀ j : P, ¬ j < i
  let M₂ : Finset P := univ.filter fun u => u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁
  have hM₀_iff : ∀ m, m ∈ M₀ ↔ ∀ y : P, ¬ y < m := fun m => by simp [M₀]
  have hM₁_iff : ∀ t, t ∈ M₁ ↔ (∃ i, i < t) ∧ ∀ i, i < t → i ∈ M₀ := fun t => by simp [M₁, M₀]
  have hM₂_iff : ∀ u, u ∈ M₂ ↔ u ∉ M₀ ∧ u ∉ M₁ ∧ ∀ i : P, i < u → i ∈ M₀ ∪ M₁ := fun u => by simp [M₂]
  have hM₀_card : M₀.card = 2 := by
    have hnc : (M₀ : Set P) = {m : P | ∀ y : P, ¬ y < m} := by ext m; simp [M₀]
    rw [← Set.ncard_coe_finset, hnc]; exact htwo
  have hM₁_nc : Set.ncard {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i} = M₁.card := by
    have hnc : (M₁ : Set P) = {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i} := by ext t; simp [M₁]
    rw [← hnc, Set.ncard_coe_finset]
  change Set.ncard {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i} = 3 ∨
    Set.ncard {t : P | (∃ i, i < t) ∧ ∀ i, i < t → ∀ j, ¬ j < i} = 4
  rw [hM₁_nc]
  by_contra hne
  have hcases : M₁.card = 0 ∨ M₁.card = 1 ∨ M₁.card = 2 ∨ 5 ≤ M₁.card := by omega
  rcases hcases with h0 | h1 | h2 | h5
  · -- s = 0: P = M₀ = {a, b}
    obtain ⟨a, b, hab, hM₀_eq⟩ := Finset.card_eq_two.mp hM₀_card
    have hM₁_emp : M₁ = ∅ := card_eq_zero.mp h0
    exact swap_min_balanced hnoBal hab ((hM₀_iff a).mp (by rw [hM₀_eq]; simp))
      ((hM₀_iff b).mp (by rw [hM₀_eq]; simp)) (fun z hza hzb => by
        exfalso
        have hz0 : z ∉ M₀ := by rw [hM₀_eq]; simp [hza, hzb]
        obtain ⟨t, ht1, _⟩ := exists_lev1_le M₀ hM₀_iff M₁ hM₁_iff hz0
        rw [hM₁_emp] at ht1
        exact Finset.notMem_empty _ ht1)
  · exact case_s_eq_1 hnoBal hcap M₀ M₁ M₂ hM₀_iff hM₁_iff hM₂_iff hM₀_card h1
  · exact case_s_eq_2 hnoBal hcap M₀ M₁ M₂ hM₀_iff hM₁_iff hM₂_iff hM₀_card h2
  · exact case_s_ge_5 hnoBal hcap M₀ M₁ hM₀_iff hM₁_iff hM₀_card h5

end OMA.Proof_Peczarski_H2

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H2 := by
  exact OMA.Proof_Peczarski_H2.H2_main
