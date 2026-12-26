import OMAReductions.R_mo_396784_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_396784_R1_H3_R1_H2_R1_H1

open Cardinal Ordinal Set

private lemma empty_mem {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K) :
    (∅ : Set κ.ord.ToType) ∈ K := by
  have h0 : Cardinal.mk PEmpty.{1} < κ := by
    rw [Cardinal.mk_eq_zero]
    exact lt_trans Cardinal.aleph0_pos hgt
  have h := hcomp PEmpty.{1} h0 PEmpty.elim (fun i => i.elim)
  simpa using h

private lemma union_mem {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    {s t : Set κ.ord.ToType} (hs : s ∈ K) (ht : t ∈ K) : s ∪ t ∈ K := by
  have h2 : Cardinal.mk Bool < κ := by
    have hlt : Cardinal.mk Bool < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite Bool
    exact lt_trans hlt hgt
  have h := hcomp Bool h2 (fun b => cond b s t) (fun b => by cases b <;> simpa using ‹_›)
  have heq : (⋃ b : Bool, cond b s t) = s ∪ t := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (hx | hx)
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩
  rwa [heq] at h

private lemma iUnion_nat_mem {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (f : ℕ → Set κ.ord.ToType) (hf : ∀ n, f n ∈ K) : (⋃ n, f n) ∈ K := by
  have hnat : Cardinal.mk ℕ < κ := by
    rwa [Cardinal.mk_nat]
  exact hcomp ℕ hnat f hf

private lemma singleton_mem {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (x : κ.ord.ToType) : ({x} : Set κ.ord.ToType) ∈ K := by
  by_contra hx
  obtain ⟨t, hts, ht, hst⟩ := hatom {x} hx
  by_cases hxt : x ∈ t
  · have h1 : ({x} : Set κ.ord.ToType) \ t = ∅ := by
      ext y
      simp only [mem_diff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and,
        not_not]
      rintro rfl
      exact hxt
    rw [h1] at hst
    exact hst (empty_mem hgt hcomp)
  · have h2 : t = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      intro hy
      have hyx : y = x := hts hy
      subst hyx
      exact hxt hy
    rw [h2] at ht
    exact ht (empty_mem hgt hcomp)

private lemma Iic_mem {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (α : κ.ord.ToType) : Set.Iic α ∈ K := by
  have hIio : Set.Iio α ∈ K := by
    have hlt : Cardinal.mk (Set.Iio α) < κ := Cardinal.mk_Iio_toType_ord_lt α
    have h := hcomp (Set.Iio α) hlt (fun y => {y.val})
      (fun y => singleton_mem hgt hcomp hatom y.val)
    have heq : (⋃ y : Set.Iio α, ({y.val} : Set κ.ord.ToType)) = Set.Iio α := by
      ext x
      simp
    rwa [heq] at h
  have hIic : Set.Iic α = Set.Iio α ∪ {α} := by
    ext x
    simp [le_iff_lt_or_eq]
  rw [hIic]
  exact union_mem hgt hcomp hIio (singleton_mem hgt hcomp hatom α)

private lemma approx_by_B {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (B : ℕ → Set κ.ord.ToType) (hB : ∀ n, B n ∉ K)
    (hBdense : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K)
    (s : Set κ.ord.ToType) :
    let D : Set ℕ := {n | B n \ s ∈ K}
    ((⋃ n ∈ D, B n) \ s) ∈ K ∧ (s \ (⋃ n ∈ D, B n)) ∈ K := by
  classical
  intro D
  constructor
  · have hsub : ((⋃ n ∈ D, B n) \ s) ⊆ ⋃ n : ℕ, if B n \ s ∈ K then B n \ s else ∅ := by
      intro x hx
      rcases hx with ⟨hxU, hxs⟩
      simp only [mem_iUnion] at hxU ⊢
      rcases hxU with ⟨n, hnD, hxn⟩
      refine ⟨n, ?_⟩
      have hnD' : B n \ s ∈ K := hnD
      rw [if_pos hnD']
      exact ⟨hxn, hxs⟩
    refine hmono _ _ hsub (iUnion_nat_mem hgt hcomp _ (fun n => ?_))
    split_ifs with hn
    · exact hn
    · exact empty_mem hgt hcomp
  · by_contra hnot
    obtain ⟨n, hn⟩ := hBdense _ hnot
    have hnD : n ∈ D := by
      refine hmono _ _ ?_ hn
      intro x hx
      exact ⟨hx.1, fun hxs => hx.2 hxs.1⟩
    have hBnU : B n ⊆ ⋃ m ∈ D, B m := by
      intro x hx
      exact mem_biUnion hnD hx
    have hBnK : B n ∈ K := by
      refine hmono _ _ ?_ hn
      intro x hx
      exact ⟨hx, fun hxs => hxs.2 (hBnU hx)⟩
    exact hB n hBnK

private lemma regressive_bounded {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ) (hreg : κ.IsRegular)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hnorm : ∀ s : Set κ.ord.ToType, s ∉ K →
      ∀ f : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, f x < x) →
        ∃ δ : κ.ord.ToType, {x ∈ s | f x = δ} ∉ K)
    (B : ℕ → Set κ.ord.ToType) (hB : ∀ n, B n ∉ K)
    (hBdense : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K)
    (s : Set κ.ord.ToType) (f : κ.ord.ToType → κ.ord.ToType)
    (hf : ∀ x ∈ s, f x < x) :
    ∃ γ : κ.ord.ToType, {x ∈ s | γ ≤ f x} ∈ K := by
  classical
  let P : ℕ → κ.ord.ToType → Prop := fun n α => B n \ {x ∈ s | f x < α} ∈ K
  let g : ℕ → Ordinal.{0} := fun n =>
    if h : ∃ α : κ.ord.ToType, P n α then
      (Ordinal.ToType.toOrd (Classical.choose h)).val
    else 0
  have hg : ∀ n, g n < κ.ord := by
    intro n
    dsimp [g]
    split_ifs with h
    · exact (Ordinal.ToType.toOrd (Classical.choose h)).prop
    · exact hreg.ord_pos
  have hnat : Cardinal.mk ℕ < κ := by rwa [Cardinal.mk_nat]
  have ho : Ordinal.lsub.{0, 0} g < κ.ord :=
    Cardinal.lsub_lt_ord_of_isRegular hreg hnat hg
  let γ : κ.ord.ToType := Ordinal.ToType.mk ⟨Ordinal.lsub.{0, 0} g, Set.mem_Iio.mpr ho⟩
  refine ⟨γ, ?_⟩
  by_contra hT
  obtain ⟨δ, hδ⟩ := hnorm _ hT f (fun x hx => hf x hx.1)
  obtain ⟨n, hn⟩ := hBdense _ hδ
  have h1 : Cardinal.mk PUnit.{1} < κ := by
    have hlt : Cardinal.mk PUnit.{1} < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite PUnit.{1}
    exact lt_trans hlt hgt
  have hδ1_lt : Ordinal.lsub.{0, 0} (fun _ : PUnit.{1} => (Ordinal.ToType.toOrd δ).val) < κ.ord :=
    Cardinal.lsub_lt_ord_of_isRegular hreg h1 (fun _ => (Ordinal.ToType.toOrd δ).prop)
  let δ1 : κ.ord.ToType :=
    Ordinal.ToType.mk ⟨Ordinal.lsub.{0, 0} (fun _ : PUnit.{1} => (Ordinal.ToType.toOrd δ).val),
      Set.mem_Iio.mpr hδ1_lt⟩
  have hδ_lt_δ1 : δ < δ1 := by
    have hord : (Ordinal.ToType.toOrd δ).val < (Ordinal.ToType.toOrd δ1).val := by
      dsimp [δ1]
      simp only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
      exact Ordinal.lt_lsub _ PUnit.unit
    exact (Ordinal.ToType.mk.symm.lt_iff_lt).mp hord
  have hPn : ∃ α : κ.ord.ToType, P n α := by
    refine ⟨δ1, hmono _ _ ?_ hn⟩
    intro x hx
    refine ⟨hx.1, fun hx' => hx.2 ⟨hx'.1.1, ?_⟩⟩
    exact hx'.2 ▸ hδ_lt_δ1
  let α0 : κ.ord.ToType := Classical.choose hPn
  have hα0_P : P n α0 := Classical.choose_spec hPn
  have hα0_lt_γ : α0 < γ := by
    have hord : (Ordinal.ToType.toOrd α0).val < (Ordinal.ToType.toOrd γ).val := by
      dsimp [γ]
      simp only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
      have hgn : g n = (Ordinal.ToType.toOrd α0).val := by
        dsimp [g, α0]
        rw [dif_pos hPn]
      rw [← hgn]
      exact Ordinal.lt_lsub g n
    exact (Ordinal.ToType.mk.symm.lt_iff_lt).mp hord
  have hBn_lt_γ : B n \ {x ∈ s | f x < γ} ∈ K := by
    refine hmono _ _ ?_ hα0_P
    intro x hx
    exact ⟨hx.1, fun hxs => hx.2 ⟨hxs.1, lt_trans hxs.2 hα0_lt_γ⟩⟩
  have hBn_K : B n ∈ K := by
    refine hmono _ _ ?_ (union_mem hgt hcomp hn hBn_lt_γ)
    intro x hx
    by_cases h1 : x ∈ {y ∈ {z ∈ s | γ ≤ f z} | f y = δ}
    · right
      refine ⟨hx, fun h2 => ?_⟩
      exact not_lt_of_ge h1.1.2 h2.2
    · left
      exact ⟨hx, h1⟩
  exact hB n hBn_K

private lemma exists_scale {κ : Cardinal.{0}} (hreg : κ.IsRegular) :
    ∃ F : (Order.succ κ).ord.ToType → κ.ord.ToType → κ.ord.ToType,
      ∀ ξ η : (Order.succ κ).ord.ToType, ξ < η →
        ∃ α0 : κ.ord.ToType, ∀ α : κ.ord.ToType, α0 < α → F ξ α < F η α := by
  classical
  have step_aux : ∀ (ξ : (Order.succ κ).ord.ToType),
      Nonempty (Set.Iio ξ ↪ κ.ord.ToType) := by
    intro ξ
    have hlt : Cardinal.mk (Set.Iio ξ) < Order.succ κ := Cardinal.mk_Iio_toType_ord_lt ξ
    have hle : Cardinal.mk (Set.Iio ξ) ≤ Cardinal.mk κ.ord.ToType := by
      rw [Cardinal.mk_ord_toType]
      exact Order.lt_succ_iff.mp hlt
    by_contra hne
    haveI : IsEmpty (Set.Iio ξ ↪ κ.ord.ToType) := not_nonempty_iff.mp hne
    have h0 : Cardinal.mk (Set.Iio ξ ↪ κ.ord.ToType) = 0 := Cardinal.mk_eq_zero _
    exact not_lt_of_ge hle (Cardinal.mk_embedding_eq_zero_iff_lt.mp h0)
  let inj : ∀ ξ : (Order.succ κ).ord.ToType, Set.Iio ξ ↪ κ.ord.ToType :=
    fun ξ => Classical.choice (step_aux ξ)
  let step : ∀ (ξ : (Order.succ κ).ord.ToType),
      (∀ y, y < ξ → κ.ord.ToType → κ.ord.ToType) → κ.ord.ToType → κ.ord.ToType :=
    fun ξ rec α =>
      let ι := {z : Set.Iio ξ // inj ξ z < α}
      have hcard : Cardinal.mk ι < κ := by
        let emb : ι ↪ Set.Iio α :=
          ⟨fun z => ⟨inj ξ z.val, Set.mem_Iio.mpr z.prop⟩, fun z1 z2 h => by
            apply Subtype.ext
            apply (inj ξ).injective
            exact congrArg Subtype.val h⟩
        exact lt_of_le_of_lt (Cardinal.mk_le_of_injective emb.injective)
          (Cardinal.mk_Iio_toType_ord_lt α)
      let g : ι → Ordinal.{0} := fun z =>
        (Ordinal.ToType.toOrd (rec z.val.val (Set.mem_Iio.mp z.val.prop) α)).val
      have ho : Ordinal.lsub.{0, 0} g < κ.ord :=
        Cardinal.lsub_lt_ord_of_isRegular hreg hcard
          (fun z => (Ordinal.ToType.toOrd (rec z.val.val (Set.mem_Iio.mp z.val.prop) α)).prop)
      Ordinal.ToType.mk ⟨Ordinal.lsub.{0, 0} g, Set.mem_Iio.mpr ho⟩
  let F : (Order.succ κ).ord.ToType → κ.ord.ToType → κ.ord.ToType :=
    WellFounded.fix wellFounded_lt step
  refine ⟨F, fun ξ η hξη => ?_⟩
  refine ⟨inj η ⟨ξ, Set.mem_Iio.mpr hξη⟩, fun α hα => ?_⟩
  have hFη : F η α = step η (fun y _ => F y) α :=
    congrFun (WellFounded.fix_eq wellFounded_lt step η) α
  have hord : (Ordinal.ToType.toOrd (F ξ α)).val < (Ordinal.ToType.toOrd (F η α)).val := by
    rw [hFη]
    dsimp [step]
    simp only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    exact Ordinal.lt_lsub
      (fun z : {z : Set.Iio η // inj η z < α} => (Ordinal.ToType.toOrd (F z.val.val α)).val)
      ⟨⟨ξ, Set.mem_Iio.mpr hξη⟩, hα⟩
  exact (Ordinal.ToType.mk.symm.lt_iff_lt).mp hord

private lemma lt_continuum {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ) (hreg : κ.IsRegular)
    (hle : κ ≤ Cardinal.continuum)
    (huniv : Set.univ ∉ K)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) (hB : ∀ n, B n ∉ K)
    (hBdense : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K) :
    κ < Cardinal.continuum := by
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨F, hF⟩ := exists_scale hreg
  have hcard_cantor : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    simp [Cardinal.two_power_aleph0]
  have hequiv : Nonempty (κ.ord.ToType ≃ (ℕ → Bool)) := by
    rw [← Cardinal.eq, Cardinal.mk_ord_toType, hcard_cantor, heq]
  let e : κ.ord.ToType ≃ (ℕ → Bool) := Classical.choice hequiv
  let A : (Order.succ κ).ord.ToType → ℕ → Set κ.ord.ToType :=
    fun ξ m => {α | e (F ξ α) m = true}
  let Φ : (Order.succ κ).ord.ToType → (ℕ → Set ℕ) :=
    fun ξ m => {n : ℕ | B n \ A ξ m ∈ K}
  have hcard_target : Cardinal.mk (ℕ → Set ℕ) = Cardinal.continuum := by
    simp [Cardinal.mk_set, Cardinal.two_power_aleph0, Cardinal.continuum_power_aleph0]
  have hnotinj : ¬ Function.Injective Φ := by
    intro hinj
    have hle1 : Cardinal.mk (Order.succ κ).ord.ToType ≤ Cardinal.mk (ℕ → Set ℕ) :=
      Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_ord_toType, hcard_target, ← heq] at hle1
    exact not_lt_of_ge hle1 (Order.lt_succ κ)
  have hex : ∃ ξ η : (Order.succ κ).ord.ToType, ξ < η ∧ Φ ξ = Φ η := by
    by_contra hall
    push Not at hall
    apply hnotinj
    intro ξ η hΦ
    rcases lt_trichotomy ξ η with hlt | rfl | hgt'
    · exact absurd hΦ (hall ξ η hlt)
    · rfl
    · exact absurd hΦ.symm (hall η ξ hgt')
  obtain ⟨ξ, η, hξη, hΦ⟩ := hex
  obtain ⟨α0, hα0⟩ := hF ξ η hξη
  have hdiff : ∀ m : ℕ, (A ξ m \ A η m) ∪ (A η m \ A ξ m) ∈ K := by
    intro m
    have hξ := approx_by_B hgt hmono hcomp B hB hBdense (A ξ m)
    have hη := approx_by_B hgt hmono hcomp B hB hBdense (A η m)
    have hD : ({n : ℕ | B n \ A ξ m ∈ K} : Set ℕ) = {n : ℕ | B n \ A η m ∈ K} :=
      congrFun hΦ m
    let U : Set κ.ord.ToType := ⋃ n ∈ ({n : ℕ | B n \ A ξ m ∈ K} : Set ℕ), B n
    have hUeq : U = ⋃ n ∈ ({n : ℕ | B n \ A η m ∈ K} : Set ℕ), B n := by
      ext x
      simp only [U, mem_iUnion]
      constructor
      · rintro ⟨n, hn, hxn⟩
        exact ⟨n, (Set.ext_iff.mp hD n).mp hn, hxn⟩
      · rintro ⟨n, hn, hxn⟩
        exact ⟨n, (Set.ext_iff.mp hD n).mpr hn, hxn⟩
    have h1 : A ξ m \ A η m ∈ K := by
      have hsub : A ξ m \ A η m ⊆ (A ξ m \ U) ∪ (U \ A η m) := by
        intro x hx
        by_cases hxU : x ∈ U
        · exact Or.inr ⟨hxU, hx.2⟩
        · exact Or.inl ⟨hx.1, hxU⟩
      have hUη : U \ A η m ∈ K := by
        rw [hUeq]
        exact hη.1
      exact hmono _ _ hsub (union_mem hgt hcomp hξ.2 hUη)
    have h2 : A η m \ A ξ m ∈ K := by
      have hsub : A η m \ A ξ m ⊆ (A η m \ U) ∪ (U \ A ξ m) := by
        intro x hx
        by_cases hxU : x ∈ U
        · exact Or.inr ⟨hxU, hx.2⟩
        · exact Or.inl ⟨hx.1, hxU⟩
      have hηU : A η m \ U ∈ K := by
        rw [hUeq]
        exact hη.2
      exact hmono _ _ hsub (union_mem hgt hcomp hηU hξ.1)
    exact union_mem hgt hcomp h1 h2
  let N : Set κ.ord.ToType :=
    (⋃ m : ℕ, (A ξ m \ A η m) ∪ (A η m \ A ξ m)) ∪ Set.Iic α0
  have hNK : N ∈ K :=
    union_mem hgt hcomp (iUnion_nat_mem hgt hcomp _ hdiff) (Iic_mem hgt hcomp hatom α0)
  have hne : (Nᶜ : Set κ.ord.ToType).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    rw [← h] at huniv
    exact huniv hNK
  obtain ⟨α, hαN⟩ := hne
  have hα_gt : α0 < α := lt_of_not_ge (fun hle' => hαN (Or.inr hle'))
  have hlt_val : F ξ α < F η α := hα0 α hα_gt
  have heq_e : e (F ξ α) = e (F η α) := by
    funext m
    have hm : α ∉ (A ξ m \ A η m) ∪ (A η m \ A ξ m) := by
      intro hmem
      exact hαN (Or.inl (Set.mem_iUnion.mpr ⟨m, hmem⟩))
    have hiff : e (F ξ α) m = true ↔ e (F η α) m = true := by
      constructor
      · intro h1
        by_contra h2
        exact hm (Or.inl ⟨h1, h2⟩)
      · intro h2
        by_contra h1
        exact hm (Or.inr ⟨h2, h1⟩)
    cases h1 : e (F ξ α) m <;> cases h2 : e (F η α) m <;> simp_all
  have heq_val : F ξ α = F η α := e.injective heq_e
  exact (ne_of_lt hlt_val) heq_val

end OMA.P_mo_396784_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_396784_R1_H3_R1_H2_R1.H1 := by
  intro κ K hgt hreg _hlim hle huniv hmono hcomp hnorm hatom hdense
  obtain ⟨B, hB, hBdense⟩ := hdense
  exact ⟨OMA.P_mo_396784_R1_H3_R1_H2_R1_H1.lt_continuum
      hgt hreg hle huniv hmono hcomp hatom B hB hBdense,
    OMA.P_mo_396784_R1_H3_R1_H2_R1_H1.regressive_bounded
      hgt hreg hmono hcomp hnorm B hB hBdense⟩
