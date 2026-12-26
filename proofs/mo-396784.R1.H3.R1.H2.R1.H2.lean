import OMAReductions.R_mo_396784_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_396784_R1_H3_R1_H2_R1_H2

open Cardinal Ordinal Set

private lemma empty_mem {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K) :
    (∅ : Set κ.ord.ToType) ∈ K := by
  have h0 : Cardinal.mk PEmpty.{1} < κ := by
    rw [Cardinal.mk_eq_zero]
    exact lt_trans Cardinal.aleph0_pos hgt
  simpa using hcomp PEmpty.{1} h0 PEmpty.elim (fun i => i.elim)

private lemma union_mem {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    {s t : Set κ.ord.ToType} (hs : s ∈ K) (ht : t ∈ K) : s ∪ t ∈ K := by
  have h2 : Cardinal.mk Bool < κ :=
    lt_trans (Cardinal.lt_aleph0_of_finite Bool) hgt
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

private noncomputable def splitLeft {κ : Cardinal.{0}} (K : Set (Set κ.ord.ToType))
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) (n : ℕ) (S : Set κ.ord.ToType) : Set κ.ord.ToType := by
  classical
  exact if S ∩ B n ∉ K ∧ S \ B n ∉ K then S ∩ B n
    else if h : S ∉ K then Classical.choose (hatom S h)
    else ∅

private lemma splitLeft_spec {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) (n : ℕ) {S : Set κ.ord.ToType} (hS : S ∉ K) :
    splitLeft K hatom B n S ⊆ S ∧
    splitLeft K hatom B n S ∉ K ∧
    S \ splitLeft K hatom B n S ∉ K := by
  classical
  unfold splitLeft
  split_ifs with h1
  · refine ⟨Set.inter_subset_left, h1.1, ?_⟩
    have hdiff : S \ (S ∩ B n) = S \ B n := by
      ext x; simp
    rw [hdiff]
    exact h1.2
  · exact Classical.choose_spec (hatom S hS)

private noncomputable def treeSet {κ : Cardinal.{0}} (K : Set (Set κ.ord.ToType))
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) : ∀ n : ℕ, (Fin n → Bool) → Set κ.ord.ToType
  | 0, _ => Set.univ
  | n + 1, v =>
      let S := treeSet K hatom B n (fun i => v i.castSucc)
      let t := splitLeft K hatom B n S
      if v (Fin.last n) then t else S \ t

private lemma treeSet_not_mem {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (huniv : Set.univ ∉ K)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) :
    ∀ (n : ℕ) (v : Fin n → Bool), treeSet K hatom B n v ∉ K := by
  intro n
  induction n with
  | zero =>
      intro _
      exact huniv
  | succ n ih =>
      intro v
      dsimp [treeSet]
      have hS : treeSet K hatom B n (fun i => v i.castSucc) ∉ K := ih _
      have hsp := splitLeft_spec hatom B n hS
      cases hlast : v (Fin.last n)
      · simpa [hlast] using hsp.2.2
      · simpa [hlast] using hsp.2.1

private def snocBool {n : ℕ} (v : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.lastCases b v

private lemma snocBool_castSucc {n : ℕ} (v : Fin n → Bool) (b : Bool) (i : Fin n) :
    snocBool v b i.castSucc = v i :=
  Fin.lastCases_castSucc i

private lemma snocBool_last {n : ℕ} (v : Fin n → Bool) (b : Bool) :
    snocBool v b (Fin.last n) = b :=
  Fin.lastCases_last

private lemma treeSet_prefix {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (huniv : Set.univ ∉ K)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) (n : ℕ) (v : Fin (n + 1) → Bool) :
    treeSet K hatom B (n + 1) v ⊆ treeSet K hatom B n (fun i => v i.castSucc) := by
  dsimp [treeSet]
  have hS : treeSet K hatom B n (fun i => v i.castSucc) ∉ K :=
    treeSet_not_mem huniv hatom B n _
  have hsp := splitLeft_spec hatom B n hS
  cases hlast : v (Fin.last n)
  · simp
  · simpa [hlast] using hsp.1

private lemma treeSet_le {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (huniv : Set.univ ∉ K)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) {m n : ℕ} (hmn : m ≤ n) (v : Fin n → Bool) :
    treeSet K hatom B n v ⊆ treeSet K hatom B m (fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm
      exact subset_rfl
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact subset_rfl
      · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
        refine Subset.trans (treeSet_prefix huniv hatom B n v) ?_
        exact ih hmn' (fun i => v i.castSucc)

private lemma treeSet_cover {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) :
    ∀ (n : ℕ) (x : κ.ord.ToType), ∃ v : Fin n → Bool, x ∈ treeSet K hatom B n v := by
  intro n
  induction n with
  | zero =>
      intro x
      exact ⟨Fin.elim0, trivial⟩
  | succ n ih =>
      intro x
      obtain ⟨w, hw⟩ := ih x
      by_cases ht : x ∈ splitLeft K hatom B n (treeSet K hatom B n w)
      · refine ⟨snocBool w true, ?_⟩
        dsimp [treeSet]
        have h1 : (fun i : Fin n => snocBool w true i.castSucc) = w := by
          funext i; exact snocBool_castSucc w true i
        rw [h1, snocBool_last]
        simpa using ht
      · refine ⟨snocBool w false, ?_⟩
        dsimp [treeSet]
        have h1 : (fun i : Fin n => snocBool w false i.castSucc) = w := by
          funext i; exact snocBool_castSucc w false i
        rw [h1, snocBool_last]
        exact ⟨hw, ht⟩

private lemma treeSet_unique {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (huniv : Set.univ ∉ K)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) :
    ∀ (n : ℕ) {v1 v2 : Fin n → Bool} {x : κ.ord.ToType},
      x ∈ treeSet K hatom B n v1 → x ∈ treeSet K hatom B n v2 → v1 = v2 := by
  intro n
  induction n with
  | zero =>
      intro v1 v2 _ _ _
      funext i
      exact i.elim0
  | succ n ih =>
      intro v1 v2 x hx1 hx2
      have hp1 : x ∈ treeSet K hatom B n (fun i => v1 i.castSucc) :=
        treeSet_prefix huniv hatom B n v1 hx1
      have hp2 : x ∈ treeSet K hatom B n (fun i => v2 i.castSucc) :=
        treeSet_prefix huniv hatom B n v2 hx2
      have hinit : (fun i : Fin n => v1 i.castSucc) = (fun i : Fin n => v2 i.castSucc) :=
        ih hp1 hp2
      have hlast : v1 (Fin.last n) = v2 (Fin.last n) := by
        dsimp [treeSet] at hx1 hx2
        rw [hinit] at hx1
        cases hb1 : v1 (Fin.last n) <;> cases hb2 : v2 (Fin.last n)
        · rfl
        · simp [hb1] at hx1
          simp [hb2] at hx2
          exact absurd hx2 hx1.2
        · simp [hb1] at hx1
          simp [hb2] at hx2
          exact absurd hx1 hx2.2
        · rfl
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hlast
      · exact congrFun hinit j

private lemma main_H2 {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    (hgt : Cardinal.aleph0 < κ)
    (huniv : Set.univ ∉ K)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hnorm : ∀ s : Set κ.ord.ToType, s ∉ K →
      ∀ f : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, f x < x) →
        ∃ δ : κ.ord.ToType, {x ∈ s | f x = δ} ∉ K)
    (hatom : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K)
    (B : ℕ → Set κ.ord.ToType) (hB : ∀ n, B n ∉ K)
    (hBdense : ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K) :
    ∃ π : κ.ord.ToType → (ℕ → Bool),
      (∀ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K) ∧
      (∀ s : Set κ.ord.ToType, s ∉ K →
        ∃ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} \ s ∈ K) ∧
      (∀ s : Set κ.ord.ToType, ∃ D : Set (List Bool),
        (s \ ⋃ l ∈ D, {x | ∀ i : Fin l.length, π x i.val = l.get i}) ∈ K ∧
        ((⋃ l ∈ D, {x | ∀ i : Fin l.length, π x i.val = l.get i}) \ s) ∈ K) ∧
      (∀ F : Set (ℕ → Bool),
        (∀ l : List Bool, ∃ l' : List Bool, l <+: l' ∧
          ∀ y ∈ F, ∃ i : Fin l'.length, y i.val ≠ l'.get i) →
        π ⁻¹' F ∈ K) ∧
      (∃ N ∈ K, Set.InjOn π Nᶜ) := by
  classical
  let π : κ.ord.ToType → (ℕ → Bool) := fun x n =>
    (Classical.choose (treeSet_cover hatom B (n + 1) x)) (Fin.last n)
  have hmem_iff : ∀ (n : ℕ) (v : Fin n → Bool) (x : κ.ord.ToType),
      x ∈ treeSet K hatom B n v ↔ ∀ i : Fin n, π x i.val = v i := by
    intro n v x
    constructor
    · intro hx i
      have hle : i.val + 1 ≤ n := i.isLt
      have hx1 : x ∈ treeSet K hatom B (i.val + 1)
          (fun j => v ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) :=
        treeSet_le huniv hatom B hle v hx
      have hx2 : x ∈ treeSet K hatom B (i.val + 1)
          (Classical.choose (treeSet_cover hatom B (i.val + 1) x)) :=
        Classical.choose_spec (treeSet_cover hatom B (i.val + 1) x)
      have heq := treeSet_unique huniv hatom B (i.val + 1) hx2 hx1
      have hlast := congrFun heq (Fin.last i.val)
      simpa [π] using hlast
    · intro hall
      obtain ⟨w, hw⟩ := treeSet_cover hatom B n x
      have hweq : w = v := by
        funext i
        have h1 : π x i.val = w i := by
          have hle : i.val + 1 ≤ n := i.isLt
          have hx1 : x ∈ treeSet K hatom B (i.val + 1)
              (fun j => w ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) :=
            treeSet_le huniv hatom B hle w hw
          have hx2 : x ∈ treeSet K hatom B (i.val + 1)
              (Classical.choose (treeSet_cover hatom B (i.val + 1) x)) :=
            Classical.choose_spec (treeSet_cover hatom B (i.val + 1) x)
          have heq := treeSet_unique huniv hatom B (i.val + 1) hx2 hx1
          simpa [π] using congrFun heq (Fin.last i.val)
        rw [← h1, hall i]
      rwa [hweq] at hw
  have hcyl_eq : ∀ l : List Bool,
      {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} =
      treeSet K hatom B l.length (fun i => l.get i) := by
    intro l
    ext x
    exact (hmem_iff l.length (fun i => l.get i) x).symm
  have hcyl_pos : ∀ l : List Bool,
      {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K := by
    intro l
    rw [hcyl_eq]
    exact treeSet_not_mem huniv hatom B l.length _
  have hcyl_ofFn : ∀ {m : ℕ} (u : Fin m → Bool),
      {x : κ.ord.ToType | ∀ i : Fin (List.ofFn u).length, π x i.val = (List.ofFn u).get i} =
      treeSet K hatom B m u := by
    intro m u
    ext x
    rw [hmem_iff]
    constructor
    · intro h i
      have hi : i.val < (List.ofFn u).length := by rw [List.length_ofFn]; exact i.isLt
      have h1 := h ⟨i.val, hi⟩
      rw [List.get_eq_getElem, List.getElem_ofFn] at h1
      exact h1
    · intro h i
      have hi : i.val < m := lt_of_lt_of_eq i.isLt List.length_ofFn
      rw [List.get_eq_getElem, List.getElem_ofFn]
      exact h ⟨i.val, hi⟩
  have hcyl_dense : ∀ s : Set κ.ord.ToType, s ∉ K →
      ∃ l : List Bool, {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} \ s ∈ K := by
    intro s hs
    obtain ⟨n, hn⟩ := hBdense s hs
    have hex_v : ∃ v : Fin n → Bool, treeSet K hatom B n v ∩ B n ∉ K := by
      by_contra hall
      push Not at hall
      have hfin : Cardinal.mk (Fin n → Bool) < κ :=
        lt_trans (Cardinal.lt_aleph0_of_finite (Fin n → Bool)) hgt
      have hun := hcomp (Fin n → Bool) hfin (fun v => treeSet K hatom B n v ∩ B n) hall
      have hsub : B n ⊆ ⋃ v : Fin n → Bool, treeSet K hatom B n v ∩ B n := by
        intro x hx
        obtain ⟨v, hv⟩ := treeSet_cover hatom B n x
        exact mem_iUnion.mpr ⟨v, hv, hx⟩
      exact hB n (hmono _ _ hsub hun)
    obtain ⟨v, hv⟩ := hex_v
    by_cases hdiff : treeSet K hatom B n v \ B n ∈ K
    · refine ⟨List.ofFn v, ?_⟩
      rw [hcyl_ofFn v]
      refine hmono _ _ ?_ (union_mem hgt hcomp hdiff hn)
      intro x hx
      by_cases hxB : x ∈ B n
      · exact Or.inr ⟨hxB, hx.2⟩
      · exact Or.inl ⟨hx.1, hxB⟩
    · let w : Fin (n + 1) → Bool := snocBool v true
      refine ⟨List.ofFn w, ?_⟩
      rw [hcyl_ofFn w]
      have htw : treeSet K hatom B (n + 1) w = treeSet K hatom B n v ∩ B n := by
        dsimp [treeSet, w]
        have h1 : (fun i : Fin n => snocBool v true i.castSucc) = v := by
          funext i; exact snocBool_castSucc v true i
        rw [h1, snocBool_last]
        simp only [↓reduceIte, splitLeft]
        rw [if_pos ⟨hv, hdiff⟩]
      rw [htw]
      refine hmono _ _ ?_ hn
      intro x hx
      exact ⟨hx.1.2, hx.2⟩
  have hopen : ∀ s : Set κ.ord.ToType, ∃ D : Set (List Bool),
      (s \ ⋃ l ∈ D, {x | ∀ i : Fin l.length, π x i.val = l.get i}) ∈ K ∧
      ((⋃ l ∈ D, {x | ∀ i : Fin l.length, π x i.val = l.get i}) \ s) ∈ K := by
    intro s
    let D : Set (List Bool) := {l | {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} \ s ∈ K}
    refine ⟨D, ?_, ?_⟩
    · by_contra hnot
      obtain ⟨l, hl⟩ := hcyl_dense _ hnot
      have hlD : l ∈ D := by
        refine hmono _ _ ?_ hl
        intro x hx
        exact ⟨hx.1, fun hxs => hx.2 hxs.1⟩
      have hsub : {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} ⊆
          ⋃ m ∈ D, {x | ∀ i : Fin m.length, π x i.val = m.get i} := by
        intro x hx
        exact mem_biUnion hlD hx
      have hlK : {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} ∈ K := by
        refine hmono _ _ ?_ hl
        intro x hx
        exact ⟨hx, fun hxs => hxs.2 (hsub hx)⟩
      exact hcyl_pos l hlK
    · have hcnt : Cardinal.mk (List Bool) < κ :=
        lt_of_le_of_lt Cardinal.mk_le_aleph0 hgt
      have hsub : ((⋃ l ∈ D, {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i}) \ s) ⊆
          ⋃ l : List Bool, if l ∈ D then
            {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} \ s else ∅ := by
        intro x hx
        rcases hx with ⟨hxU, hxs⟩
        simp only [mem_iUnion] at hxU ⊢
        rcases hxU with ⟨l, hlD, hxl⟩
        refine ⟨l, ?_⟩
        rw [if_pos hlD]
        exact ⟨hxl, hxs⟩
      refine hmono _ _ hsub (hcomp (List Bool) hcnt _ (fun l => ?_))
      split_ifs with hl
      · exact hl
      · exact empty_mem hgt hcomp
  have hnwd : ∀ F : Set (ℕ → Bool),
      (∀ l : List Bool, ∃ l' : List Bool, l <+: l' ∧
        ∀ y ∈ F, ∃ i : Fin l'.length, y i.val ≠ l'.get i) →
      π ⁻¹' F ∈ K := by
    intro F hF
    by_contra hnot
    obtain ⟨l, hl⟩ := hcyl_dense (π ⁻¹' F) hnot
    obtain ⟨l', hpref, hdisj⟩ := hF l
    obtain ⟨r, rfl⟩ := hpref
    have hsub : {x : κ.ord.ToType | ∀ i : Fin (l ++ r).length, π x i.val = (l ++ r).get i} ⊆
        {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} \ (π ⁻¹' F) := by
      intro x hx
      constructor
      · intro i
        have hi : i.val < (l ++ r).length := by
          simp only [List.length_append]
          exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
        have h1 := hx ⟨i.val, hi⟩
        simpa [List.get_eq_getElem, List.getElem_append_left i.isLt] using h1
      · intro hxF
        obtain ⟨i, hi⟩ := hdisj (π x) hxF
        exact hi (hx i)
    exact hcyl_pos (l ++ r) (hmono _ _ hsub hl)
  have hsing : ∀ y : ℕ → Bool, π ⁻¹' {y} ∈ K := by
    intro y
    apply hnwd {y}
    intro l
    refine ⟨l ++ [!y l.length], ⟨[!y l.length], rfl⟩, ?_⟩
    intro z hz
    rw [mem_singleton_iff] at hz
    subst hz
    refine ⟨⟨l.length, by simp⟩, ?_⟩
    simp
  have hinj : ∃ N ∈ K, Set.InjOn π Nᶜ := by
    let N : Set κ.ord.ToType := {β | ∃ α < β, π α = π β}
    have hNK : N ∈ K := by
      by_contra hN
      let f : κ.ord.ToType → κ.ord.ToType := fun β =>
        if h : ∃ α < β, π α = π β then Classical.choose h else β
      have hf : ∀ β ∈ N, f β < β := by
        intro β hβ
        have hβ' : ∃ α < β, π α = π β := hβ
        dsimp [f]
        rw [dif_pos hβ']
        exact (Classical.choose_spec hβ').1
      obtain ⟨δ, hδ⟩ := hnorm N hN f hf
      have hsub : {β ∈ N | f β = δ} ⊆ π ⁻¹' {π δ} := by
        intro β hβ
        rcases hβ with ⟨hβN, hfβ⟩
        have hβN' : ∃ α < β, π α = π β := hβN
        have hspec : π (Classical.choose hβN') = π β := (Classical.choose_spec hβN').2
        have hch : Classical.choose hβN' = δ := by
          dsimp [f] at hfβ
          rw [dif_pos hβN'] at hfβ
          exact hfβ
        rw [hch] at hspec
        exact hspec.symm
      exact hδ (hmono _ _ hsub (hsing (π δ)))
    refine ⟨N, hNK, ?_⟩
    intro α hα β hβ hπ
    rcases lt_trichotomy α β with hlt | rfl | hgt'
    · exact absurd ⟨α, hlt, hπ⟩ hβ
    · rfl
    · exact absurd ⟨β, hgt', hπ.symm⟩ hα
  exact ⟨π, hcyl_pos, hcyl_dense, hopen, hnwd, hinj⟩

end OMA.P_mo_396784_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_396784_R1_H3_R1_H2_R1.H2 := by
  intro κ K hgt _hreg _hlim _hle huniv hmono hcomp hnorm hatom hdense
  obtain ⟨B, hB, hBdense⟩ := hdense
  exact OMA.P_mo_396784_R1_H3_R1_H2_R1_H2.main_H2
    hgt huniv hmono hcomp hnorm hatom B hB hBdense
