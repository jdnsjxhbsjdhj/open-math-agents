-- Credit: @bigdegenenergy
import OMAReductions.R_mo_396784_R1_H3_R1
import Mathlib

-- Proof of mo-396784.R1.H3.R1.H1
-- Credit: @longvvy

/-!
Proof of `mo-396784.R1.H3.R1.H1`: Solovay's normal ideal theorem for atomless,
countably dense, `κ`-complete ideals on a weakly inaccessible cardinal `κ ≤ continuum`.

1. Transport `J` along a bijection `κ.out ≃ α := κ.ord.ToType` to an ideal `I` on `α`.
   Atomlessness and `κ`-completeness imply `∅ ∈ I` and every singleton `{x} ∈ I`.
2. Find an `I`-positive set `S ∉ I` and a function `f : α → α` that is `I`-incompressible on `S`
   (`∀ δ, {x ∈ S | f x = δ} ∈ I`, and every regressive `h < f` on any `I`-positive `T ⊆ S`
   is constant on an `I`-positive subset). Otherwise, countable density patches local pressing
   functions into a global `I`-almost-everywhere strictly decreasing sequence `f_0 > f_1 > ⋯`,
   contradicting well-foundedness of `α = κ.ord.ToType` at any point in `⋂ k, U_k`.
3. Define the pushforward ideal `K := { X | S ∩ f ⁻¹' X ∈ I }`. It is immediately proper,
   downward-closed, `κ`-complete, and normal (Fodor property).
4. Atomlessness of `K` follows from `κ ≤ continuum = |ℕ → Bool|`: splitting an atom along
   each coordinate produces a countable intersection of size at most `1`, contradicting `{y} ∈ K`.
5. Countable density of `K` follows from the countable chain condition inherited from `I`:
   for each `n : ℕ` with `B n ∩ S ∉ I`, a Zorn-maximal pairwise `K`-disjoint family `ℳ_n` of
   `K`-positive sets whose preimages are `I`-disjoint from `B n ∩ S` is countable, so setting
   `C n := (⋃ Y ∈ ℳ_n, Y)ᶜ` yields a countable dense family for `K`.
-/

private lemma empty_mem_of_comp {α : Type} {κ : Cardinal.{0}} {I : Set (Set α)}
    (hκ : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ → ∀ f : ι → Set α, (∀ i, f i ∈ I) → (⋃ i, f i) ∈ I) :
    (∅ : Set α) ∈ I := by
  have h0 : Cardinal.mk PEmpty.{1} < κ := by
    rw [Cardinal.mk_eq_zero]
    exact lt_trans Cardinal.aleph0_pos hκ
  simpa using hcomp PEmpty.{1} h0 (fun i => PEmpty.elim i) (fun i => PEmpty.elim i)

private lemma union_mem_of_comp {α : Type} {κ : Cardinal.{0}} {I : Set (Set α)}
    (hκ : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ → ∀ f : ι → Set α, (∀ i, f i ∈ I) → (⋃ i, f i) ∈ I)
    {s t : Set α} (hs : s ∈ I) (ht : t ∈ I) : s ∪ t ∈ I := by
  have h2 : Cardinal.mk Bool < κ := by
    have : Cardinal.mk Bool < Cardinal.aleph0 := Cardinal.mk_lt_aleph0
    exact lt_trans this hκ
  have hu := hcomp Bool h2 (fun b => if b then s else t) (fun b => by cases b <;> assumption)
  have heq : (⋃ b : Bool, if b then s else t) = s ∪ t := by
    ext x
    simp [or_comm]
  rwa [heq] at hu

private lemma iUnion_nat_mem_of_comp {α : Type} {κ : Cardinal.{0}} {I : Set (Set α)}
    (hκ : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ → ∀ f : ι → Set α, (∀ i, f i ∈ I) → (⋃ i, f i) ∈ I)
    (f : ℕ → Set α) (hf : ∀ n, f n ∈ I) : (⋃ n, f n) ∈ I := by
  have hnat : Cardinal.mk ℕ < κ := by simpa [Cardinal.mk_nat] using hκ
  exact hcomp ℕ hnat f hf

private lemma singleton_mem_of_atomless {α : Type} {κ : Cardinal.{0}} {I : Set (Set α)}
    (hκ : Cardinal.aleph0 < κ)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ → ∀ f : ι → Set α, (∀ i, f i ∈ I) → (⋃ i, f i) ∈ I)
    (hatom : ∀ s : Set α, s ∉ I → ∃ t ⊆ s, t ∉ I ∧ s \ t ∉ I) (x : α) :
    ({x} : Set α) ∈ I := by
  by_contra hx
  obtain ⟨t, hts, ht, hst⟩ := hatom {x} hx
  have hempty : (∅ : Set α) ∈ I := empty_mem_of_comp hκ hcomp
  rcases Set.subset_singleton_iff_eq.mp hts with rfl | rfl
  · exact ht hempty
  · simp [hempty] at hst

theorem OMA.solution : OMA.R_mo_396784_R1_H3_R1.H1 := by
  classical
  intro κ J hgt hreg hlim hle huniv hmono hcomp hatom ⟨A, hA_pos, hA_dense⟩
  let α : Type := κ.ord.ToType
  have hmk_α : Cardinal.mk α = κ := by
    have h1 : (Ordinal.type ((· < ·) : α → α → Prop)).card = Cardinal.mk α :=
      Ordinal.card_type (· < ·)
    have h2 : Ordinal.type ((· < ·) : α → α → Prop) = κ.ord := Ordinal.type_toType κ.ord
    rw [h2, Cardinal.card_ord] at h1
    exact h1.symm
  have he_nonempty : Nonempty (κ.out ≃ α) :=
    Cardinal.eq.mp (by rw [Cardinal.mk_out, hmk_α])
  let e : κ.out ≃ α := Classical.choice he_nonempty
  let I : Set (Set α) := { s | e ⁻¹' s ∈ J }
  have hI_univ : Set.univ ∉ I := by simpa [I] using huniv
  have hI_mono : ∀ s t : Set α, s ⊆ t → t ∈ I → s ∈ I :=
    fun s t hst ht => hmono _ _ (Set.preimage_mono hst) ht
  have hI_comp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set α, (∀ i, f i ∈ I) → (⋃ i, f i) ∈ I := by
    intro ι hι f hf
    change e ⁻¹' (⋃ i, f i) ∈ J
    rw [Set.preimage_iUnion]
    exact hcomp ι hι (fun i => e ⁻¹' f i) hf
  have hI_atom : ∀ s : Set α, s ∉ I → ∃ t ⊆ s, t ∉ I ∧ s \ t ∉ I := by
    intro s hs
    obtain ⟨u, hus, hu, hsu⟩ := hatom (e ⁻¹' s) hs
    refine ⟨e '' u, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact hus hy
    · simpa [I, Set.preimage_image_eq _ e.injective] using hu
    · have hpre : e ⁻¹' (s \ e '' u) = (e ⁻¹' s) \ u := by
        ext y; simp [Set.mem_image, e.injective.eq_iff]
      simpa [I, hpre] using hsu
  let B : ℕ → Set α := fun n => e '' A n
  have hB_pos : ∀ n, B n ∉ I := by
    intro n
    simpa [I, B, Set.preimage_image_eq _ e.injective] using hA_pos n
  have hB_dense : ∀ s : Set α, s ∉ I → ∃ n, B n \ s ∈ I := by
    intro s hs
    obtain ⟨n, hn⟩ := hA_dense (e ⁻¹' s) hs
    refine ⟨n, ?_⟩
    have hpre : e ⁻¹' (B n \ s) = A n \ (e ⁻¹' s) := by
      ext y; simp [B, Set.mem_image, e.injective.eq_iff]
    simpa [I, hpre] using hn
  have hI_empty : (∅ : Set α) ∈ I := empty_mem_of_comp hgt hI_comp
  have hI_sing : ∀ x : α, ({x} : Set α) ∈ I := singleton_mem_of_atomless hgt hI_comp hI_atom
  have hI_union : ∀ {s t : Set α}, s ∈ I → t ∈ I → s ∪ t ∈ I :=
    fun hs ht => union_mem_of_comp hgt hI_comp hs ht
  -- Step 1: Existence of an I-incompressible function (S, f)
  let Unbounded (S : Set α) (f : α → α) : Prop := ∀ δ : α, { x ∈ S | f x = δ } ∈ I
  let Incomp (S : Set α) (f : α → α) : Prop :=
    S ∉ I ∧ Unbounded S f ∧
    ∀ T ⊆ S, T ∉ I → ∀ h : α → α, (∀ x ∈ T, h x < f x) → ∃ δ : α, { x ∈ T | h x = δ } ∉ I
  have hex_incomp : ∃ S f, Incomp S f := by
    by_contra hno
    push Not at hno
    have hstep : ∀ f : α → α, Unbounded Set.univ f →
        ∃ (g : α → α) (U : Set α), Uᶜ ∈ I ∧ (∀ x ∈ U, g x < f x) ∧ Unbounded Set.univ g := by
      intro f hf_unb
      have hloc : ∀ n : ℕ, ∃ (T : Set α) (h : α → α),
          T ⊆ B n ∧ T ∉ I ∧ (∀ x ∈ T, h x < f x) ∧ Unbounded T h := by
        intro n
        have hfB : Unbounded (B n) f := fun δ =>
          hI_mono { x ∈ B n | f x = δ } { x ∈ Set.univ | f x = δ }
            (fun x hx => ⟨Set.mem_univ x, hx.2⟩) (hf_unb δ)
        have hnot : ¬ Incomp (B n) f := hno (B n) f
        unfold Incomp at hnot
        push Not at hnot
        obtain ⟨T, hTB, hTpos, h, hlt, hunb⟩ := hnot (hB_pos n) hfB
        exact ⟨T, h, hTB, hTpos, hlt, hunb⟩
      choose T h hTB hTpos hlt hunb using hloc
      let U : Set α := ⋃ n, T n
      have hUc : Uᶜ ∈ I := by
        by_contra hUc_pos
        obtain ⟨n, hn⟩ := hB_dense Uᶜ hUc_pos
        have hsub : T n ⊆ B n \ Uᶜ := by
          intro x hx
          exact ⟨hTB n hx, fun hnot => hnot (Set.mem_iUnion.mpr ⟨n, hx⟩)⟩
        exact hTpos n (hI_mono _ _ hsub hn)
      let g : α → α := fun x =>
        if hx : x ∈ U then h (Nat.find (Set.mem_iUnion.mp hx)) x else f x
      refine ⟨g, U, hUc, ?_, ?_⟩
      · intro x hx
        simp only [g, dif_pos hx]
        exact hlt _ x (Nat.find_spec (Set.mem_iUnion.mp hx))
      · intro δ
        have hsub : { x ∈ Set.univ | g x = δ } ⊆ Uᶜ ∪ ⋃ n, { x ∈ T n | h n x = δ } := by
          intro x hx
          by_cases hxU : x ∈ U
          · right
            refine Set.mem_iUnion.mpr ⟨Nat.find (Set.mem_iUnion.mp hxU), ?_⟩
            refine ⟨Nat.find_spec (Set.mem_iUnion.mp hxU), ?_⟩
            have hgx : g x = δ := hx.2
            simpa only [g, dif_pos hxU] using hgx
          · exact Or.inl hxU
        refine hI_mono _ _ hsub (hI_union hUc (iUnion_nat_mem_of_comp hgt hI_comp _ ?_))
        intro n
        exact hunb n δ
    have hid_unb : Unbounded Set.univ (id : α → α) := by
      intro δ
      have hsub : { x ∈ (Set.univ : Set α) | id x = δ } ⊆ ({δ} : Set α) := by
        intro x hx; exact hx.2
      exact hI_mono _ _ hsub (hI_sing δ)
    let state := { f : α → α // Unbounded Set.univ f }
    let nextState : state → state × Set α := fun s =>
      let h := hstep s.1 s.2
      (⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).2.2⟩,
       Classical.choose (Classical.choose_spec h))
    let seq : ℕ → state := fun k => Nat.rec ⟨id, hid_unb⟩ (fun _ s => (nextState s).1) k
    let U : ℕ → Set α := fun k => (nextState (seq k)).2
    have hUc : ∀ k, (U k)ᶜ ∈ I := fun k =>
      (Classical.choose_spec (Classical.choose_spec (hstep (seq k).1 (seq k).2))).1
    have hdec : ∀ k, ∀ x ∈ U k, (seq (k + 1)).1 x < (seq k).1 x := fun k =>
      (Classical.choose_spec (Classical.choose_spec (hstep (seq k).1 (seq k).2))).2.1
    have hcompl_in : (⋂ k, U k)ᶜ ∈ I := by
      rw [Set.compl_iInter]
      exact iUnion_nat_mem_of_comp hgt hI_comp (fun k => (U k)ᶜ) hUc
    have hne : (⋂ k, U k).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      have : (⋂ k, U k)ᶜ = Set.univ := by rw [hem, Set.compl_empty]
      rw [this] at hcompl_in
      exact hI_univ hcompl_in
    obtain ⟨x, hx⟩ := hne
    have hxU : ∀ k, x ∈ U k := Set.mem_iInter.mp hx
    let vals : Set α := Set.range (fun k => (seq k).1 x)
    have hvals_ne : vals.Nonempty := ⟨(seq 0).1 x, 0, rfl⟩
    let m : α := WellFounded.min wellFounded_lt vals hvals_ne
    have hm_mem : m ∈ vals := WellFounded.min_mem wellFounded_lt vals hvals_ne
    obtain ⟨k, hk⟩ := hm_mem
    have hlt_m : (seq (k + 1)).1 x < m := by
      rw [← hk]
      exact hdec k x (hxU k)
    exact WellFounded.not_lt_min wellFounded_lt vals (x := (seq (k + 1)).1 x) ⟨k + 1, rfl⟩ hlt_m
  -- Step 2: Pushforward ideal K = f_*(I ↾ S)
  obtain ⟨S, f, hS_pos, hf_unb, hf_incomp⟩ := hex_incomp
  let K : Set (Set α) := { X | S ∩ f ⁻¹' X ∈ I }
  have hK_univ : Set.univ ∉ K := by simpa [K] using hS_pos
  have hK_mono : ∀ s t : Set α, s ⊆ t → t ∈ K → s ∈ K := fun s t hst ht =>
    hI_mono _ _ (Set.inter_subset_inter_right S (Set.preimage_mono hst)) ht
  have hK_comp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ g : ι → Set α, (∀ i, g i ∈ K) → (⋃ i, g i) ∈ K := by
    intro ι hι g hg
    change S ∩ f ⁻¹' (⋃ i, g i) ∈ I
    rw [Set.preimage_iUnion, Set.inter_iUnion]
    exact hI_comp ι hι (fun i => S ∩ f ⁻¹' g i) hg
  have hK_empty : (∅ : Set α) ∈ K := empty_mem_of_comp hgt hK_comp
  have hK_union : ∀ {s t : Set α}, s ∈ K → t ∈ K → s ∪ t ∈ K :=
    fun hs ht => union_mem_of_comp hgt hK_comp hs ht
  have hK_sing : ∀ y : α, ({y} : Set α) ∈ K := fun y => hf_unb y
  -- Step 3: Normality (Fodor property)
  have hK_normal : ∀ X : Set α, X ∉ K →
      ∀ r : α → α, (∀ y ∈ X, r y < y) → ∃ δ : α, { y ∈ X | r y = δ } ∉ K := by
    intro X hX r hr
    let T : Set α := S ∩ f ⁻¹' X
    have hT_sub : T ⊆ S := Set.inter_subset_left
    have hT_pos : T ∉ I := hX
    have hrf : ∀ x ∈ T, r (f x) < f x := fun x hx => hr (f x) hx.2
    obtain ⟨δ, hδ⟩ := hf_incomp T hT_sub hT_pos (fun x => r (f x)) hrf
    refine ⟨δ, ?_⟩
    have heq : S ∩ f ⁻¹' { y ∈ X | r y = δ } = { x ∈ T | r (f x) = δ } := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, T]
      tauto
    change S ∩ f ⁻¹' { y ∈ X | r y = δ } ∉ I
    rwa [heq]
  -- Step 4: Atomlessness using κ ≤ continuum = |ℕ → Bool|
  have hK_atom : ∀ X : Set α, X ∉ K → ∃ Y ⊆ X, Y ∉ K ∧ X \ Y ∉ K := by
    intro X hX
    by_contra hat
    push Not at hat
    have hmk_bool_nat : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.two_power_aleph0]
    have hinj_ne : Nonempty (α ↪ (ℕ → Bool)) := by
      rw [← Cardinal.le_def, hmk_α, hmk_bool_nat]
      exact hle
    let ι : α ↪ (ℕ → Bool) := Classical.choice hinj_ne
    have hbit : ∀ n : ℕ, ∃ b : Bool, X \ { y ∈ X | ι y n = b } ∈ K := by
      intro n
      let X0 : Set α := { y ∈ X | ι y n = false }
      have hX0_sub : X0 ⊆ X := fun y hy => hy.1
      by_cases h0 : X0 ∈ K
      · refine ⟨true, ?_⟩
        have heq : X \ { y ∈ X | ι y n = true } = X0 := by
          ext y
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, X0]
          cases hyn : ι y n <;> simp
        rwa [heq]
      · exact ⟨false, hat X0 hX0_sub h0⟩
    choose b hb using hbit
    let Z : Set α := ⋂ n : ℕ, { y ∈ X | ι y n = b n }
    have hXZ : X \ Z ∈ K := by
      have heq : X \ Z = ⋃ n : ℕ, (X \ { y ∈ X | ι y n = b n }) := by
        ext y
        simp only [Z, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hyX, hnot⟩
          push Not at hnot
          obtain ⟨n, hn⟩ := hnot
          exact ⟨n, hyX, fun h => hn h.1 h.2⟩
        · rintro ⟨n, hyX, hnot⟩
          exact ⟨hyX, fun hall => hnot (hall n)⟩
      rw [heq]
      exact iUnion_nat_mem_of_comp hgt hK_comp _ hb
    have hZ_sub : Z.Subsingleton := by
      intro y₁ hy₁ y₂ hy₂
      apply ι.injective
      funext n
      have h1 : ι y₁ n = b n := (Set.mem_iInter.mp hy₁ n).2
      have h2 : ι y₂ n = b n := (Set.mem_iInter.mp hy₂ n).2
      rw [h1, h2]
    have hZ_in : Z ∈ K := by
      rcases hZ_sub.eq_empty_or_singleton with hZ0 | ⟨y, hZy⟩
      · rw [hZ0]; exact hK_empty
      · rw [hZy]; exact hK_sing y
    have hX_sub : X ⊆ Z ∪ (X \ Z) := fun y hy => by
      by_cases hyZ : y ∈ Z
      · exact Or.inl hyZ
      · exact Or.inr ⟨hy, hyZ⟩
    exact hX (hK_mono _ _ hX_sub (hK_union hZ_in hXZ))
  -- Step 5: Countable density of K via c.c.c. + Zorn maximal antichain
  have hK_ccc : ∀ ℳ : Set (Set α), (∀ Y ∈ ℳ, Y ∉ K) →
      (∀ Y ∈ ℳ, ∀ Z ∈ ℳ, Y ≠ Z → Y ∩ Z ∈ K) → Cardinal.mk ℳ < κ := by
    intro ℳ hMpos hMdisj
    have hpick : ∀ Y : ℳ, ∃ m : ℕ, B m \ (S ∩ f ⁻¹' Y.1) ∈ I := fun Y =>
      hB_dense (S ∩ f ⁻¹' Y.1) (hMpos Y.1 Y.2)
    choose m hm using hpick
    have hm_inj : Function.Injective m := by
      intro Y Z hYZ
      by_contra hne
      have hne' : Y.1 ≠ Z.1 := fun h => hne (Subtype.ext h)
      have hdisj : S ∩ f ⁻¹' (Y.1 ∩ Z.1) ∈ I := hMdisj Y.1 Y.2 Z.1 Z.2 hne'
      have hBm_sub : B (m Y) ⊆
          (B (m Y) \ (S ∩ f ⁻¹' Y.1)) ∪ (B (m Z) \ (S ∩ f ⁻¹' Z.1)) ∪ (S ∩ f ⁻¹' (Y.1 ∩ Z.1)) := by
        intro x hx
        by_cases hxY : x ∈ S ∩ f ⁻¹' Y.1
        · by_cases hxZ : x ∈ S ∩ f ⁻¹' Z.1
          · exact Or.inr ⟨hxY.1, hxY.2, hxZ.2⟩
          · exact Or.inl (Or.inr ⟨hYZ ▸ hx, hxZ⟩)
        · exact Or.inl (Or.inl ⟨hx, hxY⟩)
      exact hB_pos (m Y) (hI_mono _ _ hBm_sub (hI_union (hI_union (hm Y) (hm Z)) hdisj))
    have hle_nat : Cardinal.mk ℳ ≤ Cardinal.aleph0 := by
      simpa [Cardinal.mk_nat] using Cardinal.mk_le_of_injective hm_inj
    exact lt_of_le_of_lt hle_nat hgt
  have hK_dense_exists : ∀ n : ℕ, ∃ C : Set α, C ∉ K ∧
      (B n ∩ S ∉ I → ∀ X : Set α, (B n ∩ S) \ f ⁻¹' X ∈ I → C \ X ∈ K) := by
    intro n
    by_cases hBnS : B n ∩ S ∈ I
    · exact ⟨Set.univ, hK_univ, fun h => (h hBnS).elim⟩
    · let Fn : Set (Set α) := { Y | Y ∉ K ∧ f ⁻¹' Y ∩ (B n ∩ S) ∈ I }
      let Adm : Set (Set (Set α)) :=
        { ℳ | ℳ ⊆ Fn ∧ ∀ Y ∈ ℳ, ∀ Z ∈ ℳ, Y ≠ Z → Y ∩ Z ∈ K }
      have hAdm_chain : ∀ c ⊆ Adm, IsChain (· ⊆ ·) c → c.Nonempty →
          ∃ ub ∈ Adm, ∀ M ∈ c, M ⊆ ub := by
        intro c hc hchain _
        refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun M hM => Set.subset_sUnion_of_mem hM⟩
        · rintro Y ⟨M, hMc, hYM⟩
          exact (hc hMc).1 hYM
        · rintro Y ⟨M₁, hM₁, hY₁⟩ Z ⟨M₂, hM₂, hZ₂⟩ hne
          rcases hchain.total hM₁ hM₂ with h12 | h21
          · exact (hc hM₂).2 Y (h12 hY₁) Z hZ₂ hne
          · exact (hc hM₁).2 Y hY₁ Z (h21 hZ₂) hne
      have hAdm_empty : (∅ : Set (Set α)) ∈ Adm := ⟨Set.empty_subset _, by simp⟩
      obtain ⟨ℳ, _, hM_max⟩ := zorn_subset_nonempty Adm hAdm_chain ∅ hAdm_empty
      have hM_adm : ℳ ∈ Adm := hM_max.prop
      have hM_lt : Cardinal.mk ℳ < κ :=
        hK_ccc ℳ (fun Y hY => (hM_adm.1 hY).1) hM_adm.2
      let U : Set α := ⋃ Y : ℳ, Y.1
      have hU_disj : f ⁻¹' U ∩ (B n ∩ S) ∈ I := by
        have heq : f ⁻¹' U ∩ (B n ∩ S) = ⋃ Y : ℳ, (f ⁻¹' Y.1 ∩ (B n ∩ S)) := by
          ext x
          simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
          constructor
          · rintro ⟨⟨Y, hY⟩, hx⟩; exact ⟨Y, hY, hx⟩
          · rintro ⟨Y, hY, hx⟩; exact ⟨⟨Y, hY⟩, hx⟩
        rw [heq]
        exact hI_comp ℳ hM_lt (fun Y => f ⁻¹' Y.1 ∩ (B n ∩ S)) (fun Y => (hM_adm.1 Y.2).2)
      let C : Set α := Uᶜ
      have hC_pos : C ∉ K := by
        intro hCK
        have hsub : B n ∩ S ⊆ (S ∩ f ⁻¹' C) ∪ (f ⁻¹' U ∩ (B n ∩ S)) := by
          intro x hx
          by_cases hfx : f x ∈ U
          · exact Or.inr ⟨hfx, hx⟩
          · exact Or.inl ⟨hx.2, hfx⟩
        exact hBnS (hI_mono _ _ hsub (hI_union hCK hU_disj))
      refine ⟨C, hC_pos, fun _ X hX => ?_⟩
      by_contra hCX_pos
      let Y₀ : Set α := C \ X
      have hY₀_Fn : Y₀ ∈ Fn := by
        refine ⟨hCX_pos, ?_⟩
        have hsub : f ⁻¹' Y₀ ∩ (B n ∩ S) ⊆ (B n ∩ S) \ f ⁻¹' X := by
          intro x hx
          exact ⟨hx.2, hx.1.2⟩
        exact hI_mono _ _ hsub hX
      have hY₀_notMem : Y₀ ∉ ℳ := by
        intro hmem
        have hsub : Y₀ ⊆ U := fun y hy => Set.mem_iUnion.mpr ⟨⟨Y₀, hmem⟩, hy⟩
        have hY0_eq : Y₀ = ∅ := by
          ext y
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hy
          exact hy.1 (hsub hy)
        change Y₀ ∉ K at hCX_pos
        rw [hY0_eq] at hCX_pos
        exact hCX_pos hK_empty
      have hM'_adm : insert Y₀ ℳ ∈ Adm := by
        refine ⟨Set.insert_subset hY₀_Fn hM_adm.1, ?_⟩
        intro Y hY Z hZ hne
        have hdisj_Y₀ : ∀ W ∈ ℳ, Y₀ ∩ W ∈ K := by
          intro W hW
          have hem : Y₀ ∩ W = ∅ := by
            ext y
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hyY₀, hyW⟩
            exact hyY₀.1 (Set.mem_iUnion.mpr ⟨⟨W, hW⟩, hyW⟩)
          rw [hem]
          exact hK_empty
        rcases Set.mem_insert_iff.mp hY with rfl | hYM
        · rcases Set.mem_insert_iff.mp hZ with rfl | hZM
          · exact (hne rfl).elim
          · exact hdisj_Y₀ Z hZM
        · rcases Set.mem_insert_iff.mp hZ with rfl | hZM
          · rw [Set.inter_comm]; exact hdisj_Y₀ Y hYM
          · exact hM_adm.2 Y hYM Z hZM hne
      have hsub_eq : insert Y₀ ℳ ⊆ ℳ := hM_max.le_of_ge hM'_adm (Set.subset_insert Y₀ ℳ)
      exact hY₀_notMem (hsub_eq (Set.mem_insert Y₀ ℳ))
  choose C hC_pos hC_dense using hK_dense_exists
  refine ⟨K, hK_univ, hK_mono, hK_comp, hK_normal, hK_atom, C, hC_pos, ?_⟩
  intro X hX
  obtain ⟨n, hn⟩ := hB_dense (S ∩ f ⁻¹' X) hX
  have hBnS_pos : B n ∩ S ∉ I := by
    intro hBnS
    have hsub : B n ⊆ (B n \ (S ∩ f ⁻¹' X)) ∪ (B n ∩ S) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hx, hxS⟩
      · exact Or.inl ⟨hx, fun h => hxS h.1⟩
    exact hB_pos n (hI_mono _ _ hsub (hI_union hn hBnS))
  have hdiff : (B n ∩ S) \ f ⁻¹' X ∈ I := by
    have hsub : (B n ∩ S) \ f ⁻¹' X ⊆ B n \ (S ∩ f ⁻¹' X) := by
      intro x hx
      exact ⟨hx.1.1, fun h => hx.2 h.2⟩
    exact hI_mono _ _ hsub hn
  exact ⟨n, hC_dense n hBnS_pos X hdiff⟩
