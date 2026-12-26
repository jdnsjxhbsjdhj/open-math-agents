import OMAReductions.R_mo_326372_R1
import Mathlib

/-!
Proof of `OMA.R_mo_326372_R1.H1`: if `d = c`, then a free P-point on `ℕ` exists
(Ketonen's theorem), and every free P-point is an asymptotically discrete ultrafilter
(Petrenko-Protasov).
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_326372 OMA.R_mo_326372_R1

namespace OMA.P_mo_326372_R1_H1

private abbrev IsDom (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n

private noncomputable abbrev domNum : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), IsDom F ∧ Cardinal.mk F = c}

private def HasInfFIP (B : Set (Set ℕ)) : Prop :=
  ∀ s : Finset (Set ℕ), (↑s : Set (Set ℕ)) ⊆ B → (⋂ A ∈ s, A).Infinite

private def FinInters (B : Set (Set ℕ)) : Set (Set ℕ) :=
  {F | ∃ s : Finset (Set ℕ), (↑s : Set (Set ℕ)) ⊆ B ∧ F = ⋂ A ∈ s, A}

private def IsPPoint (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ p : ℕ → ℕ, (∃ n : ℕ, p ⁻¹' {n} ∈ 𝒰) ∨
    ∃ U ∈ 𝒰, ∀ n : ℕ, (U ∩ p ⁻¹' {n}).Finite

private lemma finInters_infinite {B : Set (Set ℕ)} (hB : HasInfFIP B)
    {F : Set ℕ} (hF : F ∈ FinInters B) : F.Infinite := by
  rcases hF with ⟨s, hs, rfl⟩
  exact hB s hs

private lemma finInters_inter {B : Set (Set ℕ)} {F G : Set ℕ}
    (hF : F ∈ FinInters B) (hG : G ∈ FinInters B) : F ∩ G ∈ FinInters B := by
  classical
  rcases hF with ⟨s, hs, rfl⟩
  rcases hG with ⟨t, ht, rfl⟩
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_union] at hA
    rcases hA with hA | hA
    · exact hs hA
    · exact ht hA
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
    constructor
    · rintro ⟨hx1, hx2⟩ A (hA | hA)
      · exact hx1 A hA
      · exact hx2 A hA
    · intro hx
      exact ⟨fun A hA => hx A (Or.inl hA), fun A hA => hx A (Or.inr hA)⟩

private lemma finInters_biInter {B : Set (Set ℕ)} (t : Finset ℕ) (f : ℕ → Set ℕ)
    (hf : ∀ k ∈ t, f k ∈ FinInters B) : (⋂ k ∈ t, f k) ∈ FinInters B := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, ?_⟩
    ext x
    simp
  | @insert a s ha ih =>
    have h1 : f a ∈ FinInters B := hf a (Finset.mem_insert_self a s)
    have h2 : (⋂ k ∈ s, f k) ∈ FinInters B :=
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have heq : (⋂ k ∈ insert a s, f k) = f a ∩ ⋂ k ∈ s, f k := by
      ext x
      simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
      constructor
      · intro hx
        exact ⟨hx a (Or.inl rfl), fun k hk => hx k (Or.inr hk)⟩
      · rintro ⟨hxa, hxs⟩ k (rfl | hk)
        · exact hxa
        · exact hxs k hk
    rw [heq]
    exact finInters_inter h1 h2

private lemma hasInfFIP_insert {B : Set (Set ℕ)} (hB : HasInfFIP B) {U : Set ℕ}
    (hU : ∀ F ∈ FinInters B, (U ∩ F).Infinite) : HasInfFIP (insert U B) := by
  classical
  intro s hs
  by_cases hUs : U ∈ s
  · let s' : Finset (Set ℕ) := s.erase U
    have hs' : (↑s' : Set (Set ℕ)) ⊆ B := by
      intro A hA
      rw [Finset.mem_coe, Finset.mem_erase] at hA
      have hAs : A ∈ insert U B := hs hA.2
      exact (Set.mem_insert_iff.mp hAs).resolve_left hA.1
    have hmem : (⋂ A ∈ s', A) ∈ FinInters B := ⟨s', hs', rfl⟩
    have heq : (⋂ A ∈ s, A) = U ∩ ⋂ A ∈ s', A := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, s', Finset.mem_erase]
      constructor
      · intro hx
        exact ⟨hx U hUs, fun A hA => hx A hA.2⟩
      · rintro ⟨hxU, hxs'⟩ A hA
        by_cases hAU : A = U
        · subst hAU; exact hxU
        · exact hxs' A ⟨hAU, hA⟩
    rw [heq]
    exact hU _ hmem
  · have hsB : (↑s : Set (Set ℕ)) ⊆ B := by
      intro A hA
      have hAs : A ∈ insert U B := hs hA
      rcases Set.mem_insert_iff.mp hAs with rfl | hAB
      · exact (hUs hA).elim
      · exact hAB
    exact hB s hsB

private lemma card_finInters_lt {B : Set (Set ℕ)} {c : Cardinal.{0}}
    (hc : Cardinal.aleph0 < c) (hB : Cardinal.mk B < c) :
    Cardinal.mk (FinInters B) < c := by
  classical
  let ψ : Finset B → Set ℕ := fun s => ⋂ A ∈ s, (A : Set ℕ)
  have hsub : FinInters B ⊆ Set.range ψ := by
    rintro F ⟨s, hs, rfl⟩
    refine ⟨s.attach.image (fun x => ⟨x.1, hs x.2⟩), ?_⟩
    ext x
    simp only [ψ, Set.mem_iInter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · intro hx A hA
      exact hx ⟨A, hs hA⟩ ⟨A, hA, rfl⟩
    · rintro hx ⟨A, hAB⟩ ⟨B', hB's, hEq⟩
      cases hEq
      exact hx A hB's
  have h1 : Cardinal.mk (FinInters B) ≤ Cardinal.mk (Finset B) :=
    (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le
  by_cases hinf : Infinite B
  · rw [Cardinal.mk_finset_of_infinite] at h1
    exact lt_of_le_of_lt h1 hB
  · have : Finite B := not_infinite_iff_finite.mp hinf
    have h2 : Cardinal.mk (Finset B) < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite (Finset B)
    exact lt_of_le_of_lt h1 (lt_trans h2 hc)

private lemma not_isDom_of_countable {F : Set (ℕ → ℕ)} (hF : F.Countable) : ¬ IsDom F := by
  intro hdom
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rcases hdom (fun _ => 0) with ⟨f, hf, _⟩
    exact hf
  · rcases hF.exists_eq_range hne with ⟨u, rfl⟩
    let g : ℕ → ℕ := fun n => (∑ i ∈ Finset.range (n + 1), u i n) + 1
    rcases hdom g with ⟨_, ⟨k, rfl⟩, N, hN⟩
    have hle : u k (max N k) ≤ ∑ i ∈ Finset.range (max N k + 1), u i (max N k) :=
      Finset.single_le_sum (f := fun i => u i (max N k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right N k)))
    have hge : g (max N k) ≤ u k (max N k) := hN (max N k) (le_max_left N k)
    dsimp only [g] at hge
    omega

private lemma aleph0_lt_domNum : Cardinal.aleph0 < domNum := by
  have hne : {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), IsDom F ∧ Cardinal.mk F = c}.Nonempty :=
    ⟨Cardinal.continuum, Set.univ, fun g => ⟨g, Set.mem_univ g, 0, fun _ _ => le_rfl⟩,
      by simp [Cardinal.mk_univ, Cardinal.aleph0_power_aleph0]⟩
  rcases csInf_mem hne with ⟨F, hdom, hcard⟩
  by_contra hle
  have hle' : Cardinal.mk F ≤ Cardinal.aleph0 := by
    rw [hcard]
    exact le_of_not_gt hle
  exact not_isDom_of_countable (Cardinal.le_aleph0_iff_set_countable.mp hle') hdom

private lemma ketonen_step {B : Set (Set ℕ)} (hB : HasInfFIP B) (hcard : Cardinal.mk B < domNum)
    (p : ℕ → ℕ) :
    ∃ U : Set ℕ, HasInfFIP (insert U B) ∧
      ((∃ n : ℕ, U = p ⁻¹' {n}) ∨ (∀ n : ℕ, (U ∩ p ⁻¹' {n}).Finite)) := by
  classical
  by_cases hcase : ∃ n : ℕ, ∀ F ∈ FinInters B, (p ⁻¹' {n} ∩ F).Infinite
  · rcases hcase with ⟨n, hn⟩
    exact ⟨p ⁻¹' {n}, hasInfFIP_insert hB hn, Or.inl ⟨n, rfl⟩⟩
  · push Not at hcase
    choose Ffin hFfin_mem hFfin_fin using hcase
    have hex : ∀ (F : FinInters B) (m : ℕ), ∃ x ∈ (F : Set ℕ), m ≤ p x := by
      intro F m
      let G : Set ℕ := (F : Set ℕ) ∩ ⋂ k ∈ Finset.range m, Ffin k
      have hG_mem : G ∈ FinInters B :=
        finInters_inter F.2 (finInters_biInter (Finset.range m) Ffin (fun k _ => hFfin_mem k))
      have hG_inf : G.Infinite := finInters_infinite hB hG_mem
      have hbad_fin : (⋃ k ∈ Finset.range m, p ⁻¹' {k} ∩ Ffin k).Finite :=
        (Finset.finite_toSet _).biUnion (fun k _ => hFfin_fin k)
      have hdiff_inf : (G \ ⋃ k ∈ Finset.range m, p ⁻¹' {k} ∩ Ffin k).Infinite :=
        hG_inf.sdiff hbad_fin
      rcases hdiff_inf.nonempty with ⟨x, hxG, hxnot⟩
      refine ⟨x, hxG.1, ?_⟩
      by_contra hlt
      have hlt' : p x < m := lt_of_not_ge hlt
      apply hxnot
      refine Set.mem_biUnion (Finset.mem_range.mpr hlt') ?_
      refine ⟨Set.mem_singleton (p x), ?_⟩
      have hx2 := hxG.2
      simp only [Set.mem_iInter] at hx2
      exact hx2 (p x) (Finset.mem_range.mpr hlt')
    let g : FinInters B → (ℕ → ℕ) := fun F m => Classical.choose (hex F m)
    have hg_spec : ∀ (F : FinInters B) (m : ℕ), g F m ∈ (F : Set ℕ) ∧ m ≤ p (g F m) :=
      fun F m => Classical.choose_spec (hex F m)
    let Gset : Set (ℕ → ℕ) := Set.range g
    have hGcard : Cardinal.mk Gset < domNum :=
      lt_of_le_of_lt Cardinal.mk_range_le (card_finInters_lt aleph0_lt_domNum hcard)
    have hnotdom : ¬ IsDom Gset := by
      intro hdom
      have hle : domNum ≤ Cardinal.mk Gset :=
        csInf_le (OrderBot.bddBelow _) ⟨Gset, hdom, rfl⟩
      exact not_lt_of_ge hle hGcard
    unfold IsDom at hnotdom
    push Not at hnotdom
    rcases hnotdom with ⟨h, hh⟩
    let hm : ℕ → ℕ := fun n => ∑ i ∈ Finset.range (n + 1), h i
    have hm_mono : Monotone hm := by
      intro a b hab
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))
    have h_le_hm : ∀ n : ℕ, h n ≤ hm n := fun n =>
      Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    let U : Set ℕ := {x : ℕ | x ≤ hm (p x)}
    refine ⟨U, hasInfFIP_insert hB ?_, Or.inr ?_⟩
    · intro F hF
      have hunb : ∀ N : ℕ, ∃ x ∈ U ∩ F, N ≤ p x := by
        intro N
        rcases hh (g ⟨F, hF⟩) ⟨⟨F, hF⟩, rfl⟩ N with ⟨m, hmN, hgm⟩
        have hspec := hg_spec ⟨F, hF⟩ m
        refine ⟨g ⟨F, hF⟩ m, ⟨?_, hspec.1⟩, le_trans hmN hspec.2⟩
        change g ⟨F, hF⟩ m ≤ hm (p (g ⟨F, hF⟩ m))
        exact le_trans (le_of_lt hgm) (le_trans (h_le_hm m) (hm_mono hspec.2))
      by_contra hfin
      have hfin' : (U ∩ F).Finite := Set.not_infinite.mp hfin
      have himg_fin : (p '' (U ∩ F)).Finite := hfin'.image p
      rcases himg_fin.bddAbove with ⟨M, hM⟩
      rcases hunb (M + 1) with ⟨x, hx, hpx⟩
      have hxM : p x ≤ M := hM ⟨x, hx, rfl⟩
      omega
    · intro n
      refine (Set.finite_Iic (hm n)).subset ?_
      rintro x ⟨hxU, hpx⟩
      have hpx' : p x = n := Set.mem_singleton_iff.mp hpx
      change x ≤ hm n
      rw [← hpx']
      exact hxU

private lemma exists_ultrafilter_of_hasInfFIP {B : Set (Set ℕ)} (hB : HasInfFIP B) :
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧ ∀ A ∈ B, A ∈ 𝒰 := by
  classical
  let S : Set (Set ℕ) := B ∪ Filter.cofinite.sets
  have hne : (Filter.generate S).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t ht htfin
    let tf : Finset (Set ℕ) := htfin.toFinset
    let tB : Finset (Set ℕ) := tf.filter (· ∈ B)
    let tC : Finset (Set ℕ) := tf.filter (· ∉ B)
    have htB : (↑tB : Set (Set ℕ)) ⊆ B := by
      intro A hA
      rw [Finset.mem_coe, Finset.mem_filter] at hA
      exact hA.2
    have hinf : (⋂ A ∈ tB, A).Infinite := hB tB htB
    have hbad : (⋃ A ∈ tC, Aᶜ).Finite := by
      refine (Finset.finite_toSet tC).biUnion ?_
      intro A hA
      rw [Finset.mem_coe, Finset.mem_filter] at hA
      have hAt : A ∈ t := htfin.mem_toFinset.mp hA.1
      have hAS : A ∈ B ∪ Filter.cofinite.sets := ht hAt
      have hAC : A ∈ Filter.cofinite.sets := (Set.mem_union _ _ _).mp hAS |>.resolve_left hA.2
      exact Filter.mem_cofinite.mp hAC
    rcases (hinf.sdiff hbad).nonempty with ⟨x, hx1, hx2⟩
    refine ⟨x, ?_⟩
    rw [Set.mem_sInter]
    intro A hAt
    have hAtf : A ∈ tf := htfin.mem_toFinset.mpr hAt
    by_cases hAB : A ∈ B
    · simp only [Set.mem_iInter] at hx1
      exact hx1 A (Finset.mem_filter.mpr ⟨hAtf, hAB⟩)
    · by_contra hxA
      apply hx2
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hAtf, hAB⟩) hxA
  rcases Ultrafilter.exists_le (Filter.generate S) with ⟨𝒰, h𝒰⟩
  refine ⟨𝒰, ?_, ?_⟩
  · intro A hA
    exact h𝒰 (Filter.mem_generate_of_mem (Or.inr hA))
  · intro A hA
    exact h𝒰 (Filter.mem_generate_of_mem (Or.inl hA))

private lemma exists_ppoint_of_domNum_eq_continuum (hd : domNum = Cardinal.continuum) :
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧ IsPPoint 𝒰 := by
  classical
  let I : Type := Cardinal.continuum.ord.ToType
  have hmkI : Cardinal.mk I = Cardinal.mk (ℕ → ℕ) := by
    rw [Cardinal.mk_ord_toType]
    simp [Cardinal.aleph0_power_aleph0]
  rcases Cardinal.eq.mp hmkI with ⟨e⟩
  let stepFn : ∀ i : I, (∀ j : I, j < i → Set ℕ) → Set ℕ := fun i rec =>
    let prev : Set (Set ℕ) := Set.range fun j : Set.Iio i => rec j.1 j.2
    if h : HasInfFIP prev then
      Classical.choose (ketonen_step h (by
        rw [hd]
        exact lt_of_le_of_lt Cardinal.mk_range_le (Cardinal.mk_Iio_toType_ord_lt i)) (e i))
    else
      Set.univ
  let seq : I → Set ℕ := WellFoundedLT.fix stepFn
  have hseq_eq : ∀ (i : I) (hlt : HasInfFIP (Set.range fun j : Set.Iio i => seq j.1)),
      seq i = Classical.choose (ketonen_step hlt (by
        rw [hd]
        exact lt_of_le_of_lt Cardinal.mk_range_le (Cardinal.mk_Iio_toType_ord_lt i)) (e i)) := by
    intro i hlt
    change WellFoundedLT.fix stepFn i = _
    rw [WellFoundedLT.fix_eq]
    dsimp only [stepFn]
    exact dif_pos hlt
  have hprev_fip : ∀ i : I, HasInfFIP (Set.range fun j : Set.Iic i => seq j.1) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hlt_fip : HasInfFIP (Set.range fun j : Set.Iio i => seq j.1) := by
        intro s hs
        by_cases hse : s.Nonempty
        · have hex : ∀ A ∈ s, ∃ j : I, j < i ∧ seq j = A := by
            intro A hA
            rcases hs hA with ⟨⟨j, hji⟩, rfl⟩
            exact ⟨j, hji, rfl⟩
          choose idx hidx_lt hidx_eq using hex
          let js : Finset I := s.attach.image fun x => idx x.1 x.2
          have hjs_ne : js.Nonempty := by
            rcases hse with ⟨A, hA⟩
            exact ⟨idx A hA, Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩⟩
          let jmax : I := js.max' hjs_ne
          have hjmax_lt : jmax < i := by
            have hmem : jmax ∈ js := Finset.max'_mem js hjs_ne
            rcases Finset.mem_image.mp hmem with ⟨⟨A, hA⟩, _, hEq⟩
            rw [← hEq]
            exact hidx_lt A hA
          refine ih jmax hjmax_lt s ?_
          intro A hA
          have hjle : idx A hA ≤ jmax :=
            Finset.le_max' js _ (Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩)
          exact ⟨⟨idx A hA, hjle⟩, hidx_eq A hA⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
          simp [Set.infinite_univ]
      have hspec := (Classical.choose_spec (ketonen_step hlt_fip (by
          rw [hd]
          exact lt_of_le_of_lt Cardinal.mk_range_le (Cardinal.mk_Iio_toType_ord_lt i)) (e i))).1
      rw [← hseq_eq i hlt_fip] at hspec
      have heq_set : (Set.range fun j : Set.Iic i => seq j.1) =
          insert (seq i) (Set.range fun j : Set.Iio i => seq j.1) := by
        ext A
        simp only [Set.mem_range, Set.mem_insert_iff, Subtype.exists, Set.mem_Iic, Set.mem_Iio]
        constructor
        · rintro ⟨j, hji, rfl⟩
          rcases lt_or_eq_of_le hji with hlt | rfl
          · exact Or.inr ⟨j, hlt, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨j, hji, rfl⟩)
          · exact ⟨i, le_rfl, rfl⟩
          · exact ⟨j, le_of_lt hji, rfl⟩
      rw [heq_set]
      exact hspec
  have hall_fip : HasInfFIP (Set.range seq) := by
    intro s hs
    by_cases hse : s.Nonempty
    · have hex : ∀ A ∈ s, ∃ j : I, seq j = A := fun A hA => hs hA
      choose idx hidx_eq using hex
      let js : Finset I := s.attach.image fun x => idx x.1 x.2
      have hjs_ne : js.Nonempty := by
        rcases hse with ⟨A, hA⟩
        exact ⟨idx A hA, Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩⟩
      let jmax : I := js.max' hjs_ne
      refine hprev_fip jmax s ?_
      intro A hA
      have hjle : idx A hA ≤ jmax :=
        Finset.le_max' js _ (Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩)
      exact ⟨⟨idx A hA, hjle⟩, hidx_eq A hA⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      simp [Set.infinite_univ]
  rcases exists_ultrafilter_of_hasInfFIP hall_fip with ⟨𝒰, hfree, hmem⟩
  refine ⟨𝒰, hfree, ?_⟩
  intro p
  let i : I := e.symm p
  have hlt_fip : HasInfFIP (Set.range fun j : Set.Iio i => seq j.1) := by
    intro s hs
    refine hall_fip s ?_
    intro A hA
    rcases hs hA with ⟨⟨j, _⟩, rfl⟩
    exact ⟨j, rfl⟩
  have hspec := (Classical.choose_spec (ketonen_step hlt_fip (by
      rw [hd]
      exact lt_of_le_of_lt Cardinal.mk_range_le (Cardinal.mk_Iio_toType_ord_lt i)) (e i))).2
  rw [← hseq_eq i hlt_fip] at hspec
  have hei : e i = p := e.apply_symm_apply p
  rw [hei] at hspec
  have hseq_mem : seq i ∈ 𝒰 := hmem (seq i) ⟨i, rfl⟩
  rcases hspec with ⟨n, hn⟩ | hfin
  · rw [hn] at hseq_mem
    exact Or.inl ⟨n, hseq_mem⟩
  · exact Or.inr ⟨seq i, hseq_mem, hfin⟩

private lemma ppoint_isAsymptoticallyDiscrete {𝒰 : Ultrafilter ℕ}
    (hfree : (𝒰 : Filter ℕ) ≤ Filter.cofinite) (hp : IsPPoint 𝒰) :
    IsAsymptoticallyDiscreteUltrafilter 𝒰 := by
  classical
  intro f hf
  have hres : ∀ m : ℕ, ∃ r : Fin (m.factorial),
      {k : ℕ | f k % (m.factorial : ℤ) = (r.val : ℤ)} ∈ 𝒰 := by
    intro m
    have hpos : 0 < (m.factorial : ℤ) := Int.natCast_pos.mpr (Nat.factorial_pos m)
    have hall : ∀ᶠ k in (𝒰 : Filter ℕ),
        ∃ r : Fin (m.factorial), f k % (m.factorial : ℤ) = (r.val : ℤ) := by
      refine Filter.Eventually.of_forall fun k => ?_
      have hnn : 0 ≤ f k % (m.factorial : ℤ) := Int.emod_nonneg (f k) (ne_of_gt hpos)
      have hlt : f k % (m.factorial : ℤ) < (m.factorial : ℤ) := Int.emod_lt_of_pos (f k) hpos
      refine ⟨⟨(f k % (m.factorial : ℤ)).toNat, ?_⟩, ?_⟩
      · exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnn]; exact hlt)
      · rw [Int.toNat_of_nonneg hnn]
    exact (Ultrafilter.eventually_exists_iff.mp hall)
  choose r hr using hres
  let A : ℕ → Set ℕ := fun m => {k : ℕ | f k % (m.factorial : ℤ) = ((r m).val : ℤ)}
  let B : ℕ → Set ℕ := fun m => ⋂ i ∈ Finset.range (m + 1), A i
  have hB_mem : ∀ m : ℕ, B m ∈ 𝒰 := fun m =>
    (Filter.biInter_finset_mem (Finset.range (m + 1))).mpr (fun i _ => hr i)
  let p : ℕ → ℕ := fun k =>
    if h : ∃ m : ℕ, k ∉ B m then Nat.find h + 1 else 0
  rcases hp p with ⟨n, hn⟩ | ⟨U, hU, hUfin⟩
  · exfalso
    cases n with
    | zero =>
      have hsub : (p ⁻¹' {0}).Subsingleton := by
        intro a ha b hb
        have ha' : ∀ m : ℕ, a ∈ B m := by
          have hp0 : p a = 0 := Set.mem_singleton_iff.mp ha
          dsimp only [p] at hp0
          by_contra hnot
          push Not at hnot
          rw [dif_pos hnot] at hp0
          exact Nat.succ_ne_zero _ hp0
        have hb' : ∀ m : ℕ, b ∈ B m := by
          have hp0 : p b = 0 := Set.mem_singleton_iff.mp hb
          dsimp only [p] at hp0
          by_contra hnot
          push Not at hnot
          rw [dif_pos hnot] at hp0
          exact Nat.succ_ne_zero _ hp0
        apply hf
        by_contra hne
        have hdiff_ne : f a - f b ≠ 0 := sub_ne_zero.mpr hne
        let m : ℕ := (|f a - f b|).toNat + 1
        have haA : a ∈ A m := by
          have := ha' m
          simp only [B, Set.mem_iInter] at this
          exact this m (Finset.mem_range.mpr (Nat.lt_succ_self m))
        have hbA : b ∈ A m := by
          have := hb' m
          simp only [B, Set.mem_iInter] at this
          exact this m (Finset.mem_range.mpr (Nat.lt_succ_self m))
        have hdvd : (m.factorial : ℤ) ∣ (f a - f b) := by
          rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, haA, hbA, sub_self, Int.zero_emod]
        have hdvd_abs : (m.factorial : ℤ) ∣ |f a - f b| := by
          rcases le_or_gt 0 (f a - f b) with h | h
          · rw [abs_of_nonneg h]; exact hdvd
          · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
        have hle_abs : (m.factorial : ℤ) ≤ |f a - f b| :=
          Int.le_of_dvd (abs_pos.mpr hdiff_ne) hdvd_abs
        have hm_le : (m : ℤ) ≤ (m.factorial : ℤ) := Int.ofNat_le.mpr (Nat.self_le_factorial m)
        have hlt_m : |f a - f b| < (m : ℤ) := by
          have hnn : 0 ≤ |f a - f b| := abs_nonneg _
          dsimp only [m]
          push_cast
          rw [Int.toNat_of_nonneg hnn]
          omega
        omega
      have hfin : (p ⁻¹' {0}).Finite := hsub.finite
      have hcof : (p ⁻¹' {0})ᶜ ∈ 𝒰 := hfree (Filter.mem_cofinite.mpr (by simpa using hfin))
      exact Ultrafilter.compl_notMem_iff.mpr hn hcof
    | succ m =>
      have hdisj : p ⁻¹' {m + 1} ∩ B m = ∅ := by
        ext k
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hpk hkB
        dsimp only [p] at hpk
        by_cases hex : ∃ j : ℕ, k ∉ B j
        · rw [dif_pos hex] at hpk
          have hfind : Nat.find hex = m := Nat.succ.inj hpk
          have hnot : k ∉ B (Nat.find hex) := Nat.find_spec hex
          rw [hfind] at hnot
          exact hnot hkB
        · rw [dif_neg hex] at hpk
          exact Nat.succ_ne_zero m hpk.symm
      have hinter : (p ⁻¹' {m + 1} ∩ B m) ∈ 𝒰 := Filter.inter_mem hn (hB_mem m)
      rw [hdisj] at hinter
      exact Ultrafilter.empty_notMem hinter
  · refine ⟨U, hU, ?_⟩
    intro r_dist
    let E : Set ℕ := ⋃ n ∈ Finset.range (r_dist + 2), U ∩ p ⁻¹' {n}
    have hE_fin : E.Finite := (Finset.finite_toSet _).biUnion (fun n _ => hUfin n)
    refine ⟨f '' E, hE_fin.image f, ?_⟩
    rintro x ⟨⟨a, haU, rfl⟩, hxnot⟩ y ⟨⟨b, hbU, rfl⟩, hynot⟩ hxy
    have haA : a ∈ A r_dist := by
      have ha_notE : a ∉ E := fun haE => hxnot ⟨a, haE, rfl⟩
      have hpa : r_dist + 2 ≤ p a := by
        by_contra hlt
        have hlt' : p a < r_dist + 2 := lt_of_not_ge hlt
        exact ha_notE (Set.mem_biUnion (Finset.mem_range.mpr hlt') ⟨haU, Set.mem_singleton _⟩)
      dsimp only [p] at hpa
      by_cases hex : ∃ j : ℕ, a ∉ B j
      · rw [dif_pos hex] at hpa
        have hr_lt : r_dist < Nat.find hex := by omega
        have haB : a ∈ B r_dist := not_not.mp (Nat.find_min hex hr_lt)
        simp only [B, Set.mem_iInter] at haB
        exact haB r_dist (Finset.mem_range.mpr (Nat.lt_succ_self r_dist))
      · push Not at hex
        have haB := hex r_dist
        simp only [B, Set.mem_iInter] at haB
        exact haB r_dist (Finset.mem_range.mpr (Nat.lt_succ_self r_dist))
    have hbA : b ∈ A r_dist := by
      have hb_notE : b ∉ E := fun hbE => hynot ⟨b, hbE, rfl⟩
      have hpb : r_dist + 2 ≤ p b := by
        by_contra hlt
        have hlt' : p b < r_dist + 2 := lt_of_not_ge hlt
        exact hb_notE (Set.mem_biUnion (Finset.mem_range.mpr hlt') ⟨hbU, Set.mem_singleton _⟩)
      dsimp only [p] at hpb
      by_cases hex : ∃ j : ℕ, b ∉ B j
      · rw [dif_pos hex] at hpb
        have hr_lt : r_dist < Nat.find hex := by omega
        have hbB : b ∈ B r_dist := not_not.mp (Nat.find_min hex hr_lt)
        simp only [B, Set.mem_iInter] at hbB
        exact hbB r_dist (Finset.mem_range.mpr (Nat.lt_succ_self r_dist))
      · push Not at hex
        have hbB := hex r_dist
        simp only [B, Set.mem_iInter] at hbB
        exact hbB r_dist (Finset.mem_range.mpr (Nat.lt_succ_self r_dist))
    have hdvd : (r_dist.factorial : ℤ) ∣ (f a - f b) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, haA, hbA, sub_self, Int.zero_emod]
    have hne : f a - f b ≠ 0 := sub_ne_zero.mpr hxy
    have hdvd_abs : (r_dist.factorial : ℤ) ∣ |f a - f b| := by
      rcases le_or_gt 0 (f a - f b) with h | h
      · rw [abs_of_nonneg h]; exact hdvd
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
    have hle_abs : (r_dist.factorial : ℤ) ≤ |f a - f b| :=
      Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    exact le_trans (Int.ofNat_le.mpr (Nat.self_le_factorial r_dist)) hle_abs

end OMA.P_mo_326372_R1_H1

theorem OMA.solution : OMA.R_mo_326372_R1.H1 := by
  intro hd
  rcases OMA.P_mo_326372_R1_H1.exists_ppoint_of_domNum_eq_continuum hd with ⟨𝒰, hfree, hp⟩
  exact ⟨𝒰, hfree, OMA.P_mo_326372_R1_H1.ppoint_isAsymptoticallyDiscrete hfree hp⟩
