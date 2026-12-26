import OMAReductions.R_mo_326372_R1
import Mathlib

/-!
Proof of `OMA.R_mo_326372_R1.H2`: if `d ≤ cov(M)`, then a free Q-point on `ℕ` exists
(Bartoszynski-Mathias construction using a dominating family of interval partitions and
comeagre sets in Baire space `ℕ → ℕ`), and every free Q-point is an asymptotically discrete
ultrafilter (Petrenko-Protasov).
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_326372 OMA.R_mo_326372_R1

namespace OMA.P_mo_326372_R1_H2

private abbrev IsDom (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n

private noncomputable abbrev domNum : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), IsDom F ∧ Cardinal.mk F = c}

private noncomputable abbrev covM : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ S : Set (Set (ℕ → ℕ)),
    (∀ A ∈ S, IsMeagre A) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = c}

private def HasInfFIP (B : Set (Set ℕ)) : Prop :=
  ∀ s : Finset (Set ℕ), (↑s : Set (Set ℕ)) ⊆ B → (⋂ A ∈ s, A).Infinite

private def FinInters (B : Set (Set ℕ)) : Set (Set ℕ) :=
  {F | ∃ s : Finset (Set ℕ), (↑s : Set (Set ℕ)) ⊆ B ∧ F = ⋂ A ∈ s, A}

private def IsQPoint (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ p : ℕ → ℕ, (∀ n : ℕ, (p ⁻¹' {n}).Finite) →
    ∃ U ∈ 𝒰, ∀ n : ℕ, (U ∩ p ⁻¹' {n}).Subsingleton

private lemma finInters_infinite {B : Set (Set ℕ)} (hB : HasInfFIP B)
    {F : Set ℕ} (hF : F ∈ FinInters B) : F.Infinite := by
  rcases hF with ⟨s, hs, rfl⟩
  exact hB s hs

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

private lemma domNum_attained :
    ∃ D : Set (ℕ → ℕ), IsDom D ∧ Cardinal.mk D = domNum := by
  have hne : {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), IsDom F ∧ Cardinal.mk F = c}.Nonempty :=
    ⟨Cardinal.continuum, Set.univ, fun g => ⟨g, Set.mem_univ g, 0, fun _ _ => le_rfl⟩,
      by simp [Cardinal.aleph0_power_aleph0]⟩
  exact csInf_mem hne

private lemma aleph0_lt_domNum : Cardinal.aleph0 < domNum := by
  rcases domNum_attained with ⟨F, hdom, hcard⟩
  by_contra hle
  have hle' : Cardinal.mk F ≤ Cardinal.aleph0 := by
    rw [hcard]
    exact le_of_not_gt hle
  exact not_isDom_of_countable (Cardinal.le_aleph0_iff_set_countable.mp hle') hdom

private lemma exists_interval_index {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 0) (m : ℕ) :
    ∃ k : ℕ, a k ≤ m ∧ m < a (k + 1) := by
  have hex : ∃ k : ℕ, m < a (k + 1) := ⟨m, lt_of_le_of_lt (ha.id_le m) (ha (Nat.lt_succ_self m))⟩
  let k := Nat.find hex
  refine ⟨k, ?_, Nat.find_spec hex⟩
  cases hk : k with
  | zero => rw [ha0]; exact Nat.zero_le m
  | succ j =>
    have hlt : j < k := by rw [hk]; exact Nat.lt_succ_self j
    have hnot : ¬ (m < a (j + 1)) := Nat.find_min hex hlt
    exact le_of_not_gt hnot

private lemma meagre_step {B : Set (Set ℕ)} (hB : HasInfFIP B)
    (haleph : Cardinal.aleph0 < covM) (hcard : Cardinal.mk B < covM)
    {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 0) :
    ∃ Q : Set ℕ, HasInfFIP (insert Q B) ∧
      ∀ k : ℕ, (Q ∩ Set.Ico (a k) (a (k + 1))).Subsingleton := by
  classical
  let pick : (ℕ → ℕ) → ℕ → ℕ := fun x k => a k + (x k) % (a (k + 1) - a k)
  have hpick_mem : ∀ (x : ℕ → ℕ) (k : ℕ), a k ≤ pick x k ∧ pick x k < a (k + 1) := by
    intro x k
    have hpos : 0 < a (k + 1) - a k := Nat.sub_pos_of_lt (ha (Nat.lt_succ_self k))
    have hmod : (x k) % (a (k + 1) - a k) < a (k + 1) - a k := Nat.mod_lt _ hpos
    dsimp only [pick]
    omega
  let U : Set ℕ → ℕ → Set (ℕ → ℕ) := fun F N =>
    {x : ℕ → ℕ | ∃ k : ℕ, N ≤ k ∧ pick x k ∈ F}
  have hU_open : ∀ (F : Set ℕ) (N : ℕ), IsOpen (U F N) := by
    intro F N
    have heq : U F N = ⋃ (k : ℕ) (_ : N ≤ k), (fun x : ℕ → ℕ => pick x k) ⁻¹' F := by
      ext x; simp [U]
    rw [heq]
    refine isOpen_iUnion fun k => isOpen_iUnion fun _ => ?_
    have hcont : Continuous (fun x : ℕ → ℕ => pick x k) :=
      Continuous.comp (f := fun x : ℕ → ℕ => x k) (g := fun m : ℕ => a k + m % (a (k + 1) - a k))
        continuous_of_discreteTopology (continuous_apply k)
    exact (isOpen_discrete F).preimage hcont
  have hU_dense : ∀ (F : Set ℕ), F.Infinite → ∀ N : ℕ, Dense (U F N) := by
    intro F hFinf N
    rw [dense_iff_inter_open]
    intro V hVopen ⟨y, hyV⟩
    have hVnhds : V ∈ nhds y := hVopen.mem_nhds hyV
    rw [nhds_pi, Filter.mem_pi'] at hVnhds
    rcases hVnhds with ⟨s, t, ht, hsub⟩
    let K : ℕ := max N ((s.sup id) + 1)
    have hdiff_inf : (F \ Set.Iio (a K)).Infinite := hFinf.sdiff (Set.finite_Iio (a K))
    rcases hdiff_inf.nonempty with ⟨m, hmF, hmge⟩
    have haKm : a K ≤ m := le_of_not_gt hmge
    rcases exists_interval_index ha ha0 m with ⟨k, hakm, hmka⟩
    have hKk : K ≤ k := by
      have hlt : a K < a (k + 1) := lt_of_le_of_lt haKm hmka
      have hlt' : K < k + 1 := ha.lt_iff_lt.mp hlt
      omega
    have hNk : N ≤ k := le_trans (le_max_left _ _) hKk
    have hk_not_s : k ∉ s := by
      intro hks
      have hle : k ≤ s.sup id := Finset.le_sup (f := id) hks
      have hgt : s.sup id < K := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      omega
    let x : ℕ → ℕ := Function.update y k (m - a k)
    refine ⟨x, ?_, ?_⟩
    · apply hsub
      intro i his
      have hik : i ≠ k := fun h => hk_not_s (h ▸ his)
      have hxi : x i = y i := Function.update_of_ne hik _ y
      rw [hxi]
      exact mem_of_mem_nhds (ht i)
    · refine ⟨k, hNk, ?_⟩
      have hxk : x k = m - a k := Function.update_self k (m - a k) y
      have hlt_sub : m - a k < a (k + 1) - a k := by omega
      have hpick_eq : pick x k = m := by
        dsimp only [pick]
        rw [hxk, Nat.mod_eq_of_lt hlt_sub]
        omega
      rw [hpick_eq]
      exact hmF
  have hmeag : ∀ (F : Set ℕ), F.Infinite → IsMeagre (⋂ N : ℕ, U F N)ᶜ := by
    intro F hFinf
    rw [Set.compl_iInter]
    refine isMeagre_iUnion fun N => ?_
    have hnd : IsNowhereDense (U F N)ᶜ := by
      rw [IsNowhereDense, (hU_open F N).isClosed_compl.closure_eq, interior_compl,
        (hU_dense F hFinf N).closure_eq, Set.compl_univ]
    exact hnd.isMeagre
  let S : Set (Set (ℕ → ℕ)) :=
    Set.range fun F : FinInters B => (⋂ N : ℕ, U F.1 N)ᶜ
  have hS_meag : ∀ A ∈ S, IsMeagre A := by
    rintro _ ⟨F, rfl⟩
    exact hmeag F.1 (finInters_infinite hB F.2)
  have hS_card : Cardinal.mk S < covM :=
    lt_of_le_of_lt Cardinal.mk_range_le (card_finInters_lt haleph hcard)
  have hS_ne_univ : ⋃₀ S ≠ Set.univ := by
    intro huniv
    have hle : covM ≤ Cardinal.mk S :=
      csInf_le (OrderBot.bddBelow _) ⟨S, hS_meag, huniv, rfl⟩
    exact not_lt_of_ge hle hS_card
  have hex_x : ∃ x : ℕ → ℕ, x ∉ ⋃₀ S := by
    by_contra hall
    push Not at hall
    apply hS_ne_univ
    ext x
    simp [hall x]
  rcases hex_x with ⟨x, hx⟩
  let Q : Set ℕ := Set.range (pick x)
  refine ⟨Q, hasInfFIP_insert hB ?_, ?_⟩
  · intro F hF
    have hxU : ∀ N : ℕ, x ∈ U F N := by
      have hnot : x ∉ (⋂ N : ℕ, U F N)ᶜ := fun hmem =>
        hx ⟨(⋂ N : ℕ, U F N)ᶜ, ⟨⟨F, hF⟩, rfl⟩, hmem⟩
      rw [Set.mem_compl_iff, not_not, Set.mem_iInter] at hnot
      exact hnot
    by_contra hfin
    have hfin' : (Q ∩ F).Finite := Set.not_infinite.mp hfin
    rcases hfin'.bddAbove with ⟨M, hM⟩
    rcases hxU (M + 1) with ⟨k, hkM, hkF⟩
    have hmem : pick x k ∈ Q ∩ F := ⟨⟨k, rfl⟩, hkF⟩
    have hleM : pick x k ≤ M := hM hmem
    have hge : M + 1 ≤ pick x k := le_trans hkM (le_trans (ha.id_le k) (hpick_mem x k).1)
    omega
  · intro k m₁ hm₁_mem m₂ hm₂_mem
    rcases hm₁_mem with ⟨⟨k₁, rfl⟩, hm₁⟩
    rcases hm₂_mem with ⟨⟨k₂, rfl⟩, hm₂⟩
    have hk₁ : k₁ = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : pick x k₁ < a (k₁ + 1) := (hpick_mem x k₁).2
        have h2 : a (k₁ + 1) ≤ a k := ha.monotone (Nat.succ_le_of_lt hlt)
        have h3 : a k ≤ pick x k₁ := hm₁.1
        omega
      · have h1 : pick x k₁ < a (k + 1) := hm₁.2
        have h2 : a (k + 1) ≤ a k₁ := ha.monotone (Nat.succ_le_of_lt hgt)
        have h3 : a k₁ ≤ pick x k₁ := (hpick_mem x k₁).1
        omega
    have hk₂ : k₂ = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : pick x k₂ < a (k₂ + 1) := (hpick_mem x k₂).2
        have h2 : a (k₂ + 1) ≤ a k := ha.monotone (Nat.succ_le_of_lt hlt)
        have h3 : a k ≤ pick x k₂ := hm₂.1
        omega
      · have h1 : pick x k₂ < a (k + 1) := hm₂.2
        have h2 : a (k + 1) ≤ a k₂ := ha.monotone (Nat.succ_le_of_lt hgt)
        have h3 : a k₂ ≤ pick x k₂ := (hpick_mem x k₂).1
        omega
    rw [hk₁, hk₂]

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

private def iterBound (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (iterBound h k + 1) (h (iterBound h k) + 1)

private lemma iterBound_strictMono (h : ℕ → ℕ) : StrictMono (iterBound h) :=
  strictMono_nat_of_lt_succ fun k => by
    dsimp only [iterBound]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma exists_qpoint_of_domNum_le_covM (hcov : domNum ≤ covM) :
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧ IsQPoint 𝒰 := by
  classical
  have haleph_cov : Cardinal.aleph0 < covM := lt_of_lt_of_le aleph0_lt_domNum hcov
  rcases domNum_attained with ⟨D, hD_dom, hD_card⟩
  let I : Type := domNum.ord.ToType
  have hmkI : Cardinal.mk I = Cardinal.mk D := by
    rw [Cardinal.mk_ord_toType, hD_card]
  rcases Cardinal.eq.mp hmkI with ⟨e⟩
  let aFn : I → ℕ → ℕ := fun i => iterBound (e i).1
  have ha_mono : ∀ i : I, StrictMono (aFn i) := fun i => iterBound_strictMono (e i).1
  have ha_zero : ∀ i : I, aFn i 0 = 0 := fun _ => rfl
  let stepFn : ∀ i : I, (∀ j : I, j < i → Set ℕ) → Set ℕ := fun i rec =>
    let prev : Set (Set ℕ) := Set.range fun j : Set.Iio i => rec j.1 j.2
    if h : HasInfFIP prev then
      Classical.choose (meagre_step h haleph_cov
        (lt_of_le_of_lt Cardinal.mk_range_le
          (lt_of_lt_of_le (Cardinal.mk_Iio_toType_ord_lt i) hcov))
        (ha_mono i) (ha_zero i))
    else
      Set.univ
  let seq : I → Set ℕ := WellFoundedLT.fix stepFn
  have hseq_eq : ∀ (i : I) (hlt : HasInfFIP (Set.range fun j : Set.Iio i => seq j.1)),
      seq i = Classical.choose (meagre_step hlt haleph_cov
        (lt_of_le_of_lt Cardinal.mk_range_le
          (lt_of_lt_of_le (Cardinal.mk_Iio_toType_ord_lt i) hcov))
        (ha_mono i) (ha_zero i)) := by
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
      have hspec := (Classical.choose_spec (meagre_step hlt_fip haleph_cov
        (lt_of_le_of_lt Cardinal.mk_range_le
          (lt_of_lt_of_le (Cardinal.mk_Iio_toType_ord_lt i) hcov))
        (ha_mono i) (ha_zero i))).1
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
  intro p hpfin
  let g : ℕ → ℕ := fun m =>
    ((Finset.range (m + 1)).biUnion fun x => (hpfin (p x)).toFinset).sup id
  have hg_le : ∀ {x y m : ℕ}, x ≤ m → p y = p x → y ≤ g m := by
    intro x y m hxm hpy
    refine Finset.le_sup (f := id) ?_
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_range.mpr (Nat.lt_succ_of_le hxm), ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_singleton_iff.mpr hpy
  rcases hD_dom g with ⟨h, hhD, N, hN⟩
  let i : I := e.symm ⟨h, hhD⟩
  have hei : (e i).1 = h := congrArg Subtype.val (e.apply_symm_apply ⟨h, hhD⟩)
  have hlt_fip : HasInfFIP (Set.range fun j : Set.Iio i => seq j.1) := by
    intro s hs
    refine hall_fip s ?_
    intro A hA
    rcases hs hA with ⟨⟨j, _⟩, rfl⟩
    exact ⟨j, rfl⟩
  have hQ_sub : ∀ k : ℕ, (seq i ∩ Set.Ico (aFn i k) (aFn i (k + 1))).Subsingleton := by
    have hspec := (Classical.choose_spec (meagre_step hlt_fip haleph_cov
      (lt_of_le_of_lt Cardinal.mk_range_le
        (lt_of_lt_of_le (Cardinal.mk_Iio_toType_ord_lt i) hcov))
      (ha_mono i) (ha_zero i))).2
    rw [← hseq_eq i hlt_fip] at hspec
    exact hspec
  let Bad : Set ℕ := ⋃ x ∈ Finset.range (N + 1), p ⁻¹' {p x}
  have hBad_fin : Bad.Finite := (Finset.finite_toSet _).biUnion fun x _ => hpfin (p x)
  have hBad_compl : Badᶜ ∈ 𝒰 := hfree (Filter.mem_cofinite.mpr (by simpa using hBad_fin))
  let Q' : Set ℕ := seq i ∩ Badᶜ
  have hQ'_mem : Q' ∈ 𝒰 := Filter.inter_mem (hmem (seq i) ⟨i, rfl⟩) hBad_compl
  let blk : ℕ → ℕ := fun x => Classical.choose (exists_interval_index (ha_mono i) (ha_zero i) x)
  have hblk_spec : ∀ x : ℕ, aFn i (blk x) ≤ x ∧ x < aFn i (blk x + 1) :=
    fun x => Classical.choose_spec (exists_interval_index (ha_mono i) (ha_zero i) x)
  let Qeven : Set ℕ := {x ∈ Q' | Even (blk x)}
  let Qodd : Set ℕ := {x ∈ Q' | Odd (blk x)}
  have hunion : Q' = Qeven ∪ Qodd := by
    ext x
    simp only [Qeven, Qodd, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hx
      rcases Nat.even_or_odd (blk x) with he | ho
      · exact Or.inl ⟨hx, he⟩
      · exact Or.inr ⟨hx, ho⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hpair_same_blk : ∀ {x y : ℕ}, x ∈ Q' → y ∈ Q' → p x = p y → x ≤ y →
      blk y = blk x ∨ blk y = blk x + 1 := by
    intro x y hxQ hyQ hpxy hxy
    have hxgt : N < x := by
      by_contra hle
      have hxN : x ≤ N := le_of_not_gt hle
      exact hxQ.2 (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hxN))
        (Set.mem_singleton (p x)))
    have ha1_ge : N ≤ aFn i (blk x + 1) := le_trans (le_of_lt hxgt) (le_of_lt (hblk_spec x).2)
    have hy_le_g : y ≤ g (aFn i (blk x + 1)) := hg_le (le_of_lt (hblk_spec x).2) hpxy.symm
    have hg_le_h : g (aFn i (blk x + 1)) ≤ h (aFn i (blk x + 1)) := hN _ ha1_ge
    have hh_lt : h (aFn i (blk x + 1)) < aFn i (blk x + 2) := by
      rw [← hei]
      dsimp only [aFn, iterBound]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hy_lt : y < aFn i (blk x + 2) := lt_of_le_of_lt (le_trans hy_le_g hg_le_h) hh_lt
    have hblk_le : blk x ≤ blk y := by
      by_contra hlt
      have hlt' : blk y + 1 ≤ blk x := Nat.succ_le_of_lt (lt_of_not_ge hlt)
      have h1 : y < aFn i (blk y + 1) := (hblk_spec y).2
      have h2 : aFn i (blk y + 1) ≤ aFn i (blk x) := (ha_mono i).monotone hlt'
      have h3 : aFn i (blk x) ≤ x := (hblk_spec x).1
      omega
    have hblk_lt : blk y < blk x + 2 := by
      have h1 : aFn i (blk y) < aFn i (blk x + 2) := lt_of_le_of_lt (hblk_spec y).1 hy_lt
      exact (ha_mono i).lt_iff_lt.mp h1
    omega
  rw [hunion, Ultrafilter.union_mem_iff] at hQ'_mem
  rcases hQ'_mem with heven | hodd
  · refine ⟨Qeven, heven, ?_⟩
    intro n x hx y hy
    have hpxy : p x = p y := by
      have h1 : p x = n := Set.mem_singleton_iff.mp hx.2
      have h2 : p y = n := Set.mem_singleton_iff.mp hy.2
      rw [h1, h2]
    have hsame : blk x = blk y := by
      rcases le_total x y with hxy | hyx
      · rcases hpair_same_blk hx.1.1 hy.1.1 hpxy hxy with heq | hsucc
        · exact heq.symm
        · exfalso
          rcases hx.1.2 with ⟨a, ha⟩
          rcases hy.1.2 with ⟨b, hb⟩
          omega
      · rcases hpair_same_blk hy.1.1 hx.1.1 hpxy.symm hyx with heq | hsucc
        · exact heq
        · exfalso
          rcases hx.1.2 with ⟨a, ha⟩
          rcases hy.1.2 with ⟨b, hb⟩
          omega
    refine hQ_sub (blk x) ⟨hx.1.1.1, hblk_spec x⟩ ⟨hy.1.1.1, ?_⟩
    rw [hsame]
    exact hblk_spec y
  · refine ⟨Qodd, hodd, ?_⟩
    intro n x hx y hy
    have hpxy : p x = p y := by
      have h1 : p x = n := Set.mem_singleton_iff.mp hx.2
      have h2 : p y = n := Set.mem_singleton_iff.mp hy.2
      rw [h1, h2]
    have hsame : blk x = blk y := by
      rcases le_total x y with hxy | hyx
      · rcases hpair_same_blk hx.1.1 hy.1.1 hpxy hxy with heq | hsucc
        · exact heq.symm
        · exfalso
          rcases hx.1.2 with ⟨a, ha⟩
          rcases hy.1.2 with ⟨b, hb⟩
          omega
      · rcases hpair_same_blk hy.1.1 hx.1.1 hpxy.symm hyx with heq | hsucc
        · exact heq
        · exfalso
          rcases hx.1.2 with ⟨a, ha⟩
          rcases hy.1.2 with ⟨b, hb⟩
          omega
    refine hQ_sub (blk x) ⟨hx.1.1.1, hblk_spec x⟩ ⟨hy.1.1.1, ?_⟩
    rw [hsame]
    exact hblk_spec y

private def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

private lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun n => by
    dsimp only [tri]
    omega

private lemma qpoint_isAsymptoticallyDiscrete {𝒰 : Ultrafilter ℕ}
    (hq : IsQPoint 𝒰) : IsAsymptoticallyDiscreteUltrafilter 𝒰 := by
  classical
  intro f hf
  let blk : ℕ → ℕ := fun m => Classical.choose (exists_interval_index tri_strictMono rfl m)
  have hblk_spec : ∀ m : ℕ, tri (blk m) ≤ m ∧ m < tri (blk m + 1) :=
    fun m => Classical.choose_spec (exists_interval_index tri_strictMono rfl m)
  let p : ℕ → ℕ := fun k => blk (f k).natAbs
  have hpfin : ∀ j : ℕ, (p ⁻¹' {j}).Finite := by
    intro j
    have hsub : p ⁻¹' {j} ⊆ f ⁻¹' (Finset.Icc (-(tri (j + 1) : ℤ)) (tri (j + 1) : ℤ) : Set ℤ) := by
      intro k hk
      have hpk : blk (f k).natAbs = j := Set.mem_singleton_iff.mp hk
      have hlt : (f k).natAbs < tri (j + 1) := by
        rw [← hpk]
        exact (hblk_spec (f k).natAbs).2
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_Icc]
      have habs : |f k| ≤ (tri (j + 1) : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_le.mpr (le_of_lt hlt)
      exact abs_le.mp habs
    exact ((Finset.finite_toSet _).preimage hf.injOn).subset hsub
  rcases hq p hpfin with ⟨U₀, hU₀, hU₀_sub⟩
  let Ueven : Set ℕ := {k ∈ U₀ | Even (p k)}
  let Uodd : Set ℕ := {k ∈ U₀ | Odd (p k)}
  have hunion : U₀ = Ueven ∪ Uodd := by
    ext k
    simp only [Ueven, Uodd, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hk
      rcases Nat.even_or_odd (p k) with he | ho
      · exact Or.inl ⟨hk, he⟩
      · exact Or.inr ⟨hk, ho⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdist : ∀ {a b : ℕ} {U : Set ℕ},
      (∀ k ∈ U, k ∈ U₀) →
      (∀ x ∈ U, ∀ y ∈ U, (Even (p x) ↔ Even (p y))) →
      a ∈ U → b ∈ U → a ≠ b →
      (min (p a) (p b) + 2 : ℤ) ≤ |f a - f b| := by
    intro a b U hsubU hpar haU hbU hab
    have hpne : p a ≠ p b := by
      intro hpeq
      have := hU₀_sub (p a) ⟨hsubU a haU, Set.mem_singleton _⟩
        ⟨hsubU b hbU, Set.mem_singleton_iff.mpr hpeq.symm⟩
      exact hab this
    have hgap2 : ∀ {u v : ℕ}, u ∈ U → v ∈ U → p u < p v → (p u + 2 : ℤ) ≤ |f u - f v| := by
      intro u v huU hvU hpuv
      have hpar_uv : Even (p u) ↔ Even (p v) := hpar u huU v hvU
      have hge2 : p u + 2 ≤ p v := by
        by_contra hlt
        have heq : p v = p u + 1 := by omega
        rw [heq, Nat.even_add_one] at hpar_uv
        exact iff_not_self hpar_uv
      have h1 : (f u).natAbs < tri (p u + 1) := (hblk_spec (f u).natAbs).2
      have h2 : tri (p u + 2) ≤ tri (p v) := tri_strictMono.monotone hge2
      have h3 : tri (p v) ≤ (f v).natAbs := (hblk_spec (f v).natAbs).1
      have htri : tri (p u + 2) = tri (p u + 1) + (p u + 2) := rfl
      have hnat : (f u).natAbs + (p u + 2) ≤ (f v).natAbs := by omega
      have hrev : |(|f v| - |f u|)| ≤ |f v - f u| := abs_abs_sub_abs_le_abs_sub (f v) (f u)
      have hsub_ge : (p u + 2 : ℤ) ≤ |f v| - |f u| := by
        rw [← Int.natCast_natAbs (f v), ← Int.natCast_natAbs (f u)]
        omega
      have hle1 : (p u + 2 : ℤ) ≤ |(|f v| - |f u|)| := le_trans hsub_ge (le_abs_self _)
      rw [abs_sub_comm]
      exact le_trans hle1 hrev
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt)]
      exact hgap2 haU hbU hlt
    · rw [min_eq_right (le_of_lt hgt), abs_sub_comm]
      exact hgap2 hbU haU hgt
  rw [hunion, Ultrafilter.union_mem_iff] at hU₀
  rcases hU₀ with heven | hodd
  · refine ⟨Ueven, heven, ?_⟩
    intro r
    let E : Set ℕ := ⋃ j ∈ Finset.range r, Ueven ∩ p ⁻¹' {j}
    have hE_fin : E.Finite := (Finset.finite_toSet _).biUnion fun j _ =>
      ((hU₀_sub j).anti (fun k hk => ⟨hk.1.1, hk.2⟩)).finite
    refine ⟨f '' E, hE_fin.image f, ?_⟩
    rintro x ⟨⟨a, haU, rfl⟩, hxnot⟩ y ⟨⟨b, hbU, rfl⟩, hynot⟩ hxy
    have hab : a ≠ b := fun h => hxy (congrArg f h)
    have hpa : r ≤ p a := by
      by_contra hlt
      exact hxnot ⟨a, Set.mem_biUnion (Finset.mem_range.mpr (lt_of_not_ge hlt))
        ⟨haU, Set.mem_singleton _⟩, rfl⟩
    have hpb : r ≤ p b := by
      by_contra hlt
      exact hynot ⟨b, Set.mem_biUnion (Finset.mem_range.mpr (lt_of_not_ge hlt))
        ⟨hbU, Set.mem_singleton _⟩, rfl⟩
    have hmin : (r : ℤ) ≤ (min (p a) (p b) + 2 : ℤ) := by
      have : r ≤ min (p a) (p b) := le_min hpa hpb
      omega
    exact le_trans hmin (hdist (fun _ hk => hk.1)
      (fun u hu v hv => iff_of_true hu.2 hv.2) haU hbU hab)
  · refine ⟨Uodd, hodd, ?_⟩
    intro r
    let E : Set ℕ := ⋃ j ∈ Finset.range r, Uodd ∩ p ⁻¹' {j}
    have hE_fin : E.Finite := (Finset.finite_toSet _).biUnion fun j _ =>
      ((hU₀_sub j).anti (fun k hk => ⟨hk.1.1, hk.2⟩)).finite
    refine ⟨f '' E, hE_fin.image f, ?_⟩
    rintro x ⟨⟨a, haU, rfl⟩, hxnot⟩ y ⟨⟨b, hbU, rfl⟩, hynot⟩ hxy
    have hab : a ≠ b := fun h => hxy (congrArg f h)
    have hpa : r ≤ p a := by
      by_contra hlt
      exact hxnot ⟨a, Set.mem_biUnion (Finset.mem_range.mpr (lt_of_not_ge hlt))
        ⟨haU, Set.mem_singleton _⟩, rfl⟩
    have hpb : r ≤ p b := by
      by_contra hlt
      exact hynot ⟨b, Set.mem_biUnion (Finset.mem_range.mpr (lt_of_not_ge hlt))
        ⟨hbU, Set.mem_singleton _⟩, rfl⟩
    have hmin : (r : ℤ) ≤ (min (p a) (p b) + 2 : ℤ) := by
      have : r ≤ min (p a) (p b) := le_min hpa hpb
      omega
    exact le_trans hmin (hdist (fun _ hk => hk.1)
      (fun u hu v hv => iff_of_false (Nat.not_even_iff_odd.mpr hu.2) (Nat.not_even_iff_odd.mpr hv.2))
      haU hbU hab)

end OMA.P_mo_326372_R1_H2

theorem OMA.solution : OMA.R_mo_326372_R1.H2 := by
  intro hcov
  rcases OMA.P_mo_326372_R1_H2.exists_qpoint_of_domNum_le_covM hcov with ⟨𝒰, hfree, hq⟩
  exact ⟨𝒰, hfree, OMA.P_mo_326372_R1_H2.qpoint_isAsymptoticallyDiscrete hq⟩
