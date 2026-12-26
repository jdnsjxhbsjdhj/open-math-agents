import OMAReductions.R_mo_396784_R1
import Mathlib

-- Credit: @GusEllerm

/-!
# Proof of `mo-396784.R1.H2`

Given an atomless, countably dense σ-ideal `I` on Cantor space `ℕ → Bool`, we:
1. Show `∅ ∈ I` and `{x} ∈ I` for every `x`, hence `κ = add(I) = sInf {μ | ∃ f : μ.out → ..., (⋃ f) ∉ I}`
   satisfies `ℵ₀ < κ ≤ 𝔠` and `I` is `κ`-complete.
2. Prove `κ.IsRegular` via `Order.le_cof_iff` on `κ.ord.ToType`.
3. Choose `g : κ.out → Set CantorSpace` with `g i ∈ I` and `X = ⋃ i, g i ∉ I`, pick `π : CantorSpace → κ.out`
   with `x ∈ g (π x)` for `x ∈ X`, and define the pullback ideal `J = {E | X ∩ π⁻¹(E) ∈ I}` on `κ.out`.
4. Show `J` is proper, downward closed, `κ`-complete, contains all singletons, and is `c.c.c.`
   (every pairwise disjoint family of `J`-positive sets is countable via `I`'s countable dense family).
5. Prove `Order.IsSuccLimit κ` using Ulam's matrix on `κ.ord.ToType` whenever `κ = Order.succ μ`.
6. Prove `J` is atomless using an injection `κ.out ↪ (ℕ → Bool)` (from `κ ≤ 𝔠`): any atom of `J`
   induces a σ-complete nonprincipal ultrafilter on `κ.out`, whose intersection over all coordinates
   is a subsingleton in `J`, contradiction.
7. Prove `J` is countably dense via Zorn's lemma: for each `n`, a maximal pairwise disjoint
   `J`-positive subfamily `ℳ_n` of `{D | A n ∩ (X ∩ π⁻¹(D)) ∈ I}` is countable by `c.c.c.`,
   and `B n = (⋃₀ ℳ_n)ᶜ` satisfies `B n \ E ∈ J` whenever `A n \ (X ∩ π⁻¹(E)) ∈ I`.
-/

namespace OMA.P_mo_396784_R1_H2

open OMA.S_mo_396784 Cardinal Set Order Ordinal
open scoped Classical

private lemma card_Iio_lt_of_toType {κ : Cardinal.{0}} (x : κ.ord.ToType) :
    #(Set.Iio x) < κ := by
  have hlt : Ordinal.typein (· < · : κ.ord.ToType → κ.ord.ToType → Prop) x < κ.ord := by
    have h1 := Ordinal.typein_lt_type (· < · : κ.ord.ToType → κ.ord.ToType → Prop) x
    simpa [Ordinal.type_toType] using h1
  have hcard : #(Set.Iio x) = (Ordinal.typein (· < · : κ.ord.ToType → κ.ord.ToType → Prop) x).card := by
    rw [Ordinal.card_typein]
    rfl
  rw [hcard]
  exact Cardinal.lt_ord.mp hlt

private lemma card_Iic_lt_of_toType {κ : Cardinal.{0}} (hinf : ℵ₀ ≤ κ) (x : κ.ord.ToType) :
    #(Set.Iic x) < κ := by
  have hsub : Set.Iic x ⊆ Set.Iio x ∪ {x} := by
    intro y hy
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hy) with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr rfl
  calc
    #(Set.Iic x) ≤ #(↑(Set.Iio x ∪ {x}) : Type 0) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(Set.Iio x) + #({x} : Set κ.ord.ToType) := Cardinal.mk_union_le _ _
    _ = #(Set.Iio x) + 1 := by simp
    _ < κ := Cardinal.add_lt_of_lt hinf (card_Iio_lt_of_toType x)
        (lt_of_lt_of_le Cardinal.one_lt_aleph0 hinf)

private lemma mk_cantorSpace : #CantorSpace = Cardinal.continuum := by
  change #(ℕ → Bool) = Cardinal.continuum
  rw [Cardinal.mk_pi]
  simp only [Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id]
  exact Cardinal.two_power_aleph0

private lemma union_mem_of_iUnion_mem {α : Type} {I : Set (Set α)}
    (hmono : ∀ s t : Set α, s ⊆ t → t ∈ I → s ∈ I)
    (hiUnion : ∀ f : ℕ → Set α, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I)
    {s t : Set α} (hs : s ∈ I) (ht : t ∈ I) : s ∪ t ∈ I := by
  let f : ℕ → Set α := fun n => if n = 0 then s else t
  have hf : ∀ n, f n ∈ I := fun n => by
    by_cases h : n = 0
    · simpa [f, h] using hs
    · simpa [f, h] using ht
  have hsub : s ∪ t ⊆ ⋃ n, f n := by
    intro x hx
    rcases hx with hxs | hxt
    · exact Set.mem_iUnion.mpr ⟨0, by simpa [f] using hxs⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simpa [f] using hxt⟩
  exact hmono _ _ hsub (hiUnion f hf)

private lemma countable_iUnion_mem {α ι : Type} [Countable ι] {I : Set (Set α)}
    (hempty : ∅ ∈ I)
    (hiUnion : ∀ f : ℕ → Set α, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I)
    (f : ι → Set α) (hf : ∀ i, f i ∈ I) : (⋃ i, f i) ∈ I := by
  by_cases hne : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    have heq : (⋃ i, f i) = ⋃ n, f (e n) := by
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => let ⟨n, hn⟩ := he i; ⟨n, hn.symm ▸ hi⟩,
        fun ⟨n, hn⟩ => ⟨e n, hn⟩⟩
    rw [heq]
    exact hiUnion (fun n => f (e n)) (fun n => hf (e n))
  · have hI : IsEmpty ι := not_nonempty_iff.mp hne
    have heq : (⋃ i, f i) = ∅ := by
      ext x
      simp
    rw [heq]
    exact hempty

private lemma ccc_of_dense {α : Type} {I : Set (Set α)}
    (hmono : ∀ s t : Set α, s ⊆ t → t ∈ I → s ∈ I)
    (hunion : ∀ s t : Set α, s ∈ I → t ∈ I → s ∪ t ∈ I)
    {A : ℕ → Set α} (hApos : ∀ n, A n ∉ I)
    (hAdense : ∀ s : Set α, s ∉ I → ∃ n, A n \ s ∈ I)
    {ι : Type} (F : ι → Set α) (hFpos : ∀ i, F i ∉ I)
    (hFdisj : Pairwise fun i j => Disjoint (F i) (F j)) :
    Countable ι := by
  choose φ hφ using fun i : ι => hAdense (F i) (hFpos i)
  have hinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hdisj := hFdisj hne
    have hsub : A (φ i) ⊆ (A (φ i) \ F i) ∪ (A (φ j) \ F j) := by
      intro x hx
      by_cases hxi : x ∈ F i
      · right
        refine ⟨hij ▸ hx, fun hxj => ?_⟩
        exact Set.disjoint_left.mp hdisj hxi hxj
      · left
        exact ⟨hx, hxi⟩
    exact hApos (φ i) (hmono _ _ hsub (hunion _ _ (hφ i) (hφ j)))
  exact hinj.countable

theorem main_proof : OMA.R_mo_396784_R1.H2 := by
  intro I huniv hmono hiUnion hatom ⟨A, hApos, hAdense⟩
  have hunion : ∀ s t : Set CantorSpace, s ∈ I → t ∈ I → s ∪ t ∈ I :=
    fun s t hs ht => union_mem_of_iUnion_mem hmono hiUnion hs ht
  -- Step 1: ∅ ∈ I and every singleton is in I
  have hempty : (∅ : Set CantorSpace) ∈ I := by
    obtain ⟨n, hn⟩ := hAdense Set.univ huniv
    simpa using hn
  have hsing : ∀ x : CantorSpace, ({x} : Set CantorSpace) ∈ I := by
    intro x
    by_contra hx
    obtain ⟨t, htsub, htpos, hdiffpos⟩ := hatom {x} hx
    rcases Set.subset_singleton_iff_eq.mp htsub with rfl | rfl
    · exact htpos hempty
    · exact hdiffpos (by simpa using hempty)
  -- Step 2: Additivity cardinal κ
  let Sadd : Set Cardinal.{0} :=
    {μ : Cardinal.{0} | ∃ f : μ.out → Set CantorSpace, (∀ i, f i ∈ I) ∧ (⋃ i, f i) ∉ I}
  have hcont_mem : Cardinal.continuum ∈ Sadd := by
    have heq : #(Cardinal.continuum.out) = #CantorSpace := by
      rw [Cardinal.mk_out, mk_cantorSpace]
    obtain ⟨e⟩ := Cardinal.eq.mp heq
    refine ⟨fun i => {e i}, fun i => hsing (e i), ?_⟩
    have hun : (⋃ i, ({e i} : Set CantorSpace)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact ⟨e.symm x, by simp⟩
    rw [hun]
    exact huniv
  let κ : Cardinal.{0} := sInf Sadd
  have hκ_mem : κ ∈ Sadd := csInf_mem ⟨Cardinal.continuum, hcont_mem⟩
  have hκ_le_cont : κ ≤ Cardinal.continuum := csInf_le (OrderBot.bddBelow Sadd) hcont_mem
  have hκ_comp : ∀ (ι : Type), #ι < κ → ∀ f : ι → Set CantorSpace,
      (∀ i, f i ∈ I) → (⋃ i, f i) ∈ I := by
    intro ι hι f hf
    by_contra hnot
    have heq : #((#ι).out) = #ι := Cardinal.mk_out (#ι)
    obtain ⟨e⟩ := Cardinal.eq.mp heq
    have hmem : #ι ∈ Sadd := by
      refine ⟨fun j => f (e j), fun j => hf (e j), ?_⟩
      have hun : (⋃ j, f (e j)) = ⋃ i, f i := by
        ext x
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
      rwa [hun]
    exact not_le_of_gt hι (csInf_le (OrderBot.bddBelow Sadd) hmem)
  obtain ⟨g, hg_mem, hg_not⟩ := hκ_mem
  have haleph0_lt : ℵ₀ < κ := by
    by_contra hle
    have hle' : κ ≤ ℵ₀ := le_of_not_gt hle
    have hcnt : Countable κ.out := by
      have hle_nat : #(κ.out) ≤ #ℕ := by
        simpa [Cardinal.mk_out, Cardinal.mk_nat] using hle'
      obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle_nat
      exact f.injective.countable
    exact hg_not (countable_iUnion_mem hempty hiUnion g hg_mem)
  have haleph0_le : ℵ₀ ≤ κ := le_of_lt haleph0_lt
  -- Step 3: κ is regular
  have hκ_reg : κ.IsRegular := by
    refine ⟨haleph0_le, ?_⟩
    rw [← Ordinal.cof_toType, Order.le_cof_iff]
    intro s hs
    by_contra hlt
    have hs_lt : #s < κ := lt_of_not_ge hlt
    have heq : #(κ.ord.ToType) = #(κ.out) := by
      rw [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_out]
    obtain ⟨e⟩ := Cardinal.eq.mp heq
    have hun_eq : (⋃ i, g i) = ⋃ y : s, (⋃ x : Set.Iic y.1, g (e x.1)) := by
      ext z
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨y, hys, hle⟩ := hs (e.symm i)
        exact ⟨⟨y, hys⟩, ⟨e.symm i, hle⟩, by simpa using hi⟩
      · rintro ⟨_, x, hx⟩
        exact ⟨e x.1, hx⟩
    have hinner : ∀ y : s, (⋃ x : Set.Iic y.1, g (e x.1)) ∈ I := fun y =>
      hκ_comp (Set.Iic y.1) (card_Iic_lt_of_toType haleph0_le y.1)
        (fun x => g (e x.1)) (fun x => hg_mem (e x.1))
    have houter := hκ_comp s hs_lt (fun y : s => ⋃ x : Set.Iic y.1, g (e x.1)) hinner
    rw [← hun_eq] at houter
    exact hg_not houter
  -- Step 4: Pullback ideal J on κ.out
  let X : Set CantorSpace := ⋃ i, g i
  have hκ_ne : Nonempty κ.out := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
    exact hκ_reg.ne_zero
  let i₀ : κ.out := Classical.arbitrary κ.out
  let π : CantorSpace → κ.out := fun x =>
    if hx : x ∈ X then Classical.choose (Set.mem_iUnion.mp hx) else i₀
  have hπ_mem : ∀ x, ∀ hx : x ∈ X, x ∈ g (π x) := by
    intro x hx
    simp only [π, dif_pos hx]
    exact Classical.choose_spec (Set.mem_iUnion.mp hx)
  let J : Set (Set κ.out) := {E : Set κ.out | X ∩ π ⁻¹' E ∈ I}
  have hJ_univ : Set.univ ∉ J := by
    simpa [J, X] using hg_not
  have hJ_down : ∀ s t : Set κ.out, s ⊆ t → t ∈ J → s ∈ J := by
    intro s t hst ht
    exact hmono _ _ (Set.inter_subset_inter_right X (Set.preimage_mono hst)) ht
  have hJ_comp : ∀ (ι : Type), #ι < κ → ∀ f : ι → Set κ.out,
      (∀ i, f i ∈ J) → (⋃ i, f i) ∈ J := by
    intro ι hι f hf
    show X ∩ π ⁻¹' (⋃ i, f i) ∈ I
    rw [Set.preimage_iUnion, Set.inter_iUnion]
    exact hκ_comp ι hι (fun i => X ∩ π ⁻¹' f i) hf
  have hJ_empty : (∅ : Set κ.out) ∈ J := by
    simpa [J] using hempty
  have hJ_union : ∀ s t : Set κ.out, s ∈ J → t ∈ J → s ∪ t ∈ J := by
    intro s t hs ht
    show X ∩ π ⁻¹' (s ∪ t) ∈ I
    rw [Set.preimage_union, Set.inter_union_distrib_left]
    exact hunion _ _ hs ht
  have hJ_sing : ∀ i : κ.out, ({i} : Set κ.out) ∈ J := by
    intro i
    have hsub : X ∩ π ⁻¹' {i} ⊆ g i := by
      intro x ⟨hxX, hxi⟩
      have hEq : π x = i := hxi
      rw [← hEq]
      exact hπ_mem x hxX
    exact hmono _ _ hsub (hg_mem i)
  have hJ_of_lt : ∀ E : Set κ.out, #E < κ → E ∈ J := by
    intro E hE
    have heq : E = ⋃ x : E, ({x.1} : Set κ.out) := by
      ext y
      simp
    rw [heq]
    exact hJ_comp E hE (fun x => {x.1}) (fun x => hJ_sing x.1)
  have hJ_ccc : ∀ {ι : Type} (F : ι → Set κ.out), (∀ i, F i ∉ J) →
      (Pairwise fun i j => Disjoint (F i) (F j)) → Countable ι := by
    intro ι F hFpos hFdisj
    refine ccc_of_dense hmono hunion hApos hAdense (fun i => X ∩ π ⁻¹' F i) hFpos ?_
    intro i j hij
    exact ((hFdisj hij).preimage π).mono Set.inter_subset_right Set.inter_subset_right
  -- Step 5: κ is a limit cardinal (Ulam's matrix rules out κ = Order.succ μ)
  have hκ_lim : Order.IsSuccLimit κ := by
    rw [Cardinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_ne]
    refine ⟨hκ_reg.ne_zero, fun μ hμ => ?_⟩
    have hμ_lt : μ < κ := by
      rw [← hμ]
      exact Order.lt_succ μ
    have hμ_inf : ℵ₀ ≤ μ := by
      have h1 : ℵ₀ < Order.succ μ := hμ ▸ haleph0_lt
      exact Order.le_of_lt_succ h1
    have heq : #(κ.ord.ToType) = #(κ.out) := by
      rw [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_out]
    obtain ⟨e⟩ := Cardinal.eq.mp heq
    -- Ulam matrix on κ.ord.ToType
    have hf_ex : ∀ γ : κ.ord.ToType, Nonempty (Set.Iio γ ↪ μ.out) := by
      intro γ
      rw [← Cardinal.le_def, Cardinal.mk_out]
      have hlt : #(Set.Iio γ) < Order.succ μ := by
        rw [hμ]
        exact card_Iio_lt_of_toType γ
      exact Order.le_of_lt_succ hlt
    let f : ∀ γ : κ.ord.ToType, Set.Iio γ ↪ μ.out := fun γ => Classical.choice (hf_ex γ)
    let U : μ.out → κ.ord.ToType → Set κ.out :=
      fun a b => e '' {γ : κ.ord.ToType | ∃ h : b < γ, f γ ⟨b, h⟩ = a}
    have hU_disj : ∀ a : μ.out, Pairwise fun b₁ b₂ : κ.ord.ToType => Disjoint (U a b₁) (U a b₂) := by
      intro a b₁ b₂ hne
      rw [Set.disjoint_left]
      rintro y ⟨γ₁, ⟨h₁, hf₁⟩, rfl⟩ ⟨γ₂, ⟨h₂, hf₂⟩, hEq⟩
      have hγ : γ₁ = γ₂ := e.injective hEq.symm
      subst hγ
      have hsub : (⟨b₁, h₁⟩ : Set.Iio γ₁) = ⟨b₂, h₂⟩ := (f γ₁).injective (hf₁.trans hf₂.symm)
      exact hne (congrArg Subtype.val hsub)
    have hU_cover : ∀ b : κ.ord.ToType, (⋃ a : μ.out, U a b) ∉ J := by
      intro b hcov
      have hcompl_sub : Set.univ \ (⋃ a : μ.out, U a b) ⊆ e '' Set.Iic b := by
        intro y hy
        have hnot : y ∉ ⋃ a : μ.out, U a b := hy.2
        refine ⟨e.symm y, ?_, by simp⟩
        by_contra hnotle
        have hlt : b < e.symm y := lt_of_not_ge hnotle
        apply hnot
        exact Set.mem_iUnion.mpr ⟨f (e.symm y) ⟨b, hlt⟩, e.symm y, ⟨hlt, rfl⟩, by simp⟩
      have hcard_img : #(e '' Set.Iic b) < κ := by
        calc
          #(e '' Set.Iic b) ≤ #(Set.Iic b) := Cardinal.mk_image_le
          _ < κ := card_Iic_lt_of_toType haleph0_le b
      have hcompl_mem : Set.univ \ (⋃ a : μ.out, U a b) ∈ J :=
        hJ_down _ _ hcompl_sub (hJ_of_lt _ hcard_img)
      have huniv_sub : Set.univ ⊆ (⋃ a : μ.out, U a b) ∪ (Set.univ \ (⋃ a : μ.out, U a b)) := by
        intro y _
        by_cases hy : y ∈ ⋃ a : μ.out, U a b
        · exact Or.inl hy
        · exact Or.inr ⟨trivial, hy⟩
      exact hJ_univ (hJ_down _ _ huniv_sub (hJ_union _ _ hcov hcompl_mem))
    have hex_a : ∀ b : κ.ord.ToType, ∃ a : μ.out, U a b ∉ J := by
      intro b
      by_contra hall
      push Not at hall
      have hμ_card : #(μ.out) < κ := by simpa [Cardinal.mk_out] using hμ_lt
      exact hU_cover b (hJ_comp μ.out hμ_card (fun a => U a b) hall)
    choose α hα using hex_a
    have hfib_uncount : ∃ a : μ.out, ¬ Countable {b : κ.ord.ToType | α b = a} := by
      by_contra hall
      push Not at hall
      have hle_sum : #(κ.ord.ToType) ≤ Cardinal.sum (fun a : μ.out => #({b : κ.ord.ToType | α b = a})) := by
        let gsum : κ.ord.ToType → Σ a : μ.out, {b : κ.ord.ToType | α b = a} :=
          fun b => ⟨α b, ⟨b, rfl⟩⟩
        have hinj : Function.Injective gsum := fun b₁ b₂ h => by
          have := congrArg (fun p => p.2.1) h
          exact this
        simpa [Cardinal.mk_sigma] using Cardinal.mk_le_of_injective hinj
      have hsum_le : Cardinal.sum (fun a : μ.out => #({b : κ.ord.ToType | α b = a})) ≤ μ := by
        calc
          Cardinal.sum (fun a : μ.out => #({b : κ.ord.ToType | α b = a}))
              ≤ Cardinal.sum (fun _ : μ.out => (ℵ₀ : Cardinal.{0})) := by
                apply Cardinal.sum_le_sum
                intro a
                have hcnt : Countable {b : κ.ord.ToType | α b = a} := hall a
                exact Cardinal.mk_le_aleph0
          _ = #(μ.out) * ℵ₀ := by simp
          _ = μ * ℵ₀ := by rw [Cardinal.mk_out]
          _ = μ := Cardinal.mul_eq_left hμ_inf hμ_inf (Cardinal.aleph0_ne_zero)
      have hκ_le_μ : κ ≤ μ := by
        calc
          κ = #(κ.ord.ToType) := by rw [Cardinal.mk_toType, Cardinal.card_ord]
          _ ≤ μ := hle_sum.trans hsum_le
      exact not_le_of_gt hμ_lt hκ_le_μ
    obtain ⟨a₀, ha₀⟩ := hfib_uncount
    apply ha₀
    refine hJ_ccc (fun b : {b : κ.ord.ToType | α b = a₀} => U a₀ b.1) ?_ ?_
    · intro b
      have hb : α b.1 = a₀ := b.2
      have h := hα b.1
      rwa [hb] at h
    · intro b₁ b₂ hne
      exact hU_disj a₀ (fun h => hne (Subtype.ext h))
  -- Step 6: J is atomless (no σ-complete nonprincipal ultrafilter on κ ≤ continuum)
  have hJ_atomless : ∀ E : Set κ.out, E ∉ J → ∃ T ⊆ E, T ∉ J ∧ E \ T ∉ J := by
    intro E hE
    by_contra hno
    push Not at hno
    have hsplit : ∀ T : Set κ.out, E ∩ T ∈ J ∨ E \ T ∈ J := by
      intro T
      by_cases h1 : E ∩ T ∈ J
      · exact Or.inl h1
      · right
        have h2 := hno (E ∩ T) Set.inter_subset_left h1
        have hsub : E \ T ⊆ E \ (E ∩ T) := fun x ⟨hxE, hxT⟩ => ⟨hxE, fun ⟨_, h⟩ => hxT h⟩
        exact hJ_down _ _ hsub h2
    have hle_cantor : #(κ.out) ≤ #CantorSpace := by
      rw [Cardinal.mk_out, mk_cantorSpace]
      exact hκ_le_cont
    obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp hle_cantor
    let S : ℕ → Set κ.out := fun n => {i : κ.out | ι i n = true}
    let b : ℕ → Bool := fun n => if E ∩ S n ∈ J then false else true
    have hbad : ∀ n : ℕ, E ∩ {i : κ.out | ι i n ≠ b n} ∈ J := by
      intro n
      by_cases h1 : E ∩ S n ∈ J
      · have hbn : b n = false := by simp [b, h1]
        have heq : {i : κ.out | ι i n ≠ b n} = S n := by
          ext i
          simp [hbn, S]
        rw [heq]
        exact h1
      · have hbn : b n = true := by simp [b, h1]
        have h2 : E \ S n ∈ J := (hsplit (S n)).resolve_left h1
        have heq : E ∩ {i : κ.out | ι i n ≠ b n} = E \ S n := by
          ext i
          simp [hbn, S]
        rw [heq]
        exact h2
    have hnat_lt : #(ℕ) < κ := by simpa [Cardinal.mk_nat] using haleph0_lt
    have hUbad : (⋃ n : ℕ, E ∩ {i : κ.out | ι i n ≠ b n}) ∈ J :=
      hJ_comp ℕ hnat_lt (fun n => E ∩ {i : κ.out | ι i n ≠ b n}) hbad
    have hrem_subsing : (E \ ⋃ n : ℕ, E ∩ {i : κ.out | ι i n ≠ b n}).Subsingleton := by
      intro i₁ hi₁ i₂ hi₂
      apply ι.injective
      funext n
      have h1 : ι i₁ n = b n := by
        by_contra hne
        exact hi₁.2 (Set.mem_iUnion.mpr ⟨n, hi₁.1, hne⟩)
      have h2 : ι i₂ n = b n := by
        by_contra hne
        exact hi₂.2 (Set.mem_iUnion.mpr ⟨n, hi₂.1, hne⟩)
      exact h1.trans h2.symm
    have hrem_mem : E \ (⋃ n : ℕ, E ∩ {i : κ.out | ι i n ≠ b n}) ∈ J := by
      rcases hrem_subsing.eq_empty_or_singleton with h0 | ⟨i, hi⟩
      · rw [h0]; exact hJ_empty
      · rw [hi]; exact hJ_sing i
    have hEsub : E ⊆ (⋃ n : ℕ, E ∩ {i : κ.out | ι i n ≠ b n}) ∪
        (E \ ⋃ n : ℕ, E ∩ {i : κ.out | ι i n ≠ b n}) := by
      intro i hi
      by_cases hmem : i ∈ ⋃ n : ℕ, E ∩ {i : κ.out | ι i n ≠ b n}
      · exact Or.inl hmem
      · exact Or.inr ⟨hi, hmem⟩
    exact hE (hJ_down _ _ hEsub (hJ_union _ _ hUbad hrem_mem))
  -- Step 7: J is countably dense via Zorn + c.c.c.
  have hex_B : ∀ n : ℕ, ∃ B : Set κ.out,
      A n ∩ (X ∩ π ⁻¹' Bᶜ) ∈ I ∧
      ∀ E : Set κ.out, A n \ (X ∩ π ⁻¹' E) ∈ I → B \ E ∈ J := by
    intro n
    let Fn : Set (Set κ.out) := {D : Set κ.out | D ∉ J ∧ A n ∩ (X ∩ π ⁻¹' D) ∈ I}
    let Fam : Set (Set (Set κ.out)) :=
      {M : Set (Set κ.out) | M ⊆ Fn ∧ M.Pairwise Disjoint}
    have hzorn : ∃ M, Maximal (fun x => x ∈ Fam) M := by
      refine zorn_subset Fam ?_
      intro c hc hchain
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · intro D hD
        obtain ⟨M, hMc, hDM⟩ := Set.mem_sUnion.mp hD
        exact (hc hMc).1 hDM
      · intro D₁ hD₁ D₂ hD₂ hne
        obtain ⟨M₁, hM₁c, hD₁M₁⟩ := Set.mem_sUnion.mp hD₁
        obtain ⟨M₂, hM₂c, hD₂M₂⟩ := Set.mem_sUnion.mp hD₂
        rcases hchain.total hM₁c hM₂c with h12 | h21
        · exact (hc hM₂c).2 (h12 hD₁M₁) hD₂M₂ hne
        · exact (hc hM₁c).2 hD₁M₁ (h21 hD₂M₂) hne
    obtain ⟨M, hMmax⟩ := hzorn
    obtain ⟨hMFn, hMdisj⟩ := hMmax.prop
    have hMcnt : Countable M := by
      refine hJ_ccc (fun D : M => D.1) (fun D => (hMFn D.2).1) ?_
      intro D₁ D₂ hne
      exact hMdisj D₁.2 D₂.2 (fun h => hne (Subtype.ext h))
    let U : Set κ.out := ⋃ D : M, D.1
    have hU_mem : A n ∩ (X ∩ π ⁻¹' U) ∈ I := by
      have heq : A n ∩ (X ∩ π ⁻¹' U) = ⋃ D : M, (A n ∩ (X ∩ π ⁻¹' D.1)) := by
        ext x
        simp [U]
      rw [heq]
      exact countable_iUnion_mem hempty hiUnion
        (fun D : M => A n ∩ (X ∩ π ⁻¹' D.1)) (fun D => (hMFn D.2).2)
    refine ⟨Uᶜ, by simpa using hU_mem, ?_⟩
    intro E hE
    by_contra hnot
    let D₀ : Set κ.out := Uᶜ \ E
    have hD₀_Fn : D₀ ∈ Fn := by
      refine ⟨hnot, ?_⟩
      have hsub : A n ∩ (X ∩ π ⁻¹' D₀) ⊆ A n \ (X ∩ π ⁻¹' E) := by
        intro x ⟨hxA, hxX, hxD⟩
        exact ⟨hxA, fun ⟨_, hxE⟩ => hxD.2 hxE⟩
      exact hmono _ _ hsub hE
    have hD₀_disj : ∀ D ∈ M, Disjoint D₀ D := by
      intro D hDM
      rw [Set.disjoint_left]
      intro i hiD₀ hiD
      exact hiD₀.1 (Set.mem_iUnion.mpr ⟨⟨D, hDM⟩, hiD⟩)
    have hD₀_notM : D₀ ∉ M := by
      intro hmem
      have hdisj := hD₀_disj D₀ hmem
      have hne : D₀ = ∅ := disjoint_self.mp hdisj
      apply hnot
      change D₀ ∈ J
      rw [hne]
      exact hJ_empty
    have hM'_Fam : insert D₀ M ∈ Fam := by
      refine ⟨Set.insert_subset hD₀_Fn hMFn, ?_⟩
      intro D₁ hD₁ D₂ hD₂ hne
      rcases Set.mem_insert_iff.mp hD₁ with rfl | h1M
      · rcases Set.mem_insert_iff.mp hD₂ with rfl | h2M
        · exact absurd rfl hne
        · exact hD₀_disj D₂ h2M
      · rcases Set.mem_insert_iff.mp hD₂ with rfl | h2M
        · exact (hD₀_disj D₁ h1M).symm
        · exact hMdisj h1M h2M hne
    have hEq : M = insert D₀ M := hMmax.eq_of_le hM'_Fam (Set.subset_insert D₀ M)
    exact hD₀_notM (hEq.symm ▸ Set.mem_insert D₀ M)
  choose B hBcompl hBdense using hex_B
  have hBpos_of : ∀ n (E : Set κ.out), A n \ (X ∩ π ⁻¹' E) ∈ I → B n ∉ J := by
    intro n E hE hBnJ
    have hsub : A n ⊆ (A n \ (X ∩ π ⁻¹' E)) ∪ (A n ∩ (X ∩ π ⁻¹' (B n)ᶜ)) ∪ (X ∩ π ⁻¹' B n) := by
      intro x hxA
      by_cases hxX : x ∈ X
      · by_cases hxB : π x ∈ B n
        · exact Or.inr ⟨hxX, hxB⟩
        · exact Or.inl (Or.inr ⟨hxA, hxX, hxB⟩)
      · exact Or.inl (Or.inl ⟨hxA, fun ⟨hx, _⟩ => hxX hx⟩)
    exact hApos n (hmono _ _ hsub (hunion _ _ (hunion _ _ hE (hBcompl n)) hBnJ))
  have hex_good : ∃ n₀ : ℕ, B n₀ ∉ J := by
    obtain ⟨n₀, hn₀⟩ := hAdense (X ∩ π ⁻¹' Set.univ) hJ_univ
    exact ⟨n₀, hBpos_of n₀ Set.univ hn₀⟩
  obtain ⟨n₀, hn₀⟩ := hex_good
  let A' : ℕ → Set κ.out := fun n => if B n ∈ J then B n₀ else B n
  refine ⟨κ, J, haleph0_lt, hκ_reg, hκ_lim, hκ_le_cont,
    hJ_univ, hJ_down, hJ_comp, hJ_atomless, A', ?_, ?_⟩
  · intro n
    dsimp only [A']
    by_cases h : B n ∈ J
    · rw [if_pos h]; exact hn₀
    · rw [if_neg h]; exact h
  · intro E hE
    obtain ⟨n, hn⟩ := hAdense (X ∩ π ⁻¹' E) hE
    have hBnpos : B n ∉ J := hBpos_of n E hn
    refine ⟨n, ?_⟩
    have hEq : A' n = B n := if_neg hBnpos
    rw [hEq]
    exact hBdense n E hn

end OMA.P_mo_396784_R1_H2

theorem OMA.solution : OMA.R_mo_396784_R1.H2 :=
  OMA.P_mo_396784_R1_H2.main_proof
