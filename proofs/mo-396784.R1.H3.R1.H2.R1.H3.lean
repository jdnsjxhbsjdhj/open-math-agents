import OMAReductions.R_mo_396784_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_396784_R1_H3_R1_H2_R1_H3

/-- Basic cylinder set in Cantor space determined by a finite list of booleans. -/
private def Cyl (l : List Bool) : Set (ℕ → Bool) :=
  {y | ∀ i : Fin l.length, y i.val = l.get i}

/-- Combinatorial nowhere-dense predicate on Cantor space matching H3. -/
private def IsNwd (F : Set (ℕ → Bool)) : Prop :=
  ∀ l : List Bool, ∃ l' : List Bool, l <+: l' ∧
    ∀ y ∈ F, ∃ i : Fin l'.length, y i.val ≠ l'.get i

/-- Combinatorial meager predicate on Cantor space. -/
private def IsMeager (A : Set (ℕ → Bool)) : Prop :=
  ∃ F : ℕ → Set (ℕ → Bool), (∀ n, IsNwd (F n)) ∧ A ⊆ ⋃ n, F n

/-- Combinatorial open predicate on Cantor space (union of basic cylinders). -/
private def IsCylOpen (U : Set (ℕ → Bool)) : Prop :=
  ∀ y ∈ U, ∃ l : List Bool, y ∈ Cyl l ∧ Cyl l ⊆ U

private lemma cyl_anti_prefix {l₁ l₂ : List Bool} (h : l₁ <+: l₂) :
    Cyl l₂ ⊆ Cyl l₁ := by
  intro y hy i
  have hi : i.val < l₂.length := lt_of_lt_of_le i.isLt h.length_le
  have hget : l₁.get i = l₂.get ⟨i.val, hi⟩ := by
    obtain ⟨t, rfl⟩ := h
    simp [List.getElem_append_left i.isLt]
  rw [hget]
  exact hy ⟨i.val, hi⟩

private lemma prefix_of_mem_cyl_inter {l₁ l₂ : List Bool} {y : ℕ → Bool}
    (h₁ : y ∈ Cyl l₁) (h₂ : y ∈ Cyl l₂) (hlen : l₁.length ≤ l₂.length) :
    l₁ <+: l₂ := by
  refine List.prefix_iff_eq_take.mpr ?_
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ hi₂
    have h1 := h₁ ⟨i, hi₁⟩
    have h2 := h₂ ⟨i, lt_of_lt_of_le hi₁ hlen⟩
    simpa [List.getElem_take] using h1.symm.trans h2

private lemma isNwd_iff_disjoint (F : Set (ℕ → Bool)) :
    IsNwd F ↔ ∀ l : List Bool, ∃ l' : List Bool, l <+: l' ∧ Disjoint F (Cyl l') := by
  constructor
  · intro h l
    obtain ⟨l', hpref, hdisj⟩ := h l
    refine ⟨l', hpref, Set.disjoint_left.mpr ?_⟩
    intro y hyF hyC
    obtain ⟨i, hi⟩ := hdisj y hyF
    exact hi (hyC i)
  · intro h l
    obtain ⟨l', hpref, hdisj⟩ := h l
    refine ⟨l', hpref, fun y hyF => ?_⟩
    by_contra hall
    push Not at hall
    exact Set.disjoint_left.mp hdisj hyF hall

private lemma isNwd_empty : IsNwd (∅ : Set (ℕ → Bool)) := by
  intro l
  exact ⟨l, List.prefix_refl l, fun _ h => False.elim h⟩

private lemma isNwd_singleton (z : ℕ → Bool) : IsNwd ({z} : Set (ℕ → Bool)) := by
  intro l
  let l' : List Bool := l ++ [!z l.length]
  refine ⟨l', List.prefix_append l [!z l.length], ?_⟩
  intro y hy
  rcases Set.mem_singleton_iff.mp hy with rfl
  refine ⟨⟨l.length, by simp [l']⟩, ?_⟩
  simp [l']

private lemma isMeager_empty : IsMeager (∅ : Set (ℕ → Bool)) :=
  ⟨fun _ => ∅, fun _ => isNwd_empty, Set.empty_subset _⟩

private lemma isMeager_of_isNwd {A : Set (ℕ → Bool)} (hA : IsNwd A) : IsMeager A :=
  ⟨fun _ => A, fun _ => hA, fun _ hy => Set.mem_iUnion.mpr ⟨0, hy⟩⟩

private lemma isMeager_mono {A B : Set (ℕ → Bool)} (hAB : A ⊆ B) (hB : IsMeager B) :
    IsMeager A := by
  obtain ⟨F, hFnwd, hBF⟩ := hB
  exact ⟨F, hFnwd, hAB.trans hBF⟩

private lemma isMeager_union {A B : Set (ℕ → Bool)} (hA : IsMeager A) (hB : IsMeager B) :
    IsMeager (A ∪ B) := by
  obtain ⟨FA, hFA, hAs⟩ := hA
  obtain ⟨FB, hFB, hBs⟩ := hB
  refine ⟨fun n => if n % 2 = 0 then FA (n / 2) else FB (n / 2), ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs
    · exact hFA _
    · exact hFB _
  · intro y hy
    rcases hy with hyA | hyB
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hAs hyA)
      exact Set.mem_iUnion.mpr ⟨2 * k, by simpa using hk⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hBs hyB)
      refine Set.mem_iUnion.mpr ⟨2 * k + 1, ?_⟩
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simpa [hmod, hdiv] using hk

private lemma isMeager_iUnion_nat {A : ℕ → Set (ℕ → Bool)} (hA : ∀ n, IsMeager (A n)) :
    IsMeager (⋃ n, A n) := by
  choose F hFnwd hAsub using hA
  refine ⟨fun k => F (Nat.unpair k).1 (Nat.unpair k).2, fun k => hFnwd _ _, ?_⟩
  intro y hy
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hAsub n hn)
  exact Set.mem_iUnion.mpr ⟨Nat.pair n m, by simpa [Nat.unpair_pair] using hm⟩

private lemma isMeager_iUnion_countable {ι : Type} [Countable ι]
    {A : ι → Set (ℕ → Bool)} (hA : ∀ i, IsMeager (A i)) :
    IsMeager (⋃ i, A i) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let B : ℕ → Set (ℕ → Bool) := fun n =>
    if h : ∃ i : ι, e i = n then A (Classical.choose h) else ∅
  have hB : ∀ n, IsMeager (B n) := by
    intro n
    dsimp only [B]
    split_ifs with h
    · exact hA _
    · exact isMeager_empty
  refine isMeager_mono ?_ (isMeager_iUnion_nat hB)
  intro y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  refine Set.mem_iUnion.mpr ⟨e i, ?_⟩
  have hex : ∃ j : ι, e j = e i := ⟨i, rfl⟩
  dsimp [B]
  rw [dif_pos hex]
  have hchoose : Classical.choose hex = i := he (Classical.choose_spec hex)
  rwa [hchoose]

private lemma isCylOpen_iUnion_cyl (D : Set (List Bool)) :
    IsCylOpen (⋃ l ∈ D, Cyl l) := by
  intro y hy
  obtain ⟨l, hlD, hyl⟩ := Set.mem_iUnion₂.mp hy
  exact ⟨l, hyl, Set.subset_biUnion_of_mem hlD⟩

private lemma isCylOpen_union {U V : Set (ℕ → Bool)} (hU : IsCylOpen U) (hV : IsCylOpen V) :
    IsCylOpen (U ∪ V) := by
  intro y hy
  rcases hy with hyU | hyV
  · obtain ⟨l, hyl, hlU⟩ := hU y hyU
    exact ⟨l, hyl, hlU.trans Set.subset_union_left⟩
  · obtain ⟨l, hyl, hlV⟩ := hV y hyV
    exact ⟨l, hyl, hlV.trans Set.subset_union_right⟩

private lemma isCylOpen_inter {U V : Set (ℕ → Bool)} (hU : IsCylOpen U) (hV : IsCylOpen V) :
    IsCylOpen (U ∩ V) := by
  intro y ⟨hyU, hyV⟩
  obtain ⟨l₁, hyl₁, hl₁U⟩ := hU y hyU
  obtain ⟨l₂, hyl₂, hl₂V⟩ := hV y hyV
  by_cases hlen : l₁.length ≤ l₂.length
  · have hpref : l₁ <+: l₂ := prefix_of_mem_cyl_inter hyl₁ hyl₂ hlen
    exact ⟨l₂, hyl₂, Set.subset_inter ((cyl_anti_prefix hpref).trans hl₁U) hl₂V⟩
  · have hpref : l₂ <+: l₁ := prefix_of_mem_cyl_inter hyl₂ hyl₁ (le_of_not_ge hlen)
    exact ⟨l₁, hyl₁, Set.subset_inter hl₁U ((cyl_anti_prefix hpref).trans hl₂V)⟩

private lemma isNwd_compl_union_ext_int {U : Set (ℕ → Bool)} (hU : IsCylOpen U) :
    let V : Set (ℕ → Bool) := ⋃ l ∈ {l : List Bool | Disjoint (Cyl l) U}, Cyl l
    IsNwd ((U ∪ V)ᶜ) := by
  intro V
  rw [isNwd_iff_disjoint]
  intro l
  by_cases hdisj : Disjoint (Cyl l) U
  · refine ⟨l, List.prefix_refl l, Set.disjoint_left.mpr ?_⟩
    intro y hyF hyl
    exact hyF (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hdisj, hyl⟩))
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨y, hyl, hyU⟩ := hdisj
    obtain ⟨l₁, hyl₁, hl₁U⟩ := hU y hyU
    by_cases hlen : l.length ≤ l₁.length
    · have hpref : l <+: l₁ := prefix_of_mem_cyl_inter hyl hyl₁ hlen
      refine ⟨l₁, hpref, Set.disjoint_left.mpr ?_⟩
      intro z hzF hzl₁
      exact hzF (Or.inl (hl₁U hzl₁))
    · have hpref : l₁ <+: l := prefix_of_mem_cyl_inter hyl₁ hyl (le_of_not_ge hlen)
      refine ⟨l, List.prefix_refl l, Set.disjoint_left.mpr ?_⟩
      intro z hzF hzl
      exact hzF (Or.inl (hl₁U (cyl_anti_prefix hpref hzl)))

private lemma isNwd_cyl_diff_of_dense {l : List Bool} {O : Set (ℕ → Bool)}
    (hO : IsCylOpen O) (hdense : ∀ l' : List Bool, l <+: l' → (O ∩ Cyl l').Nonempty) :
    IsNwd (Cyl l \ O) := by
  rw [isNwd_iff_disjoint]
  intro l₁
  by_cases hdisj : Disjoint (Cyl l₁) (Cyl l)
  · refine ⟨l₁, List.prefix_refl l₁, Set.disjoint_left.mpr ?_⟩
    intro y hy hyl₁
    exact Set.disjoint_left.mp hdisj hyl₁ hy.1
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨z, hzl₁, hzl⟩ := hdisj
    have hboth : ∃ l₂ : List Bool, l₁ <+: l₂ ∧ l <+: l₂ := by
      by_cases hlen : l₁.length ≤ l.length
      · exact ⟨l, prefix_of_mem_cyl_inter hzl₁ hzl hlen, List.prefix_refl l⟩
      · exact ⟨l₁, List.prefix_refl l₁, prefix_of_mem_cyl_inter hzl hzl₁ (le_of_not_ge hlen)⟩
    obtain ⟨l₂, hpref₁, hpref₂⟩ := hboth
    obtain ⟨y, hyO, hyl₂⟩ := hdense l₂ hpref₂
    obtain ⟨l₃, hyl₃, hl₃O⟩ := hO y hyO
    by_cases hlen : l₂.length ≤ l₃.length
    · have hpref₂₃ : l₂ <+: l₃ := prefix_of_mem_cyl_inter hyl₂ hyl₃ hlen
      refine ⟨l₃, hpref₁.trans hpref₂₃, Set.disjoint_left.mpr ?_⟩
      intro w hw hwl₃
      exact hw.2 (hl₃O hwl₃)
    · have hpref₃₂ : l₃ <+: l₂ := prefix_of_mem_cyl_inter hyl₃ hyl₂ (le_of_not_ge hlen)
      refine ⟨l₂, hpref₁, Set.disjoint_left.mpr ?_⟩
      intro w hw hwl₂
      exact hw.2 (hl₃O (cyl_anti_prefix hpref₃₂ hwl₂))

/-- Boundedness below κ for `< κ`-indexed families in `κ.ord.ToType` when `κ` is regular. -/
private lemma exists_strict_upper_bound {κ : Cardinal.{0}} (hgt : Cardinal.aleph0 < κ)
    (hreg : κ.IsRegular) {ι : Type} (hι : Cardinal.mk ι < κ) (f : ι → κ.ord.ToType) :
    ∃ γ : κ.ord.ToType, ∀ i : ι, f i < γ := by
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord (le_of_lt hgt)
  have hlt_ord : ∀ i : ι, (f i).toOrd.val + 1 < κ.ord := fun i =>
    hlim.succ_lt (f i).toOrd.prop
  have hsup : (⨆ i : ι, ((f i).toOrd.val + 1)) < κ.ord :=
    Cardinal.iSup_lt_ord_of_isRegular hreg hι hlt_ord
  refine ⟨Ordinal.ToType.mk ⟨⨆ i : ι, ((f i).toOrd.val + 1), hsup⟩, fun i => ?_⟩
  have hbdd : BddAbove (Set.range fun j : ι => (f j).toOrd.val + 1) :=
    ⟨κ.ord, by rintro _ ⟨j, rfl⟩; exact le_of_lt (hlt_ord j)⟩
  have hlt1 : (f i).toOrd.val < (f i).toOrd.val + 1 := Order.lt_succ _
  have hle2 : (f i).toOrd.val + 1 ≤ ⨆ j : ι, ((f j).toOrd.val + 1) :=
    le_ciSup hbdd i
  have hord : (f i).toOrd <
      (Ordinal.ToType.mk ⟨⨆ j : ι, ((f j).toOrd.val + 1), hsup⟩).toOrd := by
    change (f i).toOrd.val < _
    simpa using lt_of_lt_of_le hlt1 hle2
  exact (Ordinal.ToType.mk.symm.lt_iff_lt).mp hord

private lemma nonempty_embedding_of_mk_le {α β : Type} (h : Cardinal.mk α ≤ Cardinal.mk β) :
    Nonempty (α ↪ β) := by
  rw [← Cardinal.mk_ne_zero_iff]
  intro h0
  exact not_lt_of_ge h (Cardinal.mk_embedding_eq_zero_iff_lt.mp h0)

/-- Construction of a `κ⁺`-scale of functions `κ → κ` that are pairwise eventually distinct. -/
private lemma exists_scale {κ : Cardinal.{0}} (hgt : Cardinal.aleph0 < κ) (hreg : κ.IsRegular) :
    ∃ g : (Order.succ κ).ord.ToType → κ.ord.ToType → κ.ord.ToType,
      ∀ α β : (Order.succ κ).ord.ToType, α ≠ β →
        ∃ η₀ : κ.ord.ToType, ∀ ξ : κ.ord.ToType, η₀ < ξ → g α ξ ≠ g β ξ := by
  let κ' : Cardinal.{0} := Order.succ κ
  have h_step : ∀ (α : κ'.ord.ToType)
      (prev : ∀ β : κ'.ord.ToType, β < α → κ.ord.ToType → κ.ord.ToType),
      ∃ f : κ.ord.ToType → κ.ord.ToType,
        ∀ β : κ'.ord.ToType, ∀ hβα : β < α,
          ∃ η₀ : κ.ord.ToType, ∀ ξ : κ.ord.ToType, η₀ < ξ → prev β hβα ξ < f ξ := by
    intro α prev
    have hlt : Cardinal.mk (Set.Iio α) < κ' := Cardinal.mk_Iio_toType_ord_lt α
    have hle : Cardinal.mk (Set.Iio α) ≤ Cardinal.mk κ.ord.ToType := by
      rw [Cardinal.mk_ord_toType]
      exact Order.le_of_lt_succ hlt
    obtain ⟨e⟩ := nonempty_embedding_of_mk_le hle
    have h_val : ∀ ξ : κ.ord.ToType,
        ∃ γ : κ.ord.ToType, ∀ β : Set.Iio α, e β < ξ → prev β.val β.prop ξ < γ := by
      intro ξ
      let ι : Type := {β : Set.Iio α // e β < ξ}
      let emb : ι → Set.Iio ξ := fun x => ⟨e x.1, x.2⟩
      have hemb : Function.Injective emb := by
        intro x y hxy
        apply Subtype.ext
        exact e.injective (congrArg Subtype.val hxy)
      have hι : Cardinal.mk ι < κ :=
        lt_of_le_of_lt (Cardinal.mk_le_of_injective hemb) (Cardinal.mk_Iio_toType_ord_lt ξ)
      obtain ⟨γ, hγ⟩ := exists_strict_upper_bound hgt hreg hι (fun x : ι => prev x.1.val x.1.prop ξ)
      exact ⟨γ, fun β hβ => hγ ⟨β, hβ⟩⟩
    choose f hf using h_val
    refine ⟨f, fun β hβα => ⟨e ⟨β, hβα⟩, fun ξ hξ => hf ξ ⟨β, hβα⟩ hξ⟩⟩
  let g : κ'.ord.ToType → κ.ord.ToType → κ.ord.ToType :=
    WellFounded.fix wellFounded_lt (fun α prev => Classical.choose (h_step α prev))
  have hg_lt : ∀ α β : κ'.ord.ToType, β < α →
      ∃ η₀ : κ.ord.ToType, ∀ ξ : κ.ord.ToType, η₀ < ξ → g β ξ < g α ξ := by
    intro α β hβα
    have heq : g α = Classical.choose (h_step α (fun γ _ => g γ)) :=
      WellFounded.fix_eq wellFounded_lt (fun α prev => Classical.choose (h_step α prev)) α
    rw [heq]
    exact Classical.choose_spec (h_step α (fun γ _ => g γ)) β hβα
  refine ⟨g, fun α β hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · obtain ⟨η₀, hη₀⟩ := hg_lt β α hlt
    exact ⟨η₀, fun ξ hξ => ne_of_lt (hη₀ ξ hξ)⟩
  · obtain ⟨η₀, hη₀⟩ := hg_lt α β hgt'
    exact ⟨η₀, fun ξ hξ => ne_of_gt (hη₀ ξ hξ)⟩

/-- Core category Fubini lemma (Fremlin 546E specialized to Cantor space). -/
private lemma category_fubini {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    {π : κ.ord.ToType → (ℕ → Bool)}
    (hgt : Cardinal.aleph0 < κ)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hcyl : ∀ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K)
    (hcyldense : ∀ s : Set κ.ord.ToType, s ∉ K →
      ∃ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} \ s ∈ K)
    (C : Set ((ℕ → Bool) × κ.ord.ToType))
    (hC : ∀ ξ : κ.ord.ToType, IsMeager {y : ℕ → Bool | (y, ξ) ∈ C}) :
    IsMeager {y : ℕ → Bool | {ξ : κ.ord.ToType | (y, ξ) ∈ C} ∉ K} := by
  choose F hFnwd hCsub using hC
  let G : List Bool × ℕ → Set (ℕ → Bool) := fun pn =>
    {y : ℕ → Bool | (π ⁻¹' Cyl pn.1) \ {ξ : κ.ord.ToType | y ∈ F ξ pn.2} ∈ K}
  have hG_nwd : ∀ pn : List Bool × ℕ, IsNwd (G pn) := by
    rintro ⟨p, n⟩
    rw [isNwd_iff_disjoint]
    intro l
    let A : List Bool → Set κ.ord.ToType := fun l' =>
      {ξ ∈ π ⁻¹' Cyl p | l <+: l' ∧ Disjoint (F ξ n) (Cyl l')}
    have hcov : π ⁻¹' Cyl p ⊆ ⋃ l' : List Bool, A l' := by
      intro ξ hξ
      have hξnwd := (isNwd_iff_disjoint (F ξ n)).mp (hFnwd ξ n) l
      obtain ⟨l', hpref, hdisj⟩ := hξnwd
      exact Set.mem_iUnion.mpr ⟨l', hξ, hpref, hdisj⟩
    have hex_l' : ∃ l' : List Bool, A l' ∉ K := by
      by_contra hall
      push Not at hall
      have hmk : Cardinal.mk (List Bool) < κ :=
        lt_of_le_of_lt (Cardinal.mk_le_aleph0) hgt
      have hu : (⋃ l' : List Bool, A l') ∈ K := hcomp (List Bool) hmk A hall
      exact hcyl p (hmono _ _ hcov hu)
    obtain ⟨l', hl'notK⟩ := hex_l'
    have hne : (A l').Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hempK : (∅ : Set κ.ord.ToType) ∈ K := by
        have h0 : Cardinal.mk PEmpty < κ := lt_of_le_of_lt (by simp) hgt
        have := hcomp PEmpty h0 (fun x => PEmpty.elim x) (fun x => PEmpty.elim x)
        simpa using this
      rw [hemp] at hl'notK
      exact hl'notK hempK
    obtain ⟨ξ₀, _, hpref, _⟩ := hne
    refine ⟨l', hpref, Set.disjoint_left.mpr ?_⟩
    intro y hyG hyl'
    have hsub : A l' ⊆ (π ⁻¹' Cyl p) \ {ξ : κ.ord.ToType | y ∈ F ξ n} := by
      intro ξ ⟨hξp, _, hdisj⟩
      refine ⟨hξp, fun hyF => ?_⟩
      exact Set.disjoint_left.mp hdisj hyF hyl'
    exact hl'notK (hmono _ _ hsub hyG)
  have hsub : {y : ℕ → Bool | {ξ : κ.ord.ToType | (y, ξ) ∈ C} ∉ K} ⊆
      ⋃ pn : List Bool × ℕ, G pn := by
    intro y hy
    have hcov : {ξ : κ.ord.ToType | (y, ξ) ∈ C} ⊆ ⋃ n : ℕ, {ξ : κ.ord.ToType | y ∈ F ξ n} := by
      intro ξ hξ
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hCsub ξ hξ)
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    have hex_n : ∃ n : ℕ, {ξ : κ.ord.ToType | y ∈ F ξ n} ∉ K := by
      by_contra hall
      push Not at hall
      have hmk : Cardinal.mk ℕ < κ := by simpa using hgt
      have hu : (⋃ n : ℕ, {ξ : κ.ord.ToType | y ∈ F ξ n}) ∈ K := hcomp ℕ hmk _ hall
      exact hy (hmono _ _ hcov hu)
    obtain ⟨n, hn⟩ := hex_n
    obtain ⟨p, hp⟩ := hcyldense _ hn
    exact Set.mem_iUnion.mpr ⟨(p, n), hp⟩
  exact isMeager_mono hsub (isMeager_iUnion_countable (fun pn => isMeager_of_isNwd (hG_nwd pn)))

/-- Double category Fubini lemma for the skew product `K ⋉ K`. -/
private lemma category_fubini_sq {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    {π : κ.ord.ToType → (ℕ → Bool)}
    (hgt : Cardinal.aleph0 < κ)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hcyl : ∀ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K)
    (hcyldense : ∀ s : Set κ.ord.ToType, s ∉ K →
      ∃ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} \ s ∈ K)
    (C : Set ((ℕ → Bool) × (κ.ord.ToType × κ.ord.ToType)))
    (hC : ∀ ξ η : κ.ord.ToType, IsMeager {y : ℕ → Bool | (y, (ξ, η)) ∈ C}) :
    IsMeager {y : ℕ → Bool |
      {ξ : κ.ord.ToType | {η : κ.ord.ToType | (y, (ξ, η)) ∈ C} ∉ K} ∉ K} := by
  have h1 : ∀ ξ : κ.ord.ToType,
      IsMeager {y : ℕ → Bool | {η : κ.ord.ToType | (y, (ξ, η)) ∈ C} ∉ K} := fun ξ =>
    category_fubini hgt hmono hcomp hcyl hcyldense
      {p : (ℕ → Bool) × κ.ord.ToType | (p.1, (ξ, p.2)) ∈ C} (fun η => hC ξ η)
  exact category_fubini hgt hmono hcomp hcyl hcyldense
    {p : (ℕ → Bool) × κ.ord.ToType | {η : κ.ord.ToType | (p.1, (p.2, η)) ∈ C} ∉ K} h1

/-- Non-meager agreement of two functions in a `κ`-family on small domain and codomain. -/
private lemma exists_nonmeager_agreement {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    {π : κ.ord.ToType → (ℕ → Bool)}
    (hgt : Cardinal.aleph0 < κ)
    (huniv : Set.univ ∉ K)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hcyl : ∀ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K)
    (hcyldense : ∀ s : Set κ.ord.ToType, s ∉ K →
      ∃ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} \ s ∈ K)
    (hsing : ∀ x : κ.ord.ToType, ({x} : Set κ.ord.ToType) ∈ K)
    (hunion : ∀ s t : Set κ.ord.ToType, s ∈ K → t ∈ K → s ∪ t ∈ K)
    (X₀ Y₀ : Set (ℕ → Bool))
    (hX₀ : Cardinal.mk X₀ < κ) (hY₀ : Cardinal.mk Y₀ < κ)
    (A : κ.ord.ToType → Set (ℕ → Bool))
    (hAsub : ∀ ξ, A ξ ⊆ X₀) (hAnonm : ∀ ξ, ¬ IsMeager (A ξ))
    (F : κ.ord.ToType → (ℕ → Bool) → (ℕ → Bool))
    (hFimg : ∀ ξ, ∀ y ∈ A ξ, F ξ y ∈ Y₀) :
    ∃ ξ₁ ξ₂ : κ.ord.ToType, ξ₁ ≠ ξ₂ ∧
      ¬ IsMeager {y : ℕ → Bool | y ∈ A ξ₁ ∧ y ∈ A ξ₂ ∧ F ξ₁ y = F ξ₂ y} := by
  by_contra hall
  push Not at hall
  let C : Set ((ℕ → Bool) × (κ.ord.ToType × κ.ord.ToType)) :=
    {p | p.2.1 ≠ p.2.2 ∧ p.1 ∈ A p.2.1 ∧ p.1 ∈ A p.2.2 ∧ F p.2.1 p.1 = F p.2.2 p.1}
  have hC : ∀ ξ η : κ.ord.ToType, IsMeager {y : ℕ → Bool | (y, (ξ, η)) ∈ C} := by
    intro ξ η
    by_cases hne : ξ = η
    · subst hne
      convert isMeager_empty using 1
      ext y
      simp [C]
    · convert hall ξ η hne using 1
      ext y
      simp [C, hne]
  let E : Set (ℕ → Bool) :=
    {y : ℕ → Bool | {ξ : κ.ord.ToType | {η : κ.ord.ToType | (y, (ξ, η)) ∈ C} ∉ K} ∉ K}
  have hE : IsMeager E := category_fubini_sq hgt hmono hcomp hcyl hcyldense C hC
  let B : (ℕ → Bool) → (ℕ → Bool) → Set κ.ord.ToType := fun y z =>
    {ξ : κ.ord.ToType | y ∈ A ξ ∧ F ξ y = z}
  have hB_in_K : ∀ y : ℕ → Bool, y ∉ E → ∀ z : ℕ → Bool, B y z ∈ K := by
    intro y hyE z
    by_contra hBnotK
    have hsub : B y z ⊆ {ξ : κ.ord.ToType | {η : κ.ord.ToType | (y, (ξ, η)) ∈ C} ∉ K} := by
      intro ξ hξB
      intro hsecK
      have hcov : B y z ⊆ {η : κ.ord.ToType | (y, (ξ, η)) ∈ C} ∪ {ξ} := by
        intro η hηB
        by_cases hEq : η = ξ
        · exact Or.inr hEq
        · refine Or.inl ⟨Ne.symm hEq, hξB.1, hηB.1, hξB.2.trans hηB.2.symm⟩
      exact hBnotK (hmono _ _ hcov (hunion _ _ hsecK (hsing ξ)))
    have hyE' : {ξ : κ.ord.ToType | {η : κ.ord.ToType | (y, (ξ, η)) ∈ C} ∉ K} ∈ K := by
      simpa [E] using hyE
    exact hBnotK (hmono _ _ hsub hyE')
  let ι : Type := ↥(X₀ \ E) × ↥Y₀
  have hι : Cardinal.mk ι < κ := by
    have h1 : Cardinal.mk ↥(X₀ \ E) ≤ Cardinal.mk X₀ :=
      Cardinal.mk_le_mk_of_subset Set.sdiff_subset
    have h2 : Cardinal.mk ι = Cardinal.mk ↥(X₀ \ E) * Cardinal.mk Y₀ := by
      dsimp only [ι]
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    rw [h2]
    exact Cardinal.mul_lt_of_lt (le_of_lt hgt) (lt_of_le_of_lt h1 hX₀) hY₀
  have hU : (⋃ p : ι, B p.1.val p.2.val) ∈ K :=
    hcomp ι hι (fun p => B p.1.val p.2.val) (fun p => hB_in_K p.1.val p.1.prop.2 p.2.val)
  have hex_ξ : ∃ ξ : κ.ord.ToType, ξ ∉ ⋃ p : ι, B p.1.val p.2.val := by
    by_contra hallξ
    push Not at hallξ
    have hu : (Set.univ : Set κ.ord.ToType) ⊆ ⋃ p : ι, B p.1.val p.2.val :=
      fun ξ _ => hallξ ξ
    exact huniv (hmono _ _ hu hU)
  obtain ⟨ξ, hξnotU⟩ := hex_ξ
  have hAsubE : A ξ ⊆ E := by
    intro y hyA
    by_contra hyE
    have hp : (⟨y, hAsub ξ hyA, hyE⟩, ⟨F ξ y, hFimg ξ y hyA⟩) ∈ (Set.univ : Set ι) := trivial
    exact hξnotU (Set.mem_iUnion.mpr ⟨(⟨y, hAsub ξ hyA, hyE⟩, ⟨F ξ y, hFimg ξ y hyA⟩), hyA, rfl⟩)
  exact hAnonm ξ (isMeager_mono hAsubE hE)

/-- A countable intersection of cylinder-open sets with `K`-null preimage is nowhere dense. -/
private lemma isNwd_iInter_of_preimage_mem_K {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    {π : κ.ord.ToType → (ℕ → Bool)}
    (hgt : Cardinal.aleph0 < κ)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hunion : ∀ s t : Set κ.ord.ToType, s ∈ K → t ∈ K → s ∪ t ∈ K)
    (hcyl : ∀ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K)
    (hnwd : ∀ F : Set (ℕ → Bool), IsNwd F → π ⁻¹' F ∈ K)
    (O : ℕ → Set (ℕ → Bool)) (hO : ∀ n, IsCylOpen (O n))
    (hpre : π ⁻¹' (⋂ n, O n) ∈ K) :
    IsNwd (⋂ n, O n) := by
  rw [isNwd_iff_disjoint]
  intro l
  by_contra hno
  have hdense : ∀ n : ℕ, ∀ l' : List Bool, l <+: l' → (O n ∩ Cyl l').Nonempty := by
    intro n l' hpref
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (⋂ m, O m) (Cyl l') := by
      refine Set.disjoint_left.mpr fun y hyI hyl' => ?_
      have hyO : y ∈ O n := Set.mem_iInter.mp hyI n
      have : y ∈ O n ∩ Cyl l' := ⟨hyO, hyl'⟩
      rw [hemp] at this
      exact this
    exact hno ⟨l', hpref, hdisj⟩
  have hdiff_K : ∀ n : ℕ, π ⁻¹' (Cyl l \ O n) ∈ K := fun n =>
    hnwd _ (isNwd_cyl_diff_of_dense (hO n) (hdense n))
  have hmk : Cardinal.mk ℕ < κ := by simpa using hgt
  have hu_K : (⋃ n : ℕ, π ⁻¹' (Cyl l \ O n)) ∈ K := hcomp ℕ hmk _ hdiff_K
  have hcov : π ⁻¹' Cyl l ⊆ π ⁻¹' (⋂ n, O n) ∪ ⋃ n : ℕ, π ⁻¹' (Cyl l \ O n) := by
    intro x hxl
    by_cases hxI : π x ∈ ⋂ n, O n
    · exact Or.inl hxI
    · rw [Set.mem_iInter] at hxI
      push Not at hxI
      obtain ⟨n, hn⟩ := hxI
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, hxl, hn⟩)
  exact hcyl l (hmono _ _ hcov (hunion _ _ hpre hu_K))

/-- Cardinality of Cantor space `ℕ → Bool` equals `Cardinal.continuum`. -/
private lemma mk_nat_bool_eq_continuum : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
  let heq : (ℕ → Bool) ≃ Set ℕ :=
    { toFun := fun f => {n | f n = true}
      invFun := fun s n => @ite Bool (n ∈ s) (Classical.propDecidable _) true false
      left_inv := fun f => by
        funext n
        cases hb : f n
        · simp [hb]
        · simp [hb]
      right_inv := fun s => by
        ext n
        by_cases hns : n ∈ s
        · simp [hns]
        · simp [hns] }
  rw [Cardinal.mk_congr heq, Cardinal.mk_set_nat]

/-- If two cylinder-Borel functions agree on a non-meager set, their agreement set has positive preimage. -/
private lemma preimage_eq_not_mem_K {κ : Cardinal.{0}} {K : Set (Set κ.ord.ToType)}
    {π : κ.ord.ToType → (ℕ → Bool)}
    (hgt : Cardinal.aleph0 < κ)
    (hmono : ∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K)
    (hcomp : ∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K)
    (hunion : ∀ s t : Set κ.ord.ToType, s ∈ K → t ∈ K → s ∪ t ∈ K)
    (hcyl : ∀ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K)
    (hnwd : ∀ F : Set (ℕ → Bool), IsNwd F → π ⁻¹' F ∈ K)
    (D₁ D₂ : ℕ → Set (List Bool))
    (hEnonm : ¬ IsMeager {y : ℕ → Bool |
      (fun n => @ite Bool (y ∈ ⋃ l ∈ D₁ n, Cyl l) (Classical.propDecidable _) true false) =
      (fun n => @ite Bool (y ∈ ⋃ l ∈ D₂ n, Cyl l) (Classical.propDecidable _) true false)}) :
    π ⁻¹' {y : ℕ → Bool |
      (fun n => @ite Bool (y ∈ ⋃ l ∈ D₁ n, Cyl l) (Classical.propDecidable _) true false) =
      (fun n => @ite Bool (y ∈ ⋃ l ∈ D₂ n, Cyl l) (Classical.propDecidable _) true false)} ∉ K := by
  let H₁ : ℕ → Set (ℕ → Bool) := fun n => ⋃ l ∈ D₁ n, Cyl l
  let H₂ : ℕ → Set (ℕ → Bool) := fun n => ⋃ l ∈ D₂ n, Cyl l
  let V₁ : ℕ → Set (ℕ → Bool) := fun n =>
    ⋃ l ∈ {l : List Bool | Disjoint (Cyl l) (H₁ n)}, Cyl l
  let V₂ : ℕ → Set (ℕ → Bool) := fun n =>
    ⋃ l ∈ {l : List Bool | Disjoint (Cyl l) (H₂ n)}, Cyl l
  let O : ℕ → Set (ℕ → Bool) := fun n => (H₁ n ∩ H₂ n) ∪ (V₁ n ∩ V₂ n)
  let E : Set (ℕ → Bool) := {y : ℕ → Bool |
    (fun n => @ite Bool (y ∈ H₁ n) (Classical.propDecidable _) true false) =
    (fun n => @ite Bool (y ∈ H₂ n) (Classical.propDecidable _) true false)}
  have hO_open : ∀ n, IsCylOpen (O n) := fun n =>
    isCylOpen_union
      (isCylOpen_inter (isCylOpen_iUnion_cyl (D₁ n)) (isCylOpen_iUnion_cyl (D₂ n)))
      (isCylOpen_inter (isCylOpen_iUnion_cyl _) (isCylOpen_iUnion_cyl _))
  have hO_sub_E : (⋂ n, O n) ⊆ E := by
    intro y hy
    funext n
    have hyn := Set.mem_iInter.mp hy n
    rcases hyn with ⟨h1, h2⟩ | ⟨hV1, hV2⟩
    · rw [if_pos h1, if_pos h2]
    · have hnot1 : y ∉ H₁ n := by
        obtain ⟨l, hdisj, hyl⟩ := Set.mem_iUnion₂.mp hV1
        exact Set.disjoint_left.mp hdisj hyl
      have hnot2 : y ∉ H₂ n := by
        obtain ⟨l, hdisj, hyl⟩ := Set.mem_iUnion₂.mp hV2
        exact Set.disjoint_left.mp hdisj hyl
      rw [if_neg hnot1, if_neg hnot2]
  let F_bd : ℕ → Set (ℕ → Bool) := fun n => ((H₁ n ∪ V₁ n)ᶜ) ∪ ((H₂ n ∪ V₂ n)ᶜ)
  have hF_bd_meager : IsMeager (⋃ n, F_bd n) :=
    isMeager_iUnion_nat (fun n => isMeager_union
      (isMeager_of_isNwd (isNwd_compl_union_ext_int (isCylOpen_iUnion_cyl (D₁ n))))
      (isMeager_of_isNwd (isNwd_compl_union_ext_int (isCylOpen_iUnion_cyl (D₂ n)))))
  have hE_sub : E ⊆ (⋂ n, O n) ∪ ⋃ n, F_bd n := by
    intro y hyE
    by_cases hyO : y ∈ ⋂ n, O n
    · exact Or.inl hyO
    · rw [Set.mem_iInter] at hyO
      push Not at hyO
      obtain ⟨n, hynO⟩ := hyO
      refine Or.inr (Set.mem_iUnion.mpr ⟨n, ?_⟩)
      by_contra hnotF
      have h1UV : y ∈ H₁ n ∪ V₁ n := by by_contra hc; exact hnotF (Or.inl hc)
      have h2UV : y ∈ H₂ n ∪ V₂ n := by by_contra hc; exact hnotF (Or.inr hc)
      have hEqn := congrFun hyE n
      rcases h1UV with h1H | h1V
      · rcases h2UV with h2H | h2V
        · exact hynO (Or.inl ⟨h1H, h2H⟩)
        · have hnot2 : y ∉ H₂ n := by
            obtain ⟨l, hdisj, hyl⟩ := Set.mem_iUnion₂.mp h2V
            exact Set.disjoint_left.mp hdisj hyl
          rw [if_pos h1H, if_neg hnot2] at hEqn
          exact Bool.noConfusion hEqn
      · have hnot1 : y ∉ H₁ n := by
          obtain ⟨l, hdisj, hyl⟩ := Set.mem_iUnion₂.mp h1V
          exact Set.disjoint_left.mp hdisj hyl
        rcases h2UV with h2H | h2V
        · rw [if_neg hnot1, if_pos h2H] at hEqn
          exact Bool.noConfusion hEqn
        · exact hynO (Or.inr ⟨h1V, h2V⟩)
  intro hEK
  have hO_pre : π ⁻¹' (⋂ n, O n) ∈ K := hmono _ _ (Set.preimage_mono hO_sub_E) hEK
  have hO_nwd : IsNwd (⋂ n, O n) :=
    isNwd_iInter_of_preimage_mem_K hgt hmono hcomp hunion hcyl hnwd O hO_open hO_pre
  exact hEnonm (isMeager_mono hE_sub (isMeager_union (isMeager_of_isNwd hO_nwd) hF_bd_meager))

end OMA.P_mo_396784_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_396784_R1_H3_R1_H2_R1.H3 := by
  open OMA.P_mo_396784_R1_H3_R1_H2_R1_H3 in
  rintro ⟨κ, K, π, hgt, hreg, _hlim, hlt_c, huniv, hmono, hcomp, _hnorm, _hregbd,
    _hatom, _hdense, hcyl, hcyldense, hopen, hnwd, _hinj⟩
  -- Basic closure properties of K
  have hunion : ∀ s t : Set κ.ord.ToType, s ∈ K → t ∈ K → s ∪ t ∈ K := by
    intro s t hs ht
    have h2 : Cardinal.mk Bool < κ := lt_of_le_of_lt (by simp) hgt
    have hu := hcomp Bool h2 (fun b => if b then s else t) (fun b => by cases b <;> assumption)
    refine hmono _ _ ?_ hu
    intro x hx
    rcases hx with hxs | hxt
    · exact Set.mem_iUnion.mpr ⟨true, hxs⟩
    · exact Set.mem_iUnion.mpr ⟨false, hxt⟩
  have hmeagerK : ∀ A : Set (ℕ → Bool), IsMeager A → π ⁻¹' A ∈ K := by
    intro A ⟨F, hFnwd, hAsub⟩
    have hmk : Cardinal.mk ℕ < κ := by rw [Cardinal.mk_denumerable]; exact hgt
    have hu : (⋃ n : ℕ, π ⁻¹' F n) ∈ K := hcomp ℕ hmk _ (fun n => hnwd (F n) (hFnwd n))
    refine hmono _ _ ?_ hu
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hAsub hx)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hsing : ∀ x : κ.ord.ToType, ({x} : Set κ.ord.ToType) ∈ K := by
    intro x
    have hpre : π ⁻¹' ({π x} : Set (ℕ → Bool)) ∈ K := hnwd _ (isNwd_singleton (π x))
    exact hmono _ _ (fun y hy => by rcases Set.mem_singleton_iff.mp hy with rfl; rfl) hpre
  have hsmallK : ∀ s : Set κ.ord.ToType, Cardinal.mk s < κ → s ∈ K := by
    intro s hs
    have hu : (⋃ x : s, ({x.val} : Set κ.ord.ToType)) ∈ K :=
      hcomp s hs (fun x => {x.val}) (fun x => hsing x.val)
    refine hmono _ _ ?_ hu
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
  have hIicK : ∀ η : κ.ord.ToType, Set.Iic η ∈ K := by
    intro η
    have hsub : Set.Iic η ⊆ Set.Iio η ∪ {η} := fun x hx => by
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    exact hmono _ _ hsub (hunion _ _ (hsmallK _ (Cardinal.mk_Iio_toType_ord_lt η)) (hsing η))
  -- Step 1: Injection h : κ.ord.ToType ↪ (ℕ → Bool)
  have hle_cont : Cardinal.mk κ.ord.ToType ≤ Cardinal.mk (ℕ → Bool) := by
    rw [Cardinal.mk_ord_toType, mk_nat_bool_eq_continuum]
    exact le_of_lt hlt_c
  obtain ⟨h⟩ := nonempty_embedding_of_mk_le hle_cont
  -- Step 2: κ⁺-scale g : κ⁺ → κ → κ
  obtain ⟨g, hg_dist⟩ := exists_scale hgt hreg
  -- Step 3: Borel coding of h ∘ g α via hopen
  have h_code : ∀ (α : (Order.succ κ).ord.ToType) (n : ℕ),
      ∃ D : Set (List Bool),
        ({ξ : κ.ord.ToType | h (g α ξ) n = true} \ π ⁻¹' (⋃ l ∈ D, Cyl l)) ∈ K ∧
        (π ⁻¹' (⋃ l ∈ D, Cyl l) \ {ξ : κ.ord.ToType | h (g α ξ) n = true}) ∈ K := by
    intro α n
    obtain ⟨D, hD1, hD2⟩ := hopen {ξ : κ.ord.ToType | h (g α ξ) n = true}
    have hEq : π ⁻¹' (⋃ l ∈ D, Cyl l) =
        ⋃ l ∈ D, {x : κ.ord.ToType | ∀ i : Fin l.length, π x i.val = l.get i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Cyl, Set.mem_setOf_eq]
    refine ⟨D, ?_, ?_⟩
    · rw [hEq]; exact hD1
    · rw [hEq]; exact hD2
  choose D hD1 hD2 using h_code
  let H : (Order.succ κ).ord.ToType → ℕ → Set (ℕ → Bool) := fun α n => ⋃ l ∈ D α n, Cyl l
  let gtilde : (Order.succ κ).ord.ToType → (ℕ → Bool) → (ℕ → Bool) := fun α y n =>
    @ite Bool (y ∈ H α n) (Classical.propDecidable _) true false
  let V : (Order.succ κ).ord.ToType → Set κ.ord.ToType := fun α =>
    {ξ : κ.ord.ToType | gtilde α (π ξ) = h (g α ξ)}
  have hV_compl : ∀ α, (V α)ᶜ ∈ K := by
    intro α
    have hmk : Cardinal.mk ℕ < κ := by rw [Cardinal.mk_denumerable]; exact hgt
    have hu : (⋃ n : ℕ,
        ({ξ : κ.ord.ToType | h (g α ξ) n = true} \ π ⁻¹' (H α n)) ∪
        (π ⁻¹' (H α n) \ {ξ : κ.ord.ToType | h (g α ξ) n = true})) ∈ K :=
      hcomp ℕ hmk _ (fun n => hunion _ _ (hD1 α n) (hD2 α n))
    refine hmono _ _ ?_ hu
    intro ξ hξ
    have hne : gtilde α (π ξ) ≠ h (g α ξ) := hξ
    have hex : ∃ n : ℕ, gtilde α (π ξ) n ≠ h (g α ξ) n := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨n, hn⟩ := hex
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    dsimp only [gtilde] at hn
    by_cases hmem : π ξ ∈ H α n
    · rw [if_pos hmem] at hn
      exact Or.inr ⟨hmem, fun ht => hn ht.symm⟩
    · rw [if_neg hmem] at hn
      have ht : h (g α ξ) n = true := by
        cases hb : h (g α ξ) n
        · exact False.elim (hn hb.symm)
        · rfl
      exact Or.inl ⟨ht, hmem⟩
  -- Step 4: For each α, find θ_α < κ such that π '' (V α ∩ Iio θ_α) is non-meager
  have h_theta : ∀ α : (Order.succ κ).ord.ToType,
      ∃ θ : κ.ord.ToType, ¬ IsMeager (π '' (V α ∩ Set.Iio θ)) := by
    intro α
    by_contra hall
    push Not at hall
    let C : Set ((ℕ → Bool) × κ.ord.ToType) :=
      {p | p.1 ∈ π '' (V α ∩ Set.Iio p.2)}
    have hM : IsMeager {y : ℕ → Bool | {θ : κ.ord.ToType | (y, θ) ∈ C} ∉ K} :=
      category_fubini hgt hmono hcomp hcyl hcyldense C hall
    have hVsub : V α ⊆ π ⁻¹' {y : ℕ → Bool | {θ : κ.ord.ToType | (y, θ) ∈ C} ∉ K} := by
      intro ξ hξV
      intro hsecK
      have hcov : (Set.univ : Set κ.ord.ToType) ⊆ {θ : κ.ord.ToType | (π ξ, θ) ∈ C} ∪ Set.Iic ξ := by
        intro θ _
        by_cases hlt : ξ < θ
        · exact Or.inl ⟨ξ, ⟨hξV, hlt⟩, rfl⟩
        · exact Or.inr (le_of_not_gt hlt)
      exact huniv (hmono _ _ hcov (hunion _ _ hsecK (hIicK ξ)))
    have hVK : V α ∈ K := hmono _ _ hVsub (hmeagerK _ hM)
    have hunivK : (Set.univ : Set κ.ord.ToType) ∈ K :=
      hmono _ _ (fun x _ => by by_cases hx : x ∈ V α; exact Or.inl hx; exact Or.inr hx)
        (hunion _ _ hVK (hV_compl α))
    exact huniv hunivK
  choose θ_fn hθ_nonm using h_theta
  -- Step 5: For each α, bound g α on Iio (θ_fn α) below θ'_fn α
  have h_theta' : ∀ α : (Order.succ κ).ord.ToType,
      ∃ θ' : κ.ord.ToType, ∀ ζ : κ.ord.ToType, ζ < θ_fn α → g α ζ < θ' := by
    intro α
    obtain ⟨θ', hθ'⟩ := exists_strict_upper_bound hgt hreg
      (Cardinal.mk_Iio_toType_ord_lt (θ_fn α)) (fun x : Set.Iio (θ_fn α) => g α x.val)
    exact ⟨θ', fun ζ hζ => hθ' ⟨ζ, hζ⟩⟩
  choose θ'_fn hθ'_bd using h_theta'
  -- Step 6: Pigeonhole on κ⁺ → κ × κ to fix (θ, θ') with a fiber of size ≥ κ
  let pairFn : (Order.succ κ).ord.ToType → κ.ord.ToType × κ.ord.ToType :=
    fun α => (θ_fn α, θ'_fn α)
  have h_fiber : ∃ p : κ.ord.ToType × κ.ord.ToType,
      Cardinal.mk κ.ord.ToType ≤ Cardinal.mk (pairFn ⁻¹' {p}) := by
    by_contra hall
    push Not at hall
    have hle_fib : ∀ p : κ.ord.ToType × κ.ord.ToType,
        Cardinal.lift.{0, 0} (Cardinal.mk (pairFn ⁻¹' {p})) ≤ κ := by
      intro p
      simpa only [Cardinal.lift_id, Cardinal.mk_ord_toType] using le_of_lt (hall p)
    have hbound := Cardinal.lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le pairFn hle_fib
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_ord_toType] at hbound
    have hmul1 : κ * κ = κ := Cardinal.mul_eq_self (le_of_lt hgt)
    rw [hmul1, hmul1] at hbound
    exact not_lt_of_ge hbound (Order.lt_succ κ)
  obtain ⟨⟨θ, θ'⟩, hfib⟩ := h_fiber
  obtain ⟨emb_fib⟩ := nonempty_embedding_of_mk_le hfib
  let e : κ.ord.ToType ↪ (Order.succ κ).ord.ToType :=
    emb_fib.trans (Function.Embedding.subtype _)
  have he_pair : ∀ ξ : κ.ord.ToType, pairFn (e ξ) = (θ, θ') := fun ξ =>
    Set.mem_singleton_iff.mp (emb_fib ξ).prop
  have he_θ : ∀ ξ : κ.ord.ToType, θ_fn (e ξ) = θ := fun ξ =>
    congrArg Prod.fst (he_pair ξ)
  have he_θ' : ∀ ξ : κ.ord.ToType, θ'_fn (e ξ) = θ' := fun ξ =>
    congrArg Prod.snd (he_pair ξ)
  -- Step 7: Apply exists_nonmeager_agreement to the κ-family
  let X₀ : Set (ℕ → Bool) := π '' Set.Iio θ
  let Y₀ : Set (ℕ → Bool) := h '' Set.Iio θ'
  have hX₀ : Cardinal.mk X₀ < κ :=
    lt_of_le_of_lt Cardinal.mk_image_le (Cardinal.mk_Iio_toType_ord_lt θ)
  have hY₀ : Cardinal.mk Y₀ < κ :=
    lt_of_le_of_lt Cardinal.mk_image_le (Cardinal.mk_Iio_toType_ord_lt θ')
  let A : κ.ord.ToType → Set (ℕ → Bool) := fun ξ => π '' (V (e ξ) ∩ Set.Iio θ)
  have hAsub : ∀ ξ, A ξ ⊆ X₀ := fun ξ => Set.image_mono Set.inter_subset_right
  have hAnonm : ∀ ξ, ¬ IsMeager (A ξ) := by
    intro ξ
    have h := hθ_nonm (e ξ)
    rwa [he_θ ξ] at h
  have hFimg : ∀ ξ, ∀ y ∈ A ξ, gtilde (e ξ) y ∈ Y₀ := by
    intro ξ y hy
    obtain ⟨ζ, ⟨hζV, hζlt⟩, rfl⟩ := hy
    have h1 : gtilde (e ξ) (π ζ) = h (g (e ξ) ζ) := hζV
    rw [h1]
    have h2 : g (e ξ) ζ < θ' := by
      have := hθ'_bd (e ξ) ζ (by rw [he_θ ξ]; exact hζlt)
      rwa [he_θ' ξ] at this
    exact ⟨g (e ξ) ζ, h2, rfl⟩
  obtain ⟨ξ₁, ξ₂, hne_ξ, hWnonm⟩ := exists_nonmeager_agreement hgt huniv hmono hcomp
    hcyl hcyldense hsing hunion X₀ Y₀ hX₀ hY₀ A hAsub hAnonm (fun ξ => gtilde (e ξ)) hFimg
  -- Step 8: Compare gtilde α and gtilde β on E and derive contradiction
  let α := e ξ₁
  let β := e ξ₂
  have hne_αβ : α ≠ β := fun heq => hne_ξ (e.injective heq)
  let E : Set (ℕ → Bool) := {y : ℕ → Bool | gtilde α y = gtilde β y}
  have hEnonm : ¬ IsMeager E := fun hEm =>
    hWnonm (isMeager_mono (fun y hy => hy.2.2) hEm)
  have hE_pre_notK : π ⁻¹' E ∉ K :=
    preimage_eq_not_mem_K hgt hmono hcomp hunion hcyl hnwd (D α) (D β) hEnonm
  -- Finally, V α ∩ V β ∩ π ⁻¹' E ⊆ {ξ | g α ξ = g β ξ} ⊆ Set.Iic η₀ ∈ K
  obtain ⟨η₀, hη₀⟩ := hg_dist α β hne_αβ
  have hcov_E : π ⁻¹' E ⊆ (V α)ᶜ ∪ (V β)ᶜ ∪ Set.Iic η₀ := by
    intro ξ hξE
    by_cases h1 : ξ ∈ V α
    · by_cases h2 : ξ ∈ V β
      · right
        by_contra hnotle
        have hlt : η₀ < ξ := lt_of_not_ge hnotle
        have hEq : h (g α ξ) = h (g β ξ) := by
          calc h (g α ξ) = gtilde α (π ξ) := h1.symm
            _ = gtilde β (π ξ) := hξE
            _ = h (g β ξ) := h2
        exact hη₀ ξ hlt (h.injective hEq)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  exact hE_pre_notK (hmono _ _ hcov_E
    (hunion _ _ (hunion _ _ (hV_compl α) (hV_compl β)) (hIicK η₀)))
