import OMAReductions.R_mo_336740_R1
import Mathlib

-- Credit: @GusEllerm

open Cardinal Ordinal Set

theorem OMA.solution : OMA.R_mo_336740_R1.H1 := by
  classical
  intro hcont X family hX hF
  -- Work on `I = ω₁` and `J = ω₂` in `Type 0` via `Ordinal.ToType`.
  let o1 : Ordinal.{0} := (Cardinal.aleph 1).ord
  let o2 : Ordinal.{0} := (Cardinal.aleph 2).ord
  let I : Type := o1.ToType
  let J : Type := o2.ToType
  have hI_card : #I = Cardinal.aleph 1 := by
    rw [← Ordinal.card_type ((· < ·) : I → I → Prop), Ordinal.type_toType o1, Cardinal.card_ord]
  have hJ_card : #J = Cardinal.aleph 2 := by
    rw [← Ordinal.card_type ((· < ·) : J → J → Prop), Ordinal.type_toType o2, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp (hI_card.trans hX.symm)
  -- For every `α : I`, its initial segment `{γ : I | γ < α}` is countable (size ≤ ℵ₀).
  have hseg_le : ∀ α : I, #{γ : I // γ < α} ≤ Cardinal.aleph0 := by
    intro α
    have hlt : Ordinal.typein ((· < ·) : I → I → Prop) α < o1 := by
      have h := Ordinal.typein_lt_type ((· < ·) : I → I → Prop) α
      rwa [Ordinal.type_toType o1] at h
    have hcard_lt : #{γ : I // γ < α} < Cardinal.aleph 1 := by
      have h1 : (Ordinal.typein ((· < ·) : I → I → Prop) α).card = #{γ : I // γ < α} := by
        simp [Ordinal.card_typein]
      rw [← h1]
      exact Cardinal.lt_ord.mp hlt
    have hsucc : Order.succ Cardinal.aleph0 = Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero, Cardinal.succ_aleph]
      norm_num
    exact Order.le_of_lt_succ (hsucc.symm ▸ hcard_lt)
  -- Build the binary tree `T := Σ α : I, ({γ : I // γ < α} → Bool)` of size ≤ ℵ₂.
  let T : Type := Σ α : I, ({γ : I // γ < α} → Bool)
  have hT_le : #T ≤ Cardinal.aleph 2 := by
    rw [Cardinal.mk_sigma]
    have hterm : ∀ α : I, #({γ : I // γ < α} → Bool) ≤ Cardinal.aleph 2 := by
      intro α
      rw [Cardinal.mk_arrow, Cardinal.mk_bool]
      simp only [Cardinal.lift_id]
      calc (2 : Cardinal.{0}) ^ #{γ : I // γ < α}
          ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
            Cardinal.power_le_power_left (by norm_num) (hseg_le α)
        _ = Cardinal.continuum.{0} := Cardinal.two_power_aleph0
        _ ≤ Cardinal.aleph 2 := hcont
    calc Cardinal.sum (fun α : I => #({γ : I // γ < α} → Bool))
        ≤ Cardinal.sum (fun _ : I => Cardinal.aleph 2) := Cardinal.sum_le_sum _ _ hterm
      _ = #I * Cardinal.aleph 2 := by
          simpa only [Cardinal.lift_id] using Cardinal.sum_const.{0, 0} I (Cardinal.aleph 2)
      _ = Cardinal.aleph 1 * Cardinal.aleph 2 := by rw [hI_card]
      _ = Cardinal.aleph 2 := by
          rw [Cardinal.mul_eq_max (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 2)]
          exact max_eq_right (Cardinal.aleph_le_aleph.mpr (by norm_num))
  -- Embed `T` into `J = ω₂`.
  obtain ⟨⟨ι, hι_inj⟩⟩ := (Cardinal.le_def T J).mp (hT_le.trans hJ_card.symm.le)
  -- Map each `A : Set X` to its branch `B A : Set J`.
  let node (A : Set X) (α : I) : T := ⟨α, fun γ => decide (e γ.1 ∈ A)⟩
  let B (A : Set X) : Set J := Set.range (fun α : I => ι (node A α))
  have hnode_inj : ∀ A : Set X, Function.Injective (fun α : I => ι (node A α)) := by
    intro A α₁ α₂ h
    have h1 : node A α₁ = node A α₂ := hι_inj h
    exact congrArg Sigma.fst h1
  -- Every branch `B A` is uncountable (size ℵ₁).
  have hB_unc : ∀ A : Set X, ¬ (B A).Countable := by
    intro A hc
    have h1 : #(B A) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
    have h2 : #(B A) = Cardinal.aleph 1 := by
      rw [Cardinal.mk_range_eq _ (hnode_inj A), hI_card]
    rw [h2] at h1
    have hlt : Cardinal.aleph0 < Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero]
      exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
    exact not_le_of_gt hlt h1
  -- Distinct `A₁ ≠ A₂` give branches with countable intersection.
  have hB_ad : ∀ A₁ A₂ : Set X, A₁ ≠ A₂ → (B A₁ ∩ B A₂).Countable := by
    intro A₁ A₂ hne
    have hdiff : ∃ x : X, (x ∈ A₁) ≠ (x ∈ A₂) := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      exact eq_iff_iff.mp (hall x)
    obtain ⟨x, hx⟩ := hdiff
    let γ₀ : I := e.symm x
    have hsub : B A₁ ∩ B A₂ ⊆ (fun α : I => ι (node A₁ α)) '' {α : I | α ≤ γ₀} := by
      rintro y ⟨⟨α₁, rfl⟩, ⟨α₂, h2⟩⟩
      have hnode_eq : node A₁ α₁ = node A₂ α₂ := hι_inj h2.symm
      have hα_eq : α₁ = α₂ := congrArg Sigma.fst hnode_eq
      subst hα_eq
      refine ⟨α₁, ?_, rfl⟩
      by_contra hnotle
      have hgt : γ₀ < α₁ := lt_of_not_ge hnotle
      have hfn : (fun γ : {γ : I // γ < α₁} => decide (e γ.1 ∈ A₁)) =
          (fun γ : {γ : I // γ < α₁} => decide (e γ.1 ∈ A₂)) :=
        eq_of_heq (Sigma.mk.inj_iff.mp hnode_eq).2
      have hval := congrFun hfn ⟨γ₀, hgt⟩
      simp only [γ₀, Equiv.apply_symm_apply] at hval
      exact hx (propext (decide_eq_decide.mp hval))
    have hIic_ctbl : ({α : I | α ≤ γ₀} : Set I).Countable := by
      have heq : {α : I | α ≤ γ₀} = insert γ₀ {α : I | α < γ₀} := by
        ext α
        simp [le_iff_eq_or_lt]
      rw [heq]
      refine Set.Countable.insert γ₀ ?_
      exact Cardinal.le_aleph0_iff_set_countable.mp (hseg_le γ₀)
    exact (hIic_ctbl.image _).mono hsub
  -- Every branch `B A` is bounded in `J = ω₂` by regularity of `ℵ₂`.
  have hB_bdd : ∀ A : Set X, ∃ β : J, ∀ y ∈ B A, y < β := by
    intro A
    have hreg : (Cardinal.aleph 2 : Cardinal.{0}).IsRegular := by
      have hsucc : Order.succ (Cardinal.aleph 1 : Cardinal.{0}) = Cardinal.aleph 2 := by
        rw [Cardinal.succ_aleph]
        norm_num
      rw [← hsucc]
      exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)
    have hcard_lt : #(B A) < o2.cof := by
      refine lt_of_lt_of_le ?_ hreg.le_cof_ord
      rw [Cardinal.mk_range_eq _ (hnode_inj A), hI_card]
      exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
    let s : Ordinal.{0} := ⨆ y : B A, Ordinal.typein ((· < ·) : J → J → Prop) y.1
    have hs_lt : s < o2 := by
      refine Ordinal.lift_iSup_lt_of_lt_cof ?_ ?_
      · simpa [o2] using hcard_lt
      · intro y
        have h := Ordinal.typein_lt_type ((· < ·) : J → J → Prop) y.1
        rwa [Ordinal.type_toType o2] at h
    have hs_succ_lt : s + 1 < o2 := by
      have hscard : s.card < Cardinal.aleph 2 := Cardinal.lt_ord.mp hs_lt
      have hsucc1 : Order.succ (Cardinal.aleph 1 : Cardinal.{0}) = Cardinal.aleph 2 := by
        rw [Cardinal.succ_aleph]
        norm_num
      have hsle1 : s.card ≤ Cardinal.aleph 1 := Order.le_of_lt_succ (hsucc1.symm ▸ hscard)
      have hsucc_card : (s + 1).card < Cardinal.aleph 2 := by
        rw [Ordinal.card_add_one]
        calc s.card + 1 ≤ Cardinal.aleph 1 + 1 := add_le_add_left hsle1 1
          _ = Cardinal.aleph 1 :=
              Cardinal.add_eq_left (Cardinal.aleph0_le_aleph 1)
                (le_trans (Cardinal.natCast_lt_aleph0 (n := 1)).le (Cardinal.aleph0_le_aleph 1))
          _ < Cardinal.aleph 2 := Cardinal.aleph_lt_aleph.mpr (by norm_num)
      exact Cardinal.lt_ord.mpr hsucc_card
    let β : J := Ordinal.enum ((· < ·) : J → J → Prop) ⟨s + 1, by
      rw [Ordinal.type_toType o2]
      exact hs_succ_lt⟩
    refine ⟨β, fun y hy => ?_⟩
    have hlt_ord : Ordinal.typein ((· < ·) : J → J → Prop) y <
        Ordinal.typein ((· < ·) : J → J → Prop) β := by
      have hβ_ord : Ordinal.typein ((· < ·) : J → J → Prop) β = s + 1 :=
        Ordinal.typein_enum ((· < ·) : J → J → Prop) _
      rw [hβ_ord]
      exact lt_of_le_of_lt
        (Ordinal.le_iSup (fun z : B A => Ordinal.typein ((· < ·) : J → J → Prop) z.1) ⟨y, hy⟩)
        (Order.lt_succ s)
    exact (Ordinal.typein_lt_typein (· < ·)).mp hlt_ord
  -- Choose a bound `Φ A : J` for each `A ∈ family` and apply pigeonhole over `J` (`|J| = ℵ₂`).
  choose Φ hΦ using fun A : family => hB_bdd A.1
  have hfib_exists : ∃ β : J, #(Φ ⁻¹' {β}) = Cardinal.aleph 3 := by
    by_contra hnone
    push Not at hnone
    have hle2 : ∀ β : J, #(Φ ⁻¹' {β}) ≤ Cardinal.aleph 2 := by
      intro β
      have hle3 : #(Φ ⁻¹' {β}) ≤ Cardinal.aleph 3 := by
        rw [← hF]
        exact Cardinal.mk_subtype_le _
      have hlt3 : #(Φ ⁻¹' {β}) < Cardinal.aleph 3 := lt_of_le_of_ne hle3 (hnone β)
      have hsucc : Order.succ (Cardinal.aleph 2) = Cardinal.aleph 3 := by
        rw [Cardinal.succ_aleph]
        norm_num
      exact Order.le_of_lt_succ (hsucc.symm ▸ hlt3)
    have hsum : #family = Cardinal.sum (fun β : J => #(Φ ⁻¹' {β})) := by
      rw [← Cardinal.mk_sigma]
      exact Cardinal.mk_congr
        { toFun := fun A => ⟨Φ A, ⟨A, rfl⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨β, ⟨A, hA⟩⟩ => by subst hA; rfl }
    have hle : Cardinal.aleph 3 ≤ Cardinal.aleph 2 := by
      calc Cardinal.aleph 3 = #family := hF.symm
        _ = Cardinal.sum (fun β : J => #(Φ ⁻¹' {β})) := hsum
        _ ≤ Cardinal.sum (fun _ : J => Cardinal.aleph 2) := Cardinal.sum_le_sum _ _ hle2
        _ = #J * Cardinal.aleph 2 := by
            simpa only [Cardinal.lift_id] using Cardinal.sum_const.{0, 0} J (Cardinal.aleph 2)
        _ = Cardinal.aleph 2 * Cardinal.aleph 2 := by rw [hJ_card]
        _ = Cardinal.aleph 2 := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 2)
    exact not_le_of_gt (Cardinal.aleph_lt_aleph.mpr (by norm_num)) hle
  obtain ⟨β, hβ_card⟩ := hfib_exists
  -- Embed `{y : J // y < β}` (which has cardinality ≤ ℵ₁) into `X`.
  have hβ_seg_le : #{y : J // y < β} ≤ Cardinal.aleph 1 := by
    have hlt : Ordinal.typein ((· < ·) : J → J → Prop) β < o2 := by
      have h := Ordinal.typein_lt_type ((· < ·) : J → J → Prop) β
      rwa [Ordinal.type_toType o2] at h
    have hcard_lt : #{y : J // y < β} < Cardinal.aleph 2 := by
      have h1 : (Ordinal.typein ((· < ·) : J → J → Prop) β).card = #{y : J // y < β} := by
        simp [Ordinal.card_typein]
      rw [← h1]
      exact Cardinal.lt_ord.mp hlt
    have hsucc : Order.succ (Cardinal.aleph 1) = Cardinal.aleph 2 := by
      rw [Cardinal.succ_aleph]
      norm_num
    exact Order.le_of_lt_succ (hsucc.symm ▸ hcard_lt)
  obtain ⟨⟨j, hj_inj⟩⟩ := (Cardinal.le_def {y : J // y < β} X).mp (hβ_seg_le.trans hX.symm.le)
  -- Transport the `ℵ₃` branches inside `{y : J // y < β}` into `Set X` via `j`.
  let proj (A : Φ ⁻¹' {β}) : Set X :=
    j '' {y : {y : J // y < β} | y.1 ∈ B A.1.1}
  have hproj_unc : ∀ A : Φ ⁻¹' {β}, ¬ (proj A).Countable := by
    intro A hc
    have hpre : ({y : {y : J // y < β} | y.1 ∈ B A.1.1} : Set {y : J // y < β}).Countable :=
      (hc.preimage hj_inj).mono (Set.subset_preimage_image j _)
    have hBsub : B A.1.1 ⊆ Subtype.val '' {y : {y : J // y < β} | y.1 ∈ B A.1.1} := by
      intro y hy
      have hlt : y < β := by
        have h1 := hΦ A.1 y hy
        have h2 : Φ A.1 = β := A.2
        rwa [h2] at h1
      exact ⟨⟨y, hlt⟩, hy, rfl⟩
    exact hB_unc A.1.1 ((hpre.image Subtype.val).mono hBsub)
  have hproj_ad : ∀ A₁ A₂ : Φ ⁻¹' {β}, A₁ ≠ A₂ → (proj A₁ ∩ proj A₂).Countable := by
    intro A₁ A₂ hne
    have hne_set : A₁.1.1 ≠ A₂.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
    have hcap : proj A₁ ∩ proj A₂ ⊆
        j '' (Subtype.val ⁻¹' (B A₁.1.1 ∩ B A₂.1.1)) := by
      rintro x ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hjeq⟩⟩
      have hy_eq : y₁ = y₂ := hj_inj hjeq.symm
      subst hy_eq
      exact ⟨y₁, ⟨hy₁, hy₂⟩, rfl⟩
    have hctbl : (Subtype.val ⁻¹' (B A₁.1.1 ∩ B A₂.1.1) : Set {y : J // y < β}).Countable :=
      (hB_ad A₁.1.1 A₂.1.1 hne_set).preimage Subtype.val_injective
    exact (hctbl.image j).mono hcap
  have hproj_inj : Function.Injective proj := by
    intro A₁ A₂ heq
    by_contra hne
    have hc : (proj A₁).Countable := by
      have := hproj_ad A₁ A₂ hne
      rwa [← heq, Set.inter_self] at this
    exact hproj_unc A₁ hc
  refine ⟨Set.range proj, ?_, ?_, ?_⟩
  · rw [Cardinal.mk_range_eq proj hproj_inj, hβ_card]
  · rintro _ ⟨A, rfl⟩
    exact hproj_unc A
  · rintro _ ⟨A₁, rfl⟩ _ ⟨A₂, rfl⟩ hne
    exact hproj_ad A₁ A₂ (fun h => hne (congrArg proj h))
