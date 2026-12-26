import OMAStatements.S_mo_304677

/-!
# Strong reflection of stationary subsets of ω₃ and Jensen's square

Source: https://mathoverflow.net/questions/304677
Credit: @Kay0k1
-/

namespace Mo304677

open OMA.S_mo_304677 Ordinal Cardinal Set

lemma cof3 : (ω_ 3 : Ordinal.{0}).cof = ℵ_ 3 := by
  have := cof_omega_add_one 2
  rwa [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] at this

lemma cof3' : Order.cof (Iio (ω_ 3 : Ordinal.{0})) = Cardinal.lift.{1,0} (ℵ_ 3) := by
  rw [cof_Iio, ← lift_cof, cof3]

lemma al0 {o : Ordinal.{0}} (ho : 0 < o) : ℵ₀ < ℵ_ o := by
  rw [← aleph_zero]
  exact aleph_lt_aleph.2 ho

lemma cof3_ne : Order.cof (Iio (ω_ 3 : Ordinal.{0})) ≠ ℵ₀ := by
  rw [cof3']
  intro h
  have h1 : Cardinal.lift.{1,0} (ℵ_ 3 : Cardinal.{0}) = Cardinal.lift.{1,0} ℵ₀ := by
    rw [h, lift_aleph0]
  exact (al0 (by norm_num)).ne' (Cardinal.lift_injective h1)

/-- One of the colour classes of a stationary set is stationary. -/
lemma split {S : Set Ordinal.{0}} (hS : Stat S) {ρ : Ordinal.{0}} (hρ : ρ < ω_ 3)
    {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ β, f β < ρ) : ∃ ν, Stat {β | β ∈ S ∧ f β = ν} := by
  have hcard : Cardinal.lift.{1,1} #(Iio ρ) <
      Cardinal.lift.{1,1} (Order.cof (Iio (ω_ 3 : Ordinal.{0}))) := by
    rw [Cardinal.lift_lt, cof3', Cardinal.mk_Iio_ordinal, Cardinal.lift_lt, ← lt_ord, ord_aleph]
    exact hρ
  have h := (isStationary_iUnion_iff (ι := Iio ρ)
    (f := fun ν => (Subtype.val ⁻¹' {β | β ∈ {β | β ∈ S ∧ f β = ν.1} ∧ β.cof = ℵ₀} :
      Set (Iio (ω_ 3 : Ordinal.{0})))) cof3_ne hcard).1 (by
    refine IsStationary.mono hS ?_
    intro β hβ
    exact mem_iUnion.2 ⟨⟨f β.1, hf _⟩, ⟨hβ.1, rfl⟩, hβ.2⟩)
  obtain ⟨ν, hν⟩ := h
  exact ⟨ν.1, hν⟩

/-- Two clubs in an ordinal of uncountable cofinality have common points of cofinality `ω` that are
limits of the second club. -/
lemma common {α : Ordinal.{0}} (hα : ℵ₀ < α.cof) {C D : Set Ordinal.{0}} (hC : ClubIn α C)
    (hD : ClubIn α D) {ξ : Ordinal.{0}} (hξ : ξ < α) :
    ∃ β < α, ξ < β ∧ β.cof = ℵ₀ ∧ β ∈ C ∧ β ∈ D ∧ LimitOf D β := by
  have hlim : Order.IsSuccLimit α := aleph0_le_cof.1 hα.le
  have hne : Order.cof (Iio α) ≠ ℵ₀ := by
    rw [cof_Iio, ← lift_cof]
    intro h
    have h1 : Cardinal.lift.{1,0} α.cof = Cardinal.lift.{1,0} ℵ₀ := by rw [h, lift_aleph0]
    exact hα.ne' (Cardinal.lift_injective h1)
  have hE := IsClub.inter hne hC hD
  have hnext : ∀ x : Iio α, ∃ y : Iio α, x.1 < y.1 ∧ y.1 ∈ C ∧ y.1 ∈ D := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hE.isCofinal ⟨Order.succ x.1, hlim.succ_lt x.2⟩
    exact ⟨y, (Order.lt_succ x.1).trans_le hxy, hy.1, hy.2⟩
  choose nx h1 h2 h3 using hnext
  let g : ℕ → Iio α := fun n => nx^[n + 1] ⟨ξ, hξ⟩
  have hg : ∀ n, g (n + 1) = nx (g n) := fun n => Function.iterate_succ_apply' nx (n + 1) _
  have hg0 : g 0 = nx ⟨ξ, hξ⟩ := rfl
  have hmono : StrictMono fun n => (g n).1 := strictMono_nat_of_lt_succ fun n => by
    rw [hg]
    exact h1 _
  have hmem : ∀ n, (g n).1 ∈ C ∧ (g n).1 ∈ D := by
    intro n
    cases n with
    | zero => exact ⟨h2 _, h3 _⟩
    | succ n =>
      rw [hg]
      exact ⟨h2 _, h3 _⟩
  have hsup : ⨆ n, (g n).1 < α := by
    refine iSup_lt_of_lt_cof ?_ fun n => (g n).2
    rwa [mk_nat]
  have hle : ∀ n, (g n).1 ≤ ⨆ n, (g n).1 := fun n => le_ciSup Ordinal.bddAbove_of_small n
  have hlt : ∀ n, (g n).1 < ⨆ n, (g n).1 := fun n => (hmono n.lt_succ_self).trans_le (hle _)
  have hcof : (⨆ n, (g n).1).cof = ℵ₀ := by rw [cof_iSup hmono, Order.cof_nat]
  have hlub : IsLUB (range g) (⟨⨆ n, (g n).1, hsup⟩ : Iio α) := by
    constructor
    · rintro _ ⟨n, rfl⟩
      exact hle n
    · intro b hb
      have h4 : ∀ n, (g n).1 ≤ b.1 := fun n => hb ⟨n, rfl⟩
      change (⨆ n, (g n).1) ≤ b.1
      exact ciSup_le' h4
  have hE' := hE.isLUB_mem (t := range g) (by
    rintro _ ⟨n, rfl⟩
    exact hmem n) (range_nonempty g) hlub
  refine ⟨⨆ n, (g n).1, hsup, ?_, hcof, hE'.1, hE'.2, aleph0_le_cof.1 hcof.ge, fun x hx => ?_⟩
  · refine lt_of_lt_of_le ?_ (hle 0)
    rw [hg0]
    exact h1 ⟨ξ, hξ⟩
  · obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
    exact ⟨(g n).1, (hmem n).2, hn, hlt n⟩

lemma clubIn_univ (α : Ordinal.{0}) : ClubIn α Set.univ := IsClub.univ

lemma stat_univ : Stat Set.univ := by
  intro C hC
  have hC' : ClubIn (ω_ 3) (Subtype.val '' C) := by
    rw [ClubIn, preimage_image_eq _ Subtype.val_injective]
    exact hC
  obtain ⟨β, hβ, -, hcof, hβC, -⟩ := common (α := ω_ 3) (by
    rw [cof3]
    exact al0 (by norm_num)) hC' (clubIn_univ _) (ξ := 0) (zero_le.trans_lt
      (omega_lt_omega.2 (show (0 : Ordinal.{0}) < 3 by norm_num)))
  obtain ⟨c, hc, hc'⟩ := hβC
  refine ⟨c, ⟨mem_univ _, ?_⟩, hc⟩
  change c.1.cof = ℵ₀
  rw [hc', hcof]

lemma coloured (h : StrongReflection) {S : Set Ordinal.{0}} (hS : Stat S) {ρ : Ordinal.{0}}
    (hρ : ρ < ω_ 3) {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ β, f β < ρ) :
    ∃ α < ω_ 3, α.cof = ℵ_ 2 ∧ ∃ C ν, ClubIn α C ∧
      ∀ β ∈ C, β < α → β.cof = ℵ₀ → β ∈ S ∧ f β = ν := by
  obtain ⟨ν, hν⟩ := split hS hρ hf
  obtain ⟨α, hα, hcof, C, hC, hCS⟩ := h _ hν
  exact ⟨α, hα, hcof, C, ν, hC, hCS⟩

lemma type_lt {X Y : Set Ordinal.{0}} {β : Ordinal.{0}} (hX : X = Y ∩ Iio β) (hβ : β ∈ Y) :
    typeLT X < typeLT Y := by
  subst hX
  refine lt_of_le_of_lt ?_ (typein_lt_type (α := Y) (· < ·) ⟨β, hβ⟩)
  rw [← type_subrel]
  refine RelEmbedding.ordinal_type_le ⟨⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, ?_⟩, ?_⟩
  · intro x y h
    have h' := congrArg (fun z => z.1.1) h
    exact Subtype.ext h'
  · intro x y
    exact Iff.rfl

lemma not_square (h : StrongReflection) : ¬ Square := by
  rintro ⟨D, hD⟩
  classical
  have h1 : ∀ β : Ordinal.{0}, ∃ ν < Order.succ (ω_ 2 : Ordinal.{0}),
      typeLT (D β) ≤ Ordinal.lift.{1,0} (ω_ 2 : Ordinal.{0}) →
        Ordinal.lift.{1,0} ν = typeLT (D β) := by
    intro β
    by_cases hβ : typeLT (D β) ≤ Ordinal.lift.{1,0} (ω_ 2 : Ordinal.{0})
    · obtain ⟨ν, hν, hν'⟩ := le_lift_iff.1 hβ
      exact ⟨ν, Order.lt_succ_iff.2 hν, fun _ => hν'⟩
    · exact ⟨0, zero_le.trans_lt (Order.lt_succ _), fun h => absurd h hβ⟩
  choose f hf hf' using h1
  have hsucc : Order.succ (ω_ 2 : Ordinal.{0}) < ω_ 3 :=
    (isSuccLimit_omega 3).succ_lt (omega_lt_omega.2 (by norm_num))
  obtain ⟨α, hα, hcof, C, ν, hC, hCν⟩ := coloured h stat_univ hsucc hf
  have hα' : ℵ₀ < α.cof := by
    rw [hcof]
    exact al0 (by norm_num)
  have hlim : Order.IsSuccLimit α := aleph0_le_cof.1 hα'.le
  obtain ⟨-, hDα, -, hcoh⟩ := hD α hα hlim
  obtain ⟨β, hβ, -, hβc, hβC, hβD, hβl⟩ := common hα' hC hDα hlim.bot_lt
  obtain ⟨γ, hγ, hβγ, hγc, hγC, hγD, hγl⟩ := common hα' hC hDα hβ
  have e1 := hcoh β hβ hβl
  have e2 := hcoh γ hγ hγl
  have t1 := hf' β (hD β (hβ.trans hα) hβl.1).2.2.1
  have t2 := hf' γ (hD γ (hγ.trans hα) hγl.1).2.2.1
  rw [(hCν β hβC hβ hβc).2] at t1
  rw [(hCν γ hγC hγ hγc).2] at t2
  have hlt : typeLT (D β) < typeLT (D γ) := by
    refine type_lt (β := β) ?_ ?_
    · rw [e1, e2, inter_assoc, Iio_inter_Iio, min_eq_right hβγ.le]
    · rw [e2]
      exact ⟨hβD, hβγ⟩
  exact hlt.ne (t1.symm.trans t2)

end Mo304677

open OMA.S_mo_304677 Mo304677 Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_304677.main := by
  refine ⟨⟨fun h S hS f hf => coloured h hS (omega_lt_omega.2 (by norm_num)) hf,
    fun h S hS => ?_⟩, not_square⟩
  obtain ⟨α, hα, hcof, C, ν, hC, hCS⟩ := h S hS (fun _ => 0)
    fun _ => zero_le.trans_lt (omega_lt_omega.2 (show (0 : Ordinal.{0}) < 2 by norm_num))
  exact ⟨α, hα, hcof, C, hC, fun β h1 h2 h3 => (hCS β h1 h2 h3).1⟩
