import OMAStatements.S_mo_234209

open OMA.S_mo_234209 Cardinal Ordinal

namespace OMA.P234209

variable {Z : Type} {F : Filter Z}

lemma restrict {a : Ordinal.{0}} {S U : Set Z} {f : Z → Ordinal.{0}} (h : Forces F a S f)
    (hU : U ⊆ S) : Forces F a U f := by
  rw [Forces] at h ⊢
  exact ⟨fun b hb T hT => h.1 b hb T (hT.trans hU), fun g T hT => h.2 g T (hT.trans hU)⟩

lemma congr {a : Ordinal.{0}} {S : Set Z} {f f' : Z → Ordinal.{0}} (h : Forces F a S f)
    (hf : ∀ᶠ z in F, z ∈ S → f z = f' z) : Forces F a S f' := by
  rw [Forces] at h ⊢
  refine ⟨fun b hb T hT hp => ?_, fun g T hT hp hg => ?_⟩
  · obtain ⟨U, hU, hUp, g, hg, h'⟩ := h.1 b hb T hT hp
    refine ⟨U, hU, hUp, g, ?_, h'⟩
    filter_upwards [hg, hf] with z h1 h2 hz
    rw [← h2 (hT (hU hz))]
    exact h1 hz
  · refine h.2 g T hT hp ?_
    filter_upwards [hg, hf] with z h1 h2 hz
    rw [h2 (hT hz)]
    exact h1 hz

lemma not_lt_of_forces (a : Ordinal.{0}) : ∀ (b : Ordinal.{0}) (S : Set Z) (f : Z → Ordinal.{0}),
    Pos F S → Forces F a S f → Forces F b S f → ¬ a < b := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro b S f hS ha hb hab
    rw [Forces] at ha hb
    obtain ⟨U, hU, hUp, g, hg, h1⟩ := hb.1 a hab S subset_rfl hS
    obtain ⟨W, hW, hWp, c, hc, h2⟩ := ha.2 g U hU hUp hg
    exact ih c hc a W g hWp h2 (restrict h1 hW) hc

lemma unique {a b : Ordinal.{0}} {S : Set Z} {f : Z → Ordinal.{0}} (hS : Pos F S)
    (ha : Forces F a S f) (hb : Forces F b S f) : a = b :=
  le_antisymm (not_lt.1 (not_lt_of_forces b a S f hS hb ha))
    (not_lt.1 (not_lt_of_forces a b S f hS ha hb))

lemma bound [Infinite Z] {S : Set Z} {a : Ordinal.{0}} (hS : Pos F S) (h : ForcesJ F S a) :
    a.card ≤ 2 ^ #Z := by
  classical
  unfold ForcesJ at h
  rw [Forces] at h
  have hpos : (0 : Ordinal.{0}) < (ℵ₁ : Cardinal.{0}).ord := isRegular_aleph_one.ord_pos
  have key : ∀ b : Set.Iio a, ∃ p : Set Z × (Z → (ℵ₁ : Cardinal.{0}).ord.ToType),
      Pos F p.1 ∧ Forces F b.1 p.1 fun z => (Ordinal.ToType.mk.symm (p.2 z)).1 := by
    rintro ⟨b, hb⟩
    obtain ⟨U, -, hUp, g, hg, h'⟩ := h.1 b hb S subset_rfl hS
    refine ⟨⟨U, fun z => if hz : g z < (ℵ₁ : Cardinal.{0}).ord then Ordinal.ToType.mk ⟨g z, hz⟩
      else Ordinal.ToType.mk ⟨0, hpos⟩⟩, hUp, congr h' ?_⟩
    filter_upwards [hg] with z hz hzU
    have h2 := hz hzU
    simp only [dif_pos h2, OrderIso.symm_apply_apply]
  choose p hp1 hp2 using key
  have hinj : Function.Injective fun x : a.ToType => p (Ordinal.ToType.mk.symm x) := by
    intro x y hxy
    have h1 := hp2 (Ordinal.ToType.mk.symm x)
    have h2 := hp2 (Ordinal.ToType.mk.symm y)
    simp only at hxy
    rw [← hxy] at h2
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext (unique (hp1 _) h1 h2))
  have hZ : ℵ₀ ≤ #Z := aleph0_le_mk Z
  have h1 : (ℵ₁ : Cardinal.{0}) ≤ 2 ^ #Z :=
    (aleph_one_le_continuum.trans_eq two_power_aleph0.symm).trans
      (Cardinal.power_le_power_left two_ne_zero hZ)
  have h2 : (ℵ₁ : Cardinal.{0}) ^ #Z ≤ 2 ^ #Z := by
    refine (Cardinal.power_le_power_right h1).trans ?_
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hZ]
  have h3 := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_prod, Cardinal.mk_set, Cardinal.lift_id, Cardinal.lift_id, ← Cardinal.power_def,
    Cardinal.mk_ord_toType, Cardinal.mk_toType] at h3
  refine h3.trans ((mul_le_mul_right h2 _).trans ?_)
  rw [Cardinal.mul_eq_self (hZ.trans (Cardinal.cantor _).le)]

lemma bound_omega {F : Filter (ℵ₁ : Cardinal.{0}).ord.ToType} {S : Set _} {n : ℕ} (hS : Pos F S)
    (h : ForcesJ F S (ℵ_ n).ord) : ℵ_ n ≤ (2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0}) := by
  have : Infinite (ℵ₁ : Cardinal.{0}).ord.ToType := by
    rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]
    exact aleph0_le_aleph 1
  have := bound hS h
  rwa [Cardinal.card_ord, Cardinal.mk_ord_toType] at this

end OMA.P234209

theorem OMA.solution : type_of% @OMA.S_mo_234209.main := by
  refine ⟨fun Z F S f a b hS ha hb => OMA.P234209.unique hS ha hb,
    fun Z _ F S a hS h => OMA.P234209.bound hS h, fun F S n hS h => OMA.P234209.bound_omega hS h, ?_⟩
  rintro h2 ⟨F, S, n, -, hS, hn, h⟩
  have := OMA.P234209.bound_omega hS h
  rw [h2, aleph_le_aleph] at this
  exact absurd hn (not_lt.2 (by exact_mod_cast this))
