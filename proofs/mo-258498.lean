import OMAStatements.S_mo_258498

/-!
# Kurepa families from (ℵ₂, ℵ₀)-models with a morass

Source: https://mathoverflow.net/questions/258498
Credit: @Kay0k1
-/

namespace Mo258498

open OMA.S_mo_258498 Cardinal Set Ordinal

/-- A linear order with countable initial segments has at most `ℵ₁` elements. -/
lemma card_le {O : Type} [LinearOrder O] (h : ∀ c : O, (Iio c).Countable) : #O ≤ ℵ₁ := by
  by_contra hc
  push Not at hc
  obtain ⟨Y, hY⟩ := le_mk_iff_exists_set.1 hc.le
  have hcov : (⋃ y : Y, Iic y.1) = Set.univ := by
    refine eq_univ_of_forall fun x => ?_
    by_contra hx
    have h1 : Y ⊆ Iio x := fun y hy => by
      by_contra hxy
      exact hx (mem_iUnion.2 ⟨⟨y, hy⟩, not_lt.1 hxy⟩)
    have h2 := (countable_iff_lt_aleph_one _).1 ((h x).mono h1)
    exact h2.ne hY
  have hIic : ∀ y : O, (Iic y).Countable := fun y => by
    refine ((h y).insert y).mono fun x hx => ?_
    rcases eq_or_lt_of_le (show x ≤ y from hx) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h3 : #O ≤ ℵ₁ := by
    calc #O = #(⋃ y : Y, Iic y.1) := by rw [hcov, mk_univ]
      _ ≤ Cardinal.sum fun y : Y => #(Iic y.1) := mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum fun _ : Y => ℵ₀ :=
        sum_le_sum _ _ fun y => le_aleph0_iff_set_countable.2 (hIic y.1)
      _ = ℵ₁ := by rw [sum_const', hY, mul_aleph0_eq aleph0_lt_aleph_one.le]
  exact absurd h3 (not_le.2 hc)

lemma countable_Iio_omega (ξ : (ω₁ : Ordinal.{0}).ToType) : (Iio ξ).Countable := by
  rw [countable_iff_lt_aleph_one]
  have h := typein_lt_self ξ
  exact lt_ord.1 (h.trans_eq (ord_aleph 1).symm)

section

variable {O : Type} [LinearOrder O] (M : MorassModel O)

lemma below_countable (hA : #(Iio M.A) = ℵ₀) {b : O} (hb : b < M.B) : (Iio b).Countable := by
  obtain ⟨g, h1, h2⟩ := M.below b hb
  exact h1.countable_of_injOn h2 (le_aleph0_iff_set_countable.1 hA.le)

lemma card_B (hO : #O = ℵ_ 2) (hA : #(Iio M.A) = ℵ₀) : #(Iio M.B) = ℵ₁ := by
  refine le_antisymm (card_le fun c => ?_) ?_
  · exact (below_countable M hA c.2).preimage Subtype.val_injective
  · rw [aleph_one_le_iff]
    by_contra hc
    have hB : (Iio M.B).Countable := le_aleph0_iff_set_countable.1 (not_lt.1 hc)
    have h : #O ≤ ℵ₁ := card_le fun c => by
      obtain ⟨g, h1, h2⟩ := M.largest c
      exact h1.countable_of_injOn h2 hB
    rw [hO] at h
    exact absurd h (not_le.2 (aleph_lt_aleph.2 (by norm_num)))

/-- Countable sets of levels are bounded. -/
lemma bounded (hO : #O = ℵ_ 2) (hA : #(Iio M.A) = ℵ₀) {s : Set (Iio M.B)} (hs : s.Countable) :
    ∃ b : Iio M.B, ∀ x ∈ s, x < b := by
  by_contra hc
  push Not at hc
  have h1 : (⋃ x ∈ s, Iic x : Set (Iio M.B)).Countable := by
    refine hs.biUnion fun x _ => ?_
    have h2 : (Iio x.1).Countable := below_countable M hA x.2
    refine ((h2.preimage Subtype.val_injective).insert x).mono fun y hy => ?_
    rcases eq_or_lt_of_le (show y ≤ x from hy) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h2 : (⋃ x ∈ s, Iic x : Set (Iio M.B)) = Set.univ := eq_univ_of_forall fun b => by
    obtain ⟨x, hx, hbx⟩ := hc b
    exact mem_biUnion hx hbx
  rw [h2, countable_iff_lt_aleph_one, mk_univ, card_B M hO hA] at h1
  exact lt_irrefl _ h1

/-- The branch of `δ`: all positions of `δ` in the levels of the morass. -/
def br (δ : O) : Set (Iio M.B × Iio M.B) :=
  {p | p.2.1 < M.φ p.1.1 ∧ ∃ f ∈ M.T p.1.1, f p.2.1 = δ}

lemma br_unique {δ : O} {b τ τ' : Iio M.B} (h : (b, τ) ∈ br M δ) (h' : (b, τ') ∈ br M δ) :
    τ = τ' := by
  obtain ⟨h1, f, hf, hfτ⟩ := h
  obtain ⟨h2, f', hf', hfτ'⟩ := h'
  exact Subtype.ext (M.coherent b.1 b.2 f hf f' hf' τ.1 h1 τ'.1 h2 (hfτ.trans hfτ'.symm))

/-- A position in level `b` determines the positions in lower levels. -/
lemma br_down {δ δ' : O} {a b τ σ : Iio M.B} (hab : a < b) (h : (b, τ) ∈ br M δ)
    (h' : (b, τ) ∈ br M δ') (hσ : (a, σ) ∈ br M δ) : (a, σ) ∈ br M δ' := by
  obtain ⟨h1, l, hT, hhσ⟩ := hσ
  obtain ⟨g, hg, k, hk, hgk⟩ := M.factor a.1 b.1 hab b.2 l hT
  have hkσ : k σ.1 < M.φ b.1 := M.G_mapsTo a.1 b.1 hab b.2 k hk h1
  have hgσ : g (k σ.1) = δ := (hgk h1).symm.trans hhσ
  have e : k σ.1 = τ.1 := by
    obtain ⟨h2, f, hf, hfτ⟩ := h
    exact M.coherent b.1 b.2 g hg f hf _ hkσ _ h2 (hgσ.trans hfτ.symm)
  obtain ⟨-, f', hf', hfτ'⟩ := h'
  obtain ⟨h', hT', he⟩ := M.comp a.1 b.1 hab b.2 f' hf' k hk
  refine ⟨h1, h', hT', ?_⟩
  rw [he h1]
  change f' (k σ.1) = δ'
  rw [e, hfτ']

/-- An element with a position in a level has a position in each higher level. -/
lemma br_up {δ : O} {a b σ : Iio M.B} (hab : a < b) (hσ : (a, σ) ∈ br M δ) :
    ∃ τ, (b, τ) ∈ br M δ := by
  obtain ⟨h1, l, hT, hhσ⟩ := hσ
  obtain ⟨g, hg, k, hk, hgk⟩ := M.factor a.1 b.1 hab b.2 l hT
  have hkσ : k σ.1 < M.φ b.1 := M.G_mapsTo a.1 b.1 hab b.2 k hk h1
  exact ⟨⟨k σ.1, hkσ.trans (M.φ_lt b.1 b.2)⟩, hkσ, g, hg, (hgk h1).symm.trans hhσ⟩

lemma br_injective : Function.Injective (br M) := by
  intro δ δ' h
  obtain ⟨ζ, hζ, f, hf, τ, hτ, hfτ⟩ := M.cover δ
  obtain ⟨ζ', hζ', f', hf', τ', hτ', hfτ'⟩ := M.cover δ'
  obtain ⟨ξ, hξ, h1, h2, g, hg, ⟨k, hk, e⟩, k', hk', e'⟩ :=
    M.amalgam ζ hζ ζ' hζ' f hf f' hf'
  have m1 : k τ < M.φ ξ := M.G_mapsTo ζ ξ h1 hξ k hk hτ
  have m2 : k' τ' < M.φ ξ := M.G_mapsTo ζ' ξ h2 hξ k' hk' hτ'
  have g1 : g (k τ) = δ := (e hτ).symm.trans hfτ
  have g2 : g (k' τ') = δ' := (e' hτ').symm.trans hfτ'
  have b1 : ((⟨ξ, hξ⟩, ⟨k τ, m1.trans (M.φ_lt ξ hξ)⟩) : Iio M.B × Iio M.B) ∈ br M δ :=
    ⟨m1, g, hg, g1⟩
  have b2 : ((⟨ξ, hξ⟩, ⟨k' τ', m2.trans (M.φ_lt ξ hξ)⟩) : Iio M.B × Iio M.B) ∈ br M δ' :=
    ⟨m2, g, hg, g2⟩
  rw [h] at b1
  have e3 : k τ = k' τ' := congrArg Subtype.val (br_unique M b1 b2)
  rw [← g1, ← g2, e3]

lemma kurepa (hO : #O = ℵ_ 2) (hA : #(Iio M.A) = ℵ₀) : ∃ F, Kurepa F := by
  classical
  have hB := card_B M hO hA
  have hcard : #(Iio M.B × Iio M.B) = #(ω₁ : Ordinal.{0}).ToType := by
    rw [mk_prod, Cardinal.lift_id, hB, mul_eq_self aleph0_lt_aleph_one.le, mk_toType, ← ord_aleph,
      card_ord]
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  have hinj : Function.Injective fun δ => e '' br M δ :=
    (image_injective.2 e.injective).comp (br_injective M)
  refine ⟨range fun δ => e '' br M δ, (mk_range_eq _ hinj).trans hO, fun ξ => ?_⟩
  have hs : (Prod.fst '' (e ⁻¹' Iio ξ)).Countable :=
    ((countable_Iio_omega ξ).preimage e.injective).image _
  obtain ⟨b, hb⟩ := bounded M hO hA hs
  let R : Iio M.B → Set (ω₁ : Ordinal.{0}).ToType := fun τ =>
    if H : ∃ δ, (b, τ) ∈ br M δ then e '' br M H.choose ∩ Iio ξ else ∅
  have hφ : {τ : Iio M.B | τ.1 < M.φ b.1}.Countable :=
    (below_countable M hA (M.φ_lt b.1 b.2)).preimage Subtype.val_injective
  refine ((hφ.image R).insert ∅).mono ?_
  rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
  by_cases H : ∃ τ, (b, τ) ∈ br M δ
  · obtain ⟨τ, hτ⟩ := H
    have H' : ∃ δ, (b, τ) ∈ br M δ := ⟨δ, hτ⟩
    refine Or.inr ⟨τ, hτ.1, ?_⟩
    have hR : R τ = e '' br M H'.choose ∩ Iio ξ := dif_pos H'
    rw [hR]
    have key : ∀ δ₁ δ₂, (b, τ) ∈ br M δ₁ → (b, τ) ∈ br M δ₂ →
        e '' br M δ₁ ∩ Iio ξ ⊆ e '' br M δ₂ ∩ Iio ξ := by
      rintro δ₁ δ₂ h1 h2 _ ⟨⟨⟨a, σ⟩, hp, rfl⟩, hξ⟩
      exact ⟨⟨(a, σ), br_down M (hb a ⟨(a, σ), hξ, rfl⟩) h1 h2 hp, rfl⟩, hξ⟩
    exact Subset.antisymm (key _ _ H'.choose_spec hτ) (key _ _ hτ H'.choose_spec)
  · refine Or.inl (eq_empty_of_forall_notMem ?_)
    rintro _ ⟨⟨⟨a, σ⟩, hp, rfl⟩, hξ⟩
    exact H (br_up M (hb a ⟨(a, σ), hξ, rfl⟩) hp)

end

end Mo258498

open OMA.S_mo_258498 Mo258498 in
theorem OMA.solution : type_of% @OMA.S_mo_258498.main :=
  fun _ _ M hO hA => ⟨card_B M hO hA, kurepa M hO hA⟩
