import OMAStatements.S_mo_513448
import Mathlib

section
open Cardinal Ordinal Order Set

private abbrev W1 := {α : Ordinal.{0} // α < ord ℵ₁}

private lemma F1 (x : W1) : x.1.card ≤ ℵ₀ := lt_aleph_one_iff.1 (lt_ord.1 x.2)

private lemma L1 : IsSuccLimit (ord ℵ₁) := isSuccLimit_ord (aleph0_le_aleph 1)

private lemma card_W1 : #W1 = ℵ₁ := (Cardinal.mk_Iio_ordinal _).trans (by simp)

private lemma F2 (x : W1) : #(Iio x.1) ≤ ℵ₀ := (Cardinal.mk_Iio_ordinal _).trans_le (lift_le_aleph0.2 (F1 x))

private def Club (C : Set W1) : Prop :=
  (∀ α : W1, IsSuccLimit α.1 → (∀ β < α, ∃ γ ∈ C, β ≤ γ ∧ γ < α) → α ∈ C) ∧ ∀ α : W1, ∃ β ∈ C, α ≤ β

private lemma bnd (f : W1 → W1) (x : W1) : ∃ y : W1, ∀ β ≤ x, f β < y := by
  have h := L1.succ_lt x.2
  exact ⟨⟨succ (⨆ i : Iio (succ x.1), (f ⟨i, lt_trans i.2 h⟩).1), L1.succ_lt (lt_ord.2
    (lt_aleph_one_iff.2 (card_iSup_Iio_le (F1 ⟨_, h⟩) fun _ => F1 _)))⟩, fun β hβ => (lt_succ_of_le
    (Ordinal.le_iSup (fun i : Iio (succ x.1) => (f ⟨i, lt_trans i.2 h⟩).1) ⟨β.1, (lt_succ_of_le hβ : β.1 < _)⟩) :)⟩

private lemma club (f : W1 → W1) (C : Set W1) (hC : Club C) :
    Club (C ∩ {α | IsSuccLimit α.1 ∧ ∀ β < α, f β < α}) := by
  obtain ⟨hcl, hunb⟩ := hC
  refine ⟨fun α hα h => ⟨hcl α hα fun β hβ => (h β hβ).imp fun _ h => ⟨h.1.1, h.2⟩, hα, fun β hβ =>
    let ⟨γ, ⟨_, _, hγ⟩, h1, h2⟩ := h ⟨succ β.1, lt_trans (hα.succ_lt hβ) α.2⟩ (hα.succ_lt hβ)
    (hγ β (lt_of_lt_of_le (lt_succ β.1) h1)).trans h2⟩, fun α => ?_⟩
  choose y hy using bnd fun β => max (f β) β
  choose t ht using fun x => hunb (y x)
  have h1 : ∀ x, ∀ β ≤ x, (f β).1 < (t x).1 ∧ β.1 < (t x).1 := fun x β h =>
    max_lt_iff.1 ((hy x β h).trans_le (ht x).2)
  let q : ℕ → W1 := fun n => Nat.rec α (fun _ => t) n
  have hlt : ∀ n, (q n).1 < (q (n + 1)).1 := fun n => (h1 (q n) _ le_rfl).2
  have hle := Ordinal.le_iSup fun n => (q n).1
  have hl : IsSuccLimit (⨆ n, (q n).1) := by
    by_contra h
    obtain ⟨n, hn⟩ := exists_eq_ciSup_of_not_isSuccLimit Ordinal.bddAbove_of_small h
    exact (hlt n).not_ge (hn ▸ hle (n + 1))
  refine ⟨⟨_, lt_ord.2 (lt_aleph_one_iff.2 (card_iSup_le mk_nat.le fun n => F1 (q n)))⟩,
    ⟨hcl _ hl fun x hx => ?_, hl, fun x hx => ?_⟩, hle 0⟩ <;>
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
  · exact ⟨q (n + 1), (ht _).1, hn.le.trans (hlt n).le, (hlt (n + 1)).trans_le (hle (n + 1 + 1))⟩
  · exact (h1 _ x hn.le).1.trans_le (hle (n + 1))

theorem OMA.solution : type_of% @OMA.S_mo_513448.main := by
  classical
  dsimp only
  constructor
  · rintro ⟨A, hA⟩
    have hCH : #(Set ℕ) ≤ ℵ₁ := by
      have := lift_mk_le_lift_mk_of_surjective
        (f := fun α : W1 => {n : ℕ | (⟨n, lt_ord.2 (by simp)⟩ : W1) ∈ A α}) fun s => by
          obtain ⟨α, hE, -, hl, -⟩ := hA {β | ∃ n ∈ s, β.1 = n} _
            (club id univ ⟨fun _ _ _ => ⟨⟩, fun α => ⟨α, ⟨⟩, le_rfl⟩⟩)
          refine ⟨α, Set.ext fun n => ?_⟩
          dsimp only
          rw [← hE]
          exact ⟨fun ⟨_, m, hm, e⟩ => Nat.cast_injective e ▸ hm,
            fun hn => ⟨natCast_lt_of_isSuccLimit hl n, n, hn, rfl⟩⟩
      exact (Cardinal.lift_le.{1}).1 (by simpa [card_W1] using this)
    refine ⟨hCH, fun α => Iio α ∩ if ∀ β < α, ∃ γ ∈ A α, β ≤ γ ∧ γ < α then A α else univ,
      fun α _ => ⟨fun _ h => h.1, fun β hβ => ?_⟩, fun X hX C hC => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [(h β hβ).imp fun _ ⟨h1, h2, h3⟩ => ⟨⟨h3, h1⟩, h2⟩, ⟨β, ⟨hβ, ⟨⟩⟩, le_rfl⟩]
    · choose g hg using hX
      obtain ⟨α, hαA, hαC, hl, hα⟩ := hA X _ (club g C hC)
      refine ⟨α, ⟨hl, ?_⟩, hαC⟩
      dsimp only
      rw [← hαA, if_pos]
      exacts [fun _ h => h.2.2, fun β hβ => ⟨g β, ⟨hα β hβ, (hg β).1⟩, (hg β).2, hα β hβ⟩]
  · rintro ⟨hCH, T, hT, hTs⟩
    have K : (2 : Cardinal) ^ ℵ₀ ≤ #W1 := by simpa [card_W1] using (Cardinal.lift_le.{1}).2 hCH
    have H : #(Σ β : W1, Set (Iio β.1)) ≤ #W1 := by
      rw [mk_sigma]
      refine le_trans (sum_le_sum _ (fun _ => #W1) fun β =>
        mk_set.trans_le ((power_le_power_left two_ne_zero (F2 β)).trans K)) ?_
      rw [sum_const', mul_eq_self]; simp [card_W1]
    obtain ⟨π⟩ := Cardinal.eq.1 (H.antisymm (mk_le_of_surjective (f := Sigma.fst) fun β => ⟨⟨β, ∅⟩, rfl⟩))
    refine ⟨fun α => {x | x < α ∧ ∃ γ ∈ T α, ∃ h, ⟨x.1, h⟩ ∈ (π.symm γ).2}, fun X C hC => ?_⟩
    let c : W1 → W1 := fun β => π ⟨β, {y | ⟨y.1, lt_trans y.2 β.2⟩ ∈ X}⟩
    have hd : ∀ β, π.symm (c β) = ⟨β, {y | ⟨y.1, lt_trans y.2 β.2⟩ ∈ X}⟩ := fun β =>
      π.symm_apply_apply _
    choose g hg using bnd c
    obtain ⟨α, ⟨hl, hTY⟩, hαC, -, hα⟩ := hTs (range c) (fun α => by
      by_contra! h
      exact (mk_le_of_injective (f := fun β => (⟨(c β).1, h _ ⟨β, rfl⟩⟩ : Iio α.1)) fun a b e =>
        congrArg Sigma.fst (π.injective (Subtype.ext (Subtype.mk.inj e)))).not_gt
          ((F2 α).trans_lt (by simp [card_W1]))) _ (club g C hC)
    refine ⟨α, Set.ext fun x => ⟨fun ⟨hxα, hxX⟩ => ?_, fun ⟨hxα, γ, hγ, hx⟩ => ?_⟩, hαC⟩
    · obtain ⟨γ, hγ, hgγ⟩ := (hT α hl).2 (g x) (hα x hxα)
      obtain ⟨β, rfl⟩ := hTY hγ
      exact ⟨hxα, c β, hγ, hd β ▸ ⟨not_le.1 fun h => (hg x β h).not_ge hgγ, hxX⟩⟩
    · obtain ⟨β, rfl⟩ := hTY hγ
      exact ⟨hxα, (hd β ▸ hx).snd⟩

end
