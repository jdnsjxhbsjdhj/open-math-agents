import OMAStatements.S_mo_296913
import Mathlib

namespace OMA_Helpers

open Cardinal OMA.S_mo_296913

universe u

def P (κ : Cardinal.{u}) (c : Ordinal.{u} → Set Ordinal.{u}) (β : Ordinal.{u}) : Prop :=
  ∀ α < β, Order.IsSuccLimit α → ClubIn (c α) α ∧ OtpLE (c α) κ ∧
    ∀ γ < α, LimPt (c α) γ → c α ∩ Set.Iio γ = c γ

lemma LimPt.mono {C D : Set Ordinal.{u}} {γ : Ordinal.{u}} (h : LimPt C γ) (hs : C ⊆ D) :
    LimPt D γ :=
  ⟨h.1, fun b hb => by
    obtain ⟨x, hx, h1⟩ := h.2 b hb
    exact ⟨x, hs hx, h1⟩⟩

lemma OtpLE.mono {C D : Set Ordinal.{u}} {κ : Cardinal.{u}} (h : OtpLE D κ) (hs : C ⊆ D) :
    OtpLE C κ := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, h1.mono hs, fun x hx => h2 x (hs hx)⟩

lemma exists_club (κ : Cardinal.{u}) (β : Ordinal.{u}) (hβ : Order.IsSuccLimit β)
    (hc : β.card ≤ κ) : ∃ D, ClubIn D β ∧ OtpLE D κ := by
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := β) rfl
  have hcof : β.cof.ord ≤ κ.ord := ord_le_ord.2 ((Ordinal.cof_le_card β).trans hc)
  let A : Set Ordinal.{u} := {x | ∃ i, (f i).1 = x}
  have hA : ∀ b < β, ∃ i, b < (f i).1 := by
    intro b hb
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨Order.succ b, hβ.succ_lt hb⟩
    exact ⟨i, (Order.lt_succ b).trans_le hi⟩
  let D : Set Ordinal.{u} := {x | x < β ∧ (x ∈ A ∨ LimPt A x)}
  let T : Ordinal.{u} → Set Ordinal.{u} := fun x => {i | ∃ hi : i < β.cof.ord, x < (f ⟨i, hi⟩).1}
  have hT : ∀ x < β, sInf (T x) ∈ T x := by
    intro x hx
    apply csInf_mem
    obtain ⟨i, hi⟩ := hA x hx
    exact ⟨i.1, i.2, hi⟩
  refine ⟨D, ⟨fun x hx => hx.1, ?_, ?_⟩, fun x => sInf (T x), ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi⟩ := hA b hb
    exact ⟨_, ⟨(f i).2, Or.inl ⟨i, rfl⟩⟩, hi⟩
  · intro γ hγ h
    refine ⟨hγ, Or.inr ⟨h.1, fun b hb => ?_⟩⟩
    obtain ⟨x, hx, h1, h2⟩ := h.2 b hb
    rcases hx.2 with h3 | h3
    · exact ⟨x, h3, h1, h2⟩
    · obtain ⟨a, ha, h4, h5⟩ := h3.2 b h1
      exact ⟨a, ha, h4, h5.trans h2⟩
  · intro x hx y hy hxy
    have key : ∃ i, x < (f i).1 ∧ (f i).1 ≤ y := by
      rcases hy.2 with ⟨i, hi⟩ | h
      · exact ⟨i, by rw [hi]; exact hxy, hi.le⟩
      · obtain ⟨a, ⟨i, rfl⟩, h4, h5⟩ := h.2 x hxy
        exact ⟨i, h4, h5.le⟩
    obtain ⟨i, h1, h2⟩ := key
    obtain ⟨hj, h3⟩ := hT y hy.1
    have h4 : sInf (T x) ≤ i.1 := csInf_le' ⟨i.2, h1⟩
    have h5 : f i < f ⟨_, hj⟩ := h2.trans_lt h3
    exact h4.trans_lt (hf.strictMono.lt_iff_lt.1 h5)
  · intro x hx
    obtain ⟨hj, -⟩ := hT x hx.1
    exact hj.trans_le hcof

lemma step (κ : Cardinal.{u}) (β : Ordinal.{u}) :
    β.card ≤ κ → ∃ c, P κ c (Order.succ β) := by
  classical
  induction β using WellFoundedLT.induction with
  | ind β ih =>
  intro hc
  by_cases hβ : Order.IsSuccLimit β
  swap
  · by_cases h0 : ∃ b, β = Order.succ b
    · obtain ⟨b, rfl⟩ := h0
      obtain ⟨c, h⟩ := ih b (Order.lt_succ b)
        ((Ordinal.card_le_card (Order.lt_succ b).le).trans hc)
      refine ⟨c, fun α hα hl => h α ?_ hl⟩
      refine lt_of_le_of_ne (Order.lt_succ_iff.1 hα) ?_
      rintro rfl
      exact hβ hl
    · have hz : β = 0 := by
        rcases Ordinal.zero_or_succ_or_isSuccLimit β with h | ⟨b, h⟩ | h
        · exact h
        · exact (h0 ⟨b, by simpa using h.symm⟩).elim
        · exact (hβ h).elim
      subst hz
      refine ⟨fun _ => ∅, fun α hα hl => ?_⟩
      have : α = 0 := by simpa using Order.lt_succ_iff.1 hα
      subst this
      exact (hβ hl).elim
  obtain ⟨D, hD, hDo⟩ := exists_club κ β hβ hc
  have ih' : ∀ γ < β, ∃ c, P κ c (Order.succ γ) := fun γ hγ =>
    ih γ hγ ((Ordinal.card_le_card hγ.le).trans hc)
  choose! c hcP using ih'
  let e : Ordinal.{u} → Ordinal.{u} := fun γ => sInf {d | d ∈ D ∧ γ ≤ d}
  have he : ∀ γ < β, e γ ∈ D ∧ γ ≤ e γ := by
    intro γ hγ
    obtain ⟨x, hx, h⟩ := hD.2.1 γ hγ
    exact csInf_mem (s := {d | d ∈ D ∧ γ ≤ d}) ⟨x, hx, h.le⟩
  let C : Ordinal.{u} → Set Ordinal.{u} := fun γ =>
    if LimPt D γ then D ∩ Set.Iio γ else {x | x ∈ c (e γ) γ ∧ ∀ d ∈ D, d < γ → d < x}
  have C1 : ∀ γ, LimPt D γ → C γ = D ∩ Set.Iio γ := fun γ h => if_pos h
  have C2 : ∀ γ, ¬ LimPt D γ → C γ = {x | x ∈ c (e γ) γ ∧ ∀ d ∈ D, d < γ → d < x} :=
    fun γ h => if_neg h
  refine ⟨C, fun α hα hl => ?_⟩
  have hα := Order.lt_succ_iff.1 hα
  by_cases h : LimPt D α
  · rw [C1 α h]
    refine ⟨⟨fun x hx => hx.2, ?_, ?_⟩, OtpLE.mono hDo Set.inter_subset_left, ?_⟩
    · intro b hb
      obtain ⟨x, hx, h1, h2⟩ := h.2 b hb
      exact ⟨x, ⟨hx, h2⟩, h1⟩
    · intro γ hγ h1
      exact ⟨hD.2.2 γ (hγ.trans_le hα) (LimPt.mono h1 Set.inter_subset_left), hγ⟩
    · intro γ hγ h1
      rw [C1 γ (LimPt.mono h1 Set.inter_subset_left)]
      ext x
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, lt_trans hx.2 hγ⟩, hx.2⟩⟩
  · have hαβ : α < β := by
      refine lt_of_le_of_ne hα ?_
      rintro rfl
      refine h ⟨hl.ne_bot, fun b hb => ?_⟩
      obtain ⟨x, hx, h1⟩ := hD.2.1 b hb
      exact ⟨x, hx, h1, hD.1 hx⟩
    have hb : ∃ b < α, ∀ d ∈ D, d < α → d ≤ b := by
      by_contra hcon
      push Not at hcon
      refine h ⟨hl.ne_bot, fun b hb => ?_⟩
      obtain ⟨d, h1, h2, h3⟩ := hcon b hb
      exact ⟨d, h1, h3, h2⟩
    obtain ⟨b, hb, hbD⟩ := hb
    obtain ⟨heD, heα⟩ := he α hαβ
    obtain ⟨hK, hKo, hKc⟩ := hcP (e α) (hD.1 heD) α (Order.lt_succ_iff.2 heα) hl
    rw [C2 α h]
    have hsub : {x | x ∈ c (e α) α ∧ ∀ d ∈ D, d < α → d < x} ⊆ c (e α) α := fun x hx => hx.1
    refine ⟨⟨fun x hx => hK.1 hx.1, ?_, ?_⟩, OtpLE.mono hKo hsub, ?_⟩
    · intro b' hb'
      obtain ⟨x, hx, h1⟩ := hK.2.1 (max b b') (max_lt hb hb')
      exact ⟨x, ⟨hx, fun d hd h2 => (hbD d hd h2).trans_lt ((le_max_left _ _).trans_lt h1)⟩,
        (le_max_right _ _).trans_lt h1⟩
    · intro γ hγ h1
      obtain ⟨x, hx, -, h3⟩ := h1.2 0 (pos_iff_ne_zero.2 h1.1)
      exact ⟨hK.2.2 γ hγ (LimPt.mono h1 hsub), fun d hd h2 => (hx.2 d hd h2).trans h3⟩
    · intro γ hγ h1
      obtain ⟨x, hx, -, h3⟩ := h1.2 0 (pos_iff_ne_zero.2 h1.1)
      have hn : ¬ LimPt D γ := by
        intro h4
        obtain ⟨d, hd, h5, h6⟩ := h4.2 x h3
        exact lt_asymm h5 (hx.2 d hd (h6.trans hγ))
      have hee : e γ = e α := by
        have : {d | d ∈ D ∧ γ ≤ d} = {d | d ∈ D ∧ α ≤ d} := by
          ext d
          refine ⟨fun hd => ⟨hd.1, ?_⟩, fun hd => ⟨hd.1, hγ.le.trans hd.2⟩⟩
          by_contra h7
          exact absurd ((hx.2 d hd.1 (not_le.1 h7)).trans h3) (not_lt.2 hd.2)
        exact congrArg sInf this
      rw [C2 γ hn, hee, ← hKc γ hγ (LimPt.mono h1 hsub)]
      ext y
      constructor
      · rintro ⟨⟨h4, h5⟩, h6⟩
        exact ⟨⟨h4, h6⟩, fun d hd h7 => h5 d hd (h7.trans hγ)⟩
      · rintro ⟨⟨h4, h6⟩, h5⟩
        exact ⟨⟨h4, fun d hd h7 => h5 d hd ((hx.2 d hd h7).trans h3)⟩, h6⟩

end OMA_Helpers

open Cardinal OMA.S_mo_296913 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_296913.main := by
  intro κ lam hκ hlam
  have hlim : Order.IsSuccLimit (Order.succ κ).ord :=
    isSuccLimit_ord (hκ.trans (Order.le_succ κ))
  refine ⟨fun S => ⟨fun h β hβ α hα => h α (hα.trans hβ), fun h α hα =>
    h (Order.succ α) (hlim.succ_lt hα) α (Order.lt_succ α)⟩, fun β hβ => ?_⟩
  obtain ⟨c, hc⟩ := step κ β (Order.lt_succ_iff.1 (lt_ord.1 hβ))
  refine ⟨fun α => {c α}, fun α hα hl => ⟨Set.singleton_nonempty _, ?_, ?_⟩⟩
  · rw [mk_singleton]
    simpa using hlam
  · rintro _ rfl
    exact hc α (hα.trans (Order.lt_succ β)) hl
