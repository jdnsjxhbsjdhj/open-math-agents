import OMAStatements.S_mo_404425
import Mathlib

namespace OMA_Helpers
open Cardinal OMA.S_mo_404425

variable {α : Type} [LinearOrder α] [WellFoundedLT α]

def clo (e : ℕ × Finset α × α → α) : Set α :=
  {β | ∀ k a ξ, (∀ x ∈ a, x < β) → ξ < β → e (k, a, ξ) < β}

def dDiag (S : ℕ → Finset α → α → Set α) : Set α :=
  {β | ∀ k a ξ, (∀ x ∈ a, x < β) → ξ < β → β ∈ S k a ξ}

omit [WellFoundedLT α] in
theorem exists_above (h0 : ℵ₀ < #α) (hb : ∀ s : Set α, #s < #α → ∃ b, ∀ x ∈ s, x < b)
    (x y : α) : ∃ c, x < c ∧ y < c := by
  obtain ⟨c, hc⟩ := hb {x, y} ((Set.toFinite _).lt_aleph0.trans h0)
  exact ⟨c, hc x (by simp), hc y (by simp)⟩

theorem club_clo (h0 : ℵ₀ < #α) (hb : ∀ s : Set α, #s < #α → ∃ b, ∀ x ∈ s, x < b)
    (hI : ∀ x : α, #(Set.Iio x) < #α) (e : ℕ × Finset α × α → α) (D : Set α) (hD : Club D) :
    Club (clo e ∩ D) := by
  have G : ∀ x, ∃ y, y ∈ D ∧ x < y ∧ ∀ k a ξ, (∀ z ∈ a, z < x) → ξ < x → e (k, a, ξ) < y := by
    intro x
    obtain ⟨b, hb1⟩ := hb (Set.range (fun p : ℕ × Finset (Set.Iio x) × Set.Iio x =>
      e (p.1, p.2.1.map (Function.Embedding.subtype _), p.2.2))) (by
        refine mk_range_le.trans_lt ?_
        rw [Cardinal.mk_prod, Cardinal.mk_prod]
        simp only [Cardinal.lift_id, Cardinal.lift_uzero]
        refine mul_lt_of_lt h0.le (by simpa using h0) (mul_lt_of_lt h0.le ?_ (hI x))
        rcases finite_or_infinite (Set.Iio x) with h | h
        · exact (Cardinal.lt_aleph0_of_finite _).trans h0
        · rw [Cardinal.mk_finset_of_infinite]; exact hI x)
    obtain ⟨c, hc1, hc2⟩ := exists_above h0 hb x b
    obtain ⟨d, hd, hcd⟩ := hD.1 c
    refine ⟨d, hd, hc1.trans hcd, fun k a ξ ha hξ => ?_⟩
    refine lt_trans (hb1 _ ⟨(k, a.subtype (· ∈ Set.Iio x), ⟨ξ, hξ⟩), ?_⟩) (hc2.trans hcd)
    simp only
    rw [Finset.subtype_map_of_mem (p := (· ∈ Set.Iio x)) ha]
  choose F hF1 hF2 hF3 using G
  constructor
  · intro x
    let u : ℕ → α := fun i => Nat.rec (F x) (fun _ y => F y) i
    have hu : ∀ i, u (i+1) = F (u i) := fun i => rfl
    have huD : ∀ i, u i ∈ D := by
      intro i; cases i with
      | zero => exact hF1 x
      | succ i => exact hF1 _
    have hmono : StrictMono u := strictMono_nat_of_lt_succ (fun i => hF2 (u i))
    have hne : {b | ∀ i, u i < b}.Nonempty := by
      obtain ⟨b, hb1⟩ := hb (Set.range u) ((Set.countable_range u).le_aleph0.trans_lt h0)
      exact ⟨b, fun i => hb1 _ ⟨i, rfl⟩⟩
    have wf : WellFounded ((· < ·) : α → α → Prop) := wellFounded_lt
    obtain ⟨β, hβ, hmin⟩ := wf.has_min _ hne
    have hlim : ∀ y < β, ∃ i, y < u i := by
      intro y hy
      by_contra hcon
      push Not at hcon
      exact hmin y (fun i => (hmono (Nat.lt_succ_self i)).trans_le (hcon (i+1))) hy
    refine ⟨β, ⟨?_, ?_⟩, (hF2 x).trans (hβ 0)⟩
    · intro k a ξ ha hξ
      have : ∃ i, ∀ z ∈ a, z < u i := by
        clear hξ
        induction a using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert z a _ ih =>
          obtain ⟨i, hi⟩ := ih (fun w hw => ha w (Finset.mem_insert_of_mem hw))
          obtain ⟨j, hj⟩ := hlim z (ha z (Finset.mem_insert_self _ _))
          refine ⟨max i j, fun w hw => ?_⟩
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact hj.trans_le (hmono.monotone (le_max_right _ _))
          · exact (hi w hw).trans_le (hmono.monotone (le_max_left _ _))
      obtain ⟨i, hi⟩ := this
      obtain ⟨j, hj⟩ := hlim ξ hξ
      refine lt_trans (hF3 (u (max i j)) k a ξ (fun w hw => ?_) ?_) (hβ (max i j + 1))
      · exact (hi w hw).trans_le (hmono.monotone (le_max_left _ _))
      · exact hj.trans_le (hmono.monotone (le_max_right _ _))
    · refine hD.2 β ⟨_, hβ 0⟩ (fun y hy => ?_)
      obtain ⟨i, hi⟩ := hlim y hy
      exact ⟨u i, huD i, hi, hβ i⟩
  · intro x hx hl
    refine ⟨?_, hD.2 x hx (fun y hy => ?_)⟩
    · intro k a ξ ha hξ
      have hM : (insert ξ a).max' (Finset.insert_nonempty _ _) < x := by
        rw [Finset.max'_lt_iff]
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hξ
        · exact ha y hy
      obtain ⟨c, hc, h1, h2⟩ := hl _ hM
      rw [Finset.max'_lt_iff] at h1
      exact (hc.1 k a ξ (fun w hw => h1 w (Finset.mem_insert_of_mem hw))
        (h1 ξ (Finset.mem_insert_self _ _))).trans h2
    · obtain ⟨c, hc, h⟩ := hl y hy
      exact ⟨c, hc.2, h⟩

omit [WellFoundedLT α] [LinearOrder α] in
theorem equivIdx (h0 : ℵ₀ < #α) : Nonempty (ℕ × Finset α × α ≃ α) := by
  haveI : Infinite α := Cardinal.infinite_iff.2 h0.le
  rw [← Cardinal.eq, Cardinal.mk_prod, Cardinal.mk_prod]
  simp only [Cardinal.lift_id, Cardinal.lift_uzero, Cardinal.mk_finset_of_infinite, Cardinal.mk_nat]
  rw [Cardinal.mul_eq_self h0.le, Cardinal.aleph0_mul_eq h0.le]

theorem dDiag_stat (h0 : ℵ₀ < #α) (hb : ∀ s : Set α, #s < #α → ∃ b, ∀ x ∈ s, x < b)
    (hI : ∀ x : α, #(Set.Iio x) < #α) (U : Set (Set α)) (hU : NormalFamily U)
    (S : ℕ → Finset α → α → Set α) (hS : ∀ k a ξ, S k a ξ ∈ U ∨ S k a ξ = Set.univ) :
    Stationary (dDiag S) := by
  classical
  intro D hD
  obtain ⟨e⟩ := equivIdx h0
  by_cases hne : ∃ u, u ∈ U
  · obtain ⟨u, hu⟩ := hne
    let T : α → Set α := fun ζ =>
      if S (e.symm ζ).1 (e.symm ζ).2.1 (e.symm ζ).2.2 ∈ U
      then S (e.symm ζ).1 (e.symm ζ).2.1 (e.symm ζ).2.2 else u
    have hT : ∀ ζ, T ζ ∈ U := by
      intro ζ
      simp only [T]
      split_ifs with h
      · exact h
      · exact hu
    obtain ⟨β, h1, h2, h3⟩ := hU T hT _ (club_clo h0 hb hI e D hD)
    refine ⟨β, fun k a ξ ha hξ => ?_, h3⟩
    have := h1 _ (h2 k a ξ ha hξ)
    simp only [T, Equiv.symm_apply_apply] at this
    rcases hS k a ξ with h | h
    · rwa [if_pos h] at this
    · rw [h]; trivial
  · haveI : Infinite α := Cardinal.infinite_iff.2 h0.le
    obtain ⟨c, hc, _⟩ := hD.1 (Classical.arbitrary α)
    refine ⟨c, fun k a ξ _ _ => ?_, hc⟩
    rcases hS k a ξ with h | h
    · exact absurd ⟨_, h⟩ hne
    · rw [h]; trivial

omit [WellFoundedLT α] in
theorem below_of_min {B₁ B₂ : Finset α} (h : B₁.min ≤ B₂.min) (hne : B₁.Nonempty) {ξ : α}
    (hξ : ∀ b ∈ B₁, ξ < b) : ∀ b ∈ B₂, ξ < b := by
  intro b hb
  obtain ⟨c, hc⟩ := Finset.min_of_nonempty hne
  have h1 : (c : WithTop α) ≤ b := hc ▸ h.trans (Finset.min_le hb)
  exact (hξ c (Finset.mem_of_min hc)).trans_le (WithTop.coe_le_coe.1 h1)

theorem key (h0 : ℵ₀ < #α) (hb : ∀ s : Set α, #s < #α → ∃ b, ∀ x ∈ s, x < b)
    (hI : ∀ x : α, #(Set.Iio x) < #α) (r : ℕ) : ∀ U : Set (Set α), NormalFamily U → WinII r U →
    ∀ f : Finset α → Set α, Regressive r f → ∀ S : ℕ → Finset α → α → Set α,
    (∀ k a ξ, S k a ξ ∈ U ∨ S k a ξ = Set.univ) →
    ∃ A, Stationary A ∧ Homog r f A ∧ A ⊆ dDiag S := by
  classical
  induction r with
  | zero =>
    intro U hU _ f _ S hS
    refine ⟨_, dDiag_stat h0 hb hI U hU S hS, ?_, subset_rfl⟩
    intro B₁ B₂ h1 h2 _ _ _
    rw [Finset.card_eq_zero] at h1 h2
    subst h1 h2
    simp
  | succ r ih =>
    intro U hU hW f hf S hS
    obtain ⟨e⟩ := equivIdx h0
    obtain ⟨U', hUU, hN, hdec, hW'⟩ :=
      hW (fun ζ => {β | (e.symm ζ).2.2 ∈ f (insert β (e.symm ζ).2.1)})
    let Q : Finset α → α → Set α := fun a ξ => {β | ξ ∈ f (insert β a)}
    have hQ : ∀ a ξ, Q a ξ ∈ U' ∨ (Q a ξ)ᶜ ∈ U' := by
      intro a ξ
      have := hdec (e (0, a, ξ))
      simpa only [Equiv.symm_apply_apply] using this
    let T : Finset α → α → Set α := fun a ξ => if Q a ξ ∈ U' then Q a ξ else (Q a ξ)ᶜ
    have hT : ∀ a ξ, T a ξ ∈ U' := by
      intro a ξ
      by_cases h : Q a ξ ∈ U'
      · simpa only [T, if_pos h] using h
      · simpa only [T, if_neg h] using (hQ a ξ).resolve_left h
    let g : Finset α → Set α := fun a => {ξ | (∀ b ∈ a, ξ < b) ∧ Q a ξ ∈ U'}
    obtain ⟨A, hA, hAg, hAS⟩ := ih U' hN hW' g (fun a _ ξ hξ => hξ.1)
      (fun k => Nat.casesOn k T S) (by
        intro k a ξ
        cases k with
        | zero => exact Or.inl (hT a ξ)
        | succ k => exact (hS k a ξ).imp_left (fun h => hUU h))
    refine ⟨A, hA, ?_, fun β hβ k a ξ ha hξ => hAS hβ (k+1) a ξ ha hξ⟩
    have hB : ∀ B : Finset α, B.card = r + 1 → (B : Set α) ⊆ A → ∃ a, a ⊆ B ∧ a.card = r ∧
        (a.Nonempty → a.min = B.min) ∧ f B = g a ∩ {ξ | ∀ b ∈ B, ξ < b} := by
      intro B hc hBA
      have hne : B.Nonempty := Finset.card_pos.1 (by omega)
      have hm := B.max'_mem hne
      have hlt : ∀ x ∈ B.erase (B.max' hne), x < B.max' hne :=
        fun x hx => Finset.lt_max'_of_mem_erase_max' _ _ hx
      refine ⟨B.erase (B.max' hne), Finset.erase_subset _ _, by
        rw [Finset.card_erase_of_mem hm, hc]; rfl, ?_, ?_⟩
      · rintro ⟨c, hc⟩
        refine le_antisymm (Finset.le_min fun b hb => ?_) (Finset.min_mono (Finset.erase_subset _ _))
        by_cases hbm : b = B.max' hne
        · exact (Finset.min_le hc).trans (WithTop.coe_le_coe.2 (hbm ▸ (hlt c hc).le))
        · exact Finset.min_le (Finset.mem_erase.2 ⟨hbm, hb⟩)
      · have hiff : ∀ ξ < B.max' hne, (ξ ∈ f B ↔ Q (B.erase (B.max' hne)) ξ ∈ U') := by
          intro ξ hξ
          have h1 : B.max' hne ∈ T (B.erase (B.max' hne)) ξ := hAS (hBA hm) 0 _ ξ hlt hξ
          simp only [T] at h1
          split_ifs at h1 with h
          · simp only [Q, Set.mem_setOf_eq, Finset.insert_erase hm] at h1
            exact ⟨fun _ => h, fun _ => h1⟩
          · simp only [Q, Set.mem_compl_iff, Set.mem_setOf_eq, Finset.insert_erase hm] at h1
            exact ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 h⟩
        ext ξ
        constructor
        · intro h
          have h2 := hf B hc ξ h
          exact ⟨⟨fun b hb => h2 b (Finset.mem_of_mem_erase hb), (hiff ξ (h2 _ hm)).1 h⟩, h2⟩
        · rintro ⟨h, h2⟩
          exact (hiff ξ (h2 _ hm)).2 h.2
    intro B₁ B₂ h1 h2 hA1 hA2 hmin
    obtain ⟨a₁, s1, c1, m1, e1⟩ := hB B₁ h1 hA1
    obtain ⟨a₂, s2, c2, m2, e2⟩ := hB B₂ h2 hA2
    have hmin' : a₁.min ≤ a₂.min := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, Finset.card_eq_zero] at c1 c2
        rw [c1, c2]
      · rw [m1 (Finset.card_pos.1 (by omega)), m2 (Finset.card_pos.1 (by omega))]
        exact hmin
    have hg := hAg a₁ a₂ c1 c2 (fun x hx => hA1 (s1 hx)) (fun x hx => hA2 (s2 hx)) hmin'
    rw [e1, e2, hg]
    ext ξ
    constructor
    · rintro ⟨⟨h3, _⟩, h4⟩
      exact ⟨⟨h3, below_of_min hmin (Finset.card_pos.1 (by omega)) h4⟩, h4⟩
    · rintro ⟨⟨h3, _⟩, h4⟩
      exact ⟨⟨h3, fun b hb => h4 b (s1 hb)⟩, h4⟩

omit [WellFoundedLT α] in
theorem winII_pred (r : ℕ) : ∀ U : Set (Set α), WinII (r + 1) U → WinII r U := by
  induction r with
  | zero => intro U _; trivial
  | succ r ih =>
    intro U h A
    obtain ⟨U', h1, h2, h3, h4⟩ := h A
    exact ⟨U', h1, h2, h3, ih U' h4⟩

omit [WellFoundedLT α] in
theorem winII_le {r s : ℕ} (h : r ≤ s) (U : Set (Set α)) : WinII s U → WinII r U := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hW => ih (winII_pred _ U hW)

omit [WellFoundedLT α] in
theorem lower (m : ℕ) (hm : 1 ≤ m) (f : Finset α → Set α) (hf : Regressive m f) :
    ∃ g : Finset α → Set α, Regressive (m + 1) g ∧ ∀ A A' : Set α, A' ⊆ A →
      (∀ B : Finset α, (B : Set α) ⊆ A' → ∃ c ∈ A, ∀ b ∈ B, b < c) →
      Homog (m + 1) g A → Homog m f A' := by
  classical
  let g : Finset α → Set α := fun B => {ξ | ∃ h : B.Nonempty, ξ ∈ f (B.erase (B.max' h))}
  have hg : ∀ (B : Finset α) c, (∀ b ∈ B, b < c) → g (insert c B) = f B := by
    intro B c hc
    have hmax : (insert c B).max' (Finset.insert_nonempty _ _) = c := by
      refine le_antisymm (Finset.max'_le _ _ _ fun y hy => ?_)
        (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_rfl
      · exact (hc y hy).le
    have he : (insert c B).erase c = B := Finset.erase_insert (fun h => lt_irrefl _ (hc c h))
    ext ξ
    simp only [g, Set.mem_setOf_eq, hmax, he, Finset.insert_nonempty, exists_true_left]
  refine ⟨g, ?_, ?_⟩
  · rintro B hB ξ ⟨hne, hξ⟩ b hb
    have hm' := B.max'_mem hne
    have hc : (B.erase (B.max' hne)).card = m := by
      rw [Finset.card_erase_of_mem hm', hB]; rfl
    have h1 := hf _ hc ξ hξ
    by_cases hbm : b = B.max' hne
    · obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (B.erase (B.max' hne)).card)
      rw [hbm]
      exact (h1 d hd).trans (Finset.lt_max'_of_mem_erase_max' _ _ hd)
    · exact h1 b (Finset.mem_erase.2 ⟨hbm, hb⟩)
  · intro A A' hAA hcof hH B₁ B₂ h1 h2 hA1 hA2 hmin
    obtain ⟨c₁, k1, l1⟩ := hcof B₁ hA1
    obtain ⟨c₂, k2, l2⟩ := hcof B₂ hA2
    have hmi : ∀ (B : Finset α) c, B.card = m → (∀ b ∈ B, b < c) → (insert c B).min = B.min := by
      intro B c hB hc
      obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < B.card)
      rw [Finset.min_insert]
      exact min_eq_right ((Finset.min_le hd).trans (WithTop.coe_le_coe.2 (hc d hd).le))
    have hca : ∀ (B : Finset α) c, B.card = m → (∀ b ∈ B, b < c) → (insert c B).card = m + 1 := by
      intro B c hB hc
      rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hc c h)), hB]
    have hsub : ∀ (B : Finset α) c, (B : Set α) ⊆ A' → c ∈ A →
        ((insert c B : Finset α) : Set α) ⊆ A := by
      intro B c hB hc x hx
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
      · exact hc
      · exact hAA (hB hx)
    have := hH (insert c₁ B₁) (insert c₂ B₂) (hca _ _ h1 l1) (hca _ _ h2 l2)
      (hsub _ _ hA1 k1) (hsub _ _ hA2 k2) (by rwa [hmi _ _ h1 l1, hmi _ _ h2 l2])
    rw [hg _ _ l1, hg _ _ l2] at this
    rw [this]
    ext ξ
    refine and_congr_right fun _ => ⟨fun h b hb => h b (Finset.mem_insert_of_mem hb), fun h b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < B₁.card)
      exact (h d hd).trans (l1 d hd)
    · exact h b hb

omit [WellFoundedLT α] in
theorem cof_finset (h0 : ℵ₀ < #α) (hI : ∀ x : α, #(Set.Iio x) < #α) (A : Set α) (hA : #A = #α)
    (B : Finset α) : ∃ c ∈ A, ∀ b ∈ B, b < c := by
  haveI : Infinite α := Cardinal.infinite_iff.2 h0.le
  by_contra hcon
  push Not at hcon
  have hle : ∃ M, ∀ b ∈ B, b ≤ M := by
    rcases B.eq_empty_or_nonempty with rfl | h
    · exact ⟨Classical.arbitrary α, by simp⟩
    · exact ⟨B.max' h, fun b hb => B.le_max' b hb⟩
  obtain ⟨M, hM⟩ := hle
  have hsub : A ⊆ insert M (Set.Iio M) := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := hcon x hx
    rcases (hxb.trans (hM b hb)).eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h1 := (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_insert_le
  exact absurd hA (h1.trans_lt (Cardinal.add_lt_of_lt h0.le (hI M) (Cardinal.one_lt_aleph0.trans h0))).ne

omit [WellFoundedLT α] in
theorem stat_card (h0 : ℵ₀ < #α) (hb : ∀ s : Set α, #s < #α → ∃ b, ∀ x ∈ s, x < b)
    (A : Set α) (hA : Stationary A) : #A = #α := by
  by_contra hne
  obtain ⟨b, hb1⟩ := hb A (lt_of_le_of_ne (Cardinal.mk_set_le A) hne)
  obtain ⟨c, hc, hc'⟩ := hA (Set.Ioi b) ⟨fun x => by
      obtain ⟨c, h1, h2⟩ := exists_above h0 hb b x
      exact ⟨c, h1, h2⟩, fun x hx h => by
      obtain ⟨y, hy⟩ := hx
      obtain ⟨c, h1, _, h2⟩ := h y hy
      exact lt_trans h1 h2⟩
  exact lt_asymm (hb1 c hc) hc'

theorem all (h0 : ℵ₀ < #α) (hb : ∀ s : Set α, #s < #α → ∃ b, ∀ x ∈ s, x < b)
    (hI : ∀ x : α, #(Set.Iio x) < #α) :
    (∀ n : ℕ, WinII (α := α) (n + 1) ∅ → ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → Ineffable α m) ∧
    (∀ m : ℕ, 1 ≤ m → (Ineffable α m → WeaklyIneffable α m) ∧
      (WeaklyIneffable α m → Subtle α m)) ∧
    (∀ m : ℕ, 1 ≤ m → (Ineffable α (m + 1) → Ineffable α m) ∧
      (WeaklyIneffable α (m + 1) → WeaklyIneffable α m) ∧ (Subtle α (m + 1) → Subtle α m)) := by
  haveI : Infinite α := Cardinal.infinite_iff.2 h0.le
  refine ⟨fun n hW m _ hm f hf => ?_, fun m _ => ⟨fun h f hf => ?_, fun h f hf => ?_⟩,
    fun m hm => ⟨fun h f hf => ?_, fun h f hf => ?_, fun h f hf => ?_⟩⟩
  · obtain ⟨A, h1, h2, _⟩ := key h0 hb hI m ∅
      (fun S hS => absurd (hS (Classical.arbitrary α)) (Set.notMem_empty _))
      (winII_le hm ∅ hW) f hf (fun _ _ _ => Set.univ) (fun _ _ _ => Or.inr rfl)
    exact ⟨A, h1, h2⟩
  · obtain ⟨A, h1, h2⟩ := h f hf
    exact ⟨A, stat_card h0 hb A h1, h2⟩
  · obtain ⟨A, h1, h2⟩ := h f hf
    haveI : Infinite A := Cardinal.infinite_iff.2 (h1 ▸ h0.le)
    obtain ⟨B, hB, hc⟩ := (Set.infinite_coe_iff.1 this).exists_subset_card_eq (m + 1)
    exact ⟨B, hc, fun B₁ B₂ c1 c2 s1 s2 => h2 B₁ B₂ c1 c2 (s1.trans hB) (s2.trans hB)⟩
  · obtain ⟨g, hg, hl⟩ := lower m hm f hf
    obtain ⟨A, h1, h2⟩ := h g hg
    exact ⟨A, h1, hl A A subset_rfl (fun B _ => cof_finset h0 hI A (stat_card h0 hb A h1) B) h2⟩
  · obtain ⟨g, hg, hl⟩ := lower m hm f hf
    obtain ⟨A, h1, h2⟩ := h g hg
    exact ⟨A, h1, hl A A subset_rfl (fun B _ => cof_finset h0 hI A h1 B) h2⟩
  · obtain ⟨g, hg, hl⟩ := lower m hm f hf
    obtain ⟨A, h1, h2⟩ := h g hg
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨A.erase (A.max' hne), by rw [Finset.card_erase_of_mem (A.max'_mem hne), h1]; rfl,
      hl A _ (fun x hx => Finset.mem_of_mem_erase (Finset.mem_coe.1 hx)) (fun B hB =>
        ⟨A.max' hne, A.max'_mem hne, fun b hb => Finset.lt_max'_of_mem_erase_max' _ _ (hB hb)⟩) h2⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_404425.main := by
  intro κ hκ h0
  have hc : Cardinal.mk κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
  refine OMA_Helpers.all (by rwa [hc]) (fun s hs => ?_) (fun x => ?_)
  · rw [← not_isCofinal_iff]
    intro h
    have h1 := Order.cof_le h
    rw [Ordinal.cof_toType, hκ.cof_ord] at h1
    rw [hc] at hs
    exact absurd hs h1.not_gt
  · rw [hc]
    exact Cardinal.mk_Iio_toType_ord_lt x
