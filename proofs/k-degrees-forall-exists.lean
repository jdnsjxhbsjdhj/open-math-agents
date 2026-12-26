import OMAStatements.S_k_degrees_forall_exists
import Mathlib

-- Problem: k-degrees-forall-exists
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.KDeg
open OMA.S_k_degrees_forall_exists

noncomputable def words (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

lemma mem_words (n : ℕ) (s : List Bool) : s ∈ words n ↔ s.length = n := by
  unfold words
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · rintro rfl
    exact ⟨s.get, List.ofFn_get s⟩

lemma card_words (n : ℕ) : (words n).card = 2 ^ n := by
  unfold words
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

lemma kraft (L : ℕ) (S : Finset (List Bool))
    (h : ∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) (hL : ∀ p ∈ S, p.length ≤ L) :
    ∑ p ∈ S, 2 ^ (L - p.length) ≤ 2 ^ L := by
  classical
  have h1 : (S.biUnion (fun p => (words (L - p.length)).image (fun a => p ++ a))).card
      = ∑ p ∈ S, 2 ^ (L - p.length) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (List.append_right_injective p), card_words]
    · intro p hp q hq hne
      refine Finset.disjoint_left.2 ?_
      intro x hx hy
      obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hx
      obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hy
      have hpx : p <+: x := ⟨a, ha⟩
      have hqx : q <+: x := ⟨b, hb⟩
      rcases List.prefix_or_prefix_of_prefix hpx hqx with h2 | h2
      · exact hne (h p hp q hq h2)
      · exact hne (h q hq p hp h2).symm
  rw [← h1, ← card_words L]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  rw [mem_words] at ha ⊢
  have := hL p hp
  rw [List.length_append]
  omega

lemma incompressible (U : List Bool → Option (List Bool)) (n : ℕ) :
    ∃ s : List Bool, s.length = n ∧ ∀ p : List Bool, U p = some s → n ≤ p.length := by
  classical
  by_contra hc
  have hc' : ∀ s : List Bool, s.length = n → ∃ p, U p = some s ∧ p.length < n := by
    intro s hs
    by_contra h2
    refine hc ⟨s, hs, fun p hp => ?_⟩
    by_contra h3
    exact h2 ⟨p, hp, by omega⟩
  have hsub : words n ⊆ ((Finset.range n).biUnion words).image (fun p => (U p).getD []) := by
    intro s hs
    obtain ⟨p, hp, hl⟩ := hc' s ((mem_words n s).1 hs)
    refine Finset.mem_image.2 ⟨p, Finset.mem_biUnion.2
      ⟨p.length, Finset.mem_range.2 hl, (mem_words _ _).2 rfl⟩, ?_⟩
    simp [hp]
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_biUnion_le)
  simp only [card_words] at h1
  have h2 : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n :=
    Nat.geomSum_lt (le_refl 2) (fun k hk => Finset.mem_range.1 hk)
  omega

lemma leK_refl (U : List Bool → Option (List Bool)) (x : ℕ → Bool) : LeK U x x :=
  ⟨0, fun _ => le_refl _⟩

lemma leK_trans (U : List Bool → Option (List Bool)) (x y z : ℕ → Bool)
    (h1 : LeK U x y) (h2 : LeK U y z) : LeK U x z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨a + b, fun n => ?_⟩
  have := ha n
  have := hb n
  omega

lemma leK_congr (U V : List Bool → Option (List Bool)) (h : AddEquivMachines U V) :
    LeK U = LeK V := by
  obtain ⟨c, hc⟩ := h
  funext x y
  apply propext
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d + 2 * c, fun n => ?_⟩
    have := hd n
    have := hc (pre x n)
    have := hc (pre y n)
    omega
  · rintro ⟨d, hd⟩
    refine ⟨d + 2 * c, fun n => ?_⟩
    have := hd n
    have := hc (pre x n)
    have := hc (pre y n)
    omega

lemma holds_iff {α D : Type} (rel : D → D → Prop) (f : α → D) (R : α → α → Bool)
    (h : ∀ i j, R i j = true ↔ rel (f i) (f j)) (φ : QFFormula α) :
    evalQF R φ = true ↔ HoldsQF rel f φ := by
  induction φ with
  | le i j => exact h i j
  | bot => simp [evalQF, HoldsQF]
  | not φ ih => simp [evalQF, HoldsQF, ← ih]
  | and φ ψ ih1 ih2 => simp [evalQF, HoldsQF, ← ih1, ← ih2]
  | or φ ψ ih1 ih2 => simp [evalQF, HoldsQF, ← ih1, ← ih2]

lemma isPre_spec {α : Type} [Fintype α] (R : α → α → Bool) (h : isFinPreorderBool R = true) :
    (∀ a : α, R a a = true) ∧ (∀ a b c : α, R a b = true → R b c = true → R a c = true) := by
  unfold isFinPreorderBool at h
  exact of_decide_eq_true h

lemma embed {D : Type} (rel : D → D → Prop) (hE : EmbedsAllFinPosets D rel)
    {k : ℕ} (R : Fin k → Fin k → Bool) (hR : isFinPreorderBool R = true) :
    ∃ f : Fin k → D, ∀ i j, R i j = true ↔ rel (f i) (f j) := by
  obtain ⟨hr, ht⟩ := isPre_spec R hR
  let s : Setoid (Fin k) :=
    { r := fun a b => R a b = true ∧ R b a = true
      iseqv := ⟨fun a => ⟨hr a, hr a⟩, fun h => ⟨h.2, h.1⟩,
        fun h1 h2 => ⟨ht _ _ _ h1.1 h2.1, ht _ _ _ h2.2 h1.2⟩⟩ }
  let r : Fin k → Fin k := fun i => (Quotient.mk s i).out
  have r1 : ∀ i, R (r i) i = true ∧ R i (r i) = true := fun i => Quotient.mk_out (s := s) i
  have r2 : ∀ i j, R i j = true → R j i = true → r i = r j := fun i j h1 h2 =>
    congrArg Quotient.out (Quotient.sound (s := s) ⟨h1, h2⟩)
  obtain ⟨g, hg⟩ := hE k (fun a b => a = b ∨ (R a b = true ∧ ¬ R b a = true)) (by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b c (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h4⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨ht _ _ _ h1 h3, fun h => h2 (ht _ _ _ h3 h)⟩
    · rintro a b (h | ⟨h1, h2⟩) (h' | ⟨h3, h4⟩)
      · exact h
      · exact h
      · exact h'.symm
      · exact absurd h3 h2)
  refine ⟨fun i => g (r i), fun i j => ?_⟩
  rw [← hg]
  constructor
  · intro h
    by_cases h' : R j i = true
    · exact Or.inl (r2 i j h h')
    · refine Or.inr ⟨ht _ _ _ (r1 i).1 (ht _ _ _ h (r1 j).2), fun h2 => h' ?_⟩
      exact ht _ _ _ (r1 j).2 (ht _ _ _ h2 (r1 i).1)
  · rintro (h | ⟨h, _⟩)
    · have := (r1 i).2
      rw [h] at this
      exact ht _ _ _ this (r1 j).1
    · exact ht _ _ _ (r1 i).2 (ht _ _ _ h (r1 j).1)

open Classical in
lemma pullback {α D : Type} [Fintype α] (rel : D → D → Prop) (hP : IsPreorderRel rel)
    (f : α → D) : ∃ R : α → α → Bool, isFinPreorderBool R = true ∧
      ∀ i j, R i j = true ↔ rel (f i) (f j) := by
  refine ⟨fun i j => decide (rel (f i) (f j)), ?_, fun i j => decide_eq_true_iff⟩
  unfold isFinPreorderBool
  rw [decide_eq_true_iff]
  simp only [decide_eq_true_iff]
  exact ⟨fun a => hP.1 _, fun a b c => hP.2 _ _ _⟩

lemma dec_ex {D : Type} (rel : D → D → Prop) (hP : IsPreorderRel rel)
    (hE : EmbedsAllFinPosets D rel) (k : ℕ) (φ : QFFormula (Fin k)) :
    decideExistential φ = true ↔ ∃ f : Fin k → D, HoldsQF rel f φ := by
  unfold decideExistential
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨R, hR, h⟩
    obtain ⟨f, hf⟩ := embed rel hE R hR
    exact ⟨f, (holds_iff rel f R hf φ).1 h⟩
  · rintro ⟨f, h⟩
    obtain ⟨R, hR, hf⟩ := pullback rel hP f
    exact ⟨R, hR, (holds_iff rel f R hf φ).2 h⟩

end OMA.KDeg

open OMA.S_k_degrees_forall_exists OMA.KDeg in
theorem OMA.solution : type_of% @OMA.S_k_degrees_forall_exists.main := by
  refine ⟨kraft, fun U _ n _ => incompressible U n, fun U V => ⟨⟨leK_refl U, leK_trans U⟩,
    ⟨fun x => ⟨leK_refl U x, leK_refl U x⟩, fun h => ⟨h.2, h.1⟩,
      fun h1 h2 => ⟨leK_trans U _ _ _ h1.1 h2.1, leK_trans U _ _ _ h2.2 h1.2⟩⟩, leK_congr U V⟩,
    fun D rel hP hE => ⟨fun k φ => ⟨dec_ex rel hP hE k φ, ?_⟩, ?_⟩⟩
  · unfold decideUniversal
    rw [Bool.not_eq_true', ← Bool.not_eq_true, dec_ex rel hP hE]
    simp only [HoldsQF, not_exists, not_not]
  · intro m k φ h
    unfold hasFinPreorderExtension
    rw [decide_eq_true_iff]
    intro R₀ h₀
    obtain ⟨x, hx⟩ := embed rel hE R₀ h₀
    obtain ⟨y, hy⟩ := h x
    obtain ⟨R, hR, hf⟩ := pullback rel hP (Sum.elim x y)
    refine ⟨R, hR, fun i j => ?_, (holds_iff rel _ R hf φ).2 hy⟩
    rw [Bool.eq_iff_iff, hf, hx]
    rfl
