import OMAStatements.S_mo_375084
import Mathlib

namespace OMA_Helpers
open Cardinal OMA.S_mo_375084

lemma maxAnti {P : Type} [Preorder P] (h : CCC P) (D : Set P) :
    ∃ A : Set P, A ⊆ D ∧ A.Countable ∧ ∀ r ∈ D, ∃ d ∈ A, Compat r d := by
  obtain ⟨m, hm⟩ := zorn_subset
    {A : Set P | A ⊆ D ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compat p q} (by
      intro c hc hch
      refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩,
        fun s hs => Set.subset_sUnion_of_mem hs⟩
      rintro p ⟨s, hs, hps⟩ q ⟨t, ht, hqt⟩ hpq
      rcases hch.total hs ht with hst | hst
      · exact (hc ht).2 p (hst hps) q hqt hpq
      · exact (hc hs).2 p hps q (hst hqt) hpq)
  refine ⟨m, hm.prop.1, h m hm.prop.2, fun r hr => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsymm : ∀ d ∈ m, ¬ Compat d r := fun d hd ⟨x, h1, h2⟩ => hcon d hd ⟨x, h2, h1⟩
  have hin : insert r m ⊆ m := hm.le_of_ge (y := insert r m) (by
    refine ⟨Set.insert_subset hr hm.prop.1, ?_⟩
    rintro p (rfl | hp) q (rfl | hq) hpq
    · exact absurd rfl hpq
    · exact hcon q hq
    · exact hsymm p hp
    · exact hm.prop.2 p hp q hq hpq) (Set.subset_insert r m)
  exact hcon r (hin (Set.mem_insert r m)) ⟨r, le_rfl, le_rfl⟩

lemma club {X : Type} (F : X → Set X) (hF : ∀ x, (F x).Countable) :
    IsClubCtbl {N : Set X | N.Countable ∧ ∀ x ∈ N, F x ⊆ N} := by
  refine ⟨fun N hN => hN.1, fun A hA => ?_, fun s _ hs => ?_⟩
  · let s : ℕ → Set X := fun n => Nat.rec A (fun _ t => t ∪ ⋃ x ∈ t, F x) n
    have hc : ∀ n, (s n).Countable := by
      intro n
      induction n with
      | zero => exact hA
      | succ n ih => exact ih.union (ih.biUnion fun x _ => hF x)
    refine ⟨⋃ n, s n, ⟨Set.countable_iUnion hc, ?_⟩, Set.subset_iUnion s 0⟩
    intro x hx y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨n + 1, Or.inr (Set.mem_biUnion hn hy)⟩
  · refine ⟨Set.countable_iUnion fun n => (hs n).1, fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact ((hs n).2 x hn).trans (Set.subset_iUnion s n)

lemma proper {P : Type} [Preorder P] (h : CCC P) : IsProper P := by
  choose A hAD hAc hA using maxAnti h
  refine ⟨_, club (fun x : P ⊕ Set P => Sum.elim (fun _ => ∅) (fun D => Sum.inl '' A D) x) ?_, ?_⟩
  · rintro (x | D)
    · exact Set.countable_empty
    · exact (hAc D).image _
  · intro N hN p _
    refine ⟨p, le_rfl, fun D hD hDN r _ => ?_⟩
    obtain ⟨e, her, heD⟩ := hD r
    obtain ⟨d, hd, x, hx1, hx2⟩ := hA D e heD
    exact ⟨d, hAD D hd, hN.2 _ hDN ⟨d, hd, rfl⟩, x, hx1.trans her, hx2⟩

lemma preserves {P : Type} [Preorder P] (h : CCC P) : PreservesCardinals P := by
  rintro K L hK hKL ⟨p, R, hmono, hfun, -, hsurj⟩
  haveI : Nonempty P := ⟨p⟩
  have hB : ∀ a, {b | ∃ q ≤ p, R q a b}.Countable := by
    intro a
    choose! f hfp hfR using fun (b : L) (hb : ∃ q ≤ p, R q a b) => hb
    have key : ∀ b b', (∃ q ≤ p, R q a b) → (∃ q ≤ p, R q a b') →
        Compat (f b) (f b') → b = b' := by
      rintro b b' hb hb' ⟨r, h1, h2⟩
      exact hfun r (h1.trans (hfp b hb)) a b b' (hmono _ _ _ _ h1 (hfR b hb))
        (hmono _ _ _ _ h2 (hfR b' hb'))
    refine Set.countable_of_injective_of_countable_image (f := f) ?_ (h _ ?_)
    · intro b hb b' hb' he
      exact key b b' hb hb' ⟨f b, le_rfl, he.le⟩
    · rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ hne hc
      exact hne (congrArg f (key b b' hb hb' hc))
  have hU : (⋃ a, {b | ∃ q ≤ p, R q a b}) = Set.univ := by
    refine Set.eq_univ_of_forall fun b => ?_
    obtain ⟨r, hr, a, ha⟩ := hsurj b p le_rfl
    exact Set.mem_iUnion.2 ⟨a, r, hr, ha⟩
  refine absurd hKL (not_lt.2 ?_)
  rw [← Cardinal.mk_univ (α := L), ← hU]
  refine (Cardinal.mk_iUnion_le _).trans ?_
  refine (mul_le_mul' le_rfl (ciSup_le' fun a => (hB a).le_aleph0)).trans ?_
  rw [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk K)]

structure Coh where
  l : List Bool

instance : Preorder Coh where
  le p q := q.l <+: p.l
  le_refl p := List.prefix_rfl
  le_trans _ _ _ h1 h2 := List.IsPrefix.trans h2 h1

instance : Nonempty Coh := ⟨⟨[]⟩⟩

instance : Countable Coh :=
  Function.Injective.countable (f := Coh.l) (by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg _ h)

lemma persist {p q : Coh} (h : p ≤ q) {n : ℕ} {b : Bool} (hq : q.l[n]? = some b) :
    p.l[n]? = some b := by
  obtain ⟨t, ht⟩ : q.l <+: p.l := h
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.1 hq
  rw [← ht, List.getElem?_append_left hn, hq]

lemma notCH (hFA : FA) : (ℵ₁ : Cardinal.{0}) < 2 ^ (ℵ₀ : Cardinal.{0}) := by
  by_contra hcon
  have hle : #(ℕ → Bool) ≤ #((ℵ₁ : Cardinal.{0}).ord.ToType) := by
    simpa using hcon
  obtain ⟨e⟩ := hle
  have hf : Function.Surjective (Function.invFun e) := Function.invFun_surjective e.injective
  set f := Function.invFun e
  have hccc : CCC Coh := fun A _ => A.to_countable
  obtain ⟨G, hG⟩ := hFA Coh (proper hccc) (preserves hccc)
    (fun x => {q | ∃ n, q.l[n]? = some (!f x n)}) (by
      intro x p
      exact ⟨⟨p.l ++ [!f x p.l.length]⟩, List.prefix_append _ _, p.l.length, by simp⟩)
  classical
  obtain ⟨x, hx⟩ := hf fun n => decide (∃ p ∈ G, p.l[n]? = some true)
  obtain ⟨p, hp, n, hn⟩ := hG x
  have hxn := congrFun hx n
  cases hv : f x n with
  | false =>
    rw [hv] at hn hxn
    exact of_decide_eq_false hxn.symm ⟨p, hp, hn⟩
  | true =>
    rw [hv] at hn hxn
    obtain ⟨q, hq, hqn⟩ := of_decide_eq_true hxn.symm
    obtain ⟨r, -, h1, h2⟩ := G.directed p hp q hq
    have h3 := persist h1 hn
    rw [persist h2 hqn] at h3
    simp at h3

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_375084.main := by
  refine ⟨fun P _ h => ⟨OMA_Helpers.proper h, OMA_Helpers.preserves h⟩, ?_, OMA_Helpers.notCH⟩
  intro hFA P _ _ h
  exact hFA P (OMA_Helpers.proper h) (OMA_Helpers.preserves h)
