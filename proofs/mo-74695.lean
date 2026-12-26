import OMAStatements.S_mo_74695
import Mathlib

namespace OMA_Helpers
open Cardinal OMA.S_mo_74695
universe u

lemma cl_small {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) {V : Type u} (S : Set (V × Bool)) (a : Set V)
    (ha : #a < k) (h : ∀ l ∈ S, l.1 ∈ a) : #S < k := by
  have hs : S ⊆ ((fun x => (x, true)) '' a) ∪ ((fun x => (x, false)) '' a) := by
    rintro ⟨x, b⟩ hx
    have := h _ hx
    cases b
    · exact Or.inr ⟨x, this, rfl⟩
    · exact Or.inl ⟨x, this, rfl⟩
  exact (mk_le_mk_of_subset hs).trans_lt ((mk_union_le _ _).trans_lt
    (add_lt_of_lt hk (mk_image_le.trans_lt ha) (mk_image_le.trans_lt ha)))

lemma part2 (k l : Cardinal.{u}) (h : k ≤ 2 ^ l) : ∃ (V : Type u) (T : Set (Set (V × Bool))),
      #V = l ∧ (∀ c ∈ T, #c = l) ∧ SmallSat k T ∧ ¬ Sat T := by
  classical
  induction l using Cardinal.inductionOn with
  | _ V =>
  let F : (V → Bool) → Set (V × Bool) := fun f => Set.range fun x => (x, f x)
  have hF : Function.Injective F := by
    intro f g hfg
    funext x
    have : (x, f x) ∈ F g := hfg ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := this
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, hy⟩ := hy
    exact hy.symm
  refine ⟨V, Set.range F, rfl, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact mk_range_eq _ fun x y hxy => (Prod.ext_iff.1 hxy).1
  · intro T' hT' hc
    have : ∃ f, F f ∉ T' := by
      by_contra hcon
      push Not at hcon
      have h1 : #(V → Bool) ≤ #T' :=
        mk_le_of_injective (f := fun f => (⟨F f, hcon f⟩ : T'))
          fun f g hfg => hF (Subtype.ext_iff.1 hfg)
      have h2 : #(V → Bool) = 2 ^ #V := by simp
      exact absurd (h.trans (h2 ▸ h1)) (not_le.2 hc)
    obtain ⟨f, hf⟩ := this
    refine ⟨fun x => !(f x), fun c hc => ?_⟩
    obtain ⟨g, rfl⟩ := hT' hc
    have : g ≠ f := fun h => hf (h ▸ hc)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 this
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    show (!(f x)) = g x
    revert hx
    cases f x <;> cases g x <;> simp
  · rintro ⟨v, hv⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hv _ ⟨fun x => !(v x), rfl⟩
    simp at hx

lemma part1a (k : Cardinal.{u}) (hk : k.IsRegular) (H : ClauseCompact k) : TP k := by
  classical
  intro L d _ _
  let T : Set (Set (L × Bool)) := {t | ∃ c e : Set L, #c < k ∧ e ⊆ c ∧ e ∉ traces k d c ∧
    t = {l | l.1 ∈ c ∧ (l.2 = true ↔ l.1 ∉ e)}}
  have h1 : ∀ t ∈ T, #t < k := by
    rintro _ ⟨c, e, hc, -, -, rfl⟩
    exact cl_small hk.aleph0_le _ c hc fun l hl => hl.1
  have h2 : SmallSat k T := by
    intro T' hT' hc
    let a : Set L := ⋃ t ∈ T', Prod.fst '' t
    have ha : #a < k := (card_biUnion_lt_iff_forall_of_isRegular hk hc).2
      fun t ht => mk_image_le.trans_lt (h1 t (hT' ht))
    refine ⟨fun x => decide (x ∈ d a), fun t ht => ?_⟩
    obtain ⟨c, e, hc, he, hn, rfl⟩ := hT' ht
    have hca : c ⊆ a := fun x hx => Set.mem_biUnion ht
      ⟨(x, decide (x ∉ e)), ⟨hx, by simp⟩, rfl⟩
    by_contra hcon
    apply hn
    refine ⟨a, ha, hca, ?_⟩
    ext x
    by_cases hx : x ∈ c
    · by_contra hne
      apply hcon
      refine ⟨(x, decide (x ∈ d a)), ⟨hx, ?_⟩, rfl⟩
      simp only [Set.mem_inter_iff, hx, and_true] at hne
      simp only [decide_eq_true_eq]
      tauto
    · exact ⟨fun h => (hx (he h)).elim, fun h => (hx h.2).elim⟩
  obtain ⟨v, hv⟩ := H L T h1 h2
  refine ⟨{x | v x = true}, fun c hc => ?_⟩
  by_contra hn
  obtain ⟨l, ⟨hl1, hl2⟩, hl⟩ := hv _ ⟨c, _, hc, Set.inter_subset_right, hn, rfl⟩
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hl1, and_true, hl] at hl2
  tauto

lemma part1b (k : Cardinal.{u}) (hk : k.IsRegular) (hs : ∀ l < k, (2 : Cardinal.{u}) ^ l < k)
    (H : TP k) : ClauseCompact k := by
  classical
  intro V T hT hS
  have h1 : ∀ a : Set V, #a < k → ∃ v : V → Bool, ∀ c ∈ T, Prod.fst '' c ⊆ a → Holds v c := by
    intro a ha
    have : #({c | c ∈ T ∧ Prod.fst '' c ⊆ a} : Set (Set (V × Bool))) < k := by
      have hsub : {c | c ∈ T ∧ Prod.fst '' c ⊆ a} ⊆ 𝒫 {l : V × Bool | l.1 ∈ a} :=
        fun c hc l hl => hc.2 ⟨l, hl, rfl⟩
      refine (mk_le_mk_of_subset hsub).trans_lt ?_
      rw [mk_powerset]
      exact hs _ (cl_small hk.aleph0_le _ a ha fun l hl => hl)
    obtain ⟨v, hv⟩ := hS _ (fun c hc => hc.1) this
    exact ⟨v, fun c hc hca => hv c ⟨hc, hca⟩⟩
  choose! v hv using h1
  obtain ⟨b, hb⟩ := H V (fun a => {x | x ∈ a ∧ v a x = true}) (fun a _ x hx => hx.1)
    ⟨{c | #c < k}, ⟨fun c hc => hc, fun a ha => ⟨a, ha, subset_rfl⟩, fun S hS _ _ hc => by
      show #(⋃₀ S : Set V) < k
      rw [Set.sUnion_eq_biUnion]
      exact (card_biUnion_lt_iff_forall_of_isRegular hk hc).2 fun t ht => hS ht⟩,
     fun c hc => by
      have hsub : traces k (fun a => {x | x ∈ a ∧ v a x = true}) c ⊆ 𝒫 c := by
        rintro _ ⟨a, _, _, rfl⟩
        exact Set.inter_subset_right
      refine (mk_le_mk_of_subset hsub).trans_lt ?_
      rw [mk_powerset]
      exact hs _ hc⟩
  refine ⟨fun x => decide (x ∈ b), fun c hc => ?_⟩
  obtain ⟨a, ha, hca, he⟩ := hb (Prod.fst '' c) (mk_image_le.trans_lt (hT c hc))
  obtain ⟨l, hl, hvl⟩ := hv a ha c hc hca
  refine ⟨l, hl, ?_⟩
  have hlc : l.1 ∈ Prod.fst '' c := ⟨l, hl, rfl⟩
  have := Set.ext_iff.1 he l.1
  simp only [Set.mem_inter_iff, hlc, and_true, Set.mem_setOf_eq, hca hlc, true_and, hvl] at this
  show decide (l.1 ∈ b) = l.2
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact this

lemma part3a (P : Type u) [PartialOrder P] (DD : Set (Set P)) :
    Sat (genTheory P DD) ↔ ∃ G, IsFilt G ∧ ∀ D ∈ DD, (G ∩ D).Nonempty := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨{p | v p = true}, ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨l, hl, h⟩ := hv _ (Or.inl (Or.inl (Or.inl rfl)))
      exact ⟨l.1, h.trans hl⟩
    · intro p hp q hpq
      obtain ⟨l, hl, h⟩ := hv _ (Or.inl (Or.inl (Or.inr ⟨p, q, hpq, rfl⟩)))
      simp only [Set.mem_setOf_eq] at hp ⊢
      rcases hl with rfl | rfl
      · simp [hp] at h
      · exact h
    · intro p hp q hq
      obtain ⟨l, hl, h⟩ := hv _ (Or.inl (Or.inr ⟨p, q, rfl⟩))
      simp only [Set.mem_setOf_eq] at hp hq
      rcases hl with (rfl | rfl) | ⟨h1, h2, h3⟩
      · simp [hp] at h
      · simp [hq] at h
      · exact ⟨l.1, h.trans h3, h1, h2⟩
    · intro D hD
      obtain ⟨l, hl, h⟩ := hv _ (Or.inr ⟨D, hD, rfl⟩)
      exact ⟨l.1, h.trans hl.2, hl.1⟩
  · rintro ⟨G, ⟨⟨g, hg⟩, hup, hdir⟩, hD⟩
    refine ⟨fun p => decide (p ∈ G), ?_⟩
    rintro c (((rfl | ⟨p, q, hpq, rfl⟩) | ⟨p, q, rfl⟩) | ⟨D, hDD, rfl⟩)
    · exact ⟨(g, true), rfl, by simpa using hg⟩
    · by_cases hp : p ∈ G
      · exact ⟨(q, true), Or.inr rfl, by simpa using hup p hp q hpq⟩
      · exact ⟨(p, false), Or.inl rfl, by simpa using hp⟩
    · by_cases hp : p ∈ G
      · by_cases hq : q ∈ G
        · obtain ⟨r, hr, h1, h2⟩ := hdir p hp q hq
          exact ⟨(r, true), Or.inr ⟨h1, h2, rfl⟩, by simpa using hr⟩
        · exact ⟨(q, false), Or.inl (Or.inr rfl), by simpa using hq⟩
      · exact ⟨(p, false), Or.inl (Or.inl rfl), by simpa using hp⟩
    · obtain ⟨x, hx, hxD⟩ := hD D hDD
      exact ⟨(x, true), ⟨hxD, rfl⟩, by simpa using hx⟩

lemma part3b (P : Type u) [PartialOrder P] (hA : Atomless P) :
    ¬ Sat (genTheory P {D | IsDense D}) := by
  rw [part3a]
  rintro ⟨G, ⟨_, _, hdir⟩, hD⟩
  obtain ⟨x, hx, hx'⟩ := hD Gᶜ (by
    intro p
    obtain ⟨q, r, hq, hr, hn⟩ := hA p
    by_cases h : q ∈ G
    · refine ⟨r, fun h' => hn ?_, hr⟩
      obtain ⟨s, _, h1, h2⟩ := hdir q h r h'
      exact ⟨s, h1, h2⟩
    · exact ⟨q, h, hq⟩)
  exact hx' hx

lemma part3c (P : Type u) [PartialOrder P] (k : Cardinal.{u}) (hFA : FA k P) :
    SmallSat k (genTheory P {D | IsDense D}) := by
  intro T' hT' hc
  let DD : Set (Set P) := {D | IsDense D ∧ {l : P × Bool | l.1 ∈ D ∧ l.2 = true} ∈ T'}
  have hDD : #DD < k := by
    refine lt_of_le_of_lt (mk_le_of_injective
      (f := fun D : DD => (⟨_, D.2.2⟩ : T')) ?_) hc
    intro D E h
    apply Subtype.ext
    ext x
    have := Set.ext_iff.1 (Subtype.ext_iff.1 h) (x, true)
    simpa using this
  obtain ⟨v, hv⟩ := (part3a P DD).2 (hFA DD (fun D hD => hD.1) hDD)
  refine ⟨v, fun c hc => hv c ?_⟩
  rcases hT' hc with h | ⟨D, hD, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨D, ⟨hD, hc⟩, rfl⟩

lemma part4 (P : Type u) [PartialOrder P] : ∃ (Q : Type u) (_ : PartialOrder Q) (i : P ↪o Q)
      (E : Set P → Set Q) (G : Set Q), IsFilt G ∧ ∀ D, i ⁻¹' (E D) = D ∧ (G ∩ E D).Nonempty := by
  refine ⟨WithBot P, inferInstance, WithBot.coeOrderHom, fun D => insert ⊥ ((↑) '' D), Set.univ,
    ⟨⟨⊥, trivial⟩, fun _ _ _ _ => trivial, fun _ _ _ _ => ⟨⊥, trivial, bot_le, bot_le⟩⟩,
    fun D => ⟨?_, ⊥, trivial, Or.inl rfl⟩⟩
  ext x
  simp [WithBot.coeOrderHom]

end OMA_Helpers

open Cardinal OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_74695.main := by
  refine ⟨fun k hk => ⟨fun H => ⟨fun l hl => ?_, part1a k hk H⟩, fun H => part1b k hk H.1 H.2⟩,
    part2, fun P _ => ⟨part3a P, part3b P, fun k hk hFA => ⟨part3c P k hFA, fun hA hP H => ?_⟩⟩,
    fun P _ => part4 P⟩
  · by_contra hn
    obtain ⟨V, T, -, hT, hS, hns⟩ := part2 k l (not_lt.1 hn)
    exact hns (H V T (fun c hc => (hT c hc).trans_lt hl) hS)
  · exact part3b P hA (H P _ (fun c _ => cl_small hk c Set.univ (by simpa using hP)
      fun _ _ => trivial) (part3c P k hFA))
