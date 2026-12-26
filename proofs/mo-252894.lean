import OMAStatements.S_mo_252894
import Mathlib

namespace OMA_Helpers
open Ordinal OMA.S_mo_252894

variable {L : System} {x : ℕ → ℕ} {W : Type} [LinearOrder W]

theorem ordOf_lt [WellFoundedLT W] {a b : W} : ordOf a < ordOf b ↔ a < b :=
  typein_lt_typein (fun u v : W => u < v)

theorem inTree_one (a : W) : InTree L x [(0, a)] := by
  refine ⟨by simp, ?_⟩
  intro i j hi hj
  have h1 : i = 0 := by simpa using hi
  have h2 : j = 0 := by simpa using hj
  subst h1; subst h2
  simpa using L.irrefl [x 0] [0] rfl 0 (by simp)

theorem inTree_nil : InTree L x ([] : List (ℕ × W)) :=
  ⟨by simp, fun i j hi => by simp at hi⟩

theorem last_lt {l : List (ℕ × W)} {p q : ℕ × W} (h : InTree L x (q :: l ++ [p])) :
    p.2 < q.2 := by
  have := (h.2 (l.length + 1) 0 (by simp) (by simp)).2
    (L.top _ _ (by simp) _ (by simp) (by simp))
  simpa using this

theorem ext_step [WellFoundedLT W] {c d : Ordinal.{0}} (hdc : d < c) (l : List (ℕ × W))
    (hl : l ≠ []) (hT : InTree L x l)
    (h1 : ∀ i (hi : i < l.length), ω ^ c ≤ ordOf l[i].2)
    (h2 : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i].2 < l[j].2 →
      ordOf l[i].2 + ω ^ c ≤ ordOf l[j].2) :
    ∃ p, InTree L x (l ++ [p]) ∧
    (∀ i (hi : i < (l ++ [p]).length), ω ^ d ≤ ordOf (l ++ [p])[i].2) ∧
    (∀ i j (hi : i < (l ++ [p]).length) (hj : j < (l ++ [p]).length),
      (l ++ [p])[i].2 < (l ++ [p])[j].2 →
      ordOf (l ++ [p])[i].2 + ω ^ d ≤ ordOf (l ++ [p])[j].2) := by
  have hk : 0 < l.length := List.length_pos_iff.2 hl
  obtain ⟨R, hR⟩ : ∃ R, R = L.lt ((List.range (l.length + 1)).map x) (l.map Prod.fst ++ [0]) :=
    ⟨_, rfl⟩
  have hlen : ((List.range (l.length + 1)).map x).length = (l.map Prod.fst ++ [0]).length := by
    simp
  have hsl : ((List.range (l.length + 1)).map x).length = l.length + 1 := by simp
  have hirr : ∀ i < l.length + 1, ¬ R i i := by
    rw [hR]; intro i hi; exact L.irrefl _ _ hlen i (by omega)
  have htr : ∀ i < l.length + 1, ∀ j < l.length + 1, ∀ k < l.length + 1,
      R i j → R j k → R i k := by
    rw [hR]; intro i hi j hj k hk'
    exact L.trans _ _ hlen i (by omega) j (by omega) k (by omega)
  have htot : ∀ i < l.length + 1, ∀ j < l.length + 1, i ≠ j → R i j ∨ R j i := by
    rw [hR]; intro i hi j hj
    exact L.total _ _ hlen i (by omega) j (by omega)
  have htop : R l.length 0 := by
    rw [hR]; exact L.top _ _ hlen _ (by omega) (by omega)
  have hold : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i].2 < l[j].2 ↔ R i j := by
    intro i j hi hj
    rw [hT.2 i j hi hj, hR]
    refine L.coherent _ _ _ _ (by simp) hlen ?_ (List.prefix_append _ _) i (by simpa) j (by simpa)
    rw [List.range_succ, List.map_append]
    exact List.prefix_append _ _
  have hdc' : (ω : Ordinal.{0}) ^ d < ω ^ c := (opow_lt_opow_iff_right one_lt_omega0).2 hdc
  have hdd : (ω : Ordinal.{0}) ^ d + ω ^ d ≤ ω ^ c :=
    (isPrincipal_add_omega0_opow c hdc' hdc').le
  have hd0 : (0 : Ordinal.{0}) < ω ^ d := opow_pos _ omega0_pos
  obtain ⟨β, hβ1, hβ2⟩ : ∃ β : Ordinal.{0},
      (∀ i (hi : i < l.length), R i l.length → ordOf l[i].2 ≤ β) ∧
      (∀ j (hj : j < l.length), R l.length j → β + ω ^ c ≤ ordOf l[j].2) := by
    by_cases hne : ({i : Fin l.length | R i l.length} : Set (Fin l.length)).Nonempty
    · obtain ⟨i0, hi0, hm⟩ := Set.exists_max_image _ (fun i : Fin l.length => ordOf l[i].2)
        (Set.toFinite _) hne
      refine ⟨ordOf l[i0].2, fun i hi h => hm ⟨i, hi⟩ h, fun j hj h => ?_⟩
      have hi1 := i0.2
      exact h2 i0 j i0.2 hj ((hold _ _ _ _).2
        (htr _ (by omega) l.length (by omega) _ (by omega) hi0 h))
    · refine ⟨0, fun i hi h => (hne ⟨⟨i, hi⟩, h⟩).elim, fun j hj _ => ?_⟩
      rw [zero_add]; exact h1 j hj
  have hγ : β + ω ^ d < β + ω ^ c := by gcongr
  obtain ⟨b, hb⟩ : ∃ b : W, ordOf b = β + ω ^ d :=
    typein_surj (fun u v : W => u < v)
      ((hγ.trans_le (hβ2 0 hk htop)).trans (typein_lt_type _ _))
  have hbR : ∀ i (hi : i < l.length), l[i].2 < b ↔ R i l.length := by
    intro i hi
    constructor
    · intro h
      rcases htot i (by omega) l.length (by omega) (by omega) with h' | h'
      · exact h'
      · have := hβ2 i hi h'
        rw [← ordOf_lt, hb] at h
        exact absurd (h.trans hγ) this.not_gt
    · intro h
      rw [← ordOf_lt, hb]
      exact (hβ1 i hi h).trans_lt (lt_add_of_pos_right _ hd0)
  have hRb : ∀ i (hi : i < l.length), b < l[i].2 ↔ R l.length i := by
    intro i hi
    constructor
    · intro h
      rcases htot i (by omega) l.length (by omega) (by omega) with h' | h'
      · exact absurd ((hbR i hi).2 h') h.not_gt
      · exact h'
    · intro h
      rw [← ordOf_lt, hb]
      exact hγ.trans_le (hβ2 i hi h)
  refine ⟨(0, b), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    apply hT.1 p
    rwa [List.head?_append_of_ne_nil _ hl] at hp
  · have e1 : (List.range (l ++ [(0, b)]).length).map x = (List.range (l.length + 1)).map x := by
      simp
    have e2 : (l ++ [(0, b)]).map Prod.fst = l.map Prod.fst ++ [0] := by simp
    rw [e1, e2, ← hR]
    intro i j hi hj
    simp only [List.length_append, List.length_singleton] at hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · simpa [List.getElem_append_left, hi', hj'] using hold i j hi' hj'
    · simpa [List.getElem_append_left, hi'] using hbR i hi'
    · simpa [List.getElem_append_left, hj'] using hRb j hj'
    · simpa using hirr _ hi
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · simpa [List.getElem_append_left, hi'] using hdc'.le.trans (h1 i hi')
    · simp [hb]
  · intro i j hi hj
    simp only [List.length_append, List.length_singleton] at hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · simp only [List.getElem_append_left, hi', hj']
      intro h
      exact le_trans (by gcongr) (h2 i j hi' hj' h)
    · simp only [List.getElem_append_left, hi', List.getElem_concat_length]
      intro h
      rw [hb]
      have := hβ1 i hi' ((hbR i hi').1 h)
      gcongr
    · simp only [List.getElem_append_left, hj', List.getElem_concat_length]
      intro h
      rw [hb, add_assoc]
      exact le_trans (by gcongr) (hβ2 j hj' ((hRb j hj').1 h))
    · simp

theorem lower [WellFoundedLT W] (c : Ordinal.{0}) : ∀ (l : List (ℕ × W))
    (h : Acc (Child L x W) l) (_ : l ≠ []) (_ : InTree L x l)
    (_ : ∀ i (hi : i < l.length), ω ^ c ≤ ordOf l[i].2)
    (_ : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i].2 < l[j].2 →
      ordOf l[i].2 + ω ^ c ≤ ordOf l[j].2), c ≤ h.rank := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro l h hl hT h1 h2
    refine le_of_forall_lt fun d hd => ?_
    obtain ⟨p, hp, h3, h4⟩ := ext_step hd l hl hT h1 h2
    have hc : Child L x W (l ++ [p]) l := ⟨hT, hp, p, rfl⟩
    exact (ih d hd _ (h.inv hc) (by simp) hp h3 h4).trans_lt (h.rank_lt_of_rel hc)

theorem lower_one [WellFoundedLT W] (a : W) (h : Acc (Child L x W) [(0, a)])
    (c : Ordinal.{0}) (hc : ω ^ c ≤ ordOf a) : c ≤ h.rank := by
  refine lower c _ h (by simp) (inTree_one a) ?_ ?_
  · intro i hi
    have h1 : i = 0 := by simpa using hi
    subst h1
    simpa using hc
  · intro i j hi hj
    have h1 : i = 0 := by simpa using hi
    have h2 : j = 0 := by simpa using hj
    subst h1; subst h2
    simp

open Cardinal in
theorem upper [WellFoundedLT W] (a : W) (l : List (ℕ × W)) (h : Acc (Child L x W) l) :
    ∀ m, l = (0, a) :: m → h.rank < (Order.succ (max ℵ₀ (ordOf a).card)).ord := by
  have hκ : ℵ₀ ≤ max ℵ₀ (ordOf a).card := le_max_left _ _
  have hreg := isRegular_succ hκ
  have hI : #(Set.Iic a) ≤ max ℵ₀ (ordOf a).card := by
    have hio : #(Set.Iio a) ≤ max ℵ₀ (ordOf a).card := le_max_right ℵ₀ (ordOf a).card
    rw [← Set.Iio_insert]
    refine (mk_insert_le).trans ?_
    exact (add_le_add hio (one_le_aleph0.trans hκ)).trans (add_eq_self hκ).le
  induction h with
  | intro l hacc ih =>
    intro m hm
    rw [Acc.rank_eq]
    have hf : ∀ b : {b // Child L x W b l}, ∃ p : ℕ × Set.Iic a, b.1 = l ++ [(p.1, p.2.1)] := by
      rintro ⟨b, -, hb, p, rfl⟩
      subst hm
      exact ⟨(p.1, ⟨p.2, (last_lt hb).le⟩), rfl⟩
    choose f hf using hf
    have hinj : Function.Injective f := fun b b' e => Subtype.ext (by rw [hf, hf, e])
    refine Ordinal.iSup_lt_of_lt_cof ?_ ?_
    · rw [hreg.cof_ord, Order.lt_succ_iff]
      refine (mk_le_of_injective hinj).trans ?_
      rw [mk_prod]
      simp only [Cardinal.lift_id, mk_nat]
      exact (mul_le_mul' hκ hI).trans (mul_eq_self hκ).le
    · rintro ⟨b, hb⟩
      refine (isSuccLimit_ord hreg.1).succ_lt ?_
      obtain ⟨p, hp⟩ := hb.2.2
      exact ih b hb (m ++ [p]) (by rw [hp, hm]; rfl)

theorem upper_card [WellFoundedLT W] (a : W) (h : Acc (Child L x W) [(0, a)]) :
    h.rank.card ≤ max Cardinal.aleph0 (ordOf a).card :=
  Order.lt_succ_iff.1 (Cardinal.lt_ord.1 (upper a _ h [] rfl))

theorem opow_lt {c : Ordinal.{0}} (hc : c < ω_ 1) : ω ^ c < ω_ 1 := by
  rw [Cardinal.lt_omega_iff_card_lt] at hc ⊢
  refine (card_opow_le _ _).trans_lt ?_
  rw [card_omega0]
  exact max_lt Cardinal.aleph0_lt_aleph_one (max_lt Cardinal.aleph0_lt_aleph_one hc)

theorem opow_le : (ω : Ordinal.{0}) ^ (ω_ 1 : Ordinal.{0}) ≤ ω_ 1 := by
  rw [opow_le_of_isSuccLimit omega0_ne_zero (Cardinal.isSuccLimit_omega 1)]
  exact fun c hc => (opow_lt hc).le

theorem inTree_map {W' : Type} [LinearOrder W'] {A : Set W} {g : W → W'}
    (hg : ∀ a ∈ A, ∀ b ∈ A, (g a < g b ↔ a < b)) {l : List (ℕ × W)}
    (hA : ∀ p ∈ l, p.2 ∈ A) (h : InTree L x l) :
    InTree L x (l.map fun p => (p.1, g p.2)) := by
  constructor
  · intro p hp
    cases l with
    | nil => simp at hp
    | cons q l =>
      have := h.1 q (by simp)
      simp at hp
      rw [← hp]; exact this
  · intro i j hi hj
    have hi' : i < l.length := by simpa using hi
    have hj' : j < l.length := by simpa using hj
    have := h.2 i j hi' hj'
    rw [← hg _ (hA _ (List.getElem_mem hi')) _ (hA _ (List.getElem_mem hj'))] at this
    simpa [Function.comp_def] using this

theorem transfer [WellFoundedLT W] {W' : Type} [LinearOrder W'] [WellFoundedLT W']
    (h1 : ω_ 1 ≤ type (fun u v : W' => u < v)) (h : WellFounded (Child L x W')) :
    WellFounded (Child L x W) := by
  rw [wellFounded_iff_isEmpty_descending_chain] at h ⊢
  refine ⟨fun ⟨f, hf⟩ => not_isEmpty_iff.2 ?_ h⟩
  let A : Set W := ⋃ n, {w | w ∈ (f n).map Prod.snd}
  have hAc : A.Countable := Set.countable_iUnion fun n => (List.finite_toSet _).countable
  have hlt : type (fun u v : A => u < v) ≤ type (fun u v : W' => u < v) := by
    refine le_trans (le_of_lt ?_) h1
    rw [Cardinal.lt_omega_iff_card_lt, card_type]
    exact (Cardinal.mk_le_aleph0_iff.2 hAc.to_subtype).trans_lt Cardinal.aleph0_lt_aleph_one
  obtain ⟨e⟩ := type_le_iff'.1 hlt
  have : Nonempty W' := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [type_eq_zero_of_empty] at h1
    exact absurd h1 (omega_pos 1).not_ge
  classical
  let g : W → W' := fun w => if hw : w ∈ A then e ⟨w, hw⟩ else Classical.arbitrary W'
  have hg : ∀ a ∈ A, ∀ b ∈ A, (g a < g b ↔ a < b) := by
    intro a ha b hb
    simp only [g, dif_pos ha, dif_pos hb]
    exact e.map_rel_iff
  have hA : ∀ n, ∀ p ∈ f n, p.2 ∈ A := fun n p hp =>
    Set.mem_iUnion.2 ⟨n, List.mem_map_of_mem hp⟩
  refine ⟨⟨fun n => (f n).map fun p => (p.1, g p.2), fun n => ?_⟩⟩
  obtain ⟨a, b, p, hp⟩ := hf n
  exact ⟨inTree_map hg (hA n) a, inTree_map hg (hA (n + 1)) b, (p.1, g p.2), by simp [hp]⟩

end OMA_Helpers

open Ordinal OMA.S_mo_252894 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_252894.main := by
  intro L x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W W' _ _ _ _ h1 h
    exact transfer h1 h
  · intro W _ _ hW h
    apply le_antisymm
    · rw [Acc.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨b, hb⟩
      obtain ⟨-, hT, ⟨t, a⟩, rfl⟩ := id hb
      have ht : t = 0 := hT.1 (t, a) (by simp)
      subst ht
      refine Order.succ_le_of_lt ?_
      have ha : ordOf a < ω_ 1 := hW ▸ typein_lt_type (fun u v : W => u < v) a
      rw [Cardinal.lt_omega_iff_card_lt] at ha ⊢
      exact (upper_card a _).trans_lt (max_lt Cardinal.aleph0_lt_aleph_one ha)
    · refine le_of_forall_lt fun c hc => ?_
      obtain ⟨a, ha⟩ := typein_surj (fun u v : W => u < v) (hW.symm ▸ opow_lt hc)
      have hch : Child L x W [(0, a)] [] := ⟨inTree_nil, inTree_one a, (0, a), rfl⟩
      exact (lower_one a (h.apply _) c (le_of_eq ha.symm)).trans_lt
        ((h.apply []).rank_lt_of_rel hch)
  · intro W _ _ a h
    exact ⟨upper_card a _, fun c hc => lower_one a _ c hc⟩
  · intro W _ _ a h ha
    refine ⟨lower_one a _ _ (ha ▸ opow_le), ?_⟩
    rw [Cardinal.lt_omega_iff_card_lt]
    refine (upper_card a _).trans_lt ?_
    rw [ha, card_omega]
    exact max_lt (Cardinal.aleph0_lt_aleph_one.trans (Cardinal.aleph_lt_aleph.2 one_lt_two))
      (Cardinal.aleph_lt_aleph.2 one_lt_two)
