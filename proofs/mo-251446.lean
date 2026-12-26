import OMAStatements.S_mo_251446
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_251446

variable {n d : ℕ}

def key (a : Mono n d) : Lex (Fin n → ℕ) := toLex a.val

lemma lexLt_iff (a b : Mono n d) : lexLt a b ↔ key a < key b := Iff.rfl

lemma key_inj {a b : Mono n d} (h : key a = key b) : a = b := Subtype.ext h

lemma lt_raise (e : Mono n d) (i j : Fin n) (hij : i < j) (hj : 0 < e.val j) :
    lexLt e (raiseMove e i j hij hj) := by
  refine ⟨i, fun m hm => ?_, ?_⟩
  · have h1 : m ≠ i := ne_of_lt hm
    have h2 : m ≠ j := ne_of_lt (hm.trans hij)
    simp [raiseMove, h1, h2]
  · simp [raiseMove]

lemma lex_stable (L : Finset (Mono n d)) (h : IsLexSegment L) : StronglyStable L :=
  fun e he i j hij hj => h e he _ (lt_raise e i j hij hj)

instance : Finite (Mono n d) := by
  have hb : ∀ (e : Mono n d) (i : Fin n), e.val i < d + 1 := fun e i => by
    have h := Finset.single_le_sum (f := e.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := e.property
    omega
  refine Finite.of_injective (fun (e : Mono n d) (i : Fin n) => (⟨e.val i, hb e i⟩ : Fin (d+1))) ?_
  intro a b h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

lemma exists_max_compl (S : Finset (Mono n d)) (y : Mono n d) (hy : y ∉ S) :
    ∃ m, m ∉ S ∧ ∀ x, x ∉ S → key x ≤ key m := by
  classical
  haveI := Fintype.ofFinite (Mono n d)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ∉ S)) key ⟨y, by simp [hy]⟩
  exact ⟨m, by simpa using hm, fun x hx => hmax x (by simp [hx])⟩

lemma conn (L : Finset (Mono n d)) (hL : IsLexSegment L) : ∀ (k : ℕ) (S : Finset (Mono n d)),
    (S \ L).card = k → StronglyStable S → S.card = L.card → Connected S L := by
  intro k
  induction k with
  | zero =>
    intro S hk hS hc
    have hsub : S ⊆ L := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    have : S = L := Finset.eq_of_subset_of_card_le hsub hc.ge
    subst this
    exact Connected.refl _ hS
  | succ k ih =>
    intro S hk hS hc
    obtain ⟨x, hx⟩ : (S \ L).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ : (L \ S).Nonempty :=
      Finset.card_pos.mp (by rw [← Finset.card_sdiff_comm hc]; omega)
    rw [Finset.mem_sdiff] at hx hy
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S key ⟨x, hx.1⟩
    obtain ⟨p, hp, hmax⟩ := exists_max_compl S y hy.2
    have up : ∀ a b, a ∈ L → key a ≤ key b → b ∈ L := by
      intro a b ha hab
      rcases hab.eq_or_lt with h | h
      · exact key_inj h ▸ ha
      · exact hL a ha b h
    have hmL : m ∉ L := fun h => hx.2 (up m x h (hmin x hx.1))
    have hpL : p ∈ L := up y p hy.1 (hmax y hy.2)
    have hlt : key m < key p := lt_of_not_ge fun h => hmL (up p m hpL h)
    have hT : StronglyStable (insert p (S.erase m)) := by
      intro e he i j hij hj
      have hr : key e < key (raiseMove e i j hij hj) := lt_raise e i j hij hj
      have hme : key m ≤ key e := by
        rcases Finset.mem_insert.mp he with rfl | h
        · exact hlt.le
        · exact hmin e (Finset.mem_of_mem_erase h)
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
      · intro h
        rw [h] at hr
        exact absurd hr (not_lt.mpr hme)
      · rcases Finset.mem_insert.mp he with rfl | h
        · by_contra hn
          exact absurd hr (not_lt.mpr (hmax _ hn))
        · exact hS e (Finset.mem_of_mem_erase h) i j hij hj
    refine Connected.step hS hT ⟨m, hm, p, hp, rfl⟩ (ih _ ?_ hT ?_)
    · rw [Finset.insert_sdiff_of_mem _ hpL, Finset.erase_sdiff_comm,
        Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hm, hmL⟩), hk]
      rfl
    · rw [Finset.card_insert_of_notMem (fun h => hp (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hm, hc]

lemma exists_lex (S : Finset (Mono n d)) : ∀ k ≤ S.card,
    ∃ L : Finset (Mono n d), IsLexSegment L ∧ L.card = k := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, fun e he => by simp at he, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨L, hL, hc⟩ := ih (by omega)
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := L) (t := S) (by omega)
    obtain ⟨p, hp, hmax⟩ := exists_max_compl L y hy
    refine ⟨insert p L, ?_, by rw [Finset.card_insert_of_notMem hp, hc]⟩
    intro e he e' hlt
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp he with rfl | h
    · by_contra hn
      exact absurd ((lexLt_iff _ _).mp hlt) (not_lt.mpr (hmax _ hn))
    · exact hL e h e' hlt

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_251446.main := by
  refine ⟨fun L hL => OMA_Helpers.lex_stable L hL,
    fun S L hS hL hc => OMA_Helpers.conn L hL _ S rfl hS hc, fun S T hS hT hc => ?_⟩
  obtain ⟨L, hL, hLc⟩ := OMA_Helpers.exists_lex S S.card le_rfl
  exact ⟨L, hL, OMA_Helpers.conn L hL _ S rfl hS hLc.symm,
    OMA_Helpers.conn L hL _ T rfl hT (hc.symm.trans hLc.symm)⟩
