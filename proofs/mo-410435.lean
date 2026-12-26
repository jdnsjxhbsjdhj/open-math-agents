import OMAStatements.S_mo_410435
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_410435

lemma cauchy (A : Type) [AddCommGroup A] [Fintype A] (p : ℕ) (hp : Nat.Prime p) :
    (∃ x : A, x ≠ 0 ∧ p • x = 0) ↔ p ∣ Fintype.card A := by
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨x, hx, h⟩
    rw [← addOrderOf_eq_prime h hx]
    exact addOrderOf_dvd_card
  · intro h
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p h
    refine ⟨x, ?_, ?_⟩
    · rintro rfl
      rw [addOrderOf_zero] at hx
      exact hp.one_lt.ne hx
    · rw [← hx]
      exact addOrderOf_nsmul_eq_zero x

lemma zmod (m : ℕ) (hm : 0 < m) (p : ℕ) (hp : Nat.Prime p) :
    (∃ x : ZMod m, x ≠ 0 ∧ p • x = 0) ↔ p ∣ m := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have h := cauchy (ZMod m) p hp
  rwa [ZMod.card] at h

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_410435.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ p
    exact and_congr_right fun hp => OMA_Helpers.cauchy A p hp
  · intro A B _ _
    ext p
    constructor
    · rintro ⟨hp, ⟨a, b⟩, hne, h⟩
      have h1 : p • a = 0 := congrArg Prod.fst h
      have h2 : p • b = 0 := congrArg Prod.snd h
      by_cases ha : a = 0
      · refine Or.inr ⟨hp, b, ?_, h2⟩
        rintro rfl
        exact hne (by rw [ha]; rfl)
      · exact Or.inl ⟨hp, a, ha, h1⟩
    · rintro (⟨hp, a, ha, h⟩ | ⟨hp, b, hb, h⟩)
      · exact ⟨hp, (a, 0), fun e => ha (congrArg Prod.fst e), Prod.ext h (smul_zero p)⟩
      · exact ⟨hp, (0, b), fun e => hb (congrArg Prod.snd e), Prod.ext (smul_zero p) h⟩
  · rintro A B _ _ f hf p ⟨hp, x, hx, h⟩
    refine ⟨hp, f x, fun e => hx (hf (e.trans (map_zero f).symm)), ?_⟩
    rw [← map_nsmul, h, map_zero]
  · ext p
    refine ⟨fun h => h.1, fun hp => ⟨hp, (Set.Ici_infinite p).mono fun d hd => ?_⟩⟩
    exact (OMA_Helpers.zmod _ (Nat.factorial_pos d) p hp).2 ((Nat.Prime.dvd_factorial hp).2 hd)
  · intro m hm
    ext p
    constructor
    · rintro ⟨hp, h⟩
      obtain ⟨d, hd⟩ := h.nonempty
      exact ⟨hp, (OMA_Helpers.zmod m hm p hp).1 hd⟩
    · rintro ⟨hp, h⟩
      refine ⟨hp, Set.infinite_univ.mono fun d _ => ?_⟩
      exact (OMA_Helpers.zmod m hm p hp).2 h
