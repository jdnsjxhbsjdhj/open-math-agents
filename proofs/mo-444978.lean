import OMAStatements.S_mo_444978
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_444978

universe u
variable {M : Type u} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] {E : M → M}

lemma succ_le (h : IOpenExp M E) {a b : M} (hab : a < b) : a + 1 ≤ b := by
  obtain ⟨c, rfl⟩ := h.sub a b hab.le
  have hc : 0 < c := pos_of_lt_add_right hab
  have := h.discrete c hc
  gcongr

lemma lt_of_lt_succ (h : IOpenExp M E) {a b : M} (hab : a < b + 1) : a ≤ b := by
  by_contra hc
  exact absurd (succ_le h (not_le.1 hc)) (not_le.2 hab)

lemma E_add (h : IOpenExp M E) (a b : M) : E (a + b) = E a * E b := by
  refine h.induction (fun x => E (a + x) = E a * E x)
    (.eq (.exp (.add (.param a) .var)) (.mul (.param (E a)) (.exp .var))) ?_ ?_ b
  · simp [h.exp_zero]
  · intro x hx
    change E (a + (x + 1)) = E a * E (x + 1)
    have hx' : E (a + x) = E a * E x := hx
    rw [← add_assoc, h.exp_succ, h.exp_succ, hx']
    ring

lemma lt_E (h : IOpenExp M E) (a : M) : a < E a := by
  refine not_le.1 (h.induction (fun x => ¬ (E x ≤ x)) (.not (.le (.exp .var) .var)) ?_ ?_ a)
  · simp [h.exp_zero]
  · intro x hx
    have hx' : x < E x := not_le.1 hx
    refine not_le.2 ?_
    rw [h.exp_succ, two_mul]
    exact lt_of_le_of_lt (succ_le h hx') (lt_add_of_pos_left _ (lt_of_le_of_lt (h.nonneg x) hx'))

lemma E_pos (h : IOpenExp M E) (a : M) : 0 < E a := lt_of_le_of_lt (h.nonneg a) (lt_E h a)

lemma E_mono (h : IOpenExp M E) {a b : M} (hab : a ≤ b) : E a ≤ E b := by
  obtain ⟨c, rfl⟩ := h.sub a b hab
  rw [E_add h]
  exact le_mul_of_one_le_right (E_pos h a).le (h.discrete _ (E_pos h c))

lemma len_ex (h : IOpenExp M E) (a : M) (ha : 0 < a) : ∃ l, E l ≤ a ∧ a < E (l + 1) := by
  by_contra hc
  push Not at hc
  have := h.induction (fun x => E x ≤ a) (.le (.exp .var) (.param a))
    (by rw [h.exp_zero]; exact h.discrete a ha) hc a
  exact absurd (lt_E h a) (not_lt.2 this)

lemma len_le (h : IOpenExp M E) {a l m : M} (h1 : E l ≤ a) (h2 : a < E (m + 1)) : l ≤ m := by
  by_contra hc
  exact absurd (lt_of_le_of_lt ((E_mono h (succ_le h (not_le.1 hc))).trans h1) h2) (lt_irrefl _)

lemma div_ex (h : IOpenExp M E) (a n : M) (hn : 0 < n) : ∃ q r, a = q * n + r ∧ r < n := by
  have : ∃ q, q * n ≤ a ∧ a < (q + 1) * n := by
    by_contra hc
    push Not at hc
    have h1 := h.induction (fun x => x * n ≤ a) (.le (.mul .var (.param n)) (.param a))
      (by simpa using h.nonneg a) hc (a + 1)
    have h2 : a + 1 ≤ (a + 1) * n :=
      le_mul_of_one_le_right (h.nonneg _) (h.discrete n hn)
    exact absurd (h2.trans h1) (not_le.2 (lt_add_one a))
  obtain ⟨q, h1, h2⟩ := this
  obtain ⟨r, rfl⟩ := h.sub _ _ h1
  refine ⟨q, r, rfl, ?_⟩
  rw [add_mul, one_mul] at h2
  exact lt_of_add_lt_add_left h2

lemma div_le (h : IOpenExp M E) {n a r c s : M} (hr : r < n)
    (he : a * n + r = c * n + s) : c ≤ a := by
  by_contra hc
  have h1 := succ_le h (not_le.1 hc)
  have h2 : (a + 1) * n ≤ c * n := mul_le_mul_of_nonneg_right h1 (h.nonneg n)
  have h3 : a * n + r < (a + 1) * n := by
    rw [add_mul, one_mul]; exact add_lt_add_right hr _
  have h4 : c * n ≤ c * n + s := le_add_of_nonneg_right (h.nonneg s)
  exact absurd (h3.trans_le (h2.trans h4)) (by rw [he]; exact lt_irrefl _)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_444978.main := by
  intro M _ _ _ E h
  refine ⟨E_add h, lt_E h, ?_⟩
  have hl : ∀ a : M, ∃ l, 0 < a → E l ≤ a ∧ a < E (l + 1) := fun a => by
    by_cases ha : 0 < a
    · obtain ⟨l, hl⟩ := len_ex h a ha
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose len hlen using hl
  have hr : ∀ b : M, ∃ r, 0 < b → b = E (len b) + r ∧ r < E (len b) := fun b => by
    by_cases hb : 0 < b
    · obtain ⟨r, hr⟩ := h.sub _ _ (hlen b hb).1
      refine ⟨r, fun _ => ⟨hr.symm, ?_⟩⟩
      have := (hlen b hb).2
      rw [← hr, h.exp_succ, two_mul, hr] at this
      nth_rewrite 1 [← hr] at this
      exact lt_of_add_lt_add_left this
    · exact ⟨0, fun h => absurd h hb⟩
  choose res hres using hr
  have len_eq : ∀ a l, E l ≤ a → a < E (l + 1) → len a = l := fun a l h1 h2 => by
    have ha := lt_of_lt_of_le (E_pos h l) h1
    exact le_antisymm (len_le h (hlen a ha).1 h2) (len_le h h1 (hlen a ha).2)
  obtain ⟨cat, hcat⟩ : ∃ cat : M → M → M, ∀ a b, cat a b = a * E (len b) + res b :=
    ⟨fun a b => a * E (len b) + res b, fun _ _ => rfl⟩
  have cpos : ∀ a b, 0 < a → 0 < cat a b := fun a b ha => by
    rw [hcat]
    exact add_pos_of_pos_of_nonneg (mul_pos ha (E_pos h _)) (h.nonneg _)
  have ceq : ∀ a b, 0 < b → cat a b + E (len b) = a * E (len b) + b := fun a b hb => by
    rw [hcat]
    nth_rewrite 5 [(hres b hb).1]
    ring
  have clen : ∀ a b, 0 < a → 0 < b → len (cat a b) = len a + len b := fun a b ha hb => by
    apply len_eq
    · rw [E_add h, hcat]
      exact (mul_le_mul_of_nonneg_right (hlen a ha).1 (h.nonneg _)).trans
        (le_add_of_nonneg_right (h.nonneg _))
    · have e : len a + len b + 1 = (len a + 1) + len b := by ring
      rw [e, E_add h, hcat]
      refine lt_of_lt_of_le ?_
        (mul_le_mul_of_nonneg_right (succ_le h (hlen a ha).2) (h.nonneg _))
      rw [add_mul, one_mul]
      exact add_lt_add_right (hres b hb).2 _
  have E1 : E 1 = 2 := by
    have := h.exp_succ 0
    rwa [zero_add, h.exp_zero, mul_one] at this
  have E2 : E (1 + 1) = 4 := by rw [h.exp_succ, E1]; norm_num
  have len1 : len 1 = 0 := len_eq 1 0 (by rw [h.exp_zero]) (by rw [zero_add, E1]; norm_num)
  have len0 : ∀ a, 0 < a → len a = 0 → a = 1 := fun a ha h0 => by
    have := (hlen a ha).2
    rw [h0, zero_add, E1, ← one_add_one_eq_two] at this
    exact le_antisymm (lt_of_lt_succ h this) (h.discrete a ha)
  have assoc : ∀ a b c, 0 < a → 0 < b → 0 < c → cat (cat a b) c = cat a (cat b c) := by
    intro a b c ha hb hc
    have h1 := ceq (cat a b) c hc
    have h2 := ceq a b hb
    have h3 := ceq a (cat b c) (cpos b c hb)
    have h4 := ceq b c hc
    rw [clen b c hb hc, E_add h] at h3
    generalize cat (cat a b) c = X at *
    generalize cat a (cat b c) = Y at *
    generalize cat a b = U at *
    generalize cat b c = V at *
    generalize E (len b) = L at *
    generalize E (len c) = N at *
    apply add_right_cancel (b := N + L * N)
    calc X + (N + L * N) = (X + N) + L * N := by ring
      _ = (U + L) * N + c := by rw [h1]; ring
      _ = a * (L * N) + (b * N + c) := by rw [h2]; ring
      _ = (a * (L * N) + V) + N := by rw [← h4]; ring
      _ = Y + (N + L * N) := by rw [← h3]; ring
  have inj : ∀ a b c d, 0 < b → 0 < d → len b = len d → cat a b = cat c d → a = c ∧ b = d := by
    intro a b c d hb hd hl he
    rw [hcat, hcat, hl] at he
    have hb' := hres b hb
    have hd' := hres d hd
    rw [hl] at hb'
    have hac : a = c := le_antisymm (div_le h hd'.2 he.symm) (div_le h hb'.2 he)
    subst hac
    exact ⟨rfl, hb'.1.trans
      ((congrArg (fun t => E (len d) + t) (add_left_cancel he)).trans hd'.1.symm)⟩
  have cut : ∀ a i j, 0 < a → i + j = len a →
      ∃ p q, 0 < p ∧ 0 < q ∧ len p = i ∧ len q = j ∧ cat p q = a := by
    intro a i j ha hij
    obtain ⟨q, r, he, hrn⟩ := div_ex h a (E j) (E_pos h j)
    have hq : 0 < q := by
      refine lt_of_le_of_ne (h.nonneg q) (fun h0 => ?_)
      rw [← h0, zero_mul, zero_add] at he
      have h1 : E j ≤ a := (E_mono h (by rw [← hij]; exact le_add_of_nonneg_left (h.nonneg i))).trans
        (hlen a ha).1
      exact absurd h1 (not_le.2 (he ▸ hrn))
    have hp : 0 < E j + r := add_pos_of_pos_of_nonneg (E_pos h j) (h.nonneg r)
    have hlp : len (E j + r) = j := by
      apply len_eq
      · exact le_add_of_nonneg_right (h.nonneg r)
      · rw [h.exp_succ, two_mul]; exact add_lt_add_right hrn _
    have hc : cat q (E j + r) = a := by
      have := ceq q (E j + r) hp
      rw [hlp] at this
      apply add_right_cancel (b := E j)
      rw [this, he]; ring
    refine ⟨q, E j + r, hq, hp, ?_, hlp, hc⟩
    have := clen q (E j + r) hq hp
    rw [hc, hlp, ← hij] at this
    exact (add_right_cancel this).symm
  have editor : ∀ a b c d, 0 < a → 0 < b → 0 < c → 0 < d → cat a b = cat c d →
      len d ≤ len b → ∃ w, 0 < w ∧ cat a w = c ∧ cat w d = b := by
    intro a b c d ha hb hc hd he hle
    obtain ⟨k, hk⟩ := h.sub _ _ hle
    obtain ⟨w, d', hw, hd', -, hl, hcb⟩ := cut b k (len d) hb (by rw [← hk, add_comm])
    rw [← hcb, ← assoc a w d' ha hw hd'] at he
    obtain ⟨h1, h2⟩ := inj _ _ _ _ hd' hd hl he
    exact ⟨w, hw, h1, h2 ▸ hcb⟩
  refine ⟨len, cat, hlen, fun a b ha hb => ⟨cpos a b ha, ceq a b hb⟩, clen, ?_, assoc,
    ?_, ⟨by norm_num, by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · intro a ha
    constructor
    · have := ceq 1 a ha
      rw [one_mul, add_comm] at this
      exact add_left_cancel this
    · have := ceq a 1 one_pos
      rw [len1, h.exp_zero, mul_one] at this
      exact add_right_cancel this
  · intro a b c d ha hb hc hd he
    rcases le_total (len d) (len b) with hle | hle
    · obtain ⟨w, hw, h1⟩ := editor a b c d ha hb hc hd he hle
      exact ⟨w, hw, Or.inl h1⟩
    · obtain ⟨w, hw, h1⟩ := editor c d a b hc hd ha hb he.symm hle
      exact ⟨w, hw, Or.inr h1⟩
  · intro a b ha hb hab
    have hl1 : len (cat a b) = 1 := by
      rcases hab with e | e <;> rw [e] <;> apply len_eq <;> (first | rw [E1] | rw [E2]) <;> norm_num
    rw [clen a b ha hb] at hl1
    by_cases h0 : len a = 0
    · exact Or.inl (len0 a ha h0)
    · right
      apply len0 b hb
      have h1 := h.discrete _ (lt_of_le_of_ne (h.nonneg _) (Ne.symm h0))
      refine le_antisymm ?_ (h.nonneg _)
      have h2 : 1 + len b ≤ 1 + 0 := by
        rw [add_zero]; nth_rewrite 2 [← hl1]; gcongr
      exact le_of_add_le_add_left h2
  · intro a ha
    by_cases h0 : len a = 0
    · exact Or.inl (len0 a ha h0)
    · right
      obtain ⟨i, hi⟩ := h.sub _ _ (h.discrete _ (lt_of_le_of_ne (h.nonneg _) (Ne.symm h0)))
      obtain ⟨b, p, hb, hp, -, hl, hc⟩ := cut a i 1 ha (by rw [← hi, add_comm])
      refine ⟨b, hb, ?_⟩
      have h1 := hlen p hp
      rw [hl, E1, E2] at h1
      rcases h1.1.eq_or_lt with e | e
      · left; rw [e, hc]
      · right
        have h2 := succ_le h e
        have h3 : p ≤ 2 + 1 := lt_of_lt_succ h (lt_of_lt_of_eq h1.2 (by norm_num))
        have h4 : p = 3 := (le_antisymm h3 h2).trans (by norm_num)
        rw [← h4, hc]
  · intro a i j ha hij
    obtain ⟨p, q, hp, hq, h1, h2, h3⟩ := cut a i j ha hij
    refine ⟨(p, q), ⟨hp, hq, h1, h2, h3⟩, ?_⟩
    rintro ⟨p', q'⟩ ⟨hp', hq', h1', h2', h3'⟩
    obtain ⟨e1, e2⟩ := inj p' q' p q hq' hq (h2'.trans h2.symm) (h3'.trans h3.symm)
    exact Prod.ext e1 e2
