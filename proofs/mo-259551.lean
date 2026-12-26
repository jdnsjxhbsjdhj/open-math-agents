import OMAStatements.S_mo_259551
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_259551

lemma val {K : Type} [Field K] (abv : AbsoluteValue K ℝ)
    (hna : ∀ x y : K, abv (x + y) ≤ max (abv x) (abv y))
    (pi : K) (h0 : 0 < abv pi) (h1 : abv pi < 1) (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    ∀ x : K, (ltSeries pi (n + 1))^[r + 1] x = 0 → (ltSeries pi (n + 1))^[r] x ≠ 0 →
      abv x ^ ((n + 1) ^ r * n) = abv pi := by
  induction r with
  | zero =>
    intro x hx hx0
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, ltSeries] at hx hx0
    have h : x * (pi + x ^ n) = 0 := by rw [← hx]; ring
    have h2 : x ^ n = -pi := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hx0
      · exact eq_neg_of_add_eq_zero_right h
    rw [pow_zero, one_mul, ← map_pow, h2, abv.map_neg]
  | succ r ih =>
    intro x hx hx0
    rw [Function.iterate_succ_apply] at hx hx0
    have key := ih _ hx hx0
    have ht : 0 ≤ abv x := abv.nonneg x
    have hs : 0 ≤ abv (ltSeries pi (n + 1) x) := abv.nonneg _
    have hle : abv (ltSeries pi (n + 1) x) ≤ max (abv pi * abv x) (abv x ^ (n + 1)) := by
      have := hna (pi * x) (x ^ (n + 1))
      rwa [map_mul, map_pow] at this
    rcases lt_or_ge (abv pi) (abv x ^ n) with hc | hc
    · have hx1 : 0 < abv x := by
        rcases ht.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_pow (by omega)] at hc
          linarith
      have hlt : abv pi * abv x < abv x ^ (n + 1) := by
        rw [pow_succ]; exact mul_lt_mul_of_pos_right hc hx1
      have h3 : abv x ^ (n + 1) ≤ max (abv (ltSeries pi (n + 1) x)) (abv pi * abv x) := by
        have := hna (ltSeries pi (n + 1) x) (-(pi * x))
        rw [abv.map_neg, map_mul] at this
        have e : ltSeries pi (n + 1) x + -(pi * x) = x ^ (n + 1) := by
          unfold ltSeries; ring
        rwa [e, map_pow] at this
      have h4 : abv (ltSeries pi (n + 1) x) = abv x ^ (n + 1) := by
        apply le_antisymm
        · rwa [max_eq_right hlt.le] at hle
        · rcases le_max_iff.mp h3 with h | h
          · exact h
          · linarith
      rw [h4, ← pow_mul] at key
      rw [← key]
      congr 1
      ring
    · exfalso
      have h5 : abv (ltSeries pi (n + 1) x) ≤ abv pi * abv x := by
        refine hle.trans (max_le le_rfl ?_)
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right hc ht
      have h6 : abv (ltSeries pi (n + 1) x) ^ n ≤ abv pi * abv pi := by
        calc _ ≤ (abv pi * abv x) ^ n := pow_le_pow_left₀ hs h5 n
          _ = abv pi ^ n * abv x ^ n := mul_pow _ _ _
          _ ≤ abv pi * abv pi :=
            mul_le_mul (pow_le_of_le_one h0.le h1.le (by omega)) hc (pow_nonneg ht _) h0.le
      have h7 : abv pi * abv pi < abv pi := by nlinarith
      have h8 : (abv (ltSeries pi (n + 1) x) ^ n) ^ ((n + 1) ^ r)
          ≤ abv (ltSeries pi (n + 1) x) ^ n :=
        pow_le_of_le_one (pow_nonneg hs _) (by linarith) (by positivity)
      rw [← pow_mul, mul_comm n, key] at h8
      linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_259551.main := by
  intro K _ abv hna pi h0 h1
  have A : ∀ q : ℕ, 2 ≤ q → ∀ (r : ℕ) (x : K),
      (OMA.S_mo_259551.ltSeries pi q)^[r + 1] x = 0 →
      (OMA.S_mo_259551.ltSeries pi q)^[r] x ≠ 0 →
      abv x ^ (q ^ r * (q - 1)) = abv pi := by
    intro q hq r x hx hx0
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    exact OMA_Helpers.val abv hna pi h0 h1 n (by omega) r x hx hx0
  refine ⟨A, ?_⟩
  intro p hp r S hS hx
  have hq : 2 ≤ p ^ 2 := by nlinarith
  have B : ∀ x ∈ S, abv x ^ ((p ^ 2) ^ r * (p ^ 2 - 1)) = abv pi :=
    fun x h => A _ hq r x (hx x h).1 (hx x h).2
  have hN : (p ^ 2) ^ r * (p ^ 2 - 1) ≠ 0 :=
    Nat.mul_ne_zero (by positivity) (by omega)
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hS]
    exact Nat.mul_pos (by positivity) (by omega)
  obtain ⟨y, hy⟩ := hne
  have C : ∀ x ∈ S, abv x = abv y := fun x h =>
    (pow_left_inj₀ (abv.nonneg x) (abv.nonneg y) hN).mp ((B x h).trans (B y hy).symm)
  rw [map_prod, Finset.prod_congr rfl C, Finset.prod_const, hS, ← pow_mul, ← B y hy]
  congr 1
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have e : (n + 1) ^ 2 - 1 = n * (n + 2) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  rw [e, Nat.add_sub_cancel, ← pow_mul]
  ring
