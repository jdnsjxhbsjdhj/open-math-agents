/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjectures.ErdosProblems.«282»

-- Port of Ilia Pauzner’s Graham counterexample (Apache-2.0).
-- Source: https://github.com/ilpauzner/formal-conjectures/blob/9f462120f7a12b6ebd0286a53bdbde1d7b4e3781/FormalConjectures/ErdosProblems/282.lean
-- Adapted for the pinned statement by @marcusbuffett.
/-!
# A counterexample to the greedy Egyptian fraction conjecture

The denominators selected for `1/119` in the class `1 mod 3` follow a six-step
cycle. The transition equation forces denominator growth at every step, and a
finite check modulo 350 propagates the two possible residue states.
-/

open Filter Real
namespace Erdos282

section GrahamCounterexample

/-- `A` consists of integers `≡ 1 (mod 3)` and contains every such integer above `3 * q`. -/
private def ValidSet (A : Set ℕ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∀ k, (k ∈ A → k % 3 = 1) ∧ (3 * q < k → k % 3 = 1 → k ∈ A)

/-- Remainder of the shape `m / (3 * m * q - 1)` arising along the `6`-step cycle. -/
private noncomputable def sFrac (m q : ℕ) : ℚ := (m : ℚ) / (3 * m * q - 1)

/-- One greedy step from `sFrac m q` selects `3 * q + 1` and transitions to `sFrac m' q'`. -/
private lemma greedy_step (m m' : ℕ) {A : Set ℕ} {q q' : ℕ} (hA : ValidSet A q)
    (hrel : ((m : ℚ) + 1) * (3 * m' * q' - 1) = m' * (3 * m * q - 1) * (3 * q + 1))
    (hm : 1 ≤ m := by decide) (hm' : 1 ≤ m' := by decide) :
    ValidSet (A \ {3 * q + 1}) q' ∧
      greedyUnitFractionRem A (sFrac m q) 0 = sFrac m' q' ∧
      ∀ t, greedyUnitFractionRem A (sFrac m q) (t + 1) =
        greedyUnitFractionRem (A \ {3 * q + 1}) (sFrac m' q') t := by
  -- The transition identity already forces the next denominator to increase.
  have hlt : q < q' := by
    by_contra! h
    have hmQ : (1 : ℚ) ≤ m := mod_cast hm
    have hmq : (m : ℚ) ≤ m * q :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hA.1)
    have hpos : (0 : ℚ) ≤ (3 * m * q - 1) - (m + 1) := by linarith
    have hqq : (0 : ℚ) ≤ q - q' := sub_nonneg.mpr (by exact_mod_cast h)
    nlinarith [mul_nonneg hpos (show (0 : ℚ) ≤ m' * (3 * q + 1) by positivity),
      mul_nonneg hqq (show (0 : ℚ) ≤ 3 * m' * (m + 1) by positivity)]
  have hden {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : (0 : ℚ) < 3 * a * b - 1 := by
    nlinarith [show (1 : ℚ) ≤ a from mod_cast ha, show (1 : ℚ) ≤ b from mod_cast hb]
  have hd := hden hm hA.1
  have hx : 0 < sFrac m q := div_pos (by positivity) hd
  have hs : sInf { k : ℕ | k ∈ A ∧ 1 / sFrac m q ≤ k } = 3 * q + 1 :=
    IsLeast.csInf_eq ⟨⟨(hA.2 _).2 (by omega) (by omega), by
      rw [sFrac, one_div_div, div_le_iff₀ (by positivity)]
      push_cast
      linarith [show (1 : ℚ) ≤ m from mod_cast hm]⟩, fun k ⟨hkA, hle⟩ ↦ by
      rw [sFrac, one_div_div, div_le_iff₀ (by positivity)] at hle
      have : 3 * m * q ≤ k * m + 1 := mod_cast (by linarith : (3 * m * q : ℚ) ≤ k * m + 1)
      by_contra!
      nlinarith [Nat.mul_le_mul_right m (show k + 2 ≤ 3 * q by have := (hA.2 k).1 hkA; omega)]⟩
  have hsub : sFrac m q - 1 / (3 * q + 1 : ℕ) = sFrac m' q' := by
    simp only [sFrac, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [div_sub_div _ _ hd.ne' (by positivity), div_eq_div_iff
      (mul_ne_zero hd.ne' (by positivity)) (hden hm' (by have := hA.1; omega)).ne']
    linarith
  refine ⟨⟨by have := hA.1; omega, fun k ↦ ⟨fun hk ↦ (hA.2 k).1 hk.1,
    fun hk hmod ↦ ⟨(hA.2 k).2 (by omega) hmod, by simp; omega⟩⟩⟩, ?_, fun _ ↦ ?_⟩ <;>
    (rw [greedyUnitFractionRem, if_neg (not_le.mpr hx)]; dsimp only; rw [hs, hsub])

/-- Every `6` greedy steps preserve the congruence invariant on `c`, keeping the remainder `> 0`. -/
private lemma pos_at_six_mul (K : ℕ) {A : Set ℕ} {c : ℕ} (hA : ValidSet A (2 * c))
    (hc7 : c % 7 = 6) (hc5 : c % 5 = 0 ∨ c % 25 = 18) :
    0 < greedyUnitFractionRem A (sFrac 1 (2 * c)) (6 * K) := by
  induction K generalizing A c with
  | zero =>
    have hc1 : 1 ≤ c := by have := hA.1; omega
    rw [(greedy_step 1 2 hA (q' := 6 * c ^ 2) (by push_cast; ring)).2.1]
    exact div_pos zero_lt_two (by push_cast; nlinarith [show (1 : ℚ) ≤ c from mod_cast hc1])
  | succ K ih =>
    generalize hu2 : c ^ 2 * (36 * c ^ 2 + 1) = u2
    generalize hq3 : u2 * (9 * u2 + 1) = q3
    -- Both states of the cycle are detected by congruences modulo 350.
    let F := fun c : ℕ => let u := c ^ 2 * (36 * c ^ 2 + 1); u * (9 * u + 1)
    have table : ∀ x : Fin 350, x.val % 7 = 6 → (x.val % 5 = 0 ∨ x.val % 25 = 18) →
        F x % 350 = 10 ∨ F x % 350 = 150 := by decide +kernel
    have calcF : q3 % 350 = F (c % 350) % 350 := by
      simp [F, ← hq3, ← hu2, Nat.mul_mod, Nat.pow_mod, Nat.add_mod]
    have hq := table ⟨c % 350, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
    change F (c % 350) % 350 = _ ∨ F (c % 350) % 350 = _ at hq
    rw [← calcF] at hq
    obtain ⟨v3, hv3⟩ : 10 ∣ q3 := by omega
    generalize hu4 : v3 * (40 * v3 + 1) = u4
    generalize hk5 : u4 * (45 * u4 + 2) = k5
    have hk : k5 % 35 = 22 ∨ k5 % 35 = 15 := by
      rcases (show v3 % 35 = 1 ∨ v3 % 35 = 15 by omega) with h | h <;>
        simp [← hk5, ← hu4, Nat.mul_mod, Nat.add_mod, h]
    generalize ht : k5 / 7 = t
    generalize hc' : 7 * (36 * t ^ 2 + 11 * t) + 6 = c'
    have h7c' : 7 * c' = 36 * k5 ^ 2 + 5 * k5 + 1 := by
      rw [← hc', show k5 = 7 * t + 1 by clear * - hk ht; omega]
      ring
    have hc'5 : c' % 5 = 0 ∨ c' % 25 = 18 := by
      rcases hk with h | h <;>
        have he := Nat.mod_add_div k5 35 <;> rw [h] at he <;>
        rw [← he] at h7c' <;> ring_nf at h7c' <;> omega
    obtain ⟨hA1, -, hs0⟩ := greedy_step 1 2 hA (q' := 6 * c ^ 2)
      (by push_cast; ring)
    obtain ⟨hA2, -, hs1⟩ := greedy_step 2 3 hA1 (q' := 2 * u2)
      (by push_cast [← hu2]; ring)
    obtain ⟨hA3, -, hs2⟩ := greedy_step 3 4 hA2 (q' := q3)
      (by push_cast [← hq3]; ring)
    obtain ⟨hA4, -, hs3⟩ := greedy_step 4 5 hA3 (q' := 6 * u4)
      (by push_cast [← hu4, hv3]; ring)
    obtain ⟨hA5, -, hs4⟩ := greedy_step 5 6 hA4 (q' := 2 * k5)
      (by push_cast [← hk5]; ring)
    obtain ⟨hA6, -, hs5⟩ := greedy_step 6 1 hA5 (q' := 2 * c')
      (by
        push_cast
        linear_combination 6 * (mod_cast h7c' : 7 * c' = (36 * k5 ^ 2 + 5 * k5 + 1 : ℚ)))
    rw [show 6 * (K + 1) = 6 * K + 1 + 1 + 1 + 1 + 1 + 1 by clear * -; omega,
      hs0, hs1, hs2, hs3, hs4, hs5]
    exact ih hA6 (by clear * - hc'; omega) hc'5

end GrahamCounterexample

end Erdos282

open Erdos282

theorem OMA.disproof : ¬ (type_of% @Erdos282.erdos_282.variants.graham) := by
  intro hall
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp <|
    hall (1 / 119) (by constructor <;> norm_num) 1 3 (by decide) (by norm_num)
  have hpos := pos_at_six_mul T (A := { n | n ≡ 1 [MOD 3] }) (c := 20)
    ⟨by decide, fun _ ↦ ⟨id, fun _ ↦ id⟩⟩ (by decide) (Or.inl (by decide))
  norm_num [sFrac] at hpos
  exact hpos.ne' (hT (6 * T) (by omega))
