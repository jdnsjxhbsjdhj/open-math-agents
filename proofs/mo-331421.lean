import OMAStatements.S_mo_331421
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_331421

lemma iter_eq {A : Type*} [AddCommGroup A] (k : ℕ) (f : ℕ → A) :
    iterDiff k f = (fwdDiff 1)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

lemma iter_succ {A : Type*} [AddCommGroup A] (k : ℕ) (f : ℕ → A) :
    iterDiff (k + 1) f = iterDiff k (diffOp f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change diffOp (iterDiff (k + 1) f) = diffOp (iterDiff k (diffOp f))
    rw [ih]

lemma iter_zero {A : Type*} [AddCommGroup A] (k : ℕ) :
    iterDiff k (0 : ℕ → A) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change diffOp (iterDiff k 0) = 0
    rw [ih]
    funext n
    simp [diffOp]

lemma iter_add {A : Type*} [AddCommGroup A] (k : ℕ) (f g : ℕ → A) :
    iterDiff k (f + g) = iterDiff k f + iterDiff k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change diffOp (iterDiff k (f + g)) = diffOp (iterDiff k f) + diffOp (iterDiff k g)
    rw [ih]
    funext n
    simp only [diffOp, Pi.add_apply]
    abel

lemma iter_mul {R : Type*} [CommRing R] (N : ℕ) : ∀ (a b : ℕ) (f g : ℕ → R),
    a + b ≤ N + 1 → iterDiff a f = 0 → iterDiff b g = 0 → iterDiff N (f * g) = 0 := by
  induction N with
  | zero =>
    intro a b f g h hf hg
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : f = 0 := hf
      rw [this, zero_mul, iter_zero]
    · obtain rfl : b = 0 := by omega
      have : g = 0 := hg
      rw [this, mul_zero, iter_zero]
  | succ N ih =>
    intro a b f g h hf hg
    rcases a with _ | a
    · have : f = 0 := hf
      rw [this, zero_mul, iter_zero]
    rcases b with _ | b
    · have : g = 0 := hg
      rw [this, mul_zero, iter_zero]
    have hd : diffOp (f * g) = diffOp f * g + f * diffOp g + diffOp f * diffOp g := by
      funext n
      simp only [diffOp, Pi.add_apply, Pi.mul_apply]
      ring
    have hf' := hf
    have hg' := hg
    rw [iter_succ] at hf' hg'
    rw [iter_succ, hd, iter_add, iter_add,
      ih a (b + 1) _ _ (by omega) hf' hg, ih (a + 1) b _ _ (by omega) hf hg',
      ih a b _ _ (by omega) hf' hg']
    simp

lemma iter_ge {A : Type*} [AddCommGroup A] (d m : ℕ) (f : ℕ → A)
    (h : iterDiff d f = 0) : iterDiff (d + m) f = 0 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    change diffOp (iterDiff (d + m) f) = 0
    rw [ih]
    funext n
    simp [diffOp]

lemma newton {A : Type*} [AddCommGroup A] (d : ℕ) (f : ℕ → A) (h : IsPolyDeg d f) (n : ℕ) :
    f n = ∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℤ) • iterDiff j f 0 := by
  have h1 : f n = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) • iterDiff j f 0 := by
    have := shift_eq_sum_fwdDiff_iter 1 f n 0
    simpa [iter_eq] using this
  have h2 : ∀ a b : ℕ, a ≤ b → (∀ j, a ≤ j → (Nat.choose n j : ℤ) • iterDiff j f 0 = 0) →
      ∑ j ∈ Finset.range a, (Nat.choose n j : ℤ) • iterDiff j f 0 =
      ∑ j ∈ Finset.range b, (Nat.choose n j : ℤ) • iterDiff j f 0 := by
    intro a b hab hz
    apply Finset.sum_subset (Finset.range_mono hab)
    intro j _ hj
    exact hz j (by simpa using hj)
  have hn : ∀ j, n + 1 ≤ j → (Nat.choose n j : ℤ) • iterDiff j f 0 = 0 := by
    intro j hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hd : ∀ j, d + 1 ≤ j → (Nat.choose n j : ℤ) • iterDiff j f 0 = 0 := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [iter_ge (d + 1) m f h]
    simp
  rw [h1]
  rcases le_total (n + 1) (d + 1) with hle | hle
  · exact h2 _ _ hle hn
  · exact (h2 _ _ hle hd).symm

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_331421.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ k n f
    rw [iter_eq, fwdDiff_iter_eq_sum_shift]
    simp
  · intro A _ d f h n
    exact newton d f h n
  · intro R _ i j f g hf hg
    exact iter_mul (i + j + 1) (i + 1) (j + 1) f g (by omega) hf hg
  · intro H h0 h i
    rcases i with _ | i
    · exact h0
    · have := h i
      unfold OMA.S_mo_331421.IsPolyDeg at this ⊢
      rw [iter_succ]
      exact this
