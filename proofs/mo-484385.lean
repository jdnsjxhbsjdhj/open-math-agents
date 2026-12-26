import OMAStatements.S_mo_484385
import Mathlib

open OMA.S_mo_484385

theorem OMA.solution : type_of% @OMA.S_mo_484385.main := by
  have h1 : ∀ (n : ℕ) (e : ℝ) (u : Fin n → ℝ) (k i j : Fin n), 0 < e →
      christoffel e u k i j = delta k j * u i + delta k i * u j - delta i j * u k := by
    intro n e u k i j he
    have he' : e ≠ 0 := he.ne'
    simp only [christoffel, dMetric, delta]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one]
      by_cases hkj : k = j <;> by_cases hki : k = i <;> by_cases hij : i = j <;>
        simp [hkj, hki, hij, Ne.symm] <;> field_simp [he'] <;> ring
    · intro l _ hl
      simp [Ne.symm hl]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have h2 : ∀ (n : ℕ) (e : ℝ) (u : Fin n → ℝ) (H : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
      (i j : Fin n), 0 < e →
      covHess e u H p i j = H i j - u i * p j - u j * p i + delta i j * ∑ k, u k * p k := by
    intro n e u H p i j he
    simp only [covHess]
    have hsum : ∑ k : Fin n, christoffel e u k i j * p k =
        u i * p j + u j * p i - delta i j * ∑ k, u k * p k := by
      have hcongr : ∑ k : Fin n, christoffel e u k i j * p k =
          ∑ k : Fin n, (delta k j * u i * p k + delta k i * u j * p k - delta i j * (u k * p k)) :=
        Finset.sum_congr rfl (fun k _ => by rw [h1 n e u k i j he]; ring)
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have sj : ∑ k : Fin n, delta k j * u i * p k = u i * p j := by
        rw [Finset.sum_eq_single j]
        · simp [delta]
        · intro k _ hk; simp [delta, hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      have si : ∑ k : Fin n, delta k i * u j * p k = u j * p i := by
        rw [Finset.sum_eq_single i]
        · simp [delta]
        · intro k _ hk; simp [delta, hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [sj, si]
    rw [hsum]
    ring
  have h3 : ∀ (n : ℕ) (e : ℝ) (u : Fin n → ℝ) (H : Fin n → Fin n → ℝ) (p : Fin n → ℝ), 0 < e →
      ∑ i, covHess e u H p i i = ∑ i, H i i + ((n : ℝ) - 2) * ∑ k, u k * p k := by
    intro n e u H p he
    have hcongr : ∑ i : Fin n, covHess e u H p i i =
        ∑ i : Fin n, (H i i - 2 * (u i * p i) + ∑ k, u k * p k) :=
      Finset.sum_congr rfl (fun i _ => by rw [h2 n e u H p i i he]; simp [delta]; ring)
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Finset.card_univ]
    ring
  refine ⟨h1, h2, h3, ?_⟩
  intro e u H T p he hHT
  have ht := h3 2 e u H p he
  have hsumT : ∑ i : Fin 2, covHess e u H p i i = ∑ i : Fin 2, T i i :=
    Finset.sum_congr rfl (fun i _ => hHT i i)
  rw [hsumT] at ht
  simp only [Fin.sum_univ_two, Nat.cast_ofNat, sub_self, zero_mul, add_zero] at ht
  exact ht.symm
