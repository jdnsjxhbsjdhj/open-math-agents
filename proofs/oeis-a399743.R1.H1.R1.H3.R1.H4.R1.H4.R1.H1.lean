import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1

open Finset

private theorem split (c m : ℕ) (hm : c + 2 ≤ m) {f g Q C : ℕ → ℤ} {a b : ℤ}
    (h1 : ∀ j < c, f j = Q j) (ha : a = Q c) (hb : b = Q (c + 1)) (h4 : ∀ j, c + 2 ≤ j → g j = Q j) :
    ∑ j ∈ range c, f j * C j + a * C c + b * C (c + 1) + ∑ j ∈ Ico (c + 2) m, g j * C j =
      ∑ j ∈ range m, Q j * C j := by
  rw [sum_congr rfl fun j hj => congrArg (· * C j) (h1 j (mem_range.1 hj)),
    sum_congr rfl fun j hj => congrArg (· * C j) (h4 j (mem_Ico.1 hj).1), ha, hb,
    ← sum_range_add_sum_Ico _ hm, sum_range_succ, sum_range_succ]

private theorem rec2 (q : ℕ → ℤ) (n k : ℕ) :
    ∑ t ∈ range (n + 2), (-1 : ℤ) ^ t * (((t + 1 : ℕ) : ℤ) * q (k + t)) +
      2 * ∑ t ∈ range (n + 1), (-1 : ℤ) ^ t * (((t + 1 : ℕ) : ℤ) * q (k + 1 + t)) +
      ∑ t ∈ range n, (-1 : ℤ) ^ t * (((t + 1 : ℕ) : ℤ) * q (k + 2 + t)) = q k := by
  induction n with
  | zero => simp [sum_range_succ]
  | succ n ih =>
    rw [sum_range_succ _ n, sum_range_succ _ (n + 1), sum_range_succ _ (n + 2),
      show k + 1 + (n + 1) = k + (n + 2) by omega, show k + 2 + n = k + (n + 2) by omega]
    push_cast at ih ⊢
    linear_combination ih

private theorem pde (m : ℕ) (q E : ℕ → ℤ) (c₀ : ℤ) (hE : E = fun k : ℕ =>
    if k < m then
      (∑ j ∈ Ico k m, (-1 : ℤ) ^ (j - k) * (((j - k + 1 : ℕ) : ℤ) * q j)) +
        (-1 : ℤ) ^ (m - k) * (2 * c₀)
    else if k = m then c₀ else 0) :
    ∀ j < m, E j + 2 * E (j + 1) + E (j + 2) + (if j + 2 = m then c₀ else 0) = q j := by
  intro j hj
  simp only [hE, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [if_pos hj]
  by_cases h : j + 1 = m
  · subst h
    simp
  · have := rec2 q (m - (j + 2)) j
    rw [if_pos (by omega), show m - j = m - (j + 2) + 2 by omega, show m - (j + 1) = m - (j + 2) + 1 by omega]
    split_ifs <;> first | omega | linear_combination this |
      (simp only [show m - (j + 2) = 0 by omega, sum_range_zero, add_zero] at this ⊢; linear_combination this)

private theorem uniq (n : ℕ) (E₁ E₂ : ℕ → ℤ) (h0 : E₁ n = E₂ n) (h1 : E₁ (n + 1) = E₂ (n + 1))
    (h : ∀ j < n, E₁ j + 2 * E₁ (j + 1) + E₁ (j + 2) = E₂ j + 2 * E₂ (j + 1) + E₂ (j + 2)) (i : ℕ) :
    ∀ k, k + i = n → E₁ k = E₂ k ∧ E₁ (k + 1) = E₂ (k + 1) := by
  induction i with
  | zero => rintro k rfl; exact ⟨h0, h1⟩
  | succ i ih =>
    intro k hk
    obtain ⟨h2, h3⟩ := ih (k + 1) (by omega)
    have := h k (by omega)
    rw [h2, show k + 2 = k + 1 + 1 from rfl, h3] at this
    exact ⟨by linarith, h2⟩

theorem prove_h1 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro m hm
  obtain ⟨c, hc⟩ : ∃ c, m / 3 + 1 = c + 2 := ⟨m / 3 - 1, by omega⟩
  rw [hc]
  intro cut
  constructor
  · intro δ q c₀ eG Q E
    have hEpde := pde m Q E c₀ rfl
    have hQ : ∀ j, cut ≤ j → Q j = q j := fun j hj => by
      dsimp only [Q]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hc : ∀ k ∈ Ico cut (m + 1), E k = eG k := fun k hk => by
      dsimp only [E, eG]
      split_ifs
      · congr 1
        exact sum_congr rfl fun j hj => by rw [hQ j (by simp at hk hj; omega)]
      all_goals rfl
    let ε : ℕ → ℤ := fun k => if k < cut then δ k else eG k
    have hu := uniq cut E ε (by simp [ε, hc cut (by simp; omega)])
      (by simp [ε, hc (cut + 1) (by simp; omega)]) fun j hj => by
        have := hEpde j (by omega)
        rw [if_neg (by omega), add_zero] at this
        rw [this]
        dsimp only [Q, ε]
        split_ifs <;> first | rfl | omega | (subst j; rfl)
    exact ⟨split c m (by omega) (fun j hj => by dsimp only [Q]; rw [if_pos (by omega)])
      (by dsimp only [Q]; rw [if_neg (by omega), if_pos (by omega)])
      (by dsimp only [Q]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])
      (fun j hj => (hQ j hj).symm), fun k hk => (hu (cut - k) k (by omega)).1.trans (if_pos hk), hc⟩
  · intro Q c₀ E
    have hEpde := pde m Q E c₀ rfl
    have hL : ∀ j < cut, E j + 2 * E (j + 1) + E (j + 2) = Q j := fun j hj => by
      have := hEpde j (by omega)
      rwa [if_neg (by omega), add_zero] at this
    exact ⟨hEpde, split c m (by omega) (fun j hj => hL j (by omega)) (hL c (by omega))
      (hL (c + 1) (by omega)) fun _ _ => rfl⟩

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1.prove_h1
