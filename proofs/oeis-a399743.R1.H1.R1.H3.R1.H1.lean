import OMAReductions.R_oeis_a399743_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H1

open Finset

/-- A digit vector with entries in `[-2, 2]` below the cut has a small weighted sum, and the greedy
rounding decoder recovers it exactly. -/
private theorem decode_rep (n len : ℕ) (d : ℕ → ℤ) (hk : len ≤ (n + 1) / 6)
    (hd : ∀ i < len + 1, (d i).natAbs ≤ 2) :
    |2 * ∑ i ∈ range len, d i * n.choose i| < n.choose len ∧ ∀ tail,
    (List.range (len + 1)).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) ((∑ k ∈ range (len + 1), d k * n.choose k), tail) =
        (0, (List.range (len + 1)).map d ++ tail) := by
  induction len with
  | zero => simp; omega
  | succ k ih =>
    have g : 5 * n.choose k ≤ n.choose (k + 1) := by
      nlinarith [Nat.choose_succ_right_eq n k, show 5 * (k + 1) ≤ n - k by omega]
    obtain ⟨h1, h2⟩ := ih (by omega) fun i h => hd i (by omega)
    obtain ⟨a, b⟩ := abs_lt.1 h1
    obtain ⟨u, v⟩ : -2 ≤ d k ∧ d k ≤ 2 := by have := hd k (by omega); omega
    have e : |2 * ∑ i ∈ range (k + 1), d i * n.choose i| < n.choose (k + 1) := by
      rw [sum_range_succ, abs_lt]
      constructor <;> nlinarith
    obtain ⟨a, b⟩ := abs_lt.1 e
    have hq : (2 * ∑ i ∈ range (k + 1 + 1), d i * n.choose i + n.choose (k + 1)) /
        (2 * n.choose (k + 1) : ℤ) = d (k + 1) := by
      rw [Int.ediv_eq_iff_of_pos (by linarith), sum_range_succ]
      constructor <;> linarith
    refine ⟨e, fun tail => ?_⟩
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rw [hq, sum_range_succ, add_sub_cancel_right, h2]
    simp

/-- The decoder always ends with residual zero and its digits re-sum to the input. -/
private theorem decode_any (n len : ℕ) (T : ℤ) (tail : List ℤ) : ∃ d : ℕ → ℤ, ∀ d' : ℕ → ℤ,
    (∀ i < len + 1, d' i = d i) →
    (List.range (len + 1)).foldr (fun k (s : ℤ × List ℤ) =>
      let w : ℤ := n.choose k
      let q := (2 * s.1 + w) / (2 * w)
      (s.1 - q * w, q :: s.2)) (T, tail) = (0, (List.range (len + 1)).map d' ++ tail) ∧
    ∑ k ∈ range (len + 1), d' k * n.choose k = T := by
  induction len generalizing T tail with
  | zero => exact ⟨fun _ => T, fun d' h => by simp [h 0 one_pos]; omega⟩
  | succ k ih =>
    let q := (2 * T + n.choose (k + 1)) / (2 * n.choose (k + 1) : ℤ)
    obtain ⟨d, hd⟩ := ih (T - q * n.choose (k + 1)) (q :: tail)
    refine ⟨fun i => if i < k + 1 then d i else q, fun d' h => ?_⟩
    have hq : d' (k + 1) = q := by simpa using h (k + 1) (by omega)
    obtain ⟨h1, h2⟩ := hd d' fun i hi => by simpa [hi] using h i (by omega)
    rw [List.range_succ, List.foldr_append, sum_range_succ, h2, hq]
    exact ⟨h1.trans (by simp [hq]), by simp⟩

theorem prove_h1 : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H1 := by
  intro m T B cut s
  have t (d : ℕ → ℤ) (h : s = (0, (List.range cut).map d ++ [])) k (hk : k < cut) :
      s.2[k]?.getD 0 = d k := by
    simp [h, List.getElem?_range hk]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨d, h⟩ := decode_any (2 * m) ((2 * m + 1) / 6) T []
    exact ⟨_, h1, (h _ (t d (h d fun _ _ => rfl).1)).2, h2⟩
  · rintro ⟨d, h1, rfl, h2⟩
    have := t d ((decode_rep (2 * m) _ d le_rfl h1).2 [])
    exact ⟨fun k hk => this k hk ▸ h1 k hk,
      (sum_congr rfl fun k hk => by rw [this k (mem_range.1 hk)]).trans_le h2⟩

end OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R1_H3_R1.H1 :=
  OMA.P_oeis_a399743_R1_H1_R1_H3_R1_H1.prove_h1
