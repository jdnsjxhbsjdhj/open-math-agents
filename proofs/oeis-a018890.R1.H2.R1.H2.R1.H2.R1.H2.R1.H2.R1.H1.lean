import OMAReductions.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `oeis-a018890.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
Every natural number `n` with `20600 < n ≤ 20750` can be expressed as a sum of at most 7
positive cubes. Verified by explicit witness lists split into three 50-element arrays
(`20601..20650`, `20651..20700`, `20701..20750`) and checked via `decide +kernel`.
-/

namespace OMA.P_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

private def validWitness (n : ℕ) (l : List ℕ) : Bool :=
  decide (l.length ≤ 7) && l.all (fun x => decide (1 ≤ x)) && decide ((l.map (· ^ 3)).sum = n)

private theorem validWitness_spec {n : ℕ} {l : List ℕ} (h : validWitness n l = true) :
    l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  simp only [validWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def checkBlock (base : ℕ) (arr : Array (List ℕ)) : Bool :=
  (List.range arr.size).all fun i => validWitness (base + i) (arr.getD i [])

private theorem of_checkBlock {base : ℕ} {arr : Array (List ℕ)}
    (hcheck : checkBlock base arr = true) {n : ℕ} (hlo : base ≤ n) (hhi : n < base + arr.size) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  have hi : n - base < arr.size := by omega
  have hmem : n - base ∈ List.range arr.size := List.mem_range.mpr hi
  simp only [checkBlock, List.all_eq_true] at hcheck
  have hvalid := hcheck (n - base) hmem
  have heq : base + (n - base) = n := by omega
  rw [heq] at hvalid
  exact ⟨arr.getD (n - base) [], validWitness_spec hvalid⟩

private def w0 : Array (List ℕ) := #[
  [3, 15, 15, 24], [4, 17, 25], [1, 4, 17, 25], [3, 19, 19, 19], [1, 1, 1, 4, 7, 8, 27],
  [1, 1, 1, 1, 4, 17, 25], [1, 1, 1, 3, 19, 19, 19], [8, 16, 20, 20], [8, 12, 14, 25], [2, 4, 17, 25],
  [1, 1, 1, 8, 16, 20, 20], [1, 1, 1, 8, 12, 14, 25], [1, 1, 1, 2, 4, 17, 25], [1, 1, 2, 3, 19, 19, 19], [1, 3, 8, 11, 14, 20, 20],
  [1, 1, 4, 10, 12, 13, 25], [1, 1, 6, 14, 14, 14, 23], [1, 1, 2, 8, 16, 20, 20], [1, 1, 2, 8, 12, 14, 25], [1, 1, 2, 2, 4, 17, 25],
  [1, 1, 3, 3, 3, 17, 25], [1, 1, 3, 3, 13, 14, 25], [1, 1, 3, 7, 14, 19, 22], [1, 1, 3, 7, 7, 21, 22], [1, 1, 4, 7, 16, 19, 21],
  [1, 2, 2, 8, 12, 14, 25], [5, 9, 13, 26], [6, 9, 27], [1, 6, 9, 27], [4, 13, 14, 25],
  [1, 1, 1, 7, 8, 13, 26], [1, 1, 1, 1, 6, 9, 27], [1, 1, 1, 4, 13, 14, 25], [1, 1, 4, 12, 16, 16, 22], [11, 12, 26],
  [15, 20, 21], [1, 15, 20, 21], [9, 21, 22], [1, 9, 21, 22], [4, 16, 18, 22],
  [4, 19, 19, 19], [1, 1, 1, 1, 9, 21, 22], [2, 11, 12, 26], [2, 15, 20, 21], [12, 15, 15, 23],
  [2, 9, 21, 22], [7, 10, 12, 26], [10, 10, 20, 22], [1, 1, 1, 2, 9, 21, 22], [1, 1, 1, 7, 10, 12, 26]
]

private def w1 : Array (List ℕ) := #[
  [1, 1, 1, 10, 10, 20, 22], [1, 1, 10, 13, 16, 16, 21], [1, 1, 2, 2, 11, 12, 26], [1, 1, 2, 2, 15, 20, 21], [3, 6, 9, 27],
  [10, 18, 24], [1, 10, 18, 24], [1, 1, 1, 3, 6, 9, 27], [1, 1, 3, 4, 13, 14, 25], [1, 1, 1, 1, 10, 18, 24],
  [5, 6, 14, 26], [3, 11, 12, 26], [5, 17, 25], [14, 16, 24], [1, 14, 16, 24],
  [4, 4, 17, 25], [1, 1, 1, 1, 5, 17, 25], [1, 1, 1, 1, 14, 16, 24], [1, 1, 1, 4, 4, 17, 25], [1, 1, 3, 4, 19, 19, 19],
  [2, 5, 17, 25], [2, 14, 16, 24], [16, 17, 18, 18], [7, 11, 15, 25], [1, 1, 1, 2, 14, 16, 24],
  [1, 1, 1, 16, 17, 18, 18], [1, 1, 1, 7, 11, 15, 25], [1, 1, 6, 7, 13, 16, 24], [8, 20, 23], [1, 8, 20, 23],
  [6, 12, 17, 24], [1, 1, 2, 2, 14, 16, 24], [3, 10, 18, 24], [1, 10, 27], [1, 1, 10, 27],
  [1, 1, 1, 3, 10, 18, 24], [2, 8, 20, 23], [1, 1, 1, 1, 1, 10, 27], [1, 2, 2, 2, 14, 16, 24], [3, 5, 17, 25],
  [2, 10, 27], [1, 2, 10, 27], [1, 1, 1, 3, 5, 17, 25], [1, 1, 1, 3, 14, 16, 24], [1, 1, 1, 1, 2, 10, 27],
  [1, 1, 4, 4, 13, 14, 25], [1, 1, 2, 2, 8, 20, 23], [1, 1, 5, 17, 17, 17, 18], [2, 2, 10, 27], [4, 15, 20, 21]
]

private def w2 : Array (List ℕ) := #[
  [5, 16, 18, 22], [4, 9, 21, 22], [1, 1, 1, 4, 15, 20, 21], [10, 13, 19, 22], [1, 1, 1, 4, 9, 21, 22],
  [3, 8, 20, 23], [8, 8, 27], [1, 8, 8, 27], [1, 1, 1, 3, 8, 20, 23], [3, 10, 27],
  [1, 3, 10, 27], [7, 7, 7, 27], [1, 1, 4, 7, 10, 12, 26], [1, 1, 1, 1, 3, 10, 27], [2, 8, 8, 27],
  [1, 1, 2, 3, 8, 20, 23], [12, 12, 20, 21], [2, 3, 10, 27], [13, 21, 21], [1, 13, 21, 21],
  [10, 16, 25], [1, 10, 16, 25], [1, 1, 1, 1, 13, 21, 21], [1, 2, 5, 5, 12, 17, 24], [1, 1, 1, 1, 10, 16, 25],
  [6, 7, 20, 23], [2, 13, 21, 21], [12, 15, 25], [1, 12, 15, 25], [1, 1, 1, 2, 13, 21, 21],
  [1, 1, 1, 4, 14, 16, 24], [1, 1, 1, 1, 12, 15, 25], [1, 1, 3, 10, 13, 19, 22], [3, 8, 8, 27], [9, 17, 18, 21],
  [2, 12, 15, 25], [3, 3, 10, 27], [1, 1, 1, 9, 17, 18, 21], [1, 1, 1, 2, 12, 15, 25], [1, 1, 1, 3, 3, 10, 27],
  [1, 1, 3, 7, 7, 7, 27], [1, 1, 9, 13, 16, 19, 19], [14, 18, 23], [1, 14, 18, 23], [8, 8, 16, 25],
  [3, 13, 21, 21], [4, 10, 27], [1, 4, 10, 27], [1, 1, 1, 3, 13, 21, 21], [8, 11, 11, 26]
]

private theorem w0_size : w0.size = 50 := rfl
private theorem w1_size : w1.size = 50 := rfl
private theorem w2_size : w2.size = 50 := rfl

private theorem h0 : checkBlock 20601 w0 = true := by decide +kernel
private theorem h1 : checkBlock 20651 w1 = true := by decide +kernel
private theorem h2 : checkBlock 20701 w2 = true := by decide +kernel

private theorem main : OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases c0 : n < 20651
  · exact of_checkBlock h0 (by omega) (by rw [w0_size]; omega)
  · by_cases c1 : n < 20701
    · exact of_checkBlock h1 (by omega) (by rw [w1_size]; omega)
    · exact of_checkBlock h2 (by omega) (by rw [w2_size]; omega)

end OMA.P_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.main
