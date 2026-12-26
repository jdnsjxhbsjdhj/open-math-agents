import OMAReductions.R_oeis_a239273_R1_H3_R1_H2_R1
import Mathlib

open Filter Topology Finset

theorem OMA.solution : OMA.R_oeis_a239273_R1_H3_R1_H2_R1.H1 := by
  intro F d hsum1 ⟨A, hsum2⟩
  let e : ℕ → ℝ := fun i => d (i + 1) - d i - A
  let G : ℕ → ℝ := fun n => F (4 * n) - 6 * F (2 * n) + 8 * F n
  have he : Summable e := hsum2
  have hd : Summable (fun n : ℕ => d (4 * n) - 3 * d (2 * n) + 2 * d n) := hsum1
  have he40 : Summable (fun n : ℕ => e (4 * n)) :=
    he.comp_injective (fun a b h => by omega)
  have he41 : Summable (fun n : ℕ => e (4 * n + 1)) :=
    he.comp_injective (fun a b h => by omega)
  have he42 : Summable (fun n : ℕ => e (4 * n + 2)) :=
    he.comp_injective (fun a b h => by omega)
  have he20 : Summable (fun n : ℕ => e (2 * n)) :=
    he.comp_injective (fun a b h => by omega)
  have hdiff : ∀ n : ℕ, G (n + 1) - G n =
      4 * (d (4 * n) - 3 * d (2 * n) + 2 * d n) +
      3 * e (4 * n) + 2 * e (4 * n + 1) + e (4 * n + 2) - 6 * e (2 * n) := by
    intro n
    have h41 : 4 * (n + 1) = 4 * n + 4 := by omega
    have h21 : 2 * (n + 1) = 2 * n + 2 := by omega
    simp only [G, d, e, h41, h21]
    ring
  have hGsum : Summable (fun n : ℕ => G (n + 1) - G n) := by
    have hcomb : Summable (fun n : ℕ =>
        4 * (d (4 * n) - 3 * d (2 * n) + 2 * d n) +
        3 * e (4 * n) + 2 * e (4 * n + 1) + e (4 * n + 2) - 6 * e (2 * n)) :=
      ((((hd.mul_left 4).add (he40.mul_left 3)).add (he41.mul_left 2)).add he42).sub
        (he20.mul_left 6)
    exact hcomb.congr (fun n => (hdiff n).symm)
  refine ⟨G 0 + ∑' k : ℕ, (G (k + 1) - G k), ?_⟩
  have htend : Tendsto (fun n : ℕ => ∑ k ∈ range n, (G (k + 1) - G k)) atTop
      (𝓝 (∑' k : ℕ, (G (k + 1) - G k))) :=
    hGsum.hasSum.tendsto_sum_nat
  have htele : ∀ n : ℕ, G n = G 0 + ∑ k ∈ range n, (G (k + 1) - G k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      ring
  have hfinal := htend.const_add (G 0)
  exact hfinal.congr (fun n => (htele n).symm)
