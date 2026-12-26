import OMAReductions.R_oeis_a331544_R1
import Mathlib

/-!
# Stable order patterns of overlapping prime gaps

Credit: @Zihanbubu. P. Woodward, https://oeis.org/A331544.
We compare the frequencies of two
order patterns differing by a transposition. The finite symmetry
argument works for arbitrary statistics of permutation type. Stable
sorting of a window read backwards gives ties to the required weak
inequality. No assumption of independence of consecutive gaps is used.
-/

namespace OMA.R_oeis_a331544_R1_H2_R1
open Finset Filter OMA.S_oeis_a331544
open scoped Topology

def H1 : Prop :=
  ∀ (m : ℕ) (F : ℕ → Equiv.Perm (Fin m) → ℝ),
    Tendsto (fun N => ∑ σ, F N σ) atTop (𝓝 1) →
    (∀ σ x y, x ≠ y →
      Tendsto (fun N => F N (Equiv.swap x y * σ) - F N σ) atTop (𝓝 0)) →
    Tendsto (fun N => F N 1) atTop (𝓝 (1/(m.factorial : ℝ)))

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let W (i : ℕ) (j : Fin (k+1)) := d (i-j.val)
    let F (N : ℕ) (σ : Equiv.Perm (Fin (k+1))) :=
      (∑ i ∈ range N, if k ≤ i ∧ Tuple.sort (W i) = σ then (1:ℝ) else 0) / N
    ∀ σ x y, x ≠ y →
      Tendsto (fun N => F N (Equiv.swap x y * σ) - F N σ) atTop (𝓝 0)

theorem uniform : H1 := by
  intro m F mass step
  have balance (σ : Equiv.Perm (Fin m)) :
      Tendsto (fun N => F N σ - F N 1) atTop (𝓝 0) := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp only [sub_self]; exact tendsto_const_nhds
    | swap_mul σ x y h ih =>
      have g := (step σ x y h).add ih
      simpa only [sub_add_sub_cancel, add_zero] using g
  have b := tendsto_finsetSum (univ : Finset (Equiv.Perm (Fin m))) (fun σ _ => balance σ)
  have e := (mass.sub b).div_const (m.factorial : ℝ)
  simp only [sum_const_zero, sub_zero] at e
  apply e.congr'
  filter_upwards with N
  rw [sum_sub_distrib, sub_sub_cancel, sum_const, card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hp : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  field_simp

theorem main : H1 → H2 → OMA.R_oeis_a331544_R1.H2 := by
  intro mix symm k hk
  let W (i : ℕ) (j : Fin (k+1)) := d (i-j.val)
  let F (N : ℕ) (σ : Equiv.Perm (Fin (k+1))) :=
    (∑ i ∈ range N, if k ≤ i ∧ Tuple.sort (W i) = σ then (1:ℝ) else 0) / N
  have mass : Tendsto (fun N => ∑ σ, F N σ) atTop (𝓝 1) := by
    have l : Tendsto (fun N : ℕ => (k : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have g := (tendsto_const_nhds (x := (1:ℝ))).sub l
    rw [sub_zero] at g
    apply g.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold F
    rw [← sum_div, sum_comm]
    have part (i : ℕ) :
        (∑ σ : Equiv.Perm (Fin (k+1)),
          if k ≤ i ∧ Tuple.sort (W i) = σ then (1:ℝ) else 0) =
          if k ≤ i then 1 else 0 := by
      by_cases h : k ≤ i <;> simp [h]
    simp_rw [part]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [sum_range_add]
    have z : (∑ i ∈ range k, if k ≤ i then (1:ℝ) else 0) = 0 :=
      sum_eq_zero fun i hi => if_neg (not_le.mpr (mem_range.mp hi))
    rw [z]
    simp only [Nat.le_add_right, if_true, sum_const, card_range, nsmul_eq_mul, mul_one, zero_add]
    rw [Nat.cast_add] at hp ⊢
    field_simp
    <;> ring
  apply (mix (k+1) F mass (symm k hk)).congr'
  filter_upwards with N
  unfold F
  congr 1
  apply sum_congr rfl
  intro i _
  have identity : Tuple.sort (W i) = 1 ↔ ∀ j < k, d (i-j) ≤ d (i-(j+1)) := by
    change Tuple.sort (W i) = Equiv.refl _ ↔ _
    rw [Tuple.sort_eq_refl_iff_monotone, Fin.monotone_iff_le_succ]
    exact ⟨fun h j hj => h ⟨j,hj⟩, fun h j => h j.val j.isLt⟩
  simp only [identity]

end OMA.R_oeis_a331544_R1_H2_R1
