import OMAStatements.S_mo_412623
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction R1 for MathOverflow 412623 (eventual periodicity of the decimal
digit-count iteration).

By the pigeonhole principle, a non-periodic orbit of `step` must be injective
and therefore diverge to infinity in both value and decimal digit count.
Shifting past the last visit below 10 digits reduces `main` to:
- `H1`: every positive orbit divides by its decimal digit count infinitely often
  (no purely multiplicative escape tail);
- `H2`: no positive orbit with digit count always at least 10 can both diverge
  in digit count and divide infinitely often.
-/

namespace OMA.R_mo_412623_R1
open OMA.S_mo_412623

/-- Every positive orbit divides by its decimal digit count infinitely often. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ T : ℕ, ∃ t ≥ T,
    (Nat.digits 10 (step^[t] n)).length ∣ step^[t] n

/-- No positive orbit can stay at ten or more digits, diverge in digit count,
and divide by its decimal digit count infinitely often. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ t : ℕ, 10 ≤ (Nat.digits 10 (step^[t] m)).length) →
    (∀ M : ℕ, ∃ T : ℕ, ∀ t ≥ T, M ≤ (Nat.digits 10 (step^[t] m)).length) →
    (∀ T : ℕ, ∃ t ≥ T, (Nat.digits 10 (step^[t] m)).length ∣ step^[t] m) →
    False

private lemma digits_length_pos {k : ℕ} (hk : 0 < k) :
    0 < (Nat.digits 10 k).length := by
  rw [Nat.lt_digits_length_iff (by norm_num : 1 < 10)]
  simpa using Nat.succ_le_of_lt hk

private lemma step_pos {k : ℕ} (hk : 0 < k) : 0 < step k := by
  unfold step
  dsimp only
  have hd : 0 < (Nat.digits 10 k).length := digits_length_pos hk
  split_ifs with hdiv
  · exact Nat.div_pos (Nat.le_of_dvd hk hdiv) hd
  · exact Nat.mul_pos hk hd

private lemma iterate_step_pos {n : ℕ} (hn : 0 < n) :
    ∀ t : ℕ, 0 < step^[t] n
  | 0 => hn
  | t + 1 => by
      rw [Function.iterate_succ_apply']
      exact step_pos (iterate_step_pos hn t)

private lemma eventually_periodic_of_repeat {n i j : ℕ} (hij : i < j)
    (heq : step^[i] n = step^[j] n) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ t ≥ start, step^[t + period] n = step^[t] n := by
  refine ⟨i, j - i, Nat.sub_pos_of_lt hij, ?_⟩
  intro t ht
  have h1 : t + (j - i) = (t - i) + j := by omega
  have h2 : t = (t - i) + i := by omega
  rw [h1, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, ← h2]

theorem main : H1 → H2 → type_of% @OMA.S_mo_412623.main := by
  intro h1 h2 n hn
  by_contra hnot
  have hinj : Function.Injective (fun t => step^[t] n) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hnot (eventually_periodic_of_repeat hlt hij))
    · rfl
    · exact False.elim (hnot (eventually_periodic_of_repeat hgt hij.symm))
  have hdiv_val : ∀ B : ℕ, ∃ T : ℕ, ∀ t ≥ T, B ≤ step^[t] n := by
    intro B
    have hfin : ((fun t => step^[t] n) ⁻¹' Set.Iio B).Finite :=
      (Set.finite_lt_nat B).preimage hinj.injOn
    refine ⟨hfin.toFinset.sup id + 1, ?_⟩
    intro t ht
    by_contra hlt
    push Not at hlt
    have hmem : t ∈ hfin.toFinset := hfin.mem_toFinset.mpr hlt
    have hle : t ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  have hdiv_d : ∀ M : ℕ, ∃ T : ℕ, ∀ t ≥ T,
      M ≤ (Nat.digits 10 (step^[t] n)).length := by
    intro M
    obtain ⟨T, hT⟩ := hdiv_val (10 ^ M)
    refine ⟨T, fun t ht => ?_⟩
    have hlt : M < (Nat.digits 10 (step^[t] n)).length :=
      (Nat.lt_digits_length_iff (by norm_num : 1 < 10) _).mpr (hT t ht)
    omega
  obtain ⟨T₀, hT₀⟩ := hdiv_d 10
  let m : ℕ := step^[T₀] n
  have hm_pos : 0 < m := iterate_step_pos hn T₀
  have hshift : ∀ t : ℕ, step^[t] m = step^[t + T₀] n := by
    intro t
    exact (Function.iterate_add_apply step t T₀ n).symm
  have hm_ge10 : ∀ t : ℕ, 10 ≤ (Nat.digits 10 (step^[t] m)).length := by
    intro t
    rw [hshift]
    exact hT₀ (t + T₀) (Nat.le_add_left T₀ t)
  have hm_div : ∀ M : ℕ, ∃ T : ℕ, ∀ t ≥ T,
      M ≤ (Nat.digits 10 (step^[t] m)).length := by
    intro M
    obtain ⟨T, hT⟩ := hdiv_d M
    refine ⟨T, fun t ht => ?_⟩
    rw [hshift]
    exact hT (t + T₀) (by omega)
  exact h2 m hm_pos hm_ge10 hm_div (h1 m hm_pos)

end OMA.R_mo_412623_R1
