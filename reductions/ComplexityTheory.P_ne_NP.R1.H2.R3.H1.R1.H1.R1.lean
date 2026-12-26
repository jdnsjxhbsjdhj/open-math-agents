import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R1.H1
-- Credit: @NotoriousPyro; reduction assembly by Mistral Vibe.
-- H1 is average-case hard-core hardness with advice from the independent R2.H1.R1 branch.
-- H2 projects the two machines and erases the advice argument.
-- The strict average-case bound at empty advice gives a worst-case error.

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1

open ComplexityTheory Finset
open scoped BigOperators

private lemma worst_case_of_average (f : List Bool → List Bool) (bit : List Bool → Bool)
    (hard : ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (2 * ((n : ℚ) + 1)))
    (ignore : ∀ D : List Bool → Bool, IsPolyTime D →
      IsPolyTime (fun p : List Bool × List Bool => D p.1)) :
    ∀ D : List Bool → Bool, IsPolyTime D → ∃ s, D (f s) ≠ bit s := by
  classical
  intro D hD
  let P : List Bool × List Bool → Bool := fun p => D p.1
  have hP : IsPolyTime P := by
    simpa only [P] using ignore D hD
  obtain ⟨n, hn⟩ := hard P hP
  have hbound := hn [] (by simp)
  by_contra hnone
  have hall : ∀ x : Fin n → Bool, D (f (List.ofFn x)) = bit (List.ofFn x) := by
    intro x
    by_contra hx
    exact hnone ⟨List.ofFn x, hx⟩
  have hfilter : univ.filter (fun x : Fin n → Bool =>
      P (f (List.ofFn x), []) = bit (List.ofFn x)) = univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [P] using hall x
  have hcard : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  rw [hfilter, hcard] at hbound
  have hcast : ((2 ^ n : ℕ) : ℚ) = (2 : ℚ) ^ n := by norm_num
  rw [hcast] at hbound
  have hpos : (0 : ℚ) < 2 ^ n := by positivity
  rw [div_self (ne_of_gt hpos)] at hbound
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hden : (2 : ℚ) ≤ 2 * ((n : ℚ) + 1) := by linarith
  have hrec : (1 : ℚ) / (2 * ((n : ℚ) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  have hle : (1 : ℚ) / 2 + 1 / (2 * ((n : ℚ) + 1)) ≤ 1 := by linarith
  exact (not_lt_of_ge hle) hbound

/-- Average-case hard-core hardness with advice from the independent branch. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime (fun x => bit x :: f x) ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (2 * ((n : ℚ) + 1))

/-- Project the source machines and ignore the advice argument. -/
def H2 : Prop :=
  (∀ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime (fun x => bit x :: f x) → IsPolyTime f ∧ IsPolyTime bit) ∧
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun p : List Bool × List Bool => D p.1)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1.H1 := by
  rintro ⟨f, bit, hcomp, hinj, hlen, hard⟩ ⟨hproj, ignore⟩
  obtain ⟨hf, hbit⟩ := hproj f bit hcomp
  exact ⟨f, bit, hf, hbit, hlen, hinj,
    worst_case_of_average f bit hard ignore⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1
